// Exact modular arithmetic with binary64 FMA on AArch64. See VectorNTT.md.
// Requires round-to-nearest and -ffp-contract=off. Keep the explicit FMA intrinsics.
#ifdef __FAST_MATH__
#error fast math is not supported
#endif
#ifdef NDEBUG
#error assertions required
#endif
#include <algorithm>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <arm_neon.h>
#include <cmath>
#include <cfenv>
#include <gmp.h>
#include <limits>
#include <vector>

using V = float64x2_t;
static_assert(std::numeric_limits<double>::is_iec559 && std::numeric_limits<double>::digits == 53);

using namespace std;
using U = unsigned long;
using I = unsigned __int128;
using S = long;
static_assert(sizeof(U) == 8);
U powmod(U x, U n, U p) {
    U y = 1;
    while (n) {
        if (n & 1)
            y = (I(x) * y) % p;
        x = (I(x) * x) % p;
        n >>= 1;
    }
    return y;
}
U inv(U x, U p) {
    U r = p, s = x;
    __int128 a = 0, b = 1;
    while (s) {
        U q = r / s;
        r -= q * s;
        swap(r, s);
        a -= q * b;
        swap(a, b);
    }
    assert(r == 1);
    U ret = (a + p) % p;
    assert(I(ret) * x % p == 1);
    return ret;
}

struct Tw {
    double x;
    void set(U y, U p) { x = y > p / 2 ? double(y) - p : y; }
};

struct Root {
    double x, y;
    void set(U v, U p) {
        x = v > p / 2 ? double(v) - p : double(v);
        y = x / p;
    }
};
struct Engine {
    int n, k, d, m, odd;
    U p;
    V mod, recip;
    vector<Tw> pre, post;
    vector<Root> root, back;
    vector<double> val;
    vector<double> base, ib;
    vector<double> digits;
    int lane(int i) const { return (i < n / 2) ? 2 * i : 2 * (i - n / 2) + 1; }
    Engine(int n_, int k_, int d_, U p_, U omega, U rho)
        : n(n_), k(k_), d(d_), m(n & -n), odd(n / m), p(p_), mod(vdupq_n_f64(double(p))),
          recip(vdupq_n_f64(1.0 / double(p))), pre(n), post(n), root(m), back(m), val(n + 16 * odd),
          base(n), ib(n), digits(n) {
        assert(fegetround() == FE_TONEAREST);
        assert(2 * n <= d && d + 1 <= 4 * n && 32 <= m && n <= 1048576);
        assert((k == 37 || k == 74) && (p & 1) && (U(1) << 47) < p && p <= 2100000000000000UL);
        assert(odd == 1 || odd == 3 || odd == 5 || odd == 7);
        assert(omega < p && rho < p);
        assert(powmod(omega, m / 2, p) == p - 1 &&
               (powmod(rho, n, p) + I(k) * powmod(10, d, p)) % p == 0);

        U invN = inv(m, p);
        U w = 1, u = I(k) * invN % p;

        U z = inv(rho, p);
        int before = 0;
        for (int i = 0; i < n; i++) {
            assert(I(w) * u % p == I(k) * invN % p);
            pre[lane(i)].set(w, p);
            post[lane(i)].set(u, p);
            int now = (U(i + 1) * (d + 1) + n - 1) / n;
            U rad = 1;
            for (int j = before; j < now; j++)
                rad *= 10;
            base[lane(i)] = (i == n - 1 ? (rad / 10) * k : rad);
            assert(before <= d && rad >= 100 && rad <= 10000 && base[lane(i)] >= 100 &&
                   base[lane(i)] <= 74000);
            w = I(w) * rad % p * z % p;
            u = I(u) * rho % p * inv(rad, p) % p;
            ib[lane(i)] = 1.0 / base[lane(i)];
            before = now;
        }
        digits[n - 1] = -S(base[n - 1] / k);
        U omin = inv(omega, p);
        for (int m = 1; m < this->m; m *= 2) {
            for (int i = 0; i < m; i++) {
                int rev = 0;
                for (int j = 1; j < m; j *= 2)
                    rev = 2 * rev + ((i & j) != 0);
                int r = rev * (this->m / (2 * m));
                root[m + i].set(powmod(omega, r, p), p);
                back[m + i].set(powmod(omin, r, p), p);
            }
        }
    }

    // Center an integer with absolute value at most 4p. The result is within 0.501p.
    V red(V a) const {
        V q = vrndnq_f64(a * recip);
        return vfmsq_f64(a, q, mod);
    }
    V mul(V a, V b) const {
        V hi = a * b;
        V q = vrndnq_f64(hi * recip);
        V low = vfmsq_f64(hi, a, b);
        return vfmsq_f64(hi, q, mod) - low;
    }

    // Here |x| <= 4p, |w| <= p/2, wi is the rounded w/p.
    V times(V x, V w, V wi) const {
        V hi = x * w;
        V q = vrndnq_f64(x * wi);
        V lo = vfmsq_f64(hi, x, w);
        return vfmsq_f64(hi, q, mod) - lo;
    }
    template <bool rev, bool reduce = true> void pair(V &x, V &y, V f, V fi) const {
        if constexpr (rev) {
            V a = x + y, b = times(x - y, f, fi);
            x = reduce ? red(a) : a;
            y = b;
        } else {
            V a = reduce ? red(x) : x, b = times(y, f, fi);
            x = a + b;
            y = a - b;
        }
    }
    template <bool rev, int stride = 0> void layer(double *a, int w) const {
        auto table = (rev ? back : root).data();
        int j = stride ? stride : w, blocks = m / (2 * j);
        if (j == 1) {
            for (int i = 0; i < blocks; i += 2) {
                V q = vld1q_f64(a + 2 * i), r = vld1q_f64(a + 2 * i + 2);
                V x = vuzp1q_f64(q, r), y = vuzp2q_f64(q, r);
                V f = {table[blocks + i].x, table[blocks + i + 1].x};
                V fi = {table[blocks + i].y, table[blocks + i + 1].y};
                pair<rev>(x, y, f, fi);
                vst1q_f64(a + 2 * i, vzip1q_f64(x, y));
                vst1q_f64(a + 2 * i + 2, vzip2q_f64(x, y));
            }
        } else {
            for (int i = 0; i < blocks; i++) {
                V f = vdupq_n_f64(table[blocks + i].x), fi = vdupq_n_f64(table[blocks + i].y);
                double *b = a + 2 * i * j;
                for (int t = 0; t < j; t += 2) {
                    V x = vld1q_f64(b + t), y = vld1q_f64(b + t + j);
                    pair<rev>(x, y, f, fi);
                    vst1q_f64(b + t, x);
                    vst1q_f64(b + t + j, y);
                }
            }
        }
    }
    template <bool rev, int stride = 0> void quad(double *a, int w) const {
        auto table = (rev ? back : root).data();
        int j = stride ? stride : w, blocks = m / (4 * j);
        for (int i = 0; i < blocks; i++) {
            int k = blocks + i;
            V x = vdupq_n_f64(table[k].x), xi = vdupq_n_f64(table[k].y);
            V y = vdupq_n_f64(table[2 * k].x), yi = vdupq_n_f64(table[2 * k].y);
            V z = vdupq_n_f64(table[2 * k + 1].x), zi = vdupq_n_f64(table[2 * k + 1].y);
            double *b = a + 4 * i * j;
            for (int t = 0; t < j; t += 2) {
                V u = vld1q_f64(b + t), v = vld1q_f64(b + t + j), r = vld1q_f64(b + t + 2 * j),
                  s = vld1q_f64(b + t + 3 * j);
                if constexpr (rev) {
                    pair<rev, false>(u, v, y, yi);
                    pair<rev, false>(r, s, z, zi);
                    pair<rev>(u, r, x, xi);
                    pair<rev>(v, s, x, xi);
                } else {
                    pair<rev>(u, r, x, xi);
                    pair<rev>(v, s, x, xi);
                    pair<rev, false>(u, v, y, yi);
                    pair<rev, false>(r, s, z, zi);
                }
                vst1q_f64(b + t, u);
                vst1q_f64(b + t + j, v);
                vst1q_f64(b + t + 2 * j, r);
                vst1q_f64(b + t + 3 * j, s);
            }
        }
    }
    void forward(double *a) const {
        int j = m / 2;
        for (; j >= 32; j /= 4)
            quad<false>(a, j / 2);
        if (j == 16)
            quad<false, 8>(a, 8);
        else
            layer<false, 8>(a, 8);
        quad<false, 2>(a, 2);
        layer<false, 1>(a, 1);
    }
    void invert(double *a) const {
        layer<true, 1>(a, 1);
        quad<true, 2>(a, 2);
        int j = 8;
        for (; j * 4 <= m; j *= 4)
            quad<true>(a, j);
        if (j * 2 == m)
            layer<true>(a, j);
    }
    template <int R> void transform(int mult) {
        V ss = vdupq_n_f64(0);
        for (int i = 0; i < n; i += 2) {
            V x = {pre[i].x, pre[i + 1].x};
            V y = vld1q_f64(digits.data() + i);
            ss = vfmaq_f64(ss, y, y);
            V v = mul(x, y);
            int off = (i / 2 % R) * (m + 16), j = i / 2 & (m - 1);
            val[off + j] = v[0];
            val[off + (j ^ (m / 2))] = v[1];
        }
        // Cauchy-Schwarz bounds each integer coefficient by 10*k*sum(digit^2).
        assert((20 * k) * vaddvq_f64(ss) < double(p));
        for (int i = 0; i < R; i++)
            forward(val.data() + (m + 16) * i);
        for (int i = 0; i < m; i += 2) {
            V x[R];
#pragma clang loop unroll(full)
            for (int j = 0; j < R; j++)
                x[j] = red(vld1q_f64(val.data() + i + j * (m + 16)));
#pragma clang loop unroll(full)
            for (int j = 0; j < R; j++) {
                V sum = vdupq_n_f64(0);
#pragma clang loop unroll(full)
                for (int a = 1; a <= R / 2; a++)
                    sum += mul(x[(j + a) % R], x[(j + R - a) % R]);
                if constexpr (R == 7)
                    sum = red(sum);
                V z = mul(x[j], x[j]) + sum + sum;
                vst1q_f64(val.data() + i + ((2 * j) % R) * (m + 16), red(z));
            }
        }
        for (int i = 0; i < R; i++)
            invert(val.data() + (m + 16) * i);
        for (int i = 0; i < n; i += 2) {
            V x = {post[i].x, post[i + 1].x};
            int off = (i / 2 % R) * (m + 16), j = i / 2 & (m - 1);
            V y = {val[off + j], val[off + (j ^ (m / 2))]};
            V v = mul(x, y);
            v = vbslq_f64(vcgtq_f64(v, mod * 0.5), v - mod, v);
            v = vbslq_f64(vcltq_f64(v, -mod * 0.5), v + mod, v);
            vst1q_f64(digits.data() + i, v * double(mult));
        }
        normalize();
    }
    void step(int mult) {
        switch (odd) {
        case 1:
            return transform<1>(mult);
        case 3:
            return transform<3>(mult);
        case 5:
            return transform<5>(mult);
        default:
            return transform<7>(mult);
        }
    }

    void normalize() {
        constexpr int chains = 8;
        int size = n / chains;
        V carry[chains / 2] = {};
        for (int i = 0; i < size; i++) {
#pragma clang loop unroll(full)
            for (int j = 0; j < chains / 2; j++) {
                int idx = 2 * (j * size + i);
                V x = vld1q_f64(digits.data() + idx) + carry[j];
                V q = vrndnq_f64(x * vld1q_f64(ib.data() + idx));
                V r = vfmsq_f64(x, q, vld1q_f64(base.data() + idx));
                carry[j] = q;
                vst1q_f64(digits.data() + idx, r);
            }
        }
        for (int j = 0; j < chains; j++) {
            S h = (j == 0 ? -carry[chains / 2 - 1][1]
                          : carry[(j - 1) % (chains / 2)][(j - 1) / (chains / 2)]);
            for (int b = j * size; h; ++b) {
                if (b == n) {
                    b = 0;
                    h = -h;
                    if (abs(h) == 1) {
                        digits[0] += h;
                        break;
                    }
                }
                S w = S(base[lane(b)]), v = S(digits[lane(b)]) + h;
                h = (v + (v >= 0 ? w / 2 : -(w - 1) / 2)) / w;
                digits[lane(b)] = v - h * w;
            }
        }
    }
    void read(mpz_ptr v, mpz_srcptr q) const {
        mpz_set_ui(v, 0);
        for (int i = n; i-- > 0;) {
            mpz_mul_ui(v, v, base[lane(i)]);
            assert(2 * abs(digits[lane(i)]) <= base[lane(i)] + (i == 0 ? 20 : 4) &&
                   S(digits[lane(i)]) == digits[lane(i)]);
            if (digits[lane(i)] < 0)
                mpz_sub_ui(v, v, -digits[lane(i)]);
            else
                mpz_add_ui(v, v, digits[lane(i)]);
        }
        mpz_mul_ui(v, v, k);
        mpz_mod(v, v, q);
    }
};
int main(int argc, char **argv) {
    if (argc < 8)
        return 2;
    int k = atoi(argv[1]), d = atoi(argv[2]) + 1, n = atoi(argv[3]), g = atoi(argv[7]);
    U p = strtoul(argv[4], nullptr, 10), omega = strtoul(argv[5], nullptr, 10),
      rho = strtoul(argv[6], nullptr, 10);
    int b = k == 37 ? 2177 : 2391;
    assert(16 <= n && n <= 1048576 && g >= 0);
    Engine e(n, k, d, p, omega, rho);
    mpz_t q, r, z, f;
    mpz_inits(q, r, z, f, nullptr);
    mpz_ui_pow_ui(q, 10, d);
    mpz_mul_ui(q, q, k);
    mpz_add_ui(q, q, 1);
    assert(mpz_divisible_ui_p(q, b));
    mpz_divexact_ui(q, q, b);
    mpz_sub_ui(f, q, 1);
    int bits = mpz_sizeinbase(f, 2);
    if (!g || g > bits)
        g = bits;
    mpz_fdiv_q_2exp(f, f, bits - g);
    double start = double(clock()) / CLOCKS_PER_SEC;
    auto w = chrono::steady_clock::now();
    for (int i = g; i-- > 0;)
        e.step(mpz_tstbit(f, i) ? 2 : 1);
    double cpu = double(clock()) / CLOCKS_PER_SEC - start,
           wall = chrono::duration<double>(chrono::steady_clock::now() - w).count();
    e.read(r, q);
    printf("%d %d %d/%d %lu CPU %.3f wall %.3f %.2fus proj %.1fs CPU\n", k, d - 1, g, bits,
           mpz_get_ui(r), cpu, wall, cpu * 1e6 / g, cpu * bits / g);
    fflush(stdout);
    if (argc >= 9) {
        mpz_set_ui(z, 2);
        mpz_powm(z, z, f, q);
        assert(mpz_cmp(z, r) == 0);
        printf("GMP verified\n");
    }
    if (g == bits && mpz_cmp_ui(r, 1) == 0)
        printf("PRP candidate\n");
    mpz_clears(q, r, z, f, nullptr);
}
