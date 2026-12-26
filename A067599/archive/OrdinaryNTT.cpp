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

struct Root {
    double x, y;
    void set(U v, U p) {
        x = v > p / 2 ? double(v) - p : double(v);
        y = x / p;
    }
};
using Wide = __int128;
struct Plain {
    static constexpr S B = 100000;
    static constexpr U p = 2079999975227393UL;
    const U k;
    int d, r, m;
    S T = 1;
    V mod = vdupq_n_f64(double(p)), recip = vdupq_n_f64(1.0 / double(p)), scale;
    vector<double> val;
    vector<Root> root, back;
    Plain(U k_, int D) : k(k_), d(D), r((D + 4) / 5), m(32) {
        assert(fegetround() == FE_TONEAREST);
        assert(k > 0 && k < 100000000000000UL && d > 0 && d <= 1000002);
        while (m < 2 * r + 16)
            m *= 2;
        root.resize(m);
        back.resize(m);
        val.resize(m, 0);
        U omega = 1816658518485581UL;
        for (int a = 1 << 19; a > m; a /= 2)
            omega = I(omega) * omega % p;
        assert(m <= 524288 && powmod(omega, m / 2, p) == p - 1);
        assert(I(2) * (r + 4) * 50000 * 50000 < p);
        for (int j = d; j < 5 * r; j++)
            T *= 10;
        if (T == 1)
            val[r] = -1;
        else
            val[r - 1] = -(B / T);
        scale = vdupq_n_f64(double(inv(m, p)) - p);
        assert(fabs(scale[0]) <= 0.5 * p);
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

    static S divide(S x, double &out) {
        S q = (x + (x < 0 ? -49999 : 50000)) / B;
        out = x - q * B;
        return q;
    }
    // Each stripe starts with zero carry. Add the seven omitted carries exactly.
    static S normalize(double *v, int n) {
        const int stripes = 8;
        int len = n / stripes;
        V c[stripes / 2] = {};
        const V z = vdupq_n_f64(B), iz = vdupq_n_f64(1.0 / B);
        for (int i = 0; i < len; ++i) {
#pragma clang loop unroll(full)
            for (int j = 0; j < stripes / 2; j++) {
                double *a = v + 2 * j * len + i;
                V t = V{a[0], a[len]} + c[j];
                c[j] = vrndnq_f64(t * iz);
                V r = vfmsq_f64(t, c[j], z);
                a[0] = r[0];
                a[len] = r[1];
            }
        }
        S carry = 0;
        for (int j = 1; j <= stripes; j++) {
            carry += S(c[(j - 1) / 2][(j - 1) % 2]);
            int end = j == stripes ? n : (j + 1) * len;
            for (int i = j * len; i < end && (j == stripes || carry); i++)
                carry = divide(S(v[i]) + carry, v[i]);
        }
        return carry;
    }
    void step(int mult) {
        forward(val.data());
        for (int i = 0; i < m; i += 2) {
            V t = red(vld1q_f64(val.data() + i));
            vst1q_f64(val.data() + i, red(mul(t, t)));
        }
        invert(val.data());
        // All coefficients from 2r+8 onward vanish.
        for (int i = 0; i < 2 * r + 8; i += 2) {
            V t = mul(vld1q_f64(val.data() + i), scale);
            t = vbslq_f64(vcgtq_f64(t, mod * 0.5), t - mod, t);
            t = vbslq_f64(vcltq_f64(t, -mod * 0.5), t + mod, t);
            vst1q_f64(val.data() + i, t);
        }
        S extra = normalize(val.data(), 2 * r + 8);
        assert(extra == 0 && !val[2 * r + 7] && !val[2 * r + 6]);
        Wide top = 0;
        for (int i = 2 * r + 5; i >= 2 * r; i--)
            top = top * B + S(val[i]);
        assert(top >= 0 && top <= Wide(k + 1) * (k + 1));
        S k0 = k % B, k1 = k / B;
        top = (k1 * Wide(val[r - 1]) - top * T) * mult;
        // x^2 = L + H B^r + top0 B^(2r). Replace k x^2 by k L - T H - T top0 B^r.
        V lo = vdupq_n_f64(k0 * mult), hi = vdupq_n_f64(k1 * mult), t = vdupq_n_f64(T * mult);
        V prev = vdupq_n_f64(0);
        for (int i = 0; i + 1 < r; i += 2) {
            V x = vld1q_f64(val.data() + i), y = vld1q_f64(val.data() + i + r);
            V res = vfmsq_f64(vfmaq_f64(x * lo, vextq_f64(prev, x, 1), hi), y, t);
            vst1q_f64(val.data() + i, res);
            prev = x;
        }
        if (r % 2)
            val[r - 1] = mult * (k0 * val[r - 1] + k1 * prev[1] - T * val[2 * r - 1]);
        top += normalize(val.data(), r);
        Wide a = (top + (top >= 0 ? Wide(k / 2) : -Wide(k / 2))) / k;
        top -= a * k;
        Wide h = -a * T;
        int pos = 0;
        for (; h && pos < r; pos++) {
            h += S(val[pos]);
            Wide t = (h + (h < 0 ? -49999 : 50000)) / B;
            val[pos] = S(h - t * B);
            h = t;
        }
        top += h;
        assert(top >= -Wide(k) && top <= Wide(k));
        S rest = S(top);
        for (int i = 0; i < 4; i++)
            rest = divide(rest, val[r + i]);
        assert(rest == 0);
        fill(val.begin() + r + 4, val.end(), 0);
    }
    void read(mpz_ptr v, mpz_srcptr q) const {
        mpz_set_ui(v, 0);
        for (int i = r + 3; i >= 0; --i) {
            mpz_mul_ui(v, v, B);
            assert(val[i] == S(val[i]) && abs(val[i]) <= 50000);
            if (val[i] < 0)
                mpz_sub_ui(v, v, -val[i]);
            else
                mpz_add_ui(v, v, val[i]);
        }
        mpz_mul_ui(v, v, k);
        mpz_mod(v, v, q);
    }
};

int main(int argc, char **argv) {
    if (argc < 5)
        return 2;
    U k = strtoul(argv[1], nullptr, 10), b = strtoul(argv[3], nullptr, 10);
    int d = atoi(argv[2]) + 1, g = atoi(argv[4]);
    assert(b > 0 && g >= 0);
    Plain e(k, d);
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
    printf("%lu %d %d/%d %lu CPU %.3f wall %.3f %.2fus proj %.1fs CPU\n", k, d - 1, g, bits,
           mpz_get_ui(r), cpu, wall, cpu * 1e6 / g, cpu * bits / g);
    fflush(stdout);
    if (argc >= 6) {
        mpz_set_ui(z, 2);
        mpz_powm(z, z, f, q);
        assert(mpz_cmp(z, r) == 0);
        printf("GMP verified\n");
    }
    if (g == bits && mpz_cmp_ui(r, 1) == 0)
        printf("PRP candidate\n");
    mpz_clears(q, r, z, f, nullptr);
}
