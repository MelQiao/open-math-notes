// An exact weighted transform for exponentiating 2 modulo a divisor of k*10^d+1.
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
#include <gmp.h>
#include <vector>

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
    U w, v;
    void set(U x, U p) {
        w = x;
        v = (I(w) << 64) / p;
    }
    U mul(U x, U p) const {
        U t = (I(x) * v) >> 64;
        return x * w - t * p;
    }
};
struct Engine {
    int n, k, d, m, odd;
    U p, rinv;
    vector<Tw> pre, post, root, back;
    vector<U> val, base;
    vector<S> digits;
    Engine(int n_, int k_, int d_, U p_, U omega, U rho)
        : n(n_), k(k_), d(d_), m(n & -n), odd(n / m), p(p_), pre(n), post(n), root(m), back(m),
          val(n), base(n), digits(n) {
        assert(2 * n <= d && d + 2 <= 5 * n && 16 <= m && n <= 1048576);
        assert((k == 37 || k == 74) && (p & 1) && (U(1) << 57) < p && p < (U(1) << 60));
        assert(odd == 1 || odd == 3 || odd == 5 || odd == 7);
        assert(omega < p && rho < p);
        assert(powmod(omega, m / 2, p) == p - 1 &&
               (powmod(rho, n, p) + I(k) * powmod(10, d, p)) % p == 0);
        U bound = (d + 2 <= 4 * n ? 5008 : 50008);
        assert(I(n) * bound * bound * 1000 * 2 < p);
        rinv = 1;
        for (int i = 0; i < 6; i++)
            rinv *= 2 - p * rinv;
        assert(p * rinv == 1);
        U invN = inv(m, p);
        U w = 1, u = I(k) * invN % p;
        u = (I(u) << 64) % p;
        U z = inv(rho, p);
        int before = 0;
        for (int i = 0; i < n; i++) {
            assert(I(w) * u % p == (I(k) * invN % p << 64) % p);
            pre[i].set(w, p);
            post[i].set(u, p);
            int now = (U(i + 1) * (d + 2) + n - 1) / n;
            U rad = 1;
            for (int j = before; j < now; j++)
                rad *= 10;
            base[i] = (i == n - 1 ? (rad / 100) * k : rad);
            assert(before <= d && rad >= 100 && rad <= 100000 && base[i] >= 10 &&
                   base[i] <= 100000);
            w = I(w) * rad % p * z % p;
            u = I(u) * rho % p * inv(rad, p) % p;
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
    void forward(U *a) {
        const int n = m;
        for (int m = 1, j = n / 2; m < n; m *= 2, j /= 2) {
            for (int i = 0; i < m; i++) {
                const auto z = root[m + i];
                U *b = a + i * j * 2;
                for (int t = 0; t < j; t++) {
                    U x = b[t], y = z.mul(b[t + j], p);
                    x = x >= 2 * p ? x - 2 * p : x;
                    b[t] = x + y;
                    b[t + j] = x + 2 * p - y;
                }
            }
        }
    }
    void invert(U *a) {
        const int n = m;
        for (int m = n / 2, j = 1; m; m /= 2, j *= 2) {
            for (int i = 0; i < m; i++) {
                const auto z = back[m + i];
                U *b = a + i * j * 2;
                for (int t = 0; t < j; t++) {
                    U x = b[t], y = b[t + j];
                    U s = x + y;
                    b[t] = s >= 2 * p ? s - 2 * p : s;
                    b[t + j] = z.mul(x + 2 * p - y, p);
                }
            }
        }
    }
    U mont(I t) const {
        U r = U(t >> 64) + p - U((I(U(t) * rinv) * p) >> 64);
        return r >= 2 * p ? r - 2 * p : r;
    }
    // The CRT index i -> (i mod R, i mod m) turns cyclic convolution
    // of length R*m into cyclic convolution in both coordinates.
    // Transform the second coordinate only. Square the first one directly.
    template <int R> void transform(int mult) {
        for (int i = 0; i < n; i++) {
            int pos = (i % R) * m + (i & (m - 1));
            val[pos] = pre[i].mul(S(p) + digits[i], p);
        }
        for (int j = 0; j < R; j++)
            forward(val.data() + j * m);
        for (int i = 0; i < m; i++) {
            U x[R];
#pragma clang loop unroll(full)
            for (int j = 0; j < R; j++) {
                U y = val[i + j * m];
                x[j] = y >= 2 * p ? y - 2 * p : y;
            }
#pragma clang loop unroll(full)
            for (int j = 0; j < R; j++) {
                I sum = 0;
#pragma clang loop unroll(full)
                for (int a = 1; a <= R / 2; a++)
                    sum += I(x[(j + a) % R]) * x[(j + R - a) % R];
                val[i + (2 * j % R) * m] = mont(I(x[j]) * x[j] + 2 * sum);
            }
        }
        for (int j = 0; j < R; j++)
            invert(val.data() + j * m);
        for (int i = 0; i < n; i++) {
            int pos = (i % R) * m + (i & (m - 1));
            U x = post[i].mul(val[pos], p);
            x = x >= p ? x - p : x;
            S r = (x > p / 2 ? S(x) - S(p) : S(x));
            digits[i] = mult * r;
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
    // Center the digits by floor((v+base/2)/base). The negacyclic
    // modulus is one larger than the product of the bases, so allow
    // one extra unit per correction chain on reaching the first digit.
    void normalize() {
        constexpr int chains = 8;
        int size = n / chains;
        S c[chains] = {};
        for (int i = 0; i < size; i++) {
#pragma clang loop unroll(full)
            for (int j = 0; j < chains; j++) {
                int b = j * size + i;
                S w = S(base[b]), v = digits[b] + c[j];
                c[j] = (v + (v >= 0 ? w / 2 : -(w - 1) / 2)) / w;
                digits[b] = v - c[j] * w;
            }
        }
        for (int j = 0; j < chains; j++) {
            S h = j == 0 ? -c[chains - 1] : c[j - 1];
            for (int b = j * size; h; ++b) {
                if (b == n) {
                    b = 0;
                    h = -h;
                    if (abs(h) == 1) {
                        digits[0] += h;
                        break;
                    }
                }
                S w = S(base[b]), v = digits[b] + h;
                h = (v + (v >= 0 ? w / 2 : -(w - 1) / 2)) / w;
                digits[b] = v - h * w;
            }
        }
    }
    void read(mpz_ptr v, mpz_srcptr q) const {
        mpz_set_ui(v, 0);
        for (int i = n; i-- > 0;) {
            mpz_mul_ui(v, v, base[i]);
            assert(2 * abs(digits[i]) <= S(base[i]) + (i == 0 ? 16 : 0));
            if (digits[i] < 0)
                mpz_sub_ui(v, v, -digits[i]);
            else
                mpz_add_ui(v, v, digits[i]);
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
