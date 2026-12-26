// Remaining cases with five distinct primes and repeated final prime q.
// w=2: 2^u x^e and two simple primes precede q^2, e>=2.
// w>=3: x^e and three simple primes precede q^w. For four simple
// primes x is the smallest (e=1). All other positions of x are tried.
#ifdef NDEBUG
#error "Assertions are required"
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <numeric>
#include <vector>
using namespace std;
using U = unsigned long long;
using I = unsigned __int128;
using Z = __int128;
constexpr U limit = 200000000;
vector<bool> prime;
vector<U> primes;
U heads, placed, widths, lifts, parsed, hits;
U place(U n) {
    U t = 10;
    while (n >= t)
        t *= 10;
    return t;
}
void report(U q) {
    fprintf(stderr,
            "q=%llu heads=%llu placed=%llu widths=%llu lifts=%llu parsed=%llu hits=%llu CPU=%.2f\n",
            q, heads, placed, widths, lifts, parsed, hits, double(clock()) / CLOCKS_PER_SEC);
}
U inverse(U x, U m) {
    Z i = 1, j = 0;
    U n = m;
    while (m) {
        U a = x / m, b = x % m;
        x = m;
        m = b;
        Z k = i - Z(a) * j;
        i = j;
        j = k;
    }
    assert(x == 1);
    return U((i % n + n) % n);
}
struct Search {
    U q, Q, w, F, u, A, x, X, e, E;
    int k, gap;
    U P, D, C, mod, res;
    array<U, 3> R, lo, hi, value;
    void check(I y) {
        I a = y;
        U product = 1;
        U bound = q;
        for (int i = k - 1; i >= 0; i--) {
            if (i < k - 1) {
                if (a % 10 != 1)
                    return;
                a /= 10;
            }
            U p = a % R[i];
            a /= R[i];
            if (p < lo[i] || p > hi[i] || p >= bound || !prime[p])
                return;
            value[i] = p;
            product *= p;
            bound = p;
            if (gap == i) {
                if (a % (X * E) != x * E + e)
                    return;
                a /= X * E;
            }
        }
        if (a != A)
            return;
        ++parsed;
        if (I(P) * product != I(D) * y + C)
            return;
        ++hits;
        printf("MATCH");
        if (u)
            printf(" 2^%llu", u);
        for (int i = 0; i <= k; i++) {
            if (i == gap)
                printf(" %llu^%llu", x, e);
            if (i < k)
                printf(" %llu", value[i]);
        }
        printf(" %llu^%llu\n", q, w);
        fflush(stdout);
    }
    void widthsAt(int i, U start, I left, I right) {
        if (i == gap) {
            left = left * X * E + x * E + e;
            right = right * X * E + x * E + e;
            start = max(start, X);
        }
        U last = (i < gap ? X : Q);
        for (U t = start; t <= last; t *= 10) {
            U low = max(t / 10, i < gap ? (u ? 3ULL : 2ULL) : x + 1),
              high = min(t - 1, i < gap ? x - 1 : q - 1);
            if (low > high)
                continue;
            R[i] = t;
            lo[i] = low;
            hi[i] = high;
            I a = left * t + low, b = right * t + high;
            if (i + 1 < k) {
                widthsAt(i + 1, t, a * 10 + 1, b * 10 + 1);
                continue;
            }
            ++widths;
            I first = a + ((I(res) + mod - a % mod) % mod);
            for (I Y = first; Y <= b; Y += mod) {
                ++lifts;
                check(Y);
            }
        }
    }
    void run(U p) {
        P = p;
        E = place(e);
        X = place(x);
        ++heads;
        for (gap = 0; gap <= (e == 1 ? 0 : k); gap++) {
            U W = place(w);
            D = Q * W;
            C = q * W + w;
            if (gap == k) {
                C += D * (x * E + e);
                D *= X * E;
            }
            // Y ends with the final variable prime, so the following exponent is 1.
            C += D;
            D *= 10;
            U g = gcd(D, P);
            if (C % g)
                continue;
            mod = P / g;
            assert(mod >= F && mod > 1);
            U inv = inverse(D / g, mod);
            assert(I(inv) * (D / g) % mod == 1);
            res = (mod - (I(C / g) * inv) % mod) % mod;
            assert((I(D) * res + C) % P == 0);
            ++placed;
            widthsAt(0, 10, A, A);
        }
    }
    void square(U a) {
        u = a;
        A = 2 * place(a) + a;
        k = 2;
        w = 2;
        F = q * q;
        I m = I(F) << u;
        // m*x^e < (A+1)*X*E*10^5*Q, x^e>=x^2*E/10.
        I low = I(A) * 1000 * Q, high = I(A + 1) * 100000 * Q;
        for (U v : primes) {
            if (v >= q || v * m >= 100 * high)
                break;
            if (v == 2 || v == 5)
                continue;
            x = v;
            X = place(x);
            I P = m * x * x;
            for (e = 2; e <= 37 && P < 100 * high * X; e++, P *= x) {
                U T = X * place(e);
                if (P <= low * T || P >= high * T)
                    continue;
                assert(P < (I(1) << 64));
                run(U(P));
            }
        }
    }
    void high() {
        A = 0;
        u = 0;
        k = 3;
        I maxF = I(q) * 100000000000ULL;
        I pow = I(q) * q * q;
        for (w = 3; w <= 37 && pow < maxF; w++, pow *= q) {
            F = U(pow);
            I low = I(100) * Q * place(w), high = 10000 * low;
            for (U v : primes) {
                if (v >= q)
                    break;
                if (w % 2 && v == 2)
                    continue;
                if (w % 5 && v == 5)
                    continue;
                x = v;
                X = place(x);
                I P = pow * x;
                // All four simple: x is first and the code starts with 10*x+1.
                if (P > (10 * x + 1) * 10 * low && P < (10 * x + 2) * high) {
                    e = 1;
                    assert(P < (I(1) << 64));
                    run(U(P));
                }
                for (e = 2, P *= x; e <= 37 && P < 100 * high * X; e++, P *= x) {
                    U T = X * place(e);
                    if (P <= low * T || P >= high * T)
                        continue;
                    assert(P < (I(1) << 64));
                    run(U(P));
                }
            }
        }
    }
};
int main(int argc, char **argv) {
    if (argc != 4) {
        fprintf(stderr, "Usage: %s 2|3 q_min q_max\n", argv[0]);
        return 2;
    }
    int type = atoi(argv[1]);
    U lower = strtoull(argv[2], nullptr, 10), upper = strtoull(argv[3], nullptr, 10);
    assert((type == 2 || type == 3) && 11 <= lower && lower <= upper &&
           upper <= (type == 2 ? limit : 100000));
    prime.assign(upper + 1, true);
    prime[0] = prime[1] = false;
    for (U p = 2; p <= upper; p++)
        if (prime[p]) {
            primes.push_back(p);
            for (U a = p * p; a <= upper; a += p)
                prime[a] = false;
        }
    U old = 0;
    Search s{};
    for (U q : primes) {
        if (q < lower)
            continue;
        s.q = q;
        s.Q = place(q);
        if (type == 2) {
            U k = __builtin_ctzll(10 * s.Q), h = __builtin_ctzll(10 * q + 2);
            assert(h >= 2);
            if (h < k)
                s.square(h);
            else
                for (U u = k; u <= 37; u++)
                    s.square(u);
        } else
            s.high();
        if (widths / 100000000 > old) {
            old = widths / 100000000;
            report(q);
        }
    }
    report(upper);
    return hits != 0;
}
