// Test rational roots for prefixes p^u r^v with v >= 2 and u+v >= 4.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <numeric>
#include <vector>
using U = unsigned long long;
using W = __uint128_t;

U place(U x) {
    U t = 10;
    while (x >= t)
        t *= 10;
    return t;
}

template <typename Process> void generate(Process process) {
    constexpr U L = 18000000000000000, S = 13333333;
    std::vector<bool> is_prime(S / 3 + 1, true);
    std::vector<U> primes;
    for (U p = 3; p <= S / 3; p += 2)
        if (is_prime[p]) {
            if (p != 5)
                primes.push_back(p);
            for (U i = p * p; i <= S / 3; i += 2 * p)
                is_prime[i] = false;
        }
    for (U p : primes) {
        if (p * p > S)
            break;
        for (U r : primes) {
            if (r <= p)
                continue;
            if (r * p > S)
                break;
            U powers = p;
            for (unsigned u = 1; powers <= L / r / r; u++, powers *= p) {
                U C = p * place(u) + u;
                U B = C * place(r) + r;
                U M = powers * r * r;
                for (unsigned v = 2;; v++) {
                    U A = B * place(v) + v;
                    if (u + v >= 4 && 100 * (A + 1) < M && M < 10000 * (A + 1)) {
                        assert(u <= 20 && v <= 11 && M < L);
                        process(p, u, r, v, M, A);
                    }
                    if (M > L / r)
                        break;
                    M *= r;
                }
            }
        }
    }
}
#include <cstdlib>
#include <ctime>

// A positive power of any integer has period dividing L modulo N.
template <U N, int L> struct Test {
    static U mul(U a, U b) { return W(a) * b % N; }
    static U power(U a, int e) {
        U t = 1;
        for (int i = 0; i < e; i++)
            t = mul(t, a);
        return t;
    }
    static U smooth(int h) { return h >= 0 ? power(2, h) : power(5, -h); }

    static bool series(U a, U b) {
        for (int i = 0; i <= L; i++) {
            if (a == b)
                return true;
            a = a * 10 % N;
        }
        return false;
    }
    static bool possible(U M, U B, U V, U J, U K, int d, int c) {
        U P = mul(power(V, d + 1), K), H = (M + 100) % N, Z = mul(B, power(mul(B, J), d));
        U E = d % 2 ? (N - Z) % N : Z;
        // At most one of x,y,z differs from 1.
        if (series(mul(P, smooth(c)), (H + E) % N))
            return true;
        if (c % (d + 1) == 0 && series(mul(H, smooth(-d * c / (d + 1))), (P + N - E) % N))
            return true;
        if (series(mul(E, smooth(d * c)), (P + N - H) % N))
            return true;
        for (int l : {2, 5}) {
            int m = 10 / l, C = l == 2 ? c : -c;
            // y=l^j and one of x,z is a positive power of m.
            for (int j = 1; j <= std::abs(c); j++) {
                int t = -d * C - (d + 1) * j;
                if (t <= 0)
                    break;
                U Y = mul(H, power(l, j));
                if (t % d == 0 && mul(P, power(m, t / d)) == (Y + E) % N)
                    return true;
                if (P == (Y + mul(E, power(m, t))) % N)
                    return true;
            }
            // x=l^(j+C), z=m^(dj), y=1, both exponents positive.
            U step = power(m, d);
            U X = mul(P, power(l, 1 + std::max(0, C)));
            U T = mul(E, power(step, 1 + std::max(0, -C)));
            for (int i = 0; i < L; i++) {
                if (X == (H + T) % N)
                    return true;
                X = X * l % N;
                T = mul(T, step);
            }
        }
        return false;
    }
    static bool cycles(U M, U J, U K) {
        U left[L], H = (M + 100) % N;
        for (auto &a : left)
            a = H = 10 * H % N;
        std::sort(left, left + L);
        U t = mul(M, J), s = mul(t, t), r = mul(M, t);
        for (int d = 1; d <= L; d += 2) {
            if (std::binary_search(left, left + L, (K + r) % N))
                return true;
            r = mul(r, s);
        }
        return false;
    }
};

using T1 = Test<7225713885390ULL, 180>;
using T2 = Test<21626561658972270ULL, 360>;

U total, splits, checks, cycles, hits;
void run(U p, unsigned u, U r, unsigned v, U M, U A) {
    total++;
    if (total % 10000 == 0)
        std::fprintf(stderr, "total=%llu splits=%llu checks=%llu cycles=%llu hits=%llu cpu=%.2f\n",
                     total, splits, checks, cycles, hits, double(clock()) / CLOCKS_PER_SEC);
    int c = 0;
    while (A % 2 == 0) {
        A /= 2;
        c++;
    }
    while (A % 5 == 0) {
        A /= 5;
        c--;
    }
    for (U i = 1; i * i <= A; i++)
        if (A % i == 0) {
            for (U J : {i, A / i}) {
                U K = A / J;
                auto check = [&](U B, U V, int d) {
                    if (std::gcd(J, V) != 1)
                        return;
                    checks++;
                    if (T1::possible(M, B, V, J, K, d, c) && T2::possible(M, B, V, J, K, d, c)) {
                        ++hits;
                        std::printf("%llu %llu %llu %llu %llu %d %d\n", M, B, V, J, K, d, c);
                    }
                };
                splits++;
                for (int d : {1, 2})
                    check(M, 1, d);
                if (c == 0) {
                    cycles++;
                    if (T1::cycles(M, J, K) && T2::cycles(M, J, K)) {
                        ++hits;
                        std::printf("cycle %llu %llu %llu\n", M, J, K);
                    }
                }
                for (int d = 3; d < std::abs(c); d += 2)
                    if (c % (d + 1) == 0)
                        check(M, 1, d);
                // V^d is a nonempty unitary divisor of M.
                for (U V0 : {p, r, p * r}) {
                    for (unsigned d = 1; d <= std::max(u, v); d++) {
                        if ((V0 % p == 0 && u % d) || (V0 % r == 0 && v % d))
                            continue;
                        U B = M, V = 1;
                        for (auto [l, a] : {std::pair{p, u}, std::pair{r, v}})
                            if (V0 % l == 0)
                                for (unsigned z = 1; z <= a; z++) {
                                    B /= l;
                                    if (z % d == 0)
                                        V *= l;
                                }
                        check(B, V, d);
                    }
                }
                if (J == K)
                    break;
            }
        }
}
int main() {
    generate(run);
    std::fprintf(stderr,
                 "final total=%llu splits=%llu checks=%llu cycles=%llu hits=%llu cpu=%.2f\n", total,
                 splits, checks, cycles, hits, double(clock()) / CLOCKS_PER_SEC);
    return hits ? 1 : 0;
}
