// The other branches of p^u s^v r^w q with q a decimal repunit.
// It suffices to retain a superset. Every survivor is printed for examination.
#include <algorithm>
#include <cassert>
#include <cstdio>
#include <ctime>
#include <string>
#include <utility>
#include <vector>
using namespace std;
using U = unsigned long long;
using I = __uint128_t;
using Z = __int128_t;
constexpr U N = 20000000, H = 2000000000;
I ten[24];
vector<bool> composite(N + 1);
vector<U> primes;
int digits(I x) {
    int d = 1;
    while (x >= ten[d]) {
        assert(d < 23);
        d++;
    }
    return d;
}
string decimal(I x) {
    return x < 10 ? to_string(unsigned(x)) : decimal(x / 10) + char('0' + int(x % 10));
}
U inverse(U x, U m) {
    assert(1 < m && m <= 40000000000000000ULL);
    x %= m;
    U a = m, b = x;
    Z t = 0, u = 1;
    while (b) {
        U q = a / b;
        U c = a % b;
        Z v = t - Z(q) * u;
        a = b;
        b = c;
        t = u;
        u = v;
    }
    assert(a == 1);
    if (t < 0)
        t += m;
    assert(t > 0 && t < m && I(U(t)) * x % m == 1);
    return U(t);
}
// Solve m*y=K*Q+1, with 0<y<Q. Split Q to keep both products in range.
pair<I, U> solve(U m, I Q) {
    U K = m - inverse(U(Q % m), m);
    I y = I(K) * (Q / m) + (I(K) * (Q % m) + 1) / m;
    assert(0 < y && y < Q);
    return {y, K};
}
U hits = 0, later = 0, shorter = 0, earlier = 0, mainTries = 0, mainKept = 0;
void hit(int t, U p, U u, U s, U v, I r, U w) {
    printf("t=%d p=%llu u=%llu s=%llu v=%llu r=%s w=%llu\n", t, p, u, s, v, decimal(r).c_str(), w);
    fflush(stdout);
    hits++;
}
// w>=2. The whole preceding product y is less than Q, so it is unique.
// A necessary condition is that the end of K*q is the block r,w followed by 1.
void last() {
    for (U r : primes) {
        if (r < 7)
            continue;
        I power = r;
        U R = U(ten[digits(r)]);
        for (int w = 2; w < 20; w++, power *= r) {
            if (power > 10 * N)
                break;
            U e = w < 10 ? 1 : 10;
            if (power > N * e)
                continue;
            U m = U(power * r), step = R * e * 100;
            for (int t : {19, 23}) {
                I Q = ten[t], q = (Q - 1) / 9;
                auto [y, K] = solve(m, Q);
                later++;
                if (y >= 400000000000000000ULL)
                    continue;
                shorter++;
                if ((I(K) * (q % step)) % step != r * e * 100 + w * 10 + 1)
                    continue;
                printf("t=%d y=%s r=%llu w=%d\n", t, decimal(y).c_str(), r, w);
                fflush(stdout);
                hits++;
            }
        }
    }
}
// w=1 and p*s<=N for u>=2 or v>=3.
void first() {
    for (U p : primes) {
        if (p * p >= N)
            break;
        for (U s : primes) {
            if (s <= p)
                continue;
            if (s > N / p)
                break;
            U S = U(ten[digits(s)]);
            for (U u = 1, U0 = 1; u < 20 && U0 <= H; u++, U0 *= p) {
                U C = p * (u < 10 ? 10 : 100) + u;
                for (U v = 2, V0 = s; v < 20 && V0 <= H / U0; v++, V0 *= s) {
                    if (u == 1 && v == 2)
                        continue;
                    U M = p * s * U0 * V0;
                    U A = (C * S + s) * (v < 10 ? 10 : 100) + v;
                    if (M <= 100 * A + 100 || M > 10000 * A + 1110)
                        continue;
                    for (int t : {19, 23}) {
                        I Q = ten[t];
                        if (Q > I(M + 9) * (M + 100))
                            continue;
                        earlier++;
                        auto [r, K] = solve(M, Q);
                        if (r <= s || r >= (Q - 1) / 9)
                            continue;
                        I R = ten[digits(r)], T = Q / R;
                        if (K > M / T)
                            continue;
                        I z = K * T;
                        if (z <= 900 * A)
                            continue;
                        z -= 900 * A;
                        if (z > 1710 || z * R != 900 * r + 99 + K)
                            continue;
                        hit(t, p, u, s, v, r, 1);
                    }
                }
            }
        }
    }
}
// w=1, u=1, v=2. For each z the penultimate congruence determines p mod s^2.
void middle() {
    for (U s : primes) {
        if (s < 7)
            continue;
        int j = digits(s);
        U S = U(ten[j]), d = s * s, inv = inverse(90000 * S, d), step = inverse(10, d);
        U rr = inverse(S, d);
        for (int k = j; k <= 23; k++, rr = U(I(rr) * step % d)) {
            I R = ten[k];
            U offset = U((rr + 9000 * (S + s) + 1800) % d);
            for (int t : {19, 23}) {
                if (k > t)
                    continue;
                I Q = ten[t], T = Q / R;
                for (U z = t == k ? 101 : t == k + 1 ? 110 : 100; z < 1710; z += 100) {
                    mainTries++;
                    U p = U(I((d - (offset + z) % d) % d) * inv % d);
                    if (p < 3 || p >= s || p % 2 == 0 || p == 5 || composite[p])
                        continue;
                    mainKept++;
                    U A = ((10 * p + 1) * S + s) * 10 + 2;
                    I M = I(p) * d;
                    if (M <= 100 * I(A) + 100 || M > 10000 * I(A) + 1110)
                        continue;
                    I V = 900 * I(A) + z;
                    if (V % T)
                        continue;
                    I K = V / T;
                    if (K % 100 != 1 || z * R <= 99 + K || (z * R - 99 - K) % 900)
                        continue;
                    I r = (z * R - 99 - K) / 900;
                    if (r <= s || r >= R || 10 * r < R || r >= (Q - 1) / 9)
                        continue;
                    if (((V % p) * (R % p) + 1) % p)
                        continue;
                    hit(t, p, 1, s, 2, r, 1);
                }
            }
        }
    }
}
int main() {
    ten[0] = 1;
    for (int j = 1; j <= 23; j++)
        ten[j] = 10 * ten[j - 1];
    for (U p = 3; p <= N; p += 2)
        if (!composite[p]) {
            if (p != 5)
                primes.push_back(p);
            if (p <= N / p)
                for (U j = p * p; j <= N; j += 2 * p)
                    composite[j] = true;
        }
    last();
    first();
    middle();
    fprintf(stderr, "last=%llu short=%llu first=%llu middle=%llu kept=%llu hits=%llu CPU=%.3f\n",
            later, shorter, earlier, mainTries, mainKept, hits, double(clock()) / CLOCKS_PER_SEC);
    return hits ? 1 : 0;
}
