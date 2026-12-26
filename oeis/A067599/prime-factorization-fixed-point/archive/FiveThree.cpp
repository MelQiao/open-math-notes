// A067599: 2^u * r * s * t * q^2, with 2 < r < s < t < q prime.
// Sieve with directed rounding at 64 fractional bits. All pruning is integral.
#ifdef NDEBUG
#error "Assertions are required"
#endif
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <vector>
using namespace std;
using U = unsigned long long;
using I = unsigned __int128;
using Z = __int128;
using P = unsigned;
constexpr U limit = 245000000, scale = 1000000000;
constexpr I one = I(1) << 64;
static_assert(sizeof(U) == 8);
vector<bool> prime(limit + 1, true);
vector<P> primes;
struct Ratio {
    U v, w;
};
vector<Ratio> table;
U bands, probes, passes, tested, decoded, hits, heads;
bool audit = false;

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
U place(U n) {
    U x = 10;
    while (x <= n)
        x *= 10;
    return x;
}
void setup(U Q) {
    U D = 100 * Q;
    table.clear();
    for (U r : primes) {
        if (r >= Q)
            break;
        if (r == 2 || r == 5) {
            table.push_back({0, 0});
            continue;
        }
        U x = inverse(D, r);
        U v = one / r, w = one * x / r;
        assert((I(x) * D) % r == 1 && I(v) * r < one && I(v + 1) * r > one);
        assert((I(w) * r >> 64) + 1 == x && I(w) * r < one * x && I(w + 1) * r > one * x);
        table.push_back({v, w});
    }
}

// For Y=L+H*r+10*s*T+t we need Y=y0+F*j and M*r*s*t=m0+D*j.
// In particular j == -m0*inv(D,r) mod r.
struct Band {
    U q, F, D, u, M, m0, y0, R, S, T;
    I L, H;
    void exact(U i, bool passing) const {
        U r = primes[i];
        assert(2 < r && r < q && place(r) == R && r != 5);
        I B = L + H * r;
        U lo = (B + I(S) * T) / F, hi = (B + I(10) * min(S, q) * T - 1) / F;
        U inv = (I(table[i].w) * r >> 64) + 1;
        U shift = (I(m0) * inv + lo) % r;
        U first = lo + (shift == 0 ? 0 : r - shift);
        if (first > hi)
            return;
        for (U j = first; j <= hi; j += r) {
            I Y = y0 + I(F) * j;
            if (Y < B + I(S) * T || Y >= B + I(10) * min(S, q) * T)
                continue;
            assert(passing);
            ++tested;
            U s = (Y - B) / (10 * T), t = (Y - B) % (10 * T);
            if (t >= T || t < T / 10 || r >= s || s >= t || t >= q)
                continue;
            ++decoded;
            if (!prime[s] || !prime[t] || I(M) * r * s * t != m0 + I(D) * j)
                continue;
            U A = 2 * place(u) + u;
            I a = (((I(A) * R + r) * 10 + 1) * S + s) * 10 + 1;
            assert(a * T + t == Y && place(s) == S && place(t) == T);
            ++hits;
            printf("MATCH 2^%llu %llu %llu %llu %llu^2\n", u, r, s, t, q);
            fflush(stdout);
        }
    }
    void scan(U a, U b) const {
        if (a >= b)
            return;
        ++bands;
        if (primes[a] == 5)
            ++a;
        if (a >= b)
            return;
        if (primes[a] == 3 && a + 1 < b && primes[a + 1] == 5) {
            scan(a, a + 1);
            scan(a + 2, b);
            return;
        }
        probes += b - a;
        U r = primes[a];
        U c = L / F;
        U h = (H % F) * one / F;
        U slack = 2 + (I(10) * S * T + F - 1) / F;
        I bound = slack * (one / r + 1) + 1 + c + m0;
        if (bound >= one / 2 || r < 7 || audit) {
            for (U i = a; i < b; i++) {
                I ph = I(h) + I(table[i].v) * c + I(table[i].w) * m0;
                bool ok = U(ph) <= bound || one - U(ph) <= bound;
                assert(audit || ok);
                passes += ok;
                exact(i, ok);
            }
            return;
        }
        U margin = U(bound);
        U offset = U(I(h) + margin);
        for (U i = a; i < b; i++) {
            // Only these phase operations use wraparound, i.e. arithmetic in Z/2^64.
            U phase = U(I(table[i].v) * c + I(table[i].w) * m0 + offset);
            if (phase <= 2 * margin) {
                ++passes;
                exact(i, true);
            }
        }
    }
};

U rootFloor(I x, U degree) {
    if (degree == 1)
        return U(x);
    U a = degree == 2 ? U(sqrt(double(x))) : U(cbrt(double(x)));
    auto pow = [&](U t) { return I(t) * t * (degree == 3 ? t : 1); };
    while (pow(a) > x)
        --a;
    while (pow(a + 1) <= x)
        ++a;
    assert(pow(a) <= x && pow(a + 1) > x);
    return a;
}
U indexOf(U x) { return lower_bound(primes.begin(), primes.end(), x) - primes.begin(); }
void search(U q, U Q, U u) {
    U F = q * q, D = 100 * Q, C = 10 * Q + 10 * q + 2, M = 1ULL << u, A = 2 * place(u) + u;
    I P = I(M) * F, K = 10000 * Q;
    if (P <= A * K || P >= 1000 * (A + 1) * K)
        return;
    U m0 = I(C) * inverse(F, D) % D;
    assert(I(m0) * F >= C && (I(m0) * F - C) % D == 0);
    U y0 = (I(m0) * F - C) / D;
    assert(y0 < F);
    ++heads;
    // Lower and upper bounds for (r/R)*(s/S)*(t/T).
    U lo[3], hi = ((A + 1) * K * scale + P - 1) / P;
    lo[0] = A * K * scale / P;
    for (int i = 1; i <= 2; i++)
        lo[i] = lo[i - 1] * Q / q;
    // d is the number of s,t with the same width as q.
    // b is the number of s,t with the same width as r.
    for (U R = 10; R <= Q; R *= 10) {
        U left[3], right[3];
        for (int d = 0; d <= 2; d++) {
            U x = I(lo[d]) * R / scale;
            left[d] = indexOf(max({U(3), R / 10, min(x, Q)}));
        }
        for (int b = 0; b <= 2; b++) {
            I z = I(hi) * R;
            for (int i = 0; i < b; i++)
                z *= R;
            for (int i = b; i < 2; i++)
                z *= 10;
            U top = rootFloor(z / scale, 1 + b);
            right[b] = indexOf(min({R, q, top + 1}));
        }
        for (U S = R; S <= Q; S *= 10)
            for (U T = S; T <= Q; T *= 10) {
                int b = (R == S) + (R == T), d = (Q == S) + (Q == T);
                if (left[d] >= right[b])
                    continue;
                I H = I(100) * S * T, L = (I(100) * A * R + 10) * S * T + T;
                Band{q, F, D, u, M, m0, y0, R, S, T, L, H}.scan(left[d], right[b]);
            }
    }
}
void report(U q) {
    fprintf(stderr,
            "q=%llu heads=%llu bands=%llu probes=%llu passes=%llu tested=%llu decoded=%llu "
            "hits=%llu CPU=%.3f\n",
            q, heads, bands, probes, passes, tested, decoded, hits,
            double(clock()) / CLOCKS_PER_SEC);
}
int main(int argc, char **argv) {
    if (argc < 3 || argc > 4) {
        fprintf(stderr, "Usage: %s q_min q_max [audit]\n", argv[0]);
        return 2;
    }
    U lower = strtoull(argv[1], nullptr, 10), upper = strtoull(argv[2], nullptr, 10);
    assert(lower >= 11 && lower <= upper && upper <= limit);
    audit = argc == 4;
    prime[0] = prime[1] = false;
    for (U x = 2; x <= upper; x++)
        if (prime[x]) {
            primes.push_back(x);
            for (U t = x * x; t <= upper; t += x)
                prime[t] = false;
        }
    table.reserve(primes.size());
    U last = 0, Q = 0;
    for (U q : primes) {
        if (q < lower)
            continue;
        if (Q <= q) {
            Q = place(q);
            setup(Q);
            report(q);
        }
        U D = 100 * Q, C = 10 * Q + 10 * q + 2, k = __builtin_ctzll(D), h = __builtin_ctzll(C);
        assert(h >= 2);
        if (h < k)
            search(q, Q, h);
        else
            for (U u = k; u <= 31; u++)
                search(q, Q, u);
        if (probes / 50000000000ULL > last) {
            last = probes / 50000000000ULL;
            report(q);
        }
    }
    report(upper);
    return hits != 0;
}
