// A repunit as the last prime in p^u s r q, with p < s < r < q.
// Each modular filter keeps all possible exponent classes of the quadratic in s.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <numeric>
#include <vector>
using namespace std;
using U = uint64_t;
using I = __uint128_t;
using Id = uint32_t;
constexpr int periods[] = {6, 30, 60, 420, 1260, 2520};
constexpr int levels = size(periods);
constexpr int cap = 10000000;
constexpr int last = periods[levels - 1];

U power(U a, U e, U m) {
    U r = 1;
    for (; e; e /= 2, a = a * a % m)
        if (e % 2)
            r = r * a % m;
    return r;
}
bool prime(U p) {
    for (U i = 2; i * i <= p; i++)
        if (p % i == 0)
            return false;
    return p >= 2;
}
struct Test {
    U p;
    vector<Id> X;
    vector<bool> square;
    Test(U l, int h) : p(l), X(h), square(l) {
        assert(prime(p));
        X[0] = 1;
        for (int i = 1; i < h; i++)
            X[i] = 10 * U(X[i - 1]) % p;
        assert(10 * U(X[h - 1]) % p == 1);
        for (U i = 0; i <= p / 2; i++)
            square[i * i % p] = true;
    }
    bool possible(U B, U C, U z, int j, int t, int i) const {
        U L = X[j], Q = X[t], T = X[i];
        U u = (9000 * (C % p) % p * L + 900 + z) % p;
        U b = ((B % p) * ((u + 99 * T) % p) + (p + 8100000 % p - (B % p) * (z % p) % p) * Q) % p;
        U sub = 32400000 * (B % p) % p * ((u * Q + T) % p) % p;
        return square[(b * b + p - sub) % p];
    }
};
struct Stage {
    vector<Test> tests;
    U tries[3]{}, kept[3]{};
};
Stage stages[levels];
void add(U p) {
    if (power(10, last, p) != 1)
        return;
    for (int i = 0; i < levels; i++)
        if (power(10, periods[i], p) == 1) {
            stages[i].tests.emplace_back(p, periods[i]);
            return;
        }
    abort();
}
U hits = 0, prefixes = 0, jobs[3]{};
// mode 0 lifts all three widths, mode 1 fixes i, mode 2 fixes i and w=t-j.
template <int mode>
void lift(U B, U C, U z, int w, int i0, int level = 0, int t0 = 0, int w0 = 0, int i1 = 0) {
    int h = periods[level], step = level ? periods[level - 1] : 1;
    auto &g = stages[level];
    for (int t = t0; t < h; t += step) {
        if (gcd(h, t) != 1)
            continue;
        for (int dw = mode == 2 ? w % h : w0; dw < h; dw += mode == 2 ? h : step) {
            int j = (t + h - dw) % h;
            for (int i = mode == 0 ? i1 : i0 % h; i < h; i += mode == 0 ? step : h) {
                ++g.tries[mode];
                bool good = true;
                for (const auto &test : g.tests)
                    if (!test.possible(B, C, z, j, t, i)) {
                        good = false;
                        break;
                    }
                if (!good)
                    continue;
                ++g.kept[mode];
                if (level + 1 < levels)
                    lift<mode>(B, C, z, w, i0, level + 1, t, dw, i);
                else {
                    printf(
                        "mode=%d B=%llu C=%llu z=%llu fixed_w=%d fixed_i=%d t=%d j=%d i=%d h=%d\n",
                        mode, (unsigned long long)B, (unsigned long long)C, (unsigned long long)z,
                        w, i0, t, j, i, h);
                    fflush(stdout);
                    if (++hits > 1000)
                        exit(3);
                }
            }
        }
    }
}
void progress() {
    fprintf(stderr, "prefixes=%llu hits=%llu CPU=%.3f\n", (unsigned long long)prefixes,
            (unsigned long long)hits, double(clock()) / CLOCKS_PER_SEC);
}
void check(U B, U C) {
    ++prefixes;
    // Modulo 3, B*s*r = (900*A+z)*R+1 is zero exactly when 3 divides B.
    auto enough = [&](U z) { return (z % 3 == 2) == (B % 3 == 0) && I(B) * z > 8100000 * (C + 1); };
    if (enough(100)) {
        ++jobs[0];
        lift<0>(B, C, 100, -1, -1);
    }
    {
        for (int i = 0; i <= 2; i++) {
            for (U z = (i == 0 ? 101 : i == 1 ? 110 : 100); z <= 912; z += 100)
                if (enough(z)) {
                    ++jobs[1];
                    lift<1>(B, C, z, -1, i);
                }
        }
    }
    {
        U F = 1;
        for (int w = 0; w <= 13; w++, F *= 10) {
            U lo = 91 + 9000 * C / F, hi = 911 + 9000 * (C + 1) / F;
            for (int i = 0; i <= w; i++) {
                U base = i == 0 ? 1 : i == 1 ? 10 : 100, step = i >= 3 ? 1000 : 100;
                for (U z = lo + (base + step - lo % step) % step; z <= hi; z += step)
                    if (enough(z)) {
                        ++jobs[2];
                        lift<2>(B, C, z, w, i);
                    }
            }
        }
    }
    if (prefixes % 50000 == 0)
        progress();
}
int main() {
    vector<bool> bad(cap + 1);
    vector<U> ps;
    for (U p = 3; p <= cap; p += 2)
        if (!bad[p]) {
            if (p != 5)
                ps.push_back(p);
            if (p >= 7 && p <= 3000000)
                add(p);
            if (p * p <= cap)
                for (U j = p * p; j <= cap; j += 2 * p)
                    bad[j] = true;
        }
    add(4188901);
    add(39526741);
    for (int l = 0; l < levels; l++)
        fprintf(stderr, "%d:%zu ", periods[l], stages[l].tests.size());
    fprintf(stderr, "\n");
    for (U p : ps) {
        U scale = 10;
        U B = p;
        for (U u = 2; u < 100; u++) {
            if (B > 1000000000000000ULL / p)
                break;
            B *= p;
            if (u == 10)
                scale = 100;
            U C = p * scale + u;
            if (1000 * (C + 1) < B && B <= 1000000 * (C + 1))
                check(B, C);
        }
    }
    progress();
    for (int m = 0; m <= 2; m++) {
        fprintf(stderr, "mode=%d jobs=%llu\n", m, (unsigned long long)jobs[m]);
        for (int i = 0; i < levels; i++)
            fprintf(stderr, "%d tried=%llu kept=%llu\n", periods[i],
                    (unsigned long long)stages[i].tries[m], (unsigned long long)stages[i].kept[m]);
    }
    return hits ? 1 : 0;
}
