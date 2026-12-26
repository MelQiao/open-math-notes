// Test whether (M+100)^2 - 4 M^2 A / 10^i is a rational square.
// SplitChoice.lean supplies the finite range of i in the exceptional case.
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <gmp.h>
#include <utility>
#include <vector>
using namespace std;
using U = unsigned long long;
using I = __uint128_t;
U limit, smallEnd, eligible, exact, hits;
vector<int> primes;
vector<pair<U, U>> high;

U place(U n) {
    U t = 10;
    while (n >= t)
        t *= 10;
    return t;
}

// If p does not divide M+100, divide the discriminant by (M+100)^2 modulo p.
struct Table {
    unsigned p;
    unsigned inv[200]{};
    U mask[200]{}, zero[200]{};
    Table(unsigned l) : p(l) {
        bool square[200]{};
        for (unsigned a = 0; a < p; a++)
            square[(a * a) % p] = true;
        for (unsigned a = 1; a < p; a++)
            for (unsigned b = 1; b < p; b++)
                if (a * b % p == 1)
                    inv[a] = b * b % p;
        for (unsigned i = 0, k = 1; i < 64; i++, k = k * 10 % p) {
            unsigned z = i % 2 ? 10 : 1;
            for (unsigned t = 0; t < p; t++) {
                if (square[z * (p + k - t) % p])
                    mask[t] |= 1ULL << i;
                if (square[z * (p - t) % p])
                    zero[t] |= 1ULL << i;
            }
        }
    }
    U keep(U m, U a) const {
        unsigned u = m % p;
        unsigned h = (u + 100) % p;
        unsigned f = (4 * u * u * (a % p)) % p;
        return h ? mask[f * inv[h] % p] : zero[f];
    }
};
vector<Table> tables;

bool check(U m, U a, unsigned i) {
    mpz_t x, y;
    mpz_inits(x, y, nullptr);
    mpz_ui_pow_ui(x, 10, i);
    mpz_mul_ui(x, x, m + 100);
    mpz_mul_ui(x, x, m + 100);
    mpz_set_ui(y, m);
    mpz_mul_ui(y, y, m);
    mpz_mul_ui(y, y, 4 * a);
    mpz_sub(x, x, y);
    if (i % 2)
        mpz_mul_ui(x, x, 10);
    bool ok = mpz_sgn(x) >= 0 && mpz_perfect_square_p(x);
    mpz_clears(x, y, nullptr);
    return ok;
}

U roots(U m, U a) {
    int d = 1;
    for (U v = m; v >= 10; v /= 10)
        d++;
    assert(4 <= d && d <= 16);
    U cur = (1ULL << (4 * d - 4)) - (1ULL << (d - 4));
    for (const auto &t : tables) {
        cur &= t.keep(m, a);
        if (!cur)
            return 0;
    }
    U ok = 0;
    while (cur) {
        unsigned i = __builtin_ctzll(cur);
        exact++;
        if (check(m, a, i))
            ok |= 1ULL << i;
        cur &= cur - 1;
    }
    return ok;
}

void status() {
    fprintf(stderr, "eligible=%llu exact=%llu hits=%llu high=%zu CPU=%.2f\n", eligible, exact, hits,
            high.size(), double(clock()) / CLOCKS_PER_SEC);
}
void test(U m, I code) {
    if (m <= 100 * code + 100 || code < 21 || m > 10000 * code + 1110)
        return;
    U a = U(code);
    if (++eligible % 100000000 == 0)
        status();
    U z = roots(m, a);
    while (z) {
        hits++;
        printf("%llu %llu %d\n", m, a, __builtin_ctzll(z));
        fflush(stdout);
        z &= z - 1;
    }
}

// All primes in this part are at most floor(sqrt(limit)).
void visit(U m, U a, size_t start) {
    U remaining = limit / m;
    if (remaining < 3 || I(a) * 10000 >= limit)
        return;
    bool single = m > 1000 * (a + 1);
    if (remaining > smallEnd && single)
        high.push_back({m, a});
    for (size_t i = start; i < primes.size() && U(primes[i]) <= remaining; i++) {
        U p = primes[i];
        if (p > remaining / p && !single)
            break;
        if (p == 5)
            continue;
        I z = I(a) * place(p) + p;
        for (U e = 1, y = m * p;; e++, y *= p) {
            I code = z * place(e) + e;
            if (100 * code >= limit)
                break;
            test(y, code);
            if (p > limit / y)
                break;
            visit(y, U(code), i + 1);
        }
    }
}

// A larger prime is the last one and occurs exactly once.
void large() {
    sort(high.begin(), high.end());
    if (high.empty())
        return;
    U top = limit / high.front().first;
    constexpr U len = 1 << 16;
    bool mark[len];
    for (U lo = (smallEnd + 1) | 1; lo <= top; lo += 2 * len) {
        fill(mark, mark + len, false);
        for (U p : primes) {
            if (p * p >= lo + 2 * len)
                break;
            U a = max(p, (lo + p - 1) / p) | 1;
            for (U i = (a * p - lo) / 2; i < len; i += p)
                mark[i] = true;
        }
        for (U j = 0; j < len; j++) {
            U p = lo + 2 * j;
            if (p > top)
                break;
            if (mark[j])
                continue;
            U t = place(p), stop = limit / p;
            for (auto [m, a] : high) {
                if (m > stop)
                    break;
                test(m * p, (I(a) * t + p) * 10 + 1);
            }
        }
    }
}

int main(int argc, char **argv) {
    static_assert(sizeof(unsigned long) >= 8);
    limit = argc > 1 ? strtoull(argv[1], nullptr, 10) : 1000000000000000ULL;
    if (argc > 2 || limit < 1000000 || limit > 10000000000000000ULL)
        return 2;
    smallEnd = U(sqrt(limit));
    assert(smallEnd * smallEnd <= limit && (smallEnd + 1) * (smallEnd + 1) > limit);
    vector<bool> composite(smallEnd + 1);
    for (U p = 3; p <= smallEnd; p += 2) {
        if (composite[p])
            continue;
        primes.push_back(p);
        if (p < 200 && p != 5)
            tables.emplace_back(p);
        if (p <= smallEnd / p)
            for (U j = p * p; j <= smallEnd; j += 2 * p)
                composite[j] = true;
    }
    // Arithmetic controls, not OEIS prefixes.
    if (!(roots(13221, 24) & (1ULL << 2)) || !(roots(21903, 110) & (1ULL << 5)))
        return 3;
    exact = 0;
    visit(1, 0, 0);
    status();
    large();
    status();
    return hits ? 1 : 0;
}
