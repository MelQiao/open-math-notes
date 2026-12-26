// For n = p*r^2*q, list every progression of admissible lengths of q.
// A last column f>0 rules out the entire progression by a fixed proper divisor.
// Keep assertions enabled: order bounds and factorizations are checked at run time.
#ifdef NDEBUG
#error "Compile with assertions enabled"
#endif
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <ctime>
#include <numeric>
#include <string_view>
#include <utility>
#include <vector>

using U = unsigned long long;
using W = __uint128_t;
using namespace std;
static_assert(sizeof(U) == 8);
constexpr U bound = 200000;
constexpr U limit = 100000000000000ULL;
vector<U> primes;
struct Test {
    U f, order;
    vector<unsigned> powers;
};
vector<Test> tests;

void init() {
    vector<bool> prime(bound + 1, true);
    for (U p = 2; p <= bound; p++)
        if (prime[p]) {
            primes.push_back(p);
            for (U t = p * p; t <= bound; t += p)
                prime[t] = false;
            if (p == 2 || p == 5 || p > 10000)
                continue;
            Test t{p, 0, {1}};
            for (U a = 10 % p; a != 1; a = a * 10 % p)
                t.powers.push_back(a);
            t.order = t.powers.size();
            tests.push_back(std::move(t));
        }
}

struct Mod {
    U b, inverse, one, ten;
    explicit Mod(U n) : b(n), inverse(b) {
        assert(b > 1 && b % 2 && b < (U(1) << 63));
        // Unsigned wraparound computes the inverse modulo 2^64.
        for (int i = 0; i < 5; i++)
            inverse *= 2 - b * inverse;
        assert(inverse * b == 1);
        one = encode(1);
        ten = encode(10);
    }
    U encode(U x) const { return (W(x) << 64) % b; }
    U mul(U x, U y) const {
        W z = W(x) * y;
        U t = U(z) * inverse;
        U r = U(z >> 64) - U((W(t) * b) >> 64);
        return r >> 63 ? r + b : r;
    }
    U power(U x, U e) const {
        U a = one;
        while (e) {
            if (e & 1)
                a = mul(a, x);
            x = mul(x, x);
            e >>= 1;
        }
        return a;
    }
};

// Fast hints only. We need a multiple H of the order and a coprime
// decomposition of H. Neither result depends on a primality oracle.
bool probablyPrime(const Mod &m) {
    U n = m.b, t = n - 1;
    int s = 0;
    while (t % 2 == 0) {
        t >>= 1;
        ++s;
    }
    for (U a : {2, 3, 5, 7, 11, 13, 17}) {
        if (a >= n)
            continue;
        U x = m.power(m.encode(a), t);
        if (x == m.one || x == n - m.one)
            continue;
        for (int j = 1; j < s && x != n - m.one; ++j)
            x = m.mul(x, x);
        if (x != n - m.one)
            return false;
    }
    return true;
}
U trial(U n) {
    for (U d = 2; d * d <= n; d += (d == 2 ? 1 : 2))
        if (n % d == 0)
            return d;
    return n;
}
U rho(const Mod &m) {
    U n = m.b;
    for (U c = 1; c <= 4; c++) {
        const U a = m.encode(c);
        auto step = [&](U y) {
            U z = m.mul(y, y) + a;
            return z >= n ? z - n : z;
        };
        U y = m.ten;
        for (int len = 1; len <= 16384; len *= 2) {
            U x = y;
            for (int k = 0; k < len; k++)
                y = step(y);
            bool retry = false;
            for (int j = 0; j < len; j += 64) {
                U u = y, p = m.one;
                int kmax = min(len - j, 64);
                for (int k = 0; k < kmax; k++) {
                    y = step(y);
                    p = m.mul(p, x >= y ? x - y : y - x);
                }
                U g = gcd(p, n);
                if (g == 1)
                    continue;
                if (g < n)
                    return g;
                for (int k = 0; k < kmax; k++) {
                    u = step(u);
                    g = gcd(x >= u ? x - u : u - x, n);
                    if (1 < g && g < n)
                        return g;
                }
                retry = true;
                break;
            }
            if (retry)
                break;
        }
    }
    return trial(n);
}

void split(U n, vector<U> &v) {
    if (n <= 1)
        return;
    const Mod m(n);
    if (probablyPrime(m)) {
        v.push_back(n);
        return;
    }
    U g = rho(m);
    assert(1 < g && g < n && n % g == 0);
    split(g, v);
    split(n / g, v);
}
vector<U> factor(U n, bool slow = false) {
    vector<U> v;
    for (U p : primes) {
        if (p > 293 || (p > 2 && p * p > n))
            break;
        while (n % p == 0) {
            v.push_back(p);
            n /= p;
        }
    }
    if (slow) {
        while (n > 1) {
            U g = trial(n);
            v.push_back(g);
            n /= g;
        }
    } else
        split(n, v);
    sort(v.begin(), v.end());
    return v;
}
U periodBound(const Mod &m, bool slow = false) {
    U h = m.b, last = 0;
    for (U p : factor(m.b, slow))
        if (last != p) {
            h = h / p * (p - 1);
            last = p;
        }
    if (m.power(m.ten, h) != m.one) {
        assert(!slow);
        return periodBound(m, true);
    }
    return h;
}
vector<U> groups(U h, bool slow = false) {
    vector<U> v;
    U last = 0;
    for (U p : factor(h, slow)) {
        if (p == last)
            v.back() *= p;
        else
            v.push_back(p);
        last = p;
    }
    U n = 1;
    for (U g : v) {
        if (gcd(g, n) != 1) {
            assert(!slow);
            return groups(h, true);
        }
        assert(g > 1 && g <= h / n);
        n *= g;
    }
    assert(n == h);
    sort(v.begin(), v.end());
    return v;
}

U work = 0;
struct Log {
    U first = 0, period = 0;
};
// Given a^g=1, find the order z of a and the least positive i with a^i*y=1.
// In each disjoint window (jw-w,jw] look up a^(jw) and a^(jw)*y.
Log component(const Mod &m, U a, U y, U g) {
    if (a == m.one)
        return y == m.one ? Log{1, 1} : Log{};
    if (g <= 32) {
        U x = m.one, d = 0;
        for (U j = 1; j <= g; j++) {
            x = m.mul(x, a);
            if (m.mul(x, y) == m.one)
                d = j;
            if (x == m.one)
                return d ? Log{d, j} : Log{};
        }
        assert(false);
    }
    U w = U(sqrt(double(g))) + 1;
    assert(w * w >= g && w < (1u << 24));
    int bits = 1;
    while ((1ULL << bits) < w * 2)
        bits++;
    U size = 1ULL << bits;
    static vector<U> table;
    table.assign(size, 0);
    auto hash = [&](U x) { return (x * 11400714819323198485ULL) >> (64 - bits); };
    U step = m.one;
    for (U i = 0; i < w; i++) {
        if (i && step == m.one) {
            U x = m.one;
            for (U j = 1; j <= i; j++) {
                x = m.mul(x, a);
                if (m.mul(x, y) == m.one)
                    return {j, i};
            }
            return {};
        }
        U k = hash(step);
        while (table[k])
            k = (k + 1) & (size - 1);
        table[k] = (step << 24) | (i + 1);
        step = m.mul(step, a);
    }
    // A tag collision is resolved by exact re-exponentiation.
    auto lookup = [&](U x, U top) -> U {
        for (U k = hash(x); table[k]; k = (k + 1) & (size - 1)) {
            U tag = table[k];
            if ((tag >> 24) != ((x << 24) >> 24))
                continue;
            U i = (tag & 0xffffff) - 1;
            if (m.power(a, i) == x)
                return top - i;
        }
        return 0;
    };
    U x = m.one, d = 0;
    for (U j = 1; (j - 1) * w < g; j++) {
        x = m.mul(x, step);
        if (!d)
            d = lookup(m.mul(x, y), j * w);
        U z = lookup(x, j * w);
        if (z) {
            work += w + j;
            assert(z <= g && g % z == 0 && d <= z);
            return d ? Log{d, z} : Log{};
        }
    }
    assert(false);
}

U inverseMod(U a, U n) {
    __int128 x = 1, y = 0;
    U b = n;
    while (b) {
        U q = a / b;
        U r = a % b;
        a = b;
        b = r;
        __int128 v = x - __int128(q) * y;
        x = y;
        y = v;
    }
    assert(a == 1);
    return (x % n + n) % n;
}
Log solve(U b, U c) {
    assert(b < limit && b > 1 && c < b && gcd(b, 10ULL) == 1);
    if (gcd(b, c) > 1 || (c + 1) % gcd(b, 9ULL) != 0)
        return {};
    Mod m(b);
    U h = periodBound(m);
    U y = m.encode(b - c);
    if (m.power(y, h) != m.one)
        return {};
    U d = 0, l = 1;
    // The exponents h/g have gcd one. The equations in these
    // projections are therefore equivalent to the original equation.
    for (U g : groups(h)) {
        U a = m.power(m.ten, h / g), t = m.power(y, h / g);
        auto [r, z] = component(m, a, t, g);
        if (!r)
            return {};
        assert(g % z == 0 && r <= z && m.power(a, z) == m.one && m.mul(m.power(a, r), t) == m.one);
        if (z == 1)
            continue;
        U k = W((r + z - d % z) % z) * inverseMod(l % z, z) % z;
        d += k * l;
        l *= z;
        assert(d < l && h % l == 0 && d % z == r % z);
    }
    if (d == 0)
        d = l;
    if (h == 1 && y != m.one)
        return {};
    assert(m.power(m.ten, l) == m.one && m.mul(m.power(m.ten, d), y) == m.one);
    return {d, l};
}

U obstruction(U b, U c, Log a) {
    auto [d, h] = a;
    if (d < 5)
        return 0;
    for (const auto &test : tests) {
        U f = test.f;
        if (h % test.order || (c % f * test.powers[d % test.order] + 1) % f)
            continue;
        // If f divides b, lifting to b*f is essential. Check it for all f.
        assert(W(b) * f < (W(1) << 63));
        Mod m(b * f);
        if (m.power(m.ten, h) == m.one && m.mul(c, m.power(m.ten, d)) == m.b - 1)
            return f;
    }
    return 0;
}

// For each family without a single common divisor in the sieve, output
// either a surviving index i, or a period -k followed by k proper divisors.
void sift() {
    U p, r, d, h, f, covered = 0, remaining = 0, worst = 0;
    while (scanf("%llu%llu%llu%llu%llu", &p, &r, &d, &h, &f) == 5) {
        if (f)
            continue;
        assert(3 <= p && p < r && r <= bound && 6 < d && d <= h && h < limit);
        U b = p * r * r - 10, R = 10;
        while (R <= r)
            R *= 10;
        U c = 10 * ((10 * p + 1) * 10 * R + 10 * r + 2);
        U i = 0;
        while (i < 256 && obstruction(b, c, {d + h * i, 0}))
            ++i;
        if (i < 256) {
            ++remaining;
            worst = max(worst, i);
            printf("%llu %llu %llu\n", p, r, i);
            continue;
        }
        vector<U> cert;
        for (U k = 2; k <= 2520; ++k) {
            if (2520 % k)
                continue;
            cert.clear();
            for (U j = 0; j < k; ++j) {
                U a = obstruction(b, c, {d + h * j, k * h});
                if (!a)
                    break;
                cert.push_back(a);
            }
            if (cert.size() == k)
                break;
            cert.clear();
        }
        assert(!cert.empty());
        ++covered;
        printf("%llu %llu -%zu", p, r, cert.size());
        for (U a : cert)
            printf(" %llu", a);
        printf("\n");
    }
    assert(feof(stdin) && !ferror(stdin) && fflush(stdout) == 0 && !ferror(stdout));
    fprintf(stderr, "periodic=%llu retained=%llu max_index=%llu\n", covered, remaining, worst);
}

int main(int argc, char **argv) {
    init();
    if (argc == 2 && string_view(argv[1]) == "--sift") {
        sift();
        return 0;
    }
    if (argc != 1) {
        fprintf(stderr, "Usage: %s [--sift]\n", argv[0]);
        return 2;
    }
    U prefixes = 0, integral = 0, discarded = 0, lo = limit, live = limit;
    auto report = [&] {
        fprintf(stderr,
                "prefixes=%llu integral=%llu discarded=%llu first=%llu live_first=%llu work=%llu "
                "CPU=%.2f\n",
                prefixes, integral, discarded, lo, live, work, double(clock()) / CLOCKS_PER_SEC);
    };
    for (U r : primes) {
        if (r < 7)
            continue;
        U R = 10;
        while (R <= r)
            R *= 10;
        for (U p : primes) {
            if (p >= r)
                break;
            if (p == 2 || p == 5)
                continue;
            U b = p * r * r - 10, c = 10 * ((10 * p + 1) * 10 * R + 10 * r + 2);
            if (b <= c || b > 10 * c)
                continue;
            assert(b < limit - 10);
            if (++prefixes % 250000 == 0)
                report();
            Log a = solve(b, c);
            if (!a.first)
                continue;
            ++integral;
            U f = obstruction(b, c, a);
            if (f)
                ++discarded;
            else
                live = min(live, a.first);
            lo = min(lo, a.first);
            printf("%llu %llu %llu %llu %llu\n", p, r, a.first, a.period, f);
        }
    }
    assert(!ferror(stdout) && fflush(stdout) == 0);
    report();
}
