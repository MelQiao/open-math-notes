// Search for the first digit count d such that 10*A*10^d = -1 mod m-10.
// All the other d on the same prefix are independently enumerated by verify.py.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <numeric>
#include <vector>
using namespace std;
using U = unsigned long long;
using I = __uint128_t;
U limit = 100000000000000ULL;
int digits = 200000;
U smallEnd, eligible, tested, filtered, hit, work;
vector<int> primes;
struct Prefix {
    U m, a;
};
vector<Prefix> high;
U place(U n) {
    U t = 10;
    while (t <= n)
        t *= 10;
    return t;
}
// Intentional unsigned wraparound gives arithmetic modulo 2^64.
struct Mont {
    U b, inv, ten;
    Mont(U b) : b(b), inv(b) {
        for (int k = 0; k < 5; k++)
            inv *= 2 - inv * b;
        assert(inv * b == 1);
        ten = I(10) * (I(1) << 64) % b;
    }
    // a*c / 2^64 mod b. The correction only affects the high word.
    U mul(U a, U c) const {
        I z = I(a) * c;
        U k = U(z) * inv;
        U w = U(z >> 64) - U((I(k) * b) >> 64);
        return w >> 63 ? w + b : w;
    }
    U power(int d) const {
        if (d == 1)
            return ten;
        U t = power(d / 2);
        t = mul(t, t);
        return d & 1 ? mul(t, ten) : t;
    }
};
// For a small prime divisor p of b, all possible d lie in a single
// residue class modulo ord_p(10). A table entry 0 means no such class.
struct Rule {
    U p;
    int period;
    array<int, 300> first{};
};
vector<Rule> rules;
void prepare() {
    for (int p : primes) {
        if (p > 293)
            break;
        if (p <= 5)
            continue;
        Rule r;
        r.p = p;
        int t = 10 % p;
        r.period = 1;
        while (t != 1) {
            t = t * 10 % p;
            ++r.period;
        }
        t = 100 % p;
        for (int d = 1; d <= r.period; ++d) {
            for (int i = 1; i < p; ++i)
                if ((i * t + 1) % p == 0)
                    r.first[i] = d;
            t = t * 10 % p;
        }
        rules.push_back(r);
    }
    sort(rules.begin(), rules.end(), [](auto &a, auto &b) { return a.period > b.period; });
}
void status();
void test(U m, U a, U p) {
    if (m <= 10 * a + 10 || m > 100 * a + 10)
        return;
    if ((++eligible) % 100000000 == 0)
        status();
    U b = m - 10;
    if (gcd(b, a) != 1 || (b % 3 == 0 && (a + 1) % 3) || (b % 9 == 0 && (a + 1) % 9))
        return;
    ++tested;
    int r = 1, s = 1;
    for (auto &rule : rules) {
        if (b % rule.p)
            continue;
        int d = rule.first[a % rule.p];
        if (!d)
            return;
        r = d;
        s = rule.period;
        break;
    }
    if (r > digits)
        return;
    ++filtered;
    const Mont mod(b);
    int n = (digits - r) / s + 1;
    constexpr int lanes = 4;
    // Any positive multiple of lanes works, even for n < lanes.
    int w = max(lanes, int(0.9 * sqrt(n)) / lanes * lanes);
    work += w + (n + w - 1) / w;
    // Store, for each hash value, a list of all baby steps.
    // Newest entry first gives the smallest possible digit count.
    constexpr int cap = 8192;
    static U key[1024];
    static unsigned short nextStep[1024];
    static unsigned short head[cap];
    static_assert(lanes == 4);
    auto hash = [](U x) { return (x * 11400714819323198485ull) >> (64 - 13); };
    fill(head, head + cap, 0);
    const U step = mod.power(s);
    const U step2 = mod.mul(step, step), step4 = mod.mul(step2, step2);
    U y[lanes] = {b - 1, 0, 0, 0};
    y[1] = mod.mul(y[0], step);
    y[2] = mod.mul(y[0], step2);
    y[3] = mod.mul(y[1], step2);
    for (int j = 0; j < w; j += lanes) {
        for (int k = 0; k < lanes; ++k) {
            int a = j + k + 1;
            U t = hash(y[k]);
            key[a] = y[k];
            nextStep[a] = head[t];
            head[t] = a;
            y[k] = mod.mul(y[k], step4);
        }
    }
    // y[0] = -10^(s*w). Convert its negation into Montgomery form.
    U jump = I(b - y[0]) * (I(1) << 64) % b;
    U jump2 = mod.mul(jump, jump), jump4 = mod.mul(jump2, jump2);
    U x[lanes];
    x[0] = mod.mul(10 * a, mod.power(r + s * (w - 1)));
    x[1] = mod.mul(x[0], jump);
    x[2] = mod.mul(x[0], jump2);
    x[3] = mod.mul(x[1], jump2);
    for (int g = 0; g * w < n; g += lanes) {
        for (int k = 0; k < lanes; k++) {
            int i = g + k;
            // Check 10*A*10^(r+s*((i+1)*w-1)) against every -10^(s*j).
            for (int a1 = head[hash(x[k])]; a1; a1 = nextStep[a1]) {
                if (key[a1] != x[k])
                    continue;
                int d = r + s * ((i + 1) * w - a1);
                if (d <= digits) {
                    printf("%llu %llu %llu %d\n", m, a, p, d);
                    fflush(stdout);
                    ++hit;
                }
                return;
            }
            x[k] = mod.mul(x[k], jump4);
        }
    }
}
// Enumerate all prefixes with no prime above floor(sqrt(limit)).
void visit(U m, U a, size_t start) {
    U remaining = limit / m;
    if (remaining < 3 || m * remaining <= 100 * a)
        return;
    if (remaining > smallEnd && m > 100 * a + 100)
        high.push_back({m, a});
    for (size_t i = start; i < primes.size() && U(primes[i]) <= remaining; i++) {
        U p = primes[i];
        if (p > remaining / p && m <= 100 * a)
            break;
        if (p == 5)
            continue;
        I z = I(a) * place(p) + p;
        for (U e = 1, y = m * p;; e++, y *= p) {
            I code = z * place(e) + e;
            if (code > limit / 10)
                break;
            test(y, U(code), p);
            if (p > limit / y)
                break;
            visit(y, U(code), i + 1);
        }
    }
}
void large() {
    // p > sqrt(limit) is necessarily the last prefix prime, with exponent 1.
    // If the predecessor prefix is M,C, then M > 100*C+100.
    sort(high.begin(), high.end(), [](auto x, auto y) { return x.m < y.m; });
    if (high.empty())
        return;
    U top = limit / high.front().m;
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
            U t = place(p);
            for (auto [m, a] : high) {
                if (m * p > limit)
                    break;
                test(m * p, (a * t + p) * 10 + 1, p);
            }
        }
    }
}
void status() {
    fprintf(stderr,
            "eligible=%llu tested=%llu filtered=%llu work=%llu hit=%llu high=%zu CPU=%.1f\n",
            eligible, tested, filtered, work, hit, high.size(), double(clock()) / CLOCKS_PER_SEC);
}
int main(int argc, char **argv) {
    if (argc > 1)
        limit = strtoull(argv[1], nullptr, 0);
    if (argc > 2)
        digits = atoi(argv[2]);
    if (argc > 3 || limit < 1000000 || limit > 1000000000000000ULL || digits < 1 || digits > 1000000)
        return 2;
    smallEnd = (U)sqrt(limit);
    assert(smallEnd * smallEnd <= limit && (smallEnd + 1) * (smallEnd + 1) > limit);
    vector<bool> composite(smallEnd + 1);
    for (U p = 3; p <= smallEnd; p += 2)
        if (!composite[p]) {
            primes.push_back(p);
            if (p <= smallEnd / p)
                for (U j = p * p; j <= smallEnd; j += 2 * p)
                    composite[j] = true;
        }
    prepare();
    visit(1, 0, 0);
    status();
    large();
    status();
}
