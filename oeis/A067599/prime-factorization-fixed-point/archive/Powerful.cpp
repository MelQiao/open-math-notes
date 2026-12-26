// Default: every exponent is >= 2.
// With "one": exactly one exponent is 1, and the last exponent is >= 3.
// A true fixed point must survive every integer interval test and the final
// exact test modulo 10^4. Passing any survivor on to a separate checker would be required.
#include <algorithm>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <tuple>
#include <vector>
using namespace std;
using U = unsigned long long;
using I = __uint128_t;
constexpr U S = 1000000000000ULL, guard = 1000000ULL, mod = 10000;
constexpr U maxRatio = 8000000 * S;
static bool single;

struct Combo {
    U w;
    int q, e, r;
    bool operator<(const Combo &c) const { return w < c.w; }
};
// Index encodes even, divisible by five, and singleton already in prefix.
vector<Combo> ends[8];
constexpr int small[] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31};
constexpr int N = sizeof(small) / sizeof(int);
static U inverseBound[N + 1];
static U cutoff; // table threshold times S
static U queries, largeQueries, candidates, survivors, prefixCount, evenCount, otherCount,
    lastCount;
static U same10, same100, same1000;
static bool trace;
struct Factor {
    int p, e;
    bool operator<(const Factor &g) const { return p < g.p; }
};
vector<Factor> taken;
struct Item {
    U weight;
    Factor f;
    bool operator<(const Item &g) const {
        return tie(weight, f.p, f.e) < tie(g.weight, g.f.p, g.f.e);
    }
};
vector<Item> items, ending;
vector<U> cum;
U place(int n) {
    U t = 10;
    while (t <= U(n))
        t *= 10;
    return t;
}
struct Node {
    int parent, last;
};
struct Entry {
    U key;
    int node;
    bool operator<(const Entry &g) const { return key < g.key; }
};
vector<Node> nodes;
vector<Entry> table;
vector<int> bins; // accelerate lower_bound without changing the result
constexpr U BUCKET = S / 10000;

// w is the product of the selected weights, rounded down at scale S*guard.
void build(int start, int node, I w) {
    table.push_back({U(w / guard), node});
    // Allow different exponents of the same prime here. check() rejects them.
    for (int j = start; j < int(items.size()) && items[j].weight <= cutoff + 1; j++) {
        I y = w * items[j].weight / S;
        if (y / guard > cutoff)
            break;
        int id = nodes.size();
        nodes.push_back({node, j});
        build(j + 1, id, y);
    }
}

void check(int node, int q) {
    auto f = taken;
    while (node) {
        f.push_back(items[nodes[node].last].f);
        node = nodes[node].parent;
    }
    sort(f.begin(), f.end());
    if (q && f.back().p != q)
        return;
    U M = 1, C = 0;
    int prev = 0;
    for (auto [p, e] : f) {
        if (p == prev)
            return;
        prev = p;
        for (int j = 0; j < e; j++)
            M = I(M) * p % mod;
        C = ((I(C) * place(p) + p) * place(e) + e) % mod;
    }
    ++candidates;
    if (single) {
        assert(count_if(f.begin(), f.end(), [](auto t) { return t.e == 1; }) == 1 &&
               f.back().e >= 3);
    }
    if (trace) {
        for (auto [p, e] : f)
            printf("%d^%d ", p, e);
        putchar('\n');
    }
    same10 += M % 10 == C % 10;
    same100 += M % 100 == C % 100;
    same1000 += M % 1000 == C % 1000;
    if (M == C) {
        ++survivors;
        printf("MATCH");
        for (auto [p, e] : f)
            printf(" %d^%d", p, e);
        putchar('\n');
        fflush(stdout);
    }
}

// The true key of a table entry can exceed its stored key by at most one.
void lookup(int end, U lo, U hi, int q) {
    ++queries;
    --lo;
    U b = lo / BUCKET;
    auto it = lower_bound(table.begin() + bins[b], table.begin() + bins[b + 1], Entry{lo, 0});
    for (; it != table.end() && it->key <= hi; ++it)
        if (nodes[it->node].last < end)
            check(it->node, q);
}

// If lo <= floor(S*y) <= hi, divide the enclosing interval by weight/S.
void split(int end, U lo, U hi, int q) {
    if (hi < S)
        return;
    assert(S <= lo && lo <= hi);
    if (hi <= cutoff)
        return lookup(end, lo, hi, q);
    ++largeQueries;
    if (lo <= S)
        check(0, q);
    // If all items through j together are still too small, j cannot
    // be the largest selected index. Overcounting a prime is harmless.
    int first = lower_bound(cum.begin(), cum.end(), lo) - cum.begin();
    for (int j = first; j < end && items[j].weight <= hi; j++) {
        U x = items[j].weight;
        U l = I(lo) * S / x, h = (I(hi + 1) * S - 1) / x;
        taken.push_back(items[j].f);
        split(j, max(l, S), h, q);
        taken.pop_back();
    }
}

// floor(S*a/m) using two six-digit steps to keep intermediates bounded.
U scaled(I a, I m) {
    I r = (a % m) * guard;
    I k = (a / m) * guard + r / m;
    I out = k * guard + (r % m) * guard / m;
    assert(out <= maxRatio);
    return out;
}
void process(I m, I a, bool used) {
    if (m == 1)
        return;
    if (m == a && (!single || (used && taken.back().e >= 3))) {
        printf("SMALL MATCH");
        for (auto [p, e] : taken)
            printf(" %d^%d", p, e);
        putchar('\n');
        ++survivors;
    }
    if (m > a + 1)
        return;
    // y is the suffix product of weights. a/m <= y < (a+1)/m.
    bool even = (m % 2 == 0), five = (m % 5 == 0);
    if (single && even && five)
        return;
    U l = max(S, scaled(a, m)), h = scaled(a + 1, m);
    ++prefixCount;
    if (single) {
        // r = 0 when the singleton occurs in the small prefix. Otherwise
        // consider the final q^e and singleton r together, with r < q.
        for (auto [w, q, e, r] : ends[even + 2 * five + 4 * used]) {
            if (w > h)
                break;
            assert(used == (r == 0));
            ++lastCount;

            taken.push_back({q, e});
            if (r)
                taken.push_back({r, 1});
            U ll = I(l) * S / w, hh = (I(h + 1) * S - 1) / w;
            assert(hh <= 200000 * S);
            split(items.size(), max(ll, S), hh, q);
            if (r)
                taken.pop_back();
            taken.pop_back();
        }
        return;
    }
    if (even && !five) {
        // Includes the largest exponent two. All suffix weights < 200000.
        ++evenCount;
        assert(h <= 200000 * S);
        split(items.size(), l, h, 0);
    } else {
        // Last digit forces the largest exponent to be at least three.
        ++otherCount;
        for (auto [w, f] : ending) {
            if (w > h)
                break;
            if ((f.e % 2 == 0) != even || (f.e % 5 == 0) != five)
                continue;
            ++lastCount;
            taken.push_back(f);
            U ll = I(l) * S / w, hh = (I(h + 1) * S - 1) / w;
            assert(hh <= 200000 * S);
            split(items.size(), max(ll, S), hh, f.p);
            taken.pop_back();
        }
    }
}
// With repeated primes only, the product of the remaining weights is
// at least 1 / inverseBound[i]. A future singleton <= 31 can lower this
// by a factor of <= 31. A singleton > 31 is paired with a larger q^e.
void prefixes(int i, I m, I a, int big, bool used) {
    if (i == N)
        return process(m, a, used);
    prefixes(i + 1, m, a, big, used);
    int p = small[i];
    I M = m * p;
    if (single && !used) {
        I A = (a * place(p) + p) * 10 + 1;
        if (M <= (A + 1) * inverseBound[i + 1]) {
            taken.push_back({p, 1});
            prefixes(i + 1, M, A, big, true);
            taken.pop_back();
        }
    }
    for (int e = 2; e <= (single ? 33 : 26); e++) {
        if (e >= 10 && big >= 2)
            break;
        I A = (a * place(p) + p) * place(e) + e;
        I bound = (A + 1) * inverseBound[i + 1] * (single && !used && i + 1 < N ? 31 : 1);
        // Even if the exponent block grows at 10, the bound for any
        // e' in [e,33] is at most 11 times the current bound.
        if (M > bound * 11 / p)
            break;
        M *= p;
        if (M > bound)
            continue;
        taken.push_back({p, e});
        prefixes(i + 1, M, A, big + (e >= 10), used);
        taken.pop_back();
    }
}

void init() {
    I num = 1, den = 1;
    inverseBound[N] = 1;
    for (int j = N - 1; j >= 0; j--) {
        int p = small[j];
        num *= place(p) * 10;
        den *= p * p;
        inverseBound[j] = (num + den - 1) / den;
    }
    assert(inverseBound[0] < 2500000);
    const int top = 20000000;
    vector<bool> nonprime(top + 1);
    for (int p = 2; p <= top; p++)
        if (!nonprime[p]) {
            if (p <= top / p)
                for (int j = p * p; j <= top; j += p)
                    nonprime[j] = true;
            if (p <= 31)
                continue;
            U t = place(p) * 10;
            I w = I(p) * p * (S / t);
            for (int e = 2; w <= maxRatio; e++, w *= p) {
                assert(e < 10);
                if (w <= 200000 * S)
                    items.push_back({U(w), {p, e}});
                if (!single && e > 2 && w <= 2500000 * S)
                    ending.push_back({U(w), {p, e}});
            }
        }
    if (single) {
        vector<int> primes;
        for (int q = 37; q <= 50000; q += 2)
            if (!nonprime[q]) {
                I w = I(q) * q * q * (S / (place(q) * 10));
                for (int e = 3; w <= I(20000000) * S; e++, w *= q) {
                    assert(e < 10);
                    int cls = (e % 2 == 0) + 2 * (e % 5 == 0);
                    if (w <= maxRatio)
                        ends[cls + 4].push_back({U(w), q, e, 0});
                    // For 4 and 8, 10q+e is 2 modulo 4, so the singleton must be 2.
                    if (e == 4 || e == 8)
                        continue;
                    for (int r : primes) {
                        I v = w * r / (place(r) * 10);
                        assert(v > S && w * r % (place(r) * 10) == 0);
                        if (v <= 200000 * S)
                            ends[cls].push_back({U(v), q, e, r});
                    }
                }
                primes.push_back(q);
            }
        for (auto &list : ends) {
            sort(list.begin(), list.end());
        }
    }
    sort(items.begin(), items.end());
    sort(ending.begin(), ending.end());
    // Rounded-up product of all items up to a given index.
    I y = S;
    for (auto i : items) {
        y = (y * i.weight + S - 1) / S;
        cum.push_back(min(y, I(maxRatio)));
        if (y >= maxRatio)
            break;
    }
    nodes.push_back({-1, -1});
    build(0, 0, I(S) * guard);
    sort(table.begin(), table.end());
    size_t v = 0;
    for (U b = 0; b <= cutoff / BUCKET + 1; b++) {
        while (v < table.size() && table[v].key < b * BUCKET)
            ++v;
        bins.push_back(v);
    }
}
int main(int argc, char **argv) {
    int B = argc > 1 ? atoi(argv[1]) : 125;
    for (int i = 2; i < argc; i++) {
        if (!strcmp(argv[i], "trace"))
            trace = true;
        else if (!strcmp(argv[i], "one"))
            single = true;
        else
            return 2;
    }
    if (B < 50 || B > 160)
        return 2;
    cutoff = U(B) * S;
    init();
    size_t count = ending.size();
    for (const auto &list : ends)
        count += list.size();
    fprintf(stderr, "B=%d items=%zu endings=%zu table=%zu\n", B, items.size(), count, table.size());
    prefixes(0, 1, 0, 0, false);
    if (single)
        fprintf(stderr, "prefixes=%llu last_choices=%llu\n", prefixCount, lastCount);
    else
        fprintf(stderr, "prefixes=%llu even_without_five=%llu other=%llu last_choices=%llu\n",
                prefixCount, evenCount, otherCount, lastCount);
    fprintf(stderr, "large=%llu queries=%llu candidates=%llu\n", largeQueries, queries, candidates);
    fprintf(stderr, "mod10=%llu mod100=%llu mod1000=%llu survivors=%llu\n", same10, same100,
            same1000, survivors);
    return survivors == 0 ? 0 : 1;
}
