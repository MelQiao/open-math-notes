// Search n < 10^L ending in a new prime q, with cofactor n/q > 10^H.
// At L=28 only the new width is tested, and the search can be partitioned.
// Use this with Prefixes to handle cofactors <=10^H separately.
#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <string>
#include <vector>
using namespace std;
using U = unsigned long long;
using I = __uint128_t;
I T[39], N, K;
int L = 27, H = 14, D;
int part = 0, parts = 1;
// Partition at the first prefix with product >= 10000. Modulo-2^64 mixing
// is used only to distribute work, not to discard any prefix.
bool assigned(I m) {
    if (parts == 1)
        return true;
    U z = U(m);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return int((z ^ (z >> 31)) % parts) == part;
}
constexpr int maxSmall = 10000000;
vector<unsigned> ps;
U visits, uniqueNodes, decodes, smallRanges, bigRanges, spans, tried, direct, other, hits;

string dec(I x) { return x < 10 ? to_string(unsigned(x)) : dec(x / 10) + char('0' + int(x % 10)); }
bool prime(U x) {
    if (x < 2 || !(x % 2) || !(x % 5))
        return false;
    for (U p : ps) {
        if (p * p > x)
            break;
        if (x % p == 0)
            return false;
    }
    return true;
}
void hit(I n, U q, int way) {
    ++hits;
    printf("hit n=%s q=%llu m=%s method=%d\n", dec(n).c_str(), q, dec(n / q).c_str(), way);
    fflush(stdout);
}
void parse(I n, I y, I code, int w, U prev, int lo, bool first) {
    // The first suffix block has to be followed by at least one more.
    if (!first && lo < w && w <= D + 1 && code == 10 * y + 1 && y > prev && y >= T[w - 2] &&
        n > K * y && prime(y)) {
        hit(n, U(y), 3);
    }
    for (int k = lo; k <= D && 2 * k + 2 <= w; k++) {
        U p = code / T[w - k];
        if (p <= prev || p < T[k - 1] || y % p || !prime(p))
            continue;
        for (int b = 1; b <= 2 && 2 * k + b + 1 <= w; b++) {
            int j = w - k - b, e = code / T[j] % T[b];
            if (I(e) < T[b - 1] || e > (L == 28 ? 93 : 89))
                continue;
            I x = y / p;
            int left = e - 1;
            for (; left && x % p == 0; --left)
                x /= p;
            if (!left && x > p && x % p)
                parse(n, x, code % T[j], j, p, k, false);
        }
    }
}
// Pad any shorter suffix by zeros so it occupies exactly w digits.
// If m >= 10^w, the prefix interval contains at most one multiple of m.
void shortSuffix(I m, I a, int w, U prev, int k) {
    ++uniqueNodes;
    I x = a * T[w];
    I y = x / m + 1;
    I delta = m * y - x;
    if (delta >= T[w] || delta < T[w - 1])
        return;
    if (L == 28 && delta % 10 != 1)
        return;
    while (delta % 10 == 0) {
        if (y % 10)
            return;
        y /= 10;
        delta /= 10;
        --w;
    }
    if (delta % 10 != 1 || w < 2 * k + 2 || y % 2 == 0 || y % 5 == 0)
        return;
    ++decodes;
    parse(m * y, y, delta, w, prev, k, true);
}
// For each small prime l and e=1,2, index the residues p^e mod l of
// the proposed penultimate primes. One extra row is identically empty.
struct PrimeRows {
    unsigned l, inv[64]{}, power[16]{};
    size_t words = 0;
    vector<U> tab;
    explicit PrimeRows(unsigned x) : l(x) {
        for (unsigned i = 1; i < l; i++)
            for (unsigned j = 1; j < l; j++)
                if (i * j % l == 1)
                    inv[i] = j;
        power[0] = 1;
        for (int j = 1; j < 16; j++)
            power[j] = power[j - 1] * inv[10 % l] % l;
    }
    template <class P> void init(const vector<P> &ps) {
        words = (ps.size() + 63) / 64;
        tab.assign((2 * l + 1) * words, 0);
        for (size_t j = 0; j < ps.size(); j++) {
            unsigned u = ps[j] % l;
            U bit = 1ULL << (j % 64);
            tab[u * words + j / 64] |= bit;
            tab[(l + u * u % l) * words + j / 64] |= bit;
        }
    }
};
constexpr unsigned wheel[] = {3, 7, 11, 13, 17, 19, 23, 29, 31, 37};
constexpr size_t countWheel = size(wheel);
struct Masks {
    vector<PrimeRows> rows;
    Masks() {
        for (auto l : wheel)
            rows.emplace_back(l);
    }
    template <class P> void init(const vector<P> &ps) {
        for (auto &row : rows)
            row.init(ps);
    }
} smallMasks, blockMasks;
U sieved;
struct Range {
    I m, c; // prefix product, constant term of code
    U lo, hi;
    int e, k, d, b;
    void exact(U p, U full, int pad, int way) const {
        int dq = d - pad;
        if (full % T[pad])
            return;
        U q = full / T[pad];
        if (q <= p || q < T[dq - 1] || q >= T[dq])
            return;
        I v = m;
        for (int i = 0; i < e; i++)
            v *= p;
        I code = c + p * T[b];
        if (v > K && v * q == code * T[dq + 1] + q * 10 + 1 && prime(q) && prime(p))
            hit(v * q, q, way);
    }
    // Evaluate the quotient modulo 2^64. The bit pattern uniquely
    // determines the actual quotient, which is below 10^13.
    template <bool sq, bool mixed, bool many, typename It> void loop(It begin, It end) const {
        U y0 = U(c * T[d + 1]), F = T[b + d + 1], Q = T[d], M = U(m);
        auto accept = [&](U r, U inv) {
            U y = (y0 + F * r + 1) * inv;
            if (y < Q)
                exact(r, y, 0, 1);
            if constexpr (many) {
                U u = inv;
                for (int j = 1; j <= d - k; j++) {
                    y += 9 * u;
                    if (y < Q)
                        exact(r, y, j, 1);
                    u *= 10;
                }
            }
        };
        auto denominator = [&](U r) {
            U z = M * r;
            if constexpr (sq)
                z *= r;
            if constexpr (mixed)
                for (int j = 1; j < e; j++)
                    z *= r;
            return z - 10;
        };
        auto inverse = [](U z) {
            U inv = (3 * z) ^ 2; // Five correct bits for every odd z.
            U err = 1 - z * inv;
            for (int j = 0; j < 4; j++) {
                inv *= 1 + err;
                err *= err;
            }
            return inv;
        };
        // The inverse of a product supplies both inverses of its factors.
        // All products are taken modulo 2^64.
        constexpr int group = 8;
        while (end - begin >= group) {
            U tree[2 * group];
            for (int j = 0; j < group; ++j)
                tree[group + j] = denominator(begin[j]);
            for (int j = group - 1; j > 0; --j)
                tree[j] = tree[2 * j] * tree[2 * j + 1];
            tree[1] = inverse(tree[1]);
            for (int j = 1; j < group; ++j) {
                U tmp = tree[2 * j] * tree[j];
                tree[2 * j] = tree[2 * j + 1] * tree[j];
                tree[2 * j + 1] = tmp;
            }
            for (int j = 0; j < group; ++j)
                accept(begin[j], tree[group + j]);
            begin += group;
        }
        for (; begin != end; ++begin)
            accept(*begin, inverse(denominator(*begin)));
    }
    template <typename It> void scan(It begin, It end) const {
        tried += end - begin;

        if (e == 1) {
            if (k == d || L == 28)
                loop<false, false, false>(begin, end);
            else
                loop<false, false, true>(begin, end);
        } else if (e == 2) {
            if (k == d || L == 28)
                loop<true, false, false>(begin, end);
            else
                loop<true, false, true>(begin, end);
        } else if (L == 28)
            loop<false, true, false>(begin, end);
        else
            loop<false, true, true>(begin, end);
    }
    // Since q is a prime above every l in the wheel, the two sides
    // of (m*p^e-10)*q = (c+10^b*p)*10^(d+1)+1 vanish together modulo l.
    template <class P>
    void filtered(const Masks &masks, const vector<P> &ps, size_t first, size_t last) const {
        if (L != 28 || lo <= wheel[countWheel - 1] || e > 2 || last - first < 1024) {
            scan(ps.begin() + first, ps.begin() + last);
            return;
        }
        assert(e >= 1 && b == 1 && d <= 13);
        const U *left[countWheel], *right[countWheel];
        for (size_t j = 0; j < countWheel; j++) {
            const auto &t = masks.rows[j];
            unsigned p = t.l, h = m % p;
            unsigned a = h ? ((e - 1) * p + 10 * t.inv[h] % p) : 2 * p;
            unsigned r = (p - (c % p + t.power[d + 1]) % p) * t.power[1] % p;
            left[j] = t.tab.data() + a * t.words;
            right[j] = t.tab.data() + r * t.words;
        }
        sieved += last - first;
        U temp[256];
        int n = 0;
        for (size_t w = first / 64; w * 64 < last; w++) {
            U bad = 0;
            for (size_t j = 0; j < countWheel; j++)
                bad |= left[j][w] ^ right[j][w];
            U ok = ~bad;
            if (w == first / 64)
                ok &= ~U(0) << (first % 64);
            if (w == last / 64)
                ok &= (1ULL << (last % 64)) - 1;
            while (ok) {
                temp[n++] = ps[w * 64 + countr_zero(ok)];
                ok &= ok - 1;
            }
            if (n >= 192) {
                scan(temp, temp + n);
                n = 0;
            }
        }
        if (n)
            scan(temp, temp + n);
    }
    // If the earlier product is large, count its multiples instead.
    // The first and last blocks r^e, q^1 can be read from their residues.
    void multiples() const {
        ++other;
        I Q = T[d], F = T[d + 1 + b], x = c * T[d + 1], y = x / m, r = x % m;
        I j = (r + lo * F + Q + m - 1) / m;
        I stop = (r + hi * F + 10 * Q - 1) / m;
        if (j > stop)
            return;
        // A multiple must end in 1 without padding, or 0 with it.
        // m is a unit modulo 10, whose inverse is its cube modulo 10.
        U last = m % 10, inv = last * last * last % 10;
        assert(last * inv % 10 == 1);
        for (U tail = (d == k || L == 28); tail <= 1; ++tail) {
            U delta = ((U(r % 10) + tail) * inv + 10 - U(j % 10)) % 10;
            I first = j + delta;
            if (first > stop)
                continue;
            direct += U((stop - first) / 10 + 1);
            for (I a = first, z = m * a - r; a <= stop; a += 10, z += 10 * m) {
                I v = z % F;
                if (v < Q || v >= 10 * Q)
                    continue;
                U w = v;
                int h = 0;
                while (w % 10 == 0)
                    w /= 10, ++h;
                if (w % 10 != 1 || h > d - k)
                    continue;
                U p = z / F;
                U q = w / 10 * T[h];
                if (q % p == 0 || (y + a) % p)
                    continue;
                exact(p, q, h, 2);
            }
        }
    }
};
vector<Range> large;
void dispatch(const Range &r) {
    // q > p >= 3 is prime. Modulo 3, 10 = 1 and q is a unit.
    // For e = 1 the two residue classes of p must not both fail.
    if (r.e == 1 && r.lo > 3) {
        unsigned m3 = r.m % 3, c3 = r.c % 3;
        if (((m3 == 1) != (c3 == 1)) && ((m3 == 2) != (c3 == 0)))
            return;
    }
    U F = T[r.b + 1 + r.d];
    if (r.m > 20 * I(F)) {
        r.multiples();
        return;
    }
    spans += r.hi - r.lo + 1;
    if (r.hi <= maxSmall) {
        ++smallRanges;
        auto l = lower_bound(ps.begin(), ps.end(), r.lo);
        auto t = upper_bound(l, ps.end(), r.hi);
        r.filtered(smallMasks, ps, l - ps.begin(), t - ps.begin());
    } else {
        ++bigRanges;
        large.push_back(r);
    }
}
// A monotone condition on an interval of integers. Find its first true index.
template <class Pred> U first(U a, U b, Pred predicate) {
    while (a < b) {
        U c = (a + b) / 2;
        if (predicate(c))
            b = c;
        else
            a = c + 1;
    }
    return a;
}
void finish(I m, I a, int n, U prev, int k0) {
    // Lower bound on m * r^(e-1) for every r after prev.
    I v = m;
    for (int e = 1; e <= (L == 28 ? 93 : 89); e++) {
        int b = 1 + (e >= 10);
        I mult = T[b + 3] * (a + 1);
        if (v > mult && (e >= 10 || v > mult * 10))
            break;
        if (v <= mult && (e != 1 || m > 100 * a + 100)) {
            for (int k = max(k0, H - 1 - n - b); k <= D && n + 2 * k + b + 1 <= L; k++) {
                int d = min(D, L - n - k - b - 1);
                U rlo = max(U(T[k - 1]), prev + 1), rhi = T[k] - 1;
                I base = a * T[k + b] + e;
                I maxprod = 100 * (base + (T[k] - 1) * T[b]) + 10;
                if (maxprod <= K)
                    continue;
                auto prod = [&](U r) {
                    if (e == 1)
                        return m * r;
                    I y = m;
                    for (int i = 0; i < e && y <= maxprod; ++i)
                        y *= r;
                    return y;
                };
                if (e == 1) {
                    rlo = U(max(I(rlo), max(K / m + 1, (10 * base + 10) / (m - 100) + 1)));
                    if (m > 1000)
                        rhi = U(min(I(rhi), (100 * base + 10) / (m - 1000)));
                    if (rlo > rhi)
                        continue;
                } else {
                    if (prod(rlo) > maxprod || prod(rhi) <= K)
                        continue;
                    rlo = first(rlo, rhi + 1, [&](U r) {
                        I y = prod(r);
                        return y > K && y > 10 * (base + T[b] * r) + 10;
                    });
                    if (rlo > rhi)
                        continue;
                }
                // A feasible prime r must be smaller than q, even when q has d digits.
                auto over = [&](U r) {
                    I y = prod(r), code = base + r * T[b];
                    return y > 100 * code + 10 || (y - 10) * r >= code * T[d + 1];
                };
                if (over(rlo))
                    continue;
                if (over(rhi))
                    rhi = first(rlo + 1, rhi, over) - 1;
                dispatch({m, base, rlo, rhi, e, k, d, b});
            }
        }
        v *= prev + 1;
    }
}
void report();
void visit(I m, I a, int n, size_t start, U prev, int k) {
    if (++visits % 5000000000ULL == 0)
        report();
    if (m >= T[L - n]) {
        if (m >= 10000 || assigned(m))
            shortSuffix(m, a, L - n, prev, k);
        return;
    }
    if (m >= 10000 || assigned(m))
        finish(m, a, n, prev, k);
    for (size_t i = start; i < ps.size(); ++i) {
        const U p = ps[i];
        if (p >= T[k])
            while (p >= T[k])
                ++k;
        if (n + 3 * k + 3 > L || m * p * p * p >= N)
            break;
        if (m <= 1000 * a + 100 && m * p * p * p * p >= N)
            break;
        if (L == 28 && m <= 1000 * a + 100 && m * p >= (a + 1) * T[2 * ((L - n) / (k + 1))])
            break;
        I y = m * p;
        for (int e = 1; e <= (L == 28 ? 93 : 89); e++) {
            if (y * p * p >= N)
                break;
            int b = 1 + (e >= 10);
            if (n + 3 * k + b + 2 > L)
                break;
            I c = (a * T[k] + p) * T[b] + e;
            int w = n + k + b;
            I cap = (c + 1) * T[2 * ((L - w) / (k + 1))];
            if (y < cap &&
                (L < 28 ||
                 ((y > 100 * c + 100 || y * p < cap) && y * p * p < (c + 1) * T[L - w])) &&
                (m >= 10000 || y < 10000 || assigned(y)))
                visit(y, c, w, i + 1, p, k);
            y *= p;
        }
    }
}
void segment() {
    if (large.empty())
        return;
    sort(large.begin(), large.end(), [](auto &x, auto &y) { return x.lo < y.lo; });
    U top = 0;
    for (const auto &r : large)
        top = max(top, r.hi);
    U s = 1 << 20;
    vector<unsigned char> mark(s);
    vector<U> block;
    bool filter = false;
    for (U a = large.front().lo | 1; a <= top; a += 2 * s) {
        if ((a - (large.front().lo | 1)) % (2 * s * 4096) == 0)
            report();
        fill(mark.begin(), mark.end(), 0);
        U b = min(a + 2 * s - 2, top);
        for (U p : ps) {
            if (p * p > b)
                break;
            U j = max(p, (a + p - 1) / p) | 1;
            for (U i = (j * p - a) / 2; i < s; i += p)
                mark[i] = 1;
        }
        for (U i = (max<U>(5, (a + 4) / 5) | 1) * 5; i <= b; i += 10)
            mark[(i - a) / 2] = 1;
        block.clear();
        for (U p = a; p <= b; p += 2)
            if (!mark[(p - a) / 2])
                block.push_back(p);
        filter = L == 28 && a < 1000000000;
        if (filter)
            blockMasks.init(block);
        for (auto &r : large) {
            if (r.lo > b)
                break;
            if (r.hi < a)
                continue;
            auto x = lower_bound(block.begin(), block.end(), r.lo);
            auto y = upper_bound(x, block.end(), r.hi);
            if (filter)
                r.filtered(blockMasks, block, x - block.begin(), y - block.begin());
            else
                r.scan(x, y);
        }
    }
}
void report() {
    fprintf(stderr,
            "L=%d H=%d visited=%llu unique=%llu decoded=%llu small=%llu large=%llu spans=%llu "
            "tried=%llu other=%llu direct=%llu hits=%llu CPU=%.2f\n",
            L, H, visits, uniqueNodes, decodes, smallRanges, bigRanges, spans, tried, other, direct,
            hits, double(clock()) / CLOCKS_PER_SEC);
}
int main(int argc, char **argv) {
    if (argc > 1)
        L = atoi(argv[1]);
    if (argc > 2)
        H = atoi(argv[2]);
    D = L - H;
    if (argc == 5 && L == 28) {
        part = atoi(argv[3]);
        parts = atoi(argv[4]);
    } else if (argc > 3)
        return 2;
    if (L < 4 || L > 28 || H < 2 || H > (L == 28 ? 15 : 14) || D < 1 || D > 13 || part < 0 ||
        parts <= part)
        return 2;
    T[0] = 1;
    for (int i = 1; i <= 38; ++i)
        T[i] = T[i - 1] * 10;
    N = T[L];
    K = T[H];
    vector<bool> composite(maxSmall + 1);
    for (U i = 3; i <= maxSmall; i += 2)
        if (!composite[i]) {
            if (i != 5)
                ps.push_back(i);
            if (i <= maxSmall / i)
                for (U j = i * i; j <= maxSmall; j += 2 * i)
                    composite[j] = true;
        }
    if (L == 28)
        fprintf(stderr, "exactly 28 digits, partition %d of %d\n", part, parts);
    if (L == 28)
        smallMasks.init(ps);
    visit(1, 0, 0, 0, 1, 1);
    report();
    segment();
    report();
    if (L == 28)
        fprintf(stderr, "sieve-input=%llu\n", sieved);
    fprintf(stderr, "Search finished.\n");
    return int(hits > 0);
}
