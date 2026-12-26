// Two primes to the first power and either two or three repeated odd primes
// before the largest prime q with exponent two. See PairSquare.md.
#ifdef NDEBUG
#error "Assertions are required"
#endif
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <numeric>
#include <vector>
using namespace std;
using U = unsigned long long;
using I = unsigned __int128;
using Z = __int128;
U limit;
vector<bool> prime;
vector<unsigned> primes, group[12];
U cores, heads, placed, widths, lifts, parsed, hits;

U place(U n) {
    U v = 10;
    while (v <= n)
        v *= 10;
    return v;
}
void report(U a, U p) {
    fprintf(stderr,
            "a=%llu p=%llu cores=%llu heads=%llu placed=%llu widths=%llu lifts=%llu parsed=%llu "
            "hits=%llu CPU=%.3f\n",
            a, p, cores, heads, placed, widths, lifts, parsed, hits,
            double(clock()) / CLOCKS_PER_SEC);
}
U root(I n) {
    U x = sqrt(double(n));
    while (I(x) * x > n)
        --x;
    while (I(x + 1) * (x + 1) <= n)
        ++x;
    return x;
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

struct Cell {
    I low, high, prefix;
    U U0, U1, V0, V1, X, Y, T, inner;
    void test(I word, I product, U q) const {
        U v = word % Y;
        if (v < V0 || v > V1 || v >= q)
            return;
        word /= Y;
        if (word % T != inner)
            return;
        word /= T;
        U u = word % X;
        if (u < U0 || u > U1 || u >= v || word / X != prefix || !prime[u] || !prime[v])
            return;
        ++parsed;
        if (product != I(u) * v)
            return;
        ++hits;
        printf("MATCH %llu %llu %llu\n", u, v, q);
        fflush(stdout);
    }
};
struct Tail {
    U D, C, g, mod, ext, leading;
    vector<Cell> cells;
    void init(U a, I scale, I end) {
        cells.clear();
        // Move a few fixed decimal digits from the suffix into the search word
        // when necessary to keep the modulus within 64 bits.
        I base = 10 * scale, tail = scale + end;
        assert(tail < base && base <= I(600) * 10000000000000000000ULL);
        D = U(min<I>(base, 1000000000000000000ULL));
        C = tail % D;
        leading = tail / D;
        ext = base / D;
        assert(leading < ext && base == I(D) * ext);
        g = U(1) << min(a, U(countr_zero(D)));
        mod = D / g;
    }
    void run(I P, U q, U &last, U &inv) const {
        if (cells.empty())
            return;
        U c = C + 10 * q + 2;
        assert(c < D);
        if (c % g || (mod % 2 == 0 && (c / g) % 2 == 0))
            return;
        ++placed;
        U v = c / g;
        I step = P / g;
        U r = step % mod;
        // Successive decimal moduli divide each other. Equal g means the
        // reduced coefficient P/g has not changed.
        if (last != g) {
            inv = inverse(r, mod);
            last = g;
        }
        U z = I(v) * inv % mod;
        // step*z can exceed 128 bits. Split step into quotient and remainder.
        I h = I(r) * z;
        assert(h % mod == v);
        I y = (step / mod) * z + (h - v) / mod;
        assert(y < step);
        for (const Cell &x : cells) {
            if (x.high < y)
                break;
            ++widths;
            I j = 0;
            if (x.low > y)
                j = (x.low - y - 1) / step + 1;
            for (I w = y + j * step; w <= x.high; w += step, ++j) {
                ++lifts;
                if (ext == 1 || w % ext == leading)
                    x.test(w / ext, z + j * mod, q);
            }
        }
    }
};
template <int K> struct Search {
    U a, A;
    I M;
    array<U, K + 2> p, e, X, val;
    Tail tails[K + 1];
    void prepare(U Q, U upper) {
        p[0] = 2;
        p[K + 1] = upper;
        I scale = 10 * Q, end = 0;
        for (int j = K; j >= 0; --j) {
            Tail &t = tails[j];
            t.init(a, scale, end);
            if (j > 0) {
                end += scale * val[j];
                scale *= X[j];
            }
            for (int i = 0; i <= j; i++) {
                I pre = A;
                for (int k = 1; k <= i; k++)
                    pre = pre * X[k] + val[k];
                U T = 10, inner = 1;
                for (int k = i + 1; k <= j; k++) {
                    T *= X[k];
                    inner = inner * X[k] + val[k];
                }
                for (U b = 10; b <= Q; b *= 10)
                    for (U c = b; c <= Q; c *= 10) {
                        U l = max(p[i] + 1, b / 10), h = min((p[i + 1]) - 1, b - 1);
                        U s = max(p[j] + 1, c / 10), r = min((p[j + 1]) - 1, c - 1);
                        if (l > h || s > r || l >= r)
                            continue;
                        auto word = [&](U u, U v) {
                            return (((pre * b + u) * T + inner) * c + v) * t.ext + t.leading;
                        };
                        t.cells.push_back(
                            {word(l, s), word(h, r), pre, l, h, s, r, b, c, T, inner});
                    }
            }
            sort(t.cells.begin(), t.cells.end(),
                 [](const Cell &l, const Cell &r) { return l.high > r.high; });
        }
    }
    void search(I factors) {
        for (U Q = place(p[K] + 1); Q <= place(limit - 1); Q *= 10) {
            U lo = max(p[K] + 1, Q / 10), hi = min(Q - 1, limit - 1);
            if (lo > hi)
                continue;
            I L = I(1000) * Q * factors, l = L * A, h = L * 100 * (A + 1);
            if (M <= l / (hi * hi) || M > (h - 1) / (lo * lo))
                continue;
            lo = max(lo, root(l / M) + 1);
            hi = min(hi, root((h - 1) / M));
            if (lo > hi)
                continue;
            auto &v = group[min(a, U(countr_zero(10 * Q)))];
            auto it = lower_bound(v.begin(), v.end(), lo);
            if (it == v.end() || *it > hi)
                continue;
            ++cores;
            prepare(Q, hi);
            for (; it != v.end() && *it <= hi; ++it) {
                U q = *it;
                ++heads;
                I P = M * q * q;
                U last = 0, inv = 0;
                for (auto &t : tails)
                    t.run(P, q, last, inv);
            }
        }
    }
    // At level j, K-j+1 repeated odd primes still have to be chosen.
    template <int j> void enumerateFrom(size_t start, I n, I factors) {
        I budget = I(A + 1) * 1000000 * factors;
        for (int i = j; i < K; i++)
            budget *= 100;
        for (size_t w = start; w < primes.size(); w++) {
            U b = primes[w];
            I power = b;
            for (int i = j; i < K; i++)
                power *= b;
            if (n * power * b >= 100 * budget)
                break;
            p[j] = b;
            I m = n * b * b;
            U B = place(b);
            for (e[j] = 2; e[j] <= 40; e[j]++, m *= b) {
                if (m * power >= 100 * budget * B)
                    break;
                X[j] = B * place(e[j]);
                if (m * power >= budget * X[j])
                    continue;
                val[j] = b * place(e[j]) + e[j];
                if constexpr (j < K)
                    enumerateFrom<j + 1>(w + 1, m, factors * X[j]);
                else {
                    M = m;
                    search(factors * X[j]);
                }
            }
            if constexpr (j == 1)
                if (b == 3 || b == 11 || b == 23)
                    report(a, b);
        }
    }
    void enumerate(U u) {
        a = u;
        A = 2 * place(a) + a;
        enumerateFrom<1>(0, U(1) << a, 1);
        report(a, 0);
    }
};
int main(int argc, char **argv) {
    if (argc != 4)
        return 2;
    int k = atoi(argv[1]), lo = atoi(argv[2]), hi = atoi(argv[3]);
    assert((k == 2 || k == 3) && 2 <= lo && lo <= hi && hi <= 40);
    limit = k == 2 ? 250000000 : 1820000000;
    prime.assign(limit, true);
    prime[0] = prime[1] = false;
    for (U q = 2; q * q < limit; q++)
        if (prime[q])
            for (U b = q * q; b < limit; b += q)
                prime[b] = false;
    for (U q = 3; q < limit; q += 2)
        if (prime[q] && q != 5) {
            if (q < (k == 2 ? 142000 : 535000))
                primes.push_back(q);
            if (q < 11)
                continue;
            int h = countr_zero(10 * place(q)), g = min(h, countr_zero(10 * q + 2));
            if (g <= hi && (g >= lo || g == h))
                group[g].push_back(q);
        }
    Search<2> t{};
    Search<3> s{};
    for (int a = lo; a <= hi; a++) {
        if (k == 2)
            t.enumerate(a);
        else
            s.enumerate(a);
    }
    return hits != 0;
}
