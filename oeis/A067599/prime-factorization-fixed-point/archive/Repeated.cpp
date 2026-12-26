// clang++ -std=c++20 -O3 Repeated.cpp -o repeated && ./repeated 27
// Check fixed points below 10^limit with last exponent b >= 2. No probabilistic tests.
// For limit 28, test only width 28 and at least six distinct prime factors.
#include <algorithm>
#include <bit>
#include <cassert>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <vector>
using namespace std;
using I = unsigned __int128;
using L = unsigned long long;
I t[39];
L shortTests, passedTests, squareTests;
int limit, k, D, b, lb;
L pmin, pmax;
I W, minimum;
vector<int> primes;
L probes, blocks, roots, hits;
constexpr int U1 = 5 * 7 * 11 * 13 * 17;
constexpr int U2 = 19 * 23 * 29;
bool square1[U1], square2[U2];
// Keep a bit for every prime q for which 25 + u q + v q^2 is a
// square modulo a small prime. The bit index is exactly its index in primes.
struct SquareMask {
    int p;
    size_t stride;
    vector<L> data;
    explicit SquareMask(int p) : p(p) {}
    void init(size_t count) {
        stride = (count + 63) / 64;
        data.assign(p * p * stride, 0);
        vector<bool> square(p);
        for (int x = 0; x < p; ++x)
            square[(x * x) % p] = true;
        vector<L> group(p * stride);
        for (size_t i = 0; i < count; ++i)
            group[(primes[i] % p) * stride + i / 64] |= 1ULL << (i % 64);
        for (int u = 0; u < p; ++u)
            for (int v = 0; v < p; ++v) {
                L *w = data.data() + (u * p + v) * stride;
                for (int x = 0; x < p; ++x) {
                    if (!square[(25 + x * (u + v * x)) % p])
                        continue;
                    for (size_t j = 0; j < stride; ++j)
                        w[j] |= group[x * stride + j];
                }
            }
    }
    const L *row(unsigned u, unsigned v) const {
        return data.data() + ((u % p) * p + (v % p)) * stride;
    }
};
constexpr unsigned modA = 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23;
SquareMask masks[] = {SquareMask(3),  SquareMask(5),  SquareMask(7),  SquareMask(11),
                      SquareMask(13), SquareMask(17), SquareMask(19), SquareMask(23)};
size_t covered, maskTests;

bool prime(L n) {
    if (n < 2)
        return false;
    for (L q = 2; q * q <= n; q++)
        if (n % q == 0)
            return false;
    return true;
}
void print(I x) {
    if (x >= 10)
        print(x / 10);
    putchar('0' + x % 10);
}
int len(int a) { return a < 10 ? 1 : 2; }
void witness(I n, L p) {
    ++roots;
    if (!prime(p)) {
        printf("Rejected composite last base p=%llu n=", p);
        print(n);
        putchar('\n');
        return;
    }
    ++hits;
    printf("FOUND n=");
    print(n);
    printf(" k=%d p=%llu b=%d\n", k, p, b);
    fflush(stdout);
}
// For a fixed prefix (product A, concatenation B), test
// A*r^a*p^b versus ((B*10^(dr+da) + r*10^da + a)*W + b) + p*10^db.
// Both sides increase, and their ratio strictly increases in either prime.
// Floating point only locates a proposed bracket. Check all signs in integers.
int sign(I prod, L p, I base) {
    I goal = base + t[lb] * p;
    if (b == 2) {
        if (p >= 10000000000ULL && prod > goal / p)
            return 1;
        prod *= p;
        if (prod > goal || (p >= 10000000000ULL && prod > goal / p))
            return 1;
        prod *= p;
    } else
        for (int j = 0; j < b && prod <= goal; j++) {
            if (p >= 10000000000ULL && prod > goal / p)
                return 1;
            prod *= p;
        }
    return (prod > goal) - (prod < goal);
}
void solve(I prod, I base, L low) {
    L high = pmax;
    if (low > high)
        return;
    ++probes;
    double u = (double)base / (double)prod;
    double est = b == 2 ? sqrt(u) : b == 3 ? cbrt(u) : pow(u, 1.0 / b);
    L x = clamp((L)est, low, high);
    int s = sign(prod, x, base);
    if (s == 0)
        return witness(base + t[lb] * x, x);
    if (s < 0) {
        if (x == high)
            return;
        int s2 = sign(prod, x + 1, base);
        if (s2 == 0)
            return witness(base + t[lb] * (x + 1), x + 1);
        if (s2 > 0)
            return;
        low = x + 2;
    } else
        high = x - 1;
    while (low <= high) {
        x = (low + high) / 2;
        s = sign(prod, x, base);
        if (s == 0)
            return witness(base + t[lb] * x, x);
        if (s < 0)
            low = x + 1;
        else
            high = x - 1;
    }
}
bool eligible(int i, int q) {
    if (i == 0 && (q == 2) != (b % 2 == 0))
        return false;
    if (q == 5 && b % 5 != 0)
        return false;
    return true;
}
// Is there 0<=i<n such that (a*i+c) mod m <= w? After reversing
// the interval if useful, the first residue following each crossing
// of j*m equals (c-j*m) mod a. Recurse on those crossings alone.
bool small_residue(I n, I a, I c, I m, I w) {
    while (true) {
        if (c <= w)
            return true;
        if (a == 0 || n == 1)
            return false;
        if (a > m / 2) {
            c = (c + a * (n - 1)) % m;
            a = m - a;
            if (c <= w)
                return true;
        }
        n = (a * (n - 1) + c) / m;
        if (!n)
            return false;
        I next = (a - m % a) % a;
        c = (c + next) % a;
        m = a;
        a = next;
    }
}
// If A | C+F*q+10^lb*p, then -C-F*q-10^lb*pmin mod A
// is at most 10^lb*(pmax-pmin). Test the entire prime block at once.
bool possible_residue(I A, I C, I F, L q0, L q1) {
    I width = t[lb] * (pmax - pmin);
    if (width >= A - 1)
        return true;
    return small_residue(q1 - q0 + 1, (A - F % A) % A, (A - (C + F * q0 + t[lb] * pmin) % A) % A, A,
                         width);
}
// Pad all shorter suffixes to h places with zeros. Inspect a small number
// of possible multiples of the prefix. The exact padding is determined
// by the terminal exponent, which may itself end in a zero.
bool shortPossible(I A, I B, int h, int prev) {
    ++shortTests;
    I C = B * t[h], rem = C % A;
    for (I x = C / A + 1, k = A - rem; k < t[h]; k += A, ++x) {
        if (k < t[h - 1])
            continue;
        if (limit == 28) {
            if (k % t[lb] != I(b))
                continue;
            L p = (k / t[lb]) % t[D];
            if (p <= L(prev) || p < pmin || p > pmax || x % p)
                continue;
            ++passedTests;
            return true;
        }
        I suffix = k;
        int len = h;
        if (b % 10 == 0) {
            if (suffix % 10 != 0)
                continue;
            suffix /= 10;
        }
        while (suffix % 10 == 0) {
            suffix /= 10;
            --len;
        }
        if (b % 10 == 0)
            suffix *= 10;
        if (len < D + lb || suffix % t[lb] != I(b))
            continue;
        L p = (suffix / t[lb]) % t[D];
        if (p <= L(prev) || p < pmin || p > pmax || x % p)
            continue;
        ++passedTests;
        return true;
    }
    return false;
}
// q_i increasing, i factors chosen. m is number of non-final primes still to choose.
// Every remaining non-final factor contributes at least 1/100 after normalizing
// by the length of its decimal encoding. Hence A * pmin^b < (B+1)*100^m*W.
void dfs(int i, I A, I B, int used, int prev, int dprev) {
    int m = k - i - 1;
    if (!m)
        return solve(A, B * W + b, max<L>(prev + 1, pmin));
    int maxd = min({limit == 28 ? 8 : 9, D, (limit - used - D - lb) / m - 1});
    if (maxd < dprev)
        return;
    if (A * 16 >= t[limit - used] && !shortPossible(A, B, limit - used, prev))
        return;
    if (i == 0 && b % 2 == 0)
        maxd = min(maxd, 1);
    if (limit == 28 && m == 1)
        dprev = max(dprev, limit - used - D - lb - 2);
    for (int d = dprev; d <= maxd; d++) {
        int q0 = max<int>(t[d - 1], prev + 1), q1 = min<L>(t[d] - 1, pmax - 1);
        if (i == 0 && b % 2 == 0)
            q1 = min(q1, 2);
        if (q0 > q1)
            continue;
        auto begin = lower_bound(primes.begin(), primes.end(), q0);
        auto end = upper_bound(begin, primes.end(), q1);
        if (begin == end)
            continue;
        int maxa = limit - used - D - lb - m * d - (m - 1) >= 2 ? (limit == 28 ? 93 : 89) : 9;
        for (int a = (i == 0 && b == 2 ? 2 : 1); a <= maxa; a++) {
            int da = len(a);
            if (limit == 28 && m == 1 && used + d + da + D + lb != limit) {
                if (a < 10) {
                    a = 9;
                    continue;
                }
                break;
            }
            I base = B * t[d + da] + a, unit = t[da];
            if (m == 1) {
                // Narrow the penultimate prime range by testing the endpoint choices for p.
                I C = base * W + b, F = unit * W;
                auto compare = [&](L q, L p) {
                    I z = C + F * q + t[lb] * p, y = A;
                    for (int j = 0; j < a && y <= z; j++)
                        y *= q;
                    for (int j = 0; j < b && y <= z; j++) {
                        if (p >= 10000000000ULL && y > z / p)
                            return 1;
                        y *= p;
                    }
                    return (y > z) - (y < z);
                };
                auto tooBig = [&](int q) { return compare(q, max<L>(pmin, q + 1)) > 0; };
                if (tooBig(*begin)) {
                    if (a < 10) {
                        a = 9;
                        continue;
                    }
                    break;
                }
                if (compare(end[-1], pmax) < 0)
                    continue;
                if (!possible_residue(A, C, F, *begin, end[-1]))
                    continue;
                auto lo = partition_point(begin, end, [&](int q) { return compare(q, pmax) < 0; });
                auto hi = partition_point(lo, end, [&](int q) { return !tooBig(q); });
                ++blocks;
                I step = (A - F % A) % A, off = (A - (C + t[lb] * pmin) % A) % A;
                I width = t[lb] * (pmax - pmin);
                bool fast = A < t[18] / q1;
                L ls = step, loff = off, la = A, lw = width;
                // If a=1 and b=2, (A*q*p-5)^2 = 25 + A*q*(C+F*q).
                // Check two quadratic-residue tables before doing a division.
                const bool checkSquare = b == 2 && a == 1 && (hi - lo) > 64;
                L u1 = 0, v1 = 0, u2 = 0, v2 = 0;
                if (checkSquare) {
                    u1 = (A % U1) * (C % U1) % U1;
                    v1 = (A % U1) * (F % U1) % U1;
                    u2 = (A % U2) * (C % U2) % U2;
                    v2 = (A % U2) * (F % U2) % U2;
                }
                auto attempt = [&](L q) {
                    if (width < A &&
                        (fast ? (ls * q + loff) % la > lw : (step * q + off) % A > width))
                        return;
                    if (!eligible(i, q))
                        return;
                    I prod = A * q;
                    for (int j = 1; j < a; j++)
                        prod *= q;
                    solve(prod, C + F * q, max<L>(pmin, q + 1));
                };
                if (checkSquare && size_t(hi - primes.begin()) <= covered && hi - lo >= 128) {
                    unsigned u = (A % modA) * (C % modA) % modA;
                    unsigned v = (A % modA) * (F % modA) % modA;
                    const L *rows[8];
                    for (int j = 0; j < 8; ++j)
                        rows[j] = masks[j].row(u, v);
                    size_t first = lo - primes.begin(), last = hi - primes.begin();
                    maskTests += last - first;
                    for (size_t j = first / 64; j * 64 < last; ++j) {
                        L bits = ~L(0);
                        for (auto row : rows)
                            bits &= row[j];
                        if (j == first / 64)
                            bits &= ~L(0) << (first % 64);
                        if (j == last / 64)
                            bits &= (L(1) << (last % 64)) - 1;
                        while (bits) {
                            L q = primes[64 * j + countr_zero(bits)];
                            bits &= bits - 1;
                            L r = q % U2;
                            if (square2[(25 + r * (u2 + v2 * r)) % U2])
                                attempt(q);
                        }
                    }
                } else
                    for (auto it = lo; it != hi; ++it) {
                        L q = *it;
                        if (checkSquare) {
                            ++squareTests;
                            L r = q % U1;
                            if (!square1[(25 + r * (u1 + v1 * r)) % U1])
                                continue;
                            r = q % U2;
                            if (!square2[(25 + r * (u2 + v2 * r)) % U2])
                                continue;
                        }
                        attempt(q);
                    }
            } else {
                I scale = W * t[2 * (m - 1)];
                auto possible = [&](int q) {
                    I bound = (base + q * unit + 1) * scale, y = A * minimum;
                    for (int j = 0; j < a && y < bound; j++)
                        y *= q;
                    return y < bound;
                };
                if (!possible(*begin)) {
                    if (a < 10) {
                        a = 9;
                        continue;
                    }
                    break;
                }
                for (auto it = begin; it != end; it++) {
                    int q = *it;
                    if (!possible(q))
                        break;
                    if (!eligible(i, q))
                        continue;
                    I prod = A * q;
                    for (int j = 1; j < a; j++)
                        prod *= q;
                    dfs(i + 1, prod, base + unit * q, used + d + da, q, d);
                }
            }
        }
    }
}
int main(int argc, char **argv) {
    limit = argc > 1 ? atoi(argv[1]) : 27;
    if (limit < 2 || limit > 28 || argc > 4)
        return 2;
    if (limit == 28) {
        if (argc > 2 && atoi(argv[2]) < 6)
            return 2;
        printf("Exactly 28 digits and k>=6.\n");
    }
    for (L j = 0; j < U1; j++)
        square1[j * j % U1] = true;
    for (L j = 0; j < U2; j++)
        square2[j * j % U2] = true;
    t[0] = 1;
    for (int j = 1; j <= 38; j++)
        t[j] = t[j - 1] * 10;
    // At width 28 a penultimate prime of 9 digits would require b=2.
    // Then 5 cannot occur. The first four blocks need at least 9 digits.
    int N = limit == 27 ? 1000000000 : 100000000;
    vector<bool> comp(N + 1);
    for (int q = 2; q <= N; q++)
        if (!comp[q]) {
            primes.push_back(q);
            if (q <= N / q)
                for (int j = q * q; j <= N; j += q)
                    comp[j] = true;
        }
    covered = upper_bound(primes.begin(), primes.end(), 1000000) - primes.begin();
    for (auto &mask : masks)
        mask.init(covered);
    for (k = 1; k <= limit / 2; k++) {
        int minsum = 0;
        for (int j = 0; j < k; j++)
            minsum += 1 + len(primes[j]);
        if (minsum > limit)
            break;
        if (limit == 28 && k < 6)
            continue;
        if (argc > 2 && k != atoi(argv[2]))
            continue;
        for (b = 2; b <= (limit == 28 ? 93 : 89); b++) {
            lb = len(b);
            if (argc > 3 && b != atoi(argv[3]))
                continue;
            probes = blocks = roots = 0;
            clock_t start = clock();
            for (D = 1; 2 * (D - 1) < limit && D + lb + 2 * (k - 1) <= limit; D++) {
                W = t[D + lb];
                I bound = W * t[2 * (k - 1)];
                minimum = 1;
                I first = max<I>(t[D - 1], primes[k - 1]);
                for (int j = 0; j < b && minimum < bound; j++) {
                    if (minimum > (bound - 1) / first) {
                        minimum = bound;
                        break;
                    }
                    minimum *= first;
                }
                if (minimum >= bound)
                    continue;
                // Every non-final q has q^3 < 10^limit. For smaller runs we also use the prefix
                // bound.
                pmin = (L)first;
                pmax = t[D] - 1;
                if (pmin > pmax)
                    continue;
                dfs(0, 1, 0, 0, 1, 1);
            }
            if (probes || blocks)
                printf("k=%d b=%d blocks=%llu probes=%llu integer_roots=%llu seconds=%.3f\n", k, b,
                       blocks, probes, roots, (clock() - start) / (double)CLOCKS_PER_SEC);
            fflush(stdout);
        }
    }
    printf("bitset=%zu\n", maskTests);
    printf("short=%llu passed=%llu square=%llu\n", shortTests, passedTests, squareTests);
    printf("limit=%d hits=%llu\n", limit, hits);
    return hits != 0;
}
