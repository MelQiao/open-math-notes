// A067599. At most one prime of multiplicity 1, with largest factor q^2.
// See Square.md for the proof of coverage. Requires GMP and LP64.
// All comparisons which exclude a solution are made with integers.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <gmp.h>
#include <vector>
using namespace std;
using U = unsigned long;
using I = __uint128_t;
static_assert(sizeof(U) == 8);
constexpr U S = 10000000000UL, inf = 100000000UL * S;
constexpr int stop = 317, cap = 450000, D = 200, maxPrime = 2000000000;
constexpr int small[] = {2, 3, 7, 11, 13, 17, 19, 23, 29, 31};
constexpr int countSmall = sizeof(small) / sizeof(int);
U ten[19], inv[countSmall + 1];
I bigTen[35];
struct Big {
    mpz_t z;
    Big() { mpz_init2(z, 1536); }
    ~Big() { mpz_clear(z); }
    Big(const Big &) = delete;
    Big &operator=(const Big &) = delete;
};
Big tenZ[D + 1], x, y, z, u, v;
void put(mpz_ptr n, I t) {
    mpz_set_ui(n, t >> 64);
    mpz_mul_2exp(n, n, 64);
    mpz_add_ui(n, n, U(t));
}
I get(mpz_srcptr n) {
    assert(mpz_sgn(n) >= 0 && mpz_sizeinbase(n, 2) <= 128);
    return I(mpz_getlimbn(n, 1)) << 64 | mpz_getlimbn(n, 0);
}
struct State {
    Big m, a;
    int len, order;
    U h; // upper bound for S*(A+1)/M
};
State states[D + 1];
struct Prime {
    int p, d, group;
};
vector<Prime> primes;
int endSmall, lastIndex[8];
bool composite[cap + 1];
bool prime(U n) {
    if (n <= cap)
        return n > 1 && !composite[n];
    for (auto [p, d, g] : primes) {
        if (U(p) * p > n)
            break;
        if (n % p == 0)
            return false;
    }
    return n % 2 && n % 3 && n % 5 && n % 7 && n % 11 && n % 13 && n % 17 && n % 19 && n % 23 &&
           n % 29 && n % 31;
}
U minPrice(U x, U n, U d) { return U(min(I(inf), I(x) * n / d)); }
U after(U h, U t, U m) { return U((I(h) * t + m - 1) / m); }
enum Mode { Repeat = 0, Single = 1, TwoMore = 2, Cubic = 3 };
using Row = array<U, D + 1>;
struct Bounds {
    Row floor[4];
};
vector<Bounds> low, high;
U shortChecks, rootChecks, nearCount, filtered, parseCount, prefixes, calls, matches, squares;
U pairs, direct, quotients, alone, terminals;
int goal = 1;
int maxLevel, maxOrder;
int digits(U p) {
    int d = 1;
    while (p >= ten[d])
        ++d;
    return d;
}
// Lower bounds on the product of weights at scale S, for a suffix of length >= L.
// For p>=317 we may reuse primes and charge only .01 for a missing singleton,
// allowing it a length no greater than the final block.
void largeBounds(int p, Bounds &b) {
    auto &f = b.floor;
    for (int l = 0; l <= D; l++) {
        f[Repeat][l] = l ? inf : S;
        f[TwoMore][l] = f[Single][l] = inf;
        for (int d = digits(p); d <= 10; d++) {
            U q = max(U(p), ten[d - 1]), w = q * q, t = ten[d + 1];
            if (l)
                f[Repeat][l] = min(f[Repeat][l], minPrice(f[Repeat][max(0, l - d - 1)], w, t));
            f[Single][l] =
                min(f[Single][l], minPrice(f[Repeat][max(0, l - 2 * d - 2)], w, t * 100));
        }
        f[Cubic][l] = minPrice(f[Repeat][l], p, 1);
    }
    for (int l = 0; l <= D; l++)
        for (int d = digits(p); d <= 10; d++) {
            U q = max(U(p), ten[d - 1]);
            f[TwoMore][l] =
                min(f[TwoMore][l], minPrice(f[Repeat][max(1, l - d - 1)], q * q, ten[d + 1]));
        }
}
void init() {
    ten[0] = 1;
    for (int i = 1; i <= 18; i++)
        ten[i] = ten[i - 1] * 10;
    bigTen[0] = 1;
    for (int i = 1; i <= 34; i++)
        bigTen[i] = bigTen[i - 1] * 10;
    for (int i = 0; i <= D; i++)
        mpz_ui_pow_ui(tenZ[i].z, 10, i);
    I n = 1, d = 1;
    inv[countSmall] = 1;
    for (int i = countSmall - 1; i >= 0; i--) {
        int p = small[i];
        n *= ten[digits(p) + 1];
        d *= p * p;
        inv[i] = U((n + d - 1) / d);
    }
    int first = 0;
    for (int p = 2; p <= cap; p++)
        if (!composite[p]) {
            if (p <= cap / p)
                for (int j = p * p; j <= cap; j += p)
                    composite[j] = true;
            if (p <= 31)
                continue;
            if (p >= stop && (first == 0 || p > first + first / 28 || digits(p) != digits(first))) {
                first = p;
                high.emplace_back();
                largeBounds(first, high.back());
            }
            primes.push_back({p, digits(p), int(high.size()) - 1});
        }
    endSmall = int(
        lower_bound(primes.begin(), primes.end(), stop, [](auto it, int p) { return it.p < p; }) -
        primes.begin());
    for (int i = 0; i < int(primes.size()); i++)
        lastIndex[primes[i].d] = i + 1;
    low.resize(endSmall + 1);
    low[endSmall] = high.front();
    for (int i = endSmall; i-- > 0;) {
        auto [p, d, g] = primes[i];
        U t = ten[d + 1], w = U(p) * p;
        auto &f = low[i].floor;
        auto &r = low[i + 1].floor;
        for (int l = 0; l <= D; l++) {
            int k = max(0, l - d - 1);
            f[Repeat][l] = min(r[Repeat][l], minPrice(r[Repeat][k], w, t));
            f[Single][l] = min(
                {r[Single][l], minPrice(r[Single][k], w, t), minPrice(r[Repeat][max(1, k)], p, t)});
            f[Cubic][l] = min({r[Cubic][l], minPrice(r[Cubic][k], w, t),
                               minPrice(r[Repeat][max(1, k)], w * p, t)});
        }
    }
    for (const auto &b : low)
        for (int mode : {Repeat, Single, Cubic}) {
            assert(is_sorted(b.floor[mode].begin(), b.floor[mode].end()));
            assert(b.floor[mode][D] > (mode == Single ? 200000UL : 30000000UL) * S);
        }
    // The early exits within a decimal width require monotonicity in
    // the minimum available prime as well as in the required length.
    for (size_t i = 1; i < high.size(); ++i)
        for (int mode : {Repeat, Single, TwoMore, Cubic})
            for (int l = 0; l <= D; ++l)
                assert(high[i - 1].floor[mode][l] <= high[i].floor[mode][l]);
    for (const auto &b : high)
        for (int mode : {Repeat, Single, TwoMore, Cubic}) {
            assert(is_sorted(b.floor[mode].begin(), b.floor[mode].end()));
            assert(b.floor[mode][D] > (mode == Single ? 200000UL : 30000000UL) * S);
        }
}
void found(const State &a, const char *kind, U r = 0, U q = 0) {
    ++matches;
    gmp_printf("MATCH %s M=%Zd A=%Zd r=%lu q=%lu\n", kind, a.m.z, a.a.z, r, q);
    fflush(stdout);
}
// Check an actual potential suffix by reading its decimal blocks.
// At each step divide its product by the prime power just read.
// The factor/exponent encoding need not be unique. Try every split.
bool valid(const char *a, int n, mpz_srcptr prod, U minp, bool need) {
    if (n < 3 || a[0] == '0')
        return false;
    U p = 0;
    for (int d = 1; d <= 10 && d < n; d++) {
        p = p * 10 + (a[d - 1] - '0');
        if (p >= maxPrime)
            break;
        const int e = a[d] - '0';
        if (p < minp || e == 0 || (e == 1 && !need) || !mpz_divisible_ui_p(prod, p) || !prime(p))
            continue;
        if (d + 1 == n) {
            if (e == 2 && !need && mpz_cmp_ui(prod, p * p) == 0)
                return true;
            continue;
        }
        mpz_t next;
        mpz_init_set(next, prod);
        int i = 0;
        for (; i < e && mpz_divisible_ui_p(next, p); i++)
            mpz_divexact_ui(next, next, p);
        bool ok = i == e && valid(a + d + 1, n - d - 1, next, p + 1, need && e != 1);
        mpz_clear(next);
        if (ok)
            return true;
    }
    return false;
}
// If M*T=A*10^L+K, K is the actual suffix with possibly some zeros appended.
// Its last nonzero digit is 2. That fixes the number of padding zeros.
void inspect(const State &a, U minp, int len, int least, bool need, bool root) {
    if (mpz_cmp(z.z, tenZ[len].z) >= 0)
        return;
    ++nearCount;
    int pad = 0;
    while (mpz_divisible_ui_p(z.z, 10)) {
        mpz_divexact_ui(z.z, z.z, 10);
        ++pad;
    }
    if (len - pad < least || (root && pad % 2))
        return;
    U last = mpz_fdiv_ui(z.z, ten[11]);
    if (last % 10 != 2)
        return;
    ++filtered;
    for (int d = 2; d <= 10 && d + 1 <= len - pad; d++) {
        U q = last / 10 % ten[d];
        if (q < minp || q < ten[d - 1] || q >= maxPrime || !(q % 2) || !(q % 5) ||
            !mpz_divisible_ui_p(y.z, q * q))
            continue;
        if (!mpz_divisible_p(y.z, tenZ[pad].z))
            return;
        mpz_divexact(y.z, y.z, tenZ[pad].z);
        char str[D + 2];
        mpz_get_str(str, 10, z.z);
        ++parseCount;
        if (int(strlen(str)) == len - pad && valid(str, len - pad, y.z, minp, need)) {
            gmp_printf("suffix=%Zd residual=%Zd\n", z.z, y.z);
            found(a, root ? "root" : "short");
        }
        return;
    }
}
// With 10^L <= M the open interval (A*10^L,(A+1)*10^L) has at most
// one multiple of M. Scaling shorter solutions by 10^j embeds them here.
void integerTest(const State &a, U minp, int len, int least, bool need) {
    ++shortChecks;
    mpz_mul(x.z, a.a.z, tenZ[len].z);
    mpz_fdiv_qr(y.z, z.z, x.z, a.m.z);
    mpz_sub(z.z, a.m.z, z.z);
    mpz_add_ui(y.z, y.z, 1);
    inspect(a, minp, len, least, need, false);
}
// If 10^L <= M*A and the remaining product is a square, there is at
// most one M*t^2 in that interval. Padding by two digits preserves squares.
void squareTest(const State &a, U minp, int len, int least) {
    ++rootChecks;
    mpz_mul(x.z, a.a.z, tenZ[len].z);
    mpz_fdiv_q(y.z, x.z, a.m.z);
    mpz_sqrt(y.z, y.z);
    mpz_add_ui(y.z, y.z, 1);
    mpz_mul(y.z, y.z, y.z);
    mpz_mul(z.z, a.m.z, y.z);
    mpz_sub(z.z, z.z, x.z);
    inspect(a, minp, len, least, false, true);
}
int logFloor(mpz_srcptr n) {
    int d = mpz_sizeinbase(n, 10) - 1;
    assert(d < D);
    return d - int(mpz_cmp(n, tenZ[d].z) < 0);
}
U floorSqrt(I n) {
    U x = U(sqrt(double(n)));
    while (I(x) * x > n)
        --x;
    while (I(x + 1) * (x + 1) <= n)
        ++x;
    return x;
}
void onlyLast(const State &a, U start, int least) {
    for (int d = max({3, least - 1, digits(start)}); d <= 10; d++) {
        U qmin = max(start, ten[d - 1]);
        if (I(qmin) * qmin * S > I(a.h) * ten[d + 1])
            continue;
        ++alone;
        mpz_mul_ui(x.z, a.a.z, ten[d + 1]);
        mpz_fdiv_q(y.z, x.z, a.m.z);
        U q0 = floorSqrt(get(y.z));
        // The difference q-sqrt(A*10^(d+1)/M) is less than (10+2/q)/M < 3.
        for (U q = q0 + 1; q <= q0 + 3; q++) {
            if (q < qmin || q >= ten[d] || q >= maxPrime)
                continue;
            mpz_mul_ui(y.z, a.m.z, q * q);
            mpz_sub(y.z, y.z, x.z);
            if (mpz_cmp_ui(y.z, 10 * q + 2) == 0 && prime(q))
                found(a, "last", 0, q);
        }
    }
}
void twoBlocks(const State &a, U start, int least) {
    // M*r*q^2 = A*10^L + F*r + 10*Q + 10*q + 2
    // Q=10^d, F=100*Q, L=k+d+2. M < 10^L as shorter lengths are done.
    if (least > 22)
        return;
    I m = get(a.m.z);
    assert(m < bigTen[least] && m % 5);
    for (int d = max({3, (least - 1) / 2, digits(start)}); d <= 10; d++) {
        const U Q = ten[d], F = Q * 100;
        U qmin = max(ten[d - 1], start + 1), qmax = min(Q - 1, U(maxPrime - 1));
        if (qmin > qmax)
            continue;
        for (int k = max({3, least - d - 2, digits(start)}); k <= d; k++) {
            int l = k + d + 2;
            I lim = I(a.h) * bigTen[l] / S;
            U lo = max(ten[k - 1], start),
              hi = U(min(I(min(qmax - 1, ten[k] - 1)), lim / (I(qmin) * qmin)));
            if (hi < lo || I(lo) * lo * lo > lim)
                continue;
            if (I(hi) * hi * hi > lim) {
                U left = lo, right = hi;
                while (left < right) {
                    U mid = (left + right + 1) / 2;
                    if (I(mid) * mid * mid > lim)
                        right = mid - 1;
                    else
                        left = mid;
                }
                hi = left;
            }
            ++pairs;
            mpz_mul(x.z, a.a.z, tenZ[l].z);
            mpz_fdiv_qr(y.z, z.z, x.z, a.m.z);
            I t = get(y.z), rem = get(z.z);
            if (m <= 40 * Q) {
                // q lies just above sqrt((A*10^L+F*r+10*Q+2)/(M*r)).
                for (U r = lo | 1; r <= hi; r += 2) {
                    if (!(r % 5))
                        continue;
                    ++direct;
                    I w = I(F) * r + 10 * Q + 2 + rem;
                    U q = floorSqrt((t + w / m) / r) + 1;
                    if (q <= r || q < qmin || q > qmax)
                        continue;
                    I prod = I(r) * q * q;
                    if (prod > t && prod - t < bigTen[l] && m * (prod - t) == w + 10 * q &&
                        prime(q) && prime(r))
                        found(a, "direct", r, q);
                }
            } else {
                // Scan multiples T=t+j. T odd and M*T ends in two; this
                // selects a single j modulo ten, since M is coprime to five.
                I lower = I(F) * lo + 10 * Q + 10 * qmin + 2,
                  upper = I(F) * hi + 10 * Q + 10 * qmax + 2;
                I j = (lower + rem + m - 1) / m;
                while (!((t + j) & 1) || (m * j - rem) % 10 != 2)
                    ++j;
                for (I c = m * j - rem; c <= upper; c += 10 * m, j += 10) {
                    ++quotients;
                    U w = U(c % F) / 10;
                    if (w < Q + qmin || w > Q + qmax)
                        continue;
                    U r = U(c / F), q = w - Q;
                    if (q > r && t + j == I(r) * q * q && prime(q) && prime(r))
                        found(a, "quotient", r, q);
                }
            }
        }
    }
}
int minBlock(U p) { return digits(p) + 1; }
void search(int level, int i, int least, Mode mode);
void extend(int level, int i, int e, U power, U h, int least, Mode from, bool highRange) {
    State &a = states[level];
    State &b = states[level + 1];
    auto [p, d, g] = primes[i];
    U t = ten[d + 1];
    mpz_mul_ui(b.m.z, a.m.z, power);
    mpz_mul_ui(b.a.z, a.a.z, t);
    mpz_add_ui(b.a.z, b.a.z, 10 * p + e);
    if (e == 2 && from == Repeat && least <= d + 1 && mpz_cmp(b.m.z, b.a.z) == 0)
        found(a, "direct end", 0, p);
    b.h = h;
    b.len = a.len + d + 1;
    int u = a.order + digits(power) - 1;
    assert(u + 1 < D);
    b.order = u + (mpz_cmp(b.m.z, tenZ[u + 1].z) >= 0);
    assert(b.len < D && level + 1 < D);

    Mode next = e == 1 ? (highRange ? TwoMore : Repeat) : (from == Single ? Single : Repeat);
    search(level + 1, i + 1, max(1, least - d - 1), next);
}
// All nonterminal primes >=317 are <450000, except the possible r in
// the last pair r^1,q^2. Two repeated primes >=p cost at least (p/100)^2.
void largeSearch(int level, int i, int least, Mode mode) {
    const State &a = states[level];
    U start = i == int(primes.size()) ? cap + 1 : primes[i].p;
    ++terminals;
    if (mode == Single)
        twoBlocks(a, start, least);
    if (mode == Repeat)
        onlyLast(a, start, least);
    for (int j = i; j < int(primes.size());) {
        auto [p, d, g] = primes[j];
        int r = max(1, least - d - 1);
        U t = ten[d + 1];
        int end = lastIndex[d];
        for (int k = j; k < end; k++) {
            auto [p, d, g] = primes[k];
            const auto &f = high[g].floor;
            if (mode == Single) {
                U h = after(a.h, t, p);
                if (h < f[TwoMore][r])
                    break;
                extend(level, k, 1, p, h, least, mode, true);
            } else
                break;
        }
        for (int k = j; k < end; k++) {
            auto [p, d, g] = primes[k];
            U floor = high[g].floor[mode == Single ? Single : Repeat][r];
            U power = U(p) * p;
            if (after(a.h, t, power) < floor)
                break;
            for (int e = 2; e <= 9 && power <= 20000000UL * t; e++) {
                U h = after(a.h, t, power);
                if (h < floor)
                    break;
                extend(level, k, e, power, h, least, mode, true);
                if (power > 20000000UL * t / p)
                    break;
                power *= p;
            }
        }
        j = end;
    }
}
// least is a lower bound on the remaining suffix length. After a short
// interval has been exhausted we increase it even if the old bound was loose.
void search(int level, int i, int least, Mode mode) {
    const State &a = states[level];
    const U h = a.h;
    ++calls;
    maxOrder = max(maxOrder, a.order);
    maxLevel = max(maxLevel, level);
    assert(least >= 1 && least < D && h <= (mode == Single ? 200000UL : 30000000UL) * S);
    bool smallRange = i < endSmall;
    const auto &f = smallRange
                        ? low[i].floor
                        : high[i == int(primes.size()) ? high.size() - 1 : primes[i].group].floor;
    if (f[mode][least] > h)
        return;
    U start = i == int(primes.size()) ? cap + 1 : primes[i].p;
    least = max(least, (mode == Repeat ? 1 : 2) * minBlock(start));
    if (f[mode][least] > h)
        return;
    bool need = mode == Single;
    if (need || f[Cubic][least] <= h) {
        if (a.order >= least) {
            integerTest(a, start, a.order, least, need);
            least = a.order + 1;
            if (f[mode][least] > h)
                return;
        }
    }
    if (!need && f[Cubic][least] > h) {
        ++squares;
        U rem = mpz_fdiv_ui(a.m.z, 5);
        if (rem != 2 && rem != 3)
            return;
        int two = min(D - 1, a.order + a.len - 1);
        if (two >= least) {
            squareTest(a, start, two, least);
            if (two - 1 >= least)
                squareTest(a, start, two - 1, least);
            least = two + 1;
            if (f[mode][least] > h)
                return;
        }
    }
    if (smallRange) {
        for (int j = i; j < endSmall; j++) {
            auto [p, d, g] = primes[j];
            if (low[j].floor[mode][least] > h)
                return;
            int k = max(1, least - d - 1);
            U t = ten[d + 1];
            auto &nr = low[j + 1].floor;
            if (need) {
                U u = after(h, t, p);
                if (u >= nr[Repeat][k])
                    extend(level, j, 1, p, u, least, mode, false);
            }
            U floor = nr[mode][k], power = U(p) * p;
            for (int e = 2; e <= 9 && power <= 20000000UL * t; e++) {
                U u = after(h, t, power);
                if (u < floor) {
                    if (!need && e == 2 && d + 1 >= least && u >= S)
                        extend(level, j, e, power, u, least, mode, false);
                    break;
                }
                extend(level, j, e, power, u, least, mode, false);
                power *= p;
            }
        }
        i = endSmall;
        if (low[i].floor[mode][least] > h)
            return;
    }
    largeSearch(level, i, least, mode);
}
void report() {
    fprintf(stderr,
            "prefixes=%lu nodes=%lu int=%lu sq=%lu pure=%lu near=%lu filter=%lu parse=%lu end=%lu "
            "pair=%lu direct=%lu quot=%lu alone=%lu hits=%lu depth=%d order=%d CPU=%.2f\n",
            prefixes, calls, shortChecks, rootChecks, squares, nearCount, filtered, parseCount,
            terminals, pairs, direct, quotients, alone, matches, maxLevel, maxOrder,
            double(clock()) / CLOCKS_PER_SEC);
    fflush(stderr);
}
// Small primes use exponents up to 33. 2 is compulsory and cannot
// be the singleton. 5 is absent. big counts two-digit exponents.
void prefix(int i, I m, I a, int len, int big, bool need, int last) {
    if (i == countSmall) {
        if (!need && last == 2 && a == m) {
            puts("SMALL MATCH");
            ++matches;
        }
        if (m > (a + 1) * (need ? 100 : 1))
            return;
        ++prefixes;
        auto &b = states[0];
        put(b.m.z, m);
        put(b.a.z, a);
        b.len = len;
        b.order = logFloor(b.m.z);
        mpz_add_ui(x.z, b.a.z, 1);
        mpz_mul_ui(x.z, x.z, S);
        mpz_cdiv_q(y.z, x.z, b.m.z);
        b.h = mpz_get_ui(y.z);
        assert(mpz_fits_ulong_p(y.z));
        search(0, 0, 1, need ? Single : Repeat);
        if (prefixes % 250000 == 0)
            report();
        return;
    }
    if (i)
        prefix(i + 1, m, a, len, big, need, last);
    int p = small[i], d = digits(p);
    I x = m, A = a * ten[d] + p;
    for (int e = 1; e <= 33; e++) {
        if (e >= 10 && big >= 2)
            break;
        if (x > ~I(0) / p)
            break;
        x *= p;
        if (e == 1 && (!need || !i))
            continue;
        bool s = need && e != 1;
        I code = A * (e < 10 ? 10 : 100) + e;
        I bound = (code + 1) * inv[i + 1] * (s ? 100 : 1);
        if (x > bound) {
            if (e >= 10)
                break;
            continue;
        }
        prefix(i + 1, x, code, len + d + 1 + (e >= 10), big + (e >= 10), s, e);
    }
}
int main(int argc, char **argv) {
    if (argc > 2 || (argc == 2 && strcmp(argv[1], "0") && strcmp(argv[1], "1"))) {
        fprintf(stderr, "usage: square [0|1]\n");
        return 2;
    }
    if (argc == 2)
        goal = atoi(argv[1]);
    init();
    fprintf(stderr, "mode=%d tiers=%zu small=%d\n", goal, high.size(), endSmall);
    prefix(0, 1, 0, 0, 0, goal, 0);
    report();
    return int(matches != 0);
}
