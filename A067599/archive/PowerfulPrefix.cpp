// A067599. n = m q where m > 10^14 is powerful and q is a larger prime.
// Cover n < 10^50 or q < 10^15. See PowerfulPrefix.md. Requires GMP and LP64.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <ctime>
#include <gmp.h>
#include <vector>
using namespace std;
using U = unsigned long;
using I = __uint128_t;
static_assert(sizeof(U) == 8);
constexpr U S = 10000000000UL, inf = 100000000UL * S;
constexpr int stop = 317, cap = 450000, D = 200;
U ten[19];
struct Big {
    mpz_t z;
    Big() { mpz_init2(z, 1536); }
    ~Big() { mpz_clear(z); }
    Big(const Big &) = delete;
    Big &operator=(const Big &) = delete;
};
Big tenZ[D + 1], x, y, z;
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
    U h; // upper bound for S*100*(A+1)/M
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
enum Mode { Repeat = 0, TwoMore = 1 };
using Row = array<U, D + 1>;
struct Bounds {
    Row floor[2];
};
vector<Bounds> low, high;
U prefixes;
int digits(U p) {
    int d = 1;
    while (p >= ten[d])
        ++d;
    return d;
}
// Lower bounds on the product of weights at scale S, for a suffix of length >= L.
// At and above 317 relax strict order, allowing the same prime more than once.
void largeBounds(int p, Bounds &b) {
    auto &f = b.floor;
    for (int l = 0; l <= D; l++) {
        f[Repeat][l] = l ? inf : S;
        f[TwoMore][l] = inf;
        for (int d = digits(p); d <= 10; d++) {
            U q = max(U(p), ten[d - 1]), w = q * q, t = ten[d + 1];
            if (l)
                f[Repeat][l] = min(f[Repeat][l], minPrice(f[Repeat][max(0, l - d - 1)], w, t));
        }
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
    for (int i = 0; i <= D; i++)
        mpz_ui_pow_ui(tenZ[i].z, 10, i);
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
        }
    }
    for (const auto &b : low) {
        const auto &r = b.floor[Repeat];
        assert(is_sorted(r.begin(), r.end()) && r[D] > 1000000UL * S);
    }
    // The early exits within a decimal width require monotonicity in
    // the minimum available prime as well as in the required length.
    for (size_t i = 1; i < high.size(); ++i)
        for (int mode : {Repeat, TwoMore})
            for (int l = 0; l <= D; ++l)
                assert(high[i - 1].floor[mode][l] <= high[i].floor[mode][l]);
    for (const auto &b : high)
        for (int mode : {Repeat, TwoMore}) {
            assert(is_sorted(b.floor[mode].begin(), b.floor[mode].end()));
            assert(b.floor[mode][D] > 1000000UL * S);
        }
}
int logFloor(mpz_srcptr n) {
    int d = mpz_sizeinbase(n, 10) - 1;
    assert(d < D);
    return d - int(mpz_cmp(n, tenZ[d].z) < 0);
}
constexpr int oddPrimes[] = {3, 7, 11, 13, 17, 19, 23, 29, 31};
U ic[10];
I P[39];
constexpr int Q = 15, L = 50, H = 14;
I K;
U countEarly, countHits, visits, scans, primesTried, widetried, multiples, termCalls, longOnes,
    decoded;
U maxO = 0, maxL = 0;
vector<unsigned> tailprime;
void alert(const State &s, const char *which, U r, int e, int d) {
    ++countHits;
    gmp_printf("CHECK %s M=%Zd A=%Zd r=%lu e=%d d=%d\n", which, s.m.z, s.a.z, r, e, d);
    fflush(stdout);
}
// Check a necessary condition, leaving primality of the last factor for any hits.
void parseLarge(const State &s, int i, int w, mpz_srcptr y, mpz_srcptr code, U lo) {
    if (w < 2 || digits(lo) > w - 1)
        return;
    if (w - 1 <= Q || w + i <= L) {
        mpz_mul_ui(x.z, y, 10);
        mpz_add_ui(x.z, x.z, 1);
        if (!mpz_cmp(x.z, code) && mpz_cmp_ui(y, lo) >= 0)
            alert(s, "short", 0, 0, w - 1);
    }
    for (int k = digits(lo); k <= 9 && 2 * k + 2 <= w; k++) {
        mpz_tdiv_q(x.z, code, tenZ[w - k - 1].z);
        U t = mpz_get_ui(x.z), p = t / 10, e = t % 10;
        if (e < 2 || p < lo || !mpz_divisible_ui_p(y, p * p) || !prime(p))
            continue;
        Big reduced, left;
        mpz_tdiv_q_ui(reduced.z, y, p * p);
        bool ok = true;
        for (U j = 2; j < e; j++)
            if (mpz_tdiv_q_ui(reduced.z, reduced.z, p)) {
                ok = false;
                break;
            }
        if (!ok)
            continue;
        mpz_tdiv_r(left.z, code, tenZ[w - k - 1].z);
        if (mpz_cmp(left.z, tenZ[w - k - 2].z) >= 0)
            parseLarge(s, i + k + 1, w - k - 1, reduced.z, left.z, p + 1);
    }
}
void parseSmall(const State &s, int i, int w, I y, I code, U lo) {
    if (w < 2 || digits(lo) > w - 1)
        return;
    if ((w - 1 <= Q || w + i <= L) && y == code / 10 && y >= lo)
        alert(s, "short", 0, 0, w - 1);
    for (int k = digits(lo); k <= 9 && 2 * k + 2 <= w; k++) {
        U t = code / P[w - k - 1], p = t / 10, e = t % 10;
        if (e < 2 || p < lo || y % (p * p) || !prime(p))
            continue;
        I reduced = y / (p * p);
        bool ok = true;
        for (U j = 2; j < e; j++)
            if (reduced % p) {
                ok = false;
                break;
            } else
                reduced /= p;
        if (!ok)
            continue;
        I left = code % P[w - k - 1];
        if (left >= P[w - k - 2])
            parseSmall(s, i + k + 1, w - k - 1, reduced, left, p + 1);
    }
}
// Pad shorter suffixes with zeros. The suffix ends in 1 before padding,
// and M is coprime to 10, so the quotient loses exactly the same padding.
void shortTest(const State &s, int w, U lo) {
    if (w < 1 + digits(lo) || s.len + w < H + 1)
        return;
    ++countEarly;
    mpz_mul(x.z, s.a.z, tenZ[w].z);
    mpz_tdiv_qr(y.z, z.z, x.z, s.m.z);
    mpz_sub(z.z, s.m.z, z.z);
    if (mpz_cmp(z.z, tenZ[w].z) >= 0 || mpz_cmp(z.z, tenZ[w - 1].z) < 0)
        return;
    U tail = mpz_fdiv_ui(z.z, ten[18]);
    int pad = 0;
    if (tail == 0) {
        mpz_set(x.z, z.z);
        while (!tail) {
            mpz_divexact_ui(x.z, x.z, ten[18]);
            pad += 18;
            tail = mpz_fdiv_ui(x.z, ten[18]);
        }
    }
    while (tail % 10 == 0) {
        tail /= 10;
        ++pad;
    }
    if (tail % 10 != 1 || w - pad < 1 + digits(lo))
        return;
    ++decoded;
    mpz_add_ui(y.z, y.z, 1);
    if (pad) {
        mpz_divexact(z.z, z.z, tenZ[pad].z);
        mpz_divexact(y.z, y.z, tenZ[pad].z);
        w -= pad;
    }
    if (w <= 38 && mpz_sizeinbase(y.z, 2) <= 128)
        parseSmall(s, s.len, w, get(y.z), get(z.z), lo);
    else
        parseLarge(s, s.len, w, y.z, z.z, lo);
}
// No repeated block remains. Check (m-10) | a(m)*10^(d+1)+1.
void last(const State &s, int d0, int d1) {
    if (d1 < d0 || s.len < H - 1)
        return;
    assert(s.order <= 36 && s.len <= 37);
    I m = get(s.m.z), a = get(s.a.z);
    if (m <= K || m <= 10 * a + 10 || m > 100 * a + 10)
        return;
    ++longOnes;
    I b = m - 10, x = 10 * a;
    for (int d = 1; d <= d1; d++) {
        x = (x * 10) % b;
        if (x == b - 1 && d >= d0)
            alert(s, "last", 0, 0, d);
    }
}
// One repeated block r^e and then q^1. Scan primes r, or directly
// enumerate the (few) multiples of M in the decimal interval.
struct Tail {
    const State &s;
    I m, c;
    U beg, end;
    int e, k, d0, d;
    void verify(U r, int j, I q, const char *tag) const {
        if (q <= r || q < P[j - 1] || q >= P[j])
            return;
        // This preliminary filter intentionally uses arithmetic modulo 2^128.
        I b = m;
        for (int i = 0; i < e; i++)
            b *= r;
        if ((b - 10) * q != (c + 10 * r) * P[j + 1] + 1)
            return;
        if (!prime(r))
            return;
        mpz_set(x.z, s.m.z);
        for (int u = 0; u < e; ++u)
            mpz_mul_ui(x.z, x.z, r);
        mpz_sub_ui(x.z, x.z, 10);
        put(z.z, q);
        mpz_mul(x.z, x.z, z.z);
        mpz_mul_ui(y.z, s.a.z, ten[k + 1]);
        mpz_add_ui(y.z, y.z, e + 10 * r);
        mpz_mul(y.z, y.z, tenZ[j + 1].z);
        mpz_add_ui(y.z, y.z, 1);
        if (!mpz_cmp(x.z, y.z))
            alert(s, tag, r, e, j);
    }
    // Newton iteration gives the inverse of the odd denominator modulo 2^64
    // or 2^128. A true q is below that modulus. Verify any match using GMP.
    template <class T> void scan() {
        auto a = lower_bound(tailprime.begin(), tailprime.end(), beg);
        auto b = upper_bound(a, tailprime.end(), end);
        if (sizeof(T) == 16)
            widetried += b - a;
        else
            primesTried += b - a;
        T t = P[d0 + 1], v0 = T(c) * t, f = t * 10;
        T y0 = P[d0];
        for (; a != b; a++) {
            T r = *a, den = T(m) * r * r;
            for (int j = 2; j < e; j++)
                den *= r;
            den -= 10;
            T inv = den;
            for (int j = 0; j < (sizeof(T) == 8 ? 5 : 6); j++)
                inv *= 2 - den * inv;
            T y = (v0 + f * r) * inv, goal = y0;
            for (int j = d0; j <= d; j++) {
                if (y + inv < goal)
                    verify(r, j, y + inv, "scan");
                y *= 10;
                goal *= 10;
            }
        }
    }
    void walk() {
        I F = P[d + 2], B = P[d];
        I rem;
        if (s.len + k + 1 + d + 1 <= 38)
            rem = c * P[d + 1] % m;
        else {
            mpz_mul_ui(x.z, s.a.z, ten[k + 1]);
            mpz_add_ui(x.z, x.z, e);
            mpz_mul(x.z, x.z, tenZ[d + 1].z);
            mpz_mod(z.z, x.z, s.m.z);
            rem = get(z.z);
        }
        I j = (rem + beg * F + B + m - 1) / m, stop = (rem + end * F + 10 * B - 1) / m;
        if (j > stop)
            return;
        multiples += stop - j + 1;
        for (I v = m * j - rem; j <= stop; j++, v += m) {
            I w = v % F;
            if (w < B || w >= 10 * B)
                continue;
            int h = 0;
            while (w % 10 == 0)
                w /= 10, ++h;
            if (w % 10 != 1 || h > d - d0)
                continue;
            U r = v / F;
            if (r >= beg && r <= end)
                verify(r, d - h, w / 10, "walk");
        }
    }
    void run() {
        ++scans;
        if (d <= 26 && m > 20 * P[d + 2])
            walk();
        else if (d <= 17)
            scan<U>();
        else
            scan<I>();
    }
};
U rootBound(I m, int e, U x, U y, I target) {
    // The smallest integer r in [x,y) with m*r^e > target; return y if absent.
    while (x < y) {
        U z = (x + y) / 2;
        I v = m;
        for (int j = 0; j < e && v <= target; j++)
            v *= z;
        if (v > target)
            y = z;
        else
            x = z + 1;
    }
    return x;
}
// The final repeated block must give 10*code+10 < M*r^e <= 100*code+10.
// Relax the interval using the two extreme possible values for code.
void terminal(const State &s, U start, int least) {
    ++termCalls;
    if (s.order >= max(L - s.len, Q + 11) || s.len + 10 < H - 1)
        return;
    assert(s.len <= 33 && s.order <= 31);
    I m = get(s.m.z), a = get(s.a.z);
    for (int k = max({digits(start), H - s.len - 2, L - s.len >= least ? 1 : least - Q - 2});
         k <= 9; k++) {
        int d = max(Q, L - s.len - k - 2);
        int d0 = max(k, least - k - 2);
        if (d0 > d)
            continue;
        U l = max(start, ten[k - 1]), t = ten[k + 1], r = ten[k];
        if (I(l) * l * S > I(s.h) * t)
            continue;
        assert(d <= 36);
        I top, lower;
        if (s.len + k + 3 <= 38) {
            top = (a + 1) * t * 100 + 10;
            if (top <= K)
                continue;
            lower = max(K, a * t * 10 + 10);
            top /= m;
            lower /= m;
        } else {
            mpz_add_ui(x.z, s.a.z, 1);
            mpz_mul_ui(x.z, x.z, t * 100);
            mpz_add_ui(x.z, x.z, 10);
            mpz_tdiv_q(x.z, x.z, s.m.z);
            top = get(x.z);
            mpz_mul_ui(x.z, s.a.z, t * 10);
            mpz_add_ui(x.z, x.z, 10);
            mpz_tdiv_q(x.z, x.z, s.m.z);
            lower = max(K / m, get(x.z));
        }
        I y = l;
        assert(top < P[25]);
        for (int e = 2; e < 10; e++) {
            y *= l;
            if (y > top)
                break;
            U u = rootBound(1, e, l, r, lower);
            if (u == r)
                continue;
            U v = rootBound(1, e, u, r, top);
            if (u < v)
                Tail{s, m, a * t + e, u, v - 1, e, k, d0, d}.run();
        }
    }
}
void descend(int level, int i);
void extendQ(int level, int i, int e, U power, U h) {
    auto &a = states[level];
    auto &b = states[level + 1];
    auto [p, d, g] = primes[i];
    mpz_mul_ui(b.m.z, a.m.z, power);
    mpz_mul_ui(b.a.z, a.a.z, ten[d + 1]);
    mpz_add_ui(b.a.z, b.a.z, 10 * p + e);
    b.h = h;
    b.len = a.len + d + 1;
    int u = a.order + digits(power) - 1;
    assert(u + 1 < D);
    b.order = u + (mpz_cmp(b.m.z, tenZ[u + 1].z) >= 0);
    descend(level + 1, i + 1);
}
void descend(int level, int i) {
    ++visits;
    const auto &s = states[level];
    U h = s.h;
    int n = s.len, o = s.order;
    maxO = max(maxO, U(o));
    maxL = max(maxL, U(n));
    U start = i == int(primes.size()) ? cap + 1 : primes[i].p;
    shortTest(s, o, start);
    int least = o + 1;
    // All cases up to o suffix digits were tested. If the total width must
    // exceed L, the last prime uses at most Q digits. The other blocks
    // therefore need at least o-Q digits.
    int l = (n + o >= L) ? max(0, o - Q) : 0;
    const auto &f = i < endSmall
                        ? low[i].floor
                        : high[i == int(primes.size()) ? high.size() - 1 : primes[i].group].floor;
    if (h < f[Repeat][l])
        return;
    if (!l)
        last(s, max(o, digits(start)), max(Q, L - n - 1));
    l = max(1, l);
    if (h < f[Repeat][l])
        return;
    if (i < endSmall) {
        for (int j = i; j < endSmall; j++) {
            if (h < low[j].floor[Repeat][l])
                return;
            auto [p, d, g] = primes[j];
            U floor = low[j + 1].floor[Repeat][max(0, l - d - 1)];
            U power = U(p) * p, t = ten[d + 1];
            for (int e = 2; e <= 9 && power <= 2500000UL * t; e++) {
                U u = after(h, t, power);
                if (u < floor)
                    break;
                extendQ(level, j, e, power, u);
                power *= p;
            }
        }
        i = endSmall;
        start = primes[i].p;
        if (h < low[i].floor[Repeat][l])
            return;
    }
    terminal(s, start, least);
    if (h < high[i == int(primes.size()) ? high.size() - 1 : primes[i].group].floor[TwoMore][l])
        return;
    for (int j = i; j < int(primes.size());) {
        auto [p, d, g] = primes[j];
        int end = lastIndex[d];
        if (d > Q && n + 3 * d + 3 > L)
            return;
        for (int k = j; k < end; k++) {
            auto [p, d, g] = primes[k];
            U floor = high[g].floor[Repeat][max(1, l - d - 1)];
            U power = U(p) * p, t = ten[d + 1];
            if (after(h, t, power) < floor)
                break;
            for (int e = 2; e <= 9 && power <= 2500000UL * t; e++) {
                U u = after(h, t, power);
                if (u < floor)
                    break;
                extendQ(level, k, e, power, u);
                if (power > 2500000UL * t / p)
                    break;
                power *= p;
            }
        }
        j = end;
    }
}
void show() {
    fprintf(stderr,
            "d%d L%d p%lu calls%lu early%lu decode%lu last%lu tchk%lu scans%lu narrow%lu wide%lu "
            "multiples%lu order%lu n%lu hits%lu CPU%.2f\n",
            Q, L, prefixes, visits, countEarly, decoded, longOnes, termCalls, scans, primesTried,
            widetried, multiples, maxO, maxL, countHits, double(clock()) / CLOCKS_PER_SEC);
}
void smallP(int i, I m, I a, int n) {
    if (m > (a + 1) * ic[i] * 100)
        return;
    if (i == 9) {
        ++prefixes;

        auto &b = states[0];
        put(b.m.z, m);
        put(b.a.z, a);
        b.len = n;
        b.order = logFloor(b.m.z);
        mpz_add_ui(x.z, b.a.z, 1);
        mpz_mul_ui(x.z, x.z, 100 * S);
        mpz_cdiv_q(y.z, x.z, b.m.z);
        b.h = mpz_get_ui(y.z);
        assert(mpz_fits_ulong_p(y.z) && b.h < 1000000UL * S);
        // A last prime below 37 is outside the sieve used in descend.
        // It is safe to ignore the ordering constraint in this extra check.
        for (U q : oddPrimes)
            if (m > K && m * q == (a * ten[digits(q)] + q) * 10 + 1)
                alert(b, "small", q, 1, digits(q));
        descend(0, 0);
        if (prefixes % 10000 == 0)
            show();
        return;
    }
    smallP(i + 1, m, a, n);
    U p = oddPrimes[i], t = ten[digits(p)];
    I y = m * p, c = a * t + p;
    for (int e = 2; e <= 33; e++) {
        y *= p;
        I b = c * (e >= 10 ? 100 : 10) + e;
        if (y > 100 * (b + 1) * ic[i + 1] && (e >= 10 || y > 1000 * (b + 1) * ic[i + 1]))
            break;
        smallP(i + 1, y, b, n + digits(p) + 1 + (e >= 10));
    }
}
void prepare() {
    init();
    P[0] = 1;
    for (int i = 1; i <= 38; i++)
        P[i] = P[i - 1] * 10;
    K = P[H];
    constexpr int top = 100000000;
    vector<bool> comp(top + 1);
    for (int p = 3; p <= top; p += 2)
        if (!comp[p]) {
            if (p <= (top / p))
                for (int j = p * p; j <= top; j += 2 * p)
                    comp[j] = true;
            if (p >= 317)
                tailprime.push_back(p);
        }
    ic[9] = 1;
    I y = 1, z = 1;
    for (int i = 8; i >= 0; --i) {
        U p = oddPrimes[i];
        y *= ten[digits(p) + 1];
        z *= p * p;
        ic[i] = (y + z - 1) / z;
    }
}
int main() {
    prepare();
    smallP(0, 1, 0, 0);
    show();
    return countHits != 0;
}
