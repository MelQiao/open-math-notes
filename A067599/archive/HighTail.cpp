// Fixed points with a prescribed number of singleton blocks (0, 1 or 2),
// and the final prime raised to an exponent of at least 3.
#include <algorithm>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <gmp.h>
#include <vector>
using namespace std;
using U = unsigned long;
using I = __uint128_t;
static_assert(sizeof(U) == 8);
constexpr int W = 170, P = 100000;
constexpr U S = 100000000, INF = 30000000000UL * S;
constexpr int bases[] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31};
constexpr int N = sizeof(bases) / sizeof(int);
constexpr U factor[] = {1, 100, 10000};
U ic[N + 1], t[19];
struct Big {
    mpz_t z;
    Big() { mpz_init2(z, 1280); }
    ~Big() { mpz_clear(z); }
};
void put(mpz_ptr x, I n) {
    mpz_set_ui(x, n >> 64);
    mpz_mul_2exp(x, x, 64);
    mpz_add_ui(x, x, U(n));
}
struct State {
    Big m, a;
    U h;
    int len, order;
};
State s[W + 1];
Big powers[W + 1], x, y, z;
struct Prime {
    int p, d;
};
vector<Prime> ps;
bool comp[P + 1];
int at[6];
// c = 0, 1 or 2 classifies the terminal exponent. Each table entry
// is a lower bound for the normalized product of a nonempty suffix
// with exactly g singletons and at least l decimal digits.
struct Bounds {
    U f[3][W + 1];
};
vector<Bounds> tables[3];
U nodes, roots, prefixes, quicks, solutions, startCalls, unitsTest, decode;
int target = 2, maxSize = 0, maxOrder = 0;
U profile[3];
int digits(U x) {
    int i = 1;
    while (x >= t[i])
        ++i;
    return i;
}
int order(mpz_srcptr x) {
    int u = mpz_sizeinbase(x, 10) - 1;
    assert(u >= 0 && u < W);
    return u - (mpz_cmp(x, powers[u].z) < 0);
}
U mul(U h, I w, U v) { return min(I(INF), h * w / v); }
U up(U h, U v, U w) { return (I(h) * v + w - 1) / w; }
void init() {
    t[0] = 1;
    for (int i = 1; i <= 18; i++)
        t[i] = t[i - 1] * 10;
    for (int i = 0; i <= W; i++)
        mpz_ui_pow_ui(powers[i].z, 10, i);
    I a = 1, b = 1;
    ic[N] = 1;
    for (int i = N - 1; i >= 0; i--) {
        U p = bases[i];
        a *= t[digits(p) + 1];
        b *= p * p;
        ic[i] = (a + b - 1) / b;
    }
    for (int i = 2; i <= P; i++)
        if (!comp[i]) {
            if (i <= P / i)
                for (int j = i * i; j <= P; j += i)
                    comp[j] = true;
            if (i > 31) {
                ps.push_back({i, digits(i)});
                at[digits(i)] = ps.size();
            }
        }
    int n = ps.size();
    for (int c = 0; c < 3; c++) {
        auto &table = tables[c];
        table.resize(n + 1);
        for (int g = 0; g <= 2; g++)
            for (int l = 0; l <= W; l++)
                table[n].f[g][l] = INF;
        for (int j = n; j-- > 0;) {
            U p = ps[j].p, w = ps[j].d + 1, v = t[w];
            I u = p * p * p;
            for (int z = 0; z < c; z++)
                u *= p;
            U last = mul(S, u, v);
            for (int g = 0; g <= 2; g++)
                for (int l = 0; l <= W; l++) {
                    int k = max(0, l - int(w));
                    U y = min(table[j + 1].f[g][l], mul(table[j + 1].f[g][k], p * p, v));
                    if (!g && l <= int(w))
                        y = min(y, last);
                    if (g)
                        y = min(y, mul(table[j + 1].f[g - 1][k], p, v));
                    table[j].f[g][l] = y;
                }
        }
        for (int g = 0; g <= 2; g++)
            for (int j = 0; j < n; j++) {
                assert(is_sorted(table[j].f[g], table[j].f[g] + W + 1));
                assert(table[j].f[g][W] > (INF / 11 * 10) / factor[g]);
            }
    }
}
void hit(const State &b, const char *tag, U p = 0, int e = 0) {
    ++solutions;
    gmp_printf("MATCH %s M=%Zd A=%Zd p=%lu e=%d\n", tag, b.m.z, b.a.z, p, e);
    fflush(stdout);
}
bool allowed(int c, int e) {
    return e >= 3 && e <= 9 && (e % 5 == 0 ? 2 : e % 2 == 0 ? 1 : 0) == c;
}
void readSuffix(const State &b, int lo, int g, int c, int w, mpz_srcptr product, mpz_srcptr code) {
    for (int d = digits(lo); d <= 5 && d + 1 <= w; d++) {
        int left = w - d - 1;
        mpz_tdiv_q(x.z, code, powers[left].z);
        U term = mpz_get_ui(x.z);
        int p = term / 10, e = term % 10;
        if (p < lo || !e || comp[p] || g < (e == 1) || !mpz_divisible_ui_p(product, p))
            continue;
        Big y;
        mpz_set(y.z, product);
        bool ok = true;
        for (int j = 0; j < e; j++)
            if (mpz_tdiv_q_ui(y.z, y.z, p)) {
                ok = false;
                break;
            }
        if (!ok)
            continue;
        if (!left) {
            if (!g && allowed(c, e) && mpz_cmp_ui(y.z, 1) == 0)
                hit(b, "short", p, e);
        } else if (left >= d + 1 && mpz_cmp_ui(y.z, p) > 0) {
            Big v;
            mpz_tdiv_r(v.z, code, powers[left].z);
            if (mpz_cmp(v.z, powers[left - 1].z) >= 0)
                readSuffix(b, p + 1, g - (e == 1), c, left, y.z, v.z);
        }
    }
}
// Any shorter suffix can be padded by zeros to this width. At most one
// multiple of the prefix product lies in the padded interval. A terminal
// exponent from 3 to 9 ensures that the padding is unambiguous.
void shortTest(const State &b, int lo, int g, int c, int w) {
    ++quicks;
    mpz_mul(x.z, b.a.z, powers[w].z);
    mpz_tdiv_qr(y.z, z.z, x.z, b.m.z);
    mpz_sub(z.z, b.m.z, z.z);
    if (mpz_cmp(z.z, powers[w].z) >= 0 || mpz_cmp(z.z, powers[w - 1].z) < 0)
        return;
    ++unitsTest;
    U r = mpz_fdiv_ui(z.z, t[18]);
    int pad = 0;
    if (!r) {
        mpz_set(x.z, z.z);
        do {
            mpz_divexact_ui(x.z, x.z, t[18]);
            pad += 18;
            r = mpz_fdiv_ui(x.z, t[18]);
        } while (!r);
    }
    while (r % 10 == 0)
        ++pad, r /= 10;
    if (!allowed(c, r % 10) || w - pad < (g + 1) * (1 + digits(lo)))
        return;
    mpz_add_ui(y.z, y.z, 1);
    if (pad) {
        if (!mpz_divisible_p(y.z, powers[pad].z))
            return;
        mpz_divexact(y.z, y.z, powers[pad].z);
        mpz_divexact(z.z, z.z, powers[pad].z);
        w -= pad;
    }
    if (mpz_even_p(y.z) || mpz_divisible_ui_p(y.z, 5))
        return;
    ++decode;
    readSuffix(b, lo, g, c, w, y.z, z.z);
}
// The equation for the terminal prime is monotone after dividing
// both sides by q. Check its only possible root, including primality.
void finish(const State &b, int i, int c, int least) {
    if (least > 6)
        return;
    // m < 10^6 and (a+1)/m <= INF/S, hence a < 3*10^16.
    assert(b.order <= 5 && mpz_fits_ulong_p(b.m.z) && mpz_fits_ulong_p(b.a.z));
    U m = mpz_get_ui(b.m.z), a = mpz_get_ui(b.a.z);
    for (int d = max(ps[i].d, least - 1); d <= 5; d++) {
        U u = max(U(ps[i].p), t[d - 1]);
        for (int e = 3 + c; e <= 9; e++) {
            if (!allowed(c, e))
                continue;
            I base = I(a) * t[d + 1] + e;
            auto compare = [&](U q) {
                I x = m, y = base + 10 * q;
                for (int l = 0; l < e && x <= y; l++)
                    x *= q;
                return (x > y) - (x < y);
            };
            if (compare(u) > 0)
                break;
            U l = u, r = t[d] - 1;
            if (compare(r) < 0)
                continue;
            ++roots;
            while (l < r) {
                U p = (l + r) / 2;
                if (compare(p) >= 0)
                    r = p;
                else
                    l = p + 1;
            }
            if (!compare(l) && !comp[l])
                hit(b, "terminal", l, e);
        }
    }
}
void searchH(int level, int i, int g, int c);
void add(int level, int j, int g, int c, int e, U pwr, U h) {
    auto [p, d] = ps[j];
    auto &a = s[level];
    auto &b = s[level + 1];
    mpz_mul_ui(b.m.z, a.m.z, pwr);
    mpz_mul_ui(b.a.z, a.a.z, t[d + 1]);
    mpz_add_ui(b.a.z, b.a.z, 10 * p + e);
    b.h = h;
    b.len = a.len + d + 1;
    int u = a.order + digits(pwr) - 1;
    assert(u + 1 < W);
    b.order = u + (mpz_cmp(b.m.z, powers[u + 1].z) >= 0);
    searchH(level + 1, j + 1, g - (e == 1), c);
}
// Try each allowed next block. Within a decimal width, the remaining
// budget decreases with p and the suffix cost cannot decrease.
void searchH(int level, int i, int g, int c) {
    ++nodes;
    ++profile[g];
    const auto &table = tables[c];
    const State &b = s[level];
    maxSize = max(maxSize, b.len);
    maxOrder = max(maxOrder, b.order);
    assert(b.h <= INF / factor[g]);
    if (i >= int(ps.size()))
        return;
    int least = (g + 1) * (ps[i].d + 1);
    if (b.h < table[i].f[g][least])
        return;
    if (b.order >= least) {
        shortTest(b, ps[i].p, g, c, b.order);
        least = b.order + 1;
        if (b.h < table[i].f[g][least])
            return;
    }
    if (!g)
        finish(b, i, c, least);
    for (int j = i; j < int(ps.size());) {
        int d = ps[j].d, end = at[d], k = max(0, least - 1 - d);
        U v = t[d + 1];
        if (g)
            for (int l = j; l < end; l++) {
                U p = ps[l].p, h = up(b.h, v, p);
                if (h < table[l + 1].f[g - 1][k])
                    break;
                add(level, l, g, c, 1, p, h);
            }
        for (int l = j; l < end; l++) {
            U p = ps[l].p, pwr = p * p, low = table[l + 1].f[g][k];
            if (up(b.h, v, pwr) < low)
                break;
            for (int e = 2; e <= 9 && pwr <= 25000000000UL * v; e++) {
                U h = up(b.h, v, pwr);
                if (h < low)
                    break;
                add(level, l, g, c, e, pwr, h);
                if (pwr > 25000000000UL * v / p)
                    break;
                pwr *= p;
            }
        }
        j = end;
    }
}
void report() {
    fprintf(stderr,
            "target=%d prefixes=%lu start=%lu nodes=%lu profiles=%lu,%lu,%lu quick=%lu ends=%lu "
            "decode=%lu roots=%lu len=%d order=%d hits=%lu CPU=%.3f\n",
            target, prefixes, startCalls, nodes, profile[0], profile[1], profile[2], quicks,
            unitsTest, decode, roots, maxSize, maxOrder, solutions,
            double(clock()) / CLOCKS_PER_SEC);
}
// The cost of a future singleton may be as low as 1/100.
void prefix(int i, I m, I a, int len, int last, int g) {
    if (i == N) {
        ++prefixes;
        State &b = s[0];
        put(b.m.z, m);
        put(b.a.z, a);
        if (!g && a == m && last >= 3)
            hit(b, "small");
        int c = (m % 2 == 0) + 2 * (m % 5 == 0);
        if (c == 3)
            return;
        mpz_add_ui(x.z, b.a.z, 1);
        mpz_mul_ui(x.z, x.z, S);
        mpz_cdiv_q(y.z, x.z, b.m.z);
        assert(mpz_fits_ulong_p(y.z));
        b.h = mpz_get_ui(y.z);
        if (b.h < tables[c][0].f[g][0])
            return;
        b.len = len;
        b.order = m == 1 ? 0 : order(b.m.z);
        ++startCalls;
        searchH(0, 0, g, c);
        if (startCalls % 100000 == 0)
            report();
        return;
    }
    prefix(i + 1, m, a, len, last, g);
    U p = bases[i], d = digits(p);
    I z = a * t[d] + p, y = m;
    for (int e = 1; e <= 26 + 7 * target; e++) {
        I code = z * t[digits(e)] + e;
        if (e == 1 && !g) {
            y *= p;
            continue;
        }
        int next = g - (e == 1);
        I bound = (code + 1) * ic[i + 1] * factor[next];
        if (e >= 2 && y > bound / p && (e >= 10 || y > bound * 10 / p))
            break;
        y *= p;
        if (y <= bound)
            prefix(i + 1, y, code, len + d + digits(e), e, next);
    }
}
int main(int argc, char **argv) {
    if (argc > 1)
        target = atoi(argv[1]);
    if (target < 0 || target > 2 || argc > 2)
        return 2;
    init();
    prefix(0, 1, 0, 0, 0, target);
    report();
    return int(solutions > 0);
}
