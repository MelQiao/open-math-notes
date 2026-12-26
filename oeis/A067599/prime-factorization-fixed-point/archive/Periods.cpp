// Short periods in a possible fixed point with last exponent one.
// Reads the prime factors of the cyclotomic values at 10. See Periods.md.
#ifdef NDEBUG
#error Assertions required
#endif
#include <algorithm>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <iostream>
#include <gmp.h>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
using U = unsigned long;
using I = __uint128_t;
static_assert(sizeof(U) == 8);
constexpr int H = 199, E = 419;
struct Big {
    mpz_t z;
    Big() { mpz_init2(z, 1536); }
    ~Big() { mpz_clear(z); }
    Big(Big const &) = delete;
    Big &operator=(Big const &) = delete;
};
Big pow10[H + 1], bb[H + 1], vv[H + 1], fac[H + 1], num, prod, k, code, p[H + 1], residue[H + 1];
int exponent[H + 1], cap[H + 1][H + 1], lengthCap[H + 1][E + 2], minEnd[10000], h;
U places[20], tested, pairs, exactCalls, roots, hits, residueCalls;
bool rejected[20];
constexpr int wheel = 3 * 7 * 11 * 13 * 17 * 19;
bool common[wheel];
bool primeEnd(int d) { return d == 1 || d == 3 || d == 7 || d == 9; }
bool impossible(U a) { return a <= 19 ? rejected[a] : common[a % wheel]; }
void init() {
    places[0] = 1;
    mpz_set_ui(pow10[0].z, 1);
    for (int i = 1; i <= H; i++) {
        mpz_mul_ui(pow10[i].z, pow10[i - 1].z, 10);
        if (i < 20)
            places[i] = places[i - 1] * 10;
    }
    rejected[0] = rejected[1] = true;
    for (int a : {3, 7, 11, 13, 17, 19}) {
        for (int i = 0; i < wheel; i += a)
            common[i] = true;
        for (int i = 2 * a; i <= 19; i += a)
            rejected[i] = true;
    }
    for (int a = 0; a < 10000; a++) {
        minEnd[a] = E + 1;
        for (int w : {10, 100, 1000}) {
            int e = a % w;
            if (e >= w / 10 && e <= E && primeEnd(a / w % 10))
                minEnd[a] = min(minEnd[a], e);
        }
    }
    // If the first prime has y digits and u is the sum of e_i - 1,
    // (9y - 10)u < 9(2b + 2), where b bounds the block count.
    for (int L = 1; L <= H; L++) {
        for (int y = 1; y < L; y++) {
            int b = L / (y + 1);
            int u = y == 1 ? E : (9 * (2 * b + 2) - 1) / (9 * y - 10);
            if (u < 1)
                break;
            cap[L][y] = min(E, 1 + u);
            for (int a = 1; a <= cap[L][y]; a++)
                lengthCap[L][a] = y;
        }
    }
}
// All splits are considered. Beyond the first block this check
// need not assume primality to reject an impossible product.
bool parses(char const *a, int n, int level) {
    if (n < 2 || a[0] == '0')
        return false;
    int upto = level ? n - 1 : lengthCap[n][1];
    auto x = p[level].z, m = residue[level].z;
    mpz_set_ui(x, 0);
    for (int i = 1; i <= upto; i++) {
        int last = a[i - 1] - '0';
        mpz_mul_ui(x, x, 10);
        mpz_add_ui(x, x, last);
        if (a[i] == '0' || !primeEnd(last))
            continue;
        if (i <= 18 && impossible(mpz_get_ui(x)))
            continue;
        if (level && mpz_cmp(x, p[level - 1].z) <= 0)
            continue;
        if (!mpz_divisible_p(m, x))
            continue;
        auto r = residue[level + 1].z;
        mpz_set(r, m);
        for (int j = i, e = 0, mult = 0; j < n && j < i + 3; j++) {
            e = e * 10 + (a[j] - '0');
            if (e > E)
                break;
            for (; mult < e; mult++) {
                if (!mpz_divisible_p(r, x))
                    break;
                mpz_divexact(r, r, x);
            }
            if (mult < e)
                break;
            if (j + 1 == n) {
                if (mpz_cmp_ui(r, 1) == 0)
                    return true;
            } else if (parses(a + j + 1, n - j - 1, level + 1))
                return true;
        }
    }
    return false;
}
// B V = 10^h - 1. The only possible encoding is k B - 10^(h-j).
void exact(mpz_srcptr b, mpz_srcptr v, int j) {
    ++exactCalls;
    mpz_fdiv_q(k.z, v, pow10[j].z);
    mpz_add_ui(k.z, k.z, 1);
    mpz_mul(code.z, k.z, b);
    mpz_sub(code.z, code.z, pow10[h - j].z);
    mpz_mul_ui(prod.z, code.z, 10);
    if (mpz_cmp(prod.z, b) >= 0)
        return;
    mpz_mul_ui(prod.z, prod.z, 10);
    if (mpz_cmp(prod.z, b) < 0)
        return;
    ++roots;
    mpz_add_ui(residue[0].z, b, 10);
    char a[H + 5];
    mpz_get_str(a, 10, code.z);
    if (parses(a, strlen(a), 0)) {
        gmp_printf("%d %d %Zd %Zd\n", h, j, b, code.z);
        fflush(stdout);
        ++hits;
    }
}
U read19(const char *s) {
    U v = 0;
    for (int j = 0; j < 19; j++)
        v = 10 * v + (s[j] - '0');
    return v;
}
// Test all possible lengths of the first prime. Uncertain digits
// force exact evaluation. The first digit of an exponent is <= that exponent.
bool plausible(mpz_srcptr b, U top, int L, int end) {
    // top differs from 10^(18-L) A by at most four units.
    if (top < places[15] || top + 4 >= places[18])
        return true;
    if (top + 4 >= places[17] && top < places[17] + 4)
        return true;
    int w = top < places[17] ? 17 : 18;
    int n = L + w - 18;
    int ymax = lengthCap[n][end];
    if (ymax > w - 1)
        return true;
    U a = top - 4, z = top + 4;
    for (int i = 1; i <= ymax; i++) {
        U y = places[w - 1 - i];
        U x = a / y;
        if ((x + 1) * y <= z)
            return true;
        int last = x % 10;
        if (!last || last > cap[n][i])
            continue;
        U q = x / 10;
        if (!primeEnd(q % 10) || impossible(q))
            continue;
        ++residueCalls;
        if ((mpz_fdiv_ui(b, q) + 10) % q == 0)
            return true;
    }
    return false;
}
void leaf(mpz_srcptr b, mpz_srcptr v) {
    ++tested;
    if ((tested & ((U(1) << 28) - 1)) == 0) {
        fprintf(stderr, "progress %d %lu %.2f\n", h, tested, double(clock()) / CLOCKS_PER_SEC);
    }
    if (mpz_cmp_ui(b, 210) <= 0 || mpz_cmp_ui(v, 1) == 0)
        return;
    char digits[H + 32];
    memset(digits, '0', 4);
    mpz_get_str(digits + 4, 10, v);
    int l = strlen(digits + 4), L = h - l;
    assert(l >= 1 && L >= 2);
    memset(digits + l + 4, '0', 20);
    if (L < 18) {
        for (int j = 1; j <= l; j++)
            if (digits[l + 4 - j] == '9' && digits[l + 5 - j] != '9') {
                ++pairs;
                exact(b, v, j);
            }
        return;
    }
    // Normalized leading digits of V, then a scaled reciprocal rounded down.
    U mant = read19(digits + 4);
    assert(places[18] <= mant && mant < places[19]);
    U inv = (I(places[18]) << 64) / mant;
    U b0 = mpz_fdiv_ui(b, 10000);
    // w = 10^j - (V mod 10^j) must have normalized size in (.01,.1].
    for (int j = 1; j <= l; j++) {
        const char *q = digits + l + 4 - j;
        if (q[0] != '9' || q[1] == '9')
            continue;
        ++pairs;
        U z = (q[-4] - '0') * 1000 + (q[-3] - '0') * 100 + (q[-2] - '0') * 10 + (q[-1] - '0') + 1;
        int end = minEnd[z * b0 % 10000];
        if (end > E)
            continue;
        // w is scaled to 19 fractional digits and rounded up.
        U w = places[19] - read19(q);
        U top = I(w) * inv >> 64;
        if (plausible(b, top, L, end))
            exact(b, v, j);
    }
}
void visit(int level) {
    auto b = bb[level].z, v = vv[level].z;
    if (!level) {
        leaf(b, v);
        return;
    }
    int i = level - 1;
    auto a = bb[i].z, d = vv[i].z, f = fac[i].z;
    mpz_set(a, b);
    mpz_set(d, v);
    for (int u = 0;; u++) {
        visit(i);
        if (u == exponent[i])
            break;
        mpz_mul(a, a, f);
        mpz_divexact(d, d, f);
    }
}
void run(int n, vector<vector<string>> const &factors) {
    h = n;
    vector<string> list;
    for (int i = 1; i <= h; i++)
        if (h % i == 0)
            for (auto const &s : factors[i])
                list.push_back(s);
    sort(list.begin(), list.end(), [](auto const &x, auto const &y) {
        return x.size() == y.size() ? x < y : x.size() < y.size();
    });
    mpz_sub_ui(num.z, pow10[h].z, 1);
    mpz_set_ui(prod.z, 1);
    int cnt = 0;
    U total = 1;
    for (unsigned i = 0; i < list.size();) {
        auto &s = list[i];
        int e = 0;
        do {
            ++e;
            ++i;
        } while (i < list.size() && list[i] == s);
        assert(cnt < H && mpz_set_str(fac[cnt].z, s.c_str(), 10) == 0);
        exponent[cnt] = e;
        total *= e + 1;
        for (int j = 0; j < e; j++)
            mpz_mul(prod.z, prod.z, fac[cnt].z);
        ++cnt;
    }
    assert(cnt && mpz_cmp(prod.z, num.z) == 0);
    mpz_set_ui(bb[cnt].z, 1);
    mpz_set(vv[cnt].z, num.z);
    tested = pairs = roots = exactCalls = hits = residueCalls = 0;
    double start = double(clock()) / CLOCKS_PER_SEC;
    visit(cnt);
    assert(tested == total);
    fprintf(stderr, "h=%d total=%lu pairs=%lu mods=%lu exact=%lu roots=%lu hits=%lu CPU=%.3f\n", h,
            total, pairs, residueCalls, exactCalls, roots, hits,
            double(clock()) / CLOCKS_PER_SEC - start);
}
int main(int argc, char **argv) {
    assert(argc == 3);
    int low = atoi(argv[1]), high = atoi(argv[2]);
    assert(1 <= low && low <= high && high <= H);
    init();
    vector<vector<string>> factors(H + 1);
    string s;
    for (int n = 1; n <= high; n++) {
        assert(getline(cin, s));
        istringstream line(s);
        int x;
        assert(line >> x && x == n);
        while (line >> s)
            factors[n].push_back(s);
    }
    for (int n = low; n <= high; n++)
        run(n, factors);
}
