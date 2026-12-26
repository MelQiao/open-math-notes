// Enumerate smooth fixed points by splitting at a threshold on the sum of block costs.
// All costs round down. The thresholds are only a choice of search order.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <gmp.h>
#include <vector>
using namespace std;

using U = unsigned long;
static_assert(sizeof(U) == 8);
constexpr int prime[] = {2,  3,  5,  7,  11, 13, 17, 19, 23, 29, 31,  37,  41,  43,  47,
                         53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113};
constexpr int N = size(prime), E = 237, D = 6 * N, INF = 1000000, base = 4;
int countP = N;
// Leading digit 2 if even, at most 5 if divisible by 5.
constexpr int budget[8] = {0, -52, -52, -52, -22, -52, -52, -52};
constexpr int cut[8][N + 1] = {
    {0,     0,     0,     0,     3679,  3306,  2933,  2569,  2193,  1834,  1457,
     1079,  691,   312,   -63,   -421,  -755,  -1064, -1345, -1609, -1862, -2087,
     -2308, -2526, -2724, -2930, -3263, -3489, -3778, -4222, -9999},
    {0,     0,     0,     0,     3011,  2650,  2291,  1938,  1592,  1246,  897,
     560,   216,   -134,  -463,  -785,  -1085, -1365, -1626, -1869, -2106, -2330,
     -2534, -2767, -2975, -3112, -3411, -3641, -3963, -4890, -9999},
    {0,     0,     0,     0,     3422,  3058,  2683,  2322,  1957,  1592,  1220,
     846,   470,   87,    -283,  -636,  -958,  -1260, -1540, -1804, -2042, -2297,
     -2504, -2740, -2966, -3171, -3405, -3628, -4044, -4479, -9999},
    {0,     0,     0,     0,     2793,  2418,  2038,  1668,  1285,  915,   554,
     197,   -141,  -458,  -752,  -1032, -1286, -1529, -1755, -1973, -2189, -2378,
     -2567, -2779, -2977, -3109, -3406, -3635, -3959, -5300, -9999},
    {0,     0,     0,     0,     2668,  2304,  1949,  1606,  1266,  926,   612,
     288,   -28,   -337,  -631,  -918,  -1184, -1439, -1679, -1909, -2139, -2336,
     -2532, -2748, -2948, -3156, -3394, -3714, -4019, -4654, -9999},
    {0,     0,     0,     0,     1735,  1397,  1069,  769,   468,   188,   -86,
     -348,  -615,  -859,  -1097, -1336, -1557, -1769, -1986, -2196, -2398, -2617,
     -2781, -2973, -3108, -3318, -3630, -3930, -4161, -5711, -9999},
    {0,     0,     0,     0,     -3817, -4107, -4573, -4767, -5098, -5463, -5617,
     -5902, -6046, -6185, -6340, -6542, -6670, -6793, -6899, -6899, -6899, -6899,
     -6899, -6899, -6899, -6899, -6899, -6899, -6899, -6899, -9999},
    {0,     0,     0,     0,     -214,  -440,  -646,  -835,  -1027, -1198, -1357,
     -1520, -1664, -1828, -1971, -2104, -2238, -2365, -2497, -2663, -2783, -2902,
     -3013, -3148, -3259, -3426, -3626, -3834, -4072, -6899, -9999},
};
struct Big {
    mpz_t z;
    Big() { mpz_init2(z, 2048); }
    ~Big() { mpz_clear(z); }
    Big(const Big &) = delete;
    Big &operator=(const Big &) = delete;
};
Big ten[D + 1], fact[N][E], t, x, y, z, check, code;
struct Block {
    int cost, e, len;
    U digits, shift;
};
vector<Block> blocks[N];
int cheapest[N + 1], need[N + 1][8][D + 1];
constexpr U R = 1000000;
U negInv[N][D + 1], unitInv[N][E];
int maskOf(U b) { return (b % 2 ? 0 : b % 4 ? 1 : b % 8 ? 2 : 3) + 4 * (b % 5 == 0); }

void init() {
    for (int d = 0; d <= D; d++)
        mpz_ui_pow_ui(ten[d].z, 10, d);
    for (int i = 0; i < countP; i++) {
        int p = prime[i];
        if (i >= base) {
            U a = 1;
            for (int d = 0; d <= D; d++) {
                U j = 1;
                while ((a * j + 1) % p != 0)
                    ++j;
                assert(j < U(p));
                negInv[i][d] = j;
                a = (a * 10) % p;
            }
            U inv = 1;
            while ((p * inv) % R != 1)
                ++inv;
            assert(inv < R);
            unitInv[i][0] = 1;
            for (int e = 1; e < E; e++)
                unitInv[i][e] = unitInv[i][e - 1] * inv % R;
        }
        for (int e = 0; e < E; e++) {
            mpz_ui_pow_ui(fact[i][e].z, p, e);
            if (!e) {
                blocks[i].push_back({0, 0, 0, 0, 1});
                continue;
            }
            int w = (p < 10 ? 1 : p < 100 ? 2 : 3) + (e < 10 ? 1 : e < 100 ? 2 : 3);
            // floor(100 log10(p^e)) from the exact decimal digit count of p^(100e).
            mpz_pow_ui(x.z, fact[i][e].z, 100);
            int h = int(mpz_sizeinbase(x.z, 10)) - 1;
            mpz_ui_pow_ui(y.z, 10, h);
            if (mpz_cmp(x.z, y.z) < 0)
                --h;
            int c = h - 100 * w;
            assert(c >= -200);
            blocks[i].push_back({c, e, w,
                                 U(p) * (e < 10    ? 10
                                         : e < 100 ? 100
                                                   : 1000) +
                                     e,
                                 mpz_get_ui(ten[w].z)});
        }
        sort(blocks[i].begin(), blocks[i].end(), [](Block a, Block b) { return a.cost < b.cost; });
    }
    for (int j = 0; j < 8; j++)
        for (int l = 0; l <= D; l++)
            need[countP][j][l] = INF;
    for (int i = countP - 1; i >= 0; i--) {
        cheapest[i] = cheapest[i + 1] + blocks[i].front().cost;
        for (int j = 0; j < 8; j++)
            for (int l = 0; l <= D; l++) {
                int a = INF;
                for (auto f : blocks[i]) {
                    if (f.e && f.len >= l && maskOf(f.digits) == j)
                        a = min(a, f.cost);
                    int r = need[i + 1][j][max(0, l - f.len)];
                    if (r < INF)
                        a = min(a, f.cost + r);
                }
                need[i][j][l] = a;
                if (l)
                    assert(a >= need[i][j][l - 1]);
            }
    }
}

U frontNodes, backNodes, padded, invCount, smooth, hits;
void found(int i, const char *mode, mpz_srcptr n) {
    gmp_printf("%s i=%d n=%Zd\n", mode, i, n);
    fflush(stdout);
    hits++;
}
// Decode exactly, checking that all prime factors belong to [lo,hi).
int encode(mpz_srcptr value, int lo, int hi) {
    assert(mpz_sgn(value) > 0);
    mpz_set(check.z, value);
    mpz_set_ui(code.z, 0);
    int len = 0;
    for (int i = lo; i < hi && mpz_cmp_ui(check.z, 1) > 0; i++) {
        U p = prime[i];
        int e = 0;
        while (mpz_divisible_ui_p(check.z, p)) {
            mpz_divexact_ui(check.z, check.z, p);
            if (++e >= E)
                return -1;
        }
        if (e) {
            U a = p * (e < 10 ? 10 : e < 100 ? 100 : 1000) + e;
            int w = (p < 10 ? 1 : p < 100 ? 2 : 3) + (e < 10 ? 1 : e < 100 ? 2 : 3);
            mpz_mul_ui(code.z, code.z, mpz_get_ui(ten[w].z));
            mpz_add_ui(code.z, code.z, a);
            len += w;
        }
    }
    if (mpz_cmp_ui(check.z, 1) != 0)
        return -1;
    smooth++;
    return len;
}
// Dividing floor(A*10^s/M)+1 by its exact power of ten recovers Y.
// This works even when n itself ends with zeros, since the suffix avoids 2 and 5.
void shorter(int i, mpz_srcptr M, mpz_srcptr A, int s) {
    assert(i >= base && s > 0 && mpz_cmp(M, ten[s].z) >= 0);
    padded++;
    mpz_mul(t.z, A, ten[s].z);
    mpz_fdiv_q(x.z, t.z, M);
    mpz_add_ui(x.z, x.z, 1);
    int l = s;
    while (mpz_divisible_ui_p(x.z, 10)) {
        mpz_divexact_ui(x.z, x.z, 10);
        if (--l <= 0)
            return;
    }
    if (mpz_even_p(x.z) || mpz_divisible_ui_p(x.z, 3) || mpz_divisible_ui_p(x.z, 5))
        return;
    if (encode(x.z, i, countP) != l)
        return;
    mpz_mul(y.z, M, x.z);
    mpz_mul(z.z, A, ten[l].z);
    mpz_add(z.z, z.z, code.z);
    if (mpz_cmp(y.z, z.z) == 0)
        found(i, "short", y.z);
}

void report(const char *name);
struct State {
    Big m, a;
};
State nodes[N + 1];
void forward(int i, int score, int j) {
    if (++frontNodes % 5000000000UL == 0)
        report("front");
    mpz_srcptr M = nodes[i].m.z, A = nodes[i].a.z;
    if (i >= base) {
        int limit = budget[j];
        if (mpz_cmp(M, A) == 0)
            found(i, "empty", M);
        if (i == countP || score + need[i][j][0] >= limit)
            return;
        int s = min(D, int(mpz_sizeinbase(M, 10)) - 1);
        if (mpz_cmp(M, ten[s].z) < 0)
            --s;
        bool stop = score >= cut[j][i] || s == D || score + need[i][j][s + 1] >= limit;
        if (stop) {
            if (s > 0 && score + need[i][j][1] < limit)
                shorter(i, M, A, s);
            return;
        }
    }
    for (auto b : blocks[i]) {
        if (score + b.cost + cheapest[i + 1] >= 0)
            break;
        int next = j;
        if (i == 0)
            next = min(3, b.e);
        if (i == 2 && b.e)
            next += 4;
        if (i + 1 >= base && score + b.cost + min(0, need[i + 1][next][0]) >= budget[next])
            continue;
        State &u = nodes[i + 1];
        mpz_mul(u.m.z, M, fact[i][b.e].z);
        mpz_mul_ui(u.a.z, A, b.shift);
        mpz_add_ui(u.a.z, u.a.z, b.digits);
        forward(i + 1, score + b.cost, next);
    }
}
// Each suffix of length l has product Y, encoding K, and a unique
// 0 <= M < 10^l with M*Y = A*10^l+K. Store only M, A, Y and Y^-1 mod R.
struct Back {
    Big m, a, y;
    U inv = 1;
#ifdef CHECK
    Big k;
#endif
};
Back rightSide[N + 1];
void lift(Back &v, const Back &u, int i, int len, Block b) {
    assert(i >= base && b.e > 0 && b.shift <= R);
    int p = prime[i];
    U t = ((R + b.digits - mpz_fdiv_ui(u.a.z, b.shift)) * u.inv) % b.shift;
    mpz_set(v.m.z, u.m.z);
    mpz_addmul_ui(v.m.z, ten[len].z, t);
    mpz_set(v.a.z, u.a.z);
    mpz_addmul_ui(v.a.z, u.y.z, t);
    mpz_sub_ui(v.a.z, v.a.z, b.digits);
    mpz_divexact_ui(v.a.z, v.a.z, b.shift);
    mpz_set(v.y.z, u.y.z);
    int w = len + b.len;
    for (int r = 0; r < b.e; r++) {
        U h = mpz_fdiv_ui(v.m.z, p) * negInv[i][w] % p;
        mpz_addmul_ui(v.m.z, ten[w].z, h);
        mpz_divexact_ui(v.m.z, v.m.z, p);
        mpz_addmul_ui(v.a.z, v.y.z, h);
        mpz_mul_ui(v.y.z, v.y.z, p);
    }
    v.inv = u.inv * unitInv[i][b.e] % R;
#ifdef CHECK
    mpz_mul_ui(v.k.z, ten[len].z, b.digits);
    mpz_add(v.k.z, v.k.z, u.k.z);
    assert(mpz_invert(x.z, v.y.z, ten[w].z));
    mpz_mul(x.z, x.z, v.k.z);
    mpz_mod(x.z, x.z, ten[w].z);
    assert(mpz_cmp(x.z, v.m.z) == 0);
    mpz_mul(x.z, v.y.z, v.m.z);
    mpz_submul(x.z, v.a.z, ten[w].z);
    assert(mpz_cmp(x.z, v.k.z) == 0);
    assert(mpz_fdiv_ui(v.y.z, R) * v.inv % R == 1);
#endif
}
int reach[N + 1][8];
void backward(int i, int score, int j, int len, const Back &u) {
    if (++backNodes % 2000000000UL == 0)
        report("back");
    if (len && score + cut[j][i] < budget[j]) {
        invCount++;
        if (mpz_sgn(u.m.z) && encode(u.m.z, 0, i) >= 0 && mpz_cmp(code.z, u.a.z) == 0) {
            mpz_mul(y.z, u.m.z, u.y.z);
            found(i, "long", y.z);
        }
    }
    if (i == base)
        return;
    for (auto b : blocks[i - 1]) {
        int m = len ? j : maskOf(b.digits);
        if ((len || b.e) && score + b.cost > reach[i - 1][m]) {
            if (len)
                break;
            continue;
        }
        if (!b.e)
            backward(i - 1, score, m, len, u);
        else {
            Back &v = rightSide[i - 1];
            lift(v, u, i - 1, len, b);
            backward(i - 1, score + b.cost, m, len + b.len, v);
        }
    }
}
void report(const char *name) {
    fprintf(
        stderr,
        "%s limit=%d prefix=%lu padded=%lu suffix=%lu inverse=%lu smooth=%lu hits=%lu cpu=%.2f\n",
        name, prime[countP - 1], frontNodes, padded, backNodes, invCount, smooth, hits,
        double(clock()) / CLOCKS_PER_SEC);
}
int main(int argc, char **argv) {
    if (argc > 1)
        countP = atoi(argv[1]);
    assert(base <= countP && countP <= N);
    init();
    mpz_set_ui(nodes[0].m.z, 1);
    forward(0, 0, 0);
    report("forward");
    for (int i = base; i <= countP; i++)
        for (int j = 0; j < 8; j++) {
            reach[i][j] = budget[j] - 1 - cut[j][i];
            if (i > base)
                reach[i][j] = max(reach[i][j], reach[i - 1][j] - blocks[i - 1].front().cost);
        }
    mpz_set_ui(rightSide[countP].y.z, 1);
    backward(countP, 0, 0, 0, rightSide[countP]);
    report("complete");
    return hits != 0;
}
