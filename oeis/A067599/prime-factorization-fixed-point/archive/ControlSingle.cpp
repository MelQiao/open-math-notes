#define main load_original
#include "Supplement.cpp"
#undef main
#include <random>
int digits(I x) {
    int w = 1;
    while (T[w] <= x)
        w++;
    return w;
}
int main() {
    char a[] = "ctl", b0[] = "4", b1[] = "2";
    char *argv[] = {a, b0, b1};
    assert(load_original(3, argv) == 0);
    smallMasks.init(ps);
    H = 15;
    L = 28;
    D = 13;
    N = T[L];
    K = T[H];
    mt19937_64 gen(67599);
    unsigned shortc = 0, finishc = 0, multi = 0, mask = 0, all = 0, mke[4]{};
    for (int n = 0; n < 20000; ++n) {
        int e = 1 + gen() % 3;
        unsigned start = e == 1 ? 79000 : e == 2 ? 1750 : 270;
        unsigned count = e == 1 ? 50000 : e == 2 ? 2000 : 480;
        int i = start + gen() % count;
        U p = ps[i], q = ps[i + 1 + gen() % (count / 2)];
        int k = digits(p), d = digits(q), w = k + d + 2;
        I z = 1;
        for (int j = 0; j < e; j++)
            z *= p;
        I y = z * q;
        I tail = (10 * p + e) * T[d + 1] + 10 * q + 1;
        I m = 1;
        for (int j = 0; j < w; j++)
            while (m * y % T[j + 1] != tail % T[j + 1])
                m += T[j];
        if (m * y < T[27])
            m += ((T[27] / y - m) / T[w] + 1 + gen() % 5) * T[w];
        if (m * z <= K || m * y >= N || m * y < T[27])
            continue;
        I c = (m * y - tail) / T[w];
        assert(digits(c) == L - w);
        ++all;
        U before = hits;
        if (m >= T[w]) {
            shortSuffix(m, c, w, 1, 1);
            ++shortc;
        } else {
            finish(m, c, L - w, 1, 1);
            ++finishc;
        }
        assert(before < hits);
        Range r = {m, c * T[k + 1] + e, U(ps[max(0, i - 600)]), U(ps[i + 620]), e, k, d, 1};
        if (e <= 2 && digits(r.lo) == k && digits(r.hi) == k) {
            before = hits;
            U prior = sieved;
            r.filtered(smallMasks, ps, i - 600, i + 621);
            assert(hits > before && sieved > prior);
            ++mask;
            ++mke[e];
        }
        if (m > 20 * T[d + 2]) {
            before = hits;
            r.lo = p;
            r.hi = p;
            r.multiples();
            ++multi;
            assert(hits > before);
        }
    }
    fprintf(stderr, "28 positives %u short %u finish %u multiples %u masked %u e1=%u e2=%u\n", all,
            shortc, finishc, multi, mask, mke[1], mke[2]);
}
