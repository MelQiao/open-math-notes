#define main init_original
#include "Repeated.cpp"
#undef main

int main() {
    char a[] = "test", b0[] = "28", b1[] = "15";
    char *argv[] = {a, b0, b1};
    assert(init_original(3, argv) == 0);
    int nn, z;
    L p, A, B;
    unsigned got = 0;
    k = 6;
    while (scanf("%d%d%llu%llu%llu%d", &nn, &b, &p, &A, &B, &z) == 6) {
        D = 1;
        while (t[D] <= p)
            ++D;
        lb = len(b);
        W = t[D + lb];
        pmin = max<I>(t[D - 1], primes[k - 1]);
        pmax = t[D] - 1;
        minimum = 1;
        for (int j = 0; j < b; j++)
            minimum *= pmin;
        L old = hits;
        dfs(k - nn, A, B, 28 - z, 7, 1);
        if (hits <= old) {
            fprintf(stderr, "Missing %d %d %llu %llu %llu %d\n", nn, b, p, A, B, z);
            return 1;
        }
        got++;
    }
    fprintf(stderr, "tested %u reached %llu short %llu passed %llu masked %zu testedSquare %llu\n",
            got, hits, shortTests, passedTests, maskTests, squareTests);
    return got == 0;
}
