#include <algorithm>
// The search is exhaustive even without testing q for primality if hit=0.
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>
using namespace std;
using U = unsigned long long;
using I = __uint128_t;
I ten[40], N;
int L;
vector<unsigned> P;
U hit = 0, nodes[30], tries = 0, good = 0;
string show(I n) { return n < 10 ? to_string(unsigned(n)) : show(n / 10) + char(n % 10 + '0'); }
void finish(I m, I a, int len, int d, unsigned last) {
    if (m <= 10 * a + 10 || m > 100 * a + 11)
        return;
    ++good;
    I B = m - 10;
    // Invert B modulo 2^64. One correct bit to start, six doublings.
    U inv = 1;
    for (int j = 0; j < 6; j++)
        inv *= 2 - U(B) * inv;
    for (I t = ten[d]; d + 1 + len <= L; d++, t *= 10) {
        I num = 10 * a * t + 1;
        tries++;
        if (d >= 20 || U(num) * inv < t) {
            if (num % B != 0)
                continue;
            I q = num / B;
            if (q > last && q < t && q >= t / 10 && q * m < N) {
                hit++;
                printf("candidate %s %s %s %s\n", show(m).c_str(), show(a).c_str(), show(q).c_str(),
                       show(m * q).c_str());
            }
        }
    }
}
void visit(I m, I a, int len, size_t start, int depth) {
    ++nodes[depth];
    if (start >= P.size())
        return;
    for (unsigned e = 1;; e++) {
        int h = e < 10 ? 1 : 2;
        unsigned p0 = P[start];
        I w = m * p0;
        for (unsigned j = 0; j < e && w < N; j++)
            w *= p0;
        if (w >= N)
            break;
        // With this condition p^1 cannot be the penultimate block. If also
        // m <= 1000*a, two more first powers would still be insufficient.
        bool one = e == 1 && m <= 100 * a + 100;
        int d = 1;
        for (size_t i = start; i < P.size(); i++) {
            const U p = P[i];
            if (p >= ten[d]) {
                while (p >= ten[d])
                    d++;
            }
            if (len + 2 * d + h + 1 > L)
                break;
            if (one && len + 3 * d + h + 2 > L)
                break;
            if (one && m <= 1000 * a && m * p * p * p * p >= N)
                break;
            if (one && m * p * p * p >= N)
                break;
            I M = m * p;
            for (unsigned j = 1; j < e && M < N; j++)
                M *= p;
            if (M * p >= N)
                break;
            I A = (a * ten[d] + p) * ten[h] + e;
            if (!one)
                finish(M, A, len + d + h, d, p);
            if (len + 3 * d + h + 2 <= L && M * p * p < N)
                visit(M, A, len + d + h, i + 1, depth + 1);
        }
    }
}
int main(int argc, char **argv) {
    if (argc != 2 || (L = atoi(argv[1])) < 4 || L > 21)
        return 2;
    ten[0] = 1;
    for (int i = 1; i <= 37; i++)
        ten[i] = ten[i - 1] * 10;
    N = ten[L];
    // Without prior factors, extending p^1 or ending in p^e q with e>=2 requires p^3<N.
    // With any prefix, len>=2, so digits(p)<=(L-4)/2.
    U maxp = ten[(L - 4) / 2];
    while (I(maxp) * maxp * maxp < N)
        maxp *= 10;
    vector<bool> composite(maxp / 2 + 1);
    P.reserve(maxp / 16 + 1000);
    for (U i = 3; i <= maxp; i += 2)
        if (!composite[i / 2]) {
            if (i != 5)
                P.push_back(i);
            for (U j = i * i; j <= maxp; j += 2 * i)
                composite[j / 2] = true;
        }
    fprintf(stderr, "P=%zu\n", P.size());
    visit(1, 0, 0, 0, 0);
    for (int i = 0; nodes[i]; i++)
        printf("depth %d: %llu\n", i, nodes[i]);
    printf("L=%d good=%llu tries=%llu hit=%llu\n", L, good, tries, hit);
}
