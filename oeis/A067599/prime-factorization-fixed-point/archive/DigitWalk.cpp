// Long runs of single exponents in a periodic decimal expansion. See ShortDenominator.md.
#ifdef NDEBUG
#error "Assertions required"
#endif
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>

using namespace std;
using L = int64_t;

bool unit(int x) { return x == 1 || x == 3 || x == 7 || x == 9; }

int power(int k, int m) {
    L t = 10, z = 1;
    for (; k; k /= 2) {
        if (k % 2)
            z = z * t % m;
        t = t * t % m;
    }
    return int(z);
}

struct Orbit {
    int b, f, cap = 1;
    bool special = false;
    vector<int> x, d, states;
    Orbit(int b, int a, vector<bool> &visited) : b(b) {
        int u = a;
        do {
            assert(!visited[u]);
            visited[u] = true;
            if (u == b - 1)
                special = true;
            x.push_back(u);
            d.push_back(10 * u / b);
            u = 10 * u % b;
        } while (u != a);
        f = int(x.size());
        for (int s = 0; s < f; ++s)
            if (d[s] && d[(s + f - 1) % f] == 1 && unit(d[(s + 2 * f - 2) % f]))
                states.push_back(s);
        sort(states.begin(), states.end(), [&](int i, int j) { return x[i] < x[j]; });
        for (int s : states)
            for (int t : states) {
                int v = x[(t + f - 1) % f];
                if (gcd(x[s], v) == 1)
                    cap = max(cap, x[s] * v);
            }
    }

    // Return an additive constant, or -1 if the requested rate was not certified.
    int bound(int cycles, int rate, int cut = 0) const {
        int span = cycles * f;
        vector<int> mod;
        if (cycles > 1) {
            int limit = cycles < 10000 ? 100 : 2000;
            for (int r = 3; r < limit; r += 2) {
                if (r % 5 == 0 || power(span, b * r) != 1)
                    continue;
                bool prime = true;
                for (int j = 3; j * j <= r; j += 2)
                    if (r % j == 0)
                        prime = false;
                if (prime)
                    mod.push_back(r);
            }
        }
        vector<vector<pair<int, int>>> edge(span + 1);
        for (int s : states) {
            for (int t : states) {
                int v = x[(t + f - 1) % f];
                if (gcd(x[s], v) > 1 || x[s] * v <= cut)
                    continue;
                int start = 1 + (t - s + 3 * f - 2) % f;
                vector<bool> accept(cycles, true);
                for (int r : mod) {
                    int m = b * r, g = power(f, m);
                    L z = L(x[s]) * power(start, m) % m;
                    for (int j = 0; j < cycles; ++j) {
                        if (z == v)
                            accept[j] = false;
                        z = z * g % m;
                    }
                }
                for (int j = 0; j < cycles; ++j)
                    if (accept[j])
                        edge[start + j * f].emplace_back(s, t);
            }
        }
        // At each width subtract 1000 lazily. An accepted edge adds rate.
        vector<L> score(f);
        for (int round = 0; round < 50; ++round) {
            auto before = score;
            L peak = 0;
            for (int i = 1; i <= span; ++i) {
                L offset = 1000LL * i;
                for (auto [s, t] : edge[i]) {
                    score[t] = max(score[t], max(offset, score[s]) + rate);
                    peak = max(peak, score[t] - offset);
                }
            }
            for (int t : states)
                score[t] = max<L>(0, score[t] - 1000LL * span);
            if (before == score)
                return 2 + int((peak + rate - 1) / rate);
        }
        return -1;
    }
    void check() const {
        // One orbit needs several nested sets of edges.
        if (b == 3333 && x.front() == 371) {
            assert((states == vector<int>{1, 2, 3}));
            assert(x[0] == 371 && x[1] == 377 && x[2] == 437 && x[3] == 1037);
            for (auto [cut, rate] : vector<pair<int, int>>{
                     {0, 2700}, {139867, 3050}, {162127, 4800}, {164749, 7300}}) {
                int c = bound(cut ? 55440 : 360360, rate, cut);
                cout << "part " << cut << ' ' << rate << ' ' << c << endl;
                assert(c > 0);
            }
            return;
        }
        int rate = special ? 6000 : 4000;
        for (int cycles : {1, 60, 2520, 27720}) {
            if (cycles == 27720) {
                // Only suggests a rate. The integer check in DigitWalk.py is decisive.
                assert(!special);
                rate = max(2000, int(ceil(500 * log10(cap))) + 30);
            }
            int c = bound(cycles, rate);
            if (c > 0 && c <= 512) {
                cout << "row " << b << ' ' << x.front() << ' ' << f << ' ' << special << ' ' << cap
                     << ' ' << cycles << ' ' << rate << ' ' << c << '\n';
                return;
            }
        }
        cerr << "failed " << b << " " << x.front() << " " << cap << " " << rate << endl;
        assert(false);
    }
};
int main() {
    int count = 0;
    for (int b = 2; b <= 9999; ++b) {
        if (gcd(b, 10) != 1)
            continue;
        vector<bool> visited(b);
        for (int a = 1; a < b; ++a) {
            if (visited[a] || gcd(b, a) != 1)
                continue;
            Orbit o(b, a, visited);
            o.check();
            ++count;
        }
    }
    assert(count == 86146);
}
