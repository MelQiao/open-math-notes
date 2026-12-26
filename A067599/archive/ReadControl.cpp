// Cross-check ReadRuns.cpp by reading the literal decimal period and testing each shift.
#ifdef NDEBUG
#error "Assertions required"
#endif
#include <algorithm>
#include <cassert>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;

int main() {
    int m, a, f, count, speed, C, J, E, upper, lower;
    int ok = 0;
    while (cin >> m >> a >> f >> count >> speed >> C >> J >> E >> upper >> lower) {
        int x = 10 * a;
        vector<int> d;
        do {
            x *= 10;
            d.push_back(x / (m - 10));
            x %= (m - 10);
        } while (x != 10 * a);
        assert(int(d.size()) == f && f > 100);
        for (int j = 0; j <= f; ++j)
            d.push_back(d[j]);
        vector<int> order(f), key(f), states;
        vector<unsigned char> allowed(2 * f + 1);
        iota(order.begin(), order.end(), 0);
        for (int u : order)
            for (int j = 0; j < 6; ++j)
                key[u] = 10 * key[u] + d[u + j];
        sort(order.begin(), order.end(), [&](int u, int v) { return key[u] < key[v]; });
        for (int i = 1; i < f; ++i)
            assert(key[order[i - 1]] < key[order[i]]);
        for (int u : order)
            if (d[u] != 0 && d[f + u - 1] == 1 && gcd(d[f + u - 2], 10) == 1) {
                allowed[u] = allowed[u + f] = 1;
                states.push_back(u);
            }
        allowed[2 * f] = allowed[0];
        assert(int(states.size()) == count);
        vector<int> score(f);
        for (int r = 0;; ++r) {
            assert(r < 10);
            auto start = score;
            for (int i = 1; i <= f; ++i) {
                auto target = allowed.data() + i + 1;
                for (int u : states)
                    if (target[u]) {
                        int v = (u + i + 1) % f;
                        score[v] = max(score[v], speed + max(score[u], i));
                        assert(score[v] - i <= (C - 2) * speed);
                    }
            }
            for (int &s : score)
                s = max(0, s - f);
            if (score == start)
                break;
        }
        int T = 2 * C + 2, h = 2 * T + 1;
        assert((J + 1) * (T - 1 - C) > C * h + 3 * T + 1);
        int any = 0, scale = 100000;
        fill(score.begin(), score.end(), 0);
        for (int i = 1; i <= J; ++i) {
            // Cache entry values within a tie, even if their destinations are updated.
            int begin = 0;
            vector<int> entry(f);
            while (begin < f) {
                int end = begin + 1;
                while (end < f && key[order[begin]] / scale == key[order[end]] / scale)
                    ++end;
                for (int j = begin; j < end; ++j)
                    entry[j] = max(any, score[order[j]]);
                for (int j = begin; j < end; ++j) {
                    int u = order[j];
                    if (d[u] == 0 || gcd(d[u + i - 1], 10) > 1)
                        continue;
                    any = max(any, entry[j] + (1 + T) * (i + 1) - T * (2 * i - 2));
                    if (d[u + i] == 1) {
                        int &target = score[(u + i + 1) % f];
                        target = max(target, entry[j] + i + h);
                    }
                }
                begin = end;
            }
            scale = max(1, scale / 10);
        }
        assert(E == max(any, *max_element(score.begin(), score.end())));
        assert(upper == 3500 * (3499 + 2 * h) + 2 * speed * ((C + 4) * (3500 + h) + E + T));
        assert(lower == 2 * speed * 1000000 && upper < lower);
        cout << m << " verified" << endl;
        ok++;
    }
    assert(ok == 25);
}
