// Check long candidates for 2 <= m <= 10^6. See OtherReadings.md.
#ifdef NDEBUG
#error "Assertions required"
#endif
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
using L = int64_t;

bool unit(int d) { return d == 1 || d == 3 || d == 7 || d == 9; }

struct Decimal {
    int b, f;
    vector<int> x, d, rank, state, time;
    Decimal(int m, int a) : b(m - 10) {
        int u = 10 * a;
        assert(u < b && b <= 10 * u && gcd(10 * u, b) == 1);
        do {
            rank.push_back(int(x.size()));
            x.push_back(u);
            d.push_back(10 * u / b);
            u = 10 * u % b;
        } while (u != 10 * a);
        f = int(x.size());
        sort(rank.begin(), rank.end(), [&](int i, int j) { return x[i] < x[j]; });
        for (int r : rank)
            if (d[r] && d[(r + f - 1) % f] == 1 && unit(d[(r + 2 * f - 2) % f]))
                state.push_back(r);
        time = state;
        sort(time.begin(), time.end());
        for (int pass = 0; pass < 2; ++pass)
            for (size_t i = 0; i < state.size(); ++i)
                time.push_back(time[i] + (pass + 1) * f);
    }

    int rate(int B) const {
        // Only one batch of widths is stored at a time.
        const int block = min(f, 2048);
        vector<vector<pair<int, int>>> edges(block);
        vector<int> score(f);
        for (int round = 0; round < 5; ++round) {
            auto before = score;
            int peak = 0;
            for (int lo = 1; lo <= f; lo += block) {
                int hi = min(f, lo + block - 1);
                for (auto &row : edges)
                    row.clear();
                for (int r : state) {
                    auto it = lower_bound(time.begin(), time.end(), r + lo + 1);
                    for (; it != time.end() && *it <= r + hi + 1; ++it) {
                        int i = *it - r - 1;
                        edges[i - lo].emplace_back(r, *it % f);
                    }
                }
                for (int i = lo; i <= hi; ++i) {
                    for (auto [r, t] : edges[i - lo]) {
                        score[t] = max(score[t], max(score[r], i) + B);
                        peak = max(peak, score[t] - i);
                        if (peak > 30 * B)
                            return -1;
                    }
                }
            }
            for (int r : state)
                score[r] = max(0, score[r] - f);
            if (before == score)
                return 2 + (peak + B - 1) / B;
        }
        return -1;
    }

    // Allow a reset to any rotation after a repeated factor.
    int early(int J, int T) const {
        vector<int> score(f);
        vector<pair<int, int>> updates;
        int floor = 0;
        L mul = 1;
        for (int i = 1; i <= J; ++i) {
            if (i < 6)
                mul *= 10;
            for (int j = 0; j < f;) {
                int k = j + 1;
                while (i < 6 && k < f && mul * x[rank[k]] / b == mul * x[rank[j]] / b)
                    ++k;
                updates.clear();
                int reset = floor;
                for (int t = j; t < k; ++t) {
                    int r = rank[t];
                    if (!d[r] || !unit(d[(r + i - 1) % f]))
                        continue;
                    int top = max(score[r], floor);
                    reset = max(reset, top + 3 * T + 1 - (T - 1) * i);
                    if (d[(r + i) % f] == 1)
                        updates.emplace_back((r + i + 1) % f, top + i + 2 * T + 1);
                }
                for (auto [r, y] : updates)
                    score[r] = max(score[r], y);
                floor = reset;
                j = k;
            }
        }
        return max(floor, *max_element(score.begin(), score.end()));
    }

    bool certify(int m, int a, int B) const {
        int C = rate(B);
        if (C < 0)
            return false;
        int T = 2 * C + 2, h = 2 * T + 1;
        int J = (C * h + 3 * T + 1) / (T - 1 - C);
        assert(6 <= J && J < 200);
        int E = early(J, T);
        // For W=sqrt(D) >= 1000, I <= 3.5 W.
        // Evaluate the quadratic upper bound divided by D at W=1000.
        L I = 3500;
        L total = I * (I - 1 + 2 * h) + 2 * B * ((C + 4) * (I + h) + E + T);
        cout << m << ' ' << a << ' ' << f << ' ' << state.size() << ' ' << B << ' ' << C << ' ' << J
             << ' ' << E << ' ' << total << ' ' << 2 * B * 1000000 << endl;
        return total < 2 * B * 1000000;
    }
};

int main() {
    string header;
    getline(cin, header);
    int64_t m, a, p, d;
    int count = 0;
    while (cin >> m >> a >> p >> d) {
        if (m > 1000000)
            continue;
        Decimal word(m, a);
        bool ok = word.certify(m, a, 8) || word.certify(m, a, 7) || word.certify(m, a, 9);
        if (!ok)
            cerr << "failed " << m << endl;
        else
            ++count;
    }
    assert(cin.eof() && count == 25);
}
