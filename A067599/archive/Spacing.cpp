// Finite upper bounds for the possible period of a denominator whose
// complementary factor has H decimal digits. See Spacing.md.
#ifdef NDEBUG
#error "Assertions required"
#endif
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using L = int64_t;
int ten(int h) {
    int x = 1;
    for (int j = 0; j < h; j++)
        x *= 10;
    return x;
}
bool unit(int d) { return d == 1 || d == 3 || d == 7 || d == 9; }
struct Word {
    int V, w, f, F;
    vector<int> x, d, rank, starts;

    Word(int V, int w) : V(V), w(w) {
        int a = w;
        do {
            rank.push_back(x.size());
            x.push_back(a);
            d.push_back(10 * a / V);
            a = 10 * a % V;
        } while (a != w);
        f = x.size();
        sort(rank.begin(), rank.end(), [&](int i, int j) { return x[i] < x[j]; });
        int u = 1;
        F = 0;
        do {
            u = u * 10 % V;
            F++;
        } while (u != 1);
        assert(F % f == 0);

        for (int r : rank) {
            if (d[r] && d[(r + f - 1) % f] == 1 && unit(d[(r + 2 * f - 2) % f])) {
                starts.push_back(r);
            }
        }
    }
    // Bucket edges by width modulo f, with starts in increasing rank order.
    struct Edge {
        int r, t;
    };
    using Buckets = vector<vector<Edge>>;
    int pass(const Buckets &edges, vector<int> &score, int B, bool charge) const {
        int peak = 0;
        int span = int(edges.size()) - 1;
        for (int i = 1; i <= span; i++) {
            // Subtracting i lazily accounts for i width changes since the boundary.
            int offset = charge ? i : 0;
            for (auto [r, t] : edges[i]) {
                score[t] = max(score[t], max(offset, score[r]) + B);
                peak = max(peak, score[t] - offset);
            }
        }
        if (charge)
            for (int r : starts)
                score[r] = max(0, score[r] - span);
        return peak;
    }
    pair<int, int> rate(int H) const {
        Buckets edges(f + 1);
        for (int r : starts)
            for (int t : starts)
                edges[1 + (t - r + 3 * f - 2) % f].push_back({r, t});
        vector<int> d(f), e(f);
        int R = pass(edges, d, 1, false), span = f;
        if (R * H + R > span) {
            // Larger phase period. Remove edges giving a fixed small divisor.
            assert(f <= 1000);
            span = 60 * f;
            edges.assign(span + 1, {});
            vector<int> mod;
            for (int q = 3; q < 100; q += 2) {
                L c = 1;
                for (int i = 0; i < span; i++)
                    c = c * 10 % (V * q);
                if (c == 1)
                    mod.push_back(q);
            }
            vector<bool> legal(f);
            for (int t : starts)
                legal[t] = true;
            for (int r : starts) {
                vector<int> v(mod.size());
                for (int i = 1; i <= span; i++) {
                    bool ok = true;
                    for (size_t a = 0; a < v.size(); a++) {
                        v[a] = (v[a] * 10 + this->d[(r + i - 1) % f]) % mod[a];
                        if (!v[a])
                            ok = false;
                    }
                    int t = (r + i + 1) % f;
                    if (ok && legal[t])
                        edges[i].push_back({r, t});
                }
            }
            d.assign(f, 0);
            R = pass(edges, d, 1, false);
        }
        int B = R ? min(12, span / R) : 12;
        assert(B > H);
        for (int trial = 0; trial < 20; trial++) {
            d = e;
            int M = pass(edges, e, B, true);
            if (e == d)
                return {B, 2 + (M + B - 1) / B};
        }
        // Every complete pass has at most R edges, so a run gains
        // at most 2BR beyond its length from its two partial passes.
        return {B, 2 + 2 * R};
    }
    // Relax all repeated-prime blocks to an arbitrary following rotation.
    L early(int J, int H, int T) const {
        vector<L> best(f);
        L floor = 0;
        vector<pair<int, L>> pending;
        for (int i = 1; i <= J; i++) {
            int a = 0;
            while (a < f) {
                int b = a + 1;
                if (i < H) {
                    L mul = ten(i);
                    while (b < f && x[rank[b]] * mul / V == x[rank[a]] * mul / V)
                        b++;
                }
                L reset = floor;
                pending.clear();
                for (int c = a; c < b; c++) {
                    int r = rank[c];
                    if (!d[r] || !unit(d[(r + i - 1) % f]))
                        continue;
                    L base = max(best[r], floor);
                    reset = max(reset, base + 3 * T + 1 - L(T - 1) * i);
                    if (d[(r + i) % f] == 1)
                        pending.emplace_back((r + i + 1) % f, base + i + 1 + 2 * T);
                }
                for (auto [r, u] : pending)
                    best[r] = max(best[r], u);
                floor = reset;
                a = b;
            }
        }
        return max(floor, *max_element(best.begin(), best.end()));
    }
    void bound(int H, int j, int k) const {
        auto [B, C] = rate(H);
        int T = 2 * C + 2, a = 2 * T + 1;
        int J = (C * a + 3 * T + 1) / (T - 1 - C);
        assert(J >= 2);
        L E = early(J, H, T);
        // h <= cap(I)/(2B), I^2 <= (4+3H)I + 2Hh.
        auto cap = [&](L I) {
            return I * (I - 1 + 2 * a) + 2 * B * (C * (I + a) + E + T * H + 2 * H);
        };
        auto fits = [&](L I) { return B * I * (I - 4 - 3 * H) <= H * cap(I); };
        L lo = 1, hi = 2;
        while (fits(hi)) {
            lo = hi;
            hi *= 2;
            assert(hi < (1LL << 23));
        }
        while (hi > lo + 1) {
            L mid = (lo + hi) / 2;
            if (fits(mid))
                lo = mid;
            else
                hi = mid;
        }
        assert(fits(lo) && !fits(hi));
        cout << H << ' ' << V << ' ' << j << ' ' << k << ' ' << w << ' ' << F << ' ' << f << ' '
             << B << ' ' << C << ' ' << J << ' ' << E << ' ' << lo << ' ' << cap(lo) / (2 * B)
             << '\n';
    }
};
int main(int argc, char **argv) {
    if (argc != 2)
        return 2;
    int H = atoi(argv[1]);
    assert(1 <= H && H <= 5);
    for (int j = 1; j <= H; j++)
        for (int k = 1; k <= ten(H - j); k++)
            for (int w = 1; w <= ten(j - 1); w++) {
                int V = k * ten(j) - w;
                if (V < ten(H - 1) || V >= ten(H) || gcd(V, 10) != 1 || V <= k)
                    continue;
                Word(V, w).bound(H, j, k);
            }
}
