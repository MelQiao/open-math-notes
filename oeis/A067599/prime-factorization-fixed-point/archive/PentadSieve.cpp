// Bound the total length of the permitted singleton factors, for every K in [10000, 60000000].
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <vector>

using U = std::uint64_t;
constexpr int last = 60000000, bound = 40003, base = 100000;
constexpr int size = last/5;
struct Form {
    int k, a, c;
    std::vector<bool> composite;
};

U power(U a, int e, int p) {
    U y = 1;
    while (e > 0) {
        if (e % 2) y = y*a % p;
        a = a*a % p;
        e /= 2;
    }
    return y;
}

// j represents k+5j decimal digits. Only discard lengths >= 9.
void strike(Form& row, int p, int j, int step) {
    int width = row.k + 5*j;
    assert(j >= 0 && step > 0);
    if ((base-1)%p == 0) {
        int mod = (base-1)*p;
        assert(row.a*power(10, width, mod)%mod == U(row.c));
        assert(row.a*power(10, width+5*step, mod)%mod == U(row.c));
    } else {
        assert(row.a*power(10, width, p)%p == U(row.c%p));
        assert(power(10, 5*step, p) == 1);
    }
    for (; j < size; j += step)
        if (row.k + 5*j >= 9) row.composite[j] = true;
}

int main() {
    std::vector<Form> forms;
    std::map<int, std::vector<int>> words;
    std::map<std::pair<int,int>,int> index;
    int w, i, j, k, a, c, count = 0;
    while (std::cin >> w >> i >> j >> k >> a >> c) {
        assert(1 <= k && k <= 4 && (i+k)%5 == j);
        auto [where, fresh] = index.emplace(std::make_pair(a,c), int(forms.size()));
        if (fresh) forms.push_back({k,a,c,std::vector<bool>(size)});
        int id = where->second;
        assert(forms[id].k == k);
        words[w].push_back(id);
        ++count;
    }
    assert(std::cin.eof() && count == 80 && words.size() == 53 && forms.size() == 68);
    std::vector<bool> composite(bound+1);
    std::vector<int> log(bound+1,-1);
    int used = 0;
    for (int p = 3; p <= bound; p += 2) if (!composite[p]) {
        for (int t = p+p; t <= bound; t += p) composite[t] = true;
        if (p == 5) continue;
        ++used;
        if ((base-1)%p == 0) {
            for (auto& row : forms) {
                int mod = (base-1)*p;
                U x = row.a*power(10, row.k, mod)%mod, start = x;
                int hit = -1, step = 0;
                do {
                    if (x == U(row.c)) hit = step;
                    x = x*base%mod;
                    ++step;
                } while (x != start);
                if (hit >= 0) strike(row, p, hit, step);
            }
            continue;
        }
        int d = 0;
        U x = 1;
        do {
            log[x] = d++;
            x = x*10%p;
        } while (x != 1);
        for (auto& row : forms) {
            if (row.a%p == 0) continue;
            U y = row.c*power(row.a,p-2,p)%p;
            int b = log[y];
            if (b < 0) continue;
            for (int u = b; u < b+5*d; u += d)
                if (u%5 == row.k) {
                    strike(row,p,(u-row.k)/5,d/std::gcd(5,d));
                    break;
                }
        }
        do {
            log[x] = -1;
            x = x*10%p;
        } while (x != 1);
    }

    U worst = 0;
    int arg = 0, length = 0;
    for (const auto& [word, ids] : words) {
        assert(ids.size() <= 5);
        U sum = 0;
        for (int t = 0; t < size; ++t) {
            for (int id : ids)
                if (!forms[id].composite[t]) sum += forms[id].k + 5*t;
            // Use the whole group of five lengths with the smallest denominator.
            U low = std::max(10000,5*t);
            if (5*t >= 10000) {
                assert(125*sum <= 9*low*low);
                if (10000*sum > worst*low*low) {
                    worst = (10000*sum+low*low-1)/(low*low);
                    length = int(low);
                    arg = word;
                }
            }
        }
    }
    std::cout << "words=" << words.size() << " forms=" << forms.size()
              << " primes=" << used << " maxK=" << last << " upper/10000=" << worst
              << " at word=" << arg << " group=" << length << '\n';
}
