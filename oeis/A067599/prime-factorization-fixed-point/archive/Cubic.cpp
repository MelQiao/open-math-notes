// Exclude rational roots of M+10^h X^2 (M A X+H) for M=p r^2.
#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <vector>

using U = unsigned long long;
constexpr int minH = -2700, blocks = 54;
constexpr U all = (U(1) << 60) - 1, whole = (U(1) << blocks) - 1;
constexpr int small[] = {3, 7, 11, 13, 31, 37, 41, 61, 101, 211, 241, 271};
constexpr int other[] = {2161, 3541, 9091, 9901, 27961};

bool prime(int n) {
    for (int d = 2; d * d <= n; d++)
        if (n % d == 0)
            return false;
    return n >= 2;
}
int power(int a, int d, int l) {
    U x = 1;
    for (; d > 0; d /= 2) {
        if (d % 2)
            x = x * a % l;
        a = U(a) * a % l;
    }
    return x;
}

struct Field {
    int l;
    std::vector<int> coeff;
    std::vector<U> mask;
    Field(int q, bool basic) : l(q), coeff(l), mask(basic ? l : 60 * l) {
        assert(prime(l) && l != 2 && l != 5);
        if (basic)
            assert(power(10, 60, l) == 1);
        std::vector<bool> root(l);
        for (int y = 0; y < l; y++) {
            root[U(y) * y % l * (l - 1 - y) % l] = true;
            int t = power((y + 100) % l, l - 2, l);
            coeff[y] = power(y * t % l, 3, l);
        }
        // z=0 includes every skipped case l | M A H.
        assert(root[0]);
        int inv = power(10, l - 2, l);
        for (int z = 0; z < l; z++) {
            if (basic) {
                int j = z;
                for (int i = 0; i < 60; i++) {
                    if (root[j])
                        mask[z] |= U(1) << i;
                    j = j * inv % l;
                }
            } else {
                int j = z * power(10, -minH, l) % l;
                for (int k = 0; k < blocks; k++)
                    for (int i = 0; i < 60; i++) {
                        if (root[j])
                            mask[i * l + z] |= U(1) << k;
                        j = j * inv % l;
                    }
            }
        }
    }
    int z(U p, U rr, U A) const {
        int m = p * (rr % l) % l, a = A % l;
        return coeff[m] * a % l * a % l;
    }
};
std::vector<Field> head, tail, extra;
U first[12][271], tested, basic, survive, hits;
void init() {
    for (int l : small)
        head.emplace_back(l, true);
    for (int l : other)
        tail.emplace_back(l, true);
    for (int l = 3; l <= 997; l += 2)
        if (l != 5 && prime(l) && power(10, 60, l) != 1)
            extra.emplace_back(l, false);
}

template <int i = 0> U first_mask(U p) {
    if constexpr (i == 12)
        return all;
    else
        return first[i][p % small[i]] & first_mask<i + 1>(p);
}
void verify(U p, U r, U rr, U A, U mask) {
    basic++;
    for (auto &f : tail) {
        mask &= f.mask[f.z(p, rr, A)];
        if (!mask)
            return;
    }
    while (mask) {
        survive++;
        int i = std::countr_zero(mask);
        mask &= mask - 1;
        U ok = whole;
        for (auto &f : extra) {
            ok &= f.mask[i * f.l + f.z(p, rr, A)];
            if (!ok)
                break;
        }
        while (ok) {
            int h = minH + i + 60 * std::countr_zero(ok);
            hits++;
            std::printf("%llu %llu %d\n", p, r, h);
            ok &= ok - 1;
        }
    }
}
void progress(U r) {
    std::fprintf(stderr, "r=%llu tested=%llu basic=%llu survive=%llu hits=%llu cpu=%.3f\n", r,
                 tested, basic, survive, hits, double(clock()) / CLOCKS_PER_SEC);
}

int main(int argc, char **argv) {
    init();
    constexpr U limit = 13333333;
    U bound = argc > 1 ? std::strtoull(argv[1], nullptr, 10) : limit;
    std::vector<bool> sieve(limit + 1, true);
    std::vector<U> primes;
    for (U p = 3; p <= limit; p += 2)
        if (sieve[p]) {
            if (p != 5)
                primes.push_back(p);
            for (U j = p * p; j <= limit; j += 2 * p)
                sieve[j] = false;
        }
    U T = 10, last = 0;
    for (auto r : primes) {
        if (r > bound)
            break;
        if (r >= T)
            T *= 10;
        U rr = r * r, C = 100 * T, E = 10 * T + 10 * r + 2;
        if (rr <= 100 * C)
            continue;
        U low = 100 * (E + 1) / (rr - 100 * C);
        U high = r - 1;
        if (rr > 10000 * C)
            high = std::min(high, (10000 * (E + 1) - 1) / (rr - 10000 * C));
        if (high <= low)
            continue;
        auto from = std::upper_bound(primes.begin(), primes.end(), low);
        auto to = std::upper_bound(primes.begin(), primes.end(), high);
        if (from == to)
            continue;
        for (int i = 0; i < 12; i++) {
            auto &f = head[i];
            for (int p = 0; p < f.l; p++)
                first[i][p] = f.mask[f.z(p, rr, C * p + E)];
        }
        tested += to - from;
        for (auto it = from; it != to; it++) {
            U p = *it;
            U b = first_mask(p);
            if (b)
                verify(p, r, rr, C * p + E, b);
        }
        if (tested - last >= 100000000) {
            progress(r);
            last = tested;
        }
    }
    progress(bound);
    return hits ? 1 : 0;
}
