// Exclude A * 10^D + 1 = b * y^p for all D and all prime p <= 300000.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <numeric>
#include <set>
#include <string>
#include <vector>
#ifdef NDEBUG
#error Assertions must be enabled.
#endif
using U = unsigned long long;
using W = uint32_t;

struct Seq {
    U a, b;
};

std::vector<Seq> inputs() {
    std::set<std::pair<U, U>> data;
    for (bool tri : {false, true}) {
        std::ifstream in(tri ? "families.tsv" : "prefixes.tsv");
        std::string header;
        assert(std::getline(in, header));
        U m, a, d, h, p, r, u, v;
        unsigned n = 0;
        while (in >> m) {
            if (tri) {
                assert(in >> p >> u >> r >> v >> d >> h);
                a = std::stoull(std::to_string(p) + std::to_string(u) + std::to_string(r) +
                                std::to_string(v));
            } else {
                assert(in >> a >> p >> d);
            }
            assert(m > 10 && m < 100000000000000ULL && m >= 2187);
            U b = m - 10;
            assert(1 <= a && a + 1 < b && std::gcd(b, U(10)) == 1 && d + 1 >= 137);
            data.insert({a, b});
            ++n;
        }
        assert(in.eof() && n == (tri ? 389u : 576u));
    }
    assert(data.size() == 913);
    std::vector<Seq> out;
    for (auto [a, b] : data)
        out.push_back({a, b});
    return out;
}

bool prime(U n) {
    if (n < 2)
        return false;
    for (U i = 2; i * i <= n; ++i)
        if (n % i == 0)
            return false;
    return true;
}

U power(U x, U n, U l) {
    U y = 1;
    x %= l;
    while (n) {
        if (n % 2)
            y = y * x % l;
        x = x * x % l;
        n /= 2;
    }
    return y;
}

// Zero and the k distinct roots of X^k = 1, where k=(l-1)/p.
std::vector<W> roots(U l, U p) {
    U k = (l - 1) / p;
    for (U x = 1; x < l; ++x) {
        U g = power(x, p, l), z = 1;
        std::vector<W> orbit = {0};
        do {
            orbit.push_back(z);
            z = z * g % l;
            assert(orbit.size() <= k + 1);
        } while (z != 1);
        if (orbit.size() == k + 1)
            return orbit;
    }
    std::abort();
}

U rounds, checks, largest, most;

// Retain every possible D mod step. All step sizes divide L*p.
void narrow(Seq r, U p) {
    constexpr U L = 720720; // 16 * 9 * 5 * 7 * 11 * 13
    U step = 1;
    std::vector<W> keep = {0};
    for (U k = 1; k <= L; ++k) {
        if (L % k != 0)
            continue;
        U l = k * p + 1;
        if (l <= 5 || !prime(l) || r.b % l == 0)
            continue;
        U len = (l - 1) / std::gcd(l - 1, step), jump = power(10, step, l), a = r.a % l,
          b = power(r.b, k, l);
        std::vector<W> next;
        for (U t : keep) {
            U z = a * power(10, t, l) % l;
            for (U j = 0; j < len; ++j) {
                if (z + 1 == l || power(z + 1, k, l) == b)
                    next.push_back(t + j * step);
                z = z * jump % l;
            }
        }
        ++rounds;
        checks += keep.size() * len;
        largest = std::max(largest, l);
        if (next.empty())
            return;
        if (next.size() == keep.size() * len)
            continue;
        step *= len;
        assert(L * p % step == 0);
        most = std::max(most, step);
        keep.swap(next);
    }
    std::fprintf(stderr, "unresolved p=%llu a=%llu b=%llu step=%llu size=%zu\n", p, r.a, r.b, step,
                 keep.size());
    std::abort();
}

// Discrete log in the subgroup of order p. A zero key means an empty slot.
struct Log {
    W mask;
    std::vector<W> key, val;
    Log(U l, U g, U p) {
        W size = 1;
        while (size < 2 * p)
            size *= 2;
        key.assign(size, 0);
        val.resize(size);
        mask = size - 1;
        U z = 1;
        for (U t = 0; t < p; ++t) {
            W u = z & mask;
            while (key[u]) {
                assert(key[u] != z);
                u = (u + 1) & mask;
            }
            key[u] = z;
            val[u] = t;
            z = z * g % l;
        }
        assert(z == 1);
    }
    W lookup(W v) {
        assert(v);
        W u = v & mask;
        while (key[u] != v) {
            assert(key[u]);
            u = (u + 1) & mask;
        }
        return val[u];
    }
};

// Intersect the possible exponents D mod p, discarding the other part of D mod (l-1).
void wide(const std::vector<Seq> &rays, U p) {
    std::vector<std::vector<W>> active(rays.size());
    U q = 0;
    for (U k = 2; k <= 2048; k += 2) {
        U l = k * p + 1;
        if (!prime(l))
            continue;
        U g = power(10, k, l);
        if (g == 1 || std::any_of(rays.begin(), rays.end(), [l](Seq r) { return r.a % l == 0; }))
            continue;
        ++rounds;
        ++q;
        largest = std::max(largest, l);
        most = std::max(most, q);
        auto w = roots(l, p);
        if (q == 1) {
            // For v = y^p we have g^D = ((b*v-1)/a)^k.
            Log d(l, g, p);
            for (U i = 0; i < rays.size(); ++i) {
                auto [a, b] = rays[i];
                U c = power(a, l - 1 - k, l);
                b %= l;
                for (U v : w) {
                    U z = (b * v + l - 1) % l;
                    if (z)
                        active[i].push_back(d.lookup(power(z, k, l) * c % l));
                }
                ++checks;
            }
        } else {
            U size = 0;
            std::vector<W> dots;
            for (U i = 0; i < rays.size(); ++i) {
                auto &s = active[i];
                if (s.empty())
                    continue;
                auto [a, b] = rays[i];
                b %= l;
                dots.clear();
                for (U v : w)
                    dots.push_back(power((b * v + l - 1) % l, k, l));
                U c = power(a, k, l);
                s.erase(std::remove_if(s.begin(), s.end(),
                                       [&](W t) {
                                           W z = power(g, t, l) * c % l;
                                           return std::find(dots.begin(), dots.end(), z) ==
                                                  dots.end();
                                       }),
                        s.end());
                size += s.size();
                ++checks;
            }
            if (!size)
                return;
        }
    }
    std::fprintf(stderr, "unresolved p=%llu rounds=%llu\n", p, q);
    for (U i = 0; i < rays.size(); ++i)
        if (active[i].size())
            std::fprintf(stderr, "a=%llu b=%llu size=%zu\n", rays[i].a, rays[i].b,
                         active[i].size());
    std::abort();
}

int main() {
    auto rays = inputs();
    for (bool big : {false, true}) {
        rounds = checks = largest = most = 0;
        U n = 0;
        for (U p = big ? 501 : 2; p <= (big ? 300000 : 500); ++p) {
            if (!prime(p))
                continue;
            if (big)
                wide(rays, p);
            else
                for (Seq r : rays)
                    narrow(r, p);
            ++n;
        }
        std::printf("%s primes=%llu pairs=%zu rounds=%llu checks=%llu largest=%llu most=%llu\n",
                    big ? "large" : "small", n, rays.size(), rounds, checks, largest, most);
        std::fflush(stdout);
    }
}
