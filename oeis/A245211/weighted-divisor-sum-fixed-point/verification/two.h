#pragma once
#include <algorithm>
#include <array>
#include <cassert>
#include <gmpxx.h>
#include <iostream>
#include <map>
#include <numeric>
#include <stdexcept>
#include <utility>
#include <vector>
#ifdef NDEBUG
#error "Build with assertions enabled."
#endif
static_assert(sizeof(long) == 8);

using namespace std;
using Z = mpz_class;
using I = long;
using Ex = array<int, 4>;
using W = __int128;
Z pw(I a, I b) {
  Z x;
  mpz_ui_pow_ui(x.get_mpz_t(), a, b);
  return x;
}
Z pw(const Z &a, I b) {
  Z x;
  mpz_pow_ui(x.get_mpz_t(), a.get_mpz_t(), b);
  return x;
}
Z H(const Z &x, I b, const Z &power) {
  return (((b + 1) * x - b - 2) * x * power + 1) / ((x - 1) * (x - 1));
}
Z H(I x, I b) { return H(x, b, pw(x, b)); }
Z gcdz(const Z &a, const Z &b) {
  Z g;
  mpz_gcd(g.get_mpz_t(), a.get_mpz_t(), b.get_mpz_t());
  return g;
}
I gcdl(const Z &a, I b) { return mpz_gcd_ui(nullptr, a.get_mpz_t(), b); }
I mod(const Z &a, I b) { return mpz_fdiv_ui(a.get_mpz_t(), b); }
I checked(const Z &x) {
  if (!x.fits_slong_p())
    throw overflow_error("too big");
  return x.get_si();
}
struct Counters {
  I profiles = 0, projected = 0, intervals = 0;
  I short_ranges = 0, long_ranges = 0, forced = 0, pairs = 0, congruences = 0;
  I lifts = 0, inverse_ranges = 0;
} counts;

I tnow[6];
[[noreturn]] void fail(const char *s, const Z &x = 0, const Z &y = 0, I i = 0,
                       I j = 0) {
  cerr << s;
  for (I t : tnow)
    cerr << " " << t;
  cerr << " x=" << x << " y=" << y << " i=" << i << " j=" << j << "\n";
  throw runtime_error(s);
}
void try_base(const Z &N, const Z &E, I c, I d, I p, const Z &x) {
  if (x <= p || x % 2 == 0)
    return;
  Z P = pw(x, c), A = H(x, c, P);
  Z v = E * A, w = N * P - v * (d + 1);
  if (w <= 0)
    return;
  Z y = (v * d + w - 1) / w;
  if (y <= p || y % 2 == 0 || x == y)
    return;
  Z Q = pw(y, d);
  if (v * H(y, d, Q) == N * P * Q)
    fail("candidate", x, y, c, d);
}
void one(const Z &N, const Z &E, I c, I d, I p, const Z &X) {
  if (X <= p || X % 2 == 0)
    return;
  try_base(N, E, c, d, p, X);
  if (c != d)
    try_base(N, E, d, c, p, X);
  if (!mpz_perfect_power_p(X.get_mpz_t()))
    return;
  for (I i = 2; i <= max(c, d); i++) {
    Z y;
    if (!mpz_root(y.get_mpz_t(), X.get_mpz_t(), i))
      continue;
    if (y <= p)
      break;
    if (i <= c)
      try_base(N, E, c, d, p, y);
    if (i <= d && c != d)
      try_base(N, E, d, c, p, y);
  }
}
struct Field {
  I m;
  vector<I> g, logs;
  Field(I p) : m(p), logs(p, -1) {
    for (I a = 1; a < m; a++) {
      g.clear();
      I x = 1;
      do {
        g.push_back(x);
        x = x * a % m;
      } while (x != 1);
      if (g.size() == size_t(p - 1))
        break;
    }
    assert(g.size() == size_t(p - 1));
    for (I i = 0; i < p - 1; i++)
      logs[g[i]] = i;
  }
  // Candidate x^i y^j == E, H_c(x)/x^c H_d(y)/y^d = N/E.
  vector<I> values(I e) const {
    vector<I> f(m - 1);
    for (int i = 0; i < m - 1; i++) {
      I a = 1;
      for (I k = 2; k <= e + 1; k++)
        a = (a * g[(m - 1 - i) % (m - 1)] + k) % m;
      f[i] = logs[a % m];
    }
    return f;
  }
};
vector<Field> fields;
vector<int> primes(I stop) {
  vector<int> v;
  vector<bool> skip(stop + 1);
  for (I i = 2; i <= stop; i++)
    if (!skip[i]) {
      v.push_back(i);
      if (i * i <= stop)
        for (I j = i * i; j <= stop; j += i)
          skip[j] = true;
    }
  return v;
}
// One missing prime in E is handled by one().  For E=y^i z^j,
// i,j>0, seek a prime field where the two equations have no solution.
void both(const Z &N, const Z &E, I c, I d, I p) {
  counts.congruences++;
  one(N, E, c, d, p, E);
  vector<pair<int, int>> ij;
  I L = mpz_sizeinbase(E.get_mpz_t(), 2);
  I b = mpz_sizeinbase(Z(p + 1).get_mpz_t(), 2) - 1;
  for (int i = 1; i <= c; i++)
    for (int j = 1; j <= d; j++)
      if ((i + j) * b < L)
        ij.push_back({i, j});
  if (fields.empty())
    for (I z : primes(2003))
      if (z > 2)
        fields.emplace_back(z);
  for (auto &u : fields) {
    if (ij.empty())
      return;
    I m = u.m;
    I n = u.logs[mod(N, m)], e = u.logs[mod(E, m)];
    if (e < 0 || n < 0)
      continue;
    auto f = u.values(c), g = u.values(d);
    vector<pair<int, int>> ok;
    for (int x = 0; x < m - 1; x++)
      if (f[x] >= 0)
        for (int y = 0; y < m - 1; y++) {
          if (g[y] >= 0 && (f[x] + g[y] + e - n) % (m - 1) == 0)
            ok.push_back({x, y});
        }
    auto no = [&](pair<int, int> z) {
      for (auto [x, y] : ok)
        if ((x * z.first + y * z.second - e) % (m - 1) == 0)
          return false;
      return true;
    };
    ij.erase(remove_if(ij.begin(), ij.end(), no), ij.end());
  }
  if (!ij.empty())
    fail("unsieved", N, E, ij[0].first, ij[0].second);
}
// After two bases are fixed, reduce N/E=F_c(y)F_d(z).
// E factors as L*K after cancellation in the order A, then B.
// Two coprime divisors >1 must each be a prime power.
// The dependent case is checked by both() without factoring E.
void two(I p, const Z &x, I b, I c, I d, I T, const Z &P, const Z &A) {
  counts.pairs++;
  Z X = pw(x, b), B = H(x, b, X);
  Z U = T * P * X;
  Z gap = U - A * B * (c + 1) * (d + 1);
  if (gap <= 0)
    return;

  Z N = U;
  Z t1 = gcdz(A, N), L = A / t1;
  N /= t1;
  Z t2 = gcdz(B, N), K = B / t2;
  N /= t2;
  if ((L > 1 && L <= p) || (K > 1 && K <= p) || L % 2 == 0 || K % 2 == 0)
    return;
  Z E = L * K;
  if (E <= p)
    return;
  if (L == 1 || K == 1) {
    both(N, E, c, d, p);
    return;
  }
  Z r = L, s = K;
  for (;;) {
    Z f = gcdz(r, s);
    if (f == 1) {
      if (r <= p || s <= p)
        return;
      if (L * gap > 2 * U && K * gap > 2 * U && r == L && s == K &&
          !mpz_perfect_power_p(L.get_mpz_t()) &&
          !mpz_perfect_power_p(K.get_mpz_t()))
        return;
      one(N, E, c, d, p, r);
      return;
    }
    if (f <= p)
      return;
    if (r == s) {
      both(N, E, c, d, p);
      return;
    }
    if (r == f)
      s /= r;
    else if (s == f)
      r /= s;
    else {
      r /= f;
      s /= f;
    }
  }
}
