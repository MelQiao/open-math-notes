#pragma once
#include "two.h"
// A prime P is much larger than every exponent used here.
struct FieldPoly {
  using U = unsigned long;
  using F = vector<I>;
  I p;
  U recip;
  FieldPoly(I q) : p(q), recip(~U(0) / q) { assert(p <= 10000000); }
  I red(U x) const {
    U q = static_cast<unsigned __int128>(x) * recip >> 64;
    U v = x - q * p;
    return I(v >= U(p) ? v - U(p) : v);
  }
  I power(I a, I n) const {
    I v = 1;
    while (n) {
      if (n & 1)
        v = red(v * a);
      a = red(a * a);
      n >>= 1;
    }
    return v;
  }
  I inv(I t) const {
    assert(t > 0 && t < p);
    return power(t, p - 2);
  }
  void trim(F &x) const {
    while (!x.empty() && x.back() == 0)
      x.pop_back();
  }
  void monic(F &x) const {
    trim(x);
    if (x.empty() || x.back() == 1)
      return;
    I m = inv(x.back());
    for (auto &z : x)
      z = red(z * m);
  }
  F rem(F x, const F &y) const {
    assert(!y.empty() && y.back() == 1);
    while (x.size() >= y.size()) {
      int k = x.size() - y.size();
      I z = p - x.back();
      x.pop_back();
      if (z == p)
        continue;
      for (int i = 0; i + 1 < int(y.size()); i++)
        x[k + i] = red(x[k + i] + z * y[i]);
    }
    trim(x);
    return x;
  }
  F gcdpoly(F x, F y) const {
    while (!y.empty()) {
      monic(y);
      F z = rem(std::move(x), y);
      x = std::move(y);
      y = std::move(z);
    }
    monic(x);
    return x;
  }
  // (X+t)^n modulo the monic polynomial m.
  F powmod(I t, I n, const F &m) const {
    F f{1};
    int d = m.size() - 1;
    if (d == 1)
      return {power(red(p + t - m[0]), n)};
    for (I bit = I(1) << (63 - __builtin_clzl(n)); bit; bit >>= 1) {
      F r(2 * f.size() + 1);
      for (int j = 0; j < int(f.size()); j++) {
        r[j + j] += f[j] * f[j];
        for (int k = 0; k < j; k++)
          r[j + k] += 2 * f[j] * f[k];
      }
      for (auto &x : r)
        x = red(x);
      if (n & bit)
        for (int j = r.size() - 1; j >= 0; j--)
          r[j] = red(r[j] * t + (j ? r[j - 1] : 0));
      f = rem(std::move(r), m);
    }
    return f;
  }
  // m = X^d - l X^(d-1) - u. Use sparse reduction.
  F frobenius(int d, I l, I u) const {
    assert(d > 2 && d < 4096);
    F f(d), r(d * 2 + 1);
    f[1] = 1;
    for (int bit = (63 - __builtin_clzl(p)) - 1; bit >= 0; bit--) {
      int z = (p >> bit) & 1;
      fill(r.begin(), r.end(), 0);
      for (int j = 0; j < d; j++) {
        r[2 * j + z] += f[j] * f[j];
        I twice = f[j] * 2;
        for (int k = 0; k < j; k++)
          r[j + k + z] += twice * f[k];
      }
      for (int j = 2 * d - 2 + z; j >= d; --j) {
        I g = red(r[j]);
        r[j - 1] += l * g;
        r[j - d] += u * g;
      }
      for (int j = 0; j < d; j++)
        f[j] = red(r[j]);
    }
    return f;
  }
  void split(const F &g, F &out) const {
    if (g.size() <= 1)
      return;
    if (g.size() == 2) {
      out.push_back(red(p - g[0]));
      return;
    }
    for (I t = 0; t < p; t++) {
      auto y = powmod(t, (p - 1) / 2, g);
      if (y.empty())
        continue;
      y[0] = red(y[0] + p - 1);
      trim(y);
      auto z = gcdpoly(g, std::move(y));
      if (z.size() <= 1 || z.size() == g.size())
        continue;
      auto u = g;
      F v(g.size() + 1 - z.size());
      while (u.size() >= z.size()) {
        int k = u.size() - z.size();
        v[k] = u.back();
        I m = p - u.back();
        u.pop_back();
        for (int j = 0; j + 1 < int(z.size()); j++)
          u[k + j] = red(u[k + j] + m * z[j]);
      }
      trim(u);
      assert(u.empty());
      split(z, out);
      split(v, out);
      return;
    }
    fail("split failed");
  }
  F roots(I e) const {
    I b = e + 1, d = e + 2;
    assert(p > d);
    if (e == 1)
      return {(p - 1) / 2};
    I t = inv(b), l = red(d * t), u = p - t;
    auto f = frobenius(d, l, u);
    f[1] = red(f[1] + p - 1);
    trim(f);
    F g(d + 1);
    g[0] = t;
    g[d - 1] = p - l;
    g[d] = 1;
    auto z = gcdpoly(g, f);
    // z always contains X-1 just once.
    assert(z.size() >= 2);
    F v(z.size() - 1);
    I s = 0;
    for (int i = z.size() - 1; i > 0; i--) {
      s = red(s + z[i]);
      v[i - 1] = s;
    }
    assert(red(s + z[0]) == 0);
    F out;
    split(v, out);
    assert(out.size() + 2 == z.size());
    for (I y : out)
      assert(y > 1 && red(power(y, b) * red(b * y + p - d) + 1) == 0);
    return out;
  }
};
// Lift one simple root of g(X)=X^b(bX-b-1)+1 by Newton iteration.
// At a root, 1/g'(x) = -x(bx-b-1)/(b(b+1)(x-1)) modulo the old modulus.
Z lift(I e, I p, I k, I u) {
  if (k <= 1)
    return Z(u);
  I b = e + 1;
  Z x = u;
  for (I i = 1; i < k; i *= 2) {
    I n = min(i, k - i);
    Z m = pw(p, i), w = pw(p, n), modulus = m * w;
    Z t;
    mpz_powm_ui(t.get_mpz_t(), x.get_mpz_t(), b, modulus.get_mpz_t());
    Z v = b * x - b - 1;
    Z z = t * v + 1;
    assert(mpz_divisible_p(z.get_mpz_t(), m.get_mpz_t()));
    Z d = b * (b + 1) * (x - 1), inv;
    if (!mpz_invert(inv.get_mpz_t(), d.get_mpz_t(), w.get_mpz_t()))
      fail("singular root");
    Z step = (((z / m) % w) * inv % w * x % w * v) % w;
    if (step < 0)
      step += w;
    x += step * m;
  }
  return x;
}
