#pragma once
#include "roots.h"
#include <set>

const I X = 8100000, EXTRA = 1000000000;
struct Case {
  int b, c, d;
  I l, h;
};
vector<int> sp;
vector<bool> ispr;
vector<int> smallest;
Z smallPrim;
I hm(I x, I e, I p) {
  I h = 0;
  for (I j = e + 1; j >= 1; j--)
    h = (h * x + j) % p;
  return h;
}
I expm(I x, I n, I p) {
  I r = 1;
  for (; n; n >>= 1, x = W(x) * x % p)
    if (n & 1)
      r = W(r) * x % p;
  return r;
}
// A rejection here has a factor or a Fermat witness. Any pseudoprime stays.
bool possible(I x) {
  assert(x >= 2);
  if (x <= X)
    return ispr[x];
  if (!(x & 1) || x % 3 == 0 || x % 5 == 0 || x % 7 == 0 || x % 11 == 0 ||
      x % 13 == 0 || x % 17 == 0 || x % 19 == 0)
    return false;
  return expm(2, x - 1, x) == 1;
}
bool possible(const Z &x) {
  if (x.fits_slong_p())
    return possible(x.get_si());
  if (x % 2 == 0 || x % 3 == 0 || x % 5 == 0 || x % 7 == 0)
    return false;
  Z n = x - 1, w;
  mpz_powm(w.get_mpz_t(), Z(2).get_mpz_t(), n.get_mpz_t(), x.get_mpz_t());
  return w == 1;
}
struct RootEntry {
  bool have = false, raised = false;
  vector<I> roots;
  vector<Z> high, hit;
};
struct Solver {
  I a, p, k, t;
  Z A, P, M, Y, ext;
  I T, b, c, d, l, h;
  I cached_t = 0, divisor = 0;
  map<int, RootEntry> es;
  FieldPoly fp;
  Solver(I a, I p, const Z &radical)
      : a(a), p(p), k((a + 1) / 2), P(pw(p, a)), M(pw(p, k)), ext(radical),
        fp(p) {
    A = H(p, a, P);
    Y = A % M;
  }
  const vector<I> &roots(int e) {
    RootEntry &u = es[e];
    if (!u.have) {
      u.roots = fp.roots(e);
      u.have = true;
    }
    return u.roots;
  }
  RootEntry &high(int e) {
    auto &u = es[e];
    if (u.raised)
      return u;
    u.raised = true;
    for (I y : roots(e)) {
      counts.lifts++;
      Z v = lift(e, p, k, y), w;
      u.high.push_back(v);
      if (!mpz_invert(w.get_mpz_t(), v.get_mpz_t(), M.get_mpz_t()))
        fail("nonunit");
      w = (w * Y) % M;
      if (v <= 0 || w <= 0)
        fail("zero root");
      for (I i = 0; i * i < a + 2; i++) {
        if (v > p && mpz_divisible_p(A.get_mpz_t(), v.get_mpz_t()))
          u.hit.push_back(v);
        if (mpz_divisible_p(A.get_mpz_t(), w.get_mpz_t()))
          u.hit.emplace_back(A / w);
        v += M;
        w += M;
      }
    }
    return u;
  }
  void qcheck(I q) {
    if (q < l || q > h || !possible(q))
      return;

    tnow[5] = q;
    two(q, q, b, c, d, T, P, A);
  }
  void fixed(const Z &x, I e, I c1, I d1, I low) {
    if (x < l || !possible(x))
      return;
    Z Hx = H(x, e, pw(x, e));
    Z z = gcdz(Hx, smallPrim);
    if (T % z != 0 && p > 250)
      return;
    tnow[5] = (x.fits_slong_p() ? x.get_si() : -1);
    two(low, x, e, c1, d1, T, P, A);
  }
  void force(const Z &x) {
    if (x < l)
      return;
    counts.forced++;
    if (x <= h)
      fixed(x, b, c, d, p);
    fixed(x, c, b, d, p);
    if (c != d)
      fixed(x, d, b, c, p);
  }
  // If p divides H_b(q), q is one of these residue classes.
  void progressions() {
    constexpr I LEN = 262144;
    static vector<unsigned char> mark(LEN);
    for (I y : roots(b)) {
      I lo = l + ((y - l % p + p) % p);
      if (lo > h)
        continue;

      if (h - lo < 4096 * p) {
        for (I q = lo; q <= h; q += p)
          qcheck(q);
        continue;
      }
      vector<pair<I, I>> starts;
      for (I z : sp) {
        if (z >= lo || z > min(10000L, (h - lo) / p / 4))
          break;
        if (p % z == 0)
          continue;
        I v = expm(p % z, z - 2, z);
        starts.emplace_back(z, (z - lo % z) * v % z);
        if (z < min(p, 600L) && T % z) {
          for (I i = 1; i < z; i++)
            if (hm(i, b, z) == 0)
              starts.emplace_back(z, (i + z - lo % z) * v % z);
        }
      }
      for (I i = 0; i <= (h - lo) / p; i += LEN) {
        I n = min(LEN, (h - lo) / p - i + 1);
        fill_n(mark.begin(), n, 0);
        for (auto [z, w] : starts) {
          for (I j = (w + z - i % z) % z; j < n; j += z)
            mark[j] = 1;
        }
        for (I j = 0; j < n; j++)
          if (!mark[j])
            qcheck(lo + (i + j) * p);
      }
    }
  }
  I factor(const Z &g) {
    if (g <= 1)
      return 0;
    if (g <= X)
      return smallest[checked(g)];
    for (I z : sp) {
      if (z * z > g)
        return checked(g);
      if (z > 31623)
        break;
      if (mod(g, z) == 0)
        return z;
    }
    // Pollard rho only finds a candidate factor. Divisibility and primality
    // are checked before the resulting value is used.
    for (I c = 1; c < 100; c++) {
      Z x = 3, y = 3, t = 1;
      for (I j = 1; j <= 300000; j++) {
        x = (x * x + c) % g;
        y = (y * y + c) % g;
        y = (y * y + c) % g;
        t = (t * (x - y)) % g;
        if (j % 64 == 0) {
          Z h = gcdz(t, g);
          if (h == g)
            break;
          if (h > 1)
            return factor(h);
        }
      }
    }
    fail("extra factor needed", g);
  }
  void pure(const Z &L, const Z &Z0, bool full) {
    if (full || L < Z0)
      force(L);
    if (!mpz_perfect_power_p(L.get_mpz_t()))
      return;

    for (int i = 2; i <= max({b, c, d}); i++) {
      Z x;
      if (mpz_root(x.get_mpz_t(), L.get_mpz_t(), i)) {
        if (x < l)
          break;
        if (full || x < Z0)
          force(x);
      }
    }
  }
  void checkpair(const Z &L, const Z &Z0, const Z &G, I lower);
  bool run(Case row, I covered);
};
// L=q^i r^j, q<r<Z0<=s.  q/r=(q^(i+j)/L)^(1/j).
inline void Solver::checkpair(const Z &L, const Z &Z0, const Z &G, I lower) {
  I low = max(l, lower + 1);
  if (low > h || Z0 <= low)
    return;
  counts.inverse_ranges++;
  Z U = T * P;
  I v = checked(U / G); // W=G/(T p^a-G) is between 1/v and 1/(v-1).
  if (v <= 1)
    fail("small ratio");
  // q W - b/(b+1) - c/(c+1) q/r is in [0, error/v].
  Z z1 = Z(low - 1) * (low - 1);
  I err = checked((Z(3) * h * v + z1 - 1) / z1 +
                  (Z(2) * h * v + Z0 - 2) / (Z0 - 1));
  // If z in [m,n], (m-err)/v - b/(b+1) <= c/(c+1) z/r <= n/(v-1) - b/(b+1).
  for (I i = 1; i <= b; i++) {
    if (pw(low, i + 1) > L)
      break;
    for (I j = 1; j <= c; ++j) {
      if (pw(low, i + j) > L)
        break;
      if (pw(h, i) * pw(Z0, j) < L)
        continue;
      if (gcd(i, j) > 1 && !mpz_perfect_power_p(L.get_mpz_t()))
        continue;

      Z mden = Z(c) * (b + 1) * v, nden = Z(c) * (b + 1) * (v - 1);
      Z VD = pw(mden, j), UD = pw(nden, j);
      auto search = [&](auto &&self, I m, I n) -> void {
        Z vmax = (Z(n) * (b + 1) - Z(b) * (v - 1)) * (c + 1);
        if (vmax <= 0 || pw(vmax, j) * L < pw(m, i + j) * UD)
          return;
        Z vmin = (Z(m - err) * (b + 1) - Z(b) * v) * (c + 1);
        if (vmin > 0 && pw(vmin, j) * L > pw(n, i + j) * VD)
          return;
        if (n - m < 512) {
          for (I x = m | 1; x <= n; x += 2)
            if (mod(L, x) == 0)
              qcheck(x);
          return;
        }
        I middle = (m + n) / 2;
        self(self, m, middle);
        self(self, middle + 1, n);
      };
      search(search, low, h);
    }
  }
}
inline bool Solver::run(Case row, I covered) {
  b = row.b;
  c = row.c;
  d = row.d;
  l = row.l;
  h = row.h;
  T = (a + 1) * (b + 1) * (c + 1) * (d + 1) + 1;
  tnow[0] = a;
  tnow[1] = b;
  tnow[2] = c;
  tnow[3] = d;
  tnow[4] = p;
  tnow[5] = 0;
  if (h - l <= 80) {
    counts.short_ranges++;
    for (I q = l | 1; q <= h; q += 2)
      qcheck(q);
    return true;
  }
  t = gcdl(A, T);
  Z L = A / t;
  assert(L > 1);
  if (t != cached_t) {
    divisor = factor(gcdz(L, ext));
    cached_t = t;
    if (divisor) {
      if (divisor > covered || mod(L, divisor))
        fail("invalid divisor");
      if (divisor <= X) {
        if (!ispr[divisor])
          fail("composite");
      } else
        for (I z : sp) {
          if (z * z > divisor)
            break;
          if (divisor % z == 0)
            fail("composite");
        }
    }
  }
  if (divisor) {
    if (divisor >= l)
      force(divisor);
    return true;
  }
  // On the second pass the prime product covers a larger interval.
  if (h > covered && covered < EXTRA)
    return false;
  counts.long_ranges++;
  progressions();
  if (roots(c).empty() && roots(d).empty())
    return true;

  // p does not divide H_b(q). One of H_c(r), H_d(s) vanishes modulo
  // M=p^ceil(a/2). If x divides A, x or A/x must have quotient <sqrt(a+2) on
  // division by M.
  for (I e : {c, d}) {
    for (const Z &x : high(e).hit)
      if (x >= l) {
        fixed(x, e, b, c + d - e, p);
      }
    if (c == d)
      break;
  }
  // From now on x does not divide A. L has only q and the other prime y.
  Z Z0 = Z(h) * h;
  if (Z0 > M) {
    if (h <= covered) {
      pure(L, Z0, true);
      return true;
    }
    if (Z0 > 256 * M) {
      Z0 = (Z0 + 255) / 256;
    } else
      Z0 = M;
  }
  pure(L, Z0, false);
  for (I e : {c, d}) {
    for (const auto &u : high(e).high) {
      for (Z x = u; x < Z0; x += M)
        if (x >= l) {
          fixed(x, e, b, c + d - e, p);
        }
    }
    if (c == d)
      break;
  }
  // x>=Z0, y>=Z0 gives a short q interval.
  Z G = T * P - A * ((T - 1) / (a + 1));
  if (G <= 0)
    return true;
  Z num = A * b * (c + 1) * (d + 1);
  I qmin = max(l, checked(num / G) + 1), qmax = h;
  Z den = G * Z0 - 2 * T * P;
  if (den > 0)
    qmax = min(qmax, checked(1 + num * Z0 / den));

  for (I q = qmin | 1; q <= qmax; q += 2)
    qcheck(q);
  if (h > covered)
    checkpair(L, Z0, G, covered);
  return true;
}
