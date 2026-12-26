#pragma once
#include "remaining.h"

// Work in units of 1/32 of one binary logarithm. All rounding is outward.
constexpr I R = 32, limit = 1L << 60;
vector<I> grid;
void make_grid() {
  for (int i = 0; i <= R * 60; ++i) {
    Z p = Z(1) << i, v;
    if (!mpz_root(v.get_mpz_t(), p.get_mpz_t(), R))
      v++;
    grid.push_back(checked(v));
  }
}
I floor_log(I x) {
  assert(x >= 1 && x < limit);
  return upper_bound(grid.begin(), grid.end(), x) - grid.begin() - 1;
}
I exp_bound(I x) { return grid[clamp(x, 0L, R * 60)]; }
I ceil_div(I a, I b) {
  assert(b > 0);
  return a >= 0 ? (a + b - 1) / b : a / b;
}
I floor_div(I a, I b) {
  assert(b > 0);
  return a >= 0 ? a / b : (a - b + 1) / b;
}

// A row represents c0 + c1*w_p + ... + c4*w_s >= 0.
using Row = array<I, 5>;
using Rows = vector<Row>;
struct Path {
  Rows r, q;
};
bool eliminate(const Rows &v, int j, Rows &u) {
  for (auto x : v)
    if (x[j] == 0)
      u.push_back(x);
  for (auto x : v)
    if (x[j] > 0)
      for (auto y : v)
        if (y[j] < 0) {
          Row z{};
          bool constant = true;
          for (int i = 0; i < j; i++) {
            z[i] = x[j] * y[i] - y[j] * x[i];
            if (i && z[i])
              constant = false;
          }
          if (constant && z[0] < 0)
            return false;
          if (!constant)
            u.push_back(z);
        }
  return true;
}

bool q_bounds(const Rows &v, I low, I high, I &l, I &h) {
  l = 0;
  h = R * 60;
  for (auto x : v) {
    I c = x[0] + x[1] * (x[1] > 0 ? high : low);
    if (x[2] > 0)
      l = max(l, floor_div(-c, x[2]));
    if (x[2] < 0)
      h = min(h, ceil_div(c, -x[2]));
    if (x[2] == 0 && c < 0)
      return false;
  }
  return l <= h;
}

// Write Q=T p^a/G and q0=b(Q-1)/(b+1).
// U>Q, and u/v approximates q0+1-1/b from below.
struct Cut {
  I P, U;
  W u, v;
  Cut(I p, I a, I b, I T) : P(p) {
    I B = (T - 1) / (a + 1);
    W C = W(T) * (p - 1) * (p - 1);
    W Z0 = W(p - 1) * (p - a * B - 1) + B;
    if (a <= 2) {
      I power = a == 1 ? p : p * p;
      C *= power;
      Z0 = Z0 * power - B;
    } else
      assert(a >= 4);
    assert(Z0 > 0);
    W z = C / Z0 + 2;
    assert(z > 0 && z < limit / 3);
    U = z;
    u = b * b * C - Z0;
    v = b * (b + 1) * Z0;
    assert(u > 0 && v > 0);
  }
  I lower() const { return I(u / v) + I((u % v) * (P - 1) >= v); }
  I upper(I rl, I h) const {
    W z = rl < 60 * R ? exp_bound(rl) : W(1) << min(124L, rl / R);
    if (z <= 2 * U)
      return h;
    // Add 2U^2/(z-2U) and 1/(p-1), rounding fractional parts up.
    W m = 2 * W(U) * U, den = z - 2 * U;
    W main = m / den + u / v;
    if (main >= h)
      return h;
    W rem = m % den;
    if (den >= (W(1) << 102)) {
      den >>= 30;
      rem = (rem + (W(1) << 30) - 1) >> 30;
    }
    const I K = 1 << 20;
    W frac = (u % v) * K / v + 1 + K / (P - 1) + 1 + rem * K / den + 1;
    return min(h, I(main + frac / K));
  }
};

struct Profile {
  Ex e;
  I T, p0, pmax, pminlog, pmaxlog, minq = 60 * R;
  I cap[5]{}, up[5][4]{};
  vector<Path> paths;

  void project(const Rows &v) {
    Rows a, b, c;
    if (!eliminate(v, 4, a) || !eliminate(a, 3, b) || !eliminate(b, 2, c))
      return;
    I lo = pminlog, hi = pmaxlog;
    for (auto x : c) {
      if (x[1] > 0)
        lo = max(lo, floor_div(-x[0], x[1]));
      else if (x[1] < 0)
        hi = min(hi, ceil_div(x[0], -x[1]));
      else if (x[0] < 0)
        return;
    }
    I l, h;
    if (lo > hi || !q_bounds(b, lo, hi, l, h))
      return;
    minq = min(minq, l);
    paths.push_back({std::move(a), std::move(b)});
  }
  // st_i = 0 (unseen), 2 (middle), or e_i (exact).
  // For exponent 2 the first step takes the factor straight to exact.
  void events(int seen, Ex st, Rows &v, int n) {
    if (!n) {
      project(v);
      return;
    }
    int m = 0;
    for (int i = 0; i < 4; i++)
      m += st[i] != e[i];
    for (int i = 0; i <= seen && i < 4; i++)
      if (st[i] != e[i]) {
        Row x{};
        for (int j = 0; j < 4; j++)
          x[j + 1] = st[j];
        bool initial = i == seen;
        x[0] = initial ? cap[m] : up[m][i];
        x[i + 1] -= initial ? 1 : e[i] + 2;
        // With no larger base contributing to this row, use w_j<=w_i for j<i.
        if (i + 1 >= seen) {
          I sum = x[1] + x[2] + x[3] + x[4];
          if (sum < 0 && x[0] + sum * pminlog < 0)
            continue;
        }
        Ex now = st;
        now[i] = initial ? min(e[i], 2) : e[i];
        v.push_back(x);
        events(seen + initial, now, v, n - 1);
        v.pop_back();
      }
  }
  explicit Profile(Ex t) : e(t) {
    I D = 1;
    int n = 4;
    for (int x : e) {
      D *= x + 1;
      n += x > 2;
    }
    T = D + 1;
    p0 = D / (e[0] + 1) * e[0];
    assert(W(12) * e[0] * T * T < limit);
    pminlog = floor_log(p0 + 1);
    pmaxlog = floor_log(4 * T) + 1;
    for (int i = 1; i <= 4; i++) {
      cap[i] = floor_log(i * T) + 1;
      for (int j = 0; j < 4; j++)
        up[i][j] = cap[i] - floor_log(e[j] + 1);
    }
    Rows v = {{-pminlog, 1},    {pmaxlog, -1},
              {0, -1, 1},       {0, 0, -1, 1},
              {0, 0, 0, -1, 1}, {floor_log(3 * T * e[0]) + 1, 1, -1}};
    for (int i = 0; i < 4; i++) {
      Row x{};
      x[0] = cap[1];
      for (int j = 0; j < 4; j++)
        x[j + 1] = i == j ? -e[j] : e[j];
      v.push_back(x);
    }
    events(0, Ex{}, v, n);
    I L = min(exp_bound(minq), 1000000000000L);
    pmax = 4 * T;
    if (L > 3 * T)
      pmax = min(pmax, I(W(p0 + 1) * L / (L - 3 * T)));
    if (paths.empty())
      pmax = 0;
    assert(pmax <= X);
  }
  Case bounds(I p) const {
    auto [a, b, c, d] = e;
    Cut cut(p, a, b, T);
    I l = max(p + 1, cut.lower()), h = 3 * cut.U;
    Case out{b, c, d, h + 1, 0};
    if (h < l)
      return out;
    I i = floor_log(p), j = floor_log(l), k = floor_log(h) + 1;
    for (auto &path : paths) {
      I z, w;
      if (!q_bounds(path.q, i, i + 1, z, w))
        continue;
      z = max(j, z);
      w = min(k, w);
      if (z > w)
        continue;
      I xl = max(l, exp_bound(z)), xh = min(h, exp_bound(w));
      if (xl > xh)
        continue;
      I rl = 0;
      for (auto x : path.r)
        if (x[3] > 0) {
          I s = x[0] + x[1] * i + max(0L, x[1]) + max(x[2] * z, x[2] * w);
          rl = max(rl, floor_div(-s, x[3]));
        }
      xh = cut.upper(rl, xh);
      if (xl <= xh) {
        out.l = min(out.l, xl);
        out.h = max(out.h, xh);
      }
    }
    return out;
  }
};
