#include "projection.h"

// Cross-check the fast roots against direct evaluation of the defining sum.
// Check prime powers independently too, using Horner evaluation over Z.
static void check_roots() {
  I total = 0;
  for (I p : primes(1200)) {
    FieldPoly f(p);
    for (I e = 1; e <= min(120L, p - 3); e++) {
      auto v = f.roots(e);
      sort(v.begin(), v.end());
      vector<I> expected;
      for (I y = 0; y < p; y++)
        if (!hm(y, e, p))
          expected.push_back(y);
      if (v != expected)
        fail("wrong roots", p, e);
      for (I u : v) {
        Z y = lift(e, p, 10, u), h = 0;
        for (I j = e + 1; j >= 1; j--)
          h = h * y + j;
        if (y % p != u || h % pw(p, 10) != 0 || h != H(y, e, pw(y, e)))
          fail("wrong lift", p, e);
        total++;
      }
    }
  }
  cout << "Roots and lifts " << total << endl;
}

// The cut for q may be wider than the direct rational interval, never narrower.
static void check_cuts() {
  make_grid();
  I total = 0;
  auto ps = primes(X);
  int a, b, c, d;
  while (cin >> a >> b >> c >> d) {
    I B = I(b + 1) * (c + 1) * (d + 1), T = (a + 1) * B + 1;
    for (I start : {a * B + 1, T, 2 * T, 4 * T}) {
      auto it = lower_bound(ps.begin(), ps.end(), start);
      if (it == ps.end())
        continue;
      I p = *it;
      Z N = T * pw(p, a), G = N - B * H(p, a);
      if (G <= 0)
        fail("wrong gap");
      mpq_class Q(N, G);
      Q.canonicalize();
      mpq_class q0 = (Q - 1) * b / (b + 1);
      Cut cut(p, a, b, T);
      mpq_class low = q0 + 1 - mpq_class(1, b) - mpq_class(1, p - 1);
      if (cut.U <= Q || cut.lower() > low + 1)
        fail("lower cut rounded inward");
      for (I w : {floor_log(p), 2 * floor_log(p), 60 * R, 110 * R, 140 * R}) {
        Z m = w < 60 * R ? Z(exp_bound(w)) : pw(2, w / R);
        I h = 3 * cut.U;
        mpq_class high = h;
        if (m > 2 * Q) {
          mpq_class bound = 1 - mpq_class(1, b) + q0 * m / (m - 2 * Q);
          if (bound < high)
            high = bound;
        }
        if (cut.upper(w, h) + 1 <= high)
          fail("upper cut rounded inward", p, w);
      }
      total++;
    }
  }
  if (!cin.eof() || !total)
    fail("missing data");
  cout << "Rational intervals " << total << endl;
}

int main() {
  check_roots();
  check_cuts();
}
