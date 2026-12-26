// Remaining exponents are sorted. N/E is the reduced product of their F's.
#include <algorithm>
#include <cassert>
#include <gmpxx.h>
#include <iostream>
#include <numeric>
#include <set>
#include <sstream>
#include <stdexcept>
#include <utility>
#include <vector>
#ifdef NDEBUG
#error "Keep assertions enabled."
#endif
static_assert(sizeof(long) == 8);
extern "C" {
void start_pari();
void stop_pari();
void factor_p(const char *, char *, size_t);
}
namespace {
using namespace std;
using Z = mpz_class;
using Row = vector<int>;
using Values = vector<Z>;
constexpr int LIMIT = 110100501, CUT = 8192;
vector<bool> prime;
vector<int> primes;
long first_count, factor_count, terminal_count, interval_count, last_count;

Z power(const Z &x, int a) {
  Z y;
  mpz_pow_ui(y.get_mpz_t(), x.get_mpz_t(), a);
  return y;
}
Z H(const Z &x, int a, const Z &P) {
  if (a == 1)
    return 2 * x + 1;
  return (((a + 1) * x - a - 2) * x * P + 1) / ((x - 1) * (x - 1));
}
Z gcdz(const Z &a, const Z &b) {
  Z v;
  mpz_gcd(v.get_mpz_t(), a.get_mpz_t(), b.get_mpz_t());
  return v;
}
Z primorial(int k) {
  Z v;
  mpz_primorial_ui(v.get_mpz_t(), k);
  return v;
}
Z root(const Z &x, int i) {
  if (i == 1)
    return x;
  Z y;
  mpz_root(y.get_mpz_t(), x.get_mpz_t(), i);
  return y;
}
void sieve() {
  prime.assign(2 * LIMIT + 2, true);
  prime[0] = prime[1] = false;
  for (long p = 2; p <= LIMIT; p++) {
    if (!prime[p])
      continue;
    primes.push_back(p);
    for (long i = p * p; i < long(prime.size()); i += p)
      prime[i] = false;
  }
}
// For large candidates only reject a number on a proof of compositeness.
bool possible(const Z &x) {
  if (x < 2)
    return false;
  if (x < long(prime.size()))
    return prime[x.get_si()];
  static const Z tiny = primorial(1000);
  if (gcdz(x, tiny) != 1)
    return false;
  Z a = 2, r, e = x - 1;
  mpz_powm(r.get_mpz_t(), a.get_mpz_t(), e.get_mpz_t(), x.get_mpz_t());
  return r == 1;
}
struct Profile {
  long D;
  int p;
  Values factors;
};
struct State {
  Z N, E;
  Z budget; // Negative for the unrestricted check at total exponent <= 24.
  Row w;
  Values used;
};

// On a true path only known primes and divisors of T can occur in N.
Values divisors(const Profile &d, const State &s, const Z &cap) {
  Values div{Z(1)}, f = d.factors;
  f.insert(f.end(), s.used.begin(), s.used.end());
  Z N = s.N;
  for (auto &x : f)
    if (x <= cap && N % x == 0) {
      size_t n = div.size();
      Z a = 1;
      do {
        a *= x;
        N /= x;
        if (a > cap)
          break;
        for (size_t i = 0; i < n; i++) {
          Z t = a * div[i];
          if (t <= cap)
            div.push_back(std::move(t));
        }
      } while (N % x == 0);
    }
  return div;
}

void solve(const Profile &d, const State &s);
void take(const Profile &d, const State &s, const Z &x, int i) {
  int a = s.w[i];
  if (x <= d.p || x <= (d.D / (a + 1)) * a ||
      find(s.used.begin(), s.used.end(), x) != s.used.end())
    return;
  Z P = power(x, a), A = H(x, a, P), g = gcdz(s.E, P), v = s.E / g;
  if (v % x == 0)
    return;
  Z h = gcdz(s.N, A);
  State next{(s.N / h) * (P / g), v * (A / h),
             s.budget < 0 ? Z(-1) : Z(s.budget / P), s.w, s.used};
  next.w.erase(next.w.begin() + i);
  next.used.push_back(x);
  solve(d, next);
}

// Return 1 to reject, 0 to use the interval argument, or a forced base.
Z forced(const Z &E, int p, int repeats) {
  static const Z small = primorial(CUT);
  if (E <= long(p) * p)
    return possible(E) ? E : Z(1);
  Z g = gcdz(E, small);
  if (g != 1) {
    if (p >= CUT)
      return 1;
    for (int x : primes) {
      if (x > CUT)
        break;
      if (g % x == 0)
        return x;
    }
    throw runtime_error("missing small prime");
  }
  if (E <= CUT * CUT)
    return E;
  if (repeats < 2)
    return 0;
  char buf[512];
  factor_p(E.get_str().c_str(), buf, sizeof buf);
  Z f(buf);
  assert(f > 1 && E % f == 0);
  factor_count++;
  return f;
}

void solve(const Profile &d, const State &s) {
  const auto &[N, E, budget, w, used] = s;
  assert(!w.empty());
  long W = 1;
  int m = 0;
  for (int a : w) {
    W *= a + 1;
    m += a == 1;
  }
  if (budget >= 0) {
    if (E > budget)
      return;
    Z lower = 1;
    for (int a : w)
      lower *= power(max(long(d.p), d.D / (a + 1) * a) + 1, a);
    if (lower > budget)
      return;
  }
  Z G = N - W * E;
  if (G <= 0 || E <= d.p)
    return;
  if (w.size() == 1) {
    last_count++;
    int a = w[0];
    Z y = (a * E + G - 1) / G;
    if (y <= d.p || y % 2 == 0)
      return;
    Z P = power(y, a);
    if (H(y, a, P) * E == N * P)
      throw runtime_error("candidate found");
    return;
  }
  for (auto &x : used)
    if (E % x == 0)
      return;
  int r = int(w.size()) - m;
  Z f = forced(E, d.p, r);
  if (f) {
    if (f <= d.p)
      return;
    for (int i = 0; i < int(w.size()); i++)
      if (!i || w[i] != w[i - 1])
        take(d, s, f, i);
    return;
  }
  assert(m > 0 && r <= 1);
  Z cap = (N << m) / G;
  // A terminal simple vertex with small 2x+1. Try all such divisors.
  for (const auto &v : divisors(d, s, cap))
    if (v % 4 == 3 && v > 2 * d.p + 1) {
      Z x = v / 2;
      if (2 * G * x <= W * E)
        continue;
      terminal_count++;
      if (possible(x))
        take(d, s, x, 0);
    }
  if (!r)
    return;
  // In the remaining case the unique repeated base q is <= cap.
  // C/q^i is the product on q and its h simple descendants.
  int a = w.back();
  assert(d.p > (2 << m));
  Z low = W / (a + 1) * a * E / G;
  if (low < d.p)
    low = d.p;
  Values ds = divisors(d, s, N);
  set<Z> qs;
  for (int i = 1; i <= a; i++) {
    Z minC = (a + 1) * power(low + 1, i), maxC = 2 * (a + 1) * power(cap, i);
    if (minC > N)
      break;
    for (const auto &C : ds) {
      if (C < minC || C > (maxC << m))
        continue;
      if (a == 4 && C % 3 != 0)
        continue;
      for (int h = 0; h <= m; h++) {
        if (C < (minC << h))
          break;
        if (C > (maxC << h))
          continue;
        long B = long(a + 1) << h;
        Z y = root((W / B) * E * C / N, i), z = root(C / B, i);
        Z lo = y, hi = z;
        if (lo <= low)
          lo = low + 1;
        if (lo <= z - (2 << h))
          lo = z - (2 << h) + 1;
        if (hi > y + (1 << (m - h)) - 1)
          hi = y + (1 << (m - h)) - 1;
        if (hi > cap)
          hi = cap;
        if (lo % 2 == 0)
          lo++;
        for (Z q = lo; q <= hi; q += 2) {
          interval_count++;
          if (possible(q))
            qs.insert(q);
        }
      }
    }
  }
  for (const auto &q : qs)
    take(d, s, q, int(w.size()) - 1);
}
void check(const Row &t, bool limited) {
  static const Z bound = power(10, 120);
  long D = 1;
  for (int e : t) {
    D *= e + 1;
    assert(D < LIMIT);
  }
  long T = D + 1, upper = long(t.size()) * T;
  assert(upper <= LIMIT);
  Profile d{D, 0, {}};
  long rest = T;
  for (int x : primes) {
    if (rest % x == 0) {
      d.factors.push_back(x);
      while (rest % x == 0)
        rest /= x;
    }
    if (rest == 1)
      break;
  }
  assert(rest == 1);
  for (int i = 0; i < int(t.size()); i++)
    if (!i || t[i] != t[i - 1]) {
      int a = t[i];
      Row w = t;
      w.erase(w.begin() + i);
      for (int p : primes) {
        if (p > upper)
          break;
        if (p <= a * D / (a + 1))
          continue;
        if (a == 1 && !prime[2 * p + 1])
          continue;
        first_count++;
        d.p = p;
        Z P = power(p, a), A = H(p, a, P), g = gcdz(A, T);
        solve(d,
              {(T / g) * P, A / g, limited ? Z(bound / P) : Z(-1), w, {Z(p)}});
      }
    }
}
} // namespace
using namespace std;
int main() {
  start_pari();
  sieve();
  set<Row> seen;
  int limited = 0;
  string line;
  while (getline(cin, line)) {
    istringstream in(line);
    int a;
    Row t;
    while (in >> a) {
      assert(a >= 1 && a <= 120);
      t.push_back(a);
    }
    assert(in.eof() && t.size() >= 5 && t.size() <= 24 && t.back() > 1);
    assert(is_sorted(t.begin(), t.end()) &&
           accumulate(t.begin(), t.end(), 0) <= 120);
    if (!seen.insert(t).second)
      throw runtime_error("duplicate profile");
    bool bounded = accumulate(t.begin(), t.end(), 0) > 24;
    limited += bounded;
    check(t, bounded);
    cerr << seen.size() << " profiles, " << first_count << " initial bases, "
         << interval_count << " interval tests\n";
  }
  if (!cin.eof() || seen.size() != 145 || limited != 81)
    throw runtime_error("profile count");
  stop_pari();
  cout << "Profiles " << seen.size() << " (size-limited " << limited
       << "), initial bases " << first_count << "\n"
       << "PARI factors " << factor_count << ", terminal candidates "
       << terminal_count << "\n"
       << "Interval tests " << interval_count << ", last variables "
       << last_count << "\n"
       << "No survivor.\n";
}
