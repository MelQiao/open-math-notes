#include "projection.h"

// A job fixes p^a. All its cases use the same polynomial H_a(p).
struct Job {
  I a, p, small;
  vector<Case> rows;
};
static Z primorial(I x) {
  Z v;
  mpz_primorial_ui(v.get_mpz_t(), x);
  return v;
}

// Simultaneously compute gcd(H_a(p), prime product) in a remainder tree.
// Each child modulus divides its parent. No coprimality assumption is needed.
static void batch(const vector<Job> &jobs, I cut, vector<Job> &later) {
  if (jobs.empty())
    return;
  static const Z primes_x = primorial(X);
  Z big;
  if (cut == EXTRA)
    big = primorial(cut);
  const Z &prod = cut == X ? primes_x : big;
  size_t start = 0;
  while (start < jobs.size()) {
    size_t end = start, bits = 0;
    while (end < jobs.size() && bits < 32000000) {
      auto &j = jobs[end++];
      bits += (j.a + 1) * (64 - __builtin_clzl(j.p));
    }
    size_t n = 1;
    while (n < end - start)
      n *= 2;
    vector<Z> tree(2 * n, 1);
    for (size_t i = start; i < end; i++)
      tree[n + i - start] = H(jobs[i].p, jobs[i].a);
    for (size_t i = n - 1; i > 0; i--)
      tree[i] = tree[2 * i] * tree[2 * i + 1];
    tree[1] = prod % tree[1];
    for (size_t i = 2; i < 2 * n; i++)
      tree[i] = tree[i / 2] % tree[i];
    for (size_t i = start; i < end; i++) {
      const Job &j = jobs[i];
      Z radical = gcdz(tree[n + i - start], H(j.p, j.a));
      Solver solver(j.a, j.p, radical);
      Job defer{j.a, j.p, 1, {}};
      for (auto row : j.rows)
        if (!solver.run(row, cut))
          defer.rows.push_back(row);
      if (!defer.rows.empty())
        later.push_back(std::move(defer));
    }
    start = end;
  }
}

static vector<Job> intervals(I a, const vector<Ex> &profiles) {
  static const I sieve_limit = 8192;
  static const Z tiny = primorial(sieve_limit);
  vector<Profile> feasible;
  vector<pair<I, I>> cover;
  I maxt = 0;
  for (auto t : profiles) {
    Profile z(t);
    counts.profiles++;
    if (z.pmax <= z.p0)
      continue;
    cover.push_back({z.p0 + 1, z.pmax});
    maxt = max(maxt, z.T);
    counts.projected++;
    feasible.push_back(std::move(z));
  }
  // Every prime factor of H_a(p) below p must be absorbed by T.
  vector<bool> divides(maxt + 1, false);
  for (auto &z : feasible)
    for (I d = 1; d * d <= z.T; d++)
      if (z.T % d == 0)
        divides[d] = divides[z.T / d] = true;
  sort(cover.begin(), cover.end());
  vector<Job> jobs;
  I prev = 0;
  for (auto [lo, hi] : cover) {
    lo = max(lo, prev + 1);
    prev = max(prev, hi);
    if (lo > hi)
      continue;
    for (auto it = lower_bound(sp.begin(), sp.end(), lo);
         it != sp.end() && *it <= hi; it++) {
      I p = *it, t = 1;
      if (p > sieve_limit) {
        Z A = H(p, a);
        Z u = gcdz(A, tiny);
        while (u > 1) {
          if (u > maxt / t) {
            t = 0;
            break;
          }
          t *= checked(u);
          if (!divides[t]) {
            t = 0;
            break;
          }
          A /= u;
          u = gcdz(A, u);
        }
      }
      if (t)
        jobs.push_back({a, p, t, {}});
    }
  }
  for (auto &z : feasible) {
    auto i = upper_bound(jobs.begin(), jobs.end(), z.p0,
                         [](I p, const Job &j) { return p < j.p; });
    for (; i != jobs.end() && i->p <= z.pmax; ++i)
      if (z.T % i->small == 0) {
        auto row = z.bounds(i->p);
        if (row.l <= row.h) {
          counts.intervals++;
          i->rows.push_back(row);
        }
      }
  }
  erase_if(jobs, [](const Job &j) { return j.rows.empty(); });
  return jobs;
}

int main() {
  make_grid();
  sp = primes(X);
  smallest.resize(X + 1);
  ispr.resize(X + 1);
  for (I z : sp) {
    ispr[z] = true;
    for (I j = z; j <= X; j += z)
      if (!smallest[j])
        smallest[j] = z;
  }
  smallPrim = primorial(250);
  map<int, vector<Ex>> by_first;
  set<Ex> unique;
  int a, b, c, d;
  while (cin >> a) {
    if (!(cin >> b >> c >> d))
      fail("incomplete profile");
    Ex t{a, b, c, d};
    for (int e : t)
      if (e < 1 || e > 4000)
        fail("unexpected exponent");
    if (!unique.insert(t).second)
      fail("duplicate");
    by_first[a].push_back(t);
  }
  if (!cin.eof() || unique.size() != 102533)
    fail("missing profiles");
  cerr << "Loaded " << unique.size() << " profiles.\n"
       << "a  profiles  projected  intervals  deferred_jobs  CPU_seconds\n";
  vector<Job> later;
  for (auto &[a, ts] : by_first) {
    auto jobs = intervals(a, ts);
    batch(jobs, X, later);
    cerr << a << " " << counts.profiles << " " << counts.projected << " "
         << counts.intervals << " " << later.size() << " "
         << double(clock()) / CLOCKS_PER_SEC << endl;
  }
  vector<Job> unfinished;
  batch(later, EXTRA, unfinished);
  if (!unfinished.empty())
    fail("unprocessed cases");
  assert(counts.profiles == I(unique.size()));
  cout << "Profiles " << counts.profiles << ", after logarithmic projection "
       << counts.projected << "\n";
  cout << "Prime intervals " << counts.intervals << ", short "
       << counts.short_ranges << ", long without a small factor "
       << counts.long_ranges << "\n";
  cout << "Forced bases tested " << counts.forced << ", lifts " << counts.lifts
       << ", inverse searches " << counts.inverse_ranges << "\n";
  cout << "Pairs checked " << counts.pairs << ", modular fallbacks "
       << counts.congruences << "\n";
  cout << "No survivor.\n";
}
