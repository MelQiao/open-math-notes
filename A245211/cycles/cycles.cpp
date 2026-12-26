// Exclude squarefree fixed points for odd k from 3 through 403.
// The input lists are certified by check.gp. All arithmetic is integral.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <functional>
#include <gmpxx.h>
#include <iostream>
#include <numeric>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
#ifdef NDEBUG
#error "Build with assertions enabled"
#endif
using namespace std;
using Z = mpz_class;
using U = uint32_t;
using H = uint64_t;
constexpr int K = 403, N = 24, R = 128;
using State = array<int, N>;
using Costs = array<int, N + 1>;
int k, n, m, lo, hi;
vector<int> primes, primitive;
vector<Z> labels;
U all, same_prev, same_next, threes, twos;
int which[N], gaps[N];

void init_primes() {
  for (int p = 2; p <= 5000; p++) {
    if (any_of(primes.begin(), primes.end(), [p](int q) { return p % q == 0; }))
      continue;
    primes.push_back(p);
    if (p == 2)
      continue;
    int x = 2, i = 1;
    while (x != 1) {
      x = 2 * x % p;
      i++;
    }
    if (i == p - 1)
      primitive.push_back(p);
  }
}

int moduli[N], cap[N][R], halfval[N][R];
U divisor_mask[N];
uint8_t image[N][N][R], preimage[N][N][R];

// Each state contains residues of y = p+1, starting from zero.
// cap[i][x] counts the legal halvings of x before hitting 1.
void init_tables() {
  all = (1u << n) - 1;
  same_prev = same_next = threes = twos = 0;
  for (int r = 0; r < n; r++) {
    if (r && labels[r - 1] == labels[r]) {
      same_prev |= 1u << r;
      same_next |= 1u << (r - 1);
    }
    if (labels[r] % 3 == 0)
      threes |= 1u << r;
    if (labels[r] % 3 == 2)
      twos |= 1u << r;
  }
  for (int i = 0; primitive.at(i) < R; i++) {
    assert(i < N);
    int p = moduli[i] = primitive[i];
    divisor_mask[i] = 0;
    cap[i][0] = k;
    int z = 1;
    for (int j = 1; j < p; j++) {
      z = z * 2 % p;
      cap[i][z] = j - 1;
    }
    for (int v = 0; v < p; v++)
      halfval[i][v] = (v % 2 ? v + p : v) / 2;
    for (int r = 0; r < n; r++) {
      int t = mpz_fdiv_ui(labels[r].get_mpz_t(), p);
      if (!t)
        divisor_mask[i] |= 1u << r;
      for (int v = 0; v < p; v++) {
        int w = (t * (v + p - 1) + 1) % p;
        image[r][i][v] = w;
        if (t)
          preimage[r][i][w] = v;
      }
    }
  }
}
int use_moduli(int length) {
  int b = min(R - 1, length + 1);
  int v =
      upper_bound(primitive.begin(), primitive.end(), b) - primitive.begin();
  assert(v >= 1 && v < N && primitive[v - 1] <= k);
  return v;
}
inline U forward_choices(U left, int first) {
  return left & (~U(0) << first) & ~(same_prev & (left << 1));
}

// A segment between two gaps of length at least t starts and ends
// with zero residues. For at most five labels enumerate all segments.
State st[N + 1]{}, backward[N + 1]{};
Costs best;
void segments(int t, int d, U left, int first, int cost) {
  const State &s = st[d];
  State &a = st[d + 1];
  for (U bits = forward_choices(left, first); bits; bits &= bits - 1) {
    int r = countr_zero(bits);
    int bound = t - 1;
    bool zero = true;
    for (int i = 0; i < m; i++) {
      a[i] = image[r][i][s[i]];
      zero = zero && a[i] == 0;
      bound = min(bound, cap[i][a[i]]);
    }
    if (zero)
      best[d + 1] = max(best[d + 1], cost);
    if (d + 1 == min(n, 5))
      continue;
    for (int j = 0; j <= bound; j++) {
      segments(t, d + 1, left ^ (1u << r), j ? 0 : r + 1, cost + j);
      if (j != bound)
        for (int i = 0; i < m; i++)
          a[i] = halfval[i][a[i]];
    }
  }
}

// Raise the allowed internal gap length to D by concatenating
// shorter segments with gaps of exactly D. A negative bound means
// impossible. Test the largest gap by cutting the cycle there.
int lower_bound_gap() {
  int lower = (k + n - 1) / n;
  if (n < 10 || lower < 12)
    return lower;
  Costs c{};
  for (int j = 1; j <= n; j++)
    c[j] = 11 * (j - 1);
  for (int D = 12; D <= min(125, k); D++) {
    if (binary_search(primitive.begin(), primitive.end(), D + 1)) {
      m = use_moduli(D);
      best.fill(-1);
      segments(D, 0, all, 0, 0);
      for (int j = 1; j <= 5; j++)
        c[j] = min(c[j], best[j]);
    }
    for (int j = 2; j <= n; j++)
      for (int i = 1; i < j; i++)
        if (c[i] >= 0 && c[j - i] >= 0)
          c[j] = max(c[j], c[i] + D + c[j - i]);
    if (D >= lower && c[n] >= 0 && c[n] + D >= k)
      return D;
  }
  return max(lower, 126);
}

// The filter only rejects absent keys. Collisions cost time but cannot
// remove a matching suffix. Wraparound is intentional in unsigned hashes.
struct Filter {
  vector<U> bits;
  void reset(int logsize) {
    assert(0 < logsize && logsize <= 27);
    bits.assign(1u << logsize, 0);
  }
  void insert(H h) {
    U a = U(h), b = U(h >> 32) | 1;
    for (int i = 0; i < 4; i++, a += b)
      bits[(a >> 5) & (bits.size() - 1)] |= 1u << (a & 31);
  }
  bool contains(H h) const {
    U a = U(h), b = U(h >> 32) | 1;
    for (int i = 0; i < 4; i++, a += b)
      if (!(bits[(a >> 5) & (bits.size() - 1)] & (1u << (a & 31))))
        return false;
    return true;
  }
};
Filter filters[N + 1];
int split, layers;
H fingerprint(U mask, const State &s) {
  H h = mask;
  for (int i = 0; i < m && i < 12; i++)
    h = h * 131 + ((mask & divisor_mask[i]) ? 0 : s[i]);
  h ^= h >> 29;
  h *= 0x9e3779b97f4a7c15ULL;
  h ^= h >> 31;
  h *= 0xd6e8feb86659fd93ULL;
  return h ^ (h >> 33);
}
H visits, reverse_visits, exact_checks;
vector<int> mincost, maxcost;

// Traverse a suffix backwards from the long gap. Its length D is
// reserved separately; on the first call the residue is already zero.
// -1 means the earlier residue is unconstrained in this modulus.
void suffix(int depth, U left, int cost, int last) {
  reverse_visits++;
  const State &s = backward[depth];
  State &a = backward[depth + 1];
  U mask = all ^ left;
  if (depth + layers > split)
    filters[depth].insert(fingerprint(mask, s));
  if (depth == split) {
    mincost[mask] = min(mincost[mask], cost);
    maxcost[mask] = max(maxcost[mask], cost);
    return;
  }
  int end = depth ? min(hi, k - lo - cost) : 0;
  State u;
  for (int i = 0; i < m; i++)
    u[i] = s[i];
  for (int j = 0; j <= end; j++) {
    U allowed = left & ~(same_next & (left >> 1));
    if (depth && j == 0)
      allowed &= (1u << last) - 1;
    bool stop = false;
    for (int i = 0; i < m; i++)
      if (u[i] == 1) {
        // To first reach 1 inside a group of labels at the same position,
        // some label at or before the current one must vanish modulo p.
        stop = true;
        U d = divisor_mask[i] & left;
        if (!d) {
          allowed = 0;
          break;
        }
        allowed &= ~U(0) << countr_zero(d);
      }
    for (U bits = allowed; bits; bits &= bits - 1) {
      int r = countr_zero(bits);
      bool ok = true;
      for (int i = 0; i < m; i++) {
        if (u[i] < 0)
          a[i] = -1;
        else if (divisor_mask[i] & (1u << r)) {
          if (u[i] != 1) {
            ok = false;
            break;
          }
          a[i] = -1;
        } else
          a[i] = preimage[r][i][u[i]];
      }
      if (ok)
        suffix(depth + 1, left ^ (1u << r), cost + j, r);
    }
    if (stop)
      break;
    if (j != end)
      for (int i = 0; i < m; i++)
        if (u[i] > 0)
          u[i] = 2 * u[i] % moduli[i];
  }
}

// In the full cycle prod(labels)-2^k = 1, so this initial y is unique.
void exact() {
  exact_checks++;
  int offset = 0;
  Z y = 0;
  for (int i = 0; i < n; i++) {
    y = y * labels[which[i]] + ((labels[which[i]] - 1) << offset);
    offset += gaps[i];
  }
  assert(offset == k);
  Z start = y;
  for (int i = 0; i < n; i++) {
    y = labels[which[i]] * (y - 1) + 1;
    for (int j = 0; j < gaps[i]; j++) {
      assert(y % 2 == 0);
      y /= 2;
      Z x = y - 1;
      for (int p : primes)
        if (x > p && x % p == 0)
          return;
    }
  }
  assert(y == start);
  cerr << "Unresolved word for k=" << k << ", initial y=" << start << endl;
  throw runtime_error("no divisor found");
}

void prefix(int depth, U left, int rem, int first) {
  visits++;
  const State &s = st[depth];
  State &a = st[depth + 1];
  int pending = n - depth;
  if (pending == split &&
      (rem < lo + mincost[left] || rem > hi + maxcost[left]))
    return;
  if (pending <= split && pending + layers > split &&
      !filters[pending].contains(fingerprint(left, s)))
    return;
  if (pending == 1) {
    if (rem > hi || rem < lo)
      return;
    int r = countr_zero(left);
    if (r < first)
      return;
    for (int i = 0; i < m; i++)
      if (image[r][i][s[i]] != 0)
        return;
    which[depth] = r;
    gaps[depth] = rem;
    exact();
    return;
  }
  // Modulo 3 only a multiplier congruent to 2 can bring a nonzero
  // back to zero. A remaining factor 3 would create a nonzero.
  if (!(left & twos) && ((left & threes) || s[0] != 0))
    return;
  int low = max(0, rem - (pending - 1) * hi);
  for (U bits = forward_choices(left, first); bits; bits &= bits - 1) {
    int r = countr_zero(bits);
    which[depth] = r;
    int high = min(hi, rem - lo);
    for (int i = 0; i < m; i++) {
      a[i] = image[r][i][s[i]];
      high = min(high, cap[i][a[i]]);
    }
    for (int j = 0; j <= high; j++) {
      if (j >= low && (j != 0 || (left >> (r + 1)) != 0)) {
        gaps[depth] = j;
        prefix(depth + 1, left ^ (1u << r), rem - j, j ? 0 : r + 1);
      }
      if (j != high)
        for (int i = 0; i < m; i++)
          a[i] = halfval[i][a[i]];
    }
  }
}

void check() {
  sort(labels.begin(), labels.end(), greater<Z>());
  n = int(labels.size());
  assert(n >= 2 && n <= N);
  init_tables();
  if (!twos)
    return;
  split = n / 2;
  layers = min(3, split);
  int b = n >= 17 ? 27 : n >= 15 ? 25 : min(23, 4 * split - 1);
  int start = lower_bound_gap();
  assert(start >= 2 && start <= k);
  for (lo = start; lo <= k; lo = hi + 1) {
    m = use_moduli(lo);
    hi = lo >= 58 ? k : min(k, primitive[m] - 2);
    for (int i = 0; i < layers; i++)
      filters[split - i].reset(max(3, b - 3 * i));
    mincost.assign(1u << n, k + 1);
    maxcost.assign(1u << n, -k);
    suffix(0, all, 0, 0);
    prefix(0, all, k, 0);
  }
}

int main() {
  init_primes();
  int excluded = 0, required = 0;
  H total = 0, rev = 0, tests = 0;
  for (int index = 1; index <= K; index += 2) {
    string line;
    if (!getline(cin, line))
      throw runtime_error("missing factorization");
    istringstream in(line);
    if (!(in >> k) || k != index)
      throw runtime_error("index mismatch");
    labels.clear();
    Z x, t = 1;
    while (in >> x) {
      if (x <= 2)
        throw runtime_error("bad label");
      labels.push_back(x);
      t *= x;
    }
    if (!in.eof() || t != (Z(1) << k) + 1)
      throw runtime_error("wrong product");
    if (k == 1)
      continue;
    visits = reverse_visits = exact_checks = 0;
    check();
    excluded++;
    required += !twos;
    total += visits;
    rev += reverse_visits;
    tests += exact_checks;
    cerr << k << " " << n << " " << visits << " " << reverse_visits << " "
         << exact_checks << endl;
  }
  if (cin >> k)
    throw runtime_error("extra input");
  cout << "Odd counts excluded " << excluded << ", by modulus 3 alone "
       << required << "\n";
  cout << "Forward visits " << total << ", reverse visits " << rev
       << ", exact checks " << tests << "\n";
  cout << "No survivor.\n";
}
