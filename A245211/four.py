"""Exclude p^a q^b r s with four distinct primes and a,b > 1, in any order."""

from bisect import bisect
from collections import Counter
from itertools import combinations
from math import gcd, isqrt, prod


def feasible(rows):
    """Eliminate log_p s, log_p r and log_p q, preserving strict inequalities."""
    for i in (3, 2, 1):
        low = [r for r in rows if r[i] > 0]
        high = [r for r in rows if r[i] < 0]
        rows = [r for r in rows if not r[i]]
        for x in low:
            for y in high:
                rows.append(tuple(x[i] * b - y[i] * a for a, b in zip(x, y)))
    return all(r[0] > 0 for r in rows)


def profiles():
    result = set()

    def extend(seen, ex, rows):
        if seen == 4 and 0 not in ex:
            result.add(ex)
            return
        budget = [8, 0, 0, 0]
        for i in range(seen):
            budget[i] += 5 * (ex[i] or 2)
        for i in range(min(4, seen + 1)):
            if i == seen:
                choices = [ex[i]]
            elif ex[i] == 0:
                choices = (e for e in range(4, 231) if e % 4 in (0, 1) and e % 12 != 5)
            else:
                continue
            for e in choices:
                row = budget.copy()
                row[i] -= 5 * (1 if i == seen else e + 2)
                if not feasible(rows + [row]):
                    break
                extend(max(i + 1, seen), ex[:i] + (e,) + ex[i + 1 :], rows + [row])

    for pair in combinations(range(4), 2):
        extend(
            0,
            tuple(0 if i in pair else 1 for i in range(4)),
            [(-1, 1, 0, 0), (0, -1, 1, 0), (0, 0, -1, 1)],
        )
    return sorted(result)


def H(p, e):
    if p == 1:
        return (e + 1) * (e + 2) // 2
    return (((e + 1) * p - e - 2) * p ** (e + 1) + 1) // (p - 1) ** 2


def sieve(limit):
    prime = bytearray([1]) * (limit + 1)
    prime[0:2] = bytes(2)
    for i in range(2, isqrt(limit) + 1):
        if prime[i]:
            prime[i * i :: i] = bytes((limit - i * i) // i + 1)
    return prime


def blocked(t, p, lo, hi):
    # Start p,q in the middle state and both simple bases unseen.
    a, b, c, d = t
    if c + d != 2:
        return False
    m = 4 * (prod(e + 1 for e in t) + 1) * (p - 1) ** 2 * (hi - 1) ** 2
    v = (p - 1) ** 2 * H(p, a)
    w = (lo - 1) ** 2 * H(lo, b)
    for power in (1, 2, 4):
        cap = m**power
        if v <= cap and w <= (cap * p**a // (p - 1) ** 2) ** (4 // power):
            return False
        if w <= cap and v <= (cap * hi**b // (lo - 1) ** 2) ** (4 // power):
            return False
    return True


def intervals(ts):
    limit = max(4 * (prod(e + 1 for e in t) + 1) for t in ts)
    prime = sieve(limit)
    ps = [p for p in range(limit + 1) if prime[p]]
    primorial = [1]
    for p in ps:
        primorial.append(primorial[-1] * p)
    for t in ts:
        a, b, c, d = t
        D = prod(e + 1 for e in t)
        T = D + 1
        for p in ps[bisect(ps, D * a // (a + 1)) : bisect(ps, 4 * T)]:
            A = H(p, a)
            gap = T * p**a - A * (D // (a + 1))
            if gap <= 0:
                continue
            lo = max(p + 1, 1 + A * b * (c + 1) * (d + 1) // gap)
            hi = 3 * T * p**a // gap
            if a == 1:
                hi = min(hi, 2 * p + 1)
            if lo > hi:
                continue
            L = A // gcd(A, T)
            if gcd(L, primorial[bisect(ps, lo - 1)]) != 1:
                continue
            if not blocked(t, p, lo, hi):
                yield t, p, lo, hi


def last(N, E, e, q):
    """Test whether H_e(x)/x^e=N/E with an integer x>q."""
    gap = N - (e + 1) * E
    if gap <= 0:
        return False
    x = (e * E + gap - 1) // gap
    return x > q and H(x, e) * E == N * x**e


def two_simple(N, E, q):
    # Reduced denominator must be r, s or rs. 1 is too small.
    g = N - 4 * E
    if E <= q or g <= 0:
        return False
    if g > 2 and (2 * E + 1) % (g - 2) == 0:
        other = (2 * E + 1) // (g - 2)
        if other > q and other != E:
            return True
    if g % 4 != 1 or E <= q * q:
        return False
    total = (g - 1) // 2
    disc = total * total - 4 * E
    return disc > 0 and isqrt(disc) ** 2 == disc and total - isqrt(disc) > 2 * q


def mixed(N, E, e, q):
    # One simple x, one y^e. E=x^j y^i. Check every possible j,i.
    if E <= q:
        return False
    if last(N * E, E * (2 * E + 1), e, q):
        return True
    for i in range(1, e + 1):
        if (q + 1) ** i > E:
            break
        # j=0: an exact i-th power determines y.
        low, high = q, 1 << ((E.bit_length() + i - 1) // i)
        while low + 1 < high:
            y = (low + high) // 2
            if y**i < E:
                low = y
            else:
                high = y
        y = high
        if y**i == E and last(N * y**e, E * H(y, e), 1, q):
            return True
        # j=1: y divides E. Every prime not dividing E must allow a nonzero root.
        if (q + 1) ** (i + 1) > E:
            continue
        for ell in small:
            if E % ell and all(
                ((2 * E + pow(y, i, ell)) * H(y, e) - N * pow(y, e, ell)) % ell
                for y in range(1, ell)
            ):
                break
        else:
            raise ArithmeticError(("unresolved congruences", N, E, e, q, i))
    return False


def check(ts):
    ranges = list(intervals(ts))
    max_q = max(hi for _, _, _, hi in ranges)
    prime = sieve(2 * max_q + 1)
    counts = Counter()
    for t, p, lo, hi in ranges:
        a, b, c, d = t
        T = prod(e + 1 for e in t) + 1
        A, P = H(p, a), T * p**a
        q = prime.find(b"\x01", lo, hi + 1)
        while q != -1:
            N, E = P * q**b, A * H(q, b)
            if N > E * (c + 1) * (d + 1):
                if c == d == 1:
                    counts["two simple"] += 1
                    g = gcd(N, E)
                    hit = two_simple(N // g, E // g, q)
                elif a == 1 and 2 * p + 1 != q or b == 1 and (2 * q + 1) % p:
                    counts["forced"] += 1
                    z = 2 * p + 1 if a == 1 and 2 * p + 1 != q else 2 * q + 1
                    hit = (
                        prime[z]
                        and z > q
                        and any(
                            last(N * z**u, E * H(z, u), v, q)
                            for u, v in ((c, d), (d, c))
                        )
                    )
                else:
                    if min(c, d) != 1:
                        raise ArithmeticError(("missing forced prime", t, p, q))
                    counts["mixed"] += 1
                    g = gcd(N, E)
                    hit = mixed(N // g, E // g, max(c, d), q)
                if hit:
                    raise ArithmeticError(("candidate needs inspection", t, p, q, N, E))
            q = prime.find(b"\x01", q + 1, hi + 1)
    print("Prime intervals:", len(ranges), "largest endpoint:", max_q)
    print("Completions tested:", dict(counts))
    print("No survivor.")


small = [i for i, x in enumerate(sieve(500)) if x]
if __name__ == "__main__":
    ts = profiles()
    print(
        "Profiles:",
        len(ts),
        "max divisor count:",
        max(prod(e + 1 for e in t) for t in ts),
        flush=True,
    )
    check(ts)
