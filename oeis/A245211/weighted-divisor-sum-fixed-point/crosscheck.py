"""Second check for the four-prime case. Use Python with assertions enabled."""

if not __debug__:
    raise RuntimeError("This verifier requires assertions")

from itertools import combinations
from collections import Counter
from math import gcd, isqrt, prod
from bisect import bisect_right
from array import array


def valid(rows):
    """Eliminate log_p s, r, q using only integer operations."""
    for j in [3, 2, 1]:
        lower, upper, other = [], [], []
        for row, strict in rows:
            if row[j] == 0:
                other.append((row, strict))
            else:
                (lower if row[j] > 0 else upper).append((row, strict))
        for low, ls in lower:
            for u, us in upper:
                other.append(
                    (tuple(low[j] * x - u[j] * y for x, y in zip(u, low)), ls or us)
                )
        rows = other
    return all(r[0] > 0 if s else r[0] >= 0 for r, s in rows)


def enumerate_four(step_strict, order_strict):
    ordered = [
        ((-1, 1, 0, 0), order_strict),
        ((0, -1, 1, 0), order_strict),
        ((0, 0, -1, 1), order_strict),
    ]
    result = set()
    counts = Counter()

    # S = 8 + 5*sum beta_i * t_i, t=(1,log_p q,log_p r,log_p s)
    def solve(big, seen, exponents, sequence, rows, cap):
        if len(sequence) == 6:
            counts[sequence] += 1
            result.add(exponents)
            return
        budget = [8, 0, 0, 0]
        for j in range(seen):
            budget[j] += 5 * (exponents[j] or 2)
        for i in range(min(4, seen + 1)):
            if i == seen:
                options = (0,) if i in big else (1,)
            elif exponents[i] == 0:
                options = (
                    e for e in range(4, cap // 5 - 1) if e % 4 in (0, 1) and e % 12 != 5
                )
            else:
                continue
            for e in options:
                row = budget.copy()
                row[i] -= 5 * (1 if i == seen else e + 2)
                newrows = rows + [(tuple(row), step_strict)]
                if not valid(newrows):
                    break
                newexps = list(exponents)
                newexps[i] = e
                label = ("pqrs" if i == seen else "PQRS")[i]
                # Seen singletons pay 5t <= S, approximations 10t <= 2S.
                # An exact upgrade costs 5(e-2)t <= S-20t <= S-20.
                newcap = (2 if e else 3) * cap if i == seen else 2 * cap - 20
                solve(
                    big,
                    max(seen, i + 1),
                    tuple(newexps),
                    sequence + label,
                    newrows,
                    newcap,
                )

    for big in combinations(range(4), 2):
        solve(big, 0, (0, 0, 0, 0), "", ordered, 8)
    return result, counts


patterns = sorted(enumerate_four(False, True)[0])


def primes(m):
    bs = bytearray(b"\1") * (m + 1)
    bs[:2] = b"\0\0"
    for i in range(2, isqrt(m) + 1):
        if bs[i]:
            bs[i * i :: i] = b"\0" * ((m - i * i) // i + 1)
    return [i for i, ok in enumerate(bs) if ok]


P = primes(200000)
assert len(patterns) == len(set(patterns)) == 357


def moment(x, e):
    if x == 1:
        return (e + 1) * (e + 2) // 2
    return (((e + 1) * x - e - 2) * x ** (e + 1) + 1) // (x - 1) ** 2


def first():
    for a, b, c, d in patterns:
        B = (b + 1) * (c + 1) * (d + 1)
        T = (a + 1) * B + 1
        assert 4 * T < P[-1]
        for p in P[bisect_right(P, a * B) : bisect_right(P, 4 * T)]:
            A = moment(p, a)
            U = T * p**a
            delta = U - A * B
            if delta <= 0:
                continue
            lo = max(p, A * b * (c + 1) * (d + 1) // delta)
            hi = 3 * U // delta
            yield a, b, c, d, p, A, U, lo, hi


def sieve_pass():
    intervals = [
        (P[min(i + 63, len(P) - 1)], prod(P[i : i + 64])) for i in range(0, len(P), 64)
    ]
    for a, b, c, d, p, A, U, lo, hi in first():
        L = A // gcd(A, U)
        if L > 1:
            hi = min(hi, L)
        for v, m in intervals:
            if gcd(L, m) > 1:
                if v <= lo:
                    break
                firstfactor = next(t for t in P if L % t == 0)
                hi = min(hi, firstfactor)
                if hi <= lo:
                    break
                yield a, b, c, d, p, A, U, lo, hi
                break
            if v >= lo or v == P[-1]:
                if lo < hi:
                    yield a, b, c, d, p, A, U, lo, hi
                break


def reach(a, b, c, d, p, A, U, lo, hi):
    # both repeated first: test at upper bound of interval for M, lower for thresholds
    if c != 1 or d != 1:
        return True
    t = 4 * (1 + 4 * (a + 1) * (b + 1))
    m = t * (p - 1) ** 2 * hi**2

    def dfs(m, pend, n):
        if not pend:
            return True
        if n and dfs(m * m, pend, n - 1):
            return True
        for k in pend:
            if (
                k == 1
                and (p - 1) ** 2 * A <= m
                and dfs(m * p**a // (p - 1) ** 2, pend - {1}, n)
            ):
                return True
            if (
                k == 2
                and lo**2 * moment(lo + 1, b) <= m
                and dfs(m * hi**b // lo**2, pend - {2}, n)
            ):
                return True
        return False

    return dfs(m, {1, 2}, 2)


def qlist(m):
    assert isqrt(m) <= P[-1]
    out = array("I")
    for begin in range(0, m + 1, 1 << 19):
        end = min(begin + (1 << 19), m + 1)
        flags = bytearray(b"\1") * (end - begin)
        if not begin:
            flags[:2] = b"\0\0"
        for k in P:
            if k * k >= end:
                break
            i = max((begin + k - 1) // k * k, k * k)
            if i < end:
                flags[i - begin :: k] = b"\0" * ((end - 1 - i) // k + 1)
        out.extend(i + begin for i, x in enumerate(flags) if x)
    return out


def root(value, e):
    if e == 1:
        return value
    lo, hi = 1, 1 << ((value.bit_length() + e - 1) // e)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid**e > value:
            hi = mid
        else:
            lo = mid
    return lo if lo**e == value else 0


def one_more(N, E, f, e, x, q):
    # forced x with exponent f, only one other prime power remains
    u, v = N * x**f, E * moment(x, f)
    delta = u - (e + 1) * v
    if delta <= 0:
        return False
    # e/y <= delta/v < e/(y-1) determines the only possible integer y.
    y = (e * v + delta - 1) // delta
    return y > q and y != x and moment(y, e) * v == u * y**e


def both_simple(N, E, q):
    if N >= 5 * E:
        return False
    if E == 1:
        return False
    if one_more(N, E, 1, 1, E, q):
        return True
    t = N - 4 * E - 1
    if t % 4 or t <= 0:
        return False
    discr = (t // 2) ** 2 - 4 * E
    return discr > 0 and isqrt(discr) ** 2 == discr and t // 2 - isqrt(discr) > 2 * q


def mixed(N, E, e, q):
    if E == 1:
        return True
    if one_more(N, E, 1, e, E, q):
        return True
    for j in range(1, e + 1):
        if (q + 1) ** j > E:
            break
        y = root(E, j)
        if y > q and one_more(N, E, e, 1, y, q):
            return True
        # E=x*y^j, with x simple, y repeated. Test y mod small primes.
        if (q + 1) ** (j + 1) > E:
            break
        for m in P[: bisect_right(P, min(q, 251))]:
            if not any(
                ((2 * E + pow(t, j, m)) * moment(t, e) - N * pow(t, e, m)) % m == 0
                for t in range(1, m)
            ):
                break
        else:
            print("modular remainder", N, E, e, q, j, flush=True)
            return True
    return False


def verify():
    assert all(
        moment(x, e) == sum((i + 1) * x**i for i in range(e + 1))
        for x in (1, 2, 7, 1031)
        for e in range(1, 65)
    )
    inputs = list(sieve_pass())
    data = [args for args in inputs if reach(*args)]
    print(
        "patterns, after p sieve, reach, max q",
        len(patterns),
        len(inputs),
        len(data),
        max(i[-1] for i in data),
        flush=True,
    )
    ps = qlist(max(z[-1] for z in data))
    report = Counter()
    hits = []
    for a, b, c, d, p, A, U, lo, hi in data:
        T = (a + 1) * (b + 1) * (c + 1) * (d + 1) + 1
        assert U == T * p**a
        left, right = bisect_right(ps, lo), bisect_right(ps, hi)
        report["q candidates"] += right - left
        for q in ps[left:right]:
            B = moment(q, b)
            N, E = U * q**b, A * B
            if N <= (c + 1) * (d + 1) * E:
                continue
            report["positive gap"] += 1
            if a == 1 and 2 * p + 1 > q:
                x = 2 * p + 1
            elif b == 1 and U % B:
                x = B
            else:
                x = None
            if x:
                report["forced"] += 1
                if not (one_more(N, E, c, d, x, q) or one_more(N, E, d, c, x, q)):
                    continue
            else:
                g = gcd(N, E)
                N //= g
                E //= g
                if c == d == 1:
                    report["quadratic"] += 1
                    if not both_simple(N, E, q):
                        continue
                else:
                    assert c == 1 or d == 1, (a, b, c, d, p, q)
                    report["mixed"] += 1
                    if not mixed(N, E, max(c, d), q):
                        continue
            hits.append((a, b, c, d, p, q))
    print(len(data), len(ps), report, len(hits), hits[:50])
    assert not hits


if __name__ == "__main__":
    verify()
