"""Independent check of every included and omitted p*r² prefix (Python, python-flint, gmpy2)."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt, prod
from pathlib import Path
import sys

from flint import fmpz


def sieve(bound):
    a = bytearray([1]) * (bound + 1)
    a[:2] = b"\0\0"
    for p in range(2, isqrt(bound) + 1):
        if a[p]:
            a[p * p::p] = bytes((bound - p * p) // p + 1)
    return a


small = sieve(200000)


def factors(n):
    # FLINT supplies hints. Factorization of the order has to pass
    # independent primality and product checks.
    return [(int(p), e) for p, e in fmpz(n).factor()]


@lru_cache(maxsize=200000)
def prime(n):
    if n <= 200000:
        return bool(small[n])
    fs = factors(n - 1)
    assert prod(p**e for p, e in fs) == n - 1
    for p, _ in fs:
        assert 1 < p < n and prime(p)
        # Each prime power in n-1 divides the order of some unit.
        # Therefore n-1 divides phi(n), forcing n prime.
        for a in range(2, n):
            if pow(a, n - 1, n) != 1:
                return False
            if pow(a, (n - 1) // p, n) != 1:
                break
        else:
            return False
    return True


def certify(b, c, r, d, h, f):
    assert len(str(r)) < d <= h and (pow(10, d, b) * c + 1) % b == 0
    assert pow(10, h, b) == 1
    fs = factors(h)
    assert prod(p**e for p, e in fs) == h
    for p, _ in fs:
        assert prime(p) and pow(10, h // p, b) != 1
    if f:
        assert 1 < f and len(str(f)) < d
        assert pow(10, h, b * f) == 1 and (pow(10, d, b * f) * c + 1) % (b * f) == 0


def conflict(c, u, v):
    # The same exponent d must work in both projections, hence so
    # must j = d mod g. No assumption that either group is cyclic.
    b, h = u
    e, k = v
    g = gcd(h, k)
    if g == 1:
        return False
    x, y = pow(-c, h // g, b), pow(-c, k // g, e)
    a, t = pow(10, h // g, b), pow(10, k // g, e)
    for _ in range(g):
        if x == y == 1:
            return False
        x = x * a % b
        y = y * t % e
    return True


def reject(b, c):
    if gcd(c, b) > 1 or (c + 1) % gcd(b, 9):
        return "gcd"
    parts = []
    for p, e in factors(b):
        v = p**e
        h = (v // p) * (p - 1)
        assert v > 1 and b % v == 0 and pow(10, h, v) == 1
        if pow(-c, h, v) != 1:
            return "power"
        for l, multiplicity in factors(h):
            for _ in range(multiplicity):
                if h % l or pow(10, h // l, v) != 1:
                    break
                h //= l
        if pow(-c, h, v) != 1:
            return "power"
        parts.append((v, h))
    for u, v in combinations(parts, 2):
        if conflict(c, u, v):
            return "conflict"
    raise ValueError(f"Unjustified omission for B={b}, c={c}")


def check_prefixes(path):
    primes = [p for p, ok in enumerate(small) if ok and p != 2 and p != 5]
    counts = Counter()
    least = {}
    with Path(path).open() as data:
        rows = (tuple(map(int, row.split())) for row in data)
        row = next(rows, None)
        for r in primes:
            for p in primes:
                m = p*r*r
                if p >= r or m >= 10**14:
                    break
                b = m - 10
                c = int(f"{p}1{r}20")
                if not c < b <= 10*c:
                    continue
                if row is None or row[:2] != (p, r):
                    counts[reject(b, c)] += 1
                    continue
                _, _, d, h, f = row
                certify(b, c, r, d, h, f)
                kind = "fixed divisor" if f else "retained"
                counts[kind] += 1
                least[kind] = min(least.get(kind, row[2:4]), (d, h))
                row = next(rows, None)
        assert row is None
    print(sum(counts.values()), dict(counts), least)


def check_sieve(path, table):
    from gmpy2 import gcd as big_gcd, mpz, powmod

    primorial = mpz(prod(p for p in range(2, 10001) if small[p]))
    periods = Counter()
    worst = 0
    first = None
    with Path(path).open() as data, Path(table).open() as records:
        for line in data:
            p, r, d, h, f = map(int, line.split())
            b, c = p*r*r - 10, int(f"{p}1{r}20")
            if f:
                assert 1 < f <= 10000 and small[f]
                continue
            a, u, value, *fs = map(int, next(records).split())
            assert (a, u) == (p, r)
            if value < 0:
                k = -value
                assert 2 <= k == len(fs)
                for j, factor in enumerate(fs):
                    assert 1 < factor <= 10000 and small[factor] and d >= 6
                    modulus = b * factor
                    assert pow(10, h*k, modulus) == 1
                    assert (c * pow(10, d + h*j, modulus) + 1) % modulus == 0
                periods[k] += 1
            else:
                assert not fs
                modulus = b * primorial
                residue = c * powmod(10, d + h*value, modulus) + 1
                assert big_gcd(residue, modulus) == b
                periods[0] += 1
                if periods[0] % 50000 == 0:
                    print("Verified clean terms", periods[0], flush=True)
                worst = max(worst, value)
                candidate = d + h*value, p, r, d, h, value
                if first is None or candidate < first:
                    first = candidate
        assert next(records, None) is None
    print("By period (0 = retained)", dict(periods), "largest witness index", worst,
          "shortest witnessed term", first)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    if len(sys.argv) == 2:
        check_prefixes(sys.argv[1])
    elif len(sys.argv) == 3:
        check_sieve(sys.argv[1], sys.argv[2])
    else:
        raise SystemExit("Usage: verify_middle.py progressions [sieve]")
