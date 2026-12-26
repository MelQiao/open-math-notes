"""Eliminate every prime divisor r of b up to two million for the surviving words."""
from collections import defaultdict
from math import isqrt
from itertools import islice
import gmpy2 as g
from Pentad import TESTS, candidates, end, factor, square

LIMIT = 2000000
LAST = 1 + isqrt(10*LIMIT)


def produce(words):
    short = set()
    suffix = set()
    for w in words:
        for j in range(5):
            if w[j] == "0":
                continue
            c = end(w, j)
            if square(c):
                suffix.add(c)
            for k in (3, 4):
                p = c % 10**k
                if 10**(k-1) <= p and square(p):
                    short.add(p)
    for p in sorted(short):
        yield g.mpz(p), len(str(p))
    # Reconstruct each cyclic word from a five-digit suffix, including initial zeroes.
    for c in sorted(suffix):
        digits = list(map(int, f"{c:05d}"[::-1]))
        x, t = g.mpz(c), g.mpz(100000)
        if c >= 10000:
            yield x, 5
        for k in range(6, LAST+1):
            u = digits[(k-1) % 5]
            x += u*t
            t *= 10
            if u:
                yield x, k


def remainders(m, moduli):
    # Standard product/remainder tree. Every leaf returns m % moduli[j].
    if len(moduli) == 1:
        return [m % moduli[0]]
    above = [x*y for x, y in zip(moduli[::2], moduli[1::2])]
    if len(moduli) % 2:
        above.append(moduli[-1])
    rem = remainders(m, above)
    return [rem[j//2] % x for j, x in enumerate(moduli)]


def possibilities(stream, verbose=False):
    screen = g.primorial(1000)
    all_primes = g.primorial(LIMIT)
    results = defaultdict(set)
    tested = passed = 0
    it = ((p, k) for p, k in stream if p < 1001 or g.gcd(p, screen) == 1)
    while entries := list(islice(it, 512)):
        mods = [p-1 for p, _ in entries]
        rem = remainders(all_primes, mods)
        tested += len(entries)
        for (p, k), a in zip(entries, rem, strict=True):
            u = g.gcd(p-1, a)
            if 10*u < (k-1)**2 or g.powmod(10, u, p) != 1:
                continue
            passed += 1
            for r in range(3, min(int(u), LIMIT)+1, 2):
                if u % r == 0 and r not in TESTS and factor(r) == {r: 1}:
                    if g.powmod(10, r, p) == 1:
                        results[r].add(p)
                        break
        if verbose and tested % 20480 == 0:
            print("tested", tested, "passed", passed, flush=True)
    if verbose:
        print("max width", LAST, "tested", tested, "passed", passed, "indices", len(results))
    return results


def remove_primes(n, xs):
    for x in xs:
        while n % x == 0:
            n //= x
    return n


def main():
    assert __debug__
    assert remainders(100001, [18, 91, 17, 7, 85]) == [100001 % x for x in [18, 91, 17, 7, 85]]
    assert possibilities([(g.mpz(107), 3), (g.mpz(227), 3)]) == {53: {107}, 113: {227}}
    assert remove_primes(107**3 * 227, [107, 227]) == 1
    words = candidates()
    found = possibilities(produce(words), verbose=True)
    for r, xs in sorted(found.items()):
        R = (g.mpz(10)**r-1)//9
        assert all(p > 1 and R % p == 0 for p in xs)
        assert remove_primes(R, xs) > 1, (r, xs)
    print("all indices excluded up to", LIMIT)


if __name__ == "__main__":
    main()
