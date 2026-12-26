"""Squares with a bounded coefficient and an arbitrary power of ten.
See SingleRoot.md for the analytic bound and the role of the congruences.
All tests below use only integer arithmetic.
"""
from math import gcd, isqrt


def is_square(n):
    return n >= 0 and isqrt(n)**2 == n


def pell_unit(d):
    # The continued fraction is only a way to find the witnesses checked below.
    a = a0 = isqrt(d)
    m, h = 0, 1
    u, v, x, y = 1, 0, a, 1
    while x*x - d*y*y != 1:
        m = h*a - m
        h = (d-m*m)//h
        a = (a0+m)//h
        u, x = x, a*x + u
        v, y = y, a*y + v
        if x >= 10**100:
            raise ArithmeticError(d)
    return x, y


def witnesses():
    largest = 0
    for d in range(1, 1001):
        if is_square(d):
            continue
        x, y = pell_unit(d)
        assert x > 1 and y > 0 and x*x-d*y*y == 1
        assert 2*x < 10**100
        largest = max(largest, 2*x)
    print("largest unit upper bound", largest)


def allowed(b, c):
    return gcd(b, 100) == gcd(c, 100)


def prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p)+1))


def sieve():
    primes = [p for p in range(3, 40000, 2) if p != 5 and prime(p)]
    H = 1
    cases = [(b, c, 0) for b in range(1, 101)
             for c in range(1, 100//b+1) if allowed(b, c)]
    print("initial pairs", len(cases))
    for multiplier in (2, 3, 2, 5, 2, 3, 7, 2, 11, 13, 17, 19,
                       23, 29, 31, 37, 41, 43, 47, 53, 59):
        step, H = H, H*multiplier
        tests = [p for p in primes if pow(10, H, p) == 1 and pow(10, step, p) != 1]
        out = []
        for b, c, old in cases:
            for j in range(old, H, step):
                for p in tests:
                    disc = 4*c*pow(10, j+4, p) + b*(b-400*c)
                    if pow(disc, (p-1)//2, p) == p-1:
                        break
                else:
                    out.append((b, c, j))
        cases = out
        print(H, len(tests), len(cases))
    assert H > 2*10**20 + 10
    print("centered exponents", sorted({(j+H//2) % H-H//2 for _, _, j in cases}))
    assert all((j+2) % H <= 4 for b, c, j in cases)
    print("every (j+2) mod H is at most four")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O")
    witnesses()
    sieve()
