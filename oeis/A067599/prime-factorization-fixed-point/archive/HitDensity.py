"""Exact checks of the rational factors in HitDensity.md."""
from fractions import Fraction as F
from math import gcd, prod


def primes(bound):
    return [p for p in range(2, bound + 1) if all(p % a for a in range(2, p))]


def factor(n):
    out = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            out[p] = out.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        out[n] = 1
    return out


def disc(n):
    s = (-1 if n < 0 else 1) * prod(p for p, e in factor(abs(n)).items() if e % 2)
    return abs(s if s % 4 == 1 else 4*s)


def discriminants(a, d):
    b = -a * 10**(d % 2)
    return [disc(10), disc(b), disc(10*b)]


def correction(h, ds):
    def quotient(p, s):
        y = p**(1 + (h % p == 0))
        return -F(y, p**(3*(s-1)) * (p**3-1-y))

    assert all(e == 1 for e in factor(h).values())
    assert all(D % 4 == 0 for D in ds)
    base = prod(F(p**3-1-p*p, p**3-1-p) for p in factor(h))
    return base * (1 + sum(prod(quotient(p, s) for p, s in factor(D).items())
                           for D in ds))


def divisors(exponents):
    nums = [1]
    for p, e in exponents.items():
        nums = [x * p**r for x in nums for r in range(e+1)]
    return nums


def direct(h, ds, cap):
    # Finite Mobius sum, adjoining the two radicals successively.
    total = F()
    for n in divisors(cap):
        ps = factor(n)
        k = n // gcd(n, h)
        phi = n * prod(F(p-1, p) for p in ps)
        a = k // (1 + (k % 2 == 0 and n % ds[0] == 0))
        for j in divisors(dict.fromkeys(ps, 1)):
            i = n // j
            root = n % ds[1] == 0 or (k % 2 == 0 and n % ds[2] == 0)
            b = i // (1 + (i % 2 == 0 and root))
            total += F((-1)**len(factor(j)), phi*a*b)
    return total


def separated(h, ds, cap):
    # Same capped sum with independent local sums.
    total = F()
    for D in [1, *ds]:
        term = F(1)
        req = factor(D)
        for p, e in cap.items():
            s = req.get(p, 0)
            y = p**(1 + (h % p == 0))
            term *= int(s == 0) - sum(F(y, p**(3*r)) for r in range(max(1, s), e+1))
        total += term
    return total


def check():
    # Remove zeta(2) before bounding the product tail by 1/N^4.
    N = 300
    rem = prod(1 - F(1, (p*p-1)*(p**3-1)) for p in primes(N))
    pi0 = F(3141592653589793, 10**15)
    lo = 6*rem*(1-F(1, N**4))/(pi0+F(1, 10**15))**2
    hi = 6*rem/pi0**2
    assert F(57595996, 10**8) < lo < hi < F(57595997, 10**8)
    for A, D, h, want, digits, size in [
            (37, 667, 930, F(3485660104993, 9700261495400), 20696356, 517338),
            (74, 137, 199, F(3779225681010603, 3797208084065200), 57323240, 39967)]:
        ds = discriminants(A, D)
        for depth in (1, 2, 3, 6):
            cap = {2: depth, 3: 2, 5: 1, 31: 1, 37: 1, 199: 1}
            assert direct(h, ds, cap) == separated(h, ds, cap)
        c = correction(h, ds)
        assert c == want
        assert F(digits, 10**8) < c*lo < c*hi < F(digits+1, 10**8)
        assert h*F(2302585092994, 10**12)/(2*c*hi) > F(size, 100)
        print(A, ds, c, float(c*lo), float(c*hi))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions are required")
    check()
