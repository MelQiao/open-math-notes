"""Finite checks for Slopes.md. Run with Python 3.11 and python-flint.

gmpy2 is optional and speeds up the large integer powers.  The tests
verify all factorization and congruence witnesses by exact arithmetic.
"""
from fractions import Fraction
from math import gcd

from flint import nmod_poly
from Affine import divisors, primes, separate
from ManyWords import exponent_gcd

try:
    from gmpy2 import powmod
except ImportError:
    powmod = pow


def prefixes():
    for p in primes(140000):
        if p in (2, 5):
            continue
        for u in range(2, 15):
            M = p**u
            A = int(str(p) + str(u))
            if 100*(A+1) < M < 10000*(A+1):
                assert 6561 <= M < 10**10 and A < 10**8 and p < 100000
                assert gcd(exponent_gcd(A), u) == 1
                yield p, u, M, A


def mixed_cases():
    for p, u, M, A in prefixes():
        delta, x = 0, A
        while x % p == 0:
            x //= p
            delta += 1
        stop = u*(u+delta) if delta else u
        for b in range(3, stop+1):
            for a in range(2, b):
                if gcd(a, b) == 1 and any(
                    b*t*(u+delta) % (a*u) == 0 for t in range(1, 1+a*u//b)
                ):
                    yield p, u, M, A, delta, a, b


def periods(L):
    result = []
    for f in primes(200000):
        if pow(10, L, f) == 1:
            t = next(k for k in range(1, L+1) if pow(10, k, f) == 1)
            assert L % t == 0
            result.append((t, f))
    return sorted(result)


def check_irreducible(g, f):
    """Rabin's test over F_f, independent of how the factor was found."""
    n = g.degree()
    assert n > 0
    if n == 1:
        return
    z = nmod_poly([0, 1], f)
    assert z.pow_mod(f**n, g) == z
    for l in primes(n):
        if n % l == 0:
            assert g.gcd(z.pow_mod(f**(n//l), g) - z).degree() == 0


def degree_mask(F, f):
    """Bit i is set when a factor of degree i is possible."""
    part = 1
    unit, factors = F.factor()
    product = nmod_poly([unit], f)
    for g, e in factors:
        assert e > 0
        check_irreducible(g, f)
        product *= g**e
        for _ in range(e):
            part |= part << g.degree()
    assert product == F
    return part


def mixed(row, L, fields):
    p, u, M, A, delta, a, b = row
    # At p, the counts of the two kinds of roots must be multiples of v,w.
    v = a // gcd(a, u+delta)
    w = b // gcd(b, u)
    initial = 0
    for i in range(0, a+1, v):
        for j in range(0, b+1, w):
            if 1 <= i+j <= (a+b)//2:
                initial |= 1 << (i+j)
    possible = [initial]*L
    tests = 0
    x = pow(b, -1, a)
    y = (b*x-1)//a
    assert b*x-a*y == 1
    for t, f in fields:
        if (10*M*A) % f == 0:
            continue
        for h in range(t):
            if not any(possible[h::t]):
                continue
            c = pow(10, h*y, f)
            d = pow(10, h*(x+y), f)
            coeffs = [M % f] + [0]*(b-1) + [c*(M+100) % f] + [0]*(a-1) + [d*M*A % f]
            mask = degree_mask(nmod_poly(coeffs, f), f)
            tests += 1
            for i in range(h, L, t):
                possible[i] &= mask
        if not any(possible):
            return tests
    raise ValueError((p, u, a, b, [i for i, k in enumerate(possible) if k]))


def log_bounds(t):
    """Bounds on log((t+1)/(t-1)) from the first 16 terms of 2 atanh(1/t)."""
    s = sum(Fraction(2, i*t**i) for i in range(1, 33, 2))
    return s, s + Fraction(2, 33*t**33)*Fraction(t*t, t*t-1)


def close_slopes():
    low, high = log_bounds(3)          # log 2
    lo, hi = log_bounds(9)             # log(5/4)
    assert 30102999566*(3*high+hi) < 10**11*low
    assert 30102999567*(3*low+lo) > 10**11*high
    for N in range(5, 60):
        for a in range(2, (N+1)//2):
            if gcd(a, N) > 1:
                continue
            b = N-a
            for i in range(a+1):
                for j in range(a+1):
                    x = (i-j)*N
                    y = j*N-a*b
                    num = abs(x*30102999566 + y*10**11) - abs(x)
                    assert num*(10**6 if N >= 10 else 200) > a*b*10**11


def short_vectors(p, q):
    # Generate two short relations. Each witness will also be verified
    # directly modulo p*q, without using the logarithm approximation.
    def log(x):
        v = int(powmod(x, (p-1)*(q//p), q*q))-1
        assert v % q == 0
        return v//q
    A, B = 2, 5
    if pow(A, p-1, p*p) == 1:
        A, B = B, A
    assert pow(A, p-1, p*p) != 1
    inv = pow(log(A), -1, q)
    v, w = (0, q), (1, log(B)*inv % q)
    while w[1] and w[1] > abs(w[0]):
        d = v[1]//w[1]
        v, w = w, (v[0]-d*w[0], v[1]-d*w[1])
    for e, f in (v, w):
        assert pow(B, e*(p-1), p*q) == pow(A, f*(p-1), p*q)
    return A, (w, v), lambda z: log(z)*inv % q


def negative(row, n, bound, digits):
    p, u, M, A = row
    H = M+100
    # q = p^s with s <= un-1.
    q = p**(u*n-1)
    lim = 10**digits
    while q >= lim*p:
        q //= p
    assert q >= lim
    base, pairs, index = short_vectors(p, q)
    target = index(H)
    a = separate(A)[0]
    while a % p == 0:
        a //= p
    count = 0
    for J in divisors(a):
        count += 1
        z = (target-index(J)) % q
        for e, f in pairs:
            r = e*z % q
            if min(r, q-r) > bound*(abs(e)+abs(f)):
                # Validate the second relation by ordinary modular powers.
                ratio = H*pow(J, -1, p*q) % (p*q)
                assert pow(ratio, e*(p-1), p*q) == pow(base, r*(p-1), p*q)
                break
        else:
            raise ValueError((p, u, n, bound, J))
    return count


def main():
    close_slopes()
    fields = periods(2520)
    cases = list(mixed_cases())
    tests = sum(mixed(row, 2520, fields) for row in cases)
    print("Mixed:", len(cases), "cases,", tests, "field checks", flush=True)
    assert len(cases) == 291 and tests == 8841
    rows = list(prefixes())
    for n, B, digits in [(5, 10**5, 17), (10, 10**9, 30), (60, 10**90, 200)]:
        count = sum(negative(row, n, B, digits) for row in rows)
        print("Negative: N >=", n, "prefixes", len(rows), "choices of J", count, flush=True)
        assert len(rows) == 9499 and count == 62622


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python with assertions enabled.")
    main()
