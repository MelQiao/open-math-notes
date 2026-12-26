"""Check the rational-root obstructions for p^u * r * q.

All tests use integers.  See Affine.md for the reduction, the two ways
of splitting p^u, and the arguments for unbounded exponents.
"""
from collections import Counter
from math import gcd, isqrt, prod


def primes(n):
    a = bytearray([1]) * (n+1)
    for d in range(2, n+1):
        if a[d]:
            yield d
            for j in range(d*d, n+1, d):
                a[j] = 0


def divisors(n):
    for d in range(1, isqrt(n)+1):
        if n % d == 0:
            yield d
            if d*d != n:
                yield n//d


def separate(n):
    """Return the part coprime to ten and v2(n)-v5(n)."""
    if n <= 0:
        raise ValueError(n)
    c = 0
    while n % 2 == 0:
        n //= 2
        c += 1
    while n % 5 == 0:
        n //= 5
        c -= 1
    return n, c


def candidate(P, H, Q, d, c, x, y, z):
    if min(x, y, z) < 1:
        return False
    if P*x != H*y+(-1)**d*Q*z:
        return False
    if gcd(x*y, z) != 1 or gcd(x, y) != 1:
        return False
    xs, i = separate(x)
    ys, j = separate(y)
    zs, k = separate(z)
    return xs*ys*zs == 1 and d*i+k == d*c+(d+1)*j


def triples(P, H, Q, d, c):
    """All survivors for fixed (P,H,Q,d,c), in an intentionally larger set."""
    E = (-1)**d * Q
    # With at most one nonunit coordinate, division determines it.
    for t in [((H+E)//P, 1, 1), (1, (P-E)//H, 1), (1, 1, (P-H)//E)]:
        if candidate(P, H, Q, d, c, *t):
            yield t
    # Two nonunit coordinates use different primes. If y > 1 its
    # exponent is at most |c|. Either z=1 or x=1.
    for p in (2, 5):
        for j in range(1, abs(c)+1):
            y = p**j
            for t in [((H*y+E)//P, y, 1), (1, y, (P-H*y)//E)]:
                if candidate(P, H, Q, d, c, *t):
                    yield t
    # The remaining possibility is x=l^i, z=m^(d*j), i-j=+/-c.
    # Compare a geometric progression on each side, stopping only
    # after strict inequality is permanent.
    for l, m, gap in [(2, 5, c), (5, 2, -c)]:
        B = m**d
        x, z = l**max(gap, 0), B**max(-gap, 0)
        while True:
            left, right = P*x, E*z
            if left == H+right:
                yield (x, 1, z)
            if E < 0 and left >= H+right:
                break
            if E > 0 and ((l > B and left >= H+right) or (l < B and left <= right)):
                break
            x *= l
            z *= B


# For positive exponents, a^(u+120)=a^u modulo each of these primes
# even if a has no inverse. Check all odd d and positive j in one period.
MOD = prod(l for l in primes(121) if 120 % (l-1) == 0)


def obstruction(M, J, K):
    lhs = {(M+100)*pow(10, j, MOD) % MOD for j in range(1, 121)}
    rhs = {(K+M*pow(M*J, d, MOD)) % MOD for d in range(1, 121, 2)}
    return lhs.isdisjoint(rhs)


def check():
    out = Counter()
    for p in primes(140000):
        if p in (2, 5):
            continue
        for u in range(2, 15):
            M = p**u
            A = p*10**len(str(u))+u
            if not 100*(A+1) < M < 10000*(A+1):
                continue
            out["prefixes"] += 1
            B, c = separate(A)
            H = M+100
            for J in divisors(B):
                K = B//J
                if c == 0:
                    out["cycles"] += 1
                    if not obstruction(M, J, K):
                        raise RuntimeError(("cycle", p, u, J, K))
                # V=1. For d >= 3 the only unresolved shape has
                # x=z=1, which requires d+1 to divide c.
                tests = {1, 2}
                if c:
                    tests.update(t-1 for t in divisors(abs(c)) if t >= 4)
                for d in sorted(tests):
                    out["V=1"] += 1
                    for t in triples(K, H, M*(M*J)**d, d, c):
                        raise RuntimeError(("V=1", p, u, J, K, d, t))
                # V>1. Then V^d=M, hence d divides u.
                for d in divisors(u):
                    V = p**(u//d)
                    out["V>1"] += 1
                    for t in triples(M*V*K, H, J**d, d, c):
                        raise RuntimeError(("V>1", p, u, J, K, d, t))
    print("No surviving parameters.", dict(out), "modulus", MOD)


if __name__ == "__main__":
    check()
