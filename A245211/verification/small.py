"""Exhaust the two- and three-prime cases via divisibility and lifting."""

from functools import lru_cache
from math import gcd, isqrt, prod
from profiles import profiles


def H(x, e):
    return (((e + 1) * x - e - 2) * x ** (e + 1) + 1) // (x - 1) ** 2


def prime(x):
    return x > 1 and all(x % u for u in range(2, isqrt(x) + 1))


tiny_product = prod(x for x in range(2, 257) if prime(x))


def last(N, E, e, p):
    gap = N - (e + 1) * E
    if gap > 0:
        x = (e * E + gap - 1) // gap
        if x > p and H(x, e) * E == N * x**e:
            return x


def bases(n, e):
    yield n
    for j in range(2, e + 1):
        low, high = 1, 1 << ((n.bit_length() + j - 1) // j)
        while low + 1 < high:
            x = (low + high) // 2
            if x**j < n:
                low = x
            else:
                high = x
        if high**j == n:
            yield high


@lru_cache(maxsize=None)
def roots(p, e):
    assert p > e + 2
    return [
        x
        for x in range(2, p)
        if (((e + 1) * x - e - 2) * pow(x, e + 1, p) + 1) % p == 0
    ]


def lifted(p, e, k):
    b = e + 1
    for x in roots(p, e):
        inv = pow(b * (b + 1) * (x - 1) * pow(x, e, p), -1, p)
        m = p
        for _ in range(1, k):
            value = (b * x - b - 1) * pow(x, b, m * p) + 1
            x += (-value // m * inv % p) * m
            m *= p
        assert H(x, e) % m == 0
        yield x


def three(p, a, b, c, T):
    N = T * p**a
    A = H(p, a)
    L = A // gcd(A, T)
    assert L > 1
    if p > 256 and gcd(L, tiny_product) > 1:
        return
    k = (a + 1) // 2
    M = p**k
    for e, f in ((b, c), (c, b)):
        possible = set(bases(L, e))
        for x in lifted(p, e, k):
            y = A * pow(x, -1, M) % M
            for i in range(isqrt(a + 1) + 1):
                if A % (x + i * M) == 0:
                    possible.add(x + i * M)
                if A % (y + i * M) == 0:
                    possible.add(A // (y + i * M))
        for x in possible:
            if x > p and (y := last(N * x**e, A * H(x, e), f, p)):
                raise ArithmeticError((p, x, y, a, e, f))


def check(k):
    totals = 0
    hits = []
    for r in range(k + 1):
        for t in profiles(k, r):
            D = prod(e + 1 for e in t)
            a = t[0]
            for p in range(D * a // (a + 1) + 1, k * (D + 1) + 1):
                if prime(p):
                    totals += 1
                    if k == 2:
                        if q := last((D + 1) * p**a, H(p, a), t[1], p):
                            hits.append((p, q, *t))
                    else:
                        three(p, *t, D + 1)
    print(k, totals, hits)
    if hits != ([(3, 7, 1, 1)] if k == 2 else []):
        raise ArithmeticError(hits)


if __name__ == "__main__":
    check(2)
    check(3)
