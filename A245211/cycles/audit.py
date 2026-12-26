"""Small direct check. It does not use check.gp, rotations by long gaps,
residue transitions, or the optimized search.
"""

from itertools import combinations_with_replacement, product
from math import isqrt


def factor(n):
    out = {}
    r = 2
    while r * r <= n:
        if n % r:
            r += 1
        else:
            n //= r
            out[r] = out.get(r, 0) + 1
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def words(k):
    exps = factor(2**k + 1)
    # Place one largest factor at 0, taking advantage of cyclic symmetry.
    r = max(exps)
    exps[r] -= 1
    bags = [combinations_with_replacement(range(k), b) for b in exps.values()]
    for parts in product(*bags):
        c = [r] + [1] * (k - 1)
        for f, indices in zip(exps, parts):
            for j in indices:
                c[j] *= f
        yield c


def bases(c):
    x = 0
    for i, d in enumerate(c):
        x = x * d + 2**i
    out = []
    for d in c:
        out.append(x)
        if x % 2 != 1:
            raise AssertionError(c)
        x = (x * d - 1) // 2
    if x != out[0]:
        raise AssertionError(c)
    return out


def test(stop):
    primes = [i for i in range(2, 5001) if all(i % j for j in range(2, isqrt(i) + 1))]
    count = 0
    hits = []
    for k in [2, *range(3, stop + 1, 2)]:
        for c in words(k):
            count += 1
            v = bases(c)
            if not any(1 < p < x and x % p == 0 for x in v for p in primes):
                hits.append((k, c, v))
    print(count, hits)
    if hits != [(2, [5, 1], [3, 7])]:
        raise AssertionError("unexpected surviving word")


if __name__ == "__main__":
    test(31)
