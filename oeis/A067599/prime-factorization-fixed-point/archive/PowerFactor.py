"""Exact finite checks for fixed degree factors of trinomials."""
from fractions import Fraction
from math import gcd, isqrt
from Affine import primes
from ManyWords import degrees


def prime_weight(p, e):
    return Fraction(p**e, 10**(len(str(p)) + len(str(e))))


def prefixes(ps, step, last=None):
    """Use all exponents >= 3, or all even exponents with a prescribed last block."""
    weights = [min(1, prime_weight(p, step)) for p in ps]
    suffix = [Fraction(1)] * (len(ps) + 1)
    if last:
        suffix[-1] = prime_weight(last, 6)
    for i in range(len(ps)-1, -1, -1):
        suffix[i] = suffix[i+1] * weights[i]

    def visit(start, M, A, weight, exps):
        if last:
            n, a = M * last**6, int(A + str(last) + '6')
        else:
            n, a = M, int(A or '0')
        if 100*(a+1) < n < 10000*(a+1):
            yield n, a, exps
        for i in range(start, len(ps)):
            p = ps[i]
            if step == 3 and p >= 11 and weight * p**2 >= 10**6:
                break
            e = step
            while True:
                v = weight * prime_weight(p, e)
                if v * suffix[i+1] >= 10000:
                    if p < 10 and e in (8, 9):
                        e += 2 if last else 1
                        continue
                    break
                yield from visit(i+1, M*p**e, A+str(p)+str(e), v, exps+(e,))
                e += 2 if last else 1
    yield from visit(0, 1, '', Fraction(1), ())


def squares():
    ps = [p for p in primes(120) if p not in (2, 5)]
    count = 0
    for i, p in enumerate(ps):
        for M, A, _ in prefixes(ps[:i], 2, p):
            assert isqrt(A)**2 != A
            count += 1
    assert count == 1084
    print("Squares", count)


def power(n, k):
    u, v = 0, 1
    while v**k < n:
        v *= 2
    while u + 1 < v:
        t = (u + v) // 2
        if t**k >= n:
            v = t
        else:
            u = t
    return v**k == n


def periods(limit):
    for p in primes(50000):
        if pow(10, limit, p) == 1:
            yield next(j for j in range(1, limit+1) if pow(10, j, p) == 1), p


def check_degrees(M, A, D, fields, limit):
    possible = [set(range(2, (D+1)//2 + 1)) for _ in range(limit)]
    for order, p in fields:
        if M*A % p == 0:
            continue
        for r in range(order):
            rows = possible[r::order]
            if not any(rows):
                continue
            u = pow(10, r, p)
            f = [M%p] + [0]*(D-1) + [(M+100)*u%p, M*A*u%p]
            ds = degrees(f, p)
            for row in rows:
                row.intersection_update(ds)
        if not any(possible):
            return True
    return False


def higher():
    ps = [p for p in primes(2000) if p not in (2, 5)]
    fields = [(n, sorted(periods(n))) for n in (60, 1260)]
    count = checks = 0
    for M, A, exps in prefixes(ps, 3):
        count += 1
        for D in range(2, min(exps)+1):
            if gcd(*exps) % (D+1) == 0:
                assert not any(power(A*10**i, D+1) for i in range(D+1)), (M, A, exps, D)
            if D >= 3:
                checks += 1
                assert any(check_degrees(M, A, D, fs, n) for n, fs in fields), (M, A, D)
    assert (count, checks) == (5324, 5479)
    print("Higher", count, checks)


if __name__ == "__main__":
    squares()
    higher()
