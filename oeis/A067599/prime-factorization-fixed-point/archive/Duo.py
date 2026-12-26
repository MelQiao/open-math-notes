"""Test p^u*r*q, p < r < q primes, beyond the cofactor limit in Prefixes.cpp."""
import sys
import time
from math import prod

from flint import fmpz

CAP = 10**14


def powers():
    limit = 100000
    sieve = bytearray(b'\1') * limit
    for p in range(2, limit):
        if not sieve[p]:
            continue
        sieve[p*p::p] = bytearray(len(range(p*p, limit, p)))
        if p in (2, 5):
            continue
        m = p
        for u in range(2, 100):
            m *= p
            if m >= 10**10:
                break
            c = int(str(p) + str(u))
            if 100*c + 100 < m <= 10000*c + 1110:
                yield p, u, m, c


def targets(width, prefixes):
    for p, u, m, c in prefixes:
        room = width - len(str(c)) - 2
        for k in range(len(str(p)), room // 2 + 1):
            d = room - k
            R = 10**k
            lo = max(p+1, R//10, CAP//m + 1, (100*c*R + 20)//(m-100) + 1)
            hi = min(R-1, (1000*c*R + 110)//(m-1000))
            if lo > hi:
                continue
            Q = 10**d
            if (m*lo - 10)*lo >= ((c*R + lo)*10 + 1)*10*Q:
                continue
            value = m*(100*c*R*Q + 10*Q + 1) + 1000*Q
            yield p, u, m, c, k, d, value, lo, hi


def divisors(value, lo, hi):
    """Produce every divisor in a closed interval. Verify the complete factorization."""
    factors = sorted(((int(p), e) for p, e in fmpz(value).factor()), reverse=True)
    assert prod(p**e for p, e in factors) == value
    assert all(e >= 1 and fmpz(p).is_prime() for p, e in factors)
    stack = [(1, value, 0)]
    while stack:
        x, left, i = stack.pop()
        if x > hi or x * left < lo:
            continue
        if i == len(factors):
            yield x
            continue
        p, e = factors[i]
        left //= p**e
        for _ in range(e+1):
            if x > hi:
                break
            stack.append((x, left, i+1))
            x *= p


def search(width, prefixes):
    count = tested = hits = 0
    for p, u, m, c, k, d, value, lo, hi in targets(width, prefixes):
        count += 1
        for x in divisors(value, m*lo - 10, m*hi - 10):
            tested += 1
            r, rem = divmod(x+10, m)
            if rem:
                continue
            q, rem = divmod(value//x + 100*10**d, m)
            if rem or q <= r or not 10**(d-1) <= q < 10**d:
                continue
            n = int(f'{p}{u}{r}1{q}1')
            assert n == m*r*q and m*r > CAP and len(str(n)) == width
            print('Integer match', n, p, u, r, q, flush=True)
            hits += 1
    return count, tested, hits


def main():
    if not __debug__:
        raise SystemExit('Enable Python assertions.')
    maximum = int(sys.argv[1]) if len(sys.argv) > 1 else 36
    first = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    prefixes = list(powers())
    print('prefixes', len(prefixes), flush=True)
    assert list(sorted(divisors(2**2 * 3 * 7, 4, 15))) == [4, 6, 7, 12, 14]
    for width in range(first, maximum + 1):
        start = time.process_time()
        count, tested, hits = search(width, prefixes)
        print('width', width, 'targets', count, 'divisors', tested, 'hits', hits,
              'CPU', round(time.process_time() - start, 3), flush=True)
        if hits:
            raise SystemExit('Check primality of integer matches.')


if __name__ == '__main__':
    main()
