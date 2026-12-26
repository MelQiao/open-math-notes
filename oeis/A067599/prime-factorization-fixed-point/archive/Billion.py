"""Certify large lower bounds for a fixed covering of either pair sequence.

Requires Python 3.11 and gmpy2. See Billion.md for the proof.
"""
from math import gcd, isqrt, prod
import sys
from time import process_time

from gmpy2 import mpz, powmod


LIMIT = 1 << 32
LARGE = 10**9
RAILS = {37: (2177, 666, 930), 74: (2391, 733, 199)}


def primes(limit):
    """Segmented sieve; 2 included, upper endpoint included."""
    small = []
    for p in range(2, isqrt(limit) + 1):
        if all(p % q for q in small if q*q <= p):
            small.append(p)
    size = 1 << 20
    for lo in range(2, limit + 1, size):
        hi = min(lo + size, limit + 1)
        ok = bytearray(b'\1') * (hi - lo)
        for p in small:
            if p*p >= hi:
                break
            first = max(p*p, ((lo + p - 1)//p)*p)
            if first < hi:
                ok[first-lo::p] = bytes(1 + (hi - 1 - first)//p)
        i = ok.find(1)
        while i >= 0:
            yield lo + i
            i = ok.find(1, i + 1)


def batches(limit):
    factors = []
    count = 0
    bits = 0
    for p in primes(limit):
        cap = 2434 // (p.bit_length()-1)
        e = cap if p < 10**7 else min(cap, 1 + (LARGE + 10**6)//(p-1))
        x = p if e == 1 else mpz(p)**e
        factors.append(x)
        bits += x.bit_length()
        count += 1
        if bits >= 1 << 20:
            yield count, p, balanced(factors)
            factors = []
            bits = 0
    if factors:
        yield count, p, balanced(factors)


def balanced(v):
    v = list(map(mpz, v))
    while len(v) > 1:
        u = [a*b for a, b in zip(v[::2], v[1::2])]
        if len(v) % 2:
            u.append(v[-1])
        v = u
    return mpz(v[0])


def verify(a, limit):
    wheel = list(primes(47))
    assert len(wheel) == 15 and wheel[-1] == 47
    assert 10**20 * prod(p-1 for p in wheel) // (LIMIT*prod(wheel)) + 2**15 == 3229489084
    start = process_time()
    b, d, h = RAILS[a]
    q, rem = divmod(a*mpz(10)**(d+1) + 1, b)
    assert not rem and q.bit_length() <= 2434
    x = powmod(10, h, q)
    bits = 0
    for j, (count, p, v) in enumerate(batches(limit)):
        x = powmod(x, v, q)
        bits += v.bit_length()
        if j % 100 == 0:
            assert gcd(q, x-1) == 1
            print('p', p, 'primes', count, 'bit sum', bits, 'CPU', round(process_time()-start, 2),
                  flush=True)
    assert gcd(q, x-1) == 1
    print('limit', limit, 'last', p, 'primes', count, 'bit sum', bits,
          'CPU', round(process_time()-start, 2), 'residue', x, flush=True)


if __name__ == '__main__':
    verify(int(sys.argv[1]), LIMIT)
