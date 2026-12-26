"""Check every remaining width after the upper bound in Spacing.cpp."""
import math
import sys
from collections import Counter
from functools import lru_cache

import gmpy2 as g


@lru_cache(maxsize=8192)
def prefixes(word):
    """Sorted possible prime values, allowing some composite numbers too."""
    out = []
    p = g.mpz(0)
    for i, c in enumerate(word, 1):
        p = p * 10 + int(c)
        if c not in '1379' or p == 1:
            continue
        if p > 97 and g.gcd(p, SMALL) != 1:
            continue
        out.append((i, p))
    return out


SMALL = g.primorial(97)


def check(m, word, cap):
    """A solution must pass this test. No primality is assumed here."""
    assert m >= 2
    pos = 0
    last = 1
    while m > 1:
        if pos >= len(word) or word[pos] == '0':
            return 'missing prime'
        # A prime factor must be followed by at least one exponent digit.
        lead = word[pos:min(pos + cap, len(word) - 1)]
        for width, p in prefixes(lead):
            if p > last and m % p == 0:
                break
        else:
            return 'no divisor'
        m, e = g.remove(m, p)
        assert e > 0
        pos += width
        if not word.startswith(str(e), pos):
            return 'wrong exponent'
        pos += len(str(e))
        last = p
    return 'survivor' if pos == len(word) else 'extra digits'


def cases(H):
    lo, hi = 10**(H-1), 10**H
    for V in range(lo, hi):
        if math.gcd(V, 10) > 1:
            continue
        for j in range(1, H + 1):
            w = -V % 10**j
            k = (V+w) // 10**j
            if 0 < w <= 10**(j-1) and 0 < k < V:
                yield V, j, k, w


def exponent(V):
    v, i = 10 % V, 1
    while v != 1:
        v = v * 10 % V
        i += 1
    return i


def run(H):
    unseen = set(cases(H))
    count, digits = len(unseen), 0
    tested = Counter()
    max_width, max_h = 0, 0
    for row in sys.stdin:
        z, V, j, k, w, F, f, B, C, J, E, cap, top = map(int, row.split())
        assert z == H and F == exponent(V) and f == exponent(V // math.gcd(V, w))
        unseen.remove((V, j, k, w))
        T = 2*C + 2
        a = 2*T + 1
        assert B > H and J == (C*a + 3*T + 1) // (T-1-C)
        def bound(i):
            return (i*(i-1+2*a)+2*B*(C*(i+a)+E+T*H+2*H)) // (2*B)
        def possible(i):
            return i*(i-4-3*H) <= 2*H*bound(i)
        assert not possible(cap+1) and bound(cap) == top
        max_width = max(max_width, cap)
        max_h = max(max_h, top)
        ten = g.mpz(10)**F
        power = g.mpz(1)
        for h in range(F, top+1, F):
            digits += h
            power *= ten
            den, r = divmod(power-1, V)
            assert not r
            A, r = divmod(den*w-1, 10**j)
            if r or A < 21 or 10*A >= den:
                tested['invalid block'] += 1
                continue
            result = check(den+10, A.digits(), cap)
            if result == 'survivor':
                raise ValueError('inspect quotient', V, j, h)
            tested[result] += 1
    assert not unseen
    print(H, 'patterns', count, 'width cap', max_width, 'h cap', max_h,
          'cases', sum(tested.values()), 'total digits', digits, dict(tested))


def controls():
    count = 0
    for m in range(3, 20000, 2):
        if m % 5 == 0:
            continue
        factors = []
        y = m
        for p in range(3, math.isqrt(y) + 1, 2):
            if y % p == 0:
                e = 0
                while y % p == 0:
                    y //= p
                    e += 1
                factors.append((p, e))
        if y > 1:
            factors.append((y, 1))
        word = ''.join(str(p) + str(e) for p, e in factors)
        assert check(g.mpz(m), word, len(str(factors[-1][0]))) == 'survivor'
        assert check(g.mpz(m), word+'0', len(str(factors[-1][0]))) != 'survivor'
        count += 1
    print('Positive and trailing-zero controls', count)


if __name__ == '__main__':
    if not __debug__:
        raise ValueError('assertions required')
    controls()
    run(int(sys.argv[1]))
