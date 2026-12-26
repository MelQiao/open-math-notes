"""Exact prefix bounds for EqualDigits.md. All ratios are rational."""
from fractions import Fraction
from math import isqrt, prod


def check(exponent, cap):
    bound = Fraction(1)
    ratios = []
    count = 0
    for p in range(3, 10000, 2):
        if p == 5 or any(p % i == 0 for i in range(3, isqrt(p) + 1, 2)):
            continue
        last = Fraction(p**exponent, 10**(len(str(p)) + 2))
        assert last * bound * prod(sorted(ratios)[:cap]) >= 10**8
        single = Fraction(p, 10**(len(str(p)) + 1))
        other = min(1, single * p)
        bound *= other
        ratios.append(single / other)
        count += 1
    assert bound > Fraction(1, 25000)
    assert 10000**(exponent - 1) >= 10**11 * 25000 * 100**cap
    print(exponent, cap, count, bound)


if __name__ == "__main__":
    check(46, 63)
    check(86, 142)
