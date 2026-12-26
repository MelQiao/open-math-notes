"""Exact resultant tests for the critical-value computations in critical.md."""
from fractions import Fraction
from math import factorial, prod

from flint import fmpz, fmpz_poly

from common import require

x = fmpz_poly([0, 1])


def critical_values(k):
    f = prod(x-j for j in range(k))
    slope = f.derivative()
    values = [slope.resultant(f-j) for j in range(k)]
    row, basis, result = values, x**0, 0*x
    for j in range(k):
        coefficient, remainder = divmod(row[0], factorial(j))
        require(not remainder, k, j, "nonintegral coefficient")
        result += basis*coefficient
        basis *= x-j
        row = [b-a for a, b in zip(row, row[1:])]
    require(result.degree() == k-1 and all(result(j) == v for j, v in enumerate(values)),
            k, "resultant interpolation")
    return result


def valuation(a, p):
    require(a != 0, p, "zero in valuation")
    powers = [fmpz(p)]
    while a % powers[-1] == 0:
        powers.append(powers[-1]**2)
    v = 0
    for i in reversed(range(len(powers)-1)):
        if a % powers[i] == 0:
            a //= powers[i]
            v += 1 << i
    return v


def newton(R, p):
    # All critical values, including repetitions, from the lower convex hull.
    hull = []
    for j, coefficient in enumerate(R):
        if not coefficient:
            continue
        v = valuation(coefficient, p)
        while len(hull) >= 2:
            i, a = hull[-2]
            h, b = hull[-1]
            if (v-a)*(h-i) > (b-a)*(j-i):
                break
            hull.pop()
        hull.append((j, v))
    return {Fraction(a-b, j-i): j-i for (i, a), (j, b) in zip(hull, hull[1:])}


def check_layers(k, R, p, a):
    m, e = k//p**a, p-1
    values = newton(R, p)
    tail = {v: count for v, count in values.items() if v >= Fraction(k-m, e)}
    require(sum(tail.values()) == (m-1)*p**a, k, p, "last layer")
    if p == 2:
        require(values.get(-k) == 1, k, p, "centre")
        for s in range(a-1):
            require(values.get(k-k//2**s) == 2**(s+1), k, p, s, "binary layer")
        if m in (1, 3, 5, 7):
            require(all(v+2 not in values for v in values), k, "difference two")
        return
    for s in range(a):
        q = p**s
        Q = k//q
        h = k-2*Q
        require(values.get(Fraction(h, e)) == e*q, k, p, s, "odd layer")

        # For roots of valuation h/e measure the next term of F^e/B_s - (1+Q).
        # Other layers contribute just the smaller valuation, which is known.
        denominator = p**Q
        numerator = factorial(q)**(e*Q)
        test = denominator*x**e - numerator*(1+Q)
        residual = R.resultant(test)
        if not residual:
            # At k=p=3 the leading expression already equals the entire value.
            require(p in (3, 5), k, p, s, "missing nonzero second term")
            continue
        total = valuation(residual, p)
        baseline = e*valuation(R[k-1], p) + Q*(k-1)
        baseline += sum(min(e*v, h)*count for v, count in values.items())
        extra = total-baseline-(a-s)*e*q
        require(extra == 2*q if p >= 7 else extra > 0, k, p, s, "next term", extra)


if __name__ == "__main__":
    exceptions = {
        2: [3],
        3: [2, 5],
        4: [3, 13, 73],
        5: [2, 3, 139, 349],
        6: [5, 307, 1543, 6224447],
        7: [2, 3, 5, 2869913239],
    }
    for k in [*range(2, 33), 35, 40, 45, 49, 50, 56, 63, 64, 81, 98, 121]:
        R = critical_values(k)
        if k in exceptions:
            N = R.resultant(R(4*x))
            factors = N.factor()
            require(abs(N) == prod(p**a for p, a in factors) and
                    all(p.is_prime() for p, _ in factors), k, "factorisation")
            require(sorted(int(p) for p, _ in factors if k % p) == exceptions[k],
                    k, "exceptional primes", factors)
        for p, a in fmpz(k).factor():
            check_layers(k, R, int(p), int(a))
        print(k, "ok", flush=True)
