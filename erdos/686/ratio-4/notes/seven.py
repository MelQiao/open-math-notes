"""Finite interpolation checks in the proof of at most one solution at length 7."""
from fractions import Fraction
from math import gcd
from flint import fmpz_mat, fmpz_poly as Poly, nmod_mat

alpha = Poly([0, 1])
modulus = alpha**7 - 4
scale = 28**2


def verify(ok):
    if not ok:
        raise ArithmeticError("length-seven certificate failed")


def series(order):
    """powers[j][i] is the coefficient of t^i in rho(scale*t)^j."""
    powers = [[Poly()]*(order+1) for _ in range(8)]
    for j in range(8):
        powers[j][0] = alpha**j % modulus

    def fill(i):
        for j in range(2, 8):
            powers[j][i] = sum(powers[j-1][k]*powers[1][i-k]
                               for k in range(i+1)) % modulus

    def residual(i):
        value = powers[7][i]
        for d, c in [(1, -14), (2, 49), (3, -36)]:
            if i >= d:
                value = value + c*scale**d*(powers[7-2*d][i-d] - (4 if i == d else 0))
        return value

    for i in range(1, order+1):
        fill(i)
        powers[1][i] = ((-alpha*residual(i)) % modulus)//28
        fill(i)
        verify(not residual(i))
    return powers


def basis(a):
    return [(i, j) for i in range(a+1) for j in range(min(6, 2*(a-i))+1)]


def components(value):
    return [int(value[i]) for i in range(7)]


def near(powers, a, b, lower, order):
    """Kill all terms of weight <= order except the prescribed leading term."""
    pairs = [(i, j, l, k) for i, j in basis(a) for l, k in basis(b)]

    def coefficient(x, y):
        columns = []
        for i, j, l, k in pairs:
            if i <= x and l <= y:
                value = powers[j][x-i]*powers[k][y-l] % modulus
                columns.append(components(value))
            else:
                columns.append([0]*7)
        return list(zip(*columns))

    rows = []
    for y in range(int(order/lower)+1):
        for x in range(order+1):
            if x + lower*y <= order and (x, y) != (order, 0):
                rows.extend(coefficient(x, y))
    matrix = fmpz_mat(rows)
    leading = fmpz_mat(coefficient(order, 0))
    ker, dim = matrix.nullspace()
    for col in range(dim):
        v = [int(ker[i, col]) for i in range(len(pairs))]
        common = gcd(*v)
        v = [n//common for n in v]
        V = fmpz_mat([[n] for n in v])
        if (leading*V).is_zero():
            continue
        verify((matrix*V).is_zero())
        height = max(abs(n).bit_length() for n in v)
        verify(height <= 4096)
        print("near", lower, a, b, order, height, flush=True)
        return
    raise ArithmeticError("no usable leading term")


def middle(powers, a):
    """Full row rank modulo a prime implies full row rank over the rationals."""
    rows = []
    for n in range(2*a-2):
        columns = []
        for multiplier in (1, alpha**2):
            for i, j in basis(a):
                if i <= n:
                    value = multiplier*scale**i*powers[j][n-i] % modulus
                    columns.append(components(value))
                else:
                    columns.append([0]*7)
        rows.extend(zip(*columns))
    values = [3**(2*(a-i)) for i, j in basis(a)]
    rows.extend([values+[0]*len(values), [0]*len(values)+values])
    matrix = nmod_mat(rows, 1000003)
    verify(matrix.rank() == 14*a-12 == matrix.nrows())
    print("middle", a, matrix.nrows(), flush=True)


if __name__ == "__main__":
    p = series(47)
    for a, b, start, m in [(4, 2, 177, 9), (4, 2, 240, 10), (4, 2, 290, 11),
                           (6, 1, 340, 10), (6, 2, 390, 16), (6, 2, 490, 18),
                           (6, 2, 590, 20)]:
        near(p, a, b, Fraction(start, 100), m)
    verify(all(1000003 % i for i in range(2, 1001)))
    for a in range(7, 26):
        middle(p, a)
