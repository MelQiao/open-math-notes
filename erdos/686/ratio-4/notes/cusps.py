"""Check singularities and choices of exponents for the small odd lengths."""
from math import gcd, prod
from flint import fmpz, nmod_poly


def smooth(k, p):
    # F(x) = x A(x^2). R is the polynomial of squared critical values.
    h = k//2
    w = nmod_poly([0, 1], p)
    A = prod(w-j*j for j in range(1, h+1))
    D = A+2*w*A.derivative()
    P = (w*A*A) % D
    if D.degree() != h:
        raise ArithmeticError((k, p, "critical degree"))
    R, B = nmod_poly([], p), nmod_poly([1], p)
    vals = []
    for j in range(h+1):
        v = D.resultant(P-j)
        vals.append(v)
        R += B*((v-R(j))/B(j))
        B *= w-j
    if R.degree() != h or any(R(j) != v for j,v in enumerate(vals)):
        raise ArithmeticError((k, p, "interpolation"))
    return R.gcd(R(16*w)).degree() == 0


def choose(k, e):
    a = (k+1)//4
    for L in range(3, k):
        for v in range(1, (L-1)//2+1):
            m = k*v-a*L
            g = gcd(k, m)
            if k//g != e:
                continue
            t = abs(m)//g
            M = t & -t
            if t+e*(k+1)//2 < 16*M and t+e < 4*M:
                return L, v, m
    raise ArithmeticError((k, e, "no exponent"))


if __name__ == '__main__':
    p = 65537
    if not fmpz(p).is_prime():
        raise ArithmeticError("bad modulus")
    for k in range(5, 441, 2):
        if not smooth(k, p):
            raise ArithmeticError((k, p, "bad reduction"))
        print(k, *(choose(k,e) for e in range(3,k+1,2) if k%e == 0), flush=True)
