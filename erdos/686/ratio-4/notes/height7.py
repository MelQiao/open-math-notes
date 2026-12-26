"""Exact small-order checks and the rational margins in height7.md."""
from fractions import Fraction as Q
from math import lcm, prod
from flint import ctx, fmpq, fmpq_series, fmpz_mat
from grid7 import block, require


def matrix(s, roots):
    ctx.cap = s
    x = 2*fmpq_series([1, fmpq(1, 4)]).sqrt()
    target = 4*block(x)
    rows = []
    scale = 1
    for j in roots:
        deriv = prod(j-i for i in range(-3, 4) if i != j)
        v = [fmpq(j)]
        for u in range(1, s):
            v.append((target-block(fmpq_series(v)))[u]/deriv)
        y = fmpq_series(v)
        require(all((block(y)-target)[u] == 0 for u in range(s)), "branch", j, s)
        base = [y**a * (x if a%2 else 1) for a in range(7)]
        for u in range(s):
            row = [z[u-i] if i <= u else fmpq(0) for i in range(s) for z in base]
            den = lcm(*(int(c.q) for c in row))
            rows.append([(den*c).p for c in row])
            scale *= den
    return fmpz_mat(rows), scale


def minors(s, roots):
    # gcd and sum of squares test all maximal minors without listing them.
    m, scale = matrix(s, roots)
    h = m.transpose().hnf()
    common = prod(h[i, i] for i in range(m.nrows()))
    d = 2**(2*s*s//9) * 15**(s*s//2)
    require(common > 0 and (common*d)%scale == 0, "denominators", s, roots)
    gram = (m*m.transpose()).det()
    require(gram > 0, "rank")
    require(gram**7 * 4**(10*s*s) <= (scale*(5*s)**(5*s)*2**(133*s))**14 * 25**(10*s*s),
            "absolute values", s, roots)


def constants():
    u = Q(4, 25)
    require(16*(4+u)*u*u*(3+u)**2*(5+u)**2 < 22**2, "separating circles")
    require(min(abs(block(Q(j, 2))) for j in (3, 5)) > 22, "endpoints")
    require(Q(25, 4)**4500*15**3150 < 2**(407*63-1400), "log bound")
    require((Q(407, 100)+Q(5*(2*14+40), 10500))*Q(645, 1000)**2/6 < Q(285, 1000),
            "coefficient height")
    t = 2**14
    require((Q(22, 7)+Q(285, 1000))/Q(644, 1000)+Q(7, t) < Q(533, 100), "gcd")
    lower, upper = (Q(10, 7) + sign*Q(533, 100*t) for sign in (-1, 1))
    require(lower*t*t > 383391896, "denominator")
    require((4-Q(279936, 100000)*upper)*t*t > 960, "error exponent")
    require((4-2*upper)*t*t-7 > 306000000, "partial quotient")


if __name__ == "__main__":
    constants()
    for order in range(1, 11):
        for group in [(-2, 2), (-3, -1, 0, 1, 3)]:
            minors(order, group)
    print("20 jet matrices and rational margins verified")
