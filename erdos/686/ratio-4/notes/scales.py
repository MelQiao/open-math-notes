"""Finite checks of the lift, determinants and local losses in scales.md."""
from math import comb, factorial, gcd, lcm, prod

from flint import fmpz_mat, fmpz_mpoly_ctx, fmpz_poly

from common import require


def quartic():
    # Multiply the three square roots by 3 so that the short cubic is integral.
    x, y, z = fmpz_mpoly_ctx.get(["x", "y", "z"]).gens()
    c = 3*(x*x+y*y+z*z)
    d = [3*x, 3*y, 3*z]
    roots = [c-r*r for r in d]
    a = sum(roots[i]*roots[i-1] for i in range(3))
    b = -prod(roots)
    u = c+sum(d[i]*d[i-1] for i in range(3))
    v = prod(d[i]+d[i-1] for i in range(3))
    require(not sum(roots), "short cubic")
    require(c**3+a*c+b == prod(d)**2, "point before lifting")
    require(u**3+a*u+b == v**2, "quartic after taking a square root")
    require(3*u*u+a == 2*sum(d)*v and (3*u*u+a)**2 == 4*v*v*(c+2*u),
            "degree-four recovery of the original coordinate")
    for i in range(3):
        require((d[i]+d[i-1])*(d[i]-d[i-1]) == roots[i-1]-roots[i],
                "no new primes in the sums", i)


def determinants():
    rows = 0
    for l in range(1, 9):
        terms = [(e-j, j) for e in range(l+1) for j in range(e+1)]
        b = len(terms)
        S = sum(i+j for i, j in terms)
        require(3*(l+3)*S == 8*comb(b, 2), l, "exponent of the determinant")
        # The graph y=x^(l+1) makes each column an exact monomial of a different degree.
        exps = [i+(l+1)*j for i, j in terms]
        for r in range(1, b+1):
            w = fmpz_mat([[comb(m, j)*factorial(j) for m in exps[:r]] for j in range(r)])
            vand = prod(exps[i]-exps[j] for i in range(r) for j in range(i))
            require(vand != 0 and w.det() == vand, l, r, "prefix Wronskian at 1")
            rows += 1

        def det(dx, dy, scale):
            return fmpz_mat([[(scale*t+dx)**i*(scale*t**(l+1)+dy)**j for i, j in terms]
                             for t in range(1, b+1)]).det()
        base = det(0, 0, 1)
        require(base != 0 and det(3, -7, 2) == base*2**S, l, "translation and scaling")
    return rows


def local():
    # No product ratio is needed for (8). Use integer-valued polynomials through
    # (n,m), with repeated factors through grid positions but not through (n,m).
    X = fmpz_poly([0, 1])
    counts = [0]*7
    for k in (7, 12, 19, 25, 36, 50):
        L = lcm(*range(1, k+1))
        for t in range(5, k+1):
            mu = t % 3+1
            fact = factorial(t)
            n = L**2*17**3-1
            m = L**2*17**3*2-2
            # U=Y-X-(m-n), V=E_a(X)^r E_c(Y).
            r = 1+(t % 4)
            a = (t-mu)//(3*r)
            c = t-mu-r*a
            require(a*r+c+mu == t and fact % (factorial(a)**r*factorial(c)) == 0, t)

            def leading(i, h):
                p = prod((-X+i-j for j in range(1, h+1)), start=fmpz_poly([1]))
                s = next(j for j in range(h+1) if p[j])
                return s, int(p[s]), factorial(h)
            left = [leading(i, a) for i in range(1, k+1)]
            right = [leading(i, c) for i in range(1, k+1)]
            powers = [prod(lcm(*range(1, t//v+1)) for v in range(1, min(t, s)+1))
                      for s in range(6)]
            loss = 1
            total_order = 0
            for i, (u, b, d) in enumerate(left, 1):
                for j, (v, e, f) in enumerate(right, 1):
                    g = gcd(n+i, m+j)
                    num, den = (i-j-(m-n))**mu * b**r * e, d**r * f
                    order = r*u+v
                    total_order += order
                    require(num != 0 and num*fact % (den*g**mu) == 0, k, t, i, j, "Gauss")
                    require(num*powers[order]**2 % den == 0, k, t, i, j, "Taylor denominator")
                    # This is the excess of min(e_p, v_p(t!)) over floor(log_p k).
                    z = gcd(g, fact)
                    loss *= z//gcd(z, L)
                    counts[order] += 1
            require(total_order <= t*k and fact % loss == 0, k, t, "aggregate losses")
            counts[-1] += 1
    return counts


if __name__ == "__main__":
    quartic()
    print("quartic identities verified")
    print("prefix Wronskians", determinants())
    checks = local()
    print("Taylor orders 0 to 5", checks[:-1], "grids", checks[-1])
