"""Finite exact checks for bend.md and unitbalance.md, independent of the search for n."""
from math import comb, factorial, lcm, prod

from flint import fmpq, fmpz_mat, fmpz_poly as Poly

from common import require


X = Poly([0, 1])


def curvature(k):
    # Evaluate the three derivatives of P directly, before using the harmonic sums.
    indices = range(1, k+1)
    P = prod(X+i for i in indices)
    first = P.derivative()
    second = first.derivative()
    third = second.derivative()
    data = {}
    for i in indices:
        v = first(-i)
        A = sum(fmpq(1, a-i) for a in indices if a != i)
        B = sum(fmpq(1, (a-i)**2) for a in indices if a != i)
        data[i] = v, second(-i), third(-i), A, A*A+B
    cases = [0, 0, 0]
    for i, (a, b, c, h, D) in data.items():
        for j, (u, v, w, g, E) in data.items():
            for ratio in (fmpq(4), fmpq(1, 4)):
                p = ratio*a/u
                r = abs(p)
                y2 = (ratio*b-v*p**2)/u
                y3 = (ratio*c-w*p**3-3*v*p*y2)/u
                S = y3/p-fmpq(3, 2)*(y2/p)**2
                require(r == ratio*comb(k-1, j-1)/comb(k-1, i-1) and
                        y2 == 2*p*(h-p*g) and S == 3*(p*p*E-D),
                        k, i, j, ratio, "implicit derivatives")
                if r == 1:
                    require(S != 0, k, i, j, ratio, "straight line")
                    cases[2] += 1
                elif r > 1:
                    if S >= r*r-1:
                        cases[0] += 1
                    else:
                        require(r < 6 and 4*abs(y2) >= r-1, k, i, j, ratio, "curvature")
                        cases[1] += 1
    return cases


def val(t, p):
    require(t != 0, "valuation at zero")
    e = 0
    while t % p == 0:
        e += 1
        t //= p
    return e


def local_checks(k, depth):
    indices = range(1, k+1)
    L = lcm(*indices)
    scale = L*factorial(k)
    P = prod(X+i for i in indices)
    slope = P.derivative()
    # Reversion by coefficient comparison in the original unnormalised equation.
    inverse = []
    for i in indices:
        a = Poly([-i])
        d = (-1)**(i-1)*k*comb(k-1, i-1)
        require(L % d == 0 and slope(-i)*d == factorial(k), k, i, "root derivative")
        for j in range(1, depth+1):
            v, r = divmod((scale*X-P(a))[j], slope(-i))
            require(r == 0 and v % L == 0, k, i, j, "integral inverse")
            a += v*X**j
        require(P(a).truncate(depth+1) == scale*X, k, i, "reversion")
        inverse.append(a)

    # Include p = 2 and primes below k, where dividing by k! changes precision.
    for p in (2, 3, 5, 11, 17):
        for exponent in (1, 2):
            value = p**exponent
            for i, a in enumerate(inverse, 1):
                for multiplier in (1, 4):
                    z = multiplier*value
                    x = int(a(z))
                    d = k*comb(k-1, i-1)
                    require((P(x)-scale*z) % (scale*value**(depth+1)) == 0,
                            k, i, z, "local product")
                    require(val(x+i, p) == val(L*z*d, p), k, i, p, z, "local multiplicity")
                    require(all(t == i or val(x+t, p) <= val(L, p) for t in indices),
                            k, i, p, z, "unique index")
                    # For these finite polynomials, both z and 0 are prescribed zeros.
                    # Dividing out the zero at 0 must retain every copy of z.
                    for mu, order in ((1, 3), (2, 2), (3, 1)):
                        f = ((a-x)*(a+i)**order)**mu
                        leading = mu*order
                        require(not f.truncate(leading) and f[leading] and
                                f[leading] % z**mu == 0 and not f % (X-z)**mu,
                                k, i, p, z, mu, "leading coefficient at the grid")

    # Store a! times the binomial polynomial.
    E = [Poly([1])]
    for a in indices:
        E.append(E[-1]*(-X-a))
    bases = []
    for i in indices:
        b = sum((-1)**(a-i+1)*comb(a, i-1)*(factorial(k)//factorial(a))*E[a]
                for a in range(i-1, k))
        require((X+i)*b == (-1)**(i-1)*k*comb(k-1, i-1)*P,
                k, i, "Lagrange conversion")
        bases.append(b)
    for i in indices:
        for a in range(k+1):
            for j, coeff in enumerate(E[a](X-i).coeffs()):
                denominator = prod(lcm(*range(1, a//h+1)) for h in range(1, j+1))
                require(coeff*denominator % factorial(a) == 0, k, i, a, j, "Taylor denominator")

    def evaluate(b, u):
        f = b(u).truncate(depth+1)
        v = f//factorial(k)
        require(v*factorial(k) == f, k, "nonintegral interpolation")
        return v

    rows = [[evaluate(b, u) for b in bases] for u in inverse]
    locations = [(i, j) for i in range(k) for j in range(k)]
    panels = [[(rows[i][b]*rows[j][c](4*X)).truncate(depth+1)
               for b, c in locations] for i, j in locations]
    M = [fmpz_mat([[v[t] for v in row] for row in panels]) for t in range(depth+1)]
    require(M[0] == fmpz_mat([[int(i == j) for j in locations] for i in locations]),
            k, "constant matrix")
    N = [M[0]]
    for u in range(1, depth+1):
        N.append(-sum((N[a]*M[u-a] for a in range(1, u)), M[u]))
        require(not sum((M[a]*N[u-a] for a in range(1, u+1)), N[u]),
                k, u, "negative Laurent parts do not cancel")
        for block in (M[u], N[u]):
            require(max(sum(abs(block[r, s]) for s in range(k*k)) for r in range(k*k))
                    < (8**k * 6**k)**u, k, u, "matrix height")
    return k*k


def groups(k):
    # Negative group numbers and the wrap from residue k-1 to 0 matter here.
    L = lcm(*range(1, k+1))
    def normalizer(D):
        q, r = divmod(D, k)
        return fmpq(factorial(k)*L)**q*(factorial(k+r)//factorial(k))
    seen = set()
    for a in (0, 1, 2, 5, 10):
        for e in range(k):
            for f in range(k):
                D = e+f-a*k
                c = normalizer(D)
                b = c*(factorial(k)*L)**a/(factorial(e)*factorial(f))
                require(b.q == 1 and 1 <= b <= 16**k, k, D, "scaled leading term")
                require((D, f) not in seen and c/normalizer(D-1) < 7**k,
                        k, D, f, "group collision or size")
                seen.add((D, f))
    return len(seen)


if __name__ == "__main__":
    counts = [curvature(k) for k in range(2, 81)]
    print("derivatives", 2*sum(k*k for k in range(2, 81)),
          "Schwarz, curvature, unit slope", *map(sum, zip(*counts)), flush=True)
    print("local branches", sum(local_checks(k, 6) for k in range(2, 11)), flush=True)
    print("degree positions", sum(groups(k) for k in range(2, 41)))
