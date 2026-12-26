"""Check exact gcd identities on integral points of the ratio-four septic."""
from math import gcd
from flint import fmpz_mpoly_ctx
from grid7 import block, expansion, extra, grid, orders, require
from septic import first, points, second, table


def val(n, p):
    require(n != 0, "valuation at zero")
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def rational_val(v, p):
    return val(int(v.p), p)-val(int(v.q), p)


def factor_check(E, polynomial, target):
    x, y = fmpz_mpoly_ctx.get(['x','y']).gens()
    for i in range(-3,4):
        target *= (x-i)**sum(E[i,j] for j in range(-3,4))
    require(polynomial(x,y).resultant(block(y)-4*block(x), 'y') == target, "resultant")


def near(p, h, E, data):
    out = set()
    for i,j in data:
        W, gamma = data[i,j]
        e = E[i,j]
        shift = max(0, -rational_val(gamma,p))
        a = h+shift
        u = rational_val(W[e],p)
        c = u+a*e
        require(0 <= c and e+c <= 24, "depth", p, i, j)
        for r in range(1,c+1):
            if W[e+r]:
                require(rational_val(W[e+r],p)+a*(e+r)+r > c, "tail", p, i, j, r)
        other = sum(w*val(gcd(i-k,j-l),p)
                    for (k,l),w in E.items() if (k,l) != (i,j))
        out.add(u+e*shift-other)
    return out


def far(p, h, E, polynomial):
    m = p**(h+1)
    close = {i%m for i in range(-3,4)}
    out = set()

    def test(x, y, mod, cost):
        if (block(y)-4*block(x)) % mod:
            return
        w = polynomial(x,y)
        if w % mod:
            out.add(val(w,p)-cost)
            return
        require(mod < p**10, "unresolved cylinder", x, y, p, mod)
        for u in range(x, x+p*mod, mod):
            for v in range(y, y+p*mod, mod):
                test(u, v, p*mod, cost)

    for x in range(m):
        for y in range(m):
            if x not in close or y not in close:
                cost = sum(e * val(gcd(x-i,y-j),p) for (i,j),e in E.items())
                test(x, y, m, cost)
    return out


def verify(polynomial, E, target, representatives, allowed):
    print(polynomial.__name__)
    factor_check(E,polynomial,target)
    data = {q: expansion(*q,24,polynomial) for q in representatives}
    for i,j in data:
        v = data[i,j][0][E[i,j]]
        n = abs(int(v.p)*int(v.q))
        for p in (2,3,5,7):
            n //= p**val(n,p)
        require(n == 1, "large prime in leading coefficient", i, j)
    for p, values in allowed.items():
        h = next(i for i in range(3) if p**(i+1) > 6)
        a = near(p,h,E,data)
        b = far(p,h,E,polynomial)
        require(sorted(a | b) == values, "valuation set", p, a, b)
        print(p, sorted(a), sorted(b))


def main():
    verify(extra, orders(), 3**3 * 5**6 * 7**6, grid, {
        2: [-22,-20,-14,-12,-9,-8,-7,-6,-5],
        3: [-6,-4,-3,-2,-1,0], 5: [-1,0,1], 7: [0,1,2]})
    odd_primes = {3: [-4,-3,-2,-1,0], 5: [-2,-1,0], 7: [0,1]}
    verify(first, table(first), -526848, points, {
        2: [-14,-13,-12,-11,-9,-8,-7,-6,-5,-4,-3,-2], **odd_primes})
    verify(second, table(second), -65856, points, {
        2: [-13,-10,-9,-8,-7,-6,-5,-4,-3,-2], **odd_primes})


if __name__ == "__main__":
    main()
