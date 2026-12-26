"""Check cubic characters of the 25 grid points on the length-seven quotient."""
from math import comb
from flint import fmpq_poly, fmpz, fmpz_mat, nmod_mat, nmod_poly
from common import grid, require
from cusps import smooth

# Each entry gives p, R without its leading 1, and V modulo R, low powers first.
certificates = [
    (31, [26, 3, 7, 24, 14, 10, 24, 22, 3, 16, 1, 10, 26, 5],
     [12, 9, 16, 15, 16, 30, 10, 0, 27, 21, 25, 25, 19, 25]),
    (61, [17, 13, 7, 56, 20, 5, 7, 0, 38, 24, 17, 13, 27, 56],
     [23, 46, 60, 0, 2, 23, 35, 31, 44, 27, 26, 45, 48, 2]),
    (73, [68, 17, 47, 31, 12, 28, 3, 40, 10, 55, 42, 40, 43, 31],
     [30, 52, 66, 52, 25, 36, 58, 39, 60, 43, 56, 32, 26, 64]),
    (79, [39, 60, 8, 69, 12, 21, 1, 71, 45, 22, 7, 1, 55, 36],
     [65, 49, 20, 69, 45, 36, 76, 16, 76, 21, 28, 46, 60, 33]),
    (79, [51, 39, 21, 20, 43, 5, 55, 55, 73, 36, 75, 19, 65, 15],
     [49, 7, 19, 29, 32, 8, 54, 71, 53, 65, 43, 26, 16, 69]),
    (97, [42, 34, 85, 11, 20, 67, 35, 49, 4, 46, 65, 14, 52, 4],
     [19, 0, 31, 8, 48, 59, 89, 87, 83, 48, 8, 86, 28, 1]),
    (103, [54, 26, 5, 34, 94, 68, 54, 25, 18, 101, 51, 101, 6, 67],
     [58, 37, 51, 28, 26, 90, 72, 91, 77, 11, 18, 53, 17, 56]),
    (157, [8, 128, 56, 12, 139, 104, 71, 57, 48, 115, 123, 155, 81, 145],
     [8, 13, 15, 47, 88, 5, 28, 83, 35, 152, 122, 36, 15, 73]),
    (229, [180, 147, 80, 74, 92, 50, 106, 148, 157, 111, 222, 22, 148, 38],
     [4, 183, 210, 190, 123, 221, 65, 213, 111, 62, 166, 43, 20, 170]),
    (313, [282, 271, 25, 301, 159, 121, 1, 78, 312, 100, 148, 228, 236, 233],
     [170, 45, 141, 216, 84, 158, 80, 78, 279, 258, 226, 135, 50, 276]),
    (313, [113, 43, 310, 64, 96, 293, 46, 64, 90, 114, 81, 72, 260, 108],
     [234, 176, 204, 254, 106, 150, 36, 90, 162, 226, 171, 169, 89, 90]),
    (337, [250, 77, 233, 173, 259, 27, 286, 291, 171, 155, 117, 293, 8, 309],
     [140, 282, 203, 154, 321, 120, 267, 286, 19, 194, 23, 219, 299, 322]),
    (373, [73, 317, 50, 28, 273, 267, 356, 119, 331, 61, 264, 286, 187, 349],
     [301, 368, 93, 2, 36, 294, 128, 228, 11, 221, 48, 360, 224, 273]),
    (379, [232, 57, 44, 47, 364, 298, 17, 183, 163, 235, 118, 180, 45, 5],
     [15, 202, 297, 2, 222, 2, 11, 99, 115, 243, 358, 152, 123, 257]),
    (397, [59, 159, 119, 309, 75, 95, 248, 123, 79, 291, 331, 345, 225, 107],
     [345, 359, 126, 173, 203, 86, 46, 291, 107, 4, 208, 72, 2, 385]),
]


def weil(p, prym=False):
    # Reduced traces for D (even) or for the complementary part of C.
    require(smooth(7,p), "bad reduction", p)
    g, e = (9,6) if prym else (6,5 if p == 11 else 4)
    m = p**e
    counts = [int(not prym)]*g
    x = nmod_poly([0,1], m)
    for d in range(1,e+1):
        width = 7*(p-1)*d+1
        P = (block(x**width)-4*block(x))**((p-1)*d)
        indices = [(i,s-i) for s in range(d+int(prym),7*d+1,2) for i in range(s+1)]

        def entry(i, j):
            return int(P[i+width*j]) if min(i,j) >= 0 and i+j < width else 0

        A = nmod_mat([[entry(p*i-a, p*j-b) for a,b in indices] for i,j in indices], m)
        B = A
        for r in range(g):
            counts[r] += (-1)**d*comb(e,d)*sum(int(B[i,i]) for i in range(len(indices)))
            if r+1 < g:
                B = A*B
    L, S = [1], []
    roots = nmod_poly([-4,0,0,0,0,0,0,1], p).factor()[1]
    for r, value in enumerate(counts, 1):
        q = p**r
        cusps = sum(a.degree() for a,b in roots if r % a.degree() == 0)
        residue = -(q-1)**2*value + (-6 if prym else q+1-7-cusps)
        s = (residue+m//2)%m-m//2
        require(s*s <= 4*g*g*q and 16*g*g*q < m*m, "Weil bound", p, r, s)
        S.append(s)
        u = -sum(L[r-1-j]*a for j,a in enumerate(S))
        require(u % r == 0, "Newton", p, r)
        L.append(u//r)
    L += [p**i*L[g-i] for i in range(1,g+1)]
    print("At", p, "genus/dimension", g, S, sum(L))
    return L


def equation(t, v):
    return (v**7-4)*t**3-14*(v**5-4)*t**2+49*(v**3-4)*t-36*(v-4)


def character(p, r, w, ell=3):
    require(ell in (2,3) and fmpz(p).is_prime() and p % ell == 1 and smooth(7,p), "bad prime", p)
    t = nmod_poly([0, 1], p)
    R = nmod_poly(r+[1], p)
    v = nmod_poly(w, p)
    require(R.degree() == 14 and R.gcd(R.derivative()).degree() == 0 and R[0], "support", p)
    require(equation(t,v) % R == 0, "not on curve", p)
    modulus = R**ell
    for _ in range(2):
        dv = 7*v**6*t**3-70*v**4*t**2+147*v**2*t-36
        g, inverse, _ = dv.xgcd(modulus)
        require(g == 1, "ramification", p)
        v = (v-equation(t,v)*inverse) % modulus
    require(equation(t,v) % modulus == 0, "lift", p)
    terms = [(d-j,j) for d in range(0,4*ell+1,2) for j in range(min(d,6)+1)]
    columns = [t**((i+j)//2)*v**j % modulus for i,j in terms]
    matrix = nmod_mat([[int(h[i]) for h in columns] for i in range(14*ell)], p)
    K, dim = matrix.nullspace()
    require(dim == 1, "space of sections", p, dim)
    f = [int(K[i,0]) for i in range(len(terms))]
    require(any(f) and sum(a*h for a,h in zip(f,columns)) == 0, "wrong divisor", p)

    def evaluate(x, y):
        u = sum(a*x**i*y**j for a,(i,j) in zip(f,terms)) % p
        require(u != 0, "grid zero", p, x, y)
        return pow(u, (p-1)//ell, p)

    mu = next(a for a in range(2,p) if pow(a,ell,p) == 1)
    labels = [evaluate(0,0)*pow(mu,i,p)%p for i in range(ell)]
    return [labels.index(evaluate(x,y)) for x,y in grid]


def block(x):
    return x*(x*x-1)*(x*x-4)*(x*x-9)


def extra(x, y):
    # B, in descending total degrees 7, 5, 3, 1.
    return (27*x**7+33*x**6*y-18*x**5*y**2-22*x**4*y**3
            +12*x**3*y**4+3*x**2*y**5-8*x*y**6
            -258*x**5-132*x**4*y+92*x**3*y**2+23*x**2*y**3+22*x*y**4+25*y**5
            +723*x**3+87*x**2*y-92*x*y**2-145*y**3-492*x+120*y)


def expansion(i, j, depth, polynomial=extra):
    z = fmpq_poly([0,1])
    x, y = z+i, 0*z+j
    d = block(z).derivative()
    for _ in range(depth):
        y = (y-(block(y)-4*block(x))/d(j)).truncate(depth+1)
    require((block(y)-4*block(x)).truncate(depth+1) == 0, "branch", i, j)
    return polynomial(x,y).truncate(depth+1), 4*d(i)/d(j)


def orders():
    table = {}
    for i,j in grid:
        f, _ = expansion(i,j,5)
        require(f != 0, "unexpected order", i, j)
        e = next(r for r in range(6) if f[r])
        table[i,j] = table[-i,-j] = e
    require(table[0,0] == 1 and sum(table.values()) == 49, "incomplete divisor")
    return table


def obvious():
    for i in range(1, 4):
        for coord in (0, 1):
            yield [int(abs(q[coord]) == i) - (q[0] == 0)*(2-(q[1] == 0)) for q in grid]
    for s in (-1, 1):
        yield [int(x > 0 and y == s*x) - int(x == 0 and y != 0) for x,y in grid]


def main():
    order = sum(weil(11))
    require(order == 10478941 and order % 3 != 0, "3-torsion", order)
    A = nmod_mat([character(*data) for data in certificates], 3)
    E = orders()
    for i in range(-3,4):
        print(*(E[i,j] for j in range(-3,4)))
    relations = list(obvious()) + [[E[q]-1 for q in grid]]
    B = nmod_mat(relations, 3)
    require(A.rank() == 15 and B.rank() == 9 and (A*B.transpose()).rank() == 0, "ranks")
    require(all(sum(row) == 0 for row in relations), "degree")
    S = fmpz_mat(relations).snf()
    require(all(S[i,i] == 1 for i in range(9)), "saturation")
    print("Cubic characters", A.rank(), "relations", B.rank(), "Smith factors all one")


if __name__ == "__main__":
    main()
