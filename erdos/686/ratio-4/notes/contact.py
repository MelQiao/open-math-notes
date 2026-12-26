"""High contact with arbitrary values at infinity on the length-seven curve."""
from itertools import product
from flint import nmod_mat, nmod_poly
from common import grid, require
from cusps import smooth
from seven import series, scale, basis, components

p = 11
square = p*p
factors = ((2,1), (8,2,8,1), (8,5,1,1))


def kernel(M):
    V, n = M.nullspace()
    return nmod_mat(V.nrows(), n, [V[i,j] for i in range(V.nrows()) for j in range(n)], p)


def change_ring(M, q):
    return nmod_mat(M.nrows(), M.ncols(), [int(x) for x in M.entries()], q)


def classes():
    # None is infinity. The two cubic factors use their own power bases.
    fixed = (0,1,0)
    rational = [(r,0,0) for r in range(p)] + [None]
    for r in rational:
        for b in product(range(p), repeat=3):
            if b != r:
                yield r, fixed, b
        if r is not None:
            yield r, fixed, None
        for a in rational:
            if a != r:
                yield r, a, fixed
    yield rational[0], rational[1], None


def evaluation(a, points, q):
    return nmod_mat([[pow(x, 2*a-2*t-j, q)*pow(y, j, q)*pow(scale, -t, q) % q
                      for t,j in basis(a)] for x,y in points], q)


def jets(powers, a, e, factor):
    f = nmod_poly(list(factor), p)

    def column(t, j):
        v = [0]*(f.degree()*min(t,e))
        for c in powers[j][:max(0, e-t)]:
            r = nmod_poly(c, p) % f
            v.extend(int(r[i]) for i in range(f.degree()))
        return v
    return nmod_mat([column(t,j) for t,j in basis(a)], p).transpose()


def multiples(M, factor):
    # Matrices for 1, T, T^2 acting separately on each triple of rows.
    if len(factor) == 2:
        return [M]
    rows = [list(map(int, r)) for r in M.tolist()]
    forms = [[], []]
    for i in range(0, len(rows), 3):
        a,b,c = rows[i:i+3]
        for target in forms:
            a,b,c = ([-factor[0]*x % p for x in c],
                     [(y-factor[1]*x) % p for y,x in zip(a,c)],
                     [(y-factor[2]*x) % p for y,x in zip(b,c)])
            target.extend([a,b,c])
    return [M]+[nmod_mat(v, p) for v in forms]


def equations(forms, value):
    U = forms[0]
    if value is None:
        return [r+[0]*len(r) for r in U.tolist()]
    V = sum((t*F for t,F in zip(value, forms)), U*0)
    return [r+s for r,s in zip(V.tolist(), (-U).tolist())]


def screen(maps, E, candidates):
    # Impose the point conditions first, then the linear and first cubic factor.
    C = kernel(E)
    first, second, last = [J*C for J in maps]
    middle = multiples(second, factors[1])
    previous = None
    for r,a,b in candidates:
        if (r,a) != previous:
            previous = r,a
            K = kernel(nmod_mat(equations([first], r)+equations(middle, a), p))
            if K.ncols():
                rows = K.tolist()
                U = last*nmod_mat(rows[:C.ncols()], p)
                V = last*nmod_mat(rows[C.ncols():], p)
                A,B,D = multiples(U, factors[2])
        if not K.ncols():
            continue
        M = U if b is None else V-b[0]*A-b[1]*B-b[2]*D
        if M.rank() < K.ncols():
            yield r,a,b


def power_matrix(powers, a, e, i):
    # The coefficients of alpha^i times the Taylor series, modulo 121.
    def column(t, j):
        out = [0]*(7*min(t,e))
        for c in powers[j][:max(0, e-t)]:
            out.extend([4*x for x in c[7-i:]]+c[:7-i])
        return out
    return nmod_mat([column(t,j) for t,j in basis(a)], square).transpose()


def obstruction(powers, a, e, points, i):
    V = evaluation(a, points, square).tolist()
    U = power_matrix(powers, a, e, i)
    W = -power_matrix(powers, a, e, 0)
    z = [0]*U.ncols()
    M = nmod_mat([v+z for v in V]+[z+v for v in V]+
                 [u+w for u,w in zip(U.tolist(), W.tolist())], square)
    H = change_ring(M, p)
    L, R = kernel(H.transpose()).transpose(), kernel(H)
    C = change_ring(L, square)*M*change_ring(R, square)
    require(all(int(v) % p == 0 for v in C.entries()), "kernel", a,e,i)
    Q = nmod_mat(C.nrows(), C.ncols(), [int(v)//p for v in C.entries()], p)
    # Only the bottom-left block of M depends on the target.
    X = nmod_mat([v[-7*e:] for v in L.tolist()], p)
    Y = nmod_mat(R.tolist()[:U.ncols()], p)
    J = [X*change_ring(power_matrix(powers,a,e,j),p)*Y for j in range(7)
         if j not in (0, i, 2*i % 7)]
    return Q, J


def check_lifts(powers, a, b, e, i):
    if e == 2:
        candidates = [(0,)*j+(1,)+v for j in range(4)
                      for v in product(range(p), repeat=3-j)]
    else:
        candidates = list(product(range(p), repeat=4))
    steps = [(a, b, j) for j in range(7)]
    if e == 4:
        steps.append((a+1, b+7, 5))
    sizes = []
    for degree, count, start in steps:
        Q, (A,B,C,D) = obstruction(powers, degree,e, grid[start:start+count], i)
        if e == 2:
            # The known degree-five function supplies two independent solutions.
            require(Q.ncols() >= 2, "lost known kernel", start)
            if Q.ncols() != 2:
                continue
            require(not Q.rank(), "known function", start)
        candidates = [v for v in candidates
                      if (Q+v[0]*A+v[1]*B+v[2]*C+v[3]*D).rank() < Q.ncols()]
        sizes.append(len(candidates))
        if not candidates:
            return sizes
    raise ArithmeticError(("unresolved lift",e,candidates[:3]))


def normalized_power(i):
    # Send T^i on the first cubic component to T by a Mobius transformation.
    T = nmod_poly([0,1],p)
    f = nmod_poly(list(factors[1]),p)
    mat = nmod_mat([[int((h % f)[j]) for j in range(3)]
                    for h in (T**i, T**0, -T**(i+1), -T)],p).transpose()
    H = kernel(mat)
    require(H.ncols() == 1, i)
    a,b,c,d = map(int,H.entries())
    require((a*d-b*c) % p, "singular",i)
    result = []
    for factor in factors:
        g = nmod_poly(list(factor),p)
        unit, inverse, _ = (c*T**i+d).xgcd(g)
        require(unit == 1, "denominator",i)
        v = ((a*T**i+b)*inverse) % g
        result.append(tuple(int(v[j]) for j in range(3)))
    return tuple(result)


def run():
    T = nmod_poly([0,1],p)
    require(smooth(7,p) and scale % p)
    require(sorted(tuple(map(int, f.coeffs())) for f,k in (T**7-4).factor()[1] if k == 1)
            == sorted(factors), "factorization")
    require(len(grid) == len(set(grid)) == 25, "finite points")
    reps = list(classes())
    require(len(reps) == len(set(reps)) == 16105)
    powers = [[[x % square for x in components(c)] for c in row] for row in series(49)]
    for e in range(2,50):
        d = (10*e-1)//3
        a = (d+13)//7 + (e == 2)
        b = 7*a-d-6
        require(1 <= b <= len(grid)-6, e,d,a,b)
        maps = [jets(powers,a,e,f) for f in factors]
        remaining = reps
        counts = []
        for start in range(7):
            E = evaluation(a, grid[start:start+b], p)
            remaining = list(screen(maps,E,remaining))
            counts.append(len(remaining))
            if not remaining:
                break
        lift = []
        if remaining:
            labels = [i for i in (1,2,4) if remaining == [normalized_power(i)]]
            require(len(labels) == 1 and (e != 2 or labels == [2]), "unidentified class",e)
            lift = check_lifts(powers,a,b,e,labels[0])
        require(e != 2 or lift, "lost degree-five example")
        print(e,d,counts,lift,flush=True)


if __name__ == "__main__":
    run()
