"""Contact of two powers with a common denominator on the length-seven quotient."""
from itertools import combinations
from flint import fmpz, nmod_mat
from cusps import smooth
from seven import basis, series, scale, components

prime = 1000003
grid = [(x,y) for x in range(4) for y in range(-3,4) if x or y >= 0]


def require(condition, *info):
    if not condition:
        raise ArithmeticError(info)


def kernel(matrix):
    # Columns of a basis, not including the unused columns returned by FLINT.
    full, n = matrix.nullspace()
    return nmod_mat(full.nrows(), n, [full[i,j] for i in range(full.nrows())
                                      for j in range(n)], prime)


def copies(row):
    z = [0]*len(row)
    return [row+z+z, z+row+z, z+z+row]


def evaluation(a, point):
    x, y = point
    return copies([pow(x, 2*a-2*i-j, prime)*pow(y, j, prime) % prime
                   for i,j in basis(a)])


def multiply(row, h):
    # Leave the main column alone. Other columns use -alpha^h.
    if h == 0:
        return row
    return [(-4*x) % prime for x in row[-h:]] + [(-x) % prime for x in row[:-h]]


def columns(powers, a, e, h):
    table = [[v for coeff in base[:e] for v in multiply(coeff,h)] for base in powers[:7]]
    for i,j in basis(a):
        yield [0]*(7*min(e,i))+table[j][:7*max(0,e-i)]


def test(powers, e, i, j):
    d = (14*e-1)//3
    a = (d+13)//7
    b = 7*a-d-6
    require(1 <= b <= 7 and 2 <= a <= e+1, e,a,b)
    main = list(columns(powers,a,e,0))
    first = list(columns(powers,a,e,i))
    second = list(columns(powers,a,e,j))
    z = [0]*(7*e)
    mat = nmod_mat([f+g for f,g in zip(first,second)]+[m+z for m in main]
                   +[z+m for m in main],prime).transpose()
    W = kernel(mat)
    step = [pow(scale,-t,prime) for t,k in basis(a)]
    # The jet columns use (s/scale)^t, so evaluation divides by scale^t.
    inv = nmod_mat([[int(W[h,l])*step[h%len(step)] % prime
                     for l in range(W.ncols())] for h in range(W.nrows())],prime)
    ev = [nmod_mat(evaluation(a,P),prime)*inv for P in grid]
    constraints = []
    for start in range(1,len(grid)-b+1):
        # Rank of the images at a fixed test point. Each kernel must inject.
        J = kernel(nmod_mat([row for M in ev[start:start+b] for row in M.tolist()],prime))
        if J.ncols() == 0:
            return start
        if J.ncols() > 2:
            continue
        image = ev[0]*J
        left = kernel(image.transpose())
        if left.ncols()+J.ncols() != 3:
            continue
        constraints.extend(left.transpose().tolist())
        if nmod_mat(constraints,prime).rank() == 3:
            return start
    raise ArithmeticError((e,i,j,a,b))


def triples():
    # Multiplying homogeneous coordinates by alpha^t cyclically shifts exponents.
    seen = set()
    for i,j in combinations(range(1,7),2):
        if (i,j) in seen:
            continue
        yield i,j
        for h in (0,i,j):
            seen.add(tuple(sorted((v-h)%7 for v in (0,i,j) if v != h)))
    require(len(seen) == 15)


def run(limit=97):
    require(fmpz(prime).is_prime() and smooth(7,prime))
    pp = [[tuple(x%prime for x in components(c)) for c in row] for row in series(limit)]
    for e in range(2,limit+1):
        counts = [test(pp,e,i,j) for i,j in triples()]
        require(len(counts) == 5, e)
        print(e,*counts,flush=True)


if __name__ == "__main__":
    run()
