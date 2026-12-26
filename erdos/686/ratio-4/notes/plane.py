"""Check the small critical-value resultants and sample the dual map in plane.md."""
from math import prod

from flint import fmpz_mpoly_ctx, nmod_mat, nmod_mpoly_ctx, nmod_poly


def check_critical(k, coeffs):
    x = nmod_poly([0, 1], 7)
    P = prod(x+i for i in range(k))
    R = nmod_poly(coeffs, 7)
    # The k values determine the resultant because its degree is < k.
    if R.degree() != k-1 or any(P.derivative().resultant(P-j) != R(j)
                                for j in range(k)):
        raise ArithmeticError((k, "critical values"))
    if R.gcd(R(4*x)).degree():
        raise ArithmeticError((k, "possible node"))


def dual_rank(k, p):
    def F(x, y):
        return prod(y+i for i in range(k))-4*prod(x+i for i in range(k))

    # Use y first in lexicographic order. Reduction must leave y-degree < k.
    Y, X = fmpz_mpoly_ctx.get(("y", "x")).gens()
    numerator = F(X**p, Y**p)-F(X, Y)**p
    if (numerator//p)*p != numerator:
        raise ArithmeticError("nonintegral Witt coordinate")
    field = nmod_mpoly_ctx.get(("y", "x"), p)
    y, x = field.gens()
    f = F(x, y)
    Q = field.from_dict({m: int(c) % p for m, c in (numerator//p).to_dict().items()})
    u = 2*k*p+k*(p//32)-2-19*k*p//10
    # Input is (r,s,t) modulo F. Output is equation (4) modulo F.
    def basis(d):
        return [(a, b) for a in range(k) for b in range(d-a+1)]

    output = {m: i for i, m in enumerate(basis(u+k*p))}
    rows = []
    for entry, bound in [(Q, u), (f.derivative(1)**p, u+p), (f.derivative(0)**p, u+p)]:
        for a in range(k):
            terms = (entry*y**a % f).to_dict()
            if any(i >= k for i, j in terms):
                raise ArithmeticError("incorrect monomial order")
            # Consecutive columns at fixed y-degree multiply by x.
            offsets = [(output[m], int(c)) for m, c in terms.items()]
            rows.extend((offsets, b) for b in range(bound-a+1))

    matrix = nmod_mat(len(rows), len(output), p)
    for i, (terms, b) in enumerate(rows):
        for j, c in terms:
            matrix[i, j+b] = c
    rank = matrix.rank()
    if rank != len(basis(u))+2*len(basis(u+p)):
        raise ArithmeticError((k, p, "nonzero relation", rank))
    return rank, len(output)


if __name__ == "__main__":
    check_critical(3, [3, 0, 6])
    check_critical(4, [4, 4, 3, 3])
    check_critical(6, [6, 2, 4, 4, 2, 6])
    for p, lengths in [(37, range(3, 10)), (67, [3, 5, 7])]:
        for k in lengths:
            print(k, p, *dual_rank(k, p), flush=True)
