"""Sample the special fibers of pencil.md and the lift of moving.md."""

from math import prod

from flint import fmpz_mpoly_ctx, fmpz_poly, nmod_mat, nmod_mpoly_ctx


def P(x, k):
    return prod(x+i for i in range(1, k+1))


def fiber_rank(k, p, z, t):
    Y, X = fmpz_mpoly_ctx.get(("y", "x")).gens()
    f = P(Y, k)-z*P(X, k)
    numerator = P(Y**p, k)-z**p*P(X**p, k)-f**p
    if (numerator//p)*p != numerator:
        raise ArithmeticError("nonintegral second coordinate")

    ring = nmod_mpoly_ctx.get(("y", "x"), p)
    y, x = ring.gens()
    F = P(y, k)-z*P(x, k)
    q0 = ring.from_dict({m: int(c) % p for m, c in (numerator//p).to_dict().items()})
    q = [q0, F.derivative(1)**p, F.derivative(0)**p, -P(x, k)**p]

    def basis(n):
        return [(i, j) for i in range(k) for j in range(n+1-i)]

    offsets = {m: r for r, m in enumerate(basis(t+k*p))}
    entries = []
    for h, b in zip(q, (t, t+p, t+p, t)):
        for i in range(min(k, b+1)):
            rem = ((h*y**i) % F).to_dict()
            row = [(offsets[m], int(c)) for m, c in rem.items()]
            entries.extend((row, j) for j in range(b+1-i))
    mat = nmod_mat(len(entries), len(offsets), p)
    for i, (row, b) in enumerate(entries):
        for j, c in row:
            mat[i, j+b] = c
    return mat.nrows(), mat.ncols(), mat.rank()


def check_lift(k, p, x, y):
    # Work with p*q_0 mod p^2. Set z=R/P-H and check through H^(p-1).
    H = fmpz_poly([0, 1])
    a, c = P(x, k), P(y, k)
    z = c*pow(a, -1, p*p)-H

    def numerator(w):
        return P(y**p, k)-w**p*P(x**p, k)-(c-w*a)**p

    change = numerator(z+H)-numerator(z)
    correction = a**p*((z+H)**p-z**p-H**p)
    if any((change+correction)[i] % (p*p) for i in range(p)):
        raise ArithmeticError((k, p, x, y, "Witt lift"))
    # The sample must detect omission of the second-coordinate correction.
    if change[1] % (p*p) == 0:
        raise ArithmeticError("insensitive sample")


if __name__ == "__main__":
    for p in (17, 23, 29):
        for k in (5, 7, 9, 10):
            for x in range(1, 6):
                for y in range(1, 6):
                    check_lift(k, p, x, y)
            for z in (1, 2, 3):
                rows, cols, rank = fiber_rank(k, p, z, k*p//32)
                if (rank < rows) != (z == 1):
                    raise ArithmeticError((k, p, z, "unexpected fiber rank"))
                print(k, p, z, rows, cols, rank, flush=True)
