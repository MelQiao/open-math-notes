"""An extended finite check for odd lengths using a center gcd and continued fractions."""
from math import gcd, lcm, prod
from flint import ctx, fmpq_series, fmpz, fmpz_mat, fmpz_poly
from check import check, root

G = 1 << 20
LIMIT = 1 << 22


def small_bits(k):
    """Return b such that every solution with X >= 2^b has gcd(X,Y) > G."""
    h = k//2
    N = 2*h*h + 1
    x = fmpz_poly([0, 1])
    F = x * prod(x*x-i*i for i in range(1, h+1))
    ctx.cap = N
    f = fmpq_series(F.coeffs())
    r = f.reversion()(4*f)
    # Coefficients in Y of (F(Y)-F(r))/(Y-r), reduced modulo x^N.
    c = [None]*(k-1) + [fmpq_series([1])]
    for j in range(k-2, -1, -1):
        c[j] = r*c[j+1] + F[j+1]
    rows = []
    for j in range(k):
        col = c[j].numer()
        for i in range(N-j, N):
            if (i+j)%2 == 0:
                rows.append([col[i-t] if t <= i else 0 for t in range(0, N, 2)])
    ker, dim = fmpz_mat(rows).nullspace()
    if dim < 1:
        raise ArithmeticError("missing multiplier")
    mult = fmpq_series([ker[i//2, 0] if i%2 == 0 else 0 for i in range(N)])
    cols = [mult*p for p in c]
    d = lcm(*(p.denom() for p in cols))
    cols = [fmpz_poly((p*d).numer().coeffs()) for p in cols]
    content = gcd(*(int(t) for c in cols for t in c.coeffs()))
    H = [p//content for p in cols]

    # Verify the certificate independently of how H was found.
    if any(p.degree()+j >= N for j, p in enumerate(H)):
        raise ArithmeticError("degree too high")
    R = H[:]
    mod = x**N
    relation = [-4*F] + F.coeffs()[1:k]
    for _ in range(N):
        R = [(a-R[-1]*b)%mod for a, b in zip([fmpz_poly()] + R[:-1], relation)]
    if any(R):
        raise ArithmeticError("Y^N H did not reduce to zero")

    C = sum(2**j * sum(abs(int(a)) for a in p.coeffs()) for j, p in enumerate(H))
    bits = (C*G**N).bit_length()
    # Prove that the leading part stays away from zero also at Y/X.
    A, D = root(k, 512)
    lead = sum(int(p[N-1-j])*A**j * D**(k-1-j) for j, p in enumerate(H))
    # |h(A/D)| > C * (2k/D + (k^2+1)/2^bits)
    if abs(lead) * (1 << bits) <= C * D**(k-2) * ((2*k << bits) + D*(k*k+1)):
        raise ArithmeticError("leading part too small")
    return bits


def prefix(x, y, bits):
    """Propose a batch of positive Euclidean quotients from leading bits."""
    shift = max(0, x.bit_length() - 2*bits - 64)
    x, y = x >> shift, y >> shift
    if bits <= 256:
        x, y = int(x), int(y)
        top = x.bit_length()
        a, b, c, d, M = 1, 0, 0, 1, 0
        while y and y.bit_length() > top - bits:
            q, r = divmod(x, y)
            x, y = y, r
            a, b, c, d = c, d, a-q*c, b-q*d
            M = max(M, q)
        return a, b, c, d, M
    a, b, c, d, M = prefix(x, y, bits//2)
    X, Y = a*x+b*y, c*x+d*y
    if not X > Y > 0:
        return 1, 0, 0, 1, 0
    e, f, g, h, N = prefix(X, Y, bits//2)
    return e*a+f*c, e*b+f*d, g*a+h*c, g*b+h*d, max(M, N)


def largest(x, y):
    M = 0
    while y:
        a, b, c, d, m = prefix(x, y, y.bit_length()//2 + 1)
        X, Y = a*x+b*y, c*x+d*y
        # Every division in the batch is legal by reversing it from this exact pair.
        if m and X > Y > 0:
            x, y = X, Y
            M = max(M, m)
        else:
            q, r = divmod(x, y)
            x, y = y, r
            M = max(M, int(q))
    return M, x


def tail_bound(k):
    """Certify the range with gcd(X,Y) > G and X <= 2**LIMIT."""
    S = fmpz(1) << (2*LIMIT + 8)
    target = 4*S**k
    A = target.root(k)
    if not A**k <= target < (A+1)**k:
        raise ArithmeticError("incorrect kth root")
    M, g = largest(A, S)
    if S//g <= (1 << LIMIT) or (M+2)*(k+1) >= G*G:
        raise ArithmeticError("continued fractions inconclusive")
    return M


def extend(k):
    bits = small_bits(k)
    count = check(k, bits+1)  # check.py uses twice the centers
    print(k, bits, count, tail_bound(k), LIMIT, flush=True)


if __name__ == '__main__':
    for length in (7, 9, 11, 13, 15):
        extend(length)
