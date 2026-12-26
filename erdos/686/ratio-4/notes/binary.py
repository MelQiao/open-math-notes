"""Binary critical-value tests for F_k(Y) = 4 F_k(X). See binary.md."""
from collections import Counter, defaultdict
from itertools import product
from math import factorial, prod

from flint import fmpz_mat, fmpz_poly, nmod_poly

from common import require
from critical import critical_values, newton, x


def clusters(m):
    """One entry per 2-adic orbit. Parameters are those of binary.md."""
    require(m % 2 == 1, m)
    F = prod(x-j for j in range(m))
    blocks = []

    def add(i, L, v, kind, w, r):
        require(L >= r and v >= w, m, i, L, v)
        shift = i + (1 << L)*x
        G = F(shift)
        require(not G % (1 << (v-w)), m, i, L, "normalization")
        blocks.append((v, kind, L, shift, G // (1 << (v-w)), w, r))

    def visit(i, s, M, B):
        step = 1 << s
        require((m-i+step-1)//step == M and M % 2 == 1, m, i, s, M)
        if M == 1:
            return
        A = 2*((M+1)//4)
        e = (A & -A).bit_length()-1
        j = i if A > M-A else i+step
        visit(2*i+step-j, s+1, M-A, B+M-A)
        for d in range((e+1)//2, e):
            v = B+2*A-2*(A >> d)
            for b in range(1 << (d-1)):
                add(j+2*step*b, s+d, v, "Q" if 2*d == e else "U", 0, e-d)
        if e % 2:
            d = e//2
            w = A >> (d+1)
            for b in range(1 << d):
                add(j+2*step*b, s+d, B+2*A-3*w, "R", w, d)
        r = A >> e
        for b in range(1 << e):
            visit(j+2*step*b, s+e+1, r, B+2*A-r)

    visit(0, 0, m, 0)
    require(sum(4 if t == "Q" else 2 for _, t, *_ in blocks) == m-1, m, "count")
    return blocks


def prefixes(m, a, modulus):
    """C_{a,i}, in order. Every coefficient of degree j contains 2^j."""
    q = 1 << a
    bits = modulus.bit_length()-1
    require(1 << bits == modulus and bits < 63, m, a, modulus)
    u = nmod_poly([0, 1], modulus)
    H = nmod_poly([1], modulus)
    for i in range(1, q):
        g = i & -i
        H *= 1-u*(q//g*pow(i//g, -1, modulus) % modulus)
    C = nmod_poly([1], modulus)
    for j in range(m):
        C *= H.compose(u-j)
    # F_{qm}(qu) / (q!)^m has sign (-1)^((q-1)m) in front of F_m(u) C(u).
    if a:
        C = -C
    yield fmpz_poly(list(map(int, C.coeffs())))
    for i in range(1, q):
        g = i & -i
        C *= (i//g+u*(q//g))*(i//g+(u-m)*(q//g)).inverse_series_trunc(bits)
        yield fmpz_poly(list(map(int, C.coeffs())))


def divide_after_reduction(A, h, v):
    z = A % h
    require(not z % (1 << v), "local division", h, v)
    return z // (1 << v)


def lift(A, kind, v, N):
    """Monic local factor of A. The R parameters have one extra factor 2."""
    def remainder(h):
        return divide_after_reduction(A, h, v)

    if kind == "R":
        step = 2
        h = x**2-2
        if remainder(h)[1] % 2:
            h -= 2*x
    else:
        step = 1
        h = x**(4 if kind == "Q" else 2)+x+1
    z = remainder(h)
    require(not z % 2, "initial factor", kind, h)
    columns = [((remainder(h+2*step*x**j)-z)//2) % 2 for j in range(h.degree())]
    corrections = {}
    for c in product(range(2), repeat=h.degree()):
        change = sum((a*b for a, b in zip(c, columns)), 0*x) % 2
        corrections[tuple(int(a % 2) for a in change.coeffs())] = step*fmpz_poly(list(c))
    require(len(corrections) == 1 << h.degree(), "singular correction", h)
    base = 2
    while base < N:
        h += base*corrections[tuple(int(a % 2) for a in ((z//base) % 2).coeffs())]
        base *= 2
        z = remainder(h)
        require(not z % base, "incorrect lift", h, base)
    return h


def characteristic(block, C, N):
    """Characteristic polynomial of the normalized critical value, modulo N."""
    _, kind, _, shift, G, w, r = block
    S = G*(C(shift) % (N << r)) % (N << (r+w))
    h = lift(S.derivative(), kind, w+r, N)
    value = divide_after_reduction(S, h, w) % N
    n = h.degree()
    rows = [value*x**i % h for i in range(n)]
    H = fmpz_mat([[row[j] for j in range(n)] for row in rows]).charpoly()
    require(H[0] % 2 == 1, "critical value is not a unit", kind, H)
    # Compute the half-trace before reducing it modulo N.
    if kind == "R":
        require(not H[1] % 2, H)
        H[1] //= 2
    return tuple(int(H[i] % N) for i in range(n))


def signature(z, a, p):
    n = len(z)
    raw = (z[0] % (1 << (a+2)), *(t % (1 << (a+1)) for t in z[1:]))
    ratios = tuple(pow(z[j], n, p)*pow(z[0], j-n, p) % p for j in range(1, n))
    return raw, ratios


def verify(m):
    blocks = clusters(m)
    live = {(i, j) for i, (v, t, *_) in enumerate(blocks)
            for j, (u, s, *_) in enumerate(blocks) if t == s and u == v+2}
    if not live:
        return -1
    extra = [L-r for _, _, L, _, _, _, r in blocks]
    for a in range(9):
        keys = {i for pair in live for i in pair}
        N = 1 << max(17, 2*a+2+max(extra[i] for i in keys))
        values = defaultdict(set)
        count = 0
        for C in prefixes(m, a, N << max(blocks[i][-1] for i in keys)):
            count += 1
            for i in keys:
                values[i].add(characteristic(blocks[i], C, N))
        require(count == 1 << a, m, a, "prefix count")
        # First rule out precisely this a. Only then discard pairs for all larger a.
        survivors = set()
        for i, j in live:
            require(values[i].isdisjoint(values[j]), "finite level", m, a, i, j)
            if not a:
                survivors.add((i, j))
                continue
            p = 1 << (2*a+2+min(extra[i], extra[j]))
            if not {signature(z, a, p) for z in values[i]}.isdisjoint(
                    signature(z, a, p) for z in values[j]):
                survivors.add((i, j))
        live = survivors
        if not live:
            return a
    raise ArithmeticError(("remaining pairs", m, sorted(live)))


def crosscheck():
    """Independent resultants test the field counts and the local unit factors."""
    N = 1 << 12
    for m in range(3, 36, 2):
        blocks = clusters(m)
        R = critical_values(m)
        counts = Counter()
        factors = []
        for block in blocks:
            v, kind = block[:2]
            z = list(characteristic(block, x**0, N))
            if kind == "R":
                z[1] *= 2
            counts[v] += len(z)
            factors.append((v, fmpz_poly(z+[1])))
        require(newton(R, 2) == counts, m, "Newton polygon")
        for t in counts:
            scale = sum(min(t, v)*f.degree() for v, f in factors)
            for b in (1, 3, 5, 7):
                z = b << t
                rem = pow(m, m, N)
                for v, f in factors:
                    rem = rem*sum(f[i]*(b << max(t-v, 0))**i *
                                  (1 << (max(v-t, 0)*(f.degree()-i)))
                                  for i in range(f.degree()+1)) % N
                require((R(z)-(rem << scale)) % (N << scale) == 0, m, t, b, "resultant")
        F = prod(x-j for j in range(m))
        for a in range(1, 4):
            q = 1 << a
            for i, C in enumerate(prefixes(m, a, N)):
                full = prod(q*x+i-j for j in range(q*m))
                scale = factorial(q)**m
                require(not (full-scale*C*F) % (N << ((q-1)*m)), m, a, i, "prefix")


if __name__ == "__main__":
    crosscheck()
    print("resultants and doubling identities checked", flush=True)
    histogram = Counter()
    for m in range(1, 256, 2):
        depth = verify(m)
        histogram[depth] += 1
        print(m, depth, flush=True)
    print(sorted(histogram.items()))
