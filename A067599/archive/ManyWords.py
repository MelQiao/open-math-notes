"""Finite part of the many-block theorem. Standard Python, exact arithmetic.

The no-rational-root lemma used in the proof is checked separately in Affine.lean
and by Affine.py. We test only the remaining factor degrees here.
"""
from math import gcd
from Affine import primes, separate


def trim(a):
    while a and not a[-1]:
        a.pop()
    return a


def divide(a, b, p):
    """Euclidean division over F_p, lowest coefficient first."""
    a = a.copy()
    assert b and b[-1]
    inv = pow(b[-1], -1, p)
    q = [0] * (len(a) - len(b) + 1)
    while len(a) >= len(b):
        i = len(a) - len(b)
        q[i] = a[-1] * inv % p
        for j, x in enumerate(b):
            a[i+j] = (a[i+j] - q[i]*x) % p
        trim(a)
    return q, a


def poly_gcd(a, b, p):
    while b:
        a, b = b, divide(a, b, p)[1]
    return a


def multiply(a, b, f, p):
    prod = [0] * (len(a) + len(b) - 1)
    for j, u in enumerate(a):
        for k, v in enumerate(b):
            prod[j+k] = (prod[j+k] + u*v) % p
    return divide(trim(prod), f, p)[1]


def frobenius(a, f, p):
    out = [1]
    n = p
    while n:
        if n & 1:
            out = multiply(out, a, f, p)
        n //= 2
        if n:
            a = multiply(a, a, f, p)
    return out


def degrees(f, p):
    """All degrees up to floor(deg(f)/2) of factors over F_p, including 0."""
    top = (len(f) - 1) // 2
    out = {0}
    z = [0, 1]
    rest = f
    for j in range(1, top+1):
        if len(rest) <= j:
            break
        z = frobenius(z, f, p)
        diff = z.copy() + [0, 0]
        diff[1] = (diff[1] - 1) % p
        trim(diff)
        # x^(p^j)-x contains one copy of each monic irreducible of
        # degree dividing j. All degrees < j have already been removed.
        while True:
            common = poly_gcd(rest, diff, p)
            if len(common) <= 1:
                break
            assert (len(common) - 1) % j == 0
            for _ in range((len(common) - 1) // j):
                out |= {k+j for k in out if k+j <= top}
            rest, rem = divide(rest, common, p)
            assert not rem
    return out


def exponent_gcd(A):
    """Largest m for which A*10^h can be an m-th power for some integer h."""
    a, v = separate(A)
    g = abs(v)
    f = 3
    while f*f <= a and g != 1:
        if a % f == 0:
            e = 0
            while a % f == 0:
                a //= f
                e += 1
            g = gcd(g, e)
        f += 2
    return 1 if a > 1 else g


def check():
    # (x^2+1)^2 in two fields and the ninth cyclotomic polynomial over F_2.
    assert degrees([1, 0, 2, 0, 1], 3) == {0, 2}
    assert degrees([1, 0, 2, 0, 1], 5) == {0, 1, 2}
    assert degrees([1, 0, 0, 1, 0, 0, 1], 2) == {0}
    periods = []
    for l in primes(50000):
        if pow(10, 60, l) == 1:
            h = next(h for h in range(1, 61) if pow(10, h, l) == 1)
            assert not 60 % h
            periods.append((h, l))
    periods.sort()
    prefixes = cases = checks = 0
    special = []
    for p in primes(140000):
        if p in (2, 5):
            continue
        for u in range(2, 15):
            M = p**u
            A = int(str(p) + str(u))
            if not 100*(A+1) < M < 10000*(A+1):
                continue
            prefixes += 1
            g = exponent_gcd(A)
            if g != 1:
                special.append((p, u, A, g))
            assert gcd(u, g) == 1
            for d in range(3, u+1):
                cases += 1
                # No linear factor by the no-root lemma. For reducibility,
                # a factor of some degree 2,...,floor((d+1)/2) is necessary.
                possible = [set(range(2, (d+1)//2 + 1)) for _ in range(60)]
                for period, l in periods:
                    if (10*M*A) % l == 0:
                        continue
                    for j in range(period):
                        rows = possible[j::period]
                        if not any(rows):
                            continue
                        c = pow(10, j+1, l)
                        f = [M % l] + [0]*(d-1) + [c*(M+100) % l, c*10*M*A % l]
                        degrees_mod_l = degrees(f, l)
                        checks += 1
                        for row in rows:
                            row.intersection_update(degrees_mod_l)
                    if not any(possible):
                        break
                if any(possible):
                    raise ValueError((p, u, d, possible))
    print("Prefixes", prefixes, "with exponent gcd other than 1", special)
    print("Triples", cases, "residues per triple", 60, "field tests", checks)
    assert (prefixes, cases) == (9499, 141)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    check()
