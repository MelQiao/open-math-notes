"""Integer checks for ShortBlock.md. No primality tests on candidate fixed points."""
from math import gcd, isqrt

SCALE = 10**12
MODULI = (3, 7, 11, 13, 31, 37, 41, 61, 101, 211, 241, 271, 2161, 3541, 9091, 9901)


def starts(V, a=None, d=None):
    if V % 3 == 0:
        first = "32" if V % 9 == 0 else "31"
        if V % 11 == 0:
            return (first + "7", first + "111")
        return (first,)
    assert V == 11
    if a is None or a % 3 == 0:
        return ("3", "7", "111")
    return ("3",) if (V+d) % 3 == 0 else ("7", "111")


def check_head(head, prefixes):
    # The scaled value differs from the scaled main term by less than one.
    assert head > 10**6
    for k in (head-1, head, head+1):
        assert not str(k).startswith(prefixes), (k, prefixes)


def check_exact(V, U, T, a, b):
    M = V*U
    if M <= 2200 or gcd(U, 10*V) != 1 or a <= 0 or b <= 0:
        return 0
    assert U**2*a + V**2*b == (M+100)*T
    count = 0
    for z in (1, 10):
        A = z*a*b
        if A < 21 or M <= 100*A+100 or M >= 10000*(A+1):
            continue
        count += 1
        first = starts(V) if V != 11 else (("3",) if M % 3 == 0 else ("7", "111"))
        assert not str(A).startswith(first), (V, U, T, a, b, A)
    return count


def small_bc(V):
    count = 0
    rows = []
    for b in range(1, 201):
        for c in range(1, 200//b+1):
            if gcd(c, V) != 1 or gcd(b, 100) != gcd(c, 100):
                continue
            constant = V**2*b*(V**4*b - 400*c)
            for j in range(50):
                T = 10**j
                square = 40000*c*T + constant
                if square < 0 or isqrt(square)**2 != square:
                    continue
                for sign in (-1, 1):
                    U, rem = divmod(b*V**3 + sign*isqrt(square), 2*c)
                    if rem or U <= 0:
                        continue
                    a, rem = divmod((U*V+100)*T-V**2*b, U**2)
                    if not rem:
                        count += check_exact(V, U, T, a, b)
            for r in range(60):
                if any(pow(40000*c*pow(10, r, p) + constant, p//2, p) > 1 for p in MODULI):
                    continue
                rows.append((b, c, r))
                head = isqrt((SCALE*V*b)**2*c*10**(r % 2))//100
                check_head(head, starts(V))
    print(V, "bc", count, "short, long residues", rows)


def small_ac(V):
    limit = V**4//50
    assert pow(10, 2*V, V**2) == 1
    cases = short = long = 0
    for a in range(1, limit+1):
        if gcd(a, V) != 1:
            continue
        for c in range(100*a % V, limit//a+1, V):
            d = (100*a-c)//V
            if gcd(d, V) != 1 or pow(c*pow(d, -2, V**2), 2*V, V**2) != 1:
                continue
            cases += 1
            for j in range(50):
                T = 10**j
                U, rem = divmod(V*T+d, a)
                if rem:
                    continue
                b, rem = divmod(c*T-d*d, V**2*a)
                if not rem:
                    short += check_exact(V, U, T, a, b)
            if 100*a*c > V**4 or gcd(d, 10**10) != gcd(a, 10**10):
                continue
            long += 1
            check_head(SCALE*c//V**2, starts(V, a, d))
    print(V, "ac", cases, "pairs,", short, "short,", long, "long")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O")
    for p in MODULI:
        assert all(p % d for d in range(2, isqrt(p)+1)) and pow(10, 60, p) == 1
    for V in (3, 9, 11, 33, 99):
        small_bc(V)
        small_ac(V)
