"""Exact exclusion for the N=4 variant of Erdős 686. See README for the proof."""
from decimal import Decimal, localcontext
from math import isqrt, prod
import sys


def even_bits(k):
    """Bound v = 2n+k+1 by 2**bits via a polynomial square approximation."""
    h = k // 2
    D = 1 << h
    # F(x) has coefficients f[i] of x**(k-2*i).
    f = [1]
    for j in range(1, k, 2):
        f.append(0)
        for i in range(len(f) - 1, 0, -1):
            f[i] -= j*j*f[i-1]
    # Match the leading coefficients in A(x)^2 - D^2 F(x).
    a = [D]
    for i in range(1, h // 2 + 1):
        s = sum(a[j]*a[i-j] for j in range(1, i))
        c, rem = divmod(D*D*f[i] - s, 2*D)
        if rem:
            raise ArithmeticError("nonintegral coefficient")
        a.append(c)
    r = [-D*D*c for c in f]
    for i, u in enumerate(a):
        for j, v in enumerate(a):
            r[i+j] += u*v
    if any(r[:len(a)]) or not any(r):
        raise ArithmeticError("invalid remainder")
    H = sum(map(abs, a)) + sum(map(abs, r))
    return (4*H).bit_length()


def root(k, bits):
    """Certify (A-2)/2^bits <= 4^(1/k) <= A/2^bits by directed integer powers."""
    D = 1 << bits
    with localcontext() as ctx:
        ctx.prec = bits * 30103 // 100000 + 20
        A = int(D * (Decimal(4) ** (Decimal(1) / k))) + 1

    def power(x, up):
        # 32 guard bits. The decimal estimate is never trusted.
        scale = D << 32
        bias = scale - 1 if up else 0
        y = scale
        for bit in bin(k)[2:]:
            y = (y*y + bias) >> (bits + 32)
            if bit == '1':
                y = (y*(x << 32) + bias) >> (bits + 32)
        return y

    if not power(A-2, True) <= 4*(D << 32) <= power(A, False):
        raise ArithmeticError("root enclosure failed")
    return A, D


S = 1 << 48


def candidates(k, bits):
    """Superset of centered solutions (u,v), v < 2**bits. No coprimality assumed."""
    shift = 2*bits + 64
    A, D = root(k, shift)
    def constant(x):
        return S*(k*k-1)*(x*x-D*D) // (6*x*D)
    low, high = constant(A-2), constant(A)+1
    B = (k-1)**2
    # Basis (q,e), (r,f) in the lattice (v, A*v - D*u).
    q, e, r, f = 1, A-D, 0, -D
    step = isqrt(k)
    for t in range((k*k).bit_length()-1, bits):
        Q = 1 << t
        # Bound S*v*(A*v/D-u) on Q <= v < 2Q.
        L = low - ((2*B*low) >> (2*t)) - 1
        H = high + B*high // (Q*Q-B) + 2
        while e:
            z = abs(f) // abs(e)
            if (r + z*q)*step > Q:
                break
            q, e, r, f = r + z*q, f + z*e, q, e
        # Coordinates X=S*v/Q, Y=S*(A*v/D-u)*Q. Both basis columns rounded down.
        x, y = S*q >> t, S*e >> (shift-t)
        z, w = S*r >> t, S*f >> (shift-t)
        # Invert the basis on [S,2S] x [L/2,H]. Its determinant is +/- S^2.
        def interval(i, j):
            lo = min(S*j, 2*S*j) - H*(i+1)
            hi = max(S*(j+1), 2*S*(j+1)) - (L//2)*i
            return -(-lo // (S*S)), hi // (S*S)
        al, ah = interval(z, w)
        bl, bh = interval(x, y)
        if f < 0:
            al, ah = -ah, -al
        else:
            bl, bh = -bh, -bl
        err = max(abs(al), abs(ah)) + max(abs(bl), abs(bh))
        # Enclose the product after rounding the three quadratic coefficients.
        tol = err*err
        aa, ab, bb = q*e*S >> shift, (q*f+r*e)*S >> shift, r*f*S >> shift
        for b in range(bl, bh+1):
            start, stop = al, ah
            if x:
                start = max(start, -((b*z + err - S)//x))
                stop = min(stop, (2*S + err - b*z)//x)
            if start > stop:
                continue
            left, right = L-tol-b*b*bb, H+tol-b*b*bb
            mid = ab*b
            for a in range(start, stop+1):
                if left <= a*(a*aa + mid) <= right:
                    v = a*q + b*r
                    u = (A*v - (a*e + b*f)) // D
                    if Q <= v < 2*Q and u >= v+2*k and (u-k)%2 == (v-k)%2 == 1:
                        yield u, v


def check(k, bits):
    count = 0
    for u, v in candidates(k, bits):
        count += 1
        m, n = (u-k-1)//2, (v-k-1)//2
        if prod(range(m+1, m+k+1)) == 4*prod(range(n+1, n+k+1)):
            raise RuntimeError(f"solution: k={k} n={n} m={m}")
    return count


if __name__ == '__main__':
    first, last, odd_bits = map(int, sys.argv[1:])
    if not 2 <= first <= last or odd_bits < 1:
        raise ValueError("expected: first_k last_k odd_bits")
    for k in range(first, last+1):
        bits = odd_bits if k%2 else even_bits(k)
        print(k, bits, check(k, bits), flush=True)
