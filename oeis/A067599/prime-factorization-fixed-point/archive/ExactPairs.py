"""Pairwise gcd of 7060 integer quotients via small multiples of the gcd."""
import csv
from itertools import combinations
from pathlib import Path
from time import process_time
import sys

from gmpy2 import gcd, mpz, powmod, remove

ROOT = Path(__file__).resolve().parent
TEN = mpz(10)


def rows(name):
    with (ROOT / name).open() as file:
        yield from csv.DictReader(file, delimiter="\t")


def entries():
    codes = {int(x["m"]): int(x["a"]) for x in rows("prefixes.tsv")}
    line = [(int(x["m"]), int(x["d"])) for x in rows("witnesses.tsv")]
    for x in rows("extra_prefixes.tsv"):
        m = int(x["m"])
        assert m not in codes
        codes[m] = int(x["a"])
        line.append((m, int(x["d"])))
    assert len(line) == len(set(line)) == 7060
    answer = []
    for m, d in sorted(line, key=lambda md:md[1]):
        A, D, b = mpz(codes[m]), d+1, m-10
        assert 1 < D <= 1000001 and A > 0 and b > 1
        assert (A*powmod(TEN, D, b)+1) % b == 0
        answer.append((A, D, b, len(str(A))))
    return answer


def pair(left, right):
    A, D, b, a = left
    C, E, c, z = right
    assert D <= E
    # Euclid, keeping x = rD - sE and y = uD - vE of opposite sign.
    x, r, s, y, u, v = -E, 0, 1, D, 1, 0
    while abs(y) > max(a*u, z*v):
        k = abs(x)//abs(y)
        x, r, s, y, u, v = y, u, v, x+k*y, r+k*u, s+k*v
    assert x == r*D-s*E and y == u*D-v*E

    def difference(t, i, j):
        f, g = A**i, C**j
        if t > 0:
            f *= TEN**t
        elif t < 0:
            g *= TEN**(-t)
        return abs(f+g if (i-j)%2 else f-g)

    # Each difference is a multiple of the desired gcd.
    size1 = max(a*r+max(x, 0), z*s+max(-x, 0))
    size2 = max(a*u+max(y, 0), z*v+max(-y, 0))
    if size1 > 4*size2:
        g = difference(y,u,v)
    elif size2 > 4*size1:
        g = difference(x,r,s)
    else:
        g = gcd(difference(x,r,s),difference(y,u,v))
    assert g > 0
    factor = gcd(g,10*A*C)
    while factor != 1:
        g = remove(g,factor)[0]
        factor = gcd(g,factor)
    if g > 1:
        g = gcd(g, (A*powmod(TEN,D,b*g)+1)//b)
    if g > 1:
        g = gcd(g, (C*powmod(TEN,E,c*g)+1)//c)
    return g


def direct(data):
    # Compare with ordinary gcd of the entire numbers on a short prefix and a spread.
    for part in ([x for x in data if x[1] <= 20001], data[::413]):
        full = [(A*TEN**D+1)//b for A,D,b,_ in part]
        for i,j in combinations(range(len(part)),2):
            assert pair(part[i],part[j]) == gcd(full[i],full[j])
        print("Direct comparison passed", len(part), flush=True)


def main():
    if not __debug__:
        raise SystemExit("Run with assertions.")
    data = entries()
    if sys.argv[1:] == ["check"]:
        direct(data)
        return
    index, count = (0,1) if len(sys.argv)==1 else map(int,sys.argv[1:])
    assert 0 <= index < count
    total = nontrivial = 0
    best = (0,)
    used = set()
    values = set()
    start = process_time()
    for i in range(index,len(data)-1,count):
        x = data[i]
        for y in data[i+1:]:
            g = pair(x,y)
            total += 1
            if g>1:
                nontrivial += 1
                used.update((x, y))
                values.add(int(g))
                if g>best[0]:
                    best = (g,x[2]+10,x[1]-1,y[2]+10,y[1]-1)
                    print("Record", *best, flush=True)
            if total%200000 == 0:
                print(index, total, nontrivial, round(process_time()-start,3), file=sys.stderr,flush=True)
    primes = set()
    for f in values:
        t = 2
        while t*t <= f:
            if f%t == 0:
                primes.add(t)
            while f%t == 0:
                f //= t
            t += 1
        if f>1:
            primes.add(f)
    print("Result", index, count, total, nontrivial, *best)
    print("Touched", len(used), "distinct gcd above 1", len(values), "shared primes", len(primes))
    print("Primes", *sorted(primes))


if __name__ == "__main__":
    main()

