"""Recount (M,Q) and (M,q) for PairSquare.cpp with three repeated odd primes."""
from array import array
from bisect import bisect_left, bisect_right
from math import isqrt
from pathlib import Path
import sys

LIM = 1820000000
SCALE = 10**8


def groups():
    # Segmented sieve of odds. Keep just the sorted prime lists and one segment.
    root = isqrt(LIM)
    base = []
    for p in range(3, root+1, 2):
        if all(p % u for u in base if u*u <= p):
            base.append(p)
    qsets = [array('I') for _ in range(12)]
    small = []
    width, decade = 2, 10
    for low in range(1, LIM, 8000000):
        count = min(4000000, (LIM-low+1)//2)
        c = bytearray(count)
        for u in base:
            i = max(u*u, (low+u-1)//u*u)
            if i%2 == 0:
                i += u
            t = (i-low)//2
            if t < count:
                c[t::u] = b'\1' * ((count-1-t)//u+1)
        i = -1
        while (i := c.find(b'\0', i+1)) != -1:
            p = low+2*i
            if p in (1, 5):
                continue
            if p < 535000:
                small.append(p)
            if p < 11:
                continue
            if p >= decade:
                decade *= 10
                width += 1
            x = 10*p+2
            t = min(width,(x & -x).bit_length()-1)
            qsets[t].append(p)
    return small,qsets


def choices(primes, j):
    # Rank p_j by p_j^(e_j+4-j) / X_j. All X_j divide SCALE.
    bound = [0, 6*10**10, 67*10**8, 552*10**6][j]
    rows = []
    for p in primes:
        if p >= [0, 1600, 12600, 535000][j]:
            break
        place = 10**len(str(p))
        for e in range(2,41):
            x = place*(10 if e<10 else 100)
            m = p**e
            t = m*p**(4-j)*(SCALE//x)
            if t < bound*SCALE:
                rows.append((t,p,m,x))
    return sorted(rows)


def main():
    if not __debug__ or len(sys.argv)!=2:
        raise SystemExit("Use python3 PairSevenCheck.py pair7.log with assertions enabled.")
    records = {}
    for row in Path(sys.argv[1]).read_text().splitlines():
        if 'p=0 ' in row:
            d = dict(x.split('=') for x in row.split())
            records[int(d['a'])] = int(d['cores']),int(d['heads'])
    small,slots = groups()
    print(len(small),list(map(len,slots)),flush=True)
    first,second,third = (choices(small,j) for j in (1,2,3))
    print(len(first),len(second),len(third),flush=True)
    cores = heads = 0
    for a in range(2,41):
        A = int('2'+str(a))
        for _,p1,m1,x1 in first:
            b1 = m1 << a
            cap2 = (A+1)*10**8*x1*SCALE
            for price2,p2,m2,x2 in second:
                if b1*price2 >= cap2:
                    break
                if p2<=p1:
                    continue
                b2 = b1*m2
                cap3 = (A+1)*10**6*x1*x2*SCALE
                for price3,p3,m3,x3 in third:
                    if b2*price3 >= cap3:
                        break
                    if p3<=p2:
                        continue
                    M = b2*m3
                    Z = x1*x2*x3
                    lo = 1000*A*Z
                    hi = 100000*(A+1)*Z
                    for idx in range(len(str(p3)),11):
                        Q = 10**idx
                        if M*Q<=lo:
                            continue
                        if M*Q>=100*hi:
                            break
                        l = max(Q//10,p3+1,isqrt(lo*Q//M)+1)
                        u = min(Q-1,LIM-1,isqrt((hi*Q-1)//M))
                        if l>u:
                            continue
                        v = slots[min(a,idx+1)]
                        delta = bisect_right(v,u)-bisect_left(v,l)
                        if delta:
                            cores += 1
                            heads += delta
        print(a,cores,heads,flush=True)
        assert (cores,heads)==records[a]


if __name__ == "__main__":
    main()

