"""Independent orbit, period, score and integer-bound checks for DigitWalk.cpp."""
from collections import Counter
from fractions import Fraction
from math import gcd, isqrt
import sys

PRIMES = [p for p in range(2, 2000) if all(p % t for t in range(2, isqrt(p)+1))]


def check(orbit, b, cycles, rate, constant, cut=0):
    f = len(orbit)
    period = cycles * f
    assert 2 <= constant <= 49 and 2000 <= rate <= 7300
    digit = [10*x//b for x in orbit]
    starts = sorted((orbit[s], s) for s in range(f)
                    if digit[s] and digit[s-1] == 1 and digit[(s-2)%f] in (1,3,7,9))
    primes = []
    if cycles != 1:
        limit = 2000 if cycles >= 10000 else 100
        primes = [p for p in PRIMES if p < limit and pow(10,period,b*p) == 1]
    cap = 1
    widths = [[] for _ in range(f)]
    for s,(u,i) in enumerate(starts):
        for t,(_,j) in enumerate(starts):
            v = orbit[j-1]
            if gcd(u,v)!=1 or u*v<=cut:
                continue
            cap = max(cap,u*v)
            k = (j-i-1)%f or f
            forbidden = None
            if primes:
                forbidden = bytearray(cycles)
                for p in primes:
                    # The decimal value P evolves by P -> 10^f P + appended word.
                    z = (u*pow(10,k,p*b)-v)//b % p
                    assert (u*pow(10,k,b)-v)%b == 0
                    g = pow(10,f,p)
                    a = v*((pow(10,f,p*b)-1)//b) % p
                    y = z
                    for step in range(1,p+1):
                        y = (g*y+a)%p
                        if y==z:
                            break
                    assert y==z and cycles%step==0
                    for r in range(step):
                        if y==0:
                            forbidden[r::step] = bytes([1])*(cycles//step)
                        y = (g*y+a)%p
            widths[k-1].append((s,t,forbidden))

    # Debt is carried from one nonempty width to the next.
    chunks = [(k,edges) for k,edges in enumerate(widths,1) if edges]
    score = [0]*len(starts)
    for _ in range(50):
        before = score.copy()
        last = 0
        for j in range(cycles):
            for k,edges in chunks:
                i = j*f+k
                last = i
                for s,t,bad in edges:
                    if bad and bad[j]:
                        continue
                    reward = max(0,score[s]-1000*i)+rate
                    assert reward <= (constant-2)*rate
                    score[t] = max(score[t],reward+1000*i)
        assert last<=period
        score = [max(0,x-1000*period) for x in score]
        if score == before:
            return cap
    raise AssertionError("No invariant found")


def certify():
    count = Counter()
    parts = [(0,2700),(139867,3050),(162127,4800),(164749,7300)]
    limits = [5146,5210,5217,5657]
    reader = iter(sys.stdin)
    total = 0
    for b in range(2,10000):
        if gcd(b,10)>1:
            continue
        seen = bytearray(b)
        for w in range(1,b):
            if seen[w] or gcd(b,w)!=1:
                continue
            orbit = []
            x = w
            while not seen[x]:
                seen[x] = 1
                orbit.append(x)
                x = 10*x%b
            assert x==w
            total += 1
            if (b,w)==(3333,371):
                assert orbit==[371,377,437,1037]
                top = 0
                cost = Fraction(0)
                for j,(cut,rate) in enumerate(parts):
                    name,u,v,c = next(reader).split()
                    assert name=="part" and (int(u),int(v))==(cut,rate)
                    cap = check(orbit,b,55440 if j else 360360,rate,int(c),cut)
                    boundary = parts[j+1][0] if j<3 else cap
                    assert boundary**1000<=10**limits[j]
                    cost += Fraction(limits[j]-top,2*rate)
                    top = limits[j]
                assert cost < Fraction(995,1000)
                print("Layered bound",cost,flush=True)
                continue
            name,*args = next(reader).split()
            u,y,f,special,cap,cycles,rate,c = map(int,args)
            assert name=="row" and (b,w,len(orbit),int(b-1 in orbit))==(u,y,f,special)
            assert cycles in (1,60,2520,27720)
            assert check(orbit,b,cycles,rate,c)==cap
            if special or rate==4000:
                assert rate==(6000 if special else 4000)
                assert cap<=20000000 and 20000000**100 < 10**732
            else:
                assert 2000<=rate<=4000 and cap**1000<=10**(2*rate-60)
            count[cycles]+=1
    assert not any(row.strip() for row in reader)
    assert total==86146
    print("Certified",total,"orbits",count)


def encode(n):
    a = ""
    for p in range(2,n+1):
        if n==1:
            break
        if n%p==0:
            e = 0
            while n%p==0:
                n//=p
                e+=1
            a += str(p)+str(e)
    return int(a)


def prefixes():
    hits = []
    for b in range(1,10000):
        if gcd(b,10)!=1:
            continue
        a = encode(b+10)
        if not 10*a<b<=100*a:
            continue
        z = 10*a%b
        for d in range(1,b+1):
            z = z*10%b
            if z==b-1:
                hits.append((b+10,a,d))
                break
    assert hits==[(2187,37,666),(2401,74,136)]
    print("Prefixes",hits,flush=True)


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    prefixes()
    certify()

