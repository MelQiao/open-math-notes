"""Look for a fixed point even when a tabulated integer quotient is composite."""
import csv
from functools import cached_property
from math import gcd, isqrt
from pathlib import Path
import sys
from time import process_time

from gmpy2 import mpz, powmod, primorial, remove

ROOT = Path(__file__).resolve().parent
FULL = sys.argv[1:] == ['--full']
TEN = mpz(10)
SMALL = primorial(997)
nodes = probes = endpoints = max_width = 0


def table():
    def load(name):
        with (ROOT / name).open() as f:
            yield from csv.DictReader(f, delimiter="\t")
    codes = {int(x["m"]):int(x["a"]) for x in load("prefixes.tsv")}
    for x in load("witnesses.tsv"):
        m = int(x["m"])
        yield m, codes[m], int(x["d"]), int(x["divisor"])
    for x in load("extra_prefixes.tsv"):
        yield tuple(int(x[key]) for key in ["m","a","d","divisor"])


class Search:
    def __init__(self, m, a, d, f):
        self.m, self.a, self.D = m,a,d+1
        self.l, self.h = len(str(a)), len(str(m))
        self.size = self.D+self.l
        self.b = m-10
        self.f = 1 if FULL else f or 1
        assert 10*a < self.b <= 100*a and d >= 1
        assert (a*powmod(TEN,self.D,self.b*self.f)+1) % (self.b*self.f) == 0
        self.s = ""

    @cached_property
    def n(self):
        return self.m*((self.a*TEN**self.D+1)//self.b)

    def read(self, width):
        if len(self.s)>=width:
            return
        # floor(n / 10^(size-t)), without writing the entire integer.
        t = max(width,self.l,64)
        if FULL or t+self.h>self.size:
            self.s = self.n.digits()
            assert len(self.s)==self.size
        else:
            self.s = ((self.m*self.a*TEN**(t-self.l))//self.b).digits()
            assert len(self.s)==t

    def check(self, pos=0, product=1, previous=2):
        global nodes, probes, endpoints, max_width
        nodes += 1
        if pos==self.size:
            return product==self.n
        if self.size-pos<2:
            return False
        self.read(pos+1)
        if self.s[pos]=='0':
            return False
        # One final prime followed by the exponent 1.
        t = self.size-pos-1
        if product>10 and product!=self.m:
            u = min(t,self.D-1)
            delta = abs(product-self.m)
            if delta.bit_length()>3*u and delta%TEN**u==0:
                endpoints += 1
                v,r = divmod(self.n,product)
                self.read(self.size)
                if not r and v>previous and self.s[pos:]==v.digits()+"1":
                    return True

        # The other branches leave at least two characters after the prime.
        w = self.h+(self.l if FULL else max(0,self.l-pos))
        cap = 2*self.l+w+2+isqrt(2*w*self.D)
        last = min(self.size-pos-2,cap+2*w+6 if FULL else cap)
        for factor in (self.m,self.m*self.f):
            leftover = factor//gcd(factor,product)
            if leftover>1:
                last = min(last,len(str(leftover)))
                break
        if last<=0:
            return False
        self.read(pos+last+1)
        for k in range(1,last+1):
            if self.s[pos+k-1] not in "1379" or self.s[pos+k]=="0":
                continue
            if k>self.h and not FULL:
                j,r = divmod(self.D,k)
                if k>self.l+w*j+r+1 or r>self.l+w*(j+1)+1:
                    continue
            p = mpz(self.s[pos:pos+k])
            if p<=previous or (p>997 and gcd(p,SMALL)>1):
                continue
            probes += 1
            max_width = max(max_width,k)
            # A necessary condition. Composite p may survive.
            if self.m%p and (self.a*powmod(TEN,self.D,p)+1)%p:
                continue
            residue = (self.a*powmod(TEN,self.D,self.b*p)+1)//self.b % p
            if (self.m*residue)%p:
                continue
            if gcd(p,residue)==1:
                e = remove(mpz(self.m),p)[1]
            else:
                e = remove(self.n,p)[1]
            assert e>0
            end = pos+k+len(str(e))
            if end>self.size:
                continue
            self.read(end)
            if self.s[pos+k:end]!=str(e):
                continue
            if self.check(end,product*p**e,p):
                return True
        return False


def main():
    if not __debug__ or (len(sys.argv)>1 and not FULL):
        raise SystemExit("Use python3 OtherReadings.py [--full] with assertions enabled.")
    start = process_time()
    todo = list(table())
    assert len(todo)==len({(m,d) for m,a,d,f in todo})==7060
    hits = 0
    for i,line in enumerate(sorted(todo,key=lambda row:row[2]),1):
        if Search(*line).check():
            hits += 1
            print("Possible alternative",*line,flush=True)
        if i%500==0 or i==len(todo):
            print(i,nodes,probes,endpoints,max_width,hits,round(process_time()-start,2),flush=True)
    assert not hits


if __name__=="__main__":
    main()

