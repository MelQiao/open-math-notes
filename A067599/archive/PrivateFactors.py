"""Recompute statistics and test for odd prime valuations unique to each quotient."""
from collections import Counter
from itertools import combinations
from math import gcd, isqrt
import sys

from ExactPairs import entries


def prime(n):
    return n>1 and all(n%j for j in range(2,isqrt(n)+1))


def divisible(a,d,b,g):
    return (a*pow(10,d,b*g)+1)%(b*g)==0


def main():
    if not __debug__:
        raise SystemExit("Run with assertions.")
    result, shared = [], []
    for line in sys.stdin:
        if line.startswith("Primes "):
            shared = list(map(int,line.split()[1:]))
        if line.startswith("Result "):
            result = list(map(int,line.split()[1:]))
    assert result[:5]==[0,1,24918270,1668676,116808541]
    assert all(prime(p) for p in shared) and shared==sorted(set(shared))
    print("Shared primes", len(shared), shared[-1], flush=True)
    counts = Counter()
    small = [p for p in range(3,500) if prime(p)]
    largest = 0
    limit = 1
    support = []
    for a,d,b,_ in entries():
        a,d,b = int(a),int(d),int(b)
        h = 1
        for p in shared:
            if not divisible(a,d,b,p):
                continue
            counts[p] += 1
            power = p
            while divisible(a,d,b,power*p):
                power *= p
            h *= power
        assert divisible(a,d,b,h)
        assert h<10**min(100,d-2)
        support.append(h)
        # If (a*10^d+1)/(b*h) is a nonsquare modulo an odd prime, it is not a square.
        for p in small:
            res = (a*pow(10,d,b*h*p)+1)//(b*h)
            if pow(res,(p-1)//2,p)==p-1:
                largest = max(largest,p)
                break
        else:
            raise ValueError((b+10,d-1,h))
        limit=max(limit,h)
    assert sorted(counts)==shared and min(counts.values())>=2
    print("Largest supported part",limit,"largest test modulus",largest,flush=True)
    pairs = Counter()
    multiplicity = Counter(support)
    for a,num in multiplicity.items():
        pairs[a] += num*(num-1)//2
    for a,b in combinations(multiplicity,2):
        pairs[gcd(a,b)] += multiplicity[a]*multiplicity[b]
    pairs = +pairs
    assert sum(pairs.values())==result[2] and max(pairs)==result[4]
    assert sum(pairs.values())-pairs[1]==result[3]
    print("Touched",len(support)-multiplicity[1],"distinct gcd above 1",len(pairs)-1)
    print("Pairs attaining maximum",pairs[max(pairs)])
    print("Most frequent primes",counts.most_common(5))
    # Reconstruct both large quotients in full at the maximum.
    from gmpy2 import gcd as full_gcd, mpz
    data = {(int(b)+10,d-1):(a,b) for a,d,b,_ in entries()}
    def full(m,d):
        a,b = data[m,d]
        return (a*mpz(10)**(d+1)+1)//b
    assert full_gcd(full(*result[5:7]),full(*result[7:9]))==result[4]
    print("Verified full gcd on the record pair")


if __name__=="__main__":
    main()

