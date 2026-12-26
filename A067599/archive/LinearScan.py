"""Exclude the exceptional four-prime tail for a bounded number of singletons."""
from collections import defaultdict, Counter
from functools import lru_cache
from math import isqrt

K = 76
LIMIT = 10000
BITS = 32
MAXEXP = 26 + 7*(K + 4)
assert LIMIT**43 > 25000 * 10**(2*K + 11)
primes = [p for p in range(3, LIMIT, 2) if p != 5 and
          all(p % d for d in range(3, isqrt(p)+1, 2))]

def cost(n,w):
    # Floor of BITS * log2(n / 10**w), via a shift that handles weights >= 1/100.
    x = ((128*n)**BITS // 10**(w*BITS))
    assert x > 0
    return x.bit_length() - 1 - 7*BITS

cap = cost(10**8,0)
bound = [[0]*(K+1)]
for p in primes:
    w = len(str(p))+1
    a = min(cost(p*p,w),0)
    b = cost(p,w)
    prev = bound[-1]
    bound.append([a + prev[0]] + [min(prev[j]+a,prev[j-1]+b) for j in range(1,K+1)])

# The minimum total cost for e >= 84 already exceeds the cap. Similarly
# at e=44 with at most 58 singletons. Each continuation needs a nonempty
# prefix as long as fewer than 59 singletons have been used.
for i,p in enumerate(primes):
    w = len(str(p))+2
    assert cost(p**84,w)+bound[i][K] > cap
    assert cost(p**44,w)+bound[i][58] > cap

# Precompute the only possible preceding blocks, grouped by width and residue.
blocks = []
for i,p in enumerate(primes):
    for f in range(1,MAXEXP+1):
        digit = int(str(p)+str(f))
        j = len(str(digit))
        c = cost(p**f,j)
        if c+bound[i][K] <= cap:
            blocks.append((i,f==1,c,j,digit))
        elif p>=11 or f+2<10**len(str(f)):
            break

@lru_cache(None)
def buckets(u):
    tab = defaultdict(list)
    for i,b,c,j,digit in blocks:
        if b <= u:
            tab[j,digit%(1<<j)].append((c+bound[i][u-b],i,b,c,digit))
    for row in tab.values():
        row.sort()
    return tab

@lru_cache(None)
def inverse(w):
    return pow(5**w,-1,128)

checked = Counter()
def attempt(i,u,c,w,s):
    # Any first 24 singletons still leave a nonempty prefix.
    assert K-u < 24 and c > cap
    checked[K-u] += 1
    assert not s%(1<<w)
    r = (- (s >> w)*inverse(w))%128
    d = buckets(u)
    for j in range(2,8):
        for inc,k,b,y,a in d.get((j,r%(1<<j)),()):
            if c+inc > cap: break
            if k < i:
                attempt(k,u-b,c+y,w+j,s+10**w*a)

for i,p in enumerate(primes):
    w = len(str(p))+2
    c = cost(p**44,w)
    s = p*100+44
    if c+bound[i][K] <= cap and not s%(1<<w):
        attempt(i,K,c,w,s)
        print('p',p,'checked',sum(checked.values()),flush=True)
print(sum(checked.values()),max(checked),checked)
