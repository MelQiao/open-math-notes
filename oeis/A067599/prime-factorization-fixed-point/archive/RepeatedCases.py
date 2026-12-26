from random import Random
from sympy import primerange
import sys
from collections import Counter
primes=list(primerange(11,1000000))
r=Random(67599)
found=set()
stats=Counter()
exp=open("rep_control.expected","w")
for nn in range(20000):
    a=r.choice([1,1,1,1,1,1,2,3,4,10])
    b=r.choice([2,2,2,2,2,3,4,5,10])
    n=r.choice([2,2,2,2,3,4])
    if n==2 and a==1 and b==2:
        mx=r.choice([1200,9000,52000,69000])
        i=r.randrange(mx)
        j=r.randrange(i+1,min(i+mx//2,len(primes)))
        ps=[primes[i],primes[j]]
    else:
        k=r.choice([5,12,30,60,100,200,800])
        ps=sorted(r.sample(primes[:k],n))
    es=[1]*(n-2)+[a,b]
    prod=1
    for p,e in zip(ps,es):prod*=p**e
    if prod>=10**25:continue
    tail=''.join(f'{p}{e}'for p,e in zip(ps,es))
    z=len(tail); d=10**z
    if z>15: continue
    A=(int(tail)*pow(prod,-1,d))%d
    while A*prod<10**27 and A+10**z<10**15 and r.randrange(3)==1:A+=d
    B=A*prod//d
    if not B or max(A,B)>10**18 or A*prod>=10**28:continue
    assert A*prod==B*d+int(tail)
    key=(n,b,ps[-1],A,B,z)
    if key in found:continue
    if n>2 and max(ps)>150:continue
    found.add(key)
    stats['n'+str(n)]+=1
    stats['a'+str(a)]+=1
    stats['b'+str(b)]+=1
    stats['lo'if 16*A<d else'hi']+=1
    stats['full28'if A*prod>=10**27 else'shorter']+=1
    print(*key)
    print(f"FOUND n={A*prod} k=6 p={ps[-1]} b={b}",file=exp)
print(len(found),stats,file=sys.stderr)
