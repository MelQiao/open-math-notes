from array import array
from bisect import bisect_left,bisect_right
from math import isqrt
U=250000000
c=bytearray(U//2)
for p in range(3,isqrt(U)+1,2):
 if c[p//2]==0:
    n=p*p//2
    c[n::p]=bytes([1])*((len(c)-1-n)//p+1)
slots=[array('I') for _ in range(11)]
small=[]
i=1
while (i:=c.find(b'\0',i))!=-1:
 p=2*i+1
 if p<=142000 and p!=5:small.append(p)
 i+=1
 if p<11:continue
 x=10*p+2
 t=min((x&-x).bit_length()-1,len(str(p))+1)
 slots[t].append(p)
print(len(small),list(map(len,slots)),flush=True)
def scale(x):return 10**len(str(x))
rp=[]
for r in small[1:]:
 for f in range(2,41):
    X=scale(r)*scale(f)
    m=r**f
    T=m*r*(10**8//X)
    if T<10**16:rp.append((T,r,m,X))
rp.sort()
pows=[]
for p in small:
 if p>=4000:break
 for e in range(2,41):
    X=scale(p)*scale(e)
    m=p**e
    if m*p*p<6*10**8*X:pows.append((p,m,X))
print(len(rp),len(pows),flush=True)
cores=heads=0
records={}
for row in open('pair6.log'):
 if 'p=0 ' in row:
    d=dict(x.split('=') for x in row.split())
    records[int(d['a'])]=(int(d['cores']),int(d['heads']))
for a in range(2,41):
 A=int('2'+str(a))
 for p,power,x in pows:
    price=power<<a
    rem=10**14*(A+1)*x
    for k,r,m,X in rp:
        if k*price>=rem:break
        if r<=p:continue
        M=price*m
        lo=1000*A*x*X
        hi=100000*(A+1)*x*X
        for idx in range(len(str(r)),10):
            Q=10**idx
            if M*Q<=lo or M*Q>=100*hi:continue
            l=max(Q//10,r+1,isqrt(lo*Q//M)+1)
            u=min(Q-1,U-1,isqrt((hi*Q-1)//M))
            if l>u:continue
            v=slots[min(a,idx+1)]
            delta=bisect_right(v,u)-bisect_left(v,l)
            if delta:
                cores+=1
                heads+=delta
 print(a,cores,heads,flush=True)
 assert records[a]==(cores,heads)

