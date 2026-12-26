"""Check all surviving slope fibres and their divisor relations. See slopes.md."""
import sys
from math import gcd, isqrt
from flint import fmpq as Q, fmpq_poly
from grid7 import equation, expansion, grid, require


def quintic(x,y):
    return (-12*x**5-12*x**4*y+2*x**3*y**2+4*x**2*y**3+2*x*y**4+y**5
            +60*x**3+48*x**2*y-16*x*y**2-17*y**3-48*x-12*y)


def check():
    slopes = [tuple(map(int,line.split())) for line in sys.stdin]
    require(len(set(slopes)) == len(slopes) == 18, "slope count")
    expected = {(Q(x*x),Q(y,x)) for x,y in grid if x} | {(Q(0),Q(4))}
    extra = {(Q(2),Q(-2)),(Q(9,11),Q(-2)),(Q(1,3),Q(4)),(Q(7,13),Q(4)),
             (Q(64,25),Q(-13,8)),(Q(256,9),Q(19,16))}
    expected |= extra
    t = fmpq_poly([0,1])
    for a,b in slopes:
        require(0 < b <= 100000 and abs(a) <= 100000 and gcd(a,b)==1, "height", a,b)
        v = Q(a,b)
        f = equation(t,v)
        roots = sorted(u for u,w in expected if w==v)
        require(f.degree()==3 and roots, "fibre", v)
        for u in roots:
            f,r = divmod(f,t-u)
            require(not r, "missing root", v,u)
        if f.degree()==2:
            d = f[1]**2-4*f[0]*f[2]
            n = int(d.p)*int(d.q)
            require(n < 0 or isqrt(n)**2 != n, "rational residual root", v)
        else:
            require(f.degree()==0, "unexpected residual", v)
        print(v, roots)
    require({Q(a,b) for a,b in slopes} == {w for u,w in expected}, "omitted slope")
    squares = set()
    for u,v in extra:
        x = Q(isqrt(int(u.p)),isqrt(int(u.q)))
        if x*x == u:
            squares.add((x,x*v))
    require(squares == {(Q(8,5),Q(-13,5)),(Q(16,3),Q(19,3))}, "lifts")
    for x,y in squares:
        s = int(y-x if y>0 else y+x)
        require(abs(s)==1 and y==s*(x+1), "line", x,y)
        require(sum(-3 <= s*(i+1) <= 3 for i in range(-3,4))==6, "grid line")
    for sign,u in [(1,Q(1,3)),(-1,Q(7,13))]:
        require(u*(1+4*sign+16)==7 and (u,Q(4)) in extra, "conic", u)
        require(sum(i*i+sign*i*j+j*j==7 for i,j in grid)==6, "grid conic")
    orders = []
    for i,j in grid:
        f,_ = expansion(i,j,3,quintic)
        require(f, "order", i,j)
        orders.append(next(r for r in range(4) if f[r]))
    require(orders[0]==1 and 2*sum(orders)-1==33, "grid multiplicity", orders)
    # Substitute y=-2x, then reduce modulo x^2-2.
    require(not quintic(t,-2*t) % (t*t-2), "quintic zero")
    print("Orders", orders)
    print("D", len(expected)+3, "C", 49+2*len(squares))


if __name__ == "__main__":
    check()
