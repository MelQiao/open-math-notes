// Certified continued-fraction prefixes for deep.cpp and even.cpp.
#pragma once
#include <utility>
#include "sieve.hpp"
#include <vector>
using std::vector;

// Approximate with doubling precision. The two final powers certify the result.
Z tall_root(long k, long end) {
    long s = 128;
    Z a = root(k,s);
    while (s < end) {
        long h = min(end, 2*s-16);
        a <<= h-s;
        Z target = Z(4) << h;
        Z p = power(a,k,h,false);
        Z diff=(a*(target-p)) >> (h+2);
        mpz_fdiv_q_ui(diff.get_mpz_t(),diff.get_mpz_t(),k);
        a+=diff+1;
        s = h;
    }
    Z d = Z(1) << s;
    if (power((a-2) << 32, k, s+32, true) > (d << 34) ||
        power(a << 32, k, s+32, false) < (d << 34))
        throw std::runtime_error("unverified root");
    return a;
}

struct Matrix {
    Z a,b,c,d;
    Matrix operator*(const Matrix& n) const {
        return {a*n.a+b*n.c, a*n.b+b*n.d, c*n.a+d*n.c, c*n.b+d*n.d};
    }
};

// First try quotients on short leading words. Check the final remainders
// against the full inputs, so no accuracy hypothesis on the guess is needed.
template<class Sink>
Matrix prefix(const Z& x0, const Z& y0, long goal, Sink& quot) {
    long top=bits(x0);
    long shift=max(0L,top-2*goal-64);
    Z x=x0>>shift, y=y0>>shift;
    if (!(x>y && y>0)) throw std::runtime_error("invalid prefix");
    if (goal<=256) {
        Matrix m{1,0,0,1};
        long stop=top-shift-goal;
        Z t,r;
        while (y>0 && bits(y)>stop) {
            mpz_fdiv_qr(t.get_mpz_t(),r.get_mpz_t(),x.get_mpz_t(),y.get_mpz_t());
            if(t<1 || t>=(1L<<38)) throw std::runtime_error("quotient out of range");
            long a=t.get_si();
            quot.push_back(a);
            m.a-=a*m.c; m.b-=a*m.d;
            m.a.swap(m.c); m.b.swap(m.d);
            x.swap(y); y.swap(r);
        }
        return m;
    }
    Matrix l=prefix(x,y,goal/2,quot);
    Z X=l.a*x+l.b*y, Y=l.c*x+l.d*y;
    if (!(X>Y && Y>0)) throw std::runtime_error("invalid midpoint");
    long left=goal-bits(x)+bits(X);
    if (left<1 || left>=goal) throw std::runtime_error("no progress");
    Matrix r=prefix(X,Y,left,quot);
    return r*l;
}

constexpr long Z0=1L<<60;
long reciprocal(long a, long z) {
    return (Int(Z0)*Z0)/(Int(a)*Z0+z);
}

struct Batch {
    Z target;
    vector<long> q, tail;
    long final_bits;
};

Batch batch(long k, long bound) {
    long shift=2*bound+64;
    Z d=Z(1)<<shift, a0=tall_root(k,shift), e=a0-d;
    // Use the leading 128 fractional bits to approximate the target.
    Z t=a0>>(shift-128), p=Z(1)<<128;
    Z c=Z(Z0)*(k*k-1)*(t*t-p*p)/(6*t*p);
    vector<long> q;
    q.reserve(bound*3/4);
    Matrix mat=prefix(d,e,bound+64,q);
    Z f1=mat.a*d+mat.b*e, e1=mat.c*d+mat.d*e;
    if (!(f1>e1 && e1>0 && bits(mat.d)>bound)) throw std::runtime_error("invalid batch");
    Z last=(e1<<60)/f1;
    long y=last.get_si();
    // The future tail is evaluated backwards, the previous denominators forwards.
    vector<long> tail(q.size());
    for (long i=long(q.size())-1;i>=0;--i) {
        tail[i]=y;
        y=reciprocal(q[i],y);
    }
    return {std::move(c),std::move(q),std::move(tail),bits(mat.d)};
}
