// Long prefix check for the reduced center ratio, with g > 2^20 from odd.py.
#include "cf.hpp"

struct Summary {
    long count=0, largest=0;
    void push_back(long a) {
        ++count;
        largest=max(largest,a);
    }
};

int main(int argc,char** argv) {
    if (argc!=3) throw std::runtime_error("usage: centers odd_length bits");
    long k=std::stol(argv[1]),t=std::stol(argv[2]);
    if (k<7 || k>63 || k%2==0 || t<256 || t>(1L<<30))
        throw std::runtime_error("out of range");
    long s=2*t+64;
    Z e=tall_root(k,s);
    Z d=Z(1)<<s;
    e-=d;
    Summary q;
    Matrix m=prefix(d,e,t,q);
    Z f=m.a*d+m.b*e, r=m.c*d+m.d*e;
    if (!(f>r && r>0 && bits(m.d)>t-20 && (q.largest+2)*(k+1)<(1L<<40)))
        throw std::runtime_error("unverified bound");
    std::cout<<k<<' '<<t<<' '<<q.count<<' '<<bits(m.d)<<' '<<q.largest<<std::endl;
}
