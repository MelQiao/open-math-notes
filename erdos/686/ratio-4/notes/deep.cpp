// Long exact continued-fraction prefixes. See deep.md for the cutoff and proof.
#include "cf.hpp"

void high(long k, long bound) {
    auto [c,q,tail,last_bits]=batch(k,bound);
    Z cs=c>>14;
    if (cs<=0 || cs>=(Z(1)<<62)) throw std::runtime_error("invalid target");
    long scaled=cs.get_si();
    long x=0,sign=1,s=1;
    while (s*s<k) ++s;
    // Only search v >= 2^39 here. The small range is checked by blocks.cpp.
    constexpr long cap=1L<<40;
    long v=s,old=0, largest=0;
    for (size_t i=0;i<q.size();++i) {
        long A=q[i];
        largest=max(largest,A);
        long next=min<Int>(cap,Int(v)*A+old);
        if (next>cap/2) {
            Int X=x>>14,Y=tail[i]>>14;
            Int V=max(cap/2,v);
            Int err=(Int(2)*k*k*k*S+V*V-1)/(V*V);
            Int T=(A+2)*(err+40*s*s);
            Int lin=X-Y-Int(A)*S, pair=A*X+X*Y/S;
            Int C=sign*(Int(A)*scaled+Int(scaled)*(X+Y)/S);
            long first=sign==1?-s:1;
            for(long b=first;b<=(sign==1?s:2*s);++b) {
                scan(b*lin,-b*b*pair-C,T,2*s*(A+4),[&](long a) {
                    std::cerr<<k<<" candidate "<<i<<' '<<A<<' '<<a<<' '<<b<<' '<<v<<std::endl;
                    throw std::runtime_error("possible solution");
                });
            }
        }
        x=reciprocal(A,x);
        old=v; v=next; sign=-sign;
    }
    std::cout<<k<<' '<<bound<<' '<<q.size()<<' '<<last_bits<<' '<<largest<<std::endl;
}
int main(int argc,char** argv){
    if(argc!=5) throw std::runtime_error("usage: deep first last step bits");
    long first=std::stol(argv[1]),last=std::stol(argv[2]),step=std::stol(argv[3]),bound=std::stol(argv[4]);
    if(first<3 || last>4096 || first>last || step<1 || step>4096 || bound<256 || bound>(1L<<29)) throw std::runtime_error("out of range");
    for(long k=first;k<=last;k+=step) high(k,bound);
}
