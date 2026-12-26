// Sieve v >= 2^64 for even k. See even.md and wide.md.
#include "cf.hpp"

// A cheap integer proof that the roots are between consecutive integers.
// The larger polynomial is always checked if this test is inconclusive.
bool empty_gap(long lin,long pair,long C,long T,long b,long limit) {
    constexpr long scale=1L<<29;
    long B=b*lin, G=-b*b*pair-C;
    double center=-double(B)/(2*scale);
    double r=std::sqrt(max(0.,center*center-double(G)/scale));
    if(!(std::abs(center)+r<limit-1)) return false;
    auto f=[&](long i) { return (i*scale+B)*i+G; };
    long h=long(std::ceil(center+r));
    if(f(h)<=T || f(h-1)>=-T) return false;
    long l=long(std::floor(center-r));
    return f(l)>T && f(l+1)<-T;
}

void high(long k, long bound) {
    auto [c,q,tail,last_bits]=batch(k,bound);
    const Z& target=c;
    Z cs=c>>14;
    if (cs<=0 || cs>=(Z(1)<<62)) throw std::runtime_error("invalid target");
    long scaled=cs.get_si();
    long x=0,sign=1,s=1;
    while(Int(s)*s*S<=scaled+4) ++s;
    if(s<4 || s>256 || Int(s-2)*(s-2)*S>scaled-4)
        throw std::runtime_error("unverified scale");
    // Track p-q mod 2 for the current and preceding convergent.
    long parity=0,previous=1,largest=0,tests=0;
    for (size_t i=0;i<q.size();++i) {
        long A=q[i];
        largest=max(largest,A);
        long y=tail[i];
        Int X=x>>14,Y=y>>14;
        Int T=Int(A+2)*(40*s*s+1);
        Int lin=X-Y-Int(A)*S, pair=A*X+X*Y/S;
        Int C=sign*(Int(A)*scaled+Int(scaled)*(X+Y)/S);
        // d = A+x+y, determine upper and lower bounds with denominator 256.
        long low=A*256+(x>>52)+(y>>52)-1,hi=low+4;
        long last=sign>0 ? s-(s-4)*256/hi : min(2*s,s+s*256/low);
        // (a,b) and (-a,-b) give the same value and the same parity.
        long first=0;
        if(sign<0) {
            long t=4*(s-2)*(s-2)*256/hi;
            first=long(std::sqrt(double(t)));
            if(first*first>t) throw std::runtime_error("sqrt out of bounds");
        }
        // u and v odd force the parity of b and a.
        if((first&1)!=parity) ++first;
        long limit=2*s*(A+4);
        long lin0=0,pair0=0,C0=0,T0=0;
        if (A<=64) {
            lin0=lin>>17; pair0=pair>>17; C0=C>>17;
            T0=(T>>17)+2*s*limit+4*s*s+2;
        }
        for(long b=first;b<=last;b+=2) {
            if (A<=64 && empty_gap(lin0,pair0,C0,T0,b,limit)) continue;
            scan(b*lin,-b*b*pair-C,T,limit,[&](long a) {
                if ((a&1)!=previous) return;
                // Recheck the rare survivors with the full 60-bit values.
                ++tests;
                Z den=Z(A)*Z0+x+y;
                Z err=(Z(a)*Z0+Z(b)*x)*(Z(a)*Z0-Z(b)*(den-x))-sign*target*den;
                if(abs(err)>(48*s*s+4)*den) return;
                std::cerr<<k<<" candidate "<<i<<' '<<A<<' '<<a<<' '<<b<<std::endl;
                throw std::runtime_error("possible solution");
            });
        }
        long next=(parity*A+previous)&1;
        previous=parity; parity=next;
        x=reciprocal(A,x);
        sign=-sign;
    }
    std::cout<<k<<' '<<bound<<' '<<q.size()<<' '<<last_bits<<' '<<largest<<' '<<tests<<std::endl;
}

long upper(long k) {
    Z fact;
    mpz_fac_ui(fact.get_mpz_t(),k-1);
    if(k%4==0) return (k/2+4+2*bits(k)+bits(fact)+3)/4;
    return k+2+(bits(fact)+1)/2;
}

int main(int argc,char** argv) {
    if(argc!=3) throw std::runtime_error("usage: even first last");
    long first=std::stol(argv[1]),last=std::stol(argv[2]);
    if(first<64 || last>131072 || first>last || first%2 || last%2) throw std::runtime_error("out of range");
    for(long k=first;k<=last;k+=2) high(k,upper(k));
}
