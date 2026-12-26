// All lengths, n < 2^72 or 2^72 <= n < 2^86. See short.md and projection.md.
#include "sieve.hpp"
#include <array>

#ifdef FOUR_86
constexpr int shift=232;
constexpr long last_k=138694916,max_scale=8192;
const Z end_v=(Z(1)<<87)+(1L<<28);

Z start_v(long k) {
    if(k<(1L<<22)) return Z(1)<<73;
    constexpr long factor[]={8,10,13,17,22,29};
    Z lower=Z(2)*factor[bits(k)-23]*k*k*k;
    return lower<(Z(1)<<73) ? Z(1)<<73 : lower;
}
#else
constexpr int shift=224;
constexpr long last_k=37312194,max_scale=4608;
const Z end_v=(Z(1)<<73)+(1L<<26);

Z start_v(long k) {
    Z lower=Z(2)*k*k*k/11;
    return lower<(Z(1)<<66) ? Z(1)<<66 : lower;
}
#endif
const Z den=Z(1)<<shift;

// Lower Taylor coefficients for exp(log(4)/k), scaled by den.
std::array<Z,19> coefficients() {
    mpq_class z=0,term(4,3);
    for(long j=1;j<176;j+=2) {
        z+=term/j;
        term/=9;
    }
    std::array<Z,19> co;
    mpq_class c=den;
    for(long i=1;i<=18;++i) {
        c*=z; c/=i;
        co[i]=c.get_num()/c.get_den();
    }
    return co;
}

Z upper_root(long k) {
    static const auto co=coefficients();
    Z t=0;
    for(int i=18;i;--i) {
        t+=co[i];
        mpz_fdiv_q_ui(t.get_mpz_t(),t.get_mpz_t(),k);
    }
    return den+2+t;
}

struct Totals {
    long steps=0,active=0,largest=0,maxs=0,pairs=0,checked=0;
};

// First, look for a pair of certified gaps at a lower scale.
bool gaps(long lin,long pair,long C,long T,long b,long limit) {
    constexpr long unit=1L<<21;
    long B=b*lin,G=-b*b*pair-C;
    double center=-double(B)/(2*unit);
    double rad=std::sqrt(max(0.,center*center-double(G)/unit));
    if(!(std::abs(center)+rad<limit-1)) return false;
    long h=std::ceil(center+rad),l=std::floor(center-rad);
    auto f=[&](long i) {return (i*unit+B)*i+G;};
    return f(h)>T && f(h-1)<-T && f(l)>T && f(l+1)<-T;
}

void check(long k,Totals& tot) {
    Z root=upper_root(k),z=root-den;
    Z c=(Z(1)<<60)*(k*k-1)*(root+den)*z/(6*root*den);
    Z cs=c>>14,top=cs>>32;
    if(cs<=0 || cs>=(Z(1)<<72)) throw std::logic_error("constant");
    Int scaled=(Int(top.get_ui())<<32)+(cs.get_ui()&0xffffffffUL);
    long s=long(std::sqrt(double(scaled)/S))+1;
    if(Int(s)*s*S<=scaled+2) ++s;
    if(s<4 || s>max_scale || Int(s)*s*S<=scaled+2 || Int(s-2)*(s-2)*S>scaled-2)
        throw std::logic_error("scale");
    tot.maxs=max(tot.maxs,s);
    Z start=start_v(k);
    Z q=1,prev=0,e=z,f=den;
    long sig=1,pa=0,pb=1-(k&1);
    while(s*q<end_v) {
        if(e<=0) throw std::runtime_error("exhausted");
        Z quot,rem;
        mpz_fdiv_qr(quot.get_mpz_t(),rem.get_mpz_t(),f.get_mpz_t(),e.get_mpz_t());
        if(quot<1 || quot>=(1L<<38)) throw std::runtime_error("quotient");
        long A=quot.get_si();
        Z next=q*A+prev;
        ++tot.steps;
        tot.largest=max(tot.largest,A);
        if(s*next>start) {
            ++tot.active;
            Z xx=(prev<<46)/q,yy=(rem<<46)/e;
            Int X=xx.get_si(),Y=yy.get_si();
            long lo=A*256+long((X+Y)>>38),hi=lo+2;
            long first=0,last=s-(s-4)*256/hi;
            if(sig<0) {
                long t=4*(s-2)*(s-2)*256/hi;
                first=long(std::sqrt(double(t)));
                if(first*first>t) throw std::logic_error("sqrt");
                last=s+s*256/lo;
            }
            if((first&1)!=pa) ++first;
            long L=2*s*(A+4);
            Int lin=X-Y-Int(A)*S,pair=A*X+X*Y/S;
            Int C=sig*(Int(A)*scaled+scaled*(X+Y)/S);
            Int T=Int(A+2)*(40*s*s+1);
            long lin0=0,pair0=0,C0=0,T0=0;
            if(A<=64) {
                lin0=lin>>25; pair0=pair>>25; C0=C>>25;
                T0=(T>>25)+2*s*L+4*s*s+2;
            }
            if(first<=last) tot.pairs+=1+(last-first)/2;
            for(long b=first;b<=last;b+=2) {
                if(A<=64 && gaps(lin0,pair0,C0,T0,b,L)) continue;
                scan(b*lin,-b*b*pair-C,T,L,[&](long a) {
                    if((a&1)!=pb) return;
                    ++tot.checked;
                    Z signed_v=a*q+b*prev,v=abs(signed_v);
                    if(v<start || v>=end_v || v<s*q || v>=s*next) return;
                    Z error=sig*signed_v*(a*e-b*f);
                    if(abs(error-(c<<(shift-60)))>(Z(132)<<(shift-60))) return;
                    std::cerr<<"unresolved "<<k<<' '<<v<<std::endl;
                    throw std::runtime_error("candidate");
                });
            }
        }
        long bit=(pa*A+pb)&1;
        pb=pa; pa=bit;
        prev.swap(q); q.swap(next); f.swap(e); e.swap(rem); sig=-sig;
    }
}

int main(int argc,char**argv) {
    if(argc!=3) throw std::runtime_error("usage: short first last");
    long first=std::stol(argv[1]),last=std::stol(argv[2]);
    if(first<16385 || first>last || last>last_k) throw std::runtime_error("range");
    for(long k=first;k<=last;) {
        long from=k,to=min(k+65535,last);
        Totals t;
        for(;k<=to;++k) check(k,t);
        std::cout<<from<<' '<<to<<' '<<t.steps<<' '<<t.active<<' '<<t.largest<<' '
                 <<t.maxs<<' '<<t.pairs<<' '<<t.checked<<std::endl;
    }
}
