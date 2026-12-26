// Sieve reduced finite slopes y/x on the degree-seven quotient. See slopes.md.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <utility>
#include <vector>

using Word=std::uint64_t;
constexpr int H=100000;
struct Sieve {
    int p, count;
    std::vector<Word> masks;
};

bool possible(std::int64_t v, int p) {
    auto a=v*v*v%p, b=v*v*a%p, c=v*v*b%p;
    if((c-4)%p==0) return true;  // projective root with t infinite
    for(int t=0;t<p;t++) {
        auto r=(((c-4)*t-14*(b-4))*t+49*(a-4))*t-36*(v-4);
        if(r%p==0) return true;
    }
    return false;
}

int main() {
    std::vector<Sieve> filters;
    for(int p=11;p<=499;p+=2) {
        bool prime=true;
        for(int j=2;j*j<=p;j++) if(p%j==0) prime=false;
        if(!prime) continue;
        std::vector<int> ok(p);
        for(int v=0;v<p;v++) ok[v]=possible(v,p);
        int n=std::accumulate(ok.begin(),ok.end(),0);
        if(n==p) continue;
        // Keep every numerator if the denominator is divisible by p.
        Sieve filter{p,n,std::vector<Word>(p*p,~Word(0))};
        for(int b=1;b<p;b++) {
            int inv=1;
            while(inv*b%p!=1) inv++;
            for(int i=0;i<p;i++) {
                Word mask=0;
                int start=((-H+64*i)%p+p)%p;
                for(int j=0;j<64;j++) if(ok[(start+j)*inv%p]) mask|=Word(1)<<j;
                filter.masks[b*p+i]=mask;
            }
        }
        filters.push_back(std::move(filter));
    }
    std::sort(filters.begin(),filters.end(),[](const Sieve& x,const Sieve& y) {
        return x.count*y.p<y.count*x.p;
    });
    std::cerr<<filters.size()<<" active primes\n";
    std::vector<const Word*> row(filters.size());
    for(int b=1;b<=H;b++) {
        for(size_t j=0;j<filters.size();j++) {
            int p=filters[j].p;
            row[j]=filters[j].masks.data()+(b%p)*p;
        }
        for(int i=0;64*i<=2*H;i++) {
            Word mask=~Word(0);
            for(size_t j=0;mask && j<filters.size();j++) mask&=row[j][i%filters[j].p];
            while(mask) {
                int a=-H+64*i+__builtin_ctzll(mask);
                mask&=mask-1;
                if(a<=H && std::gcd(a,b)==1) std::cout<<a<<" "<<b<<"\n";
            }
        }
    }
    return std::cout.flush() ? 0 : 1;
}
