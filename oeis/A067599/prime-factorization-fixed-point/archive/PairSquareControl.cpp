#define main dontUse
#include "PairSquare.cpp"
#undef main
#include <string>
#include <iostream>
template<int K> void tests(){
    limit=1820000000;
    prime.assign(limit,false);for(int i=2;i<50000;i++) prime[i]=true;
    prime[0]=prime[1]=false;
    vector<int> p;
    for(int i=2;i<50000;i++)if(prime[i]){
        if(i!=2&&i!=5&&i<103)p.push_back(i);
        for(int j=i+i;j<50000;j+=i)prime[j]=false;
    }
    Search<K> s{};
    U capped=0,total=0,sizes[11]={},loc[K+1][K+1]={},large=0,high=0;
    for(int i=0;i<=K;i++)for(int j=i;j<=K;j++)for(int k=2;k<=K+7;k++){
        for(U seed=0;seed<600;seed++){
            U a=2+seed%17;
            int vals[K+2];U line=seed*91951+1911;
            for(int l=0;l<K+2;l++){
                vals[l]=p[4*l+line%4];
                line=line/6;
            }
            U u=vals[i],v=vals[j+1];
            string code="2"+to_string(a);
            int m=1;
            for(int l=0;l<K+2;l++){
                if(i==l||j+1==l){code+=to_string(vals[l])+"1";continue;}
                U e=2+(seed+m*m)%11;
                if(k>=7)e=min(9ULL,e);
                if(k==9)e=2;
                s.p[m]=vals[l];s.e[m]=e;s.val[m]=s.p[m]*place(e)+e;
                s.X[m]=place(s.p[m])*place(e);
                code+=to_string(vals[l])+to_string(e);m++;
            }
            U Q=1;
            for(int l=0;l<k;l++)Q*=10;
            I A=0;
            for(char c:code)A=A*10+(c-'0');
            I Z=A*Q*10+2;
            U q=Q/10;
            q=max(q,U(vals[K+1])+1);
            q+=((u*v-((Z+q*10)%(u*v))) *inverse(10,u*v))%(u*v);
            if(q%2==0)q+=u*v;
            if(q>=Q)continue;
            I P=(Z+10*q)/(u*v);
            assert(P*u*v==Z+10*q);
            s.a=countr_zero(U(P));s.A=2*place(a)+a;
            U old=hits;
            s.prepare(Q,q);
            U last=0,inv=0;
            for(auto& t:s.tails)t.run(P,q,last,inv);
            assert(hits==old+1);
            total++;
            capped+=s.tails[j].ext>1;
            high+=s.a>=10;
            sizes[k]++;loc[i][j]++;
            large+=P>(I(1)<<64);
        }
    }
    cerr<<K<<" with capped suffix "<<capped<<" Synthetic matches "<<total<<"  P above 64 bits "<<large<<"  v2 >=10 "<<high<<" positions";
    for(auto& row:loc)for(auto t:row)if(t)cerr<<" "<<t;
    cerr<<" widths";
    for(int k=2;k<=K+7;k++)cerr<<" "<<sizes[k];
    cerr<<endl;
}

int main(){tests<2>();tests<3>();}
