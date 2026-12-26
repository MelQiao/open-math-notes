// Batched version of rank_at for the larger intervals in pairs.md.
#pragma once
#ifdef __ARM_FEATURE_DOTPROD
#include <arm_neon.h>
#endif
static_assert(sizeof(unsigned)==4 && p==251);
using Byte = unsigned char;
using Rows = vector<vector<Byte>>;

// Apply a reduced panel to the remaining rows. Each input row of multipliers is
// the original row restricted to the pivot columns. The summands are nonnegative.
void update(Rows& M, int row, int stop, const vector<int>& prev, const vector<int>& piv,
            const vector<vector<int>>& R) {
    int l=piv.size(), w=M[0].size(), n=M.size();
    vector<unsigned> sum(w);
    vector<Byte> A(l);
#ifdef __ARM_FEATURE_DOTPROD
    // Four columns per vector, four consecutive multipliers per dot product.
    int padded=(l+3)&~3;
    vector<Byte> B(padded*w);
    for(int i=0;i<w;i+=16)
        for(int z=0;z<l;++z)
            for(int j=0;j<16;++j)
                B[i*padded+(z/4)*64+4*j+z%4]=p-R[z][i+j];
    A.resize(padded);
#else
    vector<vector<Byte>> B(l,vector<Byte>(w));
    for(int z=0;z<l;++z) for(int j=0;j<w;++j) B[z][j]=p-R[z][j];
#endif
    for(int r=n-1;r>=stop;--r) {
        auto& m=M[r];
        for(int z=0;z<l;++z) A[z]=m[piv[z]];
#ifdef __ARM_FEATURE_DOTPROD
        const Byte* b=B.data();
        for(int i=0;i<w;i+=16) {
            uint32x4_t s0{},s1{},s2{},s3{};
            for(int z=0;z<padded;z+=4) {
                unsigned t;
                __builtin_memcpy(&t,A.data()+z,4);
                auto a=vreinterpretq_u8_u32(vdupq_n_u32(t));
                s0=vdotq_u32(s0,a,vld1q_u8(b));
                s1=vdotq_u32(s1,a,vld1q_u8(b+16));
                s2=vdotq_u32(s2,a,vld1q_u8(b+32));
                s3=vdotq_u32(s3,a,vld1q_u8(b+48));
                b+=64;
            }
            vst1q_u32(sum.data()+i,s0);
            vst1q_u32(sum.data()+i+4,s1);
            vst1q_u32(sum.data()+i+8,s2);
            vst1q_u32(sum.data()+i+12,s3);
        }
#else
        std::fill(sum.begin(),sum.end(),0);
        for(int z=0;z<l;++z) if(A[z])
            for(int j=0;j<w;++j) sum[j]+=unsigned(A[z])*B[z][j];
#endif
        for(int j=0;j<w;++j) m[j]=(sum[j]+m[j])%p;
        if(prev[r]<row) for(int j:piv) m[j]=0;
        else for(int j:piv) m[j]=M[prev[r]][j];
    }
}

int rank_at(int bound, vector<int> deg, Rows& M, const vector<int>& prev) {
    int n=M.size(), w=M[0].size(), rank=0;
    require(w%16==0);
    vector<int> live;
    for(int j=0;j<int(deg.size());++j) if(deg[j]<=bound) live.push_back(j);
    for(int row=0;row<n && !live.empty();) {
        int stop=std::min(n,row+k);
        int m=stop-row;
        std::stable_sort(live.begin(),live.end(),[&](int a,int b) {return deg[a]<deg[b];});
        vector<vector<int>> R(m,vector<int>(w));
        for(int r=row;r<stop;++r) {
            require(prev[r]<row);
            for(int i=0;i<w;++i) R[r-row][i]=M[r][i];
        }
        vector<int> piv;
        for(int j:live) {
            int t=piv.size(), a=t;
            if(t==m) break;
            while(a<m && !R[a][j]) ++a;
            if(a==m) continue;
            std::swap(R[t],R[a]);
            int b=inverse(R[t][j]);
            for(int i=0;i<w;++i) R[t][i]=R[t][i]*b%p;
            for(int r=0;r<m;++r) if(r!=t && R[r][j]) {
                int x=p-R[r][j];
                for(int i=0;i<w;++i) R[r][i]=(R[r][i]+R[t][i]*x)%p;
            }
            piv.push_back(j);
        }
        if(!piv.empty()) update(M,row,stop,prev,piv,R);
        rank+=piv.size();
        for(int j:piv) ++deg[j];
        live.erase(std::remove_if(live.begin(),live.end(),[&](int j) {return deg[j]>bound;}),live.end());
        row=stop;
    }
    return rank;
}

