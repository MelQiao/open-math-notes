// Interpolation ranks for two hypothetical solutions, see pairs.md.
#include <algorithm>
#include <array>
#include <iostream>
#include <stdexcept>
#include <utility>
#include <vector>

using std::vector;
#ifdef LARGE_PAIRS
constexpr int p = 251;
#else
constexpr int p = 8191;
#endif
int k;

void require(bool ok) {
    if (!ok) throw std::runtime_error("unverified interpolation certificate");
}

int inverse(int x) {
    int y=1;
    for (int j=p-2; j; j/=2) {
        if (j%2) y=y*x%p;
        x=x*x%p;
    }
    return y;
}

// Coefficients in F_p[A]/(A^k-4), which need not be a field.
struct Ring {
    std::array<int,63> a{};
    explicit Ring(int x=0) { a[0]=x; }
    void add(const Ring& b, int c=1) {
        for (int i=0;i<k;++i) a[i]=(a[i]+c*b.a[i])%p;
    }
    Ring operator*(const Ring& b) const {
        std::array<long long,125> v{};
        for (int i=0;i<k;++i) for (int j=0;j<k;++j) v[i+j]+=a[i]*b.a[j];
        Ring r;
        for (int i=0;i<k;++i) {
            if (i<k-1) v[i]+=4*v[i+k];
            r.a[i]=v[i]%p;
        }
        return r;
    }
};

using Table = vector<vector<Ring>>;

Table series(int end) {
    // F(x)=sum_i c[i] x^(k-2i); R[j][u]=[t^u] rho(t)^j.
    vector<int> c(k/2+1);
    c[0]=1;
    for (int i=1;i<=k/2;++i)
        for (int j=i;j>0;--j) c[j]=(c[j]+1024*p-i*i*c[j-1])%p;
    Table R(k+1,vector<Ring>(end+1));
    Ring A; A.a[1]=1;
    R[0][0]=Ring(1);
    for (int j=1;j<=k;++j) R[j][0]=R[j-1][0]*A;
    auto expand=[&](int n) {
        for (int j=2;j<=k;++j) {
            R[j][n]=Ring();
            for (int i=0;i<=n;++i) R[j][n].add(R[j-1][n-i]*R[1][i]);
        }
        Ring v=R[k][n];
        for (int i=1;i<=std::min(n,k/2);++i) {
            v.add(R[k-2*i][n-i],c[i]);
            if (i==n) v.add(Ring(4),p-c[i]);
        }
        return v;
    };
    for (int n=1;n<=end;++n) {
        R[1][n].add(A*expand(n),p-inverse(4*k));
        require(expand(n).a==Ring().a);
    }
    return R;
}

vector<std::pair<int,int>> basis(int a) {
    vector<std::pair<int,int>> out;
    for (int i=0;i<=a;++i)
        for (int j=0;j<=std::min(k-1,2*a-2*i);++j) out.emplace_back(i,j);
    return out;
}

int dim(int a) { return int(basis(a).size()); }

#ifdef LARGE_PAIRS
#include "panel.hpp"
#else
// Add one vanishing coefficient at a time, tracking a basis over F_p[t].
// Each column stores the remaining coefficient rows, not the full polynomial.
int rank_at(int bound, vector<int> deg, vector<vector<int>>& M, const vector<int>& prev) {
    int n=M.size(), width=deg.size();
    auto dimension=[&]() {
        int total=0;
        for (int d:deg) total+=std::max(0,bound+1-d);
        return total;
    };
    int initial=dimension();
    // Use a pivot of minimum shifted degree so the leading column vectors
    // stay independent. The pivot column itself is multiplied by t.
    vector<int> w(width);
    for (int row=0;row<n;++row) {
        int pivot=-1;
        for (int i=0;i<width;++i)
            if (M[row][i] && (pivot<0 || deg[i]<deg[pivot])) pivot=i;
        if (pivot<0) continue;
        int mult=p-inverse(M[row][pivot]);
        for (int i=0;i<width;++i) w[i]=M[row][i]*mult%p;
        // Descend so prev[r], the coefficient one t-power earlier, is intact.
        for (int r=n-1;r>row;--r) {
            int x=M[r][pivot];
            if (x) for (int i=0;i<width;++i) M[r][i]=(M[r][i]+x*w[i])%p;
            M[r][pivot]=(prev[r]<row ? 0 : M[prev[r]][pivot]);
        }
        ++deg[pivot];
    }
    return initial-dimension();
}

#endif

struct Interval { int lower,upper,a,b,extra=0; };  // endpoints in hundredths
void test(const Table& R, Interval I) {
    auto [lo,hi,a,b,extra]=I;
#ifdef LARGE_PAIRS
    int margin=extra;
    require(margin>0);
#else
    int margin=lo<1000 ? 10 : 50;
#endif
    int m=100*a+hi*b+margin;
    int L=(m+lo-1)/lo;
    require(a>=1 && b>=1 && m>0 && m<=100*(int(R[0].size())-1) && L>0 && L<=221);
    auto B=basis(b);
    int width=k*B.size();
    vector<int> deg;
    for (int j=0;j<k;++j)
        for (size_t z=0;z<B.size();++z) deg.push_back((j+1)/2);
#ifdef LARGE_PAIRS
    Rows M;
    width=(width+15)&~15;
#else
    vector<vector<int>> M;
#endif
    vector<int> prev;
    for (int v=0;v<L;++v) for (int u=0;100*u+lo*v<m;++u) {
        int r=M.size();
        for (int i=0;i<k;++i) {
            prev.push_back(u ? r+i-k : -1);
            M.emplace_back(width);
        }
        int col=0;
        for (int j=0;j<k;++j) for (auto [l,h]:B) {
            if (l<=v) {
                auto val=R[j][u]*R[h][v-l];
                for (int i=0;i<k;++i) M[r+i][col]=val.a[i];
            }
            ++col;
        }
    }
    int n=M.size();
#ifdef LARGE_PAIRS
    require(n<=55000);
    require(dim(a)*dim(b)<65536);
#else
    require(n<=10000);
    require(dim(a)*dim(b)<16384);
#endif
    require(L<a+b || (a>=2 && b>=2));
    int expected=n-k*L+dim(a-1+b)-dim(a-1+b-L)-dim(L-a-b);
#ifdef LARGE_PAIRS
    long long bound=16+8+21*((m+99)/100);
    for (int v=0;v<L;++v) for (int u=0;100*u+lo*v<m;++u)
        bound+=k*(36*(u+v)+5+16);
#else
    long long bound=1LL*n*(31*((m+99)/100)+5+14)+14+8+18*((m+99)/100);
#endif
    require(100*bound < 2LL*margin*(1LL<<26));
    int rank=rank_at(a-1,deg,M,prev);
    std::cout<<k<<' '<<lo<<' '<<hi<<' '<<a<<' '<<b<<' '<<m<<' '<<n<<' '<<expected<<' '<<rank<<std::endl;
    require(rank==expected);
}

int main() {
    for (int d=2;d*d<=p;++d) require(p%d);
#ifdef LARGE_PAIRS
    const Interval intervals[]={
        {100,115,33,6,40},{115,140,28,6,25},{140,175,26,6,20},
        {175,220,30,5,20},{220,280,27,5,15},{280,360,34,4,20},
        {360,500,33,4,20},{500,700,32,4,20},{700,1000,42,3,25},
        {1000,1500,44,3,30},{1500,2000,57,2,25},{2000,2500,50,2,20},
        {2500,3100,52,2,25},{3100,3800,55,2,30},{3800,4500,56,2,40},
        {4500,5300,60,2,50},{5300,6200,93,1,40},{6200,7100,93,1,40},
        {7100,8150,96,1,40},{8150,9300,100,1,50},{9300,10700,108,1,75},
        {10700,12400,117,1,75},{12400,14200,120,1,100},{14200,16300,129,1,100},
        {16300,18600,138,1,150},{18600,21300,154,1,150},{21300,24100,168,1,200},
        {24100,25200,165,1,200}};
    for (k=63;k>=33;k-=2) {
        Table R=series(420);
#else
    const Interval intervals[]={
        {100,115,16,6},{115,140,13,5},{140,175,16,4},{175,220,15,4},
        {220,280,15,4},{280,360,19,3},{360,500,20,3},{500,700,21,3},
        {700,1000,22,3},{1000,1500,39,2},{1500,2000,32,2},{2000,2500,32,2},
        {2500,3100,35,2},{3100,3800,39,2},{3800,4500,55,1},{4500,5300,58,1},
        {5300,6200,61,1},{6200,7100,61,1},{7100,8150,64,1},{8150,9300,69,1},
        {9300,10700,77,1},{10700,12400,87,1}};
    for (k=31;k>=7;k-=2) {
        Table R=series(221);
#endif
        int last=100;
        for (auto I:intervals) {
            require(I.lower==last && I.upper>I.lower);
            test(R,I);
            last=I.upper;
        }
        require(last>=400*k);
    }
}
