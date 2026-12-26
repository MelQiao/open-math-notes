# 素数配对会迫使曲线在解处有多高的重数

一个素数在两段里各选中一个位置。由这些位置组成的图可能相当稀疏，因而可以用低次曲线穿过它。下面证明，若这样的曲线经过足够多的配对位置，那么假想解本身一定是它的高重零点。核心是控制每个素数处从解指向配对点的斜率。这一步允许检验斜率的多项式次数随长度增长。

这里仅用整数插值、[含有整段乘积的结果式估计](factorial.md)及初等整除。研究稿未经独立复核或 Lean 核验。

## 1. 方向上的多项式

设有一列 $k\to\infty$ 的[原题解](README.md)。取
$$
 K=\log(2k),\quad H=\log n,\quad R=H/K,\quad S=kH,\quad G=P_k(n).
$$
由[距离下界](gap.md)，$R\to\infty,\ \log G=(1+o(1))S,\ 1/k<m/n-1<2/k$。沿用[格点权重](boxes.md#1-记录每个素数的一次匹配)的选择，每个素数 $p$ 选取使 $v_p(n+i_p),v_p(m+j_p)$ 分别最大的两个位置。写
$$
 a_p=\min(v_p(n+i_p),v_p(m+j_p)),\qquad
 \xi_p=(n+i_p)/p^{a_p},\qquad \eta_p=(m+j_p)/p^{a_p}.
$$
两坐标至少有一个是 $p$ 进单位，$\sum a_p\log p=S+O(kK)$。只计 $a_p>0$ 的素数。令 $h(F)=\log\|F\|$，范数是系数绝对值之和。

**方向估计。** 对任意非零整系数二元齐次式 $F$，次数 $d\ge1$，规定 $v_p(0)=+\infty$，有
$$
\begin{aligned}
 w(F)&=\frac1S\sum_p \min(a_p,v_p(F(\xi_p,\eta_p)))\log p,\\
 w(F)&\ll
 \left(\frac{d^3}{k}\right)^{1/8}
 +\left(\frac{d^3}{R}\right)^{1/7}
 +\left(\frac{d^4}{H}\right)^{1/10}
 +\left(\frac{d^3 h(F)}{S}\right)^{1/10}.                       \tag{1}
\end{aligned}
$$
常数绝对，允许 $F$ 依赖于解。[多阶插值](layers.md)给出了更强的版本，本节保留无需处理高重平移零点的证明。对一次式，有[另一项能更精确地分配两个系数高度的估计](weights.md)。这里的特点是次数 $d$ 可以增大。

例如，对任意次数 $d$ 的非零齐次式 $J$，也可用 (1) 右边把
$$
  \frac1S \log\gcd\big(G,J(P_k'(n),P_k'(m))\big)
$$
从上方控制，只需把 $h(F)$ 改为 $h(J)$ 再加误差 $O(1/K)$。事实上对 $p>k$，$p^{a_p}\parallel G$，两个坐标都是单位，且
$$
  \xi_p P_k'(n)\equiv G/p^{a_p},\qquad
  \eta_p P_k'(m)\equiv 4G/p^{a_p}\pmod{p^{a_p}} .
$$
取 $F(X,Y)=J(Y,4X)$ 即可，多出的 $d\log4$ 可并入 (1) 的第三项。小素数的总贡献由 $\log((k-1)!)+\pi(k)\log(n+k)=O(S/R+S/K)$ 控制，其中 $1/R$ 已由第二项控制。这是[固定阶导数估计](jets.md)在一阶齐次情形的定量扩展。

## 2. 曲线在假想解处的重数

设 $W(X,Y)$ 是非零整系数多项式，总次数 $D\ge1$。假定对固定 $\delta>0$ 有
$$
 \sum_{\{p:\ W(-i_p,-j_p)=0\}} a_p\log p\ge\delta S,\qquad
                   h(W)+D H=o(S).
$$
则 $W(n,m)=0$，且在这个点展开后，最低非零总次数 $t$ 满足
$$
 \boxed{\displaystyle
 t\gg_\delta\min\left\{
       R^{1/3},\ H^{1/4},\
       \left(\frac{S}{h(W)+D H}\right)^{1/3}\right\}.}             \tag{2}
$$
特别地，重数趋于无穷。

证明第一步只需将 $W(n,m)$ 与 $W(-i_p,-j_p)$ 模 $p^{a_p}$ 比较。若前者非零，其绝对值的对数至少为 $\delta S$，但上界是 $h(W)+D\log(2n)=o(S)$。写 $W(n+X,m+Y)=F_t(X,Y)+\cdots+F_D(X,Y)$，下标表示齐次次数，$F_t\ne0$。对每个计入的素数代入 $(-p^{a_p}\xi_p,-p^{a_p}\eta_p)$，除去 $(-p^{a_p})^t$ 再模 $p^{a_p}$ 看，得到
$$
                       F_t(\xi_p,\eta_p)\equiv0\pmod{p^{a_p}} .
$$
因 $h(F_t)\le h(W)+D\log(3n)$，由 $w(F_t)\ge\delta$ 和 (1) 得 (2)，其中第三项已不超过 $k^{1/3}$。

以 $R\le k^{1/3}$ 为例，配对位置至多 $O(kR)$ 个。确实 $p>k$ 每个至少贡献 $\log k$，小素数至多 $k$ 个。按[整数插值的抽屉原理](distribution.md#3-把权重分成小组)，存在通过全部配对位置的非零 $W$，可取 $D=O(\sqrt{kR}),\ h(W)=O(\sqrt{kR}\,K)$。**每一条**具有这些上界且通过全部配对位置的曲线，都要在 $(n,m)$ 有至少常数倍 $\min(R^{1/3},H^{1/4})$ 的重数。这个重数仍小于允许的次数，单凭 (2) 尚未排除解。[任意重数的推广](multiplicity.md)进一步保留了配对位置上的消失阶。

## 3. 把斜率写成两段乘积的商

下面证明 (1)。可以先把 $F$ 除去内容，这至多损失 $h(F)/S$。当 $h(F)>S$ 结论显然，否则这项已被 (1) 最后一项控制。故取 $F$ 本原。若结论失败，沿子列令 $\epsilon=\min(1,w(F))>0$，使 (1) 右边四项各自为 $o(\epsilon)$。这意味着
$$
 d^3=o(k\epsilon^8),\qquad d^3=o(R\epsilon^7),\qquad
 d^4=o(H\epsilon^{10}),\qquad d^3h(F)=o(S\epsilon^{10}).             \tag{3}
$$
选整数
$$
 L=\lceil 10^4 d/\epsilon^2\rceil,\qquad
 r=\left\lfloor\frac{\epsilon k}{20L}\right\rfloor,\qquad
 N=k+r,\qquad E=\lfloor\epsilon k/8\rfloor .
$$
由 (3)，$\epsilon^2 k/L^3\to\infty$，从而 $r\to\infty$，$E\to\infty$，$N\le2k$。对于 $0\le u,v<r$，取
$$
 X=n-u,\quad Y=m-v,\qquad U=P_N(X)/G,\quad V=P_N(Y)/G .
$$
$U,V$ 为正整数，不超过 $4(2n)^r$。设 $D_i=P_N'(-i)$。每个 $1\le i,j\le N$ 取本原整数齐次式
$$
 H_{ij}(A,B)=c_{ij} F(A/D_i,B/D_j),\qquad 0\ne c_{ij}\in\mathbb Q .
$$
由于 $(N-1)!/D_i=(-1)^{i-1}\binom{N-1}{i-1}$，可先乘 $(N-1)!^d$ 再约去内容，因而
$$
                 h(H_{ij})\le h(F)+O(dk).                          \tag{4}
$$

固定 $p$，记 $a=a_p,\ b=\lfloor\log_p N\rfloor,\ s_p=\min(a,v_p(F(\xi_p,\eta_p)))$。在 $i=i_p+u,\ j=j_p+v$ 处，有
$$
                         v_p(H_{ij}(U,V))\ge s_p-(d+1)b.           \tag{5}
$$
若 $a\le b$ 自然成立。否则在 $p$ 进数中写
$$
 U=(p^a/G)D_i \xi_p(1+e_i),\qquad
 V=(p^a/G)D_j \eta_p(1+e_j'),\qquad
 e_i,e_j'\in p^{a-b}\mathbb Z_p .
$$
理由是去掉所选因子以后，其余每个因子与对应的非零下标差之比都属于 $1+p^{a-b}\mathbb Z_p$。又 $|v_p(D_i)-v_p(D_j)|\le b$，因为 $(N-1)!/|D_i|$ 的每一级素数幂在二项式系数赋值中各贡献 0 或 1。$\xi_p,\eta_p$ 至少有一个是单位，$U,V$ 都整，所以
$$
           v_p(p^a/G)+\min(v_p(D_i),v_p(D_j))\ge -b .
$$
由 $F$ 本原，取其中一个系数是 $p$ 进单位的项，$H_{ij}$ 的整性给出 $v_p(c_{ij})\ge d\min(v_p(D_i),v_p(D_j))$。最后 $F(\xi_p(1+e_i),\eta_p(1+e_j'))$ 的赋值至少为 $s_p-b$。三项合并得 (5)。

## 4. 插值只需一次整除

找非零整系数多项式
$$
       f(X,Y,A,B)=\sum_{\nu=0}^L f_\nu(X,Y)A^\nu B^{L-\nu},
          \qquad \deg f_\nu\le E ,
$$
使每个 $i,j$ 都有
$$
        f(-i,-j,A,B)=H_{ij}(A,B) Q_{ij}(A,B),                       \tag{6}
$$
其中 $Q_{ij}$ 为待求的整系数 $L-d$ 次齐次式，允许为零。可做到
$$
 \mathcal B:=h(f)\ll \epsilon kK + Lk +\epsilon^{-2}h(F).             \tag{7}
$$

以下把两组未知数的大小分开估计，以免在 (7) 的第一项多付 $\epsilon^{-2}$。$f$ 的未知数有 $M=\binom{E+2}{2}(L+1)$ 个，$Q$ 的未知数有 $M'=N^2(L-d+1)$ 个，方程有 $N^2(L+1)$ 条。因 $M\ge (\epsilon k)^2(L+1)/128$，有 $N^2d<M/2$。取
$$
      A_0=EK+C K,\qquad B_0=h(F)+Cdk+C K
$$
其中 $C$ 是足够大的绝对常数。在 $f$ 的各个系数上取 $0$ 至 $\lfloor\exp T\rfloor$，在 $Q$ 的各系数上取 $0$ 至 $\lfloor\exp(T+A_0-B_0)\rfloor$。用 (4) 和 $L=O(k)$，每条方程两侧之差的可能值个数至多 $\exp(T+A_0)$，这里 $T\ge B_0$。若
$$
          (M-N^2 d)T>N^2 d A_0+M'B_0 ,
$$
则有两组不同的取值给出完全相同的差。相减得齐次方程的解，且 $f$ 非零，因为所有 $H_{ij}$ 都非零。可取 $T=O(A_0+\epsilon^{-2}B_0)$，再计入 $f$ 的项数，得到 (7)。

对每一处平移，若 $f(X,Y,U,V)\ne0$，由 $X\equiv-i,\ Y\equiv-j\pmod{p^a}$ 和 (5)、(6) 有
$$
 \log|f(X,Y,U,V)|\ge\epsilon S-(d+1)\log\operatorname{lcm}(1,\ldots,N)
 \ge\epsilon S-O(d k).
$$
而它的上界为
$$
             \mathcal B + (E+Lr)\log(2n)+L\log4
                        \le (1/8+1/20+o(1))\epsilon S .
$$
这里 (3)、(7) 给出 $\mathcal B+dk=o(\epsilon S)$。所以全部平移都使 $f(X,Y,U,V)=0$。

## 5. 利用小素数排除这些零点

取
$$
           W_0(X,Y)=f(X,Y,P_N(X),P_N(Y)).
$$
它是非零多项式。若为零，取最小的 $\nu$ 使 $f_\nu\ne0$，约去 $P_N(X)^\nu$ 再模 $P_N(X)$ 看，得到 $P_N(X)\mid f_\nu$，与 $E<N$ 矛盾。由齐次性，$W_0$ 在上面整个平移方阵都为零。

对 $D=NL+E\asymp kL$ 用[改进的平移估计](factorial.md#1-引理)，得到
$$
   r\ll\sqrt{kL}
       +\frac{\mathcal B+kLK}{H}
       +\sqrt{\frac{k^2 L^2+kL(\mathcal B+E K)}H}.
$$
把 $r\asymp\epsilon k/L$ 除入。第一项的比值平方为 $O(d^3/(k\epsilon^8))$。最后一项的比值平方由 (7) 至多为常数倍
$$
 \frac{L^4}{\epsilon^2 H}
 +\frac{L^3}{\epsilon R}
 +\frac{L^3 h(F)}{\epsilon^4 S}
 \ll
 \frac{d^4}{\epsilon^{10}H}
 +\frac{d^3}{\epsilon^7 R}
 +\frac{d^3 h(F)}{\epsilon^{10} S}.
$$
中间项除以 $r$ 后为 $O(L^2/(\epsilon R)+Lh(F)/(\epsilon^3 S))$，也由同一组界控制。因 (3)，三项都为 $o(r)$，矛盾。这证明 (1)，也完成了 (2)。
