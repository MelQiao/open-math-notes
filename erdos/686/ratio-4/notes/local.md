# 用平移后的局部等式代替大格

这份研究稿给出[两批平移证明](subpower.md)中第 3 至 5 节的一条替代路线。核心是下面第 1 节的引理。它允许在任意高的特征中处理一个系数完全未知、次数与长度成正比的多项式。应用时只需构造两个**标量**多项式，省去原来约 $(kT)^2$ 阶的格、格的投影以及格关系的模拟。这里仍需[多目标有限矩阵引理](transport.md)才能推出 $\log\log n=O((\log k)^{2/3})$，单靠下面的代数步骤没有排除解。未经独立复核或 Lean 核验。

写 $P_j(x)=\prod_{a=1}^j(x+a)$。所有常数先固定，随后取 $k$ 充分大，最后才选素数 $p$ 任意大。符号 $B$ 可随 $p$ 改变。以下的 $x,y,g,u,v$ 均为普通变量，第 4 节起再引入 Witt 变量。

## 1. 大片平移生成的理想

固定 $A\ge1,\ 0<\epsilon<1/4$。令 $q=\lfloor\epsilon k/2\rfloor$，取 $K$ 为特征零或特征 $p$ 充分大的代数闭域。给定 $0\ne B\in K[x,y]$，总次数至多 $Ak$。定义
$$
 I_B=\big(B(x-i,y-j):0\le i,j\le2q\big).
$$
存在仅依赖 $A,\epsilon$ 的正整数 $C$ 及有限集合 $\mathcal D$，其中元素是互素整数对 $(a,b)$ 按整体符号取一个代表。对每个 $P\in K^2$，写 $(\xi,\eta)=(x-P_x,y-P_y)$。在 $P$ 的局部环内，
$$
    \xi^C\prod_{\nu=1}^{e}(a_\nu\xi+b_\nu\eta)\in I_B,\qquad
    0\le e\le C,\quad (a_\nu,b_\nu)\in\mathcal D . \tag{1}
$$
允许重复。实际上 $\xi^C$ 可以换成极大理想的整个 $C$ 次幂。

**证明。** 先取 $0\le i,j\le q$ 的小方阵。设这些平移式的最大公因式为 $D$，除去 $D$ 后得到 $B_{ij}$。若不可约因子 $L$ 整除 $D$，则 $L(x+i,y+j)$ 对该方阵的每个位置都整除 $B(x,y)$。相差常数倍的两个平移有相同的最高齐次部分，因此实际相等。若所有平移都不同，$(q+1)^2>Ak$ 已矛盾。故 $L$ 有非零周期向量。变换线性坐标令此向量为 $(1,0)$，因次数低于特征，在第一个坐标上作差可知该坐标未出现。由代数闭性，$L$ 为直线。

还需控制斜率。不同的直线平移至多 $Ak$ 个，故有至少 $(q+1)^2/(Ak)$ 个整数对给出相同平移。其差向量在 $K$ 中共线，在整数平面中也共线，因为行列式绝对值至多 $2q^2<p$。这些点沿某个本原整数步长分布，该步长的最大坐标绝对值至多
$$
                q/\big((q+1)^2/(Ak)-1\big)=O_{A,\epsilon}(1).
$$
其垂直向量即给出法向量。取该范围内全部本原法向量组成 $\mathcal D$，可让 $p$ 足够大使不同方向仍不平行。

从 $B_{ij}$ 的线性组合中取两个互素多项式 $F_1,F_2$。只要先取一个非零成员，再避开它的各个不可约因子所定义的有限个真线性子空间即可。若其中有非零常数，以下局部商的维数均取零。对每个点 $Q$，令
$$
     \lambda_Q=\dim_K\mathcal O_{\mathbb A^2,Q}/(F_1,F_2).
$$
则 $\sum_Q\lambda_Q\le (Ak)^2$。这里给出直接核算。设两次数为 $d_1,d_2$，总次数不超过 $d$ 的多项式空间记为 $V_d$。在 $V_d$ 内扣去 $F_1V_{d-d_1}+F_2V_{d-d_2}$ 时，交集为 $F_1F_2V_{d-d_1-d_2}$。取 $d\ge d_1+d_2$，余维恰为 $d_1d_2$。令 $d$ 增长得整个商的维数至多 $d_1d_2$。有限维代数分解为各局部代数之积，得所需界。

现在把 $Q$ 取成 $P-(r,s)$，$0\le r,s\le q$。这些点互异。$D$ 的每个直线因子至多经过 $q+1$ 个点，所以
$$
 \sum_{r,s}(\lambda_Q+\operatorname{ord}_Q D)
 \le (Ak)^2+(q+1)Ak .
$$
选一个两者之和至多 $C=O_{A,\epsilon}(1)$ 的 $Q$。在此处，极大理想的 $C$ 次幂包含在 $(F_1,F_2)$ 中，因为局部商内极大理想的幂严格下降直到零，至多需要 $\lambda_Q$ 次。乘回 $D$，去掉不经过 $Q$ 的单位因子，再将变量换为 $x-r,y-s$。所有用到的原始平移下标现在都不超过 $2q$。这就证明了 (1)。当 $B$ 是非零常数时直接成立。若 $B$ 定义在 $\mathbb F_p$ 上，在任意有理格点的任意有限阶截断中，(1) 仍可用 $\mathbb F_p$ 系数表示，因为对固定左边这是线性方程组。

## 2. 同时消去少数方向

取 $\epsilon=1/50$，$A$ 取[消去第二坐标](translated.md#23-消去第二坐标时保持线性次数界)给出的次数常数，固定 $C,\mathcal D$。置
$$
             M=2C,\qquad e_0=C+1 .
$$
假设有一列原题的解使 $k\to\infty$，记 $H=\log n,\ S=kH,\ G=P_k(n)$，从[距离下界](gap.md)得 $\log(2k)=o(H)$。任取 $0\le l=o(k)$，令 $N=k+l$，取
$$
 X_t=n-i,\quad Y_t=m-j,\quad U_t=P_N(X_t)/G,\quad V_t=P_N(Y_t)/G,
 \qquad t=(i,j)\in\{0,\ldots,l\}^2 .
$$
$U_t,V_t$ 均为正整数。

**目标。** 对每个充分大的 $k$ 及随后充分大的 $p$，存在 $R\in\mathbb F_p[x,y,u,v]$，满足
$$
\begin{gathered}
 \deg_{x,y}R\le k/(10e_0),\quad \deg_{u,v}R=O(1),\\
 R(X_t,Y_t,U_t,V_t)\ne0\quad\text{对所有 }t,\\
 a\,u/P_N'(-r)+b\,v/P_N'(-s)\mid R(-r,-s,u,v)
 \quad(1\le r,s\le N,\ (a,b)\in\mathcal D).
 \tag{2}
\end{gathered}
$$
这里 $p$ 可依赖 $k,n,m$。对不同方向只要求各整除一次。

先取 $d=\lfloor k/(30 e_0)\rfloor$，固定足够大的整数 $h$，再取足够小的常数 $\theta>0$，使 $h\theta\le 1/(30e_0)$ 且 $\theta<1/20$。写 $b_0=\lfloor\theta k\rfloor,\ L=N+b_0$。先在长度 $L$ 上找一个关于 $u,v$ 齐次 $h$ 次、关于 $x,y$ 总次数至多 $d$ 的非零整数多项式 $R_0$。在 $1\le r,s\le L$ 要求
$$
 R_0(-r,-s,bP_L'(-r),-aP_L'(-s))=0
 \qquad ((a,b)\in\mathcal D).
$$
这是 $|\mathcal D|L^2$ 条线性方程，未知数有 $(h+1)\binom{d+2}2$，可预先保证至少是方程数的两倍。系数对数正部为 $O(k\log(2k))$，用整数核向量的抽屉原理可取 $\log\|R_0\|=O(k\log(2k))$。这里 $\|\cdot\|$ 是系数绝对值和。

对 $0\le i,j\le b_0$，定义
$$
 Q_i(x)=P_L(x-i)/P_N(x),\qquad
 R_{ij}=R_0(x-i,y-j,uQ_i(x),vQ_j(y)).
$$
$Q_i$ 是 $b_0$ 次整系数多项式。由 $P_L'(-r-i)=P_N'(-r)Q_i(-r)$，每个 $R_{ij}$ 均满足 (2) 的次数和整除要求。这里用到了二元齐次式在一个射影点为零即被对应的一次式整除。

固定任一目标 $t$。代入时 $R_{ij}$ 的值等于
$$
  G^{-h} W(X_t-i,Y_t-j),\qquad
 W(z,w)=R_0(z,w,P_L(z),P_L(w)).
$$
$W\ne0$，否则按 $u$ 次数从低到高取第一个非零系数，约去公共的 $P_L(z)$ 幂再模 $P_L(z)$ 看，该系数会被 $P_L(z)$ 整除，但其 $z$ 次数小于 $L$。又 $\deg W=O(k)$，$\log\|W\|=O(k\log(2k))=o(S)$。因此这些值不可能全为零。确实，将 $W$ 的两个自变量平移目标下标的相反数，仍有相同的界。若全为零，[平移格估计](boxes.md#2-一整格平移不可能都是零点)即推出
$$
   b_0=O\left(\sqrt k+k\sqrt{\log(2k)/H}\right)=o(k),
$$
与固定的 $\theta>0$ 矛盾。非零常数情形直接成立。对每个目标保留一个非零值，取 $p$ 充分大使它们全部模 $p$ 非零。在 $\mathbb F_p$ 上取所有 $R_{ij}$ 的一个公共线性组合避开这些目标的零超平面即可，因为 $p$ 可大于目标数。


## 3. 一个带固定次数界的等式

在 $\mathbb F_p[x,y,g,u,v]$ 中写
$$
       D_x=P_N(x)-gu,\qquad D_y=P_N(y)-gv .
$$
对于第 1 节的任意非零 $B\in\mathbb F_p[x,y]_{\le Ak}$，有
$$
  g^M u^C R^{e_0} \equiv
       \sum_{i,j=0}^{2q} A_{ij} B(x-i,y-j)+g^{M+2}Z
                                      \pmod{(D_x,D_y)}. \tag{3}
$$
其中 $A_{ij},Z$ 的 $x,y$ 总次数为 $O(k)$，$g,u,v$ 总次数为 $O(1)$。这是普通变量的多项式恒等式。并且可以取 $\deg_x A_{ij},\deg_y A_{ij}<N,\ \deg_g A_{ij}< M+2$。

**先检验每个格点。** 在
$$
  \mathcal A=\mathbb F_p[g,u,v]/(g^{M+2})
$$
中，$P_N(x)-gu$ 有 $N$ 个根 $x_r=-r+\sum_{d=1}^{M+1}a_{r,d}(gu)^d$。按阶递推只需除以 $P_N'(-r)\ne0$。对 $P_N(y)-gv$ 有根 $y_s$。同一组根两两之差均是单位，按中国剩余定理，模 $D_x,D_y$ 的商为各对根上的 $\mathcal A$ 的直积。

固定 $(r,s)$，用 (1) 在 $P=(-r,-s)$ 给出的因子，写
$$
  \xi=x_r+r,\quad\eta=y_s+s,\quad
  A_r(x)=P_N(x)/(x+r),\quad A_s(y)=P_N(y)/(y+s).
$$
$A_r(x_r),A_s(y_s)$ 是单位。对每种不同方向置
$$
       H_{a,b}=a u/A_r(x_r)+b v/A_s(y_s).
$$
于是 $gH_{a,b}=a\xi+b\eta$。这些式子模 $g$ 是关于 $u,v$ 的两两不成比例的一次式。由 (2)，$R(x_r,y_s,u,v)$ 模 $g$ 被这批不同的一次式之积整除。记没有重复的 $H_{a,b}$ 之积为 $D_*$，则在 $\mathcal A$ 内
$$
       R(x_r,y_s,u,v)=D_* L_1+g L_2.
$$
这里可取 $L_1$ 为模 $g$ 的商，第二项只需逐次读系数。将此式取 $C+1$ 次幂，除去含 $g^2$ 的项，剩下的都含 $D_*^C$。这足以提供 (1) 的全部 $e$ 个方向，含重复。再用
$$
        g^M u^C=g^C\,\xi^C A_r(x_r)^C,\qquad C\ge e ,
$$
得到 $g^M u^C R^{e_0}$ 是 (1) 左边的倍数加上 $g^{M+2}$ 的倍数。若 $e=0$ 取空积为 1。由于 $\xi,\eta$ 均在 $(g)$ 内，局部环上分母不为零的表达式都能在这对根处取值。由此得到 (3) 在该分量上的表示。

**次数。** 代入 $\xi,\eta$ 时只需 (1) 中局部系数的总阶至多 $M+1$ 的 Taylor 多项式。这些系数可取在 $\mathbb F_p$ 中。上述所有根、单位的逆及 $L_1,L_2$ 的 $u,v$ 次数有统一常数上界，因为模 $g^{M+2}$ 运算，根的第 $d$ 阶修正也只花 $d$ 次。用 $x,y$ 各自的 Lagrange 插值合并分量。以 $x$ 为例，其基式为 $\prod_{r'\ne r}(x-x_{r'})/(x_r-x_{r'})$。虽然有 $N-1$ 个因子，但模 $g^{M+2}$ 后它在 $g$ 的第 $d$ 次项对 $u$ 的次数至多为 $d$。故所求 $A_{ij}$ 有声明的全部界。最后对 (3) 左边减去求和部分，按首一式 $D_x,D_y$ 依次取余。每次选用 $gu$ 或 $gv$ 都使对应的 $x$ 或 $y$ 次数至少下降 $N$，所以总次数 $O(k)$ 只会用到 $O(1)$ 次。余式的系数按刚才的计算被 $g^{M+2}$ 整除，除去这项得到 $Z$。这就证明了 (3)。

## 4. 两个标量的构造

取[两批平移证明第 2 节](subpower.md#2-witt-次数和普通次数)的构造。普通变量仍写作 $x,y,g,u,v$，用 $\mathbf Z$ 指四个 Witt 变量。在标签
$$
          P_N(X)=G_z U,\qquad P_N(Y)=G_z V,\qquad U\ne0
$$
处，把普通变量取为 $(X,Y,G_z,U,V)$，把 $\mathbf Z$ 的中心取为四个整数 $(X,Y,U,V)$。在普通增量为零、Witt 增量权重严格小于 $p$ 的范围内，用 $\equiv$ 表示相等。有
$$
 F_{\iota,\alpha}\equiv g^{108}\mathcal L_{\iota,\alpha},\qquad
 B_0(x-i,y-j)\equiv\sum_\alpha \mathcal R_{\iota,\alpha}F_{\iota,\alpha},
 \qquad \iota=(i,j)\in\{0,\ldots,2q\}^2 .\tag{4}
$$
这里 $B_0\ne0$ 且次数至多 $Ak$，$F_{\iota,\alpha}$ 只用普通 $x,y$ 和 Witt 变量，普通次数至多 $104N+200000$。各因子 Witt 次数均为 $O(p)$，普通 $x,y$ 次数 $O(k)$，$g,u,v$ 指数的绝对值为 $O(1)$。只允许 $u$ 有负指数，等式用于固定有限组标签，$p$ 可充分大。上面 $2q\le k/50$ 保证所有平移可用。

对每个 $p$，按目标处是否有非零的 $F_{\iota,\alpha}$ 分成两类。保留较大的一类，沿无穷多个 $p$ 使所保留的目标集合和类别不变。下面得到两个标量 $\Phi_a,\Phi_b$，满足
$$
 \begin{gathered}
   \Phi_a\equiv\Phi_b,\quad
   \Phi_a\ne0 \text{ 在每个保留目标的中心},\quad
   g^{M+110}\mid\Phi_b,\\
   \deg_\omega\Phi_a\le(M+108+1/4)k,\qquad
       \omega(x)=\omega(y)=1,\quad\omega(g)=k . \tag{5}
 \end{gathered}
$$
权重只计算这三个普通变量。两侧的 $u,v$ 次数均为 $O(1)$、Witt 次数 $O(p)$，第二侧的普通权重次数为 $O(k)$。

* 若在每个保留目标处均可找到非零的 $F_{\iota,\alpha}$，取一个线性组合 $F$ 在这些目标全部非零，令 $\mathcal L$ 为相应的线性组合。取 $\Phi_a=g^{M+2}F,\ \Phi_b=g^{M+110}\mathcal L$。
* 若保留目标处的 $F_{\iota,\alpha}$ 全部为零，用 $B_0$ 作 (3) 中的 $B$，再用 (4)。把 $g^{108} A_{ij}\mathcal R_{\iota,\alpha}$ 按 $D_x,D_y$ 取余，所得式子再按 $g$ 次数拆为
  $$
       L_{\iota,\alpha}+g^{M+2}Q_{\iota,\alpha},\qquad
       \deg_x L_{\iota,\alpha},\deg_y L_{\iota,\alpha}<N,\quad
       \deg_g L_{\iota,\alpha}\le M+1 .
  $$
  这是允许的，因为现在普通增量为零。所有次数界和第 3 节末尾一样保留。取
  $$
  \begin{aligned}
   \Phi_a&=g^{M+108}u^C R^{e_0}-\sum_{\iota,\alpha}L_{\iota,\alpha}F_{\iota,\alpha},\\
   \Phi_b&=g^{M+110}\left(Z+\sum_{\iota,\alpha}Q_{\iota,\alpha}\mathcal L_{\iota,\alpha}\right).
  \end{aligned}
  $$
  由 (3) 乘 $g^{108}$ 即得 $\Phi_a\equiv\Phi_b$。目标处求和为零，首项由 (2) 非零。首项权重至多 $(M+108+1/10)k$，求和项权重至多 $(M+1)k+106N+200000$，因 $N/k\to1$，得到 (5)。

两种情形最后都同乘 $u^{O(1)}$ 清分母。不再需要对 $\Phi$ 里的系数作高度估计，因为这里仅在 $\mathbb F_p$ 上构造证书。

## 5. 在普通和 Witt 增量上同时放大

取 $\rho>0$ 充分小，$T$ 充分大，$J=\lfloor\rho T\rfloor,\ j_0=\lfloor J/2\rfloor,\ j_*=\lfloor2\rho T\rfloor$。在所有标签处，令 $\simeq$ 表示普通总阶至 $J$、Witt 增量权重至 $\rho Tp$ 的两组系数相等。因 $\Phi_a-\Phi_b$ 的每一项都含普通增量或至少有 Witt 权重 $p$，它的 $j_*+1$ 次幂在此范围内为零。令
$$
   \Psi_a=\Phi_a^T,\qquad
   \Psi_b=\sum_{d=0}^{j_*}\binom{T}{d}
                     \Phi_b^{T-d}(\Phi_a-\Phi_b)^d .
$$
则 $\Psi_a\simeq\Psi_b$，前者在每个保留目标的中心非零，后者含因子 $h_b=g^{(M+110)(T-j_*)}$。取 $h_a=1$。两者的 Witt 次数均为 $O(Tp)$，普通权重次数分别至多 $(M+108+1/4)kT$ 和 $C_2kT$，$u,v$ 次数至多 $C_2T$，其中 $C_2$ 为与 $\rho$ 无关的常数。

可直接接到[矩阵构造](subpower.md#5-矩阵引理的检验)。具体地，原式 (14) 只留单位行，令 $d_0=1$，两侧权重上限分别改为 $(M+108+1/4)kT$ 和 $C_2 kT$ 再加原来的 $B_{\rm extra}$。此时
$$
 r=O(k^2 T^5),\qquad d'=\binom{5+j_0}5,\qquad
 d\gg(l+1)^2 T^5 .
$$
普通目标选择与求逆所需的 $x,y$ 次数不超过 $2(l+1)(J+1)$，另有逆的权重费用至多 $kJ$。两侧的单项式范围都能容纳这一选择和任意 $j_0$ 阶系数，合并后均满列秩。$\log\|S_1\|_\infty$ 以 $ST$ 为单位至多 $M+108+1/4+\rho+o(1)$。第二侧所有目标共同可提出 $G^{(M+110)(T-j_*)-j_0}$，其对数以同一单位至少为 $M+110-(2M+221)\rho+o(1)$。故可先固定足够大的 $C_H$ 控制两边高度，再取 $(2M+222)\rho<1/4$，使矩阵引理的节省量至少为 $ST$。可取 $\zeta=1/(2C_H)$。

取[多目标引理](transport.md#1-陈述与参数)给出的 $\eta$，再令 $l=\lfloor k^{1-\eta}\rfloor$，行列比仍满足 $\log(r/d)\le3\eta\log k$。辅助标签取[原来的小整数代表](subpower.md#32-辅助标签和数值行)，用同样的普通 Taylor 平移矩阵模拟，无需再定义其他数值行。令 $\Omega_t$ 等于目标上的共同截断值，按[原来的单项式取系数](subpower.md#53-同一张证书)即给出证书。无穷多个证书素数的同一目标子集已在第 4 节固定。这些数据在 $\log H/(\log k)^{2/3}\to\infty$ 时仍导致矛盾。

这条替代证明说明，在大特征中把全部假想解点平移后，即使初选的 Witt 插值式在这些点恰好全部为零，也能以两个标量完成非消失步骤。模拟中仍有 $O(kT\log\ell)$ 的高度开销，目前还没有把所得上界降到[素数和下界](gap.md)以下。

