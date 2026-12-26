# 对许多阶同时作方向插值

这里加强[原来的方向估计](tangent.md)。在一个格点处，同时指定多项式展开中连续多阶的齐次部分。对每个方向赋值，记录整个小邻域上的整除性。这样既能处理重复因子，也能利用每个平移零点的重数。证明只用整数多项式和初等素数估计。这是研究推导，未经独立复核或 Lean 核验。

## 1. 陈述与参数

设有一列[原题](README.md)的解，$k\to\infty$。写
$$
 K=\log(2k),\quad H=\log n,\quad S=kH,\quad G=P_k(n),\quad
 P=(n,m),\qquad P_i(X)=\prod_{j=1}^i(X+j).
$$
由[距离下界](gap.md)，$K=o(H)$，$1/k<m/n-1<2/k$，$\log G\ge S$。分别在两段中选择使 $p$ 进赋值最大的两个位置 $i_p,j_p$，令
$$
 a_p=\min(v_p(n+i_p),v_p(m+j_p)),\qquad
 u_p=\big((n+i_p)/p^{a_p},(m+j_p)/p^{a_p}\big).
$$
记 $h(F)=\log\|F\|$，范数为系数绝对值之和。对非零**本原**整系数二元齐次式 $F$、次数 $t\ge1$，写 $F^{[\nu]}(X)=[Z^\nu]F(X+Z)$，这里 $X,Z$ 各有两个坐标。令
$$
 \lambda_p(F)=\min_\nu\{v_p(F^{[\nu]}(u_p))+|\nu|a_p\},\qquad
 \omega_l(F)=\frac{1}{l S}\sum_p\min(l a_p,\lambda_p(F))\log p .
$$
若 $a_p=0$，此项为零。对任意正整数 $l$，令 $x=t/l$，则
$$
 \boxed{\displaystyle
 \omega_l(F)\ll
     \left(\frac{x^3}{k}\right)^{1/6}
    +\left(\frac{x^4}{H}\right)^{1/8}
    +\left(\frac{x^3 h(F)}{l S}\right)^{1/8}.}                         \tag{1}
$$
常数绝对。[固定次数的另一种插值方法](cost.md)在检验函数值时给出了最优的系数主项。这里的估计允许次数增长。$l=1$ 时，截断后只看常数项，恢复原先的方向权重。取 $l$ 任意大则可用于[在配对点规定任意重数的曲线](multiplicity.md)。若 $F$ 有内容，可先约去，损失至多是内容的对数除以 $lS$。

**反设。** 若 (1) 不成立，取子列令 $\epsilon=\min(1,\omega_l(F))>0$，使
$$
 x^3=o(k\epsilon^6),\qquad x^4=o(H\epsilon^8),\qquad
 x^3 h(F)=o(l S\epsilon^8).                                          \tag{2}
$$
这可行，因为 $\sum_p a_p\log p\le\log G=(1+o(1))S$。本原性给出 $\lambda_p(F)\le t a_p$，故 $x\ge\epsilon/2$。同时把 $F$ 换为 $F^b$、$l$ 换为 $bl$，$\omega_l(F)$ 与 $x$ 不变，$h(F)/l$ 不增加。事实上 $\lambda_p$ 是 $F(u_p+p^{a_p}Z)$ 各系数的最小赋值，对乘法可加。故可以假定 $\epsilon l\ge10^5$。

下文取整数
$$
 L=\lceil10^5 t/\epsilon\rceil,\quad U=J=\lfloor\epsilon l/100\rfloor,\quad
 r=\lfloor\epsilon k l/(100 L)\rfloor,\quad N=k+r,\quad
 M=L+U+2,\quad D=NM .
$$
于是 $L\asymp lx/\epsilon,\ L\ge 50000 l,\ r\asymp k\epsilon^2/x,\ r\le k/10$，且 $r^2/k\to\infty$。最后一项由 $x^3=o(k\epsilon^6)$ 得到。$D$ 不设相对于 $k$ 的上限。

## 2. 分层插值与分母

置 $B_i(X)=P_i(X)/i!=\binom{X+i}{i}$，包含 $B_0=1$。构造
$$
 W(X,Y)=(N!)^M
 \sum_{\substack{a,b\ge0,\ L\le a+b\le L+U\\0\le i,j<N}}
 c_{abij}\, B_N(X)^a B_N(Y)^b B_i(X) B_j(Y),                        \tag{3}
$$
其中 $c_{abij}$ 为整数。$W$ 为整系数，次数不超过 $D$。各项的最高次单项式是不同的 $X^{Na+i}Y^{Nb+j}$，所以非零系数向量给出非零多项式。在 $(-s,-v)$，$1\le s,v\le N$，按增量 $(X,Y)$ 展开 $W$，将 $d$ 次齐次部分记为 $W_{sv,d}$。它在 $d<L$ 时自动为零。

我们可同时做到
$$
 \begin{split}
 &F\mid W_{sv,L+e}\quad (1\le s,v\le N,\quad 0\le e<l),\\
 &W\ne0,\qquad \mathcal B:=\log\sum|c_{abij}|
                  \ll k L+\epsilon^{-1}h(F).
 \end{split}                                                         \tag{4}
$$
下面核对高度。令 $\mathcal L=\operatorname{lcm}(1,\ldots,N)$。$B_i(-s+X)$ 的 $q$ 次系数的分母整除 $\mathcal L^q$。事实上
$$
 B_i(-s+X)=\sum_{v=0}^i\binom{i-s}{i-v}\binom Xv,\qquad
 \binom Xv=\frac{(-1)^{v-1}X}{v}\prod_{j=1}^{v-1}(1-X/j)
 \quad(v\ge1).
$$
第一式中整数上标允许为负数。另一方面 $\|B_i(-s+X)\|\le(N+1)^i/i!\le\exp(N+1)$。所以将 $W_{sv,L+e}$ 乘以 $\mathcal L^{L+e}/(N!)^M$ 后，系数是关于 $c_{abij}$ 的整数线性式，矩阵元素的对数上界为 $O(kL)$。这里用到 $\log\mathcal L=O(k)$。

对每个这样的齐次部分，要求放大后的多项式等于 $F Q_{sv,e}$，其中 $Q_{sv,e}$ 为次数 $L+e-t$ 的待定整系数齐次式。$c$ 的未知数有
$$
 A_1=N^2\sum_{d=L}^{L+U}(d+1)\ge N^2\epsilon l L/100.
$$
设商的未知数有 $A_2$ 个，方程有 $A_3$ 条，则 $A_3-A_2=N^2lt<A_1/2$，且 $A_2\ll N^2l L$。

取充分大的绝对常数 $C$，记 $B_1=C kL,\ B_2=h(F)+C\log(2kL)$。让第一组未知数分别取 $0$ 至 $\lfloor e^T\rfloor$，第二组分别取 $0$ 至 $\lfloor\exp(T+B_1-B_2)\rfloor$。当 $T\ge B_2$ 时，每条方程两边之差至多有 $\exp(T+B_1)$ 个不同值。若
$$
 (A_1+A_2-A_3)T>(A_3-A_2)B_1+A_2B_2,
$$
则两种选择给出同一个差向量。相减所得 $c$ 非零，因为 $F\ne0$。可取 $T\ll kL+\epsilon^{-1}h(F)$，这里 $\epsilon^{-1}\log(2kL)\ll kL$ 由 (2) 及 $x\ge\epsilon/2$ 得到。更具体地，$k\epsilon^3\to\infty$，而 $\log(2kL)\le\log(2k)+L$。因此 (4) 成立。由于 $F$ 本原，未放大的整系数齐次部分也在整数环内被 $F$ 整除。

## 3. 所有平移上的高重零点

对 $0\le u,v<r$，在 $P'=(n-u,m-v)$ 处，两个 $P_N$ 分别包含原来的两段。我们要证
$$
                      \operatorname{ord}_{P'}W\ge J.                 \tag{5}
$$
对每个素数记 $a=a_p,\ b_p=\lfloor\log_p N\rfloor,\ g_p=v_p(G)$。去掉每段中选定的因子后，余下乘积的赋值至多为 $v_p((k-1)!)$，因为对每个素数幂可逐个计数。两段原来的乘积分别是 $G,4G$，故
$$
                   g_p\le v_p((k-1)!)+a .                            \tag{6}
$$

固定 $z=|\nu|<J$。我们证明
$$
 v_p(W^{[\nu]}(P'))\ge
 Lg_p+\min(l a,\lambda_p(F))-2z a-(L+l)b_p .                       \tag{7}
$$

若 $a\le b_p$，在 (3) 每项中先保留 $L$ 个未经阶乘归一化的 $P_N$ 因子，余下部分是整数多项式。对任意整数 $c$，$P_N(c+T)$ 的 $q$ 次系数的赋值至少为 $v_p(N!)-q b_p$。因为每项去掉了 $q$ 个因子，在每级 $p^d\le N$ 最多少了 $q$ 个倍数。这给出下界 $L(g_p-a)-z b_p$，由 $a\le b_p,\ 2z\le l$ 可推出 (7)。

若 $a>b_p$，取 $s=i_p+u,\ v'=j_p+v$。此时 $P'=(-s,-v')+p^a u_p$。在 $-s$ 处展开，$P_N$ 的一次系数为 $\pm(N-1)!/\binom{N-1}{s-1}$，赋值至少为 $g_p-a-b_p$。这里每一级素数幂对二项式系数赋值的贡献至多是 1。之后每升一次，赋值下界至多损失 $b_p$，因为相当于再去掉一个非零下标差。对 $-v'$ 也一样。因此
$$
 v_p(W_{sv',L+e})\ \ge\ L(g_p-a)-(L+e)b_p
$$
对所有 $e\ge0$ 成立，左侧取系数最小赋值。若 $e<l$，按 (4) 除去 $F$ 后商仍满足同一下界，由本原性及模 $p$ 乘法即得。对 $F$ 取总阶数不超过 $z$ 的 Hasse 导数后在 $u_p$ 代入，赋值至少为 $\lambda_p(F)-za$。用乘法法则和齐次性，$e<l$ 的部分对 $W^{[\nu]}(P')$ 的贡献赋值至少为
$$
 Lg_p+e(a-b_p)-Lb_p+\lambda_p(F)-2za .
$$
若 $e\ge l$，不用 (4)，直接得下界 $Lg_p+e(a-b_p)-Lb_p-za$。因 $a>b_p$，两种情形都给出 (7)。

若这个导数值非零，将 (7) 乘以 $\log p$ 求和，得到
$$
 \log|W^{[\nu]}(P')|
 \ge L\log G+\epsilon l S-2J\log G-O(kL).
$$
反过来，(3) 的每项清去分母后有 $M$ 个因子，每个要么是 $N!$，要么是 $(N!/i!)P_i$，$i\le N$。在 $P'$ 附近展开，每个因子系数和至多为 $(3n)^N$，故
$$
 \log|W^{[\nu]}(P')|\le D H+O(D)+\mathcal B .
$$
有 $D-kL=r L+N(U+2)\le\epsilon k l/20$。由 (2)、(4) 得 $kL+\mathcal B=o(\epsilon l S)$，上下界矛盾。这就证明了 (5)。

## 4. 排除由直线承担大部分重数的情形

记 $\mathcal P$ 为 (5) 的 $r^2$ 个点。只经过一个目标点的有理直线因子，按重数求和后总贡献至多 $D$。经过至少两个目标点的直线可取本原方程 $aX+bY+c=0$，其中 $\gcd(a,b)=1$，$|a|,|b|\le r$。由 $1/k<m/n-1<2/k$，当 $a+b\ne0$ 有 $|an+bm|\ge n-2rn/k$，否则 $|an+bm|\ge n/k$。所以 $n/(2k)\le |c|\le 4kn$。

我们证明后面这类直线的个数按重数计算至多为
$$
                         O((D+\mathcal B)/H).                       \tag{8}
$$
取整数 $1\le s,v\le N$，令 $j_{sv}=\operatorname{ord}_{(s,v)}W$，在 $W(s+T,v+Z)$ 的 $j_{sv}$ 次部分中任选一个非零系数 $w_{sv}$。在 (3) 中看清分母后的 $M$ 个因子。对 $i\le N$，有
$$
 (N!/i!)\|P_i(s+T)\|\le N^{N-i}(3N)^i .
$$
故 $\log|w_{sv}|\le DK+O(D)+\mathcal B$。对 $p\le N$，在 $W(s+pT,v+pZ)$ 中，每个因子 $(N!/i!)P_i$ 都至少提供 $\lfloor N/p\rfloor$ 次 $p$，因为 $i$ 个连续整数至少有 $\lfloor i/p\rfloor$ 个倍数，剩余由 $N!/i!$ 提供。于是
$$
 v_p(w_{sv})+j_{sv}\ge M\lfloor N/p\rfloor .
$$
利用 $\sum_{p\le N}\log p=O(N)$ 和 $\sum_{p\le N}(\log p)/p=\log N+O(1)$，得到
$$
 \log|w_{sv}|-\sum_{p\le N} v_p(w_{sv})\log p
            \ \le\ \mathcal B+O(D+N j_{sv}).                         \tag{9}
$$
两项初等素数估计的推导见[阶乘与结果式](factorial.md#3-同一批系数在实数与小素数处的界)。

所有待数直线的值 $as+bv+c$ 都非零，故它们的乘积按重数整除 $w_{sv}$。在 $s,v$ 上取平均。每条直线的值的绝对值的对数为 $H+O(K)$。对每个 $p\le N$ 可选取一个系数是单位的坐标，逐级计数，其小素数部分的对数平均至多
$$
 \sum_{p\le N}\left(\frac{\log p}{p-1}+
                    \frac{\log(5kn)}N\right)
               =O(K+H/K)=o(H).
$$
又 $\sum_{s,v}j_{sv}\le ND$。可先除去所有 $X-s$ 因子，将它们各自对总和的贡献按 $N$ 计，再在各个 $X=s$ 上对剩余的非零一元式使用根的重数和上界。故 (9) 取平均即得 (8)。

每条直线最多覆盖 $r$ 个目标点，故由直线提供的重数总和至多
$$
 D+O\big(r(D+\mathcal B)/H\big)=o(r^2 J).                           \tag{10}
$$
这里 $D/(r^2 J)\ll x^3/(k\epsilon^6)$，而 $(D+\mathcal B)/(r J H)\ll x^2/(\epsilon^4 H)+x h(F)/(\epsilon^4 lS)$，由 (2) 及 $x\ge\epsilon/2$ 可知均趋于零。

## 5. 给平移再加一个不定元

设 $V$ 遍历 $W$ 的本原不可约非线性因子，符号相反视为同一种，指数记为 $e_V$。对每个目标点 $Q$，取整数权重 $0\le w_{Q,V}\le e_V\operatorname{ord}_Q V$，使这些权重之和为 $J$ 与该点所有非线性重数之和的较小者。由 (5)、(10)，总量 $T=\sum_{Q,V}w_{Q,V}=(1-o(1))r^2J$。只依赖 $X$ 的非线性不可约因子没有有理根，所以有正权重的因子都依赖 $Y$。由此 $d=\deg_Y W\ge1$。

在所有整数向量 $v=(v_1,v_2)$，$|v_i|<r$ 中均匀选一个。取
$$
 \mathcal R_v(X,Z)=\operatorname{Res}_Y
       \big(W(X,Y),\,W(X+v_1,Y+v_2+Z)\big).
$$
这是非零多项式，因为在 $\mathbb Q(X)$ 的代数闭包里，两组有限根的差无法等于不定元 $Z$ 加常数。令 $j(v)$ 为最低非零的 $Z$ 次数，$A_v(X)=[Z^{j(v)}]\mathcal R_v$。

**计入不同因子的交数。** 设 $Q,Q+v\in\mathcal P$。对 $Q$ 处的 $V$ 和 $Q+v$ 处的 $V'$，若 $V$ 与 $V'(X+v_1,Y+v_2)$ 不成比例，则这一对因子按指数计算后会给 $A_v(X)$ 在 $X=Q_1$ 的零点重数提供至少 $w_{Q,V}w_{Q+v,V'}$。同一横坐标上各点的贡献可以相加。

这里给出最后一句所需的结果式事实。设两个互素的多项式 $A,B$ 在同一横坐标 $X=c$ 有若干个不同公共点 $(c,b_i)$，各点重数为 $m_i,n_i$，且 $A(c,Y),B(c,Y)$ 都不恒为零。则
$$
  \operatorname{ord}_{X=c}\operatorname{Res}_Y(A,B)
                   \ \ge\ \sum_i m_i n_i .                         \tag{11}
$$
考虑 Sylvester 映射，输出为次数小于 $\deg_Y A+\deg_Y B$ 的多项式，把前 $\sum_i(m_i+n_i)$ 个输出坐标取为各 $b_i$ 处第 $0,\ldots,m_i+n_i-1$ 个 Taylor 系数。由一元中国剩余定理这些坐标独立，补成常数可逆换基。为同时选取输入坐标，可以在乘 $A$ 的一侧对各 $b_i$ 选前 $n_i$ 个 Taylor 系数，在乘 $B$ 的一侧选前 $m_i$ 个，分别补成基。这里用到 $\sum_i m_i\le\deg_Y A,\sum_i n_i\le\deg_Y B$。

第 $i$ 组输出的第 $q$ 行作用到乘 $A$ 一侧的某一列时，若这一列的输入多项式在 $b_i$ 的阶为 $a$，则元素被 $(X-c)^{(m_i+a-q)_+}$ 整除。乘 $B$ 一侧同理。前一侧属于本组的列可取 $a=0,\ldots,n_i-1$，其余列都有 $a\ge n_i$。后一侧同理。故在一个非零行列式项中，这 $m_i+n_i$ 行所取列的权值 $m_i+a$ 或 $n_i+a$ 之和至少为
$$
 \sum_{a=0}^{n_i-1}(m_i+a)+\sum_{a=0}^{m_i-1}(n_i+a).
$$
减去 $\sum_{q=0}^{m_i+n_i-1}q$ 后恰为 $m_i n_i$，求和得到 (11)。

现在把 $\mathcal R_v$ 按两个输入的不可约因子相乘展开。对每一对因子取其结果式的首个非零 $Z$ 系数，再相乘得到 $A_v$，包括不依赖 $Y$ 的因子给出的标量。前述不同因子在 $Z=0$ 的结果式非零，可应用 (11)。成比例的因子另有首个非零系数，也为整数多项式，无须计算它在目标点的重数。

**没有被计入的部分。** 对每个 $(Q,V)$，看平移到原点后的多项式 $V(Q+(X,Y))$，忽略非零常数倍。具有同一多项式的所有 $(Q,V)$ 的权重之和不超过 $D$。事实上，同一个 $V$ 不可能在两个不同点给出同一多项式。否则比较最高次项后，$V$ 在一个非零平移下保持不变。它经过一个有理点，因而反复平移给出同一条有理直线上的无限多个零点，与不可约性矛盾。于是这一组的权重至多是 $\sum_V e_V\deg V\le D$。

把点和因子的有序对全部配对，每一对点恰好确定一个 $v$。所有乘积权重的和为 $T^2$。其中因两因子平移后成比例而损失的量至多为各组总权重的平方和，即至多 $DT=o(T^2)$。令 $b(v)$ 为上述计入部分在平移 $v$ 下的乘积权重之和。于是
$$
 \mathbb E_v b(v)\gg r^2 J^2,\qquad
 b(v)\le r^2 J^2.                                                     \tag{12}
$$
还存在首一整数多项式 $M_v(X)$，其根均为这些目标点的横坐标，$\deg M_v=b(v)$ 且 $M_v\mid A_v$。

## 6. 首个非零系数的位置

证明
$$
                         \mathbb E_v j(v)\ll D^2/k.                  \tag{13}
$$
这里要对所有因子计数，即使从未经过任何有理点。为此在 $\mathbb C[X,Y]$ 分解 $W$，下文 $V,V'$ 改指复不可约因子，其在 $W$ 中的指数仍写作 $e_V,e_{V'}$。不依赖 $Y$ 的因子对 $j(v)$ 没有贡献。每一对平移后成比例的因子贡献恰好
$$
                     e_V e_{V'}\deg_Y V .
$$
这是因为在 $\mathbb C(X)$ 上不可约因子可分，两个相同多项式的各个根与自身相差零，各对应一个 $Z$，其余根差非零。

若 $V$ 为非线性因子，给定 $V,V'$，至多有一个这样的 $v$。证明仍用第 5 节的反复平移，在复数域任选零点即可。所以这些项对平均值的总贡献为 $O(D^2/r^2)$。

对不垂直的直线因子 $Y-aX-b$，其指数记为 $e_{a,b}$。关键是
$$
                       \sum_{a,b}(e_{a,b}-M)_+\le N(U+1).           \tag{14}
$$
令 $a_0$ 为 (3) 中非零项的最小 $B_N(X)$ 指数。先除去 $B_N(X)^{a_0}$，再代入某个 $X=-s$，$1\le s\le N$，可得到非零的一元多项式。确实，$a=a_0$ 的余项关于 $X$ 的次数小于 $N$，且由不同的最高次单项式可知非零。代入后式子包含 $B_N(Y)^{(L-a_0)_+}$，剩余次数不超过 $N(U+1)$。前者在任何一点重数至多 $L\le M$。每个不垂直的直线因子都保留为一次因子，即使若干因子在该处合到同一个根，也有 $\sum_j(e_j-M)_+\le(\sum_j e_j-M)_+$。于是得到 (14)。

把每条直线的指数分为 $\min(e_{a,b},M)$ 和超出部分。对固定 $v$，一个因子只能匹配一个因子，所以乘积中至少有一份来自截断部分的总量至多为 $2MD$。若两份都是超出部分，固定两条直线后，给定 $v_1$ 至多一个 $v_2$ 可匹配。故 (14) 给出
$$
 \mathbb E_v j(v)\ll D^2/r^2+MD+N^2(U+1)^2/r\ll D^2/k,
$$
因为 $r^2\gg k$，$N\asymp k$，$(U+1)/M\ll r/k$。这证明 (13)。

由 (12) 中的上界和平均下界，有固定正比例的平移满足 $b(v)\gg r^2J^2$。再用 (13) 和 Markov 不等式，可固定一个平移同时满足
$$
                  b(v)\gg r^2J^2,\qquad j(v)\ll D^2/k .             \tag{15}
$$

## 7. 同一个非零整数的上下界

现在固定 (15) 的 $v$。写 $j_c=\operatorname{ord}_{X=c} A_v$，其中 $1\le c\le N$。取
$$
     a_c=[T^{j_c}Z^{j(v)}]\mathcal R_v(c+T,Z)\ne0 .
$$
对两个输入式在 $X=c+T$ 处的 $Y^i$ 系数，关于 $T,Z$ 的系数和至多为 $\exp(\mathcal B+O(D))(2k)^{D-i}$。这由 (3) 清分母后，将 $Y$ 换成 $2kY$ 再除回 $(2k)^i$ 得到。相应的 $X$ 次数上界为 $D-i$。Sylvester 行列式中每个乘积项的 $2d$ 个下标 $i$ 之和为 $d^2$，因为输出行号总和减去两组输入列的平移量总和恰好为此值。用 $(2d)!$ 估计项数，其对数为 $O(D^2)$。因此
$$
 \deg A_v\le2dD-d^2\le D^2,\qquad
 \log |a_c|\le(2dD-d^2)K+O(D^2+d\mathcal B).                        \tag{16}
$$

对素数 $p\le N$ 同时将 $T,Z$ 换为 $pT,pZ$。两个输入式都属于理想
$$
        (p,Y^p-Y)^{M\lfloor N/p\rfloor}
                      \quad\text{于 }\mathbb Z[T,Z,Y].
$$
理由与第 4 节一致，含 $Y$ 的 $i$ 个连续因子中每 $p$ 个的乘积均模 $p$ 化为 $Y^p-Y$。这里要用 $pZ$ 使额外的平移不破坏这个同余。

写 $B=Y^p-Y$，以 $Y^{i\bmod p} B^{\lfloor i/p\rfloor}$ 为两个输入空间和输出空间的首一基，换基行列式为 1。乘以一个属于 $(p,B)^q$ 的多项式，在输入列 $i$、输出行 $j$ 的系数至少有赋值 $q+\lfloor i/p\rfloor-\lfloor j/p\rfloor$。只需将 $(p,B)^q$ 的生成元 $p^{q-a}B^a$ 逐项作用到基上，利用 $B^a$ 使基下标增加 $pa$，再注意乘任意整系数多项式不会减少理想的幂次。故
$$
 \begin{split}
 v_p(a_c)+j_c+j(v)
 &\ge 2dM\lfloor N/p\rfloor
       +2\sum_{i<d}\lfloor i/p\rfloor-\sum_{j<2d}\lfloor j/p\rfloor\\
 &\ge (2dD-d^2)/p-2d(M+1).
 \end{split}
$$
乘以 $\log p$ 合计，由 (15) 得
$$
 \sum_{p\le N}v_p(a_c)\log p
       \ge(2dD-d^2)K-O(D^2+N j_c).                                  \tag{17}
$$
这里的 $O(D^2)$ 包括 $O(Nj(v))$，这正是第 6 节控制重合因子的用途。

按 (12) 之后的整除关系，$M_v(c)\mid a_c$，因为 $c$ 与全部目标点的横坐标都不同。按重数计每一个根 $u$，$\log|c-u|=H+o(1)$，小素数部分的对数在 $1\le c\le N$ 上的平均值为 $O(K+H/K)=o(H)$，同第 4 节。将 (17) 从 (16) 的上界中扣除，再对 $c$ 平均，注意 $\sum_c j_c\le D^2$，便得
$$
 r^2 J^2 H\ll b(v) H\ll D^2+d\mathcal B .
$$
然而由 (2)、(4)，
$$
 \frac{D^2+D\mathcal B}{r^2 J^2 H}
 \ll \frac{x^4}{\epsilon^8 H}
        +\frac{x^3 h(F)}{\epsilon^8 l S}=o(1).
$$
矛盾。这证明了 (1)。
