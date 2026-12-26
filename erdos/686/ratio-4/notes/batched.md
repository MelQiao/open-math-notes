# 变化长度的多项式高度界

**研究稿。** 采用 [V 的有限矩阵方法](translated.md#4-使用的有限矩阵定理)，可以进一步推出下列渐近结论。令 $P_k(X)=\prod_{j=1}^k(X+j)$。若 $m\ge n+k$，$P_k(m)=4P_k(n)$，则对充分大的 $k$，
$$
                  \log n\le k^C \tag{1}
$$
其中 $C$ 是绝对常数。只用 V 定理 3.1 和引理 5.4 **原陈述**的门槛，先得到 $\log n\le \exp(C(\log k)^2)$。再按下文第 6 节核对 V 证明中的数值要求，可得 (1)。没有把 $C$ 算成可供枚举的数字。本文是书面推导，未经同行评审、外部证明复查或 Lean 形式化。

这个界是对**单独一组解**的限制。偶数已另有[较小的初等界](even.md)，[两批平移的后续研究稿](subpower.md)还用多目标矩阵引理加强了两种奇偶性的渐近界。式 (1) 还容许任意大的 $k$，也没有排除 $k=7$ 的单独一组解。

## 1. 从一组格关系改为同时使用很多组

下文沿用 [translated.md](translated.md) 的记号和第 2 节的 Witt 插值结论。这里不需要该文的反设 (2)。假设有一列解满足 $k\to\infty$，
$$
 H=\log n,\quad S=kH,\qquad \frac{\log H}{\log k}\longrightarrow\infty . \tag{2}
$$
如只用 V 原门槛，就把最后一个分母换成 $(\log k)^2$。记
$$
 l=\lfloor k/20\rfloor,\quad \mathcal I=\{0,\ldots,l\}^2,\quad
 P_\iota=(n-i,m-j)\ \ (\iota=(i,j)\in\mathcal I),\qquad g_*=P_k(n).
$$
对 $P_\iota$ 用下标对，对连乘多项式用整数下标。$T$ 是稍后选择的整数，$T\asymp S$，故 $\log(kT)=o(H)$。$\partial^{[\gamma]}W(P)$ 表示 $W(P+u)$ 中 $u^\gamma$ 的系数，采用普通加法。$|\gamma|$ 指各分量之和。$\|W\|$ 表示多项式系数的绝对值之和。

矩阵定理限制的是行数与列数**之比**。这里有两个改动。

* 先把消失条件的阶提高到 $T$ 的固定比例。随后在格中同时取出约 $(kT)^2$ 个向量。这样，即使辅助多项式在目标处消失，它也能给出约 $(kT)^2$ 个独立的证书。
* 把这些格关系组织成数值矩阵，直接纳入矩阵定理的输入。只保留固定个数的共同变量。矩阵列也同时增加，行列数之比最后只有 $k$ 的固定次幂。

### 1.1 带重数的高度估计

**引理。** 固定 $A'\ge1$。若非零整数多项式 $W$ 的总次数至多 $A'kT$，且在每个 $P_\iota$ 都有超过 $T/2$ 的重数，则存在 $c_1=c_1(A')>0$ 使
$$
                 \log\|W\|\ge c_1 ST . \tag{3}
$$

对本原不可约因子 $U$，记其次数为 $d$，各点重数为 $m_\iota$，$M_U=\sum m_\iota$。把重复因子按次数计入。任何一个因子都有 $M_U\le(l+1)d\le kd$。事实上将它限制到每条水平线上即可，水平线因子单独计数。全部重数之和至少 $k^2T/800$。取 $\lambda=1/(1600A')$，则满足 $M_U\ge\lambda kd$ 的因子次数之和至少为 $kT/1600$。

下面对每一个这样的因子证明 $\log\|U\|\gg_{A'}dH$。若 $d=1$，所含格点至少为 $\lambda k$，由[直线情形的证明](translated.md#1-整片平移点的高度)，常数项的绝对值至少为 $c_\lambda n/k$。这用到 $1/k<m/n-1<2/k$。下设 $d\ge2$，记 $N_U$ 为不同零点个数，$D_U=\sum m_\iota(m_\iota-1)$。

先有 $D_U\le 2d^2$，且
$$
 D_U (H-\log 2)\le 2d\log\|U\|+O(d^2\log(2kd)). \tag{4}
$$
改用坐标 $z=x+(k+1)y,y$，各格点的 $z$ 互异且大于 $n/2$。令 $F(z,y)=U(z-(k+1)y,y)$。$F$ 不可能只依赖 $z$，否则不可约性和有一个有理零点就迫使 $d=1$。取非零结果式 $\operatorname{Res}_y(F,F_y)$。它的 $z$ 次数至多 $2d^2$，系数和的对数至多为 (4) 的右侧，直接展开 Sylvester 行列式即可。

在 $m=m_\iota\ge2$ 的点 $(z_0,y_0)$，这个结果式至少有 $m(m-1)$ 重的根。为说明原因，可先把 $y_0$ 移到零，这不改变结果式。设 $q=\deg_y F$。若 $q<m$ 则 $z-z_0$ 整除 $F$，故 $q\ge m$。用升幂列 $0,\ldots,2q-2$ 写 Sylvester 矩阵。在 $y^a F$ 行的第 $j$ 列，$z-z_0$ 的阶至少为 $\max(0,m+a-j)$。在 $y^aF_y$ 行则至少为 $\max(0,m-1+a-j)$。各行的阈值为
$$
 m,m+1,\ldots,m+q-2,\quad m-1,m,\ldots,m+q-2 .
$$
对任一排列，正部之和至少是行阈值和减去列号和，也可只对前若干列用下界。取前 $2m-1$ 列，所选阈值之和至少为最小的 $2m-1$ 个阈值之和，等于 $(m-1)+2\sum_{a=m}^{2m-2}a$。减去 $\sum_{j=0}^{2m-2}j$ 即为 $m(m-1)$。由各根及重数，结果式除去 $z$ 的公因幂后，非零常数项的绝对值至少 $(n/2)^{D_U}$，得到 (4)。

若 $D_U\ge\lambda^2d^2/4$，式 (4) 已足够，因为 $\log(2kd)=o(H)$。否则 $M_U^2\le k^2(D_U+M_U)$ 蕴含 $M_U\ge3\lambda^2d^2/4$，于是 $d\le4k/(3\lambda^2)$。又由 $M_U\le N_U+D_U$ 和[格点界](distribution.md#4-非线性例外曲线不可能承载大部分权重)，
$$
 \lambda kd\le 17d^{4/3} k^{2/3}+2d^2 .
$$
故 $d\gg_\lambda k$。从 $N_U\ge M_U-D_U\ge\lambda^2d^2/2$ 得到 $\gg_\lambda k^2$ 个不同零点。用 [translated.md 第 1 节](translated.md#1-整片平移点的高度)的方块配对，存在一个大小有界的非零整数平移，使 $U$ 和平移后的多项式互素且有 $\gg_\lambda k^2$ 个公共整数零点。对二者作上述坐标替换及消元，得到 $\log\|U\|\gg_\lambda dH$。

最后用 Mahler 测度给出的 $\sum\log\|U\|\le\log\|W\|+A'kT\log4$，重数照计。各项均非负，次数和的下界即给出 (3)。

### 1.2 格转移和投影

取 [translated.md 式 (8)](translated.md#23-消去第二坐标时保持线性次数界) 中的固定正整数 $A$，记
$$
 A'=2A+1,\quad \mathcal J=\{\beta\in\mathbb N^2:|\beta|\le A'kT\},
 \quad N=|\mathcal J|,\quad d_0=\left\lfloor (kT)^2/4\right\rfloor .
$$
选整数 $M>A'+5$，任取 $\log t=(M+o(1))ST$ 的正整数 $t$。存在常数 $0<c<1$，以及一组长度 $d_0$ 的整数行向量 $v_\beta,w_\beta,u_{\iota\gamma}$，满足
$$
\begin{aligned}
 v_\beta &= t w_\beta+
 \sum_{\iota,\ |\gamma|\le T/2}
 \partial^{[\gamma]}(X^{\beta_1}Y^{\beta_2})(P_\iota)\,u_{\iota\gamma},\\
 \|v_\beta\|_\infty&\le t e^{-cST},\qquad
 \|w_\beta\|_\infty\le e^{(A'+1)ST},\qquad 0\le u_{\iota\gamma}<t .
\end{aligned}\tag{5}
$$
最后一项按分量理解。另有以下关键性质。对所有充分大的素数 $p$ 和每一个非零 $B\in\mathbb F_p[X,Y]_{\le Ak}$，下列映射满射，$[C]_\beta$ 表示普通单项式系数，
$$
 \mathbb F_p[X,Y]_{\le kT}\longrightarrow\mathbb F_p^{d_0},
 \qquad L\longmapsto \sum_\beta[B^{2T}L]_\beta v_\beta . \tag{6}
$$

**先取格。** 在 $\mathbb Z^N$ 中取 $t\mathbb Z^N$ 和所有
$(\partial^{[\gamma]}(X^{\beta_1}Y^{\beta_2})(P_\iota))_{\beta\in\mathcal J}$
生成的格 $\Lambda$，其中 $|\gamma|\le T/2$。取 $c<\min(1/4,c_1/5)$。若 $b/t\in\Lambda^*$ 且 $0<\|b\|_2\le e^{3cST}$，则 $b$ 为整数向量。相应系数多项式在格点处直到 $T/2$ 阶的全部 Taylor 系数被 $t$ 整除，且其绝对值至多
$$
 \sqrt N\,e^{3cST}(3n)^{A'kT}<t .
$$
因此全部为零，与 (3) 矛盾。由 [Banaszczyk 的转移不等式，定理 3.2.1](https://cs.nyu.edu/media/publications/bennett_huxley.pdf#page=98)，欧氏球的连续极小值满足 $\lambda_N(\Lambda)\lambda_1(\Lambda^*)\le N$。因 $\log N=o(ST)$，得到 $N$ 个独立的格向量，组成整数矩阵 $V$ 的列，所有元素的绝对值至多 $te^{-2cST}$。

**只用 0 和 1 作投影系数。** 当 $T$ 大于只依赖 $A$ 的常数时，可以在 $\{0,1\}^{N\times d_0}$ 内选出一个固定矩阵 $C$，使 $VC$ 的各行满足 (6)。这一小步无需 $T$ 和 $kH$ 同阶。先在复数上工作，记
$$
 D=\binom{Ak+2}{2},\qquad D_L=\binom{kT+2}{2}.
$$
对于非零 $B$，把各 $B^{2T}X^iY^j$ 的系数行排成矩阵再右乘 $V$，其中 $i+j\le kT$。所得矩阵 $R_B$ 有 $D_L$ 个独立行，因为乘以 $B^{2T}$ 是单射且 $V$ 可逆。各项是关于 $B$ 的 $D$ 个系数的 $2T$ 次齐次式。要让 $R_B C$ 对每个 $B$ 同时列满秩，只须让 $C$ 的列空间避开
$$
 Z=\bigcup_{[B]\in\mathbb P^{D-1}}\ker R_B
$$
中除零以外的向量，并使 $C$ 的列线性无关。

**坏向量的次数。** 满足 $R_B u=0$ 的 $([B],u)$ 构成射影空间上的秩 $N-D_L$ 的向量丛。在每个非零极大子式对应的开集上可直接解出 $D_L$ 个坐标。投影到 $u$ 所得的 $Z$ 不可约且闭，后者用到参数空间是射影的。记 $z=\dim Z,\ \Delta=\deg Z$。对任意正整数 $b_1$，有
$$
 z\le N-D_L+D-1,\qquad
 \Delta\le D\,b_1^{D-1}(1+2T/b_1)^{D_L} . \tag{6a}
$$
取 $z$ 个一般仿射线性方程切 $Z$，得到 $\Delta$ 个不同的点。选 $h\in\mathbb C^N$ 使每个坐标 $h_i$ 避开这批点的相应坐标。代入 $u_i=h_i+w_i^{b_1}$，每个点给出 $b_1^N$ 个不同的 $w$。在 $[B]$ 的每张标准仿射图中，切片方程及 $R_B u=0$ 变成 $z$ 个次数至多 $b_1$ 的方程和 $D_L$ 个次数至多 $b_1+2T$ 的方程。由于 $w$ 只有有限种取值，每个不可约分支只有一个 $w$，即便同一 $w$ 上有无穷多个 $[B]$ 也一样。按[仿射 Bézout 界及其逐次相交证明](https://www.ias.edu/sites/default/files/math/csdm/08-09/zdvir_extractors_for_varieties.pdf#page=7)，所有 $D$ 张图的分支数之和至多 $D b_1^z (b_1+2T)^{D_L}$。这就给出 (6a)。

**逐列选取。** 设已选 $j<d_0$ 个独立列，张成的空间 $E_j$ 满足 $Z\cap E_j=\{0\}$。下一列只需避开 $Z+E_j$ 的闭包。此闭包不可约，维数至多 $z+j$，次数至多 $\Delta$。具体地，$Z\times E_j$ 是次数为 $\Delta$ 的柱体，将它线性映到 $u+e$。对像的闭包取一般互补维数的仿射切片，有限个交点都落在实际像中，因为稠密的可构造像含有开稠密集。拉回切片，每个交点至少对应一个不可约分支，线性方程相交不增加各分支次数之和，故交点数至多为 $\Delta$。

维数 $v$、次数 $d$ 的不可约仿射集至多经过 $d\,2^v$ 个 0 和 1 组成的向量。零维时显然。正维时取一个非常数坐标，分别切在 0 和 1 上，按每次切片的维数下降及分支次数之和至多为 $d$ 归纳。因此本步被排除的列至多 $\Delta 2^{z+j}$ 个。取 $b_1=T^3$，有
$$
 \frac{\log\Delta}{D_L}\le
 \frac{\log D+3(D-1)\log T}{D_L}+\frac{2}{T^2}
     =O_A\left(\frac{1+\log T}{T^2}\right),\quad
 N-z-j\ge D_L-D+1-j\ge D_L/3
$$
对充分大的 $T$ 一致成立。最后一步用了 $d_0\le D_L/2$。所以 $\Delta 2^{z+j}<2^N$，可以一直选满 $d_0$ 列。

**转到素特征。** 固定这个 $C$ 后，$R_B C$ 的 $d_0$ 阶子式在 $[B]$ 的每张标准仿射图上都无公共复零点。由零点定理，它们在每张图上有多项式组合等于 1。固定组合所用的次数，比较系数是有理数上的线性方程组，故可取有理系数组合。清去分母后每张图得到一个非零整数。除去这些整数的素因子，所有图上仍无公共零点，甚至可在代数闭包上检验。这就证明了 (6)。

取 $VC$ 的各行作 $v_\beta$，每项绝对值至多 $Nte^{-2cST}\le te^{-cST}$。按列使用格的定义，将生成元系数分别模 $t$ 约化，得到 $u_{\iota\gamma},w_\beta$。由 (5) 第一行直接估计 $w_\beta$，至多 $O(k^2T^2)$ 项，每项的 Taylor 系数至多 $(3n)^{A'kT}$，故 (5) 成立。

## 2. 共同变量与数值矩阵

仍取 $b=108,\ D_0=M+b$。大正整数 $J_0$ 和小正有理数 $\rho,\eta$ 的次序在第 4 节说明。令
$$
 K=J_0 k,\quad \theta_*=\lceil n^{1/J_0}\rceil,\quad t=\theta_*^{MKT},\quad
 J=\lfloor \rho T\rfloor,\quad j_0=\lfloor J/2\rfloor,\quad j_*=\lfloor 2\rho T\rfloor ,
 \qquad 0<\rho<1/8.
$$
$\log t=(M+o(1))ST$，可取 (5)。只按 [translated.md 第 3.1 至 3.2 节](translated.md#31-编码)保留五个整数 $X,Y,G,U,V$ 的数位和基数。目标是 $(n,m,g_*,1,4)$，其他标签也须满足 $P_k(X)=GU,\ P_k(Y)=GV$。$Z$ 是 Witt 变量，$Z'$ 是相应普通变量，个数均为 $h=O(J_0)$。普通变量中基数 $\Theta$ 和 $X,Y$ 的数位权重为 1，$G,U,V$ 的数位权重为 $k$。用 $x',y',g'$ 等表示解码多项式。记
$$
 d_g=(g')^b,\quad t'=\Theta^{MKT},\qquad P_\iota'=(x'-i,y'-j).
$$
称 $\deg'$ 为普通加权次数，$\deg'_0$ 是把 $\Theta$ 权重改为零后的次数。格关系的数据不引入新的变量。

### 2.1 使数值关系能在目标处作 Taylor 展开

置 $Q_0=\lfloor\eta KT\rfloor$，取 $0<\eta<1$。将 (5) 中的向量按分量展开，
$$
 u_{\iota\gamma'}=\sum_s a_{\iota\gamma's}\theta_*^{sQ_0},
 \qquad 0\le a_{\iota\gamma's}<\theta_*^{Q_0},\quad 0\le s Q_0<MKT .
$$
$s$ 的个数有仅依赖 $M,\eta$ 的上界。对任意非负整数 $r$，取
$$
 H_r(\Theta)=\sum_{j=0}^J\binom rj(\theta_*-\Theta)^j\Theta^{J-j}.
$$
则 $\Theta^rH_r(\Theta)\equiv \Theta^J\theta_*^r\bmod(\Theta-\theta_*)^{J+1}$，由二项式定理即得。定义下列长度 $d_0$ 的**行向量多项式**，其系数全是普通整数，
$$
\begin{aligned}
 \mathcal V_\beta&=\Theta^J v_\beta,\qquad
 \mathcal W_\beta=H_{MKT}(\Theta)w_\beta,\\
 \mathcal U_{\iota\gamma s}
 &= H_{sQ_0}(\Theta)
 \sum_{\gamma'\le\gamma,\ |\gamma'|\le T/2}
 \binom{\gamma}{\gamma'} a_{\iota\gamma's}
 (n-x',m-y')^{\gamma-\gamma'},\qquad |\gamma|\le T .
\end{aligned} \tag{7}
$$
不等式 $\gamma'\le\gamma$ 逐坐标理解。在目标处，按普通变量的总阶比较到 $J$ 阶，有
$$
 \mathcal V_\beta\ \equiv\
 t'\mathcal W_\beta+
 \sum_{\iota,\gamma,s}\Theta^{sQ_0}\mathcal U_{\iota\gamma s}
 \partial^{[\gamma]}(X^{\beta_1}Y^{\beta_2})(P_\iota'). \tag{8}
$$
事实上这是将 (5) 乘 $\Theta^J$，再把 $P_\iota$ 的 Taylor 系数从 $P_\iota'$ 处移过来。被删掉的 $|\gamma|>T$ 项都含有至少 $T+1-\lfloor T/2\rfloor$ 个 $n-x',m-y'$ 因子，在目标处不影响这些阶。

对 (7) 的任意分量，在目标处取**任意阶**的 Taylor 系数，绝对值的对数正部按向量类型分别至多
$$
 \begin{array}{c|ccc}
 &\mathcal V&\mathcal W&\mathcal U\\ \hline
 \text{上界，按 }ST\text{ 为单位}& M-c+o(1)& A'+1+o(1)&\eta+o(1).
 \end{array}\tag{9}
$$
将目标向量加普通增量后用系数和估计即可。$H_r$ 的开销至多 $O_{J_0,M}(kT+TH)$，因为 $r\le MKT$，而 $\theta_*^J$ 对数为 $O(TH)$。一次 $n-x',m-y'$ 的开销为 $O_{J_0}(H)$，另外只需计入二项式系数和及项数。总额是 $o(ST)$。

### 2.2 辅助标签用另外一组数值矩阵

每个模拟素数 $\ell$ 取一个辅助标签，$b_{\rm sim}$ 如 [translated.md 第 4 节](translated.md#4-使用的有限矩阵定理)。避开 $g_*$ 的素因子。按[该文第 5.3 节](translated.md#53-在辅助素数处模拟)构造共同变量，取 $\theta,G$ 模 $\ell^2$ 的正代表，$X,Y$ 除了模 $\ell^2$ 取规定余数，还取模 $G$ 等于 $-1$，由此决定 $U,V$。所有高位数位取余数，再算个位。于是 $z_\ell\equiv z_*\bmod \ell^2$ 且 $\log^+\|z_\ell\|_\infty=O_{J_0}(k\log\ell)$。这里及以下用到 $\log\ell\gg \log(kT)$，在第 5 节核对。

在该标签取 $\mathcal W,\mathcal U$ 为 (7) 各多项式的**系数**模 $\ell^{b_{\rm sim}}$ 的最小非负代表。用 (8) 的右侧**定义**该标签的 $\mathcal V$，作为整系数多项式，故 (8) 对这个标签恒成立。所有辅助数值多项式的普通总次数为 $O_{J_0}(kT)$，各分量系数和的对数正部至多 $O_{J_0}(kT\log\ell)$。这是因为 (7) 的次数为 $O_{J_0}(T)$，取余后单个系数对数不超过 $T\log\ell$，(8) 另需二项式、$O(kT)$ 次解码及平移和 $O(k^2T^2)$ 项求和。隐含常数可依赖早已固定的 $A',M,\eta$。

虽然辅助的 $\mathcal V$ 未直接按系数取余，但在目标普通向量 $z_*'$ 处取到 $J$ 阶的 Taylor 系数，仍与目标版本模 $\ell^{b_{\rm sim}}$ 同余。理由是 (8) 在目标处成立到该阶。$\mathcal U,\mathcal W$ 自然也满足这个同余。

## 3. 在每个证书素数处产生一对矩阵

下面的标量乘子可以依赖任意充分大的证书素数 $p$，但须在目标和所有辅助标签上使用**同一组**。只有 (7)、(8) 中规定的数值行向量可因标签而异。用 $\simeq$ 表示在各自的标签上，Witt 增量的权重至多 $\rho Tp$、普通增量总次数至多 $J$ 的矩形范围内相等。两个截断都给出环商。

### 3.1 把低阶相等放大

采用 [translated.md 第 2、3 节](translated.md#2-两个-witt-向量上的插值)的 $B_0,F_{\iota,\alpha},\mathcal R_{\iota,\alpha},\mathcal L_{\iota,\alpha}$。特别地，$B_0$ 非零且 $\deg B_0\le Ak$。在任一标签上，
$$
 E_{\iota,\alpha}=F_{\iota,\alpha}-d_g\mathcal L_{\iota,\alpha},\qquad
 E_\iota=B_0(P_\iota')-\sum_\alpha\mathcal R_{\iota,\alpha}F_{\iota,\alpha}
$$
的展开中，每项或含普通增量，或 Witt 权重至少为 $p$。所以任意 $j_*+1$ 个这样的误差相乘，在 $\simeq$ 下为零。这里 $j_*+1>\rho T+J$。

所有上述多项式连同因子 $F,\mathcal R,\mathcal L,d_g$ 的 Witt 次数均为 $O(p)$，$\deg'$ 为 $O(K)$，$\deg'_0$ 为 $O(k)$，隐含常数与 $J_0$ 无关。最后一条是因为将 Witt 基坐标的成组 $p$ 次幂换成普通解码后，不计 $\Theta$ 时每个 $X,Y$ 只花 1，每个 $G,U,V$ 只花 $k$。特别有
$$
 \deg' F_{\iota,\alpha}\le(104k+200000)(J_0+2),\qquad
 \deg'd_g\le bK+2bk .
$$

对任意 $C_0=B_0^{2T}L$，$\deg L\le kT$，及 $|\gamma|\le T$，$\partial^{[\gamma]} C_0$ 被 $B_0^T$ 整除，因为求系数至多改动 $T$ 个因子。将其在 $P_\iota'$ 的值记为 $D_{\iota\gamma}$。以 $B_0(P_\iota')=\sum_\alpha\mathcal R_{\iota,\alpha}F_{\iota,\alpha}+E_\iota$ 展开这 $T$ 个因子，删掉含超过 $j_*$ 个 $E_\iota$ 的项，得到
$$
 D_{\iota\gamma}\simeq\sum_\mu P_\mu \Pi_\mu,\qquad
 \Pi_\mu=\prod_{j=1}^{r_\mu} F_{\iota,\alpha_j},
 \qquad T-j_*\le r_\mu\le T . \tag{10}
$$
$\mu$ 也依赖于 $\iota,\gamma,C_0$。$P_\mu$ 含原来的商、$\mathcal R$ 和保留的 $E_\iota$ 因子。再将每个 $\Pi_\mu$ 按 $F=d_g\mathcal L+E_{\iota,\alpha}$ 展开，仍只保留至多 $j_*$ 个误差的项，就有
$$
        \Pi_\mu\simeq d_g^{T-2j_*}\Lambda_\mu . \tag{11}
$$
$P_\mu,\Pi_\mu,\Lambda_\mu$ 的 Witt 次数为 $O(Tp)$，$\deg'$ 为 $O(KT)$，$\deg'_0$ 为 $O(kT)$。特别地，原商总次数至多 $A'kT$，代入 $P_\iota'$ 可直接得到这些界。

### 3.2 两种选择

要构造 $d_0\times d_0$ 的两张多项式矩阵 $\Psi_a,\Psi_b$，使
$$
 \Psi_a\simeq\Psi_b,\qquad
 \Psi_a\text{ 在目标处的值可逆}.
$$
它们的每一行都是数值行向量的标量多项式组合。除去 (7)、(8) 中的行向量，还允许使用 $d_0$ 个单位行 $e_1,\ldots,e_{d_0}$，这些单位行在所有标签相同。要求 $\Psi_b$ 中的每一个标量乘子均能提出
$$
                         h_b=t'd_g^{T-2j_*}. \tag{12}
$$

**若至少一个 $F=F_{\iota,\alpha}$ 在目标处非零**，取 $\Psi_a=t'F^T I_{d_0}$。对 $F^T$ 如 (11) 展开，乘 $t'I_{d_0}$ 得到 $\Psi_b$。这里使用的都是单位行。$\Psi_a$ 乘子的 $\deg'$ 至多为 $(M+104)KT+O(kT+J_0T)$。

**若所有 $F_{\iota,\alpha}$ 在目标处都为零**，对 $i_0=1,\ldots,d_0$，由 (6) 取 $C_0=B_0^{2T}L$ 使 $\sum_\beta[C_0]_\beta v_\beta=e_{i_0}$。取
$$
 \mathcal V(C_0)=\sum_\beta[C_0]_\beta\mathcal V_\beta,\qquad
 \mathcal W(C_0)=\sum_\beta[C_0]_\beta\mathcal W_\beta.
$$
按 (8)、(10)，
$$
 d_g^T\mathcal V(C_0)\simeq t'd_g^T\mathcal W(C_0)
 +\sum_{\iota,\gamma,s,\mu}\mathcal U_{\iota\gamma s}
   \left(d_g^T\Theta^{sQ_0}P_\mu\right)\Pi_\mu .
$$
将括号内的标量按 $\Theta$ 的指数拆成 $A_\mu+t' C_\mu$，其中 $\deg_\Theta A_\mu<MKT$，记号略去 $s$ 等指标。这里不对 $\mathcal U$ 作拆分。定义第 $i_0$ 行为
$$
\begin{aligned}
 \Psi_a[i_0]&=d_g^T\mathcal V(C_0)
 -\sum_{\iota,\gamma,s,\mu}\mathcal U_{\iota\gamma s} A_\mu \Pi_\mu,\\
 \Psi_b[i_0]&=t'd_g^T\mathcal W(C_0)
 + h_b\sum_{\iota,\gamma,s,\mu}\mathcal U_{\iota\gamma s} C_\mu\Lambda_\mu .
\end{aligned} \tag{13}
$$
由 (11) 得同余。目标处 $\Psi_a$ 的和式全为零，值为 $g_*^{bT}\theta_*^J I_{d_0}$，对充分大的 $p$ 可逆。$\mathcal V$ 的乘子 $\deg'$ 至多为 $bKT+2bkT$。$\mathcal U$ 的乘子因 $\deg'_0 A_\mu=O(kT)$ 而满足
$$
 \deg'(A_\mu\Pi_\mu)
 \le (M+104)KT+O(kT+J_0T).
$$

### 3.3 汇总次数预算

两种选择可用同一批整数矩阵。各乘子均为混合多项式，Witt 次数至多 $C_2 Tp$。取足够大的整数常数 $C_2>D_0+A'+10$，使 $\Psi_b$ 所有乘子的 $\deg'$ 至多 $C_2KT$。$C_2$ 可以独立于 $\eta,\rho,J_0$ 选取，因为单项中 $sQ_0<MKT$，乘积因子数和次数在 (10)、(11) 已有统一界。对充分大的 $J_0$、再充分大的 $k$，可给 $\Psi_a$ 各类行的乘子分配以下上界，
$$
 \begin{array}{c|cc}
 \text{数值行类型 } R &\mathcal V &\mathcal U,\ e_i\\ \hline
 \deg'\text{ 上界}&(b+c/8)KT&(M+105)KT .
 \end{array}\tag{14}
$$
$\Psi_a$ 不需要 $\mathcal W$，$\Psi_b$ 不需要 $\mathcal V$。

## 4. 整数矩阵

沿用 [translated.md 第 4 节](translated.md#4-使用的有限矩阵定理)的定理参数。置
$$
 C_* = C_2+2,\quad C_H=C_2+A'+5,\quad
 \mathcal H=C_H S,\quad T=\lceil\mathcal H\rceil,\quad
 h_a=1.
$$
先固定 $A,A',M,c,C_2$，再固定足够小的正有理数 $\eta,\rho,\zeta$，满足
$$
 \eta<1/4,\quad \rho<1/8,\quad
 (M+5b+1)\rho<c/8,\quad C_H\zeta<c/4 .
$$
由矩阵定理取常数整数 $B_*,K_*$，然后取足够大的固定 $J_0>K_*$ 使前面全部要求成立。固定每个整数的数位上限，可补零。Witt 变量数 $f=h$ 是常数，取固定的二次幂 $Q\ge\max(2,h)$。

对每个数值行 $R$ 和端 $\bullet=a,b$，令 $c_{\bullet R}$ 分别为 (14) 中的次数系数以及 $C_2$。只列入实际允许的数值行类型，即 $a$ 端包括 $\mathcal V,\mathcal U,e_i$，$b$ 端包括 $\mathcal W,\mathcal U,e_i$。记 $\omega(I)$ 为单项式的普通加权次数，取所有
$$
   (\bullet,R,I),\qquad
   \omega(I)\le L_{\bullet R}
       =\lceil c_{\bullet R}KT\rceil+kJ-\deg'h_\bullet .
$$
$L_{\bullet R}\ge kJ$，因为 (12) 的次数至多 $(D_0+2b/J_0)KT$。在任一标签 $z$，定义两张矩阵 $S_{z,\bullet}$。只在自己一端的行填入下式，另一端全填零。列为 $(i,\alpha)$，其中 $1\le i\le d_0,\ |\alpha|\le J$，
$$
 S_{z,\bullet}[(\bullet,R,I),(i,\alpha)]
  =[u^\alpha]\ h_\bullet(z'+u)(z'+u)^I R_i(z'+u). \tag{15}
$$
$R_i$ 是本标签处第 $R$ 个数值行多项式的第 $i$ 个分量。$z'$ 是该标签的普通向量。令 $S_1,S_2$ 为目标处两张矩阵限制到 $|\alpha|\le j_0$ 的结果。单位行 $e_i$ 与 $|I|\le j_0$ 的单项式已经使两矩阵满列秩，因为 $h_b$ 在目标处非零。

行、列数满足
$$
 r\ll (kT)^2\binom{h+C_3 kT}{h},\qquad
 d=d_0\binom{h+j_0}{h}
$$
其中 $C_3$ 是固定整数。这里 $\mathcal V,\mathcal W$ 各有 $N=O((kT)^2)$ 行，$\mathcal U$ 的行数是 $O(k^2 T^2)$。因此
$$
 \log r=O(\log(kT))<\mathcal H,\qquad
 \log(r/d)=O(\log k). \tag{16}
$$
这一步用到了在 (6) 中保留的 $d_0\asymp(kT)^2$ 个独立方向。

目标向量的对数高度至多 $k\log\theta_*\le 2\mathcal H/K_*$。标量部分 $h_\bullet(z'+u)(z'+u)^I$ 的系数和的对数至多
$$
 (\lceil c_{\bullet R}KT\rceil+kJ)\log\theta_*+O_{J_0}(kT)
 \le(c_{\bullet R}+\rho/J_0+o(1))ST .
$$
计入 (9)，对 $a$ 端的 $\mathcal V$ 行，系数至多为 $D_0-7c/8+\rho/J_0+o(1)$，对 $\mathcal U$ 和单位行至多为 $M+105+\eta+\rho/J_0+o(1)$。这里系数指对数上界中 $ST$ 的倍数。因此
$$
 \log\|S_1\|_\infty\le (D_0-3c/4)ST,\qquad
 \log\|S_2\|_\infty\le (C_2+A'+2)ST .
$$
对所有 $|\alpha|\le j_0$，$S_2$ 元素被
$$
 \theta_*^{MKT-j_0}\, g_*^{b(T-2j_*-j_0)}
$$
整除。事实上最多有 $j_0$ 个因子受到求系数的影响，且 $b\ge1$。该整数的对数至少是 $(D_0-(M+5b)\rho+o(1))ST$。故目标条件成立，包括
$$
 \sum_v\min_{i=1,2}\log\|S_i\|_v
 \le (-3c/4+(M+5b)\rho+o(1))ST<-\zeta T\mathcal H . \tag{17}
$$

## 5. 两类素数处的检验

取 $N_*$ 为 $Q^2$ 的倍数，使 $N_*>\max(K_*,\log(r/d))$ 且
$$
 N_*\asymp\log k,\qquad \mathcal X=B_* N_*\ge 10\log k .
$$
由 (2)，$\log\mathcal H/\mathcal X\to\infty$。如取较强的反设，则 $\log\mathcal H/\mathcal X^2\to\infty$。

### 5.1 模拟素数

取 $\lceil e^{901\mathcal X}\rceil$ 个不同的素数 $\ell$，满足
$$
 e^{-400\mathcal X}\mathcal H\le\log\ell\le e^{-399\mathcal X}\mathcal H,
 \qquad \ell\nmid g_* .
$$
由 $\log\mathcal H/\mathcal X\to\infty$，使用 Bertrand 定理逐个二倍区间取素数已足够，因为整除 $g_*$ 的至多 $O(e^{400\mathcal X})$ 个。也有 $\log\ell\gg \log(kT)$。按第 2.2 节取辅助标签，均满足向量大小要求。

设 $b_{\rm sim}=\lfloor e^{-10\mathcal X}T\rfloor$。沿用[普通 Taylor 平移](translated.md#53-在辅助素数处模拟)，取矩阵 $M_\ell$ 的 $(\alpha,\beta)$ 元为
$$
 \binom{\alpha}{\beta}(z_*'-z_\ell')^{\alpha-\beta}
      \bmod \ell^{b_{\rm sim}},\qquad |\alpha|\le J,\quad |\beta|\le j_0 ,
$$
取最小非负代表，$\alpha\not\ge\beta$ 时置零。定义
$$
 D_\ell=(S_{z_\ell,a}-S_{z_\ell,b})(I_{d_0}\otimes M_\ell).
$$
每个缺失项因含 $J+1-j_0$ 个以上的坐标差，被 $\ell^{b_{\rm sim}}$ 整除。由第 2.2 节末尾的同余，平移到目标的辅助多项式与目标版本有相同的所需系数模 $\ell^{b_{\rm sim}}$，包括 $\mathcal V$ 行。于是 $D_\ell\equiv S_1-S_2$。由 (15) 和第 2.2 节，
$$
 \log^+\|z_\ell\|_\infty\ll k\log\ell\le O(k e^{-399\mathcal X}\mathcal H),
 \qquad
 \log^+\|D_\ell\|_\infty\ll k^2T\log\ell\le O(k^2 e^{-399\mathcal X}T\mathcal H).
$$
因此分别小于 $e^{-390\mathcal X}\mathcal H$ 和 $e^{-150\mathcal X}T\mathcal H$。所有目标矩阵、辅助矩阵均在选择 $p$ 之前固定。

### 5.2 证书素数

对任意充分大的 $p\equiv1\bmod 4$，在第 3 节取两张矩阵，记目标处共同的截断展开为 $\Omega$。其常数矩阵可逆，所以在矩形截断环中可逆。对每个列指标 $(i,\alpha)$，在目标处取
$$
 u^\alpha e_i\Omega^{-1}.
$$
将 Witt 增量和普通增量分别用对应的减法换回原变量，得行向量 $V_{i,\alpha}(Z,Z')$，Witt 次数至多 $\rho Tp$，普通加权次数至多 $kJ$。把 $V_{i,\alpha}\Psi_\bullet$ 按数值行分解，得到
$$
 V_{i,\alpha}\Psi_\bullet=\sum_R h_\bullet A_{i,\alpha,\bullet,R}(Z,Z')\,R.
$$
这里先按第 3 节得到的乘子作线性组合，再提出 $h_\bullet$。故 $A$ 与标签无关，Witt 次数至多 $C_*Tp$，$\deg'$ 至多 $L_{\bullet R}$。定义
$$
 \mathcal G[(i,\alpha),(\bullet,R,I)]
       =[(Z')^I] A_{i,\alpha,\bullet,R}(Z,Z').
$$
由 (15) 回乘，恰在取 $V_{i,\alpha}\Psi_\bullet$ 的普通 Taylor 系数。在目标处得到 $u^\alpha e_i$ 的系数，所以 $\mathcal G S_1$ 是单位矩阵。在辅助标签，两端在 $J$ 阶以内相同，右乘 $I_{d_0}\otimes M_\ell$ 后得 $\mathcal G D_\ell=0$。这些等式均保持到 Witt 权重 $\rho Tp$。

因此得到 V 定理 3.1 禁止的全部数据。若用较强的反设 (2)，此处已有 $\mathcal H>2^{\mathcal X^2}$，可直接推出矛盾，从而 $\log n\le \exp(C(\log k)^2)$。

## 6. 核对原文的充分门槛

为了区分引用与推论，这里单独说明 (1) 所需的改动。[V 引理 5.4 原文](https://github.com/openai/math/blob/main/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L2591-L2731)将 $\mathcal H>2^{\mathcal X^2}$ 列作方便计算的充分条件。这里需要以下较弱的渐近形式。固定 $s,C_*,\rho,\zeta,B_*,K_*,Q$ 如 V 的 (5.15)，仅让 $N_*,\mathcal H$ 变化，保持 $Q^2\mid N_*$。只要
$$
 N_*\to\infty,\qquad \frac{\log\mathcal H}{\mathcal X}\to\infty,\qquad
 \mathcal X=B_* N_* ,
$$
则 V 第 3 节的结论最终仍成立。此处原文的 $n,k,H,X$ 分别是 $N_*,K_*,\mathcal H,\mathcal X$，都不能换成原方程的同名字母。

这是沿用[引理 5.4 的证明](https://github.com/openai/math/blob/main/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L2611-L2731)对增长量所作的检查。该证明从 (5.15) 转到 (5.16) 后，需要的高度比较为 $\mathcal H>e^{10000\mathcal X}$。为避免在最后一次回引 (5.15) 时混淆，具体列出各处用法。

* $R,L_\pm,C_s,\gamma$ 固定。$100RB_*<\mathcal X$ 和 (5.16) 的高度要求最终成立。泛函部分的 (5.13)、(5.14) 只限制 $B_*$，(5.6) 要求的 $\mathcal H\ge e^{150\mathcal X}$ 有保证。
* 插值与扩张部分有 $q\ge\mathcal H/(2N_*)$，而 $\log N_*\le\min(\mathcal H/K_*,e^{-390\mathcal X}\mathcal H)$。三个取整尺度的比较保持不变。扩张中的 $\sigma\gg\mathcal H^{-1/2}$，修补所取 $e^{-\mathcal X}$ 也大于 $\mathcal H^{-2/3}$，故 $q\sigma\to\infty$。$m\nu\le\mathcal H^3$，$\log\ell\ge\mathcal H^{9/10}$，修补项的相对损失至多 $8R N_*e^{-9\mathcal X}\le e^{-8\mathcal X}$。
* 扩张路径中间部分的步数为 $O_R(\mathcal X)$，附加损失 $O_R(\mathcal X e^{-\mathcal X})$ 趋于零。修补过程的尺寸比较只用相差固定倍数 $\mathcal X$ 的指数界，且 $L_b,\mathcal H/K_*\ge\mathcal H^{9/10}$。列表长度界中的 $R^{10}\log^2\mathcal H=o(\mathcal H)$，其余项按 $K_*$ 选择及 $L_b\le 2e^{-300\mathcal X}\mathcal H$ 控制。
* 最后对 (4.18)、(4.19) 的估计中，用回 (5.15) 的一步为 $C_s e^{L_+/32}/\gamma\le\min(\sqrt{K_*},e^{\mathcal X})$。第一项由 $K_*>2^{B_*^4}$，第二项由 $\mathcal X\to\infty$ 给出，都不使用高度。目标代价中 $(L_++2L_b)/\mathcal H\to0$，辅助代价中的 $e^{\mathcal X}(L_++2L_b)/\mathcal H=o(e^{-200\mathcal X})$，仍得到原文的两个代价界。

这些比较只放宽最后一个高度要求，并没有把证书素数的极限与 $k\to\infty$ 互换。每一次都先固定原方程的解和矩阵数据，再在该数据上让 $p$ 任意大。于是第 5 节在 (2) 的反设下同样给出矛盾。如果 (1) 对任意 $C$ 和起效门槛都失败，即可选出满足 (2) 的序列。因此 (1) 成立。

由[距离下界](gap.md)，剩余可能范围仍包括
$$
 \frac{(\log k)^{3/2}}{\sqrt{\log\log k}}\ll \log n\le k^C .
$$
要由这条路线排除大长度，还需要另一项实质进展。
