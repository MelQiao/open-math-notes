# 从共同整除关系推出随长度变化的高度上界

**研究稿。** 设 $P_j(X)=\prod_{r=1}^j(X+r)$。本文推导如下结论。在[原题](README.md)的限制下，对充分大的 $k$，
$$
\log n\ \le\ \exp(C k^4) \tag{1}
$$
其中 $C$ 为绝对常数。论证没有使用 $k$ 的奇偶性。偶数长度已有[更小的上界](even.md)，这里主要关心奇数。这里的 $C$ 和起效门槛没有算成数字，不能替代[另一个给出具体数字的上界](radical.md)。式 (1) 也没有限制最后一个可能的长度。

**外部依赖。** 下文采用 [OpenAI《Vojta’s conjecture and strong Bombieri–Lang》定理 3.1](https://github.com/openai/math/blob/main/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L1242-L1302) 和[引理 5.4 的参数界](https://github.com/openai/math/blob/main/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L2591-L2607)。下文简称该文为 [V](https://github.com/openai/math/blob/main/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf)。矩阵构造改自 V 第 6、7 节。本文是书面数学推导，未在本地核验 V 的证明，也未做同行评审或 Lean 形式化。

## 路线和记号

对每个位置分别应用有固定个数标记的定理，会遇到常数随 $k$ 变化的问题。下面直接使用 V 的有限矩阵定理。证明中需要三个估计。

* 两个整数 $x,y$ 同时满足 $g\mid P_k(x),P_k(y)$。当 $g$ 的对数约为 $k\log n$ 时，希望在矩阵的一边提取很大的公因子，另一边的项又都很小。在长度 2 的 Witt 向量上，每个格点的条件可以用一个二元行列式表示。计算施加条件的代价后，提取 $g^{108}$ 只需约相当于 $n^{104k}$ 的次数预算。
* 辅助多项式可能恰在所求点消失。我们允许把点向左、向下各平移最多 $k/20$ 个单位。所有平移共用同一个 $g$。若有一个低次多项式同时在整片平移点上消失，它的高度必须至少是 $k\log n$ 的固定正比例。这给出不消失所需的格估计。
* 将矩阵分块，每块只用一条格关系。记录这些关系的变量只在普通 Taylor 展开中使用。Witt 变量的个数不随 $k$ 增加，普通变量每块只有 $O(k^2)$ 个。行列数之比的对数因此为 $O(k^2)$，这一步决定了 (1) 中的指数。

所有对数为自然对数。反设沿某一列解 $k\to\infty$，
$$
H=\log n,\quad S=kH,\qquad \frac{\log H}{k^4}\longrightarrow\infty . \tag{2}
$$
用 $n,m$ 表示原来的两个起点。由[中心和距离估计](gap.md)知 $1/k<m/n-1<2/k$ 对充分大的 $k$ 成立。令
$$
l=\lfloor k/20\rfloor,\quad \mathcal I=\{0,\ldots,l\}^2,\quad
P_\iota=(n-i,m-j)\quad(\iota=(i,j)\in\mathcal I),\quad g_*=P_k(n).
$$
$P_\iota$ 两个坐标的 $P_{k+l}$ 值均为 $g_*$ 的倍数。记 $\|W\|$ 为多项式系数的绝对值之和，$h_+(z)=\log\max(1,|z|)$。隐含常数均与 $k,n,m$ 无关，除非特意标明。证书素数 $p$ 在选定一组整数数据之后才取，可以任意大。

## 1. 整片平移点的高度

**引理 1。** 固定 $A\ge1$。若非零整数多项式 $W$ 的总次数至多 $Ak$ 且在所有 $P_\iota$ 上为零，则对某个 $c_A>0$ 有
$$
\log\|W\|\ \ge\ c_A S .
$$

只取本原不可约因子，每个取一次。它们的次数之和至多为 $Ak$，各因子的对数范数之和至多 $\log\|W\|+Ak\log 4$。后者由 [Mahler 测度的乘法性和系数界](distribution.md#2-一个高度很大的点只能落在一条这样的低次曲线上)得到。

总点数至少 $k^2/400$。由[平移和 Bézout 的格点计数](distribution.md#4-非线性例外曲线不可能承载大部分权重)，次数 $2\le d\le\delta k$ 的因子合计至多覆盖 $17 A\delta^{1/3} k^2$ 个点，取 $\delta>0$ 足够小，使之不到总数的四分之一。再取足够小的固定 $\lambda>0$，覆盖少于 $\lambda k$ 个点的直线合计也不到四分之一。

若覆盖至少 $\lambda k$ 个点的直线合计覆盖总数的四分之一，就需要 $\gg k$ 条。每条都能写成本原方程 $a x+b y+c=0$，其中 $|a|,|b|=O_\lambda(1)$，因为相邻整数点的步长向量为 $\pm(b,-a)$。如果 $a+b\ne0$ 则 $|a n+b m|\gg n$，否则至少为 $n/k$。由此 $|c|\gg n/k$，所需界成立。

否则有一个次数 $d>\delta k$ 的不可约因子 $U$，经过 $\gg_A k^2$ 个点。把格点方阵分成边长为固定大整数的方块，取边长足够大，使方块数小于这些点数的一半。在各方块内取不重复的有序点对，至少可得常数倍的 $k^2$ 对。差向量只有有界多个选择，故存在一个非零整数向量 $v$，$\|v\|_\infty=O_A(1)$，使 $U$ 和 $U(\,\cdot+v)$ 共有 $\gg_A k^2$ 个不同的上述整数零点。两多项式互素。否则 $U$ 在一个方向上平移不变，化为一个一元不可约多项式。因它有有理零点，只能是一次。

改用坐标 $z=x+(k+1)y,y$，上述整数点的 $z$ 互异且大于 $n/2$。消去 $y$ 的非零整数结果式，其系数和的对数至多为
$$
2d\log\|U\|+O_A(k^2\log(2k)).
$$
这是先作变量替换再展开 Sylvester 行列式的上界。若两多项式均与 $y$ 无关，共有有理根已与互素矛盾。结果式除去 $z$ 的最高公因幂后，非零常数项被所有这些不同整数根之积整除，可逐个除以首一一次因子。因此左侧上界至少为 $\gg_A k^2 H$。这也给出引理的结论。

**格推论。** 令 $A$ 为固定正整数，$\mathcal J=\{\beta\in\mathbb N^2:|\beta|\le Ak\}$，$N=|\mathcal J|$。固定 $M>A+5$ 为整数。对任意满足 $\log t=MS+o(S)$ 的正整数 $t$，存在常数 $0<c<1$ 和 $N$ 个线性无关的整数行 $v=(v_\beta)_{\beta\in\mathcal J}$，每一行都满足
$$
v_\beta=\sum_{\iota\in\mathcal I}u_\iota P_\iota^\beta+t w_\beta,\qquad
0\le u_\iota<t,\qquad |v_\beta|\le t e^{-c S},\qquad
h_+(w_\beta)\le(A+1)S. \tag{3}
$$
取格 $\Lambda=t\mathbb Z^N+\sum_\iota\mathbb Z(P_\iota^\beta)_\beta$。若 $b/t\in\Lambda^*$ 且 $0<\|b\|_2\le e^{2c S}$，则 $\sum b_\beta P_\iota^\beta$ 均是绝对值小于 $t$ 的 $t$ 的倍数。由引理 1，取 $2c<c_A/2$ 即不可能。由 Minkowski 第二定理的格转移界 $\lambda_N(\Lambda)\lambda_1(\Lambda^*)\le N^N$，见 V 引理 7.1。因为 $N=O_A(k^2)$ 且 $N\log N=o(S)$，可取到所需短行。将 $u_\iota$ 分别模 $t$ 化简得到 (3)，末项由等式直接估计。


## 2. 两个 Witt 向量上的插值

取充分大的素数 $p$，在 $\mathbb F_p$ 上工作。长度 2 的 Witt 向量 $Z=(z,\dot z)$ 有两个坐标，权重分别为 $1,p$。整数通过 $\mathbb Z/p^2\mathbb Z=W_2(\mathbb F_p)$ 代入。加法的第二坐标为
$$
\dot z+\dot w+\frac{z^p+w^p-(z+w)^p}{p},
$$
末项先在整数多项式中除后再约化。乘积的第二坐标为 $z^p\dot w+w^p\dot z$。对于标量多项式 $f$，令 $f_\alpha$ 是 $f(Z+\Xi)$ 中 $\Xi^\alpha$ 的系数，加号表示 Witt 加法。用多个变量时，每个变量都有自己的独立增量。以下所谓低阶相等，都指在相应增量中逐项比较到指定权重。

### 2.1 每个格点的线性条件

写 $X=(x,\dot x),Y=(y,\dot y)$。取
$$
B=128,\quad a=200000,\quad b=108 .
$$
存在非零 $f(X,Y)$，对 $x,y$ 的总次数至多 $104kp$，对 $\dot x,\dot y$ 的总次数至多 $a$，且对于 $1\le r,s\le k+l$ 都有
$$
 g^{Bp}\mid f(-r+G U,-s+G V),\qquad G=(g,\dot g), \tag{4}
$$
这里 $G,U,V$ 是独立的 Witt 变量。

证明时将 $f$ 按 Witt 加法平移到每个格点，在当地坐标中分解为关于基坐标的 $e$ 次、关于第二坐标的 $h$ 次双齐次部分。平移不增加第二坐标次数。对 $0\le e<Bp,\ 0\le h\le a$ 的部分，要求它被
$$
(x^p\dot y-y^p\dot x)^{s_e},\qquad s_e=\lceil(Bp-e)/p\rceil
$$
整除。代入 $X=GU,Y=GV$ 时，括号给出 $g^{2p}(u^p\dot v-v^p\dot u)$。所以总共得到至少 $g^{e+p s_e}$，满足 (4)。$e\ge Bp$ 的部分已自动满足。

每一部分所需条件数至多为
$$
(e+1)(h+1)-(e-p s_e+1)_+(h-s_e+1)_+
\le (h+1)\min(e+1,p s_e)+(e+1)s_e,
$$
其中 $z_+=\max(0,z)$。对 $e$ 求和，第一项中最小值之和至多 $(B+2)^2p^2/4$，将其按 $e$ 递增、递减的两个一次上界取小再求和即可。第二项之和至多 $B^3p^2$。记 $M_a=(a+1)(a+2)/2$，总条件数至多
$$
(k+l)^2 M_a p^2\left(\frac{(B+2)^2}{4}+\frac{2B^3}{a+2}\right)
<\frac{104^2}{2}k^2 M_a p^2 .
$$
右侧小于未知数个数 $M_a\binom{104kp+2}{2}$。这就证明了 (4)。

### 2.2 用一个公因子同时处理所有格点

整数标签满足
$$
 P_k(X)=G U,\qquad P_k(Y)=G V. \tag{5}
$$
此处先视 $X,Y,G,U,V$ 为五个独立变量，再在满足 (5) 的整数处作 Witt 展开。对每个 $\iota=(i,j)\in\mathcal I$ 和 $\mathrm{wt}(\alpha)\le8p$，存在标量多项式 $L_{\iota,\alpha}$，在每个这样的标签上到权重 $p$ 都有
$$
 f_\alpha(X-i,Y-j)\ \equiv\ g^{bp} L_{\iota,\alpha}(X,Y,G,U,V). \tag{6}
$$
所有 $L_{\iota,\alpha}$ 对 $x,y$ 的总次数为 $O(kp)$，对 $g,u,v$ 的总次数为 $O(p)$，对全部第二坐标的总次数为 $O(1)$。

先看一个格点。把 (4) 的两个自变量分别再加上 $\Delta_1,\Delta_2$，对 $f_\alpha$ 而言，权重至多 $p$ 的所有 $\Delta$ 系数都能提取 $g^{bp}$。事实上令 $N=G-[g]$，其中 $[g]=(g,0)$，有 $N^2=0$，从而 $[g]^2=G(G-2N)$。把用于提取 $f_\alpha$ 的增量和 $\Delta$ 都乘以 $[g]^2$ 后，增量可吸收到 (4) 的 $U,V$ 中。去掉这个缩放，每个系数最多损失 $2(8p+p)$ 次，仍有 $110p$ 次。这个证明也适用于 $f$ 在格点处展开后的任一批双齐次部分，因为 (4) 对每一部分分别成立。下面按基坐标次数 $e<128p$ 和 $e\ge128p$ 分开使用。

在 $1\le r,s\le k$ 的局部计算中，格点对 $f$ 是 $(-r-i,-s-j)$。置
$$
 A_r(X)=P_k(X)/(X+r),\quad
 D_X=P_k(X)-G U,\qquad D_Y=P_k(Y)-G V.
$$
暂时将 $A_r(x),A_s(y)$ 取逆，在 Witt 环中
$$
 X+r=G\,U/A_r(X)+D_X/A_r(X),\quad
 Y+s=G\,V/A_s(Y)+D_Y/A_s(Y). \tag{7}
$$
这里 $A_s$ 表示 $Y$ 对应的同一组多项式。丢去 $D_X,D_Y$ 的坐标中权重超过 $p$ 的项，不影响标签处权重至多 $p$ 的系数。理由是 Witt 环多项式若在中心为零，展开中基坐标的最低权重至少是 1，第二坐标至少是 $p$。这由乘法、加法的公式应用于环中的差得到。特别地，在 (7) 中除以可逆 Witt 向量不降低这个阶。

为核对次数，先处理平移后 $e<128p$ 的部分。求 $\alpha$ 系数、作 (7) 代入时，先把 $U/A_r(X),V/A_s(Y),D_X/A_r(X),D_Y/A_s(Y)$ 当成独立 Witt 向量计算，再作实际的代换。前一步加权次数为 $O(p)$，且已可逐项从低阶误差系数中提出 $g^{bp}$。后一步的分母只含 $A_r(x),A_s(y)$ 的 $O(p)$ 次幂，因为 Witt 逆的坐标是 $z^{-1},-\dot z/z^{2p}$，第二坐标次数有绝对上界。相应分子的 $x,y$ 次数为 $O(kp)$，$g,u,v$ 次数为 $O(p)$，涉及第二坐标的次数仍为 $O(1)$。对于 $e\ge128p$ 的部分，求 $\alpha$ 系数后，每个单项式仍含至少 $120p$ 个格点基坐标因子 $x+r,y+s$。只将其中 $110p$ 个按 (7) 的基坐标式代换，其余保持原样。保留下来的项至少含有 $109p$ 个 $g$，仍满足上述次数界。这样避免把 $O(kp)$ 个因子全部代换而多花一个 $k$。

最后清掉局部分母。取固定的充分大整数 $C_1$，令 $q=C_1 p$ 大于所有分母指数。由 $1/P_k(x)^q$ 的部分分式分解，有
$$
 1=\sum_{r=1}^k E_r(x) A_r(x)^q,\qquad \deg E_r<q .
$$
也对 $y$ 写出这个式子。将每个局部恒等式乘以相应的两项并求和。分母全部消去，丢弃项仍属于 $D_X,D_Y$ 各坐标中权重超过 $p$ 的单项式生成的理想。此时无需假设标签处任何 $A_r(x)$ 或 $A_s(y)$ 非零，(6) 成立。

### 2.3 消去第二坐标时保持线性次数界

存在非零普通多项式 $B_0$ 以及标量多项式 $R_\alpha$，满足
$$
 B_0(x^p,y^p)=\sum_{\mathrm{wt}(\alpha)\le8p} R_\alpha(X,Y) f_\alpha(X,Y),\quad
 \deg B_0\le A k . \tag{8}
$$
其中 $A$ 为固定正整数，$R_\alpha$ 的基坐标次数为 $O(kp)$、第二坐标次数为 $O(1)$。这里需要跟踪 V 引理 6.3 的行列式大小，若直接取该引理给出的最粗次数上界，会失去关于 $k$ 的线性界。

具体地，令 $D=\partial_x-x^{p-1}\partial_{\dot x}$，这是取第一坐标增量一次项的算子，$D^p=\partial_{\dot x}$。两边都是导子，在各变量上计算即可，用 $(p-1)!=-1$ 于 $\mathbb F_p$。若 $f$ 对 $\dot x$ 的实际次数是 $j\le a$，则 $f,Df,\ldots,D^jf$ 关于 $1,\dot x,\ldots,\dot x^j$ 的系数行列式不为零。否则在其他变量的分式域上，首次线性依赖使前面的张成空间对 $D$ 稳定，也就包含各次 $\dot x$ 偏导。它们给出 $j+1$ 个不同次数，矛盾。把行列式中每个非首列乘以对应的 $\dot x$ 幂再加到首列，按首列展开，就能把行列式表示成这些导数的多项式组合。

行列式大小至多 $a+1$，对 $\dot y$ 的次数至多 $a(a+1)$。再对 $\dot y$ 同样操作，行列式大小仍有绝对上界。故所得非零基坐标多项式 $J(x,y)$ 和所有乘子的基坐标次数均为 $O(kp)$。求导总权重至多 $a+a(a+1)<p$，因为 $p$ 可任意大。复合导数由同总权重的增量系数线性表示，这是比较 $f(Z+(\Xi+\Xi'))$ 的系数所致。

将 $J$ 写成 $\sum_{0\le i,j<p}x^iy^j B_{ij}(x^p,y^p)$，取其中一个非零的 $B_{ij}$。在增量基坐标各自模 $p$ 次幂的环中平移 $J$，$B_{ij}(x^p,y^p)$ 都不变。由普通二项式平移矩阵的逆，能从增量系数中取出任何 $B_{ij}(x^p,y^p)$，增加的导数权重至多 $2(p-1)$。对先前的组合用乘积法则，得 (8)，保留了要求的次数界。至此固定 $A$，并取第 1 节的 $M,c$。


## 3. 在全部整数标签上配对，在目标处保证非零

### 3.1 编码

取稍后确定的充分大常数整数 $J_0$。置
$$
 K=J_0 k,\qquad \theta=\left\lceil e^{H/J_0}\right\rceil,\quad
 t=\theta^{MK},\qquad D_0=M+b .
$$
目标标签的五个整数为 $(X,Y,G,U,V)=(n,m,g_*,1,4)$。在本节中，同一字母在整数标签上表示整数，在 Witt 展开中表示对应的环变量。用 $t$ 在第 1 节得到各行 (3)，因为 $\log t=MS+o(S)$。

* 将 $\theta$ 也当作变量。$X,Y$ 用基数 $\theta$ 的有符号数字写成多项式，每个至多 $J_0+2$ 位。令 $\theta$ 和这些数字在普通多项式中权重为 1。
* $G,U,V$ 用基数 $\theta^k$ 的数字表示，每个至多 $J_0+2$ 位，数字权重为 $k$。三者在普通多项式中的加权次数至多为 $K+2k$。
* 每行的 $u_\iota,v_\beta,w_\beta$ 也用基数 $\theta^k$ 的数字表示，数字权重为 $k$。某项若恒为零，可仍给它一位。按第 1 节的高度估计，各项位数为 $O(J_0)$。更准确地，$u_\iota$ 的加权次数至多 $MK+2k$，$v_\beta$ 的加权次数至多 $(M-c)K+2k$，$w_\beta$ 的至多 $(A+1)K+2k$。位数按目标实际需要选定，单位数位总是保留。

目标处每个数字变量的绝对值不超过 $\theta$ 的对应权重次幂。标签是任意一组整数值，要求 (5) 和所有行的 (3) 中的**等式**在解码后成立，$P_\iota$ 在此换成 $(X-i,Y-j)$。不对其他标签的数位作大小限制。一条等式里同一整数的每次出现均使用它自己的同一组数位。

Witt 变量 $Z$ 包括 $\theta$ 和五个整数的数位，个数 $f=O(J_0)$，不含格关系的数位。另设普通变量 $Z'$，包括一份相同的 $\theta$ 和五组数位，再加**一行**格关系的数位。各行补入无用的零数位，使普通变量个数 $h$ 和权重列表一致，$h=O_{J_0}(k^2)$。其中权重为 1 的个数为 $O(J_0)$。矩阵中每行格关系有自己的块，普通变量的数值可以随块不同，但列指标相同。

### 3.2 两类变量如何分开

在每个标签，把 $Z$ 按 Witt 加法平移，$Z'$ 按普通加法平移。暂用 $\equiv$ 表示只比较普通增量为零且 Witt 增量权重严格小于 $p$ 的系数。在这个截断环中，Witt 变量基坐标的 $p$ 次幂可以换成对应普通变量，因标签来自 $\mathbb F_p$。记 $x',y',g',u',v'$ 为五个普通解码多项式，$\theta'$ 为普通基数变量。

下述三类表达式都能改写成同余的混合多项式，
$$
 f_\alpha(X-i,Y-j),\qquad R_\alpha(X-i,Y-j),\qquad L_{\iota,\alpha}.
$$
记改写结果为 $F_{\iota,\alpha},\mathcal R_{\iota,\alpha},\mathcal L_{\iota,\alpha}$。它们的 Witt 次数至多为 $C_2p$，普通加权次数至多 $C_2K$，$C_2$ 是与 $J_0$ 无关的常数。另外

* $F_{\iota,\alpha}$ 的普通加权次数至多 $(104k+a)(J_0+2)$。
* $\mathcal R_{\iota,\alpha}$ 的普通次数若不计 $\theta'$，至多 $C_2 k$。

核对这些界时，先在五个整数组成的 Witt 向量上，将各基坐标指数除以 $p$，整除部分直接换成普通解码多项式。其余各基坐标指数小于 $p$，正坐标的总次数有绝对上界。再用数位的 Witt 环表达式代入余项。将 $\theta$ 视作系数时，每个解码表达式关于数位是 Witt 线性的。它的第零、第一坐标对数位的加权次数分别至多为 $1,p$，此处只按 Witt 坐标权重计算。它们对 $\theta$ 的第二坐标次数至多为 1，这也可由 Witt 运算公式直接验证。余下只需把 $\theta$ 的基坐标指数中成组的 $p$ 次幂移到 $\theta'$。这样留下的 Witt 次数为 $O(p)$，没有引入数位个数这一因子。

在普通加权次数方面，一个 $X,Y$ 的基坐标幂每 $p$ 次至多花 $J_0+2$，一个 $G,U,V$ 的基坐标幂每 $p$ 次至多花 $K+2k$。第二坐标一份至多分别花同样的次数。对余项的 $\theta$ 幂转移也满足这个按比例的上界，因其第 $\nu$ 坐标的原始 $\theta$ 次数至多为最高数位幂指数乘 $p^\nu$。应用第 2 节的次数界即得所述结果。特别是 $R_\alpha$ 只用 $X,Y$，不计 $\theta'$ 时，一个普通基坐标幂只花一个数字变量，所以至多 $O(k)$。

记
$$
 d_0=(g')^b,\qquad t_0=(\theta')^{MK},\qquad m_0=d_0 t_0.
$$
式 (6)、(8) 变为
$$
 F_{\iota,\alpha}\equiv d_0\mathcal L_{\iota,\alpha},\qquad
 B_0(x'-i,y'-j)\equiv\sum_\alpha\mathcal R_{\iota,\alpha}F_{\iota,\alpha}. \tag{9}
$$
注意 $B_0$ 的变量中移位的常数是整数模 $p$ 的值。把整组数字代入 (6) 的 Witt 变量不会降低误差阶，因为 Witt 环多项式的增量在第 $\nu$ 坐标上具有至少 $p^\nu$ 的阶。

### 3.3 选择一个矩阵块

存在常数 $C_3>D_0+1,\ \delta>0$，不依赖 $J_0$。对充分大的 $J_0$，再取充分大的 $k$ 和 $p$，可以选择一个块以及两个混合多项式 $F_a,F_b$，满足
$$
\begin{gathered}
 F_a\equiv F_b \text{ 在每个标签上，目标处的共同值非零},\\
 \deg_{\rm Witt} F_a,\deg_{\rm Witt} F_b\le C_3p,\qquad
 \deg' F_a\le(D_0-\delta)K,\quad \deg' F_b\le C_3 K,\quad m_0\mid F_b .
\end{gathered}\tag{10}
$$
$\deg'$ 指普通加权次数。所有可能选择的块都会事先放入整数矩阵，与 $p$ 无关。

若有 $F_{\iota,\alpha}$ 在目标处非零，任取一个块，取
$$
 F_a=t_0 F_{\iota,\alpha},\qquad F_b=m_0\mathcal L_{\iota,\alpha}.
$$
因 $104<108=b$，有需要的余量。否则，写 $B_0=\sum_\beta\lambda_\beta x^{\beta_1} y^{\beta_2}$。短行矩阵在整数上行列式非零，故对所有充分大的 $p$，有一行使得普通解码多项式
$$
 V_1=\sum_\beta\lambda_\beta v_\beta',\qquad
 W_1=\sum_\beta\lambda_\beta w_\beta'
$$
中的 $V_1$ 在目标处非零。选这一行的块。由 (3)、(9)，
$$
 d_0 V_1-m_0 W_1\equiv
 \sum_{\iota,\alpha} T_{\iota,\alpha}F_{\iota,\alpha},\qquad
 T_{\iota,\alpha}=d_0 u_\iota'\mathcal R_{\iota,\alpha}.
$$
将每个 $T_{\iota,\alpha}$ 按 $\theta'$ 的指数拆成
$A_{\iota,\alpha}+t_0 C_{\iota,\alpha}$，其中 $A_{\iota,\alpha}$ 的 $\theta'$ 次数小于 $MK$。不计 $\theta'$ 时，$d_0 u'_\iota$ 至多花 $(b+1)k$，故
$\deg' A_{\iota,\alpha}\le MK+O(k)$。取
$$
 F_a=d_0 V_1-\sum A_{\iota,\alpha}F_{\iota,\alpha},\qquad
 F_b=m_0\left(W_1+\sum C_{\iota,\alpha}\mathcal L_{\iota,\alpha}\right).
$$
两者同余。目标处 $F_a$ 的和式为零，且 $p$ 可取到不整除 $g_* \theta$。$F_a$ 的两部分普通加权次数分别至多为
$$
 (D_0-c)K+O(k),\qquad (M+104)K+O(k)+O(J_0).
$$
这里及以上 $O(k)$ 的常数独立于 $J_0$。所以先固定 $0<\delta<c/3$，再取足够大的 $J_0$ 和 $k$ 即有 (10)。Witt 次数和总的普通次数只随乘积中因子的个数相加，不因加数个数增加。

## 4. 使用的有限矩阵定理

为清楚起见，把 V 定理 3.1 的长度 2 情形按本文记号重述。用 $C_*,\rho,\zeta$ 分别控制次数、检验阶数和范数节省量，均为正有理数，$C_*\ge1,\ \zeta\le1$。按顺序取足够大的常数整数 $B_*,K_*$，任意至少为 2 的二次幂 $Q$，足够大的 $Q^2$ 的倍数 $N_*$，置 $\mathcal X=N_* B_*$。按 V 引理 5.4，只要越过 $B_*,K_*$ 的固定门槛，$N_*>K_*$ 且 $\mathcal H>2^{\mathcal X^2}$ 即足够。令
$$
 \mathcal H\le T\le2\mathcal H,\quad T\in\mathbb Z,\qquad
 b_{\rm sim}=\lfloor e^{-10\mathcal X}T\rfloor .
$$
取整数 $1\le f\le Q,\ 1\le d\le r,\ \log r\le\mathcal H,\ \log(r/d)\le N_*$。定理断言以下数据不能同时存在。矩阵均为 $r\times d$ 整数矩阵，范数是所有元素在相应绝对值下的最大值，素数处用 $|p|_p=1/p$。

1. 目标向量 $z_*\in\mathbb Z^f$ 满足 $\log^+\|z_*\|_\infty\le 2\mathcal H/K_*$。$S_1,S_2$ 满列秩，非零行位置不交，且
$$
\log\max_i\|S_i\|_\infty\le3T\mathcal H,\qquad
\sum_v\min_i\log\|S_i\|_v\le-\zeta T\mathcal H .
$$
2. 至多 $e^{999\mathcal X}$ 个辅助标签，每个有一个向量 $z_i\in\mathbb Z^f$ 和一个矩阵 $D_i$，满足
$\log^+\|z_i\|_\infty\le e^{-390\mathcal X}\mathcal H$，
$\log^+\|D_i\|_\infty\le e^{-150\mathcal X}T\mathcal H$。
3. 至少 $e^{900\mathcal X}$ 个不同素数 $\ell$，满足
$e^{-400\mathcal X}\mathcal H\le\log\ell\le e^{-399\mathcal X}\mathcal H$。每个有一组专属辅助标签，组间不交，组内 $z_i\equiv z_*\pmod{\ell^2}$ 且 $\sum_iD_i\equiv S_1-S_2\pmod{\ell^{b_{\rm sim}}}$。
4. 对任意大的素数 $p\equiv1\pmod4$ 中的无穷多个，存在 $d\times r$ 的 Witt 标量多项式矩阵 $\mathcal G$，次数至多 $C_* T p$。在对应向量处用整数映入长度 2 Witt 环，在 $z_*$ 处 $\mathcal G S_1$ 到权重 $\rho Tp$ 等于单位阵，在每个 $z_i$ 处 $\mathcal G D_i$ 到同一权重为零。

只有最后的 $\mathcal G$ 可以随证书素数 $p$ 改变。下一节逐项构造这些数据。

## 5. 矩阵、辅助标签和证书

### 5.1 选择常数

可将 $C_3$ 增大到整数，$\delta$ 缩小到有理数。令
$$
 d_a=D_0-\delta/2,\qquad d_b=C_3,\qquad C_*=C_3+2 .
$$
取充分小的正有理数 $\rho<1/4,\ \zeta<1$，使
$$
 2\rho C_3<\delta/4,\qquad \rho D_0<\delta/16,\qquad
 (C_3+1)\zeta<\delta/8.
$$
先按第 4 节取 $B_*,K_*$，再取 $J_0$，使其满足第 3 节所有要求且 $J_0>\max(K_*,4b,32/\delta)$。因为第 3 节的 $C_3,\delta$ 在 $J_0$ 之前选定，这个次序是可行的。取固定的二次幂 $Q\ge\max(2,f)$，必要时用零数位补齐到固定的 $f$。令
$$
 \mathcal H=(C_3+1)S,\qquad T=\lceil\mathcal H\rceil,\quad
 J=\lfloor\rho T\rfloor,\quad j_0=\lfloor J/2\rfloor .
$$

### 5.2 整数矩阵

以下用 $\omega(I)$ 表示普通变量单项式的加权次数，用 $|I|$ 表示通常的总次数。对 $\bullet=a,b$ 令
$$
 h_a=1,\quad h_b=m_0^T,\qquad
 L_\bullet=\lceil d_\bullet K T\rceil+kJ-\deg' h_\bullet.
$$
因为 $\deg' m_0\le D_0K+2bk$，两个 $L_\bullet$ 均至少为 $kJ$。对任一整数标签 $z$，令 $z'_\lambda$ 为它在第 $\lambda$ 个块的普通向量。构造两张矩阵 $S_{z,a},S_{z,b}$，行指标为 $(\lambda,\bullet,I)$，其中 $\lambda$ 遍历 (3) 的 $N$ 行，对应的 $I$ 满足 $\omega(I)\le L_\bullet$。列指标为 $|R|\le J$。各矩阵在自己的行上放
$$
 S_{z,\bullet}[(\lambda,\bullet,I),R]=
 [u^R]\ h_\bullet(z'_\lambda+u)(z'_\lambda+u)^I ,
 \tag{11}
$$
其余行全放零。这里 $u$ 是 $h$ 个普通形式变量。令 $S_1,S_2$ 为目标处两矩阵限制到 $|R|\le j_0$。每个矩阵都满列秩，因为 $|I|\le j_0$ 的单项式全部可用，且 $h_\bullet$ 在目标处非零，乘以它在截断 Taylor 环中可逆。

核对行列数。令 $h_1$ 为权重 1 的坐标数，$h_2$ 为权重 $k$ 的坐标数，$h=h_1+h_2$。有 $h_1=O_{J_0}(1), h_2=O_{J_0}(k^2)$，且对固定的充分大常数 $C_4$，
$$
 r\le 2N \binom{h_1+C_4 k T}{h_1}\binom{h_2+C_4 T}{h_2},\quad
 d=\binom{h+j_0}{h}\ge
 \binom{h_1+\lfloor j_0/2\rfloor}{h_1}
 \binom{h_2+\lfloor j_0/2\rfloor}{h_2}.
$$
上界来自 $L_\bullet=O(kT)$，下界在两组坐标各用一半次数即可。对照乘积公式，$\log(r/d)=O_{J_0}(k^2)$，而 $\log r=O_{J_0}(k^2\log(kT))<\mathcal H$。故可取 $N_*$ 为 $Q^2$ 的倍数，满足
$$
 N_*>K_*,\quad N_*\ge\log(r/d),\quad N_*\asymp k^2 .
$$
此时 $\mathcal X=N_* B_*\asymp k^2$，(2) 保证 $\mathcal H>2^{\mathcal X^2}$。这是用到 $\log H/k^4\to\infty$ 的主要一步。

目标的 Witt 标签向量只有共同的数位，故 $\log^+\|z_*\|_\infty\le k\log\theta\le2\mathcal H/K_*$。由 (11)，
$$
 \log\|S_{z_*,\bullet}\|_\infty
 \le (\lceil d_\bullet K T\rceil+kJ)\log\theta+O_{J_0}(kT)
 \le (d_\bullet+\rho/J_0+o(1))S T .
$$
第一步用到每个变量不超过 $\theta$ 的相应权重次幂，平移时二项式系数至多造成通常总次数乘 $\log2$ 的损失。$m_0$ 的系数和的对数为 $O_{J_0}(1)$。所以两个目标矩阵均满足大小限制。$S_2$ 的每个元素均被 $m_0(z_*)^{T-j_0}$ 整除，因为求 $j_0$ 阶以内的系数最多改动这么多个因子。这里 $m_0(z_*)=\theta^{MK}g_*^b$，对数是 $(D_0+o(1))S$。在无穷处用 $S_1$，在所有有限处用 $S_2$，得到
$$
 \sum_v\min_i\log\|S_i\|_v
 \le \big(d_a+\rho/J_0-(1-\rho)D_0+o(1)\big) S T
 <-\zeta T\mathcal H . \tag{12}
$$

### 5.3 在辅助素数处模拟

取 $\lceil e^{901\mathcal X}\rceil$ 个不同素数 $\ell$，满足第 4 节的区间且不整除 $g_*$。区间两端是对 $\log\ell$ 的限制，由 $\mathcal H>2^{\mathcal X^2}$，仅用 Bertrand 定理就能提供足够多素数。其中整除 $g_*$ 的至多 $O(e^{400\mathcal X})$ 个，因为 $\log g_*\sim S$。

每个 $\ell$ 只用一个辅助标签。要求全部数位，包括各块的普通数位，都与目标模 $\ell^2$ 相等，并且 (5)、(3) 的等式精确成立。

1. 对 $\theta,G$ 取正的模 $\ell^2$ 小代表，$G$ 与 $\ell$ 互素。对 $X,Y$ 除了规定模 $\ell^2$ 的余数，还各要求模 $G$ 等于 $-1$，用中国剩余定理即可。定义 $U=P_k(X)/G,\ V=P_k(Y)/G$，它们为整数且余数正确。
2. 对各行的 $u_\iota,w_\beta$ 也取小代表。用此处的 $\theta$ 算出 $t$，以此处的 $X,Y$ 代入 (3) 定义各个 $v_\beta$。
3. 在每个解码表达式中，先将除个位之外的数位取为规定余数的小代表，再由刚才的整数值确定个位。该个位必有规定的余数，且辅助数位不受目标的位值范围约束。

因为 $|\mathcal I|,N=O(k^2)$，各表达式次数 $O_{J_0}(k)$，全部所得变量的 $\log^+$ 至多 $O_{J_0}(k\log\ell)$。特别地，辅助 Witt 向量 $z_\ell$ 满足第 4 节的界。各块普通向量不同，也都满足这一大小界。

令 $M_\ell$ 为下列数组按模 $\ell^{b_{\rm sim}}$ 取最小非负代表，
$$
  \binom R\alpha (z'_{*,\lambda}-z'_{\ell,\lambda})^{R-\alpha}
   \quad (|R|\le J,\ |\alpha|\le j_0,\ R\ge\alpha),
$$
不满足逐坐标 $R\ge\alpha$ 时为零。这里数组**按块分别取**，因为普通变量不同。把 (11) 中该块两张矩阵之差右乘该块的 $M_\ell$，再把所有所得行按原顺序堆叠，得到一个 $r\times d$ 矩阵 $D_\ell$。由 Taylor 平移，$D_\ell\equiv S_1-S_2\pmod{\ell^{b_{\rm sim}}}$。每个遗漏项都含至少 $J+1-j_0$ 个普通坐标差，因而被 $\ell^{2(J+1-j_0)}$ 整除。此指数大于 $b_{\rm sim}$。

按 (11) 再估计一次，$\log^+\|D_\ell\|_\infty\ll_{J_0} k^2T\log\ell+\log\binom{h+J}{h}$。其中已经计入矩阵乘子的 $b_{\rm sim}\log\ell$。因 $\log\ell\le e^{-399\mathcal X}\mathcal H$，$\mathcal X\asymp k^2$，得到第 4 节的辅助矩阵界。证书只会使用一块的行，所以下一步仍可消去每个辅助矩阵。

### 5.4 在证书素数处核对展开

以上所有整数数据固定。对任意充分大的 $p\equiv1\pmod4$，取 (10) 中的块和两个多项式。要同时在该块比较 Witt 增量 $\xi$ 的权重至多 $\rho Tp$、普通增量 $u$ 的总次数至多 $J$ 的所有项。置
$$
 \Psi_b=F_b^T,\qquad
 \Psi_a=\sum_{j=0}^{\lfloor 2\rho T\rfloor}
 \binom Tj F_a^{T-j}(F_b-F_a)^j .
$$
在任何标签上，$F_b-F_a$ 的每项或者含有普通增量，或者 Witt 权重至少 $p$。因此被省去的项不影响所比较的范围。两个展开相等，目标处共同常数非零。又
$$
 \deg_{\rm Witt}\Psi_\bullet\le C_3Tp,\qquad
 \deg'\Psi_\bullet\le d_\bullet K T,\qquad h_\bullet\mid\Psi_\bullet .
$$
对 $\Psi_a$ 的普通加权次数用 $D_0-\delta+2\rho C_3<d_a$。

令 $\Omega$ 是目标处共同的截断展开。对每个 $|\alpha|\le j_0$ 在这个截断环中求 $u^\alpha/\Omega$，用 Witt 减法和普通减法分别把两个增量换回原变量，记所得多项式为 $V_\alpha(Z,Z')$。其 Witt 次数至多 $\rho Tp$，普通次数至多 $J$，故普通加权次数至多 $kJ$。在选定块的列上定义
$$
 \mathcal G[\alpha,(\lambda,\bullet,I)]
   =[(Z')^I]\big(V_\alpha\Psi_\bullet/h_\bullet\big).
$$
其他块的列全为零。所有普通单项式都已经列入，因为除去 $h_\bullet$ 后加权次数至多 $L_\bullet$。每项仍是 Witt 次数至多 $C_*Tp$ 的标量多项式。按 (11) 回乘，恰好是在取 $V_\alpha\Psi_\bullet$ 的普通 Taylor 系数。在目标处，限制到 $|R|\le j_0$ 就得 $[u^R]u^\alpha$，即单位矩阵。在每个辅助标签上，直到 $|R|\le J$，两块 $a,b$ 的结果相同，作差并右乘该块的 $M_\ell$ 后为零。上述各等式都保持到所需的 Witt 权重。

这满足了第 4 节的全部条件，与 V 定理 3.1 矛盾。所以 (2) 不成立。若 (1) 对任何绝对常数及充分大门槛都失败，就能逐次选出 (2) 的序列。因此 (1) 成立。

## 6. 结论的边界

本论证得到的是 $\log\log n=O(k^4)$，并没有得到 $k=O(1)$。已知的[距离下界](gap.md)只要求 $\log n\gg(\log k)^{3/2}/\sqrt{\log\log k}$。两边仍可同时成立。本文也没有给出可用于排除 $k=7$ 单独一解的计算门槛。
