# 两个子区间的乘积应该共享多少因子

假设 [原题](README.md)有一列 $k\to\infty$ 的解。取自然对数，写
$$
 H=\log n,\qquad R=\frac H{\log(2k)},\qquad S=kH .
$$
由[距离下界](gap.md)知 $R\to\infty$。对于两段中任意两个连续的下标区间 $I,J\subseteq\{1,\ldots,k\}$，有一致估计
$$
 \boxed{\ 
 \frac1S\log\gcd\left(\prod_{i\in I}(n+i),\prod_{j\in J}(m+j)\right)
 =\frac{|I|\,|J|}{k^2}
      +O\big(R^{-1/10}+k^{-1/6}\big) .\ } \tag{1}
$$
例如，将两段各自平分，取前段的前半和后段的后半。这两个半段的乘积必须共享对数为 $(1/4+o(1))k\log n$ 的因子。四种配对都成立。下文还给出同时控制许多小区间的平方和估计。本论证不分奇偶，不需要假设 $\log n$ 超过 $k$ 的某个正次幂，不使用 abc 或 Vojta 不等式。研究稿未经同行评审或 Lean 核验。

## 1. 记录每个素数的一次匹配

对每个素数 $p$，选取使 $v_p(n+i)$ 和 $v_p(m+j)$ 分别最大的 $i,j$，平手任取。将两边最大值的较小者记作 $a_p$，在 $(i,j)$ 处累加 $a_p\log p$，所得为 $w_{ij}$。记 $\mu_{ij}=w_{ij}/S$，用 $\mu(B)$ 表示某些位置的总和。

任一段内，除去选中的一个位置，其余 $p$ 进赋值之和至多 $v_p((k-1)!)$。对每个幂 $p^a$ 计数即可，去掉最大值后还剩至多 $\lfloor(k-1)/p^a\rfloor$ 个倍数。因两整段的乘积最大公因数正好是 $P_k(n)$，故
$$
 \sum_{i,j}\mu_{ij}=1+O(1/R).
$$
对任何两组下标 $I,J$，其乘积最大公因数的对数比 $S\mu(I\times J)$ 多出的部分在 $[0,2\log((k-1)!)]$ 内。若一个预选位置不在子集内，对应素数的贡献已经全部落在这项误差中。

## 2. 一整格平移不可能都是零点

以下引理也会用于[方向估计](direction.md)。取 $2\le r\le k/10$。设 $W\in\mathbb Z[x,y]$ 非零，总次数 $1\le D\le k^3$，写 $h(W)=\log\|W\|$，其中范数为系数绝对值之和。若
$$
 W(n-u,m-v)=0\qquad(0\le u,v<r,\quad u,v\in\mathbb Z),
$$
则
$$
 r\ll\sqrt D+\sqrt{\frac{D(h(W)+D\log(2k))}{H}} . \tag{2}
$$

证明时只取 $W$ 的不同本原不可约因子 $U$，记各自次数为 $d$，经过平移点数为 $t_U$。有 $\sum d\le D$ 及 $\sum h(U)\le h(W)+D\log4$，见[系数与 Mahler 测度的比较](distribution.md#2-一个高度很大的点只能落在一条这样的低次曲线上)。下面证明
$$
 t_U\ll 1+r\sqrt{\frac{d(h(U)+d\log(2k))}{H}} . \tag{3}
$$

若直线经过至少两个点，可用本原方程 $ax+by+c=0$，其中 $|a|,|b|\le r$。由 $1/k<m/n-1<2/k$，当 $a+b\ne0$ 时 $|an+bm|\ge n-2rn/k$，否则 $|an+bm|\ge n/k$。扣去 $2r^2$ 的平移误差，仍有 $h(U)\ge H/2$，故由 $t_U\le r$ 得 (3)。

若 $d>1$ 且 $t_U\ge2$，取点对作差，非零差向量不足 $4r^2$ 种。有一个非零整数平移 $w$ 使 $U$ 与 $U(\cdot+w)$ 共有至少 $t_U(t_U-1)/(4r^2)$ 个不同的平移点。两个多项式互素，否则不可约性及最高齐次项不变迫使二者相等。这将使过一个有理零点、方向为 $w$ 的整条直线都落在曲线上，不可能。

用坐标 $z=x+(k+1)y,y$。所有平移点的 $z$ 互异，且 $z>n/2$。消去 $y$ 的整数结果式非零，系数和的对数为
$$
 O(dh(U)+d^2\log(2k)).
$$
这是将坐标替换、平移的系数和损失 $O(d\log k)$ 计入，再展开至多 $2d$ 阶的 Sylvester 行列式所得。若因子与 $y$ 无关，则不可约且有有理根，已属于直线情形。结果式除去 $z$ 的公因幂后，其非零常数项被各个不同整数根之积整除。比较两边即得 (3)。

将 (3) 求和并用 Cauchy 不等式，得到
$$
 r^2\ll D+r\sqrt{\frac{D(h(W)+D\log(2k))}{H}} .
$$
解这个二次不等式就得到 (2)。非零常数当然不会在任何点上消失。

## 3. 用同一个多项式检验一批格点权重

取 $0<\varepsilon<1/10$，$\varepsilon\ge k^{-1/3}$，$T=\lceil1/\varepsilon\rceil$。选一个足够大的绝对常数 $C_0$，令
$$
 r=\left\lceil C_0\left(\sqrt{kT}+\frac{kT}{\sqrt{\varepsilon R}}\right)\right\rceil .
$$
下文只在 $r\le k/10$ 时使用。给展开方阵 $[1,k+r]^2$ 的每个整数位置指定非负整数 $s_{ab}$。若
$$
 0< L=\left(\sum_{a,b}s_{ab}(s_{ab}+1)\right)^{1/2}\le 4kT ,
$$
则存在平移 $0\le u,v<r$，使
$$
 \sum_{i,j}\mu_{ij}\,s_{i+u,j+v}\le
  \frac{\lceil(1+\varepsilon)L\rceil}{k}
    \left(1+O(1/(\varepsilon R))\right). \tag{4}
$$

令 $D=\lceil(1+\varepsilon)L\rceil$。在总次数至多 $D$ 的整数多项式中，要求 $W$ 在每个 $(-a,-b)$ 处至少有 $s_{ab}$ 重零点。这是要求平移后总阶小于 $s_{ab}$ 的 Taylor 系数全为零，条件数为 $L^2/2$。未知数有 $\binom{D+2}2$ 个，至少比条件数多出 $\varepsilon$ 的固定倍数所占的比例。矩阵元素至多 $(2k+2)^D$。用[整数核向量的抽屉原理](seven.md#11-分母的大小)，可取非零 $W$，满足
$$
 h(W)\ll D\log(2k)/\varepsilon .
$$
因 $D\le 5kT$，由 (2) 及 $C_0$ 的选择，至少有一处 $W(n-u,m-v)\ne0$。对这一处，若 $p$ 分配给 $(i,j)$，则两个局部坐标 $n+i,m+j$ 同时被 $p^{a_p}$ 整除。展开知该非零整数值被 $p^{a_p s_{i+u,j+v}}$ 整除。它的绝对值至多 $\|W\|(2n)^D$，故得 (4)。

## 4. 同时比较许多个子区间

把两条下标轴各自分成连续区间，每个长度至少为 $b$。令 $B$ 遍历所得小矩形，$\nu_B=|B|/k^2$。沿任意满足
$$
 \epsilon_b=\left(\frac{k}{b^2}\right)^{1/3}
             +\left(\frac{k^2}{R b^2}\right)^{1/5}\longrightarrow 0
$$
的序列，有
$$
             \sum_B\frac{(\mu(B)-\nu_B)^2}{\nu_B}\ll \epsilon_b. \tag{5}
$$
所以只要 $b/\max(\sqrt k,k/\sqrt R)\to\infty$，即可同时控制所有这些格块的总误差。格块边界与分法均可依赖于解。

取 $\varepsilon=\epsilon_b$，则第 3 节的 $r$ 满足 $r/b\ll\varepsilon$，最终 $r\le k/10$。任给非负实数 $c_B$ 满足 $\sum_B\nu_B c_B^2=1$。把每个 $B$ 向两个坐标的正方向各扩张 $r$ 个单位，在扩张后的每个整数位置要求 $s_{ab}\ge\lceil T c_B\rceil$。取这些要求的最大值，未覆盖处取零。由各扩张矩形的面积至多是原来 $(1+r/b)^2$ 倍，及 $\sum_B\nu_B c_B\le1$，得
$$
 L^2\le k^2(1+r/b)^2\sum_B\nu_B(T c_B+1)(T c_B+2)
 \le k^2T^2(1+O(\varepsilon)).
$$
对第 3 节选出的平移，每个格块原有的点都仍在其扩张内，故由 (4)
$$
 \sum_B c_B\mu(B)\le 1+O(\varepsilon).
$$
取 $c_B$ 正比于 $\mu(B)/\nu_B$，得到 $\sum_B\mu(B)^2/\nu_B\le1+O(\varepsilon)$。展开平方并用第 1 节的总量估计，即得 (5)。Cauchy 不等式也给出 $\sum_B|\mu(B)-\nu_B|\ll\sqrt{\epsilon_b}$。

## 5. 不限制所选区间的长度

为得到 (1)，可避免对很短的边界区间使用 (5)。在第 3 节取
$$
 \varepsilon=k^{-1/3}+R^{-1/5},\qquad
 \delta=\sqrt{\varepsilon},\qquad r/k\ll\varepsilon .
$$
任取一个下标矩形 $B$，记 $\nu=|B|/k^2$。在整个展开方阵取 $s_{ab}=T$，并在 $B$ 向两轴的正方向各扩张 $r$ 后的矩形中改为 $\lceil T(1+\delta)\rceil$。于是
$$
 \frac{L^2}{k^2T^2}\le 1+2\delta\nu+O(\varepsilon).
$$
用 (4) 得 $1-O(1/R)+\delta\mu(B)\le1+\delta\nu+O(\varepsilon)$。这给出 $\mu(B)\le \nu+O(\sqrt{\varepsilon})$。补集可分成至多四个矩形，再用总量估计即有反向不等式。回到第 1 节的实际最大公因数，误差只再加 $O(1/R)$，证明了 (1)。

也可以只保留 $p>k$ 的权重。总共减去的归一化质量为 $O(\pi(k)/k)=O(1/\log(2k))$。由非负性，上述 (1) 的误差相应增加这一项，(5) 的平方和上界也只需增加同阶的一项，因为 $\sum_B\mu(B)^2/\nu_B$ 只会变小。

式 (1) 和 (5) 仍允许每个格块的权重分散在许多不同素数上。它们没有给出某个单独位置必须共享一个大素因子的结论。
