# 固定次幂区间中的合格比例

沿用[位数固定次幂界](PowerGiant.md)的假设和前缀构造。这里把它的存在性结论加强为计数结论。只使用原来的外部输入，包括 Hughes 固定精度比较、相关数域的 GRH 和文中引用的指数和估计。以下是条件性的纸面证明。

**结论。** 对充分大的 $N\equiv12\bmod272$，$X=10^N$，存在至少
$X/(\log X)^{3+o(1)}$ 个不同的
$$
 m=3^9l,\qquad 0.3X<l\le0.6X,\qquad l\text{ 为素数}
$$
具有以下性质。将这些 $m$ 各自的全部可行正位数 $d$ 按递增次序排列。存在绝对常数 $C,C'>0$，使**任意相邻的 $T\ge X^C$ 项中至少有 $T/(\log X)^{C'}$ 项**满足
$$
 Q_d=\frac{a(m)10^{d+1}+1}{m-10}\in\mathbb N,\qquad
 \ell(Q_d)=d,\qquad P^-(Q_d)>X^{1.04}. \tag{1}
$$
$P^-$ 记最小素因数。由此可以同时保留[较长区间的比例下界](FiniteGiant.md)和[较短的位数上界](PowerGiant.md)。它仍允许两个大素数的乘积。

## 1. 增加两种平均权重

按[前文第 1 节](PowerGiant.md#1-筛选后需要检验的量)取 $\mathcal C,\mathcal M_0,W(k),k_p,o_p,g_p,U,V,R,P,r,T_0$。取
$$
 Z=X^{1.04},\quad u=\log\log Z,\quad Y=Z^{1/u^{402}},\qquad
 u_1=u,\quad u_2=1+\log u .
$$
此处 $u$ 与前文相差 $O(1)$，前文的尺度和集合定义保持原样。定义
$$
 J_i(n)=W(n)\prod_{\substack{q^a\parallel n\\q\in S_i}}(1+a/u_i),
 \qquad S_1=\{q:\ q\text{ 为素数}\},\quad S_2=\{q\text{ 为素数}:q>Y\}.
$$
证明
$$
 \sum_{l\in\mathcal C}\ \sum_{p\ {\rm 命中}}
    \frac{J_i(k_p)}{k_p}\mathbf1_{k_p>Y_i}
 \ll \mathcal M_0 u_i,\qquad Y_1=0,\quad Y_2=Y . \tag{2}
$$
此处命中只看 $7\le p\le Z$，2、3、5 已由前缀构造排除。由于 $J_i(n)$ 至少为
$W(n)(1+\sum_{q\in S_i}v_q(n)/u_i)$，(2) 同时给出[短区间比例定理的 (1)](DenseEnergy.md#1-命题)所需的三个平均上界。

## 2. 带权素数估计

用 $J_i$ 替换[前文第 2 节](PowerGiant.md#2-一个带权的等差数列估计)的 $F_v$。它仍为积性、沿整除关系单调、满足 $J_i(ab)\le J_i(a)J_i(b)$ 的函数，并且 $J_i(n)\le\tau(n)^2$。对固定正整数 $j$，写
$J_i(n)^j=\sum_{d\mid n}\lambda_{i,j}(d)$。系数非负，且
$$
 \lambda_{i,j}(q)\ll_j q^{-1/20}+\mathbf1_{q\in S_i}/u_i,\qquad
 \sum_{q\le Z,\ q\in S_i}1/q\ll u_i .
$$
第二个不等式在 $i=2$ 时来自
$\log\log Z-\log\log Y=402\log u$。故欧拉乘积给出
$$
 \sum_{P^+(d)\le Z}\lambda_{i,j}(d)/\varphi(d)\ll_j1,\qquad
 \sum_{n\le Z'}J_i(n)^j\ll_j Z'\quad(1\le Z'\le Z). \tag{3}
$$
与前文 (7) 的短约数分组完全一样，在每个 $D<n\le2D$，$2\le D\le Z$，若 $g/\varphi(g)\ll1$，则
$$
 \sum_{\substack{D<n\le2D\\1+gn\ {\rm 为素数}}}J_i(n)
 \ll\sum_{d\le\sqrt D}\lambda_{i,8}(d)
           \frac{D}{\varphi(d)\log D}\ll D/\log D .
$$
在最后一个区间也可限制 $n\le Z$。除以 $D$ 后沿二倍区间相加，保留 $n>Y_i$，得到
$$
 \sum_{\substack{n>Y_i\\1+gn\le Z\ {\rm 为素数}}}J_i(n)/n\ll u_i . \tag{4}
$$
其中 $i=1$ 的最小几项直接计入。

## 3. 合计全部命中

$p\mid UVP$ 的命中在每个前缀上只有 $O(1)$ 项，且 $\tau(k)^2/k\ll1$。其余先看 $r\nmid o_p$。[前文第 3 节](PowerGiant.md#3-大素数-r-不整除阶时)中的 $F_v(k)\log k/\log Z$ 全部换成 $J_i(k)\mathbf1_{k>Y_i}$，幂次节省的误差界仍成立，因为新权重至多 $\tau(k)^2=X^{o(1)}$。对每个 $g\mid R$ 的主项，$k_p=o_p/g\mid n=(p-1)/g$，故
$$
 \sum_{\substack{p\le Z\\g\mid o_p\\o_p/g>Y_i}}\frac gp\,J_i(o_p/g)
 \le\sum_{\substack{n>Y_i\\1+gn\le Z\ {\rm 为素数}}}\frac{J_i(n)}n
 \ll u_i .
$$
按前文 (8) 对 $U,V$ 相加即得 (2) 的这部分。

最后看 $r\mid o_p$。这部分甚至可以丢弃 $k_p>Y_i$ 的限制。[前文第 4.3 节](PowerGiant.md#43-求和)本来就没有依赖 $\log k/\log Z$。在 (11) 后改乘 $J_i(k)/k$，仍有 $O(X^{0.641+o(1)})$ 的总误差。例外情形仍由在固定数目素数外每个非零指数至少为 2 的整数上的收敛级数控制。普通情形的 $\sum_I D_b(I)/(ID_0)$ 收敛与这里的权重无关。$k\le\exp(\sqrt{\log x})$ 时用 (3) 的一次平均值，得到谐和和 $O(\sqrt{\log x})$。其余区间用 (3) 的二次平均值与前文 (13) 同样的 Cauchy 不等式，每段去掉 $k$ 的分母后得到
$$
 \sum_{D< k\le2D} D_b(V_a)J_i(k)\ll D D_b(I)D_b(U+10)
$$
（保留原求和范围）。故这部分总计 $O(\mathcal M_0)$，完成 (2)。

将 (2) 的两项分别除以 $u_i$ 后，与[前文第 5 节](PowerGiant.md#5-回到位数)中控制 $\mathcal B_0$ 和积分的上界相加，总和为 $O(\mathcal M_0)$。逐个前缀的总质量至多 1，合计 $\gg\mathcal M_0$。因此可先丢掉上界大于充分大常数的前缀，再保留总质量不低于充分小正常数的前缀，仍有 $\gg\mathcal M_0$ 个。对每一个保留的前缀，[短区间比例定理](DenseEnergy.md)的所有常数均可统一选择。由于可行位数正是 $d+1=e+2(j_0+rR t)$ 中的正位数，连续的下标对应相邻的可行位数。这给出 (1)。

例如对 $D\ge X^{C+2}$，$D<d\le2D$ 中每个保留前缀均有 $\gg D/(rR(\log X)^{C'})$ 个通过项。这里允许扩大 $C$。设 $K_0$ 是前缀构造中的标记素数个数，由 $rR=2^{-K_0-1}(P-1)U\prod_{i\le K_0}(1-1/p_i)\asymp X$，在该区间内合计至少有 $D/(\log X)^{C'+4}$ 个不同的整数商。同一位数上不同前缀的商不同，见[去重等式](Divergence.md#7-从密度到每一段位数的平均值)。
