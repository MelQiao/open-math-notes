# 不同前缀可以同时得到超过前缀大小的最小素因数

[单个前缀的结果](DenseGiant.md)允许每个前缀自行选择位数。[早先的公共位数结果](SameLength.md)把多个前缀放在同一个位数上，需要位数的上界呈指数增长，小素因数门槛低于前缀。这里用[同时选择引理](JointSieve.md)让三个条件同时成立。

**条件性结论。** 沿用 [DenseGiant.md](DenseGiant.md) 的外部输入，包括 Hughes 预印本的固定精度比较、所用数域的 GRH 和[越过前缀大小的筛选](BeyondPrefix.md)中列出的估计。以下是纸面证明。设 $N\equiv12\bmod272$ 充分大，$X=10^N$，$u=\log\log(X^{1.04})$。存在绝对常数 $C>0$，对
$$
 12000X\le z\le X^{1.04},\qquad
 1\le k\le \frac{X^2}{z}\exp(-Cu^{10})
 \tag{1}
$$
可取 $k$ 个互异前缀
$$
 m_i=G l_i,\qquad G=3^9=19683,\quad
 0.3X<l_i\le0.6X,\qquad l_i\text{ 为素数}.
$$
在**任意连续 $\lceil X^{Ck}\rceil$ 个不小于 $12000X$ 的位数**中，存在同一个 $d$，使所有
$$
 Q_i=\frac{A_i10^{d+1}+1}{B_i},\qquad
 A_i=a(m_i),\qquad B_i=m_i-10
$$
都是 $d$ 位整数，且 $P^-(Q_i)>z$。这里 $P^-$ 是最小素因数。每个商都大于全部前缀。对每个这样的 $d$ 和所有 $i\ne j$，
$$
 \boxed{\quad \gcd(Q_i,Q_j)=1,\quad
 \gcd(B_i Q_i,B_j Q_j)=U,\quad
 \gcd(m_iQ_i,m_jQ_j)=G .\quad} \tag{2}
$$
$U$ 是构造中的公共分母因子。此外，$H=390GX+G+100$ 时，所有 $Q_i$ 都与同一个整数 $H10^{d+1}+G$ 互素。

特别地，$z=X^{1.04}$ 时，对于任意固定 $\epsilon>0$ 可取 $k\le X^{0.96-\epsilon}$。把 $z$ 取为 $12000X$，则可取 $k\le X^{1-\epsilon}$。若只要固定个数的前缀，位数上界为 $X$ 的固定次幂。可以先选定这些前缀，随后在**任何**指定的足够长区间中寻找公共位数。

**到原题还有多远。** 任何一个 $Q_i$ 为素数就有 $a(m_i Q_i)=m_i Q_i$。若原题无解，每个这样的公共位数必须出现至少 $k$ 个互不相同且大于 $z$ 的素因数，计入重数至少 $2k$ 个。事后再指定少于 $k$ 个素数，总有某个商与它们全都互素。但 $Q_i$ 本身有 $d$ 位，完全可能每项都是两个大素数的乘积。

## 1. 取一组只在一个大素数上相互独立的前缀

用[前缀构造](GiantPrefix.md#1-所需的前缀)及[单个前缀的计数](DenseGiant.md#3-合计全部命中)最后保留的一组，记 $Z=X^{1.04},\ L=\log Z$。它们有
$$
 \begin{gathered}
 B_i=U P_i,\quad P_i=2V r_i+1,\quad
 A_i=390X+10 l_i+1,\quad GA_i=10B_i+H,\\
 d+1=e+2j,\qquad j\equiv j_{0,i}\pmod{r_i R}.
 \end{gathered} \tag{3}
$$
这里 $P_i,r_i$ 为素数，$U,V,R\le \exp(O(u^{10}))$，$e\in\{0,1\}$。每个前缀对应 (3) 中唯一的一类整数商下标。暂时允许这些小参数随 $i$ 改变。

在至少 $X/(\log X)^{3+o(1)}$ 个前缀中，按 $(U,V,R,e,j_{0,i}\bmod R)$ 分组，取最大的一组。记组内人数为 $m$，共有的余数为 $b\in[0,R)$。存在 $W=\exp(C_0u^{10})$，使
$$
 X/W\le m\le X,\qquad X/W\le r_i\le X,\qquad
 2UV r_i+U+10=G l_i.
$$
最后一个等式也说明 $r_i$ 两两不同。取 $t$ 为公共自变量，$j=b+Rt$，每个前缀的整除条件等价于
$$
 t\equiv\beta_i\pmod{r_i}
$$
中的一类。因为 $U+10\le2UV$，取 $x=0.3X$，任意 $i,h$ 都有
$$
 2UVr_h+U+10\le2Gx<2(2UVr_i+U+10),
$$
从而 $r_h\le2r_i$。特别地，因 $V>1$，每个 $P_i$ 都大于所有 $r_j$。这些 $r_j$ 也都大于 $U,V,R$。

## 2. 先只改变自己的一个余数

固定 $i$，将 $t$ 的 $r_i$ 坐标换为 $\beta_i$，其他素数坐标不动。以下操作在包含全部所需模数的有限公共周期上进行。对素数 $p\le z$，记改变后 $p\mid Q_i$ 的条件为 $E_{ip}$。2、3、5 已排除。它或者为空，或者为模 $h_{ip}$ 的一个剩余类，其中
$$
 h_{ip}=\operatorname{ord}_{B_i p}(10^{2Rr_i}).
$$
这是因为只改自己的余数后，对应于在整数商的原数列上选下标。具体地，$p\nmid B_i$ 时，
$$
 o_p=\operatorname{ord}_p(100),\qquad
 h_{ip}=o_p/\gcd(o_p,Rr_i)\le p-1.
$$
$p\mid B_i$ 时 $h_{ip}\mid p$。见[单个前缀的周期公式](BeyondPrefix.md#1-记号与分工)。这两个公式都说明 $r_i\nmid h_{ip}$，第一种用 $r_i^2>Z$，第二种用 $r_i\nmid B_i$。因此若原数列写成 $t=\beta_i+r_i v$，只需把原禁类中用到的 $v$ 换成
$$
 v\equiv r_i^{-1}(t-\beta_i)\pmod{h_{ip}}.
$$
如果原先采用另一个起点，多一个固定的整数平移即可。

为统一记号，把 $p\le Z$ 的所有 $h_{ip}$ 以及所有 $r_i$ 取最小公倍数 $M$。每个 $r_i$ 在 $M$ 中恰好一次。用单个前缀的权重时，先照原证明筛到 $Z$，即使本页只要求通过 $z$。由 [DenseGiant.md 第 3 节](DenseGiant.md#3-合计全部命中)与 [DenseEnergy.md 第 1、2 节](DenseEnergy.md#1-命题)，原来的 $\mu_i$ 满足
$$
 \mathbf E\mu_i\gg1,\quad \mathbf E\mu_i\le1,\quad
 \mathbf E\mu_i\log_+\mu_i\ll u.
$$
在原数列上取 $s_i=\min(\sqrt{\mu_i},L^{C_1/2})$，$C_1$ 足够大保证 $\mathbf E s_i^2\gg1$。再用上面的仿射变换把它移到公共变量 $t$ 上。这个变换在 $s_i$ 用到的所有模数上可逆，保留各个低位条件均值和每个最小周期的能量。截断本身不会增加任何一次重抽数位时的平方距离。

这样就满足[同时选择引理](JointSieve.md#1-设定与结论)中关于 $s_i$ 的各项要求。具体说，(2) 来自 [DenseEnergy.md (3)](DenseEnergy.md#2-要近似什么)。禁类模数 $h$ 上的条件均值用 [EnergySieve.md (1)](EnergySieve.md#1-允许使用的权重) 中的 $W(h)$ 控制，这个权重与本页的人数参数 $W$ 无关。引理 (3) 则正是该页第 2 节假设的一部分。原前缀筛选已让这些常数对全部保留的标号一致。

## 3. 改变其他余数带来的冲突

$p\mid B_i$ 时，$h_{ip}$ 不含其他 $r_j$。$p\nmid B_i$ 时，$o_p\le p-1<(\min_j r_j)^2$，所以 $h_{ip}$ 至多含一个这样的 $r_j$。若 $r_j\mid h_{ip}$，则 $p=1+a r_j$，且 $r_j$ 只出现一次。定义 $C_{ijp}$ 为把 $E_{ip}$ 中的 $r_j$ 坐标改为 $\beta_j$ 后的条件。它为空或为模 $h_{ip}/r_j$ 的一个类，和其他被选中的标号无关。

**冲突计数。** 固定 $t,j,p$，至多有一个 $i$ 命中 $C_{ijp}$。事实上，$r_j\mid o_p$，所以其他任何 $r_i$ 都不整除 $o_p$。在 $r_j$ 坐标改成 $\beta_j$ 后，模 $p$ 的 $10^{d+1}$ 对所有相关的 $i$ 是同一个单位 $T$。若同时命中 $i,h$，则
$$
 0\equiv (A_i-A_h)T=10(l_i-l_h)T\pmod p.
$$
所以 $p\mid l_i-l_h$，由 $G(l_i-l_h)=2UV(r_i-r_h)$ 且 $p>r_j>2UV$（充分大的 $X$）可得 $p\mid r_i-r_h$。但第 1 节给出 $|r_i-r_h|\le\min_j r_j<p$。这迫使 $r_i=r_h$。

对每个 $j$ 至多有 $z/r_j$ 个这样的 $p$。因此引理中的 $D$ 满足
$$
 D=\frac1m\sum_{i\ne j,p}\mathbf P(C_{ijp})
   \le W z/X .
$$
取 (1) 中的 $C$ 足够大。由 $m\ge X/W$ 和 $B=L^{C_1}$ 得引理 (1) 中的 $kB^2(1+D)L/m=o(1)$。由 $D/m\le W^2 z/X^2$ 和 $\tau(h)^6=X^{o(1)}$ 一致成立，也得引理 (4)。

若同时选入若干标号并在它们全部的 $r_i$ 坐标上改为指定余数，则每个实际命中，要么已由 $E_{ip}$ 记录，要么已由某个 $C_{ijp}$ 记录。在一个类被另一个类取代时，保留原禁类只会加强限制。

## 4. 从余数换回实际位数

对每个互异标号的有序 $k$ 元组 $S$，设 $D_S=\prod_{i\in S}r_i$。由中国剩余定理，选 $0\le b_S<D_S$，使 $b_S\equiv\beta_i\bmod r_i$ 对 $i\in S$ 成立。定义模 $M$ 的置换
$$
 \theta_S(v)\equiv v\pmod{D_S},\qquad
 \theta_S(v)\equiv b_S+D_S v\pmod{M/D_S}.
$$
因 $(D_S,M/D_S)=1$，这是在每个素数幂坐标上可逆的仿射变换，且诱导每个约数上的置换。对 $\theta_S(v)$ 改动所有入选的 $r_i$ 坐标后，恰得 $b_S+D_S v\bmod M$，于是实际位数为
$$
 d=e-1+2\big(b+R(b_S+D_S v)\big). \tag{4}
$$
所有关于余数的讨论都可以先取充分大的代表，使指数为正。式 (4) 为正时，与这些代表的检验结果一致。

[同时选择引理](JointSieve.md)现在给出至少 $(m/L^{C_2})^k$ 个有序 $S$，每个都有如下性质。在 (4) 的任意连续 $T\ge X^{C_2 k}$ 个正位数中，至少有 $T L^{-C_2 k}$ 个位数的所有商都避开 $p\le z$。$C_2$ 允许放大。由于 $2R D_S\le X^{2k}$，再放大 (1) 中的 $C$，即得对通常连续整数区间的结论。$10 A_i<B_i\le100 A_i$ 保证每个整数商恰有 $d$ 位，见 [NinePrefix.lean](NinePrefix.lean) 和 [Progression.lean](Progression.lean)。

## 5. 公因数

对 $i\ne j$，两个分子之差为 $10^{d+2}(l_i-l_j)$。因此任何商的公共素因数都整除 $l_i-l_j$，而 $0<|l_i-l_j|<z$。这证明两两互素。每个 $Q_i$ 也与所有 $m_j,B_j$ 互素，因为后两者小于 $z$。由 $B_i=UP_i$ 且 $P_i$ 是互异素数，$m_i=Gl_i$ 且 $l_i$ 是互异素数，立即得到 (2)。

最后注意到
$$
 H10^{d+1}+G=B_i\big(G Q_i-10^{d+2}\big).
$$
$Q_i$ 与 10 互素，因而 $\gcd(Q_i,H10^{d+1}+G)=\gcd(Q_i,B_i)=1$。这里第一处等号对所有给出整数商的位数都成立。

[JointConflict.lean](JointConflict.lean) 核验冲突计数中的短区间及唯一性。[JointRow.lean](JointRow.lean) 核验 (2) 与最后的最大公因数恒等式。其余 Lean 覆盖范围见[同时选择引理末节](JointSieve.md#核验范围)。上游原题中的存在性还没有被证明。
