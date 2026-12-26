# 同时约束许多前缀之间的重复因子

固定正整数 $D$，从许多前缀 $m$ 中各取任意一些位数 $D<d\le2D$。对每个所取的 $(m,d)$，记
$$
 A_m=a(m),\quad B_m=m-10,\quad Q_{m,d}=\frac{A_m10^{d+1}+1}{B_m} .
$$
只取分母为正且商为整数的项。假定不同前缀的 $A_m$ 两两不同，并满足
$$
 \boxed{\quad A_m\text{ 为奇数，无平方因子，且 }3\mid A_m.\quad} \tag{1}
$$
第 5 节给出与原题同一定义的 Lean 不等式。证明不使用素数分布或 abc 假设。

## 1. 结论

设前缀数为 $J$，每个 $A_m\le H$。对所有入选的商，记乘积为 $P$，最小公倍数为 $L$。则
$$
 \boxed{\quad \log P\le 2\log L+
 O\left((J D^{3/2}+J^3 D^{5/3})\log(10H)\right).\quad} \tag{2}
$$
同一个前缀可以任取全部可行位数，也可以仅取某个筛选之后的子集。

这条不等式直接限制小素因子幂的总贡献。记
$$
 \psi(Z)=\sum_{p^e\le Z,\ e\ge1}\log p
$$
为第二个 Chebyshev 函数。对 $Z\ge2$ 有
$$
 \sum_{m,d}\sum_{\substack{p^e\parallel Q_{m,d}\\p^e\le Z}}
 e\log p \ \le\ 2\psi(Z)+O\left((JD^{3/2}+J^3 D^{5/3})\log(10H)\right). \tag{3}
$$
这里内层是商的**完整素数幂**，例如 $p^3\parallel Q$ 且 $p^3>Z$ 时，不把里面的 $p,p^2$ 单独提出来。实际上，按层计入所有 $p^e\mid Q,\ p^e\le Z$、每层只加 $\log p$，也成立。

注意，单用 (2) 不能直接得到 (3)，因为某些很大的素数只出现一次，$\log P-2\log L$ 中可能有负项。下面会单独证明 (3)。

例如取 $H\le D^{1/12}$，则 $J\le H$，上述误差至多 $O(D^{23/12}\log(2D))$。若各 $Q_{m,d}$ 确有 $d$ 位，因为 $\psi(Z)\ll Z$，其每个完整素数幂都不超过 $Z$ 的商最多有
$$
 O\left(Z/D+D^{11/12}\log(2D)\right) \tag{4}
$$
个。取 $Z=D^2$，数量级至多为 $O(D)$，不论该集合里原来有多少个商。

## 2. 三个前缀的短关系

取三个不同的 $A,B,C$ 满足 (1)。若
$$
 10^i A^j B^k C^l=10^s A^s B^s C^s ,
$$
则必有 $i=j=k=l=s$。先在 2 处取赋值得 $i=s$，在 3 处取赋值得 $j+k+l=3s$。由 $A\ne B$ 可在某个素数处取到不同的赋值 0 和 1。$C$ 在该素数处的赋值也只有 0、1 两种可能，因此再用指数和，得到 $j=s$ 或 $k=s$。对另两对同理，于是至少两项等于 $s$，剩下的一项也只能是 $s$。

设正整数 $F$ 同时整除
$$
 A10^u+1,\qquad B10^v+1,\qquad C10^w+1 .
$$
取 $s$ 满足 $1+u+v+w<s^3$。在 $0\le x,y,z,t<s$ 的 $s^4$ 个点上看整数
$$
 x+u y+v z+w t .
$$
其值落在 $[0,s(1+u+v+w))$ 中，故存在两个不同的点取同一个值。取横坐标之差，另外三个坐标取反向差，再各加 $s$，得到 $0\le i,j,k,l<2s$，不全等于 $s$，而且
$$
 i+us+vs+ws=s+uj+vk+wl. \tag{5}
$$
左端的 $10$ 次幂乘 $A^{j+s}B^{k+s}C^{l+s}$ 后，可提取 $(A10^u)^s(B10^v)^s(C10^w)^s$，右端同样提取指数为 $j,k,l$ 的三项。它们模 $F$ 均为 $\pm1$。平方后得到
$$
 F\ \bigm|\ (10^i A^j B^k C^l)^2-(10ABC)^{2s}.
$$
右端非零。令 $K(A,B,C;s)$ 是对全部 $0\le i,j,k,l<2s$ 取上述差的绝对值再连乘的结果，等于零的因子换成 1。如此定义在三个系数有重复时也给出一个正整数。每个因子至多为 $(10ABC)^{4s}$，故
$$
 1\le K(A,B,C;s)\le(10ABC)^{64s^5}. \tag{6}
$$
这个整数只看三个编码和 $s$，与三个位数具体如何选择无关。上面证明了所有同时整除三项的 $F$ 都整除它。

## 3. 逐层合计

按 $m$ 分行。记 $T_m$ 为所取位数，$P_m$、$L_m$ 为该行的乘积和最小公倍数。由[单行重复量的证明](Overlap.md#5-lean-中的显式界)，若 $2D<(2^r)^2$，则
$$
 P_m\le (10A_m)^{192(2^r)^3}L_m . \tag{7}
$$
这里取步长 1。在 $T_m$ 外把数列填成 1，使每一项都整除 $A_m10^{1+d}+1$。$A_m$ 不可能是 10 的幂，因为它被 3 整除。于是可以直接使用 [`Overlap.within`](OverlapBlocks.lean)。填充的 1 不影响所取的乘积和最小公倍数。

固定一个素数 $p$ 和一层 $e\ge1$，令 $n_{p,e}$ 为全部被 $p^e$ 整除的商的个数，$c_{p,e}$ 为它们分布的行数。则
$$
 \sum_{p,e}(n_{p,e}-c_{p,e})\log p
 =\sum_m\log(P_m/L_m).
$$
若 $c_{p,e}\ge3$，任取三个涉及的不同前缀，每个对应的 (6) 都至少含这一层 $p^e$。对所有**有序**三元组求和时，每层至少分到 $(c_{p,e}-2)_+$ 次。取 $s^3>1+3(2D+1)$，故
$$
 \sum_{p,e}(c_{p,e}-2)_+\log p
 \le\sum_{m,m',m''}\log K(A_m,A_{m'},A_{m''};s).
$$
加上重复前缀的三元组只会增大右边。取满足条件的最小 $r,s$，则 $2^r\ll\sqrt D,\ s\ll D^{1/3}$。由 (6)、(7) 得
$$
 \boxed{\quad
 \sum_{p,e}(n_{p,e}-2)_+\log p
 \ll (JD^{3/2}+J^3 D^{5/3})\log(10H).\quad} \tag{8}
$$
这说明在每个素数的每层允许两次以后，超出的次数很少。对所有层相加，头两次总计至多 $2\log L$。只算 $p^e\le Z$ 的层，头两次总计至多 $2\psi(Z)$。分别得到 (2)、(3)。

## 4. 一个不涉及素数幂的变体

若只数小的**不同素因数**，同样推导在 $e=1$ 时给出
$$
 \sum_{m,d}\ \sum_{p\le Z,\ p\mid Q_{m,d}}\log p
 \le 2\sum_{p\le Z}\log p+O((JD^{3/2}+J^3D^{5/3})\log(10H)). \tag{9}
$$
完整素数幂大，不保证底下的素数也大。将 (9) 与额外的去重后素因子乘积下界结合，才能对只出现一次的大素因数作结论。

## 5. Lean 的有限不等式

* [TripleBases.lean](TripleBases.lean) 用 `Triple.Marked` 表示 (1)，`Triple.independent` 证明指数的唯一性。
* [TripleLabels.lean](TripleLabels.lean) 中 `Triple.labels` 证明 (5)。[TripleMesh.lean](TripleMesh.lean) 证明整除同一个正整数及界 (6)。
* [TripleCharge.lean](TripleCharge.lean) 对每个素数保留赋值最大的两行，让其他每行与它们各组成一个三元组。`Triple.charge_prod` 给出乘积整除式。[TripleRows.lean](TripleRows.lean) 的 `Triple.row_product` 把三行中的素数幂落实到三个具体的整数商，再接 (6)。
* [TripleResult.lean](TripleResult.lean) 中 `Triple.product_lcm_sq` 使用 `OeisA67599.a` 和 `Progression.term`，允许每个前缀分别选任意有限的 $T_m$。要求 $d<(2^r)^2,\ 1+3(d+1)<s^3$ 对所选各项成立。结论为
$$
 P\le
 \left(\prod_m (10A_m)^{192(2^r)^3}\right)
 \left(L^2\prod_{m,m',m''}(10A_mA_{m'}A_{m''})^{64s^5}\right).
$$
这给出了 (2) 的有限版本。按素数幂分层的 (3)、(8)、(9) 及渐近推论为纸面证明。
