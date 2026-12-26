# 在主素数上同时保留一个二次符号和两层筛选

本文证明[前缀构造](FreePrefixes.md)所需的估计。难点是要测试的二次特征随前缀变化，导子可与整个前缀一样大。我们只控制对许多前缀的平均。使用[系数选择](QuadraticTags.md)和[带有阶条件的素数分布](ControlledPrimes.md)及其所列外部输入。

## 1. 允许依赖于小素数乘积的条件

沿用 $X,Y,G=3^{14}u,T,L=\log T,\chi_u,\mathcal R,\mathcal D_u$。令 $z=L^a,\ w=L^B$，固定 $B>a\ge1$。设 $M=T/L^{O(1)}$ 且 $M\le T$。在 $M<P\le2M$ 使用 [ControlledPrimes.md](ControlledPrimes.md) 的权 $\omega(P)$ 和主项 $\mathcal M\asymp M/L^2$，同一批参数 $u$ 共用这一权重。那里的分布式精度和模数上限取决于 $a,B$ 及本页的固定截断阶，最后再选择。用到的区间限制可以放到 $\omega$ 的光滑函数中。

对每个 $u$ 取一批整数 $b$ 的均匀平均，允许另有一个有限随机参数。我们只要求

1. 每个 $b\equiv1\bmod3$，全部素因数大于 $\max(w,u)$。$w>u$。
2. 对任何模 $u$ 的剩余类，这批 $b$ 落在其中的比例是 $O((\log L)^2/u)$。

对固定的 $u,b$ 和随机参数，置
$$
 \ell=(bP+10)/G .
$$
只在 $G\mid bP+10$ 时使用 $\ell$。对每个 $3\le q\le z,\ q\ne5$ 的素数，指定一个对 $\ell$ 禁用的模 $q$ 剩余类。它可依赖 $u,b$ 和随机参数，不能再依赖 $P$。写 $x_q$ 为落入该类的指示函数。令
$$
 I_F=\prod_q(1-x_q).
$$
用[分组容斥](PrimitiveCount.md#2-一个只占用固定次幂模数的筛法)取下界 $\lambda_F=U_F-E_F\le I_F$，3 处用精确因子 $1-x_3$。具体说，把 $q\ge7$ 以端点 $z^{2^{-j}}$ 分组，从最大的组开始编号 $j=0,1,\ldots$。每组 $U_j$ 取容斥到 $2k+2j$ 阶，$D_j$ 是再下一阶的基本对称和，取
$$
 U_F=\prod_j U_j,\qquad E_F=\sum_j D_j\prod_{i\ne j} U_i,
$$
并给两者乘上 3 处的因子。$k$ 是足够大的绝对常数。于是 $\lambda_F$ 是 $\prod_{q\mid d}x_q$ 的线性组合，系数为 $0,\pm1$，$d$ 无平方因子且
$$
 d\le z^{C_0},\qquad C_0=\sum_{j\ge0}(2k+2j+1)2^{-j}+1. \tag{1}
$$
它可以取负值。以下的误差估计会计入这些项。

记 $\mathbf E$ 为 $b$ 和随机参数的平均，约定指标为零时相应的项为零。定义
$$
 W_u(P)=G\mathbf E\left[\mathbf1_{G\mid bP+10}\Lambda_w(\ell)\lambda_F\right],
 \qquad
 V_u(P)=G\mathbf E\left[\mathbf1_{G\mid bP+10}\Lambda_w(\ell)\right].
$$

**结论。** 对预先选定的 $\sigma\in\{1,-1\}$，至多去掉 $L^6$ 种不同的 $\mathcal D_u$ 后，每个剩余的 $u$ 都有
$$
 \boxed{
 \sum_{\chi_u(P)=\sigma}\omega(P) W_u(P)\gg \frac{1}{\log z}\sum_P\omega(P)V_u(P),
 \qquad \sum_P\omega(P)V_u(P)\gg \frac M{L^2}.
 } \tag{2}
$$
隐含常数可依赖所有固定参数。为使用 (2)，每个 $u$ 的整批 $b$ 和禁用类须在估计前选好。这里没有要求估计对同一 $u$ 的所有可能选择同时成立。

## 2. 先不分符号

若 $b\equiv-10\bmod u$，则 $G\mid bP+10$ 迫使 $P\equiv1\bmod u$，没有这样的 $P$。由第二个条件，这类 $b$ 至多占 $o(1)$。对其余 $b$，$P\equiv-10/b\bmod G$ 固定为一个允许的单位类，在 3 处为 $2\bmod3$。按[分布式 (1)](ControlledPrimes.md#1-分布式)，质量主项为 $\mathcal M/\rho(G)$，其中 $G/\rho(G)=3u/(u-2)$。

在此类之上，$P$ 的各个新素数坐标在主项里独立。若 $q\ge7$ 且 $q\ne u$，$P\bmod q$ 在除 $0,1$ 以外的 $q-2$ 个类上均匀，故 $\ell\bmod q$ 在 $q-2$ 个类上均匀。$q=3,u$ 时要提升到模 $Gq$，$\ell\bmod q$ 在全部 $q$ 个类上均匀。2 和 5 不整除 $\ell$。这些陈述是对有限组同余条件计算主项的规则，尚未将 $P$ 的完整实际分布视为独立。

令 $I_\ell=\mathbf1_{P^-(\ell)>w}$。在独立模型中，
$$
 \mathbf E_0 I_\ell\gg1/\log w,\qquad
 \mathbf E_0(I_F\mid I_\ell=1)\gg1/\log z .
$$
确实，筛 $\ell$ 时在 $q\ge7$ 处损失至多 $1/(q-2)$。给定 $\ell$ 通过后，各素数处仍独立，$x_q$ 的均值至多 $1/(q-3)$，3 处至多 $1/2$。这些局部下界相乘，用 Mertens 估计。这里及下文 $\mathbf E_0$ 表示主项的模型平均。

这里保留 $\mathbf E_0 I_\ell$ 的实际数值。例如当 $q\mid b+10$ 时，对应 $\ell=0$ 的类可能已在 $P=1$ 处被排除。此时不能假设仍有一次筛选损失。(2) 只要求相对同一个 $V_u$ 的下界。

## 3. 两层筛选有重合时的误差

对 $I_\ell$ 在 $7\le q\le w$ 上同样分组得 $0\le U_\ell-I_\ell\le E_\ell$，3 处始终用精确因子。这里的分组不必与第 1 节相同，截断参数 $k$ 可用同一个绝对常数。逐点有
$$
 I_\ell\lambda_F\ge U_\ell U_F-E_\ell U_F-U_\ell E_F.
 \tag{3}
$$
确实，$I_\ell U_F\ge U_\ell U_F-E_\ell U_F$ 且 $I_\ell E_F\le U_\ell E_F$。这不要求两个禁用类不同。

在独立模型下，对 $\delta=1/10$ 可取 $k$ 使
$$
 \mathbf E_0(E_\ell U_F+U_\ell E_F)\le\delta\mathbf E_0(I_\ell I_F),
 \qquad \mathbf E_0 E_\ell\le\delta\mathbf E_0 I_\ell. \tag{4}
$$
给出第一个界的证明。一个组中坏事件数为 $J$，该组的 $D_j=\binom J{2k+2j+1}$。令 $b_j=2k+2j+1$。这组内的指示量按不同素数独立，坏概率之和至多为绝对常数 $C$，故
$$
 \mathbf E_0 D_j^2\le\mathbf E_0 4^J\mathbf1_{J\ge b_j}
 \le e^{7C}2^{-b_j}.
$$
最后一步用了 $\mathbf E_0 8^J\le e^{7C}$。将每个 $U_j$ 展为 $I_j+(U_j-I_j)$，其中 $0\le U_j-I_j\le D_j$。一项中把所有出现 $D_j$ 或误差的组称为选中的组，数目为 $v\ge1$。去掉这些组所含素数上的其余筛选限制。在该素数并集之外的成功概率至多为 $\mathbf E_0(I_\ell I_F)$ 乘 $C_2^v$，因为每组对两种条件一起的成功概率都有绝对正下界，使用 $q\ge7$ 及局部损失至多 $2/(q-2)$ 即得。在并集内部，对两种筛选分别组成的乘积用 Cauchy 不等式，同种筛选的各组互不相交，故再乘的因子至多为所选各组 $e^{7C/2}2^{-b_j/2}$ 的乘积。指定哪一组出自 $E_\ell$ 或 $E_F$ 至多有 $v$ 种选择。对两个系列的所有非空组集求和，总相对误差随 $k\to\infty$ 一致趋于零。第二个界由同样论证只取一个系列得到。

由 (1)，(3) 右边和单独使用的 $U_\ell,E_\ell$ 都是至多 $L^{O_{a,B}(1)}$ 个同余条件的线性组合，系数绝对值总和也至多为此量级。连同 $G\mid bP+10$，每项指定模 $G\operatorname{lcm}(d,d')$ 的一个类，或者有冲突而为空。这里 $d$ 来自 $\lambda_F$ 筛选，$d'$ 来自对 $\ell$ 的筛选。当用到 $q=3,u$ 时，模数仍按这个公式提升。于是选足够大的**固定**分布精度，[算术级数估计](ControlledPrimes.md)使得对 $P$ 求和的结果为 $\mathcal M/\rho(G)$ 乘相应的独立模型均值，外加小于 $M L^{-200}$ 的误差。固定 $b$、随机参数和 $u$ 时，(3)、(4) 给出
$$
 \sum_P\omega(P)\mathbf1_{G\mid bP+10}\Lambda_w(\ell)\lambda_F
 \gg \frac{\mathcal M}{\rho(G)}c_w\mathbf E_0 I_\ell/\log z,\qquad
 \sum_P\omega(P)\mathbf1_{G\mid bP+10}\Lambda_w(\ell)
 \asymp \frac{\mathcal M}{\rho(G)}c_w\mathbf E_0 I_\ell ,
$$
其中 $c_w=\prod_{q\le w}q/(q-1)$，且 $b$ 是第 2 节中可用的项。平均后得到 (2) 的第二个结论和去掉符号限制的第一个结论。

## 4. 暂时去掉识别前缀用到的素数

令 $W_u^*$ 用与 $W_u$ 相同的公式，只把 $\mathcal R$ 内所有素数的坏事件置零，两层都这样做，依然保留 $c_w$ 和原来的分组、截断阶。断言
$$
 \sum_P\omega(P)|W_u(P)-W_u^*(P)|=o(\mathcal M/\log z).
 \tag{5}
$$
展开 $\lambda_F$，用绝对值估计。去掉一个 $r\in\mathcal R$ 带来的变化，至多要求 $r\mid\ell$ 同时某个 $d$ 上的禁用类全部成立，或者要求 $r\mid d$ 且 $d$ 上的禁用类全部成立。第一种情况先把 $r$ 从 $d$ 里去掉再估计，至多计两次。每项仍可用前一节的算术级数估计。$r\ne3,u$ 处损失一个 $1/(r-2)$。其余素数的局部上界相乘再求和至多为
$$
 O\left(\prod_{7\le q\le z}(1+1/(q-2))\right)=O(\log z).
$$
所以 (5) 左边为 $O(\mathcal M c_w\log z\sum_{r\in\mathcal R}1/r)+O(M L^{-100})$，由 $c_w\ll\log L$ 和[所选素数表](QuadraticTags.md)的倒数和上界得证。这里删去的限制会在使用 (2) 前恢复。

## 5. 两个不同子集给出小内积

这一步在整个整数区间 $J=(M,2M]$ 上进行。令
$$
 Z_u(P)=\chi_u(P) W_u^*(P).
$$
证明
$$
 \sum_{P\in J} Z_u(P)^2 \le M L^{o(1)},\qquad
 \left|\sum_{P\in J} Z_u(P)Z_{u'}(P)\right|\ll M L^{-20}
 \quad(\mathcal D_u\ne\mathcal D_{u'}). \tag{6}
$$
这里所有关于 $P$ 的筛条件在偶数处也按同一算术式解释，尽管特征取零。

**平方和。** 对每个 $P$，有 $G\mathbf E\mathbf1_{G\mid bP+10}\ll(\log L)^2$。这是因为 $u>5$，$u\mid P$ 时条件不可能，否则 $b$ 必须落在一个指定类中。用 Cauchy 不等式，
$$
 |W_u^*(P)|^2\ll (\log L)^2 c_w^2 G\mathbf E
       \left[\mathbf1_{G\mid bP+10}|\lambda_F^*|^2\right].
$$
在 $J$ 内求和。对固定 $b$ 和随机参数，平方展开的两个下标 $d_1,d_2$ 只会留下模 $G[d_1,d_2]$ 的一个类，方括号记最小公倍数。这种整数至多 $M/(G[d_1,d_2])+1$ 个。第一项求和用
$$
 \sum_{d_1,d_2}\frac1{[d_1,d_2]}
 \le\prod_{q\le z}(1+3/q)\ll(\log z)^3.
$$
第二项合计至多为 $L^{O(1)}$。这证明第一式。

**截断。** 要算非对角内积，把 $I_\ell$ 去掉 $\mathcal R$ 后的精确筛选改为普通容斥到偶数阶 $k'=2\lceil\log L\rceil$。这个替换使 $Z_u$ 的改变量的平方和为 $O_H(M L^{-H})$，$H$ 可取任意固定数。事实上，若 $J_0$ 是落入的坏事件数，截断误差至多 $2^{J_0}\mathbf1_{J_0\ge k'}$。为说明所需的强度，可固定 $b$ 和随机参数，把 $\lambda_F^*$ 粗略估为 $L^{O(1)}$。对满足 $G\mid bP+10$ 的 $P$，$\ell$ 是同一等差数列，公差为 $b$，与所有筛选素数互素。这里用到 $b$ 的素因数超过 $w$。由 Bonferroni 余项，截断误差的平方至多为 $\binom{J_0}{k'+1}^2$。展开两组大小为 $k'+1$ 的素数集合，它们的并集大小 $j$ 在 $k'+1$ 和 $2k'+2$ 之间，每个并集至多有 $3^j$ 个来源。故平方误差总和至多
$$
 \frac M G\sum_{j=k'+1}^{2k'+2}\frac{(3\sum_{q\le w}1/q)^j}{j!}
 +\exp(O((\log L)^2)).
$$
这是 $O_H(M L^{-H})$，并可吸收任意固定次幂的 $L$。对平均权重用 Cauchy 不等式即可。平方和上界与截断误差使非对角内积也可以这样替换。

**特征和。** 固定两个 $b$ 及各自的随机参数，展开截断后的内积。每项在一个剩余类上求 $\chi_u(P)\chi_{u'}(P)$ 的和，模数小于 $\exp(O((\log L)^2))$，且不含 $\mathcal R$ 中的素因数。项数也不超过 $\exp(O((\log L)^2))$。若两子集不同，至少有一个表中素数 $r$ 使 $G H_u G'H_{u'}$ 在该素数的赋值为 1。由二次互反律，按模 8 分开后，两个特征之积在其非零处是常数乘一个奇无平方因子模数的本原二次特征。其模数包含 $r$ 且不超过 $G H_u G'H_{u'}\le T^{2+o(1)}$。

若有特征的局部模数与剩余类模数重合，该因子在此类上是常数，值为零时整项为零。将它们去掉后，本原部分仍有因子 $r$。对不在本原部分中而必须互素的素数做 Möbius 展开，只增加 $T^{o(1)}$ 项，模数始终与 $r$ 互素。设剩余的本原模数为 $Q$，等差数列的步长与 $Q$ 互素，故把步长吸收到特征中后得到一个平移的区间和。由 [Burgess 界，取参数 2](https://arxiv.org/pdf/2511.17778#page=1)，每项为
$$
 O_\epsilon(M^{1/2}Q^{3/16+\epsilon})\le T^{7/8+o(1)+2\epsilon}.
$$
若区间长度超过 $Q$，先去掉完整周期。取 $\epsilon=1/100$，这足以吸收所有 $T^{o(1)}$ 损失。于是 (6) 成立。

## 6. 只少数子集会失败

若
$$
 \left|\sum_P\omega(P)Z_u(P)\right|> \mathcal M/(\log L)^2,
$$
就称此 $u$ 偏差过大。对每个出现此情形的不同 $\mathcal D_u$ 只取一个见证 $u$，必要时将整行 $Z_u$ 变号。设有 $m$ 行，令 $c=\mathcal M/(\log L)^2$。用 Cauchy 不等式将行相加，结合 $0\le\omega\le1$ 和 (6)，得到
$$
 m^2 c^2\le 2M\left(m M L^{o(1)}+O(m^2 M L^{-20})\right).
$$
因此 $m\le L^{4+o(1)}<L^6$。[SieveRows.lean](SieveRows.lean) 的 `row_exceptions` 核验了这个有限向量估计。

对剩下的 $u$，用 (5) 换回 $W_u$，则带特征的总和是 $o(\mathcal M/\log z)$。对于 $\omega(P)\ne0$ 的位置，若 $\chi_u(P)=0$，则大素数 $P$ 整除 $G H_u\le T^{1+o(1)}$，故至多有两个这样的位置。每个权重均为 $L^{O(1)}$，可忽略。结合第 3 节不带特征的下界，按 $(1+\sigma\chi_u)/2$ 取出指定符号，即得 (2)。
