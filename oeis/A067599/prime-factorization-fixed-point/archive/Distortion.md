# 固定同一个前缀，允许任意长的因子表

仍用[正幂筛选](PowerSieve.md)中的两个外部输入，即 Hughes 预印本的 [Theorem 36](https://arxiv.org/pdf/2612.15815#page=40) 和[前缀计数中的 Hooley 估计 (4)](PrimitiveCount.md#1-用到的两个外部结果)。本页的覆盖论证是纸面证明。逐个引入素数幂坐标的思路来自 Hough 的方法及 Balister 等人的[介绍](https://arxiv.org/pdf/2211.01417)。下面给出用到的估计。

令 $X=10^N,\ L=\log X,\ \delta=9/(100\log10)$。固定
$$
 0<c<1/2,\qquad 0<\alpha<c,\qquad 0<b<1/\sqrt2,\qquad
 F(n)=\exp\!\big(b\sqrt{\log(2n)\log\log(3n)}\big).
$$
所有对数均为自然对数。特别地，对每个固定 $C>0$，$F(n)$ 最终大于 $(\log n)^C$，但仍为 $n^{o(1)}$。

**定理。** 充分大的每个 $X$ 上，至少有 $X L^{-2+\delta-o(1)}$ 个不同的前缀 $m$ 满足
$$
 P=m-10\in(X,2X]\ \text{是素数},\qquad
 \operatorname{ord}_P(10)=P-1,\qquad
 10A<P\le100A,\quad A=a(m).
$$
对其中任意一个前缀，固定其首个可行正位数 $r$，写
$$
 d_t=r+(P-1)t,\qquad Q_t=\frac{A10^{d_t+1}+1}P .
$$
**选完前缀之后**，任给有限多个禁止下标同余类，所用模数须满足 $n\ge X^\alpha$，每个模数最多指定 $\lfloor F(n)\rfloor$ 个类。模数的大小和种数都没有上限。存在整条无穷等差数列的 $t\ge1$，使得

* $Q_t$ 是大于 $m$ 的 $d_t$ 位整数，每个素因数都超过 $X^c$。
* $t$ 避开了指定的所有同余类。

每一张有限表都可另选数列。临时指定的同余类甚至不必来自真正的因子。另加素理想的误差估计后，可以同时避开任意有限多个周期至少有 $p^{3/4+\varepsilon}$ 的素数 $p$，见[两种幂剩余条件](IndexCover.md)。

**素因子推论。** 对上述同一个 $m$，定义
$$
 k_f=\operatorname{ord}_{P f}(10^{P-1})
 \qquad(f>1,\ \gcd(f,10)=1).
$$
若 $f$ 曾整除过 $Q_t$，命中下标恰为模 $k_f$ 的一个类，见[命中周期](Screening.md)。特意保留分母 $P$，这样也处理了 $P\mid f$。当 $p\ne P$ 为不整除 10 的素数时，$k_p=\operatorname{ord}_p(10)/(P-1,\operatorname{ord}_p(10))$。

可将上述前缀都选得 $\tau(P-1)\le L^6$。对其中一个前缀，任给有限多个素数，只要每个 $p$ 至少满足以下一项，就存在无穷等差数列同时避开整张表。

1. $p\le X^c$。
2. $p\ne P,\ k_p\ge X^\alpha$ 且 $(p-1)/\operatorname{ord}_p(10)\le F(k_p)$。
3. $p=P$ 且 $k_p=P$。

确实，第二项中固定 $k_p=n$，有 $p-1=I g n$，其中 $I\le F(n)$，$g\mid P-1$。每对整数 $I,g$ 只给出一个 $p$。加上第三项，每个周期至多有 $L^6F(n)+1$ 个素数。取略大的 $b'<1/\sqrt2$ 使用定理，$n\ge X^\alpha$ 时 $F_{b'}(n)>L^6F_b(n)+1$ 对充分大的 $X$ 一致成立。第 6 节说明筛掉约数过多的 $P-1$ 的代价。特别地，所有 $p\ne P$ 满足 $(p-1)/k_p\le F(k_p)$ 时都已包括，因为若 $p>X^c$，则 $k_p\ge X^\alpha$。

因此在任一能覆盖整族下标的有限素因子表里，必有一项在 $X^c$ 以上且相对于素数大小，出现周期特别短。更精确地，若所有大素数的周期都至少为 $X^\alpha$，就必须在**同一周期** $n$ 上出现超过 $F(n)$ 个不同的命中剩余类。第 6 节还会估计被这条推论遗漏的素数。即使遗漏的素数在通常的素数计数中很少，单个短周期也可能排除很多下标，不能据此推出素性。

## 1. 初始密度

沿用[近平方根筛选](HalfSieve.md)的 $\mathcal C,\mathcal M,\mathcal W,\mathcal I_G,\ x_G,\ G,\ l,\ A_G$，其中
$$
 P=G l-10,\quad A=A_G+10l,\quad h=(P-1)/2,\quad Z=X^c,\quad y=L^B .
$$
$B$ 是充分大的固定常数，$x_G=X/G,\ G=X^{o(1)}$。为避免混淆，把模 $p$ 的 100 的乘法阶记为 $o_p$。令
$$
 j_t=\lfloor(r+1)/2\rfloor+ht,\qquad
 b_p(j)=\mathbf1_{p\mid (100^j A+1)(10\cdot100^j A+1)}
 \qquad(7\le p\le Z).
$$
当 $b_p(j_t)=1$ 时称为命中。该事件是模
$$
 u_p=o_p/(o_p,h)
$$
的至多两个类。要求避开它比只要求 $p\nmid Q_t$ 更强。分子与 10 互素，$3\mid A$，所以这样已处理了所有 $p\le Z$。

记 $\rho(G,l)$ 为在全部 $7\le p\le Z$ 不命中的完整周期比例。有
$$
 \sum_{\mathcal C}\rho\gg\nu_Z\mathcal M,\qquad
 \rho\le C_c\nu_Z+\epsilon(G,l),\qquad
 \sum_{\mathcal C}\epsilon=o(\nu_Z\mathcal M),\qquad
 \nu_Z\mathcal M\gg_c X\mathcal W L^{-5}. \tag{1}
$$
这是[近平方根筛选第 6 至 9 节](HalfSieve.md#6-只用多项式长度的区间)的完整周期版本。对 $(o_p,h)=1$ 用完整周期，按项换成自由 $j$ 均值时省去全部区间误差。长周期命中比例的上界仍成立。短周期的条件平均仍同[正幂筛选 (3)](PowerSieve.md#2-乘法阶与步长互素的部分)，只省去不完整周期误差。逐项上界由 $\nu_R\ll_c\nu_Z$ 得到，这里的 $R$ 为前文已选定的固定幂。最后一式用 $\nu_Z\asymp(\log y/\log Z)^2,\ \mathcal M=X\mathcal W/(L^2(\log y)^3)$。

以下不把整个初始集合一次固定下来。只先固定其中不含大素数坐标的部分，把其余条件放在各自最大的素数处处理。这样后面引入的任意同余类无法预知尚未选定的坐标。

## 2. 逐个引入素数坐标

固定一个前缀及任意一张符合条件的有限表。用全部 $u_p$ 及指定模数的最小公倍数作样本空间，按中国剩余定理分成各素数幂坐标。写 $P^+(n)$ 为最大素因数，约定 $P^+(1)=1$。取
$$
 R=\exp(\lambda\sqrt{L\log L}),\qquad \lambda=\sqrt\alpha/8 .
$$
此处 $R$ 与第 1 节引用的前文参数无关。先引入所有 $q\le R$ 的坐标，各坐标独立均匀。删除 $P^+(u_p)\le R$ 的命中点，再删除 $P^+(n)\le R$ 的指定类中的点。保留下来的总质量至少为
$$
 \rho(G,l)-\sum_{\substack{n\ge X^\alpha\\P^+(n)\le R}}\frac{F(n)}n.
$$

将其余素数 $q$ 从小到大依次引入。对于先前各坐标的一个取值，考察在新的 $q$ 坐标上必须避开的比例。所有此时才变得可判定的限制分成三种，令 $A_q,B_q,C_q$ 分别为三组内禁用比例的**和**，重复覆盖照算。

* $A_q$ 来自额外指定的类，$P^+(n)=q$。
* $B_q$ 来自 $P^+(u_p)=q,\ (o_p,h)=1$ 的原有命中事件。
* $C_q$ 来自 $P^+(u_p)=q,\ (o_p,h)>1$ 的原有命中事件。

设 $\delta_q=1/\log q$。若三者中有任何一个超过 $\delta_q/3$，就舍弃先前的这个点。否则把该点全部质量均匀分配到本次允许的坐标值上，至少有 $1-\delta_q$ 的值可用。记引入 $q$ 之前的质量分布为 $\mu_{<q}$，其总和至多为 1。损失至多
$$
 9(\log q)^2\int (A_q^2+B_q^2)\,d\mu_{<q}
       +3\log q\int C_q\,d\mu_{<q}. \tag{2}
$$
这是逐点用一次或二次幂估计超过门槛的指示函数。

这个操作的要点是，对只依赖先前模 $D$ 的任何非负函数 $V$，
$$
 \int V\,d\mu_{<q}\ \le\
 \prod_{\substack{s\mid D\\s>R,\ s\ {\rm prime}}}
  \frac1{1-1/\log s}\ \mathbf E_{\rm unif} V . \tag{3}
$$
确实，在所需的一个坐标处向给定子类分配的质量，至多是均匀分配质量的 $(1-\delta_s)^{-1}$ 倍，不需要的坐标则总质量不增加。先对模 $D$ 的单一剩余类逐步应用，再线性相加即得。$s\le R$ 的起始选择只删去质量，无需修正。

## 3. 任意给出的同余类

首先有
$$
 \sum_{\substack{n\ge X^\alpha\\P^+(n)\le R}}\frac{F(n)}n
       \ll \exp(-\kappa\sqrt{L\log L}) \tag{4}
$$
其中 $\kappa>0$。为证明它，令 $z$ 为充分大的实数，$v=\log z$，固定 $0<\varepsilon<1$，取 $\theta_z=(1-\varepsilon)\log v/v$。对任一固定 $C\ge0$ 有
$$
 \sum_{P^+(D)\le z}\frac{\tau(D)^C}{D^{1-\theta_z}}
 \le\exp\left(O_C\Big(\sum_{p\le z}p^{-1+\theta_z}\Big)\right)
 \le \exp\left(O_C(v^{1-\varepsilon}\log v)\right)=z^{o(1)} . \tag{5}
$$
用欧拉乘积展开即可，充分大时 $\theta_z\le1/4$。在 (4) 中取 $z=R,\ \varepsilon=1/2$。对 $s=\log n\ge\alpha L$ 有
$$
 \frac{\log F(n)}s\le(b/\sqrt\alpha+o(1))\sqrt{\log L/L},
 \quad
 \theta_R=(2/\sqrt\alpha+o(1))\sqrt{\log L/L}.
$$
用 $F(n)n^{-\theta_R}$ 的上界和 (5) 即得 (4)。

**第二矩。** 对某个 $q>R$，两条指定同余类的模数记为 $q^e d,\ q^f d'$，$e,f\ge1$，$P^+(dd')<q$。已有坐标上必须满足的两个条件，若相容就给出模 $D=\operatorname{lcm}(d,d')$ 的一个类。新坐标上的两个比例相乘等于 $q^{-e-f}$，因为所求是条件比例之积。由 (3)，已有条件的质量至多 $\tau(D)/D$。给定 $D$，$(d,d')$ 至多有 $\tau(D)^2$ 种。因此
$$
 \int A_q^2\,d\mu_{<q}
 \le
 \sum_{e,f\ge1}\frac1{q^{e+f}}
 \sum_{P^+(D)<q}
 \frac{\tau(D)^3 F(q^eD)F(q^fD)}{D}
 \le q^{-2+2b^2/(1-\varepsilon)+o(1)} . \tag{6}
$$

说明最后的不等式。取 $z=q,\ v=\log q$，则对所有正整数 $w$ 一致有
$$
 F(w)^2 w^{-\theta_q}\le q^{2b^2/(1-\varepsilon)+o(1)} .
$$
写 $s=\log w$。在 $s\le v^2$ 时，$\log\log(3w)\le2\log v+o(1)$，最大化
$2b\sqrt{(s+\log 2)(2\log v+o(1))}-\theta_q s$，即得所写上界。在 $s>v^2$ 时，$\log F(w)/s\ll\sqrt{\log v}/v=o(\theta_q)$。对两处 $F$ 分别取平方根界，使用 (5)，再求和 $\sum_{e\ge1}q^{-e(1-\theta_q/2)}=q^{-1+o(1)}$ 即得 (6)。

按 $b<1/\sqrt2$，现在固定足够小的 $\varepsilon$，使 $2b^2/(1-\varepsilon)<1$。由 (2)、(4)、(6)，额外同余类带来的损失对每个前缀、每张表都至多为 $O(R^{-\kappa'})$，某个 $\kappa'>0$ 固定。这是不用限制表长的地方。

## 4. 原有周期受前缀控制

对于 $B_q,C_q$，(3) 中所需的模数至多为 $Z^2$。因此相对于均匀平均的放大倍数至多
$$
 \exp(O(\log Z/(\log R)^2))\le2 .
$$
这是因为 $D$ 中超过 $R$ 的不同素因数至多 $\log D/\log R$ 个。分别对各项、每对项应用即可，无需假设附加表怎样选出。

**互素部分。** 对 $p$ 满足 $P^+(o_p)=q>R$，令 $q^e\parallel o_p$，$d=o_p/q^e$。在自由的 $j$ 变量上，令 $w_{p,q}$ 为给定 $j\bmod d$ 后 $b_p(j)$ 的条件平均。则 $w_{p,q}\le 2/q^e$。对 $(o_p,h)=1$ 的一对 $p,p'$，均匀旧坐标下，它们在 $B_q^2$ 中的贡献恰为
$\mathbf E_j w_{p,q}w_{p',q}$。因为 $j_t$ 在原有两个模数的最小公倍数上仍均匀，且在新坐标上乘 $h$ 也是双射。这一步把未知初始位数从第二矩中去掉了。

求上界时可补上所有 $P^+(o_p)=q$ 的素数，并让 $l$ 取 $\mathcal I_G$ 中的全部整数。对固定的 $j$，$w_{p,q}$ 是 $l\bmod p$ 的非负函数，均值为 $2/p$。当 $p\ne p'$ 时，$pp'\le Z^2=o(x_G)$，故在该区间上的乘积平均至多 $O(1/(pp'))$。对角项则至多 $O(1/(pq))$。置
$$
 S_q=\sum_{\substack{p\le Z\\p\equiv1\bmod q}}1/p\ll L/q.
$$
按 (2) 对数对及 $q$ 求和，$B_q$ 的损失上界合计至多
$$
 \ll X\mathcal W L^2\sum_{R<q\le Z}(S_q^2+S_q/q)
 \ll X\mathcal W L^4/R=o(\nu_Z\mathcal M). \tag{7}
$$

**有公因数部分。** $P^+(u_p)=q>R$ 时一定有 $u_p>R>L^{20}$。先用 (3)，对 $C_q$ 的每个条件在均匀旧坐标上积分，恰好得到该素数在完整 $t$ 周期内的命中比例。再将每个素数归到其唯一的 $q$。由[近平方根筛选 (13)](HalfSieve.md#8-周期与步长有公因数的部分)证明中对各命中比例**之和**的控制，在所有前缀上总共损失至多
$$
 \ll X\mathcal W L\left(L^{-19}+L/\sqrt y+X^{c-1/2+o(1)}\right)
 =o(\nu_Z\mathcal M). \tag{8}
$$
前面的 $L$ 包括 (2) 中的 $\log q$。这一组不需要对未知初始位数作独立性假设。

## 5. 先选前缀，再看表格

为使量词清楚，对每个前缀定义
$$
 D(G,l)=
 18\sum_{R<q\le Z}(\log q)^2\mathbf E_{\rm unif} B_q^2+
 6\sum_{R<q\le Z}\log q\,\mathbf E_{\rm unif} C_q .
$$
均匀平均只涉及原始的 $u_p$，与任何附加表都无关。刚刚证明的 (7)、(8) 给出 $\sum_{\mathcal C}D=o(\nu_Z\mathcal M)$。第 2 节的构造在**任意**一张额外表上都留下至少
$$
 \rho(G,l)-D(G,l)-C R^{-\kappa'}
$$
的质量。取右侧为正的前缀即可。由 (1)，这些前缀的 $\rho$ 之和至少是 $\nu_Z\mathcal M$ 的固定正倍数，因为 $|\mathcal C|\ll X\mathcal W$。再用 (1) 的逐项上界，它们的个数至少为 $\gg\mathcal M\ge X L^{-2+\delta-o(1)}$。每张表最后留下至少一个剩余类，取全体正代表数给出所需的等差数列。定理得证。

## 6. 没有得到控制的素数有多少

令 $\mathcal X_m$ 为不满足开头素因子推论中三条的全部素数。可把前缀选得同时满足
$$
 \sum_{p\in\mathcal X_m}\frac1p\ll_{b,c,\alpha}\frac{\log L}L . \tag{9}
$$
即使 $p$ 没有命中过任何 $Q_t$，这里也把它计入。先舍去 $\tau(P-1)>L^6$ 的前缀，因 $\sum_{j\le 2X}\tau(j)\ll XL$，舍去至多 $O(XL^{-5})=o(\mathcal M)$ 个。$p=P$ 单独算至多 $1/X$。

对 $p\ne P$ 写
$$
 I_p=\frac{p-1}{\operatorname{ord}_p(10)},\qquad
 g_p=(P-1,\operatorname{ord}_p(10)),\qquad
 p-1=I_p g_p k_p .
$$
若 $I_p$ 有大于 $\log p$ 的素因数，从 $X^c$ 起对二倍区间用 Hooley 估计 (4)，全部倒数和即为 $O_c(\log L/L)$。

下面只考虑 $I_p$ 的素因数都不超过 $\log p$ 的素数。在 $U<p\le2U$ 中写 $V=\log(2U)$。若 $I_p>\exp(2(\log V)^3)$，逐个乘入它的素因数，得到一个 $p-1$ 的约数 $D$，满足
$$
 \exp((\log V)^3)\le D\le V\exp((\log V)^3),\qquad P^+(D)\le V.
$$
按[近平方根筛选第 2 节](HalfSieve.md#2-分开周期的小素因数和大素因数)末尾的非负积性权重估计，对应素数的倒数和至多 $O(\exp(-(\log V)^2)/\log U)$。确实，$D\le U^{1/2}$，每个 $d\mid D$ 给出一个模 $d$ 的类，Brun–Titchmarsh 上界为 $O(1/(\varphi(d)\log U))$。加权后乘上 $D^{-1/\log V}$ 的上界即得。按二倍区间相加，合计 $o(1/L)$。

剩下的素数满足 $I_p\le\exp(O((\log\log p)^3))$。当 $p>X^3$，由 $g_p\le2X$ 得 $k_p\ge\sqrt p$，故 $k_p\ge X^\alpha$ 且 $F(k_p)>I_p$。当 $X^c<p\le X^3$ 且 $k_p\ge X^\alpha$ 时，仍有 $F(k_p)>I_p$。其余 $k_p<X^\alpha$ 的情形，用 $p-1=I_p g_p k_p$ 直接计数，至多有 $X^{\alpha+o(1)}$ 种三元组，因为 $I_p=X^{o(1)}$，$g_p$ 的取值至多 $L^6$ 个。它们的倒数和至多为 $X^{\alpha-c+o(1)}$。这就证明了 (9)。

对每个固定的优选前缀，(9) 也说明遗漏素数的倒数和收敛。若一个有限覆盖存在，就还要解释这些例外素数怎样与其余类配合，消灭逐层分配后余下的全部质量。$\sum 1/p$ 很小并不能替代对 $\sum 1/k_p$ 的控制。以上推论不表示存在某个自然数下标同时避开无穷多个素数。
