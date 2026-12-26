# 避开出现周期至少为 $p^{3/4+\varepsilon}$ 的所有指定素数 $p$

沿用[固定同一前缀的覆盖定理](Distortion.md)的外部输入、记号和参数，另取 $0<\varepsilon<1/4$。增加一个外部输入，即[单项素因数估计 (4)](SingleTerm.md#2-用到的外部输入)中的素理想误差估计，对本页第 3 节的数域成立。可用 [Grenié 和 Molteni 的定理](https://sites.unimi.it/molteni/research/papers-pdf/33-molteni-Explicit_versions_of_the_prime_ideal_theorem_for_Dedekind_zeta_functions_under_GRH.pdf#page=3)，前提为相关 Dedekind ζ 函数的扩展黎曼假设。有关数域陈述可参照[外部证明入口](https://github.com/openai/math/blob/main/lean/docs/384.md)及[复核记录](https://math.uwaterloo.ca/~mrubinst/openai_erh/)。这里没有在本地重放。以下为纸面推导。

**结论。** 对任意固定 $0<c<1/2$，每个充分大的 $X=10^N$ 都有至少
$$
 X(\log X)^{-2+9/(100\log 10)-o(1)}
$$
个不同前缀 $m$，其中 $P=m-10\in(X,2X]$ 为素数，10 是模 $P$ 的原根，$A=a(m)$ 满足 $10A<P\le100A$。取首个可行正位数 $r$，写
$$
 Q_t=(A10^{r+1+(P-1)t}+1)/P,\qquad k_p=\operatorname{ord}_{Pp}(10^{P-1})\quad(p\nmid10).
$$
这些前缀的选择与因子表无关。对其中任意一个 $m$，**任何有限多个素数，只要每个素数 $p$ 满足**
$$
 \boxed{\qquad p\le X^c\quad\text{或}\quad k_p\ge p^{3/4+\varepsilon},\qquad} \tag{1}
$$
就有整条无穷等差数列的正下标 $t$，每个 $Q_t$ 都与表中全部素数互素。2 和 5 自动避开。$k_p$ 在命中时就是 $p$ 整除 $Q_t$ 的出现周期。

**更一般的版本。** 可以同时加入下列两种限制。

* [覆盖定理](Distortion.md)中允许的每个模数 $n\ge X^\alpha$ 上至多 $F_b(n)$ 个任意禁用类，其中 $0<\alpha<c,\ 0<b<1/\sqrt2$，$F_b(n)=\exp(b\sqrt{\log(2n)\log\log(3n)})$。
* 对 $p\ne P,\ p\nmid10$，令 $I=(p-1)/\operatorname{ord}_p(10),\ g=(P-1,\operatorname{ord}_p(10))$，故 $p-1=I g k_p$。允许所有满足下式的 $p$，其中 $0<\zeta<1/4$ 为任意预先固定的常数，
$$
 \boxed{\quad\exists D\mid I,\qquad D\ge I^{1/2+\zeta},\qquad
             I g D\le p^{1/2-\zeta}.\quad} \tag{2}
$$

一切附加限制仍为有限张表。当 $p\ne P$ 且 (1) 中的周期条件成立时，$I g\le p^{1/4-\varepsilon}$，取 $D=I$ 即满足 (2)，这里令 $\zeta\le\varepsilon$。如果 $p=P$，由二项式定理有 $k_p\mid P$，周期足够长时只能是 $P$，由任意禁用类的余量处理。

[命中周期](HitStride.lean)和[两个幂剩余](HitIndex.lean)中的算术步骤已有 Lean 证明。另见[分母何时整除全部商](Denominator.md)。

## 1. 准备可支配的质量

设 $L=\log X$。在[覆盖定理第 5 节](Distortion.md#5-先选前缀再看表格)中，用参数
$$
 0<\alpha_0<\min(\alpha,c/2),\qquad b<b_1<1/\sqrt2
$$
代替 $\alpha,b$。保留 $\tau(P-1)\le L^6$ 的要求。可再要求对每个选定的前缀，任何符合该定理的表在逐层分配后，保留的总质量至少为 $L^{-7}$。事实上，把第 5 节定义的下界小于 $L^{-7}$ 的前缀都丢掉，按下界求和至多损失 $O(X\mathcal W L^{-7})=o(\nu_Z\mathcal M)$，其中 $Z=X^c$。去掉约数过多的前缀也不影响结论。例如先按同一节的逐项上界扣除 $O(XL^{-5}\nu_Z)+o(\nu_Z\mathcal M)$ 即可。

当 $p>X^c$ 且满足 (2) 时，$k_p\ge(p-1)p^{-1/2+\zeta}\ge X^{\alpha_0}$。若 $I\le F_b(k_p)$，固定 $k_p=n$ 时，$I,g$ 至多有 $L^6 F_b(n)$ 种选择。加上另行指定的禁用类和 $p=P$ 的可能贡献也不超过 $F_{b_1}(n)$。把这部分先交给覆盖定理。实际使用的表是有限的。以下只需考虑
$$
 p>X^c,\qquad p\ne P,\qquad I>F_b(k_p),\qquad \text{满足 (2) 且命中}. \tag{3}
$$

在初始样本空间中也包括 (3) 的被指定素数的周期，但先不删去它们。引入多余的素数坐标不影响前文的估计。由前文 (3)，最终落在某个模 $k$ 的类中的质量至多
$$
 \frac{W(k)}k,\qquad
 W(k)=\prod_{\substack{q\mid k\\q>R}}\left(1-\frac1{\log q}\right)^{-1},\qquad
 R=\exp(\sqrt{\alpha_0 L\log L}/8).
$$
$q$ 总表示素数。因此只需证明，甚至对 (3) 的全部素数求和也有
$$
 \sum_{p\ {\rm 满足}\ (3)}\frac{W(k_p)}{k_p}=o(L^{-7}) . \tag{4}
$$

## 2. 只用小约数计算放大因子

对 $U\ge X^c,\ k\le 2U$，取 $\lambda$ 为平方自由数上的非负积性权重。即 $\lambda(1)=1$，$q>R$ 时 $\lambda(q)=1/(\log q-1)$，其余素数及所有更高素数幂的权重为 0。则
$$
 W(k)=\sum_{d\mid k}\lambda(d)
 \ \le\ 2\sum_{\substack{d\mid k\\d\le U^{\zeta/2}}}\lambda(d),\qquad
 \sum_d\frac{\lambda(d)}{\varphi(d)}\ll1 . \tag{5}
$$
事实上，用权重 $\lambda(d)/W(k)$ 选约数，每个 $q>R,\ q\mid k$ 被选到的概率恰为 $1/\log q$，所以 $\log d$ 的均值至多 $\log(2U)/\log R$。由 Markov 不等式，大于截断值的权重不超过一半。第二式只需 $\sum_q 1/(q\log q)<\infty$。这个截断对任意大的 $U$ 都成立。

## 3. 命中使得两个数同时是幂剩余

在 $U<p\le2U$ 中固定 $g,D$，再取 (5) 中的 $d\mid k_p$。于是
$$
 m'=d g D\mid p-1,\qquad
 10,\ -A\in(\mathbb F_p^\times)^D .
$$
第一条用 $D\mid I$，第二条用 $10$ 的子群指数为 $I$，以及 $-A$ 是 10 的一个整数次幂模 $p$。这些素数都在
$$
 E=\mathbb Q(\zeta_{m'},10^{1/D},(-A)^{1/D})
$$
中完全分裂。它们不整除 $10Am'$。反过来不必成立。所需上界为
$$
 \#\{p\in(U,2U]\text{ 满足上面分裂条件}\}
 \ll \frac{U L}{\varphi(m')D^2\log U}+\sqrt U\log U . \tag{6}
$$

**次数。** 令 $K=\mathbb Q(\zeta_{m'})$。在 $K$ 上，Galois 群通过两个根的乘数嵌入 $\mu_D^2$，这里 $\mu_D$ 是 $D$ 次单位根群。它的像的指数等于模 $D$ 的指数对 $(a,b')$ 中使 $10^{a/D}((-A)^{1/D})^{b'}\in K$ 的个数。这是有限交换群的特征正交关系。对每个这样的数 $w$，$w\bar w=(10^a A^{b'})^{2/D}$ 在 $K$ 中。分圆域的自同构与复共轭可交换，故它的全部共轭都是实数，且有相同的 $D$ 次方。因此 $(w\bar w)^2$ 为有理数。取 3 和 2 处的赋值，有
$$
 D\mid4 b'v_3(A),\qquad D\mid4(a+b' v_2(A)).
$$
这里构造中 $3\mid A$，$1\le v_3(A)\ll L$。于是至多有 $16v_3(A)$ 对，从而 $[E:\mathbb Q]\gg\varphi(m')D^2/L$。

**判别式。** 逐次添入 $w$，其中 $w^D$ 为 10 或 $-A$。每一步的底域都包含 $\mu_D$，所以若相对次数为 $e$，则相对共轭恰为 $w$ 乘全部 $e$ 次单位根，最小多项式是 $T^e-w^e$。$w^e$ 是底域的代数整数，所有嵌入下绝对值都为 $|w^D|^{e/D}$。相对判别式整除多项式的判别式，故根判别式的对数增量至多 $\log e+(e-1)\log |w^D|/D$。分圆域的根判别式至多 $m'$。因此
$$
 [E:\mathbb Q]^{-1}\log|\Delta_E|\ll\log(m'D A+2)\ll_c\log U .
$$
最后用了 $m'\le2U,\ D\le2U,\ A\le X$。对完全分裂素数，每个在 $\psi_E(2U)$ 中贡献 $[E:\mathbb Q]\log p$。直接用[素理想估计 (4)](SingleTerm.md#2-用到的外部输入)及上述次数、判别式界，即得 (6)。这里只需上界，因而无需扣除素理想的高次幂。

## 4. 全部二倍区间上的比例之和

令 $\gamma=1/(1/2+\zeta)<2$。由 (2)、(3)，在 $U<p\le2U$ 中有
$$
 D\ge D_0=\exp(c_0\sqrt{\log U\log\log U}),\qquad
 I g\le\min(gD^\gamma,\ (2U)^{1/2-\zeta}/D).
$$
$c_0>0$ 足够小，只依赖 $b,\zeta$，因为 $k_p\ge p^{1/2}$ 对充分大的 $p$ 成立。这里 $g$ 只取 $P-1$ 的约数。

对 (4) 的一段，按 $g,D$ 放宽求和，再按 (5) 对 $d$ 求和。$1/k_p=I g/(p-1)$。**对 (6) 的主项用第一个上界**，并用 $\varphi(d g D)\ge\varphi(d)\varphi(g)\varphi(D)$，得到
$$
 \ll\frac{L}{\log U}
 \sum_{g\mid P-1}\frac g{\varphi(g)}
 \sum_{d}\frac{\lambda(d)}{\varphi(d)}
 \sum_{D\ge D_0}\frac{D^{\gamma-2}}{\varphi(D)}
 \ll L^8 D_0^{-(2-\gamma)/2}.
$$
这里 $g/\varphi(g)\ll\log(2g)$，$\tau(P-1)\le L^6$，尾和用 $D/\varphi(D)\ll\log(2D)$。这些弱界由 Mertens 估计即可得到。

**对 (6) 的误差用第二个上界**，得到
$$
 \ll U^{-\zeta}\log U
     \sum_{g\mid P-1}\sum_{D\le2U}\frac1D
     \sum_{d\le U^{\zeta/2}}\lambda(d)
 \ll L^6 U^{-\zeta/2}(\log U)^2 .
$$
这里用了 $0\le\lambda(d)\le1$。在上述两次放宽中，只对 $m'\le2U$ 使用 (6)，之后才延长非负上界的求和区间。两项从 $U=X^c$ 起按二倍区间相加都比 $L$ 的任意固定负幂小，得到 (4)。

因此即使把 (3) 中给定的有限多个命中类全部删去，仍有正的剩余质量。对留下来的一个点取全体正代表，就得到了所说的无穷等差数列。

**还剩什么。** 例如取 $c=0.49,\ \varepsilon=0.01$，任何有限覆盖都必须使用一个大于 $X^{0.49}$ 且周期短于 $p^{0.76}$ 的素数。更强的 (2) 涵盖了其中一部分。若 $I$ 本身是很大的素数，可选的 $D$ 只有 1 和 $I$，估计 (6) 的误差在 $I^2g$ 太大时仍无法这样求和。即使以后完全排除有限覆盖，也还需要另外证明存在素数项。
