# 同一个前缀可以避开比它还大的全部小素数

**条件性结论。** 取 $N\equiv12\bmod272$，$X=10^N$，$G=3^9$。在[前缀构造](GiantPrefix.md)列明的输入下，充分大的每个 $N$ 都有至少 $X/(\log X)^{3+o(1)}$ 个不同的前缀
$$
 m=G l,\quad l\text{ 为素数},\quad 0.3X<l\le0.6X.
$$
记 $A=a(m),\ B=m-10$。先固定这些前缀中的任意一个。可指定任意有限多个素数 $p\nmid10$，只要求在整数商数列上相应的周期 $k_p\ge p^{0.76}$，则有一整条无穷等差数列的位数 $d$，使
$$
 \boxed{\quad Q_d=\frac{A10^{d+1}+1}{B}\ \text{为大于 }m\text{ 的 }d\text{ 位整数},
 \qquad P^-(Q_d)> X^{1.04},\quad} \tag{1}
$$
并且不被指定的素数整除。这里 $P^-$ 表示最小素因数。因 $m<12000X$，也可将下界写成 $m^{1.04-o(1)}$。指数 0.76 可以换成任意固定的 $3/4+\epsilon$。

**这与素数的距离。** 以往的[平方根界](CrossHalf.md)对分母为素数的一族前缀有效。本页用的前缀稍少，分母为合数。门槛 $X^{1.04}$ 比前缀大，按商的大小衡量仍很小。我们没有所获位数 $d$ 的小上界，甚至未排除每一个 $Q_d$ 都有别的素因数。若能得到一个为素数的 $Q_d$，则 $a(mQ_d)=mQ_d$。

**证明状态。** 以下为纸面推导。沿用 [GiantPrefix.md](GiantPrefix.md) 的 Hughes 固定精度比较、GRH 和有效 Chebotarev 估计，另用[原根前缀计数 (4)](PrimitiveCount.md#1-用到的两个外部结果)的 Hooley 误差，以及 [Cochrane 和 Pinner 给出的乘法子群指数和界，Theorem 1.1](https://math.k-state.edu/about/personal/pinner/binsumRevised.pdf#page=1)。用到[逐个引入素坐标](Distortion.md)和[双重幂剩余计数](IndexCover.md)的证明，下面写明改变参数和分母之处。

## 1. 记号与分工

使用[前缀构造第 1 节](GiantPrefix.md#1-所需的前缀)的所有记号及集合 $\mathcal C$。特别地
$$
 \begin{gathered}
 x=3X/10,\quad L=\log x,\quad u=\log L,\quad y=L^{200},\quad
 E=\exp(cu^{10}),\quad J=X^{1/4},\quad Z=X^{1.04},\\
 B=UP,\qquad P=2Vr+1,\qquad R=V\prod_{i=1}^K(p_i-1)/2,\\
 \mathcal M=\frac{X}{L^3 u^{10K}\log y},\qquad
 \sum_{\mathcal C}\sigma(l)\gg\mathcal M,\qquad
 \sum_{U,V}1/(UV)\ll u^{-10K}.
 \end{gathered} \tag{2}
$$
$P,r$ 都是素数，$r=X^{1-o(1)}$。$R$ 无平方因子、$\tau(R)=O(1)$、全部素因数超过 $E$。$U,V,R\le\exp(O(u^{10}))$。位数数列用 $d+1=e+2j_t,\ j_t=j_0+rR\,t$，$F_e(j)=1+A10^e100^j$。$t$ 总可取足够大的正代表。$2,3,5$ 不整除任何 $Q_d$。

对 $p\nmid10$，令 $k_p=\operatorname{ord}_{Bp}(10^{2rR})$。若 $p\mid Q_d$，则所有命中的下标 $t$ 恰为模 $k_p$ 的一个类。这是因为 $Bp\mid F_e(j_t)$，两次命中时可以消去已是单位的 $A10^{e+2j_t}$。即使 $p\mid B$ 也成立。对 $p\ge7,\ p\nmid B$ 记
$$
 o_p=\operatorname{ord}_p(100),\quad I_p=(p-1)/o_p,\quad
 g_p=(o_p,rR),\quad k_p=o_p/g_p .
$$
最后一个等式利用 $10^{2rR}\equiv1\bmod B$。若 $p\mid B$ 则 $k_p\mid p$，由二项式定理得到。

论证分三步。

* $p\le J,\ g_p=1$ 的条件可以把 $j_t$ 换成自由的 $j$。先控制这些限制的整体影响，再给其他同余类留出余量。
* 对 $r\nmid o_p$ 有 $g_p\mid R$。只有固定有界个可能的 $g_p$。超过区间大小的素数用有限域指数和估计。
* 对 $r\mid o_p$ 必有 $p=1+ar$。固定 $a$ 以后，$A$ 模 $p$ 等于一个与 $r$ 无关的有理数，可以检查它与 10 同时为幂剩余的条件。

## 2. 三个一次式上的基本估计

固定 $U,V$。$r$ 遍历长度 $\asymp T:=X/(UV)$ 的区间中使 $l$ 为整数的模 $G$ 同余类。由于 $U,V$ 均与 $G$ 互素，这个类唯一。考虑
$$
 r,\qquad P=2Vr+1,\qquad l=(2UVr+U+10)/G .
$$
取 $e=0,1$ 中的一个，允许在上界中把当前的 $e$ 限制去掉并对二者相加。$A=(H+10U+20UVr)/G$。下文以 $D_*=(\log(3u))^{C_*}$ 表示至多某个固定次幂的损失，固定指数可逐次增大。

对互异的至多两个素数 $7\le p,p'\le J$ 且与 $UV$ 互素，在它们上各指定 $A$ 的一个类。令 $d_0$ 为已用的素数乘积，空积取 1。上述三个一次式同时为素数的个数至多
$$
 \ll \frac{T D_*}{d_0 L^3}. \tag{3}
$$
每个类给 $r$ 指定唯一的类，剩余区间长至少 $X^{1/2-o(1)}$。在模 $q\ge7$ 的上界筛中通常有三个禁类，出现合并或系数消失只会在 $q\mid UV(U+10)d_0$ 发生。前面几个因子至多 $\exp(O(u^{10}))$，因此损失 $\prod_{q\mid UV(U+10)}(1+O(1/q))\ll D_*$，而 $d_0$ 只有两个素因数。用分组筛到 $X$ 的一个充分小的固定幂即得。该乘积估计可由 $n/\varphi(n)\ll\log\log(3n)$ 或 Mertens 定理得到。

若只有一个 $y<p\le J$ 的限制，类可依赖任意自由下标 $j$。再加 $S_e(j)=1$ 并对 $j$ 取完整周期均值，则 (3) 可再乘 $1/\log y$。事实上，在 $7\le q\le y$ 通常增加一个禁类。$UV$ 的素因数大于 $y$，新类与原来某类重合只可能在
$$
 q\mid C\,10^e100^j+G,\qquad C=H+10U,\ H,\ H-100
$$
之一成立。这是分别把 $r,P,l$ 置零。每个 $C$ 所致的损失 $\prod_{q\mid C10^e100^j+G,\ 7\le q\le y}(1+C_0/q)$ 对 $j$ 的任意固定次矩有绝对上界。展开按最大素因数 $q$ 分组，命中比例至多 $1/o_q$，其余因子至多贡献 $(\log q)^{O(1)}$。级数
$$
 \sum_{q\ge7,\ q\ {\rm prime}}\frac{(\log q)^{O(1)}}{q o_q}
$$
收敛，因为在 $(z,2z]$ 内 $o_q\le z^{1/3}$ 的素数都整除 $\prod_{i\le z^{1/3}}(100^i-1)$，至多 $O(z^{2/3})$ 个，其余直接求和。用 Hölder 合并即可。这给出
$$
 \mathbf E_j\sum_r S_e(j)\,\mathbf1_{A\bmod p\,=\,b(j)}
 \ll \frac{T D_*}{p L^3\log y}. \tag{4}
$$
和式中的 $r$ 均要求三个一次式为素数。另由 (3)，$|\mathcal C|\ll D_*\mathcal M\log y$。

## 3. 小素数和任意附加类

暂时分开 $p\mid UV$ 的情形，留到第 5 节。对 $p\le J,\ p\nmid UV$，$r>p$，故 $g_p=(o_p,R)$。若 $p\le y$，还必有 $g_p=1$。使用[逐个引入素坐标](Distortion.md#2-逐个引入素数坐标)的构造，参数改为
$$
 \alpha=1/10,\quad b_0=1/10,\qquad
 R_0=\exp(\sqrt{\alpha\log y\log\log y}/8),\qquad
 \delta_q=q^{-1/20}.
$$
附加表允许对每个 $n\ge y^\alpha$ 指定至多
$$
 F(n)=\exp(b_0\sqrt{\log(2n)\log\log(3n)})
$$
个模 $n$ 的类，总表有限。最后还会删除若干其他类。在共同周期中包括之后要用到的所有模数，未施加限制的坐标按均匀测度延伸。所有相位均在有限群中选，平均符号与无穷和无关。

**起始质量。** 先均匀引入 $q\le R_0$ 的素数幂坐标。删除附加表中完全由这些坐标决定的条件及 $7\le p\le J,\ p\nmid UV,\ g_p=1,\ P^+(o_p)\le R_0$ 的命中，$P^+$ 为最大素因数，$P^+(1)=1$。附加表按[原证明 (4)](Distortion.md#3-任意给出的同余类)令 $X=y$，损失 $\ll\exp(-c_1\sqrt{\log y\log\log y})$。其他损失可在均匀的全空间作下界。因涉及的所有 $o_p$ 都与 $rR$ 互素，$j_t$ 与自由 $j$ 完全同分布。故不计附加表时起始质量至少为
$$
 \sigma(l)-\sum_{\substack{y<p\le J,\ p\nmid UV,\ g_p=1\\P^+(o_p)\le R_0}}
       \mathbf E_j S_e(j)\,\mathbf1_{p\mid F_e(j)}. \tag{5}
$$
即便 $p\le y$ 的一部分条件在这一步还不能判定，使用全部 $S_e$ 仍是下界。

这里有
$$
 \sum_{\substack{y<p\le J\\ P^+(o_p)\le R_0}}\frac1p\ll\frac{\log u}{u}. \tag{6}
$$
在 $(z,2z]$，若 $I_p>(\log z)^2$，或有素因数超过 $\log z$，用[Hooley 界 (4)](PrimitiveCount.md#1-用到的两个外部结果)处理有这种素因数的情况，因为 $I_p$ 与 10 的指数之比为 1 或 2。否则若 $I_p>(\log z)^2$，逐个乘其素因数得到 $D\mid I_p,\ \log z<D\le(\log z)^2$。令 $D'=D/(D,2)$，相应的 $p$ 完全分裂于 $\mathbb Q(\zeta_{D'},10^{1/D'})$。次数至少为 $\varphi(D')D'/2$，由[实共轭论证](Divergence.md#3-权重在素数上的均值)得到。根判别式对数 $O(\log(2D'))$。因此该区间两类例外的倒数和 $\ll\log\log z/(\log z)^2$，自 $y$ 开始累加即得 (6) 所需的界。

其余 $o_p\ge p^{1/2}$，$I_p\ll\log^2(2o_p)$。直接由 $p=1+I_p o_p$ 放宽，对所有 $R_0$ 光滑的 $o\ge\sqrt y$ 求和，至多
$$
 \ll\sum_{\substack{o\ge\sqrt y\\P^+(o)\le R_0}}\frac{\log\log(3o)}o
 \ll\exp(-c_2\sqrt{\log y\log\log y}),
$$
仍由上述光滑尾界得到。用 (4) 处理 (5)，再用 (2)、(6)，得到起始质量在所有前缀上的和 $\gg\mathcal M$。其中负项的总和是 $O(D_*\mathcal M\log u/u)=o(\mathcal M)$。

**继续引入坐标。** 采用原证明的规则。在引入 $q>R_0$ 时，先前的全部坐标固定。若新判定的禁类在 $q$ 坐标上的比例之和超过 $\delta_q$，就丢弃此点。否则在剩余的值上均摊质量。任何只依赖模 $d$ 的非负函数，其当前积分至多是均匀均值的
$$
 W(d)=\prod_{\substack{q\mid d\\q>R_0,\ q\ {\rm prime}}}(1-q^{-1/20})^{-1}
   =\sum_{a\mid d}\lambda(a)
$$
倍。$\lambda$ 支持在只含大于 $R_0$ 素数的平方自由数上，是积性函数，$\lambda(q)=1/(q^{1/20}-1)$。特别地
$$
 \sum_{a>1}\lambda(a)/a\ll R_0^{-1/20},\qquad
 W(d)\le \tau(d),\qquad W(d)\le X^{o(1)}\quad(d\le 2Z). \tag{7}
$$
最后一式也直接来自 $\log W(d)\ll\log(2Z)R_0^{-1/20}$。

令 $A_q,B_q$ 分别为此步才判定的附加类和 $p\le J,\ p\nmid UV,\ g_p=1$ 的命中条件在 $q$ 坐标上的禁用比例之和。质量损失至多 $4q^{1/10}$ 乘两者的二次矩之和。对 $A_q$ 使用[原证明 (5)、(6)](Distortion.md#3-任意给出的同余类)，因为 $W(d)\le\tau(d)$，把其中的对数损失换成 $q^{1/10}$ 以后，二次矩乘该因子的上界为
$$
 q^{-2+2b_0^2/(1-1/4)+1/10+o(1)}\le q^{-3/2}
$$
对充分大 $q$ 成立。故附加表在各前缀上的损失均为 $O(R_0^{-1/2})$，与表长无关。

对 $B_q$，令 $q^a\parallel o_p,\ q=P^+(o_p)$。固定 $j$ 模 $o_p/q^a$ 后的条件均值记为 $w_p(j)$，它至多为 $1/q^a$。因 $g_p=1$，均匀旧坐标上的两项乘积均值恰为自由 $j$ 上的 $\mathbf E_j w_p(j)w_{p'}(j)$。在使用 (7) 后放宽到所有对应的 $p,p'$。固定 $j$ 时，每个 $w_p$ 是若干个 $A\bmod p$ 单一类的平均。对不同 $p,p'$ 用 (3)，对角项用 $w_p^2\le w_p/q$。置
$$
 S_q^*=\sum_{\substack{7\le p\le J\\P^+(o_p)=q}}\frac{W(o_p)}p
 \ll u/q .
$$
事实上，对每个 $b\ge2$ 有
$$
 \sum_{\substack{p\le Z,\ p\ {\rm prime}\\p\equiv1\bmod b}}\frac1p
 \ll \frac{u}{\varphi(b)}. \tag{8}
$$
$p\le2b$ 直接计，其余用 Brun–Titchmarsh 分部求和。在 $S_q^*$ 中，$W(o_p)$ 的 $q$ 因子至多为 2，其余展开到 $a\mid o_p/q^{v_q(o_p)}$，用 (8) 和 $\sum_a\lambda(a)/\varphi(a)\ll1$ 即得。对角项只需一次 $W(o_p)$，不同两项的最小公倍数可用乘积权。因此 $B_q$ 部分在全部前缀上的损失之和至多
$$
 \ll \frac{X D_*}{L^3 u^{10K}}
  \sum_{q>R_0} q^{1/10}\big((S_q^*)^2+S_q^*/q\big)=o(\mathcal M).
$$

至此在每个前缀上都有一个**独立于附加表**的剩余总质量下界，按前缀求和 $\gg\mathcal M$。这是 (5) 减去按上述各步均匀矩界及附加表的统一误差所得，下界允许取负。由构造，最终每个模 $k$ 的单一剩余类的质量至多为 $W(k)/k$。

## 4. 长周期的素数

在第 3 节的附加表内先预留一半数量给本节，一半给第 8 节。对 $p>J,\ p\nmid B$ 且 $k_p\ge p^{3/4+\epsilon}$，用[两个幂剩余条件](IndexCover.md)第 1 至 4 节。在那篇证明的记号下改用
$$
 \widetilde I=(p-1)/\operatorname{ord}_p(10),\qquad
 \tilde g=(2rR,\operatorname{ord}_p(10)),\qquad
 p-1=\widetilde I\tilde g k_p .
$$
$\tilde g$ 只取 $2rR$ 的约数，个数 $O(1)$。若 $\widetilde I\le F(k_p)^{1/2}$，对固定 $k_p=n$ 只有 $O(F(n)^{1/2})$ 个可能的 $p$，可放入表中。$p=P$ 时如周期也长则周期必为 $P$，至多再加一个类。

其余长周期素数只在全部坐标引入后删除，合计质量小于 $L$ 的任意固定负幂。为说明参数适用，命中时 10 与 $-A$ 都是模 $p$ 的 $\widetilde I$ 次幂，$3\mid A$ 且 $1\le v_3(A)\ll L$。在 $z<p\le2z$ 令 $D=\widetilde I$，有
$$
 D\ge D_0=\exp(c_0\sqrt{\log z\log\log z}),\qquad
 \widetilde I\tilde gD\le(2z)^{1/2-\zeta}
$$
其中 $0<\zeta<\min(\epsilon,1/8)$ 固定。将 $W(k_p)$ 截到 $a\mid k_p,\ a\le z^{\zeta/2}$，至多付 2 倍，因为按 $\lambda(a)$ 比例选约数时 $\mathbf E\log a\le R_0^{-1/20}\log(2z)$。完全分裂于
$\mathbb Q(\zeta_{a\tilde g D},10^{1/D},(-A)^{1/D})$ 的素数个数由[该文 (6)](IndexCover.md#3-命中使得两个数同时是幂剩余)界为
$$
 \ll\frac{z L}{\varphi(a\tilde gD)D^2\log z}+\sqrt z\log z .
$$
乘 $O(\lambda(a)D\tilde g/z)$ 并求和，主项用 $\sum_a\lambda(a)/\varphi(a)\ll1$，误差用 $D\tilde g\ll z^{1/2-\zeta}/D$，共
$O(L^2 D_0^{-1/2}+z^{-\zeta/2}\log^2 z)$。自 $J$ 起二倍求和得所述结论。这部分允许任意有限多个指定素数，后文还将范围内的全部长周期素数直接加入。

## 5. 碰到 $U,V$ 的素因数

以下只需处理 $p\le Z$。若 $p\mid V$，则 $p\nmid B$，$g_p=1$ 且 $k_p\ge p^{1/3}$，由前缀的条件保证。这种 $p$ 个数有界，每个至多删除 $W(k_p)/k_p\ll p^{-1/4}$ 的质量。

若 $p\mid U$，则 $p\mid B$ 但 $p^2\nmid B$，且 $p-1\mid2R$，$p\nmid 2Rr$。若 $10^{p-1}\not\equiv1\bmod p^2$，二项式定理给 $k_p=p$，同样可忽略。否则 10 模 $p^2$ 仍有阶 $p-1$。固定 $U,V,p$ 后，$A$ 模 $p$ 由 $GA=H+10B$ 确定。若有命中，必有 $A10^{d+1}\equiv-1\bmod p^2$。模 $p$ 已将 $d+1$ 指定为模 $p-1$ 的唯一类，故 $10^{d+1}\bmod p^2$ 已知。这对 $A$ 指定唯一的模 $p^2$ 类，因 $p\parallel20UV$，对 $r$ 至多指定一个模 $p$ 的类。全部这样的前缀至多 $O(\sum_{U,V}T K/E)=o(\mathcal M)$，可直接去掉。

**最后的分母素数 $P$。** 不能只把 $P$ 当成长周期额外类，因为现在 $P<Z$。若 $10^{P-1}\not\equiv1\bmod P^2$，则 $k_P=P$，因 $2rR=(P-1)\prod_i h_i$ 且 $\prod_i h_i<P$。否则固定 $P$，$GA=H+10UP$ 给出固定的 $A\bmod P$。上面的同一论证给出命中所需的唯一 $A\bmod P^2$，故 $U$ 只能在一个模 $P$ 的类内。由于 $0<U<P$，每个 $P$ 至多对应一个这样的前缀，而 $P\ll X/E$。因此即便不对这类特殊的 $P$ 作任何密度假设，也可以去掉全部例外。

这里两次用到的模平方提升都见 [GiantLift.lean](GiantLift.lean)。其中 `shared_lift` 说明相同的模 $p$ 系数在命中时必有相同的模 $p^2$ 提升，`giant_unique` 进一步说明除去分母中的 $p$ 后，剩下的因子在模 $p$ 下唯一。

## 6. 当 $r\nmid o_p$，如何估计命中质量

取 $p\nmid UV P$，$r\nmid o_p$。此时 $g=g_p=(o_p,R)$。对每个固定 $U,V$，$g$ 只有 $O(1)$ 种可能，$g>1$ 就有 $g>E$。以下在均匀命中质量上先不计 $W(k_p)$，随后估计多出的 $W(k_p)-1$。

**区间足够长的情形。** $p\le J$ 时，命中要求 $A\bmod p$ 属于陪集
$$
 -10^{-e}\langle100\rangle\subset\mathbb F_p^\times
$$
中的 $o_p$ 个值之一。每个实际命中的质量为 $1/k_p=g/o_p$，故 (3) 给出固定 $p$ 在全部 $r$ 上的质量上界
$$
 \ll \frac{T D_*}{L^3}\frac gp. \tag{9}
$$
这里 $g=1$ 且 $p\le J$ 已在第 3 节处理，不必重复扣除。

**区间可能比 $p$ 短的情形。** 对 $J<p\le Z$，仍能用 (9)，只需另加总和为 $o(\mathcal M)$ 的误差。若 $o_p<p^{0.475}$，在 $(z,2z]$ 内这种素数至多 $O(z^{0.95})$，由 $100^i-1$ 的乘积界得到。每个 $A\bmod p$ 对应 $O(1+T/p)$ 个 $r$，不要求三个一次式的素性。乘以 $W(k_p)g/o_p$ 后，对此区间的总贡献至多
$$
 X^{o(1)} z^{0.95}(1+T/z)=o(T L^{-10}).
$$
这里 $g\le R=X^{o(1)}$，$J=X^{1/4}$，且 $1.04\cdot0.95<1$。实际有固定幂次节省。

否则，用[子群指数和定理 1.1](https://math.k-state.edu/about/personal/pinner/binsumRevised.pdf#page=1)。对非零频率，陪集的指数和在 $p^{0.475}\le o_p\le\sqrt p$ 时至多 $O(o_p^{5/8}p^{1/8})$，在 $\sqrt p<o_p\le p^{2/3}/3$ 时至多 $O(o_p^{3/8}p^{1/4})$，更大时用 $\sqrt p$。三种界都不超过 $O(o_p p^{-0.053})$。对 $r$ 的任一模 $d$ 进程，$(d,p)=1$，$A$ 是公差模 $p$ 非零的等差数列。按周期拆去完整区间后用加法 Fourier 展开，计数等于进程长度乘 $o_p/p$，加上
$$
 O(o_p p^{-0.053}\log p).
$$
这是将区间归一化 Fourier 系数绝对值求和所得。对这三个素数条件按第 2 节的分组上界筛，取筛选范围为足够小的固定幂，使展开模数至多 $X^{0.004}$。这些模数与 $p$ 互素。展开的剩余类项数至多 $O(X^{0.008})$，因为每个模数至多有模数个类。主项如 (9)，总误差连同 $W(k_p)$，对固定 $U,V$ 至多
$$
 X^{0.008+o(1)}\sum_{p\le Z}p^{-0.053}
 \ll X^{0.008+1.04\cdot0.947+o(1)}
 =o(T L^{-10}). \tag{10}
$$
式中指数为 $0.99288$。所有 $U,V$ 共 $X^{o(1)}$ 种。

**放大倍数。** 在 (9) 中多出的 $W(k_p)-1$ 可不加分类统一处理。对固定 $g\mid R$，$a\mid k_p$ 蕴含 $ga\mid p-1$。由 (7)、(8) 及 $g/\varphi(g)\ll1$，
$$
 \sum_{p\le Z,\ g_p=g,\ r\nmid o_p}\frac gp(W(k_p)-1)
 \ll u\frac g{\varphi(g)}\sum_{a>1}\frac{\lambda(a)}{\varphi(a)}
 \ll u R_0^{-1/20}. \tag{11}
$$
这里求和可只要求 $g\mid o_p$，令 $k_p=o_p/g$，因而上界完全不涉及 $r$。所以 (11) 乘以 (9) 中的前因子并按 (2) 求和是 $o(\mathcal M)$。

## 7. 当 $r\nmid o_p$，余下的三类

对 $p>J$，若 $I_p\le L^{200}$，则 $k_p=(p-1)/(g I_p)\ge p^{0.76}$ 对充分大的 $X$ 成立，已由第 4 节处理。对 $p\le J$，只需考虑 $g>1$。因此下面的第一类总有 $p>E$，第二、三类均有 $E<p\le J,\ g>1$。

### 7.1. $I_p>L^{200}$

先以 $z<p\le2z$ 分段，自 $E$ 至 $Z$。若 $I_p$ 有素因数 $t$ 满足
$$
 \sqrt z/L^{100}\le t\le\sqrt z\,L^{100},
$$
则对固定 $g\mid R$ 可写 $p=1+gvt$，并有 $\sqrt z/(2g L^{100})\le v\le2\sqrt z L^{100}/g$。对这些 $v$ 有 $\sum1/v\ll u$，即使下端点小于 1 仍成立。对固定 $v$，同时筛 $t$ 和 $1+gvt$ 为素数，得
$$
 \#\{t\}\ll\frac z{gv\log^2 z}\,(\log\log(3z))^{C_4}.
$$
这里 $z/(gv)$ 至少为 $\sqrt z/(2L^{100})\ge z^{0.49}$，坏类合并处只涉及 $gv$ 的素因数。故 (9) 中 $g/p$ 的区间总和 $\ll u(\log\log(3z))^{C_4}/\log^2 z$。自 $E$ 开始二倍求和，得
$$
 \ll u(\log\log(3E))^{C_4}/\log E\ll u^{-9}D_* . \tag{12}
$$
这足以吸收 (9) 中的 $D_*$ 和与 $\mathcal M$ 相比多出的 $\log y$。

对不在这段的例外，先去掉 $g$ 权。每个区间内，

* 有 $t>\sqrt z L^{100}$ 时，$p$ 整除 $\prod_{i\le2\sqrt z/L^{100}}(100^i-1)$，素数倒数和 $\ll L^{-200}$。
* 有 $L^{100}<t<\sqrt z/L^{100}$ 时，按第 3 节对单个 $t$ 的分裂估计，倒数和 $\ll L^{-100}+(\log z)L^{-100}$。
* 所有 $t\le L^{100}$ 时，取 $D\mid I_p,\ L^{100}<D\le L^{200}$。如第 3 节，主项倒数和 $\ll L^{-100}\log L$，有效误差 $\ll z^{-1/2}L^{201}$，可略。

所以合计所有区间，这些素数的集合 $\mathcal E$ 具有 $\sum_{p\in\mathcal E}1/p\ll L^{-90}$。现在将 $g$ 权补回，需用 $U,V$ 的变化。对任意可能的 $g$，
$$
 \sum_{U,V:\,g\mid R}\frac1{UV}\ll\frac{u^{O(1)}}g. \tag{13}
$$
确实，$\omega(g)=O(1)$。将它的各个素因数分配给 $h_i$ 或 $\beta_i$。若 $d\mid h_i$，则 $p_i\equiv1\bmod d$，按整数求倒数和至多 $O(u^{10}/d)$，这里第一个可能值至少 $d+1$。若 $d\mid\beta_i$ 也有同一界。乘积即得。由 (13)，对 $g\mid p-1$ 求和后需估计
$$
 u^{O(1)}\sum_{p\in\mathcal E}\frac{\tau(p-1)}p
 \ll u^{O(1)}L^{-45}
       \left(\sum_{n\le Z}\frac{\tau(n)^2}n\right)^{1/2}
 \ll u^{O(1)}L^{-43}.
$$
用了 $\tau(n)^2\le\tau_4(n)$。这比 $u$ 的任何固定负幂都小，故第一类总损失为 $o(\mathcal M)$。

### 7.2. $I_p\le L^{200},\ k_p\ge L^{100}$

用[共享相位的二次平均](CrossHalf.md#4-长周期下两个素数共享相位)。固定 $U,V,e,g$，只取 $p\le J,\ g=(o_p,R)>1$，令
$$
 Z_{\rho,p}(r)=\frac1{k_p}
    \mathbf1_{\exists j\equiv\rho\bmod g,\ p\mid F_e(j)},\qquad
 Z_\rho=\sum_p Z_{\rho,p}.
$$
实际的均匀命中质量之和至多 $\max_\rho Z_\rho$。对角项满足 $Z_{\rho,p}^2\le L^{-100}Z_{\rho,p}$。对不同的 $p,p'$，同时命中同一相位要求 $(A\bmod p,A\bmod p')$ 落在一个阶 $gk_p k_{p'}$ 的乘法子群陪集中，每对值至多给出一个相位。去掉三个素数条件，让 $r$ 在使 $l$ 为整数的等差数列上均匀变化。$A$ 的公差与 $pp'$ 互素。陪集的乘法特征展开系数绝对值之和为 1，非主特征和为 $O(\sqrt{pp'}L)$，证明见上述链接。故
$$
 \mathbf E_r\sum_\rho Z_{\rho,p} Z_{\rho,p'}
 \ll \frac{g}{pp'}+\frac{\sqrt{pp'}L}{T k_pk_{p'}}.
$$
使用 (8)、$k_p^{-1}\ll L^{200}g/p$ 以及 $g/\varphi(g)\ll1$，全部非对角项均值之和 $\ll u^2/g+L^{401}u^2J/T$。由对角项界和 Cauchy 不等式，
$$
 \mathbf E_r\max_\rho Z_\rho\ll L^{-100}+u/\sqrt g+
                 L^{201}u\sqrt{J/T}\ll L^{-90},
$$
因 $g>E$。这里不需恢复三个素数条件，损失已足够小。

### 7.3. $I_p\le L^{200},\ k_p<L^{100}$

现在 $p=1+ag$，$a=I_pk_p\le L^{300}$。用 (9)，只需对 $U,V$ 作平均，控制 $\sum 1/a$。其中 $p$ 为素数且 $p\notin\{p_i\}$，后一点很重要。具体的界为
$$
 \sum_{U,V}\frac1{UV}\sum_{\substack{g\mid R\\ g>1}}
 \sum_{\substack{a\le L^{300}\\1+ag\ {\rm prime},\ 1+ag\notin\{p_i\}}}
 \frac1a \ll u^{-10K-9}D_* . \tag{14}
$$

选取 $q\mid g$ 的一个素因数，写 $g=qg'$。若 $q=\beta_i$，固定其他所有变量。$g'$ 只有 $O(1)$ 个可能值，且不再依赖 $q$。对 $q$ 与 $1+ag'q$ 同时为素数作上界筛，$q$ 的倒数和 $\ll D_* u^{-10}$。这是在每个二倍区间上得 $\ll D_* u^{-20}$，再合计 $O(u^{10})$ 段。因 $ag'$ 的对数为 $O(u^{10})$，合并局部类的额外代价至多 $D_*$。

若 $q\mid h_i$，记 $h_i=qv$。固定其余区间和 $v$，$g'$ 是 $v$ 与其余因子乘积的一个约数，可能数目仍有界。此时筛
$$
 q,\quad 2vq+1=p_i,\quad ag'q+1=p
$$
同时为素数。$2v\ne ag'$，否则就是已排除的 $p=p_i$。因 $q>E$，每个二倍区间上的倒数和至多 $D_* u^{-30}$，全部至多 $D_*u^{-20}$。代价来自 $2vag'(2v-ag')$ 的素因数，仍由同一高度界控制。$1/p_i\le1/(2qv)$，而 $\sum_v1/v=O(1)$，因为 $v$ 只含 $(E,\exp(O(u^{10}))]$ 中的素因数，相应欧拉乘积有界。

其余 $\beta_i$ 的倒数和有界，其余 $p_i$ 各提供 $O(u^{-10})$。最后 $\sum_{a\le L^{300}}1/a\ll u$，得到 (14)，代回 (9) 即得第三类的损失也是 $o(\mathcal M)$。

## 8. 与最大周期素因数 $r$ 相遇

只剩 $p\le Z,\ p\nmid B,\ r\mid o_p$。此时 $p\ge r+1$。写
$$
 h=(o_p,R),\qquad k=k_p,\quad I=I_p,\qquad
 p=1+ar,\qquad a=hIk\le X^{0.041}. \tag{15}
$$
在固定的 $U,V$ 下，$h$ 只有 $O(1)$ 种选择。若 $k>\exp(u^3),\, I\le L^{100}$，对同一个前缀和同一个 $k$，由 (15) 最多 $O(L^{100})$ 个 $p$。这小于 $F(k)/2$，因为 $\sqrt{\log k\log\log k}/u\to\infty$ 一致成立。将它们的命中类放在第 3 节预留的附加表内。

以下对剩余两类用 $W(k)/k$ 的上界。固定 $U,V,h,I,k$，$r$ 取值范围如第 2 节，故对应的 $p$ 在 $\asymp aT$ 的区间内。令 $D=I/(I,2)$，则 10 是模 $p$ 的 $D$ 次幂。这里 $p\ne P$，即 $a\ne 2V$。

### 8.1. $I\le L^{100},\ k\le\exp(u^3)$

此时 $a\le\exp(O(u^{10}))$。相应的 $p$ 完全分裂于
$$
 K_a=\mathbb Q(\zeta_a,10^{1/D}),\qquad
 [K_a:\mathbb Q]\ge\varphi(a)D/2.
$$
还要同时使 $r,P,l$ 为素数。下面证明对固定的参数，可能数目至多
$$
 \ll \frac{T D_*}{I L^4}+X^{0.6}. \tag{16}
$$

对 $p$ 作上界筛。以 $p$ 为变量，三个素数的分子一次式分别是
$$
 p-1,\qquad 2V(p-1)+a,\qquad 2UV(p-1)+a(U+10).
$$
系数的固定分母只含 $aG$ 的素因数。后两个一次式的根不为零，因为 $a\ne2V$，且 $a(U+10)\ne2UV$。后一个不等式用 $(U,U+10)=1$ 和 $2V<U$。三根两两不同，尤其后两式之差在消去一次项后为 $10a$。略去整除 $10aGUV$、常数项及根差分子的素数，其余每个 $q$ 排除 3 个单位类。略去的局部因子损失至多 $D_*$，因为这些非零数的对数均为 $O(u^{10})$。

对展开中的平方自由模数 $d\le X^{0.01}$，$(d,10aG)=1$，$K_a$ 与 $\mathbb Q(\zeta_d)$ 线性无交。两者可能分歧的有限素数集合不交，故交域在所有有限素数处不分歧，由 Minkowski 判别式下界只能为 $\mathbb Q$。于是固定 $p$ 的一个单位类模 $d$ 并要求在 $K_a$ 中完全分裂，在合成域中给出一个单元素共轭类。有效 Chebotarev 的主项因子恰为 $1/([K_a:\mathbb Q]\varphi(d))$，误差 $O(\sqrt{aT}\,L)$。这里根判别式对数是 $O(L)$，可如第 3 节或直接按分歧素数上界。取足够小的固定筛选幂，分组上界筛只用到上述模数和 $O(X^{0.02})$ 个剩余类项，全部误差小于 $X^{0.6}$。这就得到 (16)，其中来自三个一次式的 $L^{-3}$ 乘上分裂素数的 $1/\log(aT)$，且 $a/\varphi(a)\ll D_*$。

由 (7)，$\sum_{k\le\exp(u^3)}W(k)/k\ll u^3$。再用 $\sum_{I\le L^{100}}1/I\ll u$，(16) 的主项乘 $W(k)/k$ 后总和 $\ll T D_* u^4/L^4$。误差只有 $X^{o(1)}$ 项。按 (2) 合计为 $o(\mathcal M)$。

### 8.2. $I>L^{100}$

由 $p=1+ar$，$r\equiv-1/a\bmod p$，故
$$
 A\equiv A_a:=\frac{a(H+10U)-20UV}{aG}\pmod p . \tag{17}
$$
固定 $a,U,V$ 后右边与做素数计数的变量无关。它为非零有理数，高度的对数为 $O(L)$。命中时 $-A_a$ 是 10 的幂，因而也是 $D$ 次幂。

若有素数 $q\nmid 10GUV$ 满足 $q\parallel a$，则 $v_q(A_a)=-1$。[GiantCoefficient.lean](GiantCoefficient.lean) 用清除分母的形式核验了 (17) 处的两个幂剩余条件和这个素数不能约掉的结论。此时
$$
 K'_a=\mathbb Q(\zeta_a,10^{1/D},(-A_a)^{1/D}),\qquad
 [K'_a:\mathbb Q]\ge\varphi(a)D^2/4. \tag{18}
$$
确实，若 $10^i(-A_a)^j$ 在分圆域内为 $D$ 次幂，则[实共轭论证](Divergence.md#3-权重在素数上的均值)给 $D\mid2j,\ D\mid2(i+jv_2(A_a))$，其中用到 $q,2$ 两个赋值。模 $D$ 最多有 4 对，Kummer 理论即得。命中素数完全分裂于此域，$p$ 不能整除 (17) 的分子或分母。根判别式对数仍为 $O(L)$，因为次数不超过 $a^3$，可能分歧的素数只来自 $10aG$ 和 (17) 的分子。这给出可能的 $p$ 个数至多
$$
 \ll \frac{T u}{L I^2}+ X^{0.52}L, \tag{19}
$$
用了 $a/\varphi(a)\ll u$ 及实际的 $p\le X^{1.04}$。这里不再对 $r,P,l$ 筛素数。按 $h,I,k$ 求和，乘 $W(k)/k$ 后，主项 $\ll T u L^{-100}$，因为 $\sum_{k\le X^{0.041}}W(k)/k\ll L$。

剩下的 $a$ 只用 $K_a$，故 (19) 的主项改为 $T u/(LI)$。令 $S_0$ 为 $10GUVR$ 的素因数集合，大小有固定上界。$n=Ik$ 在 $S_0$ 外的每个素因数指数至少为 2。由于 $n>L^{100}$，由 (7) 有
$$
 \sum_{I,k}\frac{W(k)}{Ik}
 \le L^{-25}\sum_{\substack{n\ge1\\q\notin S_0\ \Rightarrow\ v_q(n)\ne1}}
               \frac{\tau(n)^2}{n^{3/4}}\ll L^{-25}.
$$
欧拉乘积在 $S_0$ 外的因子为 $1+O(q^{-3/2})$，其余因子单个有绝对上界，故一致成立。两种情形中全部误差项按 (15) 一共至多 $X^{0.041+o(1)}$ 项，因每个 $a$ 至多给出 $\tau(a)^2$ 种分解。合计仍为 $o(\mathcal M)$。

## 9. 固定前缀的顺序

从第 3 节的下界中扣除第 5 节的例外前缀和第 4 至 8 节的命中质量上界。第 4 节对任意长的额外表给出了**对全部可能素数求和**的统一上界。其余各节只处理 $p\le Z$，故各前缀上都可用实际均匀命中比例乘 $W(k_p)$ 作上界。第 3 节已经处理的附加类不再扣除。所有这些下界都不需要知道将来指定的长周期素数表。

因此最终下界在 $\mathcal C$ 上之和仍 $\gg\mathcal M$，且单个下界至多为 1，至少有 $\gg\mathcal M=X(\log X)^{-3-o(1)}$ 个前缀具有正下界。先选定其中一个。给定任一有限表后，以上过程在有限的公共周期中留下正质量，因而至少保留一个类。取该类中足够大的正代表就得到 (1) 的整条等差数列。没有将“每张有限表都能避开”交换成“同一个下标同时避开无限多张表”。
