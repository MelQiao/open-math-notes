# 一个位数平均有多少个不同的整数商

固定点要有 $a(mq)=mq$。当 $q$ 是最大的素因数且只出现一次时，$A=a(m),\ B=m-10$，所需的 $d$ 位素数只能是
$$
 Q_d(m)=\frac{A10^{d+1}+1}{B}.
$$
本页研究**所有位数的平均**。仅靠[原根素数分母的计数](PrimitiveCount.md)，即使把那一族每个前缀的全部可行位数都计入，密度之和仍收敛，因为每个尺度的和为 $O((\log X)^{-2+0.04})$。下面让分母本身含有许多素因数。

## 1. 结论及条件

令 $G=3^9=19683$。只取
$$
 N\equiv1\bmod42,\qquad X=10^N,\quad x=3X/10,\quad
 L=\log x,\quad u=\log L,\qquad m=G l,\quad x<l\le2x,\quad l\text{ 为素数}.
$$
给定固定 $b\ge 50$，令 $W=u^b$。在下面列出的输入下，对每个充分大的 $N$，有
$$
 \boxed{\quad
 \sum_{x<l\le2x,\ l\ {\rm prime}}
 \operatorname{dens}\{d\ge1: Q_d(Gl)\in\mathbb N,\
                          P^-(Q_d(Gl))> W\}
 \gg_b \frac1{L\,u\,\log u}.\quad} \tag{1}
$$
$P^-$ 表示最小素因数，$\operatorname{dens}$ 为正整数中的自然密度。这里分母与 10 互素，且是正数，所列条件由模 $B\prod_{p\le W,\ p\nmid10}p$ 的幂决定，故密度存在。只计入 $B$ 无平方因子、$B$ 的全部素因数都超过 $L^{40}$ 的项也成立。此前的两素因数特例不在本构造内。

因此这些密度的总和**发散**。更具体地，对任意固定起点 $N_0$，令 $C(d)$ 计满足以下条件的不同整数商的个数。

* 取上述 $N\ge N_0,\ m=Gl$，$m\le d^{1/3}$。
* $Q_d(m)$ 是 $d$ 位整数，全部素因数都超过该前缀的 $(\log\log x)^b$。

则
$$
 \frac1D\sum_{D<d\le2D}C(d)\ \longrightarrow\ +\infty. \tag{2}
$$
特别地，可事先要求避开任意固定有限表。平均趋于无穷仍允许候选集中在少部分位数上。**尚不能保证其中有一个素数。**

**外部输入与证明状态。** 以下为纸面推导，未在 Lean 中形式化。用到

* [带权比较 (U)](ShiftUniform.md)，取固定系数 $a=G,\nu=-10$。该页对 [Hughes 的证明](https://arxiv.org/pdf/2612.15815#page=8)作增长精度的推导，使用狄利克雷 $L$ 函数的 GRH。读者可把 (U) 单列作假设。
* 以下所用数域的 Dedekind ζ 函数的 GRH，采用[有效 Chebotarev 定理，Theorem 2.3](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/25D6EF9E08627D9EC8BE29188F4B84D8/S0008414X00025438a.pdf/div-class-title-the-square-sieve-and-the-lang-trotter-conjecture-div.pdf#page=7)。亦用[前缀计数的 Hooley 界 (4)](PrimitiveCount.md#1-用到的两个外部结果)。这里没有独立复核外部数域假设的形式化工作。

[NinePrefix.lean](NinePrefix.lean) 用原题的 $a$ 验证了 $m=3^9l$ 的编码、范围及 (3)。[CompositePhase.lean](CompositePhase.lean) 和 [CompositeCRT.lean](CompositeCRT.lean) 证明了 (4) 所需的局部幂检验、合并后的精确同余类，以及第 7 节的商去重。局部检验把条件写成存在 $w$ 使 $A10^j w^{s(p)}+1=0$，首个指数写作一个自然数加 1。素数的计数和密度估计为纸面推导。

## 2. 把位数的冲突变成一个权重

素数 $l$ 有 $N$ 位，故
$$
 A=390X+10l+1,\qquad B=Gl-10,\qquad 10A<B\le100A .
$$
令
$$
 H=390G X+G+100,\qquad Y=-G/H.
$$
由 $GA=10B+H$ 及 $(B,G)=1$ 可知
$$
 B\mid A10^{d+1}+1\quad\Longleftrightarrow\quad H10^{d+1}\equiv-G\pmod B. \tag{3}
$$
这样，给定 $N$ 后幂等式的右侧 $Y$ 不再随 $l$ 变化。有 $H\equiv42\bmod49$，因为 $10^{42}\equiv1\bmod49$。所以 $v_7(Y)=-1$。对任意整数 $j$，$Y_j=Y10^{-j}$ 同样有 $v_7(Y_j)=-1$。

取
$$
 V=\exp(200b(\log u)^2),\qquad
 S=\prod_{r\le W,\ r\ {\rm prime}} r^{\lfloor\log V/\log r\rfloor}.
$$
写 $p-1=s(p)t(p)$，其中 $s(p)$ 为只含 $\le W$ 的素因数的最大因子。对 $p>L^{40}$ 令
$$
 f_j(p)=s(p)\ \mathbf1_{s(p)\le V,\ p\nmid H,\ 
                     Y_j\in(\mathbb F_p^\times)^{s(p)}}.
$$
只有 $j\bmod S$ 有影响。记 $I_p=(p-1)/\operatorname{ord}_p10$，若 $I_p$ 无大于 $W$ 的素因数，称 $p$ 满足阶条件。另记 $g_j(p)=f_j(p)$ 乘上阶条件的示性函数。两种权重都按无平方因子数上的乘法延拓。

设 $B$ 无平方因子，各素因数 $p>L^{40}$，$g_j(B)>0$ 且 $t(p)$ 两两互素。先固定 $d+1\equiv j\bmod S$。对于每个 $p\mid B$，$s(p)\mid S$，而 $t(p)$ 与 $S$ 互素。在 $\mathbb F_p^\times$ 中，$10^S$ 生成阶 $t(p)$ 的子群，这正是 $s(p)$ 次幂子群。所以 (3) 对 $(d+1-j)/S$ 附加模 $t(p)$ 的一个剩余类。由中国剩余定理，在上述位数中相对密度为
$$
 \prod_{p\mid B}\frac1{t(p)}
 =\frac{g_j(B)}{\varphi(B)}\ge\frac{g_j(B)}B . \tag{4}
$$
最后对 $j\bmod S$ **取平均**。各素因数在小素数部分的余数若有冲突，对应的乘积权重为零。没有假设不同素因数的离散对数独立。

只使用 $j\equiv1\bmod6$，占全部 $j$ 的 $1/6$。为筛掉 $\le W$ 的素数，$r=2,5$ 自动满足，要求 $l\equiv2\bmod3$ 可排除 3。对 $7\le r\le W$ 的素数，因 $r-1\mid S$ 且 $B$ 无这些素因数，要求
$$
 B\not\equiv c_r(j):=-(H10^j+G)10^{-j-1}\pmod r . \tag{5}
$$
这是由 $GA=10B+H$ 得到。特别地，$c_7(j)=-10\bmod7$，因 $G\equiv 10^3\bmod7$。这个重合在第 5 节有用。

## 3. 权重在素数上的均值

需要同时处理小范围内的素数和最后一个大素数。先给出统一形式。用 $\Delta(Z,Z')=\operatorname{Li}(Z')-\operatorname{Li}(Z)$，$Z\le Z'\le2Z$。对任一模数 $k$ 和任一可逆类集合 $\mathcal A\bmod k$，下列两种范围均适用，
$$
\begin{array}{lll}
 Z\ge L^{40},& k\le V^{10},&\text{或}\\
 X^{1/2}\le Z\le GX,& k\le w^{O_b(\log u)},&
   w=L^{200(\log u)^3}.
\end{array}
$$
在第二种范围中 $O_b$ 的常数预先固定。定义 $\rho_j(k,\mathcal A)$ 为模 $k$ 的均匀单位落入 $\mathcal A$ 的概率，若二次域 $\mathbb Q(\sqrt{Y_j})$ 包含在 $\mathbb Q(\zeta_k)$ 中，则改成在该域上作用平凡的单位中的均匀概率。于是
$$
 \sum_{\substack{Z<p\le Z'\\p\bmod k\in\mathcal A}} f_j(p)
 = \Delta(Z,Z')\,\rho_j(k,\mathcal A)
 + O_b\left(\frac Z{\log Z}\,u^{-60}\right). \tag{6}
$$
这里给出的加法误差适合第 4 节的小素数。第 5 节在大素数上用许多同余条件时，将先整体计算密度，不能按同余类累加 (6) 的截断误差。

**有限群上的计算。** 记 $E=\mathbb Q(\alpha),\ \alpha^S=Y_j$。$z^S-Y_j$ 在有理数上不可约，因为倒数多项式对应的 $1/Y_j$ 的 7 进赋值为 1，可用 Eisenstein 判别法。对于 $M$ 为 $S$ 的倍数，$\mathbb Q(\zeta_M,\alpha)$ 在 $\mathbb Q(\zeta_M)$ 上的次数至少为 $S/2$。事实上该扩张的群按乘单位根作用，若次数为 $e$，则 $\alpha^e\in\mathbb Q(\zeta_M)$。乘上一个单位根可知正实数 $|Y_j|^{e/S}$ 属于某个阿贝尔扩张。它的全部共轭都为实数，又都有相同绝对值，所以其平方有理。取 7 进赋值即得 $S\mid 2e$。同一论证适用于任意次数 $s$。

因此 $[E\cap\mathbb Q(\zeta_M):\mathbb Q]\le2$。允许扩大 $M$ 使之也包含二次域的导子，则交恰为 $\mathbb Q(\sqrt{Y_j})$，因为 $2\mid S$。对任意 $k$，$E\cap\mathbb Q(\zeta_k)$ 只能是该二次域或 $\mathbb Q$。在同时包含所有根和 $\zeta_k$ 的分裂域中，均匀选取一个伽罗瓦群元素，用其固定的根数作权重。群在根集上传递，故权重均值为 1。逐根求和时，限制到 $\mathbb Q(\zeta_k)$ 的像是该根的稳定子在分圆域上的像，均匀分布在固定交域的子群中。所有根给同一子群。这就得到 $\rho_j$。尤其每个单位类的权重不超过 $2/\varphi(k)$。

**从有限群回到素数。** 先在群中考虑元素在 $\zeta_S$ 上作用的指数 $a$，令 $s_0=(a-1,S)$。固定根数为 0 或 $s_0$。具体地，写 $\sigma(\alpha)=\alpha\zeta_S^c$，则有根固定当且仅当 $s_0\mid c$。这等价于在 $\mathbb Q(\zeta_{s_0},Y_j^{1/s_0})$ 上作用平凡。若 $s_0\le V$，还需确定小素数幂的指数没有超过 $S$ 中的截断。为此在同一群中也加入 $\prod_{r\le W}r$ 倍的分圆模数。只要某个指数超过截断，就有一个 $r$ 使 $r^{v_r(S)+1}>V$ 且作用在该阶单位根上平凡。这一事件与指定 $s_0$ 的交集的加权概率至多
$$
 \frac{2}{\varphi(\operatorname{lcm}(s_0,r^{v_r(S)+1}))}.
$$
这是因为还需在 $s_0$ 次根的域上完全分裂，且在分圆域上扩张次数至少 $s_0/2$。此时 $r^{v_r(S)}\mid s_0$，映射 $(s_0,r)\mapsto r s_0$ 是单射，因为像中恰有一个素数的指数超过 $S$ 中的指数。因此只需对 $r s_0>V$ 求一次和。连同 $s_0>V$ 的情况，总共舍去的权重至多
$$
 4\sum_{\substack{s>V\\P^+(s)\le W}}\frac1{\varphi(s)}
 \ll_b u^{-100}.
$$
确实，以 $1/\log W$ 作 Rankin 指数，欧拉乘积为 $(\log W)^{O(1)}$，$V^{-1/\log W}=u^{-200}$。

对留下的 $s\le V,\ P^+(s)\le W$，相应的素数条件是完全分裂于 $\mathbb Q(\zeta_s,Y_j^{1/s})$，同时 $p\not\equiv1\bmod sr$ 对每个素数 $r\le W$ 成立。后面的条件正好使 $s(p)=s$。用 Bonferroni 不等式取相邻的奇偶两阶，阶数 $h\asymp_b\log u$。对 $h$ 个不同素数的乘积 $v$，全分裂并满足 $p\equiv1\bmod sv$ 的加权群概率至多 $2/\varphi(sv)$。所以截断余量至多
$$
 2\sum_{P^+(s)\le W}\frac1{\varphi(s)}
 \frac{(\sum_{r\le W,\ r\ {\rm prime}}1/(r-1))^h}{h!}
 =O_{b,A}(u^{-A}) \tag{7}
$$
对每个固定 $A$ 成立。附加任意同余限制也不增大这项。

逐项应用有效 Chebotarev 时，在 $Y_j$ 中把 $j$ 先按 $s$ 约化，分裂域不变。所用域由 $\zeta_{svk}$ 和 $Y_j^{1/s}$ 生成，允许再扩张分圆部分。次数至多 $s^2 v k$，可能分歧的素数只来自 $10GHsvk$。若次数为 $d_F$，判别式满足 $\log|D_F|/d_F\ll \log(10GHsvk)+\log d_F$，这由局部不同理想指数上界 $e-1+e v_p(e)$ 得出。清除分歧素数和另外排除的 $p\mid H$ 只需 $O(L+\log(svk))$ 个位置。在第一种范围，项数、权重、域次数均为 $\exp(O_b((\log u)^2))=L^{o(1)}$，累计误差 $\ll Z^{1/2} L^{o(1)}(L+\log Z)$。在第二种范围则可使用 $X^{o(1)}$ 代替 $L^{o(1)}$。这两项都足够，得到 (6)。有限群上用到的巨大分裂域只为计算概率，未把其次数代入有效误差。

## 4. 加回乘法阶条件，选出分母的较小素因数

固定充分小的常数 $\epsilon>0$，令 $\mathcal R$ 为 $L^{40}<p\le X^\epsilon$ 的素数集合。由 (6) 分段求和及分部求和，对每个 $j$，
$$
 \begin{aligned}
 \sum_{\mathcal R}\frac{f_j(p)}p
 &=u-\log u+\log(\epsilon/40)+o(1),\\
 \sum_{\mathcal R}\frac{f_j(p)\log p}p&\le 2\epsilon L,\\
 \sum_{\substack{p\in\mathcal R\\p\equiv1\bmod r}}\frac{f_j(p)}p
 &\ll \frac{u}{r-1}+u^{-58}\qquad(r\le V^5\text{ 素数}).
 \end{aligned} \tag{8}
$$
最后一个估计在对很多 $r$ 求和时需加强加法误差。若 $r>W$，分圆部分可以先加入 $\zeta_r$，所有 $s,v$ 都与 $r$ 互素。此时 (7) 和截断 $s$ 的尾项都有额外因子 $1/(r-1)$，因为只多加一个在 $\zeta_r$ 上平凡的要求。于是对 $W<r\le V^5$，第三行直接为 $O(u/r)$，有效误差的 $L$ 负幂足以吸收。

先估计
$$
 \sum_{\substack{p\in\mathcal R\\ \exists\,t>W\ {\rm prime},\ t\mid I_p}}\frac1p
 \ll \frac{\log u}u+\frac uW. \tag{9}
$$
在每个 $(Z,2Z]$ 上，$t>\log Z$ 的部分用 Hooley 界 (4)，除以 $Z$ 后按 $Z$ 的二进区间求和。对于 $W<t\le\log Z$，$p$ 完全分裂于 $\mathbb Q(\zeta_t,10^{1/t})$。该域的次数 $t(t-1)$，因为 $t>5$ 且 2 在分圆域不分歧。主项再乘至多 $\sum_{t>W}1/(t(t-1))\ll1/W$，有效误差的总和可忽略。

不能直接把 (9) 乘以 $V$。改为均匀平均 $j\bmod S$。固定 $p$，令 $s=s(p)\le V,\ h=(s,I_p)$。在循环群 $\mathbb F_p^\times/(\mathbb F_p^\times)^s$ 中，10 的像有阶 $s/h$，所以
$$
 \mathbf E_j f_j(p)=h\,\mathbf1_{\{Y\in(\mathbb F_p^\times)^h\}}
$$
对 $p\nmid H$ 成立。条件成立时 $p$ 完全分裂于 $\mathbb Q(\zeta_h,10^{1/h},Y^{1/h})$。此域的次数至少为 $\varphi(h)h^2/4$。由 Kummer 理论，只需估计 $(a,c)\bmod h$ 中使 $10^aY^c$ 在 $\mathbb Q(\zeta_h)$ 中为 $h$ 次幂的有序对个数。第 3 节的实共轭论证说明 $|10^aY^c|^{2/h}$ 有理，取 2 与 7 的赋值得 $h\mid2a,\ h\mid2c$。这里 $v_2(Y)=0$。故至多 4 对。

在 (9) 的 $t>\log Z$ 部分，取分界 $h=(\log Z)^{1/2}$。较小的 $h$ 直接乘 Hooley 界，二进区间上得到 $O(\log\log Z/(\log Z)^{3/2})$。较大的 $h$ 用上一段的分裂域估计，该区间的主项至多
$$
 \frac{O(1)}{\log Z}
 \sum_{h>(\log Z)^{1/2}}\frac1{h\varphi(h)}
 \ll \frac{\log\log(3Z)}{(\log Z)^{3/2}}.
$$
两种贡献求和都是 $o(1)$。对 $W<t\le\log Z$，若 $t\le V^3$，用 $s\le V$ 逐个计，$p$ 完全分裂于
$$
 \mathbb Q(\zeta_{st},Y_j^{1/s},10^{1/t}).
$$
在分圆域上两个次数分别至少 $s/2$ 和恰为 $t$。后者因 $t$ 为奇素数且 $10^{1/t}$ 生成的实域不正规，也由实共轭论证得到。二者次数互素，故按 $s,t$ 求和后，每区间的主项至多
$$
 \frac{O(1)}{\log Z}
 \sum_{P^+(s)\le W}\frac1{\varphi(s)}\sum_{t>W}\frac1{t(t-1)}
 \ll \frac{\log W}{W\log Z}.
$$
对 $V^3<t\le\log Z$ 用 (9) 中单个 $t$ 的估计乘 $V$ 即可。上述所有有效误差按 $Z$ 求和为 $o(1)$，因次数和项数均为 $L^{o(1)}(\log Z)^{O(1)}$，$Z\ge L^{40}$。所以
$$
 \mathbf E_j\sum_{p\in\mathcal R}\frac{f_j(p)-g_j(p)}p=o(1). \tag{10}
$$
限制到 $j\equiv1\bmod6$，左边至多扩大 6 倍。下文固定其中损失为 $o(1)$ 的任一 $j$，这可包含全部 $S$ 个类中的 $1/6-o(1)$，由 Markov 不等式可知。

令 $U$ 为从 $\mathcal R$ 选出的不同素数的乘积，空积取 1。有
$$
 \mathcal M_j=\sum_U\frac{g_j(U)}U
 =\prod_{p\in\mathcal R}\left(1+\frac{g_j(p)}p\right)
 \asymp_\epsilon L/u. \tag{11}
$$
这里二次误差至多 $V^2\sum_{p>L^{40}}p^{-2}=o(1)$。以这些权重归一化，就是各素数独立入选，概率为 $g_j(p)/(p+g_j(p))$。我们保留下列三种限制。

1. $U\le X^{1/5}$，$\omega(U)\le10u$。
2. [带权比较](ShiftUniform.md)的区间中至少有 $K$ 个各含 $U$ 的一个素因数。
3. $p\mid U$ 的各个 $t(p)$ 两两互素。

第 1 项由 (8) 和 Markov 不等式至多丢失 $10\epsilon+0.11$ 比例。对第 2 项，全部区间在 $\mathcal R$ 中，每个区间由 (6)、(10) 的逐区间界及所选 $j$ 的总损失，有 $\sum g_j(p)/p=\log 2+o(1)$。不同区间非空是独立事件，概率为 $1/2+o(1)$。区间数 $\asymp u$，$K=o(u)$，由方差估计至多丢失 $o(1)$。这里 (10) 只用到非负损失对一个区间至多为总损失。

对第 3 项，两个不同素数的 $p-1$ 共用一个 $r>W$ 的平均配对数由下式控制，
$$
 \sum_{r>W,\ r\ \mathrm{prime}}
 \left(\sum_{p\in\mathcal R,\ p\equiv1\bmod r}\frac{g_j(p)}p\right)^2
 \ll \frac{u^2}{W}+\frac{u^2}{V^3}. \tag{12}
$$
到 $V^5$ 用 (8) 后的加强式，之后用 $g_j\le V$ 和
$\sum_{p\le X,\ p\equiv1\bmod r}1/p\ll (1+\log\log X)/r$。后者对 $p\le r^2$ 若只按整数计会有多余对数，故从 $p>2r$ 起按 Brun–Titchmarsh 不等式分部求和，$p\le2r$ 直接计。由此仍有 $\gg\mathcal M_j$ 的权重留下。

## 5. 最后一个大素数及小因子筛选

给定第 4 节的 $j$ 及满足第 1 项的 $U$，令
$$
 B=U P,\quad P\in\mathcal J_U=\left(\frac{Gx-10}U,\frac{2Gx-10}U\right],\quad
 l=\frac{UP+10}G,\qquad Z_U=\frac{Gx}U.
$$
此处 $P$ 是待选的大素数。$Z_U\gg X^{4/5}$，$P$ 是 $B$ 唯一的大于 $X^{1/2}$ 的素因数。先把 $l$ 上的素数权换成 $\Lambda_w(l)$。同时施加 $l\in\mathbb Z,\ l\equiv2\bmod3$ 和 (5)，记其示性函数为 $\mathcal B_j(U P)$，非整数 $l$ 上一切求和项均置零。则一致地有
$$
 \sum_{P\in\mathcal J_U,\ P\ {\rm prime}}
 g_j(P)\Lambda_w(l)\mathcal B_j(UP)
 \gg_b \frac{Z_U}{L\log W}. \tag{13}
$$

先用 $f_j$ 作权。第 3 节的群平均告诉我们，单位类上的分布只可能带一个二次条件。先按通常均匀单位计算局部概率。

* 模 $3G$ 规定 $UP\equiv2G-10$，是一个可逆类。2 和 5 因 $UP$ 是单位不必处理。
* 对 $7\le r\le W$，排除 $UP\equiv-10,c_r(j)\bmod r$，最多两个单位类。在 7 处两者重合。对 $W<r\le w$，只排除 $UP\equiv-10$，若 $r\mid U$ 则没有限制。

这些限制的联合概率至少为
$$
 \frac1{\varphi(3G)}\prod_{7\le r\le W,\ r\ {\rm prime}}
 \left(1-\frac2{r-1}\right)
 \prod_{W<r\le w,\ r\ {\rm prime}}
 \left(1-\frac1{r-1}\right)\gg \frac1{\log W\log w}. \tag{14}
$$
若须再限制到二次特征为 1，因 $v_7(Y_j)=-1$，相应基本判别式含素因数 7，特征在模 7 上非平凡。给定其余坐标后，在 7 处每种符号有 3 个单位类，排掉一个仍至少有 2 个。故 (14) 的下界仅改变常数。这一步允许二次域随 $N,j$ 变化。

验证这里可以一次使用所有局部条件。在精确的群平均和实际素数和中，先保留 $s\le V$ 的部分。模 $3G$ 的条件直接加入。其余从 7 到 $w$ 的排除条件用相邻奇偶两阶 Bonferroni 截断，阶数 $h=\lceil 100\log u\rceil$ 附近。完整根数权下，群中每个单位类的质量至多均匀质量的两倍，所以差至多
$$
 \frac{2}{h!}\left(\sum_{7\le r\le w,\ r\ {\rm prime}} \frac2{r-1}\right)^h
 \le u^{-50}
$$
对充分大 $u$ 成立，因和为 $(2+o(1))\log u$。群中保留部分的权重逐点不超过完整权重，故同一估计适用。保留部分与完整部分的总差至多 $O_b(u^{-100})$。

将截断展开的每一项从群转回素数时，还需排除 $p\equiv1\bmod sr$ 的条件以保证 $s(p)=s$。仍按 (7) 截断。此处要把群中这个误差对外层的所有交集求和。固定内层乘积 $v$ 及 $s$ 时，外层位于 $sv$ 上的素数可任意选择，至多付 $2^{\omega(sv)}$ 倍，其他素数的每个交集只有至多两个允许的坏类，逐素数付 $2/(r-1)$。这是利用在 $\mathbb Q(\zeta_{svk},Y_j^{1/s})$ 中指定分圆作用并固定根的加权概率至多 $2/\varphi(svk)$，其中 $k$ 只含新素数。模 $3G$ 的限制在上界中可以忽略。故内层阶数 $h'\asymp\log u$ 时总误差至多
$$
 \ll
 \prod_{7\le r\le w,\ r\ {\rm prime}}\left(1+\frac2{r-1}\right)
 \sum_{P^+(s)\le W}\frac{2^{\omega(s)}}{\varphi(s)}
 \frac{(\sum_{r\le W,\ r\ {\rm prime}} 2/(r-1))^{h'}}{h'!}
 \ll_b u^{-50}.
$$
前两个因子为 $u^{O(1)}$，最后一项比任何固定的 $u$ 负幂都小。实际素数上的相邻截断差也用有效 Chebotarev 转回同一个群估计。这里两层展开后项数、域次数、权重均至多 $\exp(O_b(u(\log u)^4))=X^{o(1)}$，全部有效误差为 $Z_U^{1/2}X^{o(1)}$，区间可切为两段使用第 3 节估计。因此不需对 $w$ 内所有素数的乘积直接应用有效 Chebotarev。

乘以 $\prod_{r\le w} r/(r-1)\asymp\log w$ 即得 $f_j$ 版本的 (13)。改成 $g_j$ 时，按第 4 节的证明，$W<t\le V^3$ 用两个根的域，$V^3<t\le\log Z_U$ 用无权估计乘 $V$，$t>\log Z_U$ 直接用 Hooley 界乘 $V$。总损失
$$
 \ll \frac{Z_U}L(\log w)
 \left(\frac{\log W}{W}+\frac1{V^2}+\frac{V u}L\right)
 =o\left(\frac{Z_U}{L\log W}\right),
$$
因 $\log w=200u(\log u)^3$ 且 $W\ge u^{50}$。至此得到 (13)。

还需要一个配对上界。对素数 $r>W$，
$$
 \sum_{\substack{P\in\mathcal J_U,\ P\ {\rm prime}\\P\equiv1\bmod r}}
 g_j(P)\ \ll\ \frac{Z_U}L\begin{cases}
  1/r,& r\le V^5,\\
  V/r,& V^5<r\le X^\epsilon .
 \end{cases} \tag{15}
$$
前者由 (8) 后的加法误差改进在大素数区间直接得到。后者由 Brun–Titchmarsh 和 $g_j\le V$ 得到。

## 6. 真素数权的替换与去重

现在把 (13) 中的 $\Lambda_w(l)$ 换成 $\Lambda(l)$。不能对每个固定 $U$ 作替换，也不能把 (5) 对全部 $r$ 的限制直接拆成模乘积的特征标和。

取[比较引理](ShiftUniform.md)中的全部区间及 $K,T,w$。对 $K$ 元区间集 $I$，令 $I^-$ 为小于 $\max I$ 而不在 $I$ 中的区间编号。记 $\omega_i(h)$ 为第 $i$ 区间内整除 $h$ 的不同素数个数，设
$$
 \rho_I(h)=\prod_{i\in I}\frac1{1+\omega_i(h)}
             \prod_{i\in I^-}\mathbf1_{\omega_i(h)=0}.
$$
用 $B=b_0h$ 展开，$b_0$ 在每个选中区间各取一个素数相乘，$h=U'P$，其中

* $U'$ 是 $\mathcal R$ 中不同素数之积，$U'\le X^{1/5}$，$\omega(U')\le10u$。
* $P>X^{1/2}$ 为素数。于是 $h$ 内的这种表示唯一。

赋予每一项权重
$$
 g_j(b_0)\cdot\rho_I(h) g_j(U')g_j(P),\qquad U=b_0U'. \tag{16}
$$
这样的权重分成 $K$ 个单独素数函数和一个 $h$ 的函数。所有项都满足 $U\le X^{1/5+o(1)}\le X^{0.21},\ \omega(U)\le11u$。相应的 $P$ 落在第 5 节的 $\mathcal J_U$ 中。第 5 节的证明对 $U\le X^{0.21}$ 一致，同样有 $Z_U\gg X^{0.79}$。

对无平方因子的 $B$，$I$ 必须恰为按顺序最先出现的 $K$ 个非空区间。各区间可选的素数个数是 $1+\omega_i(h)$，因此总权重至多 $g_j(B)$，且若符合第 4 节的三项限制，恰为 $g_j(B)$。这是 [Hughes 的 Lemma 14](https://arxiv.org/pdf/2612.15815#page=7) 的计重方式。若 $B$ 含平方因子，只可能是 $b_0$ 和 $h$ 共用了一个区间素数，该素数大于 $f=\exp(L^{1/10})$。这些 $B$ 在 $O(X)$ 区间内至多 $O(X/f)$ 个。各重复的可选个数仍至多 $1+\omega_i(h)$，所以总权重至多 $V^{12u}$。即使乘以 $O(L)$ 的素数权，仍可忽略。

**比较的误差预算。** $V^{12u}=L^{O_b((\log u)^2)}=L^{o(T)}$，可在 (16) 的各因子上分别除以其上界后用 (U)。区间集选择数至多 $2^{O(u)}=L^{O(1)}$。若把 $B$ 上的一个可逆剩余类用特征标展开，系数绝对值和为 1，且 $B=b_0h$ 的乘积形式保持不变。限制 $l\equiv2\bmod3$ 就是对 $B$ 的一个模 $3G$ 单位类。某个 (5) 失败只指定一个单位类，若 $c_r(j)=0$ 则不可能失败。以下每步即使展开 $L^{O(1)+o(T)}$ 个这样的比较，总误差也至多 $O(X L^{-T/2})$。

**处理 (5)。** 对 $7\le r\le W$ 的坏事件用相邻奇偶两阶 Bonferroni，阶数 $h_1$ 在 $100\log u$ 附近。模数至多 $3G W^{h_1+1}=L^{o(1)}$，展开项数同样为 $L^{o(1)}$，逐项用 (U)。两种截断之间的差只需在 $\Lambda_w$ 下估计。忽略 $l$ 的其他限制，$\Lambda_w\le O(\log w)$。固定 $U$ 后每个坏事件的交集至多规定 $P$ 的一个模 $k$ 单位类，其中 $k$ 是 $h_1$ 个不同的 $r$ 的乘积。

在 $\mathcal J_U$ 中对该类求 $g_j(P)$ 之和，去掉 $s(P)=s$ 中精确赋值的上限，只要求 $s\mid P-1$ 及 $Y_j$ 是 $s$ 次幂。用第 3 节的域次数下界，这给出
$$
 \ll \frac{Z_U}L
 \sum_{P^+(s)\le W}\frac1{\varphi(\operatorname{lcm}(s,k))}
     + Z_U^{1/2}X^{o(1)}
 \ll \frac{Z_U}L\,\frac{C^{\omega(k)}\log W}{\varphi(k)}
     + Z_U^{1/2}X^{o(1)}. \tag{17}
$$
估计有效误差时只用 $s\le V$，扩展到所有 $s$ 只为求主项上界。最后一步把欧拉乘积中 $r\mid k$ 的局部项单列即可，$C$ 为绝对常数。故截断差中的附加因子至多
$$
 O(\log w\log W)
 \frac{(C\sum_{r\le W,\ r\ {\rm prime}}1/(r-1))^{h_1}}{h_1!}
 =o(1/\log W).
$$
有效误差求和时，$Z_U^{1/2}X^{o(1)}=o(Z_U/L^2)$，所有 $U$ 的倒数加权总量由 (11) 控制。这就完成了带 (5) 的替换。

因此 (16) 在 $\mathcal B_j(B)=1$ 下的 $\Lambda(l)$ 加权总和至少为
$$
 \gg_b \frac{X}{L\log W}\mathcal M_j. \tag{18}
$$
这里先在模型中只保留第 4 节的 $U$，由 (13) 及其计重等式得下界，再用上述比较。还未排除的情况是两素因数的 $p-1$ 共同含有大于 $W$ 的素因数。

**排除剩余的冲突。** 若共用的素数 $r$ 满足 $W<r\le L^6$，用并集上界。在每个区间素数、$U'$ 的素因数集合、$P$ 这 $K+2$ 个部分上分别设置计数函数，计 $p\equiv1\bmod r$ 的素因数个数。选两个部分的计数相乘，同一部分则用二项式 $\binom{c}2$。这些都是 (16) 所容许的系数，归一化额外代价至多 $(12u)^2$。所以可再次使用 (U)，即使对 $O(L^6(K+2)^2)$ 项求和，误差仍可忽略。在这个上界中可丢弃 $\mathcal B_j$，模型权直接用 $O(\log w)$。

对于 $r>L^6$，在真素数权上直接用 $O(L)$，不作比较。下面统一给出两种情形的质量界。在无平方因子的项上，可以把 $U$ 的权重放宽到 (11) 的全部乘积。若两个素数都在 $U$ 中，用 (12)。若其中一个是 $P$，先对 $\mathcal J_U$ 用 (15)，然后对含一个指定素因数的 $U$ 求和。令 $M$ 分别为 $W,L^6$，在不计 $\Lambda$ 或 $\Lambda_w$ 时，所有 $r>M$ 的冲突配对总权重至多
$$
 \ll \frac XL\,\mathcal M_j
 \begin{cases}
 u^2/W+u^2/V^3,&M=W,\\
 u^2 V^2/L^6,&M=L^6.
 \end{cases} \tag{19}
$$
确实，$r\le V^5$ 的两种选取分别付 $O(u/r)$ 或 $O(1/r)$，更大的 $r$ 各乘上 $V$，然后平方求和。这里用 (6) 在整个 $\mathcal J_U$ 上给 $\sum_P g_j(P)\ll Z_U/L$。式 (19) 的第一行乘 $\log w$，第二行乘 $L$，均比 (18) 小一个趋于零的因子。含平方因子的项即使乘以 $O(L^6(12u)^2)$ 也已由 $f$ 的节省覆盖。最后 $l$ 是真素数幂但不是素数时只有 $O(\sqrt X L)$ 项，每项至多 $O(L V^{12u})$，同样可略。

于是对每个第 4 节保留的 $j$，用 $\log l\le 2L$ 去掉冯·曼戈尔特权，得到
$$
 \sum_{\substack{x<l\le2x,\ l\ {\rm prime}\\
 B=Gl-10\ {\rm squarefree}\\
 \mathcal B_j(B)=1,\ \text{满足 (4) 的条件}}}g_j(B)
 \gg_b\frac{X\mathcal M_j}{L^2\log W}
 \gg_b\frac X{L u\log u}.
$$
因为 $B\le 2Gx$，按 (4) 除以 $B$，再把所有保留的 $j$ 相加除以 $S$，即得 (1)。

## 7. 从密度到每一段位数的平均值

前述每个被计入的 $j$ 给出模 $S\prod_{p\mid B}t(p)$ 的一个类，模数至多 $SB$。同一个 $B$ 的不同 $j$ 对应的类不相交。由 $\log S\le W\log V=o(L)$，当 $X\le D^{1/4}$ 且 $N$ 充分大时，模数至多 $D^{1/2}$，且 $m\le D^{1/3}$。故 $(D,2D]$ 内实际次数至少为密度乘 $D/2$。这些商的位数由第 2 节比例保证。

同一 $d$ 下，若两前缀给出同一个商，就有
$$
 (A_1 B_2-A_2 B_1)10^{d+1}=B_1-B_2.
$$
因 $|B_1-B_2|<10^{d+1}$，必有 $B_1=B_2$。不同 $N$ 对应的 $l$ 范围也不相交。故平均数至少为常数倍的
$$
 \sum_{\substack{N_1\le N\le(\log_{10}D)/4\\N\equiv1\bmod42}}
 \frac1{N\log N\,\log\log N},
$$
其中 $N_1$ 是只依赖 $b,N_0$ 的充分大常数。这一和增长到无穷，得到 (2)。增长下界仅为四重迭代对数的量级。这里从未对末商的素性分配概率，(2) 也没有给出有效的首个例子。
