# 对绝大多数整数商，只出现一次的大素因数占多少

固定[一个可行前缀](Progression.md)和它的一条位数数列，写成
$$
 F_t=1+A10^{D+Ht}=B Q_t,\qquad t\ge0 .
$$
这里 $A=a(m)$，$B=m-10>10A$，$D\ge2$，$H\ge1$，每一项 $Q_t$ 都是整数。令 $d_t=D+Ht-1$，假定 $B\le100A$，因此商有 $d_t$ 位。记 $\omega$ 为不同素因数的个数，$\Omega$ 为计入重数的个数。用自然对数。

## 1. 结论

当 $T\to\infty$ 时，在 $T\le t<2T$ 中，除至多 $O_m(T/\log^3 T)$ 项以外，有
$$
 \boxed{\quad
 \omega(Q_t)\le \left(\tfrac12+o(1)\right)
 \frac{\log Q_t}{\log\log Q_t}.\quad} \tag{1}
$$
这里及下文固定前缀时常数还可依赖所取等差数列。(1) 只需初等估计。若额外采用[经典 abc 输入](Radical.md#1-与-abc-的关系)，则对同样的项可把 $\omega$ 换成 $\Omega$，而且
$$
 \sum_{\substack{p\parallel Q_t,\ p>T^2/(\log T)^4\\
                  \operatorname{ord}_p(10)>T^{4/3}/(\log T)^4}}\log p
 = (1-o(1))\log Q_t . \tag{2}
$$
其中 $p\parallel Q_t$ 表示 $p$ 为只出现一次的素因数。特别地，这些素数的积至少为 $Q_t^{1-o(1)}$。其中每个 $p$ 除了本项以外，连 $A10^j+1$ 在 $0\le j\le T^{4/3}/(\log T)^4$ 内的其他指数都不能命中。

**两族的具体常数。** 对[两素数情形](Phase.md)取该文的 $t$，令 $P_1(Q_t)$ 是只出现一次的最大素因数，没有时取 1。采用同一个 abc 输入，得到
$$
 \boxed{\quad\limsup_{t\to\infty}\frac{P_1(Q_t)}{t^2}
 \ge C_A=\frac{H\log10}{2\delta_A},\qquad
 C_{37}>5173.38,\quad C_{74}>399.67.\quad} \tag{3}
$$
其中 $\delta_A$ 来自[可用素数的占比上界](HitDensity.md)。更具体地，对任意 $0<c<C_A$，满足 $P_1(Q_t)>ct^2$ 的下标下自然密度至少为 $1-\sqrt{c/C_A}$。这些是渐近结论，没有给出首次超过界限的下标。另有[对每个充分大下标的结论](SingleTerm.md)。

## 2. 一个素数最多计一份

只数不同素因数时，连续 $T$ 项里同一个素数 $p$ 出现 $b_p$ 次，就允许其中一次免费。由[重复量的初等证明](Overlap.md)得
$$
 \sum_p\max(b_p-1,0)\log p\ll_m T^{3/2}. \tag{4}
$$
这里只取了每个素数的第一层幂。对 $p\mid F_t$，模 $p$ 时 $-A=10^{-(D+Ht)}$，所以由 $10,-A$ 生成的群阶为 $\operatorname{ord}_p(10)$。在同一文第 2 节的矩形抽屉论证中取底数 $10,-A$，全部满足 $\operatorname{ord}_p(10)\le R$ 的这些素数，不重复时其对数总和为 $O_m(R^{3/2})$。二者乘法独立，因为 $A$ 不是 10 的幂。另由 Chebyshev 界，全部 $p\le Z$ 的对数总和为 $O(Z)$。

把满足 $p\le Z$ 或 $\operatorname{ord}_p(10)\le R$ 的素数称为小或短。在区间内每项各计一次，得
$$
 \sum_{T\le t<2T}\ \sum_{\substack{p\mid Q_t\\p\text{ 小或短}}}\log p
 \ll_m Z+R^{3/2}+T^{3/2}. \tag{5}
$$
取 $Z=T^2/(\log T)^4,\ R=T^{4/3}/(\log T)^4$。除 $O_m(T/\log^3 T)$ 项外，内层和至多为 $T/\log T$。这些项中，小或短的不同素因数有 $o(T/\log T)$ 个。事实上，小于 $\sqrt T$ 的至多有 $\sqrt T$ 个，其余每个提供至少 $(\log T)/2$ 的对数。其他素因数每个提供至少 $\log Z=(2-o(1))\log T$。因 $\log Q_t\asymp_m T$，得到 (1)。

## 3. 何处需要重数的估计

关于外部 abc 输入，见[独立检查记录](https://math.mit.edu/~drew/abc/)。对 $1+A10^{D+Ht}=B Q_t$ 应用经典不等式，如同[一次素因数估计](Radical.md#1-与-abc-的关系)，将指数增量取为任意小的正常数，得
$$
 \sum_{p\parallel Q_t}\log p\ \ge\
 2\log\operatorname{rad}(Q_t)-\log Q_t=(1-o(1))\log Q_t . \tag{6}
$$
扣掉 (5) 指出的部分即得 (2)。若同一素数还整除 $A10^j+1$，则 $\operatorname{ord}_p(10)\mid j-(D+Ht)$。当两个指数都在 $[0,R]$ 且阶大于 $R$ 时，只能是同一个指数。

要证明 $\Omega$ 的版本，还要单独防止少量很小的素数以极高的幂次出现。对 $p<T^{1/4}$，用[旧因子估计第 5 节](OldFactors.md#5-除去门槛)的 $v_p(F_t)\log p\ll_m p\log^2(2t)$，这些素数连重数一起至多贡献 $O_m(T^{1/2}\log^2 T)=o(T/\log T)$ 个。其余 $p\ge T^{1/4}$ 的额外幂次至多有
$$
 \frac{4}{\log T}\big(\log Q_t-\log\operatorname{rad}(Q_t)\big)
 =o(T/\log T)
$$
个。这证明了所说的替换。

## 4. 两个下密度

对 $1\le t\le T$ 取坏下标集 $\mathcal B=\{t:P_1(Q_t)\le ct^2\}$。其中一次素因数都不超过 $cT^2$。由 (4) 及[占比上界](HitDensity.md)，同一个素数只保留一次，再付出重复量，有
$$
 \sum_{t\in\mathcal B}\sum_{p\parallel Q_t}\log p
 \le (\delta_A c+o(1))T^2 .
$$
而由 (6) 及 $\log Q_t=(H\log10)t+O_m(1)$，左侧至少为
$$
 (H\log10)\sum_{t\in\mathcal B}t-o(T^2)
 \ \ge\ \frac{H\log10}{2}|\mathcal B|^2-o(T^2).
$$
因此 $|\mathcal B|/T\le\sqrt{c/C_A}+o(1)$，得到下密度界及 (3)。这里用的是对所有可用素数的上界，无需知道它们是否达到该密度。

## 5. 同时控制最小素因数和不同素因数个数

允许前缀变化。再使用[正幂筛选](PowerSieve.md)的 Hughes、Hooley 两项输入。对任意固定的 $0<\varepsilon<1/3$，存在 $\lambda>0$，使得对充分大的 $X=10^N$，至少
$$
 X(\log X)^{-2+9/(100\log10)-o(1)}
$$
个不同的 $m$ 各有一个可行 $d$，满足该文的前缀条件，且
$$
 \begin{gathered}
 X\le d\le X^{O_\varepsilon(1)},\qquad
 p\mid Q_d,\ p\text{ 为素数}\quad\Longrightarrow\quad p>d^\lambda,\\
 \omega(Q_d)\le(\tfrac12+\varepsilon)\frac{\log Q_d}{\log\log Q_d}.
 \end{gathered} \tag{7}
$$
这里 $d$ 是位数，$Q_d=(A10^{d+1}+1)/(m-10)$。采用同一 abc 输入后，(7) 中又可以换成 $\Omega$，并且
$$
 \sum_{\substack{p\parallel Q_d,\ p>d^{2-\varepsilon}\\
                  \operatorname{ord}_p(10)>d^{4/3-\varepsilon}}}
 \log p=(1-o(1))\log Q_d . \tag{8}
$$
(7) 的结论不要求素理想误差估计超出[正幂筛选](PowerSieve.md)所用的范围。

**证明。** 沿用该文的符号 $L=\log X,\ \eta,\ \nu,\ \mathcal M$，取 $a>1$ 为充分大的固定数。只把 $T=\lfloor X^{1/4}\rfloor$ 换为 $T=\lfloor X^a\rfloor$，并把下标区间换成 $T\le t<2T$。该文第 3 节中转为完整周期的尾段误差随 $T$ 增大而下降，第 5 节中单个同余类频率的上界对任意起点有效，其余部分无须改动。因此仍有该文 (17) 的下界 $\gg T\nu\mathcal M$，且各个前缀的通过项数上界仍为 $T(2\nu+e_{1,0})$。对这些点有
$$
 d=r+(P-1)t\asymp XT,\qquad P=m-10,\qquad p\mid Q_d\ \Longrightarrow\ p>X^\eta
$$
（最后仅指素因数）。取 $\lambda=\eta/(2+2a)$ 即足够。

设 $D_*=XT$，现在取 $Z=D_*T/L^8,\ R=(D_*T)^{2/3}/L^8$。对每个前缀把 (5) 右侧改为
$$
 O(Z+L R^{3/2}+X T^{3/2})\ll_a D_*T/L^8.
$$
这里给出常数的一致性。对 $10,-A$ 使用抽屉原理时，每个差的对数为 $O(\sqrt R\log(10A))=O(L\sqrt R)$，差的个数为 $O(R)$。对重复量，两个底数是 $10^{P-1},-A10^{r+1}$，对数大小均为 $O(X)$，所以[重复量证明](Overlap.md)每一组的上界只多出 $O(X)$ 倍。

每个前缀至多有 $O_a(T/L^7)$ 项的小或短素因数对数和大于 $D_*/L$。即使按 $2X$ 个前缀相加，至多损失 $O_a(XT/L^7)=o(T\nu\mathcal M)$ 项。按[正幂筛选第 9 节](PowerSieve.md#9-合并及参数次序)使用每个前缀的上界，剩下的点仍涉及 $\gg\mathcal M$ 个前缀。

现在 $\log Z/\log d\to(1+2a)/(1+a)$，$\log R/\log d\to 2(1+2a)/(3(1+a))$。取 $a$ 足够大，使两者的极限分别严格超过 $2-\varepsilon$ 和 $4/3-\varepsilon$，并使 $(1+a)/(1+2a)<1/2+\varepsilon$。由于已经保证所有素因数都超过 $X^\eta$，小或短部分至多有 $O(D_*/L^2)$ 个不同素因数。其余每个至少提供 $\log Z$ 的对数，即得 (7)。在 abc 输入下，(6) 的推导对 $\log(10AB)=O(L)=o(D_*)$ 一致有效，额外幂次的总数至多为 $o(D_*)/(\eta L)$。这就得到 $\Omega$ 版本及 (8)。

[HitPowers.lean](HitPowers.lean) 使用原定义证明了从商到分子的整除条件和大阶素数不能在短区间重复出现。估计仍为纸面证明。即使最小素因数有下界，同时绝大部分对数都来自只出现一次的大素因数，依然没有排除两个大素数相乘的情形。$(\log Q)/\log\log Q$ 与证明素数所需的 $\Omega(Q)=1$ 仍差得很远。
