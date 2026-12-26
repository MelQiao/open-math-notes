# 对一个指定的整数商，大素因数能小到哪里

对[前缀方程](Progression.md)的整数商，记
$$
 F=A10^n+1=BQ,\qquad A=a(m),\quad B=m-10,\quad n=d+1.
$$
设 $m\ge2$ 固定，$B>10A$，$n$ 只沿给出整数商的下标增长。$\omega(Q)$ 计不同的素因数个数，$p\parallel Q$ 表示 $p\mid Q,\ p^2\nmid Q$。所有 $\log$ 为自然对数。

**对每个下标的结论。** 采用下文写明的数域素理想误差估计后，有
$$
 \omega(Q)\le\frac{\log Q}{\log\log Q+\log\log\log Q-O_m(1)} . \tag{1}
$$
再采用经典 abc 后，对每个充分大的可行 $n$，
$$
 \boxed{\qquad \exists p\parallel Q,\quad p\gg_m n\log n . \qquad} \tag{2}
$$
而且给定任意 $\varepsilon>0$，有常数 $c=c(m,\varepsilon)>0$，使得满足 $p\parallel Q,\ p>c n\log n$ 的素数之积至少为 $Q^{1-\varepsilon}$。

还可允许 $m$ 变化。若某个固定 $K>0$ 使 $m\le n^K$，且
$$
 g(A)=\gcd\big(|v_2(A)-v_5(A)|,\ v_r(A)\ (r\ne 2,5\text{ 为素数})\big)=1 ,
$$
则以上常数与起点只需依赖 $K$ 和所给的 $\varepsilon$。两族中 $g(37)=g(74)=1$。对固定的一般前缀，$g(A)>0$ 已足够，因为 $A$ 不是 10 的幂。另有[几乎所有项的更大下界](LargePart.md)。

## 1. 筛素数本身

令 $a=-A10^n$。如果 $p\mid F$，则 $a\equiv1\bmod p$，特别地，对每个奇素数 $q\mid p-1$，$a$ 都是模 $p$ 的 $q$ 次幂。困难在于 $a$ 随 $n$ 指数增长。但在判断 $q$ 次幂时，可以把 $n$ 换成 $n\bmod q$。以下推导的关键是所得估计不依赖 $n$ 的大小。

取 $z\ge3$，先研究 $z<p\le2z,\ p\nmid10A$ 的素数。对每个 $q\nmid2g(A)$，称下列事件为坏条件
$$
 q\mid p-1,\qquad a\text{ 不是模 }p\text{ 的 }q\text{ 次幂}.
$$
对平方自由的 $b\le z^{1/12}$，$(b,2g(A))=1$，把 $q\mid b$ 的坏条件同时施加，相应的 $\log p$ 之和记为 $W_b$。将要证明
$$
 W_b=\frac{z}{b}
 +O\left(2^{\omega(b)}\sqrt z\log z\,(\log(2Az)+b)\right). \tag{3}
$$

对 $s\mid b$，先要求 $p\equiv1\bmod b$，以及 $a$ 为模 $p$ 的 $s$ 次幂。这相当于在
$$
 E_{b,s}=\mathbb Q(\zeta_b,(-A10^{n\bmod s})^{1/s})
$$
中完全分裂。事实上，剔除的 $p\mid10Ab$ 以外，先由 $p\equiv1\bmod b$ 得到全部 $s$ 次单位根，只要存在一个 $s$ 次方根，多项式就完全分裂。而 $p\mid b$ 在所用区间中不可能。

这个扩张对 $\mathbb Q$ 的次数是 $\varphi(b)s$。对 $q\mid s$，若 $-A10^{n\bmod s}$ 是有理数的 $q$ 次幂，则由赋值立刻得到 $q\mid g(A)$。它也不可能在 $\mathbb Q(\zeta_b)$ 中成为 $q$ 次幂。否则因 $q$ 为奇数，实 $q$ 次方根属于分圆域，所有共轭都为实数，因实根唯一而得到有理根。于是被开方的数在该域非零元素模 $s$ 次幂的商群中的阶为 $s$。这里用到 $s$ 平方自由。由 Kummer 理论，添根的次数恰为 $s$。也可将任一 Galois 自同构按根的比值嵌入 $s$ 次单位根群，若其像的阶 $e<s$，根的 $e$ 次幂已在分圆域中，导致被开方数是某个 $q\mid s/e$ 的 $q$ 次幂。

令 $d_E=[E_{b,s}:\mathbb Q]$。分圆域的判别式绝对值至多为 $b^{\varphi(b)}$，相对判别式整除上述二项式的多项式判别式生成的理想。因 $n\bmod s<s$，得到
$$
 d_E^{-1}\log|\Delta_E|\le\log b+\log s+\log A+s\log10.
$$
这里包括 $s=1$ 的情形。

## 2. 用到的外部输入

对这些数域采用如下带绝对常数的估计
$$
 |\psi_E(x)-x|\ll\sqrt x\log x\ \log(|\Delta_E|x^{d_E})\qquad(x\ge3), \tag{4}
$$
其中 $\psi_E(x)$ 对范数不超过 $x$ 的素理想幂按底下素理想范数的对数加权。这是[Grenié 和 Molteni 的素理想定理误差界](https://sites.unimi.it/molteni/research/papers-pdf/33-molteni-Explicit_versions_of_the_prime_ideal_theorem_for_Dedekind_zeta_functions_under_GRH.pdf#page=3)的弱化形式，前提为相关 Dedekind ζ 函数的扩展黎曼假设。参见[数域的 ERH 声明](https://github.com/openai/math/blob/main/lean/docs/384.md)及[独立检查记录](https://math.uwaterloo.ca/~mrubinst/openai_erh/)。本地未导入或重放这些证明。

由于 $E_{b,s}/\mathbb Q$ 为 Galois 扩张，去掉分歧素数后，剩余次数为 1 等价于完全分裂。在 (4) 中除以 $d_E$，底下的有理素数幂次至少为 2 的全部项至多为 $O(\sqrt z\log z)$，因为有理素数至多为 $\sqrt{2z}$，每个按所有幂次合计至多贡献 $\log(2z)$。分歧素数和特意剔除的素数均整除 $10Ab$，一次项合计为 $O(\log(10Ab))$。因此上节每个 $s$ 的分裂素数权重为
$$
 \frac{z}{s\varphi(b)}+
 O\big(\sqrt z\log z\,(\log(2Az)+b)\big) .
$$
对 $s\mid b$ 加权 $\mu(s)$ 求和，同时成为各 $q\mid s$ 次幂与成为 $s$ 次幂等价。利用 $\sum_{s\mid b}\mu(s)/s=\varphi(b)/b$ 就得到 (3)。

## 3. 素因数的局部数量

先假设 $\log A\le z^{1/12}$。用[分组筛](PrimitiveCount.md#2-一个只占用固定次幂模数的筛法)的上界，筛去所有 $q\le z^{1/(12C)}$ 且 $q\nmid2g(A)$ 的坏条件，其中 $C$ 是该处固定的模数指数。每项的 $b\le z^{1/12}$。按 (3) 将各项换成独立模型，坏条件概率为 $1/q$。由 $2^{\omega(b)}\le b$，合计误差至多为 $O(z^{3/4}\log^2 z)$。于是
$$
 \sum_{\substack{z<p\le2z\\p\mid F}}\log p
 \ll z\prod_{\substack{q\le z^{1/(12C)}\\ q\nmid 2g(A)}}(1-1/q)
 \ll \frac{z}{\log z}\frac{g(A)}{\varphi(g(A))}.
$$
若 $z$ 太小，可增大常数使用平凡上界。二倍区间求和时，对 $p\le\sqrt Z$ 只用平凡上界，故对 $\log A\le Z^{1/25}$，有
$$
 \sum_{\substack{p\le Z\\p\mid F}}\log p\ll
 \frac Z{\log Z}\frac{g(A)}{\varphi(g(A))},\qquad
 \#\{p\le Z:p\mid F\}\ll \frac{Z}{(\log Z)^2}\frac{g(A)}{\varphi(g(A))}. \tag{5}
$$

## 4. 计数与大素因数

取 $Z=n\log n$。对每个不同素因数，先收取 $\log Z$，若 $p<Z$ 则补回差额。有
$$
 \omega(Q)\log Z
 \le \log Q+\sum_{p\mid Q,\ p<Z}\log(Z/p)
 = \log Q+\int_2^Z\#\{p\mid Q:p\le t\}\frac{dt}{t}.
$$
到 $\sqrt Z$ 为止用平凡估计，余下由 (5) 得积分总共为 $O(Z/(\log Z)^2)=O(n/\log n)$。因 $\log Q=n\log10+O(\log n)$ 且 $\log Z=\log n+\log\log n$，得到 (1)。

要得 (2)，额外使用[经典 abc 的外部输入](Radical.md#1-与-abc-的关系)，参见 [Andrew Sutherland 的独立检查记录](https://math.mit.edu/~drew/abc/)。将它用于 $1+A10^n=F$，利用 $\log\operatorname{rad}(10AB)=O(\log n)$，对任意固定的指数增量得
$$
 \log\operatorname{rad}(Q)\ge(1-o(1))\log Q .
$$
故 $\sum_{p\parallel Q}\log p\ge 2\log\operatorname{rad}(Q)-\log Q=(1-o(1))\log Q$。在 (5) 取 $Z=c n\log n$，取 $c>0$ 足够小，使不超过此数的不同素因数总共贡献至多 $(\varepsilon/2)\log Q$。这就给出一次素因数之积的结论，取 $\varepsilon=1/2$ 得 (2)。

这里并未对计入重数的素因数个数声称 (1)。即使 (2) 成立，$Q$ 仍可为若干个大素数的乘积。[HitPowers.lean](HitPowers.lean) 在整数商的定义上证明了第一节的幂剩余条件，允许任意正整数 $s$ 和任意整除商的正整数作模数。以上关于域次数及计数的推导仍为依赖所列输入的纸面证明。
