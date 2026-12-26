# 有多少个前缀能启动一整族整数商

把 $m\ge2$ 的素因数及指数按原题拼成 $A=a(m)$，写 $P=m-10$。当
$$
 10A<P\le100A,\qquad P\mid A10^{d+1}+1
$$
时，整数 $Q_d=(A10^{d+1}+1)/P$ 有 $d$ 位。若 $Q_d$ 为素数且大于 $m$ 的所有素因数，$m Q_d$ 就是不动点。

这次先构造 **$P$ 为素数且 10 是模 $P$ 的原根** 的前缀。这样无论编码 $A$ 的具体数值如何，只要比例合格，可行的 $d$ 必定存在，且恰占模 $P-1$ 的一个剩余类。若让某个给定的整数 $T$ 整除 $A$，所有这些 $Q_d$ 还都与 $T$ 互素。

**计数结论及其前提。** 本文把第 1 节列明的两个外部结果作为输入。取任意固定的 $T\ge1$，$(T,10)=1$。令 $X=10^N$，$L=\log X$，记
$$
 \mathcal P_T(X)=\{X<P\le2X:\ P\text{ 为素数},\ m=P+10,\ A=a(m),\
  10A<P\le100A,\ \operatorname{ord}_P(10)=P-1,\ T\mid A\}.
$$
则当整数 $N\to\infty$ 时，
$$
 \boxed{\quad|\mathcal P_T(X)|=X(\log X)^{-2+\delta+o(1)},\qquad
 \delta=\frac{9}{100\log 10}=0.0390865\ldots .\quad} \tag{1}
$$
这里及下文除 $\ell$ 和特别标出的十进对数以外，均用自然对数。上界不需要两个外部输入，甚至允许完全去掉乘法阶和 $T$ 的限制。下界还有一个一致版本。存在绝对常数 $\tau>0$，使得对 $T\le L^\tau,\ (T,10)=1$，
$$
 |\mathcal P_T(X)|\ \ge\ \frac X{T^2}L^{-2+\delta-o(1)} . \tag{2}
$$

**为什么关心这个数量。** 先写下任意一张有限的素数表。令 $T$ 是表中除 2 和 5 外全部素数的乘积。根据 (1)，有无穷多个不同的前缀，每个都给出一整条无穷等差数列的可行位数，且每个整数商都避开整张表。由 (2)，甚至可以同时避开所有不超过 $c\log\log X$ 的素数，其中 $c>0$ 是绝对常数。取 $0<c<\tau/2$ 即可，因素数定理给出 $\prod_{p\le y}p=\exp((1+o(1))y)$。下文取的 $\tau$ 小于 $\delta/4$。

**与原题的距离。** 这里得到的是许多条有整数商的数列。商仍可能是两个或更多大素数的乘积。给每个前缀单独设计一张有限因子表，也不在上述排除范围内。[PrimitivePrefix.lean](PrimitivePrefix.lean) 只证明给定满足要求的前缀后，位数、互素及形成不动点的推论。下面的解析数论证明没有在本地形式化。

## 1. 用到的两个外部结果

**第一个输入是带权素数比较。** 采用 [Scott D. Hughes 的预印本 Theorem 12](https://arxiv.org/pdf/2612.15815#page=5) 的第二个估计，取平移 10。以下写清使用范围。令
$$
 \Lambda_w(n)=\prod_{p\le w}\frac p{p-1}\,\mathbf 1_{(n,\prod_{p\le w}p)=1}
$$
（乘积中的下标均为素数），$\Lambda$ 是冯·曼戈尔特函数。给定任意固定 $D>0$，存在固定的正整数 $K$ 及常数 $B>1$。取 $w=L^B$，按[该文第 2 节](https://arxiv.org/pdf/2612.15815#page=7)取 $c=2,\ \vartheta=1/4,\ \kappa=1/10$，选择前 $K$ 个区间
$$
 z_i=16^{i-1}L^{1/10},\qquad e^{z_i}<p_i\le e^{2z_i}.
$$
对充分大的 $X$，$2z_K\le L^{1/4}$。令 $b=\prod p_i$，$\xi(b)=\prod \xi_i(p_i)$，每个 $\xi_i$ 为任意绝对值至多 1 的函数。对任意 $|\gamma(h)|\le1$，有
$$
 \left|\sum_{X<bh-10\le2X}
    \xi(b)\gamma(h)\big(\Lambda(bh-10)-\Lambda_w(bh-10)\big)\right|
       \ll_D X L^{-D}. \tag{3}
$$
这里 $h$ 在正整数中取值。原估计是在 $h$ 上对内层和的绝对值求和，所以允许本式中的 $\gamma$。可增大 $B$ 使之为整数。作者在[第 6 至 7 页](https://arxiv.org/pdf/2612.15815#page=6)说明了[外部 Lean 项目](https://github.com/scottdhughes/chowla-shifted-primes-lean)采用的文献假设。本页按论文的明确陈述使用 (3)，未独立核验该外部项目。

**第二个输入是 Hooley 方法中的大素数误差界。** 用下列形式即可。
$$
 \#\{X<P\le2X:\ P\text{ 为素数},\
   (P-1)/\operatorname{ord}_P(10)\text{ 有素因数 }>L\}
  \ll X L^{-2}\log L. \tag{4}
$$
为避免把“10 是原根的素数有正密度”误用到很稀疏的子集，下面只在最后一步扣除 (4) 中的全部素数。

这里给出所需前提和标准推导。对于素数 $q>L$，令 $K_q=\mathbb Q(\zeta_q,10^{1/q})$。采用这些数域的戴德金 ζ 函数的扩展黎曼假设。可对照 [OpenAI 的数域陈述与证明入口](https://github.com/openai/math/blob/main/lean/docs/384.md)和 [Michael Rubinstein 的独立复核报告](https://math.uwaterloo.ca/~mrubinst/openai_erh/)。本地没有重放这套外部证明。以下推导也可只以前述 (4) 为输入。

* $q\mid(P-1)/\operatorname{ord}_P(10)$ 等价于 $P$ 在 $K_q$ 中完全分裂，因为这要求 $q\mid P-1$ 且 10 为模 $P$ 的 $q$ 次幂。$[K_q:\mathbb Q]=q(q-1)$，由 2 在 $\mathbb Q(\zeta_q)$ 中不分歧及 $x^q-10$ 在 2 上方的艾森斯坦判别法可见。
* 用 [Moree 综述第 6 节](https://arxiv.org/pdf/math/0412262#page=10)中 Hooley 的估计 (11)。综述在这一节取底数 2，换用固定底数 10 后，完全分裂素数计数的上界仍为 $O(X/(q(q-1)L)+\sqrt X\log^2(qX))$。确实，[Grenié 与 Molteni 的素理想估计](https://sites.unimi.it/molteni/research/papers-pdf/33-molteni-Explicit_versions_of_the_prime_ideal_theorem_for_Dedekind_zeta_functions_under_GRH.pdf#page=1)在扩展黎曼假设下给出误差 $O(\sqrt X\log X\log(|\Delta_{K_q}|X^{[K_q:\mathbb Q]}))$ 的加权估计，每个完全分裂的 $P$ 贡献 $[K_q:\mathbb Q]\log P$。用 $\mathbb Q(\zeta_q)$ 的判别式及 $x^q-10$ 的相对判别式上界得 $\log|\Delta_{K_q}|\ll[K_q:\mathbb Q]\log(10q)$。对 $L<q\le\sqrt X/L^5$ 求和，合计 $O(X/L^2)$。
* 在 $\sqrt X/L^5<q\le\sqrt X L^2$ 只用 $P\equiv1\bmod q$。Brun–Titchmarsh 不等式和素数倒数和估计给出 $O(XL^{-2}\log L)$。更大的 $q$ 迫使乘法阶至多 $2\sqrt X/L^2$，故 $P$ 整除 $\prod_{j\le 2\sqrt X/L^2}(10^j-1)$。整个乘积的对数是 $O(X/L^4)$。这就得到 (4)。

其余素数分布只用素数定理、Mertens 估计和[Siegel–Walfisz 定理](https://mathworld.wolfram.com/Siegel-WalfiszTheorem.html)。后者在模数至多是对数的固定次幂时，对任意给定的固定次数给出对数幂节省。

## 2. 一个只占用固定次幂模数的筛法

下面写出筛法，特别是为保证 (3) 的参数次序，先把需要的模数上界固定下来。

把 $7\le p\le y$ 的素数按
$$
 y^{2^{-j-1}}<p\le y^{2^{-j}},\qquad j=0,1,\ldots
$$
分组。每个素数有一个取值在 $[0,1]$ 的坏条件 $x_p$，例如某个同余式的指示函数。要估计 $I=\prod(1-x_p)$。在一组内写 $S_r$ 为所有 $r$ 个不同 $x_p$ 的乘积之和，$S_0=1$。取 $k_j=2k+2j$，$k$ 是一个足够大的固定整数。令
$$
 U_j=\sum_{r=0}^{k_j}(-1)^r S_r,\qquad D_j=S_{k_j+1}.
$$
Bonferroni 不等式给出 $0\le I_j\le U_j,\ U_j-I_j\le D_j$，其中 $I_j$ 是该组的真实乘积。对分数权重可将各 $x_p$ 视为独立事件的概率。依次相乘得
$$
 U=\prod U_j,\quad E=\sum_jD_j\prod_{i\ne j}U_i,\qquad
 0\le I\le U,\quad 0\le U-I\le E. \tag{5}
$$
若 $x_p$ 是 $p\mid n$ 的指示函数，则 $U-E=\sum_{t\mid n}\lambda_t$，$|\lambda_t|\le1$。各项对应素数乘积至多为
$$
 y^C,\qquad C=\sum_{j\ge0}(2k+2j+1)2^{-j}.
$$
确实，$U$ 中每组取不超过 $k_j$ 个条件，$E$ 中恰有一组多取一个。每个素数集只出现一次。这里也允许只使用部分素数。

**平均误差。** 我们用到的模型在不同素数处独立，每个素数的坏条件均值至多 $2/(p-1)$。一组均值的总和有绝对上界 $C_0$，因为该组上端点是下端点的平方。该组全部通过的概率至少为某个绝对常数 $c_0>0$，并且 $\mathbf E D_j\le C_0^{k_j+1}/(k_j+1)!$。因此取 $k$ 足够大时，
$$
 \mathbf E U\le 2\mathbf E I,\qquad \mathbf E E\le\tfrac14\mathbf E I.
$$
例如先把所有组的相对误差界之和压到 $1/16$ 以下，再用 $\prod(1+\epsilon_j)\le\exp(\sum\epsilon_j)$ 即可。

还需对两种不同的条件同时筛，分别用下标 0 和 1 标明。条件在同一素数处互斥，例如分别禁止 $p\mid m-10$ 和 $p\mid m-11$，两者发生的概率各不超过 $1/(p-1)$。令两者在重叠范围内使用相同分组。逐点有
$$
 (U_1-E_1)I_0\ \ge\ U_1U_0-E_1U_0-U_1E_0. \tag{6}
$$
右边在模型中的期望至少为 $\tfrac12\mathbf E(I_1 I_0)$。详细地，在同一组内，若分别选 $r,s$ 个不同素数的坏条件，重叠素数的贡献为零，其余按独立性相乘，故 $\mathbf E(S_{1,r} S_{0,s})\le C_0^{r+s}/(r!s!)$。由此
$$
 \mathbf E(D_{1,j}U_{0,j}+D_{0,j}U_{1,j})
 \le 2e^{C_0} C_0^{k_j+1}/(k_j+1)! .
$$
该组 $\mathbf E(I_{1,j}I_{0,j})\ge c_0$。用此组误差除以 $c_0$，取 $k$ 使所有相对误差界之和小于 $1/16$。对各组利用独立性相乘，$\mathbf E(U_1U_0)$ 介于真实均值与其 $e^{1/16}$ 倍之间，两个扣除项合计不超过 $\mathbf E(U_1U_0)/16$。若条件 0 在 $y<p\le w$ 还有额外一段，则按 $w$ 从头分组，把下端截断在 $y$。加上这第二套分组的误差后仍能取同一个足够大的 $k$。**只涉及条件 1 的权重 $\lambda_t$ 支持在 $t\le y^C$，与 $w$ 无关。**

## 3. 为什么指数里会多出 $\delta$

对素数 $p$ 定义
$$
 f(p)=p/10^{\ell(p)+1},\qquad
 W(v)=v/10^{\ell(a(v))}\quad(v\ge2),\qquad W(1)=1 .
$$
$W$ 在互素整数上可乘，平方自由的 $v$ 有 $W(v)=\prod_{p\mid v}f(p)$。素数定理给出
$$
 \sum_{p\le z}\frac{f(p)}p=\delta\log\log z+O(1). \tag{7}
$$
这是因为每个完整的十进制区间 $[10^{j-1},10^j)$ 的贡献是
$$
 \frac{\pi(10^j)-\pi(10^{j-1})}{10^{j+1}}
 =\frac9{100j\log 10}+O(j^{-2}),
$$
最后的不完整区间只贡献有界量。

**上界。** 将 $m=br$ 唯一分解为全部重复素因数幂的乘积 $b$ 及其余的平方自由部分 $r$。$b$ 是强数，可写成 $u^2v^3$，故 $\#\{b\le z\}\ll\sqrt z$。对 $b>L^{10}$，由 $\sum_{b>L^{10}}1/b\ll L^{-5}$，这样的 $m$ 总共 $O(X L^{-5})$ 个。

以下设 $b\le L^{10}$。若 $P>10A$，则 $W(b)W(r)=W(m)>1$。所以计数时可对每个合格的 $m$ 赋予权重 $W(b)W(r)$ 作上界。取 $z=X^{1/(10C)}$，用第 2 节筛 $r\le3X/b$。$7\le p\le z$ 处坏条件为
$$
 x_p=(1-f(p))\mathbf1_{p\mid r}+\mathbf1_{p\mid br-10}.
$$
两项互斥。$br-10=P>X$ 时，$\prod(1-x_p)\ge W(r)$。去掉 $r$ 的平方自由、互素和其余条件，在模 $p$ 的均匀模型下，坏条件均值为 $(1-f(p)+\mathbf1_{p\nmid b})/p$。把 (5) 的上界展开，按中国剩余定理计数，每个剩余类的误差至多为 1。所有涉及的模数 $d\le z^C$，各有至多 $2^{\omega(d)}\le d$ 项，故误差至多 $O(X^{1/5})$。所以每个 $b$ 对应的 $r$ 的加权和至多为
$$
 O\left(\frac Xb
 \prod_{7\le p\le z}\left(1-\frac{1-f(p)+\mathbf1_{p\nmid b}}p\right)
 +X^{1/5}\right)
 \ \ll\ \frac Xb L^{-2+\delta+o(1)}+X^{1/5}.
$$
最后一步由 (7) 和 Mertens 估计，略去 $p\mid b$ 对第二个条件的限制只损失 $\exp(O(\sum_{p\le L^{10}}1/p))=L^{o(1)}$。

余下的重复部分贡献至多
$$
 \sum_{b\le L^{10}}\frac{W(b)}b
 \le\prod_{p\le L^{10}}\left(1+\sum_{2\le e\le10\log_2 L}
       10^{-\ell(p)-\ell(e)}\right)
 \le\exp(O((\log\log L)^2))=L^{o(1)} .
$$
这里左边只对强数和 1 求和。误差项用 $W(b)\le b$ 足够。得到所需上界，且没有用到原根或任何素数比较定理。

## 4. 把编码的位数调到正确位置

按第 2 节先固定 $C$，在 (3) 中取 $D>2C+20$，由此固定 $K,B$。随后才选
$$
 0<\tau<\min\{\delta/4,1/(4K+4)\}.
$$
以下 $T\le L^\tau,\ (T,10)=1$。在第 1 节所选的 $K$ 个区间内分别取一个素数 $p_i$，要求
$$
 0.04\le f(p_i)\le0.04(1+0.01/K).
$$
仍记 $b=\prod p_i$。每一个区间的可选素数倒数之和均有正的常数下界。确实，在每个完整十进制区间中，要求素数位于固定正比例的子区间内，素数定理给出的倒数之和为 $\gg_K1/j$，其中 $j$ 是位数。对从约 $z_i/\log 10$ 到约 $2z_i/\log 10$ 的 $j$ 求和即可。因此
$$
 \sum_b 1/b\gg_K 1 .
$$

再令 $\mathcal R$ 为下列范围内的素数，整个标记区间连同中间的空隙均去掉。
$$
 L^{B+2}<p\le \exp(L/(\log L)^2),\qquad
 p\notin[e^{z_1},e^{2z_K}].
$$
$R$ 取其中至多 $\lfloor\log L\rfloor$ 个不同素数的乘积，允许 1。按 (7)，
$$
 \sum_R\frac{W(R)}R=L^{\delta+o(1)}. \tag{8}
$$
具体地，去掉整段 $[e^{z_1},e^{2z_K}]$ 只损失 $O_K(1)$ 的素数加权倒数和，另外两端的截断损失 $O_B(\log\log L)$。先不限因子个数，取 $\prod_{p\in\mathcal R}(1+f(p)/p)$ 得到右边。超过 $\log L$ 个因子的部分至多为 $2^{-\log L}\prod_{p\in\mathcal R}(1+2f(p)/p)=L^{2\delta-\log 2+o(1)}$，比主项小。

另选一个素数 $v$，使
$$
 \exp(L/(2\log L))<v\le\exp(L/\log L),\qquad
 0.04\le f(v)\le0.044 .
$$
它超过 $bR$ 的每个素因数。最后让 $l$ 是一个大素数。构造
$$
 m=3^u R b v l,\qquad X<m-10\le2X .
$$
**只用 $R$ 确定 $u$。** 选最小正整数 $u$ 使得
$$
 3^u W(R)\,0.04^{K+1}\,10^{-3-\ell(u)}\ge2.2.
$$
这个量从 $u=1$ 时的小值出发趋于无穷，每步至多乘 3，所以第一次达到时小于 6.6。$W(R)\ge0.01^{\log L}$，故 $u\ll_K\log L$。由 $10^{\ell(u)}\le10u$ 得到
$$
 \frac1{3^u}\gg_K W(R)/\log L . \tag{9}
$$
对所有选定的 $b,v$，有
$$
 2.2\le I:=3^u W(R b v)10^{-3-\ell(u)}<8
$$
因为 $1.1(1+0.01/K)^K<1.2$。记 $J=\sum_{p\mid R b v}(\ell(p)+1)$，$j=N-3-\ell(u)-J$。显然 $3^u R b v=X^{o(1)}$，$J=o(N)$，$l=X^{1-o(1)}$，因而 $l$ 必为最大素因数。由
$$
 l/10^j=(m/X)/I
$$
得 $0.1<l/10^j<1$，即 $\ell(l)=j$。这样编码的总位数严格等于
$$
 \ell(A)=1+\ell(u)+J+j+1=N-1 .
$$
首位是 3，故 $0.03 X\le A<0.04 X$，确定满足 $10A<m-10\le100A$。这里没有对合格比例使用随机假设。

## 5. 先指定编码要避开的因子

固定 $b,R$ 以及 $v$ 的位数 $i$。$l$ 的位数 $j$ 已由上式确定。设 $C_1=a(3^u R b),\ G=3^u R b$，则
$$
 A=C_1\,10^{i+1+j+1}+(10v+1)10^{j+1}+10l+1,\qquad m=G v l .
$$
要使 $T\mid A$，只需让 $l\equiv\alpha v+\beta\bmod T$，其中 $\alpha$ 是模 $T$ 的单位。可以同时选择 $v,l$ 的单位剩余类，使得
$$
 (m-10,T)=(m-11,T)=1 .
$$
具体地，对每个 $p\mid T,\ p\ge7$，模 $p$ 排除 $v=0$、$\alpha v+\beta=0$ 及 $Gv(\alpha v+\beta)\in\{10,11\}$。共至多 $1+1+2+2=6$ 个坏值，因 $p\nmid G\alpha$。对 $p=3$，$3\mid G$，只需避开前两个坏值。把所选 $v$ 的类任意提升到相应素数幂，按一次式取 $l$ 的类，再用中国剩余定理。每次按固定规则取一对类即可。$T=1$ 时省略这一步。另要求
$$
 m\equiv17\bmod40,
$$
这只需在知道 $v$ 后给 $l$ 指定一个模 40 的单位剩余类。

在每个完整的 $v$ 的十进制区间内，用 Siegel–Walfisz 定理计入对应的模 $T$ 限制，再对位数求和，均匀得到
$$
 \sum_{v\ \text{合格}}1/v\gg1/\varphi(T). \tag{10}
$$
确实，$T\le L^\tau$ 仅为 $\log v$ 的固定次幂以内，区间端点的比为固定常数，且这里只要求每个位数中至少一个单位剩余类。

**检查 (3) 的可分离性。** 不能对每个 $b$ 单独指定不同的 $h$ 集合后直接使用 (3)。将每个 $p_i$ 按其模 $40T$ 的值以及 $\ell(p_i)\bmod\operatorname{ord}_T(10)$ 分类。$T=1$ 时把后一个模数改为 1。共有至多 $(40T^2)^K\ll_K L$ 种组合，各自的指示函数是 $K$ 个单素数函数的乘积。同一类中 $b\bmod 40T$ 固定，且编码 $a(b)\bmod T$、编码长度模 $\operatorname{ord}_T(10)$ 固定。$R$ 的素因数均在整段标记区间外侧，故对任一 $R$，编码 $C_1\bmod T$ 和 $j\bmod\operatorname{ord}_T(10)$ 也由这一类及 $R,i$ 确定。

因此对同一类，$h=3^u R v l$ 的条件只依赖 $h$ 本身。可以显式要求 $l>X^{3/4}$，其余素因数的大小区间均与之分离。$l$ 的实际长度由 $X<bh-10\le2X$ 自动保证。由唯一分解，每个 $m$ 在所有和式中至多出现一次。

## 6. 筛掉 $P-1$ 的小奇素因数，且保持素数计数

令 $y=L$。对于 $7\le p\le y,\ p\nmid T$ 考虑条件 1，即 $p\mid m-11$。对 $7\le p\le w,\ p\nmid T$ 考虑条件 0，即 $p\mid m-10$。在两者共同范围内按 $y$ 分组，额外部分按 $w$ 分组，如第 2 节。$p=3$ 时 $3\mid m$，两个坏条件都不成立。$m\equiv17\bmod40$ 确保 $2,5\nmid m-10$ 且 $5\nmid m-11$。$T$ 的素因数由第 5 节处理。

在上面选好的 $(b,h)$ 上求和，令 $P=bh-10$。先由 (5) 得
$$
 \sum\Lambda(P) I_1 \ \ge\ \sum\Lambda(P)(U_1-E_1).
$$
用 (3) 可将右边的 $\Lambda$ 换成 $\Lambda_w$，总误差为 $O(X L^{-10})$。理由如下。每个 $\lambda_t$ 对应 $t\mid bh-11,\ t\le L^C$。若 $11\mid t$ 则该项不可能出现，因为 $11\nmid m$。其余 $t$ 与 $bh$ 互素。把 $b$ 按模 $t$ 的单位类分开，则 $h$ 只需取相应的单位类。在 (3) 中用模 $t$ 的狄利克雷特征正交性把 $b$ 的类指示函数表示成特征的线性组合，系数绝对值之和为 1。每个特征可在 $K$ 个区间上相乘，所以仍符合 (3)。结合第 5 节的分类，总误差
$$
 \ll X L^{-D}\cdot L \sum_{t\le L^C} t\ll X L^{-10}.
$$
这一步先固定了 $C$ 再取 $D$，没有用到依赖 $D$ 的 $B$ 来选择 $D$。

**计算筛后的主项。** 固定 $b,R,v$，令 $H=3^u R b v$。$l$ 遍历区间
$$
 ((X+10)/H,(2X+10)/H]
$$
内某一模 $40T$ 单位类中的素数。对 $7\le p\le w,\ p\nmid T$，有 $p\nmid H$。把 $l$ 看成在各模 $p$ 的单位类上独立均匀的变量。条件 0 的概率为 $1/(p-1)$，条件 1 的概率至多为 $1/(p-1)$，两个条件在同一素数处互斥。模 11 时条件 1 的概率为零。

现在 $\Lambda_w(P)=I_0\prod_{p\le w}(1-1/p)^{-1}$。为避免对带负号的权重错误地逐项取下界，先用 (6) 将 $I_0(U_1-E_1)$ 整体从下方估计。将 (6) 右边展开后，每个非零项只要求 $l$ 落在一个单位类中，模数至多为
$$
 40T\cdot y^{2C} w^C ,
$$
项数也至多为 $L$ 的某个固定次幂。确实，两份 $y$ 范围的权重各自至多使用 $y^C$ 的素数乘积，$w$ 范围再贡献 $w^C$，有重叠的互斥条件视为零。每个乘积中标记特殊组的选择至多再带来 $O(\log\log w)$ 倍。因 $\log(X/H)\sim L$，Siegel–Walfisz 定理对每一项给出相应的模型均值乘以
$$
 \frac{1}{\varphi(40T)}
   \int_{(X+10)/H}^{(2X+10)/H}\frac{dt}{\log t}
 \asymp \frac{X}{H L\varphi(T)}
$$
以及可任意节省固定对数幂的绝对误差 $O_F(X/(H L^F))$。$F$ 可在所有其他参数固定后选择，故误差在求和后仍可忽略。

由 (6) 的期望界、Mertens 估计和 $w=L^B$，
$$
 \prod_{p\le w}(1-1/p)^{-1}\cdot\mathbf E(I_1 I_0)
 \ \gg\
 \log w\prod_{7\le p\le y}\left(1-\frac2{p-1}\right)
          \prod_{y<p\le w}\left(1-\frac1{p-1}\right)
 \ \gg\ \frac1{\log L}.
$$
第一步补回被省略的素数只会减小右边的乘积。由此对每一组固定 $b,R,v$，模型主项至少为常数乘 $X/(HL\varphi(T)\log L)$。再用 (8)、(9)、(10) 以及 $\sum_b1/b\gg_K1$ 得
$$
 \sum\Lambda(P) I_1
 \gg \frac{X}{L\varphi(T)^2(\log L)^2}\sum_R\frac{W(R)}R
 \ge \frac X{T^2}L^{-1+\delta-o(1)} .
$$
没有被重复计算的 $P$。去掉全部真素数幂的贡献 $O(\sqrt X L^2)$ 并除以 $\log(2X)$，得到至少
$$
 \frac X{T^2} L^{-2+\delta-o(1)} \tag{11}
$$
个不同的素数 $P$。这些素数已经满足长度比例及 $T\mid A$，且 $P-1$ 不含不超过 $L$ 的奇素因数。

## 7. 原根条件与结论

$P\equiv7\bmod40$，故由二次互反律 $(10/P)=(2/P)(5/P)=-1$。这排除子群指数 $(P-1)/\operatorname{ord}_P(10)$ 为偶数的情形。若 10 仍不是原根，该指数必有大于 $L$ 的素因数。由 (4)，这样的 $P$ 至多 $O(XL^{-2}\log L)$ 个。由于 $T\le L^\tau$ 且 $2\tau<\delta$，这比 (11) 是低阶项。扣除后即得 (2)，固定 $T$ 并和第 3 节的上界合并便得 (1)。

对每个留下的 $P$，模 $P$ 的 $10A$ 是单位，故存在 $r,\ 1\le r\le P-1$，使
$$
 10^r\equiv -(10A)^{-1}\pmod P.
$$
全部可行的正位数恰为 $d=r+t(P-1),\ t\ge0$。每个整数商满足 $PQ_d=10A10^d+1$，所以 $\gcd(Q_d,10A)=1$。当 $t\ge1$ 时 $Q_d>m$，一旦 $Q_d$ 为素数即有 $a(mQ_d)=mQ_d$。最后这几步在 [PrimitivePrefix.lean](PrimitivePrefix.lean) 中由 `primitive_start`、`coprime_word` 和 `primitive_family` 给出。
