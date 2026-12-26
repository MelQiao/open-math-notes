# 在指定的算术级数中选出 10 为原根的素数

这是[两个自由素数的前缀](FreePrefixes.md)的内层计数。我们需要控制 $p-1$ 的素因数，并让 $p$ 的分布精确到足以再做有限次筛选。单独知道有无穷多个原根素数不能给出这些性质。

以下取两项预印本结果为外部输入。没有在本地独立核验这两篇证明。

1. [Hughes 的 Theorem 12](https://arxiv.org/pdf/2612.15815#page=5)，第二个估计，只使用固定精度。
2. [Primitive roots for every admissible integer base，Proposition 2.2 和 Lemma 2.3](https://mathcommunity.github.io/oai-math-revised/papers/Primitive-roots-for-every-admissible-integer-base-October-4-2026/primitive-roots-all-integer-bases.pdf#page=5)，取底数 10。对足够大的 $x$ 和充分大且不超过 $\exp((\log x)^{0.3})$ 的素数 $q$，在 $(x,2x]$ 中满足
$$
 p\equiv1\bmod q,\quad 10^{(p-1)/q}\equiv1\bmod p
$$
的素数个数为
$$
 O\left(\frac{x}{q(q-1)\log x}+x^{1-10^{-6}}\right).
$$

## 1. 分布式

固定 $0<\kappa\le1/10$ 和 $D,C>0$。令 $L=\log x$，取固定的非负光滑函数 $\psi\le1$，支集在 $(1,2)$ 内且不恒为零。可使支集落在其中任何预先给定的开区间内。取正整数 $K$，令
$$
 V=\prod_{i=1}^K \beta_i,\qquad
 \exp(16^{i-1}L^\kappa)<\beta_i\le\exp(2\cdot16^{i-1}L^\kappa)
$$
其中 $\beta_i$ 均为素数。考虑下列素数 $p$，
$$
 \mathcal P(x)=\{x<p\le 2x:\ p=2Vr+1,\ r>x^{0.9}\text{ 为素数},
 \ p\equiv47\bmod120,\ \operatorname{ord}_p(10)=p-1\}.
$$
给它们权重 $\omega(p)=\psi((p-1)/x)\log p/\log(2x)$，其余整数权重为零。对 $3\mid d,\ (d,10)=1,\ d\le L^C$ 定义
$$
 \rho(d)=\prod_{q^b\parallel d} q^{b-1}(q-2).
$$
若 $t\equiv2\bmod3$，$(t(t-1),d)=1$，则选择合适的 $K$ 后有
$$
 \boxed{\sum_{p\equiv t\bmod d}\omega(p)
       =\frac{\mathcal M}{\rho(d)}+O_{C,D,\kappa,\psi}(xL^{-D}),\qquad
       \mathcal M\asymp x/L^2.} \tag{1}
$$
$\mathcal M$ 不依赖于 $t,d$。若类不满足这两条限制，左边为零。事实上 $p$ 是大素数，$p-1$ 的所有奇素因数都超过 $L^C$。$d=3$ 时 $\rho(d)=1$。

## 2. 去掉原根失效的项

表示 $p=2Vr+1$ 唯一，因为 $V=x^{o(1)}$，$\beta_i$ 所在区间互不相交。$p\equiv47\bmod120$ 蕴含 $(10/p)=-1$，所以指数 $(p-1)/\operatorname{ord}_p(10)$ 为奇数。若它有因子 $r$，则 $p\mid 10^{2V}-1$。对全部 $V\le \exp(O_K(L^\kappa))$，这些数的不同素因数总数为 $x^{o(1)}$，只需把对数相加。

若指数有因子 $\beta_i$，由第二项外部输入对所有可能的 $\beta_i$ 求和，例外数至多
$$
 O_K\left(\frac{x}{L}\exp(-L^\kappa)+x^{1-10^{-6}}\exp(O_K(L^\kappa))\right).
$$
这小于任意固定的 $xL^{-D}$ 量级。以下先不加原根要求，最后扣掉这些例外。

## 3. 计算主项

把 $\log p$ 换成 $\Lambda(p)$ 并允许 $p$ 合数。真素数幂的总误差为 $x^{1/2+o(1)}$。对 $p-1=V(2r)$ 用 Hughes 的第二个估计，线性平移为 1，取 $c=2,\vartheta=1/4$。前 $K$ 个区间满足所需条件，令 $K$ 对应精度 $D+5$，模型上限为 $w=L^B$，$B>C+5$ 可固定得足够大。把 $p\bmod d$ 与 $p\bmod120$ 合成模 $40d$ 的一个类，这使 $Vr$ 落在模 $20d$ 的一个单位类。可用乘法特征标正交性拆成乘积权，系数绝对值之和为 1。$\psi(2Vr/x)$ 用 $\psi(e^t)$ 的 Fourier 反演拆分，因光滑且有紧支集，积分权重绝对可积。所有 $r$ 的限制包含在 Hughes 的余因子权中。因此在此处用 $\Lambda_w(p)$ 代替 $\Lambda(p)$，误差对所有 $d,t$ 一致。

固定 $V$，则 $\beta_i>w$，$r$ 的尺度为 $Y=x/(2V)$。记
$$
 J_\psi(Y)=\int_0^\infty\frac{\psi(v/Y)}{\log v}\,dv,\qquad
 c_w=\prod_{q\le w}\frac q{q-1}.
$$
积分只在支集上计算。$J_\psi(Y)\asymp Y/L$。$r$ 在模 $20d$ 的给定单位类中。对 $7\le q\le w,\ q\nmid d$，$q\mid p$ 排除 $r$ 的一个单位类，局部比例 $1/(q-1)$。其余小素数已经由既定类排除。故 $r$ 上的加权主项为
$$
 \frac{c_w J_\psi(Y)}{\varphi(20d)}
 \prod_{\substack{7\le q\le w\\ q\nmid d}}\left(1-\frac1{q-1}\right). \tag{2}
$$
相对 $d=3$，当 $q^b\parallel d,\ q\ge7$ 时引入因子 $1/(q^{b-1}(q-2))$。3 的幂只引入 $1/3^{v_3(d)-1}$，这给出 (1)。$d=3$ 时 $c_w$ 和乘积的乘积有正的绝对上下界。对 $V$ 求和，利用
$$
 \sum_V1/V=(\log 2+o(1))^K
$$
并除以 $\log(2x)$，可得 $\mathcal M\asymp x/L^2$。

**误差核验。** 在 (2) 的筛选中做普通容斥，取相邻奇偶截断点，阶数约为 $2\log L$。所有出现的模数为 $20d j$，其中不同的 $j$ 是由筛选素数构成的无平方因子数，且 $j\le\exp(O_B((\log L)^2))$。固定 $V,d$ 时每个 $j$ 只用一个剩余类，模数互异且小于 $Y^{1/3}$。由 [Bombieri–Vinogradov 定理](https://personal.science.psu.edu/rcv4/Bombieri.pdf#page=3) 和分部求和，全部这些类上的素数近似误差之和为 $O_H(Y L^{-H})$，$H$ 可取任意固定常数。原理是先对素数计数函数的区间端点取最大值，再乘 $\psi$ 的有界总变差。模型容斥的截断误差由
$$
 \frac{(\sum_{7\le q\le w}1/(q-1))^j}{j!}
 \quad\text{在 }j=2\log L+O(1)
$$
控制，比任意固定的 $L^{-H}$ 都小。因为分子内的和只有 $O(\log\log L)$。乘 $c_w\ll\log L$，再对 $V$ 求和，仍有足够的精度。这样避开了把单个剩余类的误差直接乘上过多项的问题。

## 4. 不同尺度的阶互素

以下推论用于[前缀构造](FreePrefixes.md)。记 $T$ 为更大的参数，$L_0=\log T$。在 $x_i\asymp L_0^{c_i}$ 的有限多个固定尺度上使用 (1)。要求 $c_i>1$ 且相邻的 $c_i$ 至少相差三倍。让各次调用的 $\kappa_i\in(0.06,0.09)$ 互不相同。则从每个尺度各选一个这样的素数 $p_i$，所有 $(p_i-1)/2$ 两两互素。事实上每个 $\beta$ 的对数都在 $(\log L_0)^{\kappa_i}$ 的固定常数倍之间，不同 $\kappa_i$ 给出最终不相交的范围。其余大素因数 $r_i$ 在 $(x_i^{0.9},2x_i]$，也位于互不相交且远大于全部 $\beta$ 的范围内。再加入尺度 $x=T^{1-o(1)}$、$\kappa=1/10$ 的一项，所有奇素因数都超过 $L_0$ 的任意固定次幂，仍然满足同样的结论。这一步只涉及各次调用中的固定常数。
