# 让线性式的系数增长到对数的固定次幂

[两个自由素数的前缀](FreePrefixes.md)要用一个带权素数比较。以下以 [Scott D. Hughes 预印本的 Lemmas 22、23 和 Theorem 28](https://arxiv.org/pdf/2612.15815#page=20) 为外部输入，给出所需推论。原文 (2.2) 把系数 $a$ 固定。本文的改动是让这个系数随区间变化，同时把所有素数区间定义在同一尺度。精度始终固定，不用[增长精度引理](ShiftUniform.md)，也不用 GRH。

## 1. 结论

令 $T$ 充分大，$L=\log T$。给定常数 $D,C>0$，可取固定正整数 $K$ 和充分大的固定常数 $B,F$。以 $c=2,\ \vartheta=1/4,\ \kappa=1/10$ 取 Hughes 的区间
$$
 z_i=16^{i-1}z_1,\qquad e^{z_i}<p_i\le e^{2z_i},\qquad 2z_i\le L^{1/4},
 \qquad F\log L\le z_1\le L^{1/10}.
$$
$p_i$ 为素数。任取 $K$ 个区间，各取一素数，令 $b$ 为它们的乘积。给定任意模不超过 1 的复系数 $\xi_i(p_i),\gamma(h)$，记
$$
 f(N)=\sum_{bh=N}\gamma(h)\prod_i \xi_i(p_i),\quad
 \Lambda_w(n)=\prod_{p\le w}\frac p{p-1}\ \mathbf1_{(n,\prod_{p\le w}p)=1},
 \qquad w=L^B .
$$
则对所有 $1\le a\le L^C$ 的整数 $a$ 有
$$
 \boxed{\left|\sum_{T<an\le 2T}(\Lambda(n)-\Lambda_w(n)) f(an-10)\right|
 \ll_{C,D} T L^{-D}.} \tag{1}
$$
常数可依赖所固定的参数。$K$ 不依赖于 $F$，$B,F$ 可随后增大。若只考虑 $\gamma$ 支持在大于所有区间上端的素数上，可令选取的区间数为偶数。确实，若 $K$ 为奇数，再增加一个区间，把新增素数和 $h$ 合在一起作为新变量，因子分解唯一，系数仍然模不超过 1。

## 2. 两个乘积变量都大时

全程给 Hughes 的引理使用尺度 $T$，平移 $\nu=-10$。令
$$
 U=T^{1/5},\quad E=T^{1/100},\quad Q=T^{9/20},\quad
 Z=\exp(L^{9/10}),\quad R_Z(n)=\mathbf1_{P^-(n)>Z}.
$$
$R_Z(1)=1$。在 $T<an\le2T$ 上使用[原文第 22 页](https://arxiv.org/pdf/2612.15815#page=22)的 Vaughan 恒等式。去掉 $R_Z(n)=0$ 的冯·曼戈尔特权只损失 $T^{o(1)}$，因为这里只能是小素数的幂，$|f|\le\tau$。用
$$
 c_U(k)=\sum_{\ell\mid k,\ \ell>U}\Lambda(\ell).
$$
对于 $T_3$ 令 $m=ad$。两个系数分别为
$$
 \alpha_{ad}=\mu(d)R_Z(d)\mathbf1_{d>U},\qquad
 \beta_k=c_U(k)R_Z(k)\mathbf1_{k>U}.
$$
在其他 $m$ 上令 $\alpha_m=0$。下标条件为 $T<mk\le2T$，和式中出现 $f(mk-10)$。因为 $a<Z$，$\alpha_m$ 正好是[Theorem 28](https://arxiv.org/pdf/2612.15815#page=29)的允许系数。取光滑部分的函数为在 $a$ 处等于 1、其他点等于 0 的函数。定理对这种函数一致。

将两变量各按二倍区间分段并保留与 $T<mk\le2T$ 有交的长方形。它们的两个尺度均至少 $T^{1/6}$，乘积与 $T$ 同阶。用截断 Perron 公式在每个长方形上分开乘积条件，截断高度 $T$、实部 $1/L$，两端用 $\lfloor T\rfloor+1/2,\lfloor 2T\rfloor+1/2$。只增加模不超过 1 的扭曲 $m^{-it},k^{-it}$ 和实部因子。$m^{-1/L}$ 以分部求和去掉，代价有界。频率满足 $|t|\le T$，积分权重的绝对值积分为 $O(L)$。截断误差对乘积 $v=mk\asymp T$ 至多为常数乘
$$
 \sum_{t_0\in\{T,2T\}}\frac1{1+|v-\lfloor t_0\rfloor-1/2|}.
$$
这是将截断积分的两端分部积分一次所得的标准界。每个 $v$ 所有项的绝对值总和为 $T^{o(1)}$，故总误差为 $T^{o(1)}$。用 Theorem 28，取其中的系数幂界为 2，精度取 $D+10$，足以吸收分段和积分。不需要对变化的扭曲另证大弧估计。

## 3. 一个变量小的部分

写 $N=an-10$，$r_0=\operatorname{rad}(20a)$。原式中可限制 $(n,r_0)=1$，对 $\Lambda$ 至多损失小素数幂，对模型则因 $w>20a$ 自动成立。$N$ 的条件成为
$$
 N\equiv a s-10\bmod a r_0,\qquad s\bmod r_0,\quad(s,r_0)=1 .
$$
这里不要求这些类都是单位类。对 $F>C+3$，$b$ 与 $ar_0$ 互素。逐个固定 $b\bmod ar_0$ 的单位类，再限制 $h$ 的余数，即可拆成至多 $(ar_0)^2$ 个允许的乘积权。对 $b$ 的单位类可用特征标正交性，分解后系数绝对值之和至多 1。

为说明精度有余量，取 $J=10\lceil C+D+10\rceil$。上述分拆和下文的有限个对数因子合计代价至多 $L^J$。设 $P_v=\prod_{p\le v,\ p\nmid r_0}p$。Vaughan 恒等式中的 $T_1,T_2$ 含 $R_Z(k)$，将它在 $(k,r_0)=1$ 上展开成 $\sum_{e\mid(k,P_Z)}\mu(e)$。模型用同样方法展开，$Z$ 换成 $w$。截断到 $e\le E$ 的总误差为 $O_H(T L^{-H})$，这里 $H>0$ 是任意固定常数。事实上
$$
 \sum_{e\mid P_Z,\ e>E}1/e\le
 E^{-1/\log Z}\prod_{p\le Z}(1+p^{-1+1/\log Z})
 \ll L^{O(1)}\exp(-L^{1/10}/100).
$$
按 $e\mid n$ 计数即可对整数 $n$ 求和。附加的除数权由 Cauchy 不等式和固定阶除数函数的矩估计吸收。例如 $\tau(n)^j\le\tau_{2^j}(n)$，后者在 $n\le2T$ 的和为 $O_j(TL^{2^j-1})$。对 $\tau(an-10)$ 直接放宽到所有 $N\le2T$。这些估计对 $a$ 一致。

具体说，$T_1$ 的除数为 $y=de,\ d\le U,\ R_Z(d)=1$，权为 $\mu(d)\mu(e)(\log n-\log d)$。$T_2$ 的除数为 $y=d\ell e,\ d,\ell\le U,\ R_Z(d\ell)=1$，权为 $\mu(d)\Lambda(\ell)\mu(e)$。模型的除数为 $y=e$，权为 $\mu(e)\prod_{p\le w}p/(p-1)$。用
$$
 \log n=\log b+\log h-\log a+O(1/T)
$$
把 $\log n$ 吸收到乘积权中，$\log b=\sum_i\log p_i$。所有 $y\le U^2E<Q$，$(y,r_0)=1$，因而 $y\mid n$ 恰好等价于 $N\equiv-10\bmod y$。

对每种除数权 $W_y$ 用[原文 Lemma 22](https://arxiv.org/pdf/2612.15815#page=20)，其中固定的线性系数取 1，变量是 $N$，区间 $(T-10,2T-10]$。取 $R_0=L^b$，这里仅在本段用 $b$ 表示固定的指数。大导子误差每项 $\ll T L^{C_2}R_0^{-1/3}$，$C_2$ 只依赖固定阶除数权界。故先取 $b>6(J+D+C_2+10)$，再取 $B\ge2b,\ F>10B$ 即可。原引理剩余的项对导子 $r\le R_0$ 含
$$
 V_r(N)=\sum_{y:\ r\mid y,\ (y,N)=1} W_y/\varphi(y).
$$
以下对 $T_1$ 的 $\log n$ 部分、$T_2$ 及 $T_1$ 的 $-\log d$ 部分分别处理。它们与[原推导第 22 至 23 页](https://arxiv.org/pdf/2612.15815#page=23)一致，关键是对 $r_0$ 的一致性。

* $r\le R_0<Z$，故 $r\mid y$ 等价于 $r\mid e$。前两部分的 $V_r(N)$ 都含 [Lemma 23](https://arxiv.org/pdf/2612.15815#page=20) 中的 $D(N)$，在任意多对数损失下仍可忽略。第二部分中 $d,\ell$ 有公共素因数的项可先去掉再补回。其绝对误差为 $O(L^{O(1)}/Z)$，因为这个素数大于 $Z$，在 $1/\varphi(d\ell)$ 中至少出现两次。
* 最后一部分含同一引理的 $E(N)$，它等于 $\prod_{p\le Z}p/(p-1)$ 乘 $1+O(L/Z)$，另有比任意对数负幂更小的误差。$D(N),E(N)$ 对 $N\le4T$ 一致。余下的 $e$ 和去掉截断，误差由前面相同的 Rankin 估计给出，$1/\varphi(e)$ 只增加对数因子。于是模型与这一部分比较的两个主项分别为
$$
 \left(\prod_{p\le v}\frac p{p-1}\right)
 \frac{\mu(r)}{\varphi(r)}
 \mathbf1_{r\mid P_v,\ (r,N)=1}
 \prod_{\substack{p\le v\\p\nmid r r_0 N}}\left(1-\frac1{p-1}\right),
 \qquad v=w,Z .
$$
* 因 $w>r_0,R_0$，两式同时为零或同时非零，非零时的比值与 1 之差为 $O(L/w+L/Z)$。这里直接用 $N\le2T$，所以 $N$ 中超过 $w$ 的不同素因数至多 $O(L)$ 个。每个主项的绝对值至多 $O(L/\varphi(r))$。对模 $r$ 的本原特征求和，至多有 $\varphi(r)$ 个，再对 $r\le R_0$ 求和。因 $\sum_N|f(N)|\ll T$（逐个固定 $b$ 用 $\sum_b1/b\ll1$），误差至多为
$$
 O\big(T L^{J+2}R_0(1/w+1/Z)\big).
$$
以上参数选择使这也为 $O(T L^{-D})$。这证明了 (1)。
