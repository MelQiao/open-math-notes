# 超过位数平方的素数幂

设 $\log_j$ 为 $j$ 次迭代自然对数，$\rho(D)=\log_4 D$。以下使用[无平方因子编码的计数](SquarePrefixes.md)中的比较 (U) 及 GRH 等输入。前三节不使用 abc。第 4 节另列需要 abc 的结论。本页是条件性推导。

## 1. 结论

固定 $b\ge50$。对于每个充分大的 $D$，按下列规则选出一组不同的 $d$ 位整数商 $Q_d(m)$，
$$
 \begin{gathered}
 D<d\le 2D,\qquad N\equiv1\bmod42,\qquad
 \log\log D\le N,\quad X=10^N\le D^{1/25},\\
 m=3^9 l,\qquad 0.3X<l\le0.6X,\qquad l\ \text{为素数},\quad l\equiv2\bmod 9,\\
 A=a(m)=390X+10l+1\ \text{无平方因子},\\
 Q=Q_d(m)=\frac{A10^{d+1}+1}{m-10}\in\mathbb N,\qquad
 P^-(Q)>(\log\log(0.3X))^b .
 \end{gathered} \tag{1}
$$
选取满足 (1) 的全部项，记为 $\mathcal Q_D$。我们有
$$
 |\mathcal Q_D|\gg_b D\rho(D) . \tag{2}
$$
特别地，最小素因数在整个集合上趋于无穷。若 $p^e\parallel Q$，称 $p^e$ 为一个完整素数幂。对任意 $\eta(D)>0$ 趋于零，在 $\mathcal Q_D$ 中除比例趋于零的项以外有
$$
 \boxed{\quad
 \sum_{\substack{p^e\parallel Q\\ p^e>\eta(D) D^2\rho(D)}} e\log p
       =(1-o(1))\log Q .\quad} \tag{3}
$$
例如取 $\eta(D)=1/\sqrt{\rho(D)}$，右边涉及的完整素数幂的大小门槛与 $d^2$ 之比趋于无穷。若只要求固定正比例的商包含一个大素数幂，则存在 $c_b>0$，使得**至少一半**的商各有
$$
 p^e\parallel Q,\qquad p^e>c_b D^2\rho(D). \tag{4}
$$
各个商可以含有多个这样的大素数幂。

## 2. 为什么有足够多的商

取[编码计数 (2)](SquarePrefixes.md)中的下标类。按[从周期密度转到每一段位数](Divergence.md#7-从密度到每一段位数的平均值)的估计，对这里的 $N$，每类的模数至多 $D^{1/2}$，每个前缀所用的各类不相交。故实际计数至少是密度乘 $D/2$。同一 $d$ 下不同前缀的商不同，不同 $d$ 下商的位数不同。于是
$$
 |\mathcal Q_D|\gg_b
 D \sum_{\substack{\log\log D\le N\le(\log_{10}D)/25\\N\equiv1\bmod42}}
 \frac1{N\log N\,\log\log N}.
$$
由单调函数的积分比较，右边的和为
$\tfrac1{42}(\log_4 D-\log_5 D)+o(1)$，给出 (2)。

## 3. 对同一素数的贡献逐层计数

由 $A\le396X+1\le D^{1/12}$ 对充分大的 $D$ 成立，且所有编码满足[三前缀界 (1)](TripleOverlap.md)，所以该页的 (3) 给出对 $Z\ge2$ 一致的估计
$$
 \sum_{Q\in\mathcal Q_D}\sum_{\substack{p^e\parallel Q\\p^e\le Z}}e\log p
 \ll Z+D^{23/12}\log(2D) . \tag{5}
$$
将 $Z$ 取作 $\max(2,\eta(D)D^2\rho(D))$。因为 $\log Q\ge D\log10$，(5) 除以 $D|\mathcal Q_D|$ 后趋于零。对小素数幂贡献与 $\log Q$ 的比值用 Markov 不等式，例如以其均值的平方根为门槛，即得 (3)。改取固定的充分小 $\eta=c_b$，(5) 的右边小于 $|\mathcal Q_D|D(\log10)/2$，就得到 (4)。

## 4. 哪一步才能换成只出现一次的素数

这里增加[经典 abc 输入](Radical.md#1-与-abc-的关系)。假设对任意固定 $\xi>0$，存在 $C_\xi$ 使互素正整数 $a+b=c$ 满足 $c\le C_\xi\operatorname{rad}(abc)^{1+\xi}$。外部验证状况见 [Sutherland 的核验记录](https://math.mit.edu/~drew/abc/)，这里没有把那套证明接入本地 Lean 环境。

此时在 (3)、(4) 中都可**要求 $e=1$**，(4) 的常数可再减小。事实上设 $F=A10^{d+1}+1=(m-10)Q$，则
$$
 \frac{\log F-\log C_\xi}{1+\xi}
 \le\log\operatorname{rad}(10AF)
 \le\log\operatorname{rad}(Q)+\log(10A(m-10)) .
$$
最后的附加项是 $O(\log D)$，对 (1) 一致。先取 $\xi$ 充分小，再令 $D$ 充分大，得
$$
 \sum_{p\parallel Q}\log p\ \ge\ 2\log\operatorname{rad}(Q)-\log Q
       =(1-o(1))\log Q .
$$
与 (5) 合用即得结论。还可对 (3) 取 $\eta(D)=1/\sqrt{\rho(D)}$，再删去在同一批中至少三个商上出现的素数。因为 $n\le3(n-2)$ 对整数 $n\ge3$ 成立，[分层界 (8)](TripleOverlap.md#3-逐层合计)说明这些素数在所有商上第一次幂的贡献为 $o(D^2)$。因而仍对几乎所有入选商有
$$
 \sum_{\substack{p\parallel Q,\ p>D^2\sqrt{\rho(D)}\\
   \#\{Q'\in\mathcal Q_D:p\mid Q'\}\le2}}\log p=(1-o(1))\log Q . \tag{6}
$$
这个增长的倍数来自同时利用许多前缀。以单个前缀为对象的[先前估计](LargePart.md)给出过固定倍数的下密度界。

## 5. 先固定一个前缀也可以得到什么

任取固定 $C>0,\ 0<\epsilon<1$。对无穷多个不同的**固定**前缀 $m$，有任意大的 $D$，使该前缀在 $D<d\le2D$ 中满足整除和 (1) 最小素因数限制的项里，至少 $1-\epsilon$ 的比例有一个 $p^e\parallel Q$ 满足 $p^e>C d^2$。加上第 4 节输入后，可要求 $e=1$。这里 $N$ 随前缀固定，撤去 (1) 中 $N\ge\log\log D$ 条件。

为证明此事，令 $\delta_m$ 为对该前缀满足整除和上述最小素因数限制的位数密度。它来自一个固定周期。按[前缀计数](SquarePrefixes.md)，在 $N$ 的任意固定下限之上，所有这些 $\delta_m$ 的总和发散。取一个有限子集，使其密度和大于 $K C/\epsilon$，其中 $K$ 是充分大的绝对常数。零密度前缀可以扔掉。现在保持子集固定，令 $D\to\infty$，其符合条件的项数为 $D\sum_m\delta_m+O(1)$。取 $Z=4CD^2$，用 (5) 的同一证明，至多 $O(CD)+o(D)$ 项没有要求的大素数幂。若另加 abc，所有充分大项都至少有 $\tfrac12\log Q$ 来自一次素因数，故同样上界适用于缺少要求的一次素因数的项。把 $K$ 取得足够大，每个充分大的 $D$ 至少有一个前缀满足比例要求。在有限子集内挑一个反复出现的前缀即可。由于 $N$ 的下限可任意大，这样的前缀有无穷多个。

最后一个结论允许前缀依赖 $C,\epsilon$。整篇均未排除 $Q$ 是两个大素数的乘积，也没有推出素数项。
