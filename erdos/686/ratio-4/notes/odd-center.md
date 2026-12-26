# 奇数长度的中间项迫使两个中心有大公因数

取奇数 $k\ge3$。设 $m\ge n+k$，$\prod_{i=1}^k(m+i)=4\prod_{i=1}^k(n+i)$。记
$$
x=2n+k+1,\quad y=2m+k+1,\quad g=\gcd(y,x),\quad Q=x/g.
$$
以下结论不需要 abc。
$$
\boxed{x>(k+1)^{6(k+1)^9}\quad\Longrightarrow\quad
g^{k+1}\ge(2k)^{k+1}x.} \tag{1}
$$
这是 [Odd.lean](Odd.lean) 的 `four_odd_gcd` 结合 [OddBound.lean](OddBound.lean) 的 `threshold_le`。相比[全部位置的平方和估计](balance.md)，这里的门槛较大，但只用一个位置，不需要局部幂级数。关键是做出一个非零整数，一方面被 $Q^N$ 整除，一方面远小于 $x^N$。

## 1. 中间项与整除

令 $r_i=2i-k-1$，$J=\{1,\ldots,k\}\setminus\{(k+1)/2\}$，
$$
F(T)=\prod_{i=1}^k(T+r_i)=T U(T),\qquad U(T)=\prod_{i\in J}(T+r_i).
$$
于是 $F(y)=4F(x)$。约去 $g$，由 $\gcd(y/g,Q)=1$ 得 $Q\mid U(y)$。还知道 $Q\mid x$。这两件事允许我们把 $U(y)^N$ 乘上一个整系数多项式，再丢掉所有含 $x^N$ 的项，结果仍被 $Q^N$ 整除。

设 $s,N$ 为非负整数且 $(s+k)k<N$。先把 $U(Y)^N$ 在关系 $F(Y)=4F(X)$ 下写成
$$
\sum_{j<k} c_j(X)Y^j,\qquad c_0(0)\ne0.
$$
具体地，设 $f_j=[T^j]F(T)$，用 $Y^k=\sum_{j<k}R_j(X)Y^j$，其中
$R_j=4\mathbf1_{j=0}F(X)-f_j$。从 $1$ 出发，每乘一个 $Y+r_i$，新第 $j$ 列变成
$$
r_i c_j+\mathbf1_{j>0}c_{j-1}+R_jc_{k-1}.
$$
因 $R_0(0)=0$，第零列的常数项每次乘上 $r_i\ne0$。由 $|r_i|\le k$，$F$ 的系数绝对值至多 $(k+1)^k$。两个多项式相乘，次数低于 $N$ 的每个系数只用至多 $N$ 对低次系数。故各 $c_j$ 的这些系数绝对值至多
$$
B=\big(k+1+5N(k+1)^k\big)^{(k-1)N}.
$$
见 [OddCenter.lean](OddCenter.lean) 和 [OddReduce.lean](OddReduce.lean)。

## 2. 选取乘子

选非零 $b(X)=\sum_{t<N}b_t X^t$，要求每个 $b c_j$ 在以下次数上的系数为零，
$$
N-(s+k),\ N-(s+k)+1,\ \ldots,\ N-1.
$$
只有 $(s+k)k<N$ 个齐次方程。由 Siegel 引理可取整数 $|b_t|\le(NB)^N$。保留各列次数小于 $N$ 的项，得到
$$
W(X,Y)=\sum_{\substack{i<N\\ j<k}}w_{ij}X^iY^j,\qquad
w_{ij}=[X^i](b c_j),\qquad |w_{ij}|\le A=NB(NB)^N .
$$
最低的非零 $b_t$ 使 $w_{t0}=b_t c_0(0)\ne0$。每个非零项有 $i+j\le N-s$，并且
$$
Z=W(x,y)\equiv b(x)U(y)^N\equiv0\pmod{Q^N}.
$$
这里第一步同余用的是 $Q\mid x$。见 [OddKernel.lean](OddKernel.lean)。

## 3. 保证整数值非零

记 $\alpha=4^{1/k}$、$z=y/x$。由 [Center.lean](Center.lean)，$1<z<\alpha\le2$，$x|z-\alpha|\le k$。设 $d$ 为 $W$ 的实际总次数，$L(T)=\sum_{i+j=d}w_{ij}T^j$。$L$ 非零且次数小于 $k$。奇数 $k$ 时 $[\mathbb Q(\alpha):\mathbb Q]=k$，例如 $\alpha^{(k+1)/2}/2=2^{1/k}$。故 $L(\alpha)\ne0$。

为给出定量下界，取非零整系数 $V$，次数低于 $k$，使 $VL$ 模 $T^k-4$ 的余式只剩常数。这是 $k-1$ 个齐次线性条件，矩阵元素绝对值至多 $4kNA$。再次用 Siegel 引理，$V$ 的系数绝对值至多 $(4k^2NA)^k$。$V(\alpha)L(\alpha)$ 是非零整数，故
$$
1\le K|L(\alpha)|,\qquad K=k\,2^k(4k^2 NA)^k .
$$
见 [OddLinear.lean](OddLinear.lean)。令 $D=kNA2^k$。逐项用 $x|z^j-\alpha^j|\le jk2^j$ 处理最高次，低次项乘 $x$ 后总次数至多 $d$，得到
$$
|x(Z-x^dL(\alpha))|\le D(k^2+1)x^d,\qquad |Z|\le D x^{N-s}.
$$
若 $x>K D(k^2+1)$，则 $Z=0$ 会与第一式和 $L(\alpha)$ 的下界矛盾。见 [OddLeading.lean](OddLeading.lean)。因此
$$
Q^N\le D x^{N-s},\qquad x^s\le D g^N. \tag{2}
$$
第二式是 `four_odd_power`，允许选任意符合条件的 $s,N$。

## 4. 消去参数

取 $s=k^2+2,\ N=(s+k)k+1$。恰有 $s(k+1)=N+1$。若 (1) 的公因数下界失败，(2) 将给出
$$
x^{N+1}\le D^{k+1}g^{N(k+1)}<D^{k+1}((2k)^{k+1})^N x^N.
$$
所以只需 $x$ 大于
$$
\max\{K D(k^2+1),D^{k+1}((2k)^{k+1})^N\}.
$$
写 $t=k+1$。[OddBound.lean](OddBound.lean) 依次验证
$N+1\le t^3,\ B\le t^{2t^5},\ A\le t^{3t^8},\ D\le t^{4t^8},\ K\le t^{4t^9}$。
上式至多 $t^{6t^9}$，即得 (1)。

这使[根基数归约](radical.md)中的公因数条件可从原方程直接推出。小于等于门槛时，$\log x\le6t^{10}$ 已经够用。`four_odd_cutoff` 对所有奇数 $k\ge3$ 给出同一个条件命题，若输入[外部有效 abc 定理](https://github.com/openai/math/blob/0a7d702ba75d/lean/OAI/NumberTheory/ABC/Effective/Main.lean)的对数不等式，则 $\log x<\mathcal H(32000k^2)$。本地核对了[门槛的定义](https://github.com/openai/math/blob/0a7d702ba75d/lean/OAI/NumberTheory/ABC/Effective/Statement.lean)及取整，未在本地重建外部证明。这个上界本身仍允许整数解。
