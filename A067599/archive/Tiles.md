# 整个数不能由一位或两位数字反复写成

**定理。** 设 $n\ge2$，$a(n)=n$。选取 $f\in\{1,2\}$ 和一个恰有 $f$ 位的十进制块 $W$，首位非零。对任意 $b\ge2$，
$$
 n\ne W \underbrace{(1+10^f+\cdots+10^{f(b-1)})}_{S_f(b)}.
$$
比如这排除了 $111\ldots111$、$1313\ldots13$ 和 $7171\ldots71$ 的所有长度。限制的是整个 $n$，对 $n$ 的素因数个数和指数都没有额外假设。只要求最大素因数有重复结构时，见[另一条定理](Ones.md)。

[TileResult.lean](TileResult.lean) 的 `no_short_period` 直接使用 DeepMind 的 `OeisA67599.a` 和 [AffineBlocks.lean](AffineBlocks.lean) 的 `copies`。下面解释为什么有限的同余计算足以覆盖任意大的 $b$。

## 1. 每个素因数和指数都出现在十进制串里

记 $\ell(z)$ 为十进制位数。对一个出现的数 $z$，取它右面所有数字组成的后缀 $U$，长 $y$。于是
$$
 n=(P10^{\ell(z)}+z)10^y+U,\qquad 0\le U<10^y.
$$
若 $n=W S_f(b)$，置 $V=10^f-1$，则 $Vn+W=W10^{fb}$。对齐这两式得到
$$
 c=\frac{VU+W}{10^y}\in\{1,\ldots,V\},\qquad
 c10^y\equiv W\pmod V,\qquad 10^{\ell(z)}\mid Vz+c. \tag{1}
$$
参见 [PeriodCode.lean](PeriodCode.lean) 和 [TileExtract.lean](TileExtract.lean)。特别地，[必有一个指数为 1](Powerful.lean)，所以 $W$ 含有数字 1。

## 2. 全是 1

记 $R_j=S_1(j)=(10^j-1)/9$。若 $n=R_h$，则每个素因数都是 $R_j$，这里 $j$ 是素数并且 $j\mid h$。这是因为 $R_i\mid R_j$ 等价于 $i\mid j$，可用
$$
 (10^j-1)\bmod (10^i-1)=10^{j\bmod i}-1
$$
直接验证。若 $j$ 有非平凡真因数，$R_j$ 就不会是素数。

若有至少三种素因数，取最大的 $q=R_j$，再从其余素因数中选 $p=R_i\ne j$。这种选择一定存在，且 $q>p\ge i$。两个不同的素数 $i,j$ 都整除 $h$，故 $R_{ij}\mid n$。写
$$
 R_{ij}=R_j\,C=R_i\,E,\qquad C=S_j(i),\quad E=S_i(j).
$$
若素数 $r$ 同时整除 $C,E$，则它是 $R_k$，其中素数 $k$ 整除 $ij$。所以 $r=p$ 或 $q$。但 $E\equiv j\bmod p$，$C\equiv i\bmod q$，两者均非零。因此 $C,E$ 互素，$C\mid R_i$。这和 $C\ge10^j>p$ 矛盾。

现在最多只有两种素因数。[至多三种素因数时的定理](OnesResult.lean) 排除了最大素因数是 $R_j$ 的可能。因而全是 1 的情形彻底排除。以上的共同因数论证见 [TileOnes.lean](TileOnes.lean)。

## 3. 两位数字交替

只剩 $f=2$，$W$ 是 $1x$ 或 $x1$，其中 $x$ 是一个不同于 1 的数字。这里 $1x$ 表示 $10+x$。若 $x=0$ 则 $2\mid W$，若 $x=2,5,8$ 则 $3\mid W$。对应的素因数都没有在数字串里出现。因此
$$
 x\in\{3,4,6,7,9\}.
$$
令 $S=S_2(b)$。对任意 $p\mid S$ 的素数，式 (1) 给出
$$
 10^{\ell(p)}\mid 99p+c,\qquad c\in\{10+x,10x+1\}.
$$
这正是素因数块在两种起点下的限制。因为 $S_2(d)\mid S$ 当 $d\mid b$，以下三种可能都被排除。

| 假设 | 被迫出现的素因数 | 冲突 |
|---|---|---|
| $2\mid b$ | $101\mid S_2(2)$ | 没有数字 0 |
| $3\mid b$ | $3,7\mid S_2(3)$ | 不能同时含有 1、3、7 |
| $5\mid b$ | $271\mid S_2(5)$ | 不能含这三个不同数字 |

故 $\gcd(b,30)=1$。把小于 100 的候选素数放在一起，有
$$
 B=3\cdot7\cdot13\cdot17\cdot19\cdot31\cdot41\cdot61\cdot71
 \mid S_2(2520),\qquad \gcd(B,S_2(7))=1.
$$
上面的候选表由允许的一位数和两位数直接列出，91 已分解为 $7\cdot13$。因 $\gcd(b,2520)\mid7$ 和
$\gcd(S_f(u),S_f(v))=S_f(\gcd(u,v))$，得到 $\gcd(B,S)=1$，所以 $S$ 的素因数全部至少三位。这些步骤见 [TilePair.lean](TilePair.lean) 和 [TileSeries.lean](TileSeries.lean)。

## 4. 最后三位给出的矛盾

每个 $p\mid S$ 的素数都以 $1x1$ 或 $x1x$ 结尾。因 $S$ 为奇数，当 $x$ 为偶数时只能是第一种。又因为 $b$ 为奇数且 $b\ge3$，$R_b\mid S$。事实上 $11S=R_{2b}$ 且 $\gcd(11,R_b)=1$。于是既能检验 $S$，也能检验 $R_b$。

下表中第三列包含所有允许的素数余数和 1，并且对乘法封闭，因此也包含被检验数的余数。最后一列与之冲突。

| $x$ | 模数 | 允许的乘积余数 | 实际余数 |
|---|---:|---|---|
| 3 | 8 | $1,3$ | $S\equiv101\equiv5$ |
| 4 或 6 | 20 | $1$ | $R_b\equiv111\equiv11$ |
| 7 | 40 | $1,7,9,11,13,19,23,37$ | $R_b\equiv111\equiv31$ |
| 9 | 8 | $1,7$ | $S\equiv101\equiv5$ |

[TileResidues.lean](TileResidues.lean) 在模 40 下统一处理这张表，直接检验从任一允许余数再乘一个素因数都会留在表内，再对正整数归纳。按[复验说明](README.md#复验)准备环境后，运行 `python3 verify_lean.py TileResult` 即可单独重建和重放依赖。
