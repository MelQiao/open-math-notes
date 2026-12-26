# 比值为 4 时，两段必须相隔多远

以下论证中，从原题到式 (1) 以及[不带渐近记号的三次下界](even.md#3-全长度的起点检查)已经 Lean 核验。渐近估计尚未形式化，全文未经同行评审。用到的外部估计是 [Yuta Suzuki 的引理 7，第 14 页](https://arxiv.org/pdf/1811.02556v2#page=14)。先作二次估计，再分解频率，用二维等分布找出只出现在一段中的素数。这一证明框架来自 [Yi Yu 的预印本，第 4 节](https://zenodo.org/records/24803097)。后者给出超过任意固定次幂的下界。这里用一个整除引理和 Suzuki 的估计，得到一个具体增长函数。不主张首次得到这个界。

令 $P_k(n)=\prod_{i=1}^k(n+i)$，$m=n+d$，$n\ge0$，$d\ge k\ge2$。对数均为自然对数。

**结论**　存在绝对常数 $c>0$，使得对一切充分大的 $k$，若 $P_k(m)=4P_k(n)$，则

$$
d>\exp\left(c\,\frac{(\log k)^{3/2}}{\sqrt{\log\log k}}\right).
$$

这比任意预先指定的 $k^C$ 最终都大，因为指数除以 $\log k$ 趋于无穷。证明没有算出“充分大”对应的具体门槛，不能把它接到有限搜索的最后一行。

## 1. 对所有长度都成立的整除关系

令 $B_j(a)=\binom{a+j}{j}$，$C_j(a)=\operatorname{lcm}(a+1,\ldots,a+j)$，$L_j=C_j(0)$。任意整数 $a\ge 0,j\ge 1$ 都满足

$$
j B_j(a)\mid C_j(a)\mid L_j B_j(a).
$$

这个单区间关系也可由 [Farhi 的定理 2.8](https://www.numdam.org/item/10.1016/j.crma.2005.09.019.pdf) 和[二项式系数的最小公倍数恒等式](https://arxiv.org/abs/0906.2295) 得到。以下给出直接证明。

固定素数 $p$。对于每个 $q=p^r$，$r\ge1$，记这段内 $q$ 的倍数个数为 $b_q$，并令 $e_q=b_q-\lfloor j/q\rfloor$。这些倍数间隔为 $q$，故 $e_q$ 等于 0 或 1。将乘积除以 $j!$ 可知 $v_p(B_j(a))=\sum_q e_q$。逐幂有

$$
\mathbf 1_{q\mid j}+e_q\le\mathbf 1_{b_q>0}\le\mathbf 1_{q\le j}+e_q.
$$

左边用到 $q\mid j$ 时 $e_q=0$ 且段中必有倍数。右边用到 $q>j$ 时 $b_q=e_q$。对 $r$ 求和即得所需的两次整除。

现在考虑两段中共同出现的任意素数幂。它整除某个正差 $(m+i)-(n+j)$，该差落在 $[d-k+1,d+k-1]$。所以

$$
k\gcd(B_k(n),B_k(m))
\mid\gcd(C_k(n),C_k(m))
\mid C_{2k-1}(d-k)
\mid L_{2k-1}\binom{d+k-1}{2k-1}.
$$

若比值为 4，$B_k(m)=4 B_k(n)$，就得到

$$
k\binom{n+k}k\mid L_{2k-1}\binom{d+k-1}{2k-1}. \tag{1}
$$

[Gap.lean](Gap.lean) 中的 `Erdos686.four_gap_dvd` 核验了从原题乘积等式到 (1) 的推理。Lean 代码用二项式恒等式证明每个差都整除右侧。式 (1) 只是必要条件。例如 $k=2,n=0,m=2$ 满足整除关系，但乘积比为 6。

把右边二项式分子中的 $d-j,d+j$ 配对，每对至多为 $d^2$。左边长为 $k$ 的乘积至少是 $(n+1)^k$。所以

$$
\frac{(n+1)^k}{(k-1)!}\le L_{2k-1}\frac{d^{2k-1}}{(2k-1)!}. \tag{2}
$$

令 $z=4^{1/k}-1$，由各因子的最小值与最大值夹住几何平均数，

$$
\frac d{n+k}\le z\le\frac d{n+1}.
$$

所以沿着任何 $k\to\infty$ 的解序列，$n=d/z+O(k)\sim kd/\log4$，其中用到了 $d\ge k$。由 (2)、Stirling 公式和素数定理 $\log L_j\sim j$，

$$
d\ge d^{1-1/k}\ge\frac{n+1}{d}
\left(\frac{(2k-1)!}{(k-1)!L_{2k-1}}\right)^{1/k}
=\left(\frac{4}{e^3\log4}+o(1)\right) k^2 .
$$

这恢复了 [Yi Yu 的二次下界](https://aixiv.online/abs/2612.01012)。下面只需要 $d\gg k^2$。

## 2. 对大得多的起点寻找一个能区分两段的素数

设 $H=(\log k)^{3/2}/\sqrt{\log\log k}$。反设有一列解，$k\to\infty$，$d\le\exp(cH)$。取任意固定的非零整数向量 $(a,b)$，令 $Q=|an+bm|$。若 $a+b=0$ 则 $Q=|b|d$，否则 $Q\sim|a+b|kd/\log4$。因此最终有

$$
k^{3/2}\le Q\le \exp(2cH).
$$

令 $e(x)=\exp(2\pi i x)$。Suzuki 的引理 7 取 $A=8$，相应常数记作 $B\ge1$。只要 $4\le P<P'\le 2P$，$Q\ge4$，且 $\log P\ge B(\log Q)^{2/3}(\log\log Q)^{1/3}$，便有

$$
\left|\sum_{P<p\le P'} e(Q/p)\right|
\ll \big(P(\log Q)^{-8}+P^{3/2}Q^{-1/2}\big)(\log Q)^5.
$$

取 $c=1/(8B^{3/2})$，$P=3k$，$P'=4k$。由于 $\log\log Q\le 2\log\log k$ 对充分大的 $k$ 成立，引理门槛右侧至多为 $B(2c)^{2/3}2^{1/3}\log k=\tfrac12\log k$。故上式右边为

$$
O\left(\frac{k}{(\log k)^3}+k^{3/4}(\log k)^{15/2}\right)=o(k/\log k).
$$

频率为负时取共轭。由素数定理，$(3k,4k]$ 里有 $\sim k/\log k$ 个素数。将上面的和除以素数的个数，每个固定非零频率的平均值都趋于零。由三角多项式对连续周期函数的一致逼近，二维 Weyl 等分布判据说明，取这些素数时，$ (\{n/p\},\{m/p\}) $ 在单位正方形中趋于均匀分布。特别地，最终有素数落在

$$
(4/5,9/10)\times(1/10,1/5)
$$

对应的区域里。此时 $n$ 之后的下一个 $p$ 的倍数距它不到 $p/5<k$，而 $m$ 之后的下一个倍数距它超过 $4p/5>k$。于是 $p\mid P_k(n)$ 且 $p\nmid P_k(m)$，矛盾。

## 3. 界限

对于任一固定整数比值 $N\ge2$，上述证明只需把 $\log 4$ 换成 $\log N$，门槛允许依赖于 $N$。该方法限制了起点与长度之间的关系。若起点比上界假设更大，素数和估计的适用条件就没有保证。即使在偶数长度上，本文档的下界与配套程序给出的上界之间仍有空间。
