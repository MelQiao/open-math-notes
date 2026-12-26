# 用有效 abc 不等式限制最后一组解

**结论。** 假设 $k\ge3$ 为奇数，两段满足[原题](README.md)，$v=2n+k+1$。记
$$
\mathcal H(s)=2^{\,2^{\,3\cdot 2^{50s}}}.
$$
采用下文指定的有效 abc 定理，则**每一组解**都满足
$$
\log v<\mathcal H(32000 k^2). \tag{1}
$$
这里 $\log$ 是自然对数。特别地，固定 $k$ 时，整数上界 $v<3^{\mathcal H(32000 k^2)}$ 足以使搜索有明确的终点。这个上界远超实际计算能力，还随 $k$ 增长。它允许有解。对偶数 $k$，[平方根估计](even.md)给出小得多的上界。

本节区分三部分。第 1 节到第 2 节的归约见 [Radical.lean](Radical.lean)。第 3 节对中心公因数有两种估计。[只用中间项的方法](odd-center.md)已在 Lean 中验证，使用[全部位置的估计](balance.md)的方法有较小门槛，只有书面推导。外部的有效 abc 不等式在本地 Lean 代码中是明确的参数。本地没有重新构建这项外部证明。

## 1. 从任意一组解取出正的互素三元组

用两倍中心 $u=2m+k+1,\ v=2n+k+1$，设
$$
g=\gcd(u,v),\qquad p=u/g,\qquad q=v/g,\qquad \alpha=4^{1/k}.
$$
此节也适用于偶数 $k\ge2$。由 [Center.lean](Center.lean)，
$$
v>k^2,\qquad 1<u/v<\alpha\le2,\qquad 0<v(\alpha v-u)<k .
$$
取 $d=\gcd(p^k,4q^k-p^k)$，定义
$$
a=p^k/d,\qquad b=(4q^k-p^k)/d,\qquad c=4q^k/d.
$$
则 $a,b,c$ 是正整数，$a+b=c$ 且 $\gcd(a,b)=1$。用 $1-s^k\le k(1-s)$，得
$$
\frac{b}{c}=1-\left(\frac{u}{\alpha v}\right)^k
\le k\frac{\alpha v-u}{\alpha v}<\frac{k^2}{v^2}.
$$
因此
$$
v<c,\qquad v^2<k^2c,\qquad cg^k\le4v^k.
$$
定义 $R=\operatorname{rad}(abc)$ 为 $abc$ 的不同素因子的乘积。因为 $a\mid p^k$ 且 $c\mid 4q^k$，有 $R\mid 2pqb$。于是
$$
\frac R c\le 2pq\frac b c <\frac{4k^2}{g^2}. \tag{2}
$$
这解释了为什么要从两倍中心提取公因数。只用两个中心之比非常接近 $\alpha$，在上式中会失去分母 $g^2$。

## 2. 多大的公因数就够用

只要
$$
(2k)^{k+1}v\le g^{k+1}, \tag{3}
$$
便有
$$
(2k)^{k^2} c g^k
\le (2k)^{k^2} 4v^k
\le ((2k)^{k+1}v)^k\le g^{k^2+k}.
$$
约去 $g^k$ 再平方，结合 (2) 得到
$$
R^{k^2}c^2\le c^{k^2},\qquad
\log R\le(1-2/k^2)\log c. \tag{4}
$$
[Radical.lean](Radical.lean) 的 `four_radical` 直接从原题参数得到这一个三元组和包括 (3) 蕴含 (4) 的整数版在内的全部不等式。

用到的外部结论是 [OpenAI 的 Lean 定理 `OAI.NumberTheory.ABC.Effective.log_radical_bound`](https://github.com/openai/math/blob/0a7d702ba75d/lean/OAI/NumberTheory/ABC/Effective/Main.lean) 及其[参数的实际定义和 Andrew Sutherland 的核验记录](https://math.mit.edu/~drew/abc/#EffectiveABC)。对 $0<\eta<1/2$ 和这样的正互素三元组，
$$
\log c\ge 2^{(2^{(2^{\lceil64000/\eta\rceil})^{50}})^3}
\quad\Longrightarrow\quad
\log R>(1-\eta)\log c.
$$
代入 $\eta=2/k^2$，向上取整恰好是 $32000k^2$。外层的式子等于 $\mathcal H(32000 k^2)$。由 (4) 和 $v<c$ 得到 (1)。本地的 `four_log_cutoff` 对每个满足这个对数不等式的门槛函数给出相应推论。这里使用 Lean 声明里的数字，未把[论文定理 A](https://github.com/openai/math/blob/0a7d702ba75d/preprints/The-abc-conjecture-December-11-2026/paper.pdf)中不同形式的较宽上界混入。

## 3. 对任意奇数长度验证 (3) 或直接得到 (1)

[中间项的证明](odd-center.md)给出
$$
v>(k+1)^{6(k+1)^9} \quad\Longrightarrow\quad (2k)^{k+1}v\le g^{k+1}.
$$
若不超过这个门槛，$\log v\le6(k+1)^{10}<\mathcal H(32000k^2)$。[OddBound.lean](OddBound.lean) 的 `four_odd_cutoff` 把两种情况合并，除原题条件、奇数长度外，只需输入第 2 节所列外部估计。

下面给出用全部位置的另一种估计，它能更早保证 (3)。

置 $H=\log n,\ \ell=\log(2k)$。因 $v>k^2$，对 $k\ge3$ 有 $n\ge1$，$v\le4n$。若 $H<65536k^6\ell$，则 $\log v\le H+\log4<\mathcal H(32000 k^2)$。例如利用 $\ell<2k,\ k\le2^k$ 即有 $65536k^6\ell+\log4<2^{18+7k}$。

以下设 $H\ge65536k^6\ell$。在[平方和估计](balance.md)中取 $i=j=(k+1)/2$。这时 $n+i=v/2,\ m+j=u/2$。由单个位置的误差界，
$$
\log g\ge H/k-85k\sqrt{H\ell}
\ge H/k-H/(2k(k+1))
=H/(k+1)+H/(2k(k+1)).
$$
第二步用 $\sqrt{H/\ell}\ge256k^3>170k^2(k+1)$。最后一项大于 $\ell+\log(4)/(k+1)$，所以
$$
\log g\ge\log(2k)+\frac{\log v}{k+1},
$$
即 (3)。这完成了 (1) 的推导。

## 4. 长度 7 的常数

[长度 7 的第 8 节](seven.md)把分数换为既约的 $p/q=(Y^2-4)/(X^2-4)$，其中 $X=v/2,\ Y=u/2$。若有解，则
$$
q>2^{95783609},\qquad q>X^{1.427287},\qquad
0<\beta-p/q<q^{-2.79756},\qquad\beta=16^{1/7}.
$$
本节改将 $p^7,16q^7-p^7,16q^7$ 除以三者的最大公因数。该公因数整除 16。所得 $c$ 在 $q^7$ 与 $16q^7$ 之间，特别是 $v<c$。同样由 $R\mid2pqb$ 及 $1-(p/(\beta q))^7\le7(\beta-p/q)/\beta$ 得
$$
R/c<28q^{-0.79756}.
$$
取 $\eta=0.7975599/7$。由于 $28\cdot16^\eta<2^6<q^{0.0000001}$，有 $R<c^{1-\eta}$。故
$$
\log v <\mathcal H(561714),\qquad
561714=\left\lceil\frac{448000}{0.7975599}\right\rceil.
$$
这只压低了幂塔内部的整数。有限检查已排除 $X\le2^{67108864}$，两个界之间仍有极大的一段空白。
