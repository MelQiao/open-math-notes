# 先固定短周期的坐标，再同时估计较大素数

这里证明一个[幂次筛选](FreePower.md)用到的平均估计。不需要 GRH 或者原根素数的分布。取充分大的实数 $T$，记
$$
 L=\log T,\quad l=\log L,\qquad
 J=T^{49/100},\quad Z_0=T^{2/3}\exp(-l^4),\qquad D=\exp(l^4).
$$
$p$ 总表示不整除 10 的素数，$o_p=\operatorname{ord}_p(100)$。以下 $A$ 取 $1\le A\le T$ 的整数，$e=0,1$。对一个固定的正整数 $m$ 和 $v\bmod m$，令
$$
 U_{p,m,v}(A)=\mathbf E_{j\equiv v\bmod m}
        \mathbf1_{p\mid1+A10^e100^j}.
$$
这里及以下均指对 $j=v+mt$ 取完整周期均值。$m$ 在第二个估计中可以增长。

**结论。** 对两个 $e$ 同时成立，以下任一结论的例外 $A$ 合计至多 $O(T\exp(-l^4/3))$。

1. 给定固定 $m$，对所有 $v\bmod m$，
$$
 \sum_{J<p\le Z_0}U_{p,m,v}(A)
 \le \log(200/147)+o(1)<1/3. \tag{1}
$$
2. 给定固定常数 $C$，对所有 $L^{1000}\le g\le\exp(C l^2)$ 及 $v\bmod g$，
$$
 \sum_{\substack{D<p\le Z_0\\g\mid o_p}}\tau(o_p/g)\, U_{p,g,v}(A)
 \ll_C L^2/g+L^{-500}. \tag{2}
$$

估计 (1) 可以把 $J$ 以上、$Z_0$ 以下的限制一次扣除。估计 (2) 的相位 $v$ 可以由 $A$ 本身决定。证明保留素数处的阶对平均值方差的影响，从而能让 $Z_0$ 接近 $T^{2/3}$。

## 1. 余数函数的均值

在 $p$ 的乘法群中 $100^m$ 的阶是 $n=o_p/(o_p,m)$。因此 $U_{p,m,v}(A)$ 在模 $p$ 的 $n$ 个不同的类上为 $1/n$，其余为 0。由此
$$
 \mathbf E_{A\bmod p}U_{p,m,v}(A)=1/p,\qquad
 \mathbf E_{A\bmod p}(U_{p,m,v}(A)-1/p)^2
 \le\frac1{pn}\le\frac{m}{p o_p}. \tag{3}
$$
对 $s\ge3$ 有
$$
 \sum_{s<p\le2s}\frac1{p o_p}\ll s^{-1/2}. \tag{4}
$$
的确，$o_p>\sqrt s$ 的部分直接求和。对每个 $o\le\sqrt s$，阶为 $o$ 的素数整除 $100^o-1$，在这个区间内至多有 $o\log(100)/\log s$ 个。乘 $1/(so)$ 求和即可。这里只用了乘法阶的定义。

## 2. 大筛的对偶式

为清楚起见直接证明所用的版本。也可以用[加法大筛及其对偶式](https://users.renyi.hu/~gharcos/large_sieve.pdf#page=1)。对任意 $\mathcal P\subset(s,2s]$ 的素数集合，把 (3) 中的中心化函数按模 $p$ 的加法特征展开。所有出现的频率 $a/p,\ 1\le a<p$ 模 1 互不相同，间距至少 $1/(4s^2)$。对系数 $c_\theta$，Parseval 恒等式和 (3)、(4) 给出
$$
 \sum_\theta |c_\theta|^2\ll m s^{-1/2}.
$$

在 $1\le A\le T$ 上，相应的指数函数向量的 Gram 矩阵记为 $B$，取绝对值后每行的和为 $O(T+s^2\log s)$。事实上对角项至多 $T$。将同一行其余频率按到该行频率的圆周距离从小到大排列。第 $r$ 项距离至少 $r/(8s^2)$，从两侧分别数出至多 $\lfloor4s^2 t\rfloor$ 个距离不超过 $t$ 的频率即可。故对应的单位根之比 $z$ 满足 $|z-1|\ge4r/(8s^2)$，等比数列求和的绝对值至多 $2/|z-1|$。所有项数至多 $4s^2$，相加即得。用
$2|c_\theta c_{\theta'}|\le|c_\theta|^2+|c_{\theta'}|^2$
控制二次型，得到
$$
 \boxed{\sum_{1\le A\le T}
 \left|\sum_{p\in\mathcal P}\big(U_{p,m,v}(A)-1/p\big)\right|^2
 \ll m(T+s^2\log s)s^{-1/2}.} \tag{5}
$$
[Gram 矩阵界](SieveGram.lean)和[带间距排序的大筛](RankedSieve.lean)已在 Lean 中核验。该形式对 $A$ 从 0 开始求和，平移一位只把系数乘以单位根。

## 3. 两个范围

对 $s\ge J/2,\ s\le Z_0$，(5) 右侧至多
$$
 \ll m T\big(T^{-49/200}+L\exp(-3l^4/2)\big).
$$
在每个二倍区间上用门槛 $L^{-2}$，切比雪夫不等式给出的例外数在 $O(L)$ 段和固定多个 $v$ 上相加，至多 $O(T\exp(-l^4))$。其余 $A$ 的总误差为 $O(L^{-1})$。由 Mertens 定理，主项为
$\log((2/3)/(49/100))+o(1)$。这证明 (1)。

对 (2)，允许给每个素数乘权 $\tau(o_p/g)$，故在 (4) 的每个被加数上至多多出 $\tau(o_p)^2$。在 $o_p\le\sqrt s$ 上，用
$\sum_{n\le\sqrt s}\tau(n)^2\ll\sqrt s\log^3(2s)$。在 $o_p>\sqrt s$ 上用 $\tau(o_p)^2\le\tau(p-1)^2$，和式按全部整数 $p-1\le2s$ 计。这里用了 $\tau(n)^2\le\tau_4(n)$，后者数四个正整数的有序分解，先固定前三个求和即可。因而 (5) 只需额外乘 $O(L^3)$。当 $s\ge D/2$ 时，上面的 $T^{-49/200}$ 要改成 $O(\exp(-l^4/2))$。仍用这个加权版 (5)，误差门槛 $L^{-502}$，$m=g$。$g$ 和 $v$ 的选择数合计只有 $\exp(O_C(l^2))$，所以总例外数
$$
 \ll T L^{1010}\exp(-l^4/2+O_C(l^2))\ll T\exp(-l^4/3).
$$
对其余 $A$，总误差为 $O(L^{-501})$。由 $g\mid o_p$ 知 $p=1+ag$，主项
$$
 \sum_{\substack{p\le Z_0\\g\mid o_p}}\frac{\tau(o_p/g)}p
 \le \frac1g\sum_{1\le a\le T}\tau(a)/a\ll L^2/g,
$$
其中 $o_p/g\mid a$。
