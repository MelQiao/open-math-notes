# 同一个大因子再次出现，需要隔多少位

记 $A=a(m)$，$B=m-10$，$Q_d=(A\,10^{d+1}+1)/B$，$m\ge2$。只在商为整数的长度讨论它。以下结论已用 Lean 证明。前缀也变化的情形见[公因数界](Cross.md)。

**两个商的公因子。** 设 $f$ 同时整除 $Q_d$ 和 $Q_{d+h}$，$h>0$。任取正整数 $u,v$ 和非负整数 $t$，有
$$
 A^u\le10^v,\qquad 2\cdot10^{2vt}\le Bf
 \quad\Longrightarrow\quad
 \boxed{h\ge 3uvt^2} . \tag{1}
$$
这是 [OrderTerms.lean](OrderTerms.lean) 的 `common`。这里 $h$ 是位数差。若两个商在同一族中相隔 $k$ 项，$h$ 应当取该族步长乘以 $k$。例如 $A=37$ 或 $74$，若 $f$ 有一万位，取 $(u,v,t)=(1,2,2499)$，则位数差至少为 37,470,006。

**末素数倒数的循环节。** 如果 $n=mq$ 是不动点，$q$ 是最大素因数且只出现一次，则可在 (1) 中把 $Bf$ 换成 $q$，把 $h$ 换成 $1/q$ 的循环节长度。这是同一文件的 `reciprocal`，在 Lean 中假设为 $10^h\equiv1\bmod q$ 且 $h>0$。

**恰有两个不同素因数时**，$1/q$ 的循环节至少有 **4,352,357,340 位**。这个数大于 $2^{32}$。见 [PairOrder.lean](PairOrder.lean) 的 `pair_reciprocal`。下界只用了 [Lean 的两族分类](TwoPrimes.lean)和[102,226 位下界](PairLong.lean)。循环节的下界不能用作 $q$ 或 $n$ 自身的位数下界。

若前缀固定，且编码满足[稀疏和的公因数定理](SparseGcd.md)的条件 (1)，还有超二次的渐近界。该证明没有给出有效起点。

## 1. 把问题化成同一个模数

若 $B Q_d=A\,10^{d+1}+1$，则 $f\mid Q_d$ 给出 $Bf\mid A\,10^{d+1}+1$。将这个分子乘以 $10^h$，再减去另一个分子，得到 $Bf\mid 10^h-1$。对于末素数则直接用 $q\mid A\,10^{d+1}+1$。

于是只要证明如下引理。给定
$$
 F\mid A\,10^D+1,\quad 10^h\equiv1\bmod F,\quad h>0,
 \qquad A\ne10^i\quad(i\ge0),
$$
则 $A^u\le10^v,\ 2\cdot10^{2vt}\le F$ 蕴含 $h\ge3uvt^2$。编码 $A$ 满足最后一条，因为它以完整的正指数结尾，其前面还有素数，参见 [CubicDigits.lean](CubicDigits.lean) 的 `no_zero_run`。

## 2. 在六边形中取格点

取所有满足下式的整数点 $(i,j)$。
$$
 0\le i<2vt,\quad 0\le j<2ut,\quad uvt\le ui+vj<3uvt .
$$
对 $0\le j<ut$，令 $z=\lfloor vj/u\rfloor$。第 $j$ 行是 $vt-z\le i<2vt$，第 $j+ut$ 行是 $0\le i<2vt-z$。两行合起来恰有 $3vt$ 个点，总数是 $3uvt^2$。[OrderGrid.lean](OrderGrid.lean) 给出了对应的单射。

给每个点分配
$$
 i+D(2ut-j)\pmod h.
$$
假设 $(i,j),(k,l)$ 分配到同一个余数，且 $j\le l$。令 $r=l-j,\ x=i-\min(i,k),\ y=k-\min(i,k)$。于是 $10^{x+Dr}\equiv10^y\bmod F$，故
$$
 (-1)^r 10^x\equiv10^y A^r\bmod F . \tag{2}
$$
第一个绝对值小于 $10^{2vt}$。对第二个，若 $k\le i$，则 $uy+vr=vr<2uvt$。若 $k>i$，则 $uy+vr$ 是两点的 $ui+vj$ 之差，也小于 $2uvt$。所以
$$
 (10^y A^r)^u\le10^{uy+vr}<10^{2uvt}.
$$
两边绝对值之和小于 $F$，同余只能是相等。若 $r>0$，就有 $A^r=10^{x-y}$，对素数 2 取赋值得 $r\mid x-y$，从而 $A$ 是 10 的幂，矛盾。故 $r=0$ 且 $x=y$，两点相同。下标只有 $h$ 种余数，得到结论。

[PowerOrder.lean](PowerOrder.lean) 的 `small_common` 还允许 $10^x$ 与 $10^y A^r$ 有一个和 $F$ 互素的公因子 $P$。这时它们的绝对值之和小于 $FP$ 就够了，因为 (2) 也在模 $P$ 下成立。[OrderBound.lean](OrderBound.lean) 的 `quadratic` 把上述计数和同余结合起来。

## 3. 利用 $74$ 中的因子 2

两族均可使用 $u=5,v=9$ 和 $2\cdot10^{18t+1}\le F$ 这个条件，得到 $h\ge135t^2$。$37^5<10^9$，直接应用前面引理即可。对 $74$，用 [OrderShear.lean](OrderShear.lean) 的 `even74`，证明如下。

保留原来的点集，分配的余数加上 $3t-\lfloor 3j/10\rfloor$。若两点余数相同，仍设 $r=l-j\ge0$，置
$$
 s=\lfloor 3l/10\rfloor-\lfloor 3j/10\rfloor,\quad
 x=\max(i+s-k,0),\quad y=\max(k-i-s,0),\quad w=\min(x,r).
$$
仍有 (2)，且两边均被 $2^w$ 整除。因 $F$ 整除一个奇数，可用第 2 节的加强。

由行的范围及 $5(k-i)+9r<90t$，有
$$
 x<18t+0.3r+1,\qquad r<10t,\qquad
 y-x <18t-2.1r+1 .
$$
因此 $100x<100(18t+1)+30w$。当 $w=r$ 时直接用第一式，$w=x$ 时用 $x\le r<10t$。另有
$$
 100y+187r<100(18t+1)+30w .
$$
若 $x=0$ 用第三式即得。若 $y=0,w=r$ 则 $157r<1800t$。若 $y=0,w=x$，则由第三式有 $187r-30x<124r+540t+30<1800t+100$。

计算 $74^{100}\le10^{187}$ 和 $2^{100}\ge10^{30}$ 后，上面两个界说明 $10^x$ 与 $10^y74^r$ 均严格小于 $10^{18t+1}2^w$。故这次分配也没有重复。

最后，由 $n\ge10^{102225}$ 和 $n\le2401q$，可取 $F=q,\ t=5678$。两族都得到 $h\ge135\cdot5678^2=4\,352\,357\,340$。


有关两个素因数的数值界，[二项式同余](Binomial.md)在同样假设下把 $1/q$ 的循环节下界提高到 5,581,375,800 位，并对任意符合大小条件的前缀给出依赖于 $q$ 位数的公式。

