# 对任意分解的 16 位排除

[NarrowSixteen.lean](NarrowSixteen.lean) 中的 `DecimalFixedPoint.Narrow.sixteen_digits` 证明
$$
 n\ge2,\qquad a(n)=n\qquad\Longrightarrow\qquad 10^{16}\le n.
$$
也就是任何解至少有 **17 位**。它从 DeepMind 原定义出发，整个有限检查由 Lean 内核验证。与[外部计算的 29 位下界](Below28.md)相比，这里的范围更小，所需的信任也更少。

沿用[15 位以内的证明](Uniform.md)里按素因数递增阅读分解的做法。为节省内核对末素数的反复计算，先看已经确定的十进制区间内有没有恰当的倍数。

## 区间的两个端点都不能取

已读前缀的乘积为 $m$，编码为 $A$，剩余位权上限为 $W$。设还至少有一个块没有读。剩余块的真实总位权为 $P$，于是 $P\le W$。两者都是 10 的幂，故 $P\mid W$，而真实后缀的值 $S$ 满足 $0<S<P$。若为解，则
$$
 AW < n\frac WP = AW+S\frac WP < (A+1)W .
$$
中间整数必须被 $m$ 整除。这里乘上 $W/P$ 相当于向右补零，所以位数不足 16 的解也不会漏掉。

严格大于 $AW$ 的下一个 $m$ 的倍数，距 $AW$ 恰为 $m-(AW\bmod m)$。所以当
$$
 W+(AW\bmod m)\le m
$$
时，不可能再有解。即使等号成立，唯一可能的倍数也落在被排除的右端点。实际检查为 [NarrowScan.lean](NarrowScan.lean) 的 `empty`，证明见 [NarrowSpace.lean](NarrowSpace.lean) 的 `occupied`。

## 如何核对覆盖

[NarrowWalk.lean](NarrowWalk.lean) 证明递归保留每个真解。对不超过 47 的素数，用内核核对位表。对更大的素数，只要求它与 $2\cdot3\cdots47$ 中所有素数的乘积互素。通过这一关的数仍可能是合数。

[NarrowParts.lean](NarrowParts.lean) 按最小素因数和指数拆成分支。最小素因数为 2、3 时再按指数拆开，5、7 各自检查，然后是最小素因数至少为 11 的两个区间组。[NarrowSixteen.lean](NarrowSixteen.lean) 的 `check16` 合并全部分支，最后用 [NarrowBound.lean](NarrowBound.lean) 的 `interval_bound` 反推出位数下界。该步也单独处理了空分解和只有一种素因数的情形。
