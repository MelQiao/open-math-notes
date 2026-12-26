# 当分母本身整除商

设 $m\ge2,\ P=m-10$ 为素数，$A=a(m),\ H=P-1$。只要求每个
$$
 Q_t=\frac{A10^{r+1+Ht}+1}{P},\quad t\ge0
$$
都是整数。给定首项的整除性后，因 $P$ 与 10 互素，费马小定理已保证这一点。这里甚至无需假定 10 是模 $P$ 的原根。

**判据。** 下列条件等价。

1. $P$ 整除每个 $Q_t$。
2. 存在相邻的两项都被 $P$ 整除。
3. $10^{P-1}\equiv(-A)^{P-1}\equiv1\bmod P^2$。

如果三条都不成立，$P$ 要么从不命中，要么命中下标恰好占模 $P$ 的一个类。这个例外值得单独检查，因为直接在模 $P$ 下考察分子永远只能看到 0。

## 1. 除过分母之后的递推

令 $W=(10^H-1)/P$。将两项分子相减，得到
$$
 Q_{t+1}+W=10^H Q_t,\qquad Q_t+t W\equiv Q_0\bmod P .
$$
[DenominatorHit.lean](DenominatorHit.lean) 中的 `denominator_walk` 和 `denominator_stride` 给出后一式以及在 $P\mid Q_t$ 时的完整同余类判别
$$
 P\mid Q_s \quad\Longleftrightarrow\quad P\mid W
      \quad\text{或}\quad s\equiv t\bmod P .
$$
若 $P\nmid W$，还能直接解出 $t\equiv Q_0 W^{-1}\bmod P$，所以此时一定命中。若 $P\mid W$，要么全命中，要么全不命中。

## 2. 为什么只需检查两个幂

模 $P^2$ 时记 $z=P Q_t$。有 $z^2=0$。当 $10^H\equiv1\bmod P^2$ 时，
$$
 (-A)^H\equiv(-A10^{r+1+Ht})^H=(1-z)^H
 \equiv1-Hz\equiv1+P Q_t\bmod P^2 .
$$
这给出第 3 条推出第 1 条。若有两个相邻命中，递推立即给出 $P\mid W$，故 $10^H\equiv1\bmod P^2$。在上式中用已经命中的那一项，得到第 3 条。第 1 条当然推出第 2 条。[DenominatorPower.lean](DenominatorPower.lean) 中的 `denominator_lift`、`denominator_both` 和 `denominator_always` 使用 DeepMind 原定义核验这些等式及等价关系。

若存在第 1 种情形，所有超过 $P$ 的商都不是素数。这个判据不声称所有优选前缀都避开了这种情形。

## 3. 其他素数的周期与幂剩余

若 $p\ne P$ 为素数且 $p\mid Q_t$，记
$$
 o=\operatorname{ord}_p(10),\quad I=(p-1)/o,\quad
 g=(o,H),\quad k=o/g .
$$
则有
$$
 p-1=Igk,\qquad p\mid Q_s\Longleftrightarrow s\equiv t\bmod k .
$$
对每个 $D\mid I$ 和 $d\mid k$ 还有
$$
 dgD\mid p-1,\qquad
 \exists u,v\in\mathbb F_p,\quad u^D=10,\quad v^D=-A .
$$
事实上 $p$ 与 10 互素，$-A$ 是 10 的逆幂。10 所生成的子群包含于所有 $D$ 次幂构成的子群。这里甚至允许任意正步长 $H$，只要所有商都是整数。[HitStride.lean](HitStride.lean) 的 `hit_stride` 和 [HitIndex.lean](HitIndex.lean) 的 `hit_index` 给出这些算术步骤。[对同一个前缀的覆盖结论](IndexCover.md)还需要外部数域结果及纸面估计。
