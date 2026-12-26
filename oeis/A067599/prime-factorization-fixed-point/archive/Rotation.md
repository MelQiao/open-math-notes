# 整体重复时，每个素因数都不能太长

设 $n\ge2$ 是不动点，$n$ 由同一个 $f$ 位数字块 $W$ 重复 $b$ 次组成，$f,b\ge1$。若 $p\mid n$ 为素数，位数为 $k$，则
$$
 \boxed{k^2\le 2f^2 b.}
$$
若 $k>f$，对每个使 $10^H\equiv1\bmod p$ 的正整数 $H$ 都有
$$
 \boxed{k^2\le 2fH.}
$$
例如把一个 20 位的块重复一万次，假想解的任何素因数都至多有 2,828 位。结论不要求 $W$ 是素数，也不要求 $f$ 是最短周期。[TileOrder.lean](TileOrder.lean) 的 `all_lengths` 和 `rotation_length` 对应这两条不等式。

## 1. 从素因数的数字串读出两个整数

记 $V=10^f-1$。因 $n= W(10^{fb}-1)/V$，有 $Vn+W=W10^{fb}$。每个素因数都原样出现在 $a(n)=n$ 中。设其后还剩 $x$ 位，由 [TileExtract.lean](TileExtract.lean) 的 `read_entry`，有
$$
 1\le C\le V,\qquad C10^x\equiv W\bmod V,\qquad Vp+C=A10^k .
$$
由 $p<10^k$ 得 $1\le A\le V$。若 $k\le f$，第一条不等式已成立。以下 $p\ge10^f>V$，于是 $p$ 不整除 $W$，因此 $10^{fb}\equiv1\bmod p$。只需证明第二条，然后取 $H=fb$。

## 2. 为什么两个端点不能相差十的整数次幂

如果 $A=C10^t$ 或 $C=A10^t$，其中 $t\ge0$，就有
$$
 Vp+C=C10^j
$$
对某个 $j\ge0$ 成立。在后一种情形，由 $A10^t=C\le V<10^k$ 知 $t<k$。对 $Vp$ 与 $VC$ 取最大公因数。因 $\gcd(p,C)=1$，可得
$$
 V=\gcd(Vp,VC)=C\,\gcd(10^j-1,10^f-1)=C(10^g-1),\qquad g=\gcd(f,j)>0.
$$
记 $t'=x\bmod g$。由 $C10^x\equiv W\bmod V$ 和 $0<C10^{t'}<V$，得 $W=C10^{t'}$。于是
$$
 (10^g-1)n+10^{t'}=10^{fb+t'}.
$$

若 $t'=0$，则 $C=W\ge10^{f-1}$，故 $g=1$。这时 $n$ 全由 1 组成，已[排除](Tiles.md)。若 $t'>0$，则 $2\mid W$，因此编码里必须出现素因数 2。上式却使 $n$ 仅由 0 和 1 组成。具体地，对这个数字 2 再用一次 `read_entry`，所得的 $C'$ 必满足 $1\le C'\le10^g-1$，它乘以 10 的某次幂后模 $10^g-1$ 等于 $10^{t'}$。于是 $C'$ 本身也是 10 的幂，而 $10\mid2(10^g-1)+C'$ 又要求 $C'$ 末位为 2。矛盾。见 [RotationSparse.lean](RotationSparse.lean) 和 [RotationLength.lean](RotationLength.lean)。

## 3. 数一数不同的余数对

任取 $0\le u,v<k$，置 $s=\lfloor(u+v)/(2f)\rfloor$。考虑映射
$$
 (u,v)\longmapsto \big((u+v)\bmod 2f,\quad ((k+f)s-u)\bmod H\big).
$$
若两对具有同一个像，交换它们使 $d=s-s'\ge0$，并令 $t=u-u'-fd$。那么
$$
 v-v'=fd-t,\qquad fd+|t|=\max(|u-u'|,|v-v'|)\le k-1,\qquad kd\equiv t\bmod H.
$$
由 $A10^k\equiv C\bmod p$ 可得 $A^d10^t\equiv C^d\bmod p$。若 $t<0$，把幂移到右边。两端是正整数，至多 $10^{fd+|t|}\le10^{k-1}<p$，所以相等。若 $d>0$，在 2 处取赋值得 $d\mid t$，因此 $A,C$ 相差 10 的整数次幂，与第 2 节矛盾。故 $d=0$，进而 $t=0$。两对相同。

映射是单射，因此 $k^2\le 2fH$。见 [RotationBox.lean](RotationBox.lean) 的 `Box.bound`。这个估计也可用于 [五位周期证明](Pentad.md) 第 2 至 3 节中不同的 $H$。
