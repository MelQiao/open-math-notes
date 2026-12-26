# 最多四个不同素因数时，最大素因数只出现一次

设 $a(n)=n,\ n\ge2$，其中 $a$ 是 [A067599](https://oeis.org/A067599) 的十进制拼接函数。以下结论没有位数上限。

* 若 $n$ 至多有四个不同的素因数，则它的最大素因数的指数是 1，且 $n$ 的末位是 1。
* 所以，若 $n$ 的末位不是 1，它至少有五个不同的素因数。

[SmallSupport.lean](SmallSupport.lean) 中的 `small_support` 和 `five_of_digit_ne_one` 以原函数和 `n.primeFactors.card` 表述结论。证明按不同素因数的个数分类。一个素因数时，指数不可能超过 1，由 [Tail.lean](Tail.lean) 排除完全幂，素数自己也不满足等式。两个和三个素因数时，分别用 [TwoPrimes.lean](TwoPrimes.lean) 的 `classify` 和 [ThreePrimes.lean](ThreePrimes.lean) 的 `three_last`。下面证明剩下的四个素因数的情形。

## 1. 四个指数有多大

写 $n=p^u r^v s^z q^w$，其中 $p<r<s<q$ 为素数，指数均为正。记 $T(x)=10^{\ell(x)}$，$\ell(x)$ 是十进制位数。令 $R=T(r), S=T(s), Q=T(q)$。假设 $w\ge2$。用到两个先前的结论。

* [Powerful.lean](Powerful.lean) 的 `prime_once` 保证四个指数中至少有一个是 1。
* [Uniform.lean](Uniform.lean) 的 `fifteen_digits` 保证 $n\ge10^{15}$。

把 $A=pT(u)+u$ 记作第一块。非空后缀的编码小于其位权，故
$$
n<(A+1)R\,T(v) S\,T(z) Q\,T(w).
$$
利用 $A+1\le(p+1)T(u)\le 2pT(u)$ 和 $T(x)\le10x$，约去 $prsq$ 得
$$
p^{u-1}r^{v-1}s^{z-1}q^{w-1}\le2000T(u)T(v)T(z)T(w). \tag{1}
$$
对任意 $x\ge2,e\ge1$ 有 $T(e)\le10x^{e-1}$。因此每一块都有 $x^{e-1}\le2\,000\,000T(e)$。若 $e\ge100$，则 $2^{e-1}>20\,000\,000e$，矛盾。由此 $T(e)\le100$，$x^{e-1}\le200\,000\,000$ 且 $e\le28$。见 [FourBase.lean](FourBase.lean)。

## 2. 最大素因数的指数为 2

$q$ 是奇素数，所以末尾的 $10q+2$ 和更早的所有位对 4 取模都为零，必有 $p=2,\ u\ge2$。设 $M=2^u$，此时 $A=2T(u)+u$，直接检查 $2\le u\le28$ 有 $A+1\le6M$。于是 $v,z$ 至少一个为 1。

### 2.1 两个中间素因数都只出现一次

由第 1 节的编码上界，
$$
M q^2 < 100000(A+1)Q,\qquad q^2<600000Q.
$$
先用 $Q\le10q$ 得 $q<6\,000\,000$，再用 $Q\le10^7$ 得 $q<2\,500\,000$。

给定 $u,q,R,S$，把两个未知的素数合在一个整数 $Y$ 里。取
$$
F=q^2,\quad D=100Q,\quad C=10Q+10q+2,\qquad
B=(10AR+1)S,\quad Y=B+10rS+s .
$$
拼接等式恰为
$$
MFrs=DY+C. \tag{2}
$$
$F$ 与 $D$ 互素，故 $Y\equiv-CD^{-1}\pmod F$。又因 $Frs$ 为奇数，$\gcd(D,2M)\mid C+M$，可先用这个条件删去部分 $u$。剩下只需在
$$
B+RS\le Y<B+10\min(R,q)S
$$
中按步长 $F$ 检查同余类。每个 $Y$ 唯一还原 $r=\lfloor(Y-B)/(10S)\rfloor,\ s=Y\bmod S$。用这个略放宽的范围也没有任何满足 (2) 且能通过素因数必要条件的候选。

[FourLift.lean](FourLift.lean) 给出检查器，[FourLiftSound.lean](FourLiftSound.lean) 和 [FourSquare.lean](FourSquare.lean) 证明它不会漏掉真解。逆元必须通过乘法回检，循环用完 128 次后还要检查已越过区间上端，任何一项失败都会使证书不成立。[FourLiftCheck.lean](FourLiftCheck.lean) 在 Lean 内核中验算。

### 2.2 只有一个中间素因数只出现一次

把另一个中间块写为 $x^e$，$e\ge2$，余下的素数为 $y$。对两种次序都能用同一上界。令 $X=T(x), E=T(e), Y=T(y)$。由 $T(y)\le10y$ 得
$$
P:=M x^e q^2<1000(A+1)XQE.
$$
用 $E\le10 x^{e-2}$ 得 $x^2q^2<60000XQ$。故 $xq<6\,000\,000$，$x<4099$，$q<2\,500\,000$。给定 $u,q,x,e,Y$ 后方程对 $y$ 是线性的。

* $x<y$ 时，$(P-100Q)y=100Q((AX+x)E+e)Y+10Q+10q+2$。
* $y<x$ 时，$(P-100QXE)y=100QXE\,A Y+10Q((X+x)E+e)+10q+2$。

右边为正，故系数也必须为正。检查整除、商的位数和素性必要条件即可。[FourSide.lean](FourSide.lean)、[FourSideSound.lean](FourSideSound.lean) 和 [FourSideCheck.lean](FourSideCheck.lean) 分别实现、证明和核验这一步。[FourLow.lean](FourLow.lean) 合并两种情形。

## 3. 最大素因数的指数至少为 3

若 $q<101$，四个素数都至多两位。四个指数都至多两位，且其中至少一个只有一位，编码至多 15 位，与 $n\ge10^{15}$ 矛盾。故 $q\ge101$。第 1 节的界先给出 $w<10$，再由 (1) 得
$$
q^{w-1}\le20\,000\,000,\qquad
x^{e-1}q^{w-1}\le2\,000\,000T(e)
$$
其中 $x^e$ 是前三块之一。于是 $w\in\{3,4\},\ q<4473$。若 $x\ge3,\ e\ge10$，则 $3^9\cdot101^2>200\,000\,000$，矛盾。若 $x=2$，由末位为偶数得 $w=4$，再用 $2^9\cdot101^3>200\,000\,000$，同样矛盾。所有指数都只有一位。若 $q\ge1000$ 且 $z\ge2$，则 $s\le20$，前三个素数都至多两位，整个编码至多 14 位，也不可能。这些界在 [FourHighBound.lean](FourHighBound.lean) 中证明。

令 $B$ 为前三块的完整编码。因 $p<q$ 且 $R,S\le Q$，有 $B<1000qQ^2$。令 $F=q^w$。

* $q<1000$ 时取 $Y=B,\ D=10Q,\ C=10q+w$。
* $q\ge1000$ 时已知 $z=1$，取 $B=10Y+1,\ D=100Q,\ C=10Q+10q+w$。此时 $Y<100qQ^2$。

两种情况下都有 $F\mid DY+C$。按同余类恢复 $Y$，将 $B$ 从右向左按可能的位数拆开，检查 $p^ur^vs^z=(DY+C)/F$。和上一节一样，检查器要验证逆元和区间覆盖，只有通过验证的步长和起点才被接受。[FourHigh.lean](FourHigh.lean)、[FourHighSound.lean](FourHighSound.lean)、[FourUpper.lean](FourUpper.lean) 和 [FourHighCheck.lean](FourHighCheck.lean) 完成这一支。

## 4. 结论与边界

[FourFinish.lean](FourFinish.lean) 和 [FourPrimes.lean](FourPrimes.lean) 的 `four_last` 合并两个分支，证明 $w=1$。上述筛子允许一部分合数通过，证明只要求每个真素数都不会被误删。三份数值证书和结论都经过 Lean 编译及 `leanchecker` 单模块复核。

仍须处理 $w=1$。此时仅靠上述方法不能给 $q$ 的位数设上限。[追加最大素数的同余式](Progression.md) 说明了其中的困难。
