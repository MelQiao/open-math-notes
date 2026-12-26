# 当 $m-10$ 由同一个数字重复写成

记 $m\ge2$，$A=a(m)$，$B=m-10$。写 $R_h=(10^h-1)/9$。

**定理。** 若 $10A<B$ 且 $B\mid 10A\,10^d+1$，则 $B$ 不可能等于 $sR_h$，其中 $1\le s\le9,\ h\ge1$。这里允许任意非负整数 $d$，并且不要求商为素数。证明已在 [RepdigitCut.lean](RepdigitCut.lean) 和 [Repdigit.lean](Repdigit.lean) 中形式化，主定理是 `Progression.no_repdigit`。

## 1. 余因子的编码只能是全 1

若 $B=sR_h$，由[十进制分界](CofactorGap.md)的式 (4)，取 $u=s,V=9$，得到
$$
 A+10^t=kR_h,\qquad 0\le t<h,\qquad 0<10k\le9+s.
$$
于是 $k=1$。再由 $10A<sR_h\le9R_h$ 得 $R_h<10^{t+1}$。这就要求 $t=h-1$，所以
$$
 A=R_{h-1},\qquad R_h=10A+1.
$$
由 $A\ge21$，$A$ 的末位是 1。

## 2. 每个素因数只能是 11

任取 $p\mid m$ 为素数，设它有 $i$ 位。由于 $p$ 本身是编码的一段，$p=R_i$。而
$$
 9m=s10^h+90-s,\qquad 10^i\equiv1\pmod p,
$$
故 $p\mid s10^j+90-s$，其中 $j=h\bmod i$。若 $i\ge4$，分两种情况。

* $j\le i-2$ 时，$0<s10^j+90-s<10^{i-1}<p$。
* $j=i-1$ 时，乘 10 后得到 $p\mid s+10(90-s)$，右边为正且小于 900。

都不可能。$R_1=1$，$R_3=111$ 为合数，只剩 $p=11$。

## 3. 最后两位互相冲突

于是 $m=11^e$，且 $A$ 是把 11 和 $e$ 拼起来的数。故 $e\equiv1\bmod10$，进而
$$
 m=11^e\equiv1+10e\equiv11\pmod{100}.
$$
另一方面 $m=s(10A+1)+10$。看末位知 $s=1$，再看末两位知 $m\equiv21\bmod100$，矛盾。

## 4. 一个直接后果

设 $b=\ell(B)$。若 $10^b\equiv1\bmod B$，则 $B V=10^b-1$，其中 $1\le V\le9$。在同一个分界引理中取 $u=1,\ h=b$，得到 $10\le10k\le V+1$，因此 $V=9$。这与本定理矛盾。又因 $B\ge10^{b-1}$，任何可行前缀的候选位数间距都严格超过 $b$，对任意位数成立。这一步也已形式化，见 [PeriodStrict.lean](PeriodStrict.lean) 的 `period_strict`。[渐近结果](CofactorGap.md)在 $b$ 充分大时给出更大的间距。
