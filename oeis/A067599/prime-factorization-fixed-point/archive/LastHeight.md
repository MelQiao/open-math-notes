# 末素数里只有一段重复时的有效下界

设 $n=Mrq$ 为不动点，$M\ge2$，$r<q$ 为两个最大的素因数，均只出现一次。记
$$
 k=\ell(r),\quad t=\ell(q),\quad i=t-k,\quad A=a(M),\quad H=M+100.
$$
在 $q$ 的十进制写法中选一段由相同数字块重复一次或多次组成的部分，保留一份，开头和结尾不动。设保留后的总长度为 $L$。允许选取的块以零开头，段的左右也可以是空的。

**定理。** 只要 $M$ 是素数幂，就有
$$
 \boxed{k\le 2L+21.} \tag{1}
$$
不限制 $q$ 比 $r$ 长多少。例如 $r$ 有 1,000 位，$q$ 即使长到一百万位，上述操作也必须留下至少 490 位。

**从首位开始重复。** 如果开头为空，也就是 $q$ 直接以宽 $f$ 的数字块的重复开始，之后留 $\ell$ 位任意尾巴，则对任意 $M$ 都有
$$
 \boxed{k\le 2(\ell(M)+f+\ell)+1.} \tag{1a}
$$
这里不必另外筛选判别式。第 3 节还给出一个适用于分母与 10 互素的分数的版本。

对一般的 $M$ 和任意开头，若
$$
 k>2(\ell(M)+L)+1, \tag{2}
$$
则必须同时有
$$
 \ell(M)\le i+4,\qquad i+5\le4\ell(M),\qquad
 H^2-4M^2A/10^i \text{ 是有理数的平方}. \tag{3}
$$
[有限筛选](SplitScan.md)排除了 $M\le10^{16}$ 时的 (3)。如果只用 Lean，这一步可以跳过，前两条仍有证明。

[LastPower.lean](LastPower.lean) 的 `last_power`、[LastWord.lean](LastWord.lean) 的 `last_split` 分别从 DeepMind 的原始定义证明 (1) 和 (2) 的后果，后者以两个正整数的和与积表述平方条件。下面解释为什么估计里可以完全去掉 $t$。

## 1. 分解和整除

用 $R=10^k,Q=10^t,T=10^i$，于是 $Q=TR$。由[重复块的等比求和](AffineBlocks.lean)，存在整数 $a,b,c$ 满足
$$
 c q=aQ+b,\qquad 0<a\le D,\quad |b|\le D,\quad 0<c\le D,\qquad D=10^L .
$$
由[末两项的方程](Progression.md)，有 $100A+100<M\le10000A+1110$，$A\ge21$，$M$ 与 10 互素，且
$$
 B=Mr-10,\quad P=Mq-100Q,\quad BP=M+10HQ+100 M A RQ.
$$
这里 $P\ge M Q/20$，因为 $q\ge Q/10$ 且 $M>2200$。另有 $(P,M)=1$，从 $BP$ 的式子也看出 $(P,10)=1$。

现在假设 $R>20(MD)^2$。由 $q>r\ge R/10$ 得 $D<q$。所以 $cq\le 10aq+D<(10a+1)q$，即 $c\le10a$。于是
$$
 U=Ma-100c>0,\qquad U\le MD,\qquad UQ+Mb=cP .
$$
将 $BP$ 的等式乘以 $T U^2$，把 $TR$ 换为 $Q$，再模 $P$ 代入 $UQ\equiv-Mb$，可得
$$
 P\mid M E,\qquad
 E=T U^2-10T H U b+100 M^2 A b^2.
$$
由于 $(P,M)=1$，有 $P\mid E$。[LastValue.lean](LastValue.lean) 和 [LastHeight.lean](LastHeight.lean) 用 [AffineHeight.lean](AffineHeight.lean) 的通用代入引理得到 $P\mid M T E$，再约去 $MT$。

## 2. 小整数必须为零

若 $E\ne0$，利用 $H<2M$、$T\ge1$ 和 $100A+100<M$ 得
$$
 \frac{MTR}{20}\le P\le |E|
 \le T(MD)^2(1+20+100A)< MT(MD)^2 .
$$
这与 $R>20(MD)^2$ 矛盾。关键在于两边都有同一个 $T$，因此 $i$ 允许任意大。故 $E=0$。

代入 $X=-10Mb/(TU)$ 就得到
$$
 M+T X(M A X+H)=0.
$$
若 $M$ 为素数幂，[有理根的排除](Affine.md)给出矛盾。于是 $R\le20(MD)^2$，再用 $M<10^{10}$ 得 (1)。

若 $M$ 任意，(2) 蕴含 $R>20(MD)^2$。上面的有理根给出 (3) 的平方条件。[首一二次方程](SplitScale.lean)和[位数估计](SplitChoice.lean)给出 (3) 中的另两个不等式。

对任意固定段数的情形，见[连续数字串及其重复](Window.md)第 4 节。

## 3. 为什么从第一位开始可以去掉平方例外

更一般地，设 $cq=aQ+b$，$a,c>0$，$b$ 是任意整数，$\gcd(c,10)=1$。则
$$
 \boxed{10^k\le20\big(M\max(a,|b|)\big)^2.} \tag{4}
$$
反设严格大于右边。此时 $q>r\ge10^k/10>10$，所以 $\gcd(b,10)=1$。第 1、2 节只用 $D\ge\max(a,|b|)$ 就推出 $E=0$，没有别处需要预先限制 $c$。因此
$$
 T\mid100M^2 A b^2,\qquad T\mid100 A.
$$
这里 $T=10^i$，且 $M$ 与 10 互素。

最后一个指数 $e$ 是正整数，设 $j=\ell(e)$。编码写作 $A=u10^j+e$，由于 $M$ 为奇数，指数左侧的素数至少是 3，故 $u\ge3$。若 $T\ge100\cdot10^j$，则 $10^j\mid e$，不可能。故 $10T\le100\cdot10^j$，且 $T\mid100e$，有
$$
 100 A=100u10^j+100e\ge31T.
$$
而 $E=0$ 要求 $4M^2A\le T(M+100)^2$。两式迫使 $31M^2\le25(M+100)^2$，与 $M>2200$ 矛盾。

对于重复块的值 $W$、尾巴的值 $S$，有
$$
 c=10^f-1,\qquad a=W,\qquad b=cS-W10^\ell .
$$
代入 (4)，用 $\max(a,|b|)\le10^{f+\ell}$ 即得 (1a)。无论尾巴相对重复块的自然延伸偏高还是偏低，证明都成立。

[LastStrip.lean](LastStrip.lean) 的 `strip_zeros` 和 `no_last_value` 证明上述整除与冲突，[LastUnit.lean](LastUnit.lean) 的 `last_unit` 和 `last_leading` 分别证明 (4)、(1a)。
