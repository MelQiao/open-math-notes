# 从中间的重复块读回真正的末素数

设 $n\ge2$ 是不动点，$s$ 是它的素因数中指数为 1 的个数。定义
$$
 T(s,L)=384+64s+(16s^2+1)L .
$$
下面两条判据都允许真实的素因数跨过重复块边界。它们没有预设 $n$ 的前缀是哪几个因素的编码。

**重复块判据。** 取十进制的写法 $n=P\,W^t\,S$，这里 $W^t$ 表示连续写 $t$ 份 $W$。块宽 $f\ge1$，结尾有 $l$ 位，两端分别最多 $H$ 位。允许块和结尾有前导零，允许一端或两端为空，要求 $P+W>0$。令
$$
 b=10^f-1,\quad g=\gcd(b,W),\quad D=ft+l .
$$
若 $D\ge T(s,f+H)$，最大素因数 $q$ 必须只出现一次，且
$$
 \boxed{\displaystyle \frac{n}{q}=10+\frac b g,\qquad
 S=2+\left\lfloor\frac{W10^l}b\right\rfloor .} \tag{1}
$$
因此只看**一份** $W$ 就知道余因子，不必先分解 $n$。结尾也只需知道长度。比如 $l=0$ 时等式要求 $0\ge2$，故这个长度范围内不能一直重复到个位。$W=0$ 或全是 9 时 $b/g=1$，亦不可能。

[ClearWord.lean](ClearWord.lean) 中的 `Clear.word` 还证明 $\operatorname{ord}_{n/q-10}(10)\mid f$。[ClearCycle.lean](ClearCycle.lean) 的 `Clear.sixty` 给出 $f\ge60$。用[额外整数计算](Periods.md)可改进为 $f\ge199$。若 $f=199$，同一计算强制 $n/q=2401$。判据中的 $s$ 可以换成任意已知的上界。对于 $s$ 没有上界的情形，另有[渐近结果](SparseEnds.md)，两者的适用条件不同。

## 1. 更一般的情形

取 $L\ge1$，整数 $1\le b,K<10^L$ 和 $|G|<10^L$，假设
$$
 bn=K10^D+G,\qquad D\ge T(s,L). \tag{2}
$$
则 $G>b$。而且 $n=mq$，$q$ 为最大的素因数，$q\nmid m$，$m\ge2$，并且
$$
 \boxed{m=\frac{10G}{G-b},\qquad b=(m-10)\gcd(b,G),\qquad G=m\gcd(b,G).} \tag{3}
$$
所以 $b$ 的每个给定值只允许有限个余因子。这个判据不能保证算出的 $n/m$ 为素数。

[ClearRecover.lean](ClearRecover.lean) 中的 `recover` 处理非负偏移，[ClearNegative.lean](ClearNegative.lean) 中的 `negative` 排除负偏移。[ClearDecode.lean](ClearDecode.lean) 中的 `decode` 统一使用自然数等式 $bn+X=K10^D+Y$，其中 $X,Y<10^L$，取 $G=Y-X$。若只有带符号的 $G$，将其正部和负部分别放在右侧和左侧即可。

## 2. 除最大素因数外，每个素因数都比较短

由 (2) 有 $10^{D-1}\le bn$，$n<10^{D+L}$。若最大素因数 $q$ 的指数至少为 2，[重复末项的上界](Length.lean) 给出 $n<10^{120+20s+2s^2}$，与 $b<10^L$ 和 $D$ 的下界矛盾。故 $n=mq$。素数本身的编码是 $10q+1$，所以 $m\ge2$。

任取 $p<q$ 整除 $n$，记 $k=\ell(p)$。我们将证明
$$
 k^2\le (6L+1)k+4LD . \tag{4}
$$
从 $n=a(n)$ 中找出素数 $p$ 这一段，写
$$
 n=(Y10^k+p)10^x+S,\qquad 0\le S<10^x,\quad k+x\le D+L.
$$
令 $F=b10^L$。若 $G<0$，或 $G\ge0$ 且 $k>L$，则
$$
 V=\frac{(bS-G)10^L}{10^x},\qquad Fp+V=U10^k,\qquad 0<U,V\le10^{2L}. \tag{5}
$$
整性来自 $10^{D+L}\mid(Fn-G10^L)$。$G\ge0$ 时，$S$ 包含整个末素数及其指数，故 $S>p\ge10^L>G$。$G<0$ 时正性直接成立。两种情况下均有 $bS-G\le (10^L-1)(S+1)$，从而 $V\le10^{2L}$，代入 $p+1\le10^k$ 得 $U\le10^{2L}$。负偏移时 (5) 对 $q$ 本身也成立。

### 非负偏移

$k\le L$ 时 (4) 显然。否则令 $j=\lfloor D/k\rfloor$，$z=D-kj$。由 $p\mid K10^D+G$ 以及 $U10^k\equiv V\pmod p$，以下两个正整数都是 $p$ 的倍数，
$$
 K V^j10^z+G U^j,\qquad K V^{j+1}+G U^{j+1}10^{k-z}.
$$
比较 $p\ge10^{k-1}$ 得 $k\le L+2Lj+z+1$，$z\le L+2L(j+1)+1$。相加并消去 $z$，再乘 $k$ 即得 $k^2\le(4L+2)k+4LD$。见 [PositiveFold.lean](PositiveFold.lean) 和 [ClearPositive.lean](ClearPositive.lean)。

### 负偏移

记 $J=-G>0$。此时上面的方法产生两个差，差可能等于零。下面证明如果两个不同的素数都太长，这个零值会迫使它们相等。

若 (4) 不成立，取 $T_0=\lfloor D/k\rfloor+1$，便有 $k>2L+4LT_0+1$。对 $p$ 或 $q$ 中的任一个 $r$，令 $i=\ell(r)\ge k$。此时 $i\le D+L\le2D$。取 $j$ 为离 $D/i$ 最近的正整数，平局时向上取整。于是
$$
 1\le j\le T_0,\qquad D+t=ij+z,\qquad 0\le t,z\le i/2 .
$$
对 $r$ 应用 (5)，得到
$$
 K V^j10^z\equiv J U^j10^t\pmod r.
$$
两边都小于 $10^{i-1}\le r$，因此相等。[ClearLift.lean](ClearLift.lean) 将它化为
$$
 \frac{K10^D}{J}=\left(\frac{U10^i}{V}\right)^j
 =\left(\frac{Fr+V}{V}\right)^j . \tag{6}
$$
由 $F+1\le10^{2L}$ 和 $i>2L+4LT_0+1$ 知 $(F+1)^{T_0}V<r$。特别地 $V<r$。将底数约为 $x/y$。它不可能是某个有理数的 $e$ 次幂，其中 $2\le e\le T_0$。否则 $x=u^e,\ y=v^e$，且 $u>(F+1)v$。令 $c=\gcd(Fr+V,V)$，便有
$$
 Fr=c(u^e-v^e)=(u-v)\,c(u^{e-1}+\cdots+v^{e-1}).
$$
右侧两个因数都严格大于 $F$，左侧含有素数 $r$，它整除其中一个因数，另一个就至多为 $F$，矛盾。见 [ClearPrimitive.lean](ClearPrimitive.lean)。

对 $p$ 和 $q$ 得到两种表示 (6)，指数分别为 $j_1,j_2$。令 $g=\gcd(j_1,j_2)$。比较约分后的分子和分母，第一底数必为有理数的 $j_2/g$ 次幂，第二底数必为 $j_1/g$ 次幂。两者只能都是一次幂，于是底数相等。记两处 (5) 中的 $V$ 分别为 $V_p,V_q$。这给出 $p V_q=q V_p$，与 $0<V_p<p$ 矛盾。见 [ClearUnique.lean](ClearUnique.lean)、[ClearDigit.lean](ClearDigit.lean) 和 [ClearNarrow.lean](ClearNarrow.lean)。这就证明了 (4)。

## 3. 余因子的总长度和最后一次同余

令 $t=s-1$，$i$ 为 $m$ 的最大素因数位数。[GapSupport.lean](GapSupport.lean) 的 `prefix_size` 给出
$$
 \ell(m-10)\le95+16s+ti.
$$
这里 $m>10$ 源于末素数方程 $(m-10)q=10a(m)10^{\ell(q)}+1$。取 $R=96+16s+ti$ 可得 $m<10^R$。由 (4)，$i\le7L+\sqrt{4LD}$，故
$$
 4ti\le D+(16t^2+28t)L,\qquad 2(R+L)+2\le D.
$$
第一式用了 $8t\sqrt{LD}\le D+16t^2L$。第二式把第一式代入，再用 $s=t+1$ 和 $D$ 的下界。详见 [ClearSize.lean](ClearSize.lean)。

于是 $bm<10^{R+L}$ 且 $bmq\ge10^{D-1}$，所以 $q>10^{R+L+1}$。在模 $10^{R+L+1}$ 下，将末素数方程乘 $bm$，将 (2) 乘 $m-10$，两者比较得
$$
 bm\equiv(m-10)G .
$$
两边的绝对值都小于 $10^{R+L}$，只能相等。因此 $G>0$，又有 $m(G-b)=10G$，故 $G>b$。末素数方程保证 $\gcd(m-10,10)=1$，从而 $\gcd(m-10,m)=1$。所以 $(b,G)$ 是互素整数对 $(m-10,m)$ 的同一正整数倍，得到 (3)。见 [ClearTail.lean](ClearTail.lean)。

## 4. 重复串和其他读法

回到 (1)。对 $b=10^f-1$ 有
$$
 bn+W10^l=(Pb+W)10^D+bS .
$$
 $b,Pb+W,W10^l,bS$ 都小于 $10^{f+H}$。取 $G=bS-W10^l$，由 $\gcd(b,10)=1$ 得 $\gcd(b,G)=\gcd(b,W)$。结合 (3)，
$$
 S-\frac{W10^l}b=\frac{m}{m-10}=1+\frac{10}{m-10}.
$$
因 $10a(m)<m-10\le100a(m)$，有 $m-10>10$，从而 (1) 成立。又 $m-10\mid b$，故 $\operatorname{ord}_{m-10}(10)\mid f$。

同一判据也能验证**候选所用的读法**。设 $M>10,\ 0<a(M)<M<10^H$，正整数 $Q$ 满足
$$
 (M-10)Q=a(M)10^D+1 .
$$
若 $n=MQ$ 真是不动点且 $D\ge T(s,2H)$，在 (2) 中取 $b=M-10,\ K=Ma(M),\ G=M$。式 (3) 强制 $m=M$，故 $Q$ 必为素数，且大于 $M$ 的所有素因数。这里并没有对 $a(M)10^D$ 是否为真幂作假设。这个推论是 [ClearRecover.lean](ClearRecover.lean) 的 `honest`。当 $s$ 未知时，可对照[不限制 $s$、限制前缀的论证](OtherReadings.md)。
