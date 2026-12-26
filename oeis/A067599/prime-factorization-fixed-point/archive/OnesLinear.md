# 最大全 1 素因数还会迫使哪些小素数出现

设 $a(n)=n$，最大素因数 $q=R_t=(10^t-1)/9$ 只出现一次，记 $n=mq,\ m\ge2$。由[余因子方程](Ones.lean)，有正整数 $K$ 满足
$$
 m=K10^t+1,\qquad Kq=10a(m)+1 .
$$
令 $l$ 是任意满足 $K<10^l$ 的非负整数，通常取 $K$ 的十进制位数。以下界对 $m$ 中的素因数个数、指数都没有限制。

**结论。** 如果 $t>16(l+3)$，则
$$
 K\equiv1\pmod{90},\quad
 \text{且存在素数 }i\le l+1,\quad R_i\text{ 是素数且 }R_i\mid m .
$$
由此，若 $m$ 没有全 1 的素因数，或者 $K\not\equiv1\bmod90$，则 $K$ 至少有 $\lceil t/16\rceil-3$ 位。$m$ 恰有 $t+\ell(K)$ 位。这一结论见 [OnesLinear.lean](OnesLinear.lean) 的 `repunit_linear`。

例如 $q$ 有 1031 位时，若 $K$ 至多 61 位，$m$ 必须含有至多 62 位的全 1 素因数。下面的求和公式在这类范围内更强。另有一条[不要求排除小全 1 素因数的渐近界](SparseEnds.md)，它没有给出有效起点。

## 1. 两个符号相反的同余式

写 $A=a(m)$。消去 $q$ 得
$$
 90A+(K+9)=K10^t.\tag{1}
$$
取任意素因数 $p\mid m$，令 $i=\ell(p)$，在 $A$ 的十进制表示中有
$$
 A=(P10^i+p)10^x+S,\qquad S<10^x .
$$
若 $i>l$，记 $j=i-l$。因 $A<10^{l+t}$，有 $j+x\le t$。把 (1) 模 $10^{j+x}$，先除去 $10^x$，得到
$$
 90p+c=b10^j,\quad c10^x=90S+K+9,\quad
 1\le b,c\le10^{l+2}.
$$
这里 $c\le K+99$，而 $b10^j\le90\cdot10^{l+j}+K+9$。

另一方面 $p\mid K10^t+1$。于是对任意正整数 $s$，
$$
 p\mid K c^s 10^{(t-sj)_+}+b^s10^{(sj-t)_+},
 \qquad z_+=\max(z,0).
$$
被整除的数严格为正。由大小得到 $i\le l+(l+2)s+|t-sj|+1$。将 $t/j$ 四舍五入为 $s$，有 $2|t-sj|\le j$，$2sj\le 2t+j$。代入并乘以 $j$ 得
$$
 \boxed{j^2\le2(l+2)t+(l+4)j.}\tag{2}
$$
$i\le l$ 时取 $j=0$ 也成立。对应的纯整数引理见 [SmallHeight.lean](SmallHeight.lean)，对 $m$ 中各个素数的应用见 [OnesSpan.lean](OnesSpan.lean)。

## 2. 落在中间的素数

由 (1) 令 $H=(K+9)/10$，则 $9A+H=K10^{t-1}$，$1\le H\le10^l$。如果 $x\ge l,\ x+i\le t-1$，同样的操作给出
$$
 9p+c=b10^i,\qquad c10^x=9S+H,\qquad 1\le b,c\le9.
$$
模 9 后 $b\equiv c\equiv H\equiv K$，所以 $b=c$，$p=cR_i$。

- 若 $K\not\equiv1\bmod9$，则 $c>1$，只能是 $p=c$ 为一位素数。这个值由 $K\bmod9$ 唯一确定，至多出现一个这样的素数块。
- 若 $K\equiv1\bmod9$，则 $p=R_i$。取 $0\le w<i$ 使 $i\mid t+w$。由 $p\mid K10^t+1$ 及 $10^i\equiv1\bmod p$ 知 $p\mid K+10^w$。若 $i\ge l+2$，有 $K+10^w<10^{i-2}+10^{i-1}\le R_i$，矛盾。

另外 $R_i$ 为素数迫使 $i$ 也为素数，因为 $d\mid i$ 时 $R_d\mid R_i$。以上见 [OnesInside.lean](OnesInside.lean) 和 [TileOnes.lean](TileOnes.lean)。

## 3. 加总所有块

令
$$
 \begin{aligned}
 E&=\ell(4(l+t)),\\
 C&= l+\left\lfloor\frac{l+4+\sqrt{(l+4)^2+8(l+2)t}}2\right\rfloor +E,\\
 I&=\{2\le i\le l+1:R_i\text{ 为素数},\ R_i\mid m\},\\
 U&=\begin{cases}
 \sum_{i\in I}(i+E)&K\equiv1\pmod9,\\
 1+E&K\not\equiv1\pmod9.
 \end{cases}
 \end{aligned}
$$
因 $2^v\le m<10^{l+t}<2^{4(l+t)}$，每个指数 $v$ 的位数至多为 $E$。由 (2) 每个素数连同指数共占至多 $C$ 位。于是
$$
 \boxed{t\le 1+l+2C+U.}\tag{3}
$$

具体地，从右向左读 $A$ 中的整块，设已读 $y$ 位，跟踪
$$
 F(y)=\min\big((t-1-l-2C)_+,\ (y-l-C)_+\big).
$$
读入一块时，若 $F$ 增加，则此前 $y\ge l$，且读完后至多 $t-1$ 位。该块中的素数一定满足第 2 节的条件。增加量至多为此块总长，每个素数只有一个块，故总增加量至多为 $U$。由 (1) 有 $10^{t-1}\le A10^C$，读完后 $F$ 达到上限。即得 (3)。见 [BlockSpan.lean](BlockSpan.lean)、[OnesEdge.lean](OnesEdge.lean)、[OnesTotal.lean](OnesTotal.lean) 的 `repunit_excess`。

若 $U\le1+E$，(3) 推出 $t\le16(l+3)$。为核对常数，反设 $t>16(l+3)$。由 $v+1\le10^v$ 可得 $E\le t/1000+4$。因 $t\ge15(l+2)$，两边平方可验
$$
 11\sqrt{(l+4)^2+8(l+2)t}\le4t+61(l+2)+4.
$$
将 (3) 展开并代入得 $7t\le105l+192+33E$，与前面的下界矛盾。因此 $t>16(l+3)$ 要求 $K\equiv1\bmod9$ 且 $I$ 非空。再由 $10\mid K+9$ 即得开头结论。

