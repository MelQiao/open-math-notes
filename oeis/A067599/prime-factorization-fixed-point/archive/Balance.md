# 同位数的末尾素数不能同时过分重复

设 $n=m r_1\cdots r_s$，其中 $m\ge2$，$s\ge2$。素数 $r_1<\cdots<r_s$ 均大于 $m$ 的全部素因数，且都有 $k$ 位。前缀 $m$ 内部的指数和质因数个数均不限。记 $A=a(m)$，$\ell$ 表示十进制位数。

**定理。** 如果 $n$ 是不动点，把 $r_i$（$1\le i<s$）各自写成一段开头、一个非空数字块重复若干次、一段结尾。每个数字块只记一次，把所有开头、记下的数字块和结尾的总位数相加得 $b$。那么
$$
 k<2b+\ell(m)+\ell(A)+3s . \tag{1}
$$
开头、结尾可以为空。**最大素数 $r_s$ 不需要任何重复结构，且完全不计入 $b$。**

例如 $m=3^{12}=531441$，$A=312$，另有三个 1,000 位的素数。若是不动点，前两个大素数合起来至少要保留 492 位。这里不声称存在具有这组参数的不动点。

这个结论适用于任意多个末尾素数。更一般的位数关系见[不同位数的证明](PolynomialTail.md)。允许一个素数由多个重复区域组成、但限定前缀为素数幂的另一条结果见 [ManyWords.md](ManyWords.md)。

## 1. 精确估计

令 $X=10^k$。对 $1\le i<s$，只要有
$$
 c_i r_i=a_i X+b_i,\qquad 1\le a_i,c_i\le H_i,\qquad |b_i|\le H_i,
$$
其中参数均为整数，就有
$$
 X\le 100(A+1)10^s m\,20^{s-1}
       \left(s\prod_{i<s} H_i\right)^2. \tag{2}
$$

由[重复块的等比求和](Affine.md)，保留长度为 $h_i$ 时可取 $H_i=10^{h_i}$。结合 $20^{s-1}s^2\le100^{s-1}$ 和 $m<10^{\ell(m)}$、$A+1\le10^{\ell(A)}$，即得 (1)。

## 2. 为什么会有一个严格的正差

以下证明 (2)。设
$$
 P=\prod_{i<s}a_i,\quad C=\prod_{i<s}c_i,\quad B=\prod_{i<s}H_i,\qquad
 z=\frac1{10X},\quad d=\frac{s B}{PX}.
$$
反设 $X$ 超过 (2) 右边，则 $B<X$，$z\le d\le1/100$。因为 $X/10\le r_i<X$ 且 $|b_i|<X$，有 $a_i\le c_i\le20a_i$。于是 $C\le20^{s-1}P$。

将每个 $r_i/X$ 写为 $u_i(1+x_i)$。前 $s-1$ 个取 $u_i=a_i/c_i,\ x_i=b_i/(a_i X)$。置 $L=A+u_1$，取
$$
 u_s=\frac{10^s C L}{m P},\qquad 1+x_s=\frac{r_s}{X u_s}.
$$
这样 $m\prod u_i=10^s L$。另一方面，拼接的头两块给出
$$
 \frac{a(n)}{(10X)^s}=A+\frac{r_1}X+
      \left(1+\frac{r_2}X\right) z+g z^2,\qquad 1\le g\le 3 .
$$
其中 $g$ 包含第二个素数后的指数 1 和所有更低位的贡献。故
$$
 1+w=\prod_{i=1}^s (1+x_i),\qquad
 Lw=u_1 x_1+(1+u_2(1+x_2))z+gz^2 . \tag{3}
$$

由 $\sum_{i<s}|x_i|\le d$ 得 $L|w|\le |x_1|+3z$。$m\ge2$ 给出 $A\ge21$，因此 $|w|\le d$。前 $s-1$ 个 $(1+x_i)$ 的乘积与 1 的差不超过 $2d$，用乘法展开归纳即可。由 (3) 解出最后一项，有 $|x_s|\le4d$，于是 $\sum|x_i|\le5d$，$u_2\le2$。

现在考察只取一次项后产生的差
$$
 \Delta=L\sum_{i=1}^s x_i-u_1 x_1-(1+u_2)z.
$$
对 $|v|\le1/10$ 有
$$
 \frac{v^2}{5}\le v-\log(1+v)\le \frac32v^2.
$$
右边来自 $\log(1+v)\ge1-1/(1+v)$。左边把 $1+v$ 写成 $(1+v/2)^2$ 乘以 $(1+v)/(1+v/2)^2$，对两部分分别使用 $\log y\le y-1$。

利用 (3) 和对数的可加性，上述估计给出
$$
 \Delta\ge \frac L5(x_1^2+x_2^2)-\frac32 Lw^2+u_2 x_2 z+z^2.
$$
由 $(|x_1|+3z)^2\le10(x_1^2+z^2)$，$L\ge21$，有 $\frac32 Lw^2\le\frac57(x_1^2+z^2)$。又 $|u_2 x_2 z|\le 4x_2^2+z^2/4$。所以 $\Delta\ge z^2/28>0$。反向使用同一对数估计和 $\sum |x_i|\le5d$ 得
$$
 0<\Delta\le100L d^2. \tag{4}
$$

## 3. 分母迫使正差足够大

$10^s m P C X\,\Delta$ 是整数。前 $s-1$ 个 $x_i$ 的和以 $PX$ 为公分母，$L$ 和 $u_1$ 以 $C$ 为公分母。最大素数贡献的 $L(1+x_s)$ 等于 $mP r_s/(10^s C X)$。当 $s=2$ 时，$u_2$ 本身就是 $u_s$，$mPC$ 仍是它的一个分母。于是 (4) 给出
$$
 1\le 10^s m P C X\,\Delta
 \le 10^s m P C X\cdot100(A+1)\frac{s^2 B^2}{P^2 X^2}.
$$
代入 $C\le20^{s-1}P$ 就是 (2)，与反设矛盾。

## 4. 对应的 Lean 文件

* [BalanceLog.lean](BalanceLog.lean) 和 [BalanceGap.lean](BalanceGap.lean) 给出对数估计及严格的正差。
* [BalanceData.lean](BalanceData.lean) 和 [BalanceInteger.lean](BalanceInteger.lean) 处理有理参数和公分母。
* [BalanceCode.lean](BalanceCode.lean) 从原题证明拼接值的上下界。[BalanceJoin.lean](BalanceJoin.lean) 将不受限制的最后一个素数并入乘积。
* [BalanceLimit.lean](BalanceLimit.lean) 和 [Balance.lean](Balance.lean) 的 `bound` 合起来给出 (2)。[BalanceWords.lean](BalanceWords.lean) 的 `repeated_words` 给出 (1)。

