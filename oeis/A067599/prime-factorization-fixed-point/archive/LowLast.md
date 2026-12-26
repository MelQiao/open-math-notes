# 最大素因数的负偏移与位数界

设 $a(n)=n$，写成 $n=M p^v q^e$，这里 $p<q$ 是最大的两个素因数，$M\ge1$ 的全部素因数小于 $p$，$v,e\ge1$。记 $\ell(x)$ 为十进制位数，$Q=10^t=10^{\ell(q)}$，$R=10^{\ell(p)}$。下面允许 $M$ 的素因数个数任意。

## 结论

若 $q$ 可以写成 $q=(uQ-b)/c$，其中 $b,c,u$ 为正整数且 $b\le10^w,\ c,u\le9\cdot10^w$，则

$$
 t\le\min\{162+2\ell(M),\,20+3\ell(M)\}+3w.
$$

例如 $q=11\ldots1$ 时取 $(b,c,u)=(1,9,1)$，于是 $w=0$。素数的整个十进制表示若是同一块的多次重复，也只能是这种情形，见[全 1 素数](Ones.md)。如 $q$ 有 317 位且全为 1，则去掉最大的两个素因数及其全部幂，剩下的 $M$ 至少有 99 位。

更一般地，若 $q$ 写成前缀 $P$、宽 $f>0$ 的块 $W$ 重复 $j$ 次、后缀 $S$ 的拼接，前后缀宽度分别为 $i,l$，总计 $t=i+fj+l$ 位，且

$$
 (10^f-1)S<W10^l,
$$

就可取 $w=i+f+l$。这个条件表示实际后缀对应的小数低于无限重复 $W$ 所给的小数，特别包括非零 $W$ 且后缀为空的情况。令 $V=10^f-1$，相应系数为

$$
 c=10^iV,\quad b=10^i(W10^l-VS),\quad u=PV+W .
$$

把拼接公式乘以 $V$ 后中间各项相消，即得 $cq+b=uQ$。若偏移改号，下面的正性论证就失去依据。另一种处理见[判别式方法](SplitScan.md)。

## 最后两个指数都为 1

先只假设 $e=1$，记 $m=Mp^v,\ A_0=a(M),\ A=a(m)$。由[末素因数方程](Progression.md)，

$$
 (m-10)q=10AQ+1,\qquad 10A<m-10\le100A.
$$

因此 $\gcd(q,Q)=1$。用 $cq+b=uQ$ 消去常数，得到正整数 $K$ 满足

$$
 bm+c=KQ+10b,\quad Kq=10bA+u,\quad
 10bcA+bK+cu=uKQ .
$$

再假设 $v=1$，有 $A=10A_0R+10p+1$，包括 $M=1,\ a(1)=0$。拼接可知 $Mpq>100pQ$，所以 $uM\ge100c$。把两个素数同时消去，得

$$
 E+100bcMA_0R=(uM-100c)KQ,\qquad
 E=1000bc+10bcM+bMK+c(uM-100c)>0.
$$

写 $T=Q/R$，设 $b,c,u\le L$。由 $p<R$ 知 $KT\le bM+c\le(M+1)L$。逐项估计可得

$$
 E\le(M^2+12M+1000)L^2,\quad
 TE\le(1000+12M)(M+1)L^3.
$$

若 $T\le100$，因 $T$ 为 10 的幂，有 $Q\mid E$。若 $T\ge100$，则 $100R\mid E$，从而 $Q\le TE/100$。两种情况都给出

$$
 Q\le(M+32)^2 L^3.
$$

这一步不需要枚举 $M$，也没有判别式为完全平方数的例外。

## 末两项中至少一个指数大于 1

记 $D(z)=10^{\ell(z)}$。对素数 $p$ 和 $v\ge2$ 有 $D(v)^2\le100p^{v-2}$。当 $v$ 为一位数时直接成立，$v\ge10$ 时由 $v^2\le2^{v-2}$ 归纳可得。若 $e=1,v\ge2$，利用拼接和前缀范围，

$$
 m\le100(A+1)\le100(A_0+1)R D(v),\qquad
 M m\le 10^8(A_0+1)^2.
$$

第二式来自第一式两边平方，再用 $R\le10p$，约去 $p^v$。上节 $K\ge1$ 给出 $Q\le bm+c$。

若 $e\ge2$，直接由 $Mp^v q^e\le(A_0+1)R D(v)Q D(e)$ 和 $R D(v)\le100p^v,\ Q D(e)\le100q^{e-1}$ 得到 $M Q\le10^5(A_0+1)$。综上，存在重复时总有

$$
 M Q\le 10^8 b(A_0+1)^2+Mc .
$$

## 控制前缀编码的大小

对每个 $M\ge1$ 都有

$$
 a(M)+1\le2500000 M^2,\qquad (a(M)+1)^2\le10^{154}M^3 .
$$

两式只用到了各块的长度。第一式沿用 [Weight.lean](Weight.lean) 中的乘积估计。第二式用每个素数最多贡献一次的因子
$\max(1,(10D(p))^2/p^3)$。指数为 1 时这是定义，指数更高时由 $D(v)^2\le100p^{v-2}$ 得到同样的上界。$2155\le p<10^4$ 时 $p^3\ge10^{10}$，$p\ge10^4$ 时 $D(p)\le10p$，所以只需乘到 2154。[CodeConstants.lean](CodeConstants.lean) 保留 $2\le p<2155$ 且与 $\min(47,p-1)!$ 互素的项，证明其中包含所需的每个素数，再由内核用整数乘积验证上界。

因此有重复时同时成立

$$
 Q\le10^{162}bM^2+c,\qquad
 Q\le625\cdot10^{18} b M^3+c .
$$

结合没有重复时的二次界，代入 $L=9\cdot10^w$ 和 $M<10^{\ell(M)}$，取 10 的整数幂即得开头的位数界。

## Lean 对照

- [LowLast.lean](LowLast.lean) 推出消元式和正性，[LowSquare.lean](LowSquare.lean) 完成二次界。
- [CodeNorm.lean](CodeNorm.lean) 证明三次方估计，[LowPower.lean](LowPower.lean) 处理重复指数，[LowEither.lean](LowEither.lean) 组合两支。
- [LowDigits.lean](LowDigits.lean) 的 `digits`、`repunit`、`repeated_word` 给出位数结论，[LowWord.lean](LowWord.lean) 的 `short` 处理带前后缀的拼接。以上定理都从上游的 $a$ 出发。它们只约束可能的解，尚不能排除所有 $M$。

