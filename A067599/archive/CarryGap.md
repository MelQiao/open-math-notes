# 两种不同读法迫使原数至少有多大

先固定[整数商](Progression.md)
$$
 B=m-10,\qquad A=a(m),\qquad 10A<B\le100A,\qquad
 BQ=A10^{d+1}+1,\qquad 10^{d-1}\le Q<10^d .
$$
于是 $n=mQ$ 的数字依次为 $A,Q,1$。假设 $n$ 是不动点，$Q$ 却是合数。令 $q$ 为 $Q$ 的最大素因数，且假设它比 $m$ 的所有素因数都大。其余素因数可以与 $m$ 的素因数重合或交错。记
$$
 t=\ell(q),\qquad X=10^t,\qquad R=Q/q.
$$

**结论。** 对每个固定 $\epsilon>0$，当 $q$ 充分大时，必有下列两种情况之一。

* $n>q^{13/4-\epsilon}$。
* 有整数 $0<C<B$，令 $Y=CX$，则
  $$
  Bq=Y+1,\qquad R=Y^2-Y+1,\qquad A10^{d+1}=Y^3 . \tag{1}
  $$

特别地，只要 $A$ 含有一个不同于 2 和 5、且在 $A$ 中的指数不是 3 的倍数的素因数，第二种情况就不会发生。对 $d<3t$，下界**不需要排除立方**。这个下界只针对第二种读法。原来的素数商 $Q=q$ 不受它约束。

证明第 1 节的进位公式及立方判据有 Lean 证明。其余部分是纸面推导，未在 Lean 中形式化。所有渐近估计对变化的 $m$ 一致。

## 1. 把进位写出来

最后一位是 1，故 $q$ 的指数是 1 或至少 11。后者有 $n\ge q^{11}$。以下只需考虑指数 1。由[末尾分解](TailWidth.md)有 $X\mid R-1$。因 $R>1$，写 $R=K X+1$，$K\ge1$。于是 $Q>X^2/10$，$d\ge2t$。定义
$$
 j=d+1-2t\ge1,\qquad W=10^j,\qquad V=10^{d-t}=WX/10 .
$$
由 $Bq\equiv1\bmod X$ 可写 $Bq=CX+1$，其中 $0<C<B$。把 $R$ 和 $Bq$ 相乘，再与 $BQ$ 比较，得
$$
 \boxed{\quad
 K+C=LX,\qquad KC+L=AW,\qquad Bq=LX^2-KX+1 .
 \quad} \tag{2}
$$
这里 $L$ 是正整数。[TailCarry.lean](TailCarry.lean) 证明这些进位中前两式以及所需的位数关系。又因为 $Kq<V$ 和 $Q=(KX+1)q$，有
$$
 K<W\le 110K,\qquad
 \boxed{a(mR)=A V+Kq} . \tag{3}
$$
第一个上界可从 $10^{d-1}\le Q<(KX+1)X$ 直接推出。第二式是把 $n$ 的两个编码都删去最后的 $q,1$。它不要求 $R$ 的素因数排在 $m$ 之后。

当 $B^2\le X,\ Q<q^4$ 时，必有 (1)。事实上 $C^2<X$，$C<X/2$，故 $K>X/2$，$W$ 是 10 的幂，必被 $X$ 整除。又 $R<q^3$ 给出 $K<X^2$，于是 $0<L\le X$。由 (2) 得 $L\equiv C^2\bmod X$，所以 $L=C^2$，代入得到 (1)。见 [TailCube.lean](TailCube.lean)。

若 $d\ge3t$，且 $n\le q^{13/4-\epsilon}$，则 $Q\ge X^3/10$ 迫使 $m\le10X^{1/4}$。当 $X$ 充分大时上述判据适用。下面只处理 $d<3t$。

## 2. 当整个数太小时，前缀中间只能是一段 0 或一段 9

由 $d<3t$ 有 $W\mid X$。令
$$
 E=X/W,\qquad P=KL .
$$
反设沿着一列 $X\to\infty$ 的例子有 $n\le q^{13/4-\epsilon}$。由 $K<W\le X$，当 $L\ge2$ 时 $C=LX-K\ge LX/2$。若 $L=1$，$K\le X/2$ 时也有此下界，而 $K>X/2$ 时，$C$ 未必这么大。先处理后一种可能。

若 $L=1,\ K>X/2$，则 $W=X$，$C^2\equiv1\bmod X$。$C=1$ 会给出 $A=1$，与 $m\ge2$ 矛盾。所以 $C>\sqrt X$，进而 $m>C$，$Q>K X^2/10$，与假设矛盾。

其余情形均有 $LX/2\le C <B\le 10C$。由 $Q>KX^2/10$ 知 $n>P X^3/20$。舍去有限项后，可取固定 $\delta>0$ 使
$$
 P\le X^{1/4-\delta} . \tag{4}
$$
再用 (2)，得到一个确切的整数
$$
 H=\frac{L-K^2}{W},\qquad |H|\le P,\qquad A=P E+H . \tag{5}
$$
这里利用 $K<W$。令 $h=\ell(1+|H|)$。从个位起按 0 编号，$A$ 的 $h$ 至 $\log_{10} E-1$ 位全部是同一数字，$H\ge0$ 时为 0，$H<0$ 时为 9。这个区间有至少
$(1/2+2\delta)t-O(1)$ 位，右端只余 $h\le(1/4-\delta)t+O(1)$ 位。

## 3. 这段数字一定落在很大的末素数里

先说明 $a(m)$ 里指数大于一的全部块只占 $o(t)$ 位。因 $m\ll LX$，不同素因数个数 $r=O(t/\log t)$，这由 $r!\le m$ 得到。记 $e_u=v_u(m)$。由 $m\asymp A$，
$$
 \sum_{u\mid m,\ u\ {\rm prime}}(e_u-1)\log_{10}u
 \le O(1)+2r+\frac19\sum_{u\mid m,\ u\ {\rm prime}}(e_u-1),
$$
其中用了 $\ell(e)\le1+(e-1)/9$。由于 $\log_{10}2>1/9$，左端为 $O(1+r)$。所以所有重复素因数的块连同指数总共只有 $O(1+r)$ 位。

第 2 节的区间没有数字 1，故至多与一个指数为 1 的块相交。若有两个，左边那个素数之后的 1 必然在区间内。去掉 $o(t)$ 位后，仍有至少 $(1/2+2\delta)t-o(t)$ 位属于同一个素数。它一定是最大素因数 $p$，因为它再往右只有 $h+o(t)$ 位，放不下一个更大的素数。于是写成
$$
 m=M p,\quad Z=10^{\ell(p)},\quad
 A=10 a(M)Z+10p+1,\quad H\equiv1\bmod 10 . \tag{6}
$$
这里 $M\ge2$，否则前缀范围不成立。区间从高位起至多损失 $o(t)$ 位，所以 $10 Z\ge E X^{-o(1)}$。令
$$
 F=\min(10Z,E),\qquad T=X/F .
$$
两个位权均为 10 的幂，$F$ 整除两者以及 $X$。下文反复使用
$$
 T\le K X^{o(1)},\quad p\ge (X/K)X^{-o(1)},\quad
 M\le P X^{o(1)},\quad P^3 X^{o(1)}=o(F). \tag{7}
$$
最后一条来自 $P^4/X\le X^{-4\delta}$。从 $R=KX+1$ 还有 $R<p^2$。此外 $p\nmid R$。事实上若 $R=U p$，则 $U\le K^2 X^{o(1)}$。由 (6) 和 (5) 得
$$
 10\equiv U(H-1)\pmod F .
$$
两边大小都为 $o(F)$，故 $U(H-1)=10$。因 $H\equiv1\bmod10$ 得 $H=11$ 且 $U=1$，这会给出 $R=p>q$，矛盾。

## 4. 若 $p$ 仍是 $mR$ 的最大素因数

由 $p\nmid R$ 知 $p$ 仍只出现一次。于是 $a(mR)\equiv10p+1\bmod 10Z$。结合 (3)、(5)、(6) 得
$$
 Kq\equiv H\bmod F,\quad
 10B\equiv b\bmod F,\qquad b=M(H-1)-100 .
$$
由于 $Bq\equiv1\bmod F$，有 $bH\equiv10K\bmod F$。由 (7)，$|bH|\le P^3 X^{o(1)}=o(F)$，所以
$$
 bH=10K .
$$
特别是 $|b|\le10K$。把 $10B=I F+b,\ Kq=J F+H$ 代入 (2)，其中 $I,J$ 是整数，$I\ll LT,\ J\ll KT$。常数项已相等，约去 $F$ 后有
$$
 I H+bJ+10K^2 T=(10K L T^2-IJ)F .
$$
左边绝对值仍至多为 $P^3 X^{o(1)}=o(F)$，故两边均为零。于是
$$
 (I H-bJ)^2=(10 K T)^2(K^2-4L).
$$
整数 $K^2-4L$ 是有理平方，故也是整数平方，存在正整数 $u,v$ 满足 $u+v=K,\ uv=L$。由 (5) 得
$$
 10\mid W\mid K^2-L=u^2+uv+v^2 .
$$
模 2 时这已要求 $u,v$ 同为偶数，和 $Kq\equiv H\equiv1\bmod10$ 矛盾。

## 5. 若 $mR$ 的最大素因数 $w$ 大于 $p$

此时 $R=U w$，且 $U<p$，因为 $R<p^2$。所以 $p,w$ 是 $mR$ 最后两个素因数，均只出现一次。记 $S=10^{\ell(w)}$。我们有
$$
 (10a(MU) Z+10p+1)10S+10w+1=A V+Kq . \tag{8}
$$

若 $V>10S$，令 $D=V/(10S)$，这是一个大于 1 的整数。取商 $J=\lfloor Kq/(10S)\rfloor$，则 $0\le J<D$。由 (8) 两边除以 $10S$ 取整，模 $F$ 得
$$
 (D-1)H+J\equiv0\bmod F .
$$
因 $S\ge Z$ 有 $D\ll K^2 X^{o(1)}$，左边绝对值为 $o(F)$，故 $(D-1)H+J=0$。这意味着 $H=0$ 或 $-1$，与 (6) 矛盾。

最后设 $V\le10S$。因 $Kq<V$ 且 $w<q$，$S\le V$。由 $V=WX/10$ 及 $S\le X$ 知 $K<W\le100$，$w\ge S/10\ge X/100$，$U$ 也有绝对上界。取 (8) 模 $V$ 得 $10w+1=Kq+iV$，$0\le i\le9$。乘上 $U$ 得
$$
 N X+10+U=UKq,\qquad N=10K-iUW/10 .
$$
$N$ 为有界整数，因 $q\to\infty$ 而最终为正。由 $q\mid LX^2-KX+1$，同乘 $N^2$ 并代入 $NX\equiv-10-U\bmod q$，得到
$$
 q\mid L(10+U)^2+K(10+U)N+N^2 .
$$
右边为正且 $\ll L=o(q)$，又是矛盾。至此排除满足 (4) 的序列。

**结论的适用范围。** 即使排除 (1)，本页也只排除有第二种读法且末素数过大的合数商。假如商本身是一个足够大的素数，原题仍由[前缀方程](Progression.md)立即得解，以上论证不会排除这样的素数。
