# 一个能预先吸收分母的二次同余

考虑原题的前缀 $m=3^{14}u\ell$，$u,\ell$ 是依次增大的两个素数。为了让
$$
 Q_d=\frac{a(m)10^{d+1}+1}{m-10}
$$
成为整数，需要分母的每个素数幂同时整除分子。这里构造一个可以任意大的整数 $D$，使 $D$ 在分母中出现后，分子这一侧只需给 $d+1$ 加上模 $O(\log D)$ 的限制。[短区间构造](ShortCycle.md)再处理其余因子及商的筛选。

## 1. 使分子对一整类位数都能被 $D$ 整除

令 $g=3^{14}=4782969$，$G=gu$，$Y=10^s$，$X=10^N$，$2\le s<N$，其中
$$
 0.39Y\le u\le0.40Y,\qquad 0.3X\le \ell\le0.7X.
$$
由[编码恒等式](VariablePrefix.lean)，
$$
 A=a(m)=(3140Y+10u+1)10^{N+1}+10\ell+1,\quad
 B=m-10,\quad 10A<B\le100A,
$$
$$
 GA=10B+H,\qquad H=G(3140Y+10u+1)10^{N+1}+G+100 .
$$
若 $D\mid B$ 且 $10^s,10^{N+1},10^{d+1}$ 都等于 $1\bmod D$，则
$$
 G(A10^{d+1}+1)\equiv H+G\equiv
 F(u):=10g u^2+3143g u+100\bmod D.
$$
因 $(G,10)=1$，$(G,D)=1$ 自动成立。于是只需解 $F(u)=0\bmod D$。判别式为
$$
 (3143g)^2-4000g=gC,\qquad C=47248315331081.
$$
$g=2187^2$，$C$ 是素数，$C\equiv1\bmod4$。在 [PrefixPrime.lean](PrefixPrime.lean) 中用 Lucas 证书核验了素性。

**构造。** 任取整数 $t\ge0$，定义
$$
 k=1+(C-1)t,\qquad n=k C^2,\qquad
 D=\sum_{i=0}^{C^2-1}10^{ki}=\frac{10^n-1}{10^k-1}.
 \tag{1}
$$
$n$ 为奇数，$10^n\equiv1\bmod D$，$D\equiv C^2\equiv1\bmod3$，且 $10^{(C^2-1)k}\le D<2\cdot10^{(C^2-1)k}$。这个初始尺度很大，下面只用渐近结论。

**断言。** 存在模 $D$ 的单位类 $u_0$，使 $F(u_0)\equiv0\bmod D$。因此若
$$
 u\equiv u_0\bmod D,\quad D\mid B,\qquad n\mid s,\ N+1,\ d+1,
 \tag{2}
$$
就有 $D\mid A+1$ 和 $D\mid A10^{d+1}+1$。

证明如下。若素数 $r\mid D$，则 $10^k$ 在模 $r$ 下的阶整除 $C^2$。若 $10^k\equiv1\bmod r$，几何和给出 $r\mid C^2$，故 $r=C$。但费马小定理给出 $10^k\equiv10\bmod C$，矛盾。因此该阶被 $C$ 整除，特别是 $r\equiv1\bmod C$。二次互反律给出
$$
 \left(\frac Cr\right)=\left(\frac rC\right)=1 .
$$
这一步见 [PrefixPeriod.lean](PrefixPeriod.lean) 的 `large_order` 与 `disc_square`。

不需要 $D$ 无平方因子。若 $x^2\equiv C\bmod M$，$M r\mid D$ 且 $r\mid M$，写 $w=(C-x^2)/M$。取 $b$ 满足 $2xb\equiv w\bmod r$ 即得 $(x+Mb)^2\equiv C\bmod Mr$，因为 $r>C$ 且 $r\nmid x$。当 $r\nmid M$ 时直接用中国剩余定理。归纳得 $x^2\equiv C\bmod D$。[PrefixSquare.lean](PrefixSquare.lean) 的 `root_disc` 已核验这一提升。

现在解
$$
 20g u_0+3143g\equiv2187x\bmod D .
$$
每个 $r\mid D$ 都大于 $C$，所以 $40g$ 可逆。利用
$$
 (20g u+3143g)^2=gC+40gF(u)
$$
即得 $D\mid F(u_0)$。若 $r\mid (u_0,D)$ 则 $r\mid100$，矛盾。这证明了断言，见 [PrefixClass.lean](PrefixClass.lean) 的 `unit_root` 和 `class_fits`。

## 2. 其余因子如何给出一个步长

假设 $B=D\prod_{p\in\mathcal P}p$，$\mathcal P$ 为一组不同的素数，均与 $10D$ 互素。给定 $e=0,1$，设
$$
 d_*+1=n(e+2),\qquad h_p=(p-1)/2,\qquad h=\prod_{p\in\mathcal P}h_p .
$$
若 $10$ 为各 $p$ 的原根，$(2n,h_p)=1$，$h_p$ 两两互素，并且
$$
 \left(\frac{-GH}{p}\right)=(-1)^e\qquad(p\in\mathcal P),
 \tag{3}
$$
则 $-GH10^{d_*+1}$ 在每处都是非零平方。这里用了 $n$ 为奇数及原根为二次非剩余。若 $v^2=-GH10^{d_*+1}\bmod p$，则 $w=G/v$ 满足 $A10^{d_*+1}w^2+1=0\bmod p$。$10^{2n}$ 生成阶为 $h_p$ 的平方子群，故 $p\mid A10^{d_*+1+2nj}+1$ 给出一个类 $j_p\bmod h_p$。合并得到 $0\le j_0<h$，使
$$
 d=d_*+2n(j_0+h i)\qquad(i\ge0) \tag{4}
$$
都给出 $d$ 位整数商。特别地，步长满足
$$
 D(2nh)\le2nB .
$$
[PrefixCRT.lean](PrefixCRT.lean) 核验了合并和步长界。[PrefixApply.lean](PrefixApply.lean) 的 `prefix_progression` 从原编码出发核验整条推论，假设中使用 (3) 推出的非零平方证人，并允许用 $h_p\mid\operatorname{ord}_p(10)$ 代替原根条件。这里保证一条可用数列，未要求它列出全部可行位数。

## 3. 除去 $D$ 后，怎样测试商的整除性

设 $B=DbP$，$q$ 是不整除 $10bP$ 的素数，可允许 $q\mid D$。记 $V=10^{d_*+1+2nj}$。对满足 (4) 的位数，
$$
 q\mid Q_d\quad\Longleftrightarrow\quad Dq\mid AV+1. \tag{5}
$$
等式右端在所有 $j\ge0$ 上都有意义。随 $j$ 变化，$V\bmod Dq$ 有一个不超过 $q$ 的周期。若 $q\nmid D$ 可用 $q-1$。若 $q\mid D$，写 $x=10^{2n}$，则 $x\equiv1\bmod D$ 且 $q\mid\sum_{i=0}^{q-1}x^i$，所以 $Dq\mid x^q-1$，可用 $q$。

固定 $u,b,V$，给 $P$ 加上 $Gi$，$\ell=(DbP+10)/G$ 相应增加 $Dbi$。即使 $\ell$ 未知为素数，也用第 1 节的一次式定义 $A$。在 $G\mid DbP+10$ 的前提下，$D\mid AV+1$，故
$$
 \frac{(A+10Dbi)V+1}{D}=\frac{AV+1}{D}+10bVi.
$$
系数 $10bV$ 在模 $q$ 下可逆，故给定一个可用的 $P\bmod G$，(5) 右端在模 $Gq$ 的 $q$ 个提升中恰好选中一个。这个说法在 $q=3,u$ 处以及 $q\mid D$ 时都成立。它还没对 $P$ 的素性等条件做限制。这里的周期及唯一性见 [PrefixSieve.lean](PrefixSieve.lean) 的 `joint_period` 与 `forbidden_lift`。
