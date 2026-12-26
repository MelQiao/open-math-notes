# 用数域上的三项 abc 限制指定的最大素数

这是一条**有明确外部前提**的推论。第 1 节写明需要采用的数域不等式。本文没有在本地重新验证该外部证明或形式化以下推导。

沿用[从右往左读编码](ReverseLast.md)的记号。设 $n=Mprq$ 是不动点，$M\ge2$，$p<r<q$ 是最后三个素因数，各出现一次。只要求
$$
 wq=u10^{t+1}+v,\qquad u,w\in\mathbb N_{>0},\quad v\in\mathbb Z\setminus\{0\},
 \qquad t=\ell(q) .
$$
置 $A=a(M),\ B=10+M+A+u+w+|v|$。

**结论。** 在第 1 节的前提下，有绝对常数使
$$
 \boxed{\ell(p)\ll\log B.} \tag{1}
$$
这里不要求 $p,r$ 的数字有特殊结构，也容许 $r,q$ 的位数同时大于右边。

**推论。** 若 $q$ 中有一段重复的 1 位或 2 位数字块，压成一份后剩下 $L$ 位，则
$$
 \boxed{t\ll\ell(M)+L.} \tag{2}
$$
特别地，在所有至多有三个单次素因数的不动点中，$t\ll L$。固定 $L$ 后所有可能的 $n$ 只有有限多个。这里的结论不提供具体枚举上限。对于至多两个单次素因数，[不使用 abc 的证明](ShortBlock.md)已经得到 $t\le2L+254$。

## 1. 外部前提与使用范围

对次数不超过 4 的数域 $K$ 和非零代数整数 $x,y,z\in K$，设 $x+y=z$。本文采用以下不等式，对每个 $\epsilon>0$，
$$
 h(x/z)\le(1+\epsilon)
 \sum_{\mathfrak p:\ \mathrm{ord}_{\mathfrak p}(x),\mathrm{ord}_{\mathfrak p}(y),\mathrm{ord}_{\mathfrak p}(z)\ {\rm 不全相等}}
 \frac{\log N\mathfrak p}{[K:\mathbb Q]}+
 O_\epsilon(1+\log|\operatorname{disc}K|). \tag{3}
$$
$h$ 为绝对对数高度，常数对所有这样的域一致。对有理数只用通常的经典 abc 形式。

式 (3) 对应 [OpenAI 数学仓库提交 d8a83e95f278 的 SharpHigherABC 声明](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/ComparatorChallenges/SharpHigherABC.lean#L311-L399) 中的三项情形。取 $n=2,\ F=E=K,\ b=1,\ u=1$ 和三元组 $(x,y,-z)$。此时例外多项式为 1，相对分歧费用为零，所用商生成的扩张次数为 1，域的费用是 $[K:\mathbb Q]+\log|\operatorname{disc}K|$。三元组的射影高度控制任意两项之比的高度。即便对数域情形将右侧放大一个绝对常数，第 2 节的第一种论证也不受影响。

[Andrew Sutherland 的独立检查记录](https://math.mit.edu/~drew/abc/)报告该版本的 `SharpHigherABC` 通过全部检查，包括证明与挑战声明之间的比较。链接中的挑战文件用于指定要证明的命题，末尾留有占位符，不能直接当证明导入。检查记录也提醒，形式声明与论文叙述的对应需要单独核对。本目录自己的 Lean 审计没有使用这一外部项目。

## 2. 一个小系数二次式的平方值

令 $U$ 沿 10 的正整数次幂趋于无穷。设 $a,b,c$ 为有理数，每个的最简分子绝对值与分母至多为 $U^{o(1)}$，简称系数小。若有有理数 $S$ 使
$$
 S^2=aU^2+bU+c, \tag{4}
$$
则在 (3) 下，当 $U$ 充分大时，必有以下可能之一。

1. 右边是一个小系数有理一次式的平方，允许一次项为零。
2. $a=c=0$。写 $U=\delta X^2$，其中 $\delta=1$ 或 10，$X$ 是 10 的幂。此时 $S/X$ 是小系数有理数。

先将 (4) 两边乘各系数分母乘积的平方。现在 $a,b,c$ 都是绝对值 $U^{o(1)}$ 以内的整数，$S$ 为整数。最后除回同一公分母即可。

**二次项不为零且判别式 $d=b^2-4ac\ne0$。** 在 $K=\mathbb Q(\sqrt a,\sqrt c)$ 中取
$$
 Z=2aU+b\pm2\sqrt a\,S,\qquad R_\pm=b\pm2\sqrt a\sqrt c .
$$
在选定的复嵌入下，取符号使 $|Z|\ge|2aU+b|\ge U$。$Z$ 与另一符号之积、$R_+R_-$ 都等于 $d$。直接展开得
$$
 (Z-R_+)(Z-R_-)=4aUZ .
$$
所以 $Z,R_+,Z-R_+$ 均为非零代数整数，只有位于整除 $10ad$ 的有理素数之上的素理想可能整除它们。对每个有理素数 $p$，其上方各项的归一化 $\log N\mathfrak p$ 之和不超过 $\log p$。故 (3) 中的素数和为 $o(\log U)$。

该域的次数至多为 4，判别式绝对值为 $U^{o(1)}$。四次情形直接使用整基候选组 $1,\sqrt a,\sqrt c,\sqrt a\sqrt c$ 所张成的整格，其判别式是域判别式乘以正整数平方。二次情形取一个生成该域的平方根和 1 即可。

对 $R_++(Z-R_+)=Z$ 应用 (3)，推出 $h(R_+/Z)=o(\log U)$。但 $|R_+|\le U^{o(1)}$，故
$$
 h(R_+/Z)=h(Z/R_+)\ge \tfrac14\log U-o(\log U).
$$
矛盾。此论证也容许 $c=0$。

**一次情形 $a=0,bc\ne0$。** 对 $bU+c=S^2$ 除去公因子，公因子至多是 $|c|$。高度为 $(1+o(1))\log U$，所有不同素因数的乘积至多 $10|bcS|\le U^{1/2+o(1)}$。在 $\mathbb Q$ 上取 $\epsilon=1/2$ 即矛盾。

最后，$a\ne0,d=0$ 时 $2aU+b\ne0$，由 $(2aU+b)^2=4aS^2$ 知 $a$ 是有理数的平方，直接配方即可。常数以及只含 $bU$ 的情形均满足所列结论。

## 3. 将两个未知素数写成低次多项式

反设 (1) 不成立，取一列解使 $i/\log B\to\infty$，其中 $i=\ell(p)$。用
$$
 j=\ell(r),\quad U=10^{i+1},\quad V=10^{j+1},\quad Y=10^{t+1},\quad
 D=Y/V,\quad G=V/U,\quad W=Y/U.
$$
由[位数差的无条件估计](ReverseLast.md)式 (1)，$(t-i)^2\ll(i+1)\log B$，因此 $D,G,W\le U^{o(1)}$。记
$$
 \alpha=u/w,\quad\beta=v/w,\quad C=10+1/\beta,\quad
 H=(Mpr-C)/Y,\quad
 10\gamma=\alpha D H-AU-10p-1 .
$$
由同文式 (4)、(5)，$10w|v|\gamma$ 是整数且 $|\gamma|\le B^{O(1)}$。于是下列各量都是小系数有理数。
$$
 \nu=(\alpha/\beta-1)/10,\quad L_0=1+10\gamma,\quad
 P=M\beta,\quad \zeta=\alpha M\gamma-10,\quad
 J=M(\beta L_0/10+\alpha D\nu).
$$
同文式 (8) 是
$$
 Pp^2+[(\zeta W+PA/10)U+J]p-AWU^2-L_0 W U-\alpha D C=0.
$$
$P\ne0$。其判别式必须是有理数的平方，且是 $U$ 的至多二次多项式，系数小。第 2 节给出判别式的平方根可以写成 $X=10^{\lfloor(i+1)/2\rfloor}$ 的至多二次多项式，系数仍然小。由求根公式，$p$ 也是这种多项式的值。再由
$$
 r=\gamma G U+\frac{\beta}{10\alpha D}(10p+AU+L_0)+\nu
$$
知 $r$ 同样如此。只有固定次的有理运算，因此每个系数的分子分母仍然至多 $X^{o(1)}$。

由 $p\ge U/100,\ r\ge G U/100$，两个多项式实际都是二次且首项系数为正。$q=\alpha W U+\beta$ 只含二次与常数项，$U=\delta X^2$。代回不动点方程
$$
 Mprq=Y\big((AU+10p+1)V+10r+1\big)+10q+1 .
$$
清去分母后两边之差的所有系数都是 $X^{o(1)}$，次数至多 6，若多项式非零，其首项在 $X$ 处会压过所有低次项。因此必为恒等式。

[多项式系数引理及其 Lean 实现](ReverseLast.md#2-一个多项式不可能有三种不同的增长速度)告诉我们，$p,r$ 的一次项也都为零。所以两者都是关于 $U$ 的小系数仿射式。将其分别按 $10^i$ 和 $10^j$ 写出后，表示系数仍然小，位数差的 10 次幂也小。这违反了[三个连续单次素因数的不等式](LinearTails.md)式 (1)，其左边是 $U$，右边只有 $U^{o(1)}$。此处只有三个末项，不落入该定理的四项例外。于是 (1) 成立。

## 4. 从 $p$ 的界回到 $q$

对所选的 1 位或 2 位重复块使用[等比求和](AffineBlocks.lean)。将分母和常数项各乘 10 后，得到 $wq=u10^{t+1}+v$，其中系数绝对值至多为 $10^{L+1}$。若 $v=0$，由 $\gcd(q,10)=1$ 得 $10^{t+1}\mid w$，已经足够。否则由 $M>1000 A$ 和 (1)，有 $\ell(p)\ll\ell(M)+L$。再将 $Mp$ 看作前缀，由[直接限制较大素数](ShortBlock.md#5-为什么可以直接限制更大的素数)，得
$$
 t\le2(\ell(Mp)+L)\le2(\ell(M)+\ell(p)+L).
$$
这就是 (2)。

若整个不动点中至多有三个单次素因数，所有重复幂的总乘积有统一上界，每个出现在重复素因数之前的素数也有统一上界，见 [Length.lean](Length.lean) 和 [Weight.lean](Weight.lean)。若末尾没有单次素因数，$t$ 已有界。否则把末尾连续的单次素因数取出，它们之前的乘积有界且大于 1。末尾三项时用 (2)，两项时用 [ShortBlock.md](ShortBlock.md) 第 5 节，一项时用该文末尾 $10^t<m10^L$ 的论证。各自都给出 $t\ll L$，所以固定 $L$ 后，所有素因数和指数都有界。
