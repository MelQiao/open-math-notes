# 末两项的位数差与一百个平方距离

设 $n=Mrq$ 是不动点，$M\ge2$，$r<q$ 为最后两个素数，均只出现一次。记 $A=a(M)$，$k=\ell(r)$，$g=\ell(q)-k$，$\ell$ 表示十进制长度。本文研究[二次方程](MovingPrefix.md#5-单段重复时的-lean-定理)留下的条件
$$
 (M+100)^2-\frac{4M^2 A}{10^g}\quad\text{是有理数的平方} . \tag{1}
$$

**何时必须满足 (1)。** 假如 $r$ 的十进制串由开头、一组非空数字的多次重复、结尾拼成，开头与结尾可以为空。将重复部分仅保留一份后共 $L$ 位。若
$$
 k>g+2\big(\ell(M+10)+L\big)+1,
$$
则由 [`split_word`](SplitChoice.lean) 必有 (1)。[允许多段的版本](MovingPrefix.md)有另外的长度假设。本文的每条估计都要求 (1)，并未要求所有解都具备这种数字结构。

**三个层次的结论。** 写 $T=10^{\lfloor g/2\rfloor}$，用 $\delta(N)$ 表示正整数 $N$ 与**不等于自身**的最近完全平方数之差的绝对值，允许平方数为零。

1. 若 $10^g\ge M^3$，则存在整数 $1\le c\le100$ 满足
   $$
    \boxed{3\,\delta(40000cT)\,T^3<M^6.} \tag{2}
   $$
   若 $10^{7g}\ge M^{24}$，同一个 $c$ 还满足 $cT$ 不是平方数。这些是有效的整数不等式。给定 $g$，式 (2) 中左边的备选值与 $M$ 和它的分解都无关。单段重复的结论已用 Lean 从上游定义推出。
2. 对每个 $\epsilon>0$，有
   $$
    g\le(24/7+\epsilon)\log_{10} M+O_\epsilon(1).
   $$
   这是使用子空间定理的纸面证明，无须假设 abc。原先单靠两根的和与积只能给出上界 $4\ell(M)-5$。
3. [四项等式与例外曲线](SplitCurve.md)在明确列出的四项 abc 不等式前提下进一步得到 $3\log_{10}M-g\to+\infty$。其中排除整条例外曲线的步骤可独立使用。

## 1. 先统一奇偶性

这里只用 $(M,10)=1$ 和 $0<100 A<M$，它们由[末两项等式](Local.md)给出。写 $z=10^{g\bmod 2}$。由 (1)，首一多项式
$$
 Z^2-z T(M+100)Z+zM^2 A
$$
有两个有理根，故都是整数。和与积均为正。若 $z=10$，因为和与积都被 2 和 5 整除，两个根都被 10 整除，再用积得 $10\mid A$。因此总可将每个根除以 $z$，把所得正整数记作 $x\ge y$，并记 $C=A/z$。于是
$$
 x+y=T(M+100),\qquad xy=M^2 C,\qquad 0<100 C<M. \tag{3}
$$
[SplitParity.lean](SplitParity.lean) 证明了这一步以及与后续估计的衔接。

从现在起假设 $10^g\ge M^3$，故 $10T^2\ge M^3$。由 $2x\ge TM$ 和 $xy=M^2 C$，有
$$
 50 T y<M^2,\qquad y^2<M.
$$
第一个不等式平方后实际上给出 $250y^2<M$。

## 2. 一个有界的正整数

定义整数 $K=T y-(M-100)C$。将 (3) 中的和乘以 $y$，用积替换 $xy$，便得
$$
 K(M+100)=y^2+10000 C,\qquad
 10000 T y+(M-100)y^2=K M^2. \tag{4}
$$
第一式右边为正且小于 $101M$，故 $1\le K\le100$。还必有
$$
 y^2\ne 400K. \tag{5}
$$
否则 $K(M-300)=10000 C$，而 $M-300$ 与 10 互素，迫使 $10000\mid K$。见 [SplitParameter.lean](SplitParameter.lean)。

## 3. 将整个素数幂分到同一个根

因为 $(M,x+y)=1$，每个 $p\mid M$ 恰好整除 $x,y$ 中的一个。若 $p^e\parallel M$，则 $p^{2e}$ 整除相应的根。把分给 $x,y$ 的 $p^e$ 分别相乘，得
$$
 M=uv,\qquad x=u^2 a,\quad y=v^2 b,\quad ab=C,\quad (u,v)=1 .
$$
由 $K=T y-(M-100) C$，有 $b\mid K$，写成 $K=bc$。将 (4) 的第二式除以 $v^2 b$，得
$$
 c u^2+100b v^2=10000 T+b u v^3.
$$
取 $X=|2cu-bv^3|$，配方得
$$
 X^2-40000cT=v^2(y^2-400K). \tag{6}
$$
由 (5) 右边非零。又 $v^2\le y$，故
$$
 0<|X^2-40000cT|\le 40000 y^3,
 \qquad 3\,|X^2-40000cT|\,T^3<M^6
$$
因为 $3\cdot40000<50^3$。这就证明了 (2)。[SplitCurve.lean](SplitCurve.lean) 和 [SplitNear.lean](SplitNear.lean) 给出分解、配方及非零性。

如 $cT=w^2$，则 $X^2$ 与 $(200w)^2$ 不同，故距离至少是 $200w$。代入得 $600wT^3<M^6$。两边取四次方，利用 $w^2\ge T$ 及 $600^4>10^7$，得
$$
 10^{7g}\le(10T^2)^7<M^{24}.
$$
[SplitDistance.lean](SplitDistance.lean) 的 `Near.exact_gap` 给出了这个界。[SplitTest.lean](SplitTest.lean) 的 `near_word` 用到的距离是
$$
 \delta(N)=\min\{N-\lfloor\sqrt{N-1}\rfloor^2,\,
                   (\lfloor\sqrt N\rfloor+1)^2-N\}.
$$
它对 $N$ 恰为平方数时也有效。

## 4. 统一处理无理平方根

只需证明对每个固定的小正数 $\eta$，
$$
 \delta(40000cT)\gg_\eta T^{1/2-\eta}. \tag{7}
$$
写 $T=10^e H^2$，$e\in\{0,1\}$，$H$ 为 10 的非负整数次幂。置 $\alpha=200\sqrt{c\,10^e}$。它只取有限多个值。取达到所求距离的整数 $X\ge0$。有 $X\ll H$ 且 $X\ne\alpha H$。

对有理的 $\alpha$，它是整数，故 $|X-\alpha H|\ge1$。对其余情形，应用 [Schlickewei 的子空间定理，见 Bilu 综述定理 2.3](https://www.numdam.org/item/AST_2008__317__1_0.pdf#page=5)。无穷处取 $X-\alpha H,H$，2 与 5 处都取 $X,H$。各处两个线性型均线性无关，又因 $H$ 仅含 2 和 5，三个地方的绝对值乘积至多为 $|X-\alpha H|$。如对无穷多个 $H$ 有 $|X-\alpha H|<H^{-2\eta}$，舍去有界项即可用指数 $\eta$。这些点将落在有限多条有理直线上，然而 $X/H$ 趋向无理数 $\alpha$，矛盾。

最后乘以 $X+\alpha H\ge\alpha H$ 得 (7)。于是 $T^{7/2-\eta}\ll_\eta M^6$。由 $10^g\le10T^2$，令 $\eta$ 充分小即得所述上界。$10^g<M^3$ 时上界直接成立。本节未在 Lean 中形式化。
