# 末尾三个只出现一次的素数，首个很大

设 $n=Bprq$ 是不动点，$B\ge2$，$p<r<q$ 是大于 $B$ 的所有素因数的素数。这里 $B$ 的分解任意。记 $k=\ell(r),\ t=\ell(q)$，其中 $\ell$ 表示十进制长度。

**定理。** 若 $p\ge B^{20}$，并且
$$
c r=u\,10^k+b,\qquad c,u\in\mathbb N_{>0},\quad b\in\mathbb Z,
\qquad L=\max(c,u,|b|),
$$
则
$$
\boxed{10^k<11\cdot10^{t-k}\big((Bp+10)L\big)^2.} \tag{1}
$$
特别地，把 $r$ 写成开头、一段重复块和结尾，只保留一份重复块时，若总长度是 $l$，则
$$
k \le t-k+2\ell(Bp+10)+2l+1.
$$
例如 $p$ 和 $B$ 固定而 $t-k$ 有界，则 $r$ 不能只靠把一个固定数字块重复更多遍而变得任意长。这个条件允许 $B$ 中包含其他只出现一次的素数。

式 (1) 和重复块的结论分别是 [SplitDigits.lean](SplitDigits.lean) 中的 `three_digit_bound` 和 `three_word_bound`，从 DeepMind 的原定义推出。下面说明阈值 $B^{20}$ 的来历。该阈值为简化估计而选，未追求最小值。

## 1. 有理根会给出两个正整数

令
$$
M=Bp,\quad C=a(B),\quad R=10^{\ell(p)},\quad A=a(M)=10CR+10p+1.
$$
由[末尾两个素数](Local.md)的必要条件，$M>100(A+1)$，$C\ge21$，故 $B>21000$。若式 (1) 失败，该文第 2 节的整数 $E$ 必为零，故
$$
M+10^{t-k}X(MAX+M+100)
$$
有一个有理根。因 $A$ 末位为 1，由该文第 1 节，$t-k=2z>0$。置 $T=10^z$，将根乘以 $-MAT$，得首一方程
$$
x^2-(M+100)T x+M^2 A=0
$$
的一个有理根。两根都是正整数。和不被 $p$ 整除，积被 $p^2$ 整除，所以至少有一根被 $p^2$ 整除。把两根记为 $p^2s,t'$。下文以 $v=t'$ 简化记号。于是
$$
p^2s+v=(Bp+100)T,\qquad sv=B^2(10CR+10p+1).
\tag{2}
$$
这一步见 [LocalSplit.lean](LocalSplit.lean) 的 `split_last`。证明直接约去分母，不需要计算判别式。

## 2. 两个小量

令 $D=\min(R,T)$。两个数都是 10 的幂，故 $D$ 同时整除 $R,T$。若 $p\ge B^{20}$，则
$$
R>p,\qquad T>\frac{p^2}{Bp+100}>\frac p{2B},\qquad D\ge B^{18}.
$$
由 (2) 设置两个整数
$$
\delta=ps-BT,\qquad a_0=100s-B\delta.
$$
直接相乘得到
$$
p\delta+v=100T,\quad
a_0(Bp+100)=10000s+B^2v,\quad 100sv<B^3p. \tag{3}
$$
所以 $a_0>0$。下面按 $s$ 大小分支。估计的衔接见 [SplitBound.lean](SplitBound.lean) 的 `limit`。

## 3. 若 $s\le B^4$

由 (3)，$\delta>-v/p>-B^3$ 且 $\delta<100s/B\le B^4$。用 $ps=BT+\delta$ 消去 $p$，得到
$$
s\delta^2+10B^2\delta+sB^2
=(100s^2-B\delta s-10 B^3)T-10B^2sCR.
$$
右边是 $D$ 的倍数，左边绝对值小于 $B^{14}$，故两边都是零。于是 $\delta<0$，且
$$
\delta(s\delta+10B^2)=-sB^2<0.
$$
这说明 $s\delta>-10 B^2$。但
$$
\delta(100s^2-B\delta s-10 B^3)
=s(B^3+100s\delta)>0.
$$
所以 $T$ 的系数为负，右边严格小于零，矛盾。见 [SplitSmall.lean](SplitSmall.lean) 的 `small`。

## 4. 若 $s>B^4$

由 (3) 有 $100B^2v<Bp$。再用 $a_0\ge1$ 得 $Bp<20000s$，从而 $v<200 B^2$。由 $100s<B^3p$ 还有 $a_0\le101B^2$。因此 $v,a_0\le B^3$。

写
$$
U=a_0Bv-100000B^2,\qquad W=B^2(10000+v^2)-100a_0v.
$$
从 (2)、(3) 消去 $s$，得
$$
Up-W=100000B^2CR,\qquad a_0p^2-(Bp-100)v=10000T.
$$
消去 $p$ 时不必除以 $U$。定义
$$
\begin{aligned}
G={}&10 B^5v^3+100000 B^5v+10^8 B^4 v\\
    &+B^3(B-3000)a_0v^2+a_0(a_0v-100B^2)^2 .
\end{aligned}
$$
把上式展开，恰有
$$
G=T U^2-10B^2CR\big(a_0(Up+W)-BvU\big).
$$
右边是 $D$ 的倍数。另一方面左边各项非负，首项严格为正。由 $|a_0 v-100B^2|\le B^6$ 得 $G\le100100012 B^{15}<B^{18}\le D$，仍然矛盾。见 [SplitLarge.lean](SplitLarge.lean) 的 `large`。

两个分支均不可能，故式 (1) 成立。证明只限制中间素数 $r$ 的写法，允许不规则数字，也允许 $q$ 的长度远远超过 $k$。

