# 末素数固定时，短区间里能有多少个大的前缀

沿用[跨位数共线证明](SharedBands.md)的记号。固定充分大的素数 $q$，令
$$
 L=10^{\ell(q)+2},\qquad H=L^{1/3},\qquad \Theta=H^2.
$$
这里 $H$ 可以不是整数。考察末两个素因数各出现一次的解 $n=M p q$，其中 $2\le M\le H$，记 $x=M p$，$s=x/L$。在 $s$ 轴上任取一个长度 $1\le I\le L^{1/150}=\Theta^{0.01}$ 的区间。等价地，允许 $x$ 在长达 $L^{1+1/150}$ 的区间内变化。

**结论。** 只计 $s>1$ 的解。

* 若 $M>\Theta^{0.48}$，则至多有 **4** 个解。
* 若至少有 6 个解，则所有解都满足 $M\le I^3$。因而总数至多为 $\max(5,3\log_{10}I)$。

去掉 $s>1$ 的限制，至多多出一项。这里用到的关系对解的个数给出上界，不保证有解。[四点的例外条件](SuffixFour.md)在更短的区间内进一步限制了第一条的等号情形。

## 1. 跨位数关系

用 $i$ 标记解，$V_i=10^{\ell(p_i)}$。由于 $x_i>L$，有 $p_i> L/H=\Theta$。由[拼接等式](SharedBands.md#1-一对点把直线固定下来)，不同 $s_i$ 之差是非零整数，且
$$
 \gcd(M_i,M_j)\mid s_i-s_j,\qquad
 p_i-p_j\equiv q(s_i-s_j)\pmod{\min(V_i,V_j)}.
$$
三项对应的共线判别量 $T$ 被它们的最小 $V_i$ 整除。若最大的两个 $M_i$ 为 $M',M''$，则 $|T|\le M'M'' I$。若 $T=0$，则由该文 (2) 以及两两公因数都不超过 $I$，这三项的每个 $M_i$ 都至多为 $I^3$。

若有两个 $M_i\le\Theta^{0.48}$，任选第三个，均有
$$
 |T|\le\Theta^{0.5+0.48+0.01}<\Theta.
$$
故所有点都共线，至少有三点时都满足 $M_i\le I^3$。再由[共线计数](SharedBands.md#2-分组后求和)的 (5)，取其中的 $B_j=100$，$K=I^3$，总数小于 $3\log_{10}I$。那段计数只用到了共线、$p_i>K$ 和 $100s_i<M_i$，不需要 $S_i$ 的上界。于是只需排除五个大的 $M_i$。

## 2. 同时压小两个余数

反设有五项均满足 $M_i>\Theta^{0.48}$，置 $V=\min_i V_i$。若 $V>\Theta I$ 则其中任意三项共线，已经矛盾，故
$$
 \Theta<V\le\Theta^{1.01}.
$$
以 $x$ 最小的一项为第 0 项，其余以 $i=(x_i-x_0)/L$ 为下标。于是
$$
 x_i=M_i p_i=M_0 p_0+L i,\quad
 p_i\equiv p_0+q i\pmod V,\quad 0\le i\le I.
$$
把 $x_0$ 与达到最小 $V$ 的一项比较，得 $p_0<V\Theta^{0.02}\le\Theta^{1.03}$。

取整数对 $(a,b)$ 满足 $0\le a\le\Theta^{0.78},\ 0\le b\le\Theta^{0.31}$。因 $x_0$ 是模 $V$ 的单位，每对确定两个 $[0,V)$ 内的余数
$$
 c\equiv-(p_0 a+q M_0 b)/x_0,\qquad
 d\equiv-q a/x_0\pmod V .
$$
分别把这两个余数轴按长度 $V\Theta^{-0.53},V\Theta^{-0.54}$ 分段。共 $O(\Theta^{1.07})$ 个格子，整数对却有至少 $\Theta^{1.09}$ 个。因此能取同一格中的两个不同整数对。各量作差，沿用 $a,b,c,d$，同余式保持不变，而且
$$
 (a,b)\ne(0,0),\quad |a|\le\Theta^{0.78},\quad |b|\le\Theta^{0.31},
 \quad |c|\le V\Theta^{-0.53},\quad |d|\le V\Theta^{-0.54}.
$$

## 3. 每一项都整除同一个非零整数

置 $F(i)=-b+ci+di^2,\ G(i)=M_0 b+a i$。两个余数条件使得
$$
 x_0 F(i)+(p_0+qi)G(i)\equiv0\pmod V.
$$
乘以 $M_i$ 并用 $M_i(p_0+qi)\equiv x_0\bmod V$，约去 $x_0$ 后有 $V\mid M_i F(i)+G(i)$。实际上
$$
 |M_i F(i)+G(i)|\le
 2\Theta^{0.81}+\Theta^{0.79}+2V\Theta^{-0.02}=o(V),
$$
所以这是精确等式。特别地
$$
 M_i\mid L G(i)-a x_i=M_0(b L-a p_0).
$$
若 $bL=a p_0$，则 $p_0\mid b$，而 $|b|<p_0$，故 $a=b=0$，矛盾。于是可令 $T_0=|bL-a p_0|$，有
$$
 0<T_0\le2\Theta^{1.81}.
$$

若 $k$ 个正整数均整除 $N>0$，且两两公因数不超过 $I$，则其乘积不超过 $N I^{\binom k2}$。事实上，对任意素数，乘积中最高的一份重数由 $N$ 承担，其他各份分别由自己与最高项的最大公因数承担。现在用 $N=M_0T_0$，消去一份 $M_0$ 后得到
$$
 \Theta^{1.92}<\prod_{i\ne0}M_i\le T_0 I^{10}\le2\Theta^{1.91},
$$
对充分大的 $\Theta$ 不可能。两条结论都得证。

## 4. Lean 的范围

* [SuffixCost.lean](SuffixCost.lean) 的 `product_cost` 证明了任意有限组的乘积上界。
* [SuffixDivisor.lean](SuffixDivisor.lean) 的 `short_divisor` 从两个同余及余量大小推出公共整除，`five_cost` 用下标间距界和整除条件控制其余四项的乘积。
* [BandTriple.lean](BandTriple.lean) 的 `line_cube` 给出三项共线时的立方界。

分格选择系数、各项幂次估计及整体计数是纸面证明。
