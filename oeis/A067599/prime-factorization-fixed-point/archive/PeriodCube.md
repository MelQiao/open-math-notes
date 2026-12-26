# 两个末素数都只出现一次时的有效间距

令 $m=Mp$，其中 $M\ge2$，素数 $p$ 大于 $M$ 的所有素因数，$k=\ell(p)$，$A=a(M)$，$B=Mp-10$。若
$$
B\mid a(m)10^{d+1}+1
$$
对某个 $d\ge1$ 成立，取 $10^L>2M+100+MA$。那么对任意整数 $h\ge1$，
$$
\boxed{10^J\le \gcd(B,10^h-1)\quad\Longrightarrow\quad J^3\le 4Lh^2.} \tag{1}
$$
这里 $J,L$ 是自然数。若还满足 $B>10a(m)$，取 $h=\operatorname{ord}_B(10)$，则
$$
(k+2)^3\le 4Lh^2.
$$
这个 $h$ 正是[所有可行位数的公差](Progression.md)。例如若不动点形如 $s^u p q$，三个素数 $s<p<q$，则 **$(k+2)^3\le64h^2$**。$p$ 为一万位时，每两个可行位数至少相差 125,038。结论对第一个可行位数没有同样的约束。

上述三个结论均由 [PeriodCube.lean](PeriodCube.lean) 的 `Progression.gcd_cube`、`period_cube`、`triple_cube` 证明。它们给出[长周期](LongPeriods.md)中相应渐近结论的有效版本。下面的证明只使用有限整数运算。

## 1. 从原题得到三项式

由 $a(m)=10A10^k+10p+1$，乘以 $M$ 后可在模 $B$ 下把 $Mp$ 换成 10。对 $f=\gcd(B,10^h-1)$ 再设 $z=1+(d\bmod h)$。模 $f$ 有
$$
0\equiv M+(M+100+MA10^{k+1})10^z.
$$
乘 $10^{h-z}$，得到
$$
f\mid (M+100)+M10^{h-z}+MA10^{k+1}. \tag{2}
$$
原整除式保证 $B$ 与 10 互素，故 $M$ 与 10 也互素。任取素数 $P\mid M$，三个系数中只有 $M+100$ 不被 $P$ 整除。这一点将保证一个整数行列式非零。

若 $B>10a(m)$，由于 $A\ge21$，有 $B\ge10^{k+2}$。取 $h$ 为公差，便可用 $J=k+2$。三素数的情形下，[第一素数幂界](Triple.lean)给出 $M=s^u<10^{10}$，$2\le u<100$，$s<10^5$。若 $u\ge3$ 还有 $s<3000$。分别代入 $A=s10^{\ell(u)}+u$ 得 $A+2\le10^6$，故 $L=16$ 足够。

## 2. 用行列式界定共同因子

设 $f\mid10^h-1$，$f\mid\sum_{i=0}^s c_i10^{x_i}$，$10^J\le f$，$\sum_i c_i<10^L$。各 $c_i,x_i$ 均为非负整数。设素数 $P\nmid10c_0$，且 $P\mid c_i$ 对所有 $i\ne0$ 成立。

任取正整数 $D$ 和非负整数 $t_i$，$t_0=0$。定义
$$
\epsilon_i=Dx_i-ht_i,\qquad S=\max_i\epsilon_i-\min_i\epsilon_i.
$$
则
$$
\boxed{J<DL+S.} \tag{3}
$$

**构造。** 设指标 $l,r$ 分别取到最小值和最大值。对 $0\le j<D$ 置
$$
g_t(j)=\left\lfloor\frac{(j+t)h}{D}\right\rfloor,\qquad
b_{ji}=x_i-g_{t_i}(j)=\left\lceil\frac{\epsilon_i-jh}{D}\right\rceil,\qquad
e_{ji}=b_{ji}-b_{jl}.
$$
于是 $0\le e_{ji}\le e_{jr}$。从全零的 $D\times D$ 整数矩阵 $U$ 开始，在每一行 $j$ 的第 $(j+t_i)\bmod D$ 列加上 $c_i10^{e_{ji}}$。多个贡献落在同一列时全部累加。

**非零和整除。** 模 $P$ 只剩下 $i=0$ 的非零对角元，所以 $\det U\ne0$。令 $v_j=10^{g_0(j)}$。对 $k=(j+t_i)\bmod D$，有 $g_{t_i}(j)-g_0(k)=h\lfloor(j+t_i)/D\rfloor$。因此
$$
10^{x_l}(Uv)_j\equiv10^{g_{t_l}(j)}\sum_i c_i10^{x_i}\equiv0\pmod f.
$$
因 10 可逆，$Uv\equiv0$。左乘伴随矩阵并用 $v_0=1$，得 $f\mid\det U$。这一步也适用于合数模。

**大小。** 行列式的绝对值不超过各行绝对值之和的乘积。又 $\sum_jg_t(j)=\sum_jg_0(j)+th$，因为 $t$ 每增加 1，整个和增加 $h$。故 $\sum_j e_{jr}=S$，从而
$$
10^J\le f\le|\det U|\le \left(\sum_i c_i\right)^D 10^S<10^{DL+S}.
$$
这证明了 (3)。对应 [RowBound.lean](RowBound.lean)、[CyclicShift.lean](CyclicShift.lean)、[SparseMatrix.lean](SparseMatrix.lean) 的 `Sparse.rotation_bound`。

## 3. 为什么出现三次方

现在 $s=2$ 且 $x_0=0$。有 $J<h$，$L>0$。对于每个整数 $|a|\le K=\lfloor J/(2L)\rfloor$，取
$$
r_a=\left\lfloor\frac{J-2L|a|}{2}\right\rfloor,\qquad
0\le u_0,u_1,u_2\le r_a,\qquad \min_i u_i=0.
$$
把每一组 $(a,u)$ 映到
$$
(a x_1+u_1-u_0,\ a x_2+u_2-u_0)\pmod h.
$$
这是单射。若 $(a,u)$ 与 $(b,w)$ 同像，设 $a\ge b$，$D=a-b$。对 $i=0,1,2$ 都有
$$
Dx_i+u_i+w_0=w_i+u_0+t_i h.
$$
这里 $t_0=0$，且 $t_i\ge0$，因为 $w_i+u_0\le r_a+r_b\le J<h$。若 $D>0$，则 $Dx_i-t_i h=w_i-u_i+u_0-w_0$ 的极差至多 $r_a+r_b\le J-DL$，违反 (3)。若 $D=0$，两边去掉 $t_i h$ 后都在 $[0,h)$，所以 $t_i=0$。两组三元组只差同一个常数，最小值都是零，故相同。

设 $H(n)=3\lfloor n/2\rfloor^2+3\lfloor n/2\rfloor+1$。每个 $a$ 有 $(r_a+1)^3-r_a^3=H(J-2L|a|)$ 种选择。总数 $N(J)$ 至多为 $h^2$。另一方面 $4H(n)\ge3n^2$，可归纳证明 $4LN(J)\ge J^3$。当 $J<2L$ 时只需用 $H(J)$。当 $J\ge2L$ 时，令 $Y=J-2L$，有
$$
4L(N(J)-N(Y))=4L(H(J)+H(Y))\ge3L(J^2+Y^2)\ge J^3-Y^3.
$$
归纳完成。代入 (2) 即得 (1)。对应 [HexCount.lean](HexCount.lean) 和 [HexBound.lean](HexBound.lean) 的 `Sparse.three_terms`。

## 4. 更多项的纸面推广

同一证明还给出 $J^{s+1}\le 2^s Lh^s$，$s\ge1$。这里可允许有符号整数系数，将系数和改为 $\sum_i|c_i|$。若 $x_0\ne0$，先对全部指数作同一平移再模 $h$ 取非负余数。第 2 节的矩阵和同余仍成立，估计时取绝对值即可。

仍取 $|a|\le K$，令 $R_a=J/2-L|a|$，对任意正整数 $m$ 把第 3 节的 $u$ 换为 $s+1$ 元组，范围是 $[0,\lfloor mR_a\rfloor]$，最小值为 0。映射改为 $(m a x_i+u_i-u_0)_{i=1}^s\bmod mh$。若同像，除以 $m$ 后 (3) 给出同样的矛盾。因此
$$
(mh)^s\ge\sum_a\left((\lfloor mR_a\rfloor+1)^{s+1}-\lfloor mR_a\rfloor^{s+1}\right).
$$
除以 $m^s$ 后令 $m\to\infty$，利用 $x\mapsto\max(J/2-Lx,0)^s$ 在 $x\ge0$ 上的凸性，每个单位区间上梯形面积不小于积分，故
$$
h^s\ge (s+1)\sum_a R_a^s\ge 2(s+1)\int_0^{J/(2L)}(J/2-Lx)^s\,dx
=\frac{J^{s+1}}{2^sL}.
$$
此节的推广未纳入上述三项式的 Lean 证明。
