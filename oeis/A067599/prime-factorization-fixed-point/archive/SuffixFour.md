# 四个解同时出现时，末素数位数的限制

设 $L=10^{\ell(q)+2}$，$H=L^{1/3}$。记 $x_i=M_i p_i$，$s_i=x_i/L$，$V_i=10^{\ell(p_i)}$。只计不动点 $n_i=x_i q$，其中 $p_i<q$ 是最大的两个素因数，且各出现一次。

**定理。** 存在绝对常数 $\epsilon>0$。对充分大的素数 $q$，若有四个不同的解满足
$$
 H^{1-\epsilon}\le M_i\le H,\qquad
 s_i>1,\qquad \max_i s_i-\min_i s_i\le H^\epsilon,
$$
那么
$$
 \boxed{\quad \ell(q)\equiv1\pmod3 .\quad}
$$
也就是说，$L$ 本身必须是完全立方数。这里没有算出具体的 $\epsilon$。如果末素数的位数恰在这个余数类，结论仍然保留了这一种可能，另有[显式的五点排除](SuffixDivisors.md)。

证明从四个点的坐标直接做消元。其中两次用到同一个事实，一个约分后分母很大的有理数不能满足系数很小的非零整多项式。

## 1. 三个二次项和两个一次项

若不存在这样的 $\epsilon$，可取一列违反结论的四点组，$H\to\infty$，有 $M_i=H^{1+o(1)}$，且四个 $s_i$ 的跨度 $I=H^{o(1)}$。以下称分子绝对值和正分母均为 $H^{o(1)}$ 或更小的有理数为小系数。固定次数的加减乘除保持这一性质，除数须非零。由有理根定理，固定次数的小系数多项式若在分母为 $H^{1+o(1)}$ 的既约分数处为零，则在这列组中充分靠后时只能是零多项式。

把 $s$ 最小的一项记为第 0 项，令 $i=s_i-s_0$ 为各点的整数下标，四个下标组成集合 $J$。写 $m=M_0$，$V=\min V_i$，$S=L/V$。如[短区间的证明](SuffixDivisors.md#1-跨位数关系)，任意三项的共线判别量 $T$ 满足
$$
 V\mid T,\qquad |T|\le H^2 I,\qquad T\ne0.
$$
最后一步用到共线会给出 $M_i\le I^3$。由于 $p_i>H^2$，得
$$
 H^2<V\le H^2 I,\qquad S=H^{1+o(1)},\qquad
 1<s_i\le 2I .
$$
最后一式因为达到最小 $V$ 的点有 $x_i<H V\le LI$。因此每个 $p_i/V$ 都至多为 $H^{o(1)}$。

为使下列关系对四项同时成立，取未知数 $b,c,d,a$，
$$
 M_i F(i)=G(i),\qquad
 F(t)=b+c t+d t^2,\quad G(t)=m b+a t . \tag{1}
$$
第 0 项自动成立。其余三行的系数为
$$
 (M_i-m,\ i M_i,\ i^2 M_i,\ -i).
$$
取带符号的三阶子式作为解，再把每个子式除以 $V$。这是整除，因为模 $V$ 下将第 $i$ 行乘以单位 $x_0/M_i$（在模环内作除法），它变成
$$
 i(-m q,\ x_0,\ i x_0,\ -p_0-q i).
$$
这些行都由同样的两行线性组合而来。这里用到 $M_i(p_0+qi)\equiv x_0\bmod V$。所以 $b,c,d$ 都是小系数，$|a|\le H^{1+o(1)}$。而 $b\ne0$，否则将删去第一列所得的行列式按行除以 $i M_i$，便得到其余三点共线。

对每个 $i\in J$ 都有 $F(i)\ne0$。否则 $F,G$ 有公共线性因子，约掉后至少有三点的 $1/M_i=F(i)/G(i)$ 为同一下标的一次或常数函数，矛盾。

## 2. 同时得到一条二次关系和一条线性关系

对任意三个下标，令 $\Delta$ 是三对差的乘积。共线判别量 $T$ 的绝对值等于三行 $(M_i,i M_i,1)$ 组成的行列式的绝对值。把 (1) 代入，按行乘以 $F(i)$，得到三行 $(G(i),iG(i),F(i))$，所以
$$
 \pm T\prod_{\text{三项}}F(i)
   =\Delta b(a^2-c m a+b d m^2).
$$
$T/V$ 是非零小整数，且 $V/S^2=V^3/L^2$ 是介于 $1$ 和 $I^3$ 之间的 10 的整数次幂。因此存在非零小系数 $R$，使
$$
 a^2-c m a+b d m^2=R S^2 . \tag{2}
$$

取 $0\le g<V$ 为 $q$ 模 $V$ 的余数。由 $p_i\equiv p_0+q i\bmod V$，
$$
 h_i=(p_i-p_0-g i)/V
$$
均为小整数。记 $h(t)=h_1' t+h_2' t^2+h_3' t^3$ 为通过这四项的插值多项式，因 $h_0=0$ 无常数项，三个系数都小。令 $E=\sum_{i\in J}i$。由 $x_i=x_0+L i$ 与 (1)，有多项式恒等式
$$
 (x_0+Lt)F(t)-(p_0+g t+V h(t))G(t)
   =-V h_3' a \prod_{i\in J}(t-i).
$$
两侧的四次系数相同，差在四个下标都为零。比较三次系数得
$$
 d S = u m+v a,\qquad u=b h_3',\quad v=h_2'+E h_3'. \tag{3}
$$

下面先说明 $d\ne0$。把 $G(i)(p_0+q i)\equiv x_0 F(i)\bmod V$ 展开，常数项消失，二次项系数为 $a q-x_0 d$。取两个不同的非零下标 $i,j$ 消去一次项，得 $V\mid i j(i-j)(a q-x_0 d)$。若 $d=0$，因 $(q,V)=1$，$|ij(i-j)a|\le H^{1+o(1)}<V$，必有 $a=0$，与 (2) 矛盾。

现在 $m/S$ 的分母是 $S$，因为 $(m,10)=1$。由 (3) 且 $d\ne0$ 知 $v\ne0$，否则 $m/S$ 就是小系数。将 $a/S=d/v-(u/v)(m/S)$ 代入 (2) 除以 $S^2$ 后所得的式子。这是关于 $m/S$ 的小系数二次方程，故各次系数全为零。由一次项和二次项依次得到
$$
 -u/v=c/2,\qquad c^2=4b d.
$$
所以唯一留下的是有重根的二次式。写
$$
 r=c/(2b),\qquad w=d/(b v),\qquad \delta_i=1+r i .
$$
$r,w$ 均为非零小系数。又 $F(i)=b\delta_i^2\ne0$，由 (1) 得
$$
 \boxed{\quad M_i\delta_i^2=m\delta_i+w S i .\quad} \tag{4}
$$

## 3. 重根迫使一个立方

置 $z=m/S$。从 $M_i p_i=x_0+L i$ 与 (4) 得
$$
 (\delta_i z+w i)\big(p_0/V+(g/V)i+h_i\big)=\delta_i^2(z p_0/V+i).
$$
对非零下标，除去一份 $i$ 并整理，得
$$
 (w-r\delta_i z)p_0/V+(\delta_i z+w i)g/V
   =\delta_i^2-(\delta_i z+w i)h_i/i . \tag{5}
$$
任取两个不同的非零下标 $i,j$，左侧两个未知量的系数行列式恰为 $(j-i)w^2$，与 $z$ 无关。于是 $p_0/V=P(z)$，$g/V=Q(z)$，其中 $P,Q$ 是次数至多 2 的小系数多项式。代回上面的等式。再用一次有理根定理，得到对全部 $i\in J$ 都有恒等式
$$
 (\delta_i X+w i)(P(X)+i Q(X)+h_i)=\delta_i^2(X P(X)+i).
$$
因此对三个非零下标，$X_i=-w i/\delta_i$ 满足 $P(X_i)=\delta_i/w$。这三个点互不相同，且 $w+rX_i=w/\delta_i$。故
$$
 1-(w+r X)P(X)=\prod_{i\in J\setminus\{0\}}\big(1-\delta_i(1+r X/w)\big).
$$
两侧次数至多为 3，有相同的三个根，且 $X=-w/r$ 处均为 1。比较最高项，若 $P(X)=P_0+P_1 X+P_2 X^2$，则
$$
 P_2=\frac{r^2}{w^3}\prod_{i\ne0}\delta_i . \tag{6}
$$

用 $\nu$ 表示 2 或 5 进赋值。非零小系数的赋值绝对值是 $o(\log H)$，而 $\nu(S)=(1+o(1))\log_{10}H$。由 (4) 和 $M_i(p_0+q i)\equiv m p_0\bmod V$，取 $i\ne0$，得到
$$
 \nu\big(m\delta_i i(q-rp_0)+w S i(p_0+q i)\big)\ge\nu(V)-o(\log H).
$$
这是直接乘以 $\delta_i^2$ 后的式子。因此 $\nu(q-rp_0)\ge\nu(S)-o(\log H)>0$。因 $q,p_0$ 都是单位，$\nu(r)=0$。又 $\nu(p_0+q i)=0$，因为它模 $V$ 等于 $p_i$。所以每个 $\delta_i$ 都是单位。

最后
$$
 p_0=V P_0+(V/S)P_1 m+(V/S^2)P_2 m^2 .
$$
右边前两项的赋值都严格为正，左边是单位。由 (6)，
$$
 0=\nu(V/S^2)-3\nu(w).
$$
$V/S^2=V^3/L^2$，所以 $3\mid 2\nu(L)$，即 $3\mid\ell(q)+2$，矛盾。这就证明了定理。

## 4. 形式化范围

[SuffixRepeated.lean](SuffixRepeated.lean) 的 `index_det` 验证含第 0 项的三行行列式分解。`small_quadratic` 和 `repeated_forced` 把 (2)、(3) 中的有理系数清分母后，在两个明确的大小条件下推出重根和对应的线性关系。`interpolation_det` 核验 (5) 的系数行列式。[SuffixCube.lean](SuffixCube.lean) 的 `digit_residue` 用 2 进赋值验证最后一步，输入中的 $A$ 合并 $VP_0+(V/S)P_1m$，$B$ 对应 $r^2 m^2\prod_{i\ne0}\delta_i$。整体渐近论证及 (6) 仍是纸面证明。
