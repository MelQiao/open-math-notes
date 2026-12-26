# 两组禁用类重合时，把商这一侧的筛法水平降到接近平方

本页加强[带权符号估计](WeightedSigns.md)的有限筛部分。最后要在很短的区间上求和，关键是只为**商**的筛选限制模数乘积。另一侧的素数检验允许使用更大的固定幂。下面的构造避免把两种精度捆在一起。

## 1. 设定与结论

沿用该文的 $\mathbf E_0$ 主项模型。用 $z=L^a,\ w=L^{B_0}$，其中 $B_0>a\ge1$ 固定，$L\to\infty$。只取素数 $3\le p\le w,\ p\ne5$。有两类取值为 0 或 1 的坏事件 $x_p,y_p$。$x_p$ 用于商，$p>z$ 时恒等于零。$y_p$ 用于 $\ell$。假设

* 不同素数处的二元组相互独立，同一素数处不要求独立。
* 在 $p\ge7$ 处，两个坏概率均至多 $1/(p-2)$。在 3 处均至多 $1/3$。

记 $I_F=\prod(1-x_p), I_\ell=\prod(1-y_p)$。给定任意 $0<\eta<1$，存在一个逐点下界
$$
 \lambda_F\le I_F,\qquad
 \lambda_F=\sum_{d\le z^{2+\eta}}\lambda_d\prod_{p\mid d}x_p ,
 \qquad |\lambda_d|\le2 . \tag{1}
$$
$d$ 无平方因子，只用 $p\le z$。系数由 $z,\eta$ 给定，**与各处的实际坏概率和两类事件的关系无关**。并且可构造另一个多项式 $\mathcal L$ 使
$$
 I_\ell\lambda_F\ge \mathcal L,\qquad
 \mathbf E_0\mathcal L\gg_\eta \mathbf E_0(I_\ell I_F)
 \gg \mathbf E_0 I_\ell/\log z . \tag{2}
$$
$\mathcal L$ 是 $x_d y_{d'}$ 形式的单项式的线性组合，约定 $x_d=\prod_{p\mid d}x_p$，$y_{d'}$ 同理。$d$ 满足 (1)，$d'\le w^{O_{\eta,a,B_0}(1)}$，系数绝对值之和为 $L^{O_{\eta,a,B_0}(1)}$。最后一个下界来自 Mertens 估计。确实，给定 $I_\ell=1$ 后，$x_p$ 仍按素数独立，坏概率在 $p\ge7$ 处至多为 $1/(p-3)$，在 3 处至多为 $1/2$。

## 2. 分开两段

取 $\sigma=2+\eta/3$。用 $2<\sigma<3$ 时的一维 Rosser–Iwaniec 线性筛。需要的是[权本身的主项估计，Suzuki 讲义 Lemma 14.7](https://www.suzuyu1729.com/notes/NagoyaSeminar2022/RosserIwaniec.pdf#page=97)，以及[一维筛函数的显式值，Tao 讲义 (10)、(11)](https://terrytao.wordpress.com/2015/01/29/254a-supplement-5-the-linear-sieve-and-chens-theorem-optional/)。记
$$
 f=\frac{2e^\gamma}{\sigma}\log(\sigma-1)>0,\qquad
 F=\frac{2e^\gamma}{\sigma}.
$$
固定 $\delta>0$ 使 $4\delta(2F+1)< f/4$。令 $Y=z^\tau$，其中 $\tau>0$ 稍后取为充分小的固定数。用下标 1 表示 $p\le Y$，下标 2 表示 $p>Y$。写 $F_i,J_i$ 为两段的精确通过指示，分别对应 $I_F,I_\ell$。每段的两个筛选都在该段自己的素数上进行。

**小素数。** 在第一段对 $F_1,J_1$ 分别用[分组容斥](WeightedSigns.md#3-两层筛选有重合时的误差)，3 处用精确因子。写上界及误差为 $U_1,E_1$ 和 $V_1,D_1$，即
$$
 0\le U_1-F_1\le E_1,\qquad 0\le V_1-J_1\le D_1 .
$$
分组截断的阶可按 $\delta$ 选到使
$$
 \mathbf E_0(E_1 V_1+U_1D_1)\le\delta\,\mathbf E_0(F_1J_1).
 \tag{3}
$$
此前的证明中将 $1/10$ 改为 $\delta$ 即可。各分组的坏概率和有绝对上界，且同组的全部通过概率有绝对正下界，故所有常数都与 $\tau$ 无关。$U_1,E_1$ 的系数绝对值至多 1，支持在 $d\le Y^{C_\delta}$ 上。不同的超出截断阶一项的组对应不相交的单项式。现在固定 $\tau$，使 $\tau C_\delta<\eta/3$ 且 $\tau<1$。

**商的其余素数。** 对 $Y<p\le z$ 用上述线性筛，筛法水平 $(z+1)^\sigma$，记下界、上界为 $L_2,U_2$。二者由该素数集合、筛法水平与筛维数 1 给定，单项式系数绝对值至多 1。对一个确定的事件配置，可将所有 $x_p=1$ 的素数相乘，对所得整数应用上下界权的逐点不等式。于是 $L_2\le F_2\le U_2$。

在 $J_2=1$ 下，筛密度 $g(p)=\mathbf E_0(x_p\mid J_2=1)$ 至多 $1/(p-3)$，其余素数处取零，乘法延拓。由 Mertens 估计，对所有 $v\ge u\ge2$，
$$
 \prod_{u\le p<v}(1-g(p))^{-1}
 \le(1+C/\log u)\frac{\log v}{\log u}
$$
其中 $C$ 绝对。这正是[讲义定义 8.2](https://www.suzuyu1729.com/notes/NagoyaSeminar2022/RosserIwaniec.pdf#page=13)的单侧条件。于是设 $H_2=\mathbf E_0(J_2 F_2)$，对充分大的 $L$ 有
$$
 \mathbf E_0(J_2 L_2)\ge (f/2)H_2,\qquad
 H_2\le\mathbf E_0(J_2 U_2)\le2F H_2. \tag{4}
$$
这里给定 $J_2=1$ 是为了计算权的平均。实际权的系数没有用到这个条件，也不需要排除坏概率恰为零的坐标。

**$\ell$ 的其余素数。** 对 $Y<p\le w$ 的 $y_p$ 做普通容斥，在偶数阶 $m-1$ 截断，得到上界 $V_2$，误差 $0\le V_2-J_2\le D_2$，其中 $D_2=\sum_{\nu(d')=m}y_{d'}$，只取本段的无平方因子整数，$\nu$ 计不同素因数。设
$$
 R=\sum_{Y<p\le w}\frac1{p-2}=O_{\tau,a,B_0}(1).
$$
有 $U_2, |L_2|\le\prod_{Y<p\le z}(1+x_p)$。在 $d'$ 内的每个素数上用 $1+x_p\le2$，其余坐标取独立平均，得
$$
 \mathbf E_0\big[D_2(U_2+|L_2|)\big]\le 2e^R\frac{(2R)^m}{m!}.
$$
又 $H_2\ge\prod_{Y<p\le w}(1-2/(p-2))\gg_{\tau,a,B_0}1$。故固定足够大的奇数 $m$，使上式至多为 $\min(\delta,1,f/4)H_2$。这个选择可以依赖 $B_0$，不改变商这一侧任何权的系数或支持范围。

## 3. 合并时保留负项

取
$$
 \lambda_F=U_1 L_2-E_1 U_2,\qquad
 \mathcal L=V_1V_2\lambda_F-(D_1V_2+V_1D_2)U_1U_2.
$$
由于 $L_2\le U_2$ 且 $U_2\ge0$，即使 $L_2<0$ 也有 $\lambda_F\le F_1L_2\le I_F$。同理
$$
 0\le V_1V_2-I_\ell\le D_1 V_2+V_1 D_2,\qquad
 \lambda_F\le U_1 U_2
$$
给出 $\mathcal L\le I_\ell\lambda_F$。此时两段的模数互素，$Y^{C_\delta}(z+1)^\sigma\le z^{2+\eta}$，所以系数和支持都符合所要求的界。

为核算主项，置
$$
 \begin{array}{lll}
 a_1=\mathbf E_0(U_1V_1),& b_1=\mathbf E_0(E_1V_1),&c_1=\mathbf E_0(U_1D_1),\\
 a_2=\mathbf E_0(U_2V_2),& b_2=\mathbf E_0(L_2V_2),&c_2=\mathbf E_0(U_2D_2).
 \end{array}
$$
由 (3)、(4) 和 $m$ 的选取得到
$$
 b_1+c_1\le\delta a_1,\quad H_2\le a_2\le(2F+1)H_2,\quad
 b_2\ge(f/4)H_2\ge4\delta a_2,\quad c_2\le\delta a_2.
$$
两段独立，故
$$
 \mathbf E_0\mathcal L
 =a_1 b_2-(b_1+c_1)a_2-a_1c_2
 \ge2\delta a_1 a_2\ge2\delta\,\mathbf E_0(I_\ell I_F).
$$
这证明了 (2)。[SieveProduct.lean](SieveProduct.lean) 的 `error_product`、`signed_lower` 与 `model_gain` 核验合并上下界和最后的实数不等式。筛权的解析估计为纸面推导。

## 4. 对任意连续区间的误差

设 $M,A,X$ 为正整数且 $(M,X)=1$。若 $M\mid AX^{i_0}+1$ 有一次命中，则 $A$ 可逆，且
$$
 M\mid AX^i+1\quad\Longleftrightarrow\quad
 i\equiv i_0\bmod\operatorname{ord}_M(X).
$$
因此在任意 $J$ 个连续非负下标中，命中数与 $J$ 乘完整周期密度相差严格小于 1。无命中时密度为零，同样成立。关键在于 $M$ 可以是合数，故对 (1) 的**整个单项式**只要给出一次这样的表示。此时 $\lambda_F$ 在任意 $J$ 个连续下标中的和与 $J$ 倍均值相差至多
$$
 \sum_{d\le z^{2+\eta}}|\lambda_d|\le2z^{2+\eta}.
$$
这里不用把完整周期乘到误差中。[PeriodCount.lean](PeriodCount.lean) 与 [PeriodMean.lean](PeriodMean.lean) 核验了单一剩余类、任意起点的误差与带符号求和。
