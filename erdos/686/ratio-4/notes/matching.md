# 两个投影的次数相差很大时，匹配必然损失固定比例

这是 [uniform.md 第 2 节](uniform.md) 的辅助论证。它使得对全部奇数长度 $k\ge5$ 的两解门槛可以少一个 $k$ 的因子。证明只用复曲线上的除子、亏格和一元多项式。这里允许原平面模型有结点。

## 1. 一个限制映射的秩

令 $C$ 为 $F(y)=4F(x)$ 的光滑射影模型，$k\ge5$ 为奇数，$F(x)=\prod_{j=-(k-1)/2}^{(k-1)/2}(x-j)$。无穷远点 $Q_i$ 处的 $y/x$ 之值为 $\alpha_i$，它们是 $z^k=4$ 的 $k$ 个不同根。记 $D=\sum_i Q_i$，这是 $x$ 的极点除子。设 $g$ 为 $C$ 的亏格，
$$
\nu=(k-1)(k-2)/2-g .
$$
由[有限奇点的计数](cusps.md#1-可能的有限奇点)，$\nu\le2\sqrt{k\log(4)/2}$。确实，所有有限奇点都是普通结点，每个结点使平面算术亏格减少 1。一个临界值的平方只对应一个正临界点，且正负两点的函数值相反。因此每个可能的 $y^2$ 恰有两个符号可选，每个符号至多给出一个 $x$。这里不需要小长度的模计算。

设 $L$ 是 $C$ 上次数 $kd$ 的线丛。假设在每个 $Q_i$ 处至少有一个不为零的整体截面。记同时取这 $k$ 个点的值所给的映射的秩为 $r$。则
$$
(r-1)(k-r/2)\le kd+\nu,\qquad r\le 2d+2. \tag{1}
$$

选定各纤维的基，令 $V\subseteq\mathbb C^k$ 为像。把截面乘以 $x,y$，看成 $L(D)$ 的截面。在各 $Q_i$ 处按局部参数 $1/x$ 归一化后，像包含 $V+AV$，其中 $A=\mathrm{diag}(\alpha_1,\ldots,\alpha_k)$。若 $AV\subset V$，由 $A$ 特征值互异，其各个坐标投影都是 $A$ 的多项式。又因每个坐标在 $V$ 上都不恒为零，必有 $V=\mathbb C^k$。因此每一步的秩在达到 $k$ 前至少增加 1。

$L(tD)$ 同时取值的核是 $H^0(C,L((t-1)D))$，所以对充分大的整数 $n$，由 [Riemann–Roch 定理](https://stacks.math.columbia.edu/download/curves.pdf#page=11) 得
$$
kd+nk+1-g=h^0(C,L(nD))\ge\sum_{t=0}^n\min(k,r+t)
=nk+r-\frac{(k-r-1)(k-r)}2 .
$$
整理即给出 (1) 的第一个不等式。因 $r\le k$ 且 $2\nu/k<2$，有 $r-1<2d+2$，得到第二个不等式。

## 2. 用函数域范数记录匹配的分支

设 $B$ 为一条光滑射影曲线，有两个到 $C$ 的非常值映射 $f_1,f_2$，次数分别为 $d,e$。对每个 $i$ 定义
$$
e_i=\sum_{\substack{P\in B\\ f_1(P)=f_2(P)=Q_i}}\operatorname{ord}_P f_2^*(Q_i).
$$
令 $L=\mathcal O_C(f_{2*} f_1^*D)$，其次数为 $kd$。在 $\mathbb C(C)[z]$ 中取
$$
T(z)=\mathrm{Norm}_{f_2}\left(k+y\circ f_1-z(x\circ f_1)\right).
$$
这里范数是对 $f_2$ 的一般纤维上 $e$ 个值取积。关于 $z$ 的次数至多 $e$，各系数都是 $L$ 的截面。对 $Q_i$ 处的取值使用 $L$ 的一个局部基，记为多项式 $T_i(z)$。则
$$
T_i\ne0,\qquad (z-\alpha_i)^{e_i}\mid T_i(z). \tag{2}
$$

说明局部细节。若 $P$ 在第二映射下的分歧指数为 $b$，取局部坐标使基底参数等于 $w^b$。若 $f_1(P)=Q_j$，$x\circ f_1$ 在 $P$ 有 $a$ 阶极点，则括号内的首项为常数倍的 $(\alpha_j-z)w^{-a}$。替换 $w$ 为其 $b$ 个单位根倍数并相乘，得到关于基底参数极点阶数 $a$、首系数为常数倍 $(\alpha_j-z)^b$ 的表达式。若 $f_1(P)$ 为有限点，则首项为一个非零多项式。否则必有 $x=0,y=-k$，这不在曲线上。对同一纤维的所有 $P$ 相乘，极点阶数和正好为 $f_{2*}f_1^*D$ 的相应系数，且首项不会消掉。这同时证明了截面断言和 (2)。

## 3. 一元 Wronskian 给出的不等式

设 $t$ 为这些 $T_i$ 的张成空间维数。写出它们的系数矩阵，其每一列都在第 1 节的限制映射的像里，故
$$
1\le t\le\min(k,e+1,2d+2).
$$
取多项式基的普通 Wronskian。基可以换成次数两两不同的多项式，首项系数中的 Vandermonde 行列式不为零。次数最大时各列的次数依次为 $e,e-1,\ldots,e-t+1$，故此 Wronskian 非零且次数至多 $t(e-t+1)$。

对任意 $i$，可改用包含 $T_i$ 的基，行列式只乘一个非零常数。由 (2)，在 $\alpha_i$ 的消失阶至少为 $\max(0,e_i-t+1)$。各 $\alpha_i$ 互异，所以
$$
\sum_i e_i\le k(t-1)+t(e-t+1),\qquad
ke-\sum_i e_i\ \ge\ (k-t)(e-t+1). \tag{3}
$$

## 4. 应用于加权交数

现在令 $B$ 为 [uniform.md](uniform.md) 中 $\Gamma$ 的正规化，并沿用 $U=\lambda d+e,\ M=\sum_j\min(\lambda a_j,b_j),\ \delta=kU-2M$。这里 $a_j,b_j$ 分别是两个局部参数在匹配分支上的消失阶，故 $M\le\sum_i e_i$。当
$$
16\le\lambda\le16k
$$
时，一定有 $\delta\ge kU/50$。

否则 $M>0.49kU$，由 [uniform.md 第 2.1 节](uniform.md) 的交数不等式可知 $U<6k$。又 $M\le k\min(\lambda d,e)$，所以
$$
0.49U<\lambda d,e<0.51U,\qquad d<3.06 k/16,\qquad e>15d .
$$
由 $k\ge5$ 得 $t/k\le(2d+2)/k<0.79$，且 $e-t+1\ge e-2d-1>0.8e$。于是由 (3)
$$
\delta=(k\lambda d-M)+(ke-M)\ \ge\ ke-\sum_i e_i
>0.21\cdot0.8\,ke> kU/50 ,
$$
矛盾。若一个投影为常值，则 $M\le U$，结论直接成立。
