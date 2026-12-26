# 让两个不同前缀的二次特征能够分开

这是[前缀构造](FreePrefixes.md)使用的参数选择。取大整数 $n_0$，设
$$
 s=\lceil100\log_{10} n_0\rceil,\quad Y=10^s,\quad g=3^{14},
 \quad n_0\le N\le2n_0,\quad X=10^N,\quad T=gYX/8,\quad L=\log T .
$$
对素数 $0.39Y\le u\le0.40Y$，写
$$
 G=gu,\quad H_u=G(3140Y+10u+1)10^{N+1}+G+100,\quad
 \chi_u(v)=\left(\frac{-G H_u}{v}\right)
$$
其中 $v$ 为正奇数，符号为 Jacobi 符号。偶数处令其为零。

**结论。** 取 $n_0$ 充分大。除 $o(n_0)$ 个 $N$ 外，可选一张素数表 $\mathcal R$ 和一族 $u$，有以下性质。$C_1$ 为绝对常数。
$$
 \begin{aligned}
 &\mathcal R\subset[n_0^{1/10},2n_0^{1/10}],\quad
      \sum_{r\in\mathcal R} 1/r\ll(\log L)^{-10},\\
 &\#\{u\}\gg Y/(\log L)^{C_1}.
 \end{aligned}
$$
每个 $u$ 选定一个 100 元子集 $\mathcal D_u\subset\mathcal R$，且
$$
 v_r(H_u)=\mathbf1_{r\in\mathcal D_u}\qquad(r\in\mathcal R). \tag{1}
$$
每一种子集至多对应 $O(Y/n_0^{10})$ 个 $u$。所以即使整个去掉 $L^6$ 种不同子集，也只损失 $o(1)$ 比例的 $u$。当 $\mathcal D_u\ne\mathcal D_{u'}$ 时，$\chi_u\chi_{u'}$ 在 $\mathcal R$ 的某一素数上具有非平凡的二次特征。下面需要[指定算术级数中的原根素数](ControlledPrimes.md)的外部输入。

## 1. 用位数控制一个二次方程

令 $R=n_0^{1/10}$。从 [ControlledPrimes.md 第 1 节](ControlledPrimes.md#1-分布式) 在尺度 $R$、$\kappa=1/10$ 构造的素数中，取 $\asymp R/(\log R)^{10}$ 个不同的 $r$。这些 $r$ 满足 $10$ 为原根、$v_2(r-1)=1$，且 $r-1$ 的奇素因数都超过 $\exp((\log R)^{1/10})$。可排除整除 $g(3140Y+1)-1000$ 的 $r$，这只损失 $O(1)$ 个。记所得集合为 $\mathcal R_0$。

固定 $r$。令 $t=10^{N+1}$，$A=3140Y+1$。作为 $u$ 的二次多项式，$H_u$ 的判别式是
$$
 \Delta(t)=g^2(At+1)^2-4000gt .
$$
模 $r$ 时它是无重根的一次或二次多项式，因为二次情形的判别式为 $16000g^2(1000-gA)$，常数项为单位。若 $\Delta(t)$ 为非零平方，便有两个不同的非零根 $u\bmod r$。在 $N$ 固定奇偶性后，一个完整周期内 $t$ 遍历相应的平方或非平方类。两类中的成功比例都是 $1/2+O(r^{-1/2})$。确实，二次特征在 $\Delta(t)$ 上的完全和是 $O(1)$，可由配方后计算 $y^2-x^2=c\ne0$ 的点数得到。再乘上 $t$ 的二次特征时，若 $t\Delta(t)$ 为三次，用 [Hasse 的椭圆曲线点数界](https://math.mit.edu/classes/18.783/2021/LectureNotes7.pdf#page=2)，因为它无重根。次数为二时仍只需配方。去掉 $t=0$ 和判别式的零点不影响估计。

## 2. 同时有很多可用的素数

固定 $N$ 的奇偶性，令它在所给区间内均匀变化。当 $(r-1,r'-1)=2$ 时，固定奇偶性后两个周期互素，由中国剩余定理，两项成功指示的协方差为 $O(R^2/n_0)$，这是用整周期代替区间的端点误差。

不满足该条件的不同素数对有共同奇因子 $p>\exp((\log R)^{1/10})$。在全部整数中计数，这样的有序对至多
$$
 \ll \sum_{m>\exp((\log R)^{1/10})}^{2R}(R/m)^2
 =o(|\mathcal R_0|^2).
$$
对角只有 $|\mathcal R_0|$ 项。因此成功总数的方差为 $o(|\mathcal R_0|^2)$。由切比雪夫不等式，除 $o(n_0)$ 个 $N$ 外，至少三分之一的 $r$ 成功。取这些成功的 $r$ 作为 $\mathcal R$。它的倒数和满足所需的上界。

## 3. 使恰好选出的素数出现一次

对每个 $r\in\mathcal R$ 选定 $H_u\equiv0\bmod r$ 的一个根。任取 100 元子集 $\mathcal D$，设 $D=\prod_{r\in\mathcal D}r$，则
$$
 n_0^{10}\le D\le 2^{100} n_0^{10}.
$$
要求 $u$ 同时落在选定的类上，得到一个模 $D$ 的单位类。不同子集给出不同模数，共有 $\gg n_0^{10}/(\log n_0)^{1000}$ 种。对这些类用 [Bombieri–Vinogradov 定理](https://personal.science.psu.edu/rcv4/Bombieri.pdf#page=3)，上限不超过 $Y^{1/5}$，所需精度可固定取 $Y/(\log Y)^{1100}$。除了 $o(1)$ 比例的子集，在 $[0.39Y,0.40Y]$ 内该类中至少有 $cY/(D\log Y)$ 个素数 $u$，其中 $c>0$ 绝对。

若 $r\in\mathcal D$，要再使 $r^2\mid H_u$，只会多出一个模 $Dr$ 的类。因为该根的导数非零，代入 $u+Dr'$ 后模 $r^2$ 对 $r'$ 是非退化一次式。若 $r\notin\mathcal D$，要使 $r\mid H_u$ 至多多出两个模 $Dr$ 的类。因此每个子集只需排除
$$
 O\left(\frac YD\sum_{r\in\mathcal R}\frac1r+|\mathcal R|\right)
 =o(Y/(D\log Y))
$$
个整数。保留下来的不同子集对应的 $u$ 不相交。求和给出结论，例如 $C_1=1002$ 足够。每个子集的个数上界直接按整个剩余类计数。最后 $\mathcal R$ 中没有 $G$ 的素因数，故 (1) 确实使两个不同子集对应的字符之积在对称差中的每个素数处都有奇赋值的判别式因子。
