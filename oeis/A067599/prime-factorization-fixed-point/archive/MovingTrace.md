# 非整数位数比与若干根之和

沿用[可变前缀定理](MovingPrefix.md)的假设和符号，特别是
$$
 L_1=\prod_{p\parallel M}p=M^{1-o(1)},\qquad (10,M)=1,\qquad A<M,\qquad H=M+100 .
$$
这里证明该文 (3) 中 $2\le a<b,\ (a,b)=1$ 的部分。固定 $a,b$，记 $N=a+b,\ d=\binom Na$。反设有一列 $M\to\infty$ 的反例，$\kappa,\tau,l$ 可以任意变化。由该文第 3 节，
$$
 F(X)=1+U X^b(1+V X^a),\qquad U=10^\tau H/M,\quad V=10^\kappa MA/H
$$
有次数 $a$ 的有理因子 $G_0$。对每个 $p\parallel M$，它收集了全部负赋值根。

## 1. 同一个有理数在许多素数处受到限制

令
$$
 \lambda=V^b/U^a=10^{b\kappa-a\tau} A^b(M/H)^N,\quad
 f(W)=(-1)^N W^b(1-W)^a.
$$
每个 $F$ 的根 $\alpha$ 对应 $w=-V\alpha^a$，满足 $f(w)=\lambda$。反过来，$w$ 给定了 $\alpha^a$ 和 $\alpha^b$，故由互素性唯一确定 $\alpha$。在 $p\parallel M$ 处，
$$
 v_p(\lambda)=N+bv_p(A)\ge N.
$$
所以 $\lambda$ 的分子至少为 $L_1^N$，可排除任意有限多个固定 $\lambda$，包括使 $f(W)-\lambda$ 有重根的值。

从 $G_0$ 的根取对应的 $a$ 个 $w$，令 $Y$ 为它们之和。它是有理数，因为它是 $G_0$ 根的有理对称式。每个 $p\parallel M$ 处这 $a$ 个 $w$ 恰好是赋值为零的根。确实，$v_p(\alpha)=-(1+v_p(A))/a$，且其余根给出正赋值的 $w$。

因此有
$$
 v_p(Y-a)\ \ge\ v_p(\lambda). \tag{1}
$$
为看清为何不必将右端除以 $a$，把 $f(W)-\lambda$ 首一化，按所选的根和其余的根分成两个首一因子。二者系数均为有理数，在 $p$ 处整。模 $p$ 时它们分别为 $(W-1)^a,W^b$。这两个多项式互素，分解可唯一提升到模 $p^{v_p(\lambda)}$。在这个模数下原多项式仍等于 $(W-1)^aW^b$，故两个因子也不变。比较次高项即得 (1)。所用提升唯一性可以逐次证明。若两种因子分解模 $p^j$ 相同，将差除以 $p^j$ 并模 $p$ 化，得 $W^b C+(W-1)^a D=0$，其中 $\deg C<a,\deg D<b$，故 $C=D=0$。

## 2. 根之和作为代数函数的次数

把 $\lambda$ 暂时替换为不定元 $T$。在 $\mathbb C(T)$ 上，$f(W)-T$ 的根的单值群为 $S_N$。这里用到[复多项式的分支循环，见 Barroero、Capuano、Zannier 的定理 2.3 和第 5 节](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/999A05A799D0BC64A35C64D4AA955166/S2050509422000779a.pdf/div-class-title-betti-maps-pell-equations-in-polynomials-and-almost-belyi-maps-div.pdf#page=12)。

具体地，对 $f$ 求导可知有限分支值只有 $0$ 和 $f(b/N)$。绕第一个分支值得到不交的 $b$ 循环与 $a$ 循环的积，绕第二个得到一个对换。两者生成的群可递，故对换连接这两组。用第一个置换的所有幂作共轭，由 $(a,b)=1$，得到连接两组的全部对换，从而生成 $S_N$。

任何两个不同的 $a$ 元子集的根之和都不同。否则在两集合各自独有的根中各取一个，施加交换这两个根的对换，两次等式相减便迫使两根相等。因此任一子集和 $\mathcal Y$ 在 $\mathbb C(T)$ 上的次数都是 $d$。相应的首一多项式可取为
$$
 \Phi(T,Z)=\prod_{|I|=a}\left(Z-\sum_{i\in I}w_i(T)\right).
$$
它的系数对全部根对称，因而属于 $\mathbb Q[T]$。于是任一非零的 $P(T,Z)\in\mathbb Q[T,Z]$，只要 $\deg_Z P<d$，在 $P(\lambda,Y)=0$ 时，$\lambda$ 都属于一个固定的有限集。只需取 $P$ 和 $\Phi$ 关于 $Z$ 的非零结式。特别地，可以删去 $Y=a$ 的情形。

## 3. 有理数的高度

对既约分数 $x=u/v$，取 $h(x)=\log\max(|u|,|v|)$，等价地 $h(x)=\sum_w\log^+|x|_w$，其中遍历所有素数处和实数处。由 $f(w_i)=\lambda$，在每个有限处 $v$，
$$
 |Y|_v\le\max(1,|\lambda|_v^{1/N}).
$$
因为 $|w_i|_v>1$ 时 $|1-w_i|_v=|w_i|_v$。实数处用复数绝对值，若 $|w_i|\ge2$ 则 $|1-w_i|\ge |w_i|/2$，因此 $|Y|\le 2a\max(1,|\lambda|^{1/N})$。合起来
$$
 h(Y)\le h(\lambda)/N+O_{a,b}(1).
$$
另一方面，由 (1)，$Y-a$ 的既约分子是 $L_1^N$ 的非零倍数。所以
$$
 \mathcal H:=h(\lambda)\ge N^2\log L_1-O_{a,b}(1)=(N^2-o(1))\log M. \tag{2}
$$

记 $S=\{\infty,2,5\}$，
$$
 P_S=\sum_{v\in S}\log^+|\lambda|_v,\qquad Q_S=\sum_{v\in S}\log^+|1/\lambda|_v .
$$
$\lambda$ 在 $S$ 以外的分母整除 $H^N$，分子整除 $M^N A^b$，因此
$$
 \begin{aligned}
 P_S&\ge\mathcal H-N\log H\ge(1-1/N-o(1))\mathcal H,\\
 Q_S&\ge\mathcal H-N\log M-b\log A\ge(1-(N+b)/N^2-o(1))\mathcal H .
 \end{aligned} \tag{3}
$$
这一步同时保留了正、负两类对数，在最小的次数 $N=5$ 时尤其重要。

## 4. 在三个绝对值处选择线性型

固定充分大的整数 $K$，考虑 $m=d(K+1)$ 个有理数
$$
 x_{ij}=\lambda^i Y^j,\qquad 0\le i\le K,\quad 0\le j<d.
$$
在每个 $v\in S$，取子列使 $|\lambda|_v$ 趋于无穷、趋于零或有正的有限极限。第三种情况用坐标线性型即可。

**趋于无穷。** 取 $s^N=1/\lambda$，令 $w=s^{-1}u$。方程化为 $(-1)^N u^b(s-u)^a=1$，在 $s=0$ 有 $N$ 个不同非零根。因此 $w$ 是从 $s^{-1}$ 开始的级数。取子列固定 $Y$ 所用的分支组合。对 $e=0,\ldots,m-1$，取一个代数系数线性型，消去级数从 $s^{-NK-(d-1)}$ 开始的前 $e$ 项。从最大 $e$ 倒着选，每次的可选空间维数至少为 $m-e$，所以可取 $m$ 个线性无关的线性型，满足
$$
 |L_{e,v}(\mathbf x)|_v\ll
 |\lambda|_v^{K+(d-1)/N-e/N}.
$$

**趋于零。** 取 $s^{ab}=\lambda$。在 0 附近的 $b$ 个根代入 $w=s^a u$，在 1 附近的 $a$ 个根代入 $w=1-s^b u$。各自约去 $s^{ab}$，在 $s=0$ 都只有单根。因此所有级数都从非负幂起始。同样选择线性型，得到
$$
 |L_{e,v}(\mathbf x)|_v\ll |\lambda|_v^{e/(ab)}.
$$

这里只用到有限阶级数。为严格说明在 2、5 处也有效，先固定每个赋值到代数闭包的延拓。上述单根是特征零中的单根，可以逐项求出任意多项代数系数，除数是固定的非零导数。将截断式代回原方程，可使残差为 $O_v(|s|_v^{N B})$，其中 $B$ 预先任取。由于原方程的首项系数为单位，按全部根展开乘积，至少有一个真根与截断式相差 $O_v(|s|_v^B)$。不同分支的首个差异至迟出现在 $s^{\max(a,b)}$，故取足够大 $B$ 时这些真根互异，覆盖全部根。于是选取有限阶近似和固定分支组合已足够，不需要任何随 $M$ 变化的系数。

## 5. 指数的比较

记 $\operatorname{den}$ 为最简正分母。令
$$
 D_0=\operatorname{den}(\lambda)^K\operatorname{den}(Y)^{d-1},\qquad
 \mathbf z=D_0\mathbf x\in\mathbb Z^m .
$$
将第 4 节的界相乘，应用有理数的乘积公式
$$
 \sum_{v\in S}\log|D_0|_v
 =\sum_{v\notin S}\big(K\log^+|\lambda|_v+(d-1)\log^+|Y|_v\big).
$$
于是
$$
 \log\prod_{v\in S}\prod_{e=0}^{m-1}|L_{e,v}(\mathbf z)|_v
 \le m\left(K+\frac{d-1}N\right)\mathcal H
 -\frac{m(m-1)}2\left(\frac{P_S}N+\frac{Q_S}{ab}\right)+O_{K,a,b}(1).
$$
若某个线性型值为零，直接把左边看成 $-\infty$。

由 (3)，只需验证
$$
 \frac d2\left(\frac{1-1/N}N+\frac{1-(N+b)/N^2}{ab}\right)>1 .
$$
当 $N\ge6$ 时，$d\ge N(N-1)/2$，第一项单独就至少为 $(N-1)^2/(4N)>1$。若 $N=5$，则 $(a,b)=(2,3)$，两项之和为 $41/30$。所以可固定充分大的 $K$，使上面的对数上界至多为 $-c\mathcal H$，$c>0$。又 $\log\|\mathbf z\|_\infty=O_{K,a,b}(\mathcal H)$。

由[子空间定理](MovingPrefix.md#1-所需的代数结论)，无穷子列上存在固定非零有理线性关系，即 $P(\lambda,Y)=0$，其中 $\deg_Z P<d$。第 2 节证明这只允许有限多个 $\lambda$，与 (2) 矛盾。
