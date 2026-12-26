# 对含有整段乘积的多项式改进平移估计

这里证明一个用于[配对位置与零点重数](tangent.md)的初等引理。在结果式的一般高度上界中，主项约为次数平方乘 $\log k$。多项式若含有足够多的整段乘积，同样大的项会在小素数处重新出现，可以扣除。证明允许所有非零平移都与原式有公因子。研究稿未经独立复核或 Lean 核验。

## 1. 引理

写 $P_N(X)=\prod_{i=1}^N(X+i)$，$K=\log(2k)$，$H=\log n$。假定 $k\to\infty$，$K=o(H)$，$1/k<m/n-1<2/k$。这两项条件在[原问题](README.md)均成立。取整数 $k\le N\le 2k$，$L,E\ge0$，$1\le D=NL+E\le k^3$。设
$$
 0\ne W(X,Y)=\sum_{a=0}^L f_a(X,Y)P_N(X)^a P_N(Y)^{L-a},
 \quad \deg f_a\le E,\qquad
 \log\left(\sum_a\|f_a\|\right)\le B
$$
其中 $f_a$ 为整系数多项式，次数是总次数，范数为系数绝对值之和。若
$$
        W(n-i,m-j)=0\qquad(0\le i,j<r),\qquad
        2\le r\le k/10,
$$
则
$$
 \boxed{\displaystyle r\ll
 \sqrt D+\frac{B+DK}{H}+
 \sqrt{\frac{D^2+D(B+EK)}{H}} .}                                    \tag{1}
$$
常数都是绝对的。[一般估计](boxes.md#2-一整格平移不可能都是零点)的最后一项会含有 $D^2 K$。当 $L$ 大而 $E$ 小时，(1) 有用。

若 $f_0=0$，可从所有项约去共同的 $P_N(X)$ 幂，因为它在所考察的点不为零。约去后 $D$ 只会减小。$L=0$ 时直接用一般估计。非零常数没有零点。以下设 $L\ge1,\ f_0\ne0$。若 $E\ge N$，仍可能出现 $Y$ 最高次项相消。下面的证明只需 $d=\deg_Y W\le D$，不要求下界。

## 2. 不让公因子抹掉目标点

$W$ 的不同本原不可约因子次数之和至多 $D$，对数范数之和至多 $B+O(DK)$，由[多元 Mahler 测度的初等估计](distribution.md#2-一个高度很大的点只能落在一条这样的低次曲线上)即得。照[一般估计](boxes.md#2-一整格平移不可能都是零点)的直线部分，一条有理直线若经过至少两个平移点，就有本原方程 $aX+bY+c=0$ 且 $|a|,|b|\le r$，从而 $|c|\ge n/(2k)$。所以仅由直线覆盖的点至多
$$
                  O\left(D+r(B+DK)/H\right).
$$
只依赖 $X$ 的不可约因子若有有理根也已计入。我们可设 $r^2$ 大于 $D$ 的充分大倍数，且在 $\lfloor r/2\rfloor\le i,j<r$ 中有至少 $r^2/8$ 个点各自落在某个次数至少为 2 的不可约因子 $U$ 上。否则 (1) 已成立。这也保证 $d>0$。

对每个这样的点只选一个 $U$。取平移向量 $v=(v_1,v_2)$，其中 $0\le v_1,v_2\le\lfloor r/2\rfloor$，令 $W_v=W(X+v_1,Y+v_2)$。对一个选定的 $U$，至多 $D$ 个 $v$ 使 $U\mid W_v$。事实上相应的 $U(X-v_1,Y-v_2)$ 都整除 $W$，其中两个若相差常数倍，由最高齐次部分知它们相等。反复平移一个有理点会给出整条直线上的无限多个零点，与 $U$ 的不可约性矛盾。对点数取平均后，可固定一个 $v$，使至少 $r^2/16$ 个点所选的 $U$ 不整除 $W_v$。记这些点的集合为 $\mathcal P$。每个点也都是 $W_v$ 的零点。

引入独立不定元 $Z$，设
$$
 \mathcal R(X,Z)=\operatorname{Res}_Y
          \left(W(X,Y),W_v(X,Y)+ZP_N(X)^L\right).
$$
在 $\mathbb Q(X)$ 上，第二个多项式在第一个的每个根处都有非零的 $Z$ 一次项，因此 $\mathcal R\ne0$。令 $A(X)$ 是按 $Z$ 次数**从小到大**的第一个非零系数。则
$$
             M(X)=\prod_{(u,w)\in\mathcal P}(X-u)
                      \quad\text{整除}\quad A(X)\quad\text{于 }\mathbb Z[X].       \tag{2}
$$
同一横坐标在这里按点数重复。为证明它，把各点所选因子的无重复乘积记作 $U_*$。由结果式对第一项的乘法性，$A(X)$ 被 $\operatorname{Res}_Y(U_*,W_v)$ 整除，因为这一因子来自非零常数项。对任意固定横坐标 $u$，Sylvester 映射的像在各个不同的对应纵坐标处都为零。这些取值条件独立，因纵坐标数至多为 $\deg_Y U_*$，不含竖直直线因子的 $U_*$ 不会在 $X=u$ 处化为零多项式。故矩阵秩至少亏掉相应的点数。对矩阵在 $u$ 附近展开，行列式至少有这么高的零点重数。这就给出 (2)，整系数结论由 $M$ 首一得到。

## 3. 同一批系数在实数与小素数处的界

对 $1\le c\le N$，令
$$
 j_c=\operatorname{ord}_{X=c} A,\qquad a_c=[T^{j_c}]A(c+T)\ne0 .
$$
在实数处有
$$
 \deg A\le 2dD-d^2,\qquad
 \log |a_c|\le (2dD-d^2)K+O(D^2+dB).                                    \tag{3}
$$
具体说，两个输入式中 $Y^i$ 的系数在 $X=c+T$ 后的系数和（包含 $T,Z$）至多为
$\exp(B+O(D))(2k)^{D-i}$。可先把 $Y$ 换成 $2kY$，此时每个一次因子的范数都是 $O(k)$，再除回 $(2k)^i$。其 $X$ 次数至多为 $D-i$。行列式任一项选用的 $2d$ 个系数的 $Y$ 下标总和为 $d^2$，因为输出行下标总和减去两份输入列下标总和正是 $d^2$。取行列式的 $(2d)!$ 项也在误差内。

对每个素数 $p\le N$，另有
$$
 v_p(a_c)+j_c\ \ge\
     \frac{2dLN-d^2}{p}-2d(L+1).                                      \tag{4}
$$
以下计算完全在整系数多项式内进行。把 $X$ 换为 $c+pT$，写
$$
        B_p(Y)=Y^p-Y,\qquad I=(p,B_p(Y)),\qquad b=L\lfloor N/p\rfloor .
$$
$N$ 个连续一次因子中，每 $p$ 个的乘积模 $p$ 是 $B_p(Y)$，在整数 $c+pT$ 或 $c+v_1+pT$ 处则模 $p$ 为零。因此两个输入式都在 $I^b$ 中。选首一基
$$
              e_i(Y)=Y^{i\bmod p} B_p(Y)^{\lfloor i/p\rfloor}
$$
分别作为 Sylvester 映射的两组输入及一组输出的基。换基行列式为 1。若多项式属于 $I^t$，在此基上的第 $j$ 个系数至少被 $p^{(t-\lfloor j/p\rfloor)_+}$ 整除。只需将 $p^{t-i} B_p^i$ 的任意多项式倍数用此基展开，因为乘 $B_p^i$ 将下标增加 $pi$。于是输入列 $e_i$、输出行 $e_j$ 的元素赋值至少为 $b+\lfloor i/p\rfloor-\lfloor j/p\rfloor$。取行列式得
$$
 v_p(\mathcal R(c+pT,Z))
 \ \ge\ 2db+2\sum_{i=0}^{d-1}\lfloor i/p\rfloor
                 -\sum_{j=0}^{2d-1}\lfloor j/p\rfloor
 \ \ge\ (2dLN-d^2)/p-2d(L+1).
$$
左侧取全部系数赋值的最小值，其中一个非零系数是 $p^{j_c}a_c$，故得 (4)。

写 $\psi_0(N)=\sum_{p\le N}\log p=O(N)$，这个上界可用 $\operatorname{lcm}(1,\ldots,N)\le4^N$。由 $\log(N!)$ 按素数展开及 $\sum_p(\log p)/(p(p-1))<\infty$，有 $\sum_{p\le N}(\log p)/p=\log N+O(1)$。确实，去整部分所产生的一级误差至多 $\psi_0(N)$，所有高次幂合计为 $O(N)$。因此 (4) 给出
$$
  \sum_{p\le N}v_p(a_c)\log p
       \ \ge\ (2dLN-d^2)K-O(D^2+N j_c).                                \tag{5}
$$
这里 $\log N=K+O(1)$，即使 $2dLN-d^2$ 为负，替换误差仍在 $O(D^2)$ 内。

## 4. 区分大根与小素数的贡献

要将 (5) 与 (2) 相加，需要扣除重复的素因子。由 $M(c)\ne0$ 和 (2)，$a_c$ 被 $M(c)$ 整除，且
$$
 \log |a_c|\ge\sum_{p\le N}v_p(a_c)\log p+
       \sum_{(u,w)\in\mathcal P}
       \left(\log |u-c|-\sum_{p\le N}v_p(u-c)\log p\right).
$$
在 $1\le c\le N$ 平均。首先 $\sum j_c\le\deg A\le D^2$。对任一固定 $u$，有 $\log|u-c|=H+o(1)$。对每个 $p^a\le 2n$ 至多 $N/p^a+1$ 个 $c$ 满足 $p^a\mid u-c$，故
$$
 \frac1N\sum_{c=1}^N\sum_{p\le N}v_p(u-c)\log p
 \ \le\ \sum_{p\le N}\frac{\log p}{p-1}
               +\frac{\pi(N)\log(2n)}N
 \ =\ O(K+H/K)=o(H).
$$
此处 $\pi(N)\ll N/K$ 由 $\psi_0(N)\ll N$ 分开估计 $\sqrt N$ 两侧即可。合并 (3)、(5) 和 $|\mathcal P|\ge r^2/16$，得到
$$
    r^2 H\ll D^2+dB+2d(D-LN)K\ll D^2+D(B+EK).
$$
加上第 2 节已经处理的情形，得到 (1)。整个推理只使用了原方程对 $n,m,k$ 的大小限制，没有用到两段乘积相等或成比例。
