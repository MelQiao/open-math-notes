# 把许多不同前缀的整数商放在同一位数上

设 $X=10^N$，$L=\log X$。沿用[正幂筛选](PowerSieve.md)的两个外部输入，即 Hughes 预印本的 [Theorem 36](https://arxiv.org/pdf/2612.15815#page=40) 和[前缀计数](PrimitiveCount.md#1-用到的两个外部结果)的 Hooley 估计 (4)。下面的计数为纸面证明。

**结论。** 给定 $0<\epsilon<1$，存在常数 $0<\alpha_0<\alpha_1<1$ 和 $C>0$，使每个充分大的 $N$ 都有一个 $X^{\alpha_0}\le U\le X^{\alpha_1}$ 和至少 $U^{1-\epsilon}$ 个不同前缀 $m_i$。这些前缀共用一条位数等差数列
$$
 d=d_0+Ht,\qquad t=0,1,\ldots,\qquad 3X\le d_0\le e^{CU},\quad 1\le H\le e^{CU}.
$$
对数列上的**每个** $d$，令
$$
 P_i=m_i-10,\quad A_i=a(m_i),\quad Q_i(d)=\frac{A_i10^{d+1}+1}{P_i}.
$$
则有

* $P_i\in(X,2X]$ 为素数，10 是其原根，$10A_i<P_i\le100A_i$。
* $Q_i(d)$ 是大于 $m_i$ 的 $d$ 位整数，全部素因数都大于 $U$。
* 同一个 $d$ 下所有的 $Q_i(d)$ 两两互素。连未除以 $P_i$ 的各个分子也两两互素。

因此，哪怕看到这一行以后才挑选禁用因子，每个大于 1 的整数至多排除一项。若原题没有解，这一行就必须至少动用 $2U^{1-\epsilon}$ 个计入重数的素因数，任何两项之间都不能共用素因数。这个条件仍然允许每项都是合数。这里的公共位数上界也远大于[每个前缀各选一个位数](PowerSieve.md)时的 $4X^{5/4}$。

## 1. 让不同商的公因数变小

沿用[正幂筛选第 1 节](PowerSieve.md#1-参数及已知输入)的表示
$$
 m=G l,\quad P=G l-10,\quad A=A_G+10l,\quad h=(P-1)/2,
 \qquad l\in\mathcal I_G .
$$
$l$ 是 $m$ 的最大素因数，$G$ 在某个集合 $\mathcal G$ 内，$A_G$ 在固定 $G$ 后为常数。只用同一个 $G$，在长至多 $U$ 的区间中取多个 $l$。当 $l_i<l_j$ 时，两个分子的差是
$$
 (l_j-l_i)10^{d+2}.
$$
分子与 10 互素，故公因数整除 $l_j-l_i\le U$。只要先避开不超过 $U$ 的素数，就有两两互素。

同一限制还简化了中国剩余定理。定义
$$
 u(W,h)=\prod_{p\le W}p^{v_p(h)},\qquad u_i=u(U,h_i),\qquad v_i=h_i/u_i .
$$
若有素数 $p\mid v_i,v_j$，则 $p>U$，又 $p\mid G l_i-11,G l_j-11$。因 $U>11$，$p$ 不能整除 $G$，故 $p\mid l_j-l_i$，矛盾。于是所有 $v_i$ 两两互素。

困难集中在 $u_i$。它们可能相互重叠，首个整数商的位数又由模 $P_i$ 的离散对数决定，不能假设首项的剩余类独立或均匀。下面先证明有足够多的 $u_i$ 很小，然后只用计数来配合这些剩余类。

## 2. 对完整周期的筛选

简记[正幂筛选](PowerSieve.md)中的
$$
 y=L^B,\quad Y=X^\eta,\quad x_G=X/G,\quad
 \mathcal W=\sum_{G\in\mathcal G}1/G,\qquad
 \mathcal M=\frac{X\mathcal W}{L^2(\log y)^3}.
$$
$\max G=X^{o(1)}$。在该文的 $\mathcal C$ 上求和。这里 $h$ 的所有素因数都大于 $y$，$3\mid A$，且上述前缀范围、$P$ 的素性和原根条件成立。用 $r$ 表示给出整数商的首个正位数，$j_0=\lfloor(r+1)/2\rfloor$。记
$$
 F_j(A)=(A100^j+1)(10A100^j+1),\quad
 \rho(G,l)=\mathbf E_t\mathbf1_{\{p\nmid F_{j_0+ht}(A)\ \forall 7\le p\le Y\}} .
$$
这里和下文涉及 $p$ 的条件均只取素数。$\mathbf E$ 表示完整周期均值。对 $p\le y$ 改用自由下标 $j$ 得到的通过率记为 $\sigma(G,l)$，即前文的 $\sigma$。置 $\nu=\prod_{y<p\le Y}(1-2/p)$。有绝对常数 $c>0$ 及非负误差 $e(G,l)$，使
$$
 \sum_{\mathcal C}\rho\ge c\nu\mathcal M,\qquad
 \rho(G,l)\le2\nu\sigma(G,l)+e(G,l),\qquad
 \sum_{\mathcal C}e=o(\nu\mathcal M). \tag{1}
$$

这里需要说明为何前文的短区间可以换成完整周期。对 $7\le p\le y$ 的全部素数，以及 $y<p\le Y$ 中 $k_p=\operatorname{ord}_p(100)$ 与 $h$ 互素的素数，完整平均中，第 3 节由 $t$ 到 $j$ 的每一项换元都是等式，连附加 $j\bmod m_0$ 的条件也一样。故该文 (3) 成立并省去尾段误差。对 $(k_p,h)>1$，第 5 节的单项比例上界 $4/(k_p/(k_p,h))$ 仍成立。第 7 节的短周期扣除仅使用带同余条件的 (3)，其余估计与所取周期无关。因此同一证明给出 (17) 的完整周期版本以及上述上界。这里没有从某个短区间存在好点直接推断其完整周期占比。

## 3. 总有一个尺度让许多步长的小素因子部分很小

令 $\theta=\epsilon/2$。对任意固定 $\lambda>0$，存在有限多个常数 $0<\beta_J<\cdots<\beta_1\le\eta$，使得除去 $\sigma$ 权重总和不超过 $\lambda\mathcal M$ 的点后，每个剩下的点至少在一个 $U_i=X^{\beta_i}$ 处满足
$$
 u(U_i,h)\le U_i^\theta . \tag{2}
$$
这里不预先指定使用哪个尺度。

**将上界转为一个关于独立变量的估计。** 在[正幂筛选第 6 节](PowerSieve.md#6-只用到小素数的上界筛)的 (10) 中还可以取 $z=0$，约定 $0^0=1$。此时只多排除一个模 $q$ 的类，局部坏类仍至多 5 个，证明中的分组、模数上限和误差原样适用。完整平均 $j$ 后仍由该文 (11) 控制常数。

取 $V=X^\beta$，其中 $0<\beta\le\eta$ 稍后固定。首先舍去某个 $y<p\le V$ 满足 $p^2\mid h$ 的点。每个 $G$ 对应至多 $O(x_G/y+V)$ 个整数 $l$，合计为 $o(\mathcal M)$。这用到了 $G=X^{o(1)}$，以及 $p\mid G$ 时 $p\mid G l-11$ 不可能。对其余点，在 (10) 中取 $z=1,D_1=p$，以 $p\mid G l-11$ 指定一个类，得到
$$
 \sum_{\text{其余点}}\sigma\log u(V,h)
 \ll \mathcal M \sum_{y<p\le V}\frac{\log p}p
 \ll \mathcal M\log V .
$$
故再舍去 $u(V,h)>X^{1/10}$ 的点损失至多 $O(\beta\mathcal M)$。先把 $\beta$ 取得足够小，使这两步损失小于 $\lambda\mathcal M/2$。

对于余下的 $b=u(V,h)\le X^{1/10}$，条件 $b\mid G l-11$ 至多指定一个模 $b$ 的类。除 $b$ 的素因数外，$(y,V]$ 中没有其他素数整除 $h$。在 (10) 中取 $z=0,W=V,D_1=b$，得到这些点的 $\sigma$ 总和至多为
$$
 C_1\mathcal M\,\frac{1}{b}\prod_{y<p\le V}(1-1/p). \tag{3}
$$
这里用到 Mertens 估计，$C_1$ 不依赖 $b$ 和下文的尺度数。把每个质数的次数 $E_p$ 独立取为非负整数，概率为 $\Pr(E_p=a)=(1-1/p)p^{-a}$。式 (3) 的右侧正好是 $C_1\mathcal M$ 乘以 $\prod_{y<p\le V}p^{E_p}=b$ 的概率。只用这个模型给坏集合取上界，无需假定真实的步长中有任何独立性。

**寻找一段空白。** 取 $0<\xi<1/2$ 及正整数 $J$，令 $U_i=V^{\xi^{i-1}}$，$1\le i\le J$。在模型中，区间 $(U_i^\xi,U_i]$ 上所有 $E_p$ 均为 0 的事件 $D_i$ 相互独立，概率为 $\xi+o(1)$。因为 $J,\xi$ 固定，充分大时 $U_J^\xi>y$。由方差估计，发生的 $D_i$ 少于 $J\xi/2$ 个的概率是 $O(1/(J\xi))$。另一方面，
$$
 Z_i=\sum_{y<p\le U_i^\xi} E_p\log p,\qquad
 \mathbf E Z_i=\sum_{y<p\le U_i^\xi}\frac{\log p}{p-1}\ll \xi\log U_i .
$$
$Z_i$ 与各自的 $D_i$ 独立。因此 $D_i$ 发生而 $Z_i>\theta\log U_i$ 的下标数期望为 $O(J\xi^2/\theta)$。若 (2) 对全部尺度都不成立，则每个发生的 $D_i$ 都需要 $Z_i>\theta\log U_i$。由 Markov 不等式，模型中全部失败的概率为
$$
 O\left(\frac1{J\xi}+\frac{\xi}{\theta}\right).
$$
先选足够小的 $\xi$，再选足够大的 $J$，用 (3) 求和即得所需结论。

## 4. 选择同一个剩余类

在第 3 节取 $\lambda=c/8$。由 (1)，至少有一个尺度 $U=U_i$ 满足
$$
 \sum_{\substack{(G,l)\in\mathcal C\\u(U,h)\le U^\theta}}\rho(G,l)
 \gg_\epsilon \nu\mathcal M .
$$
取 $R$ 为全部不超过 $U$ 的正整数的最小公倍数。故 $u=u(U,h)\le U^\theta$ 时有 $u\mid R$，$v=h/u$ 与 $R$ 互素。均匀地选一个 $b\bmod R$。保留满足
$$
 b\equiv j_0\bmod u,\qquad p\nmid F_b(A)\quad(7\le p\le U)
 \tag{4}
$$
的点。前者的概率为 $1/u$。给定前者后，$b$ 与在一个完整周期中取 $j_0+ht\bmod R$ 同分布，因为 $(h,R)=u$。后者仅依赖这个剩余类，且把 $Y$ 缩到 $U$ 只会提高通过率。因此每点保留的概率至少为 $\rho(G,l)/U^\theta$。必有一个 $b$ 至少保留常数倍的 $\nu\mathcal M/U^\theta$ 个点。再按 $(r+1)\bmod2$ 分组，取人数较多的一组，公共值记为 $e$。

将每个 $G$ 的区间 $\mathcal I_G$ 分为长度不超过 $U$ 的段。总段数至多为 $O(X\mathcal W/U)$，因为所有 $x_G$ 都远大于 $U$。于是同一个 $G$ 的某一段至少有
$$
 \gg_\epsilon \frac{U^{1-\theta}\nu}{L^2(\log y)^3}
 \ \ge\ \lceil U^{1-\epsilon}\rceil
$$
个点（最后一步是对充分大的 $X$ 吸收固定常数及对数损失）。只取其中 $\lceil U^{1-\epsilon}\rceil$ 个，记作下标 $i$。

## 5. 合并位数

写 $j_i=\lfloor(r_i+1)/2\rfloor$。第 1 节给出 $v_i$ 两两互素，且都与 $R$ 互素。故有一个模 $D=R\prod_i v_i$ 的剩余类 $J$，满足
$$
 J\equiv b\bmod R,\qquad J\equiv j_i\bmod v_i\quad(\text{所有 }i).
$$
据 (4)，$J\equiv j_i\bmod h_i$。取 $d=2J+e-1$，则
$$
 d\equiv r_i\bmod 2h_i.
$$
这保证每个商都是整数。指数 $d+1$ 为 $2J$ 或 $2J+1$，故每个分子都整除相应的 $F_J(A_i)$。由 (4) 及 $p-1\mid R$，没有 $7\le p\le U$ 的素因数。由于 $3\mid A_i$，2、3、5 也均排除。第 1 节给出两两互素，前缀范围保证商有 $d$ 位。

最后，$\log R=\sum_{p^a\le U}\log p\ll U$，而
$$
 \log\prod_i v_i\le \lceil U^{1-\epsilon}\rceil\log X=o(U).
$$
令 $H=2D$，取本类中第一个 $d\ge3X$ 作 $d_0$。于是 $d_0<3X+H\le e^{CU}$，所有商均超过自己的前缀。这就得到结论。

[SameLength.lean](SameLength.lean) 证明公因数整除差值、短区间内的大素因子部分互素、以及公共同余类的存在和大小界。[SameDigits.lean](SameDigits.lean) 证明从该同余类恢复原题中的整数商、位数、小素因数排除，以及商为素数时的不动点结论。第 2 至 4 节的计数未在 Lean 中形式化。
