# 给每个候选数分配一个不同的大素因子

[后续证明](LongMatching.md)已把固定倍数区间的素数门槛提高到 $c_C\sqrt{N\log N}$，还给出了超过平方的区间版本。下文提供一条独立路线。

沿用[连续候选数的记号](Overlap.md)，$F_t=1+b x^t,\ Q_t=F_t/B,\ x=10^h,\ b=A10^D,\ y=-b$。其中 $x$ 和 $y$ 乘法独立。固定一个可行前缀，包括[两素数的两族](Phase.md)中的任意一族。

**定理。** 固定 $C>1$ 和 $\varepsilon>0$。当 $N$ 充分大时，在
$$
 I=\{t\in\mathbb Z:N\le t\le CN\}
$$
中，能为每一个 $t$ 选一个素数 $p_t$，使
$$
 \boxed{\qquad p_t\mid Q_t,\quad p_t>N^{1/2-\varepsilon},
 \qquad i\ne j\ \Longrightarrow\ p_i\ne p_j .\qquad} \tag{1}
$$
例如 $C=2$ 时，这保证了 $N+1$ 个不同的素数，分别来自指定的 $N+1$ 项。这个分配按区间分别作出。没有要求 $p_i\nmid Q_j$。也没有证明某个 $Q_t$ 本身就是素数。

下文是纸面证明，使用子空间定理的一个推论和两个对数的非阿基米德估计。没有给出 $N$ 的有效门槛。

## 1. 两个独立的幂同余

先证明一个小引理。若 $M$ 与 $xy$ 互素，$x,y$ 模 $M$ 生成的群的大小至多为 $L$，则
$$
 \log M=o(\sqrt L)\qquad(L\to\infty). \tag{2}
$$
这是对所有这样的模数一致的估计。设它不成立。沿一列 $L\to\infty$，有 $\log M\ge c\sqrt L$，其中 $c>0$ 固定。考虑格
$$
 \Lambda=\{(u,v)\in\mathbb Z^2:x^u y^v\equiv1\bmod M\}.
$$
其指数等于上述群的大小，故余面积不超过 $L$。取最短非零向量 $w$。对任何非零格向量 $(u,v)$，$M$ 都整除
$x^{u_+}y^{v_+}-x^{u_-}y^{v_-}\ne0$，从而 $\|w\|\gg\sqrt L$。另一方面，[抽屉原理](Overlap.md#2-先把会重复的素数幂放在一起)给出 $\|w\|\ll\sqrt L$。最短向量在格内本原，所以能补为一组基。从另一基向量减去适当整数倍的 $w$，平行分量长至多 $\|w\|/2$，垂直分量长至多 $L/\|w\|$。故两个基向量的长度均为 $O(\sqrt L)$。

由这两个向量分别得到 $U=x^{u_1}y^{v_1},\ V=x^{u_2}y^{v_2}$。它们是固定有限个素数生成的有理单位，乘法独立，对数高度均为 $O(\sqrt L)$。在每个 $p\mid M$ 处，$U-1,V-1$ 的赋值都至少是 $v_p(M)$。所以
$$
 \sum_\nu \log^-\max(|U-1|_\nu,|V-1|_\nu)
 \le-\log M\le -c\sqrt L,\qquad
 \log^- u=\min(\log u,0).
$$
[Corvaja 与 Zannier，命题 2，式 (2.8)](https://arxiv.org/pdf/math/0311030#page=7)说明，取充分小的固定正比例后，满足此条件的乘法独立的对只有有限多个。任意固定一对都不能容许 $M\to\infty$，矛盾。

特别地，若 $i\ne j$ 属于 $I$，那么模 $\gcd(F_i,F_j)$ 时 $y=x^{-i}$，且 $x^{i-j}=1$。因此
$$
 \log\gcd(F_i,F_j)=o(\sqrt N) \tag{3}
$$
在全部不同的 $i,j$ 上一致成立。

## 2. 同一个素数的最高幂与其他幂次

只考虑整除过某个 $F_t$ 的素数 $p$。它必为奇数且不整除 $xy$。写
$$
 m_p=\operatorname{ord}_p(x),\qquad
 a_p=\min\{v_p(x^{m_p}-1),v_p(y^{m_p}-1)\},\qquad W_p=a_p\log p .
$$
因为 $y\equiv x^{-t}\bmod p$，有 $a_p\ge1$。模 $p^{a_p}$ 时，$x^{m_p}=y^{m_p}=1$。模 $p$ 时已有的等式 $yx^t=1$ 也提升到模 $p^{a_p}$，因为 $p\nmid m_p$，而 $yx^t$ 的 $m_p$ 次幂模 $p^{a_p}$ 等于 1。具体地，把 $Z^{m_p}-1$ 除以 $Z-1$ 后代入 $Z=yx^t$，商模 $p$ 为 $m_p$。故模 $p^{a_p}$ 的群仍然只有 $m_p$ 个元素。由 (2) 及[素数幂求和界](Overlap.md#2-先把会重复的素数幂放在一起)得
$$
 W_p=o(\sqrt{m_p})\quad(m_p\to\infty),\qquad
 \sum_{m_p\le L} W_p\ll L^{3/2}. \tag{4}
$$

给定非空子集 $S\subseteq I$，把每个出现的素数 $p$ 分给 $S$ 中一个 $v_p(F_j)$ 最大的下标 $j$，平手时任选。若 $i\in S$ 是另外一个被 $p$ 命中的下标，令 $r=v_p(F_i)$。则 $p^r\mid F_j$，且 $m_p\mid i-j$。由 $x^{|i-j|}\equiv1\bmod p^r$ 以及 $y\equiv x^{-i}\bmod p^r$，还有 $y^{|i-j|}\equiv1\bmod p^r$。对 $x^{m_p}$ 和 $y^{m_p}$ 分别使用奇素数的提幂公式，得到
$$
 v_p(F_i)\log p\le W_p+v_p(|i-j|/m_p)\log p\le W_p+\log(CN). \tag{5}
$$
因此即使某个 $F_j$ 中 $p$ 的幂次很高，其余下标上同一个素数的贡献仍有统一控制。

取 $0<\varepsilon<1/2$ 即可，记 $P=N^{1/2-\varepsilon}$。称 $p>P$ 为大素数。若大素数在 $S$ 中命中至少两次，则 $m_p\le CN$。由 $\log p\le W_p$ 和 (4)，$m_p$ 一致趋于无穷，且 $\log(CN)\ll_\varepsilon\log p=o(\sqrt{m_p})$。它分给的下标之外还有至多 $CN/m_p$ 次命中。故
$$
 \sum_{i\in S\setminus\{j\}}v_p(F_i)\log p
 =o(N/\sqrt{m_p})=o(N/\log p). \tag{6}
$$
这里的两个小量都对 $S,p$ 一致。

## 3. 用到的两条赋值估计

均使用 [Bugeaud，Compositio Mathematica 132，定理 2，第 140 页](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/C29F69887B6E1FDAFA5557110BBA8433/S0010437X02000416a.pdf/linear-forms-in-two-m-adic-logarithms-and-applications-to-diophantine-problems.pdf#page=4)。为便于核查，写出这里需要的特例。设 $\ell$ 为奇素数，$\alpha,\beta$ 为模 $\ell$ 的有理单位，$\alpha\ne\pm1$，$u\ge1$ 是整数，$\alpha^u\ne\beta$。取 $g=\ell-1$，由费马小定理满足文中 (H1)，(H2) 对奇素数没有额外要求。两指数取 $u,1$，满足文中的互素要求。取 $\mu=4$。令 $L_1,L_2$ 分别不小于 $\log\ell$ 及对应有理数的对数高度，则
$$
 v_\ell(\alpha^u-\beta)
 \ll \frac{\ell L_1L_2}{(\log\ell)^4}
 \max\left\{\log\big((u/L_2+1/L_1)\log\ell\big)+0.64,\ 4\log\ell\right\}^{2}. \tag{7}
$$
这里不要求两底数乘法独立。

**小素数的单项上界。** 对 $p\mid F_t,\ t\in I$，取 $\ell=p,\alpha=x,\beta=-1/b,\ u=t$。可取 $L_1,L_2\asymp_{x,b}\log p$。因此对 $p\le P$ 有
$$
 v_p(F_t)\log p\ll p(\log N)^2 . \tag{8}
$$
所有小素数各取一次在 $I$ 上最大的贡献，总和为 $O(P^2(\log N)^2)=o(N)$。这特别说明任意一行的小素数部分的对数是 $o(N)$。

**除去一个大素数的全部幂次后还剩多大。** 若 $F_t=p^e R$，其中 $p>P,\ e\ge1$，则
$$
 \log(2R)\gg N/\log p . \tag{9}
$$
事实上 $F_t\equiv1\bmod 10^{D+ht}$。取 $\ell=5,\alpha=p,\beta=1/R,\ u=e$，可取 $L_1=\log p,\ L_2=\max(\log 5,\log R)$。式 (7) 右边至少为常数乘 $N$，所以
$$
 N\ll(\log p)L_2\left(1+\log(1+e/L_2)\right)^2 .
$$
又 $e\log p\le\log F_t\ll N$。置 $z=N/((\log p)L_2)$，则 $z\ll(1+\log(1+O(z)))^2$，故 $z$ 有界。这就是 (9)。若 $p$ 在 $I$ 中还整除另一项，那么 $\log p=o(\sqrt N)$，所以可把 (9) 左边换成 $\log R$。

## 4. 小素数对一个下标集合的总贡献

设 $k=|S|\ge\sqrt N$。本节证明一致估计
$$
 \sum_{t\in S}\sum_{p\le P} v_p(F_t)\log p=o(k\sqrt N). \tag{10}
$$
各素数在 $S$ 上达到最大值的一次已由 (8) 处理，合计 $o(N)$。对剩余各次使用 (5) 和 $W_p\ge\log 2$，只须估计 $\log N$ 乘以下式在 $S$ 上的和
$$
 H_t=\sum_{\substack{p\le P\\p\mid F_t}} W_p .
$$
合并相同周期，令
$$
 U_m=\sum_{\substack{p\le P\\ m_p=m}}W_p .
$$
由 $m_p\mid p-1$ 知 $m_p\le P$，周期为 $m$ 的素数至多有 $P/m$ 个。再由 (4) 有
$$
 U_m\ll P/\sqrt m,\qquad \sum_{m\le L} U_m\ll L^{3/2}.
$$
在每段 $L/2<m\le L$，有 $\sum U_m^2/m\ll(P/L^{3/2})\sum U_m\ll P$。故
$$
 \sum_{m\le P} U_m^2/m\ll P\log(2P).
$$

任意两个周期 $m,n$ 的命中同余类若相交，交集是模 $\operatorname{lcm}(m,n)$ 的一个同余类。因为 $mn\le P^2<N$，在 $I$ 上交集大小至多为常数乘 $N\gcd(m,n)/(mn)$。于是
$$
 \begin{aligned}
 \sum_{t\in I} H_t^2
 &\ll N\sum_{m,n\le P}U_mU_n\frac{\gcd(m,n)}{mn}\\
 &\le N\sum_{d\le P}d\left(\sum_{j\le P/d}\frac{U_{dj}}{dj}\right)^2\\
 &\ll N\log(2P)\sum_{m\le P}\frac{\tau(m)U_m^2}{m}
 \le NP^{1+o(1)} .
 \end{aligned}
$$
最后一步前用柯西不等式，权重为 $1/j$，最后用通常的约数界 $\tau(m)\le P^{o(1)}$。因此
$$
 (\log N)\sum_{t\in S}H_t\le (\log N)\sqrt{kN P^{1+o(1)}}=o(k\sqrt N),
$$
因为 $P/k\le N^{-\varepsilon}$。这证明了 (10)。

## 5. 每一组下标都有足够多的不同大素数

当 $N$ 充分大时 $P>B$，所以分子和商有完全相同的大素数。反设 (1) 对任意大的某些 $N$ 失败。由有限婚配定理，存在非空 $S\subseteq I$ 使这些项的大素数的并集大小小于 $k=|S|$。取这样的 $S$ 中基数最小的一个。每个大素数都在其中出现至少两次，否则删除独自含有它的下标后仍是反例。

按第 2 节把每个大素数分给 $S$ 中它的幂次最高的一行。设有 $z$ 行没有分到大素数，则 $z\ge1$。至少分到两个大素数的行至多有 $z-1$ 行，它们合起来分到的大素数个数至多 $2(z-1)$。

先任取一个没有分到大素数的下标 $i$。由 (8)，$F_i$ 的小素数部分对数为 $o(N)$。对它的每个大素数 $p$，整份 $p^{v_p(F_i)}$ 都整除分到 $p$ 的那一行。由 (3) 得
$$
 cN\le \log F_i\le o(N)+\sum_{j\in S\setminus\{i\}}\log\gcd(F_i,F_j)
                 \le o(N)+k\,o(\sqrt N)
$$
其中 $c>0$ 固定。所以 $k/\sqrt N\to\infty$，特别地可以用 (10)。

令 $\mathcal P_1$ 为分给只得到一个大素数的行的那些素数。考虑所有行的 $F_i$，各自除去分给本行的大素数的全部幂次，记剩余部分的对数之和为 $E$。用没有分到大素数的行，以及只分到一个大素数的行的 (9)，得
$$
 E\gg Z,\qquad Z=zN+\sum_{p\in\mathcal P_1}N/\log p .
$$
因为 $\log p=o(\sqrt N)$，而至少有 $k-2z$ 行只分到一个大素数，所以 $Z\gg k\sqrt N$。

另一方面，小素数对 $E$ 的贡献由 (10) 知为 $o(Z)$。每个大素数只需计入它分给的那一行之外的贡献。由 (6)，所有 $p\in\mathcal P_1$ 合计贡献 $o(Z)$。剩下至多 $2(z-1)$ 个大素数，每个贡献 $o(N)$，总和也是 $o(Z)$。这与 $E\gg Z$ 矛盾，定理得证。

## 6. 单独出现，或者有两个达到严格最高幂次的素数

还可以对同一区间 $I$ 内的各项作如下区分。除 $o(N)$ 项之外，至少有下列一条成立。

1. 有一个大素数只整除本项。
2. 有两个不同的大素数，它们在本项中的幂次都严格高于在其他每一项中的幂次。

证明时不需要婚配定理。仅保留每个大素数在取得**严格**最高值的那一行的幂次。若最高值出现多次，就全部舍去。后者所舍去的贡献至多是只保留其中一次时损失的两倍。由[总重复量](Overlap.md)及 (10)，全部舍去的部分连同小素数部分的对数共计 $O(N^{3/2})$。若两条都失败，本行没有保留大素数，或只保留了一个还在别行出现的大素数。前者损失至少 $cN$，后者由 (9) 及 (3) 知损失除以 $\sqrt N$ 一致趋于无穷。故这样的行只有 $o(N)$ 个。

这条结论也说明为什么要区分素数和素数幂。第二条完全允许那两个素数在别处以较低的幂次出现。
