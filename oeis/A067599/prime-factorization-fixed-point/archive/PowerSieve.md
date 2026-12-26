# 整数商的每个素因数都能超过前缀大小的一个正幂

设 $X=10^N,\ L=\log X,\ \delta=9/(100\log 10)$。仍采用[前缀计数](PrimitiveCount.md#1-用到的两个外部结果)中的 Hooley 误差界 (4) 和 Hughes 预印本的 [Theorem 36](https://arxiv.org/pdf/2612.15815#page=40)。外部定理的地位和本地 Lean 核验范围同[对数幂的证明](GrowingTable.md)。本文中 $\log$ 为自然对数。

[SiftPeriods.lean](SiftPeriods.lean) 使用原题的定义，已证明整数商整除下文的成对乘积、下标变换、命中后的精确同余类、短周期在不同前缀之间的唯一性，以及若筛至 $y$ 且 $Q_d<(y+1)^2$ 时得到不动点的充分条件。外部输入、下文的渐近估计及达到该素性门槛的候选未由 Lean 给出。

**结论。** 存在绝对常数 $\eta>0$。对充分大的 $N$，任给至多 $X^{\eta/3}$ 个大于 1 的整数，至少有
$$
 X L^{-2+\delta-o(1)}
$$
个不同的 $m$，各自都有一个 $d$，满足
$$
 \begin{gathered}
 P=m-10\in(X,2X]\text{ 是素数},\quad \operatorname{ord}_P(10)=P-1,\quad
 10A<P\le100A,\quad A=a(m),\\
 X\le d\le 4X^{5/4},\qquad Q_d=(A10^{d+1}+1)/P\text{ 是 }d\text{ 位整数},\\
 p\mid Q_d,\ p\text{ 为素数}\quad\Longrightarrow\quad p>X^\eta .
 \end{gathered} \tag{1}
$$
还可以让 $Q_d$ 不被给定的任何一个整数整除。给定的表可以随 $X$ 变化，表中整数本身的大小没有上限。

这使最小素因数超过 $(\log Q_d)^{\eta/2}$。若 $Q_d$ 是合数，则其素因数个数计入重数后至多为
$$
 (5/(4\eta)+o(1))\,\frac{\log Q_d}{\log\log Q_d}.
$$
这仍随 $Q_d$ 增长，未得到固定个数的素因数，更未得到素性。即使一项满足 (1)，也要另外判定它是否为素数。

**方法。** 小素数可以同时放进带权素数比较，大素数只在前缀变化时作二次平均。还需处理一类特别的素数 $p$，即模 $p$ 的乘法阶与位数步长有非平凡公因数。若除去公因数后周期很长，比较两个素数在相同剩余类上同时出现的频率。若剩余周期很短，乘法阶的大素因数就必须全都出现在同一个前缀的步长内。对这部分同时使用两次筛法，一次筛前缀，一次筛可能整除候选的素数。

## 1. 参数及已知输入

取
$$
 y=L^B,\qquad Y=X^\eta,\qquad M=L^{20},\qquad T=\lfloor X^{1/4}\rfloor ,
$$
其中 $B$ 是足够大的常数，$\eta$ 是足够小的正常数。为清楚起见，本页用 $M$ 代表周期截断值，与前缀无关。常数的选择顺序见第 9 节。

按[对数幂的证明第 3 节](GrowingTable.md#3-使每个标记素数的贡献都可分开)，用 $y$ 作小素数上限，Hughes 模型的上限 $w$ 取 $L$ 的更高固定次幂。设
$$
 m=G l,\qquad P=G l-10,\qquad h=(P-1)/2 .
$$
这里 $G$ 就是该文的 $3^u R b v$，$l$ 是最后选取的素数。$G$ 只含素因数 3 和大于 $y$ 的素因数。令 $\mathcal G$ 为该文实际使用的不同 $G$ 的集合，置
$$
 \mathcal W=\sum_{G\in\mathcal G}1/G,\qquad
 \mathcal M=\frac{X\mathcal W}{L^2(\log y)^3}.
$$
有 $\max G=X^{o(1)},\ \mathcal W\ge L^{\delta-o(1)}$。对每个 $G$，令 $l$ 在
$$
 \mathcal I_G=((X+10)/G,(2X+10)/G]
$$
中取值，记 $x_G=X/G$。当 $l$ 为素数时，$A=A_G+10l$，常数 $A_G$ 由 $G$ 和末素数位数确定。实际上这一位数对整个 $\mathcal I_G$ 固定，见[长度调节](PrimitiveCount.md#4-把编码的位数调到正确位置)。以后放宽求和范围让 $l$ 取任意整数时，仍把 $A$ 定义为这个一次式，并不要求它仍是 $G l$ 的真实编码。

令 $\mathcal C$ 是上篇构造中 $l,P$ 均为素数、$P\equiv7\bmod40$、$3\mid A$、$h$ 没有不超过 $y$ 的素因数且 10 是模 $P$ 的原根的数对 $(G,l)$。前缀比例已满足。分解唯一，故 $P$ 也唯一确定数对。写
$$
 F_j(A)=(100^j A+1)(10\cdot100^j A+1),\quad
 b_p(j)=\mathbf1_{p\mid F_j(A)},\quad
 k_p=\operatorname{ord}_p(100)\quad(p\ge7).
$$
记 $\mathbf E_j$ 为在全部有关周期的公共倍数上均匀平均。它只用于有限集合。令
$$
 S(j)=\prod_{7\le p\le y}(1-b_p(j)),\quad
 \sigma=\mathbf E_j S(j),\quad
 \sigma_{m_0,b_0}=\mathbf E_{j\equiv b_0\bmod m_0} S(j) .
$$
条件平均在公共周期中额外纳入 $m_0$。各个 $\sigma$ 依赖 $G,l$。

**出发点。** 对所有足够大的 $X$，
$$
 \sum_{\mathcal C}\sigma\ \ge\ c_1\mathcal M \tag{2}
$$
有绝对常数 $c_1>0$，可与 $B$ 无关。这里须保留上篇主项中的对数因子。具体地，[上篇第 4 节](GrowingTable.md#4-留下短区间内的候选)在每个 $G$ 的模型和中至少得到常数倍的 $x_G/(L(\log y)^3)$，因为大素数 $l$ 仅需固定的模 120 的单位类，筛乘积至少为常数倍的
$$
 (\log w)\ (\log y)^{-4}\ (\log y/\log w).
$$
第 2 节的相对误差以绝对常数控制。求和后，素数比较误差 $O_B(X L^{-10})$ 和 Hooley 扣除量 $O(XL^{-1}\log L)$ 均为加权主项的低阶项。去掉 $\log P$ 的权重，再用 $\bar V\le\sigma$ 即得 (2)。标记素数区间带来的常数保留在同一个 $\mathcal W$ 中。只要求 $X$ 的起点可依赖 $B$。

对每个 $(G,l)\in\mathcal C$，按[原根引理](PrimitivePrefix.lean)取首个可行位数 $r$，令
$$
 d_t=r+2ht,\qquad j_t=\lfloor(r+1)/2\rfloor+ht,\qquad 1\le t\le T.
$$
$Q_{d_t}$ 的分子是 $F_{j_t}(A)$ 中的一个因子。已经消去 2、3、5。以下通过率均指 $t$ 在这个区间内的比例。

## 2. 乘法阶与步长互素的部分

称 $y<p\le Y$ 且 $(k_p,h)=1$ 的素数为集合 $\mathcal O$，其他 $y<p\le Y$ 的素数为集合 $\mathcal B$。对 $p\le y,\ p\ge7$，由 $k_p\mid p-1$ 自动有 $(k_p,h)=1$。设
$$
 V(j)=S(j)\prod_{p\in\mathcal O}(1-b_p(j)),\qquad
 \nu=\prod_{y<p\le Y}(1-2/p)\asymp(\log y/\log Y)^2.
$$
对所有 $1\le m_0\le M$ 和 $0\le b_0<m_0$，定义
$$
 R_{m_0,b_0}=\frac{m_0}T
 \sum_{\substack{1\le t\le T\\j_t\equiv b_0\bmod m_0}}V(j_t).
$$

**平均引理。** 固定足够大的 $B$ 和足够小的 $\eta$ 后，存在各自非负的误差 $e_{m_0,b_0}(G,l)$，同时满足
$$
 \begin{split}
 \tfrac12\nu\,\sigma_{m_0,b_0}-e_{m_0,b_0}
   &\le R_{m_0,b_0}\le 2\nu\,\sigma_{m_0,b_0}+e_{m_0,b_0},\\
 \sum_{\mathcal C}\sum_{m_0\le M}\ \sum_{b_0<m_0}e_{m_0,b_0}
   &\ll X\mathcal W L^{-10}.
 \end{split} \tag{3}
$$
注意这里计入了所有短模数和所有相位。其后即使从中挑选最不利的剩余类，也不需要把误差再乘以素数的个数。

下面两节证明 (3)。

## 3. 把短平均改成完整周期平均

沿用[分组筛](PrimitiveCount.md#2-一个只占用固定次幂模数的筛法)中的 $U,E$，使真实通过指示函数介于 $U-E$ 和 $U$ 之间，二者均由素数集的乘积展开而来。对于 $7\le p\le y$ 只用一组，取偶截断值
$$
 J=2\lceil1000\log L\rceil.
$$
记这组的权重为 $U_s,E_s$。对于 $y<p\le Y$，按 $Y^{2^{-i-1}}<p\le Y^{2^{-i}}$ 分组，截断值 $2k+2i$，其中 $k$ 为足够大的绝对常数。令 $C$ 为分组筛中的模数指数。只对 $\mathcal O$ 作筛时记 $U_o,E_o$，对该范围全部素数作筛时记 $U_f,E_f$。有
$$
 U_s U_o-E_s U_o-U_s E_o\le V\le U_s U_o. \tag{5}
$$
任一乘积展开后，项的形式是 $\pm\prod_{p\mid d} b_p(j)$，$d$ 平方自由。每个这样的乘积中每个 $d$ 至多出现一次，且
$$
 d\le D_0=y^{J+1}Y^C .
$$
固定 $\eta$ 使得 $\eta(C+1)<1/1000$。因 $y^{J+1}=X^{o(1)}$，充分大时 $D_0\le X^{1/500}$。空乘积约定为 1。

由于 $m_0\le M<y$，$h$ 与 $m_0$、所有所用的 $k_p$ 均互素。对任一项，$j_t$ 在长度 $\operatorname{lcm}(m_0,(k_p)_{p\mid d})\le m_0 d$ 的周期内跑遍全部剩余类。在其中取 $j_t\equiv b_0\bmod m_0$ 所得的归一化平均恰为条件平均。尾段和归一化误差至多 $O(m_0^2 d/T)$。逐项相加，把 (5) 两端应用于 $R_{m_0,b_0}$ 后，可改为对 $j\equiv b_0\bmod m_0$ 的完整周期平均，误差 $O(M^2D_0^2/T)\ll X^{-1/5}$。

**在展开式中补回 $\mathcal B$。** 对已改成完整周期的平均，将 $U_o,E_o$ 换成 $U_f,E_f$。固定 $G$、任意一项和任意 $j$，只在某个 $p\mid d$ 有素数 $r>y$ 同时满足 $r\mid k_p,\ r\mid G l-11$ 时才需计入误差。这里用到 $h$ 没有小素因数。为上界放宽到 $l$ 遍历 $\mathcal I_G$ 中所有整数，并仅要求这两个整除关系。每个 $p\mid d$ 对 $l$ 至多给出两个模 $p$ 的类。若 $r\mid G$ 则 $r\mid G l-11$ 不可能。若 $r\nmid dG$，则多出一个独立的模 $r$ 条件。有
$$
 \sum_{d}\frac{2^{\omega(d)}}d\le\prod_{7\le p\le Y}(1+2/p)\ll L^2,\qquad
 \sum_{p\mid d}\ \sum_{\substack{r\mid k_p\\r>y}}\frac1r\ll L/y ,
$$
第二个不等式用 $\prod_{p\mid d} k_p\le d$。若 $r\mid d$，则 $r,p$ 是两个不同的选中素数，$p\equiv1\bmod r$。此时即使完全丢掉 $r\mid G l-11$ 的要求，归一化损失也至多
$$
 \ll L^2\sum_{r>y}\frac1r
       \sum_{\substack{p\le Y\\p\equiv1\bmod r}}\frac1p
 \ll L^3/y .
$$
这里内和直接对 $p=1+ir$ 估计。每个模类计数误差至多 1，所有 $d,p,r$ 合计在归一化前至多 $O(D_0^2 L^2)$，因 $2^{\omega(d)}\le d$。这些界对每个 $j$ 一致。于是对 (5) 中任一乘积，换成全体素数的同类权重后，按 $l$ 对绝对误差求和再除以 $x_G$，至多
$$
 O(L^3/y+X^{-1/2}). \tag{6}
$$
这个替换利用的是展开式的系数。去掉一个素数只消除含该素数的项，不改变其他项。分组和各截断值在替换前后固定不变。

## 4. 对前缀的末素数作二次平均

现在把 $l$ 在 $\mathcal I_G$ 内按所有整数均匀平均，结果记为 $\mathbb E_l$。比较模型是在每个素数处独立均匀选取 $A\bmod p$。因 $A=A_G+10l$，$p\ne2,5$，由中国剩余定理，任意模数 $d$ 的有界函数，在两种平均下相差 $O(d/x_G)$，这里函数绝对值至多 1。

在独立模型中，固定 $j$，有 $\mathbf E b_p(j)=2/p$，因为 $p\ge7$，两个禁类不同。$U_f,E_f$ 的模型均值记为 $u_f,e_f$，与 $j$ 无关。由分组筛的误差界，取 $k$ 足够大使
$$
 \nu\le u_f\le(1+1/16)\nu,\qquad 0\le e_f\le\nu/16 .
$$
小素数的 $E_s$ 则有
$$
 \mathbb E_l \mathbf E_{j\equiv b_0\bmod m_0} E_s(j)
 \le\frac{(\sum_{7\le p\le y}2/p)^{J+1}}{(J+1)!}+O(X^{-1/2})
 \ll L^{-200} .
$$
求和误差可由至多 $D_0$ 项、每项模数至多 $D_0$ 得到。

令 $W_s$ 为 $U_s$ 或 $E_s$，$W_f$ 为 $U_f$ 或 $E_f$，$w_f$ 为相应的模型均值。则
$$
 \mathbb E_l\left|\mathbf E_{j\equiv b_0\bmod m_0}
           W_s(j)(W_f(j)-w_f)\right|^2
 \ \ll\ L^6 M y^{-1/3}+X^{-1/2}. \tag{7}
$$
这里及以下的常数可取绝对常数。为证明它，引入两个独立的条件下标 $j,j'$。先把 $l$ 的平均换成独立模型。展开平方，至多 $O(D_0^2)$ 项，每项模数至多 $D_0^2$，所以总误差 $O(D_0^4/x_G)$。在独立模型中，小素数与大素数分离。大素数部分是中心化的，两项大素数集不相交时贡献为零。

若两项共用某个 $p>y$，须估计 $\mathbf E[b_p(j)b_p(j')]$ 和 $(2/p)^2$。前者至多 $2/p$，且只有 $100^{j-j'}$ 模 $p$ 等于 $1,10,10^{-1}$ 之一时才可能非零。这三种情况合计的条件比例至多 $3m_0/k_p$。对其余每个素数，不论大小，按它没出现、只出现于某一边、两边均出现分类，绝对贡献和至多 $1+6/p$。对中心化后减去的均值乘积也有同一界。逐个指定一个共用的大素数，上界为
$$
 \ll \prod_{7\le q\le Y}(1+6/q)
 \sum_{p>y}\left(\frac M{p k_p}+\frac1{p^2}\right)\ll L^6 M y^{-1/3}.
$$
最后用到
$$
 \sum_{p>y}\frac1{p k_p}\ll y^{-1/3}. \tag{8}
$$
事实上在 $R<p\le2R$ 中，$k_p<R^{1/3}$ 的素数都整除 $\prod_{i\le R^{1/3}}(100^i-1)$，由对数大小至多 $O(R^{2/3})$ 个。其余各用 $1/k_p\le R^{-1/3}$，再对二倍区间求和。这证明了 (7)。

用 Cauchy 不等式取 (7) 的平方根，结合 $0\le U_s-S\le E_s$、(5)、(6) 和模型均值界，对每个 $m_0,b_0$ 都有 (3) 第一行，所需误差在 $\mathcal C$ 上的和至多
$$
 \ll X\mathcal W (L^{-200}+L^{13}y^{-1/6}+L^3/y+X^{-1/5}).
$$
只须 $B\ge1000$，即使把误差乘 $M^2$ 仍得到 (3) 第二行。

## 5. 公因数很大，剩余周期仍然很长

对 $p\in\mathcal B$ 写
$$
 g=(k_p,h)>1,\qquad m_p=k_p/g .
$$
$g$ 的所有素因数大于 $y$。若 $p\mid F_{j_t}(A)$，则 $j_t$ 模 $k_p$ 落在至多两个类内，因此通过步长 $h$ 时至多命中 $2(T/m_p+1)$ 次。因 $m_p\le Y<T$，比例至多 $4/m_p$。

先处理 $m_p>M$。固定 $g$，对每个 $\rho\bmod g$ 令
$$
 Z_\rho(l)=
 \sum_{\substack{y<p\le Y,\ g\mid k_p\\ m'=k_p/g>M}}
 \frac1{m'}\,\mathbf1_{\exists j\equiv\rho\bmod g:\ p\mid F_j(A)} .
$$
每一项的指示函数要求 $A$ 落在模 $p$ 的至多 $2m'$ 个类内。不同 $p$ 的这些条件可以用中国剩余定理相乘。因全部 $j_t$ 在模 $g$ 时取同一个值，只需估计 $\max_\rho Z_\rho(l)$。

给定 $g\mid G l-11$，$g$ 仅有大于 $y$ 的素因数。若 $(G,g)>1$ 则不可能，反之 $l$ 在一个固定类中。记 $Z_{\rho,p}$ 是 $Z_\rho$ 的第 $p$ 项。因 $(p p',g)=1$ 对不同的两个参与素数成立，且 $gpp'\le Y^3\ll x_G$，条件下对 $l$ 在 $\mathcal I_G$ 中所有整数取平均有
$$
 \mathbb E_l\left[\left.\sum_\rho\sum_{p\ne p'} Z_{\rho,p}Z_{\rho,p'}
       \ \right|\ g\mid G l-11\right]
 \ll g\left(\sum_{\substack{p\le Y\\p\equiv1\bmod g}}\frac1p\right)^2
 \ll L^2/g .
$$
这里求和只需 $g\le Y$。比较平方的对角项与非对角项，$Z_\rho^2\le Z_\rho/M+\sum_{p\ne p'}Z_{\rho,p}Z_{\rho,p'}$。取最大值再用 Cauchy 不等式，得到条件平均下
$$
 \mathbb E_l[\max_\rho Z_\rho\mid g\mid G l-11]\ll 1/M+L/\sqrt g .
$$
在完整整数区间内，$g\mid G l-11$ 的比例至多 $2/g$。故将全部 $g>y$ 相加，$m_p>M$ 的坏素数造成的通过率损失，在 $\mathcal C$ 上加起来至多
$$
 O\big(X\mathcal W(L/M+L/\sqrt y)\big)=o(\nu\mathcal M). \tag{9}
$$
这个估计没有把未知起点当成随机量。

## 6. 只用到小素数的上界筛

处理 $m_p\le M$ 之前，需要在原来前缀的条件下，估计 $h$ 有多少素因数。以下是所需的统一上界。写
$$
 \lambda(W)=\log(\log W/\log y),\qquad
 n(W,h)=\#\{y<q\le W:\ q\text{ 为素数},\ q\mid h\},\qquad y<W\le Y^2 .
$$
$z$ 取 1 或 $3/4$。考虑一个整数 $D_1\le X^{1/10}$，其全部素因数都大于 $y$，限制 $l$ 在一个指定的模 $D_1$ 的类内。对固定 $G$，只在 $(G,l)\in\mathcal C$ 求和，记 $n_*(W,h)$ 为 $n(W,h)$ 中再除去所有 $q\mid D_1$ 后的个数。则有
$$
 \sum_l S(j)\,z^{n_*(W,h)}
 \ \ll\ \frac{x_G}{D_1 L^2(\log y)^3}\,
             e^{-(1-z)\lambda(W)}\,R_G(j) , \tag{10}
$$
其中 $R_G(j)\ge1$ 与 $D_1$ 及指定类无关，并有
$$
 \mathbf E_j R_G(j)\ll1. \tag{11}
$$

**证明。** 取固定且充分小的 $\gamma>0$，令 $Z=X^\gamma$，要求 $Y^2\le Z$。在整数变量 $l$ 上筛所有 $7\le q\le Z$，可以丢掉 $q\mid G D_1$ 的条件。它们都超过 $y$，其倒数总和不超过 $O(L/y)$。对剩余的 $q$ 规定下列条件。

* 排除 $l\equiv0$ 及 $G l\equiv10\bmod q$。因为 $l,P>Z$ 均为素数，这不会排除被计数的点。
* $q\le y$ 还要排除 $G l\equiv11$ 和 $F_j(A_G+10l)\equiv0\bmod q$。
* $y<q\le W$ 在 $G l\equiv11\bmod q$ 时乘权重 $z$。若 $q\mid G$ 这个条件本来就不成立。

当 $q\le y$ 且 $q\ne11$ 时，前三个线性禁类互不相同，$F_j$ 的两个禁类也互不相同。若后两个与前三个有重叠，则称 $q$ 在 $j$ 处有重合。定义
$$
 R_G(j)=\prod_{\substack{7\le q\le y,\ q\nmid G,\ q\ne11\\
                           q\text{ 在 }j\text{ 处有重合}}}(1+20/q).
$$
一个重合素数最多使局部通过比例由 $1-5/q$ 增大到 $1-3/q$，比值至多 $1+20/q$。$q=11$ 单独计入绝对常数。因此均匀剩余类模型的上界为
$$
 \ll R_G(j)
 \prod_{7\le q\le Z}(1-2/q)
 \prod_{7\le q\le y}(1-3/q)
 \prod_{y<q\le W}(1-(1-z)/q)
 \ll \frac{R_G(j)e^{-(1-z)\lambda(W)}}{L^2(\log y)^3}.
$$
这里 $q$ 均为素数。由分组筛的上界得到 (10)。详细地，局部坏条件的均值至多 $5/q$，真实通过概率在每组内仍有绝对正下界，所以可用绝对常数截断。设此时的模数指数为 $C'$。对每个模数 $d\le Z^{C'}$ 只有至多 $5^{\omega(d)}\le d$ 个剩余类。由于筛模数与 $D_1$ 互素，模 $D_1$ 的指定类使主项除以 $D_1$。取 $2\gamma C'<1/4$，总误差 $O(X^{1/4})$ 被所写上界吸收。

要证明 (11)，固定 $q$ 和前三个类之一。重合条件只会为 $100^j\bmod q$ 指定至多两个非零值，因此比例至多 $6/k_q$。展开 $R_G$，按每一非空项中最大的素数分类，只保留它的重合要求，得到
$$
 \mathbf E_j R_G(j)
 \le1+\sum_{q\ge7}\frac{120}{q k_q}\prod_{7\le p<q}(1+20/p)\ll1 .
$$
由 Mertens 估计，最后的乘积至多为常数乘 $(\log q)^{20}$。[式 (8)](#4-对前缀的末素数作二次平均)中的二倍区间估计容许加入这一权重。

**排除含有过多素因数的步长。** 取 $W_i=y^{2^i}$，$1\le i\le i_{\max}$，其中最后一个是第一个达到 $Y$ 的数，故 $W_i\le Y^2$。置 $\lambda_i=i\log2$。给定任意 $\varepsilon>0$，可取只依赖 $\varepsilon$ 的 $C_0$ 使得除去的数对的 $\sigma$ 总和至多 $\varepsilon\mathcal M$，在保留的数对上同时有
$$
 n(W_i,h)\le \tfrac32\lambda_i+C_0\quad(1\le i\le i_{\max}). \tag{12}
$$

事实上，若 $n(W_i,h)\ge n_0=\lfloor3\lambda_i/2+C_0\rfloor+1$，取 $r=\lfloor n_0/40\rfloor$，设 $C_0\ge100$。从这些素数中均匀选 $r$ 个，其乘积对数的均值不超过 $(r/n_0)\log h\le L/40$，因 $h<X$。至少一半所选子集的乘积 $D_1$ 不超过 $X^{1/10}$。每个乘积规定单一条件 $D_1\mid G l-11$，无解时忽略。用 (10) 取 $z=1$，再用 (11)，可知这些数对的 $\sigma$ 总和至多为
$$
 \ll\mathcal M\frac{(\sum_{y<q\le W_i}1/q)^r}{r!\binom{n_0}r}
 \le O(\mathcal M)\left(\frac{\lambda_i+O(1)}{n_0-r}\right)^r .
$$
Mertens 估计的常数与 $i$ 无关。充分增大 $C_0$，括号可统一压到 $4/5$，求和即得结论。

## 7. 剩余周期很短时，步长必须含有指定的大因子

以下只在满足 (12) 的数对上计算。若 $p\in\mathcal B$ 且 $m_p\le M$，因为 $M<y$，在
$$
 k_p=g m_p,\qquad g=(k_p,h)
$$
中，$g$ 必为 $k_p$ 的全部大于 $y$ 的素因数幂之积。因此 $g$ 和 $m_p$ 都由 $p$ 决定，不再依赖前缀。对每个 $y<p\le Y$ 写成 $k_p=g m_0$，其中 $g$ 由这个规则确定。只需计入 $g>1,\ m_0\le M$ 的那些 $p$，并且只在 $g\mid h$ 时计入。

若在某个下标 $t$ 命中 $p\mid F_{j_t}(A)$，记 $\rho=j_t\bmod k_p$。必有
$$
 g\mid G l-11,\qquad p\mid F_\rho(A_G+10l),\qquad j_t\equiv\rho\bmod m_0 . \tag{13}
$$
前两条规定至多两个模 $D_1=gp$ 的类，因 $p>g$ 且 $(G,g)=1$。若后一个互素条件不成立，第一条不可能。对每个前缀，先收集由 (13) 给出的所有 $(m_0,\rho\bmod m_0)$，每个不同的类只收一次。由 (3)，这些命中与通过 $V$ 同时发生的比例至多为
$$
 2\nu\sum_{(m_0,b_0)\text{ 收到的类}}\frac{\sigma_{m_0,b_0}}{m_0}
 +\sum_{m_0\le M,\ b_0<m_0} e_{m_0,b_0}.
$$
**仅对主项**再放宽到所有可能的 $p,\rho$ 求和。这个先去重再求和的顺序保证 (3) 的误差不会因素数表过长而失效。

令 $W_{i-1}<p\le W_i$，其中 $W_0=y$。取 $z=3/4$ 或 1。由 (12)，每个满足 (13) 的点都允许在上界中乘以
$$
 z^{-3\lambda_i/2-C_0}\,z^{\omega(g)}\,z^{n_*(W_i,h)}\ \ge\ 1 .
$$
这里 $n_*$ 去掉 $D_1$ 的素因数，$g$ 的全部素因数都已计入 $n(W_i,h)$。若 $p\mid h$，左边只会更大。$gp\le Y^2$，可以应用 (10)。

对每个 $\rho$ 用 (10) 后，在 $j\equiv\rho\bmod m_0$ 上平均，此时 $R_G(j)$ 的均值未必有界。再对 $0\le\rho<k_p$ 加起来，每个模 $m_0$ 的类恰好出现 $g$ 次，从而重新得到 (11) 的完整平均。于是对应同一个 $p$，所有数对的主项损失之和至多
$$
 \ll \nu\mathcal M\,
 z^{-C_0}\exp\big((\tfrac32\log(1/z)-(1-z))\lambda_i\big)
 \frac{z^{\omega(g)}}p . \tag{14}
$$
这里的因子 $1/p$ 来自 $k_p/(m_0 gp)$。并未把各个 $p$ 的出现相位视作独立随机数。

## 8. 再对整除候选的素数作一次筛

先去掉满足以下条件的 $p$，对它们在 (14) 中用 $z=1$，
$$
 (p-1)/k_p\text{ 有大于 }M\text{ 的素因数}.
$$
由于 $k_p=\operatorname{ord}_p(100)$，它与 $\operatorname{ord}_p(10)$ 的比值只能是 1 或 $1/2$。这些大素因数也整除 10 的子群指数。对 $p\in(U,2U]$，有 $M>\log U$，所以[Hooley 误差界](PrimitiveCount.md#1-用到的两个外部结果)给出这些 $p$ 的倒数和为 $O(\log\log U/(\log U)^2)$。从 $y$ 起按二倍区间相加，损失合计为 $o(\nu\mathcal M)$。

其余 $p$ 有两个重要性质。

1. $p-1$ 没有位于 $(M,y]$ 的素因数。这种素因数既不可能出现在子群指数中，也不可能出现在 $k_p=g m_0$ 中。
2. $p-1$ 的所有大于 $y$ 的素因数恰好是 $g$ 的素因数。

于是对 $z=3/4$ 有
$$
 \sum_{\substack{W_{i-1}<p\le \min(W_i,Y)\\p\text{ 符合上述要求}}}
       \frac{z^{\omega(g)}}p
 \ \ll\ \frac{\log M}{\log y}\exp(-(1-z)\lambda_i). \tag{15}
$$
为核对这个筛法，把区间分成 $(U,2U]$ 或这样的区间的一部分。对整数 $p$ 筛到 $U^\gamma$，其中 $\gamma$ 可取第 6 节的同一小常数。筛去模 $q$ 的 0 类以限制素性，在 $M<q\le y$ 再筛去 1 类，$q>y$ 的 1 类乘权重 $z$。只使用 $q\ge7$。选 $B>20/\gamma$，所以 $U^\gamma>M$。分组上界和 Mertens 估计给出每段的加权个数上界
$$
 \ll\frac U{\log U}
 \frac{\log M}{\log y}\exp(-(1-z)\lambda_i).
$$
确实，筛到 $\min(y,U^\gamma)$ 产生的比值至多是所写比值的 $1/\gamma$ 倍。若 $U^\gamma\ge y$，则 $\log(U^\gamma)/\log y\ge(\gamma/2)\exp(\lambda_i)$。若 $U^\gamma<y$，则 $\exp(\lambda_i)\le2/\gamma$，仍只差绝对常数。最后各段除以 $U$，再用 $\log W_i/\log W_{i-1}=2$，即得 (15)。

合并 (14)、(15)，令
$$
 \theta=2(1-z)-\tfrac32\log(1/z)=\tfrac12-\tfrac32\log(4/3)>0 .
$$
由于 $\lambda_i=i\log2$，短周期主项的总损失至多
$$
 O\left(\nu\mathcal M\ z^{-C_0}
   \frac{20}{B}\sum_{i\ge1}e^{-\theta\lambda_i}\right)+o(\nu\mathcal M). \tag{16}
$$
第一处 $1-z$ 的节省来自前缀中的 $G l-11$，第二处来自 $p-1$。只使用其中一处时 $\theta$ 会变成负数，不能这样求和。

## 9. 合并及参数次序

先定分组筛的绝对常数 $k,C,C'$ 和 $\gamma$，再定足够小的 $\eta$，使
$$
 \eta(C+1)<1/1000,\qquad 2\eta<\gamma,\qquad 2\gamma C'<1/4 .
$$
(2) 的绝对常数 $c_1$ 只用模型中固定的模 120 条件、绝对的筛乘积界及小于固定比例的相对误差。先在 (12) 中取 $\varepsilon=c_1/4$，确定 $C_0$。随后取固定的 $B\ge1000,\ B>20/\gamma$，并大到使 (16) 的主项小于 $c_1\nu\mathcal M/8$。最后按上篇选择 Hughes 的精度和各标记区间。常数 $B$ 可以影响 $X$ 从多大开始适用。

由 (2)、(12)，保留数对的 $\sigma$ 总和至少为 $3c_1\mathcal M/4$。在 (3) 中取 $m_0=1$，所有通过 $V$ 的比例总和至少为 $3c_1\nu\mathcal M/8-o(\nu\mathcal M)$。因为 $\nu\asymp(\log y/\log Y)^2$，(3) 的总误差确为 $o(\nu\mathcal M)$。再扣掉 (9)、(16) 以及第 7 节的误差，得到
$$
 \sum_{\mathcal C}\frac1T\#\{1\le t\le T:\ p\nmid F_{j_t}(A)
               \text{ 对所有 }7\le p\le Y\}
 \gg \nu\mathcal M . \tag{17}
$$
每个前缀的贡献又至多为 $2\nu+e_{1,0}$。由 (3) 可知至少有 $\gg\mathcal M\ge X L^{-2+\delta-o(1)}$ 个不同前缀有合格的 $t$。$d_t$ 在 (1) 的范围内，且 $P>Y$，这就证明了不附加指定表格时的结论。

## 10. 一张另外指定的因子表

对表中每个整数取一个素因数 $f$。若 $f\le Y$ 已经解决。若 $f>Y$，令 $k=\operatorname{ord}_f(10)$。这里只需避免 $f$ 整除实际分子 $A10^{d_t+1}+1$。

* 若 $k\le\sqrt Y$，则每个 $G$ 对应的 $A_G+10l$ 至多落在 $k$ 个模 $f$ 的类中才会出现整除。这样的 $l$ 总数至多为 $O(x_G/\sqrt Y+\sqrt Y)$。这也安全地包含了 $P=f$ 时分子被 $f$ 整除的情况。
* 若 $k>\sqrt Y$，则对每个 $P$，命中的比例至多 $1/T+\gcd(k,P-1)/k$。把 $P-1$ 放宽到全部不超过 $2X$ 的正整数，利用 $\gcd(k,n)\le\sum_{d\mid k,\ d\mid n}d$，对应的比例总和至多 $2X/T+2X\tau(k)/k$，其中 $\tau(k)$ 是约数个数。由初等的 $\tau(k)\ll k^{1/6}$ 得 $O(X/T+XY^{-5/12})$。这一约数界可以直接把 $p\ge64$ 的部分用 $e+1\le2^e\le p^{e/6}$ 估计，有限个小素数各付一个常数。

即使同时对 $Y^{1/3}$ 个 $f$ 作上述扣除，合计仍为 $o(\nu\mathcal M)$，因为 $\#\mathcal G=X^{o(1)}$。因此 (17) 及其推出的不同前缀个数在附加整张表后仍成立。
