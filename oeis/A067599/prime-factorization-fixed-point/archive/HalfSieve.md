# 让每个素因数都超过前缀的近平方根

取 $X=10^N,\ L=\log X,\ \delta=9/(100\log10)$。外部输入仍为[前缀计数](PrimitiveCount.md#1-用到的两个外部结果)的 Hooley 估计 (4) 和 Hughes 预印本的 [Theorem 36](https://arxiv.org/pdf/2612.15815#page=40)。以下是纸面证明，未在本地重放两个外部结果。

**结论。** 对任意固定 $0<c<1/2$，存在常数 $a>1$，使每个充分大的 $N$ 都有至少
$$
 X L^{-2+\delta-o(1)}
$$
个不同前缀 $m$，各自都有一个 $X^{1+a}/2\le d\le 6X^{1+a}$，满足
$$
 \begin{gathered}
 P=m-10\in(X,2X]\text{ 是素数},\quad \operatorname{ord}_P(10)=P-1,\quad
 10A<P\le100A,\quad A=a(m),\\
 Q_d=\frac{A10^{d+1}+1}{P}\ \text{是 }d\text{ 位整数},\qquad
 p\mid Q_d,\ p\text{ 为素数}\quad\Longrightarrow\quad p>X^c .
 \end{gathered} \tag{1}
$$
这里 $a(m)$ 始终表示原题的编码函数。对任意固定 $0<b<c$，还可以事先给出不超过 $X^b$ 个大于 1 的整数，允许它们随 $X$ 改变，要求每个商避开整张表。

例如 $c=0.49$ 可以取到。代价是允许位数比[原来的正幂筛选](PowerSieve.md)长得多。界中与 $X$ 比较的量是最小素因数。为了证明 $Q_d$ 是素数，需要的试除门槛是 $\sqrt{Q_d}$，量级完全不同。

**主要困难。** 模 $p$ 的限制由乘法阶 $k_p$ 控制。把所有 $k_p$ 的小素因数部分先固定，很多剩下的条件可以用中国剩余定理分开。不过两两相关小还不足以使用高阶容斥。下面先控制两个共用大素因数的条件同时命中的总量，再证明每追加一个条件只会把误差放大一个可控的因子。最后用一个次数固定的多项式，把完整周期上的估计带回有限区间。

## 1. 记号和需要的平均

采用[正幂筛选第 1 节](PowerSieve.md#1-参数及已知输入)给出的 $\mathcal C,\ \mathcal I_G,\ x_G=X/G,\ \mathcal W,\ \mathcal M$ 及
$$
 m=G l,\quad h=(P-1)/2,\quad A=A_G+10l,\quad
 d_t=r+2ht,\qquad j_t=\lfloor(r+1)/2\rfloor+ht .
$$
$G=X^{o(1)}$，此估计在 $G$ 上一致。$y=L^B$，$B$ 为充分大的固定常数。$h$ 的全部素因数都大于 $y$，且 $3\mid A$。记
$$
 F_j(A)=(100^j A+1)(10\cdot100^j A+1),\quad
 b_p(j)=\mathbf1_{p\mid F_j(A)},\quad k_p=\operatorname{ord}_p(100)\qquad(p\ge7).
$$
在数对 $(G,l)\in\mathcal C$ 上，$F_{j_t}$ 包含所求分子。放宽到 $l\in\mathcal I_G$ 的全部整数时，仍用同一个一次式和 $F_j$。$\mathbf E_j$ 表示对有关周期的公共倍数均匀平均。$\mathbf E_l$ 表示对一个固定 $G$ 的上述全部整数均匀平均。设
$$
 Z=X^c,\quad \nu_V=\prod_{y<p\le V}(1-2/p),\quad
 S(j)=\prod_{7\le p\le y}(1-b_p(j)),\qquad \sigma=\mathbf E_j S(j).
$$
下文以 $p,q$ 表示素数。由前文 (2)、(10)、(11) 有
$$
 c_1\mathcal M\le\sum_{\mathcal C}\sigma\ll\mathcal M,\qquad
 \mathcal M=\frac{X\mathcal W}{L^2(\log y)^3},\quad
 \mathcal W\ge L^{\delta-o(1)}. \tag{2}
$$
$c_1>0$ 为绝对常数。所需的主要估计是对 $T=\lfloor X^a\rfloor$ 有
$$
 \sum_{\mathcal C}\frac1T\sum_{T\le t<2T}
       \prod_{7\le p\le Z}(1-b_p(j_t))\gg \nu_Z\mathcal M . \tag{3}
$$
各前缀的上界将同时给出。

## 2. 分开周期的小素因数和大素因数

先取充分大的固定整数 $K$。取 $\eta=\eta_0/K$，$\eta_0>0$ 为充分小的固定常数。设
$$
 Y=X^\eta,\qquad R=X^\beta,\qquad \beta=\eta/K .
$$
要求 $R<Y<Z$。把 $(y,Z]$ 的素数分成三类。

* $\mathcal D$ 包含 $p\le Y$ 且 $k_p$ 的素因数都不超过 $R$ 的素数。
* $\mathcal H$ 包含 $k_p$ 有大于 $R$ 的素因数且 $i_p=(p-1)/k_p\le X^\xi$ 的素数。$\xi>0$ 是稍后选取的固定小数。
* 剩下的是 $\mathcal E$。

$\mathcal D$ 包含 $(y,R]$ 中所有素数。写
$$
 \nu_*=\prod_{p\in\mathcal D}(1-2/p),\quad
 \mu=\sum_{p\in\mathcal H}2/p .
$$
有 $\nu_Z\le\nu_*\le\nu_R\ll_c K^4\nu_Z$ 及 $\mu\le2\log(c/\beta)+O(1)$。同时
$$
 \sum_{p\in\mathcal E}\frac1p\ll_c K^2 e^{-K/4}+o(1). \tag{4}
$$

为证明 (4)，先处理 $i_p>X^\xi,\ R<p\le Z$。若 $i_p$ 含有大于 $L$ 的素因数，按[前缀计数 (4)](PrimitiveCount.md#1-用到的两个外部结果)从 $R$ 起对二倍区间求和，倒数和是 $o(1)$。其余情形中，取 $0<\lambda<\min(\xi,\beta/4)$。$p-1$ 有一个素因数都不超过 $L$ 的约数 $D\in[X^\lambda,LX^\lambda]$，逐个乘入 $i_p$ 的素因数即可。对 $Y<p\le Z$ 且 $k_p$ 的素因数都不超过 $R$ 的部分，除去上述 $i_p>X^\xi$，取 $\xi<\beta$，可知 $p-1$ 的素因数也都不超过 $R$。它有一个这样的约数 $D\in[Y^{1/4},RY^{1/4}]$。

在这两种情形，分别写 $(U,V)=(R,L)$ 或 $(Y,R)$。对所选的 $D$ 都有 $D\le U^{1/2}$。由 Brun–Titchmarsh 不等式，在 $U<p\le Z$ 对 $p\equiv1\bmod D$ 的倒数求和，得到上界 $O_c(K^2/\varphi(D))$，例如分二倍区间逐一应用即可。这里以及下文写 $\ll_c$ 时也容许依赖已经固定的 $\eta_0$。
取 $u=1/\log V$，用非负积性函数
$$
 w(1)=1,\qquad w(q^e)=q^{eu}-q^{(e-1)u}\quad(e\ge1).
$$
令 $D_0$ 分别为 $X^\lambda,Y^{1/4}$。存在上述约数 $D$ 的每个 $p$ 都有
$$
 \sum_{\substack{d\mid p-1,\ d\le U^{1/2}\\ q\mid d\ \Rightarrow\ q\le V}}
      w(d)\ge\sum_{d\mid D}w(d)=D^u\ge D_0^u .
$$
而
$$
 \prod_{q\le V}\left(1+\sum_{e\ge1}\frac{w(q^e)}{\varphi(q^e)}\right)\ll1 .
$$
确实，内和为 $(q^u-1)/((q-1)(1-q^{u-1}))\ll(\log q)/(q\log V)$。将素数剩余类上界应用于每个 $d$，倒数和至多 $O_c(K^2 D_0^{-u})$，第一种情形趋于 0，第二种给出 (4)。

## 3. 先筛掉小素因数周期

在 $\mathcal C$ 上，对每一类素数加上上标 $0$ 表示只用 $(k_p,h)=1$ 的部分。放宽到其他整数 $l$ 时，定义为只剔除存在素数 $q>y$ 同时整除 $k_p,G l-11$ 的那些 $p$。这个定义在 $\mathcal C$ 上与互素条件相同。设
$$
 V(j)=S(j)\prod_{p\in\mathcal D^0}(1-b_p(j)).
$$
取[正幂筛选第 3 节](PowerSieve.md#3-把短平均改成完整周期平均)中的非负权重
$$
 U=U_s U_o,\qquad E=E_s U_o+U_s E_o .
$$
下标 $s$ 仍针对 $7\le p\le y$，下标 $o$ 改在 $\mathcal D^0$ 上分组，取该文的 $k=K$。有 $0\le U-V\le E$。展开后只涉及平方自由的 $d\le D_*=y^{2\lceil1000\log L\rceil+1}Y^{C_K}$，其中 $C_K=O(K)$。取 $\eta_0$ 足够小使 $D_*\le X^{1/500}$。

这里要用以下三个估计，最后一个在每个 $G$ 上成立，且把权重同样定义在全部整数 $l\in\mathcal I_G$ 上。
$$
 \begin{split}
 \left|\mathbf E_j U-u_*\sigma\right|&\le e_0(G,l),\qquad
 \mathbf E_j E\le \epsilon_K\nu_*\sigma+e_0(G,l),\\
 \nu_*\le u_*&\le(1+\epsilon_K)\nu_*,\qquad
 \sum_{\mathcal C}e_0\ll X\mathcal W L^{-20},\\
 \mathbf E_l\mathbf E_j U^4 &\ll L^{30}.
 \end{split} \tag{5}
$$
$\epsilon_K$ 比 $K$ 的任意固定负幂小，$B$ 取得充分大。前两行由[正幂筛选第 3、4 节](PowerSieve.md#4-对前缀的末素数作二次平均)直接得出。具体说，在完整平均中把 $\mathcal D^0$ 补成固定的 $\mathcal D$ 引入该文 (6) 的误差。限制素数集合只减少该文 (7) 证明中的绝对上界，取 $M=1$ 即可。$u_*$ 是补齐后大素数组 $U$ 权重在独立模型中的均值。各组截断的相对误差之和由常数倍的 $\sum_{i\ge0}C^{2K+2i+1}/(2K+2i+1)!$ 控制，$C$ 是绝对常数。小素数组的 $E_s$ 平均为 $O(L^{-200})$。把所需误差相加即得前两行。

为得最后一行，展开四次，取绝对值并放宽到全体素数。每个联合模数至多 $D_*^4$，至多 $D_*^4$ 项，换成独立剩余类的总误差为 $O(D_*^8/x_G)$。固定 $j$，每个素数可以在 4 个集合的任一非空子集中出现，出现后的平均至多 $2/p$。所以主项至多 $\prod_{7\le p\le Y}(1+30/p)\ll L^{30}$。这一步放宽求和范围后不再限制 $h$。

## 4. 大素因数对应的条件概率

先对全部 $\mathcal H$ 作估计，暂时用自由下标 $j$。分解
$$
 k_p=s_p n_p,\qquad s_p=\prod_{q\le R}q^{v_q(k_p)},\qquad n_p>R\qquad(p\in\mathcal H).
$$
令 $J$ 表示 $j$ 模所有不超过 $Z$ 且底数不超过 $R$ 的素数幂的共同剩余类，即模它们的最小公倍数。给定 $J$ 后，$j\bmod n_p$ 仍均匀。写
$$
 w_p(J)=\mathbf E_j[b_p(j)\mid J]\le2/n_p,\qquad
 \Lambda=\sum_{p\in\mathcal H}w_p,\qquad
 \Lambda_0=\sum_{p\in\mathcal H^0}w_p .
$$
$U$ 只依赖 $J,G,l$。$\Lambda$ 与 $\Lambda_0$ 在这里是概率的和。

**二次平均。** 令 $\mathbb E=\mathbf E_l\mathbf E_j$，取 $G$ 固定。置 $\rho=\min(\beta,1-2c)>0$。有
$$
 \mathbb E(\Lambda-\mu)^2\ll X^{-\rho+o(1)},\qquad
 0\le\mathbb E(\Lambda-\Lambda_0)\ll L^2/y+X^{-\rho+o(1)} . \tag{6}
$$
实际上，固定 $J$，在独立均匀的 $l\bmod p$ 模型中每项期望是 $2/p$，不同素数的项独立。对 $p\ne p'$，实际平均和独立模型的差至多为常数乘 $pp'/x_G$ 再乘模型均值 $4/(pp')$。这是因为每个模 $pp'$ 的类的频率相对误差至多 $O(pp'/x_G)$，且权重非负。一次平均同理。对角用 $w_p^2\le 2w_p/R$，合计得到第一式。第二式用第 3 节对 $\mathcal H^0$ 的扩充定义。对每个 $q>y$ 且 $q\mid k_p$，若 $q\mid G$ 则无解，否则加上一个模 $q$ 的条件。因 $pq\le Z^2=o(x_G)$，命中项均值至多 $O(1/(pq))$，相加即得第二式。

**任意固定次的控制。** 给定正整数 $D\le X^{O(1)}$，有
$$
 \sum_{p\in\mathcal H}\frac{2(k_p,D)}{k_p}
 \ll X^\xi\sum_{d\mid D}d\sum_{\substack{p\le Z\\p\equiv1\bmod d}}\frac1p
 \le X^{\xi+o(1)}. \tag{7}
$$
因为 $k_p\ge(p-1)X^{-\xi}$，内和至多 $O(L/d)$，且约数个数 $\tau(D)=X^{o(1)}$。这个估计对 $l$ 没有限制。给定 $j\bmod D$ 时，$b_p$ 的条件期望至多 $2(k_p,D)/k_p$。$w_p$ 仅依赖 $j\bmod s_p$，其在模 $s_p$ 上的均值至多 $2/k_p$，给定 $j\bmod D$ 的期望也至多 $2(s_p,D)/k_p$。

因此，给定至多固定个数的已有条件，把所有可能添加的一个素数求和，联合均值至多放大 $X^{\xi+o(1)}$ 倍。这里先按全部已有周期的最小公倍数 $D$ 分类，再用 (7)。它同时适用于 $b_p,w_p$ 及其混合乘积。特别地，对每个固定非负整数 $v$，
$$
 \mathbf E_j\Lambda^v\le X^{v\xi+o(1)} .
$$
选好后面需要的最大次数 $J_1$ 后，取 $0<\xi<\rho/(100(J_1+1))$。对 $v\le4J_1+4$ 用
$$
 |\Lambda^v-\mu^v|\le C_v|\Lambda-\mu|(1+\Lambda^{v-1})\qquad(v\ge1)
$$
及 Cauchy 不等式、(6) 和上述粗界，得到 $\mathbb E\Lambda^v=O_{K,c,J_1}(1)$。这里和下文 $X^{o(1)}$ 的指数可依赖已固定的参数。

## 5. 高阶容斥中的重叠项

对 $0\le v\le J_1$，记 $B_v$ 为在 $\mathcal H^0$ 中选 $v$ 个不同素数的 $\prod b_p$ 之和，$B_0=1$。证明
$$
 \sum_{\mathcal C}
 \left|\mathbf E_j U B_v-\frac{\mu^v}{v!}\mathbf E_j U\right|
 \ll X\mathcal W L^{-15}. \tag{8}
$$

首先对有序素数组考察任意两个位置。若 $p\ne p'$ 且 $(n_p,n_{p'})>1$，就存在 $q>R$ 使 $p\equiv p'\equiv1\bmod q$。因此
$$
 \mathbb E\sum_{\substack{p,p'\in\mathcal H,\ p\ne p'\\(n_p,n_{p'})>1}}
       (b_p b_{p'}+w_p w_{p'})
 \ \ll\ \sum_{q>R}\left(\sum_{\substack{p\le Z\\p\equiv1\bmod q}}\frac1p\right)^2
 \ll L^2/R.
$$
其中 $pp'\le Z^2=o(x_G)$，用的是 (6) 的非负剩余类估计。对重复位置只须考虑 $w_p w_p$，其总平均至多 $O(1/R)$。

对 $v\ge2$，把带这种指定重叠的有序组对应的乘积求和，$b$ 型不含重复，$w$ 型允许重复，结果分别记为 $D_v$。放宽到全部 $\mathcal H$ 后，$\mathbb E D_v^2\le X^{-\beta+(2v-2)\xi+o(1)}$。确实，平方展开，只留第一组中指定的两个位置的重叠要求，其他 $2v-2$ 个位置逐个用 (7)，对 $b$ 型这时也可以放宽到允许重复。于是由 (5) 和 Cauchy 不等式，$\mathbb E[U D_v]\ll L^{-20}$。

对剩余的有序组，$n_p$ 两两互素。给定 $J$ 后由中国剩余定理，$\mathbf E_j[\prod b_p\mid J]=\prod w_p$。由于 $U$ 已由 $J$ 决定，以上误差之外，$v!\,\mathbf E_j U B_v$ 可以换成 $\mathbf E_j U\Lambda_0^v$。接着用
$$
 |\Lambda_0^v-\mu^v|\ll_{v,\mu}
  (1+\Lambda^{v-1})(|\Lambda-\mu|+\Lambda-\Lambda_0)
 \quad (v\ge1).
$$
第一项由 (6)、(5) 及 $\Lambda$ 的有界矩给出负幂节省。对第二项写 $D=\Lambda-\Lambda_0$，则
$$
 \mathbb E[U(1+\Lambda^{v-1})D]
 \le(\mathbb E D)^{1/2}
    \big(\mathbb E[U^2(1+\Lambda^{v-1})^2\Lambda]\big)^{1/2}
 \ll (L^2/y+X^{-\rho+o(1)})^{1/2} L^{15/2}.
$$
充分增大 $B$ 即可。这些误差均在放宽到全部整数 $l$ 时用非负量作上界，允许先对每个 $(G,l)$ 取绝对值。从而得到 (8)。

## 6. 只用多项式长度的区间

取固定奇数 $J_1$ 充分大，使 $0\le\mu\le2\log(c/\beta)+O(1)$ 的整个范围内有
$$
 \sum_{v=0}^{J_1}(-1)^v\frac{\mu^v}{v!}\ge \tfrac34e^{-\mu}.
$$
再按第 4 节选 $\xi$。逐点有
$$
 V(j)\prod_{p\in\mathcal H^0}(1-b_p(j))
 \ge U(j)\sum_{v=0}^{J_1}(-1)^v B_v(j)-E(j). \tag{9}
$$
因为真实通过指示函数乘 $U-V$ 至多为 $E$，$U$ 非负，且奇数阶容斥给下界。这里无需把截断误差 $E$ 乘以容斥多项式。

将 (9) 右侧的 $j$ 取为 $j_t$。每个展开项的周期都与 $h$ 互素，且不超过 $D_* Z^{J_1}$。不同项数至多为 $O_{J_1}(D_* Z^{J_1})$。故对 $T\le t<2T$ 的平均与完整 $j$ 平均相差至多 $O_{J_1}((D_* Z^{J_1})^2/T)$。取 $a>12+2J_1$，误差为 $O(X^{-1})$。同理可单独转移 $U,E$ 或 $U b_p$ 的平均，后者允许 $p\in\mathcal E^0$，即使对这些 $p$ 逐一计误差也只有 $O(D_*^2 Z^2/T)$。

由 (5)、(8)、(9)，对 $\mathcal C$ 的任意子集 $\mathcal C'$，暂时只避开 $7\le p\le y$ 以及 $\mathcal D^0,\mathcal H^0$，通过比例之和至少为
$$
  (\tfrac34e^{-\mu}-\epsilon_K)\nu_*\sum_{\mathcal C'}\sigma
       - O(X\mathcal W L^{-15}).
$$
因为 $\nu_*e^{-\mu}\ge\nu_Z$，$\nu_*/\nu_Z\ll_c K^4$，取 $K$ 充分大后这至少为
$$
 \tfrac12\nu_Z\sum_{\mathcal C'}\sigma-o(\nu_Z\mathcal M). \tag{10}
$$
每个数对通过的比例至多为 $2\nu_R\sigma+e_0+O(X^{-1})$，直接用 $U$ 即可。

## 7. 去掉 $\mathcal E^0$

只保留已经避开所有 $7\le q\le R,\ (k_q,h)=1$ 的要求。令 $\widetilde U^0$ 和 $\widetilde U$ 分别为这一段和这一段补齐 $(k_q,h)>1$ 后的上界权重，按第 3 节构造，截到 $R$。若 $p\in\mathcal E^0$ 命中，对通过比例的损失至多为 $\widetilde U^0 b_p$ 在 $j_t$ 上的平均。按第 6 节先换成自由 $j$ 平均，再把 $\widetilde U^0$ 换成 $\widetilde U$。后一步在 $\mathcal C$ 上合计的绝对误差为
$$
 O(X\mathcal W (L^4/y+X^{-1/3})) .
$$
具体地，展开 $\widetilde U$ 的一项，模数 $d\le D_*$。按[正幂筛选 (6)](PowerSieve.md#3-把短平均改成完整周期平均)证明中的两种情形，某个 $q\mid d$ 的阶有素因数 $r>y$ 整除 $G l-11$，或 $r\mid d$，或 $r\nmid d$。现在额外要求 $p\mid F_j$，$p>R$ 与 $d,r$ 均互素，主项只多一个因子 $2/p$。误差按模类逐一计数，至多 $O(D_*^2 Z L^2/x_G)$。换好后可放宽到全部 $p\in\mathcal E$，因为上界非负。

对固定 $G,j,p$ 有
$$
 \sum_{l:(G,l)\in\mathcal C}\widetilde U b_p
 \ll_c
 \frac{x_G}{p L^2(\log y)^3}\nu_R\,R'_G(j),\qquad
 \mathbf E_j R'_G(j)\ll 1 . \tag{11}
$$
为解释这个筛法，先规定 $b_p=1$ 的至多两个模 $p$ 的类，再对整数 $l$ 使用非负的分组上界权重。除 $\widetilde U$ 外，筛 $l,G l-10$ 的素性到 $X^\gamma$，在 $q\le y$ 时再排除 $q\mid G l-11$，略过 $q<7$ 以及 $q\mid pG$。这里 $\gamma>0$ 固定且充分小，$R<X^\gamma$。被计数的点全部通过新增的筛，故可把上界权重相乘后放宽到全体整数。

在剩余类独立模型中，局部最多 5 个坏类。对两个筛使用相同分组，在 $q\le y$ 用单组长截断，在 $y<q\le R$ 从 $R$ 起分组，在 $R<q\le X^\gamma$ 另起分组。当两个筛在同一组时，单组两个上界权重的乘积的均值至多为真实通过率的常数倍，逐组合计的倍数也有界。以下给出有重合时的细节。设一组中命中任一筛的不同素数个数为 $N$，两个上界权重的乘积至多 $4^N$，在 $N$ 不超过共同截断值 $k$ 时等于真实指示函数。令 $A_0$ 为该组坏类概率之和。则在独立模型中
$$
 \mathbf E[4^N\mathbf1_{N>k}]\le\sum_{v>k}(4A_0)^v/v! .
$$
小素数组有 $A_0=O(\log\log y)$，$k\ge2000\log L$，误差比该组通过率 $\gg(\log y)^{-5}$ 小。其余组 $A_0=O(1)$，真实通过率有绝对正下界，截断值按组号线性增加，所以相对误差之和有界。若某一筛未用到一组，就将它的权重视为 1。各筛的截断值可以预先取相同，新增筛在 $R$ 以上用固定的绝对截断参数。取 $\eta_0,\gamma$ 充分小，使两套筛的展开项对应的素数乘积上限相乘后不超过 $X^{1/20}$。这是可行的，因为 $K\beta=\eta_0/K$，小素数组仅用 $X^{o(1)}$。按项和剩余类计算，真实计数与独立模型的绝对误差为 $O(X^{1/10})$，被 (11) 吸收。

局部通过率的乘积上界同[正幂筛选第 6 节](PowerSieve.md#6-只用到小素数的上界筛)，只是 $F_j$ 也筛到了 $R$，所以多出 $\nu_R$。$R'_G$ 把原文重合素数乘积扩到 $q\le R$，在 $q>y$ 只计 $F_j$ 与 $l,G l-10$ 的重合。原文 (11) 的证明只用一次重合比例至多 $6/k_q$，因此仍成立。$q\mid G$ 时可在估计模型真实通过率时略去该素数的全部要求，因 $G$ 中除 3 外的素因数都超过 $y$，损失有界。这证明了 (11)，且其常数不随 $K$ 增长。

合并 (4)、(11)，这一类造成的总损失至多
$$
 O_c(K^6e^{-K/4})\nu_Z\mathcal M+o(\nu_Z\mathcal M). \tag{12}
$$

## 8. 周期与步长有公因数的部分

记 $g=(k_p,h)>1,\ m_p=k_p/g,\ M=L^{20}$，这里 $p\le Z$。由于 $h$ 没有不超过 $y$ 的素因数，$g>y$。以下说明[正幂筛选第 5 至 8 节](PowerSieve.md#5-公因数很大剩余周期仍然很长)扩大范围后需要改动的地方。此时不能直接假定 $gpp'\le x_G$。

**长周期 $m_p>M$。** 固定 $g$，仍用该文的 $Z_\rho(l)$，把素数范围扩到 $Z$。在 $g\mid G l-11$ 条件下，对 $l$ 取平均。如果条件有解，有 $\asymp x_G/g$ 个整数。给定 $\rho\bmod g$，两个不同素数 $p,p'$ 的联合条件规定至多 $4(k_p/g)(k_{p'}/g)$ 个模 $pp'$ 的类。乘上两项各自的权重后，联合均值至多为
$$
 O(1/(pp')+g/x_G).
$$
参与的素数数目至多 $Z/g$，因为 $p\equiv1\bmod g$。对全部 $\rho$ 求和，非对角贡献至多
$$
 O(L^2/g+Z^2/x_G).
$$
由该文平方与对角项的比较，$\max_\rho Z_\rho$ 的条件平均至多 $O(1/M+L/\sqrt g+Z/\sqrt{x_G})$。同一个 $g$ 下真实下标全部共用同一相位。$T>Z$，故区间内每项的命中比例至多为对应权重的 4 倍。去掉条件再相加，损失为
$$
 \ll X\mathcal W(L/M+L/\sqrt y+X^{c-1/2+o(1)})=o(\nu_Z\mathcal M). \tag{13}
$$

**短周期 $m_p\le M$。** 先要求已经避开全部 $7\le q\le Y,\ (k_q,h)=1$ 的素数。这是第 6、7 节合起来已经满足的条件，因为 $\mathcal E^0$ 也已处理。由[正幂筛选 (3)](PowerSieve.md#2-乘法阶与步长互素的部分)，在每个 $j_t\equiv b_0\bmod m_0,\ m_0\le M$ 上，归一化后的通过率至多为
$$
 2\nu_Y\sigma_{m_0,b_0}+e_{m_0,b_0},\qquad
 \sigma_{m_0,b_0}=\mathbf E_{j\equiv b_0\bmod m_0} S(j).
$$
这里 $Y=X^\eta$ 仍小，取 $\eta_0$ 满足原上界筛的限制。用原文固定的截断参数即可。$T$ 增大、区间平移不影响该估计。总误差仍为 $O(X\mathcal W L^{-10})$。

对可能命中的短周期素数，$g$ 必为 $k_p$ 中全部大于 $y$ 的素因数幂之积。按原文 (13) 先对短模数及相位去重，再对主项按 $p,\rho\bmod k_p$ 放宽。这一部分只需核对 $gp\le Z^2=X^{2c}$ 时原文 (10) 的上界筛。实际上原文 (10) 对
$$
 D_1\le X^{\max(2c,1/10)},\qquad y<W\le Z^2
$$
仍成立，常数可以依赖 $c$。把筛的上限改为 $X^{\gamma'}$，取 $\gamma'>0$ 充分小，使 $2\gamma' C'<1-\max(2c,1/10)$，$C'$ 是原文的绝对模数指数。这样计数误差仍低于 $x_G/D_1$ 一个固定幂。若 $W>X^{\gamma'}$，对素因数个数的权重只用到 $X^{\gamma'}$ 即可，因为 $z\le1$，且 $\log W/\log(X^{\gamma'})\le1/\gamma'$，只增加一个固定倍数。

故可照原文 (12) 取 $C_0$，在 $\mathcal C$ 上舍去 $\sigma$ 总和不超过 $c_1\mathcal M/4$ 的点，余下的集合称为 $\mathcal C'$。这里 $W_i=y^{2^i}$ 取到第一次达到 $Z$，终点不超过 $Z^2$。原文 (14) 对每个 $p\le Z$ 成立，右侧的 $\nu$ 必须取 $\nu_Y$。再对 $p-1$ 作原文 (15) 的加权筛，Hooley 误差范围仍因 $M>\log Z$ 而足够。两个筛的节省相加仍给出 $1/2-(3/2)\log(4/3)>0$，得到短周期总损失
$$
 O_c\big((3/4)^{-C_0}\nu_Y\mathcal M/B\big)+o(\nu_Y\mathcal M). \tag{14}
$$
这里 $\nu_Y/\nu_Z\ll_c K^2$，故可最后放大 $B$。

## 9. 合并

先定 $c$ 和足够小的 $\eta_0,\gamma$，再取 $K$ 大到使 (10) 成立且 (12) 的首项小于 $c_1\nu_Z\mathcal M/16$。按第 6 节取 $J_1,\xi,a$，再固定第 8 节的 $\gamma',C_0$，最后增大 $B$ 使 (14) 的首项也小于 $c_1\nu_Z\mathcal M/16$。之后才按[增长的因子表](GrowingTable.md)选择 Hughes 比较定理的参数。$X$ 的起点可以依赖整个选择。由 (2)、(10) 和 $\sum_{\mathcal C'}\sigma\ge3c_1\mathcal M/4$，扣去 (12) 至 (14) 后得到 (3)。第 6 节的逐项上界和 (5) 表明，涉及至少 $\gg_{K,c}\mathcal M$ 个不同前缀。

**额外表格。** 对表中每个整数取一个素因数 $f$，若 $f\le Z$ 则直接略过。记 $k=\operatorname{ord}_f(10)$。每个 $P$ 的真实分子被 $f$ 整除的比例至多 $1/T+g/k$，其中 $g=(k,P-1)$。若 $k>X^2$，直接用 $g\le 2X$ 即可。若 $k\le X^2$，固定 $g\mid k$。一方面至多 $2X/g$ 个 $P$ 有 $g\mid P-1$，另一方面命中要求 $A$ 落在至多 $k$ 个模 $f$ 的类内。$g$ 与 $f$ 互素。对每个 $G$，$G l\equiv11\bmod g$ 至多允许 $(g,G)\le11$ 个类，有解时 $(g,G)\mid11$。合并条件，可能命中的前缀数至多
$$
 \ll\min\left(X/g,\ k\sum_{G\in\mathcal G}(x_G/(gf)+1)\right).
$$
乘以 $g/k$ 后的上界为 $X^{o(1)}(X/f+\min(g,X/k))$。因 $g\le k$，第二项至多 $\sqrt X$。再用 $\tau(k)=X^{o(1)}$，每个 $f$ 在全部前缀上合计的损失至多 $X^{1-c+o(1)}$，已计 $O(X/T)$ 的尾段。即使对 $X^b$ 个整数求和，仍为 $o(\nu_Z\mathcal M)$。由于 $P>Z$，$3\mid A$ 且分子与 10 互素，(3) 中通过的项给出 (1)。位数和整除关系可用 [PrimitivePrefix.lean](PrimitivePrefix.lean) 和 [SiftPeriods.lean](SiftPeriods.lean) 中的引理。

**和原题的关系。** 所选 $a>12$，$H=P-1$。因此 $d_t\ge(10H)^{10}$ 对充分大的 $X$ 成立。由[合数商计数中的全数列推论](TailCount.md)的证明，此处每个 $mQ_d$ 为不动点当且仅当 $Q_d$ 是素数。这一步另用[长重复串第 6 节](SparseEnds.md#6-整个不动点有一段长重复)的结果。

这里的两个平方根限制可以在证明中直接看到。一处是 (6)、(13) 中要使 $Z^2/x_G$ 有负幂节省，另一处是 (14) 中要在模 $gp$ 的类内保留足够多的整数。这些限制约束的是该计数方法，未给出原题有解或无解的判定。
