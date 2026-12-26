# 在比前缀小任意固定对数幂的位数区间中构造整数商

**结论。** 记 $a(m)$ 为原题编码，$\ell_{10}(m)$ 为位数，$P^-(Q)$ 为 $Q>1$ 的最小素因数。给定
$$
 \alpha>0,\qquad a\ge1,\qquad W>\alpha+2a .
$$
有无穷多个尺度 $T\to\infty$，写 $L=\log T$。每个尺度内，至少有
$$
 \boxed{\quad T/L^{2W+3+o(1)}\quad} \tag{1}
$$
个不同前缀 $T<m\le2T$，形如 $m=3^{14}u\ell$，其中 $3<u<\ell$ 为素数。对其中每个前缀，任意连续 $R\ge T/L^\alpha$ 个不小于 $\ell_{10}(m)+1$ 的整数位数中，至少有
$$
 \boxed{\quad\gg \frac{R L^W}{T(\log L)^2}\quad} \tag{2}
$$
个 $d$ 使
$$
 Q_d=\frac{a(m)10^{d+1}+1}{m-10}
 \quad\text{为 }d\text{ 位整数，且}\quad P^-(Q_d)>(\log m)^a .
$$
式 (1) 指对任意固定 $\epsilon>0$，可用 $2W+3+\epsilon$ 作指数。特别地，对每个固定 $\alpha>0$ 有无穷多个 $m$，能取得 $d\asymp m/(\log m)^\alpha$。若有一个 $Q_d$ 为素数，则 $Q_d>m$，由[原题等价式](Progression.lean)即得 $a(mQ_d)=mQ_d$。最小素因数的下界远不足以断言这一步。

**依赖和范围。** 这是纸面推导，使用与[两个自由素数的前缀构造](FreePrefixes.md)相同的两项预印本输入，即 [Hughes 的素数比较估计](https://arxiv.org/pdf/2612.15815#page=8)和[原根预印本 Proposition 2.2 与 Lemma 2.3](https://mathcommunity.github.io/oai-math-revised/papers/Primitive-roots-for-every-admissible-integer-base-October-4-2026/primitive-roots-all-integer-bases.pdf#page=5)，通过[小系数比较](SmallCoefficient.md)及[指定级数中的原根素数](ControlledPrimes.md)使用。另用下文的算术级数素数定理和[线性筛](DoubleSieve.md)。不假设 GRH。未在本地独立复核整套外部结果。Lean 覆盖[预先选出分母因子、合并进位数数列及商的局部检验](PeriodClass.md)，以及[筛权合并与区间误差](DoubleSieve.md)中的有限步骤。各尺度均为存在性结论，起始常数很大且含无效估计，不适合作小数值实验。

## 1. 选择一个有短周期的因子

固定 $a_1>a$ 使 $W>\alpha+2a_1$。再取 $0<\eta<1$ 使 $W>\alpha+(2+\eta)a_1$。按[二次同余的构造](PeriodClass.md)取 $C=47248315331081$。对充分大的整数 $n_0$，取满足以下条件的最小正整数 $k$，
$$
 k\equiv1\bmod C-1,\qquad (C^2-1)k\ge W\log_{10}n_0 .
$$
令
$$
 n=C^2 k,\quad D=\frac{10^n-1}{10^k-1},\quad
 s=J n,\quad Y=10^s,\quad U=JW C^2/(C^2-1).
$$
$J$ 为充分大的固定整数，下节说明选择依据。于是
$$
 n\asymp\log n_0,\quad D\asymp n_0^W,\quad Y\asymp n_0^U,\quad
 D\equiv1\bmod3 .
$$
$k$ 的取整误差小于一个固定公差，故上述比较成立，尽管相应常数巨大。由前述构造有一个模 $D$ 的单位类 $u_0$ 使
$$
 F(u_0)=10g u_0^2+3143g u_0+100\equiv0\bmod D,\quad g=3^{14}.
$$

取 $n_0\le N\le2n_0$ 且 $n\mid N+1$，设
$$
 X=10^N,\qquad T=gYX/8,\qquad L=\log T\asymp n_0 .
$$
下面证明除了 $o(n_0/n)$ 个例外，这些 $N$ 均可。对素数 $0.39Y\le u\le0.40Y$ 限制 $u\equiv u_0\bmod D$，记
$$
 G=g u,\quad H_u=G(3140Y+10u+1)10^{N+1}+G+100,\qquad
 \chi_u(v)=\left(\frac{-G H_u}{v}\right)
$$
为奇数 $v$ 处的 Jacobi 符号，偶数处置零。若 $T<m=G\ell\le2T$，则 $0.3X<\ell<0.7X$。当 $\ell$ 为素数时，令 $A=a(m)$，$B=m-10$。若 $D\mid B$，则 $D\mid A+1$。只要 $n\mid d+1$，分母中的 $D$ 已全部满足。我们将让 $B/D$ 的素因数决定剩余的位数条件。

## 2. 在指定类里仍有足够多种二次特征

取 $0<\theta<1/100$ 为任意固定小数。我们需要一组素数 $\mathcal R\subset[n_0^{1/10},2n_0^{1/10}]$，与 $D$ 互素，且每个选出的 $u$ 有一个 100 元子集 $\mathcal D_u\subset\mathcal R$ 满足
$$
 \nu_r(H_u)=\mathbf1_{r\in\mathcal D_u}\qquad(r\in\mathcal R).
$$
将证明可以取
$$
 \sum_{r\in\mathcal R}1/r\ll n_0^{-\theta},\qquad
 \#\{u\}\gg\frac YD n_0^{-101\theta},\qquad
 \#\{u:\mathcal D_u=\mathcal D\}\ll\frac Y{D n_0^{10}} . \tag{3}
$$

先按[二次特征选择第 1、2 节](QuadraticTags.md)构造 $\mathcal R_0$，额外排除 $r\mid D$，连同原来 $r\mid g(3140Y+1)-1000$ 的排除共损失 $O_{W,U}(1)$ 项。对每个 $r$，令 $h_r=(r-1)/2$，它的所有素因数都超过 $\exp((\log(n_0^{1/10}))^{1/10})$，最终都大于 $n$。$10$ 为原根。固定 $N$ 的奇偶性后，现在按步长 $2n$ 取 $N$。仍有 $(n,h_r)=1$，所以 $10^{N+1}$ 在一个周期内遍历指定的平方或非平方陪集。原二次判别式与 Hasse 界仍给出 $1/2+O(r^{-1/2})$ 的成功比例，成功指 $H_u\bmod r$ 作为 $u$ 的多项式有两个不同的非零根。两个互素周期的端点误差变为 $O(n n_0^{1/5}/n_0)=o(1)$。有共同周期因子的不同素数对仍只有 $o(|\mathcal R_0|^2)$ 个，故除 $o(n_0/n)$ 个 $N$ 外至少三分之一成功。只保留 $\lfloor n_0^{1/10-\theta}\rfloor$ 个成功的 $r$ 构成 $\mathcal R$。

固定 100 元子集 $\mathcal D$。合并 $u\equiv u_0\bmod D$ 及每个 $r\in\mathcal D$ 的一个指定根，得到模
$$
 Q=D\prod_{r\in\mathcal D}r\asymp n_0^{W+10}
$$
的单位类。需要在这个固定大因子 $D$ 存在时给出下界。用 [Thorner–Zaman，Theorem 1.1 及 (1.2)](https://arxiv.org/pdf/2108.10878#page=1)，取 $x=0.40Y,\ h=0.01Y$，误差参数取 $1/100$。若有例外零点 $\beta_1$，由 Siegel 界 $1-\beta_1\gg_\epsilon Q^{-\epsilon}$，其中 $\epsilon>0$ 任意，故该定理的修正项 $\lambda\gg_\theta n_0^{-\theta/4}$。这是因为 $1-v^{\beta_1-1}\gg\min(1,(1-\beta_1)\log x)$ 对 $x-h\le v\le x$ 成立。若无例外零点则 $\lambda=1$。

固定 $J$ 大到使 $U/(W+10)$ 充分大。则 $\lambda h/\varphi(Q)\ge x^{32/37+1/100}$。该定理的相对误差为
$$
 O\left(\exp\left(-\frac{c\log x}{\log Q+o(\log x)}\right)\right).
$$
再增大 $J$ 可使其小于 $1/2$，因为 $c$ 和隐含常数只依赖固定的误差参数。上述 $J$ 的选择对 $0<\theta<1/100$ 一致，起始的 $n_0$ 可依赖 $\theta$。所以在该类及所需区间内有
$$
 \gg_\theta \frac YQ n_0^{-\theta/2}
$$
个素数 $u$。对选中的 $r$ 要排除 $r^2\mid H_u$，对未选中的 $r$ 排除 $r\mid H_u$。由简单根的提升与[原选择第 3 节](QuadraticTags.md#3-使恰好选出的素数出现一次)，每个 $r$ 至多排除两个模 $Qr$ 的类，合计
$$
 O\left(\frac YQ n_0^{-\theta}+|\mathcal R|\right)=o\left(\frac YQ n_0^{-\theta/2}\right)
$$
个整数。计入 $\gg n_0^{10-100\theta}$ 种此时互不重叠的子集，即得 (3)。最后一项上界直接按整数数目计。删掉 $L^6$ 种子集仍只损失 $o(1)$ 比例。

## 3. 给分母的余因子选择不同的素数

记 $z=L^{a_1}$，$Z=z^{2+\eta}$。对[小系数比较](SmallCoefficient.md)取系数范围 $L^{U+2}$，精度
$$
 D_{\rm cmp}>1000+20(U+W+(2+\eta)a_1+1).
$$
在比较引理许可范围内取 $B_0>U+W+a_1+5$ 和充分大的区间起点参数，令 $w=L^{B_0}$。原比较引理固定出的区间数若为奇数，增加一个区间，最后将这一素数吸收入余因子权中。下面说明这种分解的唯一性。以此取偶数 $K$。

完全按[原构造第 3 节](FreePrefixes.md#3-选择所有因子)，先用 $2K$ 个区间，每个区间的尺度记为 $Y_i$，均为 $L$ 的充分大的固定次幂，按相邻比为 16 的指数递增，在 $(Y_i,(1+1/(100K))Y_i]$ 取 $\gg Y_i/(\log L)^2$ 个受控素数。所有素数大于 $w$。每个 $u$ 在排除 $G H_u$ 的因子后，用多数符号选出 $K$ 个区间及符号 $\sigma=(-1)^e$。再保留最大的一组 $u$，使区间集 $I$ 和符号固定。此过程只损失固定比例。令 $\mathcal B_u$ 为每个所选区间各取一个保留素数的乘积 $b$ 的集合，
$$
 M=\frac T{D\prod_{i\in I}Y_i},\qquad
 |\mathcal B_u|\gg\frac T{DM(\log L)^{2K}}.
$$
最后的素数 $P$ 在 $1.1M<P<1.8M$ 取[原根素数权](ControlledPrimes.md) $\omega(P)$。其算术级数精度可在其余所有参数确定后取。置
$$
 B=DbP,\qquad \ell=(DbP+10)/G,\qquad T<DbP+10\le2T .
$$
要求 $\ell$ 为素数，$\chi_u(P)=\sigma$。此时 $bP$ 的每个素因数 $p$ 都有 $p\equiv47\bmod120$，$10$ 为原根，$h_p=(p-1)/2$ 两两互素。这些 $h_p$ 的最小素因数均超过 $n=O(\log L)$，因为各 $h_{p_i}$ 的素因数均超过 $\exp((\log Y_i)^{\kappa_i})$，其中 $\kappa_i>0$ 固定。$h_P$ 的素因数还都超过 $w$ 和全部 $p_i$。因而可用[位数数列 (4)](PeriodClass.md#2-其余因子如何给出一个步长)，
$$
 d_*+1=n(e+2),\qquad d=d_*+2n(j_0+h i),\qquad h=\prod_{p\mid bP}h_p . \tag{4}
$$

## 4. 如何把筛选写成分离的权

即使 $\ell$ 尚未知为素数，在 $G\mid DbP+10$ 时也用
$$
 A=(3140Y+10u+1)10^{N+1}+10\ell+1
$$
定义临时的 $A$。$GA=10B+H_u$ 在此仍成立。对 $3\le q\le z$ 的素数 $q\ne5$，取 $k_q=q$ 若 $q\mid D$，否则 $k_q=q-1$。置 $R_0=\operatorname{lcm}_q k_q$。由[商的整除性检验](PeriodClass.md#3-除去-d-后怎样测试商的整除性)，
$$
 V(j)=10^{d_*+1}(10^{2n})^j\bmod Dq
$$
以 $k_q$ 为周期。$q\mid D$ 时也只需多保留这一层模数。$R_0$ 的素因数均不超过 $z$，故 $(h_P,R_0)=1$。

按[可分离的修正 (5)](FreePrefixes.md#4-在位数的同余类上求平均)，取 $v\bmod R_0$ 均匀。具体地，置 $g_i=(h_{p_i},R_0)$，在模 $R_0$ 的素数幂分量中令 $E_i$ 对整除 $g_i$ 的素数取 1，其他取零。取
$$
 c_i=E_i(j_{p_i}-v\bmod g_i),\qquad J(v)=v+\sum_{i\in I}c_i\bmod R_0,
$$
其中 $j_{p_i}$ 解 $H_u V(j)+G\equiv0\bmod p_i$，只依赖 $u,p_i,N,e$。因 $g_i$ 两两互素，$J(v)$ 总与 $j_0$ 模 $(h,R_0)$ 同余，并在 $v$ 加上 $h t$ 时平移 $h t$。故它与均匀 $i\bmod R_0$ 对应的 $j_0+h i$ 同分布，见 [ResidueAverage.lean](ResidueAverage.lean)。这里的 $j_0$ 只在 $P$ 满足所需符号等条件时使用。修正本身无需知道 $P$。

固定 $u,b,v$，设 $x_q$ 为
$$
 Dq\mid A V(J(v))+1
$$
的指示。它在 $P\equiv-10/(Db)\bmod G$ 的 $q$ 个提升中禁用一个类。令 $y_q=\mathbf1_{q\mid\ell}$，考察 $q\le w$。若 $q\nmid D$，则 $y_q$ 也对应这 $q$ 个提升之一。若 $q\mid D$，$\ell\equiv 10/G\bmod q$ 是单位，故 $y_q=0$。$\ell$ 与分子均不被 $2,5$ 整除。于是按[两段筛法 (1)](DoubleSieve.md)取 $\lambda_F$，系数与 $u,b,v,P$ 无关。

每一项 $x_{d'}$，$d'\le Z$，只依赖下列两个单位群坐标，
$$
 bP\bmod Gd',\qquad
 \prod_{i\in I}(10^{2n})^{c_i}\bmod Dd'. \tag{5}
$$
确实，若 $bP$ 增加 $Gd'$ 的倍数，$\ell$ 增加 $Dd'$ 的倍数。第一坐标还决定 $G\mid DbP+10$ 是否成立。第二坐标乘固定的 $10^{d_*+1+2nv}$ 就得到所需的所有幂。即使 $d'$ 与 $D$ 或 $G$ 不互素，这个论证仍成立。对 (5) 上的有界指示按乘法特征展开，系数绝对值之和至多为 $GD(d')^2$。每项都分离成各 $p_i$ 上的权和 $P$ 上的权。

## 5. 保留符号条件

沿用[带权符号估计](WeightedSigns.md)的记号和证明，在 $W_u,V_u$ 的定义中以 $Db$ 代替 $b$，在 $W_u$ 中用本页的 $\lambda_F$。具体结论仍为
$$
 \sum_{\chi_u(P)=\sigma}\omega(P) W_u(P)
 \gg\frac1{\log z}\sum_P\omega(P)V_u(P),\qquad
 \sum_P\omega(P)V_u(P)\gg M/L^2, \tag{6}
$$
至多需排除 $L^6$ 种不同子集。这里列出各处改动，特别是 $Db$ 本身不一定没有小素因数。

1. $Db\equiv1\bmod3$，因 $D\equiv1\bmod3$ 且 $K$ 偶。$D$ 是模 $u$ 的单位。固定其余因子后，一个指定的 $Db\bmod u$ 至多占 $O((\log L)^2/u)$，因为可以在一个区间内按整数计数，$Y_i\gg u$。所以 $Db\equiv-10\bmod u$ 的不可用项仍可忽略。可用项在模 $G$ 下固定 $P$ 的一个允许类。
2. 在主项模型中，$q=3,u$ 时取一个均匀的模 $Gq$ 提升。其余 $q\ge7$ 时 $P\bmod q$ 在除 $0,1$ 外的 $q-2$ 个类上均匀。故即使 $q\mid D$，上述两类坏事件也符合[两段筛法的假设](DoubleSieve.md#1-设定与结论)。不同素数坐标在主项中独立。用其 (2) 代替原筛下界。对精确的 $I_\ell$ 仍用原文的分组上、下界估计。每项至多给出模 $G[d',d'']$ 的一个类，$[\, ,\,]$ 为最小公倍数，$d''$ 为 $\ell$ 一侧的指标。遇到 $q\mid D$ 的 $y_q$ 项直接为零。项数、模数及总系数均为固定的 $L$ 次幂以内，可把 $P$ 的级数精度最后取到足够大。由此得到 (6) 去掉符号条件的版本。精确主项中保留每个 $b$ 自己的 $\mathbf E_0 I_\ell$。
3. 暂时把 $\mathcal R$ 处两类坏事件置零，商的多项式仍使用相同系数。由[两段筛法 (1)](DoubleSieve.md)的系数界和本页 (3) 的倒数和，原文第 4 节的总误差仍为 $o(\mathcal M/\log z)$，$\mathcal M\asymp M/L^2$。
4. 平方和依旧按一个类模 $G[d_1,d_2]$ 计，给出 $M L^{o(1)}$ 的界。对非对角内积，把 $\ell$ 的精确过筛指示截断到 $2\lceil\log L\rceil$ 阶，删去恒为零的 $y_q$。每个非零的 $\ell$ 条件仍是一个类，截断误差的阶乘估计不变，$\lambda_F$ 的绝对值最多为 $2Z$。删除 $\mathcal R$ 后，内积中的剩余类模数不含表内素数。若两个子集不同，$G H_u G'H_{u'}$ 在对称差中的每处赋值均为 1。由于 $Y,D$ 都是固定的 $L$ 次幂量级，$M=T^{1+o(1)}$，$G H_u\le T^{1+o(1)}$。原文第 5 节的 Burgess 界仍使非对角内积为 $O(M L^{-20})$。第 6 节的有限向量估计随之给出 (6)。

因 (3)，还有 $\gg (Y/D)n_0^{-101\theta}$ 个 $u$ 保留。

## 6. 真素数与任意连续位数

对每个保留的 $u$，写
$$
 S(f)=\sum_{b\in\mathcal B_u}
   \sum_{\substack{G\mid DbP+10\\\chi_u(P)=\sigma}}
     \omega(P) f(\ell)\mathbf E_v\lambda_F,\qquad
 V(f)=\sum_{b\in\mathcal B_u}\sum_{G\mid DbP+10}\omega(P) f(\ell).
$$
由 (6)，对模型函数 $\Lambda_w$，
$$
 S(\Lambda_w)\gg V(\Lambda_w)/\log z,\qquad
 V(\Lambda_w)\gg|\mathcal B_u|M/(G L^2).
$$
应用[小系数比较 (1)](SmallCoefficient.md)，系数取 $G$，待分解的数是 $G\ell-10=b(DP)$。余因子权可以只支持在 $DP$ 上，把 $P$ 的权与特征限制都放在这里。若为取偶数 $K$ 曾增加一个区间，则余因子为 $D p_iP$，除去已知的 $D$ 后，两个素数按大小唯一分开，任意分离项仍给出模至多 1 的权。由 (5) 的展开，每个 $v$ 上的误差合计为
$$
 |S(\Lambda)-S(\Lambda_w)|+|V(\Lambda)-V(\Lambda_w)|
 \ll GD Z^3 T L^{-D_{\rm cmp}}
 =o(V(\Lambda_w)/\log z).
$$
这里已取 $v$ 平均，界对 $v$ 一致。$Z=L^{(2+\eta)a_1}$，$G\le L^{U+2}$，$D\asymp L^W$，且 $|\mathcal B_u| M\gg T/(D(\log L)^{2K})$，故所取精度足够。真素数幂至多 $T^{1/2+o(1)}$ 项，同一 $\ell$ 的分解唯一，乘上 $2Z$ 仍可忽略。把 $\Lambda$ 限制到素数上，记为 $\Lambda'$，以上两式对 $\Lambda'$ 成立。

$\mathbf E_v\lambda_F\le1$，故适当选小常数 $c>0$，满足
$$
 \mathbf E_v\lambda_F\ge c/\log z \tag{7}
$$
的项贡献的 $\omega(P)\Lambda'(\ell)$ 权重至少为 $c V(\Lambda')/\log z$，因为未达到门槛的项总贡献至多为这个量。单项权重至多 $2L$，故每个 $u$ 至少给出
$$
 \gg\frac{|\mathcal B_u|M}{G L^3\log z}
 \gg\frac{T}{Y D L^3(\log L)^{2K+1}}
$$
个前缀。不同 $u$ 的前缀不同，乘上 (3) 保留的个数得到
$$
 \gg \frac{T}{D^2 L^{3+101\theta}(\log L)^{2K+1}} .
$$
对固定 $\epsilon>0$ 取 $101\theta<\epsilon$ 即得 (1)。两次 $D$ 的损失分别来自对 $u$ 的级数条件和分母含有 $D$。

最后固定满足 (7) 的一项。对 (4) 中的 $i$，$x_{d'}=1$ 等价于
$$
 Dd'\mid A\,10^{d_*+1+2nj_0}(10^{2nh})^i+1 .
$$
这用到 $d'$ 无平方因子以及 $D$ 已经整除分子，即使 $(d',D)>1$ 也成立。$d'=1$ 的常数项同样符合。由第 4 节的修正和 (7)，$\lambda_F$ 沿 $i$ 的周期平均至少为 $c/\log z$。各项有公共周期 $R_0$，无需任何周期独立性。

任取题设的 $R$ 个连续位数。因 $d_*=O(\log L)<\ell_{10}(m)$，其中来自 (4) 的下标为一段连续的非负整数，长度为
$$
 J'\ge\left\lfloor\frac{R}{2nh}\right\rfloor
 \gg\frac{R D}{nT}\gg\frac{L^{W-\alpha}}{\log L}.
$$
由[单一剩余类的区间误差](DoubleSieve.md#4-对任意连续区间的误差)，这些下标上
$$
 \sum I_F\ge\sum\lambda_F\ge cJ'/\log z-2Z\gg J'/\log z,
$$
最后使用 $W-\alpha>(2+\eta)a_1$。$bP$ 的素因数都大于 $z$，故 $I_F=1$ 恰好挡住所有 $q\le z$ 对商的整除。由 $z=L^{a_1}>(\log m)^a$ 得 (2)。整个推导不涉及对候选商逐项做素性测试。
