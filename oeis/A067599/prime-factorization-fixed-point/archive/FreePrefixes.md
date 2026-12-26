# 两个自由素数的前缀，不再假设 GRH

## 1. 结论和限制

记 $a(m)$ 为原题的分解编码，$P^-(Q)$ 为 $Q>1$ 的最小素因数。以下是**使用两项预印本结果的纸面证明**。不使用广义黎曼假设，也不使用精度随规模增长的素数比较。这两项输入在本地均未整体复核，分别为

* [Scott D. Hughes 的带权比较，第 2、3、8、10 节](https://arxiv.org/pdf/2612.15815#page=8)。这里会用到该文的 Theorem 12、Lemmas 22、23 和 Theorem 28。线性系数变化的部分在[单独的推导](SmallCoefficient.md)中给出。
* [原根预印本的 Proposition 2.2 与 Lemma 2.3](https://mathcommunity.github.io/oai-math-revised/papers/Primitive-roots-for-every-admissible-integer-base-October-4-2026/primitive-roots-all-integer-bases.pdf#page=5)。只用底数 10 和小范围分裂素数上界。

**定理。** 对任意固定 $a_0\ge1$，有常数 $C,C'>0$。取充分大的整数 $n_0$，记
$$
 s=\lceil100\log_{10}n_0\rceil,\quad Y=10^s,\quad g=3^{14}.
$$
除 $o(n_0)$ 个例外外，每个 $n_0\le N\le2n_0$ 都有以下结论。设
$$
 X=10^N,\qquad T=gYX/8,\qquad L=\log T .
$$
至少有
$$
 \boxed{\quad \gg \frac{T}{L^3(\log L)^{C}}\quad} \tag{1}
$$
个不同的前缀 $m=g u\ell$，其中 $u,\ell$ 均为素数，$T<m\le2T$。对其中**每个**前缀，令 $A=a(m),\ B=m-10$。任意连续 $R\ge T L^{C'}$ 个不小于 $T$ 的整数位数中，至少有
$$
 \boxed{\quad \gg\frac{R}{T\log L}\quad} \tag{2}
$$
个 $d$ 使
$$
 Q_d=\frac{A10^{d+1}+1}{B}
$$
为 $d$ 位正整数，且 $P^-(Q_d)> L^{a_0}$。隐含常数可依赖 $a_0$。把 $a_0$ 略增即可将门槛换成 $(\log m)^{a_0}$。

特别地，在所列输入下，对给定的任意一张有限素数表，有无穷多个不同前缀，每个前缀都有无穷多个位数，其对应的整数商能避开整张表。不动点所需的**素性仍未证明**。如果任意一次 $Q_d$ 是素数，它已大于前缀的全部素因数，因此 $mQ_d$ 就是解。这里的筛选门槛也远低于[假设 GRH 时](JointRows.md)所达到的大小。

证明的思路如下。先让 $B$ 分解成若干个素数，每个素数都以 10 为原根，而且它们的乘法群阶除以 2 后两两互素。于是各处对指数的限制只会在奇偶性上发生冲突。用可改变的 $u$ 控制这个冲突。再对所有可行位数求平均，把一个素数处要避开的条件写成各个因子分别贡献的乘积。这样才能在不改变前缀定义的前提下使用带权比较。

## 2. 编码、大小和局部等式

按[二次特征的选择](QuadraticTags.md)取 $N$ 和 $u$，$0.39Y\le u\le0.40Y$。记
$$
 G=g u,\qquad A_0=3140Y+10u+1,\qquad
 H_u=G A_0 10^{N+1}+G+100 .
$$
对素数 $\ell$ 若 $T<G\ell\le2T$，则 $0.3X<\ell<0.7X$，且 $3<u<\ell$。所以 $a(G)=A_0$，并有
$$
 A=A_0 10^{N+1}+10\ell+1,\qquad 10A<B\le100A,\qquad
 GA=H_u+10B . \tag{3}
$$
[VariablePrefix.lean](VariablePrefix.lean) 的 `Progression.variable_prefix` 还核验了全部 $d$ 上的等价
$$
 B\mid A10^{d+1}+1\quad\Longleftrightarrow\quad
 B\mid H_u10^{d+1}+G .
$$
在筛选时即使 $\ell$ 未知为素数，也先按 (3) 的一次式定义 $A$。只在得到真正的两个素数后才把它识别为原题的编码。

考虑无平方因子的 $B$，其素因数 $p$ 都满足 $p\equiv47\bmod120$、10 为原根，且 $h_p=(p-1)/2$ 两两互素。令
$$
 \chi_u(p)=\left(\frac{-G H_u}{p}\right).
$$
若这些符号全等于 $(-1)^e$，$e\in\{0,1\}$，则 $-G/(H_u10^e)$ 在每处都是非零平方。100 的阶恰为 $h_p$，故
$$
 H_u10^e100^j\equiv-G\bmod p
 \quad\Longleftrightarrow\quad j\equiv j_p\bmod h_p . \tag{4}
$$
$j_p$ 只依赖 $p,u,N,e$。合并得到一个类 $j\equiv j_0\bmod H$，其中 $H=\prod_{p\mid B}h_p$，取 $0\le j_0<H$，对应位数 $d=e-1+2j$。因此原整数商的可行位数间隔 $2H\le B\le2T$。[CompositeCRT.lean](CompositeCRT.lean) 的 `composite_progression` 给出从局部平方条件到等差数列的通用版本。从奇偶性的必要性还可知这包含所有可行位数，但以下只需这一条。

## 3. 选择所有因子

令 $z=L^{a_0}$。在 $q\le z$ 处避开整除商的条件，只考虑 $q\ne2,5$，因为分子末位为 1。取[分组截断](WeightedSigns.md#1-允许依赖于小素数乘积的条件)中的绝对常数 $C_0$，令 $D_0=z^{C_0}$。先固定外层比较精度
$$
 D>1000+10 a_0 C_0 .
$$
对[系数与区间同尺度的比较](SmallCoefficient.md)取 $C=105$，因 $G\le L^{105}$。在只用大素数作余因子的版本取偶数 $K$，模型上限 $w=L^{B_0}$ 取 $B_0>105+a_0$。取区间起点为 $F\log L$，其中 $F$ 在比较引理允许的范围内固定得足够大，使全部区间素数均大于 $w$。

先准备 $2K$ 个区间。第 $i$ 个区间内部取 $Y_i=L^{(3/2)16^{i-1}F}$，用[原根素数构造](ControlledPrimes.md)在 $(Y_i,(1+1/(100K))Y_i]$ 取
$$
 \gg Y_i/(\log L)^2
$$
个素数 $p_i$。在这次调用中可将原构造的光滑权放在 $(1,1+1/(100K))$ 的内部。取互不相同的 $\kappa_i\in(0.06,0.09)$。由该文第 4 节，各区间给出的 $h_{p_i}$ 自动两两互素。

对每个 $u$，删掉整除 $G H_u$ 的项，最多删去 $O(L)$ 个。每个区间内至少一半剩余项有相同的 $\chi_u$。用抽屉原理选出 $K$ 个区间，使它们的多数符号相同，在每个区间保留该符号的项。再按所选区间集和符号给 $u$ 分组，取人数最多的一组。因组数有固定上界，至少还有
$$
 \gg Y/(\log L)^{C_1}
$$
个 $u$，每个 $\mathcal D_u$ 对应的 $u$ 的个数上界仍由[原选择](QuadraticTags.md)控制。现在区间集 $I$ 和符号 $(-1)^e$ 都固定，同一区间保留的具体素数可随 $u$ 变化。

令 $\mathcal B_u$ 为从各保留区间取一个素数的全部乘积 $b$，记
$$
 M=T/\prod_{i\in I}Y_i,\qquad
 |\mathcal B_u|\gg \frac{T}{M(\log L)^{2K}} .
$$
等权抽取 $b$。因 $K$ 偶，$b\equiv1\bmod3$。在模 $u$ 下，指定一个类后，固定除一个因子以外的所有因子，剩下的因子只能落在一个类中。$Y_i\gg u$，故其比例至多为 $O((\log L)^2/u)$。

最后的大因子 $P$ 用[原根素数构造](ControlledPrimes.md)，尺度 $M$，$\kappa=1/10$，权 $\omega$ 支持在 $1.1M<P<1.8M$。该次调用的精度在 $B_0,K$ 及全部外层参数选定后才固定。因 $(1+1/(100K))^K<1.02$，
$$
 T<bP+10\le2T.
$$
用 $B=bP$，须要求 $G\mid bP+10$，$\ell=(bP+10)/G$ 为素数。$h_P$ 的全部素因数均超过 $w$ 以及所有 $p_i$，所以也与前面的 $h_{p_i}$ 互素。当 $\chi_u(P)=(-1)^e$ 时，(4) 成立。

## 4. 在位数的同余类上求平均

目标是对给定的 $B=bP$ 在 $j=j_0+Ht$ 上筛去小素因数，同时使每个筛选项仍然能分解成 $p_i$ 的独立权。直接使用 $j_0$ 会丢掉这一结构。

令
$$
 R_0=\operatorname{lcm}_{3\le q\le z,\ q\ne5}
       \operatorname{ord}_q(100),
$$
其中 $q$ 只取素数。$R_0$ 的素因数均不超过 $z$，故 $(h_P,R_0)=1$。取独立于 $u,b,P$ 的均匀参数 $v\bmod R_0$。对每个 $p_i$ 记 $g_i=(h_{p_i},R_0)$，并取 $E_i$ 模 $R_0$ 满足

* 在 $R_0$ 的素数幂坐标中，若该素数整除 $g_i$，则 $E_i$ 为 1。
* 在剩余坐标中，$E_i$ 为 0。

置
$$
 c_i(p_i,v)=E_i(j_{p_i}-v\bmod g_i),\qquad
 J(v)=v+\sum_{i\in I}c_i(p_i,v)\pmod {R_0}. \tag{5}
$$
括号中取差的最小非负余数，$g_i=1$ 时为 0。$g_i$ 两两互素，故 $J(v)\equiv j_0\bmod (H,R_0)$，并且 $J(v+Ht)=J(v)+Ht$。因此对任意函数 $f$，
$$
 \mathbf E_v f(J(v))=\mathbf E_{t\bmod R_0} f(j_0+Ht).
$$
证明是将左边再按 $v\mapsto v+Ht$ 平移求平均，固定 $v$ 后右边的 $J(v)$ 和 $j_0$ 在同一个陪集中。[ResidueAverage.lean](ResidueAverage.lean) 的 `Sieve.correction_mean` 验证了这一步。

对给定 $u,b,v$，定义
$$
 D_q=10^e100^v\prod_{i\in I}100^{c_i(p_i,v)}\pmod q .
$$
这是单位。若 $P$ 满足所有符号条件，则 (5) 使 $1+A D_q\bmod q$ 在所有 $q$ 处的联合分布与可行位数上分子的余数分布完全相同。关键是 $D_q$ 不依赖于 $P$。因 $A=A_0 10^{N+1}+10\ell+1$，条件 $q\mid1+A D_q$ 只禁止 $\ell$ 的一个剩余类。这就满足了[带权符号估计](WeightedSigns.md)中对随机参数和禁用条件的全部要求。对于符号不同的 $P$ 也按此公式定义辅助权，以便在 (2) 的平均中先不分符号。

## 5. 从模型回到真正的素数

取 $\sigma=(-1)^e$，对上面固定好的各批 $b$ 应用[带权符号估计 (2)](WeightedSigns.md#1-允许依赖于小素数乘积的条件)。至多排除 $L^6$ 种不同的 $\mathcal D_u$，由[子集的重数界](QuadraticTags.md)仍有 $\gg Y/(\log L)^{C_1}$ 个 $u$。对每个这样的 $u$，写
$$
 \begin{aligned}
 S(F)&=\sum_{b\in\mathcal B_u}
 \sum_{\substack{G\mid bP+10\\\chi_u(P)=\sigma}}
 \omega(P) F(\ell)\mathbf E_v\lambda_F(b,v,\ell),\\
 V(F)&=\sum_{b\in\mathcal B_u}\sum_{G\mid bP+10}\omega(P) F(\ell).
 \end{aligned}
$$
为避免歧义，这里的 $\lambda_F$ 始终指分子筛选的下界权，与代入 $S,V$ 的函数无关。上述估计给出
$$
 S(\Lambda_w)\gg V(\Lambda_w)/\log z,\qquad
 V(\Lambda_w)\gg |\mathcal B_u| M/(G L^2). \tag{6}
$$

现在使用[可变系数比较 (1)](SmallCoefficient.md#1-结论)。对 $V$，$b$ 的支持条件是各素数上的乘积，$\omega(P)$ 是余因子权。对 $S$ 再加入 $\chi_u(P)=\sigma$ 的限制，也只是余因子权的一部分。必须核验剩下的 $\lambda_F$。固定 $v$，展开它的一项，下标 $d\le D_0$ 无平方因子。按中国剩余定理合并 $D_q$，$q\mid d$。这项只依赖
$$
  bP\bmod Gd,\qquad
  \prod_{i\in I}100^{c_i(p_i,v)}\bmod d .
$$
第一坐标决定 $\ell\bmod d$，即使 $G,d$ 有公因数也成立。两坐标都是单位，因为 $b,P$ 的素因数均超过 $w$，而 $d$ 与 10 互素。把这两个单位群乘积上的有界函数按乘法特征展开，系数绝对值之和至多为 $Gd^2$，每一项都分离成单个 $p_i$ 上的权和 $P$ 上的权。空项 $d=1$ 也可直接处理。故
$$
 |S(\Lambda)-S(\Lambda_w)|+|V(\Lambda)-V(\Lambda_w)|
 \ll G D_0^3 T L^{-D} .
$$
取 $v$ 的平均没有增加误差。常数与 $v$ 无关。由 $G\le L^{105}$、$D_0=L^{a_0 C_0}$、$|\mathcal B_u|M\gg T/(\log L)^{2K}$，这个误差是 $o(V(\Lambda_w)/\log z)$。

在 $S,V$ 中将 $\Lambda(\ell)$ 限制到素数 $\ell$ 上，记为 $\Lambda'(\ell)$。至多有 $T^{1/2+o(1)}$ 个真素数幂，给定 $\ell$，分母 $G\ell-10$ 的分解 $bP$ 是唯一的，因为各因子来自不同的位数范围。即使用 $|\lambda_F|\le D_0$ 也可忽略这些项。因此 (6) 对 $\Lambda'$ 成立。

对每个 $b,P$ 看实数 $\mathbf E_v\lambda_F$。它至多为 1。由 (6)，取适当的固定 $c>0$，则在 $S(\Lambda')$ 的条件下满足
$$
 \mathbf E_v\lambda_F\ge c/\log z \tag{7}
$$
的项，其 $\omega(P)\Lambda'(\ell)$ 权重之和至少为 $cV(\Lambda')/\log z$。这是将其余项的总贡献以上界 $cV(\Lambda')/\log z$ 扣除得到的。单项权重至多 $2L$，故这样的项至少有
$$
 \gg \frac{|\mathcal B_u|M}{G L^3\log z}
 \gg \frac{T}{Y L^3(\log L)^{2K+1}}.
$$
不同 $u$ 不会给出同一前缀，因为 $m=g u\ell$ 中 $u<\ell$ 是两个不同的素数。对所有保留的 $u$ 求和，就得到 (1)，例如可取 $C=2K+C_1+1$。

## 6. 从完整周期到每一个区间

固定满足 (7) 的一个前缀。对 $j=j_0+Ht$，$\lambda_F$ 的一个下标 $d'\le D_0$ 的条件是对每个 $q\mid d'$ 要有
$$
 1+A10^e 100^{j_0+Ht}\equiv0\bmod q.
$$
这是 $t$ 的周期条件，周期可取 $\operatorname{lcm}_{q\mid d'}\operatorname{ord}_q(100)\le d'$。空项的周期取 1。这些周期都整除 $R_0$。由 (5)、(7)，把各项带符号相加后的完整周期平均至少为 $c/\log z$。对每个单项分别计算长度 $J$ 的区间和与周期平均乘 $J$ 的差，绝对值至多为两倍周期。因此整个下界权在每个长度 $J$ 的区间上的和至少为
$$
 cJ/\log z-2D_0^2 .
$$
所用的单项误差界也可由 [PeriodCost.lean](PeriodCost.lean) 的 `period_cost` 对两种符号分别使用。即使 $R_0$ 很大，误差中也不需要 $R_0$。

在长度 $R$ 的位数区间里，可行类至少出现 $\lfloor R/(2T)\rfloor$ 次，并且 $t$ 连续。可取 $C'=2a_0 C_0+5$，则 $R\ge T L^{C'}$ 时上面的误差小于主项的一半。真实通过的个数不少于下界权之和，故得到 (2)。所有分母素因数均大于 $z$，因此分子过筛后商也过筛。最后由 (3) 和[位数判别](Progression.md)，每个整数商确实有 $d$ 位。

## 7. 验证边界

[VariablePrefix.lean](VariablePrefix.lean)、[SieveRows.lean](SieveRows.lean)、[ResidueAverage.lean](ResidueAverage.lean) 以及文中引用的已有模块分别验证了编码、有限内积不等式和剩余类平均等离散步骤。上面的 (1)、(2) 是依赖外部解析估计的纸面结论，没有把它们加入 Lean 公理，也没有在 Lean 中声称原存在性命题得到了解决。
