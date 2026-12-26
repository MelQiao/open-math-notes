# 越过前缀的平方根

**结论。** 存在绝对常数 $\theta>0$，使[固定前缀的因子表定理](IndexCover.md)中避开全部小素数的范围可以扩大到
$$
 Z=X^{1/2+\theta}.
$$
具体地，取 $X=10^N,\ L=\log X,\ \delta=9/(100\log10)$。对任意固定 $0<\varepsilon<1/4$ 及充分大的 $N$，至少有
$$
 X L^{-2+\delta-o(1)}
$$
个不同的 $m$，各自满足
$$
 P=m-10\in(X,2X]\text{ 为素数},\quad
 \operatorname{ord}_P(10)=P-1,\quad 10A<P\le100A,\quad A=a(m).
$$
令 $r$ 为首个可行正位数，$d_t=r+(P-1)t,\ Q_t=(A10^{d_t+1}+1)/P$。对这些前缀中的**每一个**，任给有限多个素数 $p$，只要各自在可行位数中的出现周期 $k_p=\operatorname{ord}_{Pp}(10^{P-1})$ 至少为 $p^{3/4+\varepsilon}$，就有整条无穷等差数列的 $t\ge1$，同时满足

* $Q_t$ 是大于 $m$ 的 $d_t$ 位整数，所有素因数都超过 $Z$。
* $Q_t$ 不被指定的这些素数整除。

还允许按[原定理 (2)](IndexCover.md)扩大素数范围，及按[任意同余类版本](Distortion.md)同时对每个模数 $n\ge X^\alpha$ 指定至多 $F_b(n)$ 个禁用类，其中 $0<\alpha<1/2,\ 0<b<1/\sqrt2$ 固定。表的总长度有限即可。本页不限制数列首项的大小。

**外部输入。** 沿用[增长的因子表](GrowingTable.md)中的 Hughes 比较定理和[两种幂剩余条件](IndexCover.md)中的素理想误差估计。此外使用[前缀计数第 1 节](PrimitiveCount.md#1-用到的两个外部结果)推导 Hooley 估计时对 $\mathbb Q(\zeta_q,10^{1/q})$ 的分裂素数上界，需要保留那里各个范围的误差。数域结果的前提及外部证明的核验范围见这些文献链接。以下是纸面证明。

前面的[近平方根证明](HalfSieve.md)受两个乘积限制。若素数 $p$ 的乘法阶与步长有公因数 $g$，就要在模 $pg$ 的类内筛整数。两个不同素数还会用到模 $pp'$ 的类。这里先选择使大约数避开平方根附近的步长，解决第一个问题，再对共享相位的两个素数使用乘法特征，避免要求 $pp'\le X$。

## 1. 起点和记号

取 $Z_0=X^{1/4}$，沿用[逐层分配下标第 1 节](Distortion.md#1-初始密度)的记号
$$
 m=G l,\quad A=A_G+10l,\quad h=(P-1)/2,\quad
 j_t=\lfloor(r+1)/2\rfloor+ht,
$$
$$
 b_p(j)=\mathbf 1_{p\mid (A100^j+1)(10A100^j+1)},\quad
 o_p=\operatorname{ord}_p(100),\quad g_p=(o_p,h),\quad
 u_p=o_p/g_p,\quad i_p=(p-1)/o_p\qquad(p\ge7).
$$
在 $p<P$ 时，$u_p=k_p$，因为 $10^{P-1}=100^h$ 且模 $P$ 为 1。$b_p(j_t)$ 至多占模 $u_p$ 的两个类，$p\mid Q_t$ 蕴含 $b_p(j_t)=1$。

固定 $G$ 时，$l$ 的区间 $\mathcal I_G$ 长 $x_G=X/G$，$G=X^{o(1)}$。在 $\mathcal C$ 上求和，$h$ 的所有素因数都大于 $y=L^B$，$B$ 可取任意充分大的固定常数。置
$$
 \mathcal W=\sum_G1/G,\quad
 \mathcal M=\frac{X\mathcal W}{L^2(\log y)^3},\qquad
 \nu_V=\prod_{y<p\le V}(1-2/p),\quad
 \sigma=\mathbf E_j\prod_{7\le p\le y}(1-b_p(j)).
$$
$\mathbf E$ 为完整周期均值，$j$ 为自由下标。设 $\rho_0$ 为在完整 $t$ 周期内避开全部 $7\le p\le Z_0$ 的 $b_p(j_t)$ 的比例。由上述第 1 节及[近平方根证明第 6 节](HalfSieve.md#6-只用多项式长度的区间)，有
$$
 \sum_{\mathcal C}\rho_0\ge c_1\nu_{Z_0}\mathcal M,\qquad
 \rho_0\le C_1\nu_{Z_0}\sigma+e(G,l),\qquad
 \sum_{\mathcal C}e=o(\nu_{Z_0}\mathcal M). \tag{1}
$$
这两个正常数与随后选择的 $\theta,B$ 无关，因为起点的幂 $1/4$ 已经固定。并且 $\nu_{Z_0}\mathcal M\gg X\mathcal W L^{-5}$。

## 2. 步长的约数空隙

证明只要 $\theta$ 固定且足够小，在 $\mathcal C$ 上丢掉任意小的固定比例的 $\mathcal M$ 所对应的 $\sigma$ 权重，就能要求
$$
 D\mid h \quad\Longrightarrow\quad
 D\notin[X^{1/2-3\theta},X^{1/2+3\theta}] . \tag{2}
$$
这里以及下文先定所容许的权重损失，再选 $\theta$，最后让 $X$ 充分大。

**小素数部分。** 令 $V=X^\theta,\ u=\prod_{q\le V}q^{v_q(h)}$。这里 $q$ 为素数。仿照[共同位数第 3 节](SameLength.md#3-总有一个尺度让许多步长的小素因子部分很小)，先舍去某个 $y<q\le V$ 满足 $q^2\mid h$ 的点，每个 $G$ 至多 $O(x_G/y+V)$ 个。对其余点，由[正幂筛选 (10)、(11)](PowerSieve.md#6-只用到小素数的上界筛)，
$$
 \sum \sigma\log u\ll\mathcal M\sum_{y<q\le V}\frac{\log q}q
 \ll\theta L\,\mathcal M .
$$
因此可要求 $u\le X^{\theta^{9/10}}$，另损失 $O(\theta^{1/10}\mathcal M)$。

**大素因数的个数。** 写 $N(h)=\#\{q>V:q\mid h\}$。对于给定的任意小损失，可以要求
$$
 N(h)\le1.1\log(1/\theta)+C_0 . \tag{3}
$$
具体地，若有至少 $n_0=\lfloor1.1\log(1/\theta)+C_0\rfloor+1$ 个这样的素数，从中固定 $n_0$ 个再选 $j=\lfloor n_0/100\rfloor$ 个。所选乘积的对数均值不超过 $L/100$，故至少一半子集的乘积 $D$ 不超过 $X^{1/10}$。要求 $D\mid G l-11$，用上述 (10)、(11) 的 $z=1$ 版本，按子集求和再除去重复数，损失上界为常数倍的
$$
 \mathcal M\frac{(\sum_{V<q\le X}1/q)^j}{j!\binom{n_0}j}
 \le \mathcal M\left(\frac{\log(1/\theta)+O(1)}{n_0-j}\right)^j .
$$
先取 $C_0$ 充分大即可，Mertens 估计中的常数不依赖 $\theta$。

**同时对约数和商筛选。** 若 (2) 失效，除去这个约数的所有不超过 $V$ 的素因数幂后，得到一个约数 $D\mid h$，其素因数全部大于 $V$，且
$$
 X^{1/2-4\theta^{9/10}}\le D\le X^{1/2+4\theta^{9/10}} .
$$
取 $\theta$ 小到使该区间在 $[X^{2/5},X^{3/5}]$ 内。取 $z=1/2$。在 (3) 下可以乘以 $z^{-C_0}\theta^{-1.1\log 2} z^{N(h)}\ge1$ 作上界。对每个 $D$，
$$
 \sum_{D\mid h}\sigma z^{N(h)}
 \ll \mathcal M \,\frac{z^{\omega(D)}}D\,\theta^{1-z}. \tag{4}
$$
左侧是对 $\mathcal C$ 中满足条件的点求和。为得此式，把[正幂筛选 (10)](PowerSieve.md#6-只用到小素数的上界筛)的素数权重改到 $V<q\le X^\gamma,\ q\nmid D$，$\gamma$ 是小的绝对常数，$\theta<\gamma$。$D\mid h$ 先给出 $z^{\omega(D)}$，其余权重只用到 $X^\gamma$ 即可。筛去 $q\mid G D$ 的局部要求只损失固定倍数。对 $D\le X^{3/5}$ 把 $\gamma$ 取得足够小，使模类误差 $O(X^{1/5})$ 可以吸收。筛乘积的新增部分至多为常数倍的 $\theta^{1-z}$。

反过来，对整数 $D$ 筛去不超过 $V$ 的素因数，大于 $V$ 至 $X^\gamma$ 的素因数乘权重 $z$。同样使用[分组上界筛](PrimitiveCount.md#2-一个只占用固定次幂模数的筛法)，每个二倍区间除以其左端点后贡献至多 $O(\theta^{1-z}/\log V)$，因为左端点至少为 $X^{2/5}/2$。合计
$$
 \sum_D z^{\omega(D)}/D\ll\theta^{9/10-1}\theta^{1-z}.
$$
代入 (4)，并补上 (3) 对应的代价，总损失至多
$$
 \ll_{C_0}\mathcal M\,\theta^{9/10-1.1\log 2}.
$$
指数为正，(2) 得证。特别是对 $p\le Z$ 总有
$$
 g_p<X^{1/2-3\theta},\qquad p g_p\le X^{1-2\theta}. \tag{5}
$$

## 3. 区分三种新增的限制

只讨论 $Z_0<p\le Z$。令
$$
 M=L^{20},\qquad \tau_0=\theta/4,\qquad Y=X^\eta ,
$$
其中 $\eta>0$ 比 $\theta$ 充分小。约数函数仍记为 $\tau$。用 (1) 的原有通过条件，再按下面三种情形扣除。

1. $g_p>1,\ u_p\le M$。
2. $g_p>1,\ u_p>M,\ i_p\le X^{\tau_0}$。
3. $i_p>X^{\tau_0}$，允许 $g_p=1$。

第一种和第三种可以重复扣除。剩下 $g_p=1,\ i_p\le X^{\tau_0}$ 的素数，此时 $k_p=u_p=o_p\ge (p-1)X^{-\tau_0}\ge p^{0.9}$，只要 $\theta$ 充分小。这部分在最后与任意指定的长周期素数一起处理。

**第一种。** 由于 $M<y$，当 $u_p\le M$ 时，$g_p$ 恰为 $o_p$ 中所有大于 $y$ 的素因数幂之积。为上界，只要求原有条件中 $7\le q\le Y,\ (o_q,h)=1$ 的那些命中被避开。按[近平方根证明第 8 节](HalfSieve.md#8-周期与步长有公因数的部分)短周期部分，将 $gp$ 的上限改为 (5) 的 $X^{1-2\theta}$。模 $gp$ 的条件仍可用上界筛，取分组模数指数 $C'$ 对应的筛选幂 $\gamma'$ 满足 $2\gamma'C'<2\theta$。$Y$ 的选择满足[正幂筛选 (3)](PowerSieve.md#2-乘法阶与步长互素的部分)及 $2\eta<\gamma'$。完整周期的换元没有尾段误差。该证明中 $W_i$ 仍取到首次覆盖 $Z$，允许 $W_i\le Z^2$，因为在上界中截到 $X^{\gamma'}$ 产生的固定倍数可依赖 $\theta$。

由此在舍弃任意小的固定比例的 $\mathcal M$ 所对应的 $\sigma$ 权重后，第一种造成的损失为
$$
 \ll_\theta \frac{\nu_Y\mathcal M}{B}+o(\nu_Y\mathcal M). \tag{6}
$$
这里常数还依赖预先允许的舍弃比例。下文也用到[正幂筛选 (12)](PowerSieve.md#6-只用到小素数的上界筛)，对 $W=X$ 一并要求
$$
 \#\{q>y:q\mid h\}\le \tfrac32\log(L/\log y)+C_2. \tag{7}
$$
只需在原证明中用相同的抽取子集方法再处理 $W=X$ 一次，$C_2$ 由允许损失确定。由于 $\nu_Y/\nu_{Z_0}=O_\eta(1)$，(6) 的首项可用最后增大 $B$ 控制。

## 4. 长周期下，两个素数共享相位

处理第二种。固定 $y<g<X^{1/2-3\theta}$，只用 $g$ 的素因数都大于 $y$ 的情况。条件 $g\mid G l-11$ 或者无解，或者把 $l$ 限在一个模 $g$ 的类内。仿照[正幂筛选第 5 节](PowerSieve.md#5-公因数很大剩余周期仍然很长)，设置
$$
 Z_\rho(l)=\sum_p Z_{\rho,p}(l),\quad
 Z_{\rho,p}(l)=\frac1{m_p}
   \mathbf1_{\exists j\equiv\rho\bmod g:\ b_p(j)=1},
 \qquad m_p=o_p/g ,
$$
其中 $Z_0<p\le Z,\ g\mid o_p,\ m_p>M,\ i_p\le X^{\tau_0}$。当实际公因数为 $g$ 时，所有 $j_t$ 具有同一个模 $g$ 的相位，命中比例的总和至多 $2\max_\rho Z_\rho(l)$。这里放宽 $g_p=g$ 到 $g\mid o_p$ 只用于上界。

**同一相位构成一个陪集。** 固定不同的 $p,p'$，对每个素数先指定成对乘积中的哪一项被整除。要求 $j,j'$ 模 $g$ 同余时，$(A\bmod p,A\bmod p')$ 必须属于
$\mathbb F_p^\times\times\mathbb F_{p'}^\times$ 的某个子群陪集，子群为
$$
 \{(100^{-j}\bmod p,100^{-j'}\bmod p'): j\equiv j'\bmod g\}.
$$
阶为 $g m_p m_{p'}$。因为 $j\bmod o_p,j'\bmod o_{p'}$ 各由对应的幂值唯一确定，给定 $(A\bmod p,A\bmod p')$ 后也至多有一个共同相位。允许两边各自的两个因子时，总计四种选择。

条件于 $g\mid G l-11$，$A=A_G+10l$ 跑过一个长度 $\asymp x_G/g$、公差 $10g$ 与 $pp'$ 互素的等差数列。上述陪集的指示函数在乘法特征中展开，系数绝对值之和为 1，主特征的系数为 $g m_p m_{p'}/((p-1)(p'-1))$，在非单位处各项取零。对任一非主特征，沿这个等差数列的和为 $O(\sqrt{pp'}L)$。这里可以直接验证。把公差作为单位乘出，剩下连续整数上的和。若两处分量都非主，对模 $pp'$ 用加法 Fourier 展开。每个归一化系数的绝对值至多 $1/\sqrt{pp'}$，常数项为零，这是两个素数模的 Gauss 和相乘的结果。对模 $p$ 的非主特征 $\chi$，非零频率的 Gauss 和绝对值平方等于
$\sum_{t\ne0}\chi(t)\sum_{s\ne0}\exp(2\pi i(t-1)s/p)=p$。
对其余频率用有限等比和界并求和，得到 $O(\sqrt{pp'}\log(pp'))$。若仅一处分量非主，则先用单素数模的同一估计，再扣除另一素数的倍数处的和，仍满足所需界。

除以 $m_p m_{p'}$，条件均值记作 $\mathbf E_{l\mid g}$。得到
$$
 \mathbf E_{l\mid g}\sum_{\rho\bmod g} Z_{\rho,p} Z_{\rho,p'}
 \ll \frac g{pp'}+
 \frac{\sqrt{pp'} L g}{x_G m_p m_{p'}} .
$$
因 $1/m_p=g i_p/(p-1)$ 且 $\sum_{p\equiv1\bmod g,\ p\le Z}1/p\ll L/g$，对 $p\ne p'$ 相加后上界为
$$
 \ll L^2/g+ L^3 X^{2\tau_0} Z g/x_G
 \ll L^2/g+X^{-\theta} . \tag{8}
$$
这里第二项用到 (5) 的 $Zg\le X^{1-2\theta}$ 和 $G=X^{o(1)}$。对角由 $Z_\rho^2\le Z_\rho/M+\sum_{p\ne p'}Z_{\rho,p}Z_{\rho,p'}$ 控制。取最大值及平方根，再按 $g\mid G l-11$ 的比例 $O(1/g)$ 求和，得到第二种的总损失
$$
 \ll X\mathcal W(L/M+L/\sqrt y+L X^{-\theta/2})=o(\nu_{Z_0}\mathcal M). \tag{9}
$$

## 5. 子群指数大时的加权估计

取 $z=3/4$。证明第三种素数满足
$$
 \sum_{\substack{Z_0<p\le Z\\ i_p>X^{\tau_0}}}
  \frac{(1+z)^{\omega(p-1)}}p
 \ \ll_\theta\ L^{z-1}\log L . \tag{10}
$$
这里 $\omega$ 计不同素因数个数。需要保留对 $p-1$ 的权重，单独套用无权重的大指数异常集估计会损失一个对数因子。

分成 $p\in(U,2U]$，$\log U\asymp L$。写 $K=40$。先指出，除去一个在每段只有 $O_\theta(U/L^{20})$ 个元素的例外集，每个这样的 $p$ 的 $i_p$ 必有一个素因数 $q$ 满足
$$
 \sqrt U/L^K<q\le\sqrt U L^K .
$$
为此考虑三种情况。

* 若 $i_p$ 的素因数都不超过 $L^K$，则 $p-1$ 有一个约数 $D$，其素因数都不超过 $L^K$，且 $X^{\tau_0/2}\le D\le L^K X^{\tau_0/2}\le U^{1/2}$。利用[近平方根证明第 2 节](HalfSieve.md#2-分开周期的小素因数和大素因数)末尾的非负积性权重和 Brun–Titchmarsh 不等式，个数至多 $O(U\exp(-\tau_0 L/(2K\log L)))$。
* 若 $q\mid i_p,\ L^K<q\le\sqrt U/L^K$，因 $q$ 为奇素数，它也整除 $(p-1)/\operatorname{ord}_p(10)$。使用[前缀计数中对每个 $q$ 的完全分裂上界](PrimitiveCount.md#1-用到的两个外部结果)，总数至多
$$
 \ll \sum_{L^K<q\le\sqrt U/L^K}
   \left(\frac U{q(q-1)\log U}+\sqrt U L^2\right)
 \ll U/L^{K-2}.
$$
* 若 $q\mid i_p,\ q>\sqrt U L^K$，则 $o_p\le 2\sqrt U/L^K$，$p$ 整除 $\prod_{j\le2\sqrt U/L^K}(100^j-1)$。这个乘积的对数至多为 $O(U/L^{2K})$。

在例外集上用 $(1+z)^{\omega(p-1)}\le\tau(p-1)$ 及 $\sum_{n\le2U}\tau(n)^2\ll UL^3$，Cauchy 不等式表明每段对 (10) 的贡献为 $O_\theta(L^{-8})$。平方和界可由 $\tau(p^e)^2=(e+1)^2\le\binom{e+3}3$ 及四重约数求和得到。

其余情况写 $p=1+v q$。$v$ 在 $[\sqrt U/(2L^K),2\sqrt U L^K]$。对固定 $v$，同时要求 $q,vq+1$ 都为素数，用分组上界筛得个数至多
$$
 \ll \frac U{v L^2}\frac v{\varphi(v)} .
$$
的确，对 $q$ 在长 $O(U/v)$ 的区间内筛到 $(U/v)^\gamma$，取 $\gamma>0$ 为充分小的绝对常数。对素数 $s\ge7$，若 $s\nmid v$ 则排除两个类，否则只排除一个。比值 $(1-1/s)/(1-2/s)$ 在 $s\mid v$ 处至多为 $(1-1/s)^{-1}(1+O(1/s^2))$。这些被筛的数 $q,vq+1$ 远大于筛界。各模数的计数误差可取为 $O((U/v)^{1/2})$，不影响上界。

权重至多为 $(1+z)(1+z)^{\omega(v)}$。在每个 $v$ 的二倍区间有
$$
 \sum_{V<v\le2V}(1+z)^{\omega(v)}\frac v{\varphi(v)}
 \ll V(\log(2V))^z .
$$
将左侧的被加数写为 $\prod_{s\mid v}(1+z+(1+z)/(s-1))$，展开并计数每个平方自由约数的倍数，即由 Mertens 估计得到。$v$ 只用 $O(\log L)$ 个二倍区间，故每个 $U$ 对 (10) 的贡献为 $O_\theta(L^{z-2}\log L)$。再对 $O(L)$ 个 $U$ 相加，得 (10)。

## 6. 让原有的筛选条件也参与计数

固定 $p$ 属于第三种，写 $g=g_p$，允许 $g=1$。只保留 $7\le q\le Y,\ (o_q,h)=1$ 的原有筛选要求，记对应指示函数为 $V_0(j)$。这些 $q$ 的周期均与 $h$ 互素，所以
$$
 \mathbf E_t V_0(j_t)b_p(j_t)
 \le g\,\mathbf E_j V_0(j)b_p(j). \tag{11}
$$
这是因为 $j_t$ 在所有涉及周期的最小公倍数上均匀遍历模 $g$ 的一个类，去掉相位限制至多付出因子 $g$。

**补回缺失的筛选条件。** 右侧希望改用 $7\le q\le Y,\ q\nmid g$ 的全部素数，所得通过指示函数记为 $V_g(j)$。补回一项 $q$ 时产生的误差由 $b_p b_q$ 计数，并且有素数 $s>y$ 同时整除 $o_q,h$。这里必须略去 $q\mid g$ 的筛选要求，否则额外的模 $q$ 条件可能和模 $g$ 的条件重叠。现在 $p>Y$，$q\nmid g$，且 $s<q$。若 $s\mid g$，则放宽到 $q\equiv1\bmod s$，若 $s\nmid g$，则额外要求 $s\mid G l-11$。在两种情形中，固定 $G,j$ 和 $g\mid G l-11$，$b_p b_q$ 对 $l$ 至多给出四个模 $pq$ 的类。由 (5)，取 $2\eta<\theta$，有 $gpqs\le X^{1-\theta}=o(x_G)$。故乘上 (11) 的 $g$ 后，两种情形对 $l$ 的归一化贡献分别至多 $O(1/(pq))$ 和 $O(1/(pqs))$。

对 $s\mid g$ 的一项，$\sum_{q\le Y,\ q\equiv1\bmod s}1/q\ll L/s$，再对 $s\mid g,\ s>y$ 求和至多 $O(L^2/y)$。对另一项用 $\sum_{s\mid o_q,\ s>y}1/s\ll L/y$ 即可。最后用
$$
 \sum_{p\le Z}\tau(p-1)/p\ll L^2
$$
（可放宽为全部整数的约数求和）。对所有 $G,l,p$ 补回筛选条件的总误差为 $O(X\mathcal W L^4/y)$，可以忽略。

**保留主项。** 现在固定 $p,g$，对 $g\mid o_p$、$g$ 的全部素因数都超过 $y$ 且 $g<X^{1/2-3\theta}$ 的情况求和，无需再要求它正好等于 $(o_p,h)$。在 (7) 下，对 $g\mid h$ 可乘权重
$$
 z^{-C_2}(L/\log y)^{(3/2)\log(1/z)}z^{\omega(g)} z^{n_*(h)}\ge1 ,
$$
其中 $n_*(h)$ 计 $h$ 中超过 $y$ 且不整除 $gp$ 的不同素因数。由 $g\mid G l-11$ 及 $b_p(j)=1$，只需在至多两个模 $gp$ 的类内作上界筛。对 $l,P$ 的素性筛至 $X^{\gamma'}$，对 $h$ 的小素因数筛至 $y$，对成对乘积筛至 $Y$，并对 $y<q\le X^{\gamma'},\ q\nmid gp$ 的 $q\mid h$ 乘 $z$。可以从所有局部条件中略去 $q\mid Ggp$，因为这里只用 $q\ge7$，这些被略去的素数都大于 $y$ 且倒数和 $O(L/y)$。由 (5) 令 $\gamma'$ 进一步减小以吸收模类误差，并仍取 $\eta<\gamma'/2$。这时和[正幂筛选 (10)](PowerSieve.md#6-只用到小素数的上界筛)相同的分组上界筛给出
$$
 \sum_{\substack{l:(G,l)\in\mathcal C\\g\mid h}}
      z^{n_*(h)} V_g(j)b_p(j)
 \ll_\theta
 \frac{x_G \nu_Y R_G(j)}{gp L^2(\log y)^3}
     (L/\log y)^{-(1-z)},\qquad
 \mathbf E_j R_G(j)\ll1 . \tag{12}
$$
说明重合因子。对 $q\le y$，同前文 (10) 的局部上界。$y<q\le Y$ 时，$G l=11$ 的类现在只部分扣除，若它与 $b_q$ 的两个类之一重合也可能增加局部比例。故仍把 $l=0,\ G l=10,\ G l=11$ 三个类全用于检测重合。每个重合素数付出 $1+20/q$，$q=11$ 单独计入常数。重合所需的 $100^j\bmod q$ 仍只有至多 6 个值，因此[原来 (11) 的证明](PowerSieve.md#6-只用到小素数的上界筛)逐字适用于扩到 $Y$ 的这个 $R_G$。筛选的每个局部坏条件权重在 $[0,1]$ 内，使用一套统一分组即可。

在本节开始时即可从 $\mathcal C$ 舍弃所有 $h$ 不是平方自由数的点，代价为 $o(\nu_{Z_0}\mathcal M)$。事实上 $h$ 的素因数都大于 $y$，对每个 $G$，按 $q^2\mid h,\ y<q\le\sqrt X$ 计数，至多有 $O(x_G/y+\sqrt X)$ 个整数。因此只需对平方自由的 $g$ 求和，即使 $o_p$ 含有高次幂也无妨。把 (12) 乘上 (11) 的 $g$，再乘上 (7) 所对应的权重。对于同一 $p$，由此出现的约数和至多为
$\sum_{g\mid o_p,\ g\ {\rm squarefree}}z^{\omega(g)}\le(1+z)^{\omega(p-1)}$。

对 $j$ 平均再对 $G,p$ 相加，由 (10) 得到第三种的总损失至多
$$
 \ll_{\theta,C_2}
 \nu_Y\mathcal M
 (L/\log y)^{(3/2)\log(1/z)-(1-z)} L^{z-1}\log L
     +o(\nu_{Z_0}\mathcal M)
 =o(\nu_{Z_0}\mathcal M) .
$$
关键不等式是 $2(1-z)-(3/2)\log(1/z)>0$。这里的 $\nu_Y/\nu_{Z_0}$ 虽可能很大，却是固定参数下的有界量。

## 7. 旧限制和新限制怎样同时满足

先合并第 1 至 6 节。把 $p\le Z_0$ 和三种新增素数的所有命中类称为原有禁用类，重复的素数只取一次。设 $\rho$ 为避开原有禁用类的完整周期比例，$\Lambda$ 为每个原有禁用类在完整周期中的比例之和。则在第 2、3、6 节保留的前缀上，
$$
 \sum\rho\gg\nu_{Z_0}\mathcal M,\quad
 \rho\le C_1\nu_{Z_0}\sigma+e(G,l),\qquad
 \sum\Lambda\ll X\mathcal W L^2 . \tag{13}
$$
第一式由 (1)、(6)、(9) 和第 6 节得出。先让 (2)、(3)、(7) 总共舍去的 $\sigma$ 权重小于 $c_1\mathcal M/(4C_1)$。选好 $\theta$，然后选足够小的 $\gamma',\eta$，最后取 $B$ 充分大，使 (6) 首项小于 $c_1\nu_{Z_0}\mathcal M/4$。第二式由 $\rho\le\rho_0$。第三式直接对每个 $p$ 用 (11) 但令 $V_0=1$，利用 $gp\le X^{1-2\theta}$ 在 $l$ 上计数，再用 $\sum\tau(p-1)/p\ll L^2$。此时只要粗估计，故不需第 6 节的权重。

**把额外同余类单独处理。** 在[分层论证](Distortion.md#2-逐个引入素数坐标)中取 $0<\alpha_0<\min(\alpha,1/8),\ b<b_1<1/\sqrt2$。以 $\alpha_0,b_1$ 为额外表的参数。现在只对额外指定的同余类执行逐层分配，原有禁用类暂不删去。样本空间仍需包含原有禁用类的全部周期。设
$$
 R=\exp(\sqrt{\alpha_0 L\log L}/8),\qquad
 \Delta_q=q^{-\xi},\qquad 0<\xi<(1-2b_1^2)/4 .
$$
将原文门槛 $1/\log q$ 换成 $\Delta_q$。在 $q\le R$ 的坐标上照旧删除额外表的光滑模数类。在 $q>R$ 的每一步，若新坐标中被额外表禁用的比例超过 $\Delta_q$，就丢掉这个分支，否则均匀分配给允许的坐标值。原文 (3) 的上界仍成立，因为 $\Delta_q<1/\log q$。所以原文 (4)、(6) 仍成立。取 (6) 中的 $\epsilon'$ 足够小，使 $2\xi+2b_1^2/(1-\epsilon')<1$。由二次矩，在 $q>R$ 的损失至多为常数倍的
$$
 \sum_{q>R} q^{-2+2b_1^2/(1-\epsilon')+2\xi+o(1)} .
$$
连同初始损失，对每一张额外表、每一个前缀都至多丢掉 $O(R^{-\kappa})$ 的质量，$\kappa>0$。

**比较修改前后的同一个下标。** 先取全部坐标独立均匀的点 $T$。上述过程可以这样实现。在不舍弃分支的情况下，如果原来的 $q$ 坐标已允许就保留，否则在该步的允许集合中重新均匀抽一次。因为初始 $q$ 坐标独立于此前的全部选择，这样得到的分布正是所需的均匀分配。最后幸存的点记为 $T'$，总质量可以小于 1。

固定一个原有禁用类，模数 $n\le Z$。若 $T'$ 落入此类而 $T$ 没有，必定有一个 $q>R,\ q\mid n$ 在过程中被重新抽取。对 $q^e\parallel n$，在此前任何保留的路径上，**重新抽取且得到指定的模 $q^e$ 值**的条件概率至多为
$\Delta_q q^{-e}/(1-\Delta_q)$。对其他坐标 $s^f\parallel n$，指定值的概率至多为 $s^{-f}/(1-\Delta_s)$，在 $s\le R$ 时直接用均匀的初始分布。对每条路径依次应用上界，未指定的坐标不增加总质量，得到
$$
 \Pr(T'\text{ 新落入此类})
 \le\frac1n\prod_{\substack{s\mid n\\s>R}}(1-\Delta_s)^{-1}
       \sum_{\substack{q\mid n\\q>R}}\Delta_q
 \ll \frac{L R^{-\xi}}n .
$$
乘积和求和下标只取素数。这里 $n\le Z$ 保证乘积为 $1+o(1)$。对全部原有禁用类相加，幸存且仍避开它们的质量至少为
$$
 \rho(G,l)-C R^{-\kappa}-C L R^{-\xi}\Lambda(G,l). \tag{14}
$$
这一比较只需计入实际发生改变的坐标。若简单地对原有各条件的概率使用一个固定倍数的上界，无法保留 (13) 中很小的通过比例。

## 8. 补上长周期素数

在 (14) 取下界至少为 $L^{-7}$ 的前缀，再要求 $\tau(P-1)\le L^6$。由 (13) 的三个估计及 $\sum_{j\le2X}\tau(j)\ll XL$，仍有 $\gg\mathcal M$ 个不同前缀。具体地，(14) 的误差按全部前缀相加为 $o(\nu_{Z_0}\mathcal M)$，丢掉下界不足的点损失至多 $O(X\mathcal W L^{-7})$ 加上这些误差。约数过多的前缀至多 $O(XL^{-5})$ 个，对其应用 (13) 第二式即可。余下前缀的选择不依赖任何额外表。

最后应用[两种幂剩余条件的证明](IndexCover.md)第 1 至 4 节。把该文的起始界取为 $Z_0=X^{1/4}$。由于 $\alpha_0<1/8$，符合该文 (2) 的素数在 $p>Z_0$ 时都有 $k_p\ge X^{\alpha_0}$。给定的长周期素数中还要加入第 3 节余下的 $p\le Z$ 的全部素数。这是有限集，它们满足 $k_p\ge p^{0.9}$，所以该文的 $\zeta$ 可以取为小于 $\min(\varepsilon,0.1)$ 的正数。对 $I\le F_b(k_p)$ 的部分和可能的 $p=P,\ k_P=P$，将其并入第 7 节的额外表。因为 $F_{b_1}(n)>L^6F_b(n)+F_b(n)+1$，还有余量容纳事先指定的任意同余类。

对 $I>F_b(k_p)$ 的部分，(14) 的幸存质量仍由未删去原有命中类时的质量从上方控制，单个模 $k_p$ 类的质量至多是该文的 $W(k_p)/k_p$，因为 $\Delta_q\le1/\log q$。于是该文 (4) 说明剩下的删去量为 $o(L^{-7})$。最终仍有正质量。沿一个幸存剩余类取全体正下标，即得所需的无穷等差数列。

本页只证明了存在 $\theta>0$，没有给出可直接代入的小数值。所越过的是前缀规模 $X$ 的平方根，离试除所需的 $\sqrt{Q_t}$ 仍然很远。这些结论不能证明有一项为素数。
