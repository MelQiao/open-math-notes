# 同时控制商的位数和最小素因数

沿用[越过前缀大小的证明](BeyondPrefix.md)的外部输入。这里还需要一个[有限区间引理](WeightedSieve.md)，证明见该页。本页是条件性的纸面证明。

**结论。** 设 $G=3^9,\ N\equiv12\bmod272,\ X=10^N,\ x=3X/10,\ L=\log x,\ u=\log L$。对充分大的 $N$，有至少 $X(\log X)^{-3-o(1)}$ 个不同的 $m=Gl$，其中 $x<l\le 2x$ 为素数，满足以下性质。记 $A=a(m),\ B=m-10$。有绝对常数 $C>0$，使每个这样的 $m$ 都有一个 $d$ 满足
$$
 \boxed{\qquad
 X\le d\le X^{Cu},\qquad Q_d=\frac{A10^{d+1}+1}{B}\text{ 是 }d\text{ 位整数},
 \qquad P^-(Q_d)> X^{1.04} .
 \qquad} \tag{1}
$$
实际上，在可行位数数列的任意连续 $\lceil X^{C_1u}\rceil$ 项中，至少有 $L^{-C_2}$ 的比例避开这些素数，$C_1,C_2$ 为绝对常数。只计正位数。这里没有另加任意长的因子表。

若找到一个为素数的 $Q_d$ 就能解决原题。这个界给出超过 $\exp(c\log d/\log\log d)$ 的最小素因数，而 $\sqrt{Q_d}$ 至少有 $10^{(d-1)/2}$ 那么大。因而 (1) 还没有给出素性。

## 1. 参数及完整周期上的任务

用[前缀构造](GiantPrefix.md)的 $K,K',\mathcal C,U,V,P,R,r,E$ 等记号。回顾
$$
 \begin{gathered}
 B=UP,\quad P=2Vr+1,\quad r,P\text{ 为素数},\quad
 GA=H+10B,\quad H=390GX+G+100,\\
 d+1=e+2j_t,\qquad j_t=j_0+rR\,t,\qquad F_e(j)=1+A10^e100^j,\\
 \mathcal M_0=\frac{X}{L^3u^{10K}},\quad
 E=\exp(cu^{10}),\quad T_0=X/(UV),\qquad J=X^{1/4},\quad Z=X^{1.04}.
 \end{gathered}
$$
$e\in\{0,1\}$，取 $0\le j_0<rR$。$U,V,R$ 的素因数全超过 $E$，三者均不超过 $\exp(O(u^{10}))$，$\tau(R)=O(1)$，$r=X^{1-o(1)}$。

对 $7\le p\le Z$ 的素数，若 $p$ 整除过商，命中条件是模
$$
 k_p=\operatorname{ord}_{Bp}(10^{2rR})
$$
的一个类。若 $p\mid B$，则 $k_p\mid p$。其余情况下置 $o_p=\operatorname{ord}_p(100),\ I_p=(p-1)/o_p,\ g_p=(o_p,rR)$，有 $k_p=o_p/g_p$。故总有 $k_p\le Z$。定义
$$
 \delta_l=\mathbf E_t\mathbf1_{P^-(Q_d)>Z},\qquad
 \Lambda_l=\sum_{p\ {\rm 命中}}\frac{\tau(k_p)^4}{k_p}, \tag{2}
$$
只考虑上述素数范围，$\mathbf E_t$ 表示完整周期均值。可在每个类取足够大的代表。由前缀条件，2、3、5 都不整除商。

我们将证明在 $\gg\mathcal M_0$ 个前缀上同时有
$$
 \delta_l\ge L^{-C_3},\qquad \Lambda_l\le L^{C_3}. \tag{3}
$$
这里需要估计[逐坐标筛选](BeyondPrefix.md#3-小素数和任意附加类)使密度改变了多少。此前只需最后剩下一点质量，密度可能集中在很少的下标上。

## 2. 将小素数上限固定

下面 $y$ 为**充分大的固定常数**，在它之后再让 $X$ 趋向无穷。沿用原有的前缀集合，令 $S_e(j)$ 只排除 $7\le p\le y$。有
$$
 \sum_{l\in\mathcal C}\mathbf E_j S_e(j)\gg\mathcal M_0/\log y . \tag{4}
$$
隐常数与 $y$ 无关。事实上，[原构造第 4、5 节](GiantPrefix.md#4-最后一个区间内的三种排除)中选择比较精度和区间参数时仍按上限 $L^{200}$ 选择。实际选用 $7\le p\le y$ 构造条件 1，分组估计和 (6) 的主项仍成立，$[7,y]$ 与 $(y,w]$ 分开分组。模数、所需精度和原根例外与主项之比都有同样的上界。因而仍得 (4)。

### 2.1. 合并的同余类对总量的影响

对固定常数 $b>0$，记
$$
 D_b(v)=\prod_{q\mid v,\ q\ {\rm prime}}(1+b/q),\qquad v\ne0 .
$$
在[原估计 (3)、(4)](BeyondPrefix.md#2-三个一次式上的基本估计)中，因 $d_0$ 至多有两个素因数，$U,V$ 只含有界个大素因数，将 $D_*$ 换成 $D_b(U+10)$ 仍然成立，$b$ 为足够大的绝对常数。后面 $b$ 可以放大固定倍数。对每个固定的 $b$，
$$
 \sum_{U,V}\frac{D_b(U+10)}{UV}\ll_b u^{-10K}. \tag{5}
$$
这里及以下求和范围可以放宽到只保留各因子的区间、素性及 $h_i=(p_i-1)/2$ 没有 $\le E$ 的素因数。

为证 (5)，将 $D_b$ 展开为平方自由的 $d\mid U+10$ 上的 $b^{\omega(d)}/d$ 之和。$d>E$ 的贡献逐个 $U$ 至多
$$
 E^{-1/2}\prod_{q\mid U+10}(1+b/\sqrt q)
 \le E^{-1/2}\exp(O_b(\sqrt{\log(2U)}))=o(1).
$$
这里按从小到大数出至多 $O(\log(2U))$ 个不同素因数。若 $d\le E$，固定其余素数，$z=p_K$ 必在模 $d$ 的一个单位类内，或者无解。固定的 2、3、5 可单独处理。在 $7\le q\le E,\ q\nmid d$ 时，要求 $z\not\equiv0,1\bmod q$，从而 $z$ 和 $(z-1)/2$ 均不被 $q$ 整除。按[分组上界筛](PrimitiveCount.md#2-一个只占用固定次幂模数的筛法)，这给
$$
 \sum_z1/z\ll u^{-10}D_{b'}(d)/d .
$$
确实，二倍区间长度与 $Z_1$ 同阶时，主项上界是 $O(Z_1 D_{b'}(d)/(d\log^2 E))$，余项按展开逐类加 1 即可。前缀构造中的 $c$ 可事先选得足够小，使 $d\le E$ 后仍有固定幂次余量。再按 $O(u^{10})$ 个二倍区间求和。乘回 $b^{\omega(d)}/d$ 后级数收敛，其余区间用[前缀构造 (9)](GiantPrefix.md#6-余下的互素要求)的逐因子估计，即证 (5)。

特别地，$|\mathcal C|\ll\mathcal M_0$。使用原文 (3)、(4) 时，按 $U,V$ 加总后无需再损失随 $X$ 增长的因子。

### 2.2. 只由一个固定素数及更小素数构成的阶

取
$$
 R_0=\exp(\sqrt{(\log y)(\log\log y)/10}/8),
 \qquad W(n)=\prod_{\substack{q\mid n\\ q>R_0}}(1-q^{-1/20})^{-1}.
$$
乘积总是遍历素数。$W(n)\le\tau(n)$。对任一固定 $j\ge1$，写 $W(n)^j=\sum_{d\mid n}\lambda_j(d)$，其中 $\lambda_j$ 非负，支持在平方自由数上，$\lambda_j(q)\ll_j q^{-1/20}$。因此
$$
 \sum_{d\ge1}\frac{\lambda_j(d)d^{1/100}}{\varphi(d)}\ll_j1,\qquad
 \sum_{v\le t}W(v)^j\ll_j t. \tag{6}
$$
常数与充分大的 $y$ 无关。

对于每个素数 $q>R_0$，有一致估计
$$
 \sum_{p\ge7,\ P^+(o_p)=q}\frac{W(o_p)}p\ll\frac{\log q}{q}. \tag{7}
$$
$P^+$ 表示最大素因数。先看 $p\le\exp(q^6)$，用[原证明 (8)](BeyondPrefix.md#3-小素数和任意附加类)的 Brun–Titchmarsh 倒数和，此时其中的 $u$ 可替换为 $O(\log q)$。把 $W(o_p)$ 中的 $q$ 因子用 2 界住，其余展开为 $d\mid o_p$、$(d,q)=1$，要求 $p\equiv1\bmod qd$，再用 (6)。

在 $z<p\le2z$，有
$$
 \sum_p W(p-1)^2/p\ll1/\log z .
$$
展开 $\lambda_2$，对 $d\le\sqrt z$ 用 Brun–Titchmarsh，对更大的 $d$ 直接数 $p=1+vd$，再用 (6) 得 $O(z^{-1/200})$。又由[原证明 (6) 的分裂素数估计](BeyondPrefix.md#3-小素数和任意附加类)，$I_p>(\log p)^2$ 者的倒数和 $\ll\log\log z/\log^2 z$。由 Cauchy 不等式，在 $p>\exp(q^6)$ 合计，这些例外带 $W$ 权的倒数和 $\ll\sqrt{\log q}/q^3$。

其余 $p>\exp(q^6)$ 满足 $o_p\ge \sqrt p,\ I_p\ll\log^2(2o_p)$。按 $p=1+I_p o_p$ 直接求和，上界是
$$
 \ll\sum_{\substack{o>\exp(q^6/2)\\P^+(o)\le q}}
       \frac{\tau(o)\log\log(3o)}o .
$$
取 $\theta=1/\log q$，用 $\log\log(3o)\ll \theta^{-1}o^{\theta/2}$，再乘 $(o/\exp(q^6/2))^{\theta/2}$。所得欧拉乘积 $\prod_{p\le q}(1-p^{-1+\theta})^{-2}\le(\log q)^{O(1)}$，故这部分可忽略。这证明了 (7)。

## 3. 筛选后的质量

沿用 [BeyondPrefix.md](BeyondPrefix.md) 第 3 至 8 节的分配。只处理 $p\le Z$，放入附加表的也只是真正命中的类。初始按均匀概率测度，$q\le R_0$ 一起处理，后续逐个引入素数幂坐标。下文检查固定 $y$ 对证明的影响。先让 $y$ 足够大，再取充分大的 $X$。

* 初始质量仍按原文 (5) 从 (4) 扣除 $y<p\le J$、阶仅含 $\le R_0$ 素因数的命中。按本页 (5) 消去 $D_*$ 后，这个损失 $\ll(\mathcal M_0/\log y)\log\log y/\log y$。附加表的损失按原估计为 $\ll\mathcal M_0\exp(-c'\sqrt{\log y\log\log y})$。
* 使用相同阈值 $\delta_q=q^{-1/20}$。附加类引起的二次矩损失合计 $\ll\mathcal M_0 R_0^{-1/2}$。对 $p\le J,\ g_p=1$ 的另一部分，原证明使用的 $S_q^*$ 现在由 (7) 界住。由 (5)，这部分损失至多
$$
 \ll \mathcal M_0\sum_{q>R_0} q^{1/10}(\log q)^2/q^2.
$$
以上全部损失可小于 (4) 右边带常数下界的一半。
* 后续单独删除的每个类仍至多损失 $W(k_p)/k_p$。原第 4 节按权选约数时只需 $R_0^{-1/20}$ 小于依赖固定指数 $0.76$ 的常数。第 5 节对有限个特殊素数的估计仍适用。原 (10) 的误差只需 $W(k)\le\tau(k)=X^{o(1)}$。
* 原 (11) 对固定 $y$ 无法给出所需的小量，以下保留 $W$ 到第 7 节的每一类再估计。

逐一说明最后一点。

**原第 7.1 节。** 对中心段 $p=1+gvt$ 有 $t\mid I_p$，故 $k_p\mid v$。因此将 $1/v$ 换成 $W(v)/v$。所用窗口的上、下端点之比为 $O(L^{200})$，由 (6) 仍有 $\sum W(v)/v\ll u$。原 (12) 不变。对其余例外集 $\mathcal E$，在原 (13) 之后用 $W(k_p)\le\tau(p-1)$，需要控制
$$
 u^{O(1)}\sum_{p\in\mathcal E}\frac{\tau(p-1)^2}p
 \ll u^{O(1)} L^{-45}
           \left(\sum_{n\le Z}\frac{\tau(n)^4}n\right)^{1/2}
 \ll u^{O(1)}L^{-37}.
$$
用了 $\tau(n)^4\le\tau_{16}(n)$，可在素数幂上逐一验证。$\tau_j(n)$ 表示 $j$ 个正整数相乘等于 $n$ 的有序组数。

**原第 7.2 节。** 将 $Z_{\rho,p}$ 乘 $W(k_p)$。在对角线上，$k_p\ge L^{100}$ 给 $W(k_p)/k_p\ll L^{-95}$。对非对角线仍有
$$
 \sum_{p\le Z,\ g\mid o_p}\frac{W(o_p/g)}p\ll\frac u{\varphi(g)}\quad(g\mid R) . \tag{8}
$$
这由 $d\mid o_p/g\Rightarrow gd\mid p-1$、原文 (8) 和 (6) 得到。故主项仍是 $O(u^2/g)$，带 $\sqrt{pp'}$ 的误差仍是 $O(L^{401}u^2J/T_0)$。对角线的处理是先设 $M=\mathbf E_r\max_\rho Z_\rho$，得到 $M^2\le O(L^{-95})M$ 加上这两个非对角线界，足以推出 $M\ll L^{-90}$。

**原第 7.3 节。** $k_p\mid a$，故用 $W(a)$ 代替权重。原 (14) 只需把 $\sum_{a\le L^{300}}1/a$ 换成 $\sum_{a\le L^{300}} W(a)/a\ll u$。

原第 8 节的单独删除估计本来就保留了 $W$，它只需要 (6) 及 $W\le\tau$。这样做完全部筛选，对每个 $l$ 得到完整周期上的非负测度 $\mu_l$，仅支持在避开了所有 $p\le Z$ 的下标上。将整体删去的前缀取零测度。有
$$
 \|\mu_l\|\le1,\qquad \sum_{\mathcal C}\|\mu_l\|\gg\mathcal M_0 . \tag{9}
$$
此处已将 $y$ 固定，所以隐常数可以依赖它。

## 4. 密度可能放大多少

对某个前缀，只把**逐个引入坐标时**处理的命中类放入 $\mathcal T_l$，不包括初始条件和最后单独删除的类。令
$$
 S_l=\sum_{p\in\mathcal T_l}\frac{W(k_p)}{k_p}.
$$
在存活下标 $t$ 的路径上记 $b_q(t)$ 为引入 $q$ 时实际被禁止的比例。重叠处只计一次，必有 $b_q\le q^{-1/20}\le 1/2$。在每一步上只有放弃质量或在剩下的坐标值间均摊质量两种操作。相对于原均匀测度 $\nu_l$，有
$$
 \log\frac{d\mu_l}{d\nu_l}(t)\le 2\sum_{q>R_0} b_q(t),\qquad
 \int\sum_{q>R_0} b_q(t)\,d\mu_l(t)\le S_l. \tag{10}
$$
第一式用 $-\log(1-b_q)\le2b_q$。第二式对每个类分别作上界。若 $q^a\parallel k_p$ 为最后判定的素坐标，则先前的类质量不超过 $W(k_p/q^a)/(k_p/q^a)$，当前的禁止比例为 $1/q^a$，之后的总质量不会增加。

下面证明两条总量上界
$$
 \boxed{\quad \sum_{\mathcal C}S_l\ll\mathcal M_0 u,\qquad
         \sum_{\mathcal C}\Lambda_l\ll\mathcal M_0 L^{C_4} .\quad} \tag{11}
$$

### 4.1. $p\mid UV P$ 或者 $r\nmid o_p$

$p\mid UV P$ 的个数有固定上界，$W(n)/n,\tau(n)^4/n$ 都有绝对上界。对 $p\nmid UV P,\ r\nmid o_p$ 使用[原文第 6 节 (9)、(10)](BeyondPrefix.md)。其中的权重既可用 $W(k_p)$，也可用 $\tau(k_p)^4$，因为在有固定幂次节省的误差中二者都是 $X^{o(1)}$。主项对固定 $g\mid R$ 需要在 $p$ 上求和，使用 (8) 与 $g/\varphi(g)\ll1$ 得
$$
 \sum_{p\le Z,\ g\mid o_p}\frac{gW(o_p/g)}p\ll u .
$$
另有
$$
 \sum_{p\le Z,\ g\mid o_p}\frac{g\tau(o_p/g)^4}p
 \le\sum_{v\le Z}\frac{\tau(v)^4}v\ll L^{16},
$$
因为 $p=1+gv$。使用 (5) 加总，得到 (11) 在这部分的界。

### 4.2. $r\mid o_p$ 的第一条估计

排除上一节中的 $p\mid UV P$。如[原文第 8 节 (15)](BeyondPrefix.md)，写
$$
 p=1+ar,\qquad a=hIk\le X^{0.041},\qquad h=(o_p,R),\quad I=I_p,\quad k=k_p .
$$
在 $\mathcal T_l$ 中只需考虑 $k>\exp(u^3),\ I\le L^{100}$，因为 $p>J$ 且 $k\le X^{0.041}<p^{0.76}$，其余两类是在最后删除的。

取 $D=I/(I,2)$。使用[原文第 8.1 节 (16)](BeyondPrefix.md)的分裂条件与三个素数的上界筛，保留因子合并产生的损失。对固定 $U,V,h,I,k$，可能的 $p$ 的个数至多
$$
 \ll \frac{T_0}{I L^4}
 D_b\big(10aGUV(U+10)(a-2V)(a(U+10)-2UV)\big)+O(X^{0.6}). \tag{12}
$$
$a=2V$ 就是 $p=P$，已经排除。$a(U+10)=2UV$ 因 $2V<U$ 和 $(U,U+10)=1$ 不成立。上界中的乘积包含了三个一次式的系数、常数项和行列式可能涉及的全部素数，也吸收 $a/\varphi(a)$。现在 $a$ 可能大于 $\exp(O(u^{10}))$，但 $aT_0\ll X^{1.041}$。合成域中指定的单元素共轭类仍给 $O(X^{0.521}L)$ 的误差，且根判别式的对数仍是 $O(L)$。所以累加 $O(X^{0.02})$ 个筛项后误差仍可取 $O(X^{0.6})$。

在 $K_0<k\le2K_0,\ K_0\ge\exp(u^3)/2$，将 (12) 的局部乘积上界写成
$$
 \ll D_b(I)D_b(U+10)
 \prod_{\substack{q\mid k(hIk-2V)(hIk(U+10)-2UV)\\q\nmid 2UV}}(1+b/q).
 \tag{13}
$$
用到了 $h\mid R$、$UV$ 及 $R$ 的大素因数条件。最后一个乘积记为 $D'(k)$，略过零点。有
$$
 \sum_k W(k)D'(k)\ll K_0 . \tag{14}
$$
确实，由 (6) 和 Cauchy 不等式只需估计 $D'(k)^2$ 的均值。用 $1+b'/q$ 放大平方后的各因子并展开。取平方自由约数 $d$ 时，以展开系数正比的概率抽取它。令 $v=k(hIk-2V)(hIk(U+10)-2UV)$，则
$$
 \mathbf E\log d\ll\sum_{q\mid v}\log q/q
 \ll\log\log(3|v|)\ll\log(u^{10}+\log K_0)=o(\log K_0).
$$
第二个界可在 $\log(3|v|)$ 分段，用 Mertens 估计及 $\sum_{q\mid v}\log q\le\log|v|$。因此只保留 $d\le\sqrt{K_0}$ 至少留下半数权重。在 $q\nmid2UV$ 下，多项式 $v$ 模 $q$ 至多有 3 个根，两条含 $k$ 的线性式都不可能恒为零。故
$$
 \sum_k D'(k)^2\ll K_0
 \sum_{d\ {\rm squarefree}}\frac{(3b')^{\omega(d)}}{d^2}\ll K_0.
$$
这证明 (14)。

现在 (12) 乘 $W(k)/k$ 后对 $k$ 求和，按 (13)、(14) 只需付 $O(L)$ 倍，再付 $D_b(I)D_b(U+10)$。由欧拉乘积或展开有 $\sum_{I\le L^{100}}D_b(I)/I\ll u$。又 $\tau(R)=O(1)$，用 (5) 即得 (11) 第一式。所有误差项合计至多 $X^{0.6+0.041+o(1)}$，因为 $U,V$ 及每个 $a$ 的分解各只有 $X^{o(1)}$ 种可能。

### 4.3. $r\mid o_p$ 的第二条估计

对 $\Lambda_l$ 要容许所有 $I,k$。只要求在 $\mathbb Q(\zeta_a,10^{1/D})$ 完全分裂，不再加三个一次式的筛选。由原文该域的次数下界，数目至多
$$
 \ll\frac{T_0 u}{I L}+O(X^{0.521}L),
$$
因为 $a/\varphi(a)\ll u$。乘以 $\tau(k)^4/k$，再用
$\sum_{I\le X^{0.041}}1/I\ll L$ 和 $\sum_{k\le X^{0.041}}\tau(k)^4/k\ll L^{16}$。与前面一样，误差项的总数 $\le X^{0.041+o(1)}$。由此得到 (11) 的第二式。

## 5. 由质量回到均匀密度

由 (9) 和 $|\mathcal C|\ll\mathcal M_0$，有 $\gg\mathcal M_0$ 个前缀的 $\|\mu_l\|$ 至少为一个固定常数 $\gamma>0$。再用 (11) 排除 $S_l>C_5u$ 或 $\Lambda_l>C_5 L^{C_4}$ 的前缀，取 $C_5$ 为足够大的固定常数，仍有 $\gg\mathcal M_0$ 个。对其一使用 (10)，在
$$
 \sum_q b_q(t)\le 2 C_5u/\gamma
$$
的下标上，至少保留 $\gamma/2$ 的质量。这些下标相对于原均匀测度的密度放大倍数至多为 $\exp(4C_5u/\gamma)$。因而
$$
 \delta_l\ge (\gamma/2)\exp(-4C_5u/\gamma).
$$
这就证明了 (3)。

最后，把真正命中的各个素数对应的类代入[有限区间引理 (1)](WeightedSieve.md#1-结论)，得到所述任意区间内的比例。取 $T=\lceil X^{C_1u}\rceil$，使用 $T\le t<2T$。因为 $rR=X^{1+o(1)}$，有 $X\le d\le X^{Cu}$。由前缀大小条件，$Q_d$ 恰有 $d$ 位并超过 $m$，从而 (1) 成立。
