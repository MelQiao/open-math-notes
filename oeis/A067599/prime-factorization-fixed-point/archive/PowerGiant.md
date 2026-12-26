# 在前缀的固定次幂以内找到合格位数

这是对[有限位数上界](FiniteGiant.md)的进一步推导。采用相同的外部输入，包括 Hughes 的固定精度素数比较、相关广义黎曼假设及[大于前缀的筛选](BeyondPrefix.md)中列出的估计。以下是条件性的纸面证明。

**结论。** 存在绝对常数 $C$。设 $N\equiv 12\bmod272$ 充分大，$X=10^N$。至少有 $X(\log X)^{-3-o(1)}$ 个
$$
 m=3^9 l,\qquad 0.3X<l\le0.6X,\qquad l\ \text{为素数},
$$
各自有一个 $d$ 满足
$$
 \boxed{\quad X\le d\le X^C,\qquad Q_d=\frac{a(m)10^{d+1}+1}{m-10}
 \text{ 是 }d\text{ 位整数},\qquad P^-(Q_d)>X^{1.04}.\quad} \tag{1}
$$
更强地，存在绝对常数 $C'$，使这些前缀的可行位数数列中任意连续 $\lceil X^{C'}\rceil$ 项都至少有一项避开全部不超过 $X^{1.04}$ 的素数。前一页在更长区间内给出通过比例，这里只保证存在。

由 (1)，有 $P^-(Q_d)>\max(m,d^{1.04/C})$。这个下界超过前缀，仍远小于判素时的 $\sqrt{Q_d}$。若得到一个素数商，则可解原题。

## 1. 筛选后需要检验的量

使用[前一页第 1 至 3 节](FiniteGiant.md)的前缀、参数及分类。简记
$$
 \begin{gathered}
 G=19683,\quad x=0.3X,\quad L=\log x,\quad u=\log L,\qquad
 Z=X^{1.04},\quad L_Z=\log Z,\quad J=X^{1/4},\\
 B=m-10=UP,\quad P=2Vr+1,\quad R=V\prod_{i\le K}(p_i-1)/2,\quad
 GA=H+10B,\quad A=a(m),\\
 T_0=X/(UV),\qquad \mathcal M_0=X/(L^3u^{10K}).
 \end{gathered}
$$
$P,r$ 是素数，$\tau(R)=O(1)$，$U,V,R\le\exp(O(u^{10}))$，这些小参数的素因数都大于 $\exp(cu^{10})$。$U,V,R$ 与 $X$ 的比较均是渐近的，常数可依赖前缀构造中已经固定的参数。

固定一个前缀，$7\le p\le Z$ 若整除过可行位数数列上的商，则对应一条模 $k_p\le Z$ 的禁类，记为命中。$p\nmid B$ 时记
$$
 o_p=\operatorname{ord}_p(100),\quad I_p=(p-1)/o_p,\quad
 g_p=(o_p,rR),\quad k_p=o_p/g_p .
$$
按照[平方根权重第 1 节](EnergySieve.md#1-允许使用的权重)给质量分配设置上限。只保留前一页没有整体删除的前缀。由于这一做法保留了原有的全部质量，仍有
$$
 \sum_{l\in\mathcal C}\mathbf E\mu_l\gg\mathcal M_0,\qquad
 |\mathcal C|\ll\mathcal M_0,\qquad \mathbf E\mu_l\le1 . \tag{2}
$$
这里将 $\mathcal C$ 缩小为上述保留的集合，$W(n)$ 仍用前一页的 $\prod_{q\mid n,\ q>R_0}(1-q^{-1/20})^{-1}$。

取 $v\in\mathbb R$，写
$$
 F_v(n)=W(n)\prod_{q^a\parallel n}
       (1+4a\min(1,|v|\log q/L_Z))^2,\qquad
 \mathcal B_v(l)=\sum_{p\ {\rm 命中}}\frac{F_v(k_p)\log k_p}{k_p L_Z}.
$$
我们证明，对一个固定的 $c_1$ 一致有
$$
 \boxed{\qquad\sum_{l\in\mathcal C}\mathcal B_v(l)\ll\mathcal M_0(2+|v|)^{c_1}.\qquad} \tag{3}
$$
这里及以下允许把 $c_1$ 放大有限次。

## 2. 一个带权的等差数列估计

$F_v$ 是积性函数，在整除关系下单调，且
$$
 F_v(ab)\le F_v(a)F_v(b),\qquad F_v(n)\le\tau(n)^6 .
$$
前一条逐个素因数比较，后一条用 $(1+4a)^2\le(1+a)^5$ 和 $W\le\tau$。对每个固定正整数 $j$，写 $F_v(n)^j=\sum_{d\mid n}\lambda_{v,j}(d)$。它有非负的积性展开系数。于是
$$
 \sum_{P^+(d)\le Z}\frac{\lambda_{v,j}(d)}{\varphi(d)}
 \ll_j (2+|v|)^{c_j}. \tag{4}
$$
这里 $c_j$ 可以是任一足够大的、只依赖 $j$ 的常数。事实上，一次素数项
$\lambda_{v,j}(q)\ll_j q^{-1/20}+\min(1,|v|\log q/L_Z)$。其余素数幂项用 $\tau^{6j}$ 界住后在欧拉乘积中给出一致有界的因子。对一次项使用
$$
 \sum_{q\le Z}\frac{\min(1,|v|\log q/L_Z)}q\ll 1+\log(2+|v|).
$$
在 $Z^{1/\max(1,|v|)}$ 处分段，先用 $\sum_{q\le t}\log q/q\ll\log(2t)$，再用素数倒数和。若分点小于 2，直接用全部素数倒数和。由 (4)，对 $1\le Y\le Z$，
$$
 \sum_{n\le Y} F_v(n)^j\ll_j Y(2+|v|)^{c_j}. \tag{5}
$$

**带权估计。** 设 $g$ 是任意满足 $g/\varphi(g)\ll1$ 的正整数。则
$$
 \sum_{\substack{n\ge1\\1+gn\le Z\ {\rm 为素数}}}
        \frac{F_v(n)\log n}{n}\ll L_Z(2+|v|)^{c_1}. \tag{6}
$$
为证此式，先看充分大的 $Y$ 和 $Y<n\le2Y$。有
$$
 F_v(n)\ll\sum_{\substack{d\mid n\\d\le\sqrt Y}}\lambda_{v,8}(d). \tag{7}
$$
先把大于 $\sqrt Y$ 的素因数单独拿出，包括重复次数在内至多两个，它们的贡献有绝对上界。将其余素因数依次乘入一组，下一次乘入会超过 $\sqrt Y$ 时另开一组。任意两个相邻的完整组之积超过 $\sqrt Y$，故总组数至多 8。各组数值 $n_j$ 都不超过 $\sqrt Y$。由 $F_v(ab)\le F_v(a)F_v(b)$，上界是常数乘 $\max_j F_v(n_j)^8$，而这又不超过 (7) 的约数和。没有组时用 $d=1$ 即可。

对于每个 $d$，素数 $1+gn$ 必在模 $gd$ 的类 1 中。因为 $d\le\sqrt Y$，用 Brun–Titchmarsh 得到至多
$$
 \ll gY/(\varphi(gd)\log Y)\ll Y/(\varphi(d)\log Y)
$$
个。用 (4)、(7)，再乘 $\log(2Y)/Y$，合计 $O(L_Z)$ 个二倍区间即得 (6)。小的 $Y$ 可以直接估计。

## 3. 大素数 $r$ 不整除阶时

$p\mid UV P$ 的命中类只有有界个，$F_v(k)\log k/k$ 有绝对上界，可以先取出。

若 $p\nmid UV P$ 且 $r\nmid o_p$，则 $g_p=(o_p,R)=g$。固定 $U,V$，这样的 $g$ 只有 $O(1)$ 种，且 $g/\varphi(g)\ll1$。如[前一页第 4.1 节](FiniteGiant.md)使用 [BeyondPrefix.md 第 6 节](BeyondPrefix.md) 的 (9)、(10)，以 $F_v(k_p)\log k_p/L_Z$ 代替其中的权重。原误差具有固定幂次的节省，只需该权重 $\le\tau(k_p)^6\le X^{o(1)}$。主项对每个固定 $g$ 至多为
$$
 \ll \frac{T_0 D_b(U+10)}{L^3}
   \sum_{\substack{p\le Z\\g\mid o_p}}
       \frac gp\,F_v(o_p/g)\frac{\log(o_p/g)}{L_Z}.
$$
这里 $D_b(n)=\prod_{q\mid n}(1+b/q)$，$b$ 为充分大的绝对常数。写成 $p=1+gn$，利用 $o_p/g\mid n$，由 (6) 即知求和部分 $\ll(2+|v|)^{c_1}$。最后用[前一页 (5)](FiniteGiant.md#21-合并的同余类对总量的影响)的
$$
 \sum_{U,V}\frac{D_b(U+10)}{UV}\ll u^{-10K} \tag{8}
$$
得这部分满足 (3)。

## 4. 大素数 $r$ 整除阶时

这是从 $X^{C\log\log X}$ 改为固定次幂时必须加强的一处。前一页的分裂素数估计在求和时出现 $\sum 1/I$。下面同时使用两种幂剩余，但第二种只取奇数次幂。这样便于在同一步筛掉三个一次式的合数值。

### 4.1. 用奇数次根保持同余类计数

仍排除 $p\mid UV P$。设
$$
 h=(o_p,R),\quad I=I_p,\quad k=k_p,\qquad
 p=1+ar,\quad a=hIk\le X^{0.041},\quad
 D=I/(I,2),\quad D_0=I/2^{v_2(I)}.
$$
命中时 10 与 $-A$ 都是模 $p$ 的 $D$ 次幂，$D_0\mid D$。又由 $r\equiv-1/a\bmod p$，有
$$
 A\equiv A_a=\frac{a(H+10U)-20UV}{aG}\bmod p .
$$
这两条检验可参看 [GiantCoefficient.lean](GiantCoefficient.lean)。称 $a$ 为普通情形，若有素数 $q\nmid10GUV$ 使 $q\parallel a$，此时 $v_q(A_a)=-1$。其余称为例外。

置
$$
 K=\mathbb Q(\zeta_a,10^{1/D}),\quad
 F=K((-A_a)^{1/D_0})\quad\text{在普通情形},\qquad
 F=K\quad\text{在例外情形}.
$$
两域都是 $\mathbb Q$ 上的 Galois 扩张，因为 $D,D_0\mid a$。在普通情形下
$$
 [F:\mathbb Q]\gg\varphi(a) I D_0,\tag{9}
$$
在例外情形下至少有 $\gg\varphi(a) I$。

给出 (9) 的细节。令 $K_0=\mathbb Q(\zeta_a)$，用 $10^{1/D},(-A_a)^{1/D_0}$ 上的乘数将 $\operatorname{Gal}(F/K_0)$ 嵌入 $\mu_D\times\mu_{D_0}$。乘数群的像的指数等于使
$$
 z=10^{i/D}(-A_a)^{j/D_0}\in K_0
$$
的指数对 $(i\bmod D,j\bmod D_0)$ 个数，这是有限交换群的特征正交关系。因 $K_0$ 交换，$z\bar z$ 的所有共轭均为正实数，且有同一个 $D$ 次方，故 $z\bar z\in\mathbb Q$。取 $q$ 处赋值，得到 $D_0\mid2j$，也就是 $j\equiv0\bmod D_0$。再取 2 处赋值，得到 $D\mid2i$。这样的对至多两个，故得 (9)。只用第一个根可得例外情形的界。

**加入筛模数。** 若 $(d,10a)=1$，则
$$
 F\cap\mathbb Q(\zeta_d)=\mathbb Q. \tag{10}
$$
首先 $K$ 只在整除 $10a$ 的有限素数处可能分歧，因而 $K\cap\mathbb Q(\zeta_d)=\mathbb Q$，用的是各处不分歧的数域由 Minkowski 下界只能是有理数域。其次，在普通情形下，$\operatorname{Gal}(F/K)$ 是阶整除 $D_0$ 的循环群。复共轭在该群上的共轭作用是取逆，因为它把每个单位根取逆，且可将加入的奇数次根选为实数。因此每个元素的平方都是 $\operatorname{Gal}(F/\mathbb Q)$ 中的交换子或其逆。该子群的阶为奇数，故整个子群都在交换子群内。$F$ 中任一在 $\mathbb Q$ 上为阿贝尔扩张的中间域都包含在 $K$ 中。对交域应用这一点即可。特别是 (10) 无需从筛中删去 $A_a$ 的分子所含的大批素数。

### 4.2. 对另外三个素数作上界筛

固定 $U,V,h,I,k$。命中素数 $p$ 完全分裂于 $F$。重用[前一页的 (12)](FiniteGiant.md)，写
$$
 V_a=10aGUV(U+10)(a-2V)(a(U+10)-2UV),\qquad
 D_*=\begin{cases}D_0&\text{普通情形},\\1&\text{例外情形}.\end{cases}
$$
$V_a\ne0$，因为 $p\ne P$，且 $2V<U$、$(U,U+10)=1$。要求 $r,P,l$ 为素数后，$p$ 的数目至多
$$
 \ll \frac{T_0 D_b(V_a)}{L^4 I D_*}+O(X^{0.6}). \tag{11}
$$
为明确所用的输入，$p$ 的区间尺度为 $aT_0\ll X^{1.041}$。在分组上界筛的模数 $d\le X^{0.01},\ (d,10aG)=1$ 处，用 (10) 得知指定单位类和在 $F$ 完全分裂给出一个单元素共轭类，主项因子为 $1/(\varphi(d)[F:\mathbb Q])$。根判别式对数为 $O(L)$，因扩张次数至多 $d a^3$，分歧素数来自 $10adG$ 和 $A_a$ 的分子，这些数的对数为 $O(L)$。这里可用 Galois 扩张的判别式界
$\log|\Delta|/[F':\mathbb Q]\le \log[F':\mathbb Q]+\sum_{q\ {\rm 分歧}}\log q$
于合成域 $F'$。于是原来使用的[有效 Chebotarev 估计](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/25D6EF9E08627D9EC8BE29188F4B84D8/S0008414X00025438a.pdf/div-class-title-the-square-sieve-and-the-lang-trotter-conjecture-div.pdf#page=7)每项误差 $O(X^{0.521}L)$，共 $O(X^{0.02})$ 项。对 $q\nmid V_a$ 的筛素数，三个一次式给三个不同的非零禁类。因子 $D_b(V_a)$ 同时容纳被跳过的素数和 $a/\varphi(a)$ 的损失，得 (11)。

### 4.3. 求和

在本节的上界中把 $\log k/L_Z$ 放宽为 1。乘 (11) 以 $F_v(k)/k$，所有误差项总和 $\le X^{0.641+o(1)}$。因为 $U,V$ 的选法共有 $X^{o(1)}$ 种，对每个 $a\le X^{0.041}$ 至多 $\tau(a)^2$ 种分解，而且 $F_v(k)\le\tau(k)^6$。

对例外情形用 $D_b(V_a)\ll u^{O(1)}$。令 $S$ 是 $10GUVR$ 的素因数集合，大小有绝对上界。$n=Ik$ 在 $S$ 外的素因数指数都至少为 2，故
$$
 \sum_{\rm 例外}\frac{F_v(k)}{I k}
 \le\sum_{\substack{n\ge1\\q\notin S\Rightarrow v_q(n)\ne1}}
       \frac{\tau(n)^7}n\ll1
$$
对固定的 $h$ 一致成立。欧拉乘积在 $S$ 外每个因子为 $1+O(q^{-2})$，$S$ 内每个都有绝对上界。因此总主项 $\ll\mathcal M_0 u^{O(1)}/L$。

对普通情形，关键是收敛级数
$$
 \sum_{I\ge1}\frac{D_b(I)}{I D_0}\ll_b1. \tag{12}
$$
将 $I$ 写成 $2^j t$，$t$ 为奇数，分母就是 $2^j t^2$。对 $k\le\exp(\sqrt L)$ 仍用 $D_b(V_a)\ll u^{O(1)}$，由 (5) 有 $\sum F_v(k)/k\ll\sqrt L(2+|v|)^{c_1}$，足以吸收该损失。

对于更大的 $k$，每个二倍区间 $Y<k\le2Y$ 都有
$$
 \sum_k D_b(V_a) F_v(k)
 \ll Y(2+|v|)^{c_1}D_b(I)D_b(U+10). \tag{13}
$$
确实，按[前一页 (13)、(14)](FiniteGiant.md)只需处理
$$
 V'=k(hIk-2V)(hIk(U+10)-2UV)
$$
在 $q\nmid 2UV$ 处的局部乘积。它的二次矩有一致上界。原证明截去 $d>\sqrt Y$ 的约数时用到 $\log\log(3|V'|)=o(\log Y)$，现在左边至多 $O(u)$，而 $\log Y\ge\sqrt L-\log2$，故仍然成立。另一个因子的二次矩用 (5)，Cauchy 不等式即给 (13)。

每个区间再除以 $Y$，合计 $O(L)$ 个区间。由 (12)、(8) 和 $\tau(R)=O(1)$ 可知本节所有主项之和 $\ll\mathcal M_0(2+|v|)^{c_1}$。这完成了 (3)。

## 5. 回到位数

对 (3) 令 $v=0$，另一次乘 $|\widehat\phi(v)|v^2$ 积分。因 $\phi$ 固定且光滑紧支撑，得
$$
 \sum_{l\in\mathcal C}\left(\mathcal B_0(l)+
  \int|\widehat\phi(v)|v^2\mathcal B_v(l)\,dv\right)\ll\mathcal M_0 .
$$
由 (2) 至少有 $\gg\mathcal M_0$ 个前缀同时满足[短区间定理 (3)](EnergySieve.md#2-短区间定理)，其中 $\gamma,C_0$ 可以统一选定。每个前缀有至多 $Z$ 个禁类。故在下标的任意连续 $\lceil X^{C'}\rceil$ 项中都有通过点。取 $j_0$ 为模 $rR$ 的最小非负代表，在
$$
 d+1=e+2(j_0+rR t),\quad
 \lceil X^{C'}\rceil\le t<2\lceil X^{C'}\rceil
$$
中使用这条结论，允许放大 $C'$ 使它至少为 1。因 $rR=X^{1+o(1)}$，有 $X\le d\le X^{C'+2}$。这给出 (1)。
