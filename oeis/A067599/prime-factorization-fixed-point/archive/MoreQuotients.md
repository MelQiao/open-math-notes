# 同一位数的不同整数商可以平均增多，即使先筛掉对数幂以内的素数

令 $A=a(m), B=m-10,\ Q_d(m)=(A10^{d+1}+1)/B$。固定点需要一个素数商超过 $m$ 的每个素因数。本页得到关于**整数商**的条件结论。

对 $d\ge2$ 计不同的 $d$ 位正整数 $Q_d(m)$，要求
$$
 10A<B\le100A,\qquad m_0\le m\le d^{1/3},
 \qquad P^-(Q_d(m))>(\log m)^a .
$$
令个数为 $C_a(d)$，其中 $P^-$ 是最小素因数，$m_0\ge 11$ 任意固定。在下列假设下，可取 $a=5\cdot10^{-17}$，使
$$
 \boxed{\quad
 \frac1T\sum_{T<d\le 2T} C_a(d)\ \ge\
   (\log\log T)^{\delta-o(1)},\qquad
 \delta=\frac9{100\log10}=0.0390865\ldots .\quad} \tag{1}
$$
和[固定 $3^9$ 的计数](Divergence.md)相比，筛选上限由任意固定次的双对数增至一个固定正次的对数，平均数从四重对数的下界提高到双对数的正幂。$a$ 极小，以上比较只涉及渐近量级。这里没有保证每个位数有候选，也没有给出素数商。最后一层合数完全可能没有这么小的素因数。

**依赖。** 取[平移比较 (F)](FineShift.md)为解析输入。该页根据 [Hughes 的预印本](https://arxiv.org/pdf/2612.15815#page=19)推导参数一致性，原文没有直接陈述 (F)。还假设下文所用数域的 Dedekind ζ 函数和狄利克雷 $L$ 函数满足 GRH。使用[有效 Chebotarev 定理，Theorem 2.3](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/25D6EF9E08627D9EC8BE29188F4B84D8/S0008414X00025438a.pdf/div-class-title-the-square-sieve-and-the-lang-trotter-conjecture-div.pdf#page=7)、[Hooley 估计的推导](PrimitiveCount.md#1-用到的两个外部结果)和[小因子构造](SmallRoots.md)中的 Weil 界。以下为纸面证明。Lean 核验了所引的有限恒等式和不等式，未验证解析估计及 (1)。

## 1. 先把不同的贡献分开

沿用[小因子构造](SmallRoots.md)的全部记号。给 $n<N\le2n$，设
$$
 X=10^N,\quad x=3X/10,\quad L=\log X,\quad u=\log L,\quad
 W=L^\alpha,\quad \alpha=10^{-16},\quad \beta=\alpha/1000 .
$$
已选 $F,k,N$ 及 $z\in\mathcal Z$，令 $G=Fz,\ m=Gl$，其中 $x<l\le2x$ 要求为素数。$G\le W^{1/20}$，$GA=10B+H$，$H$ 与 $l$ 无关，$H\equiv7\bmod49$ 且为奇数。对 $d+1\equiv j\bmod S$，已有 $M(z,j)$ 个不同的 $D$ 满足
$$
 D\mid H10^j+G,\quad D\le L^\beta,\quad D\text{ 无平方因子},\quad
 p\mid D\Rightarrow 7<p<W,\ p\nmid G .
$$
要让 $B=D U P$，其中 $U$ 为比 $W$ 大得多的若干素数之积，$P$ 为唯一的大于 $\sqrt X$ 的素因数。令
$$
 \xi=10^{-4},\quad Z_0=\exp(u(\log u)^2),\quad
 \mathcal R=\{p\text{ 素数}:Z_0<p\le X^\xi\},
 \quad V=W^{500\log u},\quad V_*=W^{500u}.
$$
取 $U$ 为 $\mathcal R$ 中不同素数的乘积。允许空积。整个 $S=\prod_{r\le W}r^{\lfloor\log V_*/\log r\rfloor}$ 只用来指定余数，所有以 $p,r$ 为素数的和或积均不包括合数。

对 $p\in\mathcal R$ 或 $p>\sqrt X$，写 $p-1=s(p)t(p)$，$s(p)$ 是只含 $\le W$ 素因数的部分。定义
$$
 Y=-G/H,\quad Y_j=Y10^{-j},\quad I_p=(p-1)/\operatorname{ord}_p 10,\qquad
 f_j(p)=s(p)\mathbf1_{s(p)\le V_p,\ p\nmid H,\ Y_j\in(\mathbb F_p^\times)^{s(p)}},
 \quad g_j(p)= f_j(p)\mathbf1_{P^+(I_p)\le W}.
$$
这里 $V_p=V$ 或 $V_*$，分别对应两个范围。为免与 $10^k$ 的尺度混淆，本页用 $Y$ 专指这个有理数。$P^+(1)=1$，在平方自由数上按乘法延拓两个权重。

假设 $g_j(UP)>0$ 且对 $p\mid UP$ 的 $t(p)$ 两两互素。[局部群计算和中国剩余定理](Divergence.md#2-把位数的冲突变成一个权重)给出，在指定的 $j$ 下，$Q_d$ 为整数的相对密度
$$
 \frac{g_j(UP)}{\varphi(UP)}
 \ \ge\ \frac{D g_j(UP)}B . \tag{2}
$$
因为 $D$ 的整除已经确定，故没有再付一次 $1/D$。这些位数在全体整数中为模 $S\prod_{p\mid UP}t(p)$ 的一个类。见 [CompositePhase.lean](CompositePhase.lean) 和 [CompositeCRT.lean](CompositeCRT.lean)。

## 2. 两个素数区间的权重估计

先记录需要的一致性。采用[固定前缀推导第 3 节](Divergence.md#3-权重在素数上的均值)的根数权。其群平均等于 1，在任何分圆商上，相应的单位类均匀分布，或在二次域 $\mathbb Q(\sqrt{Y_j})$ 的特征核中均匀分布。这里仍有 $v_7(Y_j)=-1$，所以不可约性、分圆域上扩张次数至少 $s/2$、以及每个单位类的权重至多均匀权重的两倍，都原样成立。$v_2(Y)=0$ 将用于两个根的域。

对 $Z\ge Z_0$，$[Z,Z']\subseteq[Z,2Z]$ 在第一个素数范围中，一致地有
$$
 \sum_{Z<p\le Z'} f_j(p)
  =\operatorname{Li}(Z')-\operatorname{Li}(Z)+O((Z/\log Z)u^{-80}),\qquad
 \sum_{Z<p\le Z'} f_j(p)\log s(p)
 \le (5\log W)(\operatorname{Li}(Z')-\operatorname{Li}(Z))
        +O((Z/\log Z)u^{-70}). \tag{3}
$$
区间碰到 $Z_0$ 时只对大于它的部分应用该式。第二个范围用 $V_*$，无额外条件时同样成立。

核对 (3) 和后面附加同余条件的数值范围如下。

* 在精确的群模型中，$s(p)$ 的截断与素数和相对应。按[原来的截断证明](Divergence.md#3-权重在素数上的均值)，丢掉的质量至多 $4\sum_{s>V_p,\,P^+(s)\le W}1/\varphi(s)$。用 $1/\log W$ 作 Rankin 指数，这至多为 $O((\log W)^2 V_p^{-1/\log W})$。欧拉乘积的对数至多 $\sum_{r\le W}1/r+O(1)$，由 $r^{1/\log W}-1\ll \log r/\log W$ 可知。第二个范围的损失小于 $L^{-400}$。群中保留的 $\log s(p)$ 矩至多 $2\sum_{r\le W}\sum_{v\ge1}\log r/\varphi(r^v)\le (2+o(1))\log W$，因为分圆投影的质量有上述两倍界。
* 对 $s(p)=s$ 的精确赋值，要求在 $\mathbb Q(\zeta_s,Y_j^{1/s})$ 中全分裂，再排除 $p\equiv1\bmod sr$ 对每个 $r\le W$ 的事件。用相邻的奇偶两阶 Bonferroni，阶数在第一个范围取 $100\log u$ 附近，在第二个取 $100u$ 附近。群误差由 $\sum_{P^+(s)\le W}2/\varphi(s)$ 乘 $(\sum_{r\le W}1/(r-1))^h/h!$ 控制，比 $u$ 的任意固定负幂都小。第二个范围比 $L$ 的任意固定负幂都小。乘 $\log V_p$ 后也成立。
* 第一个范围的项数、次数和单项权重至多 $\exp(O(u\log u))=Z_0^{o(1)}$。第二个范围即使加上 $O(u)$ 个模数不超过 $w=L^{200\cdot10^{-9}u}$ 的局部条件，仍至多 $\exp(O(u^3))=X^{o(1)}$。$j$ 可先按根次数约化，域不变。归一化的对数判别式为 $O(L+u^3)$，因为只可能在 $10GH$ 及上述小模数的素因数处分歧。于是有效 Chebotarev 误差总计分别至多 $Z^{1/2} Z_0^{o(1)}L$ 和 $Z^{1/2}X^{o(1)}$，排除 $p\mid H$ 同样可以吸收。这里有限群模型中可以使用巨大的分圆域，实际应用定理只在截断展开的单项上进行。

还用到对 $r>W$ 为素数，$r\le V_p^5$ 时
$$
 \sum_{Z<p\le2Z,\ p\equiv1\bmod r} f_j(p)
 \ll \frac Z{\log Z}\frac{\log W}{r}. \tag{4}
$$
在各自范围内求和即可。直接去掉精确赋值的上限条件，对每个 $s\le V_p$ 要求在 $\mathbb Q(\zeta_{sr},Y_j^{1/s})$ 全分裂。加权主项比例至多 $\sum_s2/\varphi(sr)\ll\log W/r$，误差仍足够小。

## 3. 控制乘法阶不足的素数

在第 2 节两个范围的任一二倍区间，令 $v=\log Z$。有
$$
 \mathbf E_j\sum_{Z<p\le2Z}\big(f_j(p)-g_j(p)\big)
 \ll \frac Z{\log Z}\left(\frac{\log(2v)}{\sqrt v}+\frac1W\right). \tag{5}
$$
仍只在各自范围内求和。这里平均是对全部 $j\bmod S$，不带小因子权。

给定 $p\nmid H$，若 $s=s(p)\le V_p$，在 $\mathbb F_p^\times$ 模 $s$ 次幂的商群中令 $h=(s,I_p)$。则
$\mathbf E_j f_j(p)=h\mathbf1_{Y\in(\mathbb F_p^\times)^h}$。有贡献时 $p$ 在
$\mathbb Q(\zeta_h,10^{1/h},Y^{1/h})$ 中完全分裂，次数至少 $\varphi(h)h^2/4$。这是因为 $10^aY^b$ 在分圆域中为 $h$ 次幂时，实共轭论证及 2 和 7 的赋值分别给出 $h\mid2a, h\mid2b$，再用 Kummer 理论。

若有素数 $t>v$ 整除 $I_p$，按 $h\le\sqrt v$ 与其余两种情况分。第一种用[Hooley 界](PrimitiveCount.md#1-用到的两个外部结果)乘 $\sqrt v$。第二种用刚才的分裂条件，主项比例至多
$4\sum_{h>\sqrt v}1/(h\varphi(h))\ll\log(2v)/\sqrt v$。若 $W<t\le v$，将分圆域扩大到 $\mathbb Q(\zeta_{ht})$，并加入 $10^{1/t}$。前两个根生成的扩张在分圆域上的次数仍至少 $h^2/4$，且整除 $h^2$，另一个根的次数为 $t$，二者互素。加权主项比例至多
$$
 4\sum_h\frac1{h\varphi(h)}
 \sum_{t>W,\ t\ {\rm prime}}\frac1{t(t-1)}\ll1/W .
$$
所需 $h\le V_p$ 且 $t\le\log Z$ 的有效误差都在第 2 节的预算内，得到 (5)。

对 $\mathcal R$ 分段求和，(5) 给出
$$
 \mathbf E_j\sum_{p\in\mathcal R}(f_j(p)-g_j(p))/p
 \ll \frac{\log(2\log Z_0)}{\sqrt{\log Z_0}}+\frac uW
 \ll u^{-1/2}.
$$
舍去损失超过 $1/\log u$ 的 $j$，比例至多 $u^{-1/2+o(1)}$。称其余的为好 $j$。由 (3)、分部求和和 $\sum_{p>Z_0}V^2/p^2=o(1)$，对每个好 $j$，
$$
 \begin{split}
 \sum_{p\in\mathcal R}g_j(p)/p&=\log(\xi L/\log Z_0)+o(1),\\
 \mathcal M_j=\prod_{p\in\mathcal R}(1+g_j(p)/p)&\asymp L/\log Z_0,\\
 \sum_{p\in\mathcal R}g_j(p)\log p/p&\le2\xi L,\qquad
 \sum_{p\in\mathcal R}g_j(p)\log s(p)/p\le 6u\log W .
 \end{split} \tag{6}
$$
最后三条的上界对所有 $j$ 适用。以下写 $\mathcal M=L/\log Z_0$。

## 4. 选出中等大小的素因数

按 $g_j(U)/U$ 归一化抽取 $U$，各素数独立，入选概率为 $g_j(p)/(p+g_j(p))$。在 [比较 (F)](FineShift.md) 的各区间内只将 $s(p)\le W^{1000}$ 的素数算作可选标记。对好 $j$，每个区间的全部 $g_j(p)/p$ 和为 $\log2+o(1)$。利用 (3) 中的对数矩，大于这个截断的部分至多 $0.005\log2+o(1)$。因此有标记的概率大于 $0.4$，这些事件相互独立。区间数大于 $500K$，故有不少于 $K$ 个区间出现标记的概率趋于 1。

以下条件同时保留 $\gg\mathcal M$ 的权重，
$$
 U\le X^{1/5},\qquad \omega(U)\le10u,\qquad
 \prod_{p\mid U}s(p)\le W^{10^4u},\qquad
 \text{至少 }K\text{ 个区间出现标记}. \tag{7}
$$
前三者由 (6) 和 Markov 不等式，总损失比例至多 $10\xi+0.11+6/10^4$。后面还要排掉 $t(p)$ 之间的冲突，届时连同大素数一起处理。

在大素数的估计中，还需下列防止 $U$ 集中在某个区间的不等式。对所有 $j$ 和 $1\le R\le X$ 有
$$
 \sum_{R\le U\le2R,\ \omega(U)\le11u} \frac{g_j(U)}U\ll u. \tag{8}
$$
$U=1$ 单独计。其余拆出最大素因数 $p$，则 $\log p\ge\log R/(11u)$。固定余下的乘积，$p$ 在一个二倍区间中，由 (3) 该和至多 $O(1/\max(\log Z_0,\log R/(11u)))$。余下的乘积只用 $p'\le2R$，倒数加权和由 (3) 和欧拉乘积至多 $O(1+\log(2R)/\log Z_0)$。相乘即得 (8)。

## 5. 最后一个大素数的模型平均

固定 $G,j,D$，以及 $\omega(U)\le11u,\ U\le X^{0.21}$。令
$$
 Z_U=\frac{Gx}{D U},\qquad
 {\cal J}_U=\left(\frac{Gx-10}{DU},\frac{2Gx-10}{DU}\right],
 \qquad l=\frac{D U P+10}G,\quad P\in{\cal J}_U\text{ 为素数}.
$$
有 $Z_U>X^{0.78}$。先给 $l$ 权重 $\Lambda_w(l)$，非整数时取 0。令 $\mathcal B$ 表示下列关于 $P$ 的限制，包括 $l\in\mathbb Z$ 以及在 $\le W$ 各处排除 $p\mid Q_d$ 所用的条件。这里均以 $j$ 代替 $d+1$。

* 取 $l\equiv l_0\bmod3$，其中 $l_0=1$ 或 2，选到使 $A10^j+1\not\equiv0\bmod3$。这是可能的，因 $A=a(G)10^{N+1}+10l+1$，且 $3\mid G$。这给出 $DUP\bmod3G$ 的一个单位类。2 和 5 自动避开。
* 对 $7\le r\le W,\ r\nmid GD$，要求 $DUP\not\equiv-(H10^j+G)10^{-j-1}\bmod r$。模型还排除 $DUP\equiv-10\bmod r$。两个坏类至多占去两个单位。
* 对 $r\mid D$ 使用[小因子构造 (5)](SmallRoots.md#2-让小因子本身提供可用的位数)，排除 $UP$ 的一个类。$r\nmid l$ 自动成立。
* 对 $r\mid G,\ r>3$，在已指定的模 $3G$ 类上，$l\bmod r$ 仍均匀。要求 $r\nmid l$ 和 $A10^j+1\not\equiv0\bmod r$，至多去掉 $r$ 个提升中的两个。
* 对 $W<r\le w$ 的素数只用模型条件。若 $r\nmid U$，至多排掉一个单位类，否则无条件。

于是
$$
 \sum_{P\in{\cal J}_U} f_j(P)\Lambda_w(l)\mathbf1_{\mathcal B}
       \gg\frac{Z_U}{G L\log W}. \tag{9}
$$
先在有限群上验证。按普通均匀单位，局部概率至少为
$$
 \frac1{\varphi(3G)}
 \prod_{7\le r\le W}(1-2/(r-1))\prod_{W<r\le w}(1-1/(r-1))
 \gg \frac1{G\log w\log W}.
$$
若还要限制二次特征，因为 $v_7(Y_j)=-1$ 且 $7\nmid GD$，7 处每个符号原各有三个单位，排掉两个仍有选择。这里可在模数中预先加入 7。故群平均只损失常数倍。将 $s(P)$ 截断的损失 $O(L^{-400})$ 可以忽略。

把模 $3G$ 和 $r\mid G$ 的条件一起放入固定模数 $3G\operatorname{rad}(G)$，在其余素数上以 $100u$ 附近两阶作 Bonferroni 截断。群中误差至多 $2(\sum_{7\le r\le w}2/(r-1))^h/h!=L^{-\omega(1)}$。逐项恢复 $s(P)$ 的精确赋值时，内层也用 $100u$ 附近的两阶。按[双层截断的计算](Divergence.md#5-最后一个大素数及小因子筛选)，对所有外层交集求和的群误差至多
$$
 O(1)\prod_{7\le r\le w}(1+2/(r-1))
 \sum_{P^+(s)\le W}\frac{2^{\omega(s)}}{\varphi(s)}
 \frac{(\sum_{r\le W}2/(r-1))^h}{h!}=L^{-\omega(1)} .
$$
这是因为内层模数中的素数可以自由选入外层，其余至多给两个单位类。上界中可去掉对 $G$ 的条件。两项乘积均为 $u^{O(1)}$。实际素数和由第 2 节的有效误差转回该群估计，整个区间可切成至多两个二倍区间。最后乘模型的归一化因子 $\asymp\log w$ 得 (9)。

## 6. 换回素数，并限制不同素因数的共同周期

固定 $G,j,D$。使用[第一批非空区间的计重方法](Divergence.md#6-真素数权的替换与去重)，这里 $\omega_i$ 只数第 4 节的可选标记。对 $K$ 元区间集 $I$，从每个区间取一个可选标记组成 $b$，写
$$
 B=bh,\qquad h=D U'P,\qquad U=bU',\qquad
 \rho_I(U')=\prod_{i\in I}\frac1{1+\omega_i(U')}
    \prod_{\substack{i<\max I\\i\notin I}}\mathbf1_{\omega_i(U')=0}.
$$
$U'$ 是 $\mathcal R$ 中不同素数的乘积，施加 (7) 的前三个上界。要求 $P>\sqrt X$ 为素数，因此 $h$ 中的表示唯一。取权重
$$
 g_j(b)\,\rho_I(U')\,g_j(U')g_j(P). \tag{10}
$$
所有项均有 $U\le X^{0.21},\ \omega(U)\le11u$。当 $B$ 无平方因子时，(10) 的全部表示加起来至多 $g_j(UP)$，因为 $I$ 必须是最早的 $K$ 个有标记区间，分母消除各自可选标记的个数。若 $U$ 满足 (7)，总权重恰为 $g_j(UP)$。若有平方因子，则 $b,U'$ 共用某个大于 $\exp(L^{1/10})$ 的素数，这样的 $B$ 至多 $O(GX\exp(-L^{1/10}))$ 个。每个区间可选的重复标记数仍至多 $1+\omega_i(U')$，总权重至多 $W^{10^4u+1000K}V_*$。此误差乘 $L^{O(1)}$ 后仍可忽略。

比较 (F) 可用于 (10)，因为 $b$ 上是 $K$ 个素数函数的乘积，其余是 $h$ 的函数。连同归一化、区间集选择和下文两类附加条件，全部比较的误差为 $O(X L^{-T_1/2})$，其中 $T_1=10^{-9}u$。具体核对如下。

* 归一化代价为 $W^{10^4u+1000K}V_*$。区间集选择至多 $2^{O(u)}$。对 $3G$ 和 $r\mid G$ 的限制，可分成 $O(G^2)$ 个单位类。对 $7\le r\le W,\ r\nmid G$ 的商筛条件，用 $100u$ 附近的两阶 Bonferroni 展开坏事件，至多 $W^{101u}$ 项。它们都指定 $UP=b(h/D)$ 的某个类，非单位而不可能的事件可去掉。每个单位类用特征标正交性分解，系数绝对值之和为 1，乘积形式仍保持。两阶之间的差只在模型上估计。固定 $U$ 后，$k$ 为指定的 $h_1$ 个不同素数的乘积，$h_1$ 在 $100u$ 附近，$P$ 只能在一个单位类中。按[原计数 (17)](Divergence.md#6-真素数权的替换与去重)，
  $$
   \sum_{P\in\mathcal J_U,\ P\equiv c\bmod k}g_j(P)
     \ll \frac{Z_U}L\frac{C^{\omega(k)}\log W}{\varphi(k)}
             +Z_U^{1/2}X^{o(1)}.
  $$
  此处去掉精确赋值上限再求和，用到 $\sum_{P^+(s)\le W}1/\varphi(\operatorname{lcm}(s,k))\ll C^{\omega(k)}\log W/\varphi(k)$。故截断差除去 $Z_U/L$，至多 $O(\log w\log W)(C\sum_{r\le W}1/(r-1))^{h_1}/h_1!+X^{-0.3}$，比 $L$ 的任意固定负幂小。对 $U$ 求和时用 (6) 的上界。
* 对 $W<r\le L^6$，若某两个不同素因数满足 $p\equiv1\bmod r$，先用配对数作上界，去掉 $\mathcal B$。分别计 $K$ 个标记、$U'$ 和 $P$ 中的命中数，取不同部分的乘积，或同一部分的二项式 $\binom{c}2$。这些都是容许的乘积系数，额外费用 $O(L^6(K+2)^2(12u)^2)$。上述费用的总对数至多
  $$
   (10^4u+1000K+500u+101u)\alpha u+O(u)
     < T_1 u/2
  $$
  对充分大 $u$ 成立。平方因子的误差即使乘这些费用也仍可略。

在模型上用 $\Lambda_w\ll\log w$，对 $r>L^6$ 则在真素数权上直接用 $\Lambda\ll L$。不计这两个因子时，对 $R=W,L^6$，全部 $r>R$ 的冲突配对质量至多
$$
 \ll \frac{G X}{D L}\mathcal M \frac{u^{O(1)}}R. \tag{11}
$$
证明如下。对 $r\le V^5$，用 (4) 及分部求和，$U$ 中一个指定位置的素因数加权倒数和至多 $O(u\log W/r)$。这里指强制含有一个这样的素因数，余下乘积用 (6) 上界。$P$ 的加权和除去 $Z_U/L$ 后至多 $O(\log W/r)$。对 $r>V^5$，前一个界换成 $O(u V/r)$，这是用 $g_j\le V$ 和 Brun–Titchmarsh 分部求和，$p\le2r$ 直接计。对 $P$，一直到 $r\le V_*^5$ 都用 (4)，此后用 $O(V_*/r)$，因为发生配对必有 $r\le X^\xi$。两位置都在 $U$ 中时，求和的尾部付 $O(u^2 V^2/V^5)$，其中一个为 $P$ 时付 $O(u V\log W/V^5+u V V_*/V_*^5)$。两者均为 $o(L^{-6})$。前段按 $\sum_{r>R}1/r^2\ll1/R$ 求和即得 (11)。因 $G\le W^{1/20}$，补回相应的 $\log w$ 或 $L$ 后，(11) 都是 $o(X\mathcal M/(D L\log W))$。

## 7. 最后一个乘法阶条件不能逐个区间扣除

对每个好 $j$ 和小因子 $D$，记 $\mathcal A_{j,D}$ 为最后留下的 $l$ 的集合。具体取素数 $x<l\le2x$，$B=DUP$ 无平方因子，$U\le X^{0.21}$ 如前，$P>\sqrt X$ 为素数，$g_j(UP)>0$，满足 $\mathcal B$ 以及各个 $t(p)$ 两两互素。以 (10) 和 $\Lambda$ 作权重，应用第 6 节的比较。在模型中下界只计 (7) 的 $U$，再用 (9)。这给出
$$
 \sum_{l\in\mathcal A_{j,D}}g_j(UP)\log l
   \ \ge\ c\frac{X\mathcal M}{D L\log W} - E(j,D), \tag{12}
$$
其中 $c>0$ 固定。这里已扣除 (11) 及比较误差，真素数幂中指数大于 1 的仅 $O(\sqrt X L)$ 个，每个代价 $X^{o(1)}$，也已经扣除。$E$ 只计 (9) 中由 $f_j(P)$ 换为 $g_j(P)$ 的损失，可取
$$
 E(j,D)=C\log w\sum_{U}g_j(U)
     \sum_{P\in\mathcal J_U}(f_j(P)-g_j(P)),
$$
其中 $U$ 满足 $U\le X^{0.21},\ \omega(U)\le11u$。这个定义可用于任意 $j$ 和 $1\le D\le L^\beta$，无须 (4) 的小因子条件。

对固定的 $G,D$，按 $R\le U<2R$ 分段。$\mathcal J_U$ 落在尺度为 $Z=Gx/(DR)$ 的常数个二倍区间内。由 (8)，这一段 $g_j(U)$ 之和对所有 $j$ 至多 $O(uR)$。现在对全部 $j$ 取均值，在共同的大素数区间上用 (5)，每段给出
$$
 O\left(u R\log w\,\frac ZL
        \left(\frac{u}{\sqrt L}+\frac1W\right)\right).
$$
共有 $O(L)$ 段。因为 $\mathcal M=L/(u(\log u)^2)$，故
$$
 \mathbf E_j\sum_{D\le L^\beta}D E(j,D)
 \ll \frac{X\mathcal M}{L\log W}\,
      G L^\beta u^{O(1)}(L^{-1/2}+W^{-1})
 =o\left(\frac{X\mathcal M}{L\log W}\right). \tag{13}
$$
用此法只在 (8) 付一个 $u$ 的固定次幂。若直接将每个 $U$ 的 $g_j(U)$ 换成逐项最大值，(13) 无法由 (5) 推出。

## 8. 合并、去重和平均

由 $\log l\le L$、$B\le GX$，对 (12) 乘 $D/(G X L)$ 得到 (2) 中相对密度之和的下界。对好 $j$ 的全部选中 $D$ 求和，再除以 $S$ 对 $j$ 平均。由 (13)，这一操作引入的总损失为 $o(\mathcal M/(G L^2\log W))$。对固定 $F,k,N$ 再对 $z$ 求和，由[小因子构造 (6)](SmallRoots.md#2-让小因子本身提供可用的位数)，好 $j$ 上仍保留 $\gg_\epsilon u^{1-\epsilon}$ 的平均个数，而 $z$ 的范围在同一常数倍内。故这些前缀给出的自然密度之和至少为
$$
 \gg_\epsilon \sum_{z\in\mathcal Z}
    \frac{\mathcal M\,u^{1-\epsilon}}{F z L^2\log W}
 \gg_\epsilon \sum_{z\in\mathcal Z}
    \frac{1}{F z L u^{1+\epsilon}(\log u)^2}. \tag{14}
$$
这里 $D$ 必为 $B$ 的所有 $\le W$ 素因数的乘积，给定 $B$ 后 $D,U,P$ 唯一。不同的 $j$ 给互斥的位数类。给定 $m$ 后最大的两个素因数为 $l,z$，它们确定 $N,k,F$。于是这些求和都没有把同一前缀的同一位数计两次。

对每个 $F,k$ 求 $N$ 的和，$n<N\le2n$ 中所选的类有 $\gg n$ 个 $N$，$L\asymp n$。再求 $k,F$ 的和，用[小因子构造 (1)、(3)](SmallRoots.md#1-在较短的前缀上获得额外权重)，得到这一整段的下界
$$
 \gg_\epsilon (\log n)^{\delta-1-\epsilon-o(1)}. \tag{15}
$$

现在用 $n=2^b$，取充分大的 $b$ 到 $2^{b+1}\le(\log_{10}T)/4$。各段前缀互异，$m\le T^{1/3}$，$W>(\log m)^a$。每个非空位数类的模数至多 $S B$，而 $\log S\le W\log V_*=o(L)$，故模数至多 $\sqrt T$。在 $(T,2T]$ 中实际出现次数至少为 $T/2$ 乘以密度。若两个前缀在同一 $d$ 上给同一个商，交叉相乘可知 $10^{d+1}\mid B_1-B_2$，由大小只能是同一前缀，见 [`prefix_unique`](CompositePhase.lean)。因此不同前缀的计数均可直接相加。

只取上限附近最后一半的 $b$，已有 $\gg\log\log T$ 段，各段 $\log n\asymp\log\log T$。代入 (15)，再由 $\epsilon$ 可任意小，得到 (1)。从未假设不同整数商的素性相互独立。要完成原题，还缺少保证这些商中至少一个是素数的论证。
