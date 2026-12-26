# 不用 GRH，最小素因数超过前缀的三分之二次幂

以下沿用[两个自由素数的构造](FreePrefixes.md)的两项外部预印本结果，包含 [Hughes 的 Theorem 36](https://arxiv.org/pdf/2612.15815#page=40) 和[固定底数的分裂素数上界](ControlledPrimes.md)。证明为纸面推导，没有在本地重放这两项外部结果或将整篇解析证明形式化。

**定理。** 有固定常数 $\epsilon>0,\ C,C'>0$。取充分大的整数 $n_0$，令 $Y=10^{\lceil100\log_{10}n_0\rceil},\ X=10^N,\ T=3^{14}YX/8,\ L=\log T$。除 $o(n_0)$ 个例外外，对每个 $n_0\le N\le2n_0$ 有至少
$$
 \boxed{\qquad T/(L^3(\log L)^C)\qquad} \tag{1}
$$
个不同前缀 $m=3^{14}u\ell$，$u<\ell$ 是素数，$T<m\le2T$，满足以下结论。对其中每个前缀，任意连续 $D_1\ge T^{C'}$ 个不小于 $T$ 的位数中，至少有 $D_1/(T L^{C'})$ 个 $d$ 使
$$
 Q_d=\frac{a(m)10^{d+1}+1}{m-10}\text{ 为 }d\text{ 位整数},
 \qquad \boxed{\qquad P^-(Q_d)>m^{2/3+\epsilon}.\qquad} \tag{2}
$$
这里 $P^-$ 表示最小素因数。常数 $\epsilon$ 只证明存在，未给出可代入的数值。

若这些商中有一个素数，$mQ_d$ 就是不动点。不过这里 $d\ge T$，商的平方根至少为 $10^{(d-1)/2}$，远超过 (2) 的下界。此前[带有 GRH 输入的结果](DenseGiant.md)能越过前缀大小，本页去掉了该假设，代价是最小素因数下界较低。对极短的位数区间，[原构造](FreePrefixes.md)仍有另外的优势。

## 1. 设定

固定[分开区间的前缀构造](SpreadPrefixes.md)中的一个 $u$。使用该文的 $G=3^{14}u,\ b,V,H_b,\ R=VH_b,\ P=2Vr+1,\ H=rR,\ l=\log L,\ \mathcal M_u,\ \mathcal C_u$ 及固定常数 $y$。由该文 (1) 有
$$
 |\mathcal C_u|\ll\mathcal M_u,\qquad
 \sum_{\ell\in\mathcal C_u}\sigma_\ell\ge c_0\mathcal M_u/\log y
 \tag{3}
$$
其中 $c_0>0$ 独立于 $y$。可行位数由
$$
 d+1=e+2j,\qquad j=j_0+Ht,\qquad B=bP,\quad A=a(G\ell),
 \qquad F(j)=1+A10^e100^j
$$
给出。取足够大的代表使 $d$ 为正，在完整周期的讨论中只用同余类。令
$$
 J=T^{49/100},\quad Z_0=T^{2/3}\exp(-l^4),\quad D=\exp(l^4),
 \qquad Z=T^{2/3+\delta},\quad 0<\delta<1/100 .
$$
$\delta$ 在 $y$ 之后固定。只用 $p\le Z$ 的素数，排除 2、5，因为分子末位为 1。

对 $p\nmid B$，写
$$
 o_p=\operatorname{ord}_p(100),\qquad
 g_p=(o_p,H)=(o_p,R),\qquad k_p=o_p/g_p .
$$
$r>Z$ 保证第二个等号成立。若 $p$ 整除过商，所有命中的 $t$ 构成模 $k_p$ 的一个类，完整周期上的比例为 $1/k_p$。若 $p\mid B$ 则必须使用模 $Bp$ 的条件，见第 4 节。我们先在完整周期上构造只给合格 $t$ 正质量的分布，再将结果传递到短区间。

## 2. 小于 $J$ 且步长可逆的部分

本节只考虑 $p\le J,\ p\nmid bV,\ g_p=1$。对它们，$H$ 在全部 $o_p$ 的最小公倍数下可逆，可直接用 $j$ 的剩余类代替 $t$。约定 $P^+(n)$ 是最大素因数，$P^+(1)=1$。令
$$
 R_0=\exp(\sqrt{\log y\log\log y}/32),\qquad
 \rho_q=q^{-1/20},\qquad W(n)=\prod_{q\mid n,\ q>R_0}(1-\rho_q)^{-1},
$$
$q$ 只遍历素数。以下按[平方根权重的规则](EnergySieve.md#1-允许使用的权重)分配。样本空间用全部命中周期的最小公倍数，并可加入下文需用的其他周期。把 $t$ 拆成各个素数幂下的坐标。

**第一次删除。** 先取 $q\le R_0$ 的全部坐标独立均匀。删除本节素数中 $p\le y,\ P^+(o_p)\le R_0$ 的命中点，记留下的质量为 $\eta_\ell$。因 $H$ 的素因数均超过 $y$，有 $\eta_\ell\ge\sigma_\ell$。这一批条件只依赖 $j$ 模某个**固定整数** $m_0$，它是 $p\le y,\ P^+(o_p)\le R_0$ 时所有 $o_p$ 的最小公倍数。

接着删除 $y<p\le J,\ P^+(o_p)\le R_0$ 的命中点。按[前缀条件计数 (2)、(3)](SpreadPrefixes.md#3-条件计数的上界)，固定自由 $j$ 时 $F(j)=0\bmod p$ 对 $A$ 至多指定一个类，计数 $\ll\mathcal M_u/p$。把 $j$ 取均值，再用[光滑乘法阶的估计 (2)](SmoothOrder.md#1-根据阶本身求和)，本次总损失
$$
 \ll\mathcal M_u\exp(-c\sqrt{\log y/\log\log y}).
$$

**逐步引入其余坐标。** 对 $q>R_0$ 从小到大做。若 $P^+(o_p)=q$，在这一步才判定 $p$ 的限制。记 $b_q$ 为固定旧坐标后，新坐标上的禁用比例，取并集。删除其命中点后，对剩下的密度乘 $(1-\min(b_q,\rho_q))^{-1}$。此举不增加质量。若 $b_q\le\rho_q$ 则该处未损失质量。对任一非负的模 $n$ 函数，此时的积分至多是均匀均值的 $W(n)$ 倍，这是沿着每一指定坐标所受的最大放大倍数相乘得到的，见[逐坐标估计](EnergySieve.md#1-允许使用的权重)。

对 $q^a\parallel o_p$，记 $w_p(j)$ 为给定 $j\bmod(o_p/q^a)$ 后，$p$ 的命中比例，故 $w_p\le1/q^a$。在旧坐标均匀时，可以用自由 $j$ 同时计算这些比例。$b_q\le\sum_p w_p$，质量损失至多为 $q^{1/10}$ 乘该和的二次矩。在每一对不同的 $p,p'$ 上，取 $W(o_p)W(o_{p'})$ 放大后的均匀二次矩上界。对每个固定 $j$，$w_p,w_{p'}$ 分别是模 $p,p'$ 的指定类指示函数的平均，所以按前缀条件计数，乘积对前缀求和 $\ll\mathcal M_u/(pp')$，因为 $pp'\le J^2=T^{0.98}$。对角项用 $w_p^2\le w_p/q$，只需一次 $W(o_p)$。由[光滑乘法阶的估计 (4)](SmoothOrder.md#2-固定最大的素因数)，本节逐步引入坐标的损失合计
$$
 \ll \mathcal M_u\sum_{q>R_0} q^{1/10}
    \left(\frac{(\log q)^2}{q^2}+\frac{\log q}{q^2}\right)
 \ll\mathcal M_u R_0^{-1/2}.
$$
放宽到全部具有指定阶条件的 $p$ 时，只放宽上述数值上界的求和，计数时始终要求 $p\nmid bV$。

记此时的分布为 $\mu_\ell^*$，用 $\|\ \|$ 表示总质量。至此
$$
 \sum_{\ell\in\mathcal C_u}\|\mu_\ell^*\|
 \ge\sum_{\ell\in\mathcal C_u}\eta_\ell
       -o_{y\to\infty}(\mathcal M_u/\log y). \tag{4}
$$
以下只在所得分布中删除点，不再重新分配。

## 3. 把 $J$ 以上的素数放到同一个平均中

先去掉 [OrderWindow.md](OrderWindow.md) 中关于 $A$ 的两类例外，(1) 使用 $m_0$，(2) 选固定常数 $C$ 足以覆盖所有 $g\mid V$。对固定的 $u$，$A=A_0 10^{N+1}+10\ell+1$ 单调，且 $A\le T$。因此只去掉 $O(T\exp(-l^4/3))=o(\mathcal M_u)$ 个前缀，将它们的剩余质量视作 0。

考虑 $J<p\le Z_0,\ g_p=1$。在第一次删除后，给定一个允许的 $j\bmod m_0$ 值 $v$，新限制的均匀命中概率为 $U_{p,m_0,v}(A)$。因为 $(H,m_0 o_p)=1$，这也是相应的 $t$ 类中均匀命中概率。当执行了第 2 节的其余步骤后，此 $v$ 和命中事件的联合质量至多为
$$
 \frac{W(o_p)}{m_0} U_{p,m_0,v}(A).
$$
这是把模 $[m_0,o_p]$ 的函数代入逐坐标估计，利用 $W(m_0)=1$。被第一次删除的 $v$ 不贡献任何质量。故把 $W(o_p)=1+(W(o_p)-1)$ 的第一项对 $p$ 和允许的 $v$ 求和，根据[大筛估计 (1)](OrderWindow.md)，最多删掉 $\eta_\ell/3$。[AfterChoice.lean](AfterChoice.lean) 中的 `Sieve.after_choice` 给出这种条件求和的有限版本。它不要求在第 2 节之后仍然有均匀分布。

余项把全部 $v$ 加回，得到
$$
 \sum_{\substack{J<p\le Z_0\\g_p=1}}
    (W(o_p)-1)\mathbf E_j\mathbf1_{p\mid F(j)} .
$$
固定自由 $j$，对前缀用[条件计数 (2)、(3)](SpreadPrefixes.md#3-条件计数的上界)，再用[大素因数权的估计 (5)](SmoothOrder.md#3-固定幂次区间)，得到总损失上界
$$
 \ll\mathcal M_u\big(R_0^{-1/40}+o_{T\to\infty}(1)\big).
$$

最后看 $Z_0<p\le Z,\ g_p=1$。这段不要求准确的主项。用 $W(o_p)$ 倍的均匀命中概率及同一条件计数，总损失
$$
 \ll\mathcal M_u\sum_{Z_0<p\le Z}\frac{W(o_p)}p
 \ll\mathcal M_u\big(\delta+R_0^{-1/40}+o_{T\to\infty}(1)\big). \tag{5}
$$
这里用 $\log\log Z-\log\log Z_0=\log(1+3\delta/2)+o(1)$，常数与 $y,\delta$ 无关。

## 4. 分母或系数的特殊素因数

对 $p\mid V$，由构造有 $k_p=o_p\ge p^{1/3}$。这种 $p$ 个数有界，每个最多删除 $W(k_p)/k_p\ll k_p^{-1/2}$ 的质量，合计 $o_{T\to\infty}(1)$。

对 $p\mid b$，分母中 $p$ 只出现一次。由 $p-1\mid 2H$ 及 $p\nmid 2H$，若 $10^{p-1}\not\equiv1\bmod p^2$，则 $10^{2H}$ 模 $p^2$ 的阶为 $p$，所以命中时 $k_p=p$，代价同样可忽略。若 $10^{p-1}\equiv1\bmod p^2$，固定 $u,b,V$。$A\bmod p$ 已经由 $GA=H_u+10bP$ 固定，$10$ 又是模 $p$ 的原根，故 $F(j)=0\bmod p$ 确定了 $e+2j$ 模 $p-1$ 的唯一类。于是模 $p^2$ 的 $10^{e+2j}$ 也固定。要有 $p\mid Q_d$，必须令 $A$ 落入指定的模 $p^2$ 类。由
$$
 GA=H_u+10b+20bVr,\qquad p\parallel20bV,
$$
这要求 $r$ 在模 $p$ 的一个类中。按整数计数，对固定 $b,V$ 至多 $O(T/(bVp)+1)$ 个选择。$\sum_{b,V}1/(bV)\ll 1$，且 $b,V$ 各只有 $T^{o(1)}$ 种，$p>\exp(l^6)$。因此去掉所有这类前缀损失 $o(\mathcal M_u)$。模平方的唯一提升见 [GiantLift.lean](GiantLift.lean)。分母的另一个素因数 $P$ 比 $Z$ 大。

## 5. 步长与阶有公因数

以下 $p\le Z,\ p\nmid bV,\ g_p>1$。令
$$
 \alpha=(o_p,H_b),\qquad \beta=(o_p,V).
$$
$g_p=\alpha\beta$。计入 $W(k_p)$ 后，单个命中类的质量至多 $W(k_p)/k_p$。对固定 $b,V$，$\alpha,\beta$ 合计只有 $O(1)$ 对选择。

### 5.1. $\alpha>1$

固定 $u,b,V$，$j_0\bmod\alpha$ 已由 $b$ 确定，即使 $P$ 未知也成立。故所有可能的 $j$ 在模 $o_p$ 下至多有 $o_p/\alpha=\beta k_p$ 个值。每个值给 $A$ 指定一个模 $p$ 的类，按前缀条件计数，先对 $r$ 累计损失，再按 $p$ 求和，至多为
$$
 \ll \frac{T C(b+10)}{bV G L^3}
 \sum_{\alpha,\beta}\ \sum_{\substack{p\le Z\\g_p=\alpha\beta}}
       \frac{\beta W(k_p)}p .
$$
这里的 $C$ 表示[局部乘积](SpreadPrefixes.md#3-条件计数的上界)。写 $p=1+\alpha\beta n$，则 $k_p\mid n$，所以内和
$$
 \le\frac1\alpha\sum_{n\le Z}\frac{W(n)}n\ll L/\alpha .
$$
最后一步可用 $\sum\lambda(d)/d\ll1$ 展开。$\alpha>\exp(l^6)$，故按该文 (3) 总损失为 $o(\mathcal M_u)$。

### 5.2. $\alpha=1,\ \beta>1,\ p\le D$

改为固定 $u,P,V$ 和 $b$ 中除一个 $p_i$ 以外的素数。现在 $j_0\bmod\beta$ 已由 $P$ 确定。因为 $\alpha=1$，命中要求 $A$ 落在 $k_p=o_p/\beta$ 个类中的一个。写 $b=b'p_i$，则
$$
 GA=H_u+10b'P p_i .
$$
$p\ge\beta+1>\exp(l^2)$ 且 $p\le D$，故与 $10Gb'P$ 互素。每个类给 $p_i$ 指定一个模 $p$ 的类。这里可以去掉 $p_i$ 的素性、$\ell$ 的整性等限制，直接用该同余式数出至多 $O(Y_i k_p/p)$ 个选择，因为 $Y_i>D$。对 $\alpha=1$ 的限制也可在取得这个上界后放宽。乘 $W(k_p)/k_p$，再按 $p=1+\beta n$ 求和，得到每组至多 $O(Y_i L/\beta)$ 的损失。给定 $V$ 时 $P$ 至多有 $O(M/V)$ 种，其他 $p_j$ 至多各有 $O(Y_j)$ 种。由 $\sum_V1/V\ll1$，总体上界
$$
 \ll T L\exp(-l^2)=o(\mathcal M_u).
$$
这解释了为何要让 $V$ 的尺度小于任何 $p_i$ 的尺度。

### 5.3. $\alpha=1,\ \beta>1,\ D<p\le Z_0$

令 $v=j_0\bmod\beta$。在均匀的 $t$ 上，$j$ 在模 $o_p$ 下恰好均匀分布于 $v\bmod\beta$ 的那些类。因此对确定的 $\beta$，用 $W(k_p)\le\tau(o_p/\beta)$，带权的命中比例之和至多为[大筛估计 (2)](OrderWindow.md) 的
$$
 \ll L^2/\beta+L^{-500}.
$$
$\exp(l^2)<\beta\le\exp(O(l^2))$。该估计对所有 $v$ 一致，故不需要假设编码 $A$ 与这个相位独立。这部分的总损失为 $o(\mathcal M_u)$。

### 5.4. $\alpha=1,\ \beta>1,\ Z_0<p\le Z$

固定 $b,V$。允许 $j$ 取遍模 $o_p$ 的全部值，则同第 5.1 节的计数，除去 $TC(b+10)/(bVG L^3)$ 的因子外，对每个 $\beta$ 至多损失
$$
 \sum_{\substack{Z_0<p\le Z\\\beta\mid o_p}}\frac{\beta W(o_p/\beta)}p
 \ll\delta+o(1). \tag{6}
$$
证明如下。写 $p=1+\beta n$，以 $W(n)$ 代替 $W(o_p/\beta)$，展开 $W(n)=\sum_{d\mid n}\lambda(d)$。在 $d\le T^{1/4}$ 时，对每个 $s\ge Z_0$，$s<p\le2s$ 且 $p\equiv1\bmod\beta d$ 的倒数和乘以 $\beta$ 至多为
$$
 \ll\frac{\beta}{\varphi(\beta d)L}\ll\frac1{\varphi(d)L}.
$$
这里使用 Brun–Titchmarsh 不等式、$\beta=T^{o(1)},\ \beta/\varphi(\beta)\ll1$。这样的区间至多 $O(1+\delta L+l^4)$ 个。对 $d>T^{1/4}$ 直接按整数 $n$ 计倒数和得 $O(L/d)$。用[积性展开 (3)](SmoothOrder.md#2-固定最大的素因数) 求和即得 (6)。故这一组的总损失也是 $O(\mathcal M_u(\delta+o(1)))$。

## 6. 剩余质量和位数上界

记最后的分布为 $\mu_\ell$，包含被整体删掉的前缀所对应的零分布。由 (3)、(4) 和后面的各次扣除，
$$
 \sum_{\ell\in\mathcal C_u}\|\mu_\ell\|
 \ \ge\ \frac23\sum_{\ell\in\mathcal C_u}\eta_\ell
 -\mathcal M_u\left(o_{y\to\infty}(1/\log y)+O(\delta)+o_{T\to\infty}(1)\right).
$$
先固定足够大的 $y$，再固定足够小的 $\delta>0$，最后让 $T$ 充分大。得到
$$
 \sum_{\ell\in\mathcal C_u}\|\mu_\ell\|\gg\mathcal M_u. \tag{7}
$$
每个分布的质量至多为 1，仅支持在避开全部 $p\le Z$ 的下标上。

以下说明如何得到位数区间内的计数。只使用[平方根权重](EnergySieve.md)和[短区间比例定理](DenseEnergy.md)的有限分析部分。对命中的素数用两个正的积性权族
$$
 F_v(k)=W(k)\prod_{q^a\parallel k}(1+4a\min(1,|v|\log q/\log Z))^2,
 \qquad
 J_i(k)=W(k)\prod_{\substack{q^a\parallel k\\q>Y_i'}}(1+a/u_i).
$$
这里 $u_1=\log\log Z,\ u_2=1+\log u_1,\ Y_1'=0,\ Y_2'=Z^{1/u_1^{402}}$，$i=1,2$，与第 1 节的 $u$ 和尺度 $Y_i$ 无关。要证
$$
 \begin{aligned}
 \sum_{\ell\in\mathcal C_u}\sum_{p\ {\rm 命中}}
 \frac{F_v(k_p)}{k_p}\frac{\log k_p}{\log Z}
   &\ll \mathcal M_u(2+|v|)^{C_2},\\
 \sum_{\ell\in\mathcal C_u}\sum_{p\ {\rm 命中}}
 \frac{J_i(k_p)}{k_p}\mathbf1_{k_p>Y_i'}
   &\ll \mathcal M_u u_i . \tag{8}
 \end{aligned}
$$
$p\mid bV$ 每个前缀只有有界项，所用的权至多为 $\tau(k)^6$，故每一项有绝对上界。这部分包括了 $p\mid b$ 时周期可能为 1 的情形。

对其余项，固定 $b,V$ 和 $g=g_p\mid R$。放宽到 $o_p$ 个可能的分子余数，按[前缀条件计数 (2)](SpreadPrefixes.md#3-条件计数的上界)，给定 $p$ 时均匀命中比例对前缀的和至多为
$$
 \ll\frac{T C(b+10)}{bVG L^3}\frac gp .
$$
写 $p=1+gn$，则 $k_p\mid n$。各权对整除关系单调。额外相乘后出现的素数和满足
$$
 \sum_{\substack{1+gn\le Z\\1+gn\ {\rm prime}}}
 \frac{F_v(n)\log n}{n\log Z}\ll(2+|v|)^{C_2},\qquad
 \sum_{\substack{1+gn\le Z\\1+gn\ {\rm prime},\ n>Y_i'}}
 \frac{J_i(n)}n\ll u_i.
$$
这是[带权等差数列估计 (6)](PowerGiant.md#2-一个带权的等差数列估计)和[另一组权重的估计 (4)](DenseGiant.md#2-带权素数估计)。这两段证明只需 $g/\varphi(g)\ll1$，按权重展开、短约数分组和 Brun–Titchmarsh 即得，不使用两文的其余条件性输入。由 $\tau(R)=O(1)$ 和[局部因子平均 (3)](SpreadPrefixes.md#31-对-b-的平均)，得到 (8)。

将 (8) 第一式分别取 $v=0$ 和乘 $|\widehat\phi(v)|v^2$ 积分，$\phi$ 是[平方根权重第 2 节](EnergySieve.md#2-短区间定理)的固定光滑函数。第二式使用
$$
 J_i(k)\ge W(k)\left(1+\sum_{q>Y_i'}v_q(k)/u_i\right).
$$
由 (3)、(7)、(8) 及 Markov 不等式，存在 $\gg\mathcal M_u$ 个前缀同时满足 $\|\mu_\ell\|\ge\gamma>0$ 及[短区间比例定理](DenseEnergy.md#1-命题)的全部上界，常数不依赖 $T,u$。确实，先由 (7) 和前缀数上界挑出质量至少为固定常数的前缀，再把任何一个平均上界超过充分大倍数的前缀扣去。第 2 节的分配规则和后续的单纯删除正是该定理允许的构造，每个实际命中的素数只给出一个禁类，所有周期均不超过 $Z$。故在任意连续 $D_2\ge Z^{C_3}$ 个 $t$ 中，至少有 $D_2/(\log Z)^{C_4}$ 个合格点。

回到位数 $d$，相邻可行位数之差 $2H\le B\le2T$。因此每个长度 $D_1\ge T^{C'}$ 的位数区间都含至少 $\lfloor D_1/(2T)\rfloor$ 个连续可行下标。对足够大的 $C'$ 得到所需个数。取 $\epsilon=\delta/2$，则 $m^{2/3+\epsilon}<Z$。由[位数判别](Progression.md)这些商确有 $d$ 位。对 $\gg Y/l^{C_1}$ 个不同 $u$ 求和，$G=3^{14}u\asymp Y$，由唯一分解无重复，放大 $C$ 吸收固定常数，得到 (1)、(2)。

**核验边界。** [SieveGram.lean](SieveGram.lean)、[RankedSieve.lean](RankedSieve.lean)、[AfterChoice.lean](AfterChoice.lean) 分别核验了大筛二次型、等比数列与频率间距、分阶段删除中的有限不等式。完整的 (1)、(2) 仍需文中给出的解析论证。
