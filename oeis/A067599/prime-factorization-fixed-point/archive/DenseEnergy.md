# 在固定次幂长的区间中保留一个比例

给定 $m_0\le Z$ 个禁用同余类，周期 $k_i\le Z$，允许重复。沿用[平方根权重](EnergySieve.md)的 $E_i,M,w,\mu,h,W,\mathcal B_v$ 和 Fourier 投影 $\Delta_b$。特别地，$h=\sqrt\mu$，$\mathbf E$ 是完整周期上的均值，$\mathbf E_T$ 在任意连续 $T$ 个整数上取均值。所有对数均为自然对数。

[上次的区间结论](EnergySieve.md#2-短区间定理)保证有一个合格下标，但平方权重可能集中在少数下标上。这里构造另一个与原权重接近的函数，控制它的四次方均值，从而对合格下标的**个数**给出下界。证明是有限的，不使用素数分布假设。

## 1. 命题

设 $Z$ 充分大，$L=\log Z,\ u=\log L$。以下 $K$ 是绝对常数，第 4 节给出选法。写
$$
 Y= Z^{1/u^{K+2}},\qquad
 \Omega(b)=\sum_p v_p(b),\qquad
 \Omega_>(b)=\sum_{p>Y}v_p(b).
$$
设[能量估计的假设 (3)](EnergySieve.md#2-短区间定理)成立，即
$$
 \mathbf E\mu\ge\gamma>0,\qquad
 \mathcal B_0+\int |\widehat\phi(v)|v^2\mathcal B_v\,dv\le C_0 .
$$
再假定
$$
 \sum_i\frac{W(k_i)}{k_i}\le C_1u,\quad
 \sum_i\frac{W(k_i)\Omega(k_i)}{k_i}\le C_1u^2,\quad
 \sum_i\frac{W(k_i)\Omega_>(k_i)}{k_i}\le C_1(1+\log u)^2 . \tag{1}
$$
则有只依赖上述常数和 $\phi$ 的 $C_2,C_3>0$，使
$$
 \boxed{\qquad T\ge Z^{C_2}\quad\Longrightarrow\quad
              \mathbf E_T\mathbf1_{w=0}\ge L^{-C_3} .\qquad} \tag{2}
$$

第 5 节会给出一个稍精细的下界。第 3 节关于乘积空间上四次方的引理与 [global hypercontractivity](https://arxiv.org/abs/2103.04604) 有关，这里从正交分解直接证明所需的版本。第 4 节是将这个引理用到大量小素数坐标上的关键。

## 2. 要近似什么

令 $e_b=\|\Delta_b h\|_2^2$。由[重抽数位的 (4)、(5)](EnergySieve.md#3-改动一个坐标的代价)，每个 $p^j\mid M$ 满足
$$
 \sum_{p^j\mid b} e_b\le 5\sum_{p^j\mid k_i}W(k_i)/k_i .
$$
分别以权重 $\log p,\ 1,\ \mathbf1_{p>Y}$ 相加得到
$$
 \sum_b e_b\log b\le5C_0 L,\qquad
 \sum_b e_b\Omega(b)\le5C_1u^2,\qquad
 \sum_b e_b\Omega_>(b)\le5C_1(1+\log u)^2. \tag{3}
$$
完整周期上 $\|h\|_2^2\le1$。每一个保留点上，$\log\mu\le2\sum_q b_q$，其中 $b_q$ 为引入 $q$ 时新坐标上被禁止的比例。将并集的比例放宽为各条件的比例之和，单个条件的比例是模 $k_i$ 的非负函数，均值为 $1/k_i$。用[权重上界 (1)](EnergySieve.md#1-允许使用的权重)，得
$$
 \mathbf E \mu\log_+\mu\le2\sum_i W(k_i)/k_i\le2C_1u . \tag{4}
$$
这里在 $\mu=0$ 时按 0 计。故任取固定 $\epsilon>0$，可以选 $B=\exp(C_\epsilon u)$，使得
$$
 h_0=\min(h,B),\qquad \|h-h_0\|_2\le\epsilon .
$$

我们将构造实函数 $f$，仅有最小周期至多 $Z^{O_\epsilon(1)}$ 的频率，并且
$$
 \boxed{\quad \|f\|_2\le1,\qquad \|f-h\|_2\le 2\epsilon,\qquad
       \mathbf E f^4\le B^2 \exp(O_\epsilon((1+\log u)^2)).\quad} \tag{5}
$$
式 (3) 的第二个上界若直接用于截取总次数，四次方估计中可能损失 $\exp(O(u^2))$。为得到 (2)，下文把小素数坐标和大素数坐标分别处理。

## 3. 直接估计截取若干频率后的四次方

设 $H$ 是模 $M$ 的复函数，$|H|\le B$。任选一组 $b\mid M,\ \Omega(b)\le d$，将相应的 $\Delta_b$ 相加为正交投影 $R$。存在绝对常数 $C_*>1$ 满足
$$
 \|RH\|_4^4\le C_*^{4d} B^2\|H\|_2^2 . \tag{6}
$$
每一个完整的 $\Delta_b$ 或保留或舍去，不在同一个 $b$ 内再挑频率。常数与各素数坐标包含多少个数位无关。

把 $F=RH$ 写成 $\sum_A F_A$，按 $b$ 的素因数集合 $A$ 分组。$F_A$ 只依赖 $A$ 中坐标，对其中任何一个取均值都为零，且 $|A|\le d$。用 $\mathbf E_V$ 表示对集合 $V$ 中的坐标平均。对任意 $S$，设
$$
 K_S(x_S)=\sum_{A\supset S}\mathbf E_{A\setminus S}|F_A|^2
$$
（此处及下文允许 $A=S$）。有
$$
 \|K_S\|_\infty\le16^d B^2,\qquad
 \sum_S\mathbf E K_S\le2^d\|H\|_2^2. \tag{7}
$$
第二式直接计数。对第一式，在固定 $x_S$ 后，$A\supset S$ 的各项按 $A\setminus S$ 仍正交，故 $K_S^{1/2}$ 是它们的和对其余坐标的二次平均根。先固定 $p\in S$ 的所有层级 $j_p=v_p(b)\ge1$。满足 $\sum j_p\le d$ 的选法有 $\binom d{|S|}\le2^d$ 种。在 $S$ 内每一坐标上 $\Delta_{p,j_p}$ 是保留低 $j_p$ 位和低 $j_p-1$ 位这两个条件期望的差，故逐个作用后绝对值至多 $2^{|S|}B$。在其余坐标上按所选的 $b$ 正交投影，二次范数不增。最后对层级选法用三角不等式就得到 (7)。

现在展开 $F^2$，将它正交投影到恰好使用坐标集 $J$ 的部分。若有贡献，两个因数的坐标集必形如
$$
 A=D\cup S\cup U,\quad A'=E\cup S\cup U,\quad
 J=D\cup E\cup S ,
$$
其中 $D,E,S,U$ 两两不交。理由是只出现一次的坐标必保留，两次都未出现的坐标不能加入。因此 $|J|\le2d$，固定 $J$ 时有至多 $3^{2d}$ 种有序划分 $(D,E,S)$。对每种划分先平均掉 $J$ 外的坐标，余下的投影不增加二次范数。逐点由 Cauchy 不等式，
$$
 \left|\sum_{U\cap J=\varnothing}
 \mathbf E_U(F_{D\cup S\cup U}F_{E\cup S\cup U})\right|^2
 \le V_{D,S}\,V_{E,S},
 \quad V_{D,S}=\sum_{U\cap(D\cup S)=\varnothing}
        \mathbf E_U |F_{D\cup S\cup U}|^2 .
$$
两个上界因子固定 $S$ 后使用不交的坐标，分别取均值。固定 $S$ 时
$\sum_{D\cap S=\varnothing}\mathbf E_D V_{D,S}\le 2^d K_S$
，因为每个 $A\supset S$ 按 $D\subseteq A\setminus S$ 至多计 $2^d$ 次。因此先对同一个 $J$ 的划分作 Cauchy 不等式，再对所有 $J$ 求和，得到
$$
 \|F\|_4^4=\|F^2\|_2^2
 \le 3^{2d}4^d\sum_S\mathbf E K_S^2
 \le 1152^d B^2\|H\|_2^2 .
$$
可取 $C_*=6$。

## 4. 大量小素数怎样只付出一次代价

固定
$$
 \alpha=1/100,\qquad K=400,\quad D=\lceil u^K\rceil .
$$
先在 $p>Y$ 上作投影 $R_>$，只保留
$$
 \Omega_>(b)\le d_0=\lceil C_\epsilon(1+\log u)^2\rceil,\qquad
 \sum_{p>Y}v_p(b)\log p\le C_\epsilon L .
$$
$C_\epsilon$ 在不同处可以增大。由 (3)，舍弃的 $h$ 的平方范数可以小于 $\epsilon^2/2$。

在 $p\le Y$ 上，层级总数写成 $j=\Omega(b)-\Omega_>(b)$。令 $T_w$ 在对应的 $\Delta_b$ 上乘 $w^j$，此节的复参数 $w$ 与禁类计数无关。为方便写下
$$
 N_0=B^{1/2}\|h_0\|_2^{1/2}.
$$
我们先在两个区域控制四次范数。

* 当 $|w|\le1/12$ 时，按 $j$ 展开，每个系数是第 3 节中总层级不超过 $d_0+j$ 的一个投影作用于 $h_0$。用 (6) 及几何级数，得
$$
 \|T_w R_>h_0\|_4\le 2\cdot6^{d_0}N_0. \tag{8}
$$
* 当 $0\le t=\Re w\le1,\ |\Im w|\le(1-t)/10$ 时，$T_w$ 是四次范数上的压缩。事实上，对每个 $p\le Y$ 和 $1\le a\le v_p(M)$，记 $P$ 是在这个坐标上保留低 $a-1$ 位的条件期望。把所有 $P+w(I-P)$ 相乘就得到 $T_w$。在层级 $j_p$ 上恰有前 $j_p$ 个因子乘 $w$。

证明单个因子压缩，只需考虑 $|w|\le1/10$，再和恒等映射作凸组合即可。对条件均值 $z$ 和均值为零的偏差 $v$，有
$$
 |z+v|^4=r^2+4rc+2rs+(2c+s)^2,\qquad
 r=|z|^2,\quad s=|v|^2,\quad c=\Re(\bar z v).
$$
把 $v$ 换成 $wv$，线性项的条件均值仍为零，余项不增。确实，由 $c^2\le rs$，
$$
 (rs+s^2)/5\le 2rs+(2c+s)^2\le 10rs+2s^2 .
$$
换后 $s'\le s/100$，故可比较两边。于是第二个区域内的四次范数至多 $\|R_>h_0\|_4$，由 (6) 在大素数上逐个固定小坐标取界，仍得 (8)。具体地，每片上用同一个上界 $B$，对所有小坐标相加时右边的二次范数平方恰好合成 $\|h_0\|_2^2$。

令 $\psi(z)=1-(1-z)^\alpha$，取单位圆盘内在 $z=0$ 处等于 0 的分支，并连续延到边界。它将闭单位圆盘映到上述两区域的并。因为 $1-z$ 的辐角绝对值至多 $\pi/2$，若 $\Re\psi\ge0$，有
$|\Im\psi|\le(1-\Re\psi)\tan(\alpha\pi/2)$。若 $\Re\psi<0$，则
$|\Re\psi|\le2^\alpha-1,\ |\Im\psi|\le2^\alpha\sin(\alpha\pi/2)$，合起来给出 $|\psi|<1/12$。

取解析函数 $T_{\psi(z)}R_>h_0$ 在 $z=1$ 处的 $D$ 阶 Fejér 均值，记为 $f$。它是圆周上函数值的非负加权平均，核为
$(D+1)^{-1}|1+z+\cdots+z^D|^2$，均值为 1。由 (8)，
$$
 \|f\|_4\le 2\cdot6^{d_0}N_0 .
$$
相应的小素数乘数为
$$
 m_j=\sum_{n=0}^D (1-n/(D+1))[z^n]\psi(z)^j .
$$
$\psi$ 的 Taylor 系数非负，和为 1，常数项为 0。因此 $0\le m_j\le1$，且 $j>D$ 时 $m_j=0$。由 $\min(1,v)\le2(1-e^{-v})$ 对 $v\ge0$ 成立，
$$
 1-m_j\le2(1-\psi(e^{-1/D})^j)\le 2jD^{-\alpha}.
$$
因此把同一乘数与 $R_>$ 作用于 $h$ 时，小素数部分的平方误差由 (3) 不超过
$10C_1u^2D^{-\alpha}=o(1)$。再用所有乘数都在 $[0,1]$，从 $h$ 换成 $h_0$ 至多增加 $\epsilon$ 的二次范数误差。所得 $f$ 为实函数，且 $\|f\|_2\le1$。所有留下的小素数的幂乘起来至多 $Y^D\le Z$，总周期指标 $b\le Z^{C_\epsilon+1}$。这证明了 (5)。

## 5. 在每个指定区间计数

以下 $w$ 恢复为命中次数。取 $\delta=\gamma/8$，令 $\epsilon>0$ 充分小，使 $9\epsilon^2\le\delta/2$。[此前的 (6) 至 (8)](EnergySieve.md#4-截去大周期以后每个被禁的类上剩下多少)对充分大的固定 $A$ 给出一个实函数 $g$，只用到 $b\le Z^A$，满足
$$
 \|g\|_2\le1,\quad \|g-h\|_2\le\epsilon,\quad
 \mathbf E(1-w)g^2\ge4\delta .
$$
这里 $\|g-h\|_2^2$ 由 $\log b>(A/2)\log Z$ 的能量尾和控制。由 (5) 有 $\mathbf E(g-f)^2\le\delta/2$。取
$$
 a=\delta/(16\cdot 6^{4d_0}B^2),\qquad
 v=(w-1)g^2+2(g-f)^2+a f^4 .
$$
则 $a\mathbf E f^4\le\delta$，故 $\mathbf E v\le-2\delta$。点态上
$$
 \boxed{\qquad -a v\le \mathbf1_{w=0}.\qquad} \tag{9}
$$
事实上 $w\ge1$ 时 $v\ge0$。若 $w=0$，由 $g^2-2(g-f)^2\le2f^2$ 及 $(1-af^2)^2\ge0$ 即得。

增大 $A$ 使 $g,f$ 只用到最小周期 $b\le R=Z^A$ 的频率。各有至多 $R^2$ 个频率，系数绝对值和分别至多 $R$。将 $v$ 展开，每个禁类指示函数的系数绝对值和为 1。于是总系数绝对值和至多 $(Z+9)R^2+R^4$，每项周期都不超过 $ZR^4$，并整除 $M$。由[逐项周期误差](PeriodCost.lean)，
$$
 \mathbf E_T v\le\mathbf E v+
    2 ZR^4((Z+9)R^2+R^4)/T\le-\delta
$$
在 $T\ge Z^{C_2}$、$C_2$ 充分大时成立。用 (9) 得
$$
 \mathbf E_T\mathbf1_{w=0}
 \ge a\delta=\frac{\delta^2}{16\cdot6^{4d_0}B^2}.
$$
实际只需选任意 $B\ge1$ 使 $\|h-\min(h,B)\|_2\le\epsilon$。用第 2 节的选择，因 $(1+\log u)^2=o(u)$，结论 (2) 成立。

[FourthLocal.lean](FourthLocal.lean) 的 `Sieve.fourth_remainder` 和 `Sieve.fourth_indicator` 核验了第 4 节的余项比较和 (9)。[FourthCount.lean](FourthCount.lean) 的 `Sieve.fourth_count` 对函数 $w(t)$ 为指定因子命中次数的情形，从三个完整周期均值界、周期分解及其误差预算推出任意起点的计数下界。其余推导仍是纸面证明。
