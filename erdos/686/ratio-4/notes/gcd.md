# 两段连乘的共同因子

本篇将[长度有界证明](finite.md)推广到没有固定比值的两段整数，给出一组较小的显式常数。新输入是[函数域引理](field.md)、[曲线族插值](pencil.md)和[两个标量](moving.md)。算术部分仍用[单位置构造](packets.md)、[多位置检验](words.md)及其中列明的 [ABC 预印本](https://github.com/openai/math/blob/main/preprints/The-abc-conjecture-December-11-2026/paper.pdf)和 [Vojta 预印本](https://github.com/openai/math/blob/main/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf)的中间结果。本文是研究稿，尚未经独立复核或 Lean 核验。

## 1. 陈述

取
$$
 \mathfrak m=2^{2^{7500}},\qquad B=\mathfrak m^{1000},\qquad
 P_k(x)=\prod_{i=1}^k(x+i),\qquad H=\log(m+2k),\qquad S=kH .
$$
**候选命题。** 对 $k\ge B,\ n\ge0,\ m\ge n+k$，若 $H\ge B\log k$，则
$$
                 \log\gcd(P_k(n),P_k(m))<(1-1/\mathfrak m)S .       \tag{1}
$$
特别地，若乘积比为 4 且 $k\ge B$，必有 $m+2k<k^B$。确实，此时最大公因数是 $P_k(m)/4$，在 $H\ge B\log k$ 的假设下它的对数至少是 $S-k\log2-\log 4>(1-1/\mathfrak m)S$。相比[先前的上界](cutoff.md)，这里把定义 $\mathfrak m$ 的最内层指数从 1000000 降到了 7500，且适用于大公因子的情形。本文没有断言 (1) 的常数接近最优。

反设 $G=\gcd(P_k(n),P_k(m))$ 违反 (1)。有
$$
 S\ge\mathfrak m^{2000},\quad
 \frac{\log S}{H}<\mathfrak m^{-900},\quad
 \frac{\log^2 S}{S}<\mathfrak m^{-900},\quad
 (1-1/\mathfrak m)S\le\log G\le S .
                                                                    \tag{2}
$$
前两种对数比由 $\log k\le H/B$ 及在此范围内 $\log H/H$ 和 $\log^2S/S$ 的单调性得到。由 $G\le(n+k)^k$，$n>10k$。而 $m-n>3k$，否则按[间距引理第 1 节](gap.md#1-对所有长度都成立的整除关系)，$G$ 整除 $(k-1)!$ 乘差值区间的最小公倍数，故 $\log G\le3k\log(4k)$，与 (2) 矛盾。

## 2. 平移和插值

在[单位置构造第 1 节](packets.md#1-参数和几何)取
$$
 \begin{gathered}
 C_H=1000,\quad C_*=10,\quad C_3=10^{54},\quad
 \rho=10^{-80},\quad\zeta=10^{-41},\quad
 B_+=10^{210},\quad N=10^{965},\\
 F=\log\mathfrak m,\quad
 \theta=\mathfrak m^{-\eta},\quad l=\lfloor\theta k\rfloor,\quad K=k+l,\\
 T=\lceil C_H S\rceil,\quad h=C_H ST,\quad J=\lfloor\rho T\rfloor,\quad
 j_0=\lfloor J/2\rfloor,\quad j_*=\lfloor 10^{-40}T\rfloor .
 \end{gathered}                                                     \tag{3}
$$
这里 $\eta$ 由该文几何参数定义，与曲线族中的同名字母无关。第 4 节核对 $\mathfrak m^{-1}<\theta<10^{-10000}$ 等数值。

按[长度有界稿第 2 节](finite.md#2-整数标签与两个多项式)取全部目标
$$
 X_t=n-i,\quad Y_t=m-j,\quad G_t=G,\quad
 U_t=P_K(X_t)/G,\quad V_t=P_K(Y_t)/G,\qquad 0\le i,j\le l .
$$
它们满足
$$
 X_t>0,\quad Y_t-X_t>2K,\qquad
 \log U_t,\log V_t\le(\theta+1/\mathfrak m)S\le 2\theta S .
$$
确实两个乘积各含对应的原段，每个因子又小于 $m+2k$。用[素数和的初等下界](prime.md#3-找出只在前一段出现的素数)，在 $[S^{10},S^{12}]$ 取 $\lceil S^8\rceil$ 个不同素数 $\ell\nmid G$。把该文式 (4) 中的长度换成 $\lceil S^{10}\rceil$ 即可，删去的素数不超过 $2S$ 个。

每个 $\ell$ 的辅助标签仍取 $G_\ell$ 为 $G$ 模 $\ell^2$ 的最小正代表，$X_{t,\ell},Y_{t,\ell}$ 分别模 $\ell^2$ 等于 $X_t,Y_t$ 且模 $G_\ell$ 等于 $-1$ 的最小正代表。于是两数均至多 $\ell^4$，而 $U_{t,\ell},V_{t,\ell}$ 用同一公式计算，为正整数。五个坐标均与目标模 $\ell^2$ 相同，前两坐标保留了横纵各 $l+1$ 个值的网格。

在[两个标量的命题](moving.md#1-所需结论)中把长度取为 $K$，标签后两项记为 $U,V$。不同目标横坐标有 $l+1\le K$ 个。得到 $\Psi_a,\Psi_b$，在所有目标均非零，辅助只用到两者的系数相等。取普通五元组 $(x,y,g,u,v)$，把权重改回 $\omega=(1,1,k,0,0)$。令 $\delta=10^{-36}$。两侧的普通权重次数至多
$$
       (2-0.69\delta)kT,\qquad 11kT ,
$$
因为 $(2-0.7\delta)(1+\theta)<2-0.69\delta$。且第二侧被 $g^{b_*}$ 整除，$b_*=2(T-j_*)$。

照[长度有界稿第 3 节](finite.md#3-行空间与证书)构造两组单项式。两侧 $u,v$ 总次数上限均取 $(10^{53}+1)T$，权重上限分别为上面两数加 $2(l+1)(J+1)+kJ$，第二侧要求 $g$ 次数至少 $b_*$。$C_3$ 足以控制各坐标次数。第一侧含网格 Hermite 插值式和任意 $J$ 阶以内的增量单项式的乘积。按该节用目标上的共同截断的逆构造矩阵 $\mathcal G$，Witt 总次数至多 $(5+\rho)Tp<C_*Tp$。故[单位置构造式 (2)、(3)](packets.md#2-输入数据)适用于全部 $(l+1)^2$ 个目标和对应的辅助。这里不需先把目标分组再沿无穷多个证书素数选相同的组。可对所有充分大的素数作代数构造，最后只用 $p\equiv1\bmod4$ 的素数。

## 3. 两侧的高度

按[单位置构造第 4 节](packets.md#4-给普通展开加两个相同的向量)组成张量。暂不计运输矩阵及把最大项改成 Euclidean 范数的代价。取出目标的普通增量系数时，第二侧所有项有公因子
$$
        g_0=G^{b_*-j_0},\qquad
        (2-0.01\delta)ST\le\log g_0\le 2ST,
$$
下界由 $(2-2\cdot10^{-40}-\rho)(1-1/\mathfrak m)>2-0.01\delta$ 得到。两侧目标的最大项对数除以 $ST$ 分别至多
$$
    2-0.69\delta+\rho+10^{60}(\theta+\log S/H),\qquad
    11+\rho+10^{60}(\theta+\log S/H) .
$$
这里普通变量 $x,y$ 的对数上限是 $H$，$g$ 用 $S$，其余两项用 $2\theta S$。计入两个附加向量后，额外用的普通平面次数至多 $6(l+1)(J+1)$。取系数的二项式系数对数至多 $10^{56}kT$。同理，辅助在各有限位仍整，在无穷位最大项对数至多 $10^{60} kT\log S$，因为 $U_{t,\ell},V_{t,\ell}$ 的对数至多 $200 k\log S$。

第 4 节给出运输的目标联合高度 $\le h\mathfrak m^{-\eta/4}$，辅助联合高度 $\le h\mathfrak m^{-20}$，所有单位置格式的项数对数 $\le10^{1000}S$。连同 (2) 可知第一侧的误差总计小于 $0.01\delta ST$。在有限位，第二侧除以 $g_0$ 后也只有运输的费用。两侧非零且行支撑不交，理由与[先前证明](finite.md#4-高度比较)相同。取
$$
             \kappa=\eta/4,\quad a_\infty=\log g_0-\zeta h,\quad g=g_0 .
$$
因 $C_H\zeta=10^{-38}$，得到[多位置检验的 (a)](words.md#1-设置)。其他三项按单位置构造给出，下节专门核算这些论证中需要参数足够大的地方。

## 4. 不取渐近极限的核算

这里重用[先前定量核算](cutoff.md#2-运输与单位置的数值余量)的估计方式，列出新的数值界。由 (3) 及[几何参数](packets.md#1-参数和几何)，
$$
 \begin{gathered}
 \gamma>10^{-6},\quad\beta>10^{-88},\quad C_{\rm dim}<10^{352},
 \quad c_0>10^{-95},\quad G_0=10^{109},\quad c_0B_+>1000(G_0+5),\\
 t_0>10^{-314},\quad e>10^{-629},\quad
 \eta>10^{-744},\qquad N>1000(B_++100)/\eta+4/\beta .
 \end{gathered}
$$
$N$ 为 16 的倍数。$F>10^{2250},\ E=eF>10^{1621}$。所以
$$
 \theta<10^{-10000},\quad \theta k>\mathfrak m^{900},\quad
 L_->10^{-973}F,\quad L_+\le r_0 B_+ F/(2W_0 N)<(\eta/100)F .
$$
由 $\mu F/2>Ns^2\log3$ 可得单位置构造式 (4)。

### 4.1 运输矩阵

仍用[单位置构造第 3.2 节](packets.md#32-重新检验插值参数)的三个网格点、$\chi$ 和 $b_s$。有 $S/10^{965}<q<S$，$\gamma Nq\le T\le 2\gamma Nq$。第一个网格点大于 $L_+$ 且小于第二个的一半。目标和辅助的四坐标有符号和的对数正部分别小于 $4\theta S<L_{\rm end}/2$ 和 $10^3 k\log S<S\mathfrak m^{-100}$。

所有步均有
$$
 S^{-0.51}\le\sigma\le3\exp(-L_-/32).
$$
非修补步用第二项至少 $\mathfrak m^{-1}/\sqrt{2S}$，修补步用 $\mathfrak m^{-3}$，再用 (2)。因此 V 的 (4.9) 中 $W_0/q\le\sigma\le1/4,\ 2W_0\sigma/a\le1$，节点数乘阶数 $m'\nu\le3 L_0q/\sigma\le S^3$。修正的额外相对秩至多 $C_{\rm dim} b_s/\nu\le 10^{1330}\mathfrak m^{-9}<\chi$。每步还可用 $U_s<1000,\ C_s<10^{10},\ C_a=2+32/a<10^{89}$。

* 由 V 的 (4.12)、(4.13)，按几何比 $17/16$ 求和，每一扩张段不含 $\chi$ 的相对误差至多 $10^{110}e^{-L_*/32}<e^{-L_*/(64s)}/2$。用到平方根项之和的倍数小于 40，两种指数项各至多首项的两倍。内部扩张步数至多 $1000F$，含逆行、修补的内部总层数小于 $10^{15}F$。缓冲前端点掩码对数大小至多 $10S\mathfrak m^{-40}$。修补时求商后用两个第一上对角线移动及一个交换子，所有中间掩码、位移及共轭节点偏移的对数大小至多 $10^6 S\mathfrak m^{-40}<L_b/2$。故额外的 $\chi$、修正、修补、缓冲及中心边界的相对误差至多 $10^{120}F(\mathfrak m^{-3}+e^{-L_b/2}+e^{-L_{\rm end}})<e^{-L_+/(64s)}/2$。合并时 $5\exp(-\lambda B_+F/N)<\exp(-\lambda B_+F/(2N))$，由此得单位置构造式 (6)。
* 列表长度用每步对数 $10(L+r_0L)+3\log S$ 求和，网格总步数小于 $100\log S$，再加缓冲和重复，得 $\log D\le 10^6 S$。含 $N$ 个通道、五元组、网格标签、模拟素数及普通单项式、掩码的总项数对数小于 $10^{1000}S$，这里普通维数的对数只需再加 $10^5\log S$。
* 目标行和高度联合上界按 V 的 $C_s$ 及 $Nq\le T/\gamma$ 可取 $10^{30}T\mathfrak m^{\eta/100}(L_++L_b+L_{\rm end})<h\mathfrak m^{-\eta/4}$。辅助外侧同式去掉 $L_{\rm end}$，小于 $h\mathfrak m^{-30}$。辅助内部按单位置构造式 (8) 用 $10^{40}FN(q\mathfrak m^3 S\mathfrak m^{-40}+b_s\log S)<h\mathfrak m^{-30}$。这些界已包含各位取最大、各通道求和。由此得该文式 (5)。

### 4.2 单位置检验和多位置检验

在单位置构造第 4、5 节，所有不含 $F$ 倍数的固定加性费用可统一用 $10^{1200}<10^{-6}E$ 控制。确实，两种普通插值所需节点数分别至多 $(10^{56} kT)^2,(10T)^2$，后三变量的线至多 $(10^{56}T)^3$，下界 $d_0=\lfloor j_0/10\rfloor\ge10^{-83}T$。取对数扣掉对应主项后，再加 $N\log3$ 的模式费用、截面数的 $N\log 3$、$N\log C_{\rm dim}$ 及普通和费用，即使整体乘 $10^3 w$ 仍足够。含 $F$ 的项仍由单位置构造 (1)、(15)、(17)、(18) 控制。这验证了多位置检验的 (c)、(d)，而 (b) 来自矩阵同余与 Taylor 平移，$2(J+1-j_0)>b_s$。

沿[多位置检验第 2 至 5 节](words.md#2-允许的素数个数)，将其中检验的次数 $B$ 另记作 $b_0$，取
$$
     b_0=\lceil\mathfrak m^4\log^2 S\rceil,\quad
     \alpha=10^{-800},\qquad \tau=\zeta/40,\quad q_0=10^{48}.
$$
于是 $2w\alpha<10^{-3}e$，$(1-\tau)^{q_0}<\alpha$，$\mathfrak m>10(q_0+1)$。

1. 逐位分解中 $a\le\mathfrak m b_0,\ b>\alpha b_0$，有 $\mathfrak m^{-\kappa}+\alpha^{-1}\mathfrak m^{-1}+\mathfrak m\log2/(\alpha h)<\zeta/10$。ABC 命题 9.3 每次增加至多 $w\log(3/(2^{\alpha_0}-1))<10^4 w$，其中 $\alpha_0=(\zeta/2)/(2(\zeta/2+20))$。
2. 局部模拟的 $\Lambda\le100\mathfrak m b_0 h$，按每处 $4h$，另加至多 $a\log4+\log(2b+2)$。由 $b_s\ge T\mathfrak m^{-12}/2$，V 引理 5.1 中的 $u\le10^{10}\mathfrak m^{13} b_0/(S^7\log S)< S^{-5}$，每次增加至多 $w$。
3. 累积 $q_0w(10^4+1+\log(b_0+1))<10^{-3} b_0 E$，可用 $\log(b_0+1)\le2\sqrt{b_0}$。递推终点 $b'\le\alpha b_0$ 时有 $\log\binom a{b'}\le2\alpha b_0 F$，因 $1-\log\alpha<F$。于是多位置检验式 (6) 的两项均成立。
4. 贪心法每次删除至多 $(b_0+1)2^{b_0}(3\exp(1)\mathfrak m)^{b_0/3}$ 个子集。故码的对数大小至少为 $b_0 F/2$。非对角项指定素数列表的费用至多 $10w\mathfrak m^2\log S<b_0 E$，且 $w\log2<E$。这给出多位置检验 (8) 至 (10) 的矛盾。

此处对任意一个反例固定全部参数后，仅将证书素数 $p$ 取到充分大。因此不需要关于 $p$ 的一致有效界。至此得到 (1)。由它控制长度的最后一步仍然需要针对比值 4 的另外论证。

## 5. 对比值 4 的统一范围

令 $B$ 保持本篇取值。由[乘积平移的素数估计](mean.md)及 (1) 得到
$$
            k<2^{10^{28}B^2\lceil\log_2(2B)\rceil}<2^{B^3}.
$$
特别地 $k\ge B$ 时，$\log(n+1)<B^4$。若同时采用[单解的另一份证明稿](one.md)，$3\le k<B$ 时有 $\log(n+1)< B^{C_0}$，其中 $C_0=2^{2^{390}}$。$k=2$ 已排除。故统一可取 $\log(n+1)< B^{C_0}<2^{2^{2^{391}}}$，最后用 $\log_2 C_0+\log_2\log_2 B=2^{390}+\log_2(1000)+7500<2^{391}$。更小的界可直接使用[已核验的有效 Mordell 定理](mordell.md#3-代入和范围)替换单解稿，给出 $\log(n+1)<2^{2^{7566}}$。两个统一范围都要求本篇和素数估计无误，仍然远超可实际枚举的数量。
