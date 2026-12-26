# 比值为 4 时长度有界的证明稿

**要证明的部分结论**　设 $P_k(X)=\prod_{a=1}^k(X+a)$。在以下推导和引述的预印本结论成立的前提下，满足
$$
   k\ge2,\qquad n\ge0,\qquad m\ge n+k,\qquad P_k(m)=4P_k(n) \tag{1}
$$
的整数三元组只有有限多个。这个结论允许存在一组解。本文先作定性证明，另在[定量补充](cutoff.md)给出显式但过大的门槛。两者均没有解决 [DeepMind 的存在性问题](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/686.lean)。

这是未经独立复核的研究稿。核心外部输入是 [OpenAI 的 ABC 预印本](https://github.com/openai/math/blob/main/preprints/The-abc-conjecture-December-11-2026/paper.pdf)第 5 至 7、9 至 10 节，以及 [Vojta 预印本](https://github.com/openai/math/blob/main/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf)第 4 节和引理 5.1。所用的几何张量比较及以下改动都没有在本地用 Lean 核验。不能仅引用这两篇论文的主定理得到下面的论证。

**证明思路。** 假如长度无界，素数分布要求起点超过长度的任何固定次幂。另一方面，两段共享的巨大整数 $P_k(n)$ 在许多平移位置上都给出同一组局部等式。用这些等式制作高特征下的线性检验，能够在同时有很多位置被替换时恢复替换位置的编号。特征零下的高度估计则说明，传递这些编号所需的代价过高。两个估计冲突。以下把从原题到矛盾的全部参数连接起来。

## 1. 反设与常数的选择次序

若 (1) 中的 $k$ 无界，取 $k\to\infty$ 的解序列。令
$$
     H=\log n,\qquad S=kH,\qquad G=P_k(n).
$$
由[距离下界](gap.md)，
$$
     \log(2k)=o(H),\quad \log S=o(H),\quad
     n/k<m-n<2n/k,\qquad \log G=(1+o(1))S. \tag{2}
$$
特别地只用到 $H/\log(2k)\to\infty$，无需事先给 $H$ 上界。

用 $K=k+l$ 表示稍长的连乘长度。先允许 $0\le l\le k/1000$。按[局部标量构造](local.md)的第 1 至 4 节，取其中的常数 $C,\mathcal D,M=2C,e_0=C+1$。此处 $M$ 是指数常数，同[单位置构造](packets.md)中用来标记一个点的字母无关。下面第 2 节核对该构造的常数能对以上整个 $l$ 范围固定。

选 $C_2$ 整数充分大，使[局部构造第 5 节](local.md#5-在普通和-witt-增量上同时放大)所得的两多项式 $\Psi_a,\Psi_b$ 在普通变量 $u,v$ 的总次数至多 $C_2 T$，第二个在 $x,y,g$ 上的加权次数至多 $C_2 kT$，其中权重分别为 $1,1,k$。可取 $C_2>M+111$。设
$$
    (2M+230)\rho<1/4,\quad 0<\rho<1/8,\qquad
    C_3=2C_2+10,\quad C_H=10 C_3,\quad \zeta=1/(2C_H).
$$
$C_*$ 是第 3 节使用的 Witt 次数倍数，取固定的充分大常数。

按[单位置构造第 1 节](packets.md#1-参数和几何)选几何参数、通道数 $N$、$\eta$。取 $\kappa=\eta/4$。选固定整数 $\mathfrak m$ 充分大，使单位置构造和[多位置检验引理](words.md)对上述常数的全部要求成立。再令
$$
 \theta=\mathfrak m^{-\eta},\quad l=\lfloor\theta k\rfloor,\quad
 T=\lceil C_H S\rceil,\quad h=C_H ST,\quad J=\lfloor\rho T\rfloor,\quad
 j_0=\lfloor J/2\rfloor,\quad j_*=\lfloor2\rho T\rfloor .
$$
这里 $\theta$ 可任意小但随后的 $k\to\infty$ 中保持不变。只对充分大的 $k$ 作以下构造。对于每一个这样的 $k$，证书素数 $p$ 在最后才让它趋于无穷。

## 2. 整数标签与两个多项式

取所有 $t=(i,j)\in\{0,\ldots,l\}^2$，定义
$$
 X_t=n-i,\qquad Y_t=m-j,\qquad G_t=G,\qquad
 U_t=P_K(X_t)/G,\qquad V_t=P_K(Y_t)/G.
$$
两分子分别包含原来的两段。$U_t,V_t$ 是正整数，上界分别为 $(m+K)^l$、$4(m+K)^l$。所以
$$
 \log U_t,\log V_t\le(\theta+o(1))S,\qquad
 \log^+\|(X_t,Y_t,U_t,V_t)\|_\infty=O(\theta S). \tag{3}
$$

取 $\lceil S^8\rceil$ 个不同的素数 $\ell\in[S^{10},S^{12}]$，$\ell\nmid G$。素数定理保证足够，整除 $G$ 的至多 $O(S/\log S)$ 个。令 $G_\ell$ 为 $G$ 模 $\ell^2$ 的最小正代表。按中国剩余定理取 $1\le X_{t,\ell},Y_{t,\ell}\le G_\ell\ell^2$，使这两个数模 $\ell^2$ 分别等于 $X_t,Y_t$，模 $G_\ell$ 都等于 $-1$。令
$$
      G_{t,\ell}=G_\ell,\qquad
      U_{t,\ell}=P_K(X_{t,\ell})/G_\ell,\qquad V_{t,\ell}=P_K(Y_{t,\ell})/G_\ell .
$$
辅助五元组为正整数，逐项模 $\ell^2$ 与目标相同。前三项对数为 $O(\log S)$，后两项为 $O(k\log S)$。对任意固定 $\ell$，第一坐标只依赖 $i$，第二坐标只依赖 $j$，且因 $\ell^2>l$，同一轴的不同下标给出不同坐标。于是删去任何一部分目标并相应删去其辅助后，仍有单位置构造所需的网格。

**局部标量构造的适用范围。** 沿用 [两个 Witt 向量上的插值](translated.md#2-两个-witt-向量上的插值)、[四个 Witt 变量的消元](subpower.md#2-witt-次数和普通次数)、[局部理想](local.md)第 1 至 5 节。这里仅使用这些节的代数结果。为明确将 $l=o(k)$ 改为固定小比例时的依赖，逐项核对如下。

1. 插值用连乘长度 $K$，平移下标不超过 $\lfloor k/20\rfloor$。格点边长至多 $1.05K$，所以原来的条件计数保持。Witt 变量的消元给普通 $F_{\iota,\alpha}$ 的次数上界 $104K+200000$，非零的 $B_0$ 度数至多 $Ak$，可用 $K\le2k$ 固定 $A$。上述步骤只需标签满足 $P_K(X)=G_z U,\ P_K(Y)=G_z V,\ U\ne0$。每个固定标签可取 $p$ 足够大使 $U$ 在 Witt 环中可逆。
2. 局部理想引理用 $\epsilon=1/50$ 及该 $A$。构造方向消去式 $R$ 时，把该文第 2 节的额外平移比例另记为 $\theta_0>0$，独立于 $\theta$。先选固定齐次次数足够大，使未知数至少是方程数的两倍，计数只需 $K+\lfloor\theta_0k\rfloor\le2k$。再取 $\theta_0$ 充分小使次数合适。整数核向量仍有系数对数 $O(k\log(2k))=o(S)$。在每个目标调用[平移方格估计](boxes.md#2-一整格平移不可能都是零点)，把两个变量各平移至多 $l$ 带来的系数对数代价只是 $O(k\log(2k))$，所以 $R$ 可在所有目标同时非零。
3. 局部恒等式中所有按 $P_K(x)-gu,\ P_K(y)-gv$ 的除法每用一次 $gu$ 或 $gv$ 都至少降低 $K$ 次，次数估计不变。局部构造式 (5) 中第一侧的求和项权重至多 $(M+1)k+106K+200000$，在 $l\le k/1000$ 时严格小于 $(M+108+1/4)k$。另一种取 $g^{M+2}F$ 的情形也在此限内。所取各固定次数倍数都可独立于 $\mathfrak m$。
4. 对无穷多个 $p\equiv1\bmod4$，按目标处是否有非零的 $F_{\iota,\alpha}$ 保留较多的一类。在固定 $k$ 时，提取无穷子列使类别及目标集合不变。保留的目标数 $m_0\ge(l+1)^2/2$。后面只用这些目标和它们对应的辅助。辅助都只要求等式成立。

得到的 $\Psi_a,\Psi_b$ 对普通增量总次数至 $J$、Witt 增量权重至 $\rho Tp$ 的系数在每个标签处都相同。$\Psi_a$ 在所有保留目标中心非零。两者 Witt 次数为 $O(Tp)$，普通加权次数上界分别为 $(M+108+1/4)kT,\ C_2 kT$，且
$$
                         g^{(M+110)(T-j_*)}\mid \Psi_b. \tag{4}
$$
这里 $g$ 是五个普通变量之一。上述性质正是局部构造第 5 节对两种增量同时截断的结论。

## 3. 行空间与证书

置 $b_*=(M+110)(T-j_*)$，$B_{\rm extra}=2(l+1)(J+1)+kJ$。取列向量 $S_1,S_2$，在各自不交的行块列出以下**全部**普通单项式 $x^a y^b g^c u^d v^f$，另一块填零。指数均非负，$d+f\le(C_2+1)T$。记 $\omega=a+b+kc$。
$$
 \begin{array}{lll}
   S_1 & \omega\le (M+108+1/4)kT+B_{\rm extra},\\
   S_2 & \omega\le C_2 kT+B_{\rm extra}, & c\ge b_*.
 \end{array} \tag{5}
$$
行数 $O(k^2T^5)$，次数满足 $C_3$ 的约束。对任一固定 $\ell$，在各自不同的横坐标上取一元 Hermite 插值式，在一个值至 $J$ 阶为 1，在其他值至 $J$ 阶为零，其次数小于 $(l+1)(J+1)$。对纵坐标同样操作，乘积可选出任一个 $t$。再乘任一总次数 $\le J$ 的中心增量单项式，权重额外至多 $kJ$。这一行组合包含在 $S_1$ 内，能读出该位置任意一个普通系数。这就验证了[单位置构造式 (2)](packets.md#2-输入数据)。

在保留的目标上也有相同的选择式 $L_t$。记 $\Omega_t$ 为两多项式在该目标处共同的双重截断，它是截断环中的单位。对 $|\delta|\le j_0$，在此截断环中取普通增量单项式 $Z^\delta$ 乘 $\Omega_t^{-1}$，选取截断代表，把普通和 Witt 增量分别用相应的减法换回变量，乘 $L_t$ 得 $A_{t,\delta}$。它的普通加权次数至多 $B_{\rm extra}$，$u,v$ 总次数至多 $J$，Witt 加权次数至多 $\rho Tp$。Witt 减去常量不增加权重，由 Witt 加法公式直接成立。

把 $A_{t,\delta}\Psi_a$ 和 $A_{t,\delta}\Psi_b$ 按 (5) 的普通单项式分别取系数，并排作 $\mathcal G$ 的第 $(t,\delta)$ 行。由 (4)、(5) 没有漏项，各项 Witt 次数至多 $C_*Tp$，$C_*$ 只需比 $\Psi$ 的固定倍数大 1。于是 $\mathcal G S_1$ 在该目标给出规定单项式，在其他目标至所需阶为零。$\mathcal G(S_1-S_2)$ 在每个辅助至所需阶全为零。这正是单位置构造式 (3)。$S_1,S_2$ 及其行块均已在选证书素数之前固定，$\mathcal G$ 才随 $p$ 改变。

## 4. 高度比较

按[单位置构造式 (9)](packets.md#4-给普通展开加两个相同的向量)生成 $C_1,C_2,U_\ell,U$。标签数和普通维数的对数为 $O(\log S)$，运输矩阵列表长度的对数为 $O_{\mathfrak m}(S)$。因此无穷位从最大项范数改成 Euclidean 范数，代价 $O_{\mathfrak m}(S)=o(h)$。两个目标都非零，因为普通单项式有非零常数项取值，运输矩阵可逆。它们在 $T_0$ 处行支撑不交，辅助也非零。

先不计运输矩阵。第一侧在目标处有 $\log X_t,\log Y_t\le H+o(1)$，$\log G=(1+o(1))S$，用 (3) 估计 $u,v$。两个额外向量的乘积至多多用 $4(l+1)(J+1)$ 个普通 $x,y$ 次数。取系数时二项式系数的对数合计至多 $O(kT)=o(ST)$。因而第一侧最大项对数除以 $ST$ 至多
$$
        M+108+1/4+\rho+O_{C_2}(\theta)+o(1) .
$$
第二侧相同计算得上界 $C_2+\rho+O_{C_2}(\theta)+o(1)$。第二侧每个目标的所有项还有共同因子
$$
  g_0=G^{b_*-j_0},\qquad
  \frac{\log g_0}{ST}\ge M+110-(2M+221)\rho+o(1),
$$
因为普通取系数至多动掉 $j_0$ 个 $g$ 因子，附加的两个向量中没有 $g$。

计入单位置构造式 (5) 的运输矩阵，目标在无穷位各增加至多 $h\mathfrak m^{-\eta/4}$，在所有有限位对 $C_1,C_2/g_0$ 的联合正对数和也至多这个数，因为其他各项都是整数。由 $\rho$ 的选取，先增大 $\mathfrak m$ 再取 $k$ 充分大，有
$$
 \log F_\infty(C_1)\le \log g_0-\zeta h,\qquad
 \log g_0,\ \log^+ F_\infty(C_2)\le 3h.
$$
辅助除运输矩阵之外也是整数，最大项对数为 $O(kT\log S)=o(h)$。加上辅助运输矩阵，所有位的联合正对数和至多 $h\mathfrak m^{-20}+o(h)\le h\mathfrak m^{-2}$。这里 $\mathfrak m$ 固定在 $k\to\infty$ 之前至关重要。

这验证了[多位置引理](words.md)的 (a)，其中取 $g=g_0,\ a_\infty=\log g_0-\zeta h$。其余 (b)、(c)、(d) 由单位置构造第 4 至 5 节给出，$b_s\gg_{\mathfrak m} S$。多位置引理产生矛盾。故不存在长度趋于无穷的解序列。

## 5. 从长度有界到有限多个解

偶数长度有[平方根余项的显式上界](even.md)。对固定的奇数 $k\ge3$，可以直接用 [Siegel 的整数点定理](https://math.berkeley.edu/~vojta/cime/cime.pdf#page=59)。曲线 $P_k(Y)-4P_k(X)=0$ 的最高齐次部分 $Y^k-4X^k$ 在有理数上不可约，因为 $2^{1/k}$ 是 $4^{1/k}$ 的 $(k+1)/2$ 次幂除以 2，而 $X^k-2$ 满足 Eisenstein 判别法。曲线因此在有理数上不可约，且有光滑有理点 $(-1,-1)$，所以几何不可约。确实，几何分支若有多个则被 Galois 群传递置换，过该有理点的分支不可能只有一个。无穷远有 $k$ 个不同光滑点，故正规化的光滑仿射曲线至少缺三个点。正规化映射有限，除有限个奇点外，原整数点都提升为同一有限素数集外的整点。可将正规化的有限个代数生成元的首一整方程一次性清掉系数分母来选这个集合。Siegel 定理于是给出有限性。也可用本项目[奇数长度唯一性界](isolation.md)的固定长度部分。

综上，若本文及所引论证无误，则三元组有限。这一步无法判断这个有限集合是不是空集。
