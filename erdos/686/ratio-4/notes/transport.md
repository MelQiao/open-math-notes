# 多个目标同时适用的有限矩阵引理

**研究稿。** 下文用到两篇外部预印本。[V](https://github.com/openai/math/blob/main/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf) 指《Vojta’s conjecture and strong Bombieri–Lang》，[ABC](https://github.com/openai/math/blob/main/preprints/The-abc-conjecture-December-11-2026/paper.pdf) 指《The abc conjecture》。本文对 V 第 4 至 5 节的证明作改动。V 定理 3.1 原文只有一个目标，给出的数值门槛也更强。本文引理的适用范围需要下面单独论证。[应用](subpower.md)另列。未经独立复核、同行评审或 Lean 核验。

最重要的变化是列的含义。每个目标只有 $d'$ 列，证书分别把它们送到大空间的**互不相交**的坐标块。证明中把所有目标放在同一张量内。把一个编号传到第三点后，可对每个目标分别恢复可逆矩阵。三点直和会补回每个目标只有一部分列带来的损失。另一处变化是独立选择输入、输出两套符号表的大小，并把第一段扩张中每一层的误差分开计算。后者可以避免把所有层的开销按最大的那一层估算。

## 1. 陈述与参数

令 $k\to\infty$ 为整数，$K=\log k$，$H>1$，假设
$$
 \frac{\log H}{K^{2/3}}\longrightarrow\infty .
$$
令 $S=kH$，固定 $C_H,C_*\ge1$，$0<\rho,\zeta<1$，置
$$
 \mathcal H=C_H S,\quad T=\lceil\mathcal H\rceil,\quad h=T\mathcal H,\quad
 \tau=\min(1/100,(\log H)/K),\qquad \delta=\tau/100 .
$$
所以 $H\ge k^\tau$，$\delta^3 K\to\infty$。后面第 2 节给出 $\eta=c_\eta\delta^{3/2}$，$c_\eta>0$ 只依赖上述固定常数。

**引理。** 下列数据不可能沿这样一列参数一直存在。$\|\,\|_v$ 用各项绝对值的最大值，$\log^+0=0$。关于 $k$ 的 $O$ 常数必须一致。

1. 有 $m_0$ 个目标，$1\le m_0\le k^2$。$d=m_0d'$，$1\le d\le r$，$\log r\le\mathcal H$，$\log(r/d)\le3\eta K$。每个目标 $t$ 有 $z_t\in\mathbb Z^4$，$\log^+\|z_t\|_\infty=O(S k^{-\eta})$，两个 $r\times d'$ 整数矩阵 $S_{1t},S_{2t}$。将同侧矩阵按列拼接成 $S_a=(S_{at})_t$，两侧行支撑不交，均有秩 $d$，且
   $$
       \max_a\log\|S_a\|_\infty\le 3h,\qquad
       \sum_{v\text{ 为 }\mathbb Q\text{ 的位}}\min_{a=1,2}\log\|S_a\|_v\le-\zeta h. \tag{1}
   $$
2. 有 $k^8$ 个不同的模拟素数 $\ell$，$Hk^{-\tau/2}\le\log\ell\le2Hk^{-\tau/2}$。每个 $(t,\ell)$ 有辅助标签 $i$，其整数向量 $z_i$ 和 $r\times d'$ 整数矩阵 $D_i$ 满足
   $$
   \begin{gathered}
      \log^+\|z_i\|_\infty=O(S k^{-\tau/2}),\qquad
      \log^+\|D_i\|_\infty=O(h k^{-\tau/2}),\\
      z_i\equiv z_t\bmod\ell^2,\qquad D_i\equiv S_{1t}-S_{2t}\bmod\ell^{b_s},\qquad
      b_s=\lfloor T k^{-\tau/8}\rfloor .
   \end{gathered} \tag{2}
   $$
3. 上述数据固定后，对任意大的证书素数 $p\equiv1\bmod 4$ 可找到一张 $d\times r$ 矩阵 $\mathcal G$。元素是 $W_2^4$ 上、系数在 $\mathbb F_p$ 中的标量多项式，权重次数至多 $C_*Tp$。按 V 第 3.1 节的约定，以整数为中心作 Witt 加法展开，通过权重 $\rho Tp$ 满足
   $$
       \mathcal G S_{1t}\equiv I_t\text{ 在 }z_t,\qquad
       \mathcal G D_i\equiv0\text{ 在 }z_i . \tag{3}
   $$
   $I_t$ 是 $d\times d'$ 矩阵，把 $d'$ 个坐标放入第 $t$ 块。这些等式要求同一张 $\mathcal G$ 同时满足。只需有无穷多个这样的 $p$。

## 2. 两套符号表与四点

用 $N$ 表示 V 式 (4.1) 的通道数 $n$。取
$$
\begin{gathered}
 s=2,\quad c=10^{-4},\quad\gamma=\min(1,c/(4C_*)),\quad
 a=\min(1,\rho\gamma)/4,\quad L_0=4s^2,\quad W_0=\binom{s+2}{3},\\
 \beta=a/L_0,\quad C_{\rm dim}=(2L_0/a)^{W_0},\quad
 \lambda=1/(128sW_0),\quad r_0=1+1/(8s).
\end{gathered}
$$
固定整数 $B_0\ge1$ 满足 $\beta\lambda B_0\ge1000$。以下 $B_0$ 仅在本文中指这个常数，不指应用中的多项式。选
$$
 \lambda_h=1/100,\quad G_0=\frac{1000(2B_0+20)}{\sqrt{\delta}},\quad
 t_0=\frac{\lambda_h\beta\lambda}{10^6(2B_0+20)},\quad
 \mu=t_0\delta/1000,\quad
 \eta=\frac{t_0^2\delta}{10^4 G_0} .
$$
$N$ 取不小于 $1000(2B_0+20)/\eta$ 的最小的 16 的倍数，$q=\lfloor T/(\gamma N)\rfloor$。四点取为
$$
 A=(-1,0),\quad L=(0,t_0),\quad M=(\lambda_h,t_0),\quad T_0=(\lambda_h+G_0,0).
$$
记 $s_A=|AT_0|$，$w$ 为凸包周长的一半，$e=w-s_A$。由 $\sqrt{v^2+t_0^2}-v$ 在 $v\ge1$ 的界及其导数，
$$
 \frac{t_0^2}6\le e\le\frac{t_0^2}2,\qquad
 |AL|+\lambda_h-|AM|\le\frac e{10},\qquad
 |MT_0|-G_0\le 3e/G_0 . \tag{4}
$$
以下比较将反复用到
$$
 \begin{split}
  &N\asymp\delta^{-3/2},\qquad wN=O(\delta^{-2})=o(e\delta K),\qquad
    3|MT_0|\eta<e\delta/100,\\
  &\mu K/N\gg\delta^{5/2} K\gg K^{1/6},\qquad
    \log\ell\gg\log S,\quad (\log S)^2=o(S k^{-2\tau/5}).
 \end{split} \tag{5}
$$
这里 $\log\ell/\log S$ 实际上趋于无穷。若 $\log H$ 远超过 $K$，用 $Hk^{-\tau/2}\ge\sqrt H$ 即可。

照 V 第 4 节，以整数上三角幺矩阵为掩码。$\mathcal X_v$ 为第 $j$ 条上对角线各项绝对值至多 $e^{jv}$ 的盒，$\mu_v$ 为其均匀分布。定义
$$
 L_-=\mu K/(2W_0 N),\qquad
 L_+=\min\{L_- r_0^j:j\ge0,\ L_- r_0^j\ge B_0 K/(2W_0 N)\}.
$$
令 $m_\pm=\#\mathcal X_{L_\pm}$。由 $\log\#\mathcal X_v\le W_0v+s^2\log 3$ 和 (5) 有
$$
 N\log m_-\le\mu K,\qquad N\log m_+\le 2B_0 K,\qquad e^{L_+/32}\le k^{\eta/100}. \tag{6}
$$

## 3. 有理矩阵及其误差

这里复用 [V 第 4 节的构造](https://github.com/openai/math/blob/main/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L1374-L1981)，逐项说明需要的估计。标签 $i$ 现在可以是任一目标或辅助标签。族高 $\mathfrak h(\mathcal R)$ 指 $\sum_v\log^+\max_{R\in\mathcal R}\|R\|_v$，在有理数上计算。$\mathfrak h_{\rm row}$ 把无穷位替换为最大绝对行和。后一种高度对逐层乘积是次可加的。

所需结论是有共同的长度 $D$ 和矩阵 $R_{ij}\in\mathrm{GL}_D(\mathbb Q)$，$1\le j\le N$，所有模拟素数处整，$\log D=o(S)$，当 $i=(t,\ell)$ 时有
$$
 R_{ij}\equiv R_{tj}\bmod\ell^{b_s}.
$$
每个矩阵的列与行各有一个共同编号映射 $m^\pm$，分别到两套符号表 $\mathcal X_{L_-},\mathcal X_{L_+}$，同表内各纤维等长。并且
$$
 \sum_j\mathfrak h(\{R_{tj}:t\text{ 为目标}\})=o(h),\qquad
 \sum_j\mathfrak h(\{R_{ij}:i\text{ 为辅助}\})\le h k^{-\tau/4} . \tag{7}
$$

### 3.1 证书素数处的映射

对每个充分大的 $p$，沿用 V 第 4.2 节的空间 $V_p$、投影 $\pi:V_p\to\mathbb F_p^b$、截面 $F^-_\alpha,F^+_{ij,\omega}$。维数 $d_V=\dim V_p$ 关于 $p$ 多项式有界，$1\le d_V/b\le C_{\rm dim}$。按列、行的符号分别作块对角矩阵 $F^-,F^+_{ij}$。需要
$$
 \begin{gathered}
 \Delta_{ij}=(R_{ij}\otimes I_{V_p})F^- - F^+_{ij}(R_{ij}\otimes I_b)
       =E_{ij}+E'_{ij},\\
 \operatorname{codim}\bigcap_i\ker E_{ij}\le Db\,e^{-\lambda\mu K/N},\qquad
 \operatorname{rank} E'_{ij}\le Db\,e^{-\lambda B_0 K/(2N)} .
 \end{gathered} \tag{8}
$$
第一个交集同时遍历两类标签。

给定各通道的输出符号 $\omega=(\omega_j)$，设 $v$ 为纯张量，其第 $j$ 个因子属于 $\operatorname{im} F^+_{ij,\omega_j}$，允许至多 $\beta N$ 个例外。对每个这样的 $v$ 和 $x\in\mathbb F_p^{d'}$，同一线性映射 $\mathcal D_\omega$ 满足
$$
 \mathcal D_\omega(v\otimes S_{1t}x)=\pi^{\otimes N}(v)\otimes I_t x\quad(i=t),\qquad
 \mathcal D_\omega(v\otimes D_i x)=0\quad(i\text{ 为辅助}). \tag{9}
$$
的确，ABC 引理 5.2 可取 $Q=4$，给出 $N\times4$ 符号矩阵，将各向量变成 $N$ 个有符号和 $y_{ij}$。放到掩码的中心元 $\tau_{ij}=I+y_{ij}E_{1,s+1}$。对应的截面是 ABC 引理 6.2 作用于 $\alpha,\tau_{ij}\omega_j$ 的两个截面。因 $C_*T\le cNq$，按 ABC 引理 5.1 对同一 $\mathcal G$ 作极化，在第 $j$ 通道代入正规形 $N_{\rm nf}(\omega_j^{-1}L_j)$ 的中心元。与投影所用单项式相乘后，每通道 Carnot 次数至多 $(s^2+sa)qp\le L_0qp$。截面内因子只需权重 $aqp$ 的系数泛函，例外因子可用权重 $L_0qp$ 以内的泛函张成。总权重至多 $(a+\beta L_0)Nqp<\rho Tp$。于是逐项配对，(3) 在各个中心分别给出 (9)。投影分裂性质和允许的例外数完全相同。这里 $b$ 是系数泛函空间维数，随 $p$ 变。

### 3.2 同余与高度的核对

V 第 4.3 至 4.7 节的插值矩阵可以在选 $p$ 之前固定。以下逐层用同样的参数和编号，允许各个目标有不同的中心平移。对从一列掩码到另一列掩码的矩阵，把 (8) 中差的秩除以 $Db$ 称为相对误差。根据 V 式 (4.8)，复合的相对误差至多相加。两列同时左平移或矩阵取逆并交换两列时误差不变。

* 先作所有标签共用的一段 $P_0$，从 $L_-$ 扩张到 $L_+$。再在从 $L_+$ 起的几何网格上取首次达到
  $$
     S k^{-2\tau/5},\qquad S k^{-\tau/3},\qquad S k^{-\eta/2}
  $$
  的三个值 $L_{\rm sk},L_b,L_{\rm end}$。它们依次相差趋于无穷的倍数，最后一个仍为 $o(S)$。从 $L_+$ 扩张到 $L_b$，按 V 式 (4.15) 接入独立的缓冲掩码，内部从 $L_{\rm sk}$ 扩张到 $L_{\rm end}$，作中心平移的匹配，再以平移后的掩码倒走。两头缓冲匹配的损失为 $O(e^{-L_b/2})$。中心匹配对每个目标的损失至多 $|y_{tj}|/(2\lfloor e^{sL_{\rm end}}\rfloor+1)=e^{-\Omega(L_{\rm end})}$ 或更小，因为 $\log^+|y_{tj}|=o(L_{\rm end})$。
* 除 $P_0$ 单独选取参数外，每段扩张从 $L_*$ 所在的网格开始计误差，第一段用 $L_*=L_-$，其余用 $L_*=L_+$。写 $L_f$ 为该段终点，V 式 (4.11) 的参数用
  $$
    \sigma_L=e^{-L/32}+e^{-L_*/32}\sqrt{L/L_f}+\chi_L,\qquad
    \chi=k^{-\tau/32}.
  $$
  内部扩张及其逆取 $\chi_L=\chi$，其余取零。$P_0$ 单独用 $\sigma_L=e^{-L/32}$，为的是第 6 节需逐步估计它的误差。由 (5)、(6)，$\min_L q\sigma_L\gg (S^{1/2}/N) k^{-\eta/100}\to\infty$，$\max_L \sigma_L\to0$。所以 V 式 (4.9) 的条件成立。节点数 $m$ 和重数 $\nu$ 满足 $m\nu\le 3L_0 q/\sigma_L\le S^3$，所有模拟素数都超过 $m$。V 式 (4.13) 逐步求和给出每段误差至多 $e^{-L_*/(64s)}$，行和高度至多 $C_s e^{L_*/32}q L_f$。原估计中要另查的项是内部步数乘 $\chi$。内部步数为 $O(K)$，而 $K\chi=o(e^{-L_+/(64s)})$，足够吸收。其余两项用首项指数级数及 $\sum_L\sqrt{L/L_f}=O_s(1)$。对 $P_0$，V 式 (4.13) 直接给出单步误差 $O(e^{-L/32})\le e^{-L/(64s)}$，求和后整段也不超过 $e^{-L_-/(64s)}$。其整段行和高度使用 $O(q\sum_L L e^{L/32})=O(q L_+ e^{L_+/32})$，以下按这个界计算。全程的列表长度只需取各步长度、缓冲盒大小及下述修补重复数的乘积，故 $\log D=O(L_{\rm end}+L_b+L_++\log^2 S)=o(S)$。
* 对 $i=(t,\ell)$，把目标 $t$ 内部的每个 Hermite 块起点及位移换成模 $\ell^2$ 的代表。用 V 引理 4.2 的修正公式，若位移从 $u_0$ 换为 $u$，用 $(u_0-u)^j\bmod\ell^{b_s}$ 的非负代表乘插值矩阵 $R_{u+Z}$ 的 $Z^j$ 系数后求和，$0\le j<b_s$。同余、可逆性和整性照该引理。每个节点只有最后 $b_s$ 行的误差可能扩大行空间，因为阶 $h'$ 的平移行的第 $j$ 个系数是阶 $h'+j$ 行的二项式倍数，只要 $h'+j<\nu$。增加的相对误差至多
  $$
    C_{\rm dim} b_s/\nu\ll N k^{-3\tau/32}\le\chi
  $$
  （此处 $\sigma_L\ge\chi$）。同层的族高按 V 式 (4.10) 的证明至多
  $$
    30m\nu\log(2+m+\max|u|)+b_s\max_\ell\log\ell . \tag{10}
  $$
  这是因为全层在各有限位可共用分母 $(m!)^{2\nu}$，无穷位取系数和及修正系数最大值。此式不乘标签数。
* 在内部的置换边上，原来已不匹配的边仍照原数计。原来匹配的两端现在模 $\ell^2$ 相同，端点处也因 (2) 成立。用 V 第 4.6 节修补。未附加缓冲掩码时两端的对数大小至多 $O(S k^{-2\tau/5})$，包括端点盒、辅助中心和节点。两端之商可分解为有界多个第一上对角线移动，位移都被 $\ell$ 整除。对步长 2 的元素用 $\ell$ 和该元素除以 $\ell$ 的交换子即可。中间掩码和位移的对数大小仍是 $O(S k^{-2\tau/5})$。修补块取 $\sigma=\chi,u_0=0$，加入和去除节点偏移用一对互逆置换。共轭偏移的对数大小为 $o(L_b)$，所以两次边界损失均为 $O(e^{-L_b/2})$。整块模 $\ell^{b_s}$ 等于单位矩阵，每层新增相对误差 $O(\chi+e^{-L_b/2})$。
* 所有层使用共同的重复次数。逆程使用去程的编号，输出先去掉中心平移再编号。中心元与缓冲掩码可交换，故与目标无关的接合置换可以选成同一个。即使目标在内部用了不同的中心匹配置换，也不改变两端的符号映射和各层 $m,\nu$。这给出矩阵同余。所有目标的联合高度之和至多
  $$
       O(T e^{L_+/32}(L_++L_b+L_{\rm end}))=o(h).
  $$
  对辅助，外层代价为 $O(T e^{L_+/32}(L_++L_b))$，内部代价按 (10) 至多
  $$
      O\big(KN(q\chi^{-1} S k^{-2\tau/5}+ b_s H k^{-\tau/2})\big).
  $$
  合计小于 $h k^{-\tau/4}$，得到 (7)。对齐各层时可补单位矩阵。

最后写 $R_{ij}=Q_{ij}P_0$。$P_0$ 的相对误差上界是 $e^{-\lambda\mu K/N}$，$Q_{ij}$ 的四段扩张误差加匹配及修补误差至多
$$
 4 e^{-\lambda B_0 K/N}+O\big(e^{-L_b/2}+e^{-\Omega(L_{\rm end})}+K\chi\big)
 \le e^{-\lambda B_0 K/(2N)}.
$$
复合差中来自 $P_0$ 的一项在同一个核上为零，另一项的秩不超过 $Q_{ij}$ 的差的秩，即得 (8)。

## 4. 同时加入所有目标

使用 ABC 定理 9.1、命题 9.3、9.4、10.1、推论 10.3 和 V 引理 5.1。记 $\mathsf H$ 为 $\mathbb Q(\sqrt{-1})$ 上的几何张量泛函。以下各指标放在四个指定的点上，同一点可任意作线性变换，值不会增加。张量积对应值相加，零张量值为 $-\infty$。在宽度 $w$ 的点集上，普通和的值至多为 $w\log\sum_i\exp(\mathsf H_i/w)$，每点都有独立分块的直和取等。两点之间的 $d$ 阶单位矩阵称为一条线，值为距离乘 $\log d$，可用于传递指标。堆叠指只在指定的一个点分块。

在 $A,L,M,T_0$ 分别放指标 $\alpha,x,y,\omega$，$x,y\in\{1,\ldots,D\}^N$。逐坐标使用符号映射，令
$$
 (W_i)_{\alpha,x,y,\omega}=
 {\bf1}_{\alpha=m^-(x)}{\bf1}_{\omega=m^+(y)}
           \prod_{j=1}^N (R_{ij})_{y_j,x_j}.
$$
矩阵的列指标放在 $M$，行指标在 $T_0$。在 $M$ 堆叠所有辅助的 $W_i\otimes D_i$ 得 $U$，加上各个 $W_t\otimes(S_{1t}-S_{2t})$ 得 $U'$。另记 $C_a$ 为同样在 $M$ 堆叠所有 $W_t\otimes S_{at}$，$C=C_1$。需要相同格式时补零，目标编号保留在 $M$。两侧行支撑不交，$U'\ne0$。

记 $\mathcal L$ 为逐位取最大项的正对数再按局部次数加权求和。由 (1)、(2)、(7)，
$$
 \mathcal L(U)\le 2h k^{-\tau/4},\qquad
 \mathcal L(U')\le4h,\qquad
 \mathcal L(\text{所有 }W_t\text{ 的堆叠})=o(h).
$$
每个张量的项数的对数是 $O(K+N\log D+\log r)=o(h k^{-\delta})$。所以在无穷位改用 Euclidean 范数后，$U'$ 的正对数和 $\Lambda\le5h$。在每个 $\ell$ 上方的位，只需在 $M$ 作一个映射，把第 $(t,\ell)$ 块复制到新增的第 $t$ 块，同时保留 $U$。由 (2) 和矩阵同余，所得张量与 $U'$ 模 $\ell^{b_s}$ 相同。V 引理 5.1 的参数可取
$$
 R=k^8,\qquad a_{\rm loc}=\min_\ell b_s\log\ell\ge
        h k^{-1-5\tau/8}/(2C_H),\qquad
 u=\Lambda/(R a_{\rm loc})=O(k^{-6}).
$$
于是 $U\ne0$。令 $m_*=\lceil k^\delta\rceil$，$H_0=\mathsf H(U)$。该引理的二元熵上界给出
$$
 0\le m_*(\mathsf H(U')-H_0)\ll m_* w k^{-6}K=o(1). \tag{11}
$$

对 $1\le m\le m_*$，插入一次 $C$ 并在 $M$ 记录位置，
$$
 X_m=\sum_{j=1}^m e_j^{(M)}\otimes U^{\otimes(j-1)}\otimes C\otimes U^{\otimes(m-j)} .
$$
和 V 引理 5.2 一样得到
$$
                  \mathsf H(X_m)\le m H_0+O_\zeta(w). \tag{12}
$$
具体说，在每一位按 (1) 选择同一个 $a$ 用于所有目标和位置。把 $C=C_a+(C-C_a)$ 代入产生 $E_v+Y_v$。$E_v$ 非零，$Y_v$ 为零或由 $(U')^{\otimes m}$ 在 $M$ 处选出恰有一个新块的所有词而得。这个选择保留新块的目标编号，故 $\mathsf H(Y_v)\le m H_0+1$。按最大项范数，$\log\|E_v\|_v$ 至多为
$$
 (m-1)\log\|U\|_v+\log\max_t\|W_t\|_v+\min_a\log\|S_a\|_v .
$$
用的是上界，因为中间项和最后一项可以在不同的目标取到。计入无穷位项数修正并求和，得 $\le-\zeta h+o(h)$，两个张量的正对数和都至多 $3h+o(h)$。这里用到 $m_* k^{-\tau/4}=o(1)$。对 ABC 命题 9.3 取 $\sigma=\zeta/2$ 得 (12)。

## 5. 目标编号的贡献

置
$$
 P_{\rm ref}=|AL|N\log m_-+\lambda_h N\log D+
 |MT_0|N\log m_++|MT_0|\log d .
$$
从 $L$ 到 $M$ 传 $x$，$L$ 向 $A$ 传输入符号。在 $M$ 一次生成辅助编号、$y$、矩阵列和行，并将输出符号及矩阵行送到 $T_0$，故
$$
 H_0\le P_{\rm ref}+|MT_0|\log(r/d). \tag{13}
$$

目标的理想输出 $C_{\rm id}$ 是下列三项的张量积。

* $A,T_0$ 之间的 $b^N$ 阶单位矩阵。
* $M,T_0$ 之间的 $d'$ 阶单位矩阵。
* $W^\#=\sum_t e_t^{(M)}\otimes e_t^{(T_0)}\otimes W_t$。

特别是 $T_0$ 的目标编号来自 $I_t$，不用由 $M$ 另行传送。记 $P_{\rm id}=P_{\rm ref}+s_A N\log b$。我们证明
$$
                 \mathsf H(C_{\rm id})\ge P_{\rm id}-e\delta K/10. \tag{14}
$$
这里可以用三点直和得到比把所有点压平更小的误差。记 $A'=(-1,t_0)$，$s'=|A'M|=1+\lambda_h$，三角形 $A'MT_0$ 的半周长为 $w'$。在 $W^\#$ 上作以下操作。

1. 把输入符号从 $A$ 送到 $A'$，代价 $t_0 N\log m_-$。把 $x$ 在符号纤维内的编号从 $L$ 送到 $A'$，代价 $N\log(D/m_-)$，不保留 $L$ 的指标。两个编号在 $A'$ 一起恢复 $x$。
2. 从 $M$ 把目标编号复制到 $A'$，代价 $s'\log m_0$。这样在 $A'$ 知道使用哪个可逆矩阵 $\bigotimes_j R_{tj}$。对每个编号，局部应用逆转置，将 $x$ 指标变成 $y$，即在 $A'$ 和 $M$ 得到相同的 $y$，不改变 $M,T_0$ 处的其他指标。
3. 由等长纤维将 $y$ 拆成输出符号和纤维内的编号。现在 $A',M,T_0$ 三处都保留了目标编号和输出符号，另有仅在 $A',M$ 两处保留的纤维内编号。其值恰为
   $$
     w'\log(m_0 m_+^N)+s'N\log(D/m_+) .
   $$

减去刚才的三笔代价，得到
$$
 \mathsf H(W^\#)\ \ge\
 (1-t_0)N\log m_-+\lambda_h N\log D+(w'-s')(N\log m_++\log m_0) .
$$
写 $f(v)=\sqrt{v^2+t_0^2}-v$。由 $|f'(v)|\le t_0^2/(2v^2)$，
$$
 |MT_0|-(w'-s')=\tfrac12\big(f(G_0)-f(G_0+s')\big)\le\frac{s't_0^2}{4G_0^2}.
$$
这一步的误差按 $1/G_0^2$ 下降。加上另两条线，特别是 $|MT_0|\log d'$ 采用真实距离，与 $P_{\rm id}$ 相比最多损失
$$
  (|AL|-1+t_0)\mu K+\frac{s't_0^2}{4G_0^2}(2B_0+2)K
       < e\delta K/10
$$
（用 (4)、(6) 及 $m_0\le k^2$），即得 (14)。

## 6. 证书素数处的误差

固定 $k$ 及上述有理数据，再让 $p\to\infty$。用 ABC 命题 9.4 的 $\mathsf H_p$，对 $U,X_{m_*},X_{m_*-1},W^\#$ 使用同一组近似。$p\equiv1\bmod4$ 保证有剩余域 $\mathbb F_p$ 的非分歧位。后面的运算次数和宽度已固定，格式至多是 $p$ 的固定次幂，因为 $d_V$ 关于 $p$ 多项式有界。以下计算省略加性的 $o_{p\to\infty}(1)$，不要求此误差对 $k$ 一致。

在 $A,T_0$ 之间加一条 $d_V^N$ 的线。在 $A$ 用输入符号控制各个 $F^-_{\alpha_j}$ 的转置，在 $T_0$ 按输出符号把该线和矩阵的行输入 (9)，两个点都保留原符号。这一操作记为 $\mathrm{Act}$。要证
$$
 \max\{\mathsf H_p(\mathrm{Act}(U)),\ \mathsf H_p(\mathrm{Act}(C)-C_{\rm id})\}
      \le P_{\rm id}-2e\delta K. \tag{15}
$$

### 6.1 先把各层的差分开

高秩项需要控制上下切分的秩。若每次都使用最大的 $\mathcal X_{L_+}$ 作上界，起始几层的估计会损失一个趋于无穷的因子。因此保留第 3.2 节共同扩张 $P_0$ 的所有中间列表。

固定标签和通道，略去 $i,j$。记
$$
 A_{\rm in}=(R\otimes I_{V_p})F^-,\quad
 B_{\rm out}=F^+(R\otimes I_b),\quad
 A_{\rm mid}=(Q\otimes I_{V_p})F^{L_+}(P_0\otimes I_b),
$$
其中 $F^{L_+}$ 是**尚未作中心平移**的符号截面，作用在中间列表上。第 3.2 节给出的 (8) 分拆就是
$$
 E=A_{\rm in}-A_{\rm mid},\qquad E'=A_{\rm mid}-B_{\rm out}.
$$
三项经 $I_D\otimes\pi$ 投影都等于 $R\otimes I_b$。

对于 $P_0$ 上从 $L$ 到 $r_0 L$ 的一步，作同样的差，左乘后续各步在 $V_p$ 上的作用，右乘此前各步在 $\mathbb F_p^b$ 上的作用，记结果为 $E(L)$。这里 $L$ 作网格尺度用，与平面上的点 $L$ 用法不同。按 V 式 (4.8) 逐层相加即得到 $E=\sum_{L<L_+}E(L)$。有两个同时成立的界。令 $b_L=2W_0 L$，特别地 $b_{L_-}=\mu K/N$。

* 每通道内，所有标签的 $E(L)$ 都通过一个维数至多 $Db\,e^{-\lambda b_L}$ 的共同商空间。因为此前的矩阵和本步的差对标签相同，而这一步的误差至多 $e^{-L/(64s)}$。后一个界用到了第 3.2 节对 $P_0$ 所取的单步参数。
* 固定输入、输出的列表下标时，$E(L)$ 的块属于 $\mathcal X_L,\mathcal X_{r_0L}$ 两处全部未平移截面的张成空间。之前与之后的矩阵只在列表下标上作用，故此空间甚至与标签无关。其维数至多 $e^{2b_L}$。$A_{\rm in}$ 则只用 $m_-$ 个截面。

### 6.2 两组误差

以下先省略矩阵、符号复制和解码。所有通道的张量积中，在通道子集 $I$ 取 $E$，其余取 $A_{\rm mid}$，按 $|I|>h_0$ 和 $|I|\le h_0$ 分组，$h_0=\lfloor\beta N/2\rfloor$。两组合计为全部 $A_{\rm in}$ 的张量积。各组按标签堆叠于 $M$。为估计单项的 $\mathsf H_p$，上边两个列表指标放在 $L,M$，下边的 $b^N,d_V^N$ 个坐标放在 $(0,0),(\lambda_h,0)$，标签保留在 $M$。对每个非零项，用 ABC 推论 10.3 的矩形界 $\lambda_h\log r_h+t_0\log r_v$，其中两种秩是左右和上下两种切分的秩。

**第一组。** 把这一组中的 $A_{\rm mid}$ 全部换成 $A_{\rm in}-E$，收集同类项。仍是超过 $h_0$ 个 $E$，其余现在全是 $A_{\rm in}$。给定 $u>h_0$ 个 $E$ 的位置，系数为 $\sum_{i=h_0+1}^u(-1)^{u-i}\binom ui$，为零时略去，非零标量不改变泛函。再把各 $E$ 按第 6.1 节逐层拆开。对指定各处层数的一项，令 $B$ 为这 $u$ 处 $b_L$ 的和。两种秩满足
$$
 \log r_h\le N\log(Db)-\lambda B,\qquad
 \log r_v\le 2B+\mu K,\qquad B\ge\beta\mu K/2 .
$$
第一式把各处的公共商空间作张量积。第二式用第 6.1 节不依赖标签的截面空间，因而无需乘标签数。由 $t_0$ 的选择，此项至多为
$$
        \lambda_h N\log(Db)-\lambda_h\lambda B/2 .
$$
留出一半节省用于求和。由于 $b_{L_-}/w\to\infty$，且 $b_L$ 按固定几何比增长，
$$
          \sum_{L<L_+} \exp(-\lambda_h\lambda b_L/(4w))\le 1
$$
最终成立。故用普通和规则，对每个位置选 $A_{\rm in}$ 或一项差，所加至多为 $w N\log 2=o(\delta K)$。整组上界为
$$
       \lambda_h N\log(Db)-\lambda_h\lambda\beta\mu K/8+o(\delta K).
$$

**第二组。** 保持 $|I|\le h_0$，把其余通道的 $A_{\rm mid}$ 换成 $B_{\rm out}+E'$。当 $E,E'$ 合计至多 $\beta N$ 个时，按 (9) 解码后，辅助全为零，目标部分每个含差的项也为零，因为两类差都投影为零。无差的目标项给出 $C_{\rm id}$。其余项至少有 $\beta N/2$ 个 $E'$。对固定模式，按每个标签的秩相加，再对至多 $3^N$ 个模式求和，第二组的剩余张量满足
$$
 \log r_h\le N\log(Db)+11K+N\log3-\lambda B_0\beta K/4
          \le N\log(Db)-200K .
$$
上下切分时，对固定标签，只需要 $m_-$ 个输入截面、$m_+$ 个未平移的中间截面和 $m_+$ 个平移后的输出截面。它们同时包含 $E,E',B_{\rm out}$ 的所有块。于是
$$
 \log r_v\le11K+N\log(m_-+2m_+)\le(2B_0+15)K.
$$
矩形界给出 $\le\lambda_h N\log(Db)-K$，还可吸收两组求和的 $w\log 2$ 开销。两组误差合在一起，解码前的上界为
$$
             \lambda_h N\log(Db)-\lambda_h\beta\lambda\mu K/10.
$$

### 6.3 解码的代价

将下边指标移到 $A,T_0$，再从 $L,M$ 送出符号。按 $M$ 的编号生成各自矩阵的行、列和系数，只把行送到 $T_0$，在那里应用解码。所增至多为
$$
 N\log b+G_0 N\log d_V+|AL|N\log m_-+|MT_0|N\log m_++|MT_0|\log r.
$$
所以超出 $P_{\rm id}$ 的部分至多
$$
       G_0N\log C_{\rm dim}+|MT_0|\log(r/d)-\lambda_h\beta\lambda\mu K/10.
$$
由 (4)、(5) 和 $t_0$ 的选择，这小于 $-2e\delta K$。两类堆叠都成立。

## 7. 比较位置

取 $m=m_*$。给 $A,T_0$ 一个共同的 $m$ 值指标 $j$，在 $X_m$ 的第 $j$ 位作 $\mathrm{Act}$，并保留该指标，得 $Y$。原来在 $M$ 记录的插入位置记作 $l$。置
$$
 Z=(m-1)H_0+P_{\rm id}+s_A\log m.
$$
由 (12)、(13) 和两条线的代价，
$$
 \mathsf H_p(Y)\le Z+O_\zeta(w)+|MT_0|\log(r/d)+s_A N\log C_{\rm dim}
                 \le Z+e\delta K/10.
$$
若换成理想输出得到 $Y_*$，则只剩 $j=l$ 的项。$A,M$ 的共同位置可复制到 $L$，代价至多 $(|AL|+\lambda_h-|AM|)\log m$（ABC 推论 10.3）。此时四点都有位置编号，直和贡献 $w\log m$，故由 (4)、(14)
$$
         \mathsf H_p(Y_*)\ge Z-e\delta K/10+(9/10)e\log m
                   \ge Z+ (4/5)e\delta K .
$$
最后固定 $j$，把误差分两组。$j=l$ 的项是 $U^{\otimes(m-1)}\otimes(\mathrm{Act}(C)-C_{\rm id})$。所有 $j\ne l$ 的项合在一起，重排指标后正是 $X_{m-1}\otimes\mathrm{Act}(U)$。因此只需对 $2m$ 项求和。(12)、(15) 给出
$$
 \mathsf H_p(Y-Y_*)\le Z+O_\zeta(w)-2e\delta K+e\log m .
$$
再将 $Y$ 和 $-(Y-Y_*)$ 相加，上界额外增加至多 $w\log2$。对每个固定的 $k$ 先令 $p\to\infty$，三式中完全相同的 $Z$ 可消去。由 $w=o(e\delta K)$，$\log m=\delta K+o(1)$ 得到矛盾。这就证明了引理。
