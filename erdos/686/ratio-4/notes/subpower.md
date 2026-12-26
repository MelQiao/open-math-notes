# 对数高度小于长度的任意固定正次幂

**研究稿。** 记 $P_k(X)=\prod_{i=1}^k(X+i)$。本文的目标是如下必要条件。对于 $m\ge n+k,\ n\ge0,\ P_k(m)=4P_k(n)$ 的所有整数解，当 $k$ 充分大时，有绝对常数 $C$ 使
$$
             \log n\le \exp\big(C(\log k)^{2/3}\big). \tag{1}
$$
等价地说这里得到 $\log\log n=O((\log k)^{2/3})$，从而对每个固定 $\varepsilon>0$，最终都有 $\log n<k^\varepsilon$。证明使用[两组 Witt 增量的插值](translated.md#2-两个-witt-向量上的插值)、[一批格关系](batched.md#1-从一组格关系改为同时使用很多组)和[多目标有限矩阵引理](transport.md)。最后一项需要另行扩充 OpenAI 两篇预印本的证明，直接引用原定理无法得到这里的结果。本文与这些扩充均未经同行评审、独立复核或 Lean 核验。

这一步缩小了任一单独的解所能处的范围。下界仍然[低于 (1)](gap.md)，且 (1) 没有给出可供有限检查的常数。

## 1. 用两批不同的平移

反设有一列解满足
$$
    k\to\infty,\quad K=\log k,\quad H=\log n,\quad S=kH,\qquad
    (\log H)/K^{2/3}\to\infty.
$$
沿用[矩阵引理第 1 至 2 节](transport.md#1-陈述与参数)的 $\mathcal H,T,h,\tau,\delta,\eta$，其中 $C_H,C_*,\rho,\zeta$ 是固定常数，将在下文选择。我们有
$$
 \log(kT)=o(H),\quad \eta K\to\infty,\quad G=P_k(n),\quad
 \log G=(1+o(1))S,\quad n/k<m-n<2n/k .
$$
最后一项来自 $m-n\sim (\log4)n/k$。令
$$
 l=\lfloor k^{1-\eta}\rfloor,\quad N=k+l,\qquad
 \mathcal T=\{0,\ldots,l\}^2,\qquad \mathcal I=\{0,\ldots,\lfloor k/20\rfloor\}^2 .
$$
本文的 $N$ 是连乘长度，与矩阵引理内部的通道数无关。

* 对 $t=(i,j)\in\mathcal T$ 取 $X_t=n-i,\ Y_t=m-j$，并取
  $$
          U_t=P_N(X_t)/G,\qquad V_t=P_N(Y_t)/G .
  $$
  这两个数都是正整数。前者仅多了 $l$ 个乘数，后者多了 $l$ 个乘数及因子 4。因此 $\log^+\|(X_t,Y_t,U_t,V_t)\|_\infty=O(S k^{-\eta})$。这一批是目标。
* 另一批 $\iota=(c_1,c_2)\in\mathcal I$ 用来在 $X_t,Y_t$ 的基础上再作平移。这里需要每边有固定正比例的 $k$ 个值，才能在格估计中保留固定正比例的高度。它们只用于构造多项式和格，与矩阵引理所用的目标分开计数。

普通变量为 $Z'=(x',y',g',u',v')$，标签是满足下式的整数五元组，$U\ne0$，
$$
              P_N(X)=G_z U,\qquad P_N(Y)=G_z V . \tag{2}
$$
用 $G_z$ 表示本标签的 $g'$ 值，目标时 $G_z=G$。Witt 变量只有 $Z=(X,Y,U,V)$，标签的四个对应值记为 $z$，五个普通值记为 $z'$。系数中的同名字母由是否带撇、是否带标签下标区分。所有目标与辅助标签都是在选证书素数 $p$ 前给定的。

## 2. Witt 次数和普通次数

在 [translated.md 第 2 节](translated.md#2-两个-witt-向量上的插值)取连乘长度 $N$，平移仍只用 $\mathcal I$。式 (4) 的格点每边只需 $N+\lfloor k/20\rfloor\le1.05N$ 个，故该文的计数仍成立。沿用该文 $a=200000$ 和 $b=108$。对所有充分大的 $p$ 得到非零 $f$、相应的 $f_\alpha,R_\alpha,L_{\iota,\alpha}$ 及非零 $B_0$。取固定整数 $A$ 足够大，使得 $\deg B_0\le Ak$。这里已把 $N/k\le2$ 的影响计入 $A$。

对该文 (6) 先在 Witt 环中代入
$$
              G_z=P_N(X)/U.
$$
该代入只用于构造混合多项式，普通变量 $g'$ 仍作为独立变量。在任一整数标签，对充分大的 $p$，$U$ 是 Witt 单位，替换合法。设 $P_N(X)$ 的两个坐标为 $P_N(x),\dot P_N(X)$，代入的两个坐标分别是
$$
    g=P_N(x)/u,\qquad
    \dot g=(\dot P_N(X)-g^p\dot u)/u^p .
$$
代入不会降低原式在标签处给出的增量阶。环多项式在中心取差所得的基坐标阶至少为 1，第二坐标阶至少为 $p$，除以单位后仍成立，逆元的差可由两单位之差乘单位表示。此处的差是 Witt 差。$L_{\iota,\alpha}$ 中 $g,u,v$ 的次数为 $O(p)$，所有第二坐标的次数为 $O(1)$，$\dot P_N$ 的基坐标次数至多 $Np$，第二坐标次数至多 1。代入后只需 $u$ 的 $O(p)$ 次幂作分母。

现在将基坐标指数写成 $p$ 的倍数加 $[0,p-1]$ 内的余数，负指数也如此。整倍数换成相应普通坐标幂。遇到 $g^{bp}$ 在 (6) 中提取的那个因子，直接换成 $d_g=(g')^b$，因为标签上 $g^p=G_z\bmod p$，其展开中低于权重 $p$ 的变化为零。其余的 $g,\dot g$ 如上消去。记由此得到的式子为
$$
 F_{\iota,\alpha}\equiv d_g\mathcal L_{\iota,\alpha},\qquad
 B_0(x'-c_1,y'-c_2)\equiv\sum_\alpha\mathcal R_{\iota,\alpha}F_{\iota,\alpha}. \tag{3}
$$
对应原式中的 $f_\alpha(X-c_1,Y-c_2),R_\alpha(X-c_1,Y-c_2),L_{\iota,\alpha}$。$\equiv$ 暂指普通增量为零、Witt 增量权重严格小于 $p$。所有因子 Witt 次数均为 $O(p)$。$\mathcal L$ 的普通 $x',y'$ 次数之和为 $O(k)$，$u',v'$ 指数绝对值为 $O(1)$，只允许 $u'$ 有负指数。$F,\mathcal R$ 只用 $x',y'$ 两个普通变量，总次数为 $O(k)$，且
$$
                      \deg_{x',y'}F\le104N+a . \tag{4}
$$
这一步让 $G$ 本身的对数大小可以达到 $S$，而矩阵引理的目标向量仍只有 $O(S k^{-\eta})$ 的对数大小。

## 3. 一组适合全部目标的格关系

取 $A'=2A+1$，固定整数 $M>A'+5$，$D_0=M+b$。令
$$
 d_0=\lfloor(kT)^2/4\rfloor,\quad t_{\rm lat}=G^{MT},\quad
 \mathcal J=\{\nu\in\mathbb N^2:|\nu|\le A'kT\} .
$$
取 [batched.md 第 1 节式 (5)、(6)](batched.md#12-格转移和投影)的整数行向量。该节所用的 $\log(kT)=o(H)$、$T\asymp S$ 及高度与间距比较在这里都成立。式 (6a) 后的投影矩阵只含 0 和 1。特别是格点用 $(n-c_1,m-c_2)$，没有用到 $l$。保留原来的 $u_{\iota\gamma}$，对 $t=(i,j)$，把 $v_\nu,w_\nu$ 按 $(X-i)^{\nu_1}(Y-j)^{\nu_2}$ 的单项式系数重新线性组合，记作 $v^{(t)}_\nu,w^{(t)}_\nu$。由平移与 Taylor 系数可交换，有
$$
 v_\nu^{(t)}=G^{MT}w_\nu^{(t)}
 +\sum_{\iota\in\mathcal I,\ |\gamma|\le T/2}
 \partial^{[\gamma]}(X^{\nu_1}Y^{\nu_2})(X_t-c_1,Y_t-c_2)\,u_{\iota\gamma}. \tag{5}
$$
这里 $\partial^{[\gamma]}$ 表示以普通增量展开取系数。重组的高度代价至多 $O(kT\log k)=o(ST)$。缩小一次格估计中的常数 $0<c<1$ 后，各行分量的对数正部，以 $ST$ 为单位，分别至多为 $M-c,\ A'+1+o(1),\ M+o(1)$。并且对任意充分大的 $p$ 和任意非零的 $B_0$（次数至多 $Ak$），每个映射
$$
   L\longmapsto\sum_{\nu\in\mathcal J}[B_0^{2T}L]_\nu v^{(t)}_\nu,\qquad
      L\in\mathbb F_p[X,Y]_{\le kT}
      \quad\longrightarrow\quad\mathbb F_p^{d_0}
       \tag{6}
$$
都满射。事实上 $(B_0^{2T}L)(X-i,Y-j)$ 仍是一个非零多项式的 $2T$ 次幂乘以任意的同次数范围内的 $L$ 的平移，平移是同构。

### 3.1 普通变量的展开

令 $0<\rho<1/8$，$J=\lfloor\rho T\rfloor$，$j_0=\lfloor J/2\rfloor$，$j_*=\lfloor2\rho T\rfloor$。取固定 $0<\eta_0<1/4$，$Q_0=\lfloor\eta_0 T\rfloor$。把 $u_{\iota\gamma'}$ 的各分量按基 $G^{Q_0}$ 展开为 $\sum_s a_{\iota\gamma's}G^{sQ_0}$，其中 $0\le sQ_0<MT$。总位数有仅依赖 $M,\eta_0$ 的上界。对整数 $r\ge0$ 置
$$
 H_r(g')=\sum_{j=0}^J\binom rj(G-g')^j(g')^{J-j}.
$$
它满足 $(g')^r H_r(g')\equiv (g')^J G^r\bmod(g'-G)^{J+1}$。在目标 $t$ 取如下数值行向量多项式，先略去 $t$ 下标，
$$
\begin{split}
 \mathcal V_\nu&=(g')^Jv^{(t)}_\nu,\qquad
 \mathcal W_\nu=H_{MT}(g')w^{(t)}_\nu,\\
 \mathcal U_{\iota\gamma s}&=H_{sQ_0}(g')
 \sum_{\gamma'\le\gamma,\ |\gamma'|\le T/2}
 \binom\gamma{\gamma'}a_{\iota\gamma's}
            (X_t-x',Y_t-y')^{\gamma-\gamma'},\quad |\gamma|\le T .
\end{split}
$$
令 $P'_\iota=(x'-c_1,y'-c_2)$，$t'=(g')^{MT}$。如 [batched.md 式 (8)](batched.md#21-使数值关系能在目标处作-taylor-展开)，在 $z'_t$ 比较普通增量至总阶 $J$ 有
$$
 \mathcal V_\nu\equiv t'\mathcal W_\nu+
 \sum_{\iota,\gamma,s}(g')^{sQ_0}\mathcal U_{\iota\gamma s}
                  \partial^{[\gamma]}(X^{\nu_1}Y^{\nu_2})(P'_\iota).
                 \tag{7}
$$
这是 (5) 乘 $(g')^J$ 后将求系数的中心移到 $P'_\iota$。被截掉的 $|\gamma|>T$ 的项至少有 $T+1-\lfloor T/2\rfloor$ 个普通增量因子。所有阶的普通 Taylor 系数对数正部以上述单位计算，至多为
$$
 \begin{array}{c|ccc}
   &\mathcal V&\mathcal W&\mathcal U\\ \hline
   &M-c+\rho+o(1)& A'+1+\rho+o(1)&\eta_0+\rho+o(1).
 \end{array} \tag{8}
$$
这里 $H_r$ 的代价是 $J\log(G+1)+O_M(T)$，已经单列 $\rho$。其他二项式系数、平移的代价和行内项数的对数合计为 $o(ST)$。

### 3.2 辅助标签和数值行

在矩阵引理给定的范围内取 $k^8$ 个素数 $\ell$，要求 $\ell\nmid G$。写 $R=H k^{-\tau/2}\ge\sqrt H$。因 $R/K\to\infty$，由素数定理，$[e^R,e^{2R}]$ 中的素数个数远超过 $k^8$。被 $G$ 排除的至多 $O(k^{1+\tau/2})$ 个。

对每对 $(t,\ell)$，取 $G_z$ 为 $G$ 模 $\ell^2$ 的正代表。取 $X,Y$ 满足模 $\ell^2$ 与 $X_t,Y_t$ 相等，同时模 $G_z$ 为 $-1$。可取 $1\le X,Y\le G_z\ell^2$，再按 (2) 定义 $U,V$。这给出整数标签，其五个坐标均与目标模 $\ell^2$ 相同，前三个的对数为 $O(\log\ell)$，最后两个为 $O(k\log\ell)$。

本标签的 $\mathcal W,\mathcal U$ 取自目标对应多项式，按系数模 $\ell^{b_s}$ 取非负最小代表。用 (7) 右边**定义**本标签的 $\mathcal V$。于是 (7) 在本标签作为多项式恒等式成立。把本标签的三种数值行在目标 $z'_t$ 处展开，至总阶 $J$ 的系数均与目标版本模 $\ell^{b_s}$ 相同。对 $\mathcal V$ 这正是因为目标的 (7) 成立到该阶。辅助行的 $x',y'$ 次数为 $O(kT)$，$g'$ 次数为 $O(T)$，不含 $u',v'$，系数和的对数正部为 $O(kT\log\ell)$。这是用 $\log k=O(\log\ell)$ 估计平移单项式的系数，再计入取余的各项。

## 4. 证书所需的两组表达式

本节固定充分大的证书素数 $p$。用 $\simeq$ 表示在所有标签处 Witt 增量权重至多 $\rho Tp$、普通增量总次数至多 $J$ 的矩形范围内相等。两个截断都给出环商，$u'$ 在其中可逆。由 (3)，误差
$$
 E_{\iota,\alpha}=F_{\iota,\alpha}-d_g\mathcal L_{\iota,\alpha},\qquad
 E_\iota=B_0(P'_\iota)-\sum_\alpha\mathcal R_{\iota,\alpha}F_{\iota,\alpha}
$$
之中任意 $j_*+1$ 个的乘积在此截断中为零。事实上每项或含普通增量，或 Witt 权重至少为 $p$，而 $j_*+1>\rho T+J$。

对 $C_0=B_0^{2T}L,\ \deg L\le kT$ 及 $|\gamma|\le T$，$\partial^{[\gamma]}C_0$ 被 $B_0^T$ 整除。如 [batched.md 第 3.1 节](batched.md#31-把低阶相等放大)，展开这 $T$ 个因子，再展开各个 $F$，每次保留至多 $j_*$ 个对应的误差因子。得到
$$
 \partial^{[\gamma]}C_0(P'_\iota)\simeq\sum_\mu P_\mu\Pi_\mu,\qquad
 \Pi_\mu=\prod_{j=1}^{r_\mu}F_{\iota,\alpha_j},\qquad
 T-j_*\le r_\mu\le T,\qquad
 \Pi_\mu\simeq d_g^{T-2j_*}\Lambda_\mu . \tag{9}
$$
$P_\mu$ 由原商、$\mathcal R$ 和 $E_\iota$ 构成，只用 $x',y'$ 两个普通变量。每个标量的 Witt 次数为 $O(Tp)$，普通 $x',y'$ 总次数为 $O(kT)$，其余普通指数绝对值为 $O(T)$。$\Pi_\mu$ 还满足 (4) 乘 $T$ 的较小上界。

### 4.1 保留足够多的目标

在无穷多个 $p\equiv1\bmod4$ 上可取**固定**子集 $\mathcal T_0\subseteq\mathcal T$，至少占一半，且以下两种情形之一固定成立。对每个 $p$ 先分类，取较多的一类，再用集合的有限性即可。矩阵引理使用的目标仅为 $\mathcal T_0$，辅助也只取其对应标签。取子集时第 3 节的数据已对全部标签给定。

我们造两张 $d_0\times d_0$ 矩阵 $\Psi_a,\Psi_b$，每一行由第 3 节的数值行及 $d_0$ 个单位行作标量组合。所有组合的标量多项式都与标签无关。两张矩阵需满足 $\Psi_a\simeq\Psi_b$，在每个保留目标的共同值可逆，且第二张矩阵的每个标量都能提出
$$
                   h_b=(g')^{MT+b(T-2j_*)}. \tag{10}
$$

**情形甲。** 每个保留目标上都有某个 $F_{\iota,\alpha}$ 非零。取一个共同的线性组合 $F$ 在这些目标上全非零，因所需避免的超平面个数小于 $p$。令 $\Psi_a=t' F^T I_{d_0}$，把各 $F$ 用 (3) 展开，保留至多 $j_*$ 个误差因子得 $\Psi_b$。两张矩阵均使用单位行。

**情形乙。** 每个保留目标上的所有 $F_{\iota,\alpha}$ 都是零。用 (6) 选择 $d_0$ 个共同的 $C_0=B_0^{2T}L$，使在每个目标上相应的 $d_0$ 个像向量组成可逆矩阵。对每个目标，其行列式是 $d_0$ 个 $L$ 的系数的非零多项式。乘积次数 $d_0|\mathcal T_0|<p$，故有共同非零特化。

把 $\mathcal V_\nu,\mathcal W_\nu$ 以 $C_0$ 的单项式系数作线性组合，记成 $\mathcal V(C_0),\mathcal W(C_0)$。由 (7)、(9)
$$
 d_g^T\mathcal V(C_0)\simeq t'd_g^T\mathcal W(C_0)
 +\sum_{\iota,\gamma,s,\mu}\mathcal U_{\iota\gamma s}
      \left((g')^{bT+sQ_0}P_\mu\right)\Pi_\mu.
$$

### 4.2 降低普通变量的代价

要把括号中的标量拆成 $A_\mu+t' C_\mu$，指标中略去 $s$ 等。若只按 $g'$ 的幂拆分，$A_\mu$ 中还可能有太多 $x',y'$。先令
$$
 D_x=P_N(x')-g'u',\qquad D_y=P_N(y')-g'v'.
$$
在所有标签它们的常数项均为零。按首一多项式的除法，把每个 $x'^a$ 写成次数 $<N$ 的余式乘 $P_N(x')^j$ 的和，$j\le a/N$，对 $y'$ 同样做。将 $P_N(x'),P_N(y')$ 换成 $D_x+g'u',D_y+g'v'$，展开并丢掉 $D_x,D_y$ 合计超过 $J$ 个的项。这是 $\simeq$ 下的合法改写，不需要新的标签数据。先保持 $D_x,D_y$ 不展开，按其外面的 $g'$ 指数是否达到 $MT$ 作拆分。将达到的项提出 $t'$，其余放进 $A_\mu$。于是
$$
 \begin{gathered}
 (g')^{bT+sQ_0}P_\mu\simeq A_\mu+t'C_\mu,\\
 \deg_{x',y'}A_\mu\le (J+2)N,\qquad
 \deg_{g'}A_\mu\le MT+J .
 \end{gathered} \tag{11}
$$
这里最后两个上界已经将 $D_x,D_y$ 重新展开。高次部分 $C_\mu$ 保持 $O(kT)$ 的 $x',y'$ 次数与 $O(T)$ 的其他普通次数，因为两次除法总共只产生 $O(T)$ 个整块。

在情形乙，对每个所选 $C_0$ 用以下一对行，
$$
 \begin{split}
 \Psi_a[C_0]&=d_g^T\mathcal V(C_0)
       -\sum_{\iota,\gamma,s,\mu}\mathcal U_{\iota\gamma s} A_\mu\Pi_\mu,\\
 \Psi_b[C_0]&=t'd_g^T\mathcal W(C_0)
       +h_b\sum_{\iota,\gamma,s,\mu}\mathcal U_{\iota\gamma s} C_\mu\Lambda_\mu .
 \end{split} \tag{12}
$$
由 (9)、(11) 得到截断相等。目标处 $\Psi_a$ 的求和项都为零，因为每个 $\Pi_\mu$ 至少有一个 $F$ 因子。其值为所选可逆矩阵乘 $G^{bT+J}$，对充分大的 $p$ 可逆。

### 4.3 统一的次数

两种情形均将 $\Psi_a,\Psi_b$ 同乘 $(u')^{C_1T}$，以清掉 $\mathcal L$ 带来的分母。$C_1$ 为足够大的固定整数，这不影响截断相等或目标可逆性。以
$$
            \omega(I)=I_x+I_y+k I_g
$$
记普通单项式的代价，$u',v'$ 的次数另行限制。用 $h_a=1$。各数值行的**标量乘子**在提出 $h_\bullet$ 之前，满足下表的代价上界，单位是 $kT$。
$$
 \begin{array}{c|ccc}
      &\mathcal V&\mathcal U,\ \text{单位行}&\mathcal W\\ \hline
 a&b&M+105&\text{不用}\\
 b&\text{不用}&C_2&C_2
 \end{array} \tag{13}
$$
确实，(4)、(11) 对 $A_\mu\Pi_\mu$ 给出的上界为 $(J+2)N+(104N+a)T+k(MT+J)$，除以 $kT$ 至多为 $M+104+2\rho+o(1)$。情形甲的 $t' F^T$ 还要小。所有乘子的 $u',v'$ 总次数至多 $C_2 T$，Witt 次数至多 $C_2Tp$。$C_2>D_0+A'+10$ 是固定整数，可以在选取 $\rho,\eta_0$ 之前确定，因为 $j_*,J\le T$，$sQ_0<MT$。这些上界只使用 $N\le2k$，表中 $M+105$ 一项另用了 $N/k\to1$。

## 5. 矩阵引理的检验

依次固定 $A,A',M,c,C_1,C_2$，再取
$$
 C_H=C_2+A'+6,\qquad C_*=C_2+2,\qquad
 0<\rho<1/8,\quad (5b+5)\rho<c/8,\qquad
 0<C_H\zeta<c/4,\qquad 0<\eta_0<1/4 .
$$
据此确定多目标引理的 $\eta$ 等参数。令
$$
              D_{\rm sel}=2(l+1)(J+1),\qquad B_{\rm extra}=kJ+D_{\rm sel}.
$$
$D_{\rm sel}=o(kT)$ 用来选择一个目标，$kJ$ 用于普通 Taylor 逆。

### 5.1 大小、整除和秩

矩阵行按 $(\bullet,R,I)$ 编号。$\bullet=a,b$，$R$ 为 (13) 中允许的数值行，$I$ 是五个普通变量的单项式指标。用 $c_{\bullet R}$ 表示表中常数，取
$$
 \omega(I)\le c_{\bullet R}kT+B_{\rm extra}-\omega(h_\bullet),
 \qquad I_u+I_v\le(C_2+1)T .
$$
在标签 $z$ 处，对各侧只在自己行块填入
$$
 S_{z,\bullet}[(\bullet,R,I),(i_0,\alpha)]
      =[w^\alpha]\,h_\bullet(z'+w)(z'+w)^I R_{i_0}(z'+w),
 \qquad 1\le i_0\le d_0,\quad |\alpha|\le J . \tag{14}
$$
另一侧行填零。$R_{i_0}$ 是本标签该数值行的第 $i_0$ 个分量。取目标矩阵 $S_{1t},S_{2t}$ 分别为两侧限制到 $|\alpha|\le j_0$ 的结果。

两侧拼接后均满列秩。在普通 $x'$ 变量上用一元 Hermite 插值，可取次数 $<(l+1)(J+1)$ 的多项式在一个 $X_t$ 处至 $J$ 阶等于 1，在其余不同的第一坐标处至 $J$ 阶为零。在 $y'$ 同样做，二者乘积记为 $L_t$，可单独选出任一目标。再乘次数至多 $J$ 的多项式，可在该处生成任意普通截断系数，$h_\bullet$ 在目标处非零，能在截断环中取逆。单位行对应的单项式范围已含这些乘积的全部项。这里验秩可在有理数上做，后面相同插值在任意充分大的特征下也成立。

数值行的个数为 $O((kT)^2)$，单项式数为 $O((kT)^2 T^3)$。每目标有 $d'=d_0\binom{5+j_0}{5}\asymp (kT)^2 T^5$ 列。总目标数 $m_0=|\mathcal T_0|\ge (l+1)^2/2$，对充分大的 $k$ 有 $m_0\le k^2$。所以
$$
 r=O(k^4 T^7),\qquad
 d=m_0 d'\gg k^{4-2\eta}T^7,\qquad
 \log(r/d)\le 2\eta K+O(1)\le3\eta K,\qquad \log r<\mathcal H .
$$
这正是两批平移分开使用的目的。

在目标处 $u',v'$ 两个坐标的对数是 $O(Sk^{-\eta})$，次数为 $O(T)$，总代价是 $o(ST)$。$\omega$ 所计的其余变量、$h_\bullet$ 和增量的二项式展开合计贡献至多 $(c_{\bullet R}+\rho+o(1))ST$。加上 (8)，按 $ST$ 为单位，第一侧 $\mathcal V$ 至多 $D_0-c+2\rho+o(1)$，$\mathcal U$ 和单位行至多 $M+105+\eta_0+2\rho+o(1)$。第二侧至多 $C_2+A'+1+2\rho+o(1)$。故
$$
 \log\|S_1\|_\infty\le (D_0-3c/4)ST,\qquad
 \log\|S_2\|_\infty< C_H ST .
$$
所有目标用同一个 $G$，第二侧各项被 $G^{MT+b(T-2j_*)-j_0}$ 整除，因求系数至多动掉 $j_0$ 个 $g'$ 因子。其对数至少为 $(D_0-(4b+1)\rho+o(1))ST$。无穷位取第一侧，有限位取第二侧，即得[矩阵引理式 (1)](transport.md#1-陈述与参数)的两个界。

### 5.2 模拟

在 $(t,\ell)$ 的辅助标签 $z$，定义
$$
 \begin{split}
  M_{t,\ell}[\alpha,\beta]&=
     \binom{\alpha}{\beta}(z'_t-z')^{\alpha-\beta}
                   \bmod\ell^{b_s},\qquad |\alpha|\le J,\quad |\beta|\le j_0,\\
  D_{t,\ell}&=(S_{z,a}-S_{z,b})(I_{d_0}\otimes M_{t,\ell}).
 \end{split}
$$
非逐项 $\alpha\ge\beta$ 时填零，取余取最小非负代表。普通 Taylor 平移中遗漏项含至少 $J+1-j_0$ 个坐标差，$2(J+1-j_0)\ge b_s$ 最终成立。由第 3.2 节的多项式同余，
$$
             D_{t,\ell}\equiv S_{1t}-S_{2t}\bmod\ell^{b_s}.
$$
(14) 中 $X,Y,G_z$ 的次数分别至多 $O(kT),O(kT),O(T)$，坐标对数 $O(\log\ell)$。$U,V$ 的次数只有 $O(T)$，坐标对数 $O(k\log\ell)$。计入数值行的系数和以及右乘，得
$$
        \log^+\|D_{t,\ell}\|_\infty\ll kT\log\ell\ll h k^{-\tau/2},\qquad
        \log^+\|z\|_\infty\ll k\log\ell\ll S k^{-\tau/2}.
$$
这些正是矩阵引理的模拟条件。

### 5.3 同一张证书

在第 4.1 节的无穷多个 $p$ 上，对每个目标 $t$ 取 $\Psi_a,\Psi_b$ 在该处共同的矩形截断展开 $\Omega_t$，其常数矩阵可逆。对 $(t,i_0,\alpha)$，$|\alpha|\le j_0$，在该处形成 $w^\alpha e_{i_0}\Omega_t^{-1}$，把 Witt 和普通增量分别用相应的减法换回原变量，乘上第 5.1 节的目标选择多项式 $L_t$，得到行向量 $V_{t,i_0,\alpha}$。Witt 次数至多 $\rho Tp$，普通次数除了选择多项式至多 $J$，所以代价至多 $B_{\rm extra}$。

按数值行分解
$$
 V_{t,i_0,\alpha}\Psi_\bullet
        =\sum_R h_\bullet A_{t,i_0,\alpha,\bullet,R}(Z,Z')\,R .
$$
$R$ 的数值多项式依标签改变，右边标量 $A$ 由第 4 节的共同乘子形成，与在哪个标签计算无关。定义
$$
 \mathcal G[(t,i_0,\alpha),(\bullet,R,I)]
      =[(Z')^I]\, A_{t,i_0,\alpha,\bullet,R}(Z,Z').
$$
由 (13)、(14) 及 $B_{\rm extra}$ 的选择没有漏项。每项 Witt 次数至多 $C_*Tp$。用 $\mathcal G$ 左乘 (14)，就是对 $V_{t,i_0,\alpha}\Psi_\bullet$ 取普通增量系数。在本目标得 $w^\alpha e_{i_0}$ 的系数，在其他目标由 $L_t$ 得零，故 $\mathcal G S_{1t}\equiv I_t$。在每个辅助标签，两侧至 $J$ 阶全相同，故 $\mathcal G D_{t,\ell}\equiv0$。这些等式都保持至 Witt 权重 $\rho Tp$。

综上得到了多目标矩阵引理禁止的全部数据。如果 (1) 对任意绝对常数及起效门槛都失败，可以逐次选出第 1 节反设的解序列，矛盾。因此得到 (1)。
