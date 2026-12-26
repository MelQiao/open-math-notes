# 同时保留平移位置和展开系数

这是[长度有界论证](finite.md)的中间部分。以下给出[多位置检验引理](words.md)所需的单位置构造和估计。几何泛函的记号及 [ABC](https://github.com/openai/math/blob/main/preprints/The-abc-conjecture-December-11-2026/paper.pdf)、[V](https://github.com/openai/math/blob/main/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf) 的用法同该文。矩阵部分依照 V 第 4 节的证明，须重新检验数值条件。研究稿，未经独立复核或 Lean 核验。

## 1. 参数和几何

给定固定常数 $C_H,C_*,C_3\ge1$，$0<\rho<1/8$。用 $N$ 表示通道数，和连乘的长度无关。

$$
 \begin{gathered}
 s=2,\quad c=10^{-4},\quad \gamma=\min(1,c/(4C_*)),\quad
 a=\min(1,\rho\gamma)/4,\quad L_0=4s^2,\quad W_0=\binom{s+2}{3},\\
 \beta=a/L_0,\quad C_{\rm dim}=(2L_0/a)^{W_0},\quad
 \lambda=1/(128sW_0),\quad r_0=1+1/(8s),\\
 \lambda_h=1/100,\qquad \mu=10^{-6},\qquad c_0=\lambda_h\lambda\beta/100 .
 \end{gathered}
$$
取充分大的固定 $B_+\ge1$，$G_0=10^4\sqrt{B_+}$，要求 $c_0 B_+>1000(G_0+5)$。再取
$$
 t_0=\frac{\mu c_0}{1000(B_++10)},\qquad
 \eta=\frac{t_0^2}{10^6(G_0+5)},\qquad
 N\in16\mathbb N,\quad N\ge 1000(B_++100)/\eta+4/\beta .
$$
四点取
$$
 A=(-1,0),\qquad L=(0,t_0),\qquad M=(\lambda_h,t_0),\qquad T_0=(\lambda_h+G_0,0).
$$
令 $w$ 是半周长，$s_A=|AT_0|$，$e=w-s_A$，$d_-=|AL|$，$d_+=|MT_0|$。写 $f(v)=\sqrt{v^2+t_0^2}-v$。由 $2e=f(1)+f(G_0)$ 和 $|f'(v)|\le t_0^2/(2v^2)$，
$$
 w<G_0+5,\qquad t_0^2/6\le e\le t_0^2/2,\qquad
 d_-+\lambda_h-|AM|\le e/10,\qquad
 2w\eta<e/10^4. \tag{1}
$$

现在取充分大的固定整数 $\mathfrak m$，记 $F=\log\mathfrak m$，$E=e F$，$\epsilon=10^{-3}$，$\theta=\mathfrak m^{-\eta}$。后面只需让有限个与 $\mathfrak m$ 无关的固定费用小于 $10^{-6}E$。随后取 $k\to\infty$，$H/\log(2k)\to\infty$，
$$
 S=kH,\quad T=\lceil C_H S\rceil,\quad h=C_H ST,\quad
 q=\lfloor T/(\gamma N)\rfloor,\quad
 J=\lfloor\rho T\rfloor,\quad j_0=\lfloor J/2\rfloor,\quad
 l=\lfloor\theta k\rfloor,\quad b_s=\lfloor T\mathfrak m^{-12}\rfloor .
$$
所有涉及 $p$ 的论证都在这些量已固定之后进行。

## 2. 输入数据

有一组目标 $t$，数目 $(l+1)^2/2\le m_0\le(l+1)^2$。对[多位置引理](words.md)给出的每个模拟素数 $\ell$、每个目标 $t$ 另有辅助标签 $(t,\ell)$。以下 $i$ 统指目标或辅助。给定整数五元组 $z'_i=(X_i,Y_i,G_i,U_i,V_i)$，删去第三项得到 $z_i$。假设

* 在目标上以及在任一固定 $\ell$ 的一组辅助上，$(X_i,Y_i)$ 互异，分别落在至多 $l+1$ 个不同横坐标、至多 $l+1$ 个不同纵坐标的网格内。
* $z'_{t,\ell}\equiv z'_t\bmod\ell^2$，$\log^+\|z_t\|_\infty=O(\theta S)$，$\log^+\|z_{t,\ell}\|_\infty=O(k\log S)$。常数与 $\mathfrak m$ 无关。

用 $Z'=(x,y,g,u,v)$ 表示五个普通变量。给定两个列向量多项式 $S_1,S_2$，每项为零或单项式，各自在不交的行块内，次数按坐标至多 $(C_3 kT,C_3 kT,C_3 T,C_3 T,C_3 T)$。第一组含足以插值的单项式。确切地说对每个固定 $\ell$ 要求
$$
       [Z^\delta]S_1(z'_{t,\ell}+Z),\qquad t\text{ 任意},\quad |\delta|\le J \tag{2}
$$
在有理数上全部线性无关。此处 $Z$ 是五个普通增量。

最后有无穷多个证书素数 $p\equiv1\bmod4$，有同一张 Witt 多项式矩阵 $\mathcal G$，次数至多 $C_* Tp$，以 $z_i$ 为 Witt 中心，按 V 第 3.1 节约定展开，至增量权重 $\rho Tp$ 有
$$
 \begin{split}
  \mathcal G[Z^\delta]S_1(z'_t+Z)&\equiv e_{t,\delta} &&(|\delta|\le j_0),\\
  \mathcal G[Z^\delta](S_1-S_2)(z'_{t,\ell}+Z)&\equiv0 &&(|\delta|\le J).
 \end{split} \tag{3}
$$
$e_{t,\delta}$ 是互不相同的标准基向量。维数对固定 $k,H$ 可视为常数。

## 3. 有理矩阵

我们需要 [transport.md 第 3 节](transport.md#3-有理矩阵及其误差) 中的矩阵，以下写出本次尺度和证明。掩码盒 $\mathcal X_L$ 是 $3\times3$ 整数上三角幺矩阵在第 $j$ 条上对角线上的各项绝对值至多 $\exp(jL)$ 的集合。取
$$
 L_-=\frac{\mu F}{2W_0N},\qquad
 L_+=\min\{L_-r_0^j:j\ge0,\ L_-r_0^j\ge B_+ F/(2W_0 N)\},\qquad
 m_\pm=\#\mathcal X_{L_\pm}.
$$
因 $\log\#\mathcal X_L\le W_0L+s^2\log3$，对足够大的 $\mathfrak m$，
$$
    N\log m_-\le\mu F,\qquad N\log m_+\le2B_+F,\qquad
              \exp(L_+/32)\le\mathfrak m^{\eta/100}. \tag{4}
$$

### 3.1 需要的结论

每个标签 $i$ 和通道 $1\le j\le N$ 有 $R_{ij}\in\mathrm{GL}_D(\mathbb Q)$，$\log D=O_{\mathfrak m}(S)$。列、行各有共同编号映射 $m^-,m^+$ 到两套掩码盒，分别等长纤维。所有矩阵在全部模拟素数处整，$R_{(t,\ell)j}\equiv R_{tj}\bmod\ell^{b_s}$。用 $\mathfrak h$ 表示有限族在各位取最大项绝对值的正对数再加权求和，则
$$
 \sum_j\mathfrak h(\{R_{tj}\}_t)\le h\mathfrak m^{-\eta/4},\qquad
 \sum_j\mathfrak h(\{R_{(t,\ell)j}\}_{t,\ell})\le h\mathfrak m^{-20}. \tag{5}
$$

在任意充分大的证书素数 $p$，有共同的空间 $V_p$，维数 $d_V=p^{O(1)}$，投影 $\pi:V_p\to\mathbb F_p^b$，$1\le d_V/b\le C_{\rm dim}$。记列上的输入截面为 $F^-_\alpha$，行上的输出截面为 $F^+_{ij,\omega}$。它们都是 $\pi$ 的右逆。用不带 $\alpha,\omega$ 下标的符号表示按列表编号放成的块对角映射。存在分解 $R_{ij}=Q_{ij}P_0$，在中间列表用未平移的 $m_+$ 个截面组成 $F^0$。对固定 $i,j$ 简写
$$
 \begin{aligned}
  A_{\rm in}&=(R_{ij}\otimes I_{V_p})F^-,&
  B_{\rm out}&=F^+_{ij}(R_{ij}\otimes I_b),&
  A_{\rm mid}&=(Q_{ij}\otimes I_{V_p})F^0(P_0\otimes I_b),\\
  E_{ij}&=A_{\rm in}-A_{\rm mid},&&
  E'_{ij}=A_{\rm mid}-B_{\rm out}.
 \end{aligned}
$$
于是两种差逐块投影到 $\pi$ 均为零，要求
$$
 \operatorname{codim}\bigcap_i\ker E_{ij}\le Db\,\exp(-\lambda\mu F/N),\qquad
 \operatorname{rank}E'_{ij}\le Db\,\exp(-\lambda B_+ F/(2N)). \tag{6}
$$
给定输出符号组 $\omega$，有共同的线性解码 $\mathcal D_\omega$。对 (3) 的左边，分别把 $[Z^\delta]$ 后取出的列向量写成 $u_{i,\delta}$，右边写为 $v_{i,\delta}$。若 $x=\bigotimes_j x_j$，除了至多 $\beta N$ 个例外外 $x_j\in\operatorname{im}F^+_{ij,\omega_j}$，则
$$
            \mathcal D_\omega(x\otimes u_{i,\delta})
            =\pi^{\otimes N}(x)\otimes v_{i,\delta}. \tag{7}
$$
V 第 4.2 节的证明逐列适用。具体地，用 ABC 引理 5.2 取 $Q=4$ 的符号矩阵，将 $z_i$ 变为 $N$ 个有符号和 $y_{ij}$，中心掩码为 $\tau_{ij}=I+y_{ij}E_{1,3}$。输出截面取在 $\tau_{ij}\omega_j$，输入和中间取在未平移的掩码。$C_* T\le cNq$，故可对同一 $\mathcal G$ 用 ABC 引理 5.1 极化。把各通道变量换成 V 所用正规形 $N_{\rm nf}(\omega_j^{-1}L_j)$ 的中心元，乘投影的单项式后每通道 Carnot 次数至多 $(s^2+sa)qp\le L_0qp$。按 ABC 引理 6.2，截面内只需权重 $aqp$ 的泛函，例外可用权重至 $L_0qp$ 的泛函张成。总权重至多 $(a+\beta L_0)Nqp<\rho Tp$，配对即可用 (3)。因此不同列的中心、目标输出编号和两类列数可以不同。

### 3.2 重新检验插值参数

使用 V 第 4.3 至 4.7 节的列表和复合次序。先从 $L_-$ 扩张到 $L_+$ 得共同的 $P_0$。从 $L_+$ 沿比值 $r_0$ 的网格，取首次分别不小于
$$
                S\mathfrak m^{-40},\qquad S\mathfrak m^{-32},\qquad S\mathfrak m^{-\eta/2}
$$
的三点 $L_{\rm sk},L_b,L_{\rm end}$。$\mathfrak m$ 充分大再取 $k$ 充分大，则 $L_+<L_{\rm sk}<L_b/2<L_b<L_{\rm end}$。V 式 (4.15) 中外部扩张用 $L_+\to L_b$，内部用 $L_{\rm sk}\to L_{\rm end}$，匹配中心平移后按平移后的列表逆向走。缓冲盒用 $L_b$。目标的 $\log^+|y_{tj}|\ll\theta S$ 可小于 $L_{\rm end}/2$，所以中心平移不匹配的比例至多 $\exp(-L_{\rm end})$。缓冲盒两次接合至多损失 $O(\exp(-L_b/2))$。

* 取 $\chi=\mathfrak m^{-3}$。V 式 (4.11) 的 $\sigma_L$ 取
  $$
      e^{-L/32}+e^{-L_*/32}\sqrt{L/L_f}+\chi_L .
  $$
  $L_f$ 是该段正向扩张的终点，$P_0$ 取 $L_*=L_-$，其余取 $L_*=L_+$，仅内部扩张取 $\chi_L=\chi$，其他取零。单独修补用 $\sigma=\chi$。由 (4)，固定 $\mathfrak m$ 时 $\min q\sigma\gg_{\mathfrak m}\sqrt S$，$\max\sigma$ 可随 $\mathfrak m$ 变大任意小。故 V 式 (4.9) 成立，节点数 $m$ 和阶数 $\nu$ 满足 $m\nu\le3L_0q/\sigma\le S^3$，所有 $\ell$ 大于 $m$。按 V 式 (4.13) 求和，各段原始误差除以 $Db$ 后至多 $\exp(-L_*/(64s))$。事实上两项指数和由首项的常数倍控制，平方根项有界几何求和，内部额外代价为 $O(F\chi)$，因为 $L_{\rm end}/L_{\rm sk}\le r_0\mathfrak m^{40}$，且 $F\chi=o(\exp(-L_+/(64s)))$。每段每通道的行和高度至多 $O(e^{L_*/32} q L_f)$，是 V 第 4.4 节的同一求和。列表长度按各步 $\#\mathcal X_L\#\mathcal X_{r_0 L}m\nu$ 的乘积，再乘缓冲盒大小和修补重复数，$\log D=O_{\mathfrak m}(S+\log^2 S)$。
* 对辅助 $(t,\ell)$，从目标 $t$ 的内部段出发，把各 Hermite 块起点和位移改为模 $\ell^2$ 的小代表。若位移从 $u_0$ 改为 $u$，按 V 引理 4.2 用 $(u_0-u)^j\bmod\ell^{b_s}$ 的非负代表乘平移矩阵 $R_{u+Z}$ 的 $Z^j$ 系数再求和，$0\le j<b_s$。在单项式坐标下变换为幺三角，故可逆。各 $\ell$ 处整并在指定素数处有要求的同余。按该引理证明，每节点至多最后 $b_s$ 阶使误差行空间增大，新增相对秩至多 $C_{\rm dim}b_s/\nu\ll N\mathfrak m^{-9}<\chi$。同层联合行和高度至多
  $$
    30m\nu\log(2+m+\max |u|)+ b_s\max_\ell\log\ell . \tag{8}
  $$
  有限位用共同分母 $(m!)^{2\nu}$，无穷位取最大行和，均不乘标签数。
* 原置换的匹配边在改动后两端仍模 $\ell^2$ 相等，包括端点，因为 $z_{t,\ell}\equiv z_t\bmod\ell^2$。原来不匹配的边保留原代价。缓冲前，两端掩码的对数大小为 $O(S\mathfrak m^{-40})$，因为 $k\log S=o(S)$，$\mathfrak m$ 已固定。对匹配边用 V 第 4.6 节修补。两掩码之商分成常数个第一上对角线移动，步长都被 $\ell$ 整除，中心元用 $\ell$ 与该项除以 $\ell$ 的交换子。中间掩码及位移的对数大小仍为 $O(S\mathfrak m^{-40})$，因此共轭节点偏移的对数大小可小于 $L_b/2$。修补中每步用 $u_0=0,\ \sigma=\chi$ 的修正矩阵，加、去节点偏移的置换互逆，故整步模 $\ell^{b_s}$ 为单位阵。边界代价 $O(e^{-L_b/2})$，每层新增相对秩 $O(\chi+e^{-L_b/2})$。
* V 第 4.7 节的重复与重排只涉及共同盒和各层尺寸。各目标中心匹配的置换可以不同，逆向列表仍按去程编号，输出先去掉中心平移再编号。因中心平移可与缓冲掩码交换，外侧与接合矩阵可选成相同。内部目标也在同一修补重复数上操作。于是 $P_0$、端点编号对全部标签相同，原矩阵与修补后的矩阵在相同基底有上述同余。$Q_{ij}$ 的原始相对误差至多 $4e^{-\lambda B_+F/N}$ 加中心、缓冲及修补误差 $O(e^{-L_{\rm end}}+(1+F)e^{-L_b/2}+F\chi)$，合计至多 $e^{-\lambda B_+F/(2N)}$。$P_0$ 的相对误差至多 $e^{-\lambda\mu F/N}$，且在所有标签上共用。按 V 式 (4.8) 即得 (6)。
* 对所有通道求和。目标的联合高度至多
  $O(T e^{L_+/32}(L_++L_b+L_{\rm end}))$。辅助外侧为 $O(T e^{L_+/32}(L_++L_b))$，内部含修补按 (8) 至多
  $$
        O\big(FN(q\chi^{-1}S\mathfrak m^{-40}+ b_s\log S)\big).
  $$
  同一层各目标共用节点数和阶数，较短的移动词可用零位移补齐。以上常数不依赖 $\mathfrak m$。先取充分大的 $\mathfrak m$，再用 $\log S=o(S)$，得 (5)。

## 4. 给普通展开加两个相同的向量

令 $d=(l+1)(J+1)$，$V(x,y)=(x^a y^b)_{0\le a,b<d}$。在 $A,L,M,T_0$ 分别放 $\alpha,x_0,y_0,\omega$，$x_0,y_0\in[D]^N$，逐坐标使用掩码映射，定义
$$
 (W_i)_{\alpha,x_0,y_0,\omega}
   ={\bf1}_{\alpha=m^-(x_0)}{\bf1}_{\omega=m^+(y_0)}
                     \prod_{j=1}^N(R_{ij})_{y_{0j},x_{0j}} .
$$
为避免混淆，$x_0,y_0$ 只表示列表编号。若 $P$ 是列向量多项式，定义
$$
 \mathcal T_i(P,r)=W_i\otimes
 \sum_{|\gamma|\le r} e_\gamma^{(M)}\otimes [Z^\gamma]
       \big(V(z'_i+Z)^{(A)}\otimes V(z'_i+Z)^{(L)}
                                      \otimes P(z'_i+Z)^{(T_0)}\big).
 \tag{9}
$$
$V$ 只读前两个坐标。两个 $V$ 和 $P$ 用**同一组增量**，对乘积只取一次系数。堆叠时在 $M$ 保留 $t$，置
$$
 C_j=\mathop{\mathrm{stack}}_{t}\mathcal T_t(S_j,j_0)\quad(j=1,2),\qquad
 U_\ell=\mathop{\mathrm{stack}}_t\mathcal T_{(t,\ell)}(S_1-S_2,J).
$$
令 $U$ 在 $M$ 堆叠所有 $U_\ell$。用第 3 节的矩阵同余和普通 Taylor 平移即可得到[多位置引理](words.md)的 (b)。具体说，在每个 $t$ 的 $\gamma$ 坐标上乘
$$
      \binom{\gamma}{\delta}(z'_t-z'_{t,\ell})^{\gamma-\delta}
            \qquad (|\delta|\le j_0,\ \delta\le\gamma)
$$
再对 $\gamma$ 求和，遗漏的各项至少有 $J+1-j_0$ 个坐标差，$2(J+1-j_0)\ge b_s$。这只在 $M$ 操作。后面将证明该引理的 (c)、(d)，高度 (a) 在[应用](finite.md)中另验。

记
$$
 \begin{split}
 P_W&=d_-N\log m_-+\lambda_h N\log D+d_+N\log m_+,\\
 P_{\rm tag}&=w\log(m_0 T^2)+d_+\log T^3,\qquad
 P_{\rm ref}=P_W+P_{\rm tag},\qquad Q=s_A N\log b.
 \end{split} \tag{10}
$$
以下将 $P_{\rm ref}$ 用作多位置引理的 $P$。$O(1)$ 均可依赖第 1 节选 $\mathfrak m$ 之前的常数，不依赖 $\mathfrak m,k,H,p$。

### 4.1 生成乘积系数的上界

先忽略 $W_i$，假定标签 $i$ 已在 $M$。对任意标签堆叠，生成 (9) 右边的普通展开部分只需增加
$$
              w\log(k^2T^2)+d_+\log T^3+O(1). \tag{11}
$$
具体地，先将 $P$ 按后三个变量展开，单项式编号 $\nu$ 共 $O(T^3)$ 个，系数为列向量 $P_\nu(x,y)$。对
$$
       V(x,y)^{(A)}\otimes V(x,y)^{(L)}\otimes P_\nu(x,y)^{(T_0)}
$$
在两个变量上分别作普通插值。每个变量次数为 $O(kT)$，取总共 $O(k^2T^2)$ 个网格节点足够。给四点共享节点编号，值为 $w$ 乘节点数的对数。$A,L$ 局部生成该点的向量，$T_0$ 再用与 $M$ 共享的 $\nu$ 生成 $P_\nu$ 的值。$M$ 用 $i$、节点、$\nu$ 生成所需的 Lagrange 基式乘后三变量单项式在 $z'_i$ 处的所有系数，保留 $\gamma$。因此整个构造只需共享节点及一条 $\nu$ 线，可以同时用于单个张量和带 $M$ 处标签的任意其他因子。所有节点可先在有理数上取，充分大的剩余特征下也适用。由 $m_0\ge\theta^2 k^2/2$，(11) 至多 $P_{\rm tag}+2w\eta F+O(1)$。

若 $i$ 已固定，可以将 (11) 降为
$$
                    w\log T^2+d_+\log T^3+O(1). \tag{12}
$$
先对每个因子在该中心展开。对 $V$ 和 $P$ 的前两个增量分别截到次数 $J$，对 $P$ 的后三个增量也截到 $J$。不影响所求项。乘积在前两个增量中各次数至多 $3J$，对这两个增量插值，节点总数只需 $O(T^2)$。这一步使用固定中心，不能用相同节点值代替不同中心的向量。

至于 $W_i$，从 $L$ 发 $x_0$ 到 $M$，同时发输入符号到 $A$。在 $M$ 局部生成标签、$y_0$ 及各矩阵系数，再发送输出符号到 $T_0$，总费用为 $P_W$。加 (11) 和 (1) 得
$$
 \mathsf H(C_1),\ \mathsf H(U)\le P_{\rm ref}+(\epsilon/2)E .
 \tag{13}
$$

### 4.2 从系数还原平移位置

先对单个固定 $\ell$ 的 $U_\ell$，在 $T_0$ 只留 $S_1$ 的行。由 (2)，可把每个 $[Z^\delta]S_1(z'_{t,\ell}+Z)$ 送到 $e_t\otimes e_\delta$。在 $A,L$ 两处也可各自把
$$
    [Z_1^{a_1}Z_2^{a_2}]V(X_i+Z_1,Y_i+Z_2)
                \longmapsto e_t\otimes e_{(a_1,a_2)} ,
       \qquad 0\le a_1,a_2\le J .
$$
这两个线性映射分别由一元 Hermite 插值的张量积给出，因为每边至多 $l+1$ 个不同中心，$d=(l+1)(J+1)$。只取实际存在的目标不影响线性无关性。$M$ 早已有 $t$。于是四处各保留了 $t$，直和中除 $W_i$ 外的因子为
$$
 \sum_{\substack{a',b'\in\mathbb N^2,\ \delta\in\mathbb N^5\\
              |\bar a'+\bar b'+\delta|\le r}}
     e_{a'}^{(A)}e_{b'}^{(L)}e_{\bar a'+\bar b'+\delta}^{(M)}e_{\delta}^{(T_0)} ,
 \tag{14}
$$
其中横线指后补三个零，省略张量积号。此处 $r=J$，后面也会用 $r=j_0$。

取 $d_0=\lfloor j_0/10\rfloor$，在 $A,L,T_0$ 各自限制每个分量小于 $d_0$。因九个分量的和至多 $9(d_0-1)\le j_0$，截断不再删项。$M$ 保留后三个分量，得一条 $d_0^3$ 的 $M,T_0$ 线。对前两个分量，在 $M$ 将 $e_{(a,b)}$ 送到各个网格点 $(u,v)$ 的值 $u^a v^b$，每边用 $d_0$ 个不同数。这样在 $A,L,T_0$ 各自产生 $(u^a v^b)_{a,b<d_0}$，用 Vandermonde 逆在三处都可读出相同的节点编号。所得四点共享节点值为 $w\log d_0^2$。连同 $t$ 的直和及后三个分量，贡献至少 $P_{\rm tag}-O(1)$，直和的各块再分别加 $\mathsf H(W_i)$。此处和 (11) 形成了上下两个方向的估计。

### 4.3 一个固定标签的矩阵部分

关键是对一个已知的 $i$ 求下界。加点 $A'=(-2,t_0)$，写 $\tilde s=|A'M|=2+\lambda_h$，$w'$ 为三角形 $A'MT_0$ 的半周长。把 $A$ 的输入符号移到 $A'$ 需 $d_- N\log m_-$，从 $L$ 传纤维内编号需 $2N\log(D/m_-)$，不保留原来的 $A,L$ 指标。于是在 $A'$ 已有 $x_0$。在该处对固定矩阵 $\bigotimes_j R_{ij}$ 作逆转置，得到和 $M$ 相同的 $y_0$。将 $y_0$ 拆成输出符号及纤维内编号，得到三点共享的输出符号以及 $A',M$ 的纤维内编号线。减去两笔费用，得
$$
 \mathsf H(W_i)\ge (2-d_-)N\log m_-+\lambda_h N\log D+
                              (w'-\tilde s)N\log m_+ .
$$
这里直和只用 $A',M,T_0$ 三点，$A,L$ 的剩余维数均为 1。由
$$
 d_+-(w'-\tilde s)=\tfrac12(f(G_0)-f(G_0+\tilde s))
                  \le\tilde s t_0^2/(4G_0^2),
$$
损失至多
$$
    P_W-\mathsf H(W_i)\le
      \left(2(d_--1)\mu+\frac{\tilde s t_0^2}{4G_0^2}2B_+\right) F
              < E/10^4. \tag{15}
$$
以上也适用于任意充分大的 $p$ 下的 $\mathsf H_p$，加上 $o_{p\to\infty}(1)$。由 (14)、(15) 得 $\mathsf H(U_\ell)\ge P_{\rm ref}-(\epsilon/2)E$，完成 (c)。

## 5. 证书素数处的检验

以下用 ABC 命题 9.4，固定所有有理数据后才让 $p$ 增长，省略 $o_{p\to\infty}(1)$。所有格式均为 $p^{O(1)}$，计算次数有独立于 $p$ 的有限上界，点集也可预先固定。检验在 $A,T_0$ 间加 $d_V^N$ 的线，费用为 $Q+s_A N\log(d_V/b)\le Q+O(1)$。在 $A$ 按 $\alpha$ 对该端作 $\bigotimes_j (F^-_{\alpha_j})^{\mathsf t}$，在 $T_0$ 处把另一端及多项式行按 $\omega$ 送入 $\mathcal D_\omega$，保留两种掩码及 $V$ 对应的全部坐标。记为 $\mathrm{Act}$。

把每个通道的 $A_{\rm in}$ 换成 $B_{\rm out}$ 得理想输出。由 (7)，辅助的理想输出为零，目标 $C_1$ 的理想输出 $I$ 为在 (9) 中把 $S_1$ 的各个系数分别换成 $e_{t,\delta}$，再乘 $A,T_0$ 间的 $b^N$ 线。这里先固定 $V$ 两因子的增量指标，再对 $S_1$ 的剩余增量指标使用 (7)。于是 $I$ 可照第 4.2 节取 $r=j_0$ 读出 $t$ 和 (14)。由 (15)，
$$
             \mathsf H_p(I)\ge P_{\rm ref}+Q-(\epsilon/2)E. \tag{16}
$$

### 5.1 解码前的两组误差

先不生成普通展开部分和掩码副本。对目标的堆叠，或对限定至多 $\mathfrak m^2$ 个素数的辅助堆叠，按标签在 $M$ 保留编号。把每通道的两个列表编号放在 $L,M$，输入的 $b$ 指标在 $(0,0)$，输出的 $d_V$ 指标在 $(\lambda_h,0)$。对这个矩形用 ABC 推论 10.3，
$$
         \mathsf H_p\le\lambda_h\log r_h+t_0\log r_v ,
$$
其中 $r_h$ 是左右切分的秩，$r_v$ 是上下切分的秩，零项直接略去。

在每通道先展开 $A_{\rm in}=A_{\rm mid}+E_{ij}$。分成使用 $E_{ij}$ 的通道超过 $\beta N/2$ 和不超过 $\beta N/2$ 两类。

**第一类。** 保留其余位置的 $A_{\rm mid}$，把这一类连同所有标签作为一个张量。由 (6)，对每种模式，使用 $E_{ij}$ 的通道都通过一个独立于标签的共同商空间。在左右切分中，左边正好是这些映射的输入，故张量积取维数的积即可，求和至多有 $2^N$ 个模式。在上下切分中，每块在 $m_-$ 个输入截面和 $m_+$ 个未平移截面的张成空间内，这也与标签无关。因此
$$
 \log r_h\le N\log(Db)+N\log2-\lambda\mu\beta F/2,\qquad
 \log r_v\le N\log(m_-+m_+)\le 2 B_+ F+O(1).
$$
所以矩形上界至多
$$
          \lambda_h N\log(Db)-40c_0\mu F+O(1). \tag{17}
$$
用了 $2B_+t_0\le c_0\mu/500$。

**第二类。** 在余下通道展开 $A_{\rm mid}=B_{\rm out}+E'_{ij}$。若两类差合计至多 $\beta N$ 个，则对每个固定的列表输入、输出和输入向量，(7) 可用于其各个纯张量。辅助结果全为零，目标中有任一差也为零，因为 $\pi$ 在每个差上为零。无差的项已经计入 $I$。其余模式均含超过 $\beta N/2$ 个 $E'_{ij}$。现在先**固定一个标签**。与第一类相同地按秩求和，此时可用平移后的 $m_+$ 个截面，得
$$
 \log r_h\le N\log(Db)+N\log3-\lambda B_+\beta F/4,\qquad
 \log r_v\le N\log(m_-+2m_+)\le2B_+F+O(1).
$$
矩形上界至多
$$
          \lambda_h N\log(Db)-20c_0 B_+ F+O(1). \tag{18}
$$

### 5.2 加回指标并求和

将两个下边指标分别移到 $A,T_0$，从 $L,M$ 向 $A,T_0$ 发送掩码，代价至多
$$
         N\log b+G_0 N\log d_V+d_- N\log m_-+d_+N\log m_+ .
$$
加上 $\lambda_h N\log(Db)$，正是 $P_W+Q+G_0N\log(d_V/b)$，最后一项为 $O(1)$。生成普通展开部分后，只需在 $T_0$ 局部解码。

* 第一类对全部标签一起用 (11)，所以相对 $P_{\rm ref}+Q$ 的增量至多 $(-40c_0\mu+2w\eta)F+O(1)$。
* 第二类对单个标签用 (12)，再按普通和给所有标签加至多 $w\log(m_0\mathfrak m^2)$。$w\log m_0$ 已算在 $P_{\rm tag}$ 中，故相对 $P_{\rm ref}+Q$ 的增量至多 $(-20 c_0 B_++2w)F+O(1)$。

由第 1 节常数，$c_0\mu>1000e$，$c_0 B_+>1000w$。普通和相加再加 $w\log2$ 仍有
$$
 \max\left(
   \mathsf H_p(\mathrm{Act}(C_1)-I),
   \ \max_{1\le |D'|\le\mathfrak m^2}
     \mathsf H_p\left(\mathrm{Act}\left(\mathop{\mathrm{stack}}_{\ell\in D'} U_\ell\right)\right)
       \right)\le P_{\rm ref}+Q-100 E .
$$
对 $I=\mathrm{Act}(C_1)-(\mathrm{Act}(C_1)-I)$ 用普通和上界，结合 (16) 和 $w\log2<\epsilon E/2$，得到 $\mathsf H_p(\mathrm{Act}(C_1))\ge P_{\rm ref}+Q-\epsilon E$。这就验证了多位置引理的 (d)。
