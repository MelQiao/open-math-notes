# 两段导数模连乘的最优系数界

[固定阶导数的限制](jets.md)排除了系数为 $n^{o(k)}$ 的额外等式。[多项式同余](cost.md)给出了素数匹配方向上的最优系数界。本节把最优界延伸到两个起点处的导数本身。核心困难是待估的整数系数可能已经和某些导数有代数关系。这份研究稿未经独立复核或 Lean 验证。

## 1. 结论

沿着任意一列长度 $k\to\infty$ 的[原题解](README.md)，写
$$
  G=P_k(n),\quad 4G=P_k(m),\quad H=\log n,\quad S=kH,\qquad
  J_j(x)=[z^j]P_k(x+z).
$$
由[距离下界](gap.md)，$\log(2k)=o(H)$。固定 $d,e\ge1$。用 $\mathbf L$ 表示
$$
       J_1(n),\ldots,J_{d-1}(n),\quad J_1(m),\ldots,J_{e-1}(m),
$$
另写 $U=J_d(n),\, V=J_e(m)$。允许 $\mathbf L$ 为空。

固定 $q\ge1$，取整数多项式
$$
                      \Psi_i(\mathbf L,U,V),\qquad 1\le i\le q ,
$$
次数有固定上界，系数绝对值和的对数为 $o(S)$。要求形式上在 $\mathbb Q(\mathbf L)$ 上线性无关，也就是把 $U,V$ 当成两个变量时，即使允许系数是较低阶导数的有理函数，仍然线性无关。多项式本身可以随解改变。

**定理。** 取任意非零整数 $c_1,\ldots,c_q$，令
$$
           W=\sum_{i=1}^q c_i \Psi_i(\mathbf L,U,V),\qquad
           w=\frac{\log\gcd(G,W)}{\log G}.
$$
则
$$
        \boxed{\quad
          \frac1S\sum_i\log|c_i|\ge\Phi_q(w)-o(1),\qquad
          \Phi_q(w)=
          \begin{cases}
             w,&q=1,\\
             1-q(1-w)+(q-1)(1-w)^{q/(q-1)},&q\ge2 .
          \end{cases}\quad}                                       \tag{1}
$$
特别地，当 $G\mid W$ 时，乘积 $|c_1\cdots c_q|$ 至少是 $G^{1-o(1)}$。如果允许系数向量有零分量，只要它不全为零，删去零分量即可，(1) 仍成立，因为 $\Phi_q$ 随 $q$ 非增。

例如 $1,J_1(n),J_1(m)$ 的非平凡整数线性组合若要被 $G$ 整除，最大系数至少要有 $G^{1/3-o(1)}$ 大。对任意 $q$ 个满足假设的多项式，逐个给出非负整数系数上限 $M_i$，若 $\prod_i(M_i+1)>G$，同余的非零系数向量就一定存在。比较全部 $0\le b_i\le M_i$ 时的 $\sum b_i\Psi_i$ 模 $G$ 的余数并作差即可。所以当各项上限相同时，最小可行上限的对数为 $(1/q+o(1))S$。

该定理还适用于 $1,J_2(n),J_3(m)$，此时取 $d=2,e=3$。它没有直接给出 $1,J_1(n),J_2(n)$ 的同一界。后面这一组若取 $d=2$，其前两项在较低阶导数的有理函数域上已经相关。

## 2. 把系数关系在 $G=0$ 处整理好

以下反设 (1) 失败，取一列差距至少为固定正数的例子。于是
$\lambda_i=\log|c_i|/S,\ \lambda=\sum\lambda_i$ 都有界。可以固定 $w,\lambda_i$ 的极限。

### 2.1 使用的域

为同时处理随解变化的关系，在序列下标上取一个非主超滤子。具体地，把余有限集组成的滤子扩充为极大真滤子即可。两个有理数序列若在属于滤子的指标集上相等，就视为相同。所得环是域，因为非零序列在属于滤子的指标集上可逐项取逆。以下称这类指标集为大集，有限个大集的交仍是无限集。所有渐近判断在这个滤子上作出，任意有限批固定精度的要求可以在同一个大集上使用。

记 $\mathcal K$ 为其中既约分子、分母的对数正部都为 $o(S)$ 的子域。$\mathbf L,G$ 在 $\mathcal K$ 上代数无关。这由[固定阶导数的定理及其推论](jets.md)直接给出。若有关系，清去固定个分母后得到非零整数多项式，系数和对数为 $o(S)$，沿一个子列会违反所引结论。使用超滤子只为了把这些随解改变的数和关系放进一个域。最后的矛盾只涉及固定有限维矩阵，也可以在抽出通常意义下满足相应 $o(S)$ 估计的子列后读取。

令 $K=\mathcal K(\mathbf L)$。对 $\mathbf Z=(Z_1,\ldots,Z_q)$ 取所有在 $\mathbf c$ 处为零的 $K(G)$ 系数齐次多项式，生成齐次理想 $I$。先保留系数在 $G=0$ 处正则的关系，然后在 $G=0$ 处取值，得到 $K[\mathbf Z]$ 中齐次理想 $I_0$。写
$$
                             R=K[\mathbf Z]/I_0 .
$$

### 2.2 同一个单项式组能用于代入和取最低项

按固定单项式序，在各次以 $I_0$ 的标准单项式 $\mathcal E_b$ 为基，令 $M_b=|\mathcal E_b|$。下面具体核对我们需要的性质。

固定次数，在该次的形式单项式中，取系数在 $G=0$ 处正则的齐次关系，并选出若干行使它们的常数部分成为 $(I_0)_b$ 的一组基。对非标准单项式列的子矩阵在 $G=0$ 时可逆，故逆矩阵也在这里正则。可用这些行将每个单项式按 $\mathbf c$ 的实际值化成标准单项式的线性组合，系数是 $K(G)$ 中在零处正则的有理函数。若标准单项式的实际值在 $K(G)$ 上仍有非平凡关系，将其系数同乘 $G$ 的适当幂，可使全部正则且至少一个在零处非零。取常数部分就违反其在 $R$ 中的独立性。这同时证明 $M_b\ge1$。

固定有限个次数，所有这些约化都可以同乘一个 $\mathcal D(G,\mathbf L)\in\mathcal K[G,\mathbf L]$ 来清分母，且 $\mathcal D(0,\mathbf L)\ne0$。清分母后的等式在真实的 $\mathbf c,G,\mathbf L$ 处精确成立。相应的次数均为固定常数，出现的 $\mathcal K$ 系数只有固定多个。再乘一个对数为 $o(S)$ 的正整数，可在大集上使 $\mathcal D$ 和全部约化公式的系数都为整数。

如[多项式同余第 3 节](cost.md#3-先处理系数本身的关系)，标准单项式的所有因子仍然标准。写 $M=M_L,\ A_L=\sum_{s=1}^L M_{L-s}$，有
$$
 \sum_{\mathbf Z^\nu\in\mathcal E_L}\nu\cdot\boldsymbol\lambda
     \le \lambda A_L,\qquad
 M_b\sim c b^r,\qquad A_L\sim LM/(r+1),
               \quad c>0,\quad 0\le r\le q-1.                      \tag{2}
$$
后两项由对非标准单项式的有限个极小元做容斥得到。$M_b$ 非减，因为同一组单项式也是实际值在 $K(G)$ 上的一组基，乘非零的 $c_1$ 不破坏独立性。

### 2.3 乘以一个有独立系数的线性式

需要注意 $I_0$ 未必为素理想。设 $u,v$ 在 $K$ 上代数无关。在 $R\otimes_K K(u,v)$ 中，乘以
$$
                        \Xi=\sum_i Z_i\Psi_i(\mathbf L,u,v)
$$
在所有充分高的齐次次数上都是单射。

下面给出细节。把 $R$ 看成 $K[\mathbf Z]$ 上的分次模。它有有限的分次过滤，每个相邻商是某个 $K[\mathbf Z]/\mathfrak p$ 的次数平移，$\mathfrak p$ 是齐次素理想。确实，在非零的剩余模中选取湮灭理想极大的非零齐次元。若两个齐次因子的积湮灭该元而其中一个因子没有湮灭它，先乘这个因子，极大性就说明另一个因子属于原湮灭理想。这给出齐次素理想，因为在商环中可取最高非零齐次部分检验无零因子。取该元生成的子模后继续对商模操作。极大性及有限终止均由多项式环和有限生成模的升链条件保证。

若 $\mathfrak p$ 包含所有 $Z_i$，该相邻商在高次为零。否则至少一个 $Z_i$ 在商环中非零。$\Psi_i$ 在 $K$ 上线性无关，因而在这个商环的分式域上仍线性无关，这可用系数矩阵的非零子式检验。于是 $\Xi$ 在相应的整环扩张中非零，乘法是单射。逐个相邻商即得结论。由此可固定一个 $b_0$，对任何 $b\ge b_0$，乘 $\Xi^s$ 在第 $b$ 次也是单射，任意 $s\ge0$ 都可用。再作域扩张仍保持单射。

## 3. 两个最高阶量怎样在每个格点重新出现

固定一个很小的 $\delta>0$，稍后才确定。令 $l=\lfloor\delta k\rfloor,\ N=k+l$。对 $0\le u,v\le l$，用平移点 $(X,Y)=(n-u,m-v)$。引入两组辅助变量 $\mathbf Q$，写成截断多项式
$$
      A(z)=A_0+\cdots+A_{d-1}z^{d-1},\qquad
      B(z)=1+B_1z+\cdots+B_{e-1}z^{e-1}.
$$
在平移点的实际取值为
$$
   A(z)=\frac{P_N(X+z)}{P_k(n+z)}\pmod {z^d},\qquad
   B(z)=\frac{P_N(Y+z)/P_k(m+z)}{P_N(Y)/P_k(m)}\pmod {z^e}.         \tag{3}
$$
分式均在幂级数中截断。这里的整段平移只会多出两端共 $l$ 个因子。$A$ 是整系数，$B$ 的公分母可取 $P_N(Y)/P_k(m)$，各分子和公分母的对数正部至多 $l\log(3n)$。对 $p>2k,\ p^{a_p}\parallel G$，$A_0$ 和该公分母全是 $p$ 进单位。

在形式变量中定义
$$
 \begin{aligned}
     \mathfrak g&=P_N(X)/A_0,\\
     U_j^*&=[z^j]P_N(X+z)/A(z), && 1\le j\le d,\\
     V_j^*&=[z^j]\frac{4\mathfrak g\,P_N(Y+z)}{P_N(Y)B(z)},
                                            && 1\le j\le e.
 \end{aligned}                                                     \tag{4}
$$
记 $\mathbf L^*$ 为其中较低阶量。由 (3) 得 $\mathfrak g=G,\ \mathbf L^*=\mathbf L$，而
$$
        U_d^*\equiv U,\qquad V_e^*\equiv V\pmod {p^{a_p}}.           \tag{5}
$$
事实上，缺少的恰是两分母各自下一阶的项，影响正比于 $G$ 或 $4G$，所乘分数在 $p$ 处是整的。

在任一格点 $X=-a+x,\ Y=-b+y$，$1\le a,b\le N$，按 $x,y$ 总次数在有理函数域中取最低部分。$\mathfrak g$ 的次数为 1。所有 $U_j^*,V_j^*$ 的最低次数为 0，最低部分分别是
$$
 \begin{aligned}
    u_j&=[z^{j-1}]\frac{P_N(-a+z)/z}{A(z)},\\
    v_j&=\frac{4 P_N'(-a)x}{A_0 P_N'(-b)y}
                [z^{j-1}]\frac{P_N(-b+z)/z}{B(z)} .
 \end{aligned}                                                     \tag{6}
$$
这 $d+e$ 个量代数无关。事实上，$u_1$ 恢复 $A_0$，再用截断除法恢复全部 $A$。$v_1=4u_1 x/y$ 恢复 $x/y$，最后由 $v_j/v_1$ 恢复全部 $B$。因此 (6) 给出了 $\mathbf Q,x/y$ 与这些量之间的双有理变换。特别是将 $\mathbf L$ 代为 (6) 中较低阶量后，$u_d,v_e$ 仍是这两个额外的独立变量。这里保留了 $x/y$，所以第二段可将常数项规范为 1。

## 4. 局部列向量

按反设记 $\bar w,\bar\lambda$ 为极限，$\bar\lambda<\Phi_q(\bar w)$。对固定大 $L$，选 $0\le h\le L-b_0$。记
$$
              E=\sum_{s=1}^h(M-M_{L-s}).
$$
可以选 $L,h$ 使
$$
               M h\bar w-E-\bar\lambda A_L>30M.                    \tag{7}
$$
确实，先允许 $h\le L$，则 $M h\bar w-E$ 的最大值是
$\sum_{s=1}^L (M_{L-s}-(1-\bar w)M)_+$，因为 $M_j$ 非减。再限 $h\le L-b_0$，损失至多 $b_0 M$。由 (2) 和[相应的积分计算](cost.md#4-如何选择各层所需精度)，最大值除以 $A_L$ 后的极限是 $\Phi_{r+1}(\bar w)\ge\Phi_q(\bar w)$，而 $A_L/M\to\infty$。从现在起固定 $L,h$。

### 4.1 代入前先约化

对 $1\le s\le h,\ \mathbf Z^\gamma\in\mathcal E_{L-s}$，取
$$
      \mathcal D(G,\mathbf L)\,\mathbf Z^\gamma
                         \left(\sum_i Z_i\Psi_i(\mathbf L,U,V)\right)^s.
$$
按第 2.2 节把 $L$ 次单项式化回 $\mathcal E_L$，$\mathcal D$ 就是该节的公分母。所得各系数均为 $\mathcal K[G,\mathbf L,U,V]$ 中的多项式。先作这一步，再分别代入 (4) 的
$\mathfrak g,\mathbf L^*,U_d^*,V_e^*$。取同一个足够大的固定整数 $c$，对所有 $(s,\gamma)$ 乘以
$$
                              A_0^c P_N(Y)^c
$$
清掉 (4) 的全部分母，记所得为 $D_{s,\gamma}(X,Y,\mathbf Q,\mathbf Z)$。其 $\mathbf Q$ 次数至多一个固定常数 $C$，其系数和对数为 $o(S)$，因为这里只用了固定个 $P_N$ 及其固定阶的导数。

在第 3 节的平移点，令 $\mathbf Z=\mathbf c$ 并用 (3)。由第 2.2 节的精确关系，所得值等于
$$
   A_0^c P_N(Y)^c\mathcal D(G,\mathbf L)\,
          \mathbf c^\gamma\left(\sum_i c_i\Psi_i(\mathbf L,U_d^*,V_e^*)\right)^s.
$$
故对 $r_p=\min(a_p,v_p(W))$ 有
$$
                        v_p(D_{s,\gamma})\ge c a_p+s r_p .          \tag{8}
$$
$\mathcal D$ 不要求在这些素数处可逆，取整系数已经足够。

### 4.2 检查最低项的秩

在第 3 节任一格点处，$D_{s,\gamma}$ 的总次数 $<c$ 的 $x,y$ 项为零。在 $c$ 次上，取 $\mathcal E_L$ 为坐标，这些向量正是以下三步的结果。

1. 在 $R$ 中以 $\mathbf Z^\gamma$ 乘 $\Xi^s$，先把 $u,v$ 当作形式变量。
2. 将 $\mathbf L$ 换成 (6) 中的较低阶量，记作 $\mathbf l$，同时取 $u=u_d,\ v=v_e$。
3. 乘以公共因子 $A_0^c(P'_N(-b)y)^c\mathcal D(0,\mathbf l)$。

这来自 $\mathfrak g$ 的正次数和 (6)。最后的因子非零。因为 $L-s\ge b_0$，第 2.3 节表明，对同一个 $s$，这些向量在 $\mathcal K(\mathbf Q,x,y)$ 上线性无关。因此它们的相应满秩条件在大集上对**所有**格点成立。若否，可在一个大集上每次选一对使秩下降的格点，再将这些变动的整数下标及 $P_N$ 在相应位置的固定阶展开系数视为 $\mathcal K$ 元素。它们的高度对数为 $o(S)$，两个一阶系数非零，上述可逆变换与秩证明照样适用，矛盾。

### 4.3 允许的局部截断

$\mathbf Q$ 中有 $r_0=d+e-1$ 个变量。取固定 $A>C$ 作为它们的总次数上限，写
$$
                  J=\binom{A+r_0}{r_0},\qquad J'=\binom{A-C+r_0}{r_0}.
$$
取 $A$ 足够大，保证 $h(1-J'/J)<1$。再取充分大的固定整数 $B_0>c$。在每个格点的 $x,y$ 总次数 $<B_0+h$ 的截断中，只允许以下各列的线性组合，
$$
      x^i y^j\mathbf Q^\beta D_{s,\gamma}(-a+x,-b+y,\mathbf Q,\mathbf Z),
      \qquad i+j=B_0+h-s-c,\quad |\beta|\le A-C .                  \tag{9}
$$
其中 $1\le s\le h,\ \mathbf Z^\gamma\in\mathcal E_{L-s}$。这些截断列线性无关。对非平凡关系取最小的 $x,y$ 总次数，它只来自最大的 $s$，而第 4.2 节保证此时各 $\gamma$ 的系数多项式全为零。最后比较 $x^iy^j\mathbf Q^\beta$ 即得矛盾。

## 5. 全局插值和代入

仍用 $\lambda_i=\log|c_i|/S$ 的实际值。求非零整系数多项式
$$
      f(X,Y,\mathbf Q,\mathbf Z)
          =\sum_{\mathbf Z^\nu\in\mathcal E_L,\ |\beta|\le A}
                      f_{\nu,\beta}(X,Y)\,\mathbf Q^\beta\mathbf Z^\nu,
$$
其中
$$
         \deg f_{\nu,\beta}\le
                   \lfloor k(B_0+h\bar w-5-\nu\cdot\boldsymbol\lambda)\rfloor .
$$
由 (2)，未知数至少有
$$
       k^2 J\left(MB_0^2/2+
            B_0(Mh\bar w-5M-\lambda A_L)\right).                   \tag{10}
$$
在所有 $1\le a,b\le N$ 的格点要求第 4.3 节的条件。每个格点的条件数是
$$
 \begin{aligned}
    &JM(B_0+h)(B_0+h+1)/2
       - J'\sum_{s=1}^h M_{L-s}(B_0+h-s-c+1)\\
    &\hspace{25mm}\le J\big(MB_0^2/2+B_0(E+3M)\big)
 \end{aligned}
$$
对 $B_0$ 充分大成立。此处 $B_0$ 的一次项除以 $J$ 后至多是
$M/2+E+(1-J'/J)hM$。取 $0<\delta<1/(10B_0)$ 且 $\delta A<1$，由 $N\le(1+\delta)k$、(7)、(10)，未知数比条件数多出固定比例。

这里需要保证 (9) 中的乘数是整数，因为各格点的矩阵不同，逐点使用有理逆矩阵可能引入许多不同的分母。为此对每个格点都把 (9) 的所有乘数也作为整数未知数，把截断的每个系数相等作为方程。净条件数正是刚才的差。所加未知数和方程数都是 $O(k^2)$，常数只涉及已固定的量，余量仍有固定比例。矩阵元的对数正部为 $o(S)$，这是因为 $x,y$ 平移的代价至多 $O(k\log(2k))$，(9) 的次数截断固定。由[整数抽屉原理](seven.md#11-分母的大小)有非零整数解，满足
$$
                                  \log\|f\|=o(S).
$$
(9) 的列独立保证了 $f$ 本身非零。

在 (3) 的平移点取实际 $\mathbf Q,\mathbf c$，再乘 $(P_N(Y)/P_k(m))^A$ 清掉 $\mathbf Q$ 的分母，得到整数 $I$。由次数与 (3)，若 $I\ne0$，则
$$
                       \log |I|\le (B_0+h\bar w-4+o(1))S .         \tag{11}
$$
对每个 $p>2k,\ p^{a_p}\parallel G$，取格点 $a=i_p+u,\ b=j_p+v$，使局部坐标 $(x,y)=(n+i_p,m+j_p)$ 都被 $p^{a_p}$ 整除。由 (8)、(9)，完整乘积的赋值至少为
$$
                    (B_0+h-s)a_p+s r_p\ge B_0a_p+h r_p.
$$
被截去的更高次项至少给出 $(B_0+h)a_p$ 阶，因为 (3) 的分母此时是单位。由[小素数估计](boxes.md#1-记录每个素数的一次匹配)，
$$
           \sum_p a_p\log p=(1+o(1))S,\qquad
           \sum_p r_p\log p=(\bar w+o(1))S .
$$
非零时即有 $\log|I|\ge(B_0+h\bar w+o(1))S$，违反 (11)。因此所有平移都使 $f$ 取零。

## 6. 排除所有平移值都为零

还要检查代入 (3) 后的多项式是否非零。把 $X,Y$ 留作变量，按下式代入
$$
 \begin{aligned}
  A(z)&=\frac{P_N(X+z)}{G+\sum_{1\le j<d}J_j(n)z^j}\pmod {z^d},\\
  B(z)&=\frac{P_N(Y+z)/P_N(Y)}
                   {1+\sum_{1\le j<e}J_j(m)z^j/(4G)}\pmod {z^e}.
 \end{aligned}                                                     \tag{12}
$$
对每一个具体 $k$，先把 $G,\mathbf L$ 视作形式变量。它们和 $\mathbf Q$ 在 $\mathbb Q(X,Y)$ 上的代换 (12) 可逆，逆式就是 (4) 中的 $\mathfrak g,\mathbf L^*$。把 (12) 代入 $f$，暂时仍保留 $\mathbf Z$，再乘 $G,4,P_N(Y)$ 的若干固定幂清分母，必得到非零多项式。

在这个多项式中选一个 $X,Y$ 单项式，使它的系数作为 $G,\mathbf L,\mathbf Z$ 的多项式非零。所选单项式可以随 $k$ 改变。该系数关于 $G,\mathbf L,\mathbf Z$ 的次数有固定上界，各个整数系数的对数正部为 $o(S)$。所以在超滤子的域中，它给出以 $\mathcal E_L$ 为单项式、以 $\mathcal K[G,\mathbf L]$ 为系数环的非零多项式。由 $G,\mathbf L$ 在 $\mathcal K$ 上的代数无关性及 $\mathcal E_L$ 的实际值在 $K(G)$ 上的独立性，代入真实参数后它在大集上非零。这样就不需要把随 $k$ 增长次数的 $X,Y$ 多项式当成超滤子域上的通常多项式。

清分母得到的多项式在 $X,Y$ 中次数 $O(k)$，其余参数 $G,\mathbf L,\mathbf c$ 的个数与次数有固定上界，代入参数前的整数系数和对数为 $o(S)$。在 $(n-u,m-v)$ 处 (12) 恰给出 (3)，所以整片平移都让它为零。这违反[带任意参数的平移引理](joint.md#2-允许的分法与平移)。至此证明了 (1)。

## 7. 交错二项式权重的代价

置 $b_i=(-1)^{i-1}\binom{k-1}{i-1},\, C=(k-1)!$。令
$$
              D=\sum_i\frac{A(b_i)}{n+i}-\sum_j\frac{B(b_j)}{m+j}
$$
其中 $A,B$ 是次数有固定上限的整数多项式，这里不限制它们的系数。按[部分分式计算](jets.md#1-为什么一次交错二项式系数是例外)，$4GD$ 为整数，且对 $p>2k,\ p^{a_p}\parallel G$，
$$
         4GD\equiv4U A(C/U)-V B(C/V)\pmod {p^{a_p}},
             \qquad U=J_1(n),\quad V=J_1(m).
$$
$U,V$ 都是单位。把右侧按 $U,V$ 的 Laurent 单项式合并。若所有项都消失，则 $A(T)=aT,\ B(T)=4aT$，这是原来的等式。如果还有 $q\ge1$ 项，记它们的非零整数系数为 $c_i$。乘一个固定次单项式即可化为定理中的独立多项式，故
$$
      \frac{\sum_i\log|c_i|}S
          \ \ge\ \Phi_q\left(\left(1-\frac{\log\operatorname{den}(D)}S\right)_+\right)-o(1).
$$
这是因为 $p>2k$ 的既约分母少掉的阶数恰为该同余右边在 $a_p$ 处截断的赋值，小素数总贡献为 $o(S)$，分母总是整除 $4G$。$C$ 的固定幂对左边的影响也只是 $o(1)$。

例如固定 $j\ne1$ 为非负整数，取 $A(T)=aT^j,\ B(T)=bT^j$，$a,b$ 为任意非零整数。要使 $D$ 为整数必须有 $\log|ab|\ge(1-o(1))S$。这个估计允许原式给出的 $j=1,\ b=4a$ 那一条完全相消，也没有证明原题必然产生第二条相消。
