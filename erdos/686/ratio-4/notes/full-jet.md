# 保留展开中连续多项得到的重数下界

沿用[配对点与重数](multiplicity.md)的记号。设有一列长度 $k\to\infty$ 的解，令
$$
 P=(n,m),\quad H=\log n,\quad K=\log(2k),\quad S=kH,\quad
 G=P_k(n),\quad P_a(X)=\prod_{i=1}^a(X+i).
$$
对每个素数 $p>2k$ 且 $p^{a_p}\parallel G,\ a_p>0$，有唯一的 $i_p,j_p\in[1,k]$ 使
$$
 T_p=(-i_p,-j_p),\qquad \Delta_p=P-T_p\in p^{a_p}\mathbb Z^2 .
$$
只用到这些素数。由[距离下界](gap.md)及[格点权重](boxes.md)，有 $K=o(H)$，$n/k<m-n<2n/k$，且 $\sum_{p>2k} a_p\log p=(1+o(1))S$。下文 $h$ 表示系数绝对值之和的自然对数。

**结论。** 设 $0<\delta\le1$ 固定，$l\ge1$ 为整数，非零整系数多项式 $W$ 的次数为 $d\ge1$。设
$$
 \sum_{p>2k}\min(l,\operatorname{ord}_{T_p}W)\,a_p\log p\ge\delta l S,
 \qquad B=h(W)+d\log(3n)=o(lS).
$$
则 $t=\operatorname{ord}_P W$ 满足
$$
 \boxed{\displaystyle
       \frac t l\gg_\delta\min\left\{\sqrt H,\ \frac{lS}{B}\right\}.} \tag{1}
$$
多项式和 $l$ 都可以随解变化。[只取最低项](multiplicity.md)给出的是 $\min\{k^{1/3},H^{1/4},(lS/B)^{1/3}\}$。这里利用从 $t$ 到 $2t-1$ 的全部展开项，让平移范围始终可以取长度的固定比例。论证仍然是初等的，未经独立复核或 Lean 验证。

例如设 $R=H/K\le k^{1/3}$，在全部配对点处要求重数至少为 $l$。按[整数插值](multiplicity.md#3-代入稀疏的配对位置)，有非零 $W$ 可取
$$
 d\ll l\sqrt{kR},\qquad h(W)\ll l\sqrt{kR}\,K .
$$
**所有**满足这些条件的 $W$ 在解处的重数都有
$$
           t\gg l\min\{\sqrt H,\sqrt{k/R}\}\gg l\sqrt H .
$$
最后一步使用 $R^2 K=o(k)$。这还没有超过 $d$ 的允许上限，因为 $\sqrt{kR}/\sqrt H=\sqrt{k/K}$。

## 1. 约化为同一组高重零点

只保留 $\operatorname{ord}_{T_p}W\ge \delta l/4$ 的素数，记作 $\mathcal P$。被删去的贡献至多为 $(\delta l/4)(1+o(1))S$。令 $\epsilon=\delta/2$，则
$$
                 \sum_{p\in\mathcal P}a_p\log p\ge\epsilon S.
$$
先有 $t\ge1$，否则 $W(P)$ 是非零整数，绝对值的对数至多 $B$，且被 $\prod_{p\in\mathcal P}p^{a_p\lceil\delta l/4\rceil}$ 整除，矛盾。为统一取整，令 $b=\min(t,\lceil\delta l/4\rceil)$。

反设 (1) 不成立。取子列使 $x=t/b$ 满足
$$
 x\ge1,\qquad x^2=o(H),\qquad
 x B=o(bS),\qquad x=o(k).                                     \tag{2}
$$
先验证 $b$ 不会太小。若 $t<\lceil\delta l/4\rceil$，取 $W$ 在 $P$ 展开的任一非零 $t$ 次系数，它是 $W$ 的 $t$ 阶 Hasse 导数在 $P$ 的值，绝对值的对数至多 $B$。该导数在 $T_p$ 的重数至少为 $\lceil\delta l/4\rceil-t$，从整除性得
$$
               B\ge (\lceil\delta l/4\rceil-t)\epsilon S .
$$
所以总有 $b\gg_\delta l$。再用 $B\ge dH\ge tH$ 和 $xB=o(bS)$ 可得 $x^2=o(k)$，特别有 (2) 的末式。

同时把 $W,t,b,B$ 换成它们的同一倍率版本，即 $W^q,qt,qb,qB$。系数和范数对乘法次乘，$qB$ 仍是上界，(2) 不变，且所有 $\mathcal P$ 上的重数都至少为新的 $b$。可假设 $\epsilon b\ge10^5$。

令 $Z=(Z_1,Z_2)$，写
$$
       F(Z)=W(P-Z)=F_t(Z)+F_{t+1}(Z)+\cdots,\qquad F_t\ne0 .
$$
下标表示齐次分量。注意 $h(F)\le B$。对每个 $p\in\mathcal P$ 有 $\operatorname{ord}_{\Delta_p}F\ge b$。即使 $F_t$ 的所有系数都被 $p$ 整除，后面的推理也成立。

## 2. 插值条件要联立各阶

取整数
$$
 L=\lceil10^5t/\epsilon\rceil,\quad U=\lfloor\epsilon t/100\rfloor,\quad
 J=\lfloor\epsilon b/100\rfloor,\quad
 r=\left\lfloor\frac{\epsilon kt}{100L}\right\rfloor,\quad
 N=k+r,\quad M=L+U+2,\quad D=NM .
$$
于是 $r\asymp_\delta k,\ r\le k/10,\ D\asymp_\delta kt$，且
$$
                  D-kL=rL+N(U+2)\le\epsilon kt/20 .
$$
令 $B_i=P_i/i!$，含 $B_0=1$，并记 $\mathcal L=\operatorname{lcm}(1,\ldots,N)$。按[多阶插值式 (3)](layers.md#2-分层插值与分母)取
$$
 A(X,Y)=(N!)^M
 \sum_{\substack{L\le a+c\le L+U\\0\le i,j<N}}
       z_{acij} B_N(X)^a B_N(Y)^c B_i(X)B_j(Y) .                \tag{3}
$$
令 $A_{sv}(Z)=A(-s+Z_1,-v+Z_2)$。对 $1\le s,v\le N$，在总次数 $<L+t$ 的截断中要求
$$
   \frac{\mathcal L^{L+t}}{(N!)^M}\,A_{sv}(Z)
                  \equiv F(Z) Q_{sv}(Z)\pmod{(Z_1,Z_2)^{L+t}}, \tag{4}
$$
其中每个 $Q_{sv}$ 只含 $L-t,\ldots,L-1$ 次项。两边在 $L$ 次以下自动为零。左边各个需要的系数都是关于 $z_{acij}$ 的整数线性式，矩阵元绝对值至多为 $\exp(O(kL))$。这是因为 $B_i(-s+Z_1)$ 的 $q$ 次系数分母整除 $\mathcal L^q$，系数和至多为 $e^{N+1}$，且 $\log\mathcal L=O(N)$，详见所引文章第 2 节。

在 $L+e$ 次上，右边是 $\sum_{i=0}^e F_{t+i}(Q_{sv})_{L-t+e-i}$。若 $Q_{sv}\ne0$，其最低次项乘 $F_t$ 不会被较高项抵消，故右侧乘法映射在指定空间上单射。对每个格点，方程数减去商的未知数个数为
$$
                \sum_{e=0}^{t-1}\big((L+e+1)-(L-t+e+1)\big)=t^2 .
$$
令 $A_1,A_2,A_3$ 依次为 $z$ 的个数、所有商的系数个数、方程数。于是
$$
 A_1=N^2\sum_{h=L}^{L+U}(h+1)>2N^2t^2,\qquad
 A_3-A_2=N^2t^2,\qquad A_2\ll_\delta A_1 .
$$
可以在 (4) 中让 $z$ 和商的系数都取整数，得到
$$
              A\ne0,\qquad \mathcal B:=\log\sum |z_{acij}|
                                        \ll_\delta kt+B .       \tag{5}
$$
具体地，记 $B_1=CkL,\ B_2=B+C\log(2kL)$，取充分大的绝对常数 $C$。比较 $0\le z_{acij}\le e^T$ 与取值在 $[0,e^{T+B_1-B_2}]$ 的商系数。每条方程两侧之差的可能值至多 $e^{T+B_1}$，这里 $C$ 同时吸收左侧的行和及计数常数。取 $T\ge B_2$ 满足
$$
             (A_1+A_2-A_3)T>(A_3-A_2)B_1+A_2B_2
$$
即可由抽屉原理得到非零整数解，且 $T\ll_\delta kt+B$。商的单射性保证 $z$ 不全为零，(3) 各项有不同的最高次单项式，故 $A\ne0$。此处保留整数商是为了在下一步避免除以 $F_t$ 的系数。

## 3. 在每个平移点保留 $t$ 阶额外整除性

取 $0\le u,v<r$，$P'=(n-u,m-v)$。记 $A^{[\nu]}$ 为多重指标 $\nu$ 对应的 Hasse 导数，即以两个增量为变量展开后提取相应单项式的系数。令 $z=|\nu|<J$。

对每个素数 $p$ 都有
$$
           v_p\big(A^{[\nu]}(P')\big)\ge(L-z)v_p(G).             \tag{6}
$$
事实上，(3) 清分母后每个乘积含至少 $L$ 个 $P_N(X)$ 或 $P_N(Y)$ 因子，余下系数都是整数。求导至多触及其中 $z$ 个，未经求导的每个因子在 $P'$ 代入时都包含原题相应的整段。

若 $p\in\mathcal P$，再取 $s=i_p+u,\ v'=j_p+v$，于是 $P'=(-s,-v')+\Delta_p$。在 (4) 取这个格点，差
$$
           E_{sv'}=\mathcal L^{L+t} A_{sv'}/(N!)^M-F Q_{sv'}
$$
是 $p$ 进整数系数多项式，因为 $p>2k>N$。每一项的总次数至少是 $L+t$，故 $E_{sv'}^{[\nu]}(\Delta_p)$ 的赋值至少为 $(L+t-z)a_p$。另一方面，$z<J\le b$，所以 $(FQ_{sv'})^{[\nu]}(\Delta_p)=0$。归一化因子是 $p$ 进单位，这就把 (6) 换成
$$
       v_p\big(A^{[\nu]}(P')\big)\ge(L+t-z)a_p
                              \qquad(p\in\mathcal P).           \tag{7}
$$
若只知道 $F_t$ 在模 $p^{a_p}$ 下取零，不能据此多拿到 $t a_p$ 的赋值。这里用的是在 $\Delta_p$ 处整个 $F$ 及其相应导数精确等于零。插值时只需其到 $2t-1$ 次为止的系数。

若有一个所求导数值非零，由 (6)、(7) 可得
$$
  \log|A^{[\nu]}(P')|
        \ge(L-z)\log G+\epsilon t S
        \ge L S+0.99\epsilon t S .
$$
由 (3) 直接在 $P'$ 处展开，用 $(3n)^N$ 控制每个清分母的因子 $(N!/i!)P_i$ 在平移后的系数和，得到
$$
  \log|A^{[\nu]}(P')|
       \le D\log(3n)+\mathcal B\le L S+\epsilon t S/20+o(t S).
$$
这里用了 $B=o(bS)$ 和 $D=O_\delta(kt)$。上下界冲突，故整片平移点的零点重数都至少是 $J$。

## 4. 排除整片平移点同时消失

现在可直接用[多阶插值第 4 至 7 节](layers.md#4-排除由直线承担大部分重数的情形)的结果式论证。为说明对参数的依赖，逐项检查所需的界。

* (3) 正是该文使用的整系数形式。$N\asymp k,\ D=NM,\ r\asymp_\delta k,\ r\le k/10$。因此 $r^2\gg k$ 及 $(U+1)/M\ll_\delta r/k$ 都成立，保证第 6 节关于相同因子的平均估计仍是 $O_\delta(D^2/k)$。
* 由 (2)、(5)，$D/(r^2J)\ll_\delta x/k=o(1)$，且
  $$
   \frac{D+\mathcal B}{rJH}\ll_\delta \frac{x}{H}+\frac{B}{bS}=o(1).
  $$
  因此第 4 节的直线因子提供的总重数是 $o(r^2J)$。第 5 节按平移后相同的非线性因子分组时，每组总权重至多 $D=o(r^2J)$。
* 按第 5、6 节，存在整数平移 $w$，使 $\operatorname{Res}_Y(A(X,Y),A(X+w_1,Y+w_2+Z))$ 的首个非零 $Z$ 系数出现在至多 $O_\delta(D^2/k)$ 次。该系数作为 $X$ 的多项式，含有只由目标横坐标组成、次数至少为常数倍 $r^2J^2$ 的首一因子。第 7 节扣去小素数后得
  $$
                           r^2J^2H\ll_\delta D^2+D\mathcal B .
  $$
  但由 (2) 得
  $$
      \frac{D^2+D\mathcal B}{r^2J^2H}
        \ll_\delta\frac{x^2}{H}+\frac{x B}{bS}=o(1).
  $$

这就得到矛盾，证明了 (1)。所用结果式估计与 $W$ 无关，施加条件前只需保证辅助式 $A$ 采用 (3) 的形式。
