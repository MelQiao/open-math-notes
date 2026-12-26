# 所有高度的交叉公因数平方和

设 $k\ge7$，$P(x)=\prod_{i=1}^k(x+i)$，并且
$$
 n\ge0,\qquad m\ge n+k,\qquad P(m)=4P(n).
$$
取自然对数，置 $H=\log n,\ w_{ij}=\log\gcd(n+i,m+j)$。由[中心下界](README.md#1-两个中心之间的误差很小)得 $n>k,\ m<3n$。本篇是书面推导，尚未经独立审查或 Lean 验证。

**结论。** 下面两个不等式对奇偶长度都成立。
$$
 \boxed{\displaystyle
 \sum_{w_{ij}>128k} w_{ij}^2\le10^6 H^2,\qquad
 \sum_{i,j}\left(w_{ij}-\frac Hk\right)^2\le10^8 k^2 H .}           \tag{1}
$$
当 $H\ge64 k^2$ 时第二个界可以加强为
$$
 \boxed{\displaystyle
 \sum_{i,j}\left(w_{ij}-\frac Hk\right)^2\le36 k^2 H .}             \tag{2}
$$
这从[原来的估计](balance.md)中去掉了 $\log(2k)$，并给出低于原高度门槛时的限制。

例如，若 $Y\ge128k$，至多 $10^6(H/Y)^2$ 个位置对的公因数大于 $e^Y$。同一个位置可以承载几个不同的素数。$H<k^2$ 时，[分级计数](scales.md)还能将 $Y$ 的起点降到 $128\sqrt{H(1+\log(k^2/H))}$，代价是平方和界多出一个因子。另一端，若 $H\ge49 k^4$，每一对的公因数对数都至少为 $H/(7k)$，所以除至多 $\pi(k)$ 对之外，每一对都有大于 $k$ 的共同素因子。后一断言用到第 1 节中小素数的分配。

## 1. 用同一个参数处理全部素数

置
$$
 L=\operatorname{lcm}(1,\ldots,k),\quad B(X)=P(X)/k!,\quad
 Z(X)=B(X)/L,\quad z_0=Z(n),\quad T_{ij}=(-i,-j),\quad Q=(n,m).
$$
使用 $\log L\le(k-1)\log 4$。一个初等证明是将 $L_k$ 递推地用 $L_{\lceil k/2\rceil}\binom{k}{\lfloor k/2\rfloor}$ 控制。每个大于 $\lceil k/2\rceil$ 的素数幂在二项式系数中至少得到所需的一次额外贡献。奇数时用两个相等的中央系数之和不超过 $2^k$。

在 $T_{ij}$ 附近，曲线 $C:P(Y)=4P(X)$ 可用 $Z$ 作局部参数。写
$$
 d_i=(-1)^{i-1}k\binom{k-1}{i-1},\qquad
 U_i(t)=\prod_{a\ne i}(1+t/(a-i)).
$$
则 $B(-i+t)=t U_i(t)/d_i$。有 $|d_i|\mid L$，因为在 $k!/((i-1)!(k-i)!)$ 中每级素数幂至多多出一次。设 $x_i(Z)=-i+L b_i(Z)$，其中
$$
 b_i U_i(L b_i)=d_i Z,\qquad b_i(0)=0 .
$$
左侧是一次项系数为 1 的整系数多项式，逐项解出 $b_i\in Z\mathbb Z[[Z]]$。第 $(i,j)$ 支的坐标是
$$
                       x_i(Z),\quad x_j(4Z).                     \tag{3}
$$

对素数 $p$ 记 $\ell_p=v_p(L)$。若 $a_p=v_p(z_0)>0$，则恰有一个 $i$ 满足 $v_p(n+i)>\ell_p$。否则在每级 $p^a\le k$ 上，$P(n)$ 比 $k!$ 至多多一次，给出 $v_p(B(n))\le\ell_p$。同理有唯一的 $j$ 满足 $v_p(m+j)>\ell_p$。而且
$$
 v_p(n+i)=a_p+\ell_p+v_p(d_i),\qquad
 v_p(m+j)=a_p+\ell_p+v_p(4)+v_p(d_j).
$$
这来自 $U_i,U_j$ 在此处都是单位。由级数收敛且 $p\mathbb Z_p$ 内解唯一，在第 $(i,j)$ 支取 $Z=z_0$ 恰好得到 $Q$。唯一性也可将 $bU_i(Lb)$ 在两个自变量处之差提出一次差，剩余因子模 $p$ 等于 1。

把 $a_p\log p$ 记到此处，累加为 $\omega_{ij}$，其余素数不记。记 $r_{ij}=w_{ij}-\omega_{ij}$。有
$$
 kH-\log(k! L)\le\sum\omega_{ij}\le kH,\qquad
 0\le r_{ij}\le2\log L,\qquad
 \sum r_{ij}\le12k^2.                                              \tag{4}
$$
第一式因为左侧至多是 $\log z_0$，而计入的素数幂相乘整除 $B(n)\le n^k$，最后一步用 $\prod_i(1+i/n)\le2^k\le k!$。对 $a_p>0$，在唯一选定的位置上看前段就知道剩余指数至多 $2\ell_p$，其他位置至多 $\ell_p$。对 $a_p\le0$，若某个 $v_p(n+i)>\ell_p$，仍由 $U_i$ 的单位性知它至多为 $2\ell_p$。故剩余总量至多
$$
 \sum_{p\le k}\log p\sum_{a=1}^{2\ell_p}(1+k/p^a)^2
 \le4k\log k+2k^2\sum_{p}\frac{\log p}{p^2-1}\le12k^2 .
$$
例如用 $1/(p^2-1)\le 2/p^2$，从 2 起作积分比较即可。大于 $2\log L$ 的 $w_{ij}$ 一定落在某个被选中的位置，这就说明了开头 $\pi(k)$ 个例外的来由。

以下常用两种整除性。若分支 (3) 上的整系数 Laurent 级数从 $s_{ij}$ 次或更高次开始，则在 $Q$ 取值得到的赋值至少为 $a_p s_{ij}$。另一方面，若分支上的非零整系数幂级数在 $Z=z_0$ 有至少 $\mu$ 重零点，则它在 $Z=0$ 的首个非零系数被 $p^{\mu a_p}$ 整除。第二种断言可先除去开头的 $Z$ 幂，再在 $\mathbb Z_p[[Z]]$ 中连续提出 $\mu$ 次 $Z-z_0$。每次作差商都是整的，因为 $z_0\in p\mathbb Z_p$。对于来自指定格点的所有素数，首项是同一个整数，所以它的绝对值至少为 $\exp(\mu\omega_{ij})$。

## 2. 插值矩阵及其逆的高度

采用两组基，第一组为 $E_a(X)=\binom{-X-1}{a},\ 0\le a<k$，第二组为
$$
 I_b(X)=d_b B(X)/(X+b)
       =\sum_{a=b-1}^{k-1}(-1)^{a-b+1}\binom{a}{b-1} E_a(X).
$$
在 $-i$ 处 $I_b$ 的值为 $\mathbf 1_{i=b}$，展开式由二项式反演得到。$E_a$ 在任意整数处取整数，且 $E_a(-i+Lt)$ 是整系数多项式。后者由二项式加法公式和
$$
 \binom{u}{a}=\frac{(-1)^{a-1}u}{a}\prod_{j=1}^{a-1}(1-u/j)
                   \quad(a>0)
$$
得到。第 3 节也允许 $E_k$，同一论证适用。

记 $M(Z)$ 为 $k^2$ 阶方阵，第 $(i,j)$ 行、第 $(b,c)$ 列为 $I_b(x_i(Z))I_c(x_j(4Z))$。矩阵在 $\mathbb Z[[Z]]$ 上，常数项为单位矩阵。记其逆为 $N(Z)$。置 $R=e^{4k}$。方阵范数取最大行绝对值和，下标表示级数系数。则
$$
 \|M_u\|,\ \|N_u\|\le R^u,\qquad
 \left|[Z^u] E_a(x_i(Z)) E_b(x_j(4Z))\right|
                 \le e^{3k} R^u\quad(0\le a,b\le k).               \tag{5}
$$

核算如下。取 $|Z|\le2/R$，在 $|t|=\delta_i=16|d_i| L/R$ 上有 $|U_i(t)-1|\le2k\delta_i<1/10$。用 Rouché 定理比较 $tU_i(t)$ 与 $d_i Z$ 或 $4d_i Z$，得到唯一的简单根，故 (3) 在该圆盘解析，两坐标离原格点至多分别为 $\delta_i,\delta_j$。此处用到 $\delta_i\le16k2^{k-1}4^{k-1}e^{-4k}$，$k\ge7$。

当 $|t|\le\delta_i$，有 $I_i(-i+t)=U_i(t)$。对 $b\ne i$，
$$
 I_b(-i+t)=\frac{d_b}{d_i}\frac{t}{t+b-i}U_i(t).
$$
因此一维矩阵与单位矩阵之差的范数至多 $2k\max_i\delta_i+48L k2^{k-1}/R<1/5$。两矩阵的张量积与单位矩阵之差的范数小于 $1/2$，所以 $M,N$ 的范数都小于 2。两组 $E$ 的积的绝对值至多 $e^{3k}$，例如用 $(k+1)^a/a!$ 界定单个 $E_a$。由 Cauchy 估计及常数项即得 (5)。

## 3. 高度 $H\le64 k^2$ 时控制重的位置

若 $H<100k$，则 $w_{ij}\le\log(n+k)\le H+1$，第一个界自动成立。现在假定 $H\ge100 k$，置
$$
               D=\min(k,\lceil H/k\rceil).
$$
考虑次数至多 $D$、在 $E_a(X)E_b(Y)$ 基下系数为绝对值至多 $e^{16k}$ 的整数、且经过 $Q$ 的非零多项式。若有，取一个次数最小者 $F$，令 $d=\deg F$。若没有，令 $d=D$。总有
$$
                 1\le d\le k,\qquad d\le 2H/k .
$$

### 3.1 小组的平方和

任取至多 $d^2/16$ 个位置，把该组的 $\omega$ 的欧氏长度记为 $A$。断言
$$
                               A\le4H .                             \tag{6}
$$
可设 $A>0$。取 $s_{ij}=\lfloor d\omega_{ij}/(2A)\rfloor$，组外取零。则 $\sum s_{ij}^2\le d^2/4$。在次数小于 $d$ 的多项式中，令它在 (3) 的各支上前 $s_{ij}$ 个系数为零。系数基取 $E_a E_b$，共 $m_0=d(d+1)/2$ 个未知数。由 (5)，第 $u$ 阶的行的元素为绝对值至多 $e^{4k(u+1)}$ 的整数。

可用抽屉原理使非零解的系数绝对值至多 $B_0=e^{16k}$。各未知数先取 $0,\dots,\lfloor B_0\rfloor$。输入选择数大于 $B_0^{m_0}$。各行的像数至多 $3m_0 B_0 e^{4k(u+1)}$。扣去每行的 $B_0$ 后，像数上界的对数至多 $5k\sum s_{ij}^2$，因为 $\log(3m_0)\le k$。余量 $(m_0-\sum s_{ij})16k$ 更大，取两个相同像的输入之差即可。

所得多项式在 $Q$ 处由 $d$ 的选法非零，且取整数值。这个值的绝对值的对数至多
$$
            (d-1)(H+\log4)+16k+\log m_0\le dH .
$$
由第 1 节的整除性，
$$
 dH\ge\sum s_{ij}\omega_{ij}
         \ge d A/2-\sum_{\text{组内}}\omega_{ij}\ge d A/4 .
$$
这就得到 (6)。

特别地，任意至多 $1501d^2$ 个位置上的平方和小于 $770000 H^2$。若 $d\ge4$，每组可取 $\lfloor d^2/16\rfloor\ge d^2/32$ 个，至多 48032 组。若 $d<4$，直接用 $\omega_{ij}\le H+1$。

若没有 $F$ 且 $d=k$，已有所需界。若没有 $F$ 且 $d=D<k$，则 $H/d\le k$ 且 $d\ge4$。不可能有一整组 $\lfloor d^2/16\rfloor$ 个位置都满足 $\omega_{ij}>120k$，否则其欧氏长度超过 $4H$。所以这些位置也已处理完毕。

### 3.2 存在低次关系时

以下设存在 $F$。在有理数上分解
$$
                     F=U^\mu V,\qquad U(Q)=0 ,
$$
其中 $U$ 为本原不可约整数多项式，$\mu\ge1$，$U\nmid V$。只选择一个这样的因子。允许 $V(Q)=0$，也允许 $V$ 有重因子。

若 $U(T_{ij})=0,\ V(T_{ij})\ne0$ 且 $r=\operatorname{ord}_{C,T_{ij}}U\le3$，则 $F$ 在 (3) 上的首个非零项次数为 $\mu r$。由 (5)，这个整数系数的绝对值的对数至多 $(20+4\mu r)k$。在每个记到此格点的素数处，代入 $Z=z_0$ 后，因 $U(Q)=0$，该级数有至少 $\mu$ 重零点。由第 1 节的首项整除性，
$$
                    \mu\omega_{ij}\le(20+4\mu r)k .
$$
所以 $\omega_{ij}\le32k$。因此在 $U=0$ 上，$\omega_{ij}>120k$ 的位置全都属于 $U,V$ 的公共零点或 $U$ 与 $C$ 的至少四阶接触点。前者至多 $d^2$ 个。特征零下 $U$ 在复数上也无重因子，由[四阶接触的计数](bend.md)，后者至多 $1500 d^2$ 个。总数适用第 3.1 节。

### 3.3 落在所选因子之外的位置

对 $T=T_{ij}$ 满足 $U(T)\ne0$ 的位置，令 $j_T=\operatorname{ord}_T F$ 是普通二元 Taylor 展开的最低非零总次数。取任意一个该次的非零系数 $f_T$。有
$$
 \log |f_T|\le20k,\qquad
 \log\operatorname{den}(f_T)\le4d(1+\log(1+j_T)),                  \tag{7}
$$
其中 $\operatorname{den}$ 是既约正分母。第一式在两个单位圆上作 Cauchy 估计即可。为证第二式，把 $\binom{b+t}{a}$ 在整数 $b$ 处展开。对 $1\le u\le a$，$\binom{t}{u}$ 的 $t^j$ 系数是一些分母为 $j$ 个互异整数之积的分数的和，这些整数都在 $[1,d]$ 中。用二项式加法可知，单变量至多 $j$ 阶的分母都整除
$$
                 \prod_{h=1}^{\min(d,j)} L_{\lfloor d/h\rfloor}.
$$
这是因为对每级素数幂 $q$，所选整数中至多 $\min(j,\lfloor d/q\rfloor)$ 个是其倍数。对两个变量分别使用 $\log L_a\le2a$ 并求调和和即可。

有 $d! F\in\mathbb Z[X,Y]$，由 Gauss 引理 $d! V$ 也有整数系数。$j_T$ 同样是 $V$ 在 $T$ 处的阶，故 $d!f_T$ 是 $U(T)^\mu$ 的整数倍。每个记在此处的 $p^{a_p}$ 都整除 $U(T)$，因为 $T\equiv Q\bmod p^{a_p}$。置 $b_T=\sum_{p\text{ 记在 }T} v_p(d!)\log p$，从 (7) 得
$$
       \omega_{ij}\le24 k+4d\log(1+j_T)+b_T,\qquad
       \sum b_T\le\log(d!).
$$
最后只扣一次 $d!$，因为每个素数只选一个位置。

全部格点上的 $\sum j_T\le dk$。事实上先提出全部过格点的垂直直线因子，按次数每次贡献 $k$，再在每一条竖线上用一元多项式重数和不超过次数。由 $\log^2(1+j)\le j$，可得这些 $U(T)\ne0,\ \omega_{ij}>120k$ 的格点上
$$
 \sum\omega_{ij}^2\le2(32d^3 k+2\log^2(d!))\le272H^2 .
$$
这里用了 $d\le k$ 及 $d\le2H/k$。这样即使 $V$ 中某个因子的重数很高，也只需按重数的对数支付。

合并三节得到 $\sum_{\omega_{ij}>120k}\omega_{ij}^2\le771000 H^2$。若 $w_{ij}>128k$，由 (4) 有 $\omega_{ij}>120k$ 且 $w_{ij}\le1.03\omega_{ij}$，故 (1) 的第一式成立。在 $w_{ij}\le128k$ 的部分，用 $w^2=w\omega+wr$ 及 $w\le2H$，得到
$$
 \sum_{w_{ij}\le128k} w_{ij}^2\le128k\sum\omega_{ij}+2H\sum r_{ij}
                       \le152 k^2H .
$$
加上第一式，再用 $\sum(w_{ij}-H/k)^2\le\sum w_{ij}^2+H^2$ 和 $H\le64 k^2$，即得 (1) 的第二式。

## 4. 高度 $H\ge64 k^2$ 时同时指定正负阶数

由[偶数长度上界](even.md)，这里 $k$ 为奇数。置
$$
 J=\frac{\sqrt H}{2k}\ge4,\qquad T=J-1,\quad
 \bar\omega=k^{-2}\sum\omega_{ij},\quad
 A=\left(\sum(\omega_{ij}-\bar\omega)^2\right)^{1/2}.
$$
若 $A=0$ 可直接跳到第 6 节。否则取整数向量 $s$，满足
$$
 \sum s_{ij}=0,\quad \|s\|_2\le kJ,\quad \sum s_{ij}\omega_{ij}\ge kTA .
                                                                    \tag{8}
$$
具体地，将 $kT(\omega_{ij}-\bar\omega)/A$ 逐项向下取整，再给 $\omega$ 最大的若干项各加 1 使总和为零。小数部分之和是整数，在这个总量下把补偿给最大的 $\omega$ 不会降低加权和。每个分量的舍入误差至多 1，欧氏误差至多 $k$。

构造向量 Laurent 多项式 $f(Z)$，分量只含非正次幂。定义
$$
       W(X,Y,Z)=\sum_{b,c=1}^k f_{bc}(Z) I_b(X) I_c(Y).
$$
在 (3) 的各个分支上它的展开同时写成 $M(Z) f(Z)$。要求第 $(i,j)$ 项从 $s_{ij}$ 次或更高次开始。用 $q$ 简记一个格点下标，$e_q$ 表示相应的标准基向量。允许用下列向量的整数线性组合。

* 对每个格点取 $e_q$，称为 $l=0$ 的列。
* 对 $s_q<0$ 的格点以及每个整数 $1\le l\le-s_q$，取
  $$
                 [Z^{-l} N(Z)e_q]_{<0}
                     =\sum_{i=0}^{l-1}Z^{i-l}N_i e_q .
  $$
  因为 $M N=1$，乘 $M$ 后的负次部分恰为 $Z^{-l}e_q$。

所有列线性无关，可先看乘 $M$ 后的负次部分，再看常数列。只需在 $s_q>0$ 的位置要求 $0\le u<s_q$ 的系数为零。记 $b=\sum_{s_q>0}s_q\le k^2J/2$，则共 $b$ 条方程，$m_1=k^2+b$ 个未知数。第 $u$ 阶的方程中第 $l$ 类列的系数为绝对值至多 $4(u+1)R^{u+l}$ 的整数。对 $l\ge1$，用 $MN=1$ 将 $\sum_{i=0}^{l-1}M_{u+l-i}N_i$ 换成 $-\sum_{i=l}^{u+l}M_{u+l-i}N_i$，再用 (5) 即得。

取 $C_0=\exp(3k J^2)$。第 $l$ 类每个输入取 $0,\ldots,\lfloor C_0 R^{-l}\rfloor$。即使有些列只能取 0，输入数仍严格大于
$$
             C_0^{m_1}R^{-\sum_{s_q<0}|s_q|(|s_q|+1)/2}.
$$
每行的像数至多 $12(u+1)m_1 C_0 R^u$。比较两边的对数，只需
$$
 k^2\log C_0>\frac{\log R}{2}\sum s_q^2+b\log(12 kJ m_1).
$$
右侧第一项至多 $2k^3 J^2$。第二项小于 $k^3 J^2$，因为 $m_1\le k^2(1+J/2)$ 且 $\log(12 k^3 J(1+J/2))<2kJ$。取两个同像输入之差即得 $f\ne0$，各分量每个系数的绝对值至多 $2m_1 C_0$，最低幂至少 $-kJ$。

在 $v_p(z_0)>0$ 时由第 1 节的整除性，$W(n,m,z_0)$ 在 $p$ 处的赋值至少为 $a_p s_q$。在 $v_p(z_0)\le0$ 时，$I_b(n),I_c(m)$ 都是整数且 $z_0^{-1}$ 在 $p$ 处为整。如果这个有理数非零，就有
$$
             \log |W(n,m,z_0)|\ge\sum s_q\omega_q\ge kTA .         \tag{9}
$$

## 5. 为什么代入整数解不会恰好得到零

换回二项式基，写
$$
            W=\sum c_{aef} Z^{-a} E_e(X) E_f(Y),
 \qquad 0\le e,f<k,\quad 0\le a\le kJ .
$$
系数为整数，绝对值至多 $C_1=2m_1 C_0 k^2 4^k$。把每个非零项按 $D=e+f-ak$ 分组，最大组号记为 $D_*$。以下归一化对负的 $D$ 同样有效。写
$$
 D=kq+\rho,\qquad 0\le\rho<k,\qquad
                  B_D=(k!L)^q (k+\rho)!/k! .
$$
对同组里每一项，
$$
                    b_{aef}=\frac{B_D(k!L)^a}{e!f!}
                 \quad\text{是介于 1 与 }16^k\text{ 的整数}.       \tag{10}
$$
若 $e+f=\rho$，右侧是 $\binom{k+\rho}k\binom{\rho}e$。若 $e+f=k+\rho$，则是 $L\binom{k+\rho}e$。而 $B_D/B_{D-1}\le e^{2k}$，当 $\rho>0$ 时只是 $k+\rho$，当 $\rho=0$ 时是 $(k!)^2 L/(2k-1)!$。

同一组内给定 $f$ 就确定了 $e,a$。因此
$$
 L_D(t)=\sum_{e+f-ak=D} (-1)^{e+f} c_{aef} b_{aef} t^f
$$
在非空组中是非零整系数多项式，次数小于 $k$。令 $\alpha=4^{1/k}$。因 $k$ 奇，$\alpha^{(k+1)/2}/2=2^{1/k}$，后者的次数为 $k$，故 $L_{D_*}(\alpha)$ 是非零代数整数。置 $h_*=(7/2)kJ^2$。每一组在任一共轭处的逐项绝对值和至多 $4k C_1 16^k\le e^{h_*}$。最后的不等式用
$$
              \log(8m_1 k^3)+k\log64\le kJ^2/2
                           \quad(k\ge7,\ J\ge4).
$$
取代数范数得到
$$
                 |L_{D_*}(\alpha)|\ge e^{-(k-1)h_*}.
$$

在 $(n,m,z_0)$ 处，组号为 $D$ 的实际和等于
$$
       \frac{n^D}{B_D}\big(L_D(\alpha)+\epsilon_D\big),\qquad
             |\epsilon_D|\le e^{h_*}\,10 k^3 J/n .
$$
具体地，$1<m/n\le\alpha+3k/n$，$|m/n-\alpha|\le3k/n$，由逐项夹住原乘积比即得。每项除以其主项后，所得正数是
$$
 \prod_{i=1}^e(1+i/n)
 \prod_{j=1}^f\frac{m+j}{\alpha n}
 \left(\prod_{i=1}^k(1+i/n)\right)^{-a}.
$$
其对数绝对值至多 $5 k^3 J/n$，由 $H=4k^2 J^2$ 得所需误差。按 $B_{D_*}/n^{D_*}$ 归一化，低次组的全部贡献绝对值不超过 $2e^{h_*}\sum_{v\ge1}(e^{2k}/n)^v$。加上 $\epsilon_{D_*}$ 仍小于 $e^{-(k-1)h_*}$，因为
$$
 k h_*=7H/8,\qquad 10 k^3J+4e^{2k}<e^{H/8}.
$$
所以 $W(n,m,z_0)\ne0$。另一方面 $z_0>1$，每个 $|E_e(n) E_f(m)|\le(4n)^{2k-2}$，故
$$
 \log |W(n,m,z_0)|\le(2k-2)(H+\log4)+\log(k^2(kJ+1) C_1)\le2kH.
$$

## 6. 合并

由 (9) 得 $A\le 2H/T\le(16/3)k\sqrt H$。按 (4)，
$$
 \left(\sum_{i,j}(w_{ij}-H/k)^2\right)^{1/2}
 \le A+2k\log L+\log(k!L)/k
 \le 6k\sqrt H .
$$
这就是 (2)。又 $\|w\|_2\le6k\sqrt H+H\le 2H$，故 (1) 两式也成立。第 3 节已经处理较小高度。

这些不等式把一段中各个因子与另一段如何共享素数幂限制得更紧。例如在 $H\ge64k^2$ 时，至多 $144k^4/H$ 个位置的公因数小于 $\exp(H/(2k))$。在 $H$ 仍然较小时，第一式允许全部公因数都不超过 $e^{128k}$。估计本身没有排除一组孤立的整数解。

## 7. 有限复核

在本目录运行 `python3 -B -O unitbalance.py`，需要 `python-flint`。以下是实际输出。

~~~text
derivatives 347758 Schwarz, curvature, unit slope 173555 260 128
local branches 384
degree positions 110695
~~~

第一行在 $2\le k\le80$ 两种坐标顺序上直接计算 $P$ 的三阶以内导数，和[四阶接触第 1 节](bend.md)的公式比较，检查了全部 347758 种情况。三个细分数字分别计 $r>1$ 且使用 Schwarz 导数界、$r>1$ 且需用二阶导数界、$r=1$ 的次数。其余 $r<1$ 的情形靠交换坐标处理。

第二行在 $2\le k\le10$ 验算 384 个分支的六阶截断。程序直接反演 $P$，检查 $p=2,3,5,11,17$ 的局部赋值与位置、整值多项式的分母和 $M N$ 的截断乘法。还在规定了两个零点的有限多项式上检验重因子与首项整除性。第三行在 $2\le k\le40$ 取 $a=0,1,2,5,10$，验算 (10) 以及同组同 $f$ 的唯一性。这些检验没有搜索新整数解，也不代替一般证明。
