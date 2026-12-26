# 只规定最后一个素数，前两个还能怎样变化

设 $n=Mprq$ 是不动点，$M\ge2$，素数 $p<r<q$ 大于 $M$ 的全部素因数。记
$$
 \begin{gathered}
 A=a(M),\quad i=\ell(p),\quad j=\ell(r),\quad t=\ell(q),\\
 U=10^{i+1},\quad V=10^{j+1},\quad Y=10^{t+1},\\
 G=V/U,\quad D=Y/V,\quad W=Y/U=GD,\quad \Delta=t-i .
 \end{gathered}
$$
只要求 $q$ 可以写成
$$
 q=\frac{uY+v}{w}=\alpha Y+\beta,\qquad
 u,w\in\mathbb N_{>0},\quad v\in\mathbb Z\setminus\{0\}.
$$
$p,r$ 不需要有任何特殊的数字结构。置 $B=10+M+A+u+|v|+w$，对正整数 $b$ 用 $b^*$ 表示去掉所有因子 2 和 5 后的结果。

**结论一。** 有绝对有效常数使得
$$
 \boxed{\quad i+1\ll\log B\quad\text{或}\quad
            (t-i)^2\ll(i+1)\log B.\quad} \tag{1}
$$
允许 $M,u,v,w$ 同时变化。本节及下文不指定这个常数的数值。

**结论二。** 固定 $M,u,v,w$。如果有一列解满足 $p\to\infty$，则 $t-j\to\infty$。而且必有一个最简分数 $a/b$ 满足
$$
 \boxed{\quad \frac{11}{100}\le\frac ab\le\frac15,\quad
 b\mid(w|v|)^*,\quad (ab,10)=1.\quad} \tag{2}
$$
特别地，$(w|v|)^*<7$ 时这样的序列不存在。

**应用。** 设 $s$ 是指数恰为 1 的素因数的个数。固定任意正整数 $h$ 和 $b_0\in\{-3,-1,1,3\}$。在 $s\le3$ 的全部解中，最大素因数形如 $h\,10^k+b_0$ 的解只有有限多个。这里的 $M$ 不用预先固定，重复因子的个数也不用指定。有限性不提供枚举上限，仍然允许个别解。

关键的多项式命题有 [Lean 证明](ReverseFixed.lean)。结论一的级数、同时逼近和结论二的子空间定理等是纸面推导。

## 1. 从右往左读编码

因为每个新素数后面都有一位指数 1，原式给出
$$
 (Mpr-10)q=YT+1,\qquad T=(AU+10p+1)V+10r+1 . \tag{3}
$$
所以 $M,p,r,q$ 均与 10 互素。由 $p<U/10,r<V/10,q<Y/10$ 得 $M>1000 A$。定义
$$
 C=10+1/\beta,\quad H=(Mpr-C)/Y,\quad
 10\gamma=\alpha D H-AU-10p-1,\quad L=1+10\gamma,\quad
 \nu=(\alpha/\beta-1)/10.
$$
将 (3) 分别除以 $Y$ 和 $V$ 得
$$
 \begin{aligned}
 vH&=wT-u(Mpr-10)\in\mathbb Z,\qquad T=Hq+\alpha/\beta,\\
 \alpha D H&=10p+AU+L,\qquad
 r=\gamma V+\beta H/10+\nu. \tag{4}
 \end{aligned}
$$
因此 $10w|v|\gamma$ 为整数。这个离散性在后面会用两次。

先沿任意 $i/\log B\to\infty$ 的序列讨论。用 $B^{O(1)}$ 表示至多为 $B$ 的某个绝对常数次幂。$q$ 在 2 和 5 处是单位，而 $\alpha Y$ 在两处都趋于零，所以 $\beta$ 最终在两处都是单位。特别地 $C\ne0$。有
$$
 1/B\le H\ll B U/D,\qquad
 |r-\gamma V|\le B^{O(1)} H,\qquad
 |\gamma-r/V|\le B^{O(1)}/W. \tag{5}
$$
若同时 $\log W/\log B\to\infty$，就有 $1/200\le\gamma\le1/5$。写
$$
 \zeta=\alpha M\gamma-10,\qquad P=M\beta,\qquad
 J=M(\beta L/10+\alpha D\nu).
$$
由 $Mpr=C+HY$ 及 (4) 得
$$
 (\zeta p-AU-L)V=\alpha\big(C-Mp(r-\gamma V)\big). \tag{6}
$$
左端括号的绝对值至多为 $B^{O(1)} U/W$，故 $\zeta>0$。它也不可能恰好为零。否则同乘 $10w|v|$ 后，$10w|v|C$ 是非零整数，被 $p$ 整除，但它的绝对值为 $B^{O(1)}<p$。括号的分母至多是 $B^{O(1)}$，因此
$$
 W\le B^{O(1)} U . \tag{7}
$$
将 (4) 代入 (6) 并清去 $D$ 的分母，得到一个关于 $p$ 的精确二次方程
$$
 P p^2+[(\zeta W+PA/10)U+J]p
             -A W U^2-L W U-\alpha D C=0 . \tag{8}
$$
等式 (3)、(4)、(6)、(8) 在 $W$ 很小时也成立，不需要 $\zeta>0$。

## 2. 一个多项式不可能有三种不同的增长速度

设 $\mathcal P,\mathcal R$ 是首项系数为正的实多项式，次数分别是 $d,e$，且 $1\le d\le e\le f$。假设 (3) 在下列代换下成为多项式恒等式
$$
 p=\mathcal P(X),\quad r=\mathcal R(X),\quad q=a_0 X^f+\beta,\quad
 U=U_0X^d,\quad V=V_0X^e,\quad Y=Y_0X^f ,
$$
其中 $a_0,U_0,V_0,Y_0>0$，且三素数的表达式在某个正实数处同时为正。那么
$$
 d=e=f,\qquad \mathcal P,\mathcal R\text{ 均只含常数项和最高次项}. \tag{9}
$$

事实上，三个表达式在零点也全为正。否则在从已知正值处向零走的途中，存在三者都非负、至少一个为零的点。这时 $Mprq=YT+10q+1$ 左边为零，右边至少为 1。记各多项式的下标为系数，比较次数 $0<k<f$ 得 $(\mathcal P\mathcal R)_k=0$。若 $e<f$，比较次数 $e+f$，左边为零，因为 $e+f>d+e$。右边是
$$
 Y_0[V_0(10\mathcal P_0+1)+10\mathcal R_e]>0 .
$$
所以 $e=f$。对 $0<k<f$ 比较 $k+f,k+2f$ 两项，消去 $(\mathcal P\mathcal R)_{k+f}$，得
$$
 a_0\,10\mathcal R_k=\beta V_0(AU_0\,\mathbf 1_{k=d}+10\mathcal P_k).
$$
按 $k$ 递增，前面各中间系数为零时，
$\mathcal P_0\mathcal R_k+\mathcal R_0\mathcal P_k=0$。
两式说明 $k<d$ 时两系数全为零，且 $k=d<f$ 会违背 $\mathcal P_d>0$。这就证明了 (9)，没有要求中间各项非负。

还有一个只需在**一个整数** $X=x\ge1$ 处检查 (3) 的版本。对每个有理系数多项式，将一个正公分母和清去该分母后的系数绝对值之和同时限制到 $H_0$ 以下或相等。设
$$
 \mathcal P,\mathcal R,M,AU_0,V_0,Y_0,a_0,\beta
$$
各自满足这个条件，$H_0\ge10$。只要 $x>512 H_0^{13}$，左右相减所得多项式就必须恒为零。理由是乘积的界可相乘，和的界可用两界之积的两倍。由此差多项式的界为 $256H_0^{13}$。非零时清去分母后的首项压过全部低次项。

[ReverseCode.lean](ReverseCode.lean) 和 [ReverseSlope.lean](ReverseSlope.lean) 给出恒等式情形的 `Reverse.equal_widths`。[ReverseBound.lean](ReverseBound.lean) 和 [ReverseFixed.lean](ReverseFixed.lean) 把有界系数的情形接到 DeepMind 的定义，得到 `Reverse.prescribed`。

## 3. 位数差大时，前两个数会自动变成多项式

反设有一列解使得 $(i+1)/\log B$ 与 $\Delta^2/((i+1)\log B)$ 同时趋于无穷。于是 $\Delta/\log B\to\infty$，第 1 节的估计都适用。令 $y=p/U$，将 (8) 除以 $WU^2$ 有
$$
 \zeta y-A+\frac P W\,y(y+A/10)=
 \frac{L-M\alpha\nu y/G+\alpha C/V-M\beta L y/(10W)}{U}. \tag{10}
$$

取小量 $z=1/W$，令 $F(z)=\sum_{k\ge0} f_k z^k$ 解
$$
 \zeta F-A+zP F(F+A/10)=0,\qquad f_0=A/\zeta.
$$
逐项有
$$
 f_{k+1}=-(P/\zeta)
 \left(\frac A{10} f_k+\sum_{l=0}^k f_l f_{k-l}\right).
$$
存在整数 $T_0\le B^{O(1)}$，能同时清去 $f_0,A/10,P/\zeta$ 的分母，并大于三者的绝对值及 1。于是
$$
 T_0^{2k+1} f_k\in\mathbb Z,\qquad
 |f_k|\le(2T_0)^{2k+1}\operatorname{Cat}_k .
$$
第一式直接归纳。第二式使用 $\operatorname{Cat}_0=1,\ \operatorname{Cat}_{k+1}=\sum_{l=0}^k\operatorname{Cat}_l\operatorname{Cat}_{k-l}$，其中 $\operatorname{Cat}_k\le4^k$。因此级数在所取 $z$ 处绝对收敛。

由 (7)、(10) 和 $1/\zeta\le B^{O(1)}$ 有 $y=f_0+O(B^{O(1)}/W)$。再将 (10) 与 $F$ 的方程相减，左边因式分解为
$$
 (y-F(1/W))\left(\zeta+\frac P W (y+F(1/W)+A/10)\right).
$$
故
$$
 p=U F(1/W)+L/\zeta-\frac{M\alpha\nu f_0}{\zeta G}
       +O(B^{O(1)}/W).
$$
令 $n_0=\lfloor(i+1)/\Delta\rfloor,\ l=i+1-n_0\Delta$，则 $U<W^{n_0+1}$。由系数界，
$$
 p=\sum_{k=0}^{n_0+1} f_k U W^{-k}
      +L/\zeta-\frac{M\alpha\nu f_0}{\zeta G}
      +O(B^{O(n_0+2)}/W). \tag{11}
$$
这里 $(n_0+1)\log B=o(\Delta)$，所以误差是 $W^{-1+o(1)}$。

接着把 (11) 的幂次放到同一个变量上。取固定 $Q=10^5,\ g=j-i$。对 $l/\Delta,g/\Delta$ 同时使用抽屉原理，存在 $1\le s_0\le Q^2$ 和 $0\le a_1,a_2\le s_0$，使
$$
 |s_0 l/\Delta-a_1|,\quad |s_0 g/\Delta-a_2|\le1/Q .
$$
具体地，把零到 $Q^2$ 倍的两坐标取小数部分，放入单位正方形的 $Q^2$ 个等分小格，取同格的两个点相减。写
$$
 K=\lfloor\Delta/s_0\rfloor,\qquad x=10^K,\qquad
 W=c_W x^{s_0},\quad 10^l=c_l x^{a_1},\quad G=c_G x^{a_2}.
$$
三个 $c$ 是 10 的整数次幂，容许负指数。$c_W$ 的指数在 $[0,s_0)$ 内，另两个指数的绝对值都不超过 $K/Q+2Q^2$。于是
$$
 U=c_W^{n_0}c_l x^d,\quad V=UG,\quad Y=UW,\qquad
 d=n_0s_0+a_1,\quad e=d+a_2,\quad f=d+s_0 .
$$
这里 $d>0$，因为 $n_0=0$ 时由 (7) 得 $l/\Delta\to1$，从而 $a_1=s_0$。

对 (11) 右边的有限和作此代换。它成为有理系数的 Laurent 多项式在 $x$ 的值。下面核对公分母不会随项数增长得太快。

* 各项 $f_k U W^{-k}$ 的系数为 $f_k c_W^{n_0-k}c_l$。取 $T_0^{2n_0+3}$ 即可清去所有 $f_k$ 的分母。$c_W$ 的指数有绝对界，全部 $c_W$ 的幂的对数大小为 $O((n_0+1)Q^2)=o(K)$。其他有理常数的分子、分母大小至多 $B^{O(1)}$。
* $c_l$ 和 $c_G^{-1}$ 各只出现一次，二者都能用 $10^{\lceil K/Q+2Q^2\rceil}$ 清去分母。故公分母可取 $\le x^{1/Q+o(1)}$，系数绝对值之和也 $\le x^{1/Q+o(1)}$，因为 $\log(n_0+2)=o(K)$。

删去所有负次项后，误差至多 $x^{-1+1/Q+o(1)}$。由于 $p$ 为整数，保留的多项式 $\mathcal P$ 必有 $\mathcal P(x)=p$。接着在
$$
 r=\gamma V+\frac{\beta}{10\alpha}\frac{G}{W}
           (10\mathcal P(x)+AU+L)+\nu
$$
作相同操作。只多出一次 $c_G$ 和 $c_W^{-1}$，公分母与系数绝对值之和各自都 $\le x^{3/Q+o(1)}$。删去负次项后也得到精确等式 $\mathcal R(x)=r$。

现在各个多项式在第 2 节的界都可取 $H_0=x^{1/100}$，包括 $AU_0,V_0,Y_0,a_0=\alpha Y_0,\beta$。非零首项系数的绝对值至少 $1/H_0$，其他项之和在 $x$ 处相对于首项为 $O(H_0^2/x)$。由 $U/100\le p<U/10,\ V/100\le r<V/10$，两多项式首项系数均为正，次数恰为 $d,e$。由于 $512H_0^{13}<x$，第 2 节给出 $d=f$，与 $f=d+s_0>d$ 矛盾。这就证明了 (1)。整个论证只用固定次数的有理运算、显式级数界和抽屉原理，没有调用无效的有限性定理。

## 4. 为什么末两项的位数差必须趋于无穷

现在固定 $M,u,v,w$ 且 $p\to\infty$。由 (1) 得 $W=U^{o(1)}$。若 $t-j$ 不趋于无穷，可以在子列上固定 $D$。由 (4)、(5) 和 $10w|v|\gamma\in\mathbb Z$，还可固定 $\gamma$。于是 (8) 成为固定系数的
$$
 \Phi(U,V,p)=Pp^2+(\zeta DV+PAU/10+J)p
                    -ADVU-LDV-\alpha D C=0 .
$$
在 $U=V=0$ 处，关于第三个变量的判别式为
$$
 J^2+4P\alpha D C=J^2+4M(10\beta+1)\alpha D .
$$
它非零。若 $10\beta+1>0$，这很直接。反之 $\beta<-1/10$，由 $r=\gamma V+\beta H/10+\nu$ 知 $\gamma>0,\ L>1$。此时
$$
 |J|=\frac M{10}\left(|\beta|L+\alpha D(1+\alpha/|\beta|)\right)
      >\frac M5\sqrt{|\beta|\alpha D}.
$$
其平方大于 $40M|\beta|\alpha D$，因为 $M>1000A$。

在 $\lambda=2,5$ 两处同时取子列，使 $p$ 在 $\mathbb Z_\lambda$ 中趋向某个单根 $z_\lambda$。将 $\Phi$ 在 $(0,0,z_\lambda)$ 作一阶展开，存在固定代数系数的一次多项式 $F_\lambda(U,V)$，使得
$$
 |p-F_\lambda(U,V)|_\lambda\ll |U|_\lambda^2 .
$$
事实上，取常数项 $z_\lambda$，一次项取
$-(\Phi_U U+\Phi_V V)/\Phi_p$，各偏导数均在该点求值。代回后残差各项总次数至少为 2，且 $U\mid V$。两值相减后除以 $p-F_\lambda$ 的差商趋于非零导数，得所需估计。

此处使用 [Schlickewei 子空间定理，见 Bilu 综述定理 2.3](https://www.numdam.org/item/AST_2008__317__1_0.pdf#page=5)。若 $G$ 有界，在子列上固定它，取向量 $(p,1,U)$。若 $G$ 无界，取 $G\to\infty$ 的子列，取向量 $(p,1,U,V)$。在实处用各坐标，在 2 和 5 处分别把第一个坐标换成 $p-F_\lambda$，其中固定 $G$ 的情形代入 $V=GU$。每处线性型都线性无关。每个 10 的幂在三个绝对值下的乘积为 1，全部线性型的绝对值之积因此
$$
 \ll p U^{-2}\ll U^{-1}.
$$
向量最大范数为 $U^{1+o(1)}$，定理给出一条在无穷子列上成立的非零有理线性关系。除了第一个坐标，其余坐标按大小严格分离，不能单独成关系。$G\to\infty$ 时 $V$ 项也必为零，因为 $p\le U/10$。故在两种情形下都有
$$
 p=c_1 U+c_0,\qquad c_1,c_0\in\mathbb Q,\quad c_1>0 .
$$
若 $G\to\infty$，则 (6) 两边除以 $UV$ 并取极限得 $\zeta c_1=A$，所以 $\zeta p-AU-L$ 是常数。但 (4) 给出 $H\asymp U$，故 $|r-\gamma V|\asymp U$，由 (6) 该常数的绝对值 $\asymp U/G\to\infty$，矛盾。若 $G$ 固定，(4) 给出 $r$ 也是 $U$ 的固定有理一次式。此时 $p,r$ 都有正斜率、固定分母，三者位数差固定，违反[三个连续单次素因数的界 (1)](LinearTails.md)，该情形已获 Lean 证明。

于是 $D\to\infty$。由 (5) 有 $1/100\le\gamma\le1/10$，这里先在子列上固定 $\gamma$。又
$$
 L/10=\gamma+1/10=\alpha D H/10-AU/10-p .
$$
因 $vH$ 为整数，前两项在 2 和 5 处都趋于零，$p$ 在两处为单位。所以 $L/10$ 在这两处都是单位。分母整除 $10w|v|$，去掉 2 和 5 后就得到 (2)。可能的小于 7 的分母仅有 1 和 3，均无法落入所需区间。

## 5. 一个不需要先给出前缀的推论

更一般地，假设一组固定的 $u,v,w$ 使 (2) 不可能，且 $10v+w\ne0$，同时满足
$$
 \bigl(w|10v+w|\bigr)^*\le310 .
$$
则在所有 $s\le3$ 的不动点中，只有有限多个的最大素因数满足 $wq=uY+v$。

反设有无穷多个。由[重复块界](Length.lean)和[单个重复因子的界](Weight.lean)，全部重复因子及其指数都可在子列上固定。再取子列使各个只出现一次的素因数分别固定或趋于无穷。因顺序递增，所有趋于无穷的项都在最后，且至少有一个。其前面的固定乘积记为 $M$。如果全部素因数都只出现一次，则每追加一项，编码乘上的位值已经大于该素数，故不可能有解。于是 $M\ge2$，并且 $(M,10)=1,\ A=a(M)\ge31$。

* 三个数趋于无穷的情形已由 (2) 排除。
* 若仅 $r,q$ 趋于无穷，定义 $H=(Mr-C)/Y$，这次 $T=AV+10r+1$。仍有 $vH=wT-u(Mr-10)\in\mathbb Z$ 和 $T=Hq+\alpha/\beta$。因为 $0<H\ll 1/D$，在子列上可固定 $D,H$。代入 $r=(C+HY)/M$，比较关于 $Y$ 的常数项，得
$$
 10 C/M+1=\beta H+\alpha/\beta .
$$
  乘以 $wv$ 后右边为整数，所以 $M\mid 10w(10v+w)$。又 $M>100A$，矛盾。
* 若仅 $q$ 趋于无穷，比较 $(M-10)q=AY+1$ 的常数项，得 $(M-10)\beta=1$，即 $M=(10v+w)/v$。所以 $M\mid 10v+w$，同样与 $M>10A$ 矛盾。

最后取 $q=h\,10^k+b_0$。任何固定的 $k$ 至多有有限多个解，否则上述子列的末素数无法趋于无穷。对充分大的 $k$，$t+1-k$ 在有限个正整数中取值。分别取 $w=10^{t+1-k},\ u=h,\ v=b_0 w$，有 $(w|v|)^*=|b_0|\le3$ 且 $\bigl(w|10v+w|\bigr)^*=|10b_0+1|\le31$，即得开头的应用。
