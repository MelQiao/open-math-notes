# 两个前缀给出同一末素数时，前一素数能短多少

设 $M,N\ge2$，$r$ 是比 $M$ 的所有素因数都大的素数，$s$ 是比 $N$ 的所有素因数都大的素数。设
$$
 r,s<q,\qquad m=Mr>m'=Ns,\qquad Y=10^{d+1},\qquad d=\ell(q).
$$
假设两条末素数方程同时成立，
$$
 (m-10)q=a(m)Y+1,\qquad(m'-10)q=a(m')Y+1. \tag{1}
$$
这里甚至只要求 $q$ 为整数。记 $t=d+1-\ell(s)$，所有 $\log$ 都以 10 为底。

**定理。** 在这些假设下，
$$
 \boxed{\quad t^2\le108(d+1)\log(MN).\quad} \tag{2}
$$
例如，若 $s$ 比 $q$ 少至少 $\theta d$ 位，则 $MN\ge 10^{\theta^2d^2/(108(d+1))}$。当 $M,N$ 随 $q$ 变化但 $\log(MN)=o(d)$ 时，两个倒数第二素数的位数都必须是 $d-o(d)$。常数相当宽松。

[另一份唯一性证明](SharedPrime.md)在固定 $M,N$ 后能给出有限性，但没有给出有效界。这里允许 $M,N$ 变化，给出显式位数限制。这个限制没有排除 $t$ 很小的情形，也没有给出任何不动点。第 6 节说明对原题的两个假想解，Lean 具体核验了什么。

## 1. 消去共同的商

写 $A=a(M),\ C=a(N),\ S=10^{\ell(s)},\ T=10^t$，于是 $Y=ST$。令
$$
 z=Y/10^{\ell(r)},\quad c=1/z,\quad \Delta=N-M,\quad B=Ns-10 .
$$
由 (1) 得 $10a(m)<m-10\le100a(m)$，对 $m'$ 同理。两前缀与 10 互素，因此 $A,C\ge31$。从
$$
 a(m)=10 A cY+10r+1,\qquad a(m')=10 C S+10s+1
$$
和 $r<cY,\ s<S$ 得 $M>100(A+1),\ N>100(C+1)$。又 $10^{\ell(r)}\le10r$，因而 $Mr\le1000A10^{\ell(r)}+1000r+110$，给出 $M<20000A$。两个编码都以 1 结尾。将 (1) 相减，用 $(q,10)=1$，得到某个正整数 $a$ 使得
$$
 Mr-Ns=10aY,\qquad a(m)-a(m')=10a q,\qquad 10az<M .
$$
为避免混淆，式中 $a$ 是参数，带括号的 $a(\cdot)$ 才是编码函数。于是
$$
 M a q=(M A c+10a)Y-M C S+\Delta s . \tag{3}
$$

先记 $X=MN$。由[共同末素数的初等界](SharedPrime.md#2-较小前缀至少和商的平方根同阶)有
$$
 Y<M^2\left(1+\frac{a(m')B}{10a}\right)\le X^2 S^2,\qquad T<X^2 S. \tag{4}
$$
若 $M=N$，则 $r>s$，故 $S\mid 10^{\ell(r)}$。(3) 给出 $S\mid Maq$，因 $q$ 与 10 互素，$S\mid Ma$，从而 $T<X^4$，已足够。以下设 $\Delta\ne0$。

在 $Bq=a(m')Y+1$ 中代入 (3)，乘 $zMNa$ 得
$$
 \delta B^2+(uY+vS+w)B-(g S+f)Y-h=0 , \tag{5}
$$
其中
$$
 \begin{aligned}
 \delta&=z\Delta,& u&=MN A+10az\Delta,& v&=-zMN C,& w&=10\delta,\\
 g&=10zMNa C,& f&=zM a(N+100),& h&=zMN a .
 \end{aligned}
$$
$u>0$，因为若 $u\le0$，则 $\delta<0$，(5) 左边严格为负。用 $10az<M$、$100 A<M$、$100 C<N$ 可得这七个整数的绝对值都不超过 $X^2$。

## 2. 一个二次式的平方根

置
$$
 \begin{aligned}
 P&=u^2,& Q&=uv+2\delta g,& R&=-4\delta g(uv+\delta g),\\
 J&=u^2(2uw+4\delta f),& K&=2u^2vw,& E&=u^2(w^2+4\delta h).
 \end{aligned}
$$
这里 $uv+\delta g=MN A v\ne0$，因此 $R\ne0$。这六个数的绝对值均不超过 $H=X^9$，因为 $X>10^7$，而每个绝对值至多为 $8X^8$。以
$$
 L(x)=Px+Q,\quad D(x)=L(x)^2+R,\quad F(x)=Jx+K
$$
为记号。(5) 配方后得到
$$
 Z=u(2\delta B+uY+vS+w),\qquad
 Z^2=S^2D(T)+S F(T)+E. \tag{6}
$$

取 $j$ 为离 $1+\ell(s)/t$ 最近的整数，平局时任选。只需证明
$$
  T\le H^{8j}. \tag{7}
$$
一旦成立，便有
$$
 t^2\le72jt\log X
 \le72\big(\ell(s)+3t/2\big)\log X\le108(d+1)\log X.
$$
以下反设 $T>H^{8j}$。因为 $j\ge1$，由 (4) 得 $S>T/X^2>\sqrt T$，于是 $j\ge2$。取最近整数正好使
$$
 S/T^j\le T^{-1/2},\qquad T^{j-2}/S\le T^{-1/2} . \tag{8}
$$

## 3. 迫使一个整数等于零

在本节把 $L(T),D(T)$ 简写成 $L,D$。从以下整数开始，
$$
 x_0=2P S,\quad y_0=2P |Z|,\quad
 a_0=J,\quad b_0=P K-J Q,\quad c_0=4P^2 E .
$$
对 $i\ge0$ 递推，记 $F_i=a_i L+b_i$，
$$
 \begin{aligned}
 a_{i+1}&=b_i,& b_{i+1}&=-R a_i,\\
 x_{i+1}&=L x_i-y_i+a_i,& y_{i+1}&=L y_i-D x_i-F_i.
 \end{aligned} \tag{9}
$$
由 (6) 和 $F_0=P F(T)$ 有 $y_0^2=D x_0^2+2 F_0 x_0+c_0$。记 $V_i=D x_i+F_i$，则
$$
 V_{i+1}=L V_i-D y_i,\qquad y_{i+1}=L y_i-V_i.
$$
因此 $V_i+\sqrt D\, y_i$ 每步乘 $L-\sqrt D$，而 $V_i-\sqrt D\,y_i$ 每步乘 $L+\sqrt D$。前者迅速变小，后者起点很小。我们要在两者都足够小的一步停下。

具体地，$T/2<L<2HT$，$T^2/4<D<5H^2T^2$，故
$$
 |L-\sqrt D|\le 2H/T,\qquad L+\sqrt D<5HT .
$$
因 $|F_0|\le2H^2 T,\ |c_0|\le4H^3,\ x_0=2PS\ge2$，有 $|F_0|<D/2,\ |c_0|<D$，从而 $0\le y_0\le2\sqrt D\,x_0$，以及
$$
 D S \le V_0+\sqrt D\,y_0\le7D H S,\qquad
 |V_0-\sqrt D\,y_0|=\frac{|F_0^2-D c_0|}{V_0+\sqrt D\,y_0}
 \le20 H^4/S.
$$
又由 (9) 有 $|a_i|,|b_i|\le 2 H^{i+2}$，给出 $|F_i|\le6H^{i+3}T$。将两支相加，用 (8) 得
$$
 \begin{aligned}
 |x_j|&\le 4H(2H)^j\frac{S}{T^j}
  +40H^4(5H)^j\frac{T^{j-2}}{S}
  +24H^{j+3}/T\\
 &\le H^{4j}/\sqrt T<1.
 \end{aligned}
$$
倒数第二步只用到 $j\ge2$ 和 $H>10^7$，例如提取 $H^{j+4}$ 后，剩余系数至多为 $68\cdot5^j<H^j$，且 $2j+4\le4j$。于是
$$
 x_j=0. \tag{10}
$$

## 4. 把同一递推放到一个大模数下

令 $m_0=\min(S,T)$。由于 $S,T$ 都是 10 的正整数次幂，它们都被 $m_0$ 整除。模 $m_0$ 时，$x_0\equiv0$，$y_0^2\equiv c_0$，$L\equiv Q$，最关键的是
$$
 D\equiv Q^2+R=(uv)^2 .
$$
记
$$
 B_* = MN A,\qquad e=10a\delta,\qquad
 W=uv,\qquad \lambda=Q+W=2v B_*,\quad \mu=Q-W=-2v e .
$$
这里 $W$ 带符号，且 $\lambda\mu=-R$。写 $G_i=a_i Q+b_i$，有
$$
 G_0=P K,\quad G_1=Q G_0-W^2 J,\qquad G_{i+2}=-R G_i .
$$
模 $m_0$ 时，$V_i\pm W y_i$ 每步分别乘 $\mu,\lambda$。从 $i=0$ 到 $i=j$，利用 (10)，把两式相加再移项平方，得
$$
 \big[2G_j-(\lambda^j+\mu^j)G_0\big]^2
 \equiv(\mu^j-\lambda^j)^2 W^2 c_0\pmod{m_0}. \tag{11}
$$
两边之差的绝对值严格小于 $m_0$。事实上，由 $u,v,\delta$ 的界，
$$
 |Q|,|W|,|\lambda|,|\mu|\le 2X^4\le\sqrt H,\quad
 |G_0|\le H^2,\quad |G_1|\le2 H^{5/2},\quad
 |G_j|\le2H^{2+j/2}.
$$
故差的绝对值至多为 $52 H^{j+4}<H^{8j}/X^2<m_0$。这里对右端使用了 $|c_0|\le4H^3$。因此 (11) 必须是整数等式。

## 5. 为什么这个等式不可能成立

由 $N>3200$ 有 $25\delta+h=z(25(N-M)+MN a)>0$，所以 $c_0$ 的符号就是 $\delta$ 的符号。若 $\delta<0$，则 $\lambda,\mu$ 同号且不等，因为 $u=B_*+e>0$。故 (11) 右边严格为负，不可能。

现在 $\delta>0$。此时
$$
 0<e=10az(N-M)<MN,\qquad |\mu|<|\lambda|/31 .
$$
令 $D_* = |W|\sqrt{c_0}>0$。先估计两个初值。直接代入有
$$
 G_0=2u^4 v w,\qquad
 G_1=-4u^4 v^2\delta(100a\delta+f),\qquad
 D_* = 2u^4 |v|\sqrt{w^2+4\delta h}.
$$
因此
$$
 \frac{|G_0|}{D_*}\le 5\sqrt{\delta/h}<\frac1{10},
 \qquad
 \frac{|G_1|}{|\lambda|D_*}
 =\frac{\delta(100a\delta+f)}{B_*\sqrt{w^2+4\delta h}}
 \le\frac{\sqrt{\delta h}}{B_*}<3.
$$
第一式用 $\delta/h<1/M$，第二式用 $100a\delta+f\le2h$ 和
$$
 \frac{\delta h}{B_*^2}
 <\frac{z^2a}{M A^2}<\frac M{100 A^2}<\frac{200}A<9 .
$$
因为 $G_{i+2}=\lambda\mu G_i$，不论奇偶，$j\ge2$ 都给出 $|G_j|\le(3/31)|\lambda|^j D_*$。回到 (11)，左边平方根至多为
$$
 (6/31+2/10)|\lambda|^j D_*<\tfrac12|\lambda|^j D_* ,
$$
右边平方根却至少为 $(1-1/31)|\lambda|^j D_*$。矛盾。这就证明了 (7) 和定理。

## 6. 对原题的 Lean 证明

[SharedDigits.lean](SharedDigits.lean) 的 `DecimalFixedPoint.Shared.shared_digits` 从 $a(Mrq)=Mrq$、$a(Nsq)=Nsq$、$M,N\ge2$、素数大小关系和 $Mr>Ns$ 出发，证明
$$
 10^{(d+1-\ell(s))^2}\le (MN)^{108(d+1)}.
$$
这是 (2) 的整数形式。Lean 的这条定理要求 $q$ 为素数。上文只假设整数商的推广仍按纸面论证。

* [两个末尾等式](SharedConic.lean)和[配方](SharedSquare.lean)导出 (6)。[前缀估计](SharedPrefix.lean)处理 (4) 和 $M=N$。[整数取整](SharedRound.lean)选择 $j$，整个过程没有用浮点数。
* [递推](SharedWalk.lean)证明两种特化公用的恒等式。[实数估计](SharedReal.lean)与[回到整数](SharedArch.lean)给出 `forced_zero`，即 (10)。[从同余到等式](SharedLift.lean)证明 `vanish_exact`。这一步在代码中使用较宽的系数界，把差控制在 $H^{8j-1}$ 内，仍严格小于 $m_0$。
* [两种符号](SharedLocal.lean)与[矛盾](SharedPlace.lean)用于排除整数等式。[两个初值](SharedSpecial.lean)、[原参数](SharedInput.lean)、[系数估计](SharedHeight.lean)和[代回方程](SharedEquation.lean)把相应条件接回 (6)。
