# 从一个末素数反推，前缀可以放宽到三次根

设 $\ell$ 是十进制位数。固定素数 $q$，写 $L=10^{\ell(q)+2}$。考虑形如
$$
 n=M p q,\qquad 2\le M\le K,\qquad
 \text{$p<q$ 均为素数，$M$ 的每个素因数都小于 $p$}
$$
的不动点 $a(n)=n$。这里 $M$ 可以有任意多个不同素因数。

**定理。** 若 $K^3\le L$，这样的解至多有 $1+5\log_{10} K$ 个。若只考虑 $M$ 是素数幂的解，上界为 $1+2\log_{10} K$。

**另一条界。** 若 $K^{10/3}\le L$，并且只计 $p\le L/M^{2/3}$ 的解，上界为 **3**。这一条也允许任意多个不同素因数。

[原先的共线证明](SharedLine.md)在 $K^4\le10^4q$ 时给出更小的上界。这里放宽了 $K$。关键是只要三点共线，就有一对点能把一段位数范围内的其余点全部拉到这条直线上。下文只用初等算术。

## 1. 一对点把直线固定下来

给各解加下标 $i$，记
$$
 x_i=M_i p_i,\qquad s_i=x_i/L,\qquad
 V_i=10^{\ell(p_i)},\quad S_i=L/V_i,\quad C=L/10+10q+1.
$$
其中 $S_i\ge100$ 是 10 的整数次幂。直接拼接有
$$
 x_i q=L(V_i a(M_i)+p_i)+C,\qquad
 0<s_i<M_i/S_i.
$$
所有因数均与 10 互素。不同解的 $s_i$ 之差是非零整数，而且
$$
 p_i-p_j\equiv q(s_i-s_j)\pmod{\min(V_i,V_j)},\qquad
 g_{ij}:=\gcd(M_i,M_j)\mid s_i-s_j. \tag{1}
$$
后式来自 $g_{ij}\mid x_i-x_j$ 和 $(g_{ij},L)=1$。因此可去掉至多一个 $s_i\le1$ 的点。剩下的每个点都满足
$$
 p_i>L/K\ge K^2,\qquad 100\le S_i<K.
$$
这些点的 $M_i$ 两两不同，因为 $s_i>s_j$ 时 $g_{ij}\le s_i-s_j<M_i$。

按 $s_i>s_j>s_k$ 取三点，置 $u=s_i-s_k,\ v=s_j-s_k$，写 $M=M_i,N=M_j,P=M_k$。记
$$
 T=NPv+MN(u-v)-MPu,\qquad D=\min(V_i,V_j,V_k).
$$
由 (1) 可知 $D\mid T$。具体地，在模 $D$ 下 $x_i,x_j,x_k$ 相同且可逆，故三个 $1/M_i=p_i/x_i$ 之差是相应 $s_i$ 之差乘以相同的系数。交叉相乘便得所需整除。$T$ 的两侧非负项之和分别至多是 $K^2 u$，而 $T=0$ 当且仅当三个点 $(s_i,1/M_i)$ 共线。

若 $T=0$，则 $M\mid NPv$，所以
$$
 M\mid g_{ij}g_{ik} v,\qquad M\le g_{ij}g_{ik} v . \tag{2}
$$
这只需对每个素因数比较重数。交换三个点同样成立，距离取绝对值。

取实数 $B\ge100$，只看
$$
 B\le S_i<B^{3/2}. \tag{3}
$$
对其中的三点，$u<K/B$ 且 $D>L/B^{3/2}$。任取其中一对，记其公因数为 $g$。$T$ 的每一项均被 $g$ 整除，而且 $(g,D)=1$。于是
$$
 T\ne0\quad\Longrightarrow\quad
 g\le |T|/D< (K^3/B)/(L/B^{3/2})\le\sqrt B. \tag{4}
$$
反过来若有三点共线，(2) 给出
$$
 Bv<B s_i<M\le g_{ij}g_{ik}v.
$$
所以 $g_{ij},g_{ik}$ 至少有一个大于 $\sqrt B$。用这对点和组中任意第四点再应用 (4)，必有 $T=0$。这证明了这一组要么全在一条直线上，要么没有三点共线。

## 2. 分组后求和

取 $B_j=100^{(3/2)^j}$，$j=0,1,\ldots$。由 $B_{j+1}=B_j^{3/2}$，(3) 给出一组互不相交的区间。

在没有三点共线的组里，每一种 $S$ 至多对应两点。否则三点都用同一个 $S$，有 $|T|<K^3/S\le L/S=D$，迫使 $T=0$。所有这类组加起来至多 $2\log_{10}K$ 个点。若所有 $M_i$ 都是素数幂，则[三个素数幂的排除](SharedLine.md#2-三个素数幂不能同时成立)适用，因为每个 $p_i>K$。这时只需再计入一开始去掉的点。

设另一类组有 $t\ge3$ 点，全都共线，按 $s_1>\cdots>s_t$ 排列。此时
$$
 t<2\log K/\log B_j . \tag{5}
$$
下面复述[共线计数](SharedLine.md#4-允许任意多个素因数)中依赖 $B_j$ 的部分。置
$$
 g=\gcd_i M_i,\quad U_i=M_i/g,\quad
 R=\operatorname{lcm}_i U_i,\quad X_i=R/U_i,\quad
 w_i=(s_i-s_t)/(g d),
$$
其中 $d$ 是所有整数 $(s_i-s_t)/g$ 的最大公因数。于是 $X_i=X_t+e w_i$，$e$ 是非零整数，因整数 $w_i$ 的最大公因数为 1。写 $W=w_1$。原来的上界改为
$$
 W<K/B_j,\qquad w_i X_i<R/B_j,\qquad
 w_i(W-w_i)<R/B_j.
$$
第二式用 $B_j(s_i-s_t)<M_i$。第三式在 $e<0$ 时用 $W-w_i\le X_i$，在 $e>0$ 时用 $W\le X_1$。

对 $h^\alpha\parallel R$，$h$ 为素数，$w_i$ 至多占据模 $h^\alpha$ 的两个余数类。这一步与原证明完全相同，所需的 $p_i>K$ 已满足。故令 $b=\lfloor(t-1)^2/4\rfloor,\ c=\lfloor t/2\rfloor$，有
$$
 R^b\mid\prod_{i<k}(w_i-w_k)< (R/B_j)^b W^c .
$$
右边的不等式逐次剥去两端，把每个中间点至两端的两个距离相乘即可。于是
$K/B_j>W>B_j^{b/c}\ge B_j^{(t-2)/2}$，得到 (5)。

在这些组上求和，点数小于或等于
$$
 \sum_{j\ge0}\frac{2\log K}{\log B_j}
 =3\log_{10}K.
$$
两类相加，再加上最初可能去掉的一项，定理得证。

## 3. 何时可以直接排除第四个解

在另一条界的假设下，$s_i\le M_i^{1/3}$，去掉 $s_i\le1$ 的点后，若还有三个解，则
$$
 |T|\le K^2u<K^{7/3}\le L/K<D .
$$
于是 $T=0$。但 (1)、(2) 给出 $M_i\le(u-v)uv<s_i^3\le M_i$，矛盾。

[BandTriple.lean](BandTriple.lean) 的 `line_div`、`line_height`、`line_cube` 和 `large_pair` 核验了 (2)、立方界和大公因数的提取。`extend_pair` 核验了 (4) 所用的合并模数步骤，大小条件写成两侧各自的平方界。分组、计数和与原题的整体连接仍是纸面证明。
