# 四项等式、例外曲线与椭圆曲线上的一个点

本页把[平方距离](SplitDistance.md)中的两个小整数 $b,c$ 固定下来。这里的曲线论证是纸面证明，[SplitCurve.lean](SplitCurve.lean) 验证了所用的初等配方。

取固定的正整数 $b,c$，考察
$$
 cu^2+100bv^2-buv^3=10000\cdot10^j,\qquad
 u,v\ge1,\quad (u,v)=1,\quad (uv,10)=1,\quad j\ge0. \tag{1}
$$

**曲线定理。** 任意固定的非零多项式 $P\in\mathbb Q[U,V]$，只能使有限多组 (1) 的解满足 $P(u,v)=0$。此结论不使用 abc。

**加上四项 abc 后的推论。** 若采用第 4 节写明的不等式，则对每一对固定的 $b,c$，(1) 只有有限多组解。因此沿[原判别式条件](SplitDistance.md)的任何一列 $M\to\infty$ 的解，都有
$$
 \frac{10^g}{M^3}\longrightarrow0,\qquad
 g=\ell(q)-\ell(r).
$$
等价地，$3\log_{10}M-g\to+\infty$。这仍要求判别式是有理数的平方。本页没有处理任意数字结构的 $r$。

## 1. 一个椭圆曲线引理

对正整数 $D$，椭圆曲线
$$
 E:\quad Y^2=X^3-DX
$$
的有限有理点若 $Y\ne0$，则它在群中有无穷阶。

证明如下。任取不整除 $2D$ 且 $p\equiv3\bmod4$ 的素数 $p$。模 $p$ 时，$X$ 与 $-X$ 处的右边互为相反数，$-1$ 不是平方。把所有横坐标配对并算上无穷远点 $O$，得 $\#E(\mathbb F_p)=p+1$。由[良约化处的扭点单射，Stoll 讲义定理 19.5](https://www.mathe2.uni-bayreuth.de/stoll/teaching/ElliptischeKurven-SS2023/Notes-EllipticCurves-pub-screen.pdf#page=82)，每个有理扭点的阶均整除 $p+1$。

若阶有奇素因子 $s$，由中国剩余定理和狄利克雷算术级数定理，可另取这样的 $p$ 满足 $p\equiv1\bmod s$，矛盾。再取 $p\equiv3\bmod8$，知阶整除 4。$Y\ne0$ 排除了 1 和 2。若阶为 4，倍点的横坐标
$$
 X(2P)=\frac{(X^2+D)^2}{4Y^2}
$$
为正，且是 $X^3-DX$ 的根，只能是 $a=\sqrt D$，此时 $a$ 为有理数。然而
$$
 (X^2+D)^2-4a(X^3-DX)=(X^2-2aX-a^2)^2
$$
不能为零，因为 $X/a$ 为有理数。引理得证。

## 2. 多项式等式把一个点变成扭点

**引理。** 设 $D$ 为正整数，$\lambda\in\mathbb Q^\times$，$h\ge1$。不存在 $L,N\in\mathbb Q[Z]$ 满足
$$
 N^2-L^3+D L=\lambda Z^h,\qquad N(0)\ne0. \tag{2}
$$

如果 $L$ 是常数，$N^2=N(0)^2+\lambda Z^h$，右边没有重根，矛盾。以下设 $L$ 非常数。在第 1 节的 $E$ 上定义正则于仿射部分的函数
$$
 f(X,Y)=\prod_{\alpha:\,L(\alpha)=X}\big(N(\alpha)-Y\big),
$$
其中根按重数计算。由对称多项式定理，$f$ 是 $X,Y$ 的有理系数多项式，因为 $L$ 的首项系数是固定非零常数。由 (2) 及 $E$ 的方程，
$$
 f(X,Y)f(X,-Y)
  =\prod_{\alpha:\,L(\alpha)=X}\lambda\alpha^h
  =c_0\big(X-L(0)\big)^h
$$
其中 $c_0$ 为非零常数。故这个函数不恒为零。若 $f(X,Y)=0$，则某个 $\alpha$ 给出 $(X,Y)=(L(\alpha),N(\alpha))$，代入 (2) 得 $\alpha=0$。反过来 $P=(L(0),N(0))$ 确是零点。

于是 $f$ 只有一个几何零点 $P$，唯一可能的极点是 $O$。其主除子形如 $m(P)-m(O)$，$m>0$。由[主除子判据，Stoll 讲义定理 10.15](https://www.mathe2.uni-bayreuth.de/stoll/teaching/ElliptischeKurven-SS2023/Notes-EllipticCurves-pub-screen.pdf)，有 $mP=O$。这与第 1 节矛盾。

## 3. 为什么固定曲线会给出 (2)

假设某条曲线含有无穷多组 (1) 的解。选择一个含无穷多组解的几何不可约分支。它及其每个伽罗瓦共轭都有无穷多个公共点，所以它定义在 $\mathbb Q$ 上。下文舍去有限多个奇点，在光滑射影模型上工作。

令 $F(U,V)=cU^2+100bV^2-bUV^3$。**先要排除 $F$ 在该分支上为常数的情况。** 若为常数，则 $j$ 固定。令 $w=2cu-bv^3$，配方有
$$
 w^2=b^2 v^6-400bc v^2+40000 c\cdot10^j. \tag{3}
$$
当 $v$ 足够大，右边严格介于 $(bv^3-1)^2$ 与 $(bv^3)^2$ 之间。故 $v$ 有界，继而 $u$ 有界，矛盾。

现在 $F$ 非常数，可取 $j\to\infty$ 的子列。将 $1/F$ 也当成一个坐标，所得仿射曲线上有无穷多个坐标属于 $\mathbb Z[1/10]$ 的点。由 [Siegel–Mahler 定理，见 Zannier 对 $S$ 整点与光滑模型的说明](https://link.springer.com/article/10.1007/s00209-022-03030-7)，曲线亏格为 0，且坐标 $U,V,1/F$ 合计至多有两个不同的几何极点。

* 由于 $F$ 是非常数多项式函数，它在射影模型上有极点，因而 $U,V$ 至少有一个在该处有极点。
* 取一条在 $\mathbb Q_2$ 处收敛的子列，这可由射影模型的紧性做到。$u,v$ 始终为 2 进单位，故极限点 $P_0$ 上 $U,V$ 正则且都是 2 进单位。由 $j\to\infty$ 知 $F$ 在此为零，$1/F$ 有极点。

这两个点不同，已用尽所允许的极点。故 $U,V$ 的极点只有前一处 $P_\infty$，$F$ 的零点只有 $P_0$。各点由唯一性都是有理点。亏格为零且有有理点，故可取有理参数 $Z$ 使 $P_0,P_\infty$ 分别为 $0,\infty$。现在 $U,V$ 是有理系数多项式，且 $F(U,V)=aZ^h$，其中 $a\ne0$、$h\ge1$。

置
$$
 L=b^2 V^2,\qquad N=b^2(2cU-bV^3),\qquad D=400 b^3 c.
$$
直接展开得
$$
 N^2-L^3+DL=4b^4 c\,F(U,V)=4b^4 c a Z^h .
$$
最后核对 $N(0)\ne0$。由
$$
 cU(0)^2=b V(0)^2\big(U(0)V(0)-100\big)
$$
及两个坐标都是 2 进单位，有 $v_2(c)=v_2(b)$。故 $2cU(0)$ 比 $bV(0)^3$ 多一个因子 2，两者不可能相等。这就得到第 2 节禁止的等式，曲线定理得证。

## 4. 从曲线定理到所有解所需的额外输入

本节采用如下四项 abc 不等式。对每个 $\epsilon>0$，存在非零齐次多项式 $P$（三个变量，有理系数）及常数 $K$，使得任意四个非零整数 $a_i$ 满足
$$
 \sum_{i=1}^4 a_i=0,\qquad \gcd(a_1,a_2,a_3,a_4)=1,\qquad
 P(a_1,a_2,a_3)\ne0
$$
时均有
$$
 \max_i|a_i|\le K\,\operatorname{rad}\big(|a_1a_2a_3a_4|\big)^{1+\epsilon}. \tag{4}
$$
这里 $\operatorname{rad}$ 只把各个不同素因子相乘一次。

这个输入对应 [OpenAI 的 `sharp_higher_abc` 声明](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/ComparatorChallenges/SharpHigherABC.lean#L370-L399)中 $n=3$、两个数域都为 $\mathbb Q$、比例域次数上界为 1 的特例。此时高度为最大绝对值的对数，坐标已互素，故出现不等赋值的素数恰为整除乘积的素数。相对分歧项为零，底域代价为 1。这里的链接是核对命题用的测试声明。[MIT 的独立检查记录](https://math.mit.edu/~drew/abc/)将 `SharpHigherABC` 列为各项检查均通过，并说明检查的范围。本项目没有导入或重放这套外部解答，以下将 (4) 明列为前提。

取四元组
$$
 (cu^2,\,100bv^2,\,-buv^3,\,-10000\cdot10^j)
$$
并约去公因子。公因子至多为 $100bc$，因为 $(u,v)=1$。约分后乘积的 $\operatorname{rad}$至多为 $10bcuv$。另一方面，
$$
 \max(u^2,uv^3)\ge\sqrt{u^2\cdot uv^3}=(uv)^{3/2}.
$$
所以 (4) 取 $\epsilon=1/4$ 后，除去 $uv$ 有界的情形，一定有
$$
 P(cu^2,100bv^2,-buv^3)=0 .
$$
这里用到了齐次性。代入后的多项式不恒为零。事实上，将第一、三坐标分别除以第二坐标，所得两个 Laurent 单项式的指数向量为 $(2,-2)$ 和 $(1,1)$，线性无关，所以不同项不可能消去。现在应用曲线定理即可。

## 5. 代回前缀

任取固定的 $\eta>0$，假设 $10^g\ge\eta M^3$。沿用[平方距离第 1 至 3 节](SplitDistance.md)的分解，$T=10^{\lfloor g/2\rfloor}$，$M=uv$，$C=A/10^{g\bmod 2}$。仍有 $50Ty<M^2$，从而
$$
 y^2<\frac{M}{250\eta},\qquad
 0<K=\frac{y^2+10000C}{M+100}<100+\frac1{250\eta}.
$$
同一分解给出 $K=bc$、$(u,v)=1$ 及 (1)，其中 $j=\lfloor g/2\rfloor$。所以只有有限多组 $b,c$。由第 4 节，各对只有有限多组 $u,v$，故 $M$ 有界。结论对任意 $\eta>0$ 成立，即得本页的极限。这里没有给出如何从 $\eta$ 计算有效的前缀上限。
