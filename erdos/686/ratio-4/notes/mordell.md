# 固定长度的显式上界，直接使用有效 Mordell 定理

令 $k\ge4$，$P_k(n)=(n+1)\cdots(n+k)$。对任意 $m\ge n\ge0$ 且 $P_k(m)=4P_k(n)$，有
$$
             \boxed{\ \log(m+1)<(15k)^{4\cdot10^{16}+1}.\ } \tag{1}
$$
若下面的平面模型光滑，指数可换为 $4\cdot10^{15}+1$。[按素数分组的证明](critical.md)适用于任意素数幂 $k$，还包括 $k=3p^a$ 以及 $p>3$ 时的 $k=2p^a,4p^a$ 等。[临界值的二进制分组](binary.md)也给出奇数部分不超过 255 的全部长度。特别地，$k=7$ 时
$$
            \log(m+1)<105^{4\cdot10^{15}+1}<2^{28\cdot10^{15}+7}. \tag{2}
$$
这里 $\log$ 为自然对数。与[单目标插值稿](one.md)相比，这个界的指数大幅降低，推导也更短。两者都无法把搜索范围缩到可执行的大小。这个上界只固定长度，不要求已经有第二组解。

## 1. 外部输入和核对范围

使用 Alpöge、匿名合作者及 Claude 工作中下列两条结果。[MIT 的核验总表](https://math.mit.edu/~drew/alpoge-anon-claude/index.html)给出构建、证明检查和与公布声明的比较。以下分别列出原声明和对应的核验页。原声明中的 `sorry` 是题目占位符，证明模块另列。

* [MordellPlaneCurves.Statement](https://math.mit.edu/~drew/alpoge-anon-claude/project-11/logs/MordellPlaneCurves.lean)，见 [project-11 的 MordellPlaneCurvesProved](https://math.mit.edu/~drew/alpoge-anon-claude/project-11/index.html)。在 $\mathbb Q$ 上，绝对不可约的二元多项式总次数至多 $\delta$，其函数域亏格至少 2，每个系数的绝对对数高度至多 $\eta$。则每个有理点的两坐标高度之最大值至多
$$
         (15\delta)^{2\cdot10^9}(1+\eta)+(15\delta)^{4\cdot10^{16}}.
$$
* [EffectiveMordellSharp.Special](https://math.mit.edu/~drew/alpoge-anon-claude/project-03/logs/EffectiveMordellSharp.lean) 的 `SmoothPlane`，见 [project-03 的 EffectiveMordellSharpProvedA](https://math.mit.edu/~drew/alpoge-anon-claude/project-03/index.html)。在 $\mathbb Q$ 上，若 $G$ 为 $N\ge4$ 次三元齐次式，各偏导在代数闭包中无公共非零零点，则其有理点的任意有定义的坐标比的高度至多
$$
           (15N)^{2\cdot10^8}(1+h_P(G))+(15N)^{4\cdot10^{15}},
$$
其中 $h_P$ 为所有非零系数高度之和。两个公式都用了 $[\mathbb Q:\mathbb Q]=1$ 和 $\operatorname{disc}\mathbb Q=1$。

本地下载了 [MIT 的 14 个源码分卷](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html)，对照[公布的 SHA-256](https://math.mit.edu/~drew/alpoge-anon-claude/source/tarballs.sha256)逐卷通过。核对了以上两个声明及证明入口，没有本地重编这些外部项目。两份源码声明的 SHA-256 如下。

| 文件 | SHA-256 |
|---|---|
| `project-11/src/Statements/MordellPlaneCurves.lean` | `054db6496b3217dd2dca3cfe5888795d76998dc26bc5b979099887438673d3c8` |
| `project-03/src/Statements/EffectiveMordellSharp.lean` | `a06de72225e4c09a7e610fb0147e95b39db7f34cc7ad6f08cfc69adc81a59f53` |

下文从已核验声明到本题的应用是书面推导。这里没有声称 MIT 检验了本题的证明。

## 2. 曲线满足什么条件

令 $P(T)=\prod_{j=0}^{k-1}(T+j)$，$A(x,y)=P(y)-4P(x)$，$G$ 是其 $k$ 次齐次化。整数点取 $x=n+1,\ y=m+1$。给出所需几何条件的简短核对。

1. 无穷远点由 $y^k=4x^k$ 给出，恰有 $k$ 个不同点且都光滑。有限奇点满足 $P'(x)=P'(y)=0$，两个导数根都是单根，所以二次项分解为两条不同直线，每个奇点都是普通结点。
2. 令 $\nu$ 为结点数。由[极值比较和小长度的模 7 检验](plane.md#2-一个低次关系不可能成立)，奇数 $k$ 时每个临界值至多出现一次，偶数时至多两次，且 $k=4,6$ 时无结点。故奇数 $\nu\le k-1$，偶数 $\nu\le 2(k-1)$。对 $k=7$ 另有直接核对。$R(s)=\operatorname{Res}_t(P'(t),P(t)-s)$ 模 11 为 $6s^6+5s^4+8s^2+10$，与 $R(4s)$ 互素，次数均未降低。故 $\nu=0$。
3. 在 $\mathbb Q$ 上若 $k$ 为奇数，最高次部分不可约，因为 $4^{1/k}$ 生成 $2^{1/k}$，后者次数为 $k$。若 $k$ 为偶数，最高次部分恰分成 $y^{k/2}\pm2x^{k/2}$ 两个不可约因子，均用 Eisenstein 判别法。若 $A$ 可约，两个 $k/2$ 次分支的交点只能是横截结点，从 Bézout 定理得 $\nu\ge k^2/4$，与上述界矛盾。特例 $4,6$ 用 $\nu=0$。故 $A$ 在有理数域上不可约。它还有光滑有理点 $(0,0)$，通过该点的几何分支唯一且为伽罗瓦不变，所以绝对不可约。
4. 由平面曲线亏格公式，归一化的亏格为 $(k-1)(k-2)/2-\nu$。奇数 $k\ge5$ 时至少为 $(k-1)(k-4)/2\ge2$，偶数 $k\ge8$ 时至少为 $(k-1)(k-6)/2\ge7$，其余 $4,6$ 也都至少为 2。

这验证了第一条声明中的 `HasLargeHeight`。具体地取 $\overline{\mathbb Q}(x,y)$ 为函数域，$x$ 超越，$x,y$ 生成整个域。声明中的 `Genus` 是用充分大次数除子的 Riemann–Roch 等式定义的。曲线函数域中平凡限制到常数域的归一化离散赋值与光滑射影模型的闭点一一对应，常数域代数闭，故每个闭点次数为 1。取次数至少 $2g-1$ 即符合定义。若 $\nu=0$，Euler 齐次恒等式说明共同偏导零点必在 $G=0$ 上，所以也满足第二条声明的 `Smooth`。

## 3. 代入和范围

$P$ 的系数都是非负整数，总和 $P(1)=k!$。因此 $G$ 至多有 $2k$ 个非零系数，各自高度至多 $\log(4k!)$。两条定理的高度因子均可用
$$
           1+2k\log(4k!)<(15k)^4
$$
控制。取 $\delta=N=k$，幂次较小的项小于第二项，直接得到 (1) 和光滑时的改进。$k=7$ 时再用 $105<2^7$ 即得 (2)。例如若同时采用[长度 7 的连分数排除](deep.md#4-单独延长长度-7-的检查)，那一组假想解须满足
$$
        2^{28}\log 2 < \log(n+4) < \log(m+1) < 105^{4\cdot10^{15}+1}.
$$

**与长度上界的关系。** 若进一步采用[大公因数定理的证明稿](gcd.md#5-对比值-4-的统一范围)，令 $B=2^{1000\cdot2^{7500}}$，则当 $k\ge B$ 时有 $\log(n+1)< B^4$。当 $4\le k<B$ 时，由 (1) 得
$$
  \log_2\log(n+1)<(4\cdot10^{16}+1)(4+1000\cdot2^{7500})<2^{7566}
$$
（$n=0$ 可直接略过取对数）。最后一步用 $1001(4\cdot10^{16}+1)<2^{66}$。因此连同 $k=2,3$ 的已知排除，所有长度可统一取 $\log(n+1)<2^{2^{7566}}$。这一统一结论仍需要大公因数证明稿及[素数估计](mean.md)无误。外部有效 Mordell 定理本身只给出 (1) 和相应的逐长度界。
