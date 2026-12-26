# 避开一批同余类，最迟要走多远

这是一个有限的筛法引理。给出一张禁用同余类表，若完整周期内有一定比例的下标能避开全表，那么在多长的区间内一定能找到这样的下标？这里允许不同模数有公因数，甚至允许许多类有共同的交点。

## 1. 结论

取 $Z\ge2$，有限表中的第 $i$ 个条件是
$$
 E_i=\{t:t\equiv b_i\bmod k_i\},\qquad 1\le k_i\le Z.
$$
集合 $E_i$ 表示命中，目标是避开。令 $M$ 是这些模数的最小公倍数，$\mathbf E$ 表示模 $M$ 的均匀平均，$\mathbf E_T$ 表示任意连续 $T$ 个整数的均匀平均。记 $\tau$ 为正约数个数，并置
$$
 f=\mathbf1_{\bigcup E_i},\quad w=\sum_i\mathbf1_{E_i},\quad
 \Lambda=\sum_i\frac{\tau(k_i)^4}{k_i},\qquad \delta=1-\mathbf E f .
$$

**定理。** 存在绝对常数 $C$。若 $\delta>0$，则
$$
 \boxed{\qquad
 T\ge Z^{C\log(2(1+\Lambda)/\delta)}
 \quad\Longrightarrow\quad \mathbf E_T(1-f)\ge\delta/2 .
 \qquad} \tag{1}
$$
例如若 $\Lambda,\delta^{-1}\le(\log Z)^a$，那么只需 $T=Z^{O_a(\log\log Z)}$。$M$ 的大小不出现在这里。应用到原题时，第 $i$ 个条件是一个素数整除商，模数是它在可行位数数列中的出现周期。

**思路来源。** [Bazzi 的定理](https://epubs.siam.org/doi/10.1137/070691954)和 [Razborov 的简证](https://people.cs.uchicago.edu/~razborov/files/bazzi.pdf)研究许多个布尔合取条件的并集在有限阶独立性下的概率。这里直接使用素数幂坐标，按频率的最小周期计费。第 3 节给出相应的随机限制论证，第 4 节在每个 $E_i$ 内再用一次，从而把误差中的表长换成 $\Lambda$。下文给出完整证明，不需要把同余类独立性认作布尔比特独立性。

## 2. 频率的最小周期

对 $p^J\parallel M$，模 $p^J$ 的坐标写成从低到高的 $J$ 个 $p$ 进制数位。不同素数的坐标独立。$\mathcal E_{p,j}$ 表示保留其低 $j$ 位和全部其他素坐标，将这个素坐标余下的数位均匀平均。定义正交投影
$$
 \Delta_{p,0}=\mathcal E_{p,0},\qquad
 \Delta_{p,j}=\mathcal E_{p,j}-\mathcal E_{p,j-1}\quad(1\le j\le J),
 \qquad \Delta_b=\prod_{p\mid M}\Delta_{p,v_p(b)}\quad(b\mid M).
$$
在一个素坐标上，保留低 $j$ 位恰好保留周期整除 $p^j$ 的加法特征标。故 $\Delta_b$ 取出最小正周期恰好为 $b$ 的频率，且 $f=\sum_{b\mid M}\Delta_b f$。以下 $\|\cdot\|_2$ 均用概率测度。

**频率引理。** 对绝对常数 $C_0,c_0>0$，有
$$
 \sum_{b>D}\|\Delta_b f\|_2^2
 \le C_0\exp\left(-c_0\frac{\log D}{\log Z}\right)\qquad(D\ge1). \tag{2}
$$
这里及下文投影只对群大小的约数求和。也可以在 $M$ 内保留某些用不到的坐标，只要每个 $p^J\parallel M$ 满足 $p^J\le Z$。恒为 0、恒为 1 的函数也适用。

## 3. 一次随机限制

令 $\rho=1/128$，$\alpha_p=\rho\log p/\log Z$。对每个 $p^J\parallel M$，独立地取以下随机限制。

* 以概率 $1-J\alpha_p$，将该坐标固定为一个均匀值。
* 对每个 $1\le j\le J$，以概率 $\alpha_p$，留下一个布尔变量。先均匀取前 $j-1$ 个低位，再从第 $j$ 位起独立均匀地取两个后缀。布尔变量的两个值分别选取这两个后缀。允许两者相同。

注意 $J\alpha_p\le\rho$。给定限制 $\mathcal R$ 后，记布尔函数为 $f_{\mathcal R}$。

### 3.1. 询问布尔变量的次数

固定表的顺序。在当前限制和已知答案下，选第一个仍有可能命中的 $E_i$。若不存在就输出 0。对于 $p^{a_p}\parallel k_i$，一次询问所有在 $j\le a_p$ 处留下且尚未询问的布尔变量，按固定顺序逐个问完这组。即使两个选项都可用，也问到。若组为空，所选条件必已成立，输出 1。每组问完后继续同一规则。得到的决策树最大深度记为 $H(\mathcal R)$。

对每个整数 $t\ge1$ 有
$$
 \Pr(H\ge t)\le \sum_{s\ge t}\left(\frac{8\rho}{1-\rho}\right)^s . \tag{3}
$$
为证此式，若有长度至少 $t$ 的路径，按固定规则选一条，走到第一次问完至少 $t$ 个变量的完整组末。设共问了 $s$ 个，分组大小为 $s_1,\ldots,s_v$。把这些变量对应的素坐标都改为固定值。改用的值是当时使所选 $E_i$ 成立的某个选项，若两个都可以则取第一个。不同素坐标上的选择可以同时成立。此处用的选项可以与路径上的实际答案不同。

说明怎样从改后的限制恢复原限制和路径。先给出组大小。在改后的限制中，第一个**无论怎样补全都成立**的条件就是第一组原先选择的 $E_i$。因为更早的条件在原限制中已不可能成立，而所选条件的全部相关变量都改成了使其成立的值。记录这一组用了其中哪些素数、各自的 $j$、使其成立的选项编号、路径上的实际答案及另一个后缀。恢复该组的变量后，暂按路径答案固定它们。这样就可以继续认出下一组的条件。同一个论证适用到最后一组。因此这些记录足以恢复原限制。

现在比较原限制和改后限制的概率。对一个由留下变量改成固定值的素数 $p$，设 $j$ 已给出，并且知道用了哪一个选项。这个选项的值边缘分布均匀，另一个后缀在给定它之后均匀。因此原概率与改后概率的比值，等于
$$
 \frac{\alpha_p}{1-J\alpha_p}\,p^{-(J-j+1)}.
$$
逐一给出另一个后缀并求和，最后一个因子正好抵消。选项编号和路径答案合计至多 4 种。对于已认出的条件，若一组有 $r$ 个变量，所有这类记录的概率比之和至多
$$
 \left(\sum_{p^{a_p}\parallel k_i}\frac{4a_p\alpha_p}{1-\rho}\right)^r
 \le\left(\frac{4\rho}{1-\rho}\right)^r ,
$$
因为 $\sum a_p\log p=\log k_i\le\log Z$。这个上界对之前每一种记录都成立，故可以逐组相乘。$s$ 的有序正整数分拆至多 $2^s$ 种，再对改后的限制按其概率求和即得 (3)。

### 3.2. 从树深度得到频率界

取两组均匀的布尔符号，在对应位置上相关系数为 $z\in[0,1]$，各对之间独立。即两个符号以概率 $(1-z)/2$ 不同。布尔函数在这两组输入上取值的乘积均值为
$\sum_S z^{|S|}\widehat f_{\mathcal R}(S)^2$，其中使用正交的符号乘积基。另一方面，对一个素坐标，若被选中的是层 $j$ 且符号不同，就在保留低 $j-1$ 位的条件下重新均匀抽取后缀。对周期为 $p^a$ 的频率，恰在 $j\le a$ 时这种重抽使该项均值为零。对限制也取平均，得到
$$
 \mathbf E_{\mathcal R}\sum_S z^{|S|}\widehat f_{\mathcal R}(S)^2
 =
 \sum_{b\mid M}\|\Delta_b f\|_2^2\prod_{p\mid b}
  \left(1+\frac{z-1}2 v_p(b)\alpha_p\right). \tag{4}
$$
这是有限多项式恒等式，可以在 $z=2$ 使用。决策树的每片叶子用沿路径的至多 $H$ 个符号条件的乘积表示，故布尔函数的次数至多为 $H$。由 Parseval 等式和 (3)，左边至多 $\mathbf E_{\mathcal R} 2^H\ll1$。右边中每个乘积至少为
$$
 \exp\left(\frac14\sum_{p\mid b}v_p(b)\alpha_p\right)
 =\exp\left(\frac{\rho\log b}{4\log Z}\right).
$$
这证明 (2)，可取 $c_0=\rho/4$。

## 4. 固定一个命中条件后的误差

取 $D\ge Z$，记
$$
 g=\sum_{b\le D}\Delta_b f,\qquad
 \epsilon=C_0\exp\left(-c_0\frac{\log(D/Z)}{\log Z}\right).
$$
**加权估计。** 有
$$
 \boxed{\quad \mathbf E\, w(1-g)^2\le \epsilon\Lambda .\quad} \tag{5}
$$
这里 $w$ 在一些点上可能很大。直接用最大值会受到整张表长度的影响。

固定 $E_i$，写 $k=k_i$。在每个 $p^J\parallel M$ 中把低 $a_p=v_p(k)$ 位组成的变量记入 $x$，余下的 $J-a_p$ 位记入 $y$。于是 $x,y$ 构成独立均匀的两个数位组，大小分别为 $k,M/k$，原来的条件 $E_i$ 恰好固定 $x=x_0$。对**任意**给定 $x$，$f(x,\cdot)$ 仍为一批同余类的并。原先模 $k_j$ 的类，代入后或者为空，或者在 $y$ 上只固定每个素坐标前 $\max(v_p(k_j)-a_p,0)$ 个低位。用中国剩余定理，这就是模 $k_j/(k_j,k)$ 的一个类。因此 (2) 对 $f(x,\cdot)$ 一致适用。

给两个数位组分别定义第 2 节的投影 $\Delta_d^x,\Delta_c^y$，其中 $d\mid k,\ c\mid M/k$。这是按数位分成的概率空间，不要求 $k$ 与 $M/k$ 互素。联合投影 $\Delta_d^x\Delta_c^y$ 落在原投影 $\Delta_b$ 的像内，其中
$$
 v_p(b)=\begin{cases}
 a_p+v_p(c)& p\mid c,\\
 v_p(d)& p\nmid c.
 \end{cases} \tag{6}
$$
确实，若投影取的是高位中第 $j$ 位与前一层的条件平均之差，就在全部低位上作用为恒等算子。若把整个高位组平均掉，就只剩低位投影。因此各联合投影按 (6) 相加恰为原来的分解。

特别地 $c\le b\le kc$。固定 $d$，把满足 $b(d,c)>D$ 的 $\Delta_c^y f$ 相加。对每个 $x$，该和在 $y$ 上的二次均方根都不超过 $\sqrt\epsilon$，因为只用了 $c>D/k$ 的正交投影。再作用 $\Delta_d^x$ 时，对这个一致界至多乘 $2^{\omega(d)}$，因为每个取差的素坐标用两个条件均值，不取差的用一个。按 $d$ 用三角不等式，
$$
 \|(f-g)(x_0,\cdot)\|_{2,y}
 \le\sqrt\epsilon\sum_{d\mid k}2^{\omega(d)}
 \le\sqrt\epsilon\,\tau(k)^2 .
$$
在 $E_i$ 上 $f=1$，而这个条件的概率为 $1/k$。平方后按 $i$ 求和就得到 (5)。

## 5. 有限区间

$g$ 是实函数。最小周期不超过 $D$ 的加法特征标至多 $D^2$ 个，故由 Parseval 和 Cauchy 不等式，其系数绝对值和至多 $D$。$g^2$ 和 $(1-g)^2$ 的展开分别有至多 $D^2$ 和 $(1+D)^2$ 的系数绝对值和，每个乘积项的周期至多 $D^2$。再乘一个 $\mathbf1_{E_i}$ 时，周期至多 $ZD^2$。绝对值至多 1、周期为 $r$ 的函数，连续 $T$ 项均值与完整周期均值之差至多 $2r/T$。所以
$$
 \begin{split}
 \mathbf E_T g^2 &\le 1-\delta+O(D^4/T),\\
 \mathbf E_T w(1-g)^2 &\le \epsilon\Lambda+O(Z^2\Lambda D^4/T).
 \end{split} \tag{7}
$$
第一行用了 $\mathbf E g^2\le\mathbf E f^2=1-\delta$。第二行用了条件个数至多 $Z\Lambda$。

对任意 $\eta>0$，逐点有
$$
 f\le g^2+\eta+\eta^{-1}w(1-g)^2. \tag{8}
$$
若命中，就用 $w\ge1$ 及 $1-g^2\le2(1-g)\le\eta+(1-g)^2/\eta$。若没有命中，右侧非负。取 $\eta=\delta/8$，并令
$$
 D=Z^{C_1\log(2(1+\Lambda)/\delta)}.
$$
$C_1$ 取足够大的绝对常数，便有 $\epsilon\Lambda\le\delta^2/128$。取 (1) 中的 $C$ 更大一些，使 (7) 的两项绝对误差也各不超过 $\delta^2/128$。由 (8) 即得 (1)。

这个结论只用有限表。若不断加大试除范围，$\Lambda$ 和完整周期内留下的比例 $\delta$ 也会变化，因而不能直接对无穷表取极限。

## 6. Lean 核验范围

[PeriodCost.lean](PeriodCost.lean) 中的 `Sieve.period_cost` 证明了第 5 节所用的单个周期误差界。[WeightedAvoid.lean](WeightedAvoid.lean) 中的 `Sieve.weighted_avoid` 直接将
$$
 \delta g(t)^2+8w(t)(1-g(t))^2
$$
分解为有界实周期函数的有限和。假定各项周期 $d_i\mid M$、绝对值上界 $H_i$，且
$$
 8\sum_i d_iH_i\le T\delta^2,\qquad
 \mathbf E g^2\le1-\delta,\qquad
 \mathbf E w(1-g)^2\le \delta^2/64 .
$$
则长度为 $T$ 的任一区间内，至少 $T\delta/2$ 项通过筛选。这里 $w$ 是给定整数列的项被表中多少个整数整除。第 5 节的 Fourier 展开逐项取实部就给出这种分解，放大 (1) 的绝对常数即可满足第一条。`Sieve.rough_quotient` 再把非空的通过集合应用到原题的商，说明若某个通过的商 $Q<(Z+1)^2$，且已排除不超过 $Z$ 的全部素数，则该商为素数并给出原题的不动点。第 2 至 4 节的频率估计及上述假设在具体表上的成立仍是纸面论证。
