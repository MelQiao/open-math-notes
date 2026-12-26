# 只看相邻两位，就能限制整个不动点的长度

写 $\ell(x)$ 为十进制位数，取 $\ell(0)=0$。令 $D=\ell(n)$。在 $n$ 的十进制写法里，数有多少对相邻数字介于 **05 和 94** 之间，含两端，允许重叠。把这个数记为 $J(n)$。例如 $10599$ 有 10、05、59、99 四对，其中前三对计入，所以 $J(10599)=3$。

**定理。** 如果 $n\ge2,\ a(n)=n$，那么
$$
 \boxed{\qquad D\le120\cdot 2^{J(n)}.\qquad} \tag{1}
$$
还可以把好几段长串一起压缩。把相邻对的位置从右向左用 $0,\ldots,D-2$ 编号。取 $r$ 个半开整数区间，每个区间内的相邻对都**不**计入 $J(n)$。允许区间重叠。若区间并集以外还有 $K$ 个位置，则
$$
 \boxed{\qquad D\le(120+14K)\,2^r.\qquad} \tag{2}
$$
特别地，任取 $r$ 段不重叠的连续 0 或连续 9，把每段都缩成一位，剩余 $L$ 位。那么 (2) 中可取 $K=L-1$。只需对每段删去它内部的相邻对。

还有一个直接关于构造的推论。若
$$
 n=\sum_{i=1}^r c_i10^{e_i},\qquad c_i\in\mathbb Z,\quad e_i\in\mathbb Z_{\ge0},
 \qquad W=\sum_i\ell(|c_i|),
$$
则
$$
 \boxed{\qquad D\le\big(120+14(W+r)\big)\,2^r .\qquad} \tag{3}
$$
正负号可以混用，指数可以重复，间隔不限。例如对任一固定的非常数整系数多项式 $F$，只有有限多个 $k\ge0$ 能使 $F(10^k)$ 成为原题的解。即使每项各选一个指数，结论仍限制所得整数的位数。把 $10^j-1$ 写成两个带符号的项，就能看到为何既要处理长串 0 也要处理长串 9。

(1)、(2) 和第 5 节的带权不等式均已从 DeepMind 的定义在 Lean 中证明，见文末。对任意给定的表达式，从带权不等式得到 (3) 的最后一步合并是纸面证明。直接使用已形式化的版本，(3) 中的 $W+r$ 换成 $W+r(1+\ell(r))$ 即可。都不依赖素数分布、abc 或数值搜索。

## 1. 为什么选 05 至 94

用 $[x]_i$ 表示与整数 $x$ 模 $10^{i+1}$ 同余，且落在
$$
 [-5\cdot10^i,\,5\cdot10^i)
$$
内的唯一整数。比如 $[1999]_2=-1$，而 $[1999]_3=1999$。从 $[x]_i$ 变成 $[x]_{i+1}$，正好移动一位。若位置 $i$ 处的相邻对为 00 至 04，两个代表元都是同一个非负余数。若是 95 至 99，两个代表元都是同一个负余数。实际上
$$
 [x]_{i+1}\ne [x]_i
 \quad\Longleftrightarrow\quad
 5\le\left\lfloor x/10^i\right\rfloor\bmod100\le94. \tag{4}
$$
这里必要时可在左边补零。只用从左向右的蕴含。令 $E_i(p)=\ell(|[p]_i|)$。每个素数 $p$ 都不被 10 整除，所以 $1\le E_i(p)\le i+1$。并且 $E_i(p)\le\ell(p)$，因为当 $i\ge\ell(p)$ 时 $[p]_i=p$。

## 2. 所有单次质因数的余数不能同时很小

记 $S=\{p:v_p(n)=1\}$，$s=|S|$，$R=n/\prod_{p\in S}p$，$q$ 为最大素因数，$d=\ell(q)$。由[已有界](Length.lean)，
$$
 R<10^{120+12s},\qquad
 n\equiv1\bmod 10\ \Longrightarrow\ R<10^{95+16s}.
$$
若 $S$ 非空，还有 $R>11$。确实，$10n\ge10^D$，右侧是每块位值的乘积。每个单次块位值严格大于 $10p$。消去单次素数的乘积，知 $R$ 严格大于全部重复块位值的乘积。若没有重复块则 $R=1$，矛盾。若有重复块，其位值至少为 100。

先设 $q\in S$。从末尾读得
$$
 n\equiv 10q+1\bmod 10^{d+1}.
$$
对每个 $0\le i\le d$，令 $U_i=\prod_{p\in S}[p]_i$，则
$$
 10^{i+1}\mid R U_i-10[q]_i-1.
$$
这是非零整数，因为 $|10[q]_i+1|\le11|U_i|<R|U_i|$。所以
$$
 \boxed{10^{i+1}\le (R+11)\prod_{p\in S}|[p]_i|.} \tag{5}
$$
定义
$$
 H_i=96+16s+\sum_{p\in S} E_i(p).
$$
由 (5) 知 $H_i\ge i+2$。另一方面，$H_0\le96+17s$，且 $D\le H_d$，最后一步用到所有 $[p]_d=p$。

## 3. 每次变化至多使上界翻倍

对每个 $p\in S$，从它的个位向左读。$E_i(p)$ 变化时新值至多为 $i+2\le H_i$。若这一步有 $t_i$ 个这样的素数的代表元改变，则
$$
 H_{i+1}\le(1+t_i)H_i\le2^{t_i}H_i .
$$
从 $i=0$ 到 $d-1$，每个 $p$ 的代表元最多变 $J(p)+1$ 次。多算的一次是人为在 $p$ 最高位左边补了零。

现在按实际编码来数。每个 $p\in S$ 后面都跟一个 1。该数字同左邻组成 11 到 91 之间的一对，同右邻组成 10 到 19 之间的一对。只有最右端可能缺一对。这些位置互不重叠，也都不在单次素数的内部。因此
$$
 \sum_{p\in S}J(p)+2s\le J(n)+1,\qquad
 \sum_{i<d}t_i\le J(n)+1-s .
$$
故 $D\le(96+17s)2^{J(n)+1-s}$。由 $s\ge1$ 得 $96+17s\le120\cdot2^{s-1}$。

若 $q\notin S$，[已有界](Length.lean)给出 $D\le120+20s+2s^2\le120\cdot 2^s$。两种分支都满足 $s\le J(n)$，故 (1) 成立。

## 4. 为什么一整段只需要付一次代价

给定 (2) 中的区间族。对每个区间 $I$，令 $h_I$ 为它覆盖的单次素数**内部**相邻对总数。由于 $p$ 的个位同紧跟的 1 必定计入 $J(n)$，一个区间至多碰到一个单次素数的内部。因而 $h_I\le d-1$。即使有重叠，仍有
$$
 \sum_{p\in S}\ell(p)\le s+K+\sum_I h_I,\qquad
 D\le B+\sum_I h_I,\qquad B=120+14K, \tag{6}
$$
这里用了 $s\le J(n)\le K$ 和 $R<10^{120+12s}$。

证明对每个 $I$ 还有
$$
 h_I\le B+\sum_{J:\,h_J<h_I}h_J . \tag{7}
$$
若 $q\notin S$，[重复素因数的大小界](Weight.lean)给出 $d\le9+2s$，直接成立。设 $q\in S$，取 $k=h_I$。对每个 $p\in S$，只取它最右侧 $E_k(p)$ 位内部的相邻对。我们断言这些位置全都避开 $h_J\ge k$ 的区间 $J$。

假如其中某位置 $i$ 属于这样的 $J$，这里 $i$ 从 $p$ 的个位开始编号，则 $i+1<E_k(p)\le k+1$。由于 $J$ 覆盖的内部对都在同一个 $p$ 内，连续且不少于 $k$ 个，它们必须包含 $i,i+1,\ldots,k-1$。由 (4) 得 $[p]_k=[p]_i$，所以 $E_k(p)\le i+1$，矛盾。于是
$$
 k+2\le H_k\le96+17s+K+\sum_{J:\,h_J<k} h_J .
$$
由 $2s\le K+1$ 得 (7)。把所有 $h_I$ 从小到大排列，从 $B$ 开始逐个加上去。每个加数都不超过当时的总和，故最终至多 $B2^r$。这和 (6) 一起证明了 (2)。

## 5. 任意带符号的整数系数

给每项一个整数宽度 $w_i\ge0$，只要对每个 $k\ge0$ 满足
$$
 \sum_{i:\,e_i+w_i\le k}|c_i|10^{e_i}<5\cdot10^k , \tag{8}
$$
就有
$$
 D\le\left(120+14\sum_i(w_i+1)\right)2^r . \tag{9}
$$
例如 $r|c_i|<5\cdot10^{w_i}$ 对每项成立就够了。可以直接取 $w_i=\ell(r)+\ell(|c_i|)$。

对每个 $e_i$，令 $u_i$ 为所有 $e_j<e_i$ 的 $e_j+w_j$ 的最大值，空集取 0。将 $[u_i,e_i-1)$ 内的相邻对删掉，空区间不用管。若 $k$ 在该区间，较低项合计的绝对值小于 $5\cdot10^k$，其余项都是 $10^{k+2}$ 的倍数，故该相邻对不计入 $J(n)$。

反过来，每个没删掉的 $k$ 都在某个 $[e_i-1,e_i+w_i)$ 内。因为 $k\le D-2$，不能所有 $e_i+w_i\le k$，否则 (8) 会使 $n<10^{k+1}$。在 $e_i+w_i>k$ 的项中选 $e_i$ 最小的，就有 $u_i\le k$，而未删去又保证 $e_i-1\le k$。所以 $K\le\sum(w_i+1)$，用 (2) 得 (9)。

最后说明怎样省去 $\ell(r)$。去掉零项。若有两项 $e_i\le e_j<e_i+\ell(|c_i|)$，就把它们合并到 $e_i$ 处。新系数为 $c_i+c_j10^{e_j-e_i}$，其长度至多是两原长度之和，因为两个加数的长度都至少比这个和小 1。若恰好抵消，则删去。每一步项数下降，总宽度不增。结束时各项所占的位置不相交，取 $w_i=\ell(|c_i|)$ 即可。此时 (8) 左侧把互不重叠的数字段放在最低 $k$ 位，总和小于 $10^k$。应用 (9) 并用合并前的项数和总宽度作上界，即得 (3)。

## 6. Lean 中的对应关系

* [PairMarks.lean](PairMarks.lean) 的 `inside` 从原题定义数出内部相邻对及指数 1 的贡献。[MarkedResidue.lean](MarkedResidue.lean) 的 `trunc_stable` 证明 (4) 所需方向。
* [MarkedProduct.lean](MarkedProduct.lean) 的 `large_part` 与 `product_lower` 证明重复部分下界和 (5)。[MarkedGrowth.lean](MarkedGrowth.lean) 和 [MarkedLength.lean](MarkedLength.lean) 的 `length_bound` 给出 (1)。
* [MarkLayout.lean](MarkLayout.lean)、[MarkGaps.lean](MarkGaps.lean) 证明单次块的区间定位和覆盖。[MarkCost.lean](MarkCost.lean) 的 `Layout.short`、`sorted_costs` 与 [MarkCompression.lean](MarkCompression.lean) 的 `compress` 证明 (2)。
* [MarkPowers.lean](MarkPowers.lean) 的 `power_sum` 证明 (8) 推出 (9)，`signed` 与 `signed_width` 给出逐项宽度和字面位数的版本。只在纸面上做了由此到 (3) 的最后一次合并论证。
