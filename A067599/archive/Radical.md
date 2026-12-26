# 从去重后的素因子乘积到整个无穷序列

这里单独给出一个**带假设的结论**。取任意固定的[可行前缀](Progression.md)及相应的
$$
 F_t=1+bx^t=BQ_t,\qquad t\ge0,\qquad m_p=\operatorname{ord}_p(x)\quad(p\mid F_t).
$$
若对一切充分大的 $t$ 有
$$
 \sum_{p\parallel F_t}\log p\ge\delta t\quad\text{对某个固定 }\delta>0, \tag{1}
$$
则可以同时为**所有**充分大的 $t$ 各选一个素数 $p_t$，满足
$$
 p_t\parallel Q_t,\qquad p_t>m_{p_t}>c\,t^{2/3},\qquad p_i\ne p_j\quad(i\ne j).
$$
这里 $p\parallel n$ 表示 $p\mid n$ 而 $p^2\nmid n$。这个选择对整个尾部一次有效。[区间版本](LongMatching.md)不使用假设 (1)。

## 1. 与 abc 的关系

记 $\operatorname{rad}(u)=\prod_{p\mid u}p$。经典 abc 命题中只需取 $\varepsilon=1/2$，即存在 $C$ 使互素正整数 $a+b=c$ 满足 $c\le C\operatorname{rad}(abc)^{3/2}$。代入 $1+bx^t=F_t$，有
$$
 \log\operatorname{rad}(F_t)\ge \tfrac23\log F_t-O_{x,b,C}(1).
$$
式 (1) 左边至少是 $2\log\operatorname{rad}(F_t)-\log F_t$，因为每个出现至少两次的素数在后一个差中系数非正。于是可取 $\delta=(\log x)/4$。

[DeepMind 中的经典 abc 声明](https://github.com/google-deepmind/formal-conjectures/blob/9bc65daced6ad17f08f3fada894af359ce75c38b/FormalConjectures/Wikipedia/ABC.lean)包含这个带常数的形式。[Andrew Sutherland 的检查记录](https://math.mit.edu/~drew/abc/)报告了 OpenAI 的 `ClassicalABC` 声明与证明通过的外部检查，也区分了形式声明和论文解释。这里将所需的不等式明确写作前提。本项目没有导入或重放那套外部证明。

## 2. 留出从前出现过的特别大的素数

由[连续区间的乘积估计](Overlap.md#2-先把会重复的素数幂放在一起)式 (2)，只保留 $m_p>c t^{2/3}$ 的素数，损失的对数至多为 $O(c^{3/2}t)$。取 $c>0$ 充分小，使损失不超过 $\delta t/4$。从现在起取 $t$ 足够大，保证 $p>B$。

从某个固定的充分大下标开始，若一项里有满足上述保留条件且 $\log p\ge\delta t/8$ 的一次素因子，就把这样的素数全部留给这一项。这样的素数必定第一次出现，因为若同一素数还命中过任何更早的 $i$，则
$$
 \log p\le\log\gcd(F_i,F_t)=o(\sqrt t).
$$
最后一步是[两个独立的幂同余](Matching.md#1-两个独立的幂同余)式 (2)，模这个最大公因数时 $x,-b$ 生成的群大小至多 $t-i$。这个证明用到 [Corvaja 和 Zannier 的命题 2](https://arxiv.org/pdf/math/0311030#page=7)。因此被留下的各组互不相交，可任选其中一个分给对应的项。

从还未选到素数的每项中删除全部预留素数。若预留给 $i$ 的某个素数出现在 $F_t$ 中，刚才的估计给出 $i=o(\sqrt t)$，且小量一致。故损失的对数不超过
$$
 \sum_{i\le o(\sqrt t)}\log F_i=o(t).
$$
这里的对数每个素数只计一次。由此余下的备选集合 $P_t$ 满足
$$
 D_t=\sum_{p\in P_t}\log p\ge\delta t/2,\qquad
 \max_{p\in P_t}\log p<\delta t/8 .
$$

## 3. 为每个素数控制总份额

对 $p\in P_t$ 取权重 $\log p/D_t$。每项的权重和为 1。固定 $p$ 并写 $m=m_p$。因为命中下标是模 $m$ 的一个同余类，在 $0\le t<m$ 至多出现一次，权重小于 $1/4$。其余可能有 $p\in P_t$ 的下标满足
$$
 m\le t<(m/c)^{3/2}.
$$
在每个 $[jm,(j+1)m)$ 内至多命中一次，合计权重
$$
 \ll\frac{\log p}{m}\log(2m)\ll\frac{\log(2m)}{\sqrt m}=o(1)
$$
由[抽屉原理](Overlap.md#2-先把会重复的素数幂放在一起)的 $\log p\ll\sqrt m$ 得到。提高起始下标，令尾部每个素数的总权重都不超过 1。

对任何有限个待分配下标，按行和按素数分别求和，便知备选素数至少有下标那么多个。由有限婚配定理可给每个有限初段作互异选择。每项的备选集合有限，从任意长初段的选择中逐项固定一个仍有任意长延伸的选项，就得到整个无穷尾部的分配。

这个结论也允许每项都有许多素因子。即使采用 abc，仍无法由此推出任何一个 $Q_t$ 为素数。
