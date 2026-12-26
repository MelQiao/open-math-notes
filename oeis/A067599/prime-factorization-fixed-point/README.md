# OEIS A067599 · Does the decimal encoding of a factorization have a fixed point?

**Open in the sources checked on 2026-12-26.** We found neither a fixed point nor a proof that none exists. These AI-assisted research notes were developed with OpenAI Codex. They have not been peer reviewed. We claim no priority.

Write the distinct prime factors of an integer in increasing order, immediately following each prime by its exponent, including 1. For example, $12=2^2 3^1$ gives $2231$. Can the result equal the original integer for any $n\ge 2$?

The most useful starting point is [the two-prime classification](archive/TwoPrimes.lean#L417). For exactly two distinct prime factors, the question is equivalent to finding a prime in either of the two sequences below. We also investigated [why fixed lists of divisors miss terms](archive/Screening.md), [what happens when a quotient is composite](archive/TailWidth.md) and [bounds for the remaining branches](archive/README.md). The [candidate tables](archive/Prefixes.md) leave 245 primality decisions outstanding. Even if all 245 are composite, the unrestricted question remains open.

[Original research log in Chinese](archive/README.md) · [Lean audit](archive/Audit.lean) · [Verification record](archive/verification.txt) · [Reproduction instructions](archive/README.md#复验)

## 题目与已有工作

**我们决定在这里停下。** 这份导读记录了每条路线走到哪里，方便后来者判断哪些步骤可以复用。原始推导、数据和程序保存在 [archive/](archive/)。其中的纸面论证是研究草稿，可能有错。Lean 的验证范围以定理的实际声明为准。

[OEIS A067599](https://oeis.org/A067599) 记录了 Franklin T. Adams-Watters 在 2006 年提出的问题。将正整数的不同素因数从小到大排列，每个后面写上指数，包括 1，再按十进制拼接成 $a(n)$。是否存在 $n\ge2$ 使 $a(n)=n$？例如 $a(12)=2231$。两个输入编码相同也不够，必须有一个输入等于自己的编码。

- M. F. Hasler 在 OEIS 留下了 2013 年的搜索记录，排除了 $3\times10^6$ 以下的整数。[blakestone-x 的工作](https://github.com/blakestone-x/math/tree/9845063d610f626f1a72e297ab071f24d7f7cc7e/A067599)还讨论了更大的有限范围和若干特殊情形。
- [DeepMind 的 Lean 声明](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OEIS/67599.lean#L71-L74)将原题列为开放问题。[Left to Solve](https://lefttosolve.com/p/OeisA67599.conjecture)列出的 [R1](https://github.com/lefttosolve2/open-math-agents/pull/1029) 和 [R2](https://github.com/lefttosolve2/open-math-agents/pull/24773) 都还有素数存在性条件待证。
- 下文两族的充分性分别已有 blakestone-x 和 R1 的工作。这里可复用的是把两个方向放在一起的 Lean 证明。Yi Yu 的两份笔记分别讨论[所有指数至少为 3](https://doi.org/10.5281/zenodo.24700086) 和[所有指数至少为 2 时的有限搜索归约](https://doi.org/10.5281/zenodo.24770972)。
- 我们也在 [Palomar](https://palomar-registry.org/) 按 A067599、OeisA67599、67599、A068633 和英文关键词检索，没有找到对应登记。公开检索有覆盖范围和时间限制。

## 从拼接规则得到方程

记 $q$ 为最大素因数。先处理它只出现一次的情形，写 $n=mq$。当 $m=1$ 时，$a(q)=10q+1$，直接矛盾。当 $m\ge2$ 时，令 $A=a(m)$，$B=m-10$，$d$ 为 $q$ 的十进制位数。编码的最后两块是 $q$ 和 1，于是

$$
a(mq)=10(A10^d+q)+1,\qquad a(mq)=mq\iff Bq=A10^{d+1}+1.
$$

位数要求 $10A<B\le100A$。反过来，在这个范围内，只要 $Q_d=(A10^{d+1}+1)/B$ 是整数，它就有 $d$ 位。若它还是素数且大于 $m$ 的每一个素因数，就得到一个解。

这使搜索可以跳过大量整数。一旦有一个使商为整数的位数 $d_0$，就有 $\gcd(10,B)=1$。把 $d_0$ 换成 $d_0+k$ 时，分子模 $B$ 的余数变成 $1-10^k$。所以所有可行位数落在同一个剩余类中，周期是 10 模 $B$ 的乘法阶。见[推导](archive/Progression.md)及 [Lean 证明](archive/Progression.lean)。

**另一支仍须保留。** 如果 $q$ 的指数大于 1，最后一块就变了。结合[指数与长度界](archive/Length.lean)、[五素因数分析](archive/Five.md)和[单次素因数的分析](archive/Square.md)，原笔记将这一支限制到至少六个不同素因数，其中至少两个指数为 1。固定指数为 1 的素因数个数后可得有限范围，但这个个数没有统一上界。这里用到了外部计算。

## 恰有两个不同素因数时的完整分类

设 $n=p^u q^v$，$p<q$。比较编码长度和乘积，得 $p^{u-1}q^{v-1}\le1500uv$，从而 $u\le15$、$v\le9$。当 $v\ge2$ 时还能限制 $q$，逐项排除。剩下 $v=1$，把 $m=p^u$ 代入上式。大小和模 3 的条件只留下 $(p,u)=(3,6),(3,7),(7,4)$。第一组在一个完整周期内没有整数商，后两组各留下一个位数剩余类。

对 $t=0,1,2,\ldots$，两族分别为

$$
Q_1(t)=\frac{37\cdot10^{667+930t}+1}{2177},\qquad
Q_2(t)=\frac{74\cdot10^{137+199t}+1}{2391}.
$$

在这个分支，有解当且仅当其中一族出现素数。相应的解为 $3^7 Q_1(t)$ 或 $7^4 Q_2(t)$。两族的每一项都是整数。见 [pair_iff](archive/TwoPrimes.lean#L417) 和[详细推导](archive/README.md#恰有两个不同质因数时为什么只剩两族)。

一个容易忽略的错误是把满足数字等式的合数当作素数。比如 $2^5\cdot9^2=2592$ 看似刚好拼成 2592，但真正的分解为 $2^5\cdot3^4$，所以 $a(2592)=2534$。

## 结果分别靠什么验证

| 范围 | 记录中的结论 | 依据 |
|---|---|---|
| 任意解 | 至少 17 位，至少一个素因数的指数为 1 | [位数证明](archive/Narrow.md)、[prime_once](archive/Powerful.lean)，Lean |
| 任意解 | 至少 29 位 | [前 27 位](archive/Below27.md)及[第 28 位](archive/Below28.md)，用到了外部整数计算 |
| 恰有两个不同素因数 | $n$ 至少 140,434 位 | [pair_chain](archive/PairChain.lean)，Lean |
| 最大素因数只出现一次且 $2\le m\le10^{15}$ | 记录中最短的待判定商有 457,239 位 | [前缀搜索](archive/Prefixes.md)，外部计算，位数指商 |

最后一行只描述指定分支的搜索。下表汇总 $d\le10^6$ 时保存的候选。费马检验一栏记录违反费马小定理的项。待判定只表示没有在本表中排除。

| 范围 | 前缀 | 整数商 | 真因子 | 费马见证 | 待判定 |
|---|---:|---:|---:|---:|---:|
| [原表](archive/witnesses.tsv)，$m\le10^{14}$ | 576 | 7,025 | 6,525 | 255 | 245 |
| [新增部分](archive/extra_prefixes.tsv)，$10^{14}<m\le10^{15}$ | 35 | 35 | 33 | 2 | 0 |
| 合计 | 611 | 7,060 | 6,558 | 257 | 245 |

要重建候选，从[前缀表](archive/prefixes.tsv)查出 $m$ 对应的 $A$，把见证表中的 $d$ 代入 $Q_d$。最短的待判定项对应 $m=2401$、$d=457239$。即使整张表最终都被排除，更长的位数、其他前缀和最大素因数重复的情形仍然存在。

## 尝试过哪些办法，分别停在哪里

### 已排除的具体做法

**用固定因子表证明整族都是合数。** 如果一个因子曾整除某项，它命中的下标构成一个剩余类。设想用若干这样的剩余类覆盖所有下标，就能一次排除整族。对上面两族分别而言，[Lean 结果](archive/CardCover.lean)表明，任给至多 $2^{20}$ 个大于 1 的整数，总有无穷多项避开它们全部。[周期分析](archive/Phase.md)还排除了任意长、每个命中周期都是素数幂的有限表。限制针对周期，不能把它误读为“因子本身是素数”。[更大的数值界](archive/Billion.md)另用了外部模幂运算。

**把下标限制在特殊同余类，希望筛出素数。** 下面两种限制恰好会强制产生因子。归档时补写了 [check_examples.py](check_examples.py)，用三次起点检查及相应的周期检查来复算这两次失败。

1. 第一族可把指数写成 $47+310(3t+2)$。取 $F=13566027302382753094566121$、$k=(F-1)/3$。要求 $k\mid3t+2$ 会迫使 $t\equiv(k-2)/3\pmod k$。在起点处分子被 $F$ 整除，而 $10^{930k}\equiv1\pmod F$。由于 $F$ 和 2177 互素，这一整类的商都有真因子 $F$，无需假设 $F$ 为素数。
2. 第二族若要求 $69\mid t+1$，则 $t$ 模 138 只能是 68 或 137。前者使商被 13 整除，后者使商被 139 整除。两个因子都与 2391 互素，各自的整除关系在下标增加 138 时保持。

这只排除了指定的下标，不能用它们否定整条数列。

**把合数商拆成若干个真实素因数。** 数值等式中的末尾是 $Q$ 后接 1。若换成真实分解，十进制长度也会变。[长度判据](archive/TailWidth.md)证明，在前缀方程和位数条件下，若 $Q$ 与 $m$ 互素且 $Q$ 无平方因子，合数 $Q$ 不能这样给出不动点。含有重复因子或与前缀共享因子的情形需要另行分析。

### 做到一部分后停止的路线

- **继续做素性检验。** 搜索给出了可复查的排除区间，也留下了具体候选。找到一个带素性证明的合适商就能解决原题。继续扩大有限范围却无法靠连续的阴性结果证明全局无解，因此我们停止了这一轮搜索。
- **从已知分解构造素性证书。** 容易分解的是 $BQ-1$。直接套用依赖 $Q-1$ 或 $Q+1$ 分解的判据缺少所需因子。[DecimalFields](archive/DecimalFields.md)计算了 $Q^f\pm1$ 中能继承多少 2 和 5 的幂。这限制了这一种直接用法，其他素性检验仍可能奏效。
- **改变前缀并筛掉小因子。** [ShortCycle](archive/ShortCycle.md) 和 [FreePower](archive/FreePower.md) 试图构造大量整数商并提高最小素因数的下界。相关解析推导依赖文中引用的外部预印本，我们没有独立验证这些输入。即使所用估计成立，大于筛选门槛的两个素因数仍可能相乘得到这个商。
- **从另一端读数字。** [固定末尾](archive/SuffixCurves.md)和[全局计数](archive/AllCounts.md)尝试限制可能解的密度。稀疏集合依然可能非空。最后还尝试过逐位比较 $mq$ 与 $10q+1$ 的低位，在固定低位后分析进位。只推进到局部数字条件，未得到关于素数的计数结果。这项尝试没有可供重放的完整文件，不计入下方 Lean 记录。

## 值得继续核查的问题

1. **混合周期能否覆盖？** [OrderSupport](archive/OrderSupport.md)把可能参与覆盖的一部分素数限制到由参考项决定的乘法阶条件中。[OrderPair](archive/OrderPair.lean)给出其中的 Lean 版本。下一步需要控制这些例外素数合起来能覆盖多少下标。单看素数个数还不够。即使证明所有有限表都失败，也仍有可能每一项都被不同的因子整除。
2. **最大素因数重复时，能否去掉固定参数的限制？** [长度界](archive/Length.lean)依赖指数恰好为 1 的素因数个数。若能统一限制这个参数，才有机会把这一支化成一次有限检验。
3. **能否给具体候选提供可独立验证的证书？** 对表中的任一项，真因子或费马见证可以把该项排除。只有严格的素性证明并核对原定义后才能宣布找到解。

## 复验范围

[原核验记录](archive/verification.txt)使用 Lean 4.33.1 和 [Formal Conjectures 的固定版本](https://github.com/google-deepmind/formal-conjectures/blob/9bc65daced6ad17f08f3fada894af359ce75c38b/FormalConjectures/OEIS/67599.lean)。它记录了分批编译、重放 556 个本地模块和检查 637 条本地声明的公理依赖。[Audit.lean](archive/Audit.lean)另列上游原题，后者仍含 `sorryAx`。这些检查不覆盖全部 Markdown 论证、外部程序和预印本。

在仓库的 `oeis/A067599/prime-factorization-fixed-point/` 目录下可运行以下命令。第三条需要 Python 3.11 和 `gmpy2`。

```sh
python3 -B check_examples.py
python3 -B archive/verify_lean.py --list
python3 -B archive/verify.py --extended --divisors-only
```

归档时重跑了这三项，核对了构建列表与实际模块集合，并核对了原记录所列的 512 个 SHA-256 摘要。第三条对给定的 611 个前缀重算可行位数和 6,558 个真因子。没有重新枚举前缀、重算 257 条费马检验或重跑整个 Lean 构建。要重算费马检验，去掉 `--divisors-only`。原表只保存费马余数的低 64 位，需按程序重算模幂。完整 Lean 环境和单独复验双素因数分类的方法见[原始说明](archive/README.md#复验)。
