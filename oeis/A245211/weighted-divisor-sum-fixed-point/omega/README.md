# 按整数大小和素因子总数的分类

**定理。** 写 $\Omega(n)=\sum_{p\mid n}v_p(n)$，例如 $\Omega(3^2\cdot7)=3$。若正整数 $n$ 满足 $n\le10^{120}$ 或 $\Omega(n)\le24$ 两个条件中的任意一个，则 $a(n)=n$ 当且仅当 $n=21$。第二个条件对 $n$ 的大小没有限制。

这是计算机辅助证明。此前 [Sugui 的工作](https://zenodo.org/records/24437886)覆盖 $\Omega(n)\le6$。以下采用[主文](../README.md)的记号

$$
n=\prod x_i^{e_i},\quad k=\omega(n),\quad D=\prod(e_i+1),\quad T=D+1,\quad
H_e(x)=\sum_{j=0}^e(j+1)x^j,\quad F_e(x)=H_e(x)/x^e.
$$

不动点满足 $\prod F_{e_i}(x_i)=T$，各 $x_i> e_iD/(e_i+1)$，最小的素数 $p$ 满足 $p\le kT$。以下把指数为 1 的素因子称为简单项，指数大于 1 的称为重复项。

## 1. 只需检查 145 组指数

$k\le4$ 的情形由[四素因子分类](../verification/verification.md)解决。由[单环分类](../cycles/README.md)，其他无平方因子解必有 $k=\Omega(n)\ge405$ 且 $n>2^{163620}>10^{120}$。因此只枚举至少含五项且末项大于 1 的非降正整数序列。这里对指数排序，不要求相应的底数递增。

对已选的指数序列 $t$ 记 $s=\sum_{e\in t}e,\ D=\prod_{e\in t}(e+1)$。由每项的底数下界，对完整的非空序列有

$$
 n>L(t)=\prod_{e\in t}\left(\frac{eD}{e+1}\right)^e.
$$

初始时 $s=0,\ D=L=1$。若加入正整数 $e$，先前各底数的下界均乘上 $e+1$，新底数的下界为 $eD$。因此新的 $L$ 等于原值乘以 $(e+1)^s(eD)^e$。这个倍率至少为 1，且随 $e$ 不减。[profiles.py](profiles.py) 逐项添加不小于末项的正整数，直到新的总和超过 24 **且** 新的 $L\ge10^{120}$ 时才停止。更大的 $e$ 和任何继续延长的序列都不会有遗漏。

使用[四素因子分类第一节](../verification/verification.md#1-指数表)已证的奇偶性、全偶指数的 2 进估值和模 3 条件。另对每个 $\ell\le31$ 且 $\ell<D/2$ 的素数，数出在所有非零剩余类上 $H_e$ 恒为 0 的项数 $b$。这些项的乘积是 $\ell^b$ 的倍数，$\ell\nmid n$，故必须有 $\ell^b\mid T$。代码已单独处理 2。

通过初筛的指数序列如下。逐组考虑最小底数 $p$ 可能对应的每个不同指数 $a$。

| 范围 | 一个重复项 | 两个 | 三个 | 四个 | 五个 | 合计 |
|---|---:|---:|---:|---:|---:|---:|
| $s\le24$ | 32 | 28 | 4 | 0 | 0 | 64 |
| $s>24,\ L<10^{120}$ | 17 | 39 | 23 | 0 | 2 | 81 |

在区间

$$
aD/(a+1)<p\le kT
$$

中枚举素数。若 $a=1$，则 $2p+1>T$ 且整除 $Tn$，故有素因子来自 $n$。它不同于 $p$，因而大于 $p$。由于 $2p+1$ 为奇数，商只能为 1，所以 $2p+1$ 本身必须是素数。

## 2. 消去已知项

任意非空真子集上的 $F$ 乘积都不是整数。否则它至少比对应的 $\prod(e_i+1)$ 大 1，乘上其余项就严格超过 $T$。

已知至少一个底数及其指数，尚有非空集合 $S$ 未知。记

$$
\frac NE=T\prod_{i\notin S}\frac{x_i^{e_i}}{H_{e_i}(x_i)}
=\prod_{i\in S}F_{e_i}(x_i),\qquad
W=\prod_{i\in S}(e_i+1),\qquad G=N-WE ,
$$

其中 $N/E$ 已约分。于是 $1<N/(WE)<T/D<2$，$G>0$。又 $E>1$ 且 $E\mid\prod_{i\in S}x_i^{e_i}$，故 $E>p$，且不含任何已知底数。$N$ 的所有素因子均来自 $T$ 或已知底数。

只对 $s>24$ 的 81 组，令 $U=\lfloor10^{120}/\prod_{i\notin S}x_i^{e_i}\rfloor$。剩余素数幂的乘积至多为 $U$，因此

$$
 E\le U,\qquad
 \prod_{i\in S}\left(1+\max\left(p,\frac{e_iD}{e_i+1}\right)\right)^{e_i}\le U.
$$

若有一条失败，就排除这一分支。每消去一个底数 $x$，将 $U$ 更新为 $\lfloor U/x^a\rfloor$。对 $s\le24$ 的 64 组，程序用负数代表没有大小限制，始终跳过这两个检查。

- 若只剩一个 $x^a$，由 $a/x\le F_a(x)-(a+1)<a/(x-1)$，唯一候选为 $\lceil aE/G\rceil$。直接代回整数等式。
- 若找到 $E$ 的一个素因子 $f$，它必须是某个未知底数。对每个尚存的不同指数分别尝试。若 $E\le p^2$，真解下 $E$ 自身必为素数。其余情况先和 $8192$ 以内的素数乘积取最大公因数。有公因子就试除找出一个素因子。没有公因子且 $E\le8192^2$ 时仍能确定 $E$ 为素数。再不行，如果有至少两个重复项，就用 [factor.c](factor.c) 调用 PARI 的 `factorint`，只取一个因子，用 `isprime` 证明其素性，另在主程序验证整除关系。
- 每当选中 $x^a$，将当前目标乘以 $x^a/H_a(x)$。由 $(H_a(x),x)=1$，只需交叉约去 $(x^a,E)$ 和 $(H_a(x),N)$。若未消尽 $E$ 中的因子 $x$，则不可能有解。

余下的困难是 $E$ 很大且最多只剩一个重复项。以下给出无需分解该整数的做法。

## 3. 简单项构成的树与一个乘积上界

将等式写成

$$
\prod_{i\in S}H_{e_i}(x_i)= N\prod_{j\in S}x_j^{e_j-v_{x_j}(E)}.
$$

把右侧每份 $x_j$ 指派给左侧能提供该因子的一项，得到

$$
H_{e_i}(x_i)=c_i\prod_{j\in S}x_j^{b_{ij}},\qquad
\prod c_i=N,\qquad\sum_i b_{ij}=e_j-v_{x_j}(E).
$$

可以按唯一分解逐素数分配，剩余部分就是 $c_i$。从 $i$ 向 $j$ 画 $b_{ij}$ 条边，称 $j$ 是 $i$ 的子节点。一个简单项至多有一个父节点。所有简单项之间不可能有环，否则环上每个底数都在环内获得了它需要的那一份，环上的 $F$ 乘积为整数，与第 2 节矛盾。没有子节点的简单项 $x$ 满足 $2x+1\mid N$，下称末端。

设 $m$ 为剩余简单项数。若有唯一的重复项，记作 $q^a$。假定所有末端满足 $2x+1\ge s$，且若有 $q$ 则 $q\ge s$，其中 $s>2^m$。按先子后父的顺序给简单项编号。从第 $j$ 项起看，若它是末端或直接提供 $q$，就有 $2x_j+1\ge s$。否则有一个更早的子节点 $i<j$，故 $2x_j+1\ge x_i$。归纳得

$$
x_j+1\ge(s+1)/2^j.
$$

因此简单项的相对乘积有望远镜上界

$$
\prod_{j=1}^m\frac{F_1(x_j)}2
=\prod_{j=1}^m\left(1+\frac1{2x_j}\right)
\le \prod_{j=1}^m\frac{s+1-2^{j-1}}{s+1-2^j}
=\frac{s}{s+1-2^m}.
$$

重复项的相对因子小于 $q/(q-1)\le s/(s-1)$。两者相乘至多为 $s/(s-2^m)$，因为 $(s-1)(s+1-2^m)\ge s(s-2^m)$。即使没有重复项，这一较宽的界也成立。

取 $M=\lfloor 2^m N/G\rfloor$。若所有末端的 $2x+1$ 和可能存在的 $q$ 均大于 $M$，代入 $s=M+1$ 得 $N/(WE)\le s/(s-2^m)$，即 $s\le 2^m N/G$，矛盾。故至少有一种情况成立。

1. 有末端满足 $2x+1\le M$。枚举 $N$ 的所有不超过 $M$ 的约数 $d\equiv3\pmod4$，试 $x=(d-1)/2$。此时至少还有另一项，用 $2Gx>WE$ 及 $x>p$ 作必要条件。
2. 有唯一的重复项 $q^a$，$q\le M$，且所有末端都满足 $2x+1>M$。下面只需覆盖这一情况。

## 4. 从两边夹住最后一个重复底数

令 $U$ 包含 $q$ 和从它出发、只经过简单项可达的全部 $h$ 个简单项。每个这样的简单项恰好有一条来自 $U$ 的入边。$U$ 内指向 $q$ 的边数至多为 $a$，记为 $a-i$。因此

$$
\prod_{j\in U} F_{e_j}(x_j)=\frac C{q^i},\qquad
C=\prod_{j\in U}c_j\mid N,\qquad 1\le i\le a.
$$

$i=0$ 会使乘积为整数，已被排除。若 $a=4$，因为 $3\mid H_4(q)$ 且所有底数都大于 3，还要求 $3\mid C$。

设

$$
B=(a+1)2^h,\qquad
Y=\left(\frac{(W/B)EC}{N}\right)^{1/i},\qquad
Z=\left(\frac C B\right)^{1/i}.
$$

$U$ 和其余简单项的相对乘积分别为 $(Z/q)^i$ 和 $(q/Y)^i$，所以 $Y\le q<Z$。没有简单项可以同时由两边的节点提供，且 $U$ 对简单子节点封闭。因此第 3 节的上界可以在两侧各用一次，取 $s=q$。有 $q>p>2^{m+1}$，后一个不等式由 $D/2$ 的下界得到，因为还有至少一个已知项和一个重复项。于是

$$
\frac Zq\le (Z/q)^i\le\frac q{q-2^h},\qquad
\frac qY\le(q/Y)^i\le\frac q{q+1-2^{m-h}} .
$$

从而

$$
Z-q<2^{h+1},\qquad q-Y\le2^{m-h}-1 .
$$

这一步的效果是即使 $q$ 很大，区间的整数个数也只由 $h,m$ 控制。设 $L=\max(p,\lfloor WaE/((a+1)G)\rfloor)$，展开剩余乘积的前两项得到 $q>L$。枚举 $i,h$ 和 $C\mid N$ 时，还只需考虑 $B(L+1)^i<C<2BM^i$，因为 $N/(WE)<2$。代码在边界上允许取等。

[verify.cpp](verify.cpp) 用整数开方得到 $y=\lfloor Y\rfloor$ 和 $z=\lfloor Z\rfloor$，枚举下列区间的所有奇数，端点都向外取整。

$$
\max(L+1,y,z-2^{h+1}+1)\le q\le
\min(M,z,y+2^{m-h}-1).
$$

所有分支每次至少消去一个底数。对超出筛表的候选，只用找到小因子或违反费马小定理来排除。漏掉合数只会增加多余分支。沿着真解的路径，生成 $N$ 的约数所使用的底数都是真素数。任何未能排除的最后一项均触发错误。

## 5. 复验

需要 Python 3.9 以上、带 64 位 `long` 的 C/C++20 环境、PARI 库、GMP 和 GMP 的 C++ 接口。本次使用 Apple Clang、PARI 2.19.1、GMP 6.3.0。在本目录运行，保持断言开启。

```sh
set -e
python3 -B profiles.py > profiles.txt
shasum -a 256 profiles.txt
cc -std=c11 -O3 -Wall -Wextra -Werror -c factor.c
c++ -std=c++20 -O3 -ftrapv -Wall -Wextra -Werror verify.cpp factor.o -lpari -lgmpxx -lgmp -o verify
./verify < profiles.txt
```

标准错误按配置给出进度，校验值和标准输出如下。

```text
01d17b1f38e5d8106bb38f9755b4b699853f00c3f264dc017648447488344a63  profiles.txt
Profiles 145 (size-limited 81), initial bases 10917722
PARI factors 147015, terminal candidates 92511098
Interval tests 226635814, last variables 534
No survivor.
```

计数是实际执行的次数，同一底数可能重复计入。另将 C++ 编译命令中的 `-ftrapv` 换成 `-fsanitize=undefined -fno-sanitize-recover=undefined`，重新生成指数表并完整重跑。两次运行都正常退出，指数表、逐组进度和标准输出逐字节相同。两次共用同一算法，第二次的检测范围是 C++ 验证程序。

结合第 1 节引用的两项分类，可知 $n\le10^{120}$ 或 $\Omega(n)\le24$ 时唯一的解为 21。
