# 两个单次素因数与末尾平方

记 $r$ 为不同素因数的个数，$s$ 为其中指数恰为 1 的个数，$q$ 为最大素因数。若 $s=2$ 且 $q$ 重复，则[末指数界](HighTail.md)已将情形缩到 $q^2$，[五素数及以下](Five.md)已给出 $r\ge6$。这里排除 $r=6,7$，因而在这组条件下必须有 **$r\ge8$**。这是外部整数计算的结果。

## 1. 先枚举重复素因数

末尾是 $10q+2$，被 4 整除而不被 5 整除。记
$$
n=Muvq^2,\quad M=2^a\prod_{i=1}^k p_i^{e_i},\quad 2<u<v<q,\quad 2<p_1<\cdots<p_k<q .
$$
$u,v$ 与各 $p_i$ 均为互异的奇素数，均不等于 5。$k=r-4$，由 [Weight.lean](Weight.lean) 有 $2\le a,e_i\le40$。下述界与程序覆盖 $k=2,3$。

令 $T(x)=10^{\ell(x)}$，$A=2T(a)+a$，$X_i=T(p_i)T(e_i)$，$Z=\prod_i X_i$，$Q=T(q)$。编码以 $A$ 开头，随后各块的十进制尺度相乘得到 $1000T(u)T(v)ZQ$。除以 $uv$ 得
$$
 1000AZQ<Mq^2<10^5(A+1)ZQ. \tag{1}
$$
$A+1\le6\cdot2^a$。对 $p\ge3,\ e\ge2$，有 $p^{e-2}\ge(T(e)/10)^2$，因此
$$
\frac{T(p)T(e)}{p^e}\le\frac{100}{p\, (T(e)/10)},\qquad
q\prod_i p_i (T(e_i)/10)< 6\cdot10^6\,100^k. \tag{2}
$$
第二式来自 (1) 和 $Q\le10q$。对 $k=2$ 得 $p_2<142000$，对 $k=3$ 得 $p_3<535000$，分别用了 $p_1\ge3$ 与 $p_1p_2\ge21$。并有 $ZQ\le 6\cdot10^{7+4k}$。

还可直接用 $X_i/p_i^{e_i}\le 10T(p_i)/p_i^2$。在允许的不同奇素数中，最大的三个比值依次来自 $3,11,13$，因为同一位数时随 $p$ 递减，$p\ge101$ 时不超过 $100/p$。前两项的积小于 92，前三项的积小于 544。代入 (1) 后，
$$
q^2<6\cdot10^5 Q\begin{cases}92& k=2,\\544& k=3.\end{cases}
$$
先用 $Q\le10q$，再用 $Q$ 是 10 的幂，可得 $q<250000000$ 或 $q<1820000000$。

[PairSquare.cpp](PairSquare.cpp) 的 `enumerateFrom` 按升序枚举 $p_j=b$。设已选部分的乘积为 $n_0$，对应的 $X_i$ 之积为 $Z_0$，$U=(A+1)10^6 Z_0\cdot100^{k-j}$。从 (1) 的上界，用 $q>b$ 及尚未选的 $k-j$ 个比值各至多为 $100/b$，得
$$
 n_0 b^{e_j} b^{k-j+1}<U X_j.
$$
用 $X_j/b^{e_j}\le100/b$ 可先限制 $b$，再用 $T(e_j)\le100$ 给指数循环设上限。选定 $M$ 与 $Q$ 后，由 (1) 用整数平方根定出 $q$ 的区间，浮点初估经整数平方比较校正。因为 $n\equiv10q+2\bmod 10Q$，还可以按 $\min(a,\ell(q)+1)$ 对素数 $q$ 分组筛选。

## 2. 一次同余恢复两个单次素数

固定 $q$，设 $P=Mq^2$。选择 $u,v$ 插到各 $p_i$ 的哪些间隙、各有多少位。把编码切在 $v$ 的最后一位与它的指数 1 之间，得到
$$
 Puv=D W+C,\qquad D=100Q\prod_{p_i>v}X_i,\qquad 0<C<D .
$$
$W$ 是切口左边的整数，$C$ 包含 $v$ 的指数、所有后继块和 $q^2$ 的编码。若 $D>10^{18}$，把切口向右移动，直到 $D=10^{18}$，相应地将固定的开头若干位从 $C$ 移到 $W$。移动后仍保留完整的 $q^2$ 块，故替换同位数的 $q$ 不会向移走的部分进位。

令 $g=\gcd(P,D)=2^{\min(a,\nu_2(D))}$。若 $g\nmid C$ 就排除。否则设 $H=P/g,\ F=D/g,\ c=C/g$。算出
$$
 z\equiv cH^{-1}\pmod F,\quad 0\le z<F,\qquad
 y=(Hz-c)/F .
$$
因为 $0<c<F$，有 $0\le y<H$，所有可能的解均为
$$
 W=y+jH,\qquad uv=z+jF,\qquad j\ge0.
$$
若 $F$ 偶且 $c$ 偶，则右式不可能为奇数。$Hz$ 可能超出 128 位，实际把 $H$ 写成 $F\lfloor H/F\rfloor+t$，利用 $tz\equiv c\bmod F$ 和 $tz\ge c$ 计算 $y$。按 $v$ 的位置从左到右处理，$D$ 依次整除前一个值，$g$ 不变时可沿用逆元。

在 $W$ 的上下界之间只枚举上述同余类。检查固定部分，读出 $u,v$，核对顺序、素性与乘积。用 $u,v$ 分别取区间端点得到的外界，即使两者处在同一个间隙也包含所有真解。所有运算保留断言和溢出检查。

## 3. 运行与复核

| $r$ | 非空的 $(M,Q)$ | 连同 $q$ 的组合 | 进入检查的位数组合 | 同余提升次数 | 成功读出两素数 | 不动点 |
|---:|---:|---:|---:|---:|---:|---:|
| 6 | 715,798 | 341,336,731 | 2,917,964,644 | 3,641,689 | 44 | 0 |
| 7 | 19,961,222 | 7,879,925,491 | 69,470,406,201 | 8,050,473 | 0 | 0 |

$r=6$ 时，[PairSquareCheck.py](PairSquareCheck.py) 用 Python 整数、另一套素数筛和按 $p_2^{e_2+1}/X_2$ 排序的列表，逐一核对 $a=2,\ldots,40$ 时表中前两项的累计计数。列举前可取 $p_1<4000$，因为 $p_1^3<6\cdot10^{10}$。由 (1) 有 $p_1^{e_1+2}/X_1<6\cdot10^8$，且 $p_2^{e_2+1}/X_2<6\cdot10^6(100/9)<10^8$。
$r=7$ 时，[PairSevenCheck.py](PairSevenCheck.py) 用分段筛和 Python 大整数独立重数。由 (2) 有 $p_1^4<6\cdot10^{12}$、$p_2^3<2\cdot10^{12}$，所以枚举时分别取 $p_1<1600,\ p_2<12600,\ p_3<535000$。对 $j=1,2,3$，按 $p_j^{e_j+4-j}/X_j$ 排序。由 (1) 和 $q>p_j$，这些量分别严格小于
$$
6\cdot10^{10},\quad 6\cdot10^8(100/9)<6.7\cdot10^9,\quad
6\cdot10^6\cdot92=552\cdot10^6 .
$$
这是因为已经选定的块可用前述最大的一个或两个比值，尚未选定的块各用 $100/p_j$。在第二、三个位置，再代入已选块的精确乘积。三个有序表各有 358、892、15,035 行。两个程序对每个 $a=2,\ldots,40$ 的非空 $(M,Q)$ 数和连同 $q$ 的组合数都给出相同结果。两套重数都不重复后面的同余提升。

[PairSquareControl.cpp](PairSquareControl.cpp) 单独检查同余与读数步骤。预先指定合法的 $u,v$ 及各块，再选取尾数令编码能被 $uv$ 整除，用商代替 $P$，要求恢复这对 $u,v$。它包含所有插入位置、超过 64 位的系数，以及切口移动的情形。$k=2,3$ 分别成功恢复 24,191 和 45,383 个合成样例，其中 1,800 个移动了切口。这些样例的 $P$ 是人为构造的，不计入不动点检验。

在本目录运行，保留所有断言。

```sh
out=$(mktemp -d)
clang++ -std=c++20 -O3 -fsanitize=undefined,unsigned-integer-overflow -fno-sanitize-recover=all PairSquare.cpp -o "$out/psq"
clang++ -std=c++20 -O3 -fsanitize=undefined -fno-sanitize-recover=all PairSquareControl.cpp -o "$out/control"
"$out/control"
"$out/psq" 2 2 40 2> "$out/pair6.log"
check="$PWD/PairSquareCheck.py"
(cd "$out" && python3 "$check")
"$out/psq" 3 2 40 2> "$out/pair7.log"
python3 PairSevenCheck.py "$out/pair7.log"
```
