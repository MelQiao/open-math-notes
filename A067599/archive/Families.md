# 三个不同素因数时的 389 族

设 $p<r<q$ 均为素数。这里讨论

$$
n=p^u r^v q,\qquad u\ge1,\quad v\ge2,\quad u+v\ge4.
$$

这包含前两个素数各出现至少两次的情况，也包含 $p$ 只出现一次、$r$ 至少出现三次的情况。$v=1$ 和 $(u,v)=(1,2)$ 另见[通用前缀定理](Progression.md)。

**结论。** 这类整数中存在不动点，当且仅当[表中 389 族](families.tsv)至少有一项是素数。表中一行 $m,p,u,r,v,d,h$ 给出 $m=p^u r^v$。设 $A$ 是把 $p,u,r,v$ 依次拼接得到的整数，则这一行的所有候选都是

$$
q_i=\frac{10A\cdot 10^{d+hi}+1}{m-10},\qquad i=0,1,2,\ldots
$$

每一项都是整数，恰有 $d+hi$ 位，且大于 $r$。一旦 $q_i$ 是素数，$m q_i$ 就是原题的解。目前不知道这 389 族中是否存在素数。每一族的相邻两项均互素，已经无法靠一个固定因子排除整族。仍有可能存在其他原因使某一整族全为合数。

[TriFamilies.lean](TriFamilies.lean) 的 `classify` 对给定分解给出充要条件，`exists_iff` 把存在性归结为表中的素性问题。`min_width` 先给出 158,993 位下界，[TriLarge.lean](TriLarge.lean) 的 `min_digits` 把它提高到 239,790 位，[TriFurther.lean](TriFurther.lean) 的 `further_digits` 继续提高到 **345,812 位**。这些结论都使用 DeepMind 原题的函数定义。`families.tsv` 由独立计算产生，已和 Lean 对 `catalogue.live` 排序后的导出逐字节比对。

## 一、先把前两个素数限制在有限范围内

写 $B=m-10,\ c=10A,\ D=\ell(q)$。由[追加一个素数的公式](Progression.md)，必有

$$
c<B\le10c,\qquad Bq=c10^D+1.
$$

第二式迫使 $\gcd(10,B)=\gcd(c,B)=1$，从而 $p\ge3,\ p\ne5,\ r\ge7$。因为 $10\equiv1\pmod9$，还有 $\gcd(B,9)\mid c+1$。

记 $S(x)=10^{\ell(x)}$。用 $xS(y)+y+1\le(x+1)S(y)$ 逐块估计 $A$，再代入 $m\le100A+10$，得到

$$
p^{u-1}r^{v-1}\le2000S(u)S(v).
$$

[Triple.lean](Triple.lean) 的 `shape` 还给出 $u,v<100$ 和 $pr\le200000$，后一个界用到了 $u+v\ge4$。于是 $p\le447$，$r<100000$。若 $v\ge10$，左边至少 $7^9>20000000$。故 $S(v)=10$。这时 $3^{12}\cdot 7>2000000$ 排除了 $u\ge13$。若 $v\ge8$，当 $u<10$ 有 $7^7>200000$，当 $u\ge10$ 有 $3\cdot7^7>2000000$，都矛盾。

[TriBounds.lean](TriBounds.lean) 因此只需把候选送入下面的有限范围。

$$
3\le p\le447,\quad 1\le u\le12,\quad 2\le v\le7,\quad
p<r<100000,\quad p^{u-1}r^{v-1}\le20000S(u).
$$

[TriScan.lean](TriScan.lean) 从 $r=p+1$ 起将区间二分。若某个区间的左端已经超出最后一条不等式，整个区间都能排除。其余区间一直拆到单个整数，依次检查前面的必要条件。[TriCoverage.lean](TriCoverage.lean) 在 Lean 内核中核验了覆盖性，任何遗漏了必要证书的表都无法用这套检查通过。

## 二、判定哪些前缀有整数商

计算中有 3,800 个前缀通过了初筛。为使结果可独立复核，[TriTable.lean](TriTable.lean) 为每个前缀提供以下两种证书之一。

**排除证书。** 如果同余有解，便有 $(B-c)10^D\equiv1\pmod B$。取正整数 $g,t$ 使 $10^{gt}\equiv1\pmod B$，两边取 $t$ 次方就得到

$$
(B-c)^t(10^t)^j\equiv1\pmod B,\qquad j=D\bmod g.
$$

只要 $0\le j<g$ 中没有一个能使等式成立，任何位数都不可能。$g=1$ 已能排除 2,291 个前缀。另有 796 个需要检查多个余数。[TriMod.lean](TriMod.lean) 证明了这个方法，不要求模 $B$ 的单位群是循环群。

**周期证书。** 剩下 713 个前缀都给出了 $1\le d\le h$，使 $B\mid c10^d+1$。还给出 $h$ 的素因数分解，验证 $10^h\equiv1\pmod B$ 且对每个素因数 $l\mid h$，$10^{h/l}\not\equiv1\pmod B$。所以 10 的乘法阶恰好是 $h$，所有正的可行位数恰是 $d+hi$。[TriMath.lean](TriMath.lean) 验证阶和整除，[TriResult.lean](TriResult.lean) 证明位数、大小与双向对应。`integral_iff` 和 [TriKeys.lean](TriKeys.lean) 共同保证 713 个前缀完整且互不重复。

## 三、一次排除无穷多项

在其中 324 族找到了 $f>1$ 使

$$
10^h\equiv1\pmod{Bf},\qquad c10^d+1\equiv0\pmod{Bf}.
$$

于是对所有 $i$，分子都被 $Bf$ 整除，故 $f\mid q_i$。表还检查了 $d\ge40,\ Bf\le c10^{40}$，保证 $f<q_i$。即使 $f$ 与 $B$ 不互素，证明依然成立。Lean 中的 `constant_factor` 同时给出了真因子与合数结论。

例如 $m=64827=3^3\cdot7^4$，$A=3374$，$d=25097,\ h=64816$，整族都能被 3 整除。

| 适用指数 | 有整数商的前缀 | 已证整族合数 | 留待判定 |
|---|---:|---:|---:|
| $u\ge2,\ v\ge2$ | 584 | 282 | 302 |
| $u=1,\ v\ge3$ | 129 | 42 | 87 |
| 合计 | 713 | 324 | 389 |

在余下 389 族中，$d+hi<158993$ 的商只有 16 个。每个都在表中附有真因子，用模 $Bf$ 的整除检查逐个排除。第一个未被这一步排除的是 $m=4704561=3^4\cdot241^2,\ A=342412,\ d=158993$，它在 [TriFermat.lean](TriFermat.lean) 中被费马小定理排除。

## 四、与公开候选的关系

[Open Math Agents R2 的 H1](https://github.com/lefttosolve2/open-math-agents/pull/24773) 选取 $m=83349=3^5\cdot7^3$，对应表中起点最小的一族

$$
q_i=\frac{35730\cdot10^{12460+83338i}+1}{83339}.
$$

[Rays.lean](Rays.lean) 验证了 $i=0,1$ 的真因子，且 $i\equiv2\pmod{2921}$ 时总有真因子 5843。单靠这条同余和前两项的因子，最早要从 $i=3$、即 262,474 位起找。第 6 节继续检查了这一族及另外 388 族。

## 五、389 族都不存在固定公因子

[Neighbors.lean](Neighbors.lean) 的 `adjacent` 证明了余下每一族都满足

$$
\gcd(q_i,q_{i+1})=1\quad(i\ge0).
$$

所以在全部 713 族中，恰好有 324 族存在大于 1 的固定公因子。这是 `uniform_iff` 与 `blocked` 合在一起的结论。两个素因数对应的 37、74 两族也都满足相邻两项互素，见 [GcdCheck.lean](GcdCheck.lean) 的 `first` 与 `second`。这条性质无法保证数列里出现素数。例如不同的因子仍可能分别覆盖不同的下标。

**如何避免展开几十亿位的整数。** 设 $B=m-10$，$f$ 同时整除 $q_i$ 和 $q_{i+1}$。在模 $Bf$ 下两个分子都为 0，由这两个同余式得到

$$
10^h\equiv1,\qquad c10^d\equiv-1.
$$

这里不需要模除法。直接用第二个分子减去第一个分子乘以 $10^h$ 得到 $1-10^h$。再用 $10^{hi}\equiv1$ 消去下标。

找非负整数 $x,y,u,v$ 使 $dx\equiv u\pmod h$ 且 $dy\equiv-v\pmod h$。就有

$$
Bf\mid c^x10^u-(-1)^x,\qquad
Bf\mid c^y-(-1)^y 10^v.
$$

如果右边两数的最大公因数恰为 $B$，那么只能有 $f=1$。用 $h,d$ 做辗转相除，保留当前余数以及 $d$ 的系数，能得到两条指数都很短的同余。Lean 对每条同余和最终的最大公因数直接验算。只要验算通过，结论便与挑选指数的方法无关。

例如 74 族取 $c=740$，$B=2391$，$d=136$，$h=199$。用 $136\cdot3=2\cdot199+10$ 和 $136=199-63$ 可得

$$
\gcd(740^3\cdot 10^{10}+1,\;740+10^{63})=2391.
$$

同一对小整数就能证明这族任意相邻两项互素。

## 六、100 万位以内还需要检查哪些商

把 [families.tsv](families.tsv) 中满足 $d+hi<566270$ 的项逐个列出，共有 75 项。前 33 项中，32 项有真因子，余下一项有 158,993 位，在 Lean 中以底数 2 的费马检验排除。[TriNext.lean](TriNext.lean) 的 `only_five` 继续把所有可能的素数限制到下表前五行。界内其余 37 项都给出了真因子。这段归约没有假定五个商的素性。

表中前五行是 `only_five` 留下的项，另列刚达到 566,270 位的一项。每行 $q=(c10^D+1)/B$。余数栏是 $2^{q-1}\bmod q$ 的低 64 位，精确模幂由 GMP 完成。只要这部分不等于 1，整个余数就不等于 1。

| $D$ | $B$ | $c$ | 余数的低 64 位 |
|---:|---:|---:|---:|
| 239790 | 3272471 | 366720 | 6515377436509722759 |
| 262474 | 83339 | 35730 | 10635768240920340134 |
| 345812 | 83339 | 35730 | 11415764751382357249 |
| 360790 | 250037 | 36730 | 108980440801805792 |
| 429150 | 83339 | 35730 | 5837085192224965639 |
| 566270 | 2362917 | 738320 | 16022394502629615910 |

[Tri239.lean](Tri239.lean) 和 [Tri262.lean](Tri262.lean) 在内核中验证了表中前两项不能是素数。后面四项使用外部模幂。最后一行是第 76 项，超出了 `only_five` 的范围。下一项为 $D=583246$，所以若这 389 族中有素数，它的长度至少是 **583,246 位**。最短的待判定项对应 $m=670060733=113\cdot181^3$。这条下界不能应用到 $v=1$ 或 $(u,v)=(1,2)$ 两个分支。

```python
from gmpy2 import mpz, powmod

def check(D, B, c, expected):
    q, rem = divmod(c * mpz(10)**D + 1, B)
    assert rem == 0
    residue = powmod(2, q - 1, q)
    assert residue != 1 and residue % 2**64 == expected

check(239790, 3272471, 366720, 6515377436509722759)
check(262474, 83339, 35730, 10635768240920340134)
check(345812, 83339, 35730, 11415764751382357249)
check(360790, 250037, 36730, 108980440801805792)
check(429150, 83339, 35730, 5837085192224965639)
check(566270, 2362917, 738320, 16022394502629615910)
```

把 389 族逐行和[见证表](witnesses.tsv)对齐，100 万位以内有 139 项，其中 126 项有真因子，7 项有费马见证，仍有 6 项待判定。下列代码检查索引、计数和最短待判断长度。见证本身另由 [verify.py](verify.py) 复核。

```python
from csv import DictReader

with open("witnesses.tsv") as f:
    rows = {(int(w["m"]), int(w["d"])): w for w in DictReader(f, delimiter="\t")}
with open("families.tsv") as f:
    families = list(DictReader(f, delimiter="\t"))
assert len(families) == 389
terms = sorted((D, int(w["m"])) for w in families
               for D in range(int(w["d"]), 1000001, int(w["h"])))
assert len(terms) == len(set(terms)) == 139
assert terms[75:77] == [(566270, 2362927), (583246, 670060733)]
unknown = []
for D, m in terms:
    w = rows[m, D]
    if w["divisor"] == "0" and w["fermat_low64"] == "-":
        unknown.append(D)
assert unknown == [583246, 591544, 718259, 845840, 930519, 972092]
assert sum(rows[m, D]["divisor"] != "0" for D, m in terms) == 126
```

