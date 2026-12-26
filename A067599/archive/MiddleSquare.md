# 三个不同素因数，中间素数出现两次

设 $p<r<q$ 为素数。这里讨论 $n=p r^2 q$。另外两类三素因数候选分别见 [389 族](Families.md) 和[中间素数只出现一次](Affine.md)。

**结果。** 若这一类有不动点，它等价于下文保留的 360,292 个序列中有一项是素数。每个保留序列都有无穷多项避开 10,000 以内的所有素因子。是否有任何一项是素数仍然未知。

[MiddleSquare.lean](MiddleSquare.lean) 形式化了素数范围、等差数列的判别和一个排除同余式。序列的精确数量与逐项筛选由 [MiddleSquare.cpp](MiddleSquare.cpp) 计算，并用 [verify_middle.py](verify_middle.py) 逐个复核，包括没有输出的前缀。这部分依赖外部整数运算。

## 1. 有限个前缀

记 $R=10^{\ell(r)},\ m=pr^2,\ B=m-10,\ c=10a(m)=100((10p+1)R+r)+20$。由[追加素数的公式](Progression.md)，长度为 $D$ 的素数 $q$ 对应一个解，当且仅当
$$
 c<B\le10c,\qquad Bq=c10^D+1 .
$$
于是 $B$ 与 10 互素，故 $p\ge3,\ p\ne5$。还可得到
$$
 m<10^{14},\qquad
 1000R<r^2,\qquad p(r^2-10000R)\le1000R+1000r+210 .
$$
若 $r^2\ge10000R$，用 $p\ge3$ 可得 $3r^2\le31000R+1000r+210$。当 $r^2<10000R$ 时这条上界也成立。分十进制位数代入，剩下
$$
 3163\le r\le32312
 \quad\text{或}\quad
 100003\le r\le101819,\quad p\le1833 .
$$
后一项的 $p$ 上界来自 $r\ge100003,\ R=10^6$ 和上面的带 $p$ 不等式。[Middle.classify](MiddleSquare.lean) 给出了这些范围及充要条件。

## 2. 每个前缀的所有长度

凡是 $B\mid c10^D+1$ 有正整数解的前缀，都对应唯一的
$$
 1\le d\le h,\qquad h=\operatorname{ord}_B(10),\qquad
 Q_i=\frac{c10^{d+hi}+1}{B},\qquad i=0,1,\ldots
$$
每个 $Q_i$ 恰有 $d+hi$ 位。实际最小的 $d$ 为 2,400，因此所有商都已大于 $r$。只要其中有素数，便直接给出 $p r^2 Q_i$ 这个解。

C++ 程序先求一个通过 $10^H\equiv1\pmod B$ 验证的周期上界 $H$，再分解成互素的因子 $g_j$。在每个分量上求
$$
 (-c)^{H/g_j}(10^{H/g_j})^D\equiv1\pmod B.
$$
这些投影合起来与原条件等价，因为所有 $H/g_j$ 的最大公因数为 1。程序按窗口比较幂值，命中时用精确模幂复核；各个分量的周期两两互素，合并得到 $d,h$。

Python 复核程序独立枚举全部前缀。对保留的前缀验证初项、周期及其最小性。对未保留的前缀找出下表中的矛盾。程序用 FLINT 提供因子提示，周期分解的素性检验用 $n-1$ 的递归证书。

| 检查结果 | 前缀数 |
|---|---:|
| $\gcd(B,c)>1$ 或 $\gcd(B,9)\nmid c+1$ | 1,913,715 |
| 有 $v\mid B$ 及 $10^H\equiv1\pmod v$，但 $(-c)^H\not\equiv1\pmod v$ | 2,676,707 |
| 两个因子要求的 $D$ 同余条件冲突 | 555,474 |
| 存在整数商 | 531,576 |
| **总计** | **5,677,472** |

倒数第三行用 [Middle.projection](MiddleSquare.lean)。若 $10^{h_1}\equiv1\pmod{v_1}$，$10^{h_2}\equiv1\pmod{v_2}$，取 $g=\gcd(h_1,h_2)$，相同的 $D\bmod g$ 必须同时满足两条投影同余。遍历这 $g$ 个余数即可检查冲突。

## 3. 对每一整族筛小因子

第一步找到 167,549 族有一个固定的素因子 $f\le10000$。证书为
$$
 Bf\mid c10^d+1,\qquad 10^h\equiv1\pmod{Bf}.
$$
这些都是严格小于商的真因子。余下 364,027 族再检查周期覆盖。若按 $i\bmod k$ 分成 $k$ 类，每类都有固定素因子，只需对各余数 $j$ 检查
$$
 B f_j\mid c10^{d+hj}+1,\qquad 10^{hk}\equiv1\pmod{B f_j}.
$$
这样可再排除 3,735 族。找到的覆盖周期按 $k=2,3,4,5,6$ 分别有 2,792、909、10、1、23 族，周期无须取最短。

例如 $p=1373,\ r=3167$ 时，$d=5567174095,\ h=6885518793$。偶数下标的商都能被 7 整除，奇数下标的商都能被 13 整除。这两点可以直接复核。

```python
p, r, d, h = 1373, 3167, 5567174095, 6885518793
B, c = p*r*r-10, int(f"{p}1{r}20")
for j, f in enumerate([7, 13]):
    assert (c*pow(10, d+h*j, B*f)+1) % (B*f) == 0
    assert pow(10, 2*h, B*f) == 1
```

余下每一族都找到一个下标 $i\le149$，使 $Q_i$ 没有不超过 10,000 的素因子。用 $P$ 表示这些小素数的乘积，检查 $\gcd(c10^{d+hi}+1,BP)=B$ 即可。对给定 $f\ne2,5$，在该下标上加任意多个 10 模 $Bf$ 的乘法阶，仍能避开 $f$。取所有这些阶的公倍数，就有无穷多项同时通过筛选。2 和 5 由分子末位直接排除。

## 4. 复算

以下命令在本目录执行，使用支持 128 位整数的 C++20 编译器。Python 复核需要 `python-flint` 和 `gmpy2`。程序保留断言，不要传 `-DNDEBUG` 或 `python -O`。

```sh
set -e
out=$(mktemp -d)
clang++ -O3 -std=c++20 -Wall -Wextra -Werror -fsanitize=undefined \
  -fno-sanitize-recover=all MiddleSquare.cpp -o "$out/middle"
"$out/middle" > "$out/progressions"
"$out/middle" --sift < "$out/progressions" > "$out/sieve"
python3 verify_middle.py "$out/progressions"
python3 verify_middle.py "$out/progressions" "$out/sieve"
shasum -a 256 "$out/progressions" "$out/sieve"
```

第一个文件每行为 $p,r,d,h,f$，最后一列为 0 时进入第二个文件。第二个文件按同样的顺序输出 $p,r,i$ 或 $p,r,-k,f_0,\ldots,f_{k-1}$。非负 $i$ 表示通过筛选的一个具体下标。两次生成的文件逐字节一致。

```text
94e877f24458d505ff6997c142520721841791457684f8e6a1383a4acf3e68a6  progressions
07a8db94a768acded8aaf75a81001cfafcb16e6f6a2f3d2bc5ce8a598b71b636  sieve
```
