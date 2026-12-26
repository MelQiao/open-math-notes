# 所有前缀中，199 是能出现的最短周期

设 $m\ge2$，$A=a(m)$，$B=m-10$。考虑满足以下条件的前缀
$$
 10A<B\le100A,\qquad B\mid A\,10^{d+1}+1\quad\text{对某个正整数 }d .
$$
**计算机辅助结论。** 若 $1\le h\le199$ 及 $B\mid10^h-1$，则恰有
$$
 (h,m,A,B)=(199,2401,74,2391),\qquad d\equiv136\pmod{199}.
$$
因此按[前缀方程](Progression.md)，对任何最大素因数只出现一次的解，能形成整数商的不同位数间距至少为 199。等号只能来自 $m=7^4$。上述唯一前缀确实能形成整数商，商中是否存在素数仍未知。这里没有对 $m,d$ 另加上限。也不要求 $m$ 的素因数个数固定。

## 1. 反过来列出分母

每个 $h$ 枚举 $10^h-1$ 的所有正约数 $B$，令 $V=(10^h-1)/B$。取 $j=1+(d\bmod h)$。因为 $B>10A\ge210$，可略去 $B\le210$。由
$$
 w=(10^j A+1)/B\in\mathbb N
$$
得 $10^j\mid V+w$，且 $10^{j-2}<w\le10^{j-1}$。故
$$
 k=\lfloor V/10^j\rfloor+1,\qquad
 w=k10^j-V,\qquad A=kB-10^{h-j} .
$$
参看 [PeriodCode.lean](PeriodCode.lean) 的 `period_cut`。$V$ 的末 $j$ 位必须以 9 开头，第二位不能是 9，$j=1$ 时只要求末位为 9。因此 $1\le j\le\ell(V)$，$V=1$ 也可直接略去。只需按上式恢复 $A$，验证它能否来自 $m=B+10$。

[CycleFactors.txt](CycleFactors.txt) 每行包含 $i$ 和 $\Phi_i(10)$ 的素因数，重数用重复项表示。取 $i\mid h$ 的各行合并。分解的线索来自 [GMP 的十进制幂因子表](https://gmplib.org/~tege/repunit.html)，验证独立进行。[verify_periods.py](verify_periods.py) 通过 [FLINT 的素性判定](https://flintlib.org/doc/fmpz/index.html#c.fmpz_is_prime) 检查 609 个不同素数，重乘得到 199 个完整的 $10^h-1$，逐个 $h$ 计算约数个数并与程序的访问计数比对。[Periods.cpp](Periods.cpp) 的 `visit` 对各素因数依次分配指数给 $B,V$，因此每个约数恰好访问一次。

## 2. 验证可能的编码

$m$ 与 10 互素，所有素因数均以 $1,3,7,9$ 之一结尾。由 $3^{420}>10^{199}+9\ge m$，指数至多 419。设编码长 $n$，分成 $b$ 个素因数块，首个素数长 $y$。设 $u=\sum_i(e_i-1)$。若 $u=0$，编码大于乘积，矛盾。由 $m\le100A+10<10^{n+2}$ 及 $\ell(e)\le1+(e-1)/9$ 得
$$
 (y-1)u < n+2-\sum_i(\ell(p_i)-1)
             \le 2b+2+u/9,\qquad
 b\le\lfloor n/(y+1)\rfloor .
$$
这给出 `cap[n][y]`，即这个首宽下任意指数的上界。$y=1$ 直接用 419。对于给定的指数下限，`lengthCap` 反查可能的首宽上界。

`parses` 在 $A$ 上逐段尝试所有切法，按顺序检查位数、非零首位、素数的可能末位、严格递增、整除性及指数。试读的数至多 18 位时，遇到含小于等于 19 的真素因子的数可跳过。其余允许合数通过，只在剩余乘积正好耗尽时输出。最后对输出的唯一一行直接验证 $7$ 为素数、$7^4=2391+10$，再单独重算周期和同余。

## 3. 先用末四位和前若干位剪枝

令 $l=\ell(V)$，$L=h-l$。当 $L<18$ 时一律使用完整整数。否则 $h-j\ge L$，已知 $A$ 的末四位就是 $kB\bmod 10^4$。用这四位试读末尾指数及其前一个数字，取所有合法切法的最小指数 `end`。没有切法可直接排除。这给出首宽上界 `lengthCap[n][end]`，因为 `cap` 约束每一个指数。

再计算 $10^{18-L}A$ 的整数近似值 `top`。取
$$
 v=10^{19-l}V,\quad z=10^{19-j}w,\quad
 M=\lfloor v\rfloor,\quad W=\lceil z\rceil,\quad
 I=\lfloor2^{64}10^{18}/M\rfloor,\quad
 \mathrm{top}=\lfloor W I/2^{64}\rfloor.
$$
其中 $M$ 和 $W$ 可直接从 $V$ 的至多 19 个数字读出或相减得到。若 $M=10^{18}$，$I$ 写成无符号 64 位数时为 0，此时程序直接进入完整计算。

其余情形有 $10^{18}\le M<10^{19}$，$0<W\le10^{18}$，且
$$
 10^{18-L}A=z10^{18}/v-
   10^{18-L}\big(w/(V10^j)+10^{-j}\big).
$$
后一项的绝对值不超过 $0.2$。用 $W,M$ 代替 $z,v$ 各引入至多 1 的误差，用 $I$ 再取整引入不到 $1+10^{18}/2^{64}$ 的误差，总误差小于 4。

因 $10^L\le B<10^{L+1}$，真实的 $n$ 只有 $L-1,L$ 两种可能。`plausible` 遇到位数不确定、需要更多位或区间 $[\mathrm{top}-4,\mathrm{top}+4]$ 内待用前缀可能改变的情况，均转入完整计算。否则逐个首宽试读首素数和指数的第一位，检查这个数字是否可能、首素数是否能整除 $m$。只在全部不合时略去这一行。

## 4. 复验

需要 64 位 `unsigned long`、支持 `__uint128_t` 的 C++20 编译器、GMP 和 Python 的 `python-flint`，保留断言。

```sh
out=$(mktemp -d)
clang++ -O3 -std=c++20 -fsanitize=undefined -fno-sanitize-recover=all Periods.cpp -lgmp -o "$out/per"
"$out/per" 1 199 <CycleFactors.txt >"$out/rows" 2>"$out/log"
python3 verify_periods.py "$out/log" "$out/rows"
```

| 项目 | 次数 |
|---|---:|
| 按周期累计的约数 | 14,892,707,285 |
| 通过 9 开头条件的 $(B,j)$ | 121,909,305,944 |
| 首素数试除 | 52,180,049,759 |
| 恢复完整 $A$ 并检验 | 3,067,791,214 |
| 余下的 $(h,j,B,A)$ | 1 |

另用 2,459 个已知 $m$ 与正确编码对检验 `parses` 和 `plausible`，将截取的前导数逐一加上 $-4$ 到 4 之间的整数，全部保留。这个测试只检查两处剪枝。上述大规模枚举未在 Lean 中重做。

## Lean 对所有前缀给出的下界

[CycleSixty.lean](CycleSixty.lean) 的 `Progression.period_sixty` 在开头两个条件下证明了 $h\ge60$，对 $m$ 和 $d$ 没有另外的上界。

反设 $1\le h<60$。写 $j=1+(d\bmod h)$，则 $A\equiv-10^{h-j}\pmod B$。因 $0<A<B$，可直接取
$$
 A=B-(10^{h-j}\bmod B).
$$
[CycleScan.lean](CycleScan.lean) 说明逐个试 $0\le i<h$ 的 $B-(10^i\bmod B)$ 时一定会遇到这个 $A$。[CyclePrimes.lean](CyclePrimes.lean) 使用 336 条 Lucas 证书，连同素数 2 给出所需的素数表。[CycleTable.lean](CycleTable.lean) 验证给出的素数列表之积恰为 $10^h-1$，并用同一列表的子集乘积覆盖全部 $B$，重因子在列表中重复出现。

[CycleParse.lean](CycleParse.lean) 最多读取五个素数及其指数。每次选出编码的一段作为 $p$，再按一至三位读出正指数 $e$，检验 $p^e$ 整除剩余乘积。因为 $m=B+10<10^{60}$，若读法正确，$2^e\le m$，三位指数已足够。读完五块时即使仍有剩余也保留，不需要对猜出的每个 $p$ 再作素性检验。这样的放宽能保留所有真实编码。在 $1\le h<60$ 范围内，没有任何读法通过。这里的内核计算独立于上面的 C++ 筛选。
