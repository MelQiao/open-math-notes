# 最大素因数能否由同一个块重复写成

设 $n\ge2$ 满足 $a(n)=n$，记 $q$ 为最大素因数，$\omega(n)$ 为不同素因数的个数。若 $q$ 的**整个十进制串**由某个非空块重复两次或更多次构成，则
$$
 \omega(n)\ge4\quad\text{（Lean）},\qquad
 \omega(n)\ge5\quad\text{（另用外部整数枚举）}.
$$

第一条是 [OnesResult.lean](OnesResult.lean) 的 `no_copies`，第二条的额外步骤见[四个素因数的筛选](OnesFour.md)。允许重复段的左右有其他数字时，另有[长度界](LastHeight.md)和[不同子串数的公式](Window.md)。

## 1. 只需考虑全是 1 的素数

设块宽为 $f$、块值为 $W\ge10^{f-1}$，共重复 $b\ge2$ 次。则 $W$ 整除 $q$ 且 $W<q$，所以 $W=1$，并且 $f=1$。于是
$$
 Q=10^t=9q+1,\qquad t=\ell(q).
$$
这种数称为 repunit。见 [WholeWord.lean](WholeWord.lean)。因 [最大素因数至少为 53](Smooth.md)，$q>11$。从 3 位到 18 位的 repunit 都有真因数，所以 $Q\ge10^{19}$。[Ones.lean](Ones.lean) 用内核计算验证了这 16 种长度。

长度 $t$ 必为素数。否则某个 $2\le j<t$ 整除 $t$，就有 $9<10^j-1<q$ 且 $10^j-1\mid9q$，矛盾。进一步，若 $t<45$，则 $t=19$ 或 $23$。其余待查的 $29,31,37,41,43$ 位 repunit 分别被 $3191,2791,2028119,83,173$ 整除。见 [OnesLength.lean](OnesLength.lean)。

## 2. 余因子的两条等式

在 $\omega(n)\le4$ 时，[末素数只出现一次](Four.md)，可写 $n=mq$。若 $m=1$，则 $a(q)=10q+1$，故 $m\ge2$。由 $mq=10a(m)Q+10q+1$ 得
$$
  (m-1)q=(10a(m)+1)Q .
$$
而 $\gcd(q,Q)=1$，故有同一个正整数 $K$ 使
$$
 \boxed{m=KQ+1,\qquad Kq=10a(m)+1.} \tag{1}
$$
特别地 $m>Q$。这是 [Ones.lean](Ones.lean) 的 `cofactor`。

若 $m=Mr$ 且 $r$ 是仅出现一次的次大素因数、$M\ge2$，写
$$
 A=a(M),\quad R=10^{\ell(r)},\quad T=10^{t-\ell(r)},\quad Q=TR.
$$
代入 $a(m)=10AR+10r+1$，得
$$
 Kq=100AR+100r+11,\qquad KTR=900AR+900r+99+K. \tag{2}
$$
用 $Mr=KTR+1$ 消去 $r$ 得
$$
 (MKT-900KT-900AM)R=M(K+99)+900. \tag{3}
$$
取 $D=\min(T,100)$。因 $D\mid T$ 且 $D\mid900$，右边是 $DR$ 的正倍数。分 $T\le100$ 与 $T>100$ 即得
$$
 Q\le (M+9)(KT+100). \tag{4}
$$
具体地，$T\le100$ 时右边至少为 $M(K+99)+900$。$T>100$ 时用 $(K+99)T/100\le KT$。见 `leading_bound`。

## 3. 排除三个以内的不同素因数

若 $M<10^{10}$ 且 $A\le10^6$，则 $Mr>Q\ge10^{19}$ 迫使 $R>100$。用 (2) 中的 $K\le KT$ 和 $r<R$ 可得
$$
 KT(R-1)<(900A+900)R+99,\qquad KT\le920000000 .
$$
但 $(10^{10}+9)(920000000+100)<10^{19}$，与 (4) 冲突。

* 两个不同素因数时，[双素数分类](TwoPrimes.lean)给出 $m=2187$ 或 $2401$，直接违反 $m>Q$。
* 三个不同素因数时，写 $m=p^u r^v$，其中 $p<r$。若 $v\ge2$，由 [Triple.lean](Triple.lean) 的 `three_prefix_lt` 得 $m<10^{14}$，仍与 $m>Q$ 冲突。
* 若 $v=1$，则 $M=p^u$。同一文件的 `first_power` 给出 $u<100,\ p<10^5,\ M<10^{10}$。若 $u<10$，则 $A=10p+u<10^6$。若 $10\le u<100$，则 $p<10$，$A=100p+u<1100$。两种情况都已排除。

[OnesPrefix.lean](OnesPrefix.lean) 证明数值界，[OnesEnd.lean](OnesEnd.lean) 直接分解原题的有序素因数表，[OnesResult.lean](OnesResult.lean) 将结果接到原始不动点条件。单独复验可在 [Lean 环境](README.md#复验)下运行 `python3 verify_lean.py OnesResult` 和 `python3 verify_lean.py OnesLength`。

