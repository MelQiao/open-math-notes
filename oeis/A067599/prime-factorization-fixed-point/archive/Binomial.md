# 一个末素数能整除多少种候选分子

设 $n=p^u q^v$ 是不动点，$p<q$ 为素数，$u,v\ge1$。写 $D=\ell(q)+1$。由[分类定理](TwoPrimes.lean)，有 $v=1$ 且
$$
  (p^u,A)=(2187,37)\quad\text{或}\quad(2401,74),\qquad
  A=a(p^u),\quad (p^u-10)q=A10^D+1.
$$

**Lean 结论。** 对任意 $m\le10^{256}$，要求 $10a(m)<m-10\le100a(m)$，并且至少有一个位数能给出[整数商](Progression.md)。则
$$
  q\mid a(m)10^H+1,\quad 0\le H<5\,550\,708\,900
  \quad\Longrightarrow\quad m=p^u,\quad H=D .
$$
这里的 $H$ 不必来自那个给出整数商的位数。另有两个结论。$1/q$ 的十进制循环节至少有 $5\,581\,375\,800$ 位。若 $1\le b,c\le9$ 且 $0\le H<5\,581\,375\,800$，则 $q\nmid c10^H+b$。见 [PairRay.lean](PairRay.lean)。

## 1. 什么时候一个同余关系会变成等式

取正整数 $A,D,f,c$ 与非负整数 $b,H$。假设 $f\mid A10^D+1$，并且 $f$ 整除 $c10^H+b$ 或 $c10^H-b$。若非负整数 $R,T,N$ 满足
$$
 H<DN,\qquad D\le R+T+1,\qquad c10^R+bA^N10^T<f ,
$$
则存在整数 $0\le j\le N$ 使得
$$
 \boxed{c10^H=b(A10^D)^j.} \tag{1}
$$

先写 $H=Dj+r$，$0\le r<D$。如果 $r\le R$，取 $t=0$。否则将 $j$ 加 1，取 $t=D-r\le T$，并将 $r$ 换成 0。两种情形都有 $H+t=Dj+r$。将原同余乘以 $A^j10^t$ 后得
$$
  (-1)^j c10^r \equiv \pm b A^j10^t \pmod f .
$$
两边绝对值之和小于 $f$，故绝对值相等。乘回 $10^H$ 或直接代入 $H+t=Dj+r$ 即得 (1)。对于加号的倍数 $c10^H+b$，如果 $0<2b<f$，则 $j$ 必为奇数，否则由 (1) 得 $f\mid 2b$。

若取 $b=c=1$ 且 $H>0$、$10^H\equiv1\bmod f$，那么 $j>0$，且 $A$ 必须是 10 的幂。这在 $A=a(m),m\ge2$ 时不可能，见 [OrderTerms.lean](OrderTerms.lean) 的 `code_ne`。以上证明见 [BinomialFold.lean](BinomialFold.lean)。

## 2. 怎样取得具体界

当 $f\ge10^{D-2}$、$A^N\le10^K$ 且 $b,c\le10^L$，一个充分条件是
$$
  K+2L+5\le D .
$$
取 $R=D-L-3,\ T=L+2$，则两项各至多 $10^{D-3}$。这给出 [BinomialDigits.lean](BinomialDigits.lean) 的 `short_sum`。特别地，任意不动点 $mq$ 若 $q$ 为仅出现一次的最大素因数，令 $D=\ell(q)+1$。当 $a(m)^N\le10^K$ 且 $K+5\le D$ 时，$1/q$ 的循环节至少是 $DN$，见 `fixed_period`。

对于两个素因数，[PairLong.lean](PairLong.lean) 给出 $n\ge10^{102225}$，从而 $D\ge102223$。[PairOrigin.lean](PairOrigin.lean) 验证了 $A^{100}\le10^{187}$。因此可以令 $N=100z,K=187z$。

| 要比较的数 | $L$ | $z$ | $102223N$ |
|---|---:|---:|---:|
| $a(m)10^H+1$ | 256 | 543 | 5,550,708,900 |
| $10^H-1$ 或 $c10^H+b$，其中 $b,c$ 是非零数字 | 1 | 546 | 5,581,375,800 |

在第二行的加号情形，(1) 将导致 $37\mid c10^H$，矛盾。第一行多出的问题是，等式 (1) 也可能来自真正的高次幂。为此需要检验数字如何切成各个素数和指数。

## 3. 一个幂能不能读成另一种前缀

因为 $5\nmid A$，从 (1) 与 $b=1$ 得 $H\le Dj$，故
$$
 a(m)=A^j10^z,\qquad z=Dj-H\ge0 .
$$
这里 $j$ 为正奇数。由 $10^j\le A^j\le a(m)\le10^{256}$ 得 $j\le256$。又因为 $m\le10^{256}$，任何指数都小于 1000，故 $z<3$。整数商条件保证 $m$ 与 10 互素。

[PowerRead.lean](PowerRead.lean) 从右往左读。对每个可能的一位、两位或三位指数，向左逐位扩展素数。新的素数必须比已读的素数小，累计乘积不得超过 $100a(m)+10$。试读时允许部分合数，递归深度用尽时一律保留，避免漏掉合法的读法。读完后检验大小条件，并排除已经知道的 $2187$ 或 $2401$。

[PowerSound.lean](PowerSound.lean) 证明只要有另一个合法的 $m$，这个检验一定会保留它。[PowerTable.lean](PowerTable.lean) 对两种 $A$、128 个奇数和三个补零数在内核中逐一检查，没有保留下任何一个。[PowerRay.lean](PowerRay.lean) 得出 $m=p^u$，再由 (1) 得 $j=1,H=D$。[PairSeparation.lean](PairSeparation.lean) 把各步合并。

这些结论只描述假设有解时末素数必须满足的条件，没有证明两个序列中必有或必无素数。

