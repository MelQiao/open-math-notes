# 单次素因数的个数与可行位数的间距

假设 $n=mq$ 是不动点，$m\ge2$，素数 $q$ 严格大于 $m$ 的全部素因数。令 $t$ 为 $m$ 中指数恰为 1 的不同素因数个数，$b=\ell(m-10)$，$h=\operatorname{ord}_{m-10}(10)$。由[前缀方程](Progression.md)，所有能给出整数商的位数之间的间距是 $h$ 的倍数。

[GapSupport.lean](GapSupport.lean) 的 `Progression.support_gap` 证明了
$$
  \boxed{b\le 222+36t+(2t+1)(t+1)(h+1-b).}
$$
因此固定 $t$ 后，$b$ 趋于无穷时，$h/b$ 的下极限至少为 $1+1/((2t+1)(t+1))$。例如当 $n$ 有三个只出现一次的素因数时，$t=2$，$h\ge (16b-309)/15$。不限制其余素因数的个数或指数。若最后两项只出现一次且倒数第二个素因数比前面的乘积长得多，另有[三项式行列式](PeriodCube.md)给出的更强结果。

## 证明

令 $i$ 为 $m$ 中最大素因数的位数，$C=95+16(t+1)$。因为 $n$ 的末位为 1，它与 10 互素。[重复块的界](Length.lean)给出全部重复素因数幂的乘积小于 $10^C$。其余 $t$ 个前缀素数的乘积至多 $10^{ti}$，所以 $b\le C+ti$。

设 $g=h+1-b$。由[公差的下界](PeriodPlus.md)，$h\ge b+2$。正整数 $V=(10^h-1)/(m-10)$ 满足 $V\le10^g$。[CutWidth.lean](CutWidth.lean) 的 `Progression.cut_width` 给出
$$
 i^2\le (4+3g)i+2gh .
$$
详细的整除关系和估算见[长除法证明](Spacing.md)。

令 $x=ti$。若 $x\le2t^2g$，由 $b\le C+x$ 可直接得到结论。否则将上式两边乘以 $t^2$，再用 $h\le x+C+g$，得
$$
 x^2\le (4+3g)t x+2t^2g(x+C+g)
 \le \big((4+3g)t+2t^2g+C+g\big)x.
$$
用 $x>0$ 约去 $x$，代回 $b\le C+x$ 即得所需不等式。
