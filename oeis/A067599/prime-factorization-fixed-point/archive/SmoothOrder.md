# 不估计原根指数，也能控制只有小素因数的乘法阶

在[逐个引入剩余类坐标](Distortion.md)时，若 $o_p=\operatorname{ord}_p(100)$ 的全部素因数都很小，相关禁类必须很早作出决定。这一页给出两个不假设 GRH 的界。$p,q$ 为素数，始终排除 $p\mid10$，$P^+(1)=1$。本页的估计也适用于把 100 换成固定的整数底数 $a\ge2$，再排除 $p\mid a$。

## 1. 根据阶本身求和

给定正整数 $n$，满足 $o_p=n$ 的素数同时满足
$$
 p\equiv1\bmod n,\qquad p\mid 100^n-1.
$$
后一条件给出 $O(n)$ 个的上界。对 $p\le n^3$ 用第一条件按 $p=1+tn$ 求和，对 $p>n^3$ 用第二条件。因此
$$
 \boxed{\quad \sum_{o_p=n}\frac1p\ll\frac{\log(2n)}n.\quad} \tag{1}
$$

对 $A$ 足够大，$v=\log A$，令
$$
 B=\exp(\sqrt{(\log A)\log\log A}/32),\qquad
 \theta=\frac1{\log B}.
$$
有
$$
 \sum_{\substack{p>A\\P^+(o_p)\le B}}\frac1p
 \ll\exp(-c\sqrt{v/\log v}) \tag{2}
$$
其中 $c>0$。事实上 $n<A^{1/3}$ 者至多贡献 $\sum_{n<A^{1/3}}O(n/A)=O(A^{-1/3})$。对其余部分，用 $\log(2n)\ll\theta^{-1} n^{\theta/2}$，再乘 $(n/A^{1/3})^{\theta/2}$ 作上界，按 (1) 至多得
$$
 \ll\theta^{-1} A^{-\theta/6}
       \prod_{s\le B,\ s\ {\rm prime}}(1-s^{-1+\theta})^{-1}.
$$
因 $s^\theta\le\exp(1)$，素数乘积为 $(\log B)^{O(1)}$，给出 (2)。用同样的证明，(2) 的求和项可以带权 $\tau(o_p)$，只需在小 $n$ 处用 $\tau(n)\le 2\sqrt n$，在大 $n$ 处把欧拉乘积平方。

## 2. 固定最大的素因数

取 $R_0$ 为足够大的数，令
$$
 W(n)=\prod_{s\mid n,\ s>R_0}(1-s^{-1/20})^{-1}
      =\sum_{d\mid n}\lambda(d),
$$
乘积中只取素数。$\lambda$ 非负积性，支集在无平方因子数上，$\lambda(s)=1/(s^{1/20}-1)$ 当 $s>R_0$，较小素数上的值为 0。$W(n)\le\tau(n)$，并且
$$
 \sum_{d>1}\frac{\lambda(d)d^{1/40}}{\varphi(d)}
       \ll R_0^{-1/40}. \tag{3}
$$
这是由 $\sum_{m>R_0}m^{-1-1/40}\ll R_0^{-1/40}$ 展开欧拉乘积得到的。

对 $q>R_0$ 有
$$
 \boxed{\quad \sum_{P^+(o_p)=q}\frac{W(o_p)}p\ll\frac{\log q}q.\quad} \tag{4}
$$
先看 $p\le X_1=\exp(q^3)$。把 $W$ 中 $q$ 自身的因子用 2 界住，展开其余部分，出现的 $d$ 要求 $p\equiv1\bmod qd$，$(q,d)=1$。对 $a\ge2$，由 Brun–Titchmarsh 不等式分部求和，
$$
 \sum_{\substack{p\le X_1\\a\mid p-1}}\frac1p
       \ll\frac{\log\log X_1}{\varphi(a)}.
$$
这里 $p\le2a$ 直接计数，其余按 $(2^j a,2^{j+1}a]$ 分段，一段至多 $O(1/(j\varphi(a)))$。故由 (3) 得到 (4) 对第一部分成立。在 $p>X_1$ 上使用带 $\tau$ 的 (2) 并令 $A=X_1$，则 $B>q$，这部分是 $o(q^{-1})$。

## 3. 固定幂次区间

若 $J=T^{49/100}$、$J\le Z\le T^{7/10}$，有
$$
 \sum_{J<p\le Z}\frac{W(o_p)-1}p
 \ll R_0^{-1/40}+o_{T\to\infty}(1) .\tag{5}
$$
展开到 $d\mid p-1$，$d>1$。对 $d\le\sqrt J$，上面的二倍区间估计只要从 $J$ 算起，由 $\log(J/d)\ge\frac12\log J$，倒数和为 $O(1/\varphi(d))$。更大的 $d$ 直接按整数计数，倒数和为 $O(\log T/d)$，由 (3) 此部分为 $O((\log T)J^{-1/80})$。所有常数都可以独立于 $R_0$。
