# 所有 15 位以内的整数

[Uniform.lean](Uniform.lean) 证明了

$$
 n\ge 2,\quad a(n)=n\quad\Longrightarrow\quad n\ge10^{15}.
$$

这意味着任何解至少有 **16 位**。不限制质因数的个数和指数。定理名 `fifteen_digits` 指排除掉的长度。证明使用 DeepMind 原定义，包含两步。第一步证明每个真实解必定使一个布尔检查返回假。第二步由 Lean 内核把这个检查归约为真。下面解释第一步中最容易漏解的部分。

## 一、分解按顺序读到哪里

记 $S(t)=10^{\ell(t)}$，其中 $\ell$ 是十进制位数。先按任意 $N=10^D$、$D\le16$ 证明搜索规则正确，实际做完内核计算的是 $D=15$。

已处理前缀的乘积和编码分别记作 $m,A$，尚可写入的位权记作 $W$。开始时为 $(1,0,N)$。若接下来是 $p^e$，状态变为

$$
 (mp^e,\ (A S(p)+p) S(e)+e,\ \lfloor W/(S(p)S(e))\rfloor).
$$

[UniformState.lean](UniformState.lean) 的 `State` 记录剩余素数严格递增、剩余各块位权的乘积不大于 $W$、实际总乘积小于 $N$，并且总乘积等于从 $A$ 起继续拼接的结果。`peel` 证明读完一块后这些条件保持。由 $2^e<N\le10^{16}$，搜索中把指数放宽到 60 已足够。

若只含一个素数，其一次幂由 $10p+1>p$ 排除，高次幂由 [Tail.lean](Tail.lean) 的 `no_perfect_power` 排除。

## 二、还剩至少两个素数时

设下一个素数是 $p$，后面至少还有一个更大的素数。记 $P=S(p)$。有

$$
 mp^2<N,\qquad 100P^2\le W,\qquad
 m\le 100(A+1)\ \Longrightarrow\ mp^3<N .
$$

前两项来自大小和占位。第三项只需解释后面恰好还有一个素数且两项的指数都是 1 的情形。若末素数是 $q$，由追加一个素数的方程，
$$
 mp>10((AP+p)10+1)+10>100(A+1)p.
$$
所以该情形与前提矛盾。其余情形至少有三次因子，且每个都不小于 $p$。

这些必要条件在把 $p$ 换成更小的数后仍成立，所以可以在一个区间的左端一次排除整个区间。第二项还给出 $p<10^7$。程序单独试 2，其他按奇数二分。对小于等于 31 的数使用一张已核验的位表，对更大的数只要求与 $31!$ 互素。这允许一些合数通过，但不会漏掉素数。

## 三、只剩一个素数时

设上一素数为 $p$，末素数为 $q>p$，指数为 $b$。设 $Q=S(q), E=S(b)$。要检验的等式为

$$
 m q^b=A QE+E q+b .
$$

* $b=1$ 时用 $(m-10)q=10A Q+1$，检查 $10A+10<m\le100A+10$ 以及整除性。
* $b\ge2$ 时用 $m p^{b-1}<10E(A+1)$ 和 $mp<100(A+1)$。后一个界在 $b\ge10$ 时利用 $10p\le q^{b-1}$。当 $b=2$ 时模 20 必有 $m\equiv8$ 或 $12$。其余情形需 $m$ 与 $b$ 同奇偶。

给定 $Q$ 后，检查 $\max(p+1,Q/10)\le q<Q$。把上式两边同除以 $q$，左边随 $q$ 增大而增加，右边严格减小。因此二分法只需要找到唯一可能的整数根。若根大于 3 且被 3 整除，可以排除。例如 $2592=2^5\cdot9^2$ 会错误地给出拼接值 2592，真正的质因数分解是 $2^5 3^4$，拼接值为 2534。

[UniformRoot.lean](UniformRoot.lean) 和 [UniformLast.lean](UniformLast.lean) 证明所有终点检查及二分剪枝的方向。二分步数用完仍无法判明时，检查会失败。它不会在超时或用尽步数时自动通过。

## 四、把检查连回原题

[UniformWalk.lean](UniformWalk.lean) 证明每个真实解必须经过所有相应的分支。[UniformBound.lean](UniformBound.lean) 从上游定义恢复初始状态。[UniformScan.lean](UniformScan.lean) 给出程序，[UniformCheck.lean](UniformCheck.lean) 通过 `decide +kernel` 验证整棵搜索树。用于安排批次的 [TriBatch.lean](TriBatch.lean) 只选择在何处分开合取式，不提供任何真值。复算入口为 `python3 verify_lean.py Uniform`。
