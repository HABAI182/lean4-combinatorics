# Bollobás 双族定理（1965）的 Lean 4 形式化证明

## 摘要

本文给出极值组合学经典结果 **Bollobás 双族定理（1965）** 一般加权（LYM 型）形式及其经典均匀推论的完整、自洽 Lean 4（Mathlib4）形式化证明。证明通过对基集大小作强归纳、结合单点删除与双重计数完成，无需引入置换群或概率空间。

## 1. 主定理与推论

**定理（Bollobás, 1965）。** 设 $\{(A_i, B_i)\}_{i \in s}$ 为有限个有限集合对构成的族，满足：
1. 对任意 $i \in s$，$A_i \cap B_i = \emptyset$；
2. 对任意不同的 $i, j \in s$，$A_i \cap B_j \neq \emptyset$。

则有
$$\sum_{i \in s} \frac{1}{\binom{|A_i| + |B_i|}{|A_i|}} \le 1.$$

**推论（均匀界）。** 在上述相同条件下，若对所有 $i \in s$ 均有 $|A_i| \le a$ 且 $|B_i| \le b$，则
$$|s| \le \binom{a + b}{a}.$$

取等情形可由 $[a+b]$ 中所有大小为 $a$ 的子集及其补集 $(A, [a+b]\setminus A)$ 实现（在最小非平凡情形 $a = b = 1$ 下，取 $A_0 = \{0\}, B_0 = \{1\}$ 与 $A_1 = \{1\}, B_1 = \{0\}$ 即得精确取等 $\frac{1}{2} + \frac{1}{2} = 1$）。

## 2. 证明思路与完整推导

令基集 $U = \bigcup_{i \in s} (A_i \cup B_i)$，对 $N = |U|$ 作强归纳。

- **基础情形（$|s| \le 1$）。** 若 $s = \emptyset$，左端和为 $0 \le 1$；若 $s = \{i_0\}$，由 $\binom{|A_{i_0}|+|B_{i_0}|}{|A_{i_0}|} \ge 1$ 知单项不超过 $1$。
- **归纳步骤（$|s| \ge 2$）。** 对任意 $i \in s$，任取 $j \in s \setminus \{i\}$；由 $A_j \cap B_i \neq \emptyset$ 知 $|B_i| \ge 1$，从而 $N = |U| \ge 1$。

对每个元素 $x \in U$，定义删点后的子族：
$$s_x = \{i \in s : x \notin A_i\}, \qquad A'_x(i) = A_i, \qquad B'_x(i) = B_i \setminus \{x\}.$$

**引理 1（归纳条件保持）。** 对每个 $x \in U$，子族 $\{(A'_x(i), B'_x(i))\}_{i \in s_x}$ 包含于 $U \setminus \{x\}$（基数为 $N - 1 < N$），且仍满足两条前提：
- 由 $A_i \cap B_i = \emptyset$ 直接得 $A_i \cap (B_i \setminus \{x\}) = \emptyset$；
- 对任意不同的 $i, j \in s_x$，存在 $y \in A_i \cap B_j$；因 $x \notin A_i$，必有 $y \neq x$，故 $y \in A_i \cap (B_j \setminus \{x\})$。

由归纳假设，对每个 $x \in U$ 有
$$\sum_{i \in s_x} \frac{1}{\binom{|A_i| + |B_i \setminus \{x\}|}{|A_i|}} \le 1.$$

**引理 2（二项式吸收恒等式）。** 对任意整数 $a \ge 0, b \ge 1$ 及 $N \ge a + b$，有
$$\binom{a+b}{a} b = (a+b)\binom{a+b-1}{a},$$
由此推出
$$\frac{b}{\binom{a+b-1}{a}} + \frac{N - a - b}{\binom{a+b}{a}} = \frac{N}{\binom{a+b}{a}}.$$

将归纳不等式对所有 $x \in U$ 求和并交换求和次序，得到
$$\sum_{i \in s} \sum_{x \in U \setminus A_i} \frac{1}{\binom{|A_i| + |B_i \setminus \{x\}|}{|A_i|}} \le N.$$

对固定的 $i \in s$，将 $U \setminus A_i$ 划分为互不相交的两部分：$B_i$（基数为 $b_i = |B_i| \ge 1$，其上 $|B_i \setminus \{x\}| = b_i - 1$）与 $(U \setminus A_i) \setminus B_i$（基数为 $N - a_i - b_i$，其上 $|B_i \setminus \{x\}| = b_i$）。对每个 $i \in s$ 应用引理 2 即得
$$N \sum_{i \in s} \frac{1}{\binom{|A_i| + |B_i|}{|A_i|}} \le N.$$
两边同除以 $N > 0$ 即证主定理。均匀推论由二项式系数的单调性（当 $a' \le a, b' \le b$ 时 $\binom{a'+b'}{a'} \le \binom{a+b}{a}$）直接导出。

## 3. 源码链接

- 形式化命题：[Statement.lean](../AutoMath/BollobasTwoFamilies/Statement.lean)
- 完整证明：[Solution.lean](../AutoMath/BollobasTwoFamilies/Solution.lean)

## 4. 形式化验证

上述加权主定理与均匀推论均已在 Lean 4（v4.36.0）与 Mathlib4 下完成完整形式化验证，编译零 `sorry`，仅依赖 Lean 三条标准公理（`propext`、`Classical.choice`、`Quot.sound`）。前提的非空真性已在取等情形 $A_0 = \{0\}, B_0 = \{1\}$ 与 $A_1 = \{1\}, B_1 = \{0\}$ 上完成形式化验证。

## 参考文献

- B. Bollobás, *On generalized graphs*, Acta Mathematica Academiae Scientiarum Hungaricae **16** (3–4), 1965, pp. 447–452. [doi:10.1007/BF01904851](https://doi.org/10.1007/BF01904851)
