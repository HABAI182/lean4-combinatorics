# Ore 定理（1960）与 Dirac 哈密顿圈定理（1952）的 Lean 4 形式化证明

## 摘要

本文给出图论两大经典哈密顿圈充分条件——**Ore 定理（1960）** 及其直接推论 **Dirac 定理（1952）**——在 Lean 4（Mathlib4）中的完整自洽形式化证明。证明通过对非边数作强归纳，结合循环顶点编号 `Fin n → V` 上的经典路径翻转（Ore 扭转）与抽屉原理完成。

## 1. 主定理与推论

**定理 1（Ore, 1960）。** 设 $G$ 为有限顶点集 $V$ 上的简单图，顶点数 $n = |V| \ge 3$。若对任意两个不同的非相邻顶点 $u, v \in V$ 均有
$$\deg_G(u) + \deg_G(v) \ge n,$$
则 $G$ 是哈密顿图（存在经过每个顶点恰好一次的生成圈）。

**推论（Dirac, 1952）。** 设 $G$ 为有限顶点集 $V$ 上的简单图，$n = |V| \ge 3$。若对所有顶点 $v \in V$ 均有 $2\deg_G(v) \ge n$，则 $G$ 是哈密顿图。

前提的非空真性可在 4 阶圈图 $C_4$（$n = 4 \ge 3$）上验证：$C_4$ 非完全图（$0$ 与 $2$ 不相邻），且每对非相邻顶点的度之和均为 $2 + 2 = 4 \ge 4$。

## 2. 证明思路与完整推导

对图 $G$ 的缺失边数 $m = \binom{n}{2} - |E(G)|$ 作强归纳。

- **基础情形（$G = K_n$）。** 任意 $n \ge 3$ 阶完全图必为哈密顿图。
- **归纳步骤（$G \neq K_n$）。** 取一对不同的非相邻顶点 $u, v \in V$，添加单边 $\{u, v\}$ 得新图 $G' = G + uv$。显然 $G \le G'$，故 $G'$ 的缺失边数严格减少（$m - 1 < m$），且各顶点度数不减，因此 $G'$ 仍满足 Ore 条件。由归纳假设，$G'$ 是哈密顿图，从而存在循环双射 $f : \mathrm{Fin}\, n \to V$，使得对所有 $i \in \mathrm{Fin}\, n$ 均有 $f(i) \sim_{G'} f(i+1)$。

若该圈未使用边 $\{u, v\}$，则 $f$ 已是 $G$ 中的哈密顿圈。否则，将 $f$ 循环平移使缺失边 $\{u, v\}$ 恰好位于 $f'(n-1)$ 与 $f'(0)$ 之间，得到 $G$ 中的一条哈密顿路径
$$f'(0), f'(1), \dots, f'(n-1),$$
其两端点满足 $f'(0) \not\sim_G f'(n-1)$ 且 $\deg_G(f'(0)) + \deg_G(f'(n-1)) \ge n$。

**引理（抽屉原理与 Ore 路径翻转）。** 考察 $\mathrm{Fin}(n - 1)$ 的两个子集：
$$A = \{i \in \mathrm{Fin}(n-1) : f'(0) \sim_G f'(i+1)\}, \qquad B = \{i \in \mathrm{Fin}(n-1) : f'(i) \sim_G f'(n-1)\}.$$
由 $f'$ 的双射性与 $G$ 无自环可知 $|A| = \deg_G(f'(0))$、$|B| = \deg_G(f'(n-1))$。因 $|A \cup B| \le n - 1 < n \le |A| + |B|$，必存在 $k \in A \cap B$，即同时有 $f'(0) \sim_G f'(k+1)$ 与 $f'(k) \sim_G f'(n-1)$。将后缀区间 $[k+1, n-1]$ 翻转，定义新双射 $g : \mathrm{Fin}\, n \to V$：
$$g(j) = \begin{cases} f'(j), & j \le k, \\ f'(n + k - j), & j > k, \end{cases}$$
逐段检验即得对所有 $j \in \mathrm{Fin}\, n$ 均有 $g(j) \sim_G g(j+1)$，从而 $G$ 为哈密顿图。

Dirac 定理由 Ore 定理直接导出：若所有顶点满足 $2\deg_G(v) \ge n$，则任意两顶点度之和必不小于 $n$。

## 3. 源码链接

- 形式化命题：[Statement.lean](../AutoMath/OreDirac/Statement.lean)
- 完整证明：[Solution.lean](../AutoMath/OreDirac/Solution.lean)

## 4. 形式化验证

Ore 定理与 Dirac 推论均已在 Lean 4（v4.36.0）与 Mathlib4 下完成完整形式化验证，编译零 `sorry`，仅依赖 Lean 三条标准公理（`propext`、`Classical.choice`、`Quot.sound`）。前提的非空真性已在非完全 4 阶圈图 $C_4$ 上完成形式化验证。

## 参考文献

- G. A. Dirac, *Some theorems on abstract graphs*, Proceedings of the London Mathematical Society, Series 3, **2** (1), 1952, pp. 69–81. [doi:10.1112/plms/s3-2.1.69](https://doi.org/10.1112/plms/s3-2.1.69)
- Ø. Ore, *Note on Hamilton circuits*, The American Mathematical Monthly **67** (1), 1960, p. 55. [doi:10.2307/2308928](https://doi.org/10.2307/2308928)
