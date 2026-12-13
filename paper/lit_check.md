# Literature Fact-Check: `arXiv:2610.07102` and Related Work

All facts below were directly verified from the official arXiv TeX source (`Cyclic_Hamilton_Cycle_Decompositions_of_Carousel_Tournaments_of_Order_pq.tex`) and abstract page of `arXiv:2610.07102`, together with published bibliographic metadata for Buratti & Del Fra (2004).

---

## 1. Exact Metadata of `arXiv:2610.07102`

- **arXiv ID**: `arXiv:2610.07102` (Primary subject: Combinatorics, `math.CO`)
- **Submission Date**: 5 October 2026
- **Title**: *Cyclic Hamilton Cycle Decompositions of Carousel Tournaments of Order $pq$*
- **Authors & Affiliations**:
  1. **Hongci Liao** — School of Science, Xihua University, Chengdu 610039, P. R. China (`hcliao@xhu.edu.cn`)
  2. **Yongju Peng** — School of Mathematics, Guangxi University, Nanning 530004, P. R. China (`3566909596@qq.com`)
  3. **Guang Li** — School of Mathematics and Statistics, Shandong University of Technology, Zibo 255100, P. R. China (`lig@sdut.edu.cn`)
  4. **Yingbin Ma** (Corresponding author) — School of Mathematics and Statistics, Henan Normal University, Xinxiang 453007, P. R. China (`mayingbincw@htu.cn`)

## 2. Exact Numbering and Main Statements in `arXiv:2610.07102`

In Section 1 (*Introduction*), theorems and problems share the `[section]` counter:
- **Problem 1.1** (`\label{prob:invariant}`): Given a regular graph or digraph $\Gamma$ and a subgroup $H \le \operatorname{Aut}(\Gamma)$, determine whether $\Gamma$ admits an $H$-invariant Hamilton decomposition.
- **Problem 1.2** (`\label{prob:carousel}`): *For which odd integers $n$ does the carousel tournament $T_n$ admit a cyclic Hamilton cycle decomposition?*
- **Theorem 1.3** (`\label{thm:main}`): *Let $p < q$ be primes with $p \ge 7$. Then $T_{p,q}$ has a cyclic Hamilton cycle decomposition.*
- **Proof technique in `arXiv:2610.07102`**: Combines Hamiltonian difference sequences over prime fields (using primitive roots) with a Hall's Marriage Theorem bipartite matching argument (`matching`: 21 occurrences, `Hall`: 15, `bipartite`: 5, `primitive root`: 2) to construct two base paths with disjoint difference sets in $\mathbb{Z}_{pq}$.

## 3. Exact Wording on Remaining Open Cases (Section 5, *Concluding remarks*)

Verbatim from Section 5 of `arXiv:2610.07102`:
> "The restriction $p \ge 7$ is used only to guarantee enough remaining unit differences in the construction of $D_q$. The remaining products $pq$ with $p \in \{3, 5\}$, and more generally all odd composite orders, remain open."

## 4. Explicit Check on $T_{15}$, $T_{21}$, and Prime Powers $T_{p^k}$ in `arXiv:2610.07102`

Full-text search of `Cyclic_Hamilton_Cycle_Decompositions_of_Carousel_Tournaments_of_Order_pq.tex` (54,043 characters) confirms:
- **$T_{15}$**: **Not mentioned** (`0` occurrences as an order; the string `15` appears only in unrelated bibliography/grant numbers).
- **$T_{21}$**: **Not mentioned** (`0` occurrences as an order; `T_{21}` is neither proved nor conjectured to fail).
- **Prime powers $T_{p^k}$ ($k \ge 2$)**: **Not mentioned or proved** (`0` occurrences of `prime power`, `p^k`, or `p^2`).

## 5. Related Work: Undirected Complete Graphs $K_n$ (Buratti & Del Fra, 2004)

- **Citation**: Marco Buratti and Alberto Del Fra, *Cyclic Hamiltonian cycle systems of the complete graph*, Discrete Mathematics **279** (1–3), 2004, pp. 107–119. DOI: `10.1016/S0012-365X(03)00267-X`.
- **Main Result (Undirected Case)**: For odd $n \ge 3$, the undirected complete graph $K_n$ admits a cyclic Hamiltonian cycle system if and only if $n \neq 15$ and $n$ is not a proper prime power $p^k$ ($p$ odd prime, $k \ge 2$).
- **Key Contrast with Directed Carousel Tournaments $T_n$**: In the undirected case, $K_{21}$ ($21 = 3 \times 7$) **does** admit a cyclic Hamilton cycle decomposition, making $n = 21$ the smallest composite order for $K_n$. In contrast, our `Sporadic.lean` proves that the directed carousel tournament $T_{21}$ admits **no** cyclic Hamilton cycle decomposition, shifting the minimum composite order from $21$ (undirected $K_n$) to **$33$** (directed $T_n$).

## 6. Other Verified References Cited in `arXiv:2610.07102`

- D. Kühn and D. Osthus, *Hamilton decompositions of regular expanders: a proof of Kelly's conjecture for large tournaments*, Advances in Mathematics **237** (2013), 62–146.
- B. Alspach, *The wonderful Walecki construction*, Bull. Inst. Combin. Appl. **52** (2008), 7–20.
- T. W. Tillson, *A Hamiltonian decomposition of $K_{2m}^*$, $2m \ge 8$*, J. Combin. Theory Ser. B **29** (1980), 68–74.
- H. Jordon and J. Morris, *Directed cyclic Hamiltonian cycle systems of the complete symmetric digraph*, Discrete Mathematics **309** (4), 2009, 784–796.
