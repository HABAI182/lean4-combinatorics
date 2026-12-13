# Journal Submission Cover Letter Draft (DO NOT SEND AUTOMATICALLY)

> **Target Journal**: *Journal of Combinatorial Designs* (Wiley)
> **Quick-Swap Alternatives**:
> - *Graphs and Combinatorics* (Springer): replace `"Journal of Combinatorial Designs"` below with `"Graphs and Combinatorics"`.
> - *Discrete Mathematics* (Elsevier): replace `"Journal of Combinatorial Designs"` below with `"Discrete Mathematics"`.

---

Dear Editors of the *Journal of Combinatorial Designs*,
<!-- Quick swap: Dear Editors of *Graphs and Combinatorics*, / Dear Editors of *Discrete Mathematics*, -->

Please consider our manuscript titled
> *Cyclic Hamilton Cycle Decompositions of Carousel Tournaments: Prime Powers, Small Exceptions, and the Families $T_{3q}$ and $T_{5q}$*

for publication in the *Journal of Combinatorial Designs*.

### Summary of Contributions

For an odd integer $n \ge 3$, the carousel tournament $T_n = \mathrm{Cay}(\mathbb{Z}_n, \{1, \dots, (n-1)/2\})$ is the directed analogue of the complete graph $K_n$ among regular tournaments. While Buratti and Del Fra (*Discrete Math.* 279, 2004) completely characterized cyclic Hamiltonian cycle systems of undirected $K_n$ (showing existence for all odd $n \ge 3$ except $n = 15$ and proper prime powers, so that $n = 21$ is the smallest composite order), the directed problem for $T_n$ was recently highlighted by Liao, Peng, Li, and Ma (arXiv:2610.07102, 2026), who proved existence for odd semiprimes $pq$ with $7 \le p < q$ and left $p \in \{3, 5\}$ and general odd composites open.

In this paper, we establish four self-contained theorems (independent of any unrefereed preprint):
1. **Non-existence** for all odd prime powers $T_{p^k}$ ($k \ge 2$) and the sporadic orders $T_{15}$ and $T_{21}$; in particular, $T_{21}$ separates directed carousel tournaments from undirected $K_n$.
2. **Complete characterization for $T_{3q}$** ($q$ odd prime): existence holds if and only if $q \ge 11$.
3. **Complete characterization for $T_{5q}$** ($q$ odd prime): existence holds if and only if $q \ge 7$.
4. **Exact minimum composite order**: $n = 33$ is the smallest odd composite order admitting a cyclic Hamilton cycle decomposition.

Combining these results with Liao et al. (2026) yields a complete classification for all odd semiprimes $n = pq$: $T_{pq}$ admits a cyclic Hamilton cycle decomposition if and only if $p \neq q$ and $pq \notin \{15, 21\}$.

Every proof in the manuscript is completely elementary and hand-verifiable without primitive roots or computer case searches. In addition, all four self-contained theorems have been independently formalized and kernel-verified in Lean 4 (`v4.36.0` + Mathlib4) with zero `sorry`, zero `native_decide`, and only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`); the full code is archived at https://github.com/HABAI182/lean4-combinatorics (Zenodo DOI: `[DOI_PLACEHOLDER_AFTER_ZENODO]`).

### Declarations & AI-Assistance Compliance Statement

- **Originality**: This manuscript is original, has not been published previously, and is not under consideration for publication elsewhere.
- **Conflicts of Interest**: The author declares no competing financial or personal interests.
- **Use of AI-Assisted Technologies**: In accordance with Wiley / Springer / Elsevier editorial guidelines on generative AI, the author transparently discloses that large language model tools (Claude and Gemini) were used during exploratory computational search for block-orbit patterns and during drafting/debugging of the companion Lean 4 formalization. All mathematical proofs, literature verifications, and manuscript prose were independently reviewed and verified by the author, who takes full responsibility for the integrity and accuracy of the work; moreover, all formal results are independently checked by the Lean 4 proof kernel.

Thank you very much for your time and consideration.

Sincerely,

Bailian He
Zhejiang University, Hangzhou, P. R. China
Email: `[YOUR_EMAIL]`
