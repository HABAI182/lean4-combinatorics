# Draft Email to Corresponding Authors of `arXiv:2610.07102` (DO NOT SEND AUTOMATICALLY)

- **To**: Yingbin Ma (`mayingbincw@htu.cn`)
- **Cc**: Hongci Liao (`hcliao@xhu.edu.cn`)
- **From**: Bailian He (`hebailian@zju.edu.cn`)
- **Subject**: Complete odd semiprime classification for cyclic Hamilton cycle decompositions of carousel tournaments ($T_{p^k}, T_{15}, T_{21}, T_{3q}, T_{5q}, T_{pq}$) with Lean 4 formalization

---

Dear Professor Ma and Professor Liao,

I read with great interest your recent preprint *Cyclic Hamilton Cycle Decompositions of Carousel Tournaments of Order $pq$* (arXiv:2610.07102, October 2026), in which you establish existence for primes $7 \le p < q$ via primitive roots and Hall's bipartite matching theorem and note in Section 5 that the remaining semiprime families $p \in \{3, 5\}$ remain open.

I am writing to share a complementary manuscript and end-to-end machine-checked Lean 4 formalization that resolves the remaining odd semiprime cases, establishes the prime-power and sporadic obstructions, and gives a unified elementary proof for all odd semiprimes:

1. **Non-existence for odd prime powers and small exceptions**: $T_{p^k}$ ($p$ odd prime, $k \ge 2$), $T_{15}$, and $T_{21}$ admit no cyclic Hamilton cycle decomposition. In particular, $T_{21}$ separates directed carousel tournaments from undirected complete graphs $K_n$ (where Buratti and Del Fra proved $K_{21}$ admits a cyclic decomposition), raising the minimum composite order from $21$ to $33$.
2. **Complete classification for all odd semiprimes**: For any odd primes $p$ and $q$, $T_{pq}$ admits a cyclic Hamilton cycle decomposition if and only if $p \neq q$ and $pq \notin \{15, 21\}$.
3. **Unified primitive-root-free construction**: Beyond closing $T_{3q}$ ($q \ge 11$) and $T_{5q}$ ($q \ge 7$), applying our closed zig-zag walk $T_3$ symmetrically to both factors $p$ and $q$ yields a short, completely elementary, primitive-root-free proof for all $7 \le p < q$ as well.

All results are formally verified end-to-end in Lean 4 (`v4.36.0` + Mathlib4) with zero `sorry`, zero `native_decide`, and only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

- GitHub repository: https://github.com/HABAI182/lean4-combinatorics
- Zenodo archive DOI (`v1.0.0`): https://doi.org/10.5281/zenodo.25159877 (concept DOI: https://doi.org/10.5281/zenodo.25159876)

Before posting our preprint to arXiv, I wanted to check politely whether you or your collaborators already have overlapping work in progress on the $p \in \{3, 5\}$ families or the $T_{21}$ / prime-power obstructions, and to welcome any feedback on how we cite and relate to your paper.

Thank you very much for your time and for introducing this very nice problem.

Best regards,

Bailian He
Zhejiang University
hebailian@zju.edu.cn
