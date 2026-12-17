# Cyclic Hamilton Cycle Decompositions of Carousel Tournaments (Lean 4)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25159876.svg)](https://doi.org/10.5281/zenodo.25159876)
[![Lean 4](https://img.shields.io/badge/Lean-v4.36.0-blue)](https://lean-lang.org/)
[![Mathlib4](https://img.shields.io/badge/Mathlib4-v4.36.0-blue)](https://github.com/leanprover-community/mathlib4)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)

Complete, self-contained **Lean 4** formalization and companion research paper (`paper/main.pdf`) resolving Problem 1.2 of Liao, Peng, Li, and Ma (`arXiv:2610.07102`, 2026): the complete classification of cyclic Hamilton cycle decompositions of carousel tournaments $T_n$ for **all odd orders $n \ge 3$**.

- **Release**: `v2.0.3` (Zenodo Concept DOI: [10.5281/zenodo.25159876](https://doi.org/10.5281/zenodo.25159876))
- **Author**: Bailian He, Zhejiang University (`hebailian@zju.edu.cn`)
- **Repository**: <https://github.com/HABAI182/lean4-combinatorics>

---

## Main Theorem

For any odd integer $n \ge 3$, let $T_n = \mathrm{Cay}(\mathbb{Z}_n, \{1, 2, \dots, (n-1)/2\})$ be the regular carousel tournament on $\mathbb{Z}_n$.

> **Theorem (`AutoMath.OpenDiscovery.AllOdd.cyclic_ham_decomp_odd_iff`).**
> For every odd integer $n \ge 3$, $T_n$ admits a cyclic Hamilton cycle decomposition if and only if $n$ is not a proper prime power ($p^k$ with $p$ prime and $k \ge 2$) and $n \notin \{15, 21\}$:
> ```lean
> theorem AutoMath.OpenDiscovery.AllOdd.cyclic_ham_decomp_odd_iff
>     (n : ℕ) (hodd : Odd n) (hn : 3 ≤ n) :
>     (∃ F, IsCyclicHamDecomp n F) ↔
>       (¬ ∃ p k, p.Prime ∧ 2 ≤ k ∧ n = p ^ k) ∧ n ≠ 15 ∧ n ≠ 21
> ```

Compared with Buratti & Del Fra (*Discrete Math.* 279, 2004) for undirected $K_n$ and Jordon & Morris (*Discrete Math.* 309, 2009) for the complete symmetric digraph $K_n^*$ on odd orders, the carousel tournament orientation introduces exactly one additional exception, $n = 21$, raising the smallest composite order from $21$ to $33$.

---

## Repository Layout & Codebase Size

| Component | Modules | Lines of Lean | Role |
|---|---:|---:|---|
| `AutoMath/OpenDiscovery/AllOdd/` | 33 | 12,128 | Core odd-order classification: six-template $M$-block for arbitrary odd $P \ge 11$, single-step prime-power introduction engine & invariant persistence, $W(q;P)$ bridges, $9q$ base ($q \ge 23$), $p^a q^b$ hole-closing, $O(M\log M)$ kernel seed checker (`SeedCheck.lean`), 30 non-square-free finite certificates up to $n = 5929$, global induction (`Dispatch.lean`), and top-level theorem (`AllOdd.lean`). |
| `AutoMath/OpenDiscovery/SquareFree/` | 9 | 6,104 | Reused zig-zag templates, $\mathcal{W}_3$ walk, uniform copies, square-free base certificates (8 tables up to $n = 273$), and square-free induction. |
| `AutoMath/OpenDiscovery/` (root dependencies) | 4 | 1,429 | Problem definition (`Statement.lean`), prime-power non-existence (`Solution.lean`), $T_{15}/T_{21}$ non-existence (`Sporadic.lean`), and block-orbit assembly / $T_{3q}$ (`Constructive.lean`). |
| **Transitive import closure of `AllOdd.lean`** | **46** | **19,661** | **Complete dependency closure of `cyclic_ham_decomp_odd_iff`.** |
| Standalone `v1.0.0` semiprime modules (`Constructive5`, `ConstructivePQ`, `Main`) | 3 | 1,615 | Preserved standalone semiprime classification (`v1.0.0` compatibility). |
| **Full Lean source tree** | **49** | **21,276** | All `.lean` files under `AutoMath/OpenDiscovery/`. |
| `paper/` | — | — | Companion manuscript (`main.tex`, `refs.bib`, `main.bbl`, `main.pdf`, 26 pages). |

---

## Reproduction & Kernel Verification

Requires [elan](https://github.com/leanprover/elan) (which automatically installs Lean `v4.36.0` from `lean-toolchain`).

### 1. Fetch Mathlib cache and build the main theorem
```bash
lake exe cache get
lake build AutoMath.OpenDiscovery.AllOdd.AllOdd
```

### 2. Verify kernel axioms independently
```bash
lake env lean --stdin <<'EOF'
import AutoMath.OpenDiscovery.AllOdd.AllOdd
#print axioms AutoMath.OpenDiscovery.AllOdd.cyclic_ham_decomp_odd_iff
EOF
```
Expected output:
```text
'AutoMath.OpenDiscovery.AllOdd.cyclic_ham_decomp_odd_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Kernel Integrity
- **Zero `sorry`**, **zero `admit`**, **zero `native_decide`**, **no code-level `unsafe`/`partial`**, and **zero custom `axiom` declarations** across the entire repository.
- All 30 non-square-free finite seed tables (up to $n = 5929$) are verified strictly inside the Lean 4 kernel via an $O(M \log M)$ fuel-bounded merge sort and $O(H + M)$ coverage scan (`SeedCheck.lean`, evaluated with `decide +kernel`), without trusting an external code generator.

---

## Companion Paper

The companion research manuscript is included in [`paper/main.pdf`](paper/main.pdf) (LaTeX sources in [`paper/main.tex`](paper/main.tex) and [`paper/refs.bib`](paper/refs.bib)).

## Methodology & Disclosure

Large language model tools (Claude and Gemini) were used during exploratory computational search for block-orbit patterns and to assist with Lean 4 formalization and proof engineering. All mathematical arguments, bibliographic checks, and manuscript exposition were independently reviewed and verified by the author, and the complete classification theorem is independently verified by the Lean 4 kernel using only standard foundational axioms.

## License

MIT License. See [LICENSE](LICENSE).
