# Cyclic Hamilton Cycle Decompositions of Carousel Tournaments (Lean 4 Formalization)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25159877.svg)](https://doi.org/10.5281/zenodo.25159877)
[![Lean 4](https://img.shields.io/badge/Lean-v4.36.0-informational.svg)](https://lean-lang.org/)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)

**100% self-contained**, kernel-verified Lean 4 (`v4.36.0` + Mathlib4) formalization and companion manuscript ([`paper/main.tex`](paper/main.tex)) completely classifying cyclic Hamilton cycle decompositions of **carousel tournaments** $T_n = \mathrm{Cay}(\mathbb{Z}_n, \{1, 2, \dots, (n-1)/2\})$ for **all odd prime powers** and **all odd semiprimes** $n = pq$, without relying on primitive roots, matching theory, or any unrefereed external preprint.

Every theorem compiles with **zero `sorry`**, **zero `native_decide`**, **zero custom axioms**, **zero code/linter warnings**, and depends exclusively on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). See [`AUDIT.md`](AUDIT.md) for the complete verification log.

---

## Main Mathematical Results (100% Self-Contained in Lean 4)

| Theorem | Lean 4 Declaration | Statement |
| --- | --- | --- |
| **Complete Odd Semiprime Classification** | `cyclic_ham_decomp_semiprime_iff` | For any odd primes $p, q$, $T_{pq}$ admits a cyclic Hamilton cycle decomposition $\iff p \neq q \wedge pq \neq 15 \wedge pq \neq 21$. |
| **Odd Prime Powers** | `target_proof` | For every odd prime $p$ and $k \ge 2$, $T_{p^k}$ admits **no** cyclic Hamilton cycle decomposition. |
| **Sporadic Exceptions** | `no_cyclic_ham_decomp_15`, `no_cyclic_ham_decomp_21` | Neither $T_{15}$ nor $T_{21}$ admits a cyclic Hamilton cycle decomposition. ($T_{21}$ separates directed $T_n$ from undirected $K_{21}$, which Buratti & Del Fra 2004 proved *does* admit one.) |
| **Boundary Families** | `cyclic_ham_decomp_three_mul_iff`, `cyclic_ham_decomp_five_mul_iff` | $T_{3q}$ exists $\iff q \ge 11$; $T_{5q}$ exists $\iff q \ge 7$. |
| **Unified $7 \le p < q$** | `exists_cyclic_ham_decomp_prime_mul` | Elementary, primitive-root-free double zig-zag construction proving existence for all primes $7 \le p < q$. |
| **Exact Minimum Composite Order** | `min_composite_order_33`, `exists_cyclic_ham_decomp_33` | Every odd composite $n \ge 3$ with a cyclic Hamilton cycle decomposition satisfies $n \ge 33$, and $T_{33}$ exists—shifting the minimum composite order from $21$ (undirected $K_n$) to **$33$**. |

> **Relation to prior work**: Liao, Peng, Li, and Ma ([arXiv:2610.07102](https://arxiv.org/abs/2610.07102), 5 October 2026) proved existence for primes $7 \le p < q$ using primitive roots and Hall's bipartite matching theorem and left $p \in \{3, 5\}$ and general odd composites open. Our double zig-zag construction closes $p \in \{3, 5\}$, isolates the prime-power and $T_{15}, T_{21}$ obstructions, and independently provides a short, elementary, primitive-root-free proof of all $7 \le p < q$ inside Lean 4.

---

## Module Architecture (`AutoMath.OpenDiscovery`)

| File | Lines | Key Declarations |
| --- | ---: | --- |
| [`AutoMath/OpenDiscovery/Statement.lean`](AutoMath/OpenDiscovery/Statement.lean) | 70 | `IsArc`, `IsHamCycle`, `IsCyclicHamDecomp`, `TargetProp`, `hypotheses_nonvacuous` |
| [`AutoMath/OpenDiscovery/Solution.lean`](AutoMath/OpenDiscovery/Solution.lean) | 151 | `target_proof` ($T_{p^k}$ non-existence), `not_all_odd_orders` |
| [`AutoMath/OpenDiscovery/Sporadic.lean`](AutoMath/OpenDiscovery/Sporadic.lean) | 423 | `no_cyclic_ham_decomp_15`, `no_cyclic_ham_decomp_21` |
| [`AutoMath/OpenDiscovery/Constructive.lean`](AutoMath/OpenDiscovery/Constructive.lean) | 785 | `Block`, `Block.block_orbit_lemma`, `exists_decomp_of_blocks`, `ThreeQ.T3`, `exists_cyclic_ham_decomp_three_mul`, `exists_cyclic_ham_decomp_33`, `exists_cyclic_ham_decomp_35` |
| [`AutoMath/OpenDiscovery/Constructive5.lean`](AutoMath/OpenDiscovery/Constructive5.lean) | 422 | `FiveQ.G5`, `FiveQ.sArc`, `exists_cyclic_ham_decomp_five_mul` |
| [`AutoMath/OpenDiscovery/ConstructivePQ.lean`](AutoMath/OpenDiscovery/ConstructivePQ.lean) | 1,032 | `PrimePQ.GL`, `PrimePQ.GS`, `exists_cyclic_ham_decomp_prime_mul` ($7 \le p < q$) |
| [`AutoMath/OpenDiscovery/Main.lean`](AutoMath/OpenDiscovery/Main.lean) | 161 | `cyclic_ham_decomp_three_mul_iff`, `cyclic_ham_decomp_five_mul_iff`, `cyclic_ham_decomp_semiprime_iff`, `min_composite_order_33` |
| **Total** | **3,044** | All 11 top-level theorems audited with `#print axioms` |

### Companion Manuscript & Verification Artifacts

- [`paper/main.tex`](paper/main.tex) — Self-contained combinatorics manuscript with clean, hand-verifiable proofs matching all seven Lean 4 modules 1-to-1.
- [`paper/verify_formulas.py`](paper/verify_formulas.py) — Independent Python verifier checking all constructive formulas in `paper/main.tex` across all $T_{3q}$ ($11 \le q < 500$), $T_{5q}$ ($7 \le q < 500$), and $T_{pq}$ ($7 \le p < q < 150$).
- [`paper/lit_check.md`](paper/lit_check.md) — Direct fact-check against the TeX source of `arXiv:2610.07102` and Buratti & Del Fra (2004).
- [`AUDIT.md`](AUDIT.md) — Exact toolchain versions, SHA-256 hashes, forbidden-token scan, and raw `#print axioms` output.

---

## Reproducible Verification

```bash
# 1. Fetch precompiled Mathlib4 cache (Lean v4.36.0)
lake exe cache get

# 2. Build all carousel tournament modules
lake build AutoMath.OpenDiscovery.Main

# 3. Verify axiom dependencies of all 11 top-level theorems
lake env lean --stdin <<'EOF'
import AutoMath.OpenDiscovery.Main
#print axioms AutoMath.OpenDiscovery.hypotheses_nonvacuous
#print axioms AutoMath.OpenDiscovery.target_proof
#print axioms AutoMath.OpenDiscovery.no_cyclic_ham_decomp_15
#print axioms AutoMath.OpenDiscovery.no_cyclic_ham_decomp_21
#print axioms AutoMath.OpenDiscovery.exists_cyclic_ham_decomp_three_mul
#print axioms AutoMath.OpenDiscovery.exists_cyclic_ham_decomp_five_mul
#print axioms AutoMath.OpenDiscovery.exists_cyclic_ham_decomp_prime_mul
#print axioms AutoMath.OpenDiscovery.cyclic_ham_decomp_three_mul_iff
#print axioms AutoMath.OpenDiscovery.cyclic_ham_decomp_five_mul_iff
#print axioms AutoMath.OpenDiscovery.cyclic_ham_decomp_semiprime_iff
#print axioms AutoMath.OpenDiscovery.min_composite_order_33
EOF
```

Expected `#print axioms` output (verbatim from [`AUDIT.md`](AUDIT.md)):

```text
'AutoMath.OpenDiscovery.hypotheses_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound]
'AutoMath.OpenDiscovery.target_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
'AutoMath.OpenDiscovery.no_cyclic_ham_decomp_15' depends on axioms: [propext, Classical.choice, Quot.sound]
'AutoMath.OpenDiscovery.no_cyclic_ham_decomp_21' depends on axioms: [propext, Classical.choice, Quot.sound]
'AutoMath.OpenDiscovery.exists_cyclic_ham_decomp_three_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'AutoMath.OpenDiscovery.exists_cyclic_ham_decomp_five_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'AutoMath.OpenDiscovery.exists_cyclic_ham_decomp_prime_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'AutoMath.OpenDiscovery.cyclic_ham_decomp_three_mul_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'AutoMath.OpenDiscovery.cyclic_ham_decomp_five_mul_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'AutoMath.OpenDiscovery.cyclic_ham_decomp_semiprime_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'AutoMath.OpenDiscovery.min_composite_order_33' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## Methodology & AI-Assistance Note

Exploratory computational search (block-orbit pattern discovery) and Lean 4 proof formalization in this repository were developed using LLM-assisted workflows (Claude and Gemini) orchestrated around deterministic specification contracts. All mathematical proofs were independently reviewed and rewritten for pen-and-paper verification in [`paper/main.tex`](paper/main.tex), and every formal statement and proof is independently type-checked by the Lean 4 proof kernel with zero `sorry`, zero `native_decide`, and no non-standard axioms.

---

## Other Classical Combinatorics Modules in This Repository

This repository also contains standalone Lean 4 formalizations of classical extremal combinatorics and graph theory theorems:

| Module | Theorem | Reference | Source |
| --- | --- | --- | --- |
| `AutoMath.BollobasTwoFamilies` | **Bollobás's Two Families Theorem (1965)** | B. Bollobás, *Acta Math. Acad. Sci. Hungar.* **16** (1965), 447–452 ([doi:10.1007/BF01904851](https://doi.org/10.1007/BF01904851)) | [Statement](AutoMath/BollobasTwoFamilies/Statement.lean) · [Solution](AutoMath/BollobasTwoFamilies/Solution.lean) |
| `AutoMath.OreDirac` | **Ore's Theorem (1960)** & **Dirac's Theorem (1952)** | Ø. Ore, *Amer. Math. Monthly* **67** (1960), 55; G. A. Dirac, *Proc. LMS* **2** (1952), 69–81 | [Statement](AutoMath/OreDirac/Statement.lean) · [Solution](AutoMath/OreDirac/Solution.lean) |

---

## Citation

If you use this formalization or the results in [`paper/main.tex`](paper/main.tex), please cite using [`CITATION.cff`](CITATION.cff):
- **Version `v1.0.0` DOI**: [`10.5281/zenodo.25159877`](https://doi.org/10.5281/zenodo.25159877)
- **Concept DOI (all versions)**: [`10.5281/zenodo.25159876`](https://doi.org/10.5281/zenodo.25159876)

## License

Released under the [MIT License](LICENSE).
