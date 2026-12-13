# Cyclic Hamilton Cycle Decompositions of Carousel Tournaments (Lean 4 Formalization)

[![DOI](https://img.shields.io/badge/Zenodo%20DOI-%5BDOI__PLACEHOLDER__AFTER__ZENODO%5D-blue.svg)](https://doi.org/[DOI_PLACEHOLDER_AFTER_ZENODO])
[![Lean 4](https://img.shields.io/badge/Lean-v4.36.0-informational.svg)](https://lean-lang.org/)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)

Machine-checked Lean 4 (`v4.36.0` + Mathlib4) formalization and companion manuscript ([`paper/main.tex`](paper/main.tex)) resolving the existence of cyclic Hamilton cycle decompositions of composite **carousel tournaments** $T_n = \mathrm{Cay}(\mathbb{Z}_n, \{1, 2, \dots, (n-1)/2\})$ for all odd prime powers $T_{p^k}$ ($k \ge 2$), the sporadic exceptions $T_{15}$ and $T_{21}$, and the infinite semiprime families $T_{3q}$ and $T_{5q}$.

Every theorem builds with **zero `sorry`**, **zero `native_decide`**, **zero custom axioms**, and depends exclusively on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). See [`AUDIT.md`](AUDIT.md) for the complete verification log.

---

## Main Mathematical Results

### Self-Contained Theorems (Kernel-Verified in Lean 4)

1. **Odd prime powers (`Solution.lean`, `target_proof`)**: For every odd prime $p$ and integer $k \ge 2$, the carousel tournament $T_{p^k}$ admits **no** cyclic Hamilton cycle decomposition.
2. **Sporadic small exceptions (`Sporadic.lean`, `no_cyclic_ham_decomp_15`, `no_cyclic_ham_decomp_21`)**: Neither $T_{15}$ nor $T_{21}$ admits a cyclic Hamilton cycle decomposition.
   - *Contrast with undirected complete graphs*: Buratti and Del Fra (2004) proved that the undirected complete graph $K_n$ ($n \ge 3$ odd) admits a cyclic Hamiltonian cycle system if and only if $n \neq 15$ and $n$ is not a proper prime power. In particular, $K_{21}$ **exists**, whereas directed $T_{21}$ **fails**—making $n = 21$ the exact point of divergence between the undirected and carousel-tournament theories.
3. **Complete characterization for $T_{3q}$ (`Main.lean`, `cyclic_ham_decomp_three_mul_iff`)**: For every odd prime $q$,
   $$T_{3q} \text{ admits a cyclic Hamilton cycle decomposition} \iff q \ge 11.$$
4. **Complete characterization for $T_{5q}$ (`Main.lean`, `cyclic_ham_decomp_five_mul_iff`)**: For every odd prime $q$,
   $$T_{5q} \text{ admits a cyclic Hamilton cycle decomposition} \iff q \ge 7.$$
5. **Exact minimum composite order (`Main.lean`, `min_composite_order_33`, paired with `Constructive.lean`, `exists_cyclic_ham_decomp_33`)**: Every odd composite integer $n \ge 3$ for which $T_n$ admits a cyclic Hamilton cycle decomposition satisfies $n \ge 33$, and $T_{33}$ does admit one. Thus **$n = 33$** is the smallest composite order (shifting the threshold from $21$ in the undirected case).

### Corollary (Complete Classification for All Odd Semiprimes)

Combining Theorems 1–4 above with Theorem 1.3 of Liao, Peng, Li, and Ma ([arXiv:2610.07102](https://arxiv.org/abs/2610.07102), 5 October 2026), which establishes existence for all primes $7 \le p < q$, completely settles the cyclic Hamilton cycle decomposition problem for all odd semiprimes $n = pq$:

> For odd primes $p, q$, the carousel tournament $T_{pq}$ admits a cyclic Hamilton cycle decomposition **if and only if** $p \neq q$ and $pq \notin \{15, 21\}$.

---

## Module Architecture (`AutoMath.OpenDiscovery`)

| File | Lines | Key Declarations |
| --- | ---: | --- |
| [`AutoMath/OpenDiscovery/Statement.lean`](AutoMath/OpenDiscovery/Statement.lean) | 70 | `IsArc`, `IsHamCycle`, `IsCyclicHamDecomp`, `TargetProp`, `hypotheses_nonvacuous` |
| [`AutoMath/OpenDiscovery/Solution.lean`](AutoMath/OpenDiscovery/Solution.lean) | 151 | `target_proof` ($T_{p^k}$ non-existence for odd prime $p$, $k \ge 2$), `not_all_odd_orders` |
| [`AutoMath/OpenDiscovery/Sporadic.lean`](AutoMath/OpenDiscovery/Sporadic.lean) | 423 | `no_cyclic_ham_decomp_15`, `no_cyclic_ham_decomp_21` |
| [`AutoMath/OpenDiscovery/Constructive.lean`](AutoMath/OpenDiscovery/Constructive.lean) | 784 | `Block`, `Block.block_orbit_lemma`, `exists_decomp_of_blocks`, `ThreeQ.T3`, `exists_cyclic_ham_decomp_three_mul`, `exists_cyclic_ham_decomp_33`, `exists_cyclic_ham_decomp_35` |
| [`AutoMath/OpenDiscovery/Constructive5.lean`](AutoMath/OpenDiscovery/Constructive5.lean) | 422 | `FiveQ.G5`, `FiveQ.sArc`, `exists_cyclic_ham_decomp_five_mul` |
| [`AutoMath/OpenDiscovery/Main.lean`](AutoMath/OpenDiscovery/Main.lean) | 108 | `cyclic_ham_decomp_three_mul_iff`, `cyclic_ham_decomp_five_mul_iff`, `min_composite_order_33` |
| **Total** | **1,958** | All 9 top-level theorems audited with `#print axioms` |

### Companion Manuscript & Verification Artifacts

- [`paper/main.tex`](paper/main.tex) — Self-contained combinatorics manuscript with clean, hand-verifiable proofs matching the Lean 4 formalization 1-to-1.
- [`paper/verify_formulas.py`](paper/verify_formulas.py) — Independent Python verifier checking all constructive formulas in `paper/main.tex` for every prime $q < 500$ ($T_{3q}$ and $T_{5q}$).
- [`paper/lit_check.md`](paper/lit_check.md) — Direct fact-check against the TeX source of `arXiv:2610.07102` and Buratti & Del Fra (2004).
- [`AUDIT.md`](AUDIT.md) — Exact toolchain versions, SHA-256 hashes, forbidden-token scan, and raw `#print axioms` output.

---

## Reproducible Verification

```bash
# 1. Fetch precompiled Mathlib4 cache (Lean v4.36.0)
lake exe cache get

# 2. Build all carousel tournament modules
lake build AutoMath.OpenDiscovery.Main

# 3. Verify axiom dependencies of all 9 top-level theorems
lake env lean --stdin <<'EOF'
import AutoMath.OpenDiscovery.Main
#print axioms AutoMath.OpenDiscovery.hypotheses_nonvacuous
#print axioms AutoMath.OpenDiscovery.target_proof
#print axioms AutoMath.OpenDiscovery.no_cyclic_ham_decomp_15
#print axioms AutoMath.OpenDiscovery.no_cyclic_ham_decomp_21
#print axioms AutoMath.OpenDiscovery.exists_cyclic_ham_decomp_three_mul
#print axioms AutoMath.OpenDiscovery.exists_cyclic_ham_decomp_five_mul
#print axioms AutoMath.OpenDiscovery.cyclic_ham_decomp_three_mul_iff
#print axioms AutoMath.OpenDiscovery.cyclic_ham_decomp_five_mul_iff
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
'AutoMath.OpenDiscovery.cyclic_ham_decomp_three_mul_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'AutoMath.OpenDiscovery.cyclic_ham_decomp_five_mul_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'AutoMath.OpenDiscovery.min_composite_order_33' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## Methodology & AI-Assistance Note

Exploratory computational search (block-orbit pattern discovery) and Lean 4 proof formalization in this repository were developed using LLM-assisted workflows (Claude and Gemini) orchestrated around deterministic specification contracts. All mathematical proofs were independently reviewed and rewritten for human verification in [`paper/main.tex`](paper/main.tex), and every formal statement and proof is independently type-checked by the Lean 4 kernel with zero `sorry`, zero `native_decide`, and no non-standard axioms.

---

## Other Classical Combinatorics Modules in This Repository

This repository also contains standalone Lean 4 formalizations of classical extremal combinatorics and graph theory theorems:

| Module | Theorem | Reference | Source |
| --- | --- | --- | --- |
| `AutoMath.BollobasTwoFamilies` | **Bollobás's Two Families Theorem (1965)** | B. Bollobás, *Acta Math. Acad. Sci. Hungar.* **16** (1965), 447–452 ([doi:10.1007/BF01904851](https://doi.org/10.1007/BF01904851)) | [Statement](AutoMath/BollobasTwoFamilies/Statement.lean) · [Solution](AutoMath/BollobasTwoFamilies/Solution.lean) |
| `AutoMath.OreDirac` | **Ore's Theorem (1960)** & **Dirac's Theorem (1952)** | Ø. Ore, *Amer. Math. Monthly* **67** (1960), 55; G. A. Dirac, *Proc. LMS* **2** (1952), 69–81 | [Statement](AutoMath/OreDirac/Statement.lean) · [Solution](AutoMath/OreDirac/Solution.lean) |

---

## Citation

If you use this formalization or the results in [`paper/main.tex`](paper/main.tex), please cite using [`CITATION.cff`](CITATION.cff) (Zenodo DOI: `[DOI_PLACEHOLDER_AFTER_ZENODO]`).

## License

Released under the [MIT License](LICENSE).
