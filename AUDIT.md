# Formal Verification Audit Report (`AutoMath.OpenDiscovery`)

This document records the kernel-level build and axiom audit for the **100% self-contained** Lean 4 formalization of cyclic Hamilton cycle decompositions of composite carousel tournaments $T_n$, including all odd prime powers and all odd semiprimes.

## 1. Toolchain & Environment

- **Lean Toolchain**: `leanprover/lean4:v4.36.0`
- **Mathlib4**: `v4.36.0` (commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
- **Audit Date**: 2026-12-13

## 2. Module Inventory, Line Counts, Hashes & Forbidden-Token Scan

Scanned for `\b(sorry|admit|axiom|unsafe|implemented_by|extern|native_decide|partial|sorryAx)\b` across all seven Lean files in `AutoMath/OpenDiscovery/`:

| File | Lines | Forbidden Tokens | SHA-256 |
| --- | ---: | ---: | --- |
| `AutoMath/OpenDiscovery/Statement.lean` | 70 | 0 | `fd0e453cd38142dd6cdba4f89cf23fe6a8ef77103b08cc1dfa9e413d00d0ff03` |
| `AutoMath/OpenDiscovery/Solution.lean` | 151 | 0 | `44d6d64bea401d538717aafa53b7e6adb739da2d2b7ffcdc37d8461a667e5c7c` |
| `AutoMath/OpenDiscovery/Sporadic.lean` | 423 | 0 | `b03406590992ad697e30a12df9fda3a9af8a183303400d421ce76a4121f63943` |
| `AutoMath/OpenDiscovery/Constructive.lean` | 785 | 0 | `6af403edbb7bed28d5534750e810ad60632470ce2793e1b16cf8b50cecfb8caf` |
| `AutoMath/OpenDiscovery/Constructive5.lean` | 422 | 0 | `1ad96543cdd3cb1bce898157e1fc68ee008b36bc87debffeb648c6fabe63fe32` |
| `AutoMath/OpenDiscovery/ConstructivePQ.lean` | 1,032 | 0 | `1792e2973d7beb08c60d16af8ac3546f9a785bb89c060d1fb4ee888c8bfbf9c8` |
| `AutoMath/OpenDiscovery/Main.lean` | 161 | 0 | `3c9d7da47be91bbb012057769e0b120f84a6a01cbfcffbff38c89a77c2fec721` |
| **Total** | **3,044** | **0** | — |

## 3. Full Build Result

Command:

```bash
lake build AutoMath.OpenDiscovery.Main
```

Result:

```text
Build completed successfully (2649 jobs).
```

- **Errors**: `0`
- **Code / linter warnings**: `0` (Lean `v4.36.0` emits only informational advisories about Mathlib4's experimental `module` system on files importing Mathlib directly; `Statement.lean` is kept unmodified to preserve its frozen SHA-256 contract).

## 4. Axiom Audit (`#print axioms`)

All eleven top-level public theorems were checked with `lake env lean` on a BOM-free UTF-8 audit script importing `AutoMath.OpenDiscovery.Main`:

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

**Verdict**: PASS — all 11 top-level theorems depend exclusively on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, zero `native_decide`, and zero custom axioms.
