import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Ore's Theorem (1960) & Dirac's Theorem (1952) — Frozen Specification

States Ore's Theorem on Hamiltonian graphs in Lean 4 (Mathlib4), together with a non-vacuity
witness on a non-complete graph (`cycleGraph 4`, where non-adjacent vertices have degree sum `4 ≥ 4`).
-/

namespace AutoMath.OreDirac

/--
Ore's Theorem (1960):
Let `G` be a simple graph on a finite vertex type `V` with `3 ≤ Fintype.card V`.
If `G.degree u + G.degree v ≥ Fintype.card V` for every pair of distinct non-adjacent
vertices `u, v`, then `G` is Hamiltonian.
-/
def TargetProp : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    3 ≤ Fintype.card V →
    (∀ u v : V, u ≠ v → ¬ G.Adj u v → Fintype.card V ≤ G.degree u + G.degree v) →
    G.IsHamiltonian

/--
Non-vacuity witness: `SimpleGraph.cycleGraph 4` is a non-complete graph on `4 ≥ 3` vertices
satisfying Ore's degree-sum condition (every vertex has degree `2`, so `2 + 2 = 4 ≥ 4`).
-/
theorem hypotheses_nonvacuous :
    ∃ (G : SimpleGraph (Fin 4)) (_ : DecidableRel G.Adj),
      3 ≤ Fintype.card (Fin 4) ∧
      (∃ u v : Fin 4, u ≠ v ∧ ¬ G.Adj u v) ∧
      (∀ u v : Fin 4, u ≠ v → ¬ G.Adj u v → Fintype.card (Fin 4) ≤ G.degree u + G.degree v) := by
  refine ⟨SimpleGraph.cycleGraph 4, inferInstance, by decide, ?_, ?_⟩
  · refine ⟨0, 2, by decide, ?_⟩
    decide
  · decide

end AutoMath.OreDirac
