import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Bollobás's Two Families Theorem (1965) — Frozen Specification

States Bollobás's Two Families Theorem in its weighted (LYM-type) form over rational numbers,
together with a non-vacuity witness achieving exact equality.
-/

namespace AutoMath.BollobasTwoFamilies

/--
Bollobás's Two Families Theorem (1965):
Let `(A i, B i)` for `i ∈ s` be a finite family of pairs of finite sets such that
`A i` and `B i` are disjoint for every `i ∈ s`, while `A i` and `B j` intersect
for every distinct `i, j ∈ s`. Then
  `∑ i ∈ s, 1 / (|A i| + |B i|).choose |A i| ≤ 1`.
-/
def TargetProp : Prop :=
  ∀ {α ι : Type} [DecidableEq α] [DecidableEq ι] (s : Finset ι)
    (A B : ι → Finset α),
    (∀ i ∈ s, Disjoint (A i) (B i)) →
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ Disjoint (A i) (B j)) →
    ∑ i ∈ s, (1 : ℚ) / ((((A i).card + (B i).card).choose (A i).card : ℕ) : ℚ) ≤ 1

/--
Non-vacuity witness (tight equality case `a = 1, b = 1`, `m = 2`):
`A 0 = {0}, B 0 = {1}` and `A 1 = {1}, B 1 = {0}` satisfy all hypotheses
and achieve exact equality `1/2 + 1/2 = 1`.
-/
theorem hypotheses_nonvacuous :
    ∃ (s : Finset ℕ) (A B : ℕ → Finset ℕ),
      s.card = 2 ∧
      (∀ i ∈ s, Disjoint (A i) (B i)) ∧
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ Disjoint (A i) (B j)) := by
  refine ⟨{0, 1}, fun i => {i}, fun i => {1 - i}, by decide, ?_, ?_⟩
  · decide
  · decide

end AutoMath.BollobasTwoFamilies
