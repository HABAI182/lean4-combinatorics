import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# Carousel tournaments of prime-power order have no cyclic Hamilton decomposition

For odd `n`, the carousel tournament `T_n` is the Cayley tournament on `ZMod n` with connection
set `{1, 2, …, (n - 1) / 2}`: there is an arc from `x` to `y` exactly when `(y - x).val` lies in
`[1, (n - 1) / 2]`. A Hamilton cycle is encoded by its successor permutation `σ` (a single cycle
moving every vertex, each step an arc). A cyclic Hamilton cycle decomposition is a set `F` of
Hamilton cycles such that every arc lies on exactly one member of `F`, and `F` is closed under
conjugation by the translation `x ↦ x + 1`.

`TargetProp` states that `T_{p^k}` has no cyclic Hamilton cycle decomposition when `p` is an odd
prime and `k ≥ 2`.

`hypotheses_nonvacuous` shows that the hypotheses of `TargetProp` are satisfiable
(`p = 3`, `k = 2`) and that the notion of a cyclic Hamilton cycle decomposition is itself
satisfiable (`n = 3`), so the negative statement is not an artefact of an empty definition.
-/

namespace AutoMath.OpenDiscovery

/-- The arcs of the carousel tournament `T_n`: from `x` to `y` when `y - x` is one of
`1, …, (n - 1) / 2`. -/
def IsArc (n : ℕ) (x y : ZMod n) : Prop :=
  (y - x).val ∈ Finset.Icc 1 ((n - 1) / 2)

/-- `σ` is (the successor map of) a Hamilton cycle of `T_n`. -/
def IsHamCycle (n : ℕ) (σ : Equiv.Perm (ZMod n)) : Prop :=
  σ.IsCycle ∧ (∀ x, σ x ≠ x) ∧ ∀ x, IsArc n x (σ x)

/-- `F` is a Hamilton cycle decomposition of `T_n` that is invariant under translation by `1`. -/
def IsCyclicHamDecomp (n : ℕ) (F : Set (Equiv.Perm (ZMod n))) : Prop :=
  (∀ σ ∈ F, IsHamCycle n σ) ∧
  (∀ x y, IsArc n x y → ∃! σ, σ ∈ F ∧ σ x = y) ∧
  (∀ σ ∈ F, Equiv.addRight (1 : ZMod n) * σ * (Equiv.addRight (1 : ZMod n))⁻¹ ∈ F)

/-- For every odd prime `p` and every `k ≥ 2`, the carousel tournament `T_{p^k}` has no cyclic
Hamilton cycle decomposition. -/
def TargetProp : Prop :=
  ∀ p k : ℕ, p.Prime → p ≠ 2 → 2 ≤ k →
    ¬ ∃ F : Set (Equiv.Perm (ZMod (p ^ k))), IsCyclicHamDecomp (p ^ k) F

/-- Non-vacuity: the hypotheses of `TargetProp` hold for `p = 3`, `k = 2`, and the carousel
tournament `T_3` does have a cyclic Hamilton cycle decomposition, namely `{x ↦ x + 1}`. -/
theorem hypotheses_nonvacuous :
    (Nat.Prime 3 ∧ (3 : ℕ) ≠ 2 ∧ 2 ≤ 2) ∧
      ∃ F : Set (Equiv.Perm (ZMod 3)), IsCyclicHamDecomp 3 F := by
  refine ⟨⟨Nat.prime_three, by decide, le_rfl⟩, {Equiv.addRight 1}, ?_, ?_, ?_⟩
  · rintro σ rfl
    refine ⟨⟨0, by decide, ?_⟩, by decide, ?_⟩
    · intro y _
      revert y
      decide
    · intro x
      unfold IsArc
      revert x
      decide
  · intro x y hxy
    refine ⟨Equiv.addRight 1, ⟨rfl, ?_⟩, fun τ hτ => hτ.1⟩
    unfold IsArc at hxy
    revert x y
    decide
  · rintro σ rfl
    rw [mul_inv_cancel_right]
    exact Set.mem_singleton _

end AutoMath.OpenDiscovery
