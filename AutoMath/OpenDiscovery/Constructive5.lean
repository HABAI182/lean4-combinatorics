import AutoMath.OpenDiscovery.Constructive

/-!
# Cyclic Hamilton decompositions of the carousel tournaments `T_{5q}`

For a prime `q = 2k + 1 ≥ 7` the arc lengths `a ∈ [1, 5k + 2]` with `gcd (a, 5q) > 1` are the
multiples `5, 10, …, 5k` of `5` and the two multiples `q, 2q` of `q`. We cover them by two blocks
(see `Constructive.lean` for the block-orbit construction and `exists_decomp_of_blocks`).

## The large block (size `q`)

In the coordinates `x` with residue `5x` (mod `q`) we use the same closed walk on `[0, 2k]` as for
`T_{3q}` (`ThreeQ.T3`). Its steps are `+1, …, +k` (realised by `5, 10, …, 5k`), `-1, …, -(k-1)`
(the step `-v` is realised by the representative of `-5v` in `[1, q - 1]`, which is never a
multiple of `5`), and `+1`, `+k` once more (realised by `q + 5` and by `k - 2` or
`3k - 1 = k - 2 + q`). The two choices for the last arc change the total arc length by `q`, so
exactly one of them makes the total prime to `5`.

## The small block (size `5`)

In the coordinate `y` with residue `q y` (mod `5`) the arc lengths are `3k + 4, q, q + 10, 2q - 5,
2q` for `y = 0, …, 4`; they are congruent to `4q, q, q, 2q, 2q` modulo `5`, so the projected
dynamics is `y ↦ y + (4, 1, 1, 2, 2)_y`, the `5`-cycle `0 → 4 → 1 → 2 → 3 → 0`. The total arc
length is `15 (k + 1)`, whose greatest common divisor with `5q` is `5`.

## Main result

* `exists_cyclic_ham_decomp_five_mul` — `T_{5q}` has a cyclic Hamilton decomposition for every
  prime `q ≥ 7`.
-/

namespace AutoMath.OpenDiscovery

open Finset

namespace FiveQ

open ThreeQ (T3 T3_iterate_ret T3_orbit T3_iterate_le)

/-! ### The large block: arithmetic in coordinates `x ↦ 5x` -/

/-- The arc length realising the step `-v` of the large block: the representative of `-5v`
modulo `q = 2k + 1` in `[1, q - 1]`. -/
def negArc5 (k v : ℕ) : ℕ :=
  if 5 * v < 2 * k + 1 then 2 * k + 1 - 5 * v
  else if 5 * v < 2 * (2 * k + 1) then 2 * (2 * k + 1) - 5 * v
  else 3 * (2 * k + 1) - 5 * v

/-- The arc length used at coordinate `x` by the large block; `e` selects the representative
`k - 2` (`false`) or `3k - 1` (`true`) of the second step `+k`. -/
def G5 (k : ℕ) (e : Bool) (x : ℕ) : ℕ :=
  if x ≤ k then
    if 2 * x < k then 5 * (k - 2 * x)
    else if x = (k + 1) / 2 then cond e (3 * k - 1) (k - 2)
    else negArc5 k (2 * x - (k + 1))
  else if 2 * x ≤ 3 * k then 5 * (3 * k + 1 - 2 * x)
  else if x < 2 * k then negArc5 k (2 * x - 3 * k)
  else 2 * k + 6

/-- The arc lengths of the small block, at the coordinate `y` of the residue `q y` modulo `5`. -/
def sArc (k y : ℕ) : ℕ :=
  if y = 0 then 3 * k + 4 else if y = 1 then 2 * k + 1 else if y = 2 then 2 * k + 11
  else if y = 3 then 4 * k - 3 else 4 * k + 2

variable {k : ℕ}

theorem G5_congr (hk : 3 ≤ k) (e : Bool) {x : ℕ} (hx : x ≤ 2 * k) :
    ∃ c : ℤ, (G5 k e x : ℤ) + 5 * x = 5 * (T3 k x : ℤ) + (2 * k + 1) * c := by
  cases e
  · simp only [G5, T3, negArc5, Bool.cond_false]
    split_ifs <;>
      first
      | exact ⟨0, by omega⟩ | exact ⟨1, by omega⟩ | exact ⟨2, by omega⟩
      | exact ⟨3, by omega⟩ | exact ⟨-2, by omega⟩ | exact ⟨6, by omega⟩
  · simp only [G5, T3, negArc5, Bool.cond_true]
    split_ifs <;>
      first
      | exact ⟨0, by omega⟩ | exact ⟨1, by omega⟩ | exact ⟨2, by omega⟩
      | exact ⟨3, by omega⟩ | exact ⟨-1, by omega⟩ | exact ⟨6, by omega⟩

theorem G5_mem (hk : 3 ≤ k) (e : Bool) {x : ℕ} (hx : x ≤ 2 * k) :
    1 ≤ G5 k e x ∧ G5 k e x ≤ 5 * k + 2 := by
  cases e
  · simp only [G5, negArc5, Bool.cond_false]
    split_ifs <;> omega
  · simp only [G5, negArc5, Bool.cond_true]
    split_ifs <;> omega

set_option maxHeartbeats 4000000 in
-- `split_ifs` produces about 50 arithmetic cases for each value of `e`
theorem G5_ne_sArc (hk : 3 ≤ k) (h5 : (2 * k + 1) % 5 ≠ 0) (e : Bool) {x : ℕ}
    (_hx : x ≤ 2 * k) (y : ℕ) : G5 k e x ≠ sArc k y := by
  cases e
  · simp only [G5, negArc5, sArc, Bool.cond_false]
    split_ifs <;> omega
  · simp only [G5, negArc5, sArc, Bool.cond_true]
    split_ifs <;> omega

set_option maxHeartbeats 8000000 in
-- `split_ifs` produces about 100 arithmetic cases for each value of `e`
theorem G5_inj (hk : 3 ≤ k) (h5 : (2 * k + 1) % 5 ≠ 0) (e : Bool) {x y : ℕ} (hx : x ≤ 2 * k)
    (hy : y ≤ 2 * k) (h : G5 k e x = G5 k e y) : x = y := by
  cases e
  · simp only [G5, negArc5, Bool.cond_false] at h
    split_ifs at h <;> omega
  · simp only [G5, negArc5, Bool.cond_true] at h
    split_ifs at h <;> omega

theorem G5_hit (e : Bool) {j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    ∃ x ≤ 2 * k, G5 k e x = 5 * j := by
  refine ⟨if (k - j) % 2 = 0 then (k - j) / 2 else (3 * k + 1 - j) / 2, ?_, ?_⟩
  · split_ifs <;> omega
  · unfold G5
    split_ifs <;> omega

theorem G5_flip (hk : 3 ≤ k) (x : ℕ) :
    G5 k true x = G5 k false x + if x = (k + 1) / 2 then 2 * k + 1 else 0 := by
  simp only [G5, Bool.cond_true, Bool.cond_false]
  split_ifs <;> omega

theorem sum_G5_flip (hk : 3 ≤ k) :
    ∑ x ∈ range (2 * k + 1), G5 k true x =
      ∑ x ∈ range (2 * k + 1), G5 k false x + (2 * k + 1) := by
  have h : ∀ x ∈ range (2 * k + 1),
      G5 k true x = G5 k false x + if x = (k + 1) / 2 then 2 * k + 1 else 0 :=
    fun x _ => G5_flip hk x
  rw [sum_congr rfl h, sum_add_distrib, sum_ite_eq']
  have hmem : (k + 1) / 2 ∈ range (2 * k + 1) := by
    rw [mem_range]
    omega
  simp [hmem]

/-! ### The small block: arithmetic in coordinates `y ↦ q y` -/

/-- The steps of the small block in units of `q` (modulo `5`), at the coordinate `y`. -/
def U (y : ℕ) : ℕ := if y = 0 then 4 else if y ≤ 2 then 1 else 2

/-- The projected dynamics of the small block in the coordinate `y`. -/
def tauU (y : ZMod 5) : ZMod 5 := y + (U y.val : ZMod 5)

theorem tauU_cycle : (∀ y : ZMod 5, ∃ t < 5, tauU^[t] 0 = y) ∧ tauU^[5] 0 = 0 := by
  decide

theorem sArc_zero : sArc k 0 = 3 * k + 4 := rfl

theorem sArc_one : sArc k 1 = 2 * k + 1 := rfl

theorem sArc_two : sArc k 2 = 2 * k + 11 := rfl

theorem sArc_three : sArc k 3 = 4 * k - 3 := rfl

theorem sArc_four : sArc k 4 = 4 * k + 2 := rfl

theorem sArc_mem (hk : 3 ≤ k) (y : ℕ) : 1 ≤ sArc k y ∧ sArc k y ≤ 5 * k + 2 := by
  unfold sArc
  split_ifs <;> omega

theorem sArc_inj (hk : 3 ≤ k) (h5 : (2 * k + 1) % 5 ≠ 0) {y y' : ℕ} (hy : y < 5)
    (hy' : y' < 5) (h : sArc k y = sArc k y') : y = y' := by
  unfold sArc at h
  split_ifs at h <;> omega

theorem sArc_cast (hk : 1 ≤ k) {y : ℕ} (hy : y < 5) :
    ((sArc k y : ℕ) : ZMod 5) = ((2 * k + 1 : ℕ) : ZMod 5) * ((U y : ℕ) : ZMod 5) := by
  have h : sArc k y % 5 = (2 * k + 1) * U y % 5 := by
    unfold sArc U
    split_ifs <;> omega
  rw [← Nat.cast_mul, ← ZMod.natCast_mod (sArc k y), h, ZMod.natCast_mod]

theorem sum_sArc (hk : 1 ≤ k) : ∑ y ∈ range 5, sArc k y = 5 * (3 * (k + 1)) := by
  simp only [sum_range_succ, sum_range_zero, sArc_zero, sArc_one, sArc_two, sArc_three,
    sArc_four]
  omega

/-! ### The two blocks -/

variable (k)

/-- The coordinate `x` of the residue `r = 5x` modulo `2k + 1`. -/
def xr5 (r : ZMod (2 * k + 1)) : ℕ := (r * (5 : ZMod (2 * k + 1))⁻¹).val

/-- Arc lengths of the large block, indexed by residues modulo `q = 2k + 1`. -/
def qStep5 (e : Bool) (r : ZMod (2 * k + 1)) : ℕ := G5 k e (xr5 k r)

/-- The large block (size `q`) of `T_{5q}`. -/
def qBlock5 (e : Bool) : Block (5 * (2 * k + 1)) where
  d := 2 * k + 1
  dvd := dvd_mul_left _ _
  step := qStep5 k e

/-- The coordinate `y` of the residue `r = q y` modulo `5`. -/
def yr (r : ZMod 5) : ℕ := (r * ((2 * k + 1 : ℕ) : ZMod 5)⁻¹).val

/-- Arc lengths of the small block, indexed by residues modulo `5`. -/
def sStep (r : ZMod 5) : ℕ := sArc k (yr k r)

/-- The small block (size `5`) of `T_{5q}`. -/
def sBlock : Block (5 * (2 * k + 1)) where
  d := 5
  dvd := dvd_mul_right _ _
  step := sStep k

/-- The projected dynamics of the small block, on `ZMod 5`. -/
def stau (r : ZMod 5) : ZMod 5 := r + ((sStep k r : ℕ) : ZMod 5)

variable {k}

/-! #### The large block -/

theorem five_mul_inv (h5 : (2 * k + 1) % 5 ≠ 0) :
    (5 : ZMod (2 * k + 1)) * (5 : ZMod (2 * k + 1))⁻¹ = 1 := by
  have hc : Nat.Coprime 5 (2 * k + 1) :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_five).mpr (by omega)
  simpa using ZMod.coe_mul_inv_eq_one 5 hc

theorem five_mul_xr5 (h5 : (2 * k + 1) % 5 ≠ 0) (r : ZMod (2 * k + 1)) :
    5 * ((xr5 k r : ℕ) : ZMod (2 * k + 1)) = r := by
  rw [xr5, ZMod.natCast_zmod_val, mul_comm r, ← mul_assoc, five_mul_inv h5, one_mul]

theorem xr5_five_mul (h5 : (2 * k + 1) % 5 ≠ 0) {x : ℕ} (hx : x < 2 * k + 1) :
    xr5 k (5 * (x : ZMod (2 * k + 1))) = x := by
  rw [xr5, show 5 * (x : ZMod (2 * k + 1)) * 5⁻¹ = x * (5 * 5⁻¹) by ring, five_mul_inv h5,
    mul_one, ZMod.val_natCast_of_lt hx]

theorem xr5_lt (r : ZMod (2 * k + 1)) : xr5 k r < 2 * k + 1 := ZMod.val_lt _

theorem sum_qStep5 (h5 : (2 * k + 1) % 5 ≠ 0) (e : Bool) :
    ∑ r : ZMod (2 * k + 1), qStep5 k e r = ∑ x ∈ range (2 * k + 1), G5 k e x := by
  rw [← Fin.sum_univ_eq_sum_range]
  refine Fintype.sum_bijective (fun r => (⟨xr5 k r, xr5_lt r⟩ : Fin (2 * k + 1))) ?_ _ _
    fun _ => rfl
  rw [Fintype.bijective_iff_surjective_and_card]
  exact ⟨fun x => ⟨5 * ((x : ℕ) : ZMod (2 * k + 1)), Fin.ext (xr5_five_mul h5 x.2)⟩,
    by simp [ZMod.card]⟩

/-- The projected dynamics of the large block, on `ZMod (2k + 1)`. -/
def qtau5 (e : Bool) (r : ZMod (2 * k + 1)) : ZMod (2 * k + 1) :=
  r + ((qStep5 k e r : ℕ) : ZMod (2 * k + 1))

theorem qtau5_five_mul (hk : 3 ≤ k) (h5 : (2 * k + 1) % 5 ≠ 0) (e : Bool) {x : ℕ}
    (hx : x ≤ 2 * k) :
    qtau5 e (5 * (x : ZMod (2 * k + 1))) = 5 * ((T3 k x : ℕ) : ZMod (2 * k + 1)) := by
  obtain ⟨c, hc⟩ := G5_congr hk e hx
  have hq : ((2 * k + 1 : ℕ) : ZMod (2 * k + 1)) = 0 := ZMod.natCast_self _
  have h := congrArg (Int.cast : ℤ → ZMod (2 * k + 1)) hc
  push_cast at h hq
  rw [hq, zero_mul, add_zero] at h
  rw [qtau5, qStep5, xr5_five_mul h5 (x := x) (by omega), ← h]
  ring

theorem qtau5_iterate (hk : 3 ≤ k) (h5 : (2 * k + 1) % 5 ≠ 0) (e : Bool) (t : ℕ) :
    (qtau5 e)^[t] 0 = 5 * (((T3 k)^[t] 0 : ℕ) : ZMod (2 * k + 1)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      qtau5_five_mul hk h5 e (T3_iterate_le (by omega) t)]

theorem qBlock5_good (hk : 3 ≤ k) (h5 : (2 * k + 1) % 5 ≠ 0) (e : Bool)
    (hS : ¬ 5 ∣ ∑ x ∈ range (2 * k + 1), G5 k e x) : (qBlock5 k e).Good := by
  have hk1 : 1 ≤ k := by omega
  have hm : (5 * (2 * k + 1) - 1) / 2 = 5 * k + 2 := by omega
  have horb : ∀ r : ZMod (2 * k + 1), ∃ t < 2 * k + 1, (qtau5 e)^[t] 0 = r := by
    intro r
    obtain ⟨t, ht, hxt⟩ := T3_orbit hk1 (Nat.le_of_lt_succ (xr5_lt r))
    exact ⟨t, ht, by rw [qtau5_iterate hk h5 e, hxt, five_mul_xr5 h5]⟩
  have hret : (qtau5 (k := k) e)^[2 * k + 1] 0 = 0 := by
    rw [qtau5_iterate hk h5 e, T3_iterate_ret hk1]
    simp
  have hdvd : 2 * k + 1 ∣ ∑ r : ZMod (2 * k + 1), qStep5 k e r :=
    Block.dvd_sum_of (B := qBlock5 k e) horb hret
  have hgcd : Nat.gcd (∑ r : ZMod (2 * k + 1), qStep5 k e r) (5 * (2 * k + 1)) = 2 * k + 1 := by
    rw [sum_qStep5 h5] at hdvd ⊢
    have hc5 : Nat.Coprime 5 (2 * k + 1) :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_five).mpr (by omega)
    have hS5 : Nat.Coprime (∑ x ∈ range (2 * k + 1), G5 k e x) 5 :=
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).mpr hS).symm
    rw [Nat.Coprime.gcd_mul _ hc5, hS5.gcd_eq_one, Nat.gcd_eq_right hdvd, one_mul]
  have hinj : Function.Injective (qStep5 k e) := by
    intro r r' h
    have hx := G5_inj hk h5 e (Nat.le_of_lt_succ (xr5_lt r)) (Nat.le_of_lt_succ (xr5_lt r')) h
    have e1 := five_mul_xr5 h5 r
    have e2 := five_mul_xr5 h5 r'
    rw [hx] at e1
    exact e1.symm.trans e2
  refine ⟨fun r => ?_, hinj, horb, hret, hgcd⟩
  rw [hm, Finset.mem_Icc]
  exact G5_mem hk e (Nat.le_of_lt_succ (xr5_lt r))

/-! #### The small block -/

theorem cq_mul_inv (h5 : (2 * k + 1) % 5 ≠ 0) :
    ((2 * k + 1 : ℕ) : ZMod 5) * ((2 * k + 1 : ℕ) : ZMod 5)⁻¹ = 1 :=
  ZMod.coe_mul_inv_eq_one _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).mpr (by omega)).symm

theorem cq_mul_yr (h5 : (2 * k + 1) % 5 ≠ 0) (r : ZMod 5) :
    ((2 * k + 1 : ℕ) : ZMod 5) * ((yr k r : ℕ) : ZMod 5) = r := by
  rw [yr, ZMod.natCast_zmod_val, mul_comm r, ← mul_assoc, cq_mul_inv h5, one_mul]

theorem yr_cq_mul (h5 : (2 * k + 1) % 5 ≠ 0) {y : ℕ} (hy : y < 5) :
    yr k (((2 * k + 1 : ℕ) : ZMod 5) * (y : ZMod 5)) = y := by
  rw [yr, show ((2 * k + 1 : ℕ) : ZMod 5) * (y : ZMod 5) * ((2 * k + 1 : ℕ) : ZMod 5)⁻¹ =
    (y : ZMod 5) * (((2 * k + 1 : ℕ) : ZMod 5) * ((2 * k + 1 : ℕ) : ZMod 5)⁻¹) by ring,
    cq_mul_inv h5, mul_one, ZMod.val_natCast_of_lt hy]

theorem yr_lt (r : ZMod 5) : yr k r < 5 := ZMod.val_lt _

theorem sStep_cq_mul (h5 : (2 * k + 1) % 5 ≠ 0) {y : ℕ} (hy : y < 5) :
    sStep k (((2 * k + 1 : ℕ) : ZMod 5) * (y : ZMod 5)) = sArc k y := by
  unfold sStep
  rw [yr_cq_mul h5 hy]

theorem stau_cq_mul (hk : 1 ≤ k) (h5 : (2 * k + 1) % 5 ≠ 0) (y : ZMod 5) :
    stau k (((2 * k + 1 : ℕ) : ZMod 5) * y) = ((2 * k + 1 : ℕ) : ZMod 5) * tauU y := by
  have hy := sStep_cq_mul (k := k) h5 (ZMod.val_lt y)
  rw [ZMod.natCast_zmod_val] at hy
  rw [stau, hy, sArc_cast hk (ZMod.val_lt y), tauU]
  ring

theorem stau_iterate (hk : 1 ≤ k) (h5 : (2 * k + 1) % 5 ≠ 0) (t : ℕ) :
    (stau k)^[t] 0 = ((2 * k + 1 : ℕ) : ZMod 5) * tauU^[t] 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, stau_cq_mul hk h5]

theorem sum_sStep (h5 : (2 * k + 1) % 5 ≠ 0) :
    ∑ r : ZMod 5, sStep k r = ∑ y ∈ range 5, sArc k y := by
  rw [← Fin.sum_univ_eq_sum_range]
  refine Fintype.sum_bijective (fun r => (⟨yr k r, yr_lt r⟩ : Fin 5)) ?_ _ _ fun _ => rfl
  rw [Fintype.bijective_iff_surjective_and_card]
  exact ⟨fun y => ⟨((2 * k + 1 : ℕ) : ZMod 5) * ((y : ℕ) : ZMod 5), Fin.ext (yr_cq_mul h5 y.2)⟩,
    by simp [ZMod.card]⟩

theorem sBlock_good (hk : 3 ≤ k) (h5 : (2 * k + 1) % 5 ≠ 0) (hq : (2 * k + 1).Prime) :
    (sBlock k).Good := by
  have hk1 : 1 ≤ k := by omega
  have hm : (5 * (2 * k + 1) - 1) / 2 = 5 * k + 2 := by omega
  have horb : ∀ r : ZMod 5, ∃ t < 5, (stau k)^[t] 0 = r := by
    intro r
    obtain ⟨t, ht, hty⟩ := tauU_cycle.1 ((yr k r : ℕ) : ZMod 5)
    exact ⟨t, ht, by rw [stau_iterate hk1 h5, hty, cq_mul_yr h5]⟩
  have hret : (stau k)^[5] 0 = 0 := by
    rw [stau_iterate hk1 h5, tauU_cycle.2, mul_zero]
  have hgcd : Nat.gcd (∑ r : ZMod 5, sStep k r) (5 * (2 * k + 1)) = 5 := by
    rw [sum_sStep h5, sum_sArc hk1, Nat.gcd_mul_left]
    have hns : ¬ 2 * k + 1 ∣ 3 * (k + 1) := fun h => by
      rcases (Nat.Prime.dvd_mul hq).mp h with h | h
      · have := Nat.le_of_dvd (by omega) h
        omega
      · have := Nat.le_of_dvd (by omega) h
        omega
    rw [((Nat.Prime.coprime_iff_not_dvd hq).mpr hns).symm.gcd_eq_one, mul_one]
  have hinj : Function.Injective (sStep k) := by
    intro r r' h
    have hy := sArc_inj hk h5 (yr_lt r) (yr_lt r') h
    have e1 := cq_mul_yr h5 r
    have e2 := cq_mul_yr h5 r'
    rw [hy] at e1
    exact e1.symm.trans e2
  refine ⟨fun r => ?_, hinj, horb, hret, hgcd⟩
  rw [hm, Finset.mem_Icc]
  exact sArc_mem hk (yr k r)

end FiveQ

open FiveQ in
/-- **Main constructive theorem.** For every prime `q ≥ 7` the carousel tournament `T_{5q}` has
a cyclic Hamilton cycle decomposition. -/
theorem exists_cyclic_ham_decomp_five_mul :
    ∀ q : ℕ, q.Prime → 7 ≤ q →
      ∃ F : Set (Equiv.Perm (ZMod (5 * q))), IsCyclicHamDecomp (5 * q) F := by
  intro q hq hq7
  obtain ⟨k, rfl⟩ := hq.odd_of_ne_two (by omega)
  have hk : 3 ≤ k := by omega
  have h5 : (2 * k + 1) % 5 ≠ 0 := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hq).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  obtain ⟨e, he⟩ : ∃ e : Bool, ¬ 5 ∣ ∑ x ∈ range (2 * k + 1), G5 k e x := by
    by_cases h : 5 ∣ ∑ x ∈ range (2 * k + 1), G5 k false x
    · refine ⟨true, fun h' => ?_⟩
      have := sum_G5_flip hk
      omega
    · exact ⟨false, h⟩
  have : NeZero (5 * (2 * k + 1)) := ⟨by omega⟩
  refine exists_decomp_of_blocks (fun i : Bool => cond i (qBlock5 k e) (sBlock k))
    (fun i => by cases i; exacts [sBlock_good hk h5 hq, qBlock5_good hk h5 e he]) ?_ ?_
  · intro a ha hcop
    rw [Finset.mem_Icc, show (5 * (2 * k + 1) - 1) / 2 = 5 * k + 2 by omega] at ha
    by_cases h5a : 5 ∣ a
    · obtain ⟨j, rfl⟩ := h5a
      obtain ⟨x, hx, hGx⟩ := G5_hit (k := k) e (j := j) (by omega) (by omega)
      refine ⟨true, (5 * ((x : ℕ) : ZMod (2 * k + 1)) : ZMod (2 * k + 1)), ?_⟩
      change G5 k e (xr5 k _) = _
      rw [xr5_five_mul h5 (x := x) (by omega), hGx]
    · have hqa : 2 * k + 1 ∣ a := by
        by_contra hqa
        exact hcop (Nat.Coprime.mul_right
          ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).mpr h5a).symm
          ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqa).symm)
      obtain ⟨c, rfl⟩ := hqa
      rcases c with _ | _ | _ | c
      · omega
      · refine ⟨false, (((2 * k + 1 : ℕ) : ZMod 5) * ((1 : ℕ) : ZMod 5) : ZMod 5), ?_⟩
        change sStep k _ = _
        rw [sStep_cq_mul h5 (y := 1) (by omega), sArc_one]
        ring
      · refine ⟨false, (((2 * k + 1 : ℕ) : ZMod 5) * ((4 : ℕ) : ZMod 5) : ZMod 5), ?_⟩
        change sStep k _ = _
        rw [sStep_cq_mul h5 (y := 4) (by omega), sArc_four]
        ring
      · have := Nat.mul_le_mul_left (2 * k + 1) (show 3 ≤ c + 1 + 1 + 1 by omega)
        omega
  · rintro (_ | _) (_ | _) r r' h
    · rfl
    · exact absurd (h.symm : G5 k e (xr5 k r') = sArc k (yr k r))
        (G5_ne_sArc hk h5 e (Nat.le_of_lt_succ (xr5_lt r')) _)
    · exact absurd (h : G5 k e (xr5 k r) = sArc k (yr k r'))
        (G5_ne_sArc hk h5 e (Nat.le_of_lt_succ (xr5_lt r)) _)
    · rfl

end AutoMath.OpenDiscovery
