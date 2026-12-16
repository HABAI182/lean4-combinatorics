import AutoMath.OpenDiscovery.SquareFree.Copies
import AutoMath.OpenDiscovery.SquareFree.T3General
import AutoMath.OpenDiscovery.SquareFree.MBlock

/-!
# The lift `INTRO(p)`

Let `m = 2k + 1 ≥ 5`, let `p = 2h + 1 ≥ 5` be a prime with `p ∤ m`, and let `D` be a
*decomposition* of `T_m`: good blocks with pairwise disjoint arc lengths covering every non-unit
of `[1, k]` (`Decomp`). The rows of `[1, k]` that lie in no block are *free*; they are prime to `m`.

`INTRO(p)` builds a decomposition of `T_{pm}` from three kinds of blocks:

* the forward and backward **copies** of every block of `D` (Lemma C, `Copies.lean`), except the
  two bad values `badFwdC`, `badBwdC`;
* the **big block** `G` of size `m`: the `T3` walk on `ZMod m`, conjugated by `λ = ±2u`
  (`T3General.lean`). Its move at the `T3` point `x` has residue `λ · mv k x`, of row `rowAt x`
  and orientation `oriAt x`; it is realised by the lift of that row and orientation selected by
  a function `cc` (`Lx`, `Gblk`);
* the **M-block** of size `p` (Theorem M, `MBlock.lean`) on a free row `v`.

The selection `cc` gives a used row the two bad lifts of its block, a free row its A-element
(the lift divisible by `p`) and one lift of the other orientation; the anchor row `u` (moves
`+k` twice) receives its A-element and one more lift of the same orientation, and the row
`u' = fold m (2u)` (moves `+1` twice, `-1` once) three lifts. Changing one selected lift changes
`Σ_G / m` by a number in `(0, p)`, so one of two selections satisfies `p ∤ Σ_G / m` (gcd fix).

## Main results

* `Decomp`, `Decomp.used`, `Decomp.IsFree`, `Decomp.exists_cyclicHamDecomp`.
* `Gblk_good` — the conjugated walk with an admissible selection is a good block.
* `exists_decomp_intro` — generic assembly of copies, `G` and an M-block.
* `exists_introDecomp` — **INTRO(p)** with the exact lift accounting: at most one lift of `u`,
  at most two lifts of `u'` and at most one lift of every other free row `y ≠ v`, besides the
  A-elements, are used.
-/

namespace AutoMath.OpenDiscovery.SquareFree

open Finset ThreeQ

/-! ### Decompositions -/

/-- A decomposition of `T_m`: good blocks with pairwise disjoint arc lengths covering every
non-unit arc length of `[1, (m - 1) / 2]`. -/
structure Decomp (m : ℕ) where
  /-- the index type of the blocks -/
  ι : Type
  /-- the blocks -/
  blk : ι → Block m
  good : ∀ i, (blk i).Good
  cov : ∀ a ∈ Icc 1 ((m - 1) / 2), ¬ Nat.Coprime a m → ∃ i r, (blk i).step r = a
  disj : ∀ i i' r r', (blk i).step r = (blk i').step r' → i = i'

namespace Decomp

variable {m : ℕ} (D : Decomp m)

/-- `y` is an arc length of some block of `D`. -/
def Uses (y : ℕ) : Prop := ∃ i r, (D.blk i).step r = y

/-- The arc lengths used by the blocks of `D`. -/
noncomputable def used : Finset ℕ := by
  classical
  exact (Icc 1 ((m - 1) / 2)).filter D.Uses

/-- A free row: a row of `[1, (m - 1) / 2]` used by no block. -/
def IsFree (y : ℕ) : Prop := 1 ≤ y ∧ y ≤ (m - 1) / 2 ∧ y ∉ D.used

open Classical in
/-- The bad forward value of the block containing `y`. -/
noncomputable def badF (p y : ℕ) : ℕ := if h : D.Uses y then badFwdC (D.blk h.choose) p else 0

open Classical in
/-- The bad backward value of the block containing `y`. -/
noncomputable def badB (p y : ℕ) : ℕ := if h : D.Uses y then badBwdC (D.blk h.choose) p else 1

variable {D}

theorem mem_used {y : ℕ} : y ∈ D.used ↔ D.Uses y := by
  classical
  simp only [used, mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  obtain ⟨i, r, rfl⟩ := h
  exact (D.good i).mem r

theorem isFree_iff {y : ℕ} : D.IsFree y ↔ 1 ≤ y ∧ y ≤ (m - 1) / 2 ∧ ¬ D.Uses y := by
  rw [IsFree, mem_used]

/-- Every free row is prime to `m`. -/
theorem IsFree.coprime {y : ℕ} (hy : D.IsFree y) : Nat.Coprime y m := by
  obtain ⟨h1, h2, h3⟩ := Decomp.isFree_iff.mp hy
  by_contra hc
  exact h3 (D.cov y (mem_Icc.mpr ⟨h1, h2⟩) hc)

theorem IsFree.not_uses {y : ℕ} (hy : D.IsFree y) : ¬ D.Uses y := (Decomp.isFree_iff.mp hy).2.2

theorem badF_eq {p : ℕ} (i : D.ι) (r : ZMod (D.blk i).d) :
    D.badF p ((D.blk i).step r) = badFwdC (D.blk i) p := by
  have h : D.Uses ((D.blk i).step r) := ⟨i, r, rfl⟩
  unfold badF
  split
  · next h' =>
    obtain ⟨r', hr'⟩ := h'.choose_spec
    rw [D.disj _ _ _ _ hr']
  · exact absurd h ‹_›

theorem badB_eq {p : ℕ} (i : D.ι) (r : ZMod (D.blk i).d) :
    D.badB p ((D.blk i).step r) = badBwdC (D.blk i) p := by
  have h : D.Uses ((D.blk i).step r) := ⟨i, r, rfl⟩
  unfold badB
  split
  · next h' =>
    obtain ⟨r', hr'⟩ := h'.choose_spec
    rw [D.disj _ _ _ _ hr']
  · exact absurd h ‹_›

/-- A decomposition yields a cyclic Hamilton decomposition (frozen assembly lemma). -/
theorem exists_cyclicHamDecomp (D : Decomp m) (_hm_odd : Odd m) (hm3 : 3 ≤ m) :
    ∃ F, IsCyclicHamDecomp m F := by
  have : NeZero m := ⟨by omega⟩
  exact exists_decomp_of_blocks D.blk D.good D.cov D.disj

end Decomp

/-! ### Lifts with an orientation -/

/-- The lift of the row `y` with orientation `o` (`true` = forward) and parameter `c`. -/
def liftO (m y : ℕ) (o : Bool) (c : ℕ) : ℕ := if o then fwdLift m y c else bwdLift m y c

/-- Admissible parameters: `c ≤ h`, and `c ≥ 1` for backward lifts. -/
def ValidC (p : ℕ) (o : Bool) (c : ℕ) : Prop := c ≤ (p - 1) / 2 ∧ (o = false → 1 ≤ c)

section LiftO

variable {m p y : ℕ}

theorem liftO_true (c : ℕ) : liftO m y true c = fwdLift m y c := rfl

theorem liftO_false (c : ℕ) : liftO m y false c = bwdLift m y c := rfl

theorem liftO_mem_lifts {o : Bool} {c : ℕ} (hc : ValidC p o c) : liftO m y o c ∈ lifts m p y := by
  cases o
  · exact mem_lifts.mpr (Or.inr ⟨c, hc.2 rfl, hc.1, rfl⟩)
  · exact mem_lifts.mpr (Or.inl ⟨c, hc.1, rfl⟩)

theorem exists_liftO_of_mem_lifts {z : ℕ} (hz : z ∈ lifts m p y) :
    ∃ o c, ValidC p o c ∧ liftO m y o c = z := by
  rcases mem_lifts.mp hz with ⟨c, hc, rfl⟩ | ⟨c, hc1, hc, rfl⟩
  · exact ⟨true, c, ⟨hc, fun h => absurd h (by decide)⟩, rfl⟩
  · exact ⟨false, c, ⟨hc, fun _ => hc1⟩, rfl⟩

theorem fold_liftO (hm : Odd m) (hy1 : 1 ≤ y) (hyk : y ≤ (m - 1) / 2) {o : Bool} {c : ℕ}
    (hc : o = false → 1 ≤ c) : fold m (liftO m y o c) = y := by
  cases o
  · exact fold_bwdLift hm hy1 hyk (hc rfl)
  · exact fold_fwdLift hm hyk c

theorem natCast_liftO (hm : Odd m) (hyk : y ≤ (m - 1) / 2) {o : Bool} {c : ℕ}
    (hc : o = false → 1 ≤ c) :
    ((liftO m y o c : ℕ) : ZMod m) = if o then (y : ZMod m) else -(y : ZMod m) := by
  have hm' := Nat.odd_iff.mp hm
  cases o
  · have h' := congrArg (Nat.cast : ℕ → ZMod m)
      (bwdLift_add (m := m) (y := y) (c := c) (by omega) (hc rfl))
    push_cast at h'
    rw [ZMod.natCast_self, mul_zero] at h'
    exact eq_neg_of_add_eq_zero_left h'
  · simp [liftO, fwdLift]

theorem liftO_inj (hm : Odd m) {y' : ℕ} (hy1 : 1 ≤ y) (hyk : y ≤ (m - 1) / 2) (hy1' : 1 ≤ y')
    (hyk' : y' ≤ (m - 1) / 2) {o o' : Bool} {c c' : ℕ} (hc : o = false → 1 ≤ c)
    (hc' : o' = false → 1 ≤ c') (h : liftO m y o c = liftO m y' o' c') :
    y = y' ∧ o = o' ∧ c = c' := by
  have hm' := Nat.odd_iff.mp hm
  cases o <;> cases o'
  · obtain ⟨h1, h2⟩ := bwdLift_inj hy1 (by omega) hy1' (by omega) (hc rfl) (hc' rfl) h
    exact ⟨h1, rfl, h2⟩
  · exact absurd h.symm (fwdLift_ne_bwdLift hm hyk' hy1 hyk (hc rfl))
  · exact absurd h (fwdLift_ne_bwdLift hm hyk hy1' hyk' (hc' rfl))
  · obtain ⟨h1, h2⟩ := fwdLift_inj (by omega) (by omega) h
    exact ⟨h1, rfl, h2⟩

theorem not_dvd_liftO (hm : Odd m) (hy1 : 1 ≤ y) (hyk : y ≤ (m - 1) / 2) {o : Bool} {c : ℕ}
    (hc : o = false → 1 ≤ c) : ¬ m ∣ liftO m y o c := by
  have hm' := Nat.odd_iff.mp hm
  cases o
  · exact not_dvd_bwdLift hy1 (by omega) (hc rfl)
  · exact not_dvd_fwdLift hy1 (by omega) c

end LiftO

/-! ### The A-element -/

section AElement

variable {m p y : ℕ}

/-- `c₀ = -y · m⁻¹ (mod p)`: the lift `y + c₀ m` is divisible by `p`. -/
def aC (m p y : ℕ) : ℕ := ((-(y : ZMod p)) * (m : ZMod p)⁻¹).val

/-- The orientation of the A-element of `y`. -/
def aOri (m p y : ℕ) : Bool := decide (aC m p y ≤ (p - 1) / 2)

/-- The parameter of the A-element of `y`. -/
def cA (m p y : ℕ) : ℕ := if aC m p y ≤ (p - 1) / 2 then aC m p y else p - aC m p y

theorem validC_cA (hp : p.Prime) (hp2 : p ≠ 2) : ValidC p (aOri m p y) (cA m p y) := by
  have hp' := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have : NeZero p := ⟨hp.ne_zero⟩
  have hlt : aC m p y < p := ZMod.val_lt _
  unfold ValidC aOri cA
  split_ifs with h
  · exact ⟨h, fun h' => absurd h' (by simp [h])⟩
  · exact ⟨by omega, fun _ => by omega⟩

/-- The A-element `liftO m y (aOri m p y) (cA m p y)` is divisible by `p`. -/
theorem dvd_aLift (hp : p.Prime) (hp2 : p ≠ 2) (hpm : ¬ p ∣ m) (hm : Odd m)
    (hyk : y ≤ (m - 1) / 2) : p ∣ liftO m y (aOri m p y) (cA m p y) := by
  have hm' := Nat.odd_iff.mp hm
  have hp' := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have : NeZero p := ⟨hp.ne_zero⟩
  have hcop : Nat.Coprime m p := ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpm).symm
  have hcz : ((y + aC m p y * m : ℕ) : ZMod p) = 0 := by
    push_cast
    rw [aC, ZMod.natCast_zmod_val, mul_assoc, mul_comm ((m : ZMod p)⁻¹),
      ZMod.coe_mul_inv_eq_one m hcop, mul_one, add_neg_cancel]
  rw [ZMod.natCast_eq_zero_iff] at hcz
  have hlt : aC m p y < p := ZMod.val_lt _
  unfold aOri cA
  by_cases hch : aC m p y ≤ (p - 1) / 2
  · simp only [hch, decide_true, ↓reduceIte]
    exact hcz
  · simp only [hch, decide_false, ↓reduceIte]
    rw [liftO_false]
    have hsum : bwdLift m y (p - aC m p y) + (y + aC m p y * m) = p * m := by
      rw [← Nat.add_assoc, bwdLift_add (by omega) (by omega), ← Nat.add_mul,
        Nat.sub_add_cancel hlt.le]
    exact (Nat.dvd_add_left hcz).mp (hsum ▸ dvd_mul_right p m)

/-- A lift divisible by `p` is the A-element. -/
theorem eq_aLift_of_dvd (hp : p.Prime) (hp2 : p ≠ 2) (hpm : ¬ p ∣ m) (hm : Odd m)
    (hy1 : 1 ≤ y) (hyk : y ≤ (m - 1) / 2) {o : Bool} {c : ℕ} (hc : ValidC p o c)
    (hd : p ∣ liftO m y o c) : o = aOri m p y ∧ c = cA m p y := by
  have h := dvd_lifts_unique hp hp2 hpm hm hy1 hyk (liftO_mem_lifts hc)
    (liftO_mem_lifts (validC_cA hp hp2)) hd (dvd_aLift hp hp2 hpm hm hyk)
  have := liftO_inj hm hy1 hyk hy1 hyk hc.2 (validC_cA hp hp2).2 h
  exact this.2

end AElement

/-! ### Rows and orientations of the conjugated walk -/

section Walk

variable {k : ℕ}

/-- The residue `λ · mv k x` of the move of the conjugated walk at the `T3` point `x`. -/
def res (k lam x : ℕ) : ZMod (2 * k + 1) :=
  (lam : ZMod (2 * k + 1)) * ((mv k x : ℤ) : ZMod (2 * k + 1))

/-- The row of the move at `x`. -/
def rowAt (k lam x : ℕ) : ℕ := fold (2 * k + 1) (res k lam x).val

/-- The orientation of the move at `x` (`true` = forward). -/
def oriAt (k lam x : ℕ) : Bool := decide ((res k lam x).val ≤ k)

theorem intCast_inj_of_lt {a b : ℤ} (h1 : -(2 * (k : ℤ) + 1) < b - a) (h2 : b - a < 2 * k + 1)
    (h : (a : ZMod (2 * k + 1)) = b) : a = b := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
  have := Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; push_cast; omega)
  omega

theorem isUnit_lam {lam : ℕ} (hlam : Nat.Coprime lam (2 * k + 1)) :
    IsUnit (lam : ZMod (2 * k + 1)) := (ZMod.isUnit_iff_coprime lam _).mpr hlam

theorem res_ne_zero (hk : 1 ≤ k) {lam : ℕ} (hlam : Nat.Coprime lam (2 * k + 1)) {x : ℕ}
    (hx : x ≤ 2 * k) : res k lam x ≠ 0 := by
  intro h
  have h0 := (isUnit_lam hlam).mul_right_eq_zero.mp h
  have h1 : ((mv k x : ℤ) : ZMod (2 * k + 1)) = ((0 : ℤ) : ZMod (2 * k + 1)) := by
    rw [h0, Int.cast_zero]
  have := mv_mem hk hx
  have := mv_ne_zero hk x
  have := intCast_inj_of_lt (by omega) (by omega) h1
  omega

variable {lam : ℕ}

theorem res_eq_iff (hk : 1 ≤ k) (hlam : Nat.Coprime lam (2 * k + 1)) {x x' : ℕ}
    (hx : x ≤ 2 * k) (hx' : x' ≤ 2 * k) : res k lam x = res k lam x' ↔ mv k x = mv k x' := by
  constructor
  · intro h
    have h' := (isUnit_lam hlam).mul_left_cancel h
    have := mv_mem hk hx
    have := mv_mem hk hx'
    exact intCast_inj_of_lt (by omega) (by omega) h'
  · intro h
    unfold res
    rw [h]

theorem res_eq_neg_iff (hk : 1 ≤ k) (hlam : Nat.Coprime lam (2 * k + 1)) {x x' : ℕ}
    (hx : x ≤ 2 * k) (hx' : x' ≤ 2 * k) :
    res k lam x = -res k lam x' ↔ mv k x = -mv k x' := by
  constructor
  · intro h
    have h1 : (lam : ZMod (2 * k + 1)) * ((mv k x : ℤ) : ZMod (2 * k + 1)) =
        (lam : ZMod (2 * k + 1)) * ((-mv k x' : ℤ) : ZMod (2 * k + 1)) := by
      change res k lam x = _
      rw [h, res]
      push_cast
      ring
    have h' := (isUnit_lam hlam).mul_left_cancel h1
    have := mv_mem hk hx
    have := mv_mem hk hx'
    exact intCast_inj_of_lt (by omega) (by omega) h'
  · intro h
    unfold res
    rw [h]
    push_cast
    ring

theorem natCast_fold_val (z : ZMod (2 * k + 1)) :
    ((fold (2 * k + 1) z.val : ℕ) : ZMod (2 * k + 1)) = if z.val ≤ k then z else -z := by
  have hz := ZMod.val_lt z
  unfold fold
  rw [Nat.mod_eq_of_lt hz]
  split_ifs with h
  · rw [min_eq_left (by omega), ZMod.natCast_zmod_val]
  · rw [min_eq_right (by omega), Nat.cast_sub hz.le, ZMod.natCast_self, ZMod.natCast_zmod_val,
      zero_sub]

theorem natCast_rowAt (x : ℕ) :
    ((rowAt k lam x : ℕ) : ZMod (2 * k + 1)) =
      if oriAt k lam x then res k lam x else -res k lam x := by
  rw [rowAt, natCast_fold_val]
  simp only [oriAt, decide_eq_true_eq]

theorem rowAt_mem (hk : 1 ≤ k) (hlam : Nat.Coprime lam (2 * k + 1)) {x : ℕ} (hx : x ≤ 2 * k) :
    1 ≤ rowAt k lam x ∧ rowAt k lam x ≤ (2 * k + 1 - 1) / 2 := by
  have h0 := res_ne_zero hk hlam hx
  refine ⟨one_le_fold (by omega) fun hd => h0 ?_, fold_le ⟨k, rfl⟩ _⟩
  rw [← ZMod.val_eq_zero]
  exact Nat.eq_zero_of_dvd_of_lt hd (ZMod.val_lt _)

theorem rowAt_eq_of_res_eq {x x' : ℕ} (h : res k lam x = res k lam x') :
    rowAt k lam x = rowAt k lam x' := by
  unfold rowAt
  rw [h]

theorem oriAt_eq_of_res_eq {x x' : ℕ} (h : res k lam x = res k lam x') :
    oriAt k lam x = oriAt k lam x' := by
  unfold oriAt
  rw [h]

theorem rowAt_eq_of_res_eq_neg {x x' : ℕ} (h : res k lam x = -res k lam x') :
    rowAt k lam x = rowAt k lam x' := by
  unfold rowAt
  rw [h, fold_val_neg]

theorem oriAt_of_res_eq_neg (hk : 1 ≤ k) (hlam : Nat.Coprime lam (2 * k + 1)) {x x' : ℕ}
    (hx' : x' ≤ 2 * k) (h : res k lam x = -res k lam x') :
    oriAt k lam x = !oriAt k lam x' := by
  have h0 := res_ne_zero hk hlam hx'
  have hv : (res k lam x).val = 2 * k + 1 - (res k lam x').val := by
    simp only [h, ZMod.neg_val, h0, ↓reduceIte]
  have hlt := ZMod.val_lt (res k lam x')
  have hpos : (res k lam x').val ≠ 0 := by rwa [Ne, ZMod.val_eq_zero]
  unfold oriAt
  rw [hv]
  by_cases hc : (res k lam x').val ≤ k
  · rw [decide_eq_true hc, decide_eq_false (by omega)]
    rfl
  · rw [decide_eq_false hc, decide_eq_true (by omega)]
    rfl

theorem rowAt_eq_iff (hk : 1 ≤ k) (hlam : Nat.Coprime lam (2 * k + 1)) {x x' : ℕ}
    (hx : x ≤ 2 * k) (hx' : x' ≤ 2 * k) :
    rowAt k lam x = rowAt k lam x' ↔ mv k x = mv k x' ∨ mv k x = -mv k x' := by
  rw [← res_eq_iff hk hlam hx hx', ← res_eq_neg_iff hk hlam hx hx']
  constructor
  · intro h
    have h1 := natCast_rowAt (k := k) (lam := lam) x
    have h2 := natCast_rowAt (k := k) (lam := lam) x'
    rw [h] at h1
    cases hb : oriAt k lam x <;> cases hb' : oriAt k lam x' <;>
      simp only [hb, hb', Bool.false_eq_true, ↓reduceIte] at h1 h2
    · exact Or.inl (neg_inj.mp (h1.symm.trans h2))
    · exact Or.inr (by rw [← neg_neg (res k lam x), ← h1, h2])
    · exact Or.inr (by rw [← h1, h2])
    · exact Or.inl (h1.symm.trans h2)
  · rintro (h | h)
    · exact rowAt_eq_of_res_eq h
    · exact rowAt_eq_of_res_eq_neg h

/-- The step of the conjugated walk at the `T3` point `x`, with selection `cc`. -/
def Lx (k lam : ℕ) (cc : ℕ → ℕ) (x : ℕ) : ℕ :=
  liftO (2 * k + 1) (rowAt k lam x) (oriAt k lam x) (cc x)

theorem natCast_Lx (hk : 1 ≤ k) (hlam : Nat.Coprime lam (2 * k + 1)) {cc : ℕ → ℕ} {x : ℕ}
    (hx : x ≤ 2 * k) (hc : oriAt k lam x = false → 1 ≤ cc x) :
    ((Lx k lam cc x : ℕ) : ZMod (2 * k + 1)) = res k lam x := by
  have h := natCast_liftO ⟨k, rfl⟩ (rowAt_mem hk hlam hx).2 hc
  rw [natCast_rowAt] at h
  unfold Lx
  rw [h]
  cases oriAt k lam x
  · simp only [Bool.false_eq_true, ↓reduceIte, neg_neg]
  · simp only [↓reduceIte]

theorem Lx_mem_lifts {p : ℕ} {cc : ℕ → ℕ} {x : ℕ}
    (hc : ValidC p (oriAt k lam x) (cc x)) : Lx k lam cc x ∈ lifts (2 * k + 1) p (rowAt k lam x) :=
  liftO_mem_lifts hc

end Walk

/-! ### The big block `G` -/

section BigBlock

variable {k p lam : ℕ}

/-- The big block: the `T3` walk conjugated by `λ`, with the lifts selected by `cc`. -/
def Gblk (k p lam : ℕ) (cc : ℕ → ℕ) : Block (p * (2 * k + 1)) where
  d := 2 * k + 1
  dvd := dvd_mul_left _ _
  step r := Lx k lam cc ((lam : ZMod (2 * k + 1))⁻¹ * r).val

theorem Gblk_tau (hk : 1 ≤ k) (hlam : Nat.Coprime lam (2 * k + 1)) {cc : ℕ → ℕ}
    (hc : ∀ x ≤ 2 * k, oriAt k lam x = false → 1 ≤ cc x) :
    (Gblk k p lam cc).tau = walk k lam := by
  funext (r : ZMod (2 * k + 1))
  have hx : ((lam : ZMod (2 * k + 1))⁻¹ * r).val ≤ 2 * k :=
    Nat.le_of_lt_succ (ZMod.val_lt _)
  change r + ((Lx k lam cc ((lam : ZMod (2 * k + 1))⁻¹ * r).val : ℕ) : ZMod (2 * k + 1)) =
    walk k lam r
  rw [natCast_Lx hk hlam hx (hc _ hx), res, ← walk_sub hlam, add_sub_cancel]

theorem Gblk_sum (hlam : Nat.Coprime lam (2 * k + 1)) (cc : ℕ → ℕ) :
    ∑ r, (Gblk k p lam cc).step r = ∑ x ∈ range (2 * k + 1), Lx k lam cc x := by
  have hinv := ZMod.coe_mul_inv_eq_one lam hlam
  refine Finset.sum_nbij' (fun r : ZMod (2 * k + 1) => ((lam : ZMod (2 * k + 1))⁻¹ * r).val)
    (fun x : ℕ => ((lam : ZMod (2 * k + 1)) * (x : ZMod (2 * k + 1)) : ZMod (2 * k + 1)))
    ?_ ?_ ?_ ?_ ?_
  · intro r _
    exact mem_range.mpr (ZMod.val_lt _)
  · intro x _
    exact mem_univ _
  · intro (r : ZMod (2 * k + 1)) _
    change (lam : ZMod (2 * k + 1)) * ((((lam : ZMod (2 * k + 1))⁻¹ * r).val : ℕ) :
      ZMod (2 * k + 1)) = r
    rw [ZMod.natCast_zmod_val, ← mul_assoc, hinv, one_mul]
  · intro x hx
    rw [← mul_assoc, mul_comm ((lam : ZMod (2 * k + 1))⁻¹), hinv, one_mul, ZMod.val_natCast,
      Nat.mod_eq_of_lt (mem_range.mp hx)]
  · intro r _
    rfl

theorem mem_Gblk_range (hlam : Nat.Coprime lam (2 * k + 1)) {cc : ℕ → ℕ} {z : ℕ} :
    z ∈ (Gblk k p lam cc).range ↔ ∃ x ≤ 2 * k, Lx k lam cc x = z := by
  have hinv := ZMod.coe_mul_inv_eq_one lam hlam
  constructor
  · rintro ⟨(r : ZMod (2 * k + 1)), rfl⟩
    exact ⟨_, Nat.le_of_lt_succ (ZMod.val_lt _), rfl⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨((lam : ZMod (2 * k + 1)) * x : ZMod (2 * k + 1)), ?_⟩
    change Lx k lam cc ((lam : ZMod (2 * k + 1))⁻¹ * ((lam : ZMod (2 * k + 1)) * x)).val = _
    rw [← mul_assoc, mul_comm ((lam : ZMod (2 * k + 1))⁻¹), hinv, one_mul, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by omega)]

theorem Gblk_dvd_sum (hk : 1 ≤ k) (hlam : Nat.Coprime lam (2 * k + 1)) {cc : ℕ → ℕ}
    (hc : ∀ x ≤ 2 * k, oriAt k lam x = false → 1 ≤ cc x) :
    2 * k + 1 ∣ ∑ x ∈ range (2 * k + 1), Lx k lam cc x := by
  rw [← Gblk_sum (p := 1) hlam]
  refine Block.dvd_sum_of (B := Gblk k 1 lam cc) (fun r => ?_) ?_
  · rw [Gblk_tau hk hlam hc]
    exact walk_orbit hk hlam r
  · rw [Gblk_tau hk hlam hc]
    exact walk_ret hk hlam

/-- **The big block is good** for an admissible selection with `p ∤ Σ / m`. -/
theorem Gblk_good (hk : 1 ≤ k) (hp : p.Prime) (hp2 : p ≠ 2)
    (hlam : Nat.Coprime lam (2 * k + 1)) {cc : ℕ → ℕ}
    (hval : ∀ x ≤ 2 * k, ValidC p (oriAt k lam x) (cc x))
    (hinj : ∀ x ≤ 2 * k, ∀ x' ≤ 2 * k, x ≠ x' → mv k x = mv k x' → cc x ≠ cc x')
    (hgcd : ¬ p ∣ (∑ x ∈ range (2 * k + 1), Lx k lam cc x) / (2 * k + 1)) :
    (Gblk k p lam cc).Good := by
  have hpo := hp.odd_of_ne_two hp2
  have hm : Odd (2 * k + 1) := ⟨k, rfl⟩
  have hc : ∀ x ≤ 2 * k, oriAt k lam x = false → 1 ≤ cc x := fun x hx => (hval x hx).2
  have hinv := ZMod.coe_mul_inv_eq_one lam hlam
  refine ⟨fun (r : ZMod (2 * k + 1)) => ?_, fun (r r' : ZMod (2 * k + 1)) h => ?_,
    fun r => ?_, ?_, ?_⟩
  · have hx : ((lam : ZMod (2 * k + 1))⁻¹ * r).val ≤ 2 * k :=
      Nat.le_of_lt_succ (ZMod.val_lt _)
    obtain ⟨a1, a2⟩ := rowAt_mem hk hlam hx
    exact mem_Icc.mpr (mem_Icc_of_mem_lifts hm hpo a1 a2 (Lx_mem_lifts (hval _ hx)))
  · change Lx k lam cc ((lam : ZMod (2 * k + 1))⁻¹ * r).val =
      Lx k lam cc ((lam : ZMod (2 * k + 1))⁻¹ * r').val at h
    set x := ((lam : ZMod (2 * k + 1))⁻¹ * r).val with hxdef
    set x' := ((lam : ZMod (2 * k + 1))⁻¹ * r').val with hx'def
    have hx : x ≤ 2 * k := Nat.le_of_lt_succ (ZMod.val_lt _)
    have hx' : x' ≤ 2 * k := Nat.le_of_lt_succ (ZMod.val_lt _)
    have hres : res k lam x = res k lam x' := by
      rw [← natCast_Lx hk hlam hx (hc x hx), ← natCast_Lx hk hlam hx' (hc x' hx'), h]
    have hmv := (res_eq_iff hk hlam hx hx').mp hres
    have hxx : x = x' := by
      by_contra hne
      refine hinj x hx x' hx' hne hmv ?_
      unfold Lx at h
      rw [rowAt_eq_of_res_eq hres, oriAt_eq_of_res_eq hres] at h
      obtain ⟨a1, a2⟩ := rowAt_mem hk hlam hx'
      exact (liftO_inj hm a1 a2 a1 a2 (by rw [← oriAt_eq_of_res_eq hres]; exact hc x hx)
        (hc x' hx') h).2.2
    have h2 : (lam : ZMod (2 * k + 1))⁻¹ * r = (lam : ZMod (2 * k + 1))⁻¹ * r' :=
      ZMod.val_injective _ hxx
    calc r = (lam : ZMod (2 * k + 1)) * ((lam : ZMod (2 * k + 1))⁻¹ * r) := by
          rw [← mul_assoc, hinv, one_mul]
      _ = (lam : ZMod (2 * k + 1)) * ((lam : ZMod (2 * k + 1))⁻¹ * r') := by rw [h2]
      _ = r' := by rw [← mul_assoc, hinv, one_mul]
  · rw [Gblk_tau hk hlam hc]
    exact walk_orbit hk hlam r
  · rw [Gblk_tau hk hlam hc]
    exact walk_ret hk hlam
  · rw [Gblk_sum hlam]
    have hd := Gblk_dvd_sum hk hlam hc
    change Nat.gcd _ (p * (2 * k + 1)) = 2 * k + 1
    rw [← Nat.mul_div_cancel' hd]
    exact (gcd_mul_eq_iff hp (by omega) dvd_rfl (by
      rw [Nat.div_self (by omega)]
      exact Nat.coprime_one_right _)).mpr hgcd

end BigBlock

/-! ### The extra points and the rows of the walk -/

section Structure

variable {k lam : ℕ}

theorem mv_zero (hk : 1 ≤ k) : mv k 0 = k := by
  unfold mv
  split_ifs <;> omega

theorem mem_regular_iff {x : ℕ} (hx : x ≤ 2 * k) :
    x ∈ regular k ↔ ¬ (x = (k + 1) / 2 ∨ x = 2 * k) := by
  rw [mem_regular]
  omega

theorem regular_le {x : ℕ} (hx : x ∈ regular k) : x ≤ 2 * k := by
  rw [mem_regular] at hx
  omega

/-- Two distinct points with the same move: one is an extra point, the other is regular. -/
theorem extra_xor (hk : 2 ≤ k) {x x' : ℕ} (hx : x ≤ 2 * k) (hx' : x' ≤ 2 * k) (hne : x ≠ x')
    (h : mv k x = mv k x') :
    ((x = (k + 1) / 2 ∨ x = 2 * k) ∧ x' ∈ regular k) ∨
      (x ∈ regular k ∧ (x' = (k + 1) / 2 ∨ x' = 2 * k)) := by
  have hj := mv_jump (k := k) (by omega)
  have hl := mv_last (k := k) (by omega)
  by_cases e : x = (k + 1) / 2 ∨ x = 2 * k <;> by_cases e' : x' = (k + 1) / 2 ∨ x' = 2 * k
  · exfalso
    rcases e with rfl | rfl <;> rcases e' with rfl | rfl
    · exact hne rfl
    · rw [hj, hl] at h
      omega
    · rw [hj, hl] at h
      omega
    · exact hne rfl
  · exact Or.inl ⟨e, (mem_regular_iff hx').mpr e'⟩
  · exact Or.inr ⟨(mem_regular_iff hx).mpr e, e'⟩
  · exact absurd (mv_injOn (mem_coe.mpr ((mem_regular_iff hx).mpr e))
      (mem_coe.mpr ((mem_regular_iff hx').mpr e')) h) hne

theorem rowAt_eq_of_mv_eq {x x' : ℕ} (h : mv k x = mv k x') :
    rowAt k lam x = rowAt k lam x' := by
  unfold rowAt res
  rw [h]

theorem oriAt_eq_of_mv_eq {x x' : ℕ} (h : mv k x = mv k x') :
    oriAt k lam x = oriAt k lam x' := by
  unfold oriAt res
  rw [h]

theorem rowAt_eq_zero_iff (hk : 1 ≤ k) (hlam : Nat.Coprime lam (2 * k + 1)) {x : ℕ}
    (hx : x ≤ 2 * k) : rowAt k lam x = rowAt k lam 0 ↔ mv k x = k := by
  rw [rowAt_eq_iff hk hlam hx (by omega), mv_zero hk]
  have := mv_mem hk hx
  constructor
  · rintro (h | h)
    · exact h
    · omega
  · exact Or.inl

theorem rowAt_eq_last_iff (hk : 1 ≤ k) (hlam : Nat.Coprime lam (2 * k + 1)) {x : ℕ}
    (hx : x ≤ 2 * k) : rowAt k lam x = rowAt k lam (2 * k) ↔ mv k x = 1 ∨ mv k x = -1 := by
  rw [rowAt_eq_iff hk hlam hx le_rfl, mv_last hk]

theorem rowAt_jump (hk : 1 ≤ k) : rowAt k lam ((k + 1) / 2) = rowAt k lam 0 :=
  rowAt_eq_of_mv_eq (by rw [mv_jump hk, mv_zero hk])

theorem oriAt_jump (hk : 1 ≤ k) : oriAt k lam ((k + 1) / 2) = oriAt k lam 0 :=
  oriAt_eq_of_mv_eq (by rw [mv_jump hk, mv_zero hk])

theorem regular_of_rowAt_ne (hk : 1 ≤ k) {x : ℕ} (hx : x ≤ 2 * k)
    (h0 : rowAt k lam x ≠ rowAt k lam 0) (h1 : rowAt k lam x ≠ rowAt k lam (2 * k)) :
    x ∈ regular k := by
  rw [mem_regular_iff hx]
  rintro (rfl | rfl)
  · exact h0 (rowAt_jump hk)
  · exact h1 rfl

theorem eq_of_rowAt_oriAt (hk : 1 ≤ k) (hlam : Nat.Coprime lam (2 * k + 1)) {x x' : ℕ}
    (hx : x ∈ regular k) (hx' : x' ∈ regular k) (hr : rowAt k lam x = rowAt k lam x')
    (ho : oriAt k lam x = oriAt k lam x') : x = x' := by
  have hxl := regular_le hx
  have hxl' := regular_le hx'
  rcases (rowAt_eq_iff hk hlam hxl hxl').mp hr with h | h
  · exact mv_injOn (mem_coe.mpr hx) (mem_coe.mpr hx') h
  · have h2 := oriAt_of_res_eq_neg hk hlam hxl' ((res_eq_neg_iff hk hlam hxl hxl').mpr h)
    rw [ho] at h2
    revert h2
    generalize oriAt k lam x' = b
    cases b <;> intro h2 <;> exact absurd h2 (by decide)

theorem fold_natCast_row {y : ℕ} (hyk : y ≤ k) :
    fold (2 * k + 1) ((y : ZMod (2 * k + 1)).val) = y := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  unfold fold
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-- Every row `y` occurs at a regular point with each orientation, except that the row
`rowAt k lam 0` of the `+k` move occurs only with the orientation `oriAt k lam 0`. -/
theorem exists_regular (hk : 2 ≤ k) (hlam : Nat.Coprime lam (2 * k + 1)) {y : ℕ} (hy1 : 1 ≤ y)
    (hyk : y ≤ k) (o : Bool) (h : y ≠ rowAt k lam 0 ∨ o = oriAt k lam 0) :
    ∃ x ∈ regular k, rowAt k lam x = y ∧ oriAt k lam x = o := by
  have hk1 : 1 ≤ k := by omega
  have hinv := ZMod.coe_mul_inv_eq_one lam hlam
  obtain ⟨w, hw⟩ : ∃ w, (lam : ZMod (2 * k + 1))⁻¹ * y = w := ⟨_, rfl⟩
  have hw0 : w ≠ 0 := by
    intro h0
    have hy0 : (y : ZMod (2 * k + 1)) = 0 := by
      rw [← one_mul (y : ZMod _), ← hinv, mul_assoc, hw, h0, mul_zero]
    rw [ZMod.natCast_eq_zero_iff] at hy0
    have := Nat.le_of_dvd (by omega) hy0
    omega
  have hμc := natCast_fold_val w
  obtain ⟨μ, hμ⟩ : ∃ μ, fold (2 * k + 1) w.val = μ := ⟨_, rfl⟩
  rw [hμ] at hμc
  have hμ1 : 1 ≤ μ := hμ ▸ one_le_fold (by omega) fun hd => hw0 (by
    rw [← ZMod.val_eq_zero]
    exact Nat.eq_zero_of_dvd_of_lt hd (ZMod.val_lt _))
  have hμk : μ ≤ k := by
    have := fold_le (m := 2 * k + 1) ⟨k, rfl⟩ w.val
    omega
  have hmem : (μ : ℤ) ∈ moveSet k := mem_moveSet.mpr (Or.inl ⟨μ, ⟨hμ1, hμk⟩, rfl⟩)
  rw [← image_mv_regular hk1, mem_image] at hmem
  obtain ⟨x₁, hx₁, hmv₁⟩ := hmem
  have hx₁l := regular_le hx₁
  have hres₁ : res k lam x₁ = (y : ZMod _) ∨ res k lam x₁ = -(y : ZMod _) := by
    rw [res, hmv₁, Int.cast_natCast, hμc]
    split_ifs
    · left
      rw [← hw, ← mul_assoc, hinv, one_mul]
    · right
      rw [← hw, mul_neg, ← mul_assoc, hinv, one_mul]
  have hrow₁ : rowAt k lam x₁ = y := by
    unfold rowAt
    rcases hres₁ with h' | h'
    · rw [h', fold_natCast_row hyk]
    · rw [h', fold_val_neg, fold_natCast_row hyk]
  by_cases ho : oriAt k lam x₁ = o
  · exact ⟨x₁, hx₁, hrow₁, ho⟩
  · rcases (show μ = k ∨ μ ≤ k - 1 by omega) with hμe | hμe
    · exfalso
      have hmvk : mv k x₁ = k := by rw [hmv₁, hμe]
      rcases h with h | h
      · exact h (hrow₁.symm.trans ((rowAt_eq_zero_iff hk1 hlam hx₁l).mpr hmvk))
      · exact ho ((oriAt_eq_of_mv_eq (by rw [hmvk, mv_zero hk1])).trans h.symm)
    · have hmem' : -(μ : ℤ) ∈ moveSet k := mem_moveSet.mpr (Or.inr ⟨μ, ⟨hμ1, hμe⟩, rfl⟩)
      rw [← image_mv_regular hk1, mem_image] at hmem'
      obtain ⟨x₂, hx₂, hmv₂⟩ := hmem'
      have hneg : res k lam x₂ = -res k lam x₁ :=
        (res_eq_neg_iff hk1 hlam (regular_le hx₂) hx₁l).mpr (by rw [hmv₂, hmv₁])
      refine ⟨x₂, hx₂, (rowAt_eq_of_res_eq_neg hneg).trans hrow₁, ?_⟩
      rw [oriAt_of_res_eq_neg hk1 hlam hx₁l hneg]
      revert ho
      generalize oriAt k lam x₁ = b
      cases b <;> cases o <;> decide

end Structure

/-! ### Generic assembly -/

section Assembly

variable {m p : ℕ}

/-- The blocks of `INTRO(p)`: the good forward and backward copies of the blocks of `D`, the big
block `G` (`true`) and the M-block (`false`). -/
noncomputable def introBlk (D : Decomp m) (p : ℕ) (G BM : Block (p * m)) :
    {ic : D.ι × ℕ // ic.2 ≤ (p - 1) / 2 ∧ ic.2 ≠ badFwdC (D.blk ic.1) p} ⊕
      {ic : D.ι × ℕ // 1 ≤ ic.2 ∧ ic.2 ≤ (p - 1) / 2 ∧ ic.2 ≠ badBwdC (D.blk ic.1) p} ⊕ Bool →
      Block (p * m)
  | Sum.inl a => fwdCopy (D.blk a.1.1) p a.1.2
  | Sum.inr (Sum.inl b) => bwdCopy (D.blk b.1.1) p b.1.2
  | Sum.inr (Sum.inr true) => G
  | Sum.inr (Sum.inr false) => BM

/-- **Generic assembly of `INTRO(p)`.** If the big block `G` takes exactly the bad lifts of the
used rows and the A-elements of the free rows (among possibly further lifts of free rows), and
the M-block takes the multiples of `m` and lifts of a free row `v`, then the copies, `G` and the
M-block form a decomposition of `T_{pm}`. Every lift of a free row `y ≠ v` outside `G` is free. -/
theorem exists_decomp_intro (hm : Odd m) (hp : p.Prime) (hp2 : p ≠ 2) (hpm : ¬ p ∣ m)
    (D : Decomp m) {v : ℕ} (hv : D.IsFree v) (G BM : Block (p * m)) (hG : G.Good)
    (hBM : BM.Good)
    (hGF : ∀ r i r' c, G.step r = fwdLift m ((D.blk i).step r') c → c = badFwdC (D.blk i) p)
    (hGB : ∀ r i r' c, 1 ≤ c → G.step r = bwdLift m ((D.blk i).step r') c →
      c = badBwdC (D.blk i) p)
    (hGM : ∀ r r', G.step r ≠ BM.step r')
    (hBMsub : ∀ z ∈ BM.range, (∃ c, 1 ≤ c ∧ c ≤ (p - 1) / 2 ∧ z = c * m) ∨ z ∈ lifts m p v)
    (hBMcov : ∀ c, 1 ≤ c → c ≤ (p - 1) / 2 → c * m ∈ BM.range)
    (hcovF : ∀ i r, fwdLift m ((D.blk i).step r) (badFwdC (D.blk i) p) ∈ G.range)
    (hcovB : ∀ i r, bwdLift m ((D.blk i).step r) (badBwdC (D.blk i) p) ∈ G.range)
    (hcovA : ∀ y, D.IsFree y → ∀ z ∈ lifts m p y, p ∣ z → z ∈ G.range) :
    ∃ D' : Decomp (p * m),
      ∀ y, D.IsFree y → y ≠ v → ∀ z ∈ lifts m p y, z ∉ G.range → D'.IsFree z := by
  have hpo := hp.odd_of_ne_two hp2
  have hm' := Nat.odd_iff.mp hm
  have hfree_fold : ∀ {y z : ℕ}, D.IsFree y → z ∈ lifts m p y → fold m z = y := fun hy hz =>
    fold_of_mem_lifts hm (Decomp.isFree_iff.mp hy).1 (Decomp.isFree_iff.mp hy).2.1 hz
  have hvB : ∀ (i : D.ι) r, (D.blk i).step r ≠ v := fun i r h =>
    (Decomp.isFree_iff.mp hv).2.2 ⟨i, r, h⟩
  -- the steps of the M-block
  have hMstep : ∀ r' {y : ℕ}, 1 ≤ y → y ≤ (m - 1) / 2 → y ≠ v → ∀ {z}, z ∈ lifts m p y →
      BM.step r' ≠ z := by
    intro r' y hy1 hyk hyv z hz h
    rcases hBMsub _ ⟨r', h⟩ with ⟨c, -, -, hc⟩ | hz'
    · have h0 : fold m z = 0 := by
        rw [hc]
        unfold fold
        rw [Nat.mul_mod_left]
        omega
      rw [fold_of_mem_lifts hm hy1 hyk hz] at h0
      omega
    · exact hyv ((fold_of_mem_lifts hm hy1 hyk hz).symm.trans
        (fold_of_mem_lifts hm (Decomp.isFree_iff.mp hv).1 (Decomp.isFree_iff.mp hv).2.1 hz'))
  refine ⟨⟨_, introBlk D p G BM, ?_, ?_, ?_⟩, ?_⟩
  · rintro (⟨⟨i, c⟩, hc, hne⟩ | ⟨⟨i, c⟩, hc1, hc, hne⟩ | t)
    · exact fwdCopy_good_of_ne (D.good i) hm hp hp2 hpm hc hne
    · exact bwdCopy_good_of_ne (D.good i) hm hp hp2 hpm hc1 hc hne
    · cases t
      · exact hBM
      · exact hG
  · intro a ha hcop
    obtain ⟨ha1, ha2⟩ := mem_Icc.mp ha
    rcases mem_Icc_cases hpo hm ha1 ha2 with ⟨c, hc1, hc, rfl⟩ | ⟨-, hy1, hyk, hmem⟩
    · obtain ⟨r, hr⟩ := hBMcov c hc1 hc
      exact ⟨Sum.inr (Sum.inr false), r, hr⟩
    · by_cases hU : D.Uses (fold m a)
      · obtain ⟨i, r, hr⟩ := hU
        rw [← hr] at hmem
        rcases mem_lifts_cases (D.good i) r hmem with h | h | ⟨c, hc, hne, h⟩ |
          ⟨c, hc1, hc, hne, h⟩
        · obtain ⟨r', hr'⟩ := hcovF i r
          exact ⟨Sum.inr (Sum.inr true), r', hr'.trans h.symm⟩
        · obtain ⟨r', hr'⟩ := hcovB i r
          exact ⟨Sum.inr (Sum.inr true), r', hr'.trans h.symm⟩
        · exact ⟨Sum.inl ⟨(i, c), hc, hne⟩, r, h⟩
        · exact ⟨Sum.inr (Sum.inl ⟨(i, c), hc1, hc, hne⟩), (D.blk i).tau r, h⟩
      · have hfree : D.IsFree (fold m a) := Decomp.isFree_iff.mpr ⟨hy1, hyk, hU⟩
        have hpa : p ∣ a := by
          by_contra hpa
          refine hcop (Nat.Coprime.mul_right ?_ ((coprime_of_mem_lifts hm hyk hmem).mpr
            hfree.coprime))
          exact Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpa)
        obtain ⟨r', hr'⟩ := hcovA _ hfree a hmem hpa
        exact ⟨Sum.inr (Sum.inr true), r', hr'⟩
  · rintro (⟨⟨i, c⟩, hc, hne⟩ | ⟨⟨i, c⟩, hc1, hc, hne⟩ | t)
      (⟨⟨i', c'⟩, hc', hne'⟩ | ⟨⟨i', c'⟩, hc1', hc', hne'⟩ | t') r r' h
    · obtain ⟨h1, h2⟩ := fwdCopy_step_inj (D.good i) (D.good i') hm h
      have := D.disj _ _ _ _ h1
      subst this h2
      rfl
    · exact absurd h (fwdCopy_step_ne_bwdCopy_step (D.good i) (D.good i') hm hc1' r r')
    · exfalso
      cases t'
      · have h' : BM.step r' = fwdLift m ((D.blk i).step r) c := h.symm
        exact hMstep r' (step_le (D.good i) r).1 (step_le (D.good i) r).2 (hvB i r)
          (mem_lifts.mpr (Or.inl ⟨c, hc, rfl⟩)) h'
      · have h' : G.step r' = fwdLift m ((D.blk i).step r) c := h.symm
        exact hne (hGF r' i r c h')
    · exact absurd h.symm (fwdCopy_step_ne_bwdCopy_step (D.good i') (D.good i) hm hc1 r' r)
    · obtain ⟨h1, h2⟩ := bwdCopy_step_inj (D.good i) (D.good i') hm hc1 hc1' h
      have := D.disj _ _ _ _ h1
      subst this h2
      rfl
    · exfalso
      have hs := step_le (D.good i) (tauInv (D.blk i) r)
      cases t'
      · have h' : BM.step r' = bwdLift m ((D.blk i).step (tauInv (D.blk i) r)) c := h.symm
        exact hMstep r' hs.1 hs.2 (hvB i _) (mem_lifts.mpr (Or.inr ⟨c, hc1, hc, rfl⟩)) h'
      · have h' : G.step r' = bwdLift m ((D.blk i).step (tauInv (D.blk i) r)) c := h.symm
        exact hne (hGB r' i _ c hc1 h')
    · exfalso
      cases t
      · have h' : BM.step r = fwdLift m ((D.blk i').step r') c' := h
        exact hMstep r (step_le (D.good i') r').1 (step_le (D.good i') r').2 (hvB i' r')
          (mem_lifts.mpr (Or.inl ⟨c', hc', rfl⟩)) h'
      · have h' : G.step r = fwdLift m ((D.blk i').step r') c' := h
        exact hne' (hGF r i' r' c' h')
    · exfalso
      have hs := step_le (D.good i') (tauInv (D.blk i') r')
      cases t
      · have h' : BM.step r = bwdLift m ((D.blk i').step (tauInv (D.blk i') r')) c' := h
        exact hMstep r hs.1 hs.2 (hvB i' _) (mem_lifts.mpr (Or.inr ⟨c', hc1', hc', rfl⟩)) h'
      · have h' : G.step r = bwdLift m ((D.blk i').step (tauInv (D.blk i') r')) c' := h
        exact hne' (hGB r i' _ c' hc1' h')
    · cases t <;> cases t'
      · rfl
      · exact absurd h.symm (hGM r' r)
      · exact absurd h (hGM r r')
      · rfl
  · intro y hy hyv z hz hzG
    obtain ⟨hy1, hyk, hyU⟩ := Decomp.isFree_iff.mp hy
    obtain ⟨hz1, hz2⟩ := mem_Icc_of_mem_lifts hm hpo hy1 hyk hz
    refine Decomp.isFree_iff.mpr ⟨hz1, hz2, ?_⟩
    rintro ⟨⟨⟨i, c⟩, hc, hne⟩ | ⟨⟨i, c⟩, hc1, hc, hne⟩ | t, r, hr⟩
    · have hr' : fwdLift m ((D.blk i).step r) c = z := hr
      refine hyU ⟨i, r, ?_⟩
      rw [← hfree_fold hy hz, ← hr']
      exact (fold_fwdLift hm (step_le (D.good i) r).2 c).symm
    · have hr' : bwdLift m ((D.blk i).step (tauInv (D.blk i) r)) c = z := hr
      have hs := step_le (D.good i) (tauInv (D.blk i) r)
      refine hyU ⟨i, tauInv (D.blk i) r, ?_⟩
      rw [← hfree_fold hy hz, ← hr']
      exact (fold_bwdLift hm hs.1 hs.2 hc1).symm
    · cases t
      · exact hMstep r hy1 hyk hyv hz hr
      · exact hzG ⟨r, hr⟩

end Assembly

/-! ### The selection of lifts for the big block -/

/-- An alternative parameter: `h`, or `h - 1` if the given parameter is `h`. -/
def alt (h c : ℕ) : ℕ := if c = h then h - 1 else h

/-- A second alternative, different from both `c` and `alt h c`. -/
def alt2 (h c : ℕ) : ℕ := if c = h - 1 ∨ c = h then h - 2 else h - 1

theorem alt_ne {h c : ℕ} (hh : 1 ≤ h) : alt h c ≠ c := by
  unfold alt
  split_ifs <;> omega

theorem alt_bounds {h c : ℕ} (hh : 2 ≤ h) : 1 ≤ alt h c ∧ alt h c ≤ h := by
  unfold alt
  split_ifs <;> omega

theorem alt2_ne {h c : ℕ} (hh : 2 ≤ h) : alt2 h c ≠ c := by
  unfold alt2
  split_ifs <;> omega

theorem alt2_ne_alt {h c : ℕ} (hh : 2 ≤ h) : alt2 h c ≠ alt h c := by
  unfold alt alt2
  split_ifs <;> omega

theorem alt2_bounds {h c : ℕ} (hh : 3 ≤ h) : 1 ≤ alt2 h c ∧ alt2 h c ≤ h := by
  unfold alt2
  split_ifs <;> omega

theorem bool_eq_not_of_ne {a b : Bool} (h : b ≠ a) : b = !a := by
  revert h
  cases a <;> cases b <;> decide

section Selection

variable {k : ℕ}

/-- The primary selection for the row `y` with orientation `o`: the bad lift of its block for a
used row, the A-element, the reserved lift `cv` of the M-row `v`, and `h` otherwise. -/
noncomputable def prim (D : Decomp (2 * k + 1)) (p v cv y : ℕ) (o : Bool) : ℕ := by
  classical
  exact if D.Uses y then (if o then D.badF p y else D.badB p y)
    else if o = aOri (2 * k + 1) p y then cA (2 * k + 1) p y
    else if y = v then cv else (p - 1) / 2

/-- The base selection: primary at regular points, alternative at the two extra points. -/
noncomputable def ccBase (D : Decomp (2 * k + 1)) (p v cv lam : ℕ) (x : ℕ) : ℕ :=
  if x = (k + 1) / 2 ∨ x = 2 * k then
    alt ((p - 1) / 2) (prim D p v cv (rowAt k lam x) (oriAt k lam x))
  else prim D p v cv (rowAt k lam x) (oriAt k lam x)

/-- An admissible selection: valid parameters, distinct parameters on equal moves, and the
primary selection at every regular point whose row is used, is `v`, or carries the
orientation of its A-element. -/
def GoodSel (D : Decomp (2 * k + 1)) (p v cv lam : ℕ) (cc : ℕ → ℕ) : Prop :=
  (∀ x ≤ 2 * k, ValidC p (oriAt k lam x) (cc x)) ∧
    (∀ x ≤ 2 * k, ∀ x' ≤ 2 * k, x ≠ x' → mv k x = mv k x' → cc x ≠ cc x') ∧
    ∀ x ∈ regular k, (D.Uses (rowAt k lam x) ∨ rowAt k lam x = v ∨
        oriAt k lam x = aOri (2 * k + 1) p (rowAt k lam x)) →
      cc x = prim D p v cv (rowAt k lam x) (oriAt k lam x)

variable {D : Decomp (2 * k + 1)} {p v cv y : ℕ}

theorem prim_of_uses (h : D.Uses y) (o : Bool) :
    prim D p v cv y o = if o then D.badF p y else D.badB p y := by
  simp only [prim, h, ↓reduceIte]

theorem prim_aOri (h : ¬ D.Uses y) :
    prim D p v cv y (aOri (2 * k + 1) p y) = cA (2 * k + 1) p y := by
  simp only [prim, h, ↓reduceIte]

theorem prim_v (h : ¬ D.Uses v) : prim D p v cv v (!aOri (2 * k + 1) p v) = cv := by
  simp only [prim, h, Bool.not_eq_self, ↓reduceIte]

theorem prim_other (h : ¬ D.Uses y) (hyv : y ≠ v) {o : Bool} (ho : o ≠ aOri (2 * k + 1) p y) :
    prim D p v cv y o = (p - 1) / 2 := by
  simp only [prim, h, ho, hyv, ↓reduceIte]

theorem validC_prim (hp : p.Prime) (hp2 : p ≠ 2) (hcv : ValidC p (!aOri (2 * k + 1) p v) cv)
    (o : Bool) : ValidC p o (prim D p v cv y o) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  by_cases hU : D.Uses y
  · rw [prim_of_uses hU]
    obtain ⟨i, r, rfl⟩ := hU
    cases o
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Decomp.badB_eq]
      exact ⟨badBwdC_le _ _, fun _ => one_le_badBwdC _ hp hp2⟩
    · simp only [↓reduceIte]
      rw [Decomp.badF_eq]
      exact ⟨badFwdC_le _ _, fun h => absurd h (by decide)⟩
  · by_cases ho : o = aOri (2 * k + 1) p y
    · subst ho
      rw [prim_aOri hU]
      exact validC_cA hp hp2
    · by_cases hyv : y = v
      · subst hyv
        rw [bool_eq_not_of_ne ho, prim_v hU]
        exact hcv
      · rw [prim_other hU hyv ho]
        exact ⟨le_rfl, fun _ => by omega⟩

end Selection

/-! ### The setting of `INTRO(p)` -/

/-- The data of `INTRO(p)` on `D(m)`, `m = 2k + 1`: the anchor `u` (row of the `+k` move, with
the orientation of its A-element), the row `u' = rowAt k lam (2k)` of the `±1` moves, and the
M-row `v` with its reserved lift `liftO m v (!aOri m p v) cv` of the orientation opposite to its
A-element. -/
structure Setup (k p : ℕ) (D : Decomp (2 * k + 1)) (u v cv lam : ℕ) : Prop where
  hk : 2 ≤ k
  hp : p.Prime
  hp5 : 5 ≤ p
  hpm : ¬ p ∣ 2 * k + 1
  hlam : Nat.Coprime lam (2 * k + 1)
  hu : D.IsFree u
  hu0 : rowAt k lam 0 = u
  hori : oriAt k lam 0 = aOri (2 * k + 1) p u
  hu' : D.IsFree (rowAt k lam (2 * k))
  hv : D.IsFree v
  hvu : v ≠ u
  hvu' : v ≠ rowAt k lam (2 * k)
  hcv : ValidC p (!aOri (2 * k + 1) p v) cv

theorem oddM (k : ℕ) : Odd (2 * k + 1) := ⟨k, rfl⟩

theorem halfM (k : ℕ) : (2 * k + 1 - 1) / 2 = k := by omega

namespace Setup

variable {k p : ℕ} {D : Decomp (2 * k + 1)} {u v cv lam : ℕ} (S : Setup k p D u v cv lam)
include S

theorem hk1 : 1 ≤ k := by have := S.hk; omega

theorem hp2 : p ≠ 2 := by have := S.hp5; omega

theorem hh : 2 ≤ (p - 1) / 2 := by have := S.hp5; omega


theorem row_bounds {x : ℕ} (hx : x ≤ 2 * k) : 1 ≤ rowAt k lam x ∧ rowAt k lam x ≤ k := by
  have := rowAt_mem S.hk1 S.hlam hx
  have := (halfM k)
  omega

theorem u'_ne_u : rowAt k lam (2 * k) ≠ u := by
  rw [← S.hu0]
  intro h
  have := (rowAt_eq_zero_iff S.hk1 S.hlam le_rfl).mp h
  rw [mv_last S.hk1] at this
  have := S.hk
  omega

theorem regular_of_ne {x : ℕ} (hx : x ≤ 2 * k) (h0 : rowAt k lam x ≠ u)
    (h1 : rowAt k lam x ≠ rowAt k lam (2 * k)) : x ∈ regular k :=
  regular_of_rowAt_ne S.hk1 hx (S.hu0 ▸ h0) h1

theorem regular_of_uses {x : ℕ} (hx : x ≤ 2 * k) (h : D.Uses (rowAt k lam x)) :
    x ∈ regular k :=
  S.regular_of_ne hx (fun h' => S.hu.not_uses (h' ▸ h)) (fun h' => S.hu'.not_uses (h' ▸ h))

theorem regular_of_v {x : ℕ} (hx : x ≤ 2 * k) (h : rowAt k lam x = v) : x ∈ regular k :=
  S.regular_of_ne hx (h ▸ S.hvu) (h ▸ S.hvu')

theorem fold_Lx {cc : ℕ → ℕ} {x : ℕ} (hx : x ≤ 2 * k) (hc : oriAt k lam x = false → 1 ≤ cc x) :
    fold (2 * k + 1) (Lx k lam cc x) = rowAt k lam x :=
  fold_liftO (oddM k) (rowAt_mem S.hk1 S.hlam hx).1 (rowAt_mem S.hk1 S.hlam hx).2 hc

theorem rowAt_of_mem_lifts {cc : ℕ → ℕ} {x y : ℕ} (hx : x ≤ 2 * k)
    (hc : oriAt k lam x = false → 1 ≤ cc x) (hy : D.IsFree y)
    (hz : Lx k lam cc x ∈ lifts (2 * k + 1) p y) : rowAt k lam x = y :=
  (S.fold_Lx hx hc).symm.trans
    (fold_of_mem_lifts (oddM k) (Decomp.isFree_iff.mp hy).1 (Decomp.isFree_iff.mp hy).2.1 hz)

/-- At a regular point whose move carries the orientation of the A-element of a free row, an
admissible selection takes the A-element. -/
theorem dvd_Lx_of_aOri {cc : ℕ → ℕ} (hsel : GoodSel D p v cv lam cc) {x : ℕ}
    (hx : x ∈ regular k) (hU : ¬ D.Uses (rowAt k lam x))
    (ho : oriAt k lam x = aOri (2 * k + 1) p (rowAt k lam x)) : p ∣ Lx k lam cc x := by
  have hcc := hsel.2.2 x hx (Or.inr (Or.inr ho))
  unfold Lx
  rw [hcc, ho, prim_aOri hU]
  exact dvd_aLift S.hp S.hp2 S.hpm (oddM k) (rowAt_mem S.hk1 S.hlam (regular_le hx)).2

/-! #### The big block meets the hypotheses of the generic assembly -/

variable {cc : ℕ → ℕ}

theorem hGF (hsel : GoodSel D p v cv lam cc) {x : ℕ} (hx : x ≤ 2 * k) {i : D.ι}
    {r' : ZMod (D.blk i).d} {c : ℕ}
    (h : Lx k lam cc x = fwdLift (2 * k + 1) ((D.blk i).step r') c) :
    c = badFwdC (D.blk i) p := by
  have hs := step_le (D.good i) r'
  obtain ⟨a1, a2⟩ := rowAt_mem S.hk1 S.hlam hx
  obtain ⟨hr, ho, hc⟩ := liftO_inj (oddM k) a1 a2 hs.1 hs.2 (hsel.1 x hx).2
    (fun h => absurd h (by decide)) (h.trans (liftO_true c).symm)
  have hU : D.Uses (rowAt k lam x) := ⟨i, r', hr.symm⟩
  rw [← hc, hsel.2.2 x (S.regular_of_uses hx hU) (Or.inl hU), prim_of_uses hU, ho, hr]
  exact Decomp.badF_eq i r'

theorem hGB (hsel : GoodSel D p v cv lam cc) {x : ℕ} (hx : x ≤ 2 * k) {i : D.ι}
    {r' : ZMod (D.blk i).d} {c : ℕ} (hc1 : 1 ≤ c)
    (h : Lx k lam cc x = bwdLift (2 * k + 1) ((D.blk i).step r') c) :
    c = badBwdC (D.blk i) p := by
  have hs := step_le (D.good i) r'
  obtain ⟨a1, a2⟩ := rowAt_mem S.hk1 S.hlam hx
  obtain ⟨hr, ho, hc⟩ := liftO_inj (oddM k) a1 a2 hs.1 hs.2 (hsel.1 x hx).2
    (fun _ => hc1) (h.trans (liftO_false c).symm)
  have hU : D.Uses (rowAt k lam x) := ⟨i, r', hr.symm⟩
  rw [← hc, hsel.2.2 x (S.regular_of_uses hx hU) (Or.inl hU), prim_of_uses hU, ho, hr]
  exact Decomp.badB_eq i r'

theorem hGM (hsel : GoodSel D p v cv lam cc) {BM : Block (p * (2 * k + 1))}
    (hBMsub : ∀ z ∈ BM.range, (∃ c, 1 ≤ c ∧ c ≤ (p - 1) / 2 ∧ z = c * (2 * k + 1)) ∨
      (z ∈ lifts (2 * k + 1) p v ∧ ¬ p ∣ z))
    (hxv : liftO (2 * k + 1) v (!aOri (2 * k + 1) p v) cv ∉ BM.range) {x : ℕ}
    (hx : x ≤ 2 * k) (r' : ZMod BM.d) : Lx k lam cc x ≠ BM.step r' := by
  intro h
  obtain ⟨a1, a2⟩ := rowAt_mem S.hk1 S.hlam hx
  rcases hBMsub _ ⟨r', rfl⟩ with ⟨c, -, -, hc⟩ | ⟨hzv, hzp⟩
  · rw [← h] at hc
    have hd : 2 * k + 1 ∣ Lx k lam cc x := by
      rw [hc]
      exact dvd_mul_left _ _
    exact not_dvd_liftO (oddM k) a1 a2 (hsel.1 x hx).2 hd
  · rw [← h] at hzv hzp
    have hrv := S.rowAt_of_mem_lifts hx (hsel.1 x hx).2 S.hv hzv
    have hcc := hsel.2.2 x (S.regular_of_v hx hrv) (Or.inr (Or.inl hrv))
    by_cases ho : oriAt k lam x = aOri (2 * k + 1) p v
    · apply hzp
      unfold Lx
      rw [hcc, hrv, ho, prim_aOri S.hv.not_uses]
      exact dvd_aLift S.hp S.hp2 S.hpm (oddM k) (Decomp.isFree_iff.mp S.hv).2.1
    · apply hxv
      refine ⟨r', ?_⟩
      rw [← h]
      unfold Lx
      rw [hcc, hrv, bool_eq_not_of_ne ho, prim_v S.hv.not_uses]

theorem hcovF (hsel : GoodSel D p v cv lam cc) (i : D.ι) (r : ZMod (D.blk i).d) :
    fwdLift (2 * k + 1) ((D.blk i).step r) (badFwdC (D.blk i) p) ∈
      (Gblk k p lam cc).range := by
  have hs := step_le (D.good i) r
  have hU : D.Uses ((D.blk i).step r) := ⟨i, r, rfl⟩
  have hyu : (D.blk i).step r ≠ rowAt k lam 0 := by
    rw [S.hu0]
    exact fun h => S.hu.not_uses (h ▸ hU)
  obtain ⟨x, hxr, hrow, hori⟩ := exists_regular S.hk S.hlam hs.1 (by have := (halfM k); omega)
    true (Or.inl hyu)
  refine (mem_Gblk_range S.hlam).mpr ⟨x, regular_le hxr, ?_⟩
  unfold Lx
  rw [hsel.2.2 x hxr (Or.inl (hrow ▸ hU)), hrow, hori, prim_of_uses hU, Decomp.badF_eq]
  rfl

theorem hcovB (hsel : GoodSel D p v cv lam cc) (i : D.ι) (r : ZMod (D.blk i).d) :
    bwdLift (2 * k + 1) ((D.blk i).step r) (badBwdC (D.blk i) p) ∈
      (Gblk k p lam cc).range := by
  have hs := step_le (D.good i) r
  have hU : D.Uses ((D.blk i).step r) := ⟨i, r, rfl⟩
  have hyu : (D.blk i).step r ≠ rowAt k lam 0 := by
    rw [S.hu0]
    exact fun h => S.hu.not_uses (h ▸ hU)
  obtain ⟨x, hxr, hrow, hori⟩ := exists_regular S.hk S.hlam hs.1 (by have := (halfM k); omega)
    false (Or.inl hyu)
  refine (mem_Gblk_range S.hlam).mpr ⟨x, regular_le hxr, ?_⟩
  unfold Lx
  rw [hsel.2.2 x hxr (Or.inl (hrow ▸ hU)), hrow, hori, prim_of_uses hU, Decomp.badB_eq]
  rfl

theorem hcovA (hsel : GoodSel D p v cv lam cc) (y : ℕ) (hy : D.IsFree y) (z : ℕ)
    (hz : z ∈ lifts (2 * k + 1) p y) (hpz : p ∣ z) : z ∈ (Gblk k p lam cc).range := by
  obtain ⟨hy1, hyk, hU⟩ := Decomp.isFree_iff.mp hy
  obtain ⟨o, c, hc, rfl⟩ := exists_liftO_of_mem_lifts hz
  obtain ⟨rfl, rfl⟩ := eq_aLift_of_dvd S.hp S.hp2 S.hpm (oddM k) hy1 hyk hc hpz
  have hor : y ≠ rowAt k lam 0 ∨ aOri (2 * k + 1) p y = oriAt k lam 0 := by
    by_cases hyu : y = rowAt k lam 0
    · right
      rw [S.hori, ← S.hu0, hyu]
    · exact Or.inl hyu
  obtain ⟨x, hxr, hrow, hori⟩ := exists_regular S.hk S.hlam hy1 (by have := (halfM k); omega)
    _ hor
  refine (mem_Gblk_range S.hlam).mpr ⟨x, regular_le hxr, ?_⟩
  unfold Lx
  rw [hsel.2.2 x hxr (Or.inr (Or.inr (by rw [hrow, hori]))), hrow, hori, prim_aOri hU]

/-! #### Lift accounting -/

/-- At the regular points of a free row `y ≠ u`, an admissible selection takes the A-element
and one further lift `s`. -/
theorem acc_regular (hsel : GoodSel D p v cv lam cc) {y : ℕ} (hy : D.IsFree y) (hyu : y ≠ u) :
    ∃ s, ∀ x ∈ regular k, rowAt k lam x = y → ¬ p ∣ Lx k lam cc x → Lx k lam cc x = s := by
  obtain ⟨hy1, hyk, hU⟩ := Decomp.isFree_iff.mp hy
  obtain ⟨x₀, hx₀, hr₀, ho₀⟩ := exists_regular S.hk S.hlam hy1 (by have := (halfM k); omega)
    (!aOri (2 * k + 1) p y) (Or.inl (S.hu0 ▸ hyu))
  refine ⟨Lx k lam cc x₀, fun x hx hrow hnd => ?_⟩
  by_cases ho : oriAt k lam x = aOri (2 * k + 1) p y
  · exact absurd (S.dvd_Lx_of_aOri hsel hx (hrow ▸ hU) (by rw [hrow]; exact ho)) hnd
  · rw [eq_of_rowAt_oriAt S.hk1 S.hlam hx hx₀ (hrow.trans hr₀.symm)
      ((bool_eq_not_of_ne ho).trans ho₀.symm)]

/-- `G` takes the A-element of `u` and at most the one further lift at the extra point. -/
theorem acc_u (hsel : GoodSel D p v cv lam cc) {x : ℕ} (hx : x ≤ 2 * k)
    (hrow : rowAt k lam x = u) (hnd : ¬ p ∣ Lx k lam cc x) : x = (k + 1) / 2 := by
  by_contra hne
  have hmv : mv k x = k := (rowAt_eq_zero_iff S.hk1 S.hlam hx).mp (hrow.trans S.hu0.symm)
  have hreg : x ∈ regular k := by
    refine (mem_regular_iff hx).mpr ?_
    rintro (h | h)
    · exact hne h
    · subst h
      rw [mv_last S.hk1] at hmv
      have := S.hk
      omega
  refine hnd (S.dvd_Lx_of_aOri hsel hreg (hrow ▸ S.hu.not_uses) ?_)
  rw [hrow, ← S.hori]
  exact oriAt_eq_of_mv_eq (by rw [hmv, mv_zero S.hk1])

/-- `G` takes the A-element of `u'` and at most two further lifts. -/
theorem acc_u' (hsel : GoodSel D p v cv lam cc) :
    ∃ s t, ∀ x ≤ 2 * k, rowAt k lam x = rowAt k lam (2 * k) → ¬ p ∣ Lx k lam cc x →
      Lx k lam cc x = s ∨ Lx k lam cc x = t := by
  obtain ⟨s, hs⟩ := S.acc_regular hsel S.hu' S.u'_ne_u
  refine ⟨s, Lx k lam cc (2 * k), fun x hx hrow hnd => ?_⟩
  by_cases h2 : x = 2 * k
  · right
    rw [h2]
  · left
    refine hs x ((mem_regular_iff hx).mpr ?_) hrow hnd
    rintro (h | h)
    · exact S.u'_ne_u (hrow.symm.trans ((h ▸ rowAt_jump S.hk1).trans S.hu0))
    · exact h2 h

/-- `G` takes the A-element of every other free row and at most one further lift. -/
theorem acc_other (hsel : GoodSel D p v cv lam cc) {y : ℕ} (hy : D.IsFree y) (hyu : y ≠ u)
    (hyu' : y ≠ rowAt k lam (2 * k)) :
    ∃ s, ∀ x ≤ 2 * k, rowAt k lam x = y → ¬ p ∣ Lx k lam cc x → Lx k lam cc x = s := by
  obtain ⟨s, hs⟩ := S.acc_regular hsel hy hyu
  exact ⟨s, fun x hx hrow hnd =>
    hs x (S.regular_of_ne hx (hrow ▸ hyu) (hrow ▸ hyu')) hrow hnd⟩

/-! #### Admissible selections -/

/-- At a regular point of the row `u`, an admissible selection takes the A-element of `u`. -/
theorem cc_of_row_u (hsel : GoodSel D p v cv lam cc) {x : ℕ} (hx : x ∈ regular k)
    (hrow : rowAt k lam x = u) : cc x = cA (2 * k + 1) p u := by
  have hmv : mv k x = k :=
    (rowAt_eq_zero_iff S.hk1 S.hlam (regular_le hx)).mp (hrow.trans S.hu0.symm)
  have ho : oriAt k lam x = aOri (2 * k + 1) p (rowAt k lam x) := by
    rw [hrow, ← S.hori]
    exact oriAt_eq_of_mv_eq (by rw [hmv, mv_zero S.hk1])
  rw [hsel.2.2 x hx (Or.inr (Or.inr ho)), ho, hrow, prim_aOri S.hu.not_uses]

theorem goodSel_base : GoodSel D p v cv lam (ccBase D p v cv lam) := by
  refine ⟨fun x hx => ?_, fun x hx x' hx' hne hmv => ?_, fun x hx _ => ?_⟩
  · unfold ccBase
    split_ifs
    · obtain ⟨a, b⟩ := alt_bounds (c := prim D p v cv (rowAt k lam x) (oriAt k lam x)) S.hh
      exact ⟨b, fun _ => a⟩
    · exact validC_prim S.hp S.hp2 S.hcv _
  · have hr := rowAt_eq_of_mv_eq (lam := lam) hmv
    have ho := oriAt_eq_of_mv_eq (lam := lam) hmv
    have key := alt_ne (h := (p - 1) / 2)
      (c := prim D p v cv (rowAt k lam x) (oriAt k lam x)) (by have := S.hh; omega)
    rcases extra_xor S.hk hx hx' hne hmv with ⟨e, e'⟩ | ⟨e, e'⟩
    · have e'' := (mem_regular_iff hx').mp e'
      unfold ccBase
      rw [ite_eq_left e, ite_eq_right e'', ← hr, ← ho]
      exact key
    · have e'' := (mem_regular_iff hx).mp e
      unfold ccBase
      rw [ite_eq_right e'', ite_eq_left e', ← hr, ← ho]
      exact key.symm
  · have e := (mem_regular_iff (regular_le hx)).mp hx
    unfold ccBase
    rw [ite_eq_right e]

/-- The `u`-fix (`p ≥ 7`): the second lift of `u`, at the extra point `(k + 1) / 2`, is changed
to `alt2`. -/
theorem goodSel_update_u (hp7 : 7 ≤ p) :
    GoodSel D p v cv lam (Function.update (ccBase D p v cv lam) ((k + 1) / 2)
      (alt2 ((p - 1) / 2) (cA (2 * k + 1) p u))) := by
  have hb := S.goodSel_base
  have hx₀ : (k + 1) / 2 ≤ 2 * k := by omega
  have hbnd := alt2_bounds (c := cA (2 * k + 1) p u) (show 3 ≤ (p - 1) / 2 by omega)
  have hext : (k + 1) / 2 ∉ regular k := fun h =>
    (mem_regular_iff hx₀).mp h (Or.inl rfl)
  -- the value at a regular point with the move `+k`
  have hpartner : ∀ x' ≤ 2 * k, x' ≠ (k + 1) / 2 → mv k x' = mv k ((k + 1) / 2) →
      ccBase D p v cv lam x' = cA (2 * k + 1) p u := by
    intro x' hx' hne hmv
    rcases extra_xor S.hk hx₀ hx' (Ne.symm hne) hmv.symm with ⟨-, e'⟩ | ⟨e, -⟩
    · refine S.cc_of_row_u hb e' ?_
      rw [rowAt_eq_of_mv_eq (lam := lam) hmv, rowAt_jump S.hk1, S.hu0]
    · exact absurd e hext
  refine ⟨fun x hx => ?_, fun x hx x' hx' hne hmv => ?_, fun x hx hprem => ?_⟩
  · by_cases h0 : x = (k + 1) / 2
    · subst h0
      rw [Function.update_self]
      exact ⟨hbnd.2, fun _ => hbnd.1⟩
    · rw [Function.update_of_ne h0]
      exact hb.1 x hx
  · by_cases h0 : x = (k + 1) / 2 <;> by_cases h0' : x' = (k + 1) / 2
    · exact absurd (h0.trans h0'.symm) hne
    · subst h0
      rw [Function.update_self, Function.update_of_ne h0', hpartner x' hx' h0' hmv.symm]
      exact alt2_ne (by omega)
    · subst h0'
      rw [Function.update_self, Function.update_of_ne h0, hpartner x hx h0 hmv]
      exact (alt2_ne (by omega)).symm
    · rw [Function.update_of_ne h0, Function.update_of_ne h0']
      exact hb.2.1 x hx x' hx' hne hmv
  · have h0 : x ≠ (k + 1) / 2 := fun h => hext (h ▸ hx)
    rw [Function.update_of_ne h0]
    exact hb.2.2 x hx hprem

/-- The `g`-fix (`p = 5`): the lift of a fourth free row `g` with orientation opposite to its
A-element is changed from `h` to `h - 1`. -/
theorem goodSel_update_g {g x₀ : ℕ} (hg : D.IsFree g) (hgu : g ≠ u)
    (hgu' : g ≠ rowAt k lam (2 * k)) (hgv : g ≠ v) (hx₀ : x₀ ∈ regular k)
    (hr₀ : rowAt k lam x₀ = g) (ho₀ : oriAt k lam x₀ = !aOri (2 * k + 1) p g) :
    GoodSel D p v cv lam (Function.update (ccBase D p v cv lam) x₀ ((p - 1) / 2 - 1)) := by
  have hb := S.goodSel_base
  have hx₀l := regular_le hx₀
  have hextra : ∀ x' ≤ 2 * k, x' ≠ x₀ → mv k x' = mv k x₀ → False := by
    intro x' hx' hne hmv
    have hr : rowAt k lam x' = g := (rowAt_eq_of_mv_eq hmv).trans hr₀
    rcases extra_xor S.hk hx₀l hx' (Ne.symm hne) hmv.symm with ⟨e, -⟩ | ⟨-, e'⟩
    · exact (mem_regular_iff hx₀l).mp hx₀ e
    · rcases e' with rfl | rfl
      · exact hgu (hr.symm.trans ((rowAt_jump S.hk1).trans S.hu0))
      · exact hgu' hr.symm
  refine ⟨fun x hx => ?_, fun x hx x' hx' hne hmv => ?_, fun x hx hprem => ?_⟩
  · by_cases h0 : x = x₀
    · subst h0
      rw [Function.update_self]
      exact ⟨by omega, fun _ => by have := S.hh; omega⟩
    · rw [Function.update_of_ne h0]
      exact hb.1 x hx
  · by_cases h0 : x = x₀ <;> by_cases h0' : x' = x₀
    · exact absurd (h0.trans h0'.symm) hne
    · exact (hextra x' hx' h0' (h0 ▸ hmv.symm)).elim
    · exact (hextra x hx h0 (h0' ▸ hmv)).elim
    · rw [Function.update_of_ne h0, Function.update_of_ne h0']
      exact hb.2.1 x hx x' hx' hne hmv
  · by_cases h0 : x = x₀
    · exfalso
      subst h0
      rcases hprem with h | h | h
      · exact hg.not_uses (hr₀ ▸ h)
      · exact hgv (hr₀ ▸ h)
      · rw [ho₀, hr₀] at h
        exact Bool.not_ne_self _ h
    · rw [Function.update_of_ne h0]
      exact hb.2.2 x hx hprem

end Setup

/-! #### The gcd fix -/

theorem sum_Lx_update {k lam : ℕ} (hk : 1 ≤ k) (hlam : Nat.Coprime lam (2 * k + 1))
    {cc : ℕ → ℕ} {x₀ c₀ : ℕ} (hx₀ : x₀ ≤ 2 * k) (h1 : oriAt k lam x₀ = false → 1 ≤ cc x₀)
    (h2 : oriAt k lam x₀ = false → 1 ≤ c₀) :
    ∑ x ∈ range (2 * k + 1), Lx k lam (Function.update cc x₀ c₀) x + cc x₀ * (2 * k + 1) =
      ∑ x ∈ range (2 * k + 1), Lx k lam cc x + c₀ * (2 * k + 1) := by
  have hmem : x₀ ∈ range (2 * k + 1) := mem_range.mpr (by omega)
  rw [← add_sum_erase _ _ hmem, ← add_sum_erase _ _ hmem]
  have he : ∑ x ∈ (range (2 * k + 1)).erase x₀, Lx k lam (Function.update cc x₀ c₀) x =
      ∑ x ∈ (range (2 * k + 1)).erase x₀, Lx k lam cc x :=
    sum_congr rfl fun x hx => by
      unfold Lx
      rw [Function.update_of_ne (ne_of_mem_erase hx)]
  rw [he]
  unfold Lx
  rw [Function.update_self]
  obtain ⟨a1, a2⟩ := rowAt_mem hk hlam hx₀
  revert h1 h2
  cases oriAt k lam x₀
  · intro h1 h2
    rw [liftO_false, liftO_false, bwdLift, bwdLift]
    have e1 := Nat.mul_le_mul_right (2 * k + 1) (h1 rfl)
    have e2 := Nat.mul_le_mul_right (2 * k + 1) (h2 rfl)
    have : (2 * k + 1 - 1) / 2 = k := by omega
    omega
  · intro _ _
    rw [liftO_true, liftO_true, fwdLift, fwdLift]
    omega

theorem gcd_choice {p S₀ S₁ a b M : ℕ} (hM : 0 < M)
    (h : S₁ + a * M = S₀ + b * M) (h0 : M ∣ S₀) (h1 : M ∣ S₁) (hab : a ≠ b) (ha : a < p)
    (hb : b < p) : ¬ p ∣ S₀ / M ∨ ¬ p ∣ S₁ / M := by
  by_contra hc
  have hc0 : p ∣ S₀ / M := by
    by_contra h'
    exact hc (Or.inl h')
  have hc1 : p ∣ S₁ / M := by
    by_contra h'
    exact hc (Or.inr h')
  obtain ⟨t₀, rfl⟩ := h0
  obtain ⟨t₁, rfl⟩ := h1
  rw [Nat.mul_div_cancel_left _ hM] at hc0 hc1
  have e : t₁ + a = t₀ + b := by
    refine Nat.eq_of_mul_eq_mul_left hM ?_
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm M a, Nat.mul_comm M b]
    exact h
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · have hd := Nat.dvd_sub hc1 hc0
    rw [show t₁ - t₀ = b - a by omega] at hd
    have := Nat.eq_zero_of_dvd_of_lt hd (by omega)
    omega
  · have hd := Nat.dvd_sub hc0 hc1
    rw [show t₀ - t₁ = a - b by omega] at hd
    have := Nat.eq_zero_of_dvd_of_lt hd (by omega)
    omega

namespace Setup

variable {k p : ℕ} {D : Decomp (2 * k + 1)} {u v cv lam : ℕ} (S : Setup k p D u v cv lam)
include S

/-- Of two admissible selections differing at one point, one satisfies `p ∤ Σ_G / m`. -/
theorem exists_good_of_two {cc : ℕ → ℕ} {x₀ c₀ : ℕ} (h0 : GoodSel D p v cv lam cc)
    (h1 : GoodSel D p v cv lam (Function.update cc x₀ c₀)) (hx₀ : x₀ ≤ 2 * k)
    (hne : c₀ ≠ cc x₀) :
    ∃ cc', GoodSel D p v cv lam cc' ∧
      ¬ p ∣ (∑ x ∈ range (2 * k + 1), Lx k lam cc' x) / (2 * k + 1) := by
  have hv0 := h0.1 x₀ hx₀
  have hv1 := h1.1 x₀ hx₀
  rw [Function.update_self] at hv1
  have hsum := sum_Lx_update S.hk1 S.hlam hx₀ hv0.2 hv1.2
  have hd0 := Gblk_dvd_sum S.hk1 S.hlam (fun x hx => (h0.1 x hx).2)
  have hd1 := Gblk_dvd_sum S.hk1 S.hlam (fun x hx => (h1.1 x hx).2)
  have hp3 := S.hp5
  rcases gcd_choice (p := p) (by omega) hsum hd0 hd1 (Ne.symm hne) (by have := hv0.1; omega)
    (by have := hv1.1; omega) with h | h
  · exact ⟨cc, h0, h⟩
  · exact ⟨_, h1, h⟩

/-- **INTRO(p) in the setting `S`.** -/
theorem finish {BM : Block (p * (2 * k + 1))} (hBM : BM.Good)
    (hBMcov : ∀ c, 1 ≤ c → c ≤ (p - 1) / 2 → c * (2 * k + 1) ∈ BM.range)
    (hBMsub : ∀ z ∈ BM.range, (∃ c, 1 ≤ c ∧ c ≤ (p - 1) / 2 ∧ z = c * (2 * k + 1)) ∨
      (z ∈ lifts (2 * k + 1) p v ∧ ¬ p ∣ z))
    (hxv : liftO (2 * k + 1) v (!aOri (2 * k + 1) p v) cv ∉ BM.range)
    {cc : ℕ → ℕ} (hsel : GoodSel D p v cv lam cc)
    (hgcd : ¬ p ∣ (∑ x ∈ range (2 * k + 1), Lx k lam cc x) / (2 * k + 1)) :
    ∃ D' : Decomp (p * (2 * k + 1)),
      (∃ s, ∀ z ∈ lifts (2 * k + 1) p u, ¬ p ∣ z → z ≠ s → D'.IsFree z) ∧
      (∃ s t, ∀ z ∈ lifts (2 * k + 1) p (rowAt k lam (2 * k)), ¬ p ∣ z → z ≠ s → z ≠ t →
        D'.IsFree z) ∧
      (∀ y, D.IsFree y → y ≠ u → y ≠ rowAt k lam (2 * k) → y ≠ v →
        ∃ s, ∀ z ∈ lifts (2 * k + 1) p y, ¬ p ∣ z → z ≠ s → D'.IsFree z) := by
  have hG := Gblk_good S.hk1 S.hp S.hp2 S.hlam hsel.1 hsel.2.1 hgcd
  have hle : ∀ r : ZMod (2 * k + 1), ((lam : ZMod (2 * k + 1))⁻¹ * r).val ≤ 2 * k :=
    fun r => Nat.le_of_lt_succ (ZMod.val_lt _)
  obtain ⟨D', hD'⟩ := exists_decomp_intro (oddM k) S.hp S.hp2 S.hpm D S.hv (Gblk k p lam cc) BM
    hG hBM (fun r _ _ _ h => S.hGF hsel (hle r) h) (fun r _ _ _ hc1 h => S.hGB hsel (hle r) hc1 h)
    (fun r r' => S.hGM hsel hBMsub hxv (hle r) r')
    (fun z hz => (hBMsub z hz).imp id fun h => h.1) hBMcov (S.hcovF hsel) (S.hcovB hsel)
    (S.hcovA hsel)
  -- a lift of a free row `y ≠ v` that is not used by `G` is free
  have key : ∀ y, D.IsFree y → y ≠ v → ∀ z ∈ lifts (2 * k + 1) p y,
      (∀ x ≤ 2 * k, rowAt k lam x = y → Lx k lam cc x = z → False) → D'.IsFree z := by
    intro y hy hyv z hz hno
    refine hD' y hy hyv z hz fun hzG => ?_
    obtain ⟨x, hx, rfl⟩ := (mem_Gblk_range S.hlam).mp hzG
    exact hno x hx (S.rowAt_of_mem_lifts hx (hsel.1 x hx).2 hy hz) rfl
  refine ⟨D', ⟨Lx k lam cc ((k + 1) / 2), fun z hz hpz hzs => key u S.hu S.hvu.symm z hz ?_⟩,
    ?_, ?_⟩
  · rintro x hx hrow rfl
    exact hzs (by rw [S.acc_u hsel hx hrow hpz])
  · obtain ⟨s, t, hst⟩ := S.acc_u' hsel
    refine ⟨s, t, fun z hz hpz hzs hzt => key _ S.hu' (Ne.symm S.hvu') z hz ?_⟩
    rintro x hx hrow rfl
    rcases hst x hx hrow hpz with h | h
    · exact hzs h
    · exact hzt h
  · intro y hy hyu hyu' hyv
    obtain ⟨s, hs⟩ := S.acc_other hsel hy hyu hyu'
    refine ⟨s, fun z hz hpz hzs => key y hy hyv z hz ?_⟩
    rintro x hx hrow rfl
    exact hzs (hs x hx hrow hpz)

end Setup

/-! ### `INTRO(p)` -/

/-- The scaling `λ = ±2u` of the Anchor Lemma: the `+k` move lands on the row `u` with the
orientation of the A-element of `u`, and the `+1` move on the row `fold m (2u)`. -/
theorem exists_lam {k p u : ℕ} (hk : 2 ≤ k) (hu1 : 1 ≤ u) (huk : u ≤ k)
    (hcop : Nat.Coprime u (2 * k + 1)) :
    ∃ lam, Nat.Coprime lam (2 * k + 1) ∧ rowAt k lam 0 = u ∧
      oriAt k lam 0 = aOri (2 * k + 1) p u ∧ rowAt k lam (2 * k) = fold (2 * k + 1) (2 * u) := by
  obtain ⟨-, -, -, -, hc2, hfold2, hmod2, hlt2, hc3, hfold3, hfold3', hmod3⟩ :=
    anchor hk hu1 huk hcop
  have hk1 : 1 ≤ k := by omega
  have hrow0 : ∀ lam, rowAt k lam 0 = fold (2 * k + 1) (lam * k) := fun lam => by
    rw [rowAt, res, mv_zero hk1, Int.cast_natCast, ← Nat.cast_mul, ZMod.val_natCast, fold_mod]
  have hori0 : ∀ lam, oriAt k lam 0 = decide (lam * k % (2 * k + 1) ≤ k) := fun lam => by
    rw [oriAt, res, mv_zero hk1, Int.cast_natCast, ← Nat.cast_mul, ZMod.val_natCast]
  have hrowl : ∀ lam, rowAt k lam (2 * k) = fold (2 * k + 1) lam := fun lam => by
    rw [rowAt, res, mv_last hk1, Int.cast_one, mul_one, ZMod.val_natCast, fold_mod]
  cases ha : aOri (2 * k + 1) p u
  · refine ⟨2 * u, hc2, by rw [hrow0, hfold2], ?_, hrowl _⟩
    rw [hori0, hmod2, decide_eq_false (by omega)]
  · refine ⟨2 * k + 1 - 2 * u, hc3, by rw [hrow0, hfold3], ?_, by rw [hrowl, hfold3']⟩
    rw [hori0, hmod3, decide_eq_true huk]

/-- The reserved lift of the M-row, written as a lift with orientation opposite to `A(v)`. -/
theorem exists_cv {m p v x : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpm : ¬ p ∣ m) (hm : Odd m)
    (hv1 : 1 ≤ v) (hvk : v ≤ (m - 1) / 2) (hx : OppOrientToA m p v x) :
    ∃ cv, ValidC p (!aOri m p v) cv ∧ liftO m v (!aOri m p v) cv = x := by
  rcases hx with ⟨⟨c, hc, rfl⟩, a, ⟨ca, hca1, hca, rfl⟩, hpa⟩ |
    ⟨⟨c, hc1, hc, rfl⟩, a, ⟨ca, hca, rfl⟩, hpa⟩
  · have hA := (eq_aLift_of_dvd (o := false) hp hp2 hpm hm hv1 hvk ⟨hca, fun _ => hca1⟩
      hpa).1
    rw [← hA]
    exact ⟨c, ⟨hc, fun h => absurd h (by decide)⟩, rfl⟩
  · have hA := (eq_aLift_of_dvd (o := true) hp hp2 hpm hm hv1 hvk
      ⟨hca, fun h => absurd h (by decide)⟩ hpa).1
    rw [← hA]
    exact ⟨c, ⟨hc, fun _ => hc1⟩, rfl⟩

/-- **INTRO(p).** Let `m ≥ 5` be odd, `p ≥ 5` a prime with `p ∤ m`, `D` a decomposition of
`T_m`, `u` and `u' = fold m (2u)` free rows (anchor), `v ∉ {u, u'}` a free row with an M-block
(Theorem M), and either `p ≥ 7` (the gcd fix uses `u`) or a fourth free row `g` (the gcd fix
uses `g`). Then `T_{pm}` has a decomposition `D'` in which

* every lift of `u` prime to `p`, except one, is free;
* every lift of `u'` prime to `p`, except two, is free;
* for every other free row `y ≠ v`, every lift prime to `p`, except one, is free. -/
theorem exists_introDecomp {m p : ℕ} (hm_odd : Odd m) (hm5 : 5 ≤ m) (hp : p.Prime)
    (hp5 : 5 ≤ p) (hpm : ¬ p ∣ m) (D : Decomp m) {u v g : ℕ} (hu : D.IsFree u)
    (hu' : D.IsFree (fold m (2 * u))) (hv : D.IsFree v) (hvu : v ≠ u)
    (hvu' : v ≠ fold m (2 * u)) (hM : MBlockSpec m p v)
    (hfix : 7 ≤ p ∨ (D.IsFree g ∧ g ≠ u ∧ g ≠ fold m (2 * u) ∧ g ≠ v)) :
    ∃ D' : Decomp (p * m),
      (∃ s, ∀ z ∈ lifts m p u, ¬ p ∣ z → z ≠ s → D'.IsFree z) ∧
      (∃ s t, ∀ z ∈ lifts m p (fold m (2 * u)), ¬ p ∣ z → z ≠ s → z ≠ t → D'.IsFree z) ∧
      (∀ y, D.IsFree y → y ≠ u → y ≠ fold m (2 * u) → y ≠ v →
        ∃ s, ∀ z ∈ lifts m p y, ¬ p ∣ z → z ≠ s → D'.IsFree z) := by
  obtain ⟨k, rfl⟩ := hm_odd
  have hk : 2 ≤ k := by omega
  have hp2 : p ≠ 2 := by omega
  obtain ⟨hu1, huk, -⟩ := Decomp.isFree_iff.mp hu
  have huk' : u ≤ k := by have := halfM k; omega
  obtain ⟨lam, hlam, hrow0, hori0, hrowl⟩ := exists_lam (p := p) hk hu1 huk' hu.coprime
  obtain ⟨BM, -, hBMgood, hBMcov, hBMsub, xv, -, -, hxvr, hopp⟩ := hM
  obtain ⟨hv1, hvk, -⟩ := Decomp.isFree_iff.mp hv
  obtain ⟨cv, hcv, rfl⟩ := exists_cv hp hp2 hpm (oddM k) hv1 hvk hopp
  rw [← hrowl] at hu' hvu' hfix ⊢
  have S : Setup k p D u v cv lam :=
    ⟨hk, hp, hp5, hpm, hlam, hu, hrow0, hori0, hu', hv, hvu, hvu', hcv⟩
  have hsel : ∃ cc, GoodSel D p v cv lam cc ∧
      ¬ p ∣ (∑ x ∈ range (2 * k + 1), Lx k lam cc x) / (2 * k + 1) := by
    rcases hfix with hp7 | ⟨hg, hgu, hgu', hgv⟩
    · refine S.exists_good_of_two S.goodSel_base (S.goodSel_update_u hp7) (by omega) ?_
      have hx₀ : (k + 1) / 2 = (k + 1) / 2 ∨ (k + 1) / 2 = 2 * k := Or.inl rfl
      unfold ccBase
      rw [ite_eq_left hx₀, rowAt_jump S.hk1, oriAt_jump S.hk1, hrow0, hori0,
        prim_aOri hu.not_uses]
      exact alt2_ne_alt S.hh
    · obtain ⟨hg1, hgk, hgU⟩ := Decomp.isFree_iff.mp hg
      obtain ⟨x₀, hx₀, hr₀, ho₀⟩ := exists_regular hk hlam hg1 (by have := halfM k; omega)
        (!aOri (2 * k + 1) p g) (Or.inl (hrow0 ▸ hgu))
      refine S.exists_good_of_two S.goodSel_base
        (S.goodSel_update_g hg hgu hgu' hgv hx₀ hr₀ ho₀) (regular_le hx₀) ?_
      have e := (mem_regular_iff (regular_le hx₀)).mp hx₀
      unfold ccBase
      rw [ite_eq_right e, hr₀, ho₀, prim_other hgU hgv (Bool.not_ne_self _)]
      have := S.hh
      omega
  obtain ⟨cc, hcc, hgcd⟩ := hsel
  exact S.finish hBMgood hBMcov hBMsub hxvr hcc hgcd

end AutoMath.OpenDiscovery.SquareFree
