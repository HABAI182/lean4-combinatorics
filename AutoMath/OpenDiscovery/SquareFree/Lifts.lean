import AutoMath.OpenDiscovery.Constructive

/-!
# Lifts of rows from `T_m` to `T_{pm}`

Let `p` be an odd prime, `m` odd, `n = p * m`, `H = (n - 1) / 2`, `k = (m - 1) / 2` and
`h = (p - 1) / 2`, so that `H = h * m + k`. A *row* is an integer `y ∈ [1, k]`. Its *lifts* are

* the forward lifts `y + c * m` for `0 ≤ c ≤ h`, and
* the backward lifts `c * m - y` for `1 ≤ c ≤ h`.

## Main results

* `half_mul` — `(p * m - 1) / 2 = h * m + k`.
* `fwdLift_mem`, `bwdLift_mem` — lifts lie in `[1, H]`.
* `fwdLift_inj`, `bwdLift_inj`, `fwdLift_ne_bwdLift`, `not_dvd_fwdLift`, `not_dvd_bwdLift` —
  the lifts of all rows and the multiples of `m` are pairwise distinct.
* `mem_Icc_cases` — every `x ∈ [1, H]` is a multiple `c * m` (`1 ≤ c ≤ h`) or a lift of the row
  `fold m x`, and `fold_of_mem_lifts` — the row of a lift is unique.
* `coprime_fwdLift_iff`, `coprime_bwdLift_iff` — `gcd (x, m) = gcd (y, m)` for lifts `x` of `y`.
* `card_lifts`, `existsUnique_dvd_lifts`, `card_filter_not_dvd_lifts`,
  `coprime_mul_of_mem_lifts` — the A-element: exactly one of the `p` lifts is divisible by `p`.
* `image_fold_two_mul_lifts`, `injOn_fold_two_mul_lifts`, `bijOn_fold_two_mul_lifts`,
  `dvd_fold_two_mul_iff` — doubling-and-folding is a bijection from the lifts of `y` onto the
  lifts of `fold m (2 * y)` that preserves divisibility by `p`.
-/

namespace AutoMath.OpenDiscovery.SquareFree

open Finset

/-- The row of `x` modulo `m`: the representative of `± x (mod m)` in `[0, m / 2]`. -/
def fold (m x : ℕ) : ℕ := min (x % m) (m - x % m)

/-- The forward lift `y + c * m` of the row `y`. -/
def fwdLift (m y c : ℕ) : ℕ := y + c * m

/-- The backward lift `c * m - y` of the row `y`. -/
def bwdLift (m y c : ℕ) : ℕ := c * m - y

/-- The `p` lifts of the row `y`: forward for `c ∈ [0, h]`, backward for `c ∈ [1, h]`. -/
def lifts (m p y : ℕ) : Finset ℕ :=
  (range ((p - 1) / 2 + 1)).image (fwdLift m y) ∪ (Icc 1 ((p - 1) / 2)).image (bwdLift m y)

variable {m p y c : ℕ}

/-! ### Arithmetic of lifts -/

theorem half_mul (hp : Odd p) (hm : Odd m) :
    (p * m - 1) / 2 = (p - 1) / 2 * m + (m - 1) / 2 := by
  obtain ⟨h, rfl⟩ := hp
  obtain ⟨k, rfl⟩ := hm
  have e1 : (2 * h + 1 - 1) / 2 = h := by omega
  have e2 : (2 * k + 1 - 1) / 2 = k := by omega
  have e3 : (2 * h + 1) * (2 * k + 1) = 2 * (h * (2 * k + 1)) + 2 * k + 1 := by ring
  rw [e1, e2, e3]
  omega

theorem mem_lifts {x : ℕ} : x ∈ lifts m p y ↔
    (∃ c ≤ (p - 1) / 2, fwdLift m y c = x) ∨
      ∃ c, 1 ≤ c ∧ c ≤ (p - 1) / 2 ∧ bwdLift m y c = x := by
  simp only [lifts, mem_union, mem_image, mem_range, mem_Icc, Nat.lt_succ_iff, and_assoc]

theorem fwdLift_mod (hy : y < m) (c : ℕ) : fwdLift m y c % m = y := by
  rw [fwdLift, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy]

theorem bwdLift_eq (hy : y ≤ m) (hc : 1 ≤ c) : bwdLift m y c = m - y + (c - 1) * m := by
  obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  rw [bwdLift, Nat.add_sub_cancel, add_one_mul]
  omega

theorem bwdLift_mod (hy1 : 1 ≤ y) (hy : y ≤ m) (hc : 1 ≤ c) : bwdLift m y c % m = m - y := by
  rw [bwdLift_eq hy hc, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

theorem bwdLift_add (hy : y ≤ m) (hc : 1 ≤ c) : bwdLift m y c + y = c * m := by
  have := bwdLift_eq hy hc
  obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  rw [Nat.add_sub_cancel] at this
  rw [this, add_one_mul]
  omega

theorem fwdLift_mem (hp : Odd p) (hm : Odd m) (hy1 : 1 ≤ y) (hyk : y ≤ (m - 1) / 2)
    (hc : c ≤ (p - 1) / 2) : 1 ≤ fwdLift m y c ∧ fwdLift m y c ≤ (p * m - 1) / 2 := by
  rw [half_mul hp hm, fwdLift]
  have := Nat.mul_le_mul_right m hc
  omega

theorem bwdLift_mem (hp : Odd p) (hm : Odd m) (hy1 : 1 ≤ y) (hyk : y ≤ (m - 1) / 2)
    (hc1 : 1 ≤ c) (hc : c ≤ (p - 1) / 2) :
    1 ≤ bwdLift m y c ∧ bwdLift m y c ≤ (p * m - 1) / 2 := by
  have hm' := Nat.odd_iff.mp hm
  have hadd := bwdLift_add (m := m) (y := y) (by omega) hc1
  have h1 := Nat.mul_le_mul_right m hc
  have h2 := Nat.mul_le_mul_right m hc1
  rw [one_mul] at h2
  rw [half_mul hp hm]
  omega

theorem fwdLift_inj {y₁ y₂ c₁ c₂ : ℕ} (hy₁ : y₁ < m) (hy₂ : y₂ < m)
    (h : fwdLift m y₁ c₁ = fwdLift m y₂ c₂) : y₁ = y₂ ∧ c₁ = c₂ := by
  have hy : y₁ = y₂ := by rw [← fwdLift_mod hy₁ c₁, h, fwdLift_mod hy₂]
  subst hy
  refine ⟨rfl, Nat.eq_of_mul_eq_mul_right (by omega : 0 < m) ?_⟩
  unfold fwdLift at h
  omega

theorem bwdLift_inj {y₁ y₂ c₁ c₂ : ℕ} (hy₁ : 1 ≤ y₁) (hy₁' : y₁ ≤ m) (hy₂ : 1 ≤ y₂)
    (hy₂' : y₂ ≤ m) (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂) (h : bwdLift m y₁ c₁ = bwdLift m y₂ c₂) :
    y₁ = y₂ ∧ c₁ = c₂ := by
  have hy : y₁ = y₂ := by
    have := bwdLift_mod hy₁ hy₁' hc₁
    rw [h, bwdLift_mod hy₂ hy₂' hc₂] at this
    omega
  subst hy
  refine ⟨rfl, Nat.eq_of_mul_eq_mul_right (by omega : 0 < m) ?_⟩
  rw [← bwdLift_add hy₁' hc₁, ← bwdLift_add hy₁' hc₂, h]

theorem fwdLift_ne_bwdLift (hm : Odd m) {y₁ y₂ c₁ c₂ : ℕ} (hy₁ : y₁ ≤ (m - 1) / 2)
    (hy₂ : 1 ≤ y₂) (hy₂' : y₂ ≤ (m - 1) / 2) (hc₂ : 1 ≤ c₂) :
    fwdLift m y₁ c₁ ≠ bwdLift m y₂ c₂ := by
  have hm' := Nat.odd_iff.mp hm
  intro h
  have h1 := fwdLift_mod (show y₁ < m by omega) c₁
  rw [h, bwdLift_mod hy₂ (by omega) hc₂] at h1
  omega

theorem not_dvd_fwdLift (hy1 : 1 ≤ y) (hy : y < m) (c : ℕ) : ¬ m ∣ fwdLift m y c := by
  rw [Nat.dvd_iff_mod_eq_zero, fwdLift_mod hy]
  omega

theorem not_dvd_bwdLift (hy1 : 1 ≤ y) (hy : y < m) (hc : 1 ≤ c) : ¬ m ∣ bwdLift m y c := by
  rw [Nat.dvd_iff_mod_eq_zero, bwdLift_mod hy1 hy.le hc]
  omega

/-! ### `fold` -/

theorem fold_fwdLift (hm : Odd m) (hyk : y ≤ (m - 1) / 2) (c : ℕ) : fold m (fwdLift m y c) = y := by
  have hm' := Nat.odd_iff.mp hm
  rw [fold, fwdLift_mod (by omega)]
  omega

theorem fold_bwdLift (hm : Odd m) (hy1 : 1 ≤ y) (hyk : y ≤ (m - 1) / 2) (hc : 1 ≤ c) :
    fold m (bwdLift m y c) = y := by
  have hm' := Nat.odd_iff.mp hm
  rw [fold, bwdLift_mod hy1 (by omega) hc]
  omega

theorem fold_of_mem_lifts (hm : Odd m) (hy1 : 1 ≤ y) (hyk : y ≤ (m - 1) / 2) {x : ℕ}
    (hx : x ∈ lifts m p y) : fold m x = y := by
  rcases mem_lifts.mp hx with ⟨c, -, rfl⟩ | ⟨c, hc, -, rfl⟩
  · exact fold_fwdLift hm hyk c
  · exact fold_bwdLift hm hy1 hyk hc

theorem fold_le (hm : Odd m) (x : ℕ) : fold m x ≤ (m - 1) / 2 := by
  have hm' := Nat.odd_iff.mp hm
  unfold fold
  omega

theorem one_le_fold (hm0 : 0 < m) (hx : ¬ m ∣ x) : 1 ≤ fold m x := by
  rw [Nat.dvd_iff_mod_eq_zero] at hx
  have : x % m < m := Nat.mod_lt _ hm0
  unfold fold
  omega

/-- `fold m` only depends on `x` up to sign modulo `m`. -/
theorem fold_congr {x z : ℕ} (h : (x : ZMod m) = z ∨ (x : ZMod m) = -(z : ZMod m)) :
    fold m x = fold m z := by
  rcases h with h | h
  · rw [ZMod.natCast_eq_natCast_iff'] at h
    rw [fold, fold, h]
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [fold, Nat.mod_zero, zero_tsub, Nat.min_zero]
    · have hz : ((z % m : ℕ) : ZMod m) = z := ZMod.natCast_mod z m
      have hx : ((x % m : ℕ) : ZMod m) = x := ZMod.natCast_mod x m
      have hzm := Nat.mod_lt z hm
      have hxm := Nat.mod_lt x hm
      have hsum : (((x % m + z % m : ℕ) : ℕ) : ZMod m) = 0 := by
        push_cast
        rw [hx, hz, h, neg_add_cancel]
      rw [ZMod.natCast_eq_zero_iff] at hsum
      obtain ⟨t, ht⟩ := hsum
      have ht2 : t < 2 := by
        by_contra hlt
        have := Nat.mul_le_mul_left m (show 2 ≤ t by omega)
        omega
      unfold fold
      rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl <;> omega

/-! ### Partition of `[1, H]` -/

/-- Every `x ∈ [1, H]` is a multiple `c * m` with `1 ≤ c ≤ h`, or a lift of the row `fold m x`. -/
theorem mem_Icc_cases (hp : Odd p) (hm : Odd m) {x : ℕ} (hx1 : 1 ≤ x)
    (hx : x ≤ (p * m - 1) / 2) :
    (∃ c, 1 ≤ c ∧ c ≤ (p - 1) / 2 ∧ x = c * m) ∨
      (¬ m ∣ x ∧ 1 ≤ fold m x ∧ fold m x ≤ (m - 1) / 2 ∧ x ∈ lifts m p (fold m x)) := by
  have hm' := Nat.odd_iff.mp hm
  rw [half_mul hp hm] at hx
  have hdiv := Nat.mod_add_div x m
  have hmod := Nat.mod_lt x (show 0 < m by omega)
  generalize x / m = q at hdiv
  rw [Nat.mul_comm] at hdiv
  by_cases hdvd : m ∣ x
  · left
    have h0 : x % m = 0 := Nat.mod_eq_zero_of_dvd hdvd
    refine ⟨q, ?_, ?_, by omega⟩
    · by_contra h
      have : q = 0 := by omega
      rw [this, zero_mul] at hdiv
      omega
    · by_contra h
      have := Nat.mul_le_mul_right m (show (p - 1) / 2 + 1 ≤ q by omega)
      rw [add_one_mul] at this
      omega
  · right
    refine ⟨hdvd, one_le_fold (by omega) hdvd, fold_le hm x, mem_lifts.mpr ?_⟩
    have h0 : x % m ≠ 0 := fun h => hdvd (Nat.dvd_of_mod_eq_zero h)
    by_cases hr : x % m ≤ (m - 1) / 2
    · left
      have hf : fold m x = x % m := by unfold fold; omega
      refine ⟨q, ?_, ?_⟩
      · by_contra h
        have := Nat.mul_le_mul_right m (show (p - 1) / 2 + 1 ≤ q by omega)
        rw [add_one_mul] at this
        omega
      · rw [hf, fwdLift]
        omega
    · right
      have hf : fold m x = m - x % m := by unfold fold; omega
      refine ⟨q + 1, by omega, ?_, ?_⟩
      · by_contra h
        have := Nat.mul_le_mul_right m (show (p - 1) / 2 ≤ q by omega)
        omega
      · rw [hf, bwdLift, add_one_mul]
        omega

/-! ### Coprimality -/

theorem coprime_fwdLift_iff : Nat.Coprime (fwdLift m y c) m ↔ Nat.Coprime y m :=
  Nat.coprime_add_mul_right_left y m c

theorem coprime_bwdLift_iff (hy : y ≤ m) (hc : 1 ≤ c) :
    Nat.Coprime (bwdLift m y c) m ↔ Nat.Coprime y m := by
  have h := bwdLift_add hy hc
  have hneg : ((bwdLift m y c : ℕ) : ZMod m) = -(y : ZMod m) := by
    have h' := congrArg (Nat.cast : ℕ → ZMod m) h
    push_cast at h'
    rw [ZMod.natCast_self, mul_zero] at h'
    exact eq_neg_of_add_eq_zero_left h'
  rw [← ZMod.isUnit_iff_coprime, ← ZMod.isUnit_iff_coprime, hneg, IsUnit.neg_iff]

/-! ### Counting lifts -/

theorem card_lifts (hm : Odd m) (hp : Odd p) (hy1 : 1 ≤ y) (hyk : y ≤ (m - 1) / 2) :
    (lifts m p y).card = p := by
  have hm' := Nat.odd_iff.mp hm
  have hp' := Nat.odd_iff.mp hp
  rw [lifts, card_union_of_disjoint, card_image_of_injOn, card_image_of_injOn, card_range,
    Nat.card_Icc]
  · omega
  · intro c₁ hc₁ c₂ hc₂ h
    simp only [coe_Icc, Set.mem_Icc] at hc₁ hc₂
    exact (bwdLift_inj hy1 (by omega) hy1 (by omega) hc₁.1 hc₂.1 h).2
  · intro c₁ _ c₂ _ h
    exact (fwdLift_inj (by omega) (by omega) h).2
  · rw [disjoint_left]
    intro x hx hx'
    simp only [mem_image, mem_range, mem_Icc] at hx hx'
    obtain ⟨c₁, -, rfl⟩ := hx
    obtain ⟨c₂, ⟨hc₂, -⟩, h⟩ := hx'
    exact fwdLift_ne_bwdLift hm hyk hy1 hyk hc₂ h.symm

theorem mem_Icc_of_mem_lifts (hm : Odd m) (hp : Odd p) (hy1 : 1 ≤ y) (hyk : y ≤ (m - 1) / 2)
    {x : ℕ} (hx : x ∈ lifts m p y) : 1 ≤ x ∧ x ≤ (p * m - 1) / 2 := by
  rcases mem_lifts.mp hx with ⟨c, hc, rfl⟩ | ⟨c, hc1, hc, rfl⟩
  · exact fwdLift_mem hp hm hy1 hyk hc
  · exact bwdLift_mem hp hm hy1 hyk hc1 hc

theorem coprime_of_mem_lifts (hm : Odd m) (hyk : y ≤ (m - 1) / 2) {x : ℕ}
    (hx : x ∈ lifts m p y) : Nat.Coprime x m ↔ Nat.Coprime y m := by
  have hm' := Nat.odd_iff.mp hm
  rcases mem_lifts.mp hx with ⟨c, -, rfl⟩ | ⟨c, hc1, -, rfl⟩
  · exact coprime_fwdLift_iff
  · exact coprime_bwdLift_iff (by omega) hc1

/-! ### The A-element -/

theorem eq_zero_of_dvd_mul {a : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) (h : p ∣ a * m) (ha : a < p) :
    a = 0 :=
  Nat.eq_zero_of_dvd_of_lt (((Nat.Prime.dvd_mul hp).mp h).resolve_right hpm) ha

/-- Some lift of every row is divisible by `p`. -/
theorem exists_dvd_lifts (hp : p.Prime) (hp2 : p ≠ 2) (hpm : ¬ p ∣ m) (hm : Odd m)
    (hy1 : 1 ≤ y) (hyk : y ≤ (m - 1) / 2) : ∃ x ∈ lifts m p y, p ∣ x := by
  have hm' := Nat.odd_iff.mp hm
  have hp' := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have : NeZero p := ⟨hp.ne_zero⟩
  have hcop : Nat.Coprime m p := ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpm).symm
  set c₀ := ((-(y : ZMod p)) * (m : ZMod p)⁻¹).val with hc₀
  have hcz : ((y + c₀ * m : ℕ) : ZMod p) = 0 := by
    push_cast
    rw [hc₀, ZMod.natCast_zmod_val, mul_assoc, mul_comm ((m : ZMod p)⁻¹),
      ZMod.coe_mul_inv_eq_one m hcop, mul_one, add_neg_cancel]
  rw [ZMod.natCast_eq_zero_iff] at hcz
  have hlt : c₀ < p := ZMod.val_lt _
  by_cases hch : c₀ ≤ (p - 1) / 2
  · exact ⟨fwdLift m y c₀, mem_lifts.mpr (Or.inl ⟨c₀, hch, rfl⟩), hcz⟩
  · refine ⟨bwdLift m y (p - c₀), mem_lifts.mpr (Or.inr ⟨p - c₀, by omega, by omega, rfl⟩), ?_⟩
    have hsum : bwdLift m y (p - c₀) + (y + c₀ * m) = p * m := by
      rw [← Nat.add_assoc, bwdLift_add (by omega) (by omega), ← Nat.add_mul,
        Nat.sub_add_cancel hlt.le]
    exact (Nat.dvd_add_left hcz).mp (hsum ▸ dvd_mul_right p m)

/-- At most one lift of a row is divisible by `p`. -/
theorem dvd_lifts_unique (hp : p.Prime) (hp2 : p ≠ 2) (hpm : ¬ p ∣ m) (hm : Odd m)
    (hy1 : 1 ≤ y) (hyk : y ≤ (m - 1) / 2) {x₁ x₂ : ℕ} (hx₁ : x₁ ∈ lifts m p y)
    (hx₂ : x₂ ∈ lifts m p y) (h₁ : p ∣ x₁) (h₂ : p ∣ x₂) : x₁ = x₂ := by
  have hm' := Nat.odd_iff.mp hm
  have hp' := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  -- two lifts of the same orientation
  have same : ∀ {c₁ c₂ : ℕ}, c₁ ≤ c₂ → c₂ ≤ (p - 1) / 2 → (∀ e, c₁ * m + e = c₂ * m →
      p ∣ e) → c₁ = c₂ := by
    intro c₁ c₂ hle hc₂ he
    have hmul : c₁ * m + (c₂ - c₁) * m = c₂ * m := by
      rw [← Nat.add_mul, Nat.add_sub_cancel' hle]
    have := eq_zero_of_dvd_mul hp hpm (he _ hmul) (by omega)
    omega
  rcases mem_lifts.mp hx₁ with ⟨c₁, hc₁, rfl⟩ | ⟨c₁, hc₁1, hc₁, rfl⟩ <;>
    rcases mem_lifts.mp hx₂ with ⟨c₂, hc₂, rfl⟩ | ⟨c₂, hc₂1, hc₂, rfl⟩
  · rcases le_total c₁ c₂ with hle | hle
    · rw [same hle hc₂ fun e he => (Nat.dvd_add_right h₁).mp (by
        rw [fwdLift] at h₂ ⊢; rwa [Nat.add_assoc, he])]
    · rw [same hle hc₁ fun e he => (Nat.dvd_add_right h₂).mp (by
        rw [fwdLift] at h₁ ⊢; rwa [Nat.add_assoc, he])]
  · exfalso
    have hs : fwdLift m y c₁ + bwdLift m y c₂ = (c₁ + c₂) * m := by
      have := bwdLift_add (m := m) (y := y) (by omega) hc₂1
      rw [fwdLift, Nat.add_mul]
      omega
    have := eq_zero_of_dvd_mul hp hpm (hs ▸ dvd_add h₁ h₂) (by omega)
    omega
  · exfalso
    have hs : fwdLift m y c₂ + bwdLift m y c₁ = (c₂ + c₁) * m := by
      have := bwdLift_add (m := m) (y := y) (by omega) hc₁1
      rw [fwdLift, Nat.add_mul]
      omega
    have := eq_zero_of_dvd_mul hp hpm (hs ▸ dvd_add h₂ h₁) (by omega)
    omega
  · have key : ∀ {a b : ℕ}, 1 ≤ a → a ≤ b → b ≤ (p - 1) / 2 → p ∣ bwdLift m y a →
        p ∣ bwdLift m y b → a = b := by
      intro a b ha hab hb hda hdb
      refine same hab hb fun e he => ?_
      have h1 := bwdLift_add (m := m) (y := y) (by omega) ha
      have h2 := bwdLift_add (m := m) (y := y) (by omega) (show 1 ≤ b by omega)
      have h3 : bwdLift m y b = bwdLift m y a + e := by omega
      exact (Nat.dvd_add_right hda).mp (h3 ▸ hdb)
    rcases le_total c₁ c₂ with hle | hle
    · rw [key hc₁1 hle hc₂ h₁ h₂]
    · rw [key hc₂1 hle hc₁ h₂ h₁]

/-- **A-element.** Exactly one of the `p` lifts of a row is divisible by `p`. -/
theorem existsUnique_dvd_lifts (hp : p.Prime) (hp2 : p ≠ 2) (hpm : ¬ p ∣ m) (hm : Odd m)
    (hy1 : 1 ≤ y) (hyk : y ≤ (m - 1) / 2) : ∃! x, x ∈ lifts m p y ∧ p ∣ x := by
  obtain ⟨x, hx, hpx⟩ := exists_dvd_lifts hp hp2 hpm hm hy1 hyk
  exact ⟨x, ⟨hx, hpx⟩, fun x' ⟨hx', hpx'⟩ =>
    dvd_lifts_unique hp hp2 hpm hm hy1 hyk hx' hx hpx' hpx⟩

/-- The `p - 1` lifts other than the A-element are prime to `p`. -/
theorem card_filter_not_dvd_lifts (hp : p.Prime) (hp2 : p ≠ 2) (hpm : ¬ p ∣ m) (hm : Odd m)
    (hy1 : 1 ≤ y) (hyk : y ≤ (m - 1) / 2) :
    ((lifts m p y).filter (fun x => ¬ p ∣ x)).card = p - 1 := by
  obtain ⟨a, ⟨ha, hpa⟩, huniq⟩ := existsUnique_dvd_lifts hp hp2 hpm hm hy1 hyk
  have h1 : (lifts m p y).filter (fun x => p ∣ x) = {a} := by
    ext x
    simp only [mem_filter, mem_singleton]
    exact ⟨fun hx => huniq x hx, fun hx => hx ▸ ⟨ha, hpa⟩⟩
  have h2 := card_filter_add_card_filter_not (s := lifts m p y) (fun x => p ∣ x)
  rw [h1, card_singleton, card_lifts hm (hp.odd_of_ne_two hp2) hy1 hyk] at h2
  omega

theorem coprime_mul_of_mem_lifts (hp : p.Prime) (hm : Odd m) (hyk : y ≤ (m - 1) / 2)
    (hcop : Nat.Coprime y m) {x : ℕ} (hx : x ∈ lifts m p y) (hpx : ¬ p ∣ x) :
    Nat.Coprime x (p * m) :=
  Nat.Coprime.mul_right ((Nat.coprime_comm).mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpx))
    ((coprime_of_mem_lifts hm hyk hx).mpr hcop)

/-! ### Doubling and folding -/

theorem fold_two_mul_eq (hp : Odd p) (hm : Odd m) {x : ℕ} (hx : x ≤ (p * m - 1) / 2) :
    fold (p * m) (2 * x) = min (2 * x) (p * m - 2 * x) := by
  have hn := Nat.odd_iff.mp (hp.mul hm)
  rw [fold, Nat.mod_eq_of_lt (by omega)]

theorem natCast_fold_two_mul (hp : Odd p) (hm : Odd m) {x : ℕ} (hx : x ≤ (p * m - 1) / 2) :
    ((fold (p * m) (2 * x) : ℕ) : ZMod m) = 2 * x ∨
      ((fold (p * m) (2 * x) : ℕ) : ZMod m) = -(2 * x : ZMod m) := by
  have hn := Nat.odd_iff.mp (hp.mul hm)
  rw [fold_two_mul_eq hp hm hx]
  rcases le_total (2 * x) (p * m - 2 * x) with h | h
  · left
    rw [min_eq_left h]
    push_cast
    rfl
  · right
    rw [min_eq_right h, Nat.cast_sub (by omega)]
    push_cast
    rw [ZMod.natCast_self, mul_zero, zero_sub]

theorem natCast_mem_lifts (hm : Odd m) (hyk : y ≤ (m - 1) / 2) {x : ℕ}
    (hx : x ∈ lifts m p y) : (x : ZMod m) = y ∨ (x : ZMod m) = -(y : ZMod m) := by
  have hm' := Nat.odd_iff.mp hm
  rcases mem_lifts.mp hx with ⟨c, -, rfl⟩ | ⟨c, hc1, -, rfl⟩
  · left
    simp [fwdLift]
  · right
    have h' := congrArg (Nat.cast : ℕ → ZMod m) (bwdLift_add (y := y) (show y ≤ m by omega) hc1)
    push_cast at h'
    rw [ZMod.natCast_self, mul_zero] at h'
    exact eq_neg_of_add_eq_zero_left h'

theorem fold_fold_two_mul (hp : Odd p) (hm : Odd m) (hyk : y ≤ (m - 1) / 2) {x : ℕ}
    (hx : x ∈ lifts m p y) (hxH : x ≤ (p * m - 1) / 2) :
    fold m (fold (p * m) (2 * x)) = fold m (2 * y) := by
  apply fold_congr
  push_cast
  rcases natCast_fold_two_mul hp hm hxH with h | h <;> rw [h] <;>
    rcases natCast_mem_lifts hm hyk hx with h' | h' <;> rw [h']
  · exact Or.inl rfl
  · exact Or.inr (by ring)
  · exact Or.inr rfl
  · exact Or.inl (by ring)

theorem mapsTo_fold_two_mul (hp : Odd p) (hm : Odd m) (hy1 : 1 ≤ y) (hyk : y ≤ (m - 1) / 2)
    {x : ℕ} (hx : x ∈ lifts m p y) : fold (p * m) (2 * x) ∈ lifts m p (fold m (2 * y)) := by
  have hm' := Nat.odd_iff.mp hm
  have hn := Nat.odd_iff.mp (hp.mul hm)
  obtain ⟨hx1, hxH⟩ := mem_Icc_of_mem_lifts hm hp hy1 hyk hx
  have hz := fold_two_mul_eq hp hm hxH
  have hzH : 1 ≤ fold (p * m) (2 * x) ∧ fold (p * m) (2 * x) ≤ (p * m - 1) / 2 := by omega
  have hfold := fold_fold_two_mul hp hm hyk hx hxH
  rcases mem_Icc_cases hp hm hzH.1 hzH.2 with ⟨c, -, -, hc⟩ | ⟨-, -, -, hmem⟩
  · exfalso
    have h0 : fold m (fold (p * m) (2 * x)) = 0 := by
      rw [hc, fold, Nat.mul_mod_left]
      omega
    have h2 : 1 ≤ fold m (2 * y) := one_le_fold (by omega) fun hd => by
      have := Nat.le_of_dvd (by omega) hd
      omega
    omega
  · rwa [hfold] at hmem

theorem injOn_fold_two_mul (hp : Odd p) (hm : Odd m) {x₁ x₂ : ℕ} (hx₁ : 1 ≤ x₁)
    (hx₁' : x₁ ≤ (p * m - 1) / 2) (hx₂ : 1 ≤ x₂) (hx₂' : x₂ ≤ (p * m - 1) / 2)
    (h : fold (p * m) (2 * x₁) = fold (p * m) (2 * x₂)) : x₁ = x₂ := by
  have hn := Nat.odd_iff.mp (hp.mul hm)
  rw [fold_two_mul_eq hp hm hx₁', fold_two_mul_eq hp hm hx₂'] at h
  omega

theorem injOn_fold_two_mul_lifts (hp : Odd p) (hm : Odd m) (hy1 : 1 ≤ y)
    (hyk : y ≤ (m - 1) / 2) :
    Set.InjOn (fun x => fold (p * m) (2 * x)) (lifts m p y : Set ℕ) := by
  intro x₁ hx₁ x₂ hx₂ h
  obtain ⟨a₁, b₁⟩ := mem_Icc_of_mem_lifts hm hp hy1 hyk (mem_coe.mp hx₁)
  obtain ⟨a₂, b₂⟩ := mem_Icc_of_mem_lifts hm hp hy1 hyk (mem_coe.mp hx₂)
  exact injOn_fold_two_mul hp hm a₁ b₁ a₂ b₂ h

theorem one_le_fold_two_mul (hm : Odd m) (hy1 : 1 ≤ y) (hyk : y ≤ (m - 1) / 2) :
    1 ≤ fold m (2 * y) := by
  have hm' := Nat.odd_iff.mp hm
  refine one_le_fold (by omega) fun hd => ?_
  have := Nat.le_of_dvd (by omega) hd
  omega

/-- Doubling-and-folding maps the lifts of `y` onto the lifts of `fold m (2 * y)`. -/
theorem image_fold_two_mul_lifts (hp : Odd p) (hm : Odd m) (hy1 : 1 ≤ y)
    (hyk : y ≤ (m - 1) / 2) :
    (lifts m p y).image (fun x => fold (p * m) (2 * x)) = lifts m p (fold m (2 * y)) := by
  apply eq_of_subset_of_card_le
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    exact mapsTo_fold_two_mul hp hm hy1 hyk hx
  · rw [card_image_of_injOn (injOn_fold_two_mul_lifts hp hm hy1 hyk), card_lifts hm hp hy1 hyk,
      card_lifts hm hp (one_le_fold_two_mul hm hy1 hyk) (fold_le hm _)]

theorem bijOn_fold_two_mul_lifts (hp : Odd p) (hm : Odd m) (hy1 : 1 ≤ y)
    (hyk : y ≤ (m - 1) / 2) :
    Set.BijOn (fun x => fold (p * m) (2 * x)) (lifts m p y : Set ℕ)
      (lifts m p (fold m (2 * y)) : Set ℕ) := by
  refine ⟨fun x hx => mapsTo_fold_two_mul hp hm hy1 hyk (mem_coe.mp hx),
    injOn_fold_two_mul_lifts hp hm hy1 hyk, fun z hz => ?_⟩
  rw [mem_coe, ← image_fold_two_mul_lifts hp hm hy1 hyk, mem_image] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  exact ⟨x, hx, rfl⟩

/-- Doubling-and-folding preserves divisibility by the odd prime `p`; so it sends the A-element
of `y` to the A-element of `fold m (2 * y)`. -/
theorem dvd_fold_two_mul_iff (hp : p.Prime) (hp2 : p ≠ 2) (hm : Odd m) {x : ℕ}
    (hx : x ≤ (p * m - 1) / 2) : p ∣ fold (p * m) (2 * x) ↔ p ∣ x := by
  have hpo := hp.odd_of_ne_two hp2
  have hn := Nat.odd_iff.mp (hpo.mul hm)
  have h2 : p ∣ 2 * x ↔ p ∣ x := by
    refine ⟨fun h => ((Nat.Prime.dvd_mul hp).mp h).resolve_left fun h2 => ?_,
      fun h => dvd_mul_of_dvd_right h 2⟩
    have := Nat.le_of_dvd two_pos h2
    have := hp.two_le
    omega
  rw [fold_two_mul_eq hpo hm hx, ← h2]
  rcases le_total (2 * x) (p * m - 2 * x) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h]
    have hpd : p ∣ p * m - 2 * x + 2 * x := by
      rw [Nat.sub_add_cancel (by omega)]
      exact dvd_mul_right p m
    exact ⟨fun hd => (Nat.dvd_add_right hd).mp hpd, fun hd => (Nat.dvd_add_left hd).mp hpd⟩

end AutoMath.OpenDiscovery.SquareFree
