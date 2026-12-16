import AutoMath.OpenDiscovery.SquareFree.Zigzag

/-!
# The M-block (Theorem M)

Let `m ≥ 3` be odd, `p = 2h + 1` an odd prime with `p ∤ m`, and `v ∈ [1, (m - 1) / 2]` a row with
`gcd (v, m) = 1` and `p ∤ v`. Put `w = v · m⁻¹ ∈ ZMod p` (so `w ≠ 0`) and `W = w.val ∈ [1, 2h]`.

## Orientation lemma

In units of `m` (i.e. after multiplying by `m⁻¹` in `ZMod p`) the forward lift `v + c m`
(`0 ≤ c ≤ h`) has residue `w + c`, and the backward lift `c m - v` (`1 ≤ c ≤ h`) has residue
`c - w` (`natCast_fwdLift`, `natCast_bwdLift`). So a move `μ` is realised by a forward lift iff
`(μ - w).val ≤ h` and by a backward lift iff `1 ≤ (μ + w).val ≤ h` (`fwd_realizes_iff`,
`bwd_realizes_iff`). The A-element (the lift divisible by `p`) is the one with residue `0`, which
is never a move.

## Block assembly

A valid walk (`WalkValid`, from `Zigzag.lean`) together with an orientation of its `h + 1` extra
moves (`OrientValid`: every forward extra `μ` has `FA`, every backward extra has `BA`, a repeated
move gets both orientations, there are `F` forward extras with `2F - (h + 1) ∈ {±1, ±2}`)
yields a good `p`-block of `T_{pm}` (`exists_block_of_walk`): the designated move `j` becomes the
arc length `j m`, a forward extra `μ` the lift `v + c m` with `c ≡ μ - w`, and a backward extra
the lift `c m - v` with `c ≡ μ + w`. Its total is divisible by `p` (cycle property) and is
`≡ (2F - h - 1) v (mod m)`, hence prime to `m` for every odd `m`. It contains all of
`M = {m, 2m, …, hm}`, otherwise only non-A lifts of `v`, and it leaves a non-A lift of `v` of the
orientation opposite to the A-element unused.

## Theorem M

`exists_mBlock_of_prime_ge_11`: for every prime `p ≥ 11` and every admissible `v`, one of the ten
oriented templates (`T1`, `T2`, `T4`, `T5`, `T6`, `TC` with the case table of the blueprint)
applies. `exists_mBlock_five` and `exists_mBlock_seven` are the cases `p = 5, w = 4` and
`p = 7, w = 5` (template `T1`).
-/

namespace AutoMath.OpenDiscovery

/-- The set of arc lengths of a block. -/
def Block.range {n : ℕ} (B : Block n) : Set ℕ := Set.range B.step

namespace SquareFree

open Finset

/-! ### Orientation predicates -/

/-- `x` is a forward lift `v + c m` (`0 ≤ c ≤ h`) of the row `v`. -/
def IsFwdLift (m p v x : ℕ) : Prop := ∃ c ≤ (p - 1) / 2, fwdLift m v c = x

/-- `x` is a backward lift `c m - v` (`1 ≤ c ≤ h`) of the row `v`. -/
def IsBwdLift (m p v x : ℕ) : Prop := ∃ c, 1 ≤ c ∧ c ≤ (p - 1) / 2 ∧ bwdLift m v c = x

/-- `x` is a lift of `v` whose orientation is opposite to that of the A-element of `v`. -/
def OppOrientToA (m p v x : ℕ) : Prop :=
  (IsFwdLift m p v x ∧ ∃ a, IsBwdLift m p v a ∧ p ∣ a) ∨
    (IsBwdLift m p v x ∧ ∃ a, IsFwdLift m p v a ∧ p ∣ a)

/-- The conclusion of Theorem M for `(m, p, v)`. -/
def MBlockSpec (m p v : ℕ) : Prop :=
  ∃ B : Block (p * m), B.d = p ∧ B.Good ∧
    (∀ c, 1 ≤ c → c ≤ (p - 1) / 2 → c * m ∈ B.range) ∧
    (∀ x ∈ B.range, (∃ c, 1 ≤ c ∧ c ≤ (p - 1) / 2 ∧ x = c * m) ∨
      (x ∈ lifts m p v ∧ ¬ p ∣ x)) ∧
    (∃ x ∈ lifts m p v, ¬ p ∣ x ∧ x ∉ B.range ∧ OppOrientToA m p v x)

/-! ### Arithmetic in `ZMod (2h + 1)` -/

theorem cast_eq_of_or {h : ℕ} {a b : ℤ}
    (H : a = b ∨ a = b + (2 * h + 1) ∨ a = b - (2 * h + 1)) : (a : ZMod (2 * h + 1)) = b := by
  have hp : ((2 * (h : ℤ) + 1 : ℤ) : ZMod (2 * h + 1)) = 0 := by
    have := ZMod.natCast_self (2 * h + 1)
    push_cast at this ⊢
    exact this
  rcases H with rfl | rfl | rfl
  · rfl
  · rw [Int.cast_add, hp, add_zero]
  · rw [Int.cast_sub, hp, sub_zero]

theorem natCast_of_stepRel {h a b : ℕ} {μ : ℤ} (hs : StepRel h a b μ) :
    (b : ZMod (2 * h + 1)) = a + μ := by
  have := cast_eq_of_or (h := h) (a := (b : ℤ)) (b := (a : ℤ) + μ) hs
  push_cast at this
  exact this

theorem intCast_ne_zero {h : ℕ} {a : ℤ} (ha : a ≠ 0) (h1 : -(2 * (h : ℤ) + 1) < a)
    (h2 : a < 2 * h + 1) : (a : ZMod (2 * h + 1)) ≠ 0 := by
  intro h0
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
  push_cast at h0
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · have := Int.le_of_dvd (by omega) ((Int.dvd_neg).mpr h0)
    omega
  · have := Int.le_of_dvd hpos h0
    omega

theorem eq_zero_of_mul_eq_zero {p m : ℕ} (hcop : Nat.Coprime m p) {x : ZMod p}
    (h0 : (m : ZMod p) * x = 0) : x = 0 := by
  calc x = ((m : ZMod p)⁻¹ * m) * x := by
          rw [mul_comm ((m : ZMod p)⁻¹), ZMod.coe_mul_inv_eq_one m hcop, one_mul]
    _ = (m : ZMod p)⁻¹ * (m * x) := by rw [mul_assoc]
    _ = 0 := by rw [h0, mul_zero]

theorem natCast_v {p m v : ℕ} [NeZero p] (hcop : Nat.Coprime m p) :
    (v : ZMod p) = m * (((v : ZMod p) * (m : ZMod p)⁻¹).val : ZMod p) := by
  rw [ZMod.natCast_zmod_val, mul_comm (v : ZMod p), ← mul_assoc, ZMod.coe_mul_inv_eq_one m hcop,
    one_mul]

/-! ### Orientation lemma -/

section Orientation

variable {m p v : ℕ}

/-- The residue of the forward lift `v + c m` is `m (w + c)`. -/
theorem natCast_fwdLift (hcop : Nat.Coprime m p) (c : ℕ) :
    (fwdLift m v c : ZMod p) = m * ((v : ZMod p) * (m : ZMod p)⁻¹ + c) := by
  rw [fwdLift, mul_add, ← mul_assoc, mul_comm (m : ZMod p) v, mul_assoc,
    ZMod.coe_mul_inv_eq_one m hcop, mul_one]
  push_cast
  ring

/-- The residue of the backward lift `c m - v` is `m (c - w)`. -/
theorem natCast_bwdLift (hcop : Nat.Coprime m p) (hv : v ≤ m) {c : ℕ} (hc : 1 ≤ c) :
    (bwdLift m v c : ZMod p) = m * (c - (v : ZMod p) * (m : ZMod p)⁻¹) := by
  have h := congrArg (Nat.cast : ℕ → ZMod p) (bwdLift_add (m := m) (y := v) hv hc)
  push_cast at h
  rw [eq_sub_of_add_eq h, mul_sub, ← mul_assoc, mul_comm (m : ZMod p) v, mul_assoc,
    ZMod.coe_mul_inv_eq_one m hcop, mul_one, mul_comm]

/-- **Orientation lemma (forward).** A residue `m μ` is realised by a forward lift of `v`
iff `(μ - w).val ≤ h`. -/
theorem fwd_realizes_iff [NeZero p] (hcop : Nat.Coprime m p) (μ : ZMod p) :
    (∃ c ≤ (p - 1) / 2, (fwdLift m v c : ZMod p) = m * μ) ↔
      (μ - (v : ZMod p) * (m : ZMod p)⁻¹).val ≤ (p - 1) / 2 := by
  constructor
  · rintro ⟨c, hc, hcμ⟩
    rw [natCast_fwdLift hcop] at hcμ
    have h1 := eq_zero_of_mul_eq_zero hcop (x := _ + (c : ZMod p) - μ)
      (by rw [mul_sub, hcμ, sub_self])
    rw [show μ - (v : ZMod p) * (m : ZMod p)⁻¹ = c by rw [sub_eq_zero] at h1; rw [← h1]; ring,
      ZMod.val_natCast]
    exact (Nat.mod_le _ _).trans hc
  · intro hμ
    refine ⟨_, hμ, ?_⟩
    rw [natCast_fwdLift hcop, ZMod.natCast_zmod_val]
    ring

/-- **Orientation lemma (backward).** A residue `m μ` is realised by a backward lift of `v`
iff `1 ≤ (μ + w).val ≤ h`. -/
theorem bwd_realizes_iff [NeZero p] (hcop : Nat.Coprime m p) (hv : v ≤ m) (μ : ZMod p) :
    (∃ c, 1 ≤ c ∧ c ≤ (p - 1) / 2 ∧ (bwdLift m v c : ZMod p) = m * μ) ↔
      1 ≤ (μ + (v : ZMod p) * (m : ZMod p)⁻¹).val ∧
        (μ + (v : ZMod p) * (m : ZMod p)⁻¹).val ≤ (p - 1) / 2 := by
  constructor
  · rintro ⟨c, hc1, hc, hcμ⟩
    rw [natCast_bwdLift hcop hv hc1] at hcμ
    have h1 := eq_zero_of_mul_eq_zero hcop (x := (c : ZMod p) - _ - μ)
      (by rw [mul_sub, hcμ, sub_self])
    rw [show μ + (v : ZMod p) * (m : ZMod p)⁻¹ = c by rw [sub_eq_zero] at h1; rw [← h1]; ring,
      ZMod.val_natCast]
    have hp : (p - 1) / 2 < p := by have := NeZero.pos p; omega
    rw [Nat.mod_eq_of_lt (by omega)]
    exact ⟨hc1, hc⟩
  · rintro ⟨hμ1, hμ⟩
    refine ⟨_, hμ1, hμ, ?_⟩
    rw [natCast_bwdLift hcop hv hμ1, ZMod.natCast_zmod_val]
    ring

end Orientation

/-! ### Oriented walks -/

/-- `μ ≡ W + c (mod 2h + 1)` for some `c ∈ [0, h]`: the move `μ` is realised by a forward lift. -/
def FA (h W : ℕ) (μ : ℤ) : Prop :=
  ((W : ℤ) ≤ μ ∧ μ ≤ W + h) ∨ ((W : ℤ) ≤ μ + (2 * h + 1) ∧ μ + (2 * h + 1) ≤ W + h)

/-- `μ ≡ c - W (mod 2h + 1)` for some `c ∈ [1, h]`: the move `μ` is realised by a backward
lift. -/
def BA (h W : ℕ) (μ : ℤ) : Prop :=
  (1 ≤ μ + W ∧ μ + W ≤ h) ∨ (1 ≤ μ + W - (2 * h + 1) ∧ μ + W - (2 * h + 1) ≤ h)

/-- An orientation `o` of the extra moves of a walk: forward extras are realisable forward,
backward extras backward, a repeated move gets both orientations, `F` extras are forward with
`2F - (h + 1) ∈ {±1, ±2}`, and a lift opposite to the A-element is left over. -/
structure OrientValid (h W : ℕ) (M : ℕ → ℤ) (des o : ℕ → Prop) [DecidablePred des]
    [DecidablePred o] (F : ℕ) : Prop where
  fwd : ∀ t ≤ 2 * h, ¬ des t → o t → FA h W (M t)
  bwd : ∀ t ≤ 2 * h, ¬ des t → ¬ o t → BA h W (M t)
  dup : ∀ t ≤ 2 * h, ∀ t' ≤ 2 * h, ¬ des t → ¬ des t' → t ≠ t' → M t = M t' → (o t ↔ ¬ o t')
  card : ((range (2 * h + 1)).filter (fun t => ¬ des t ∧ o t)).card = F
  bal : F + F = h + 2 ∨ F + F = h ∨ F + F = h + 3 ∨ F + F + 1 = h
  left : (h + 1 ≤ W → 2 ≤ F) ∧ (W ≤ h → F ≤ h)

/-- The forward lift index of a move. -/
def cF (h W : ℕ) (μ : ℤ) : ℕ := (if (W : ℤ) ≤ μ then μ - W else μ - W + (2 * h + 1)).toNat

/-- The backward lift index of a move. -/
def cB (h W : ℕ) (μ : ℤ) : ℕ :=
  (if 1 ≤ μ + W ∧ μ + W ≤ h then μ + W else μ + W - (2 * h + 1)).toNat

theorem cF_spec {h W : ℕ} {μ : ℤ} (hA : FA h W μ) :
    cF h W μ ≤ h ∧ ((cF h W μ : ℤ) = μ - W ∨ (cF h W μ : ℤ) = μ - W + (2 * h + 1)) := by
  unfold FA at hA; unfold cF; split_ifs <;> omega

theorem cB_spec {h W : ℕ} {μ : ℤ} (hA : BA h W μ) :
    1 ≤ cB h W μ ∧ cB h W μ ≤ h ∧
      ((cB h W μ : ℤ) = μ + W ∨ (cB h W μ : ℤ) = μ + W - (2 * h + 1)) := by
  unfold BA at hA; unfold cB; split_ifs <;> omega

/-- The arc length assigned to the walk at time `t`. -/
def stp (h W m v : ℕ) (M : ℕ → ℤ) (des o : ℕ → Prop) [DecidablePred des] [DecidablePred o]
    (t : ℕ) : ℕ :=
  if des t then (M t).toNat * m
  else if o t then fwdLift m v (cF h W (M t)) else bwdLift m v (cB h W (M t))

section Assembly

variable {h m v W F : ℕ} {Y : ℕ → ℕ} {M : ℕ → ℤ} {des o : ℕ → Prop} [DecidablePred des]
  [DecidablePred o]

theorem stp_cast (hT : WalkValid h Y M des) (hO : OrientValid h W M des o F)
    (hvW : (v : ZMod (2 * h + 1)) = m * W) (hv : v ≤ m)
    {t : ℕ} (ht : t ≤ 2 * h) :
    (stp h W m v M des o t : ZMod (2 * h + 1)) = m * (M t : ZMod (2 * h + 1)) := by
  unfold stp
  split_ifs with hd ho
  · have hpos := hT.des_pos t ht hd
    push_cast
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hpos.le]
    ring
  · obtain ⟨-, hc⟩ := cF_spec (hO.fwd t ht hd ho)
    have hc' := cast_eq_of_or (h := h) (a := (cF h W (M t) : ℤ)) (b := M t - W) (by omega)
    rw [Int.cast_natCast] at hc'
    rw [fwdLift]
    push_cast
    rw [hc', hvW]
    push_cast
    ring
  · obtain ⟨hc1, -, hc⟩ := cB_spec (hO.bwd t ht hd ho)
    have hc' := cast_eq_of_or (h := h) (a := (cB h W (M t) : ℤ)) (b := M t + W) (by omega)
    rw [Int.cast_natCast] at hc'
    have h2 := congrArg (Nat.cast : ℕ → ZMod (2 * h + 1)) (bwdLift_add (m := m) (y := v) hv hc1)
    push_cast at h2
    rw [eq_sub_of_add_eq h2, hc', hvW]
    push_cast
    ring

theorem stp_of_des {t : ℕ} (hd : des t) : stp h W m v M des o t = (M t).toNat * m := by
  simp only [stp, hd, ↓reduceIte]

theorem stp_of_fwd {t : ℕ} (hd : ¬ des t) (ho : o t) :
    stp h W m v M des o t = fwdLift m v (cF h W (M t)) := by
  simp only [stp, hd, ho, ↓reduceIte]

theorem stp_of_bwd {t : ℕ} (hd : ¬ des t) (ho : ¬ o t) :
    stp h W m v M des o t = bwdLift m v (cB h W (M t)) := by
  simp only [stp, hd, ho, ↓reduceIte]

theorem stp_inj (hT : WalkValid h Y M des) (hO : OrientValid h W M des o F) (hm : Odd m)
    (hv1 : 1 ≤ v) (hvk : v ≤ (m - 1) / 2) {t t' : ℕ} (ht : t ≤ 2 * h) (ht' : t' ≤ 2 * h)
    (e : stp h W m v M des o t = stp h W m v M des o t') : t = t' := by
  have hm' := Nat.odd_iff.mp hm
  have hvm : v < m := by omega
  have hM := hT.M_le t ht
  have hM' := hT.M_le t' ht'
  by_cases hd : des t <;> by_cases hd' : des t'
  · rw [stp_of_des hd, stp_of_des hd'] at e
    have p1 := hT.des_pos t ht hd
    have p2 := hT.des_pos t' ht' hd'
    have := Nat.eq_of_mul_eq_mul_right (by omega : 0 < m) e
    exact hT.des_inj t ht t' ht' hd hd' (by omega)
  · rw [stp_of_des hd] at e
    by_cases ho' : o t'
    · rw [stp_of_fwd hd' ho'] at e
      exact absurd (e ▸ dvd_mul_left m _) (not_dvd_fwdLift hv1 hvm _)
    · rw [stp_of_bwd hd' ho'] at e
      exact absurd (e ▸ dvd_mul_left m _)
        (not_dvd_bwdLift hv1 hvm (cB_spec (hO.bwd t' ht' hd' ho')).1)
  · rw [stp_of_des hd'] at e
    by_cases ho : o t
    · rw [stp_of_fwd hd ho] at e
      exact absurd (e.symm ▸ dvd_mul_left m _) (not_dvd_fwdLift hv1 hvm _)
    · rw [stp_of_bwd hd ho] at e
      exact absurd (e.symm ▸ dvd_mul_left m _)
        (not_dvd_bwdLift hv1 hvm (cB_spec (hO.bwd t ht hd ho)).1)
  · by_cases ho : o t <;> by_cases ho' : o t'
    · rw [stp_of_fwd hd ho, stp_of_fwd hd' ho'] at e
      have hc := (fwdLift_inj hvm hvm e).2
      have s1 := cF_spec (hO.fwd t ht hd ho)
      have s2 := cF_spec (hO.fwd t' ht' hd' ho')
      by_contra hne
      exact (hO.dup t ht t' ht' hd hd' hne (by omega)).mp ho ho'
    · rw [stp_of_fwd hd ho, stp_of_bwd hd' ho'] at e
      exact absurd e (fwdLift_ne_bwdLift hm hvk hv1 hvk (cB_spec (hO.bwd t' ht' hd' ho')).1)
    · rw [stp_of_bwd hd ho, stp_of_fwd hd' ho'] at e
      exact absurd e.symm (fwdLift_ne_bwdLift hm hvk hv1 hvk (cB_spec (hO.bwd t ht hd ho)).1)
    · rw [stp_of_bwd hd ho, stp_of_bwd hd' ho'] at e
      have s1 := cB_spec (hO.bwd t ht hd ho)
      have s2 := cB_spec (hO.bwd t' ht' hd' ho')
      have hc := (bwdLift_inj hv1 hvm.le hv1 hvm.le s1.1 s2.1 e).2
      by_contra hne
      exact ho ((hO.dup t ht t' ht' hd hd' hne (by omega)).mpr ho')

theorem stp_des (hT : WalkValid h Y M des) {t : ℕ} (ht : t ≤ 2 * h) (hd : des t) :
    stp h W m v M des o t = (M t).toNat * m ∧ 1 ≤ (M t).toNat ∧ (M t).toNat ≤ h := by
  have := hT.des_pos t ht hd
  have := hT.M_le t ht
  exact ⟨stp_of_des hd, by omega, by omega⟩

theorem stp_lifts (hO : OrientValid h W M des o F) {t : ℕ} (ht : t ≤ 2 * h) (hd : ¬ des t) :
    stp h W m v M des o t ∈ lifts m (2 * h + 1) v := by
  rw [mem_lifts, show (2 * h + 1 - 1) / 2 = h by omega]
  by_cases ho : o t
  · rw [stp_of_fwd hd ho]
    exact Or.inl ⟨_, (cF_spec (hO.fwd t ht hd ho)).1, rfl⟩
  · rw [stp_of_bwd hd ho]
    have := cB_spec (hO.bwd t ht hd ho)
    exact Or.inr ⟨_, this.1, this.2.1, rfl⟩

theorem stp_mem (hT : WalkValid h Y M des) (hO : OrientValid h W M des o F) (hm : Odd m)
    (hv1 : 1 ≤ v) (hvk : v ≤ (m - 1) / 2) {t : ℕ} (ht : t ≤ 2 * h) :
    stp h W m v M des o t ∈ Icc 1 (((2 * h + 1) * m - 1) / 2) := by
  rw [mem_Icc]
  by_cases hd : des t
  · obtain ⟨e, h1, h2⟩ := stp_des (W := W) (m := m) (v := v) (o := o) hT ht hd
    rw [e, half_mul ⟨h, rfl⟩ hm, show (2 * h + 1 - 1) / 2 = h by omega]
    have hm' := Nat.odd_iff.mp hm
    have := Nat.mul_le_mul_right m h2
    have := Nat.mul_le_mul_right m h1
    omega
  · exact mem_Icc_of_mem_lifts hm ⟨h, rfl⟩ hv1 hvk (stp_lifts hO ht hd)

theorem stp_not_dvd (hT : WalkValid h Y M des) (hO : OrientValid h W M des o F)
    (hcop : Nat.Coprime m (2 * h + 1)) (hvW : (v : ZMod (2 * h + 1)) = m * W) (hv : v ≤ m)
    {t : ℕ} (ht : t ≤ 2 * h) : ¬ (2 * h + 1) ∣ stp h W m v M des o t := by
  intro hd
  rw [← ZMod.natCast_eq_zero_iff, stp_cast hT hO hvW hv ht] at hd
  have hM := hT.M_le t ht
  exact intCast_ne_zero (h := h) hM.2.2 (by omega) (by omega) (eq_zero_of_mul_eq_zero hcop hd)

theorem stp_mod_m (hO : OrientValid h W M des o F) (hv : v ≤ m)
    {t : ℕ} (ht : t ≤ 2 * h) :
    (stp h W m v M des o t : ZMod m) =
      (if ¬ des t ∧ o t then (v : ZMod m) else 0) - (if ¬ des t ∧ ¬ o t then
          (v : ZMod m) else 0) := by
  by_cases hd : des t
  · rw [stp_of_des hd]; push_cast; simp [hd]
  by_cases ho : o t
  · rw [stp_of_fwd hd ho, fwdLift]; push_cast; simp [hd, ho]
  · rw [stp_of_bwd hd ho]
    simp only [hd, ho, not_false_eq_true, and_self, and_false, ↓reduceIte, zero_sub]
    have h2 := congrArg (Nat.cast : ℕ → ZMod m)
      (bwdLift_add (m := m) (y := v) hv (cB_spec (hO.bwd t ht hd ho)).1)
    push_cast at h2
    rw [ZMod.natCast_self, mul_zero] at h2
    exact eq_neg_of_add_eq_zero_left h2

theorem card_des (hT : WalkValid h Y M des) :
    ((range (2 * h + 1)).filter des).card = h := by
  have himg : ((range (2 * h + 1)).filter des).image (fun t => (M t).toNat) = Icc 1 h := by
    ext j
    simp only [mem_image, mem_filter, mem_range, mem_Icc]
    constructor
    · rintro ⟨t, ⟨ht, hd⟩, rfl⟩
      have := hT.des_pos t (by omega) hd
      have := hT.M_le t (by omega)
      omega
    · rintro ⟨hj1, hj⟩
      obtain ⟨t, ht, hd, hM⟩ := hT.des_cov j hj1 hj
      exact ⟨t, ⟨by omega, hd⟩, by omega⟩
  have hinj : Set.InjOn (fun t => (M t).toNat) ((range (2 * h + 1)).filter des : Set ℕ) := by
    intro t ht t' ht' e
    rw [mem_coe, mem_filter, mem_range] at ht ht'
    have := hT.des_pos t (by omega) ht.2
    have := hT.des_pos t' (by omega) ht'.2
    exact hT.des_inj t (by omega) t' (by omega) ht.2 ht'.2 (by simp only at e; omega)
  rw [← card_image_of_injOn hinj, himg, Nat.card_Icc, Nat.add_sub_cancel]

theorem card_bwd (hT : WalkValid h Y M des) (hO : OrientValid h W M des o F) :
    ((range (2 * h + 1)).filter (fun t => ¬ des t ∧ ¬ o t)).card = h + 1 - F := by
  have h1 := card_filter_add_card_filter_not (s := range (2 * h + 1)) des
  have h2 := card_filter_add_card_filter_not (s := (range (2 * h + 1)).filter (fun t => ¬ des t)) o
  rw [filter_filter, filter_filter] at h2
  rw [card_des hT, card_range] at h1
  rw [hO.card] at h2
  omega

theorem natCast_ne_zero_of {h a : ℕ} (h1 : 1 ≤ a) (h2 : a ≤ 2 * h) :
    (a : ZMod (2 * h + 1)) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro hd
  have := Nat.le_of_dvd (by omega) hd
  omega

/-- If at most `h` extras are forward, some forward lift `v + c m` (`c ≤ h`) is unused. -/
theorem exists_unused_fwd (hO : OrientValid h W M des o F)
    (hm : Odd m) (hv1 : 1 ≤ v) (hvk : v ≤ (m - 1) / 2) (hF : F ≤ h) :
    ∃ c ≤ h, ∀ t ≤ 2 * h, stp h W m v M des o t ≠ fwdLift m v c := by
  have hm' := Nat.odd_iff.mp hm
  have hvm : v < m := by omega
  set Ft := (range (2 * h + 1)).filter (fun t => ¬ des t ∧ o t)
  have hsub : Ft.image (fun t => cF h W (M t)) ⊆ range (h + 1) := by
    intro c hc
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hc
    rw [mem_filter, mem_range] at ht
    rw [mem_range]
    have := (cF_spec (hO.fwd t (by omega) ht.2.1 ht.2.2)).1
    omega
  obtain ⟨c, hc, hcn⟩ := exists_mem_notMem_of_card_lt_card
    (s := Ft.image (fun t => cF h W (M t))) (t := range (h + 1))
    (by have := card_image_le (s := Ft) (f := fun t => cF h W (M t)); rw [card_range]
        rw [hO.card] at this; omega)
  refine ⟨c, by rw [mem_range] at hc; omega, fun t ht e => ?_⟩
  by_cases hd : des t
  · rw [stp_of_des hd] at e
    exact not_dvd_fwdLift hv1 hvm c (e ▸ dvd_mul_left m _)
  by_cases ho : o t
  · rw [stp_of_fwd hd ho] at e
    exact hcn (mem_image.mpr ⟨t, mem_filter.mpr ⟨mem_range.mpr (by omega), hd, ho⟩,
      (fwdLift_inj hvm hvm e).2⟩)
  · rw [stp_of_bwd hd ho] at e
    exact fwdLift_ne_bwdLift hm hvk hv1 hvk (cB_spec (hO.bwd t ht hd ho)).1 e.symm

/-- If fewer than `h` extras are backward, some backward lift `c m - v` (`1 ≤ c ≤ h`) is
unused. -/
theorem exists_unused_bwd (hT : WalkValid h Y M des) (hO : OrientValid h W M des o F)
    (hm : Odd m) (hv1 : 1 ≤ v) (hvk : v ≤ (m - 1) / 2) (hF : 2 ≤ F) :
    ∃ c, 1 ≤ c ∧ c ≤ h ∧ ∀ t ≤ 2 * h, stp h W m v M des o t ≠ bwdLift m v c := by
  have hm' := Nat.odd_iff.mp hm
  have hvm : v < m := by omega
  have hcard := card_bwd hT hO
  set Bt := (range (2 * h + 1)).filter (fun t => ¬ des t ∧ ¬ o t)
  have hsub : Bt.image (fun t => cB h W (M t)) ⊆ Icc 1 h := by
    intro c hc
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hc
    rw [mem_filter, mem_range] at ht
    rw [mem_Icc]
    have := cB_spec (hO.bwd t (by omega) ht.2.1 ht.2.2)
    omega
  obtain ⟨c, hc, hcn⟩ := exists_mem_notMem_of_card_lt_card
    (s := Bt.image (fun t => cB h W (M t))) (t := Icc 1 h)
    (by have := card_image_le (s := Bt) (f := fun t => cB h W (M t)); rw [Nat.card_Icc]
        have hb := hO.bal
        omega)
  rw [mem_Icc] at hc
  refine ⟨c, hc.1, hc.2, fun t ht e => ?_⟩
  by_cases hd : des t
  · rw [stp_of_des hd] at e
    exact not_dvd_bwdLift hv1 hvm hc.1 (e ▸ dvd_mul_left m _)
  by_cases ho : o t
  · rw [stp_of_fwd hd ho] at e
    exact fwdLift_ne_bwdLift hm hvk hv1 hvk hc.1 e
  · rw [stp_of_bwd hd ho] at e
    have s1 := cB_spec (hO.bwd t ht hd ho)
    exact hcn (mem_image.mpr ⟨t, mem_filter.mpr ⟨mem_range.mpr (by omega), hd, ho⟩,
      (bwdLift_inj hv1 hvm.le hv1 hvm.le s1.1 hc.1 e).2⟩)

theorem isUnit_sub_of_bal {m h F : ℕ} (hm : Odd m)
    (hb : F + F = h + 2 ∨ F + F = h ∨ F + F = h + 3 ∨ F + F + 1 = h) :
    IsUnit ((F : ZMod m) - ((h + 1 - F : ℕ) : ZMod m)) := by
  have h2 : IsUnit (2 : ZMod m) := by
    have := (ZMod.isUnit_iff_coprime 2 m).mpr (Nat.coprime_two_left.mpr hm)
    rwa [Nat.cast_ofNat] at this
  have key : (F : ZMod m) - ((h + 1 - F : ℕ) : ZMod m) = ((2 * (F : ℤ) - h - 1 : ℤ) : ZMod m) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [key]
  rcases hb with hb | hb | hb | hb
  · rw [show 2 * (F : ℤ) - h - 1 = 1 by omega]; simp
  · rw [show 2 * (F : ℤ) - h - 1 = -1 by omega]; simp
  · rw [show 2 * (F : ℤ) - h - 1 = 2 by omega]; simpa using h2
  · rw [show 2 * (F : ℤ) - h - 1 = -2 by omega]; simpa using h2.neg

/-- **Block assembly.** A valid walk with a valid orientation of its extras yields an M-block. -/
theorem exists_block_of_walk (hp : (2 * h + 1).Prime) (hm : Odd m) (hpm : ¬ (2 * h + 1) ∣ m)
    (hv1 : 1 ≤ v) (hvk : v ≤ (m - 1) / 2) (hvm : Nat.Coprime v m)
    (hW : ((v : ZMod (2 * h + 1)) * (m : ZMod (2 * h + 1))⁻¹).val = W) (hW1 : 1 ≤ W)
    (hT : WalkValid h Y M des) (hO : OrientValid h W M des o F) :
    MBlockSpec m (2 * h + 1) v := by
  have hm' := Nat.odd_iff.mp hm
  have hvle : v ≤ m := by omega
  have hvlt : v < m := by omega
  have hcop : Nat.Coprime m (2 * h + 1) := ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpm).symm
  have hw : (v : ZMod (2 * h + 1)) * (m : ZMod (2 * h + 1))⁻¹ = W := by
    rw [← hW, ZMod.natCast_zmod_val]
  have hvW : (v : ZMod (2 * h + 1)) = m * W := by rw [← hW]; exact natCast_v hcop
  have hWlt : W < 2 * h + 1 := hW ▸ ZMod.val_lt _
  have hh2 : (2 * h + 1 - 1) / 2 = h := by omega
  let e : Fin (2 * h + 1) ≃ ZMod (2 * h + 1) :=
    (Equiv.ofBijective _ hT.bijective).trans
      ((Equiv.subRight (Y 0 : ZMod (2 * h + 1))).trans (Units.mulLeft (ZMod.unitOfCoprime m hcop)))
  have he : ∀ i : Fin (2 * h + 1),
      e i = (m : ZMod (2 * h + 1)) * ((Y i : ZMod (2 * h + 1)) - Y 0) := fun i => by
    simp [e, ZMod.coe_unitOfCoprime]
  let B : Block ((2 * h + 1) * m) :=
    { d := 2 * h + 1, dvd := dvd_mul_right _ _,
      step := fun r => stp h W m v M des o (e.symm r) }
  have hstep : ∀ i : Fin (2 * h + 1), B.step (e i) = stp h W m v M des o i := fun i => by
    change stp h W m v M des o (e.symm (e i)) = _
    rw [Equiv.symm_apply_apply]
  have htau : ∀ i : Fin (2 * h + 1),
      B.tau (e i) = e i + (stp h W m v M des o i : ZMod (2 * h + 1)) := fun i => by
    change e i + ((B.step (e i) : ℕ) : ZMod (2 * h + 1)) = _
    rw [hstep]
  have hiter : ∀ t, ∀ ht : t ≤ 2 * h, B.tau^[t] 0 = e ⟨t, by omega⟩ := by
    intro t
    induction t with
    | zero => intro _; rw [Function.iterate_zero_apply, he]; simp
    | succ t ih =>
      intro ht
      rw [Function.iterate_succ_apply', ih (by omega), htau, he, he]
      have h1 := natCast_of_stepRel (hT.step t (by omega))
      have h2 := stp_cast hT hO hvW hvle (t := t) (by omega)
      rw [h2, h1]
      ring
  have hret : B.tau^[B.d] 0 = 0 := by
    change B.tau^[2 * h + 1] 0 = 0
    rw [Function.iterate_succ_apply', hiter (2 * h) le_rfl, htau, he]
    have h1 := natCast_of_stepRel hT.wrap
    have h2 := stp_cast hT hO hvW hvle (t := 2 * h) le_rfl
    rw [h2]
    calc (m : ZMod (2 * h + 1)) * ((Y (2 * h) : ZMod (2 * h + 1)) - Y 0) + m * (M (2 * h))
        = (m : ZMod (2 * h + 1)) * (((Y (2 * h) : ZMod (2 * h + 1)) + M (2 * h)) - Y 0) := by
          ring
      _ = 0 := by rw [← h1, sub_self, mul_zero]
  have horb : ∀ r, ∃ t < B.d, B.tau^[t] 0 = r := by
    intro r
    have hlt := (e.symm r).isLt
    refine ⟨(e.symm r : ℕ), hlt, ?_⟩
    rw [hiter _ (by omega), Fin.eta, Equiv.apply_symm_apply]
  have hBstep : ∀ r, B.step r = stp h W m v M des o (e.symm r) := fun _ => rfl
  have hsymm : ∀ r, ((e.symm r : Fin (2 * h + 1)) : ℕ) ≤ 2 * h := fun r => by
    have := (e.symm r).isLt; omega
  -- the total arc length
  have hsum : ∑ r, B.step r = ∑ t ∈ range (2 * h + 1), stp h W m v M des o t := by
    rw [← Fin.sum_univ_eq_sum_range (fun t => stp h W m v M des o t)]
    exact Equiv.sum_comp e.symm (fun i : Fin (2 * h + 1) => stp h W m v M des o i)
  have hdvd : (2 * h + 1) ∣ ∑ r, B.step r := Block.dvd_sum_of horb hret
  have hmodm : ((∑ r, B.step r : ℕ) : ZMod m) =
      (F : ZMod m) * v - ((h + 1 - F : ℕ) : ZMod m) * v := by
    rw [hsum, Nat.cast_sum,
      sum_congr rfl fun t ht => stp_mod_m hO hvle (by rw [mem_range] at ht; omega),
      sum_sub_distrib, sum_ite, sum_ite, sum_const_zero, sum_const_zero, add_zero, add_zero,
      sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, hO.card, card_bwd hT hO]
  have hcopS : Nat.Coprime (∑ r, B.step r) m := by
    rw [← ZMod.isUnit_iff_coprime, hmodm, ← sub_mul]
    exact (isUnit_sub_of_bal hm hO.bal).mul ((ZMod.isUnit_iff_coprime v m).mpr hvm)
  have hgood : B.Good := by
    refine ⟨fun r => ?_, fun r r' hrr => ?_, horb, hret, ?_⟩
    · exact stp_mem hT hO hm hv1 hvk (hsymm r)
    · have := stp_inj hT hO hm hv1 hvk (hsymm r) (hsymm r') hrr
      exact e.symm.injective (Fin.ext this)
    · change Nat.gcd (∑ r, B.step r) ((2 * h + 1) * m) = 2 * h + 1
      rw [Nat.Coprime.gcd_mul _ hcop.symm, Nat.gcd_eq_right hdvd, hcopS, mul_one]
  refine ⟨B, rfl, hgood, ?_, ?_, ?_⟩
  · -- coverage of `M`
    intro c hc1 hc
    rw [hh2] at hc
    obtain ⟨t, ht, hd, hM⟩ := hT.des_cov c hc1 hc
    refine ⟨e ⟨t, by omega⟩, ?_⟩
    rw [hstep, Fin.val_mk, stp_of_des hd, hM, Int.toNat_natCast]
  · -- classification of the arc lengths
    rintro x ⟨r, rfl⟩
    rw [hBstep]
    by_cases hd : des (e.symm r)
    · obtain ⟨h1, h2, h3⟩ := stp_des (W := W) (m := m) (v := v) (o := o) hT (hsymm r) hd
      exact Or.inl ⟨_, h2, by omega, h1⟩
    · exact Or.inr ⟨stp_lifts hO (hsymm r) hd,
        stp_not_dvd hT hO hcop hvW hvle (hsymm r)⟩
  · -- a lift of `v` opposite to the A-element is left over
    have hnot : ∀ x, (∀ t ≤ 2 * h, stp h W m v M des o t ≠ x) → x ∉ B.range := by
      rintro x hx ⟨r, rfl⟩
      exact hx _ (hsymm r) (hBstep r)
    rcases le_or_gt W h with hWh | hWh
    · obtain ⟨c, hc, hcu⟩ := exists_unused_fwd hO hm hv1 hvk (hO.left.2 hWh)
      refine ⟨fwdLift m v c, mem_lifts.mpr (Or.inl ⟨c, by omega, rfl⟩), ?_, hnot _ hcu, ?_⟩
      · rw [← ZMod.natCast_eq_zero_iff, natCast_fwdLift hcop, hw]
        intro h0
        have := eq_zero_of_mul_eq_zero hcop h0
        exact natCast_ne_zero_of (h := h) (a := W + c) (by omega) (by omega)
            (by push_cast; exact this)
      · refine Or.inl ⟨⟨c, by omega, rfl⟩, bwdLift m v W, ⟨W, hW1, by omega, rfl⟩, ?_⟩
        rw [← ZMod.natCast_eq_zero_iff, natCast_bwdLift hcop hvle hW1, hw, sub_self, mul_zero]
    · obtain ⟨c, hc1, hc, hcu⟩ := exists_unused_bwd hT hO hm hv1 hvk (hO.left.1 hWh)
      refine ⟨bwdLift m v c, mem_lifts.mpr (Or.inr ⟨c, hc1, by omega, rfl⟩), ?_, hnot _ hcu, ?_⟩
      · rw [← ZMod.natCast_eq_zero_iff, natCast_bwdLift hcop hvle hc1, hw]
        intro h0
        have := eq_zero_of_mul_eq_zero hcop h0
        exact intCast_ne_zero (h := h) (a := (c : ℤ) - W) (by omega) (by omega) (by omega)
          (by push_cast; exact this)
      · refine Or.inr ⟨⟨c, hc1, by omega, rfl⟩, fwdLift m v (2 * h + 1 - W),
          ⟨2 * h + 1 - W, by omega, rfl⟩, ?_⟩
        rw [← ZMod.natCast_eq_zero_iff, natCast_fwdLift hcop, hw, Nat.cast_sub hWlt.le,
          ZMod.natCast_self]
        ring

end Assembly

/-! ### Counting steps -/

theorem ind_step (a n : ℕ) :
    (n = a ∧ ind a (n + 1) = ind a n + 1) ∨ (n ≠ a ∧ ind a (n + 1) = ind a n) := by
  unfold ind; omega

theorem cntE_step (lo hi n : ℕ) :
    (lo ≤ n ∧ n < hi ∧ n % 2 = 0 ∧ cntE lo hi (n + 1) = cntE lo hi n + 1) ∨
      (¬ (lo ≤ n ∧ n < hi ∧ n % 2 = 0) ∧ cntE lo hi (n + 1) = cntE lo hi n) := by
  unfold cntE; omega

theorem cntO_step (lo hi n : ℕ) :
    (lo ≤ n ∧ n < hi ∧ n % 2 = 1 ∧ cntO lo hi (n + 1) = cntO lo hi n + 1) ∨
      (¬ (lo ≤ n ∧ n < hi ∧ n % 2 = 1) ∧ cntO lo hi (n + 1) = cntO lo hi n) := by
  unfold cntO; omega

/-! ### The ten oriented templates -/

/-- Orientation `T1B`: the forward extras of `T1`. -/
def oT1B (h t : ℕ) : Prop :=
  t = h ∨ (t < h ∧ t % 2 = 1 ∧ h / 2 + t ≤ h) ∨ (h < t ∧ t < 2 * h ∧ t % 2 = 0 ∧ h + h / 2 ≤ t)

instance (h : ℕ) : DecidablePred (oT1B h) := fun _ => by unfold oT1B; infer_instance

theorem T1B_fwd {h W t : ℕ} (_hh : 2 ≤ h) (_hW1 : (h + 1) / 2 + 1 ≤ W) (_hW2 : W ≤ h - 1)
    (ht : t ≤ 2 * h)
    (_hd : ¬ T1des h t) (_ho : oT1B h t) : FA h W (T1M h t) := by
  have := T1M_spec (h := h) (t := t) (by omega)
  unfold T1des at _hd; unfold oT1B at _ho; unfold FA; omega

theorem T1B_bwd {h W t : ℕ} (_hh : 2 ≤ h) (_hW1 : (h + 1) / 2 + 1 ≤ W) (_hW2 : W ≤ h - 1)
    (ht : t ≤ 2 * h)
    (_hd : ¬ T1des h t) (_ho : ¬ oT1B h t) : BA h W (T1M h t) := by
  have := T1M_spec (h := h) (t := t) (by omega)
  unfold T1des at _hd; unfold oT1B at _ho; unfold BA; omega

theorem T1B_dup {h W t t' : ℕ} (_hh : 2 ≤ h) (_hW1 : (h + 1) / 2 + 1 ≤ W) (_hW2 : W ≤ h - 1)
    (ht : t ≤ 2 * h) (ht' : t' ≤ 2 * h)
    (_hd : ¬ T1des h t) (_hd' : ¬ T1des h t') (_hne : t ≠ t') (_e : T1M h t = T1M h t') :
    (oT1B h t ↔ ¬ oT1B h t') := by
  have h1 := T1M_spec (h := h) (t := t) (by omega)
  have h2 := T1M_spec (h := h) (t := t') (by omega)
  unfold T1des at _hd _hd'; unfold oT1B; omega

theorem T1B_card {h : ℕ} (hh : 2 ≤ h) :
    ((range (2 * h + 1)).filter (fun t => ¬ T1des h t ∧ oT1B h t)).card = 1 + (h + 1) / 2 := by
  rw [card_filter_range_of_step (fun n => ind h n + cntO 0 (h - h / 2 + 1) n + cntE (h + h / 2)
      (2 * h) n) _
    (by unfold ind cntO cntE; omega)]
  · obtain ⟨q, rfl | rfl⟩ : ∃ q, h = 2 * q ∨ h = 2 * q + 1 := ⟨h / 2, by omega⟩ <;>
    · unfold ind cntO cntE; omega
  · intro n hn
    have := ind_step h n
    have := cntO_step 0 (h - h / 2 + 1) n
    have := cntE_step (h + h / 2) (2 * h) n
    unfold T1des oT1B
    constructor <;> intro hP <;> omega

theorem T1B_orient {h W : ℕ} (hh : 2 ≤ h) (hW1 : (h + 1) / 2 + 1 ≤ W) (hW2 : W ≤ h - 1) :
    OrientValid h W (T1M h) (T1des h) (oT1B h) (1 + (h + 1) / 2) where
  fwd _ ht hd ho := T1B_fwd hh hW1 hW2 ht hd ho
  bwd _ ht hd ho := T1B_bwd hh hW1 hW2 ht hd ho
  dup _ ht _ ht' hd hd' hne e := T1B_dup hh hW1 hW2 ht ht' hd hd' hne e
  card := T1B_card hh
  bal := by omega
  left := by omega

/-- Orientation `T1F`: the forward extras of `T1`. -/
def oT1F (h t : ℕ) : Prop :=
  t = 2 * h ∨ (t < h ∧ t % 2 = 1 ∧ h ≤ t + (h + 1) / 2) ∨
    (h < t ∧ t < 2 * h ∧ t % 2 = 0 ∧ t ≤ h + (h + 1) / 2)

instance (h : ℕ) : DecidablePred (oT1F h) := fun _ => by unfold oT1F; infer_instance

theorem T1F_fwd {h W t : ℕ} (_hh : 2 ≤ h) (_hW1 : h + 2 ≤ W) (_hW2 : W ≤ h + 1 + h / 2)
    (ht : t ≤ 2 * h)
    (_hd : ¬ T1des h t) (_ho : oT1F h t) : FA h W (T1M h t) := by
  have := T1M_spec (h := h) (t := t) (by omega)
  unfold T1des at _hd; unfold oT1F at _ho; unfold FA; omega

theorem T1F_bwd {h W t : ℕ} (_hh : 2 ≤ h) (_hW1 : h + 2 ≤ W) (_hW2 : W ≤ h + 1 + h / 2)
    (ht : t ≤ 2 * h)
    (_hd : ¬ T1des h t) (_ho : ¬ oT1F h t) : BA h W (T1M h t) := by
  have := T1M_spec (h := h) (t := t) (by omega)
  unfold T1des at _hd; unfold oT1F at _ho; unfold BA; omega

theorem T1F_dup {h W t t' : ℕ} (_hh : 2 ≤ h) (_hW1 : h + 2 ≤ W) (_hW2 : W ≤ h + 1 + h / 2)
    (ht : t ≤ 2 * h) (ht' : t' ≤ 2 * h)
    (_hd : ¬ T1des h t) (_hd' : ¬ T1des h t') (_hne : t ≠ t') (_e : T1M h t = T1M h t') :
    (oT1F h t ↔ ¬ oT1F h t') := by
  have h1 := T1M_spec (h := h) (t := t) (by omega)
  have h2 := T1M_spec (h := h) (t := t') (by omega)
  unfold T1des at _hd _hd'; unfold oT1F; omega

theorem T1F_card {h : ℕ} (hh : 2 ≤ h) :
    ((range (2 * h + 1)).filter (fun t => ¬ T1des h t ∧ oT1F h t)).card = 1 + (h + 1) / 2 := by
  rw [card_filter_range_of_step (fun n => ind (2 * h) n + cntO (h - (h + 1) / 2) h n + cntE (h
      + 1) (h + (h + 1) / 2 + 1) n) _
    (by unfold ind cntO cntE; omega)]
  · obtain ⟨q, rfl | rfl⟩ : ∃ q, h = 2 * q ∨ h = 2 * q + 1 := ⟨h / 2, by omega⟩ <;>
    · unfold ind cntO cntE; omega
  · intro n hn
    have := ind_step (2 * h) n
    have := cntO_step (h - (h + 1) / 2) h n
    have := cntE_step (h + 1) (h + (h + 1) / 2 + 1) n
    unfold T1des oT1F
    constructor <;> intro hP <;> omega

theorem T1F_orient {h W : ℕ} (hh : 2 ≤ h) (hW1 : h + 2 ≤ W) (hW2 : W ≤ h + 1 + h / 2) :
    OrientValid h W (T1M h) (T1des h) (oT1F h) (1 + (h + 1) / 2) where
  fwd _ ht hd ho := T1F_fwd hh hW1 hW2 ht hd ho
  bwd _ ht hd ho := T1F_bwd hh hW1 hW2 ht hd ho
  dup _ ht _ ht' hd hd' hne e := T1F_dup hh hW1 hW2 ht ht' hd hd' hne e
  card := T1F_card hh
  bal := by omega
  left := by omega

/-- Orientation `T2B`: the forward extras of `T2`. -/
def oT2B (h t : ℕ) : Prop :=
  t = 0 ∨ t = 2 * h ∨ (t % 2 = 0 ∧ 2 ≤ t ∧ t ≤ 2 * h - 2 ∧ h - 1 ≤ t ∧ t ≠ h + 1)

instance (h : ℕ) : DecidablePred (oT2B h) := fun _ => by unfold oT2B; infer_instance

theorem T2B_fwd {h W t : ℕ} (_hh : 3 ≤ h) (_hodd : h % 2 = 1) (_hW1 : 1 ≤ W) (_hW2 : W ≤
    (h - 1) / 2) (ht : t ≤ 2 * h)
    (_hd : ¬ T2des h t) (_ho : oT2B h t) : FA h W (T2M h t) := by
  have := T2M_spec h t
  unfold T2des at _hd; unfold oT2B at _ho; unfold FA; omega

theorem T2B_bwd {h W t : ℕ} (_hh : 3 ≤ h) (_hodd : h % 2 = 1) (_hW1 : 1 ≤ W) (_hW2 : W ≤
    (h - 1) / 2) (ht : t ≤ 2 * h)
    (_hd : ¬ T2des h t) (_ho : ¬ oT2B h t) : BA h W (T2M h t) := by
  have := T2M_spec h t
  unfold T2des at _hd; unfold oT2B at _ho; unfold BA; omega

theorem T2B_dup {h W t t' : ℕ} (_hh : 3 ≤ h) (_hodd : h % 2 = 1) (_hW1 : 1 ≤ W) (_hW2 : W ≤
    (h - 1) / 2) (ht : t ≤ 2 * h) (ht' : t' ≤ 2 * h)
    (_hd : ¬ T2des h t) (_hd' : ¬ T2des h t') (_hne : t ≠ t') (_e : T2M h t = T2M h t') :
    (oT2B h t ↔ ¬ oT2B h t') := by
  have h1 := T2M_spec h t
  have h2 := T2M_spec h t'
  unfold T2des at _hd _hd'; unfold oT2B; omega

theorem T2B_card {h : ℕ} (hh : 3 ≤ h) (hodd : h % 2 = 1) :
    ((range (2 * h + 1)).filter (fun t => ¬ T2des h t ∧ oT2B h t)).card = (h + 3) / 2 := by
  rw [card_filter_range_of_step (fun n => ind 0 n + ind (2 * h) n + cntE (h - 1) (h + 1) n + cntE
      (h + 2) (2 * h - 1) n) _
    (by unfold ind cntE; omega)]
  · obtain ⟨q, rfl | rfl⟩ : ∃ q, h = 2 * q ∨ h = 2 * q + 1 := ⟨h / 2, by omega⟩ <;>
    · unfold ind cntE; omega
  · intro n hn
    have := ind_step 0 n
    have := ind_step (2 * h) n
    have := cntE_step (h - 1) (h + 1) n
    have := cntE_step (h + 2) (2 * h - 1) n
    unfold T2des oT2B
    constructor <;> intro hP <;> omega

theorem T2B_orient {h W : ℕ} (hh : 3 ≤ h) (hodd : h % 2 = 1) (hW1 : 1 ≤ W) (hW2 : W ≤ (h - 1) / 2) :
    OrientValid h W (T2M h) (T2des h) (oT2B h) ((h + 3) / 2) where
  fwd _ ht hd ho := T2B_fwd hh hodd hW1 hW2 ht hd ho
  bwd _ ht hd ho := T2B_bwd hh hodd hW1 hW2 ht hd ho
  dup _ ht _ ht' hd hd' hne e := T2B_dup hh hodd hW1 hW2 ht ht' hd hd' hne e
  card := T2B_card hh hodd
  bal := by omega
  left := by omega

/-- Orientation `T2F`: the forward extras of `T2`. -/
def oT2F (h t : ℕ) : Prop :=
  t = 0 ∨ (t % 2 = 0 ∧ 2 ≤ t ∧ t ≤ h + 3 ∧ t ≠ h + 1)

instance (h : ℕ) : DecidablePred (oT2F h) := fun _ => by unfold oT2F; infer_instance

theorem T2F_fwd {h W t : ℕ} (_hh : 5 ≤ h) (_hodd : h % 2 = 1) (_hW1 : h + 1 + (h + 3) / 2 ≤ W)
    (_hW2 : W ≤ 2 * h) (ht : t ≤ 2 * h)
    (_hd : ¬ T2des h t) (_ho : oT2F h t) : FA h W (T2M h t) := by
  have := T2M_spec h t
  unfold T2des at _hd; unfold oT2F at _ho; unfold FA; omega

theorem T2F_bwd {h W t : ℕ} (_hh : 5 ≤ h) (_hodd : h % 2 = 1) (_hW1 : h + 1 + (h + 3) / 2 ≤ W)
    (_hW2 : W ≤ 2 * h) (ht : t ≤ 2 * h)
    (_hd : ¬ T2des h t) (_ho : ¬ oT2F h t) : BA h W (T2M h t) := by
  have := T2M_spec h t
  unfold T2des at _hd; unfold oT2F at _ho; unfold BA; omega

theorem T2F_dup {h W t t' : ℕ} (_hh : 5 ≤ h) (_hodd : h % 2 = 1) (_hW1 : h + 1 + (h + 3) / 2 ≤ W)
    (_hW2 : W ≤ 2 * h) (ht : t ≤ 2 * h) (ht' : t' ≤ 2 * h)
    (_hd : ¬ T2des h t) (_hd' : ¬ T2des h t') (_hne : t ≠ t') (_e : T2M h t = T2M h t') :
    (oT2F h t ↔ ¬ oT2F h t') := by
  have h1 := T2M_spec h t
  have h2 := T2M_spec h t'
  unfold T2des at _hd _hd'; unfold oT2F; omega

theorem T2F_card {h : ℕ} (hh : 5 ≤ h) (hodd : h % 2 = 1) :
    ((range (2 * h + 1)).filter (fun t => ¬ T2des h t ∧ oT2F h t)).card = (h + 3) / 2 := by
  rw [card_filter_range_of_step (fun n => ind 0 n + cntE 2 (h + 1) n + cntE (h + 2) (h + 4) n) _
    (by unfold ind cntE; omega)]
  · obtain ⟨q, rfl | rfl⟩ : ∃ q, h = 2 * q ∨ h = 2 * q + 1 := ⟨h / 2, by omega⟩ <;>
    · unfold ind cntE; omega
  · intro n hn
    have := ind_step 0 n
    have := cntE_step 2 (h + 1) n
    have := cntE_step (h + 2) (h + 4) n
    unfold T2des oT2F
    constructor <;> intro hP <;> omega

theorem T2F_orient {h W : ℕ} (hh : 5 ≤ h) (hodd : h % 2 = 1) (hW1 : h + 1 + (h + 3) / 2 ≤ W)
    (hW2 : W ≤ 2 * h) :
    OrientValid h W (T2M h) (T2des h) (oT2F h) ((h + 3) / 2) where
  fwd _ ht hd ho := T2F_fwd hh hodd hW1 hW2 ht hd ho
  bwd _ ht hd ho := T2F_bwd hh hodd hW1 hW2 ht hd ho
  dup _ ht _ ht' hd hd' hne e := T2F_dup hh hodd hW1 hW2 ht ht' hd hd' hne e
  card := T2F_card hh hodd
  bal := by omega
  left := by omega

/-- Orientation `T4B`: the forward extras of `T4`. -/
def oT4B (h t : ℕ) : Prop :=
  t = h - 1 ∨ t = 2 * h ∨ (t < h - 1 ∧ t % 2 = 1)

instance (h : ℕ) : DecidablePred (oT4B h) := fun _ => by unfold oT4B; infer_instance

theorem T4B_fwd {h W t : ℕ} (_hh : 5 ≤ h) (_hodd : h % 2 = 1) (_hW : W = (h + 1) / 2)
    (ht : t ≤ 2 * h)
    (_hd : ¬ T4des h t) (_ho : oT4B h t) : FA h W (T4M h t) := by
  have := T4M_spec (h := h) (t := t) (by omega) (by omega)
  unfold T4des at _hd; unfold oT4B at _ho; unfold FA; omega

theorem T4B_bwd {h W t : ℕ} (_hh : 5 ≤ h) (_hodd : h % 2 = 1) (_hW : W = (h + 1) / 2)
    (ht : t ≤ 2 * h)
    (_hd : ¬ T4des h t) (_ho : ¬ oT4B h t) : BA h W (T4M h t) := by
  have := T4M_spec (h := h) (t := t) (by omega) (by omega)
  unfold T4des at _hd; unfold oT4B at _ho; unfold BA; omega

theorem T4B_dup {h W t t' : ℕ} (_hh : 5 ≤ h) (_hodd : h % 2 = 1) (_hW : W = (h + 1) / 2)
    (ht : t ≤ 2 * h) (ht' : t' ≤ 2 * h)
    (_hd : ¬ T4des h t) (_hd' : ¬ T4des h t') (_hne : t ≠ t') (_e : T4M h t = T4M h t') :
    (oT4B h t ↔ ¬ oT4B h t') := by
  have h1 := T4M_spec (h := h) (t := t) (by omega) (by omega)
  have h2 := T4M_spec (h := h) (t := t') (by omega) (by omega)
  unfold T4des at _hd _hd'; unfold oT4B; omega

theorem T4B_card {h : ℕ} (hh : 5 ≤ h) (hodd : h % 2 = 1) :
    ((range (2 * h + 1)).filter (fun t => ¬ T4des h t ∧ oT4B h t)).card = (h + 3) / 2 := by
  rw [card_filter_range_of_step (fun n => ind (h - 1) n + ind (2 * h) n + cntO 0 (h - 1) n) _
    (by unfold ind cntO; omega)]
  · obtain ⟨q, rfl | rfl⟩ : ∃ q, h = 2 * q ∨ h = 2 * q + 1 := ⟨h / 2, by omega⟩ <;>
    · unfold ind cntO; omega
  · intro n hn
    have := ind_step (h - 1) n
    have := ind_step (2 * h) n
    have := cntO_step 0 (h - 1) n
    unfold T4des oT4B
    constructor <;> intro hP <;> omega

theorem T4B_orient {h W : ℕ} (hh : 5 ≤ h) (hodd : h % 2 = 1) (hW : W = (h + 1) / 2) :
    OrientValid h W (T4M h) (T4des h) (oT4B h) ((h + 3) / 2) where
  fwd _ ht hd ho := T4B_fwd hh hodd hW ht hd ho
  bwd _ ht hd ho := T4B_bwd hh hodd hW ht hd ho
  dup _ ht _ ht' hd hd' hne e := T4B_dup hh hodd hW ht ht' hd hd' hne e
  card := T4B_card hh hodd
  bal := by omega
  left := by omega

/-- Orientation `T4F`: the forward extras of `T4`. -/
def oT4F (h t : ℕ) : Prop :=
  t < h - 1 ∧ t % 2 = 0

instance (h : ℕ) : DecidablePred (oT4F h) := fun _ => by unfold oT4F; infer_instance

theorem T4F_fwd {h W t : ℕ} (_hh : 5 ≤ h) (_hodd : h % 2 = 1) (_hW : W = h + 1 + (h + 1) / 2)
    (ht : t ≤ 2 * h)
    (_hd : ¬ T4des h t) (_ho : oT4F h t) : FA h W (T4M h t) := by
  have := T4M_spec (h := h) (t := t) (by omega) (by omega)
  unfold T4des at _hd; unfold oT4F at _ho; unfold FA; omega

theorem T4F_bwd {h W t : ℕ} (_hh : 5 ≤ h) (_hodd : h % 2 = 1) (_hW : W = h + 1 + (h + 1) / 2)
    (ht : t ≤ 2 * h)
    (_hd : ¬ T4des h t) (_ho : ¬ oT4F h t) : BA h W (T4M h t) := by
  have := T4M_spec (h := h) (t := t) (by omega) (by omega)
  unfold T4des at _hd; unfold oT4F at _ho; unfold BA; omega

theorem T4F_dup {h W t t' : ℕ} (_hh : 5 ≤ h) (_hodd : h % 2 = 1) (_hW : W = h + 1 + (h + 1) / 2)
    (ht : t ≤ 2 * h) (ht' : t' ≤ 2 * h)
    (_hd : ¬ T4des h t) (_hd' : ¬ T4des h t') (_hne : t ≠ t') (_e : T4M h t = T4M h t') :
    (oT4F h t ↔ ¬ oT4F h t') := by
  have h1 := T4M_spec (h := h) (t := t) (by omega) (by omega)
  have h2 := T4M_spec (h := h) (t := t') (by omega) (by omega)
  unfold T4des at _hd _hd'; unfold oT4F; omega

theorem T4F_card {h : ℕ} (hh : 5 ≤ h) (hodd : h % 2 = 1) :
    ((range (2 * h + 1)).filter (fun t => ¬ T4des h t ∧ oT4F h t)).card = (h - 1) / 2 := by
  rw [card_filter_range_of_step (fun n => cntE 0 (h - 1) n) _
    (by unfold cntE; omega)]
  · obtain ⟨q, rfl | rfl⟩ : ∃ q, h = 2 * q ∨ h = 2 * q + 1 := ⟨h / 2, by omega⟩ <;>
    · unfold cntE; omega
  · intro n hn
    have := cntE_step 0 (h - 1) n
    unfold T4des oT4F
    constructor <;> intro hP <;> omega

theorem T4F_orient {h W : ℕ} (hh : 5 ≤ h) (hodd : h % 2 = 1) (hW : W = h + 1 + (h + 1) / 2) :
    OrientValid h W (T4M h) (T4des h) (oT4F h) ((h - 1) / 2) where
  fwd _ ht hd ho := T4F_fwd hh hodd hW ht hd ho
  bwd _ ht hd ho := T4F_bwd hh hodd hW ht hd ho
  dup _ ht _ ht' hd hd' hne e := T4F_dup hh hodd hW ht ht' hd hd' hne e
  card := T4F_card hh hodd
  bal := by omega
  left := by omega

/-- Orientation `T5B`: the forward extras of `T5`. -/
def oT5B (h t : ℕ) : Prop :=
  t = 1 ∨ t = 2 * h ∨ (t % 2 = 0 ∧ 4 ≤ t ∧ t ≤ h - 2)

instance (h : ℕ) : DecidablePred (oT5B h) := fun _ => by unfold oT5B; infer_instance

theorem T5B_fwd {h W t : ℕ} (_hh : 4 ≤ h) (_heven : h % 2 = 0) (_hW1 : 2 ≤ W) (_hW2 : W ≤ h / 2)
    (ht : t ≤ 2 * h)
    (_hd : ¬ T5des h t) (_ho : oT5B h t) : FA h W (T5M h t) := by
  have := T5M_spec (h := h) (t := t) (by omega)
  unfold T5des at _hd; unfold oT5B at _ho; unfold FA; omega

theorem T5B_bwd {h W t : ℕ} (_hh : 4 ≤ h) (_heven : h % 2 = 0) (_hW1 : 2 ≤ W) (_hW2 : W ≤ h / 2)
    (ht : t ≤ 2 * h)
    (_hd : ¬ T5des h t) (_ho : ¬ oT5B h t) : BA h W (T5M h t) := by
  have := T5M_spec (h := h) (t := t) (by omega)
  unfold T5des at _hd; unfold oT5B at _ho; unfold BA; omega

theorem T5B_dup {h W t t' : ℕ} (_hh : 4 ≤ h) (_heven : h % 2 = 0) (_hW1 : 2 ≤ W)
    (_hW2 : W ≤ h / 2) (ht : t ≤ 2 * h) (ht' : t' ≤ 2 * h)
    (_hd : ¬ T5des h t) (_hd' : ¬ T5des h t') (_hne : t ≠ t') (_e : T5M h t = T5M h t') :
    (oT5B h t ↔ ¬ oT5B h t') := by
  have h1 := T5M_spec (h := h) (t := t) (by omega)
  have h2 := T5M_spec (h := h) (t := t') (by omega)
  unfold T5des at _hd _hd'; unfold oT5B; omega

theorem T5B_card {h : ℕ} (hh : 4 ≤ h) (heven : h % 2 = 0) :
    ((range (2 * h + 1)).filter (fun t => ¬ T5des h t ∧ oT5B h t)).card = h / 2 := by
  rw [card_filter_range_of_step (fun n => ind 1 n + ind (2 * h) n + cntE 4 (h - 1) n) _
    (by unfold ind cntE; omega)]
  · obtain ⟨q, rfl | rfl⟩ : ∃ q, h = 2 * q ∨ h = 2 * q + 1 := ⟨h / 2, by omega⟩ <;>
    · unfold ind cntE; omega
  · intro n hn
    have := ind_step 1 n
    have := ind_step (2 * h) n
    have := cntE_step 4 (h - 1) n
    unfold T5des oT5B
    constructor <;> intro hP <;> omega

theorem T5B_orient {h W : ℕ} (hh : 4 ≤ h) (heven : h % 2 = 0) (hW1 : 2 ≤ W) (hW2 : W ≤ h / 2) :
    OrientValid h W (T5M h) (T5des h) (oT5B h) (h / 2) where
  fwd _ ht hd ho := T5B_fwd hh heven hW1 hW2 ht hd ho
  bwd _ ht hd ho := T5B_bwd hh heven hW1 hW2 ht hd ho
  dup _ ht _ ht' hd hd' hne e := T5B_dup hh heven hW1 hW2 ht ht' hd hd' hne e
  card := T5B_card hh heven
  bal := by omega
  left := by omega

/-- Orientation `T5F`: the forward extras of `T5`. -/
def oT5F (h t : ℕ) : Prop :=
  t = 2 ∨ t = 2 * h ∨ (t % 2 = 0 ∧ h + 2 ≤ t ∧ t ≤ 2 * h - 2)

instance (h : ℕ) : DecidablePred (oT5F h) := fun _ => by unfold oT5F; infer_instance

theorem T5F_fwd {h W t : ℕ} (_hh : 4 ≤ h) (_heven : h % 2 = 0) (_hW1 : h + 2 + h / 2 ≤ W)
    (_hW2 : W ≤ 2 * h) (ht : t ≤ 2 * h)
    (_hd : ¬ T5des h t) (_ho : oT5F h t) : FA h W (T5M h t) := by
  have := T5M_spec (h := h) (t := t) (by omega)
  unfold T5des at _hd; unfold oT5F at _ho; unfold FA; omega

theorem T5F_bwd {h W t : ℕ} (_hh : 4 ≤ h) (_heven : h % 2 = 0) (_hW1 : h + 2 + h / 2 ≤ W)
    (_hW2 : W ≤ 2 * h) (ht : t ≤ 2 * h)
    (_hd : ¬ T5des h t) (_ho : ¬ oT5F h t) : BA h W (T5M h t) := by
  have := T5M_spec (h := h) (t := t) (by omega)
  unfold T5des at _hd; unfold oT5F at _ho; unfold BA; omega

theorem T5F_dup {h W t t' : ℕ} (_hh : 4 ≤ h) (_heven : h % 2 = 0) (_hW1 : h + 2 + h / 2 ≤ W)
    (_hW2 : W ≤ 2 * h) (ht : t ≤ 2 * h) (ht' : t' ≤ 2 * h)
    (_hd : ¬ T5des h t) (_hd' : ¬ T5des h t') (_hne : t ≠ t') (_e : T5M h t = T5M h t') :
    (oT5F h t ↔ ¬ oT5F h t') := by
  have h1 := T5M_spec (h := h) (t := t) (by omega)
  have h2 := T5M_spec (h := h) (t := t') (by omega)
  unfold T5des at _hd _hd'; unfold oT5F; omega

theorem T5F_card {h : ℕ} (hh : 4 ≤ h) (heven : h % 2 = 0) :
    ((range (2 * h + 1)).filter (fun t => ¬ T5des h t ∧ oT5F h t)).card = h / 2 + 1 := by
  rw [card_filter_range_of_step (fun n => ind 2 n + ind (2 * h) n + cntE (h + 2) (2 * h - 1) n) _
    (by unfold ind cntE; omega)]
  · obtain ⟨q, rfl | rfl⟩ : ∃ q, h = 2 * q ∨ h = 2 * q + 1 := ⟨h / 2, by omega⟩ <;>
    · unfold ind cntE; omega
  · intro n hn
    have := ind_step 2 n
    have := ind_step (2 * h) n
    have := cntE_step (h + 2) (2 * h - 1) n
    unfold T5des oT5F
    constructor <;> intro hP <;> omega

theorem T5F_orient {h W : ℕ} (hh : 4 ≤ h) (heven : h % 2 = 0) (hW1 : h + 2 + h / 2 ≤ W)
    (hW2 : W ≤ 2 * h) :
    OrientValid h W (T5M h) (T5des h) (oT5F h) (h / 2 + 1) where
  fwd _ ht hd ho := T5F_fwd hh heven hW1 hW2 ht hd ho
  bwd _ ht hd ho := T5F_bwd hh heven hW1 hW2 ht hd ho
  dup _ ht _ ht' hd hd' hne e := T5F_dup hh heven hW1 hW2 ht ht' hd hd' hne e
  card := T5F_card hh heven
  bal := by omega
  left := by omega

/-- Orientation `T6B`: the forward extras of `T6`. -/
def oT6B (h t : ℕ) : Prop :=
  t = 0 ∨ t = 1 ∨ t = 2 * h - 3 ∨ t = 2 * h - 1 ∨ (t % 2 = 1 ∧ h + 5 ≤ t ∧ t ≤ 2 * h - 5)

instance (h : ℕ) : DecidablePred (oT6B h) := fun _ => by unfold oT6B; infer_instance

theorem T6B_fwd {h W t : ℕ} (_hh : 6 ≤ h) (_heven : h % 2 = 0) (_hW : W = 1) (ht : t ≤ 2 * h)
    (_hd : ¬ T6des h t) (_ho : oT6B h t) : FA h W (T6M h t) := by
  have := T6M_spec (h := h) (t := t) (by omega) (by omega)
  unfold T6des at _hd; unfold oT6B at _ho; unfold FA; omega

theorem T6B_bwd {h W t : ℕ} (_hh : 6 ≤ h) (_heven : h % 2 = 0) (_hW : W = 1) (ht : t ≤ 2 * h)
    (_hd : ¬ T6des h t) (_ho : ¬ oT6B h t) : BA h W (T6M h t) := by
  have := T6M_spec (h := h) (t := t) (by omega) (by omega)
  unfold T6des at _hd; unfold oT6B at _ho; unfold BA; omega

theorem T6B_dup {h W t t' : ℕ} (_hh : 6 ≤ h) (_heven : h % 2 = 0) (_hW : W = 1) (ht : t ≤ 2 * h)
    (ht' : t' ≤ 2 * h)
    (_hd : ¬ T6des h t) (_hd' : ¬ T6des h t') (_hne : t ≠ t') (_e : T6M h t = T6M h t') :
    (oT6B h t ↔ ¬ oT6B h t') := by
  have h1 := T6M_spec (h := h) (t := t) (by omega) (by omega)
  have h2 := T6M_spec (h := h) (t := t') (by omega) (by omega)
  unfold T6des at _hd _hd'; unfold oT6B; omega

theorem T6B_card {h : ℕ} (hh : 6 ≤ h) (heven : h % 2 = 0) :
    ((range (2 * h + 1)).filter (fun t => ¬ T6des h t ∧ oT6B h t)).card = 4 + (h / 2 - 4) := by
  rw [card_filter_range_of_step (fun n => ind 0 n + ind 1 n + ind (2 * h - 3) n + ind
      (2 * h - 1) n + cntO (h + 5) (2 * h - 4) n) _
    (by unfold ind cntO; omega)]
  · obtain ⟨q, rfl | rfl⟩ : ∃ q, h = 2 * q ∨ h = 2 * q + 1 := ⟨h / 2, by omega⟩ <;>
    · unfold ind cntO; omega
  · intro n hn
    have := ind_step 0 n
    have := ind_step 1 n
    have := ind_step (2 * h - 3) n
    have := ind_step (2 * h - 1) n
    have := cntO_step (h + 5) (2 * h - 4) n
    unfold T6des oT6B
    constructor <;> intro hP <;> omega

theorem T6B_orient {h W : ℕ} (hh : 6 ≤ h) (heven : h % 2 = 0) (hW : W = 1) :
    OrientValid h W (T6M h) (T6des h) (oT6B h) (4 + (h / 2 - 4)) where
  fwd _ ht hd ho := T6B_fwd hh heven hW ht hd ho
  bwd _ ht hd ho := T6B_bwd hh heven hW ht hd ho
  dup _ ht _ ht' hd hd' hne e := T6B_dup hh heven hW ht ht' hd hd' hne e
  card := T6B_card hh heven
  bal := by omega
  left := by omega

/-- Orientation `TC`: the moves `≤ -(h/2 + 2)` and one copy each of `-1` and `-2`. -/
def oTC (h t : ℕ) : Prop := TCM h t ≤ -((h / 2 + 2 : ℕ) : ℤ) ∨ t = 2 * h ∨ t = 2 * h - 1

instance (h : ℕ) : DecidablePred (oTC h) := fun _ => by unfold oTC; infer_instance

theorem TCM_last {h : ℕ} (hh : 5 ≤ h) : TCM h (2 * h) = -2 ∧ TCM h (2 * h - 1) = -1 := by
  have := TCM_spec (h := h) (t := 2 * h) (by omega) le_rfl
  have := TCM_spec (h := h) (t := 2 * h - 1) (by omega) (by omega)
  omega

theorem TCM_eq_neg_one {h t : ℕ} (hh : 5 ≤ h) (ht : t ≤ 2 * h) (e : TCM h t = -1) :
    t = 2 * h - 2 ∨ t = 2 * h - 1 := by
  have := TCM_spec (h := h) (t := t) (by omega) ht
  omega

theorem TCM_eq_neg_two {h t : ℕ} (hh : 5 ≤ h) (ht : t ≤ 2 * h) (e : TCM h t = -2) :
    t = 2 * h ∨ (h % 2 = 0 ∧ t = h - 1) ∨ (h % 2 = 1 ∧ t = h - 3) := by
  have := TCM_spec (h := h) (t := t) (by omega) ht
  omega

theorem TC_fwd {h W t : ℕ} (_hh : 5 ≤ h) (_hW : W = h ∨ W = h + 1) (ht : t ≤ 2 * h)
    (_hd : ¬ TCdes h t) (_ho : oTC h t) : FA h W (TCM h t) := by
  have := TCM_spec (h := h) (t := t) (by omega) ht
  unfold TCdes at _hd; unfold oTC at _ho; unfold FA; omega

theorem TC_bwd {h W t : ℕ} (_hh : 5 ≤ h) (_hW : W = h ∨ W = h + 1) (ht : t ≤ 2 * h)
    (_hd : ¬ TCdes h t) (_ho : ¬ oTC h t) : BA h W (TCM h t) := by
  have := TCM_spec (h := h) (t := t) (by omega) ht
  have := TCM_last (by omega : 5 ≤ h)
  unfold TCdes at _hd; unfold oTC at _ho; unfold BA; omega

theorem TC_dup {h t t' : ℕ} (hh : 5 ≤ h) (ht : t ≤ 2 * h) (ht' : t' ≤ 2 * h)
    (hne : t ≠ t') (e : TCM h t = TCM h t') :
    (oTC h t ↔ ¬ oTC h t') := by
  have hM := (TC_valid hh).M_le t ht
  by_cases h12 : TCM h t = -1 ∨ TCM h t = -2
  · unfold oTC
    rcases h12 with h1 | h1
    · have a := TCM_eq_neg_one hh ht h1
      have b := TCM_eq_neg_one hh ht' (by rw [← e]; exact h1)
      omega
    · have a := TCM_eq_neg_two hh ht h1
      have b := TCM_eq_neg_two hh ht' (by rw [← e]; exact h1)
      omega
  · exact absurd (TCM_inj hh ht ht' e (by omega) (by omega)) hne

theorem TC_card {h : ℕ} (hh : 5 ≤ h) :
    ((range (2 * h + 1)).filter (fun t => ¬ TCdes h t ∧ oTC h t)).card = (h + 1) / 2 + 1 := by
  have l := TCM_last hh
  have hS : (range (2 * h + 1)).filter (fun t => ¬ TCdes h t ∧ oTC h t) =
      (Icc (h / 2 + 2) h).image (TCneg h) ∪ {2 * h - 1, 2 * h} := by
    ext t
    simp only [mem_filter, mem_range, mem_union, mem_image, mem_Icc, mem_insert, mem_singleton]
    unfold TCdes oTC
    constructor
    · rintro ⟨ht, hd, ho⟩
      rcases ho with ho | ho | ho
      · left
        have hM := (TC_valid hh).M_le t (by omega)
        obtain ⟨a, b⟩ := TCM_TCneg (h := h) (j := (-TCM h t).toNat) hh (by omega) (by omega)
        exact ⟨(-TCM h t).toNat, by omega,
          TCM_inj hh a (by omega) (by rw [b]; omega) (by rw [b]; omega) (by rw [b]; omega)⟩
      · exact Or.inr (Or.inr ho)
      · exact Or.inr (Or.inl ho)
    · rintro (⟨j, hj, rfl⟩ | rfl | rfl)
      · obtain ⟨a, b⟩ := TCM_TCneg hh (by omega) hj.2
        exact ⟨by omega, by omega, Or.inl (by omega)⟩
      · exact ⟨by omega, by omega, Or.inr (Or.inr rfl)⟩
      · exact ⟨by omega, by omega, Or.inr (Or.inl rfl)⟩
  have hinj : Set.InjOn (TCneg h) (Icc (h / 2 + 2) h : Set ℕ) := by
    intro j hj j' hj' e
    rw [mem_coe, mem_Icc] at hj hj'
    have a := TCM_TCneg hh (by omega) hj.2
    have b := TCM_TCneg hh (by omega) hj'.2
    have := congrArg (TCM h) e
    omega
  have hdisj : Disjoint ((Icc (h / 2 + 2) h).image (TCneg h)) {2 * h - 1, 2 * h} := by
    rw [disjoint_left]
    rintro t ht ht'
    obtain ⟨j, hj, rfl⟩ := mem_image.mp ht
    rw [mem_Icc] at hj
    have a := TCM_TCneg hh (by omega) hj.2
    rw [mem_insert, mem_singleton] at ht'
    rcases ht' with ht' | ht' <;> rw [ht'] at a <;> omega
  rw [hS, card_union_of_disjoint hdisj, card_image_of_injOn hinj, Nat.card_Icc,
    card_insert_of_notMem (by rw [mem_singleton]; omega), card_singleton]
  omega

theorem TC_orient {h W : ℕ} (hh : 5 ≤ h) (hW : W = h ∨ W = h + 1) :
    OrientValid h W (TCM h) (TCdes h) (oTC h) ((h + 1) / 2 + 1) where
  fwd _ ht hd ho := TC_fwd hh hW ht hd ho
  bwd _ ht hd ho := TC_bwd hh hW ht hd ho
  dup _ ht _ ht' _ _ hne e := TC_dup hh ht ht' hne e
  card := TC_card hh
  bal := by omega
  left := by omega

/-! ### Theorem M -/

theorem exists_W {m v h : ℕ} (hp : (2 * h + 1).Prime) (hpm : ¬ (2 * h + 1) ∣ m)
    (hpv : ¬ (2 * h + 1) ∣ v) :
    1 ≤ ((v : ZMod (2 * h + 1)) * (m : ZMod (2 * h + 1))⁻¹).val ∧
      ((v : ZMod (2 * h + 1)) * (m : ZMod (2 * h + 1))⁻¹).val ≤ 2 * h := by
  have hcop : Nat.Coprime m (2 * h + 1) := ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpm).symm
  have hlt := ZMod.val_lt ((v : ZMod (2 * h + 1)) * (m : ZMod (2 * h + 1))⁻¹)
  refine ⟨Nat.one_le_iff_ne_zero.mpr fun h0 => hpv ?_, by omega⟩
  rw [← ZMod.natCast_eq_zero_iff, natCast_v hcop, h0, Nat.cast_zero, mul_zero]

/-- **Theorem M.** For every prime `p ≥ 11` and every row `v` prime to `m` and to `p`, there is a
good `p`-block of `T_{pm}` containing `M = {m, 2m, …, hm}` and otherwise only non-A lifts of `v`,
leaving a non-A lift of `v` of the orientation opposite to the A-element unused. -/
theorem exists_mBlock_of_prime_ge_11 (m p v : ℕ)
    (hm_odd : Odd m) (_hm3 : 3 ≤ m) (hp : p.Prime) (hp11 : 11 ≤ p)
    (hpm : ¬ p ∣ m) (hv1 : 1 ≤ v) (hvk : v ≤ (m - 1) / 2)
    (hvm : Nat.Coprime v m) (hpv : ¬ p ∣ v) :
    ∃ B : Block (p * m), B.d = p ∧ B.Good ∧
      (∀ c, 1 ≤ c → c ≤ (p - 1) / 2 → c * m ∈ B.range) ∧
      (∀ x ∈ B.range, (∃ c, 1 ≤ c ∧ c ≤ (p - 1) / 2 ∧ x = c * m) ∨
        (x ∈ lifts m p v ∧ ¬ p ∣ x)) ∧
      (∃ x ∈ lifts m p v, ¬ p ∣ x ∧ x ∉ B.range ∧ OppOrientToA m p v x) := by
  obtain ⟨h, rfl⟩ : ∃ h, p = 2 * h + 1 := by
    rcases hp.eq_two_or_odd with h2 | h2
    · omega
    · exact ⟨p / 2, by omega⟩
  obtain ⟨hW1, hW2⟩ := exists_W (m := m) hp hpm hpv
  obtain ⟨W, hW⟩ : ∃ W, ((v : ZMod (2 * h + 1)) * (m : ZMod (2 * h + 1))⁻¹).val = W := ⟨_, rfl⟩
  rw [hW] at hW1 hW2
  have key := fun {Y M des o F} [DecidablePred des] [DecidablePred o]
      (hT : WalkValid h Y M des) (hO : OrientValid h W M des o F) =>
    exists_block_of_walk (o := o) hp hm_odd hpm hv1 hvk hvm hW hW1 hT hO
  change MBlockSpec m (2 * h + 1) v
  rcases Nat.even_or_odd h with ⟨q, hq⟩ | ⟨q, hq⟩
  · -- `h` even, `h ≥ 6`
    have hh : 6 ≤ h := by
      rcases (show h = 5 ∨ 6 ≤ h by omega) with h5 | h6
      · omega
      · exact h6
    have he : h % 2 = 0 := by omega
    by_cases c1 : W = 1
    · exact key (T6_valid hh he) (T6B_orient hh he c1)
    by_cases c2 : W ≤ h / 2
    · exact key (T5_valid (by omega) he) (T5B_orient (by omega) he (by omega) c2)
    by_cases c3 : W ≤ h - 1
    · exact key (T1_valid (by omega)) (T1B_orient (by omega) (by omega) c3)
    by_cases c4 : W ≤ h + 1
    · exact key (TC_valid (by omega)) (TC_orient (by omega) (by omega))
    by_cases c5 : W ≤ h + 1 + h / 2
    · exact key (T1_valid (by omega)) (T1F_orient (by omega) (by omega) c5)
    · exact key (T5_valid (by omega) he) (T5F_orient (by omega) he (by omega) hW2)
  · -- `h` odd, `h ≥ 5`
    have hh : 5 ≤ h := by omega
    have ho : h % 2 = 1 := by omega
    by_cases c1 : W ≤ (h - 1) / 2
    · exact key (T2_valid (by omega) ho) (T2B_orient (by omega) ho hW1 c1)
    by_cases c2 : W = (h + 1) / 2
    · exact key (T4_valid (by omega) ho) (T4B_orient hh ho c2)
    by_cases c3 : W ≤ h - 1
    · exact key (T1_valid (by omega)) (T1B_orient (by omega) (by omega) c3)
    by_cases c4 : W ≤ h + 1
    · exact key (TC_valid hh) (TC_orient hh (by omega))
    by_cases c5 : W ≤ h + 1 + h / 2
    · exact key (T1_valid (by omega)) (T1F_orient (by omega) (by omega) c5)
    by_cases c6 : W = h + 1 + (h + 1) / 2
    · exact key (T4_valid (by omega) ho) (T4F_orient hh ho c6)
    · exact key (T2_valid (by omega) ho) (T2F_orient hh ho (by omega) hW2)

/-- **Small prime `p = 5`.** If `v · m⁻¹ = 4` in `ZMod 5`, the walk `T1` gives an M-block. -/
theorem exists_mBlock_five (m v : ℕ) (hm_odd : Odd m) (_hm3 : 3 ≤ m) (hpm : ¬ 5 ∣ m)
    (hv1 : 1 ≤ v) (hvk : v ≤ (m - 1) / 2) (hvm : Nat.Coprime v m)
    (hw : (v : ZMod 5) * (m : ZMod 5)⁻¹ = 4) :
    ∃ B : Block (5 * m), B.d = 5 ∧ B.Good ∧
      (∀ c, 1 ≤ c → c ≤ (5 - 1) / 2 → c * m ∈ B.range) ∧
      (∀ x ∈ B.range, (∃ c, 1 ≤ c ∧ c ≤ (5 - 1) / 2 ∧ x = c * m) ∨
        (x ∈ lifts m 5 v ∧ ¬ 5 ∣ x)) ∧
      (∃ x ∈ lifts m 5 v, ¬ 5 ∣ x ∧ x ∉ B.range ∧ OppOrientToA m 5 v x) := by
  have hW : ((v : ZMod (2 * 2 + 1)) * (m : ZMod (2 * 2 + 1))⁻¹).val = 4 := by
    change ((v : ZMod 5) * (m : ZMod 5)⁻¹).val = 4
    rw [hw]
    rfl
  exact exists_block_of_walk (h := 2) (by decide) hm_odd hpm hv1 hvk hvm hW (by omega)
    (T1_valid le_rfl) (T1F_orient le_rfl le_rfl le_rfl)

/-- **Small prime `p = 7`.** If `v · m⁻¹ = 5` in `ZMod 7`, the walk `T1` gives an M-block. -/
theorem exists_mBlock_seven (m v : ℕ) (hm_odd : Odd m) (_hm3 : 3 ≤ m) (hpm : ¬ 7 ∣ m)
    (hv1 : 1 ≤ v) (hvk : v ≤ (m - 1) / 2) (hvm : Nat.Coprime v m)
    (hw : (v : ZMod 7) * (m : ZMod 7)⁻¹ = 5) :
    ∃ B : Block (7 * m), B.d = 7 ∧ B.Good ∧
      (∀ c, 1 ≤ c → c ≤ (7 - 1) / 2 → c * m ∈ B.range) ∧
      (∀ x ∈ B.range, (∃ c, 1 ≤ c ∧ c ≤ (7 - 1) / 2 ∧ x = c * m) ∨
        (x ∈ lifts m 7 v ∧ ¬ 7 ∣ x)) ∧
      (∃ x ∈ lifts m 7 v, ¬ 7 ∣ x ∧ x ∉ B.range ∧ OppOrientToA m 7 v x) := by
  have hW : ((v : ZMod (2 * 3 + 1)) * (m : ZMod (2 * 3 + 1))⁻¹).val = 5 := by
    change ((v : ZMod 7) * (m : ZMod 7)⁻¹).val = 5
    rw [hw]
    rfl
  exact exists_block_of_walk (h := 3) (by decide) hm_odd hpm hv1 hvk hvm hW (by omega)
    (T1_valid (by omega)) (T1F_orient (by omega) le_rfl le_rfl)

end SquareFree

end AutoMath.OpenDiscovery
