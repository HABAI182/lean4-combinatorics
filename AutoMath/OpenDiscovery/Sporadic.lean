import AutoMath.OpenDiscovery.Statement

/-!
# The carousel tournaments `T_15` and `T_21` have no cyclic Hamilton cycle decomposition

Let `F` be a cyclic Hamilton cycle decomposition of `T_n`. For `σ ∈ F` let `d` be the minimal
period of `σ` under conjugation by `x ↦ x + 1`. Distinct conjugates of `σ` lie in `F` and leave
`0` along distinct arcs, so `d ≤ (n - 1) / 2`, and `d ∣ n`. Since `σ` equals its `d`-th
conjugate, `σ (x + d) = σ x + d`.

**`n = 15`** (arc lengths `1, …, 7`). Let `σ ∈ F` be the cycle through `0 → 5`; then
`d ∈ {1, 3, 5}`.
* If `d ∣ 5`, then `σ (x + 5) = σ x + 5`, so `σ 0 = 5`, `σ 5 = 10`, `σ 10 = 0`: a `3`-cycle
  inside a `15`-cycle, impossible.
* If `d = 3`, then `σ x = x + s (x mod 3)` with `s 0 = 5`, and the three conjugates of `σ` leave
  `0` along the arcs `5`, `s 2`, `s 1`, which are therefore pairwise distinct. A finite check over
  the pairs `(s 1, s 2)` shows that no such map is a `15`-cycle (the reduction modulo `3` must
  be a `3`-cycle, forcing `s 1 ≡ s 2 ≡ 2 (mod 3)`, i.e. `s 1, s 2 ∈ {2, 5}`).

**`n = 21`** (arc lengths `1, …, 10`). Let `σ ∈ F` pass through `0 → 7` and `τ ∈ F` through
`0 → 3`; their periods lie in `{1, 3, 7}`.
* If the period of `σ` divides `7`, then `σ ^ 3` fixes `0`; so it is `3`, and as above
  `σ x = x + s (x mod 3)` with `s 0 = 7`, its conjugates using the distinct arcs `7, s 1, s 2`.
* If the period of `τ` divides `3`, then `(τ ^ 7) 0 = 21 = 0`; so it is `7`, and its `7`
  conjugates leave `0` along the arcs `c 0, …, c 6`, where `c x = τ (-x) + x` is `7`-periodic.
  Since `τ` is a permutation, `∑ₓ (τ x - x) = 0`, whence `3 (c 0 + ⋯ + c 6) = 0` in `ZMod 21`.
* Conjugates of `σ` and of `τ` have different periods, so the `3 + 7 = 10` arcs above are
  distinct, hence are all of `1, …, 10`, with sum `55`. Thus `3 (48 - s 1 - s 2) = 0`, i.e.
  `s 1 + s 2 ≡ 6 (mod 7)`. A finite check over the pairs `(s 1, s 2)` shows that this, together
  with the distinctness of the arcs, is incompatible with `σ` being a `21`-cycle.
-/

namespace AutoMath.OpenDiscovery

/-- Conjugation of a permutation of `ZMod n` by the translation `x ↦ x + 1`. -/
private def tr (n : ℕ) (σ : Equiv.Perm (ZMod n)) : Equiv.Perm (ZMod n) :=
  Equiv.addRight (1 : ZMod n) * σ * (Equiv.addRight (1 : ZMod n))⁻¹

private lemma tr_apply (n : ℕ) (σ : Equiv.Perm (ZMod n)) (x : ZMod n) :
    tr n σ x = σ (x - 1) + 1 := by
  simp [tr, Equiv.Perm.mul_apply, sub_eq_add_neg]

private lemma tr_iterate_apply (n : ℕ) (σ : Equiv.Perm (ZMod n)) (j : ℕ) (x : ZMod n) :
    ((tr n)^[j] σ) x = σ (x - j) + j := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', tr_apply, ih, Nat.cast_succ,
      show x - 1 - (j : ZMod n) = x - ((j : ZMod n) + 1) by ring]
    ring

/-- The map `x ↦ x + s (x mod 3)` with steps `s₀`, `s₁`, `s₂` from the residues `0`, `1`, `2`. -/
private def step3 {n : ℕ} (s₀ s₁ s₂ : ZMod n) (x : ZMod n) : ZMod n :=
  x + if x.val % 3 = 0 then s₀ else if x.val % 3 = 1 then s₁ else s₂

/-- Summing a `p`-periodic sequence over `[0, p q)` gives `q` times the sum over `[0, p)`. -/
private lemma sum_range_mul_of_periodic {M : Type*} [AddCommMonoid M] (f : ℕ → M) (p : ℕ)
    (hf : ∀ k, f (p + k) = f k) (q : ℕ) :
    ∑ k ∈ Finset.range (p * q), f k = q • ∑ k ∈ Finset.range p, f k := by
  have hshift : ∀ m k, f (p * m + k) = f k := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro k
      rw [mul_add_one, Nat.add_assoc, ih, hf]
  induction q with
  | zero => simp
  | succ q ih =>
    rw [mul_add_one, Finset.sum_range_add, ih, succ_nsmul,
      Finset.sum_congr rfl fun k _ => hshift q k]

section General

variable {n : ℕ} {F : Set (Equiv.Perm (ZMod n))} {σ τ : Equiv.Perm (ZMod n)}

private lemma sum_zmod_eq_sum_range [NeZero n] {M : Type*} [AddCommMonoid M] (g : ZMod n → M) :
    ∑ x, g x = ∑ k ∈ Finset.range n, g k :=
  Finset.sum_nbij' ZMod.val Nat.cast (fun x _ => Finset.mem_range.2 (ZMod.val_lt x))
    (fun _ _ => Finset.mem_univ _) (fun x _ => ZMod.natCast_zmod_val x)
    (fun _ hk => ZMod.val_cast_of_lt (Finset.mem_range.1 hk))
    (fun x _ => by rw [ZMod.natCast_zmod_val])

private lemma iterate_tr_mem (hF : IsCyclicHamDecomp n F) (hσ : σ ∈ F) (j : ℕ) :
    (tr n)^[j] σ ∈ F := by
  induction j with
  | zero => simpa using hσ
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact hF.2.2 _ ih

private lemma isPeriodicPt_tr (σ : Equiv.Perm (ZMod n)) : Function.IsPeriodicPt (tr n) n σ := by
  change (tr n)^[n] σ = σ
  ext x
  rw [tr_iterate_apply, ZMod.natCast_self, sub_zero, add_zero]

private lemma minimalPeriod_tr_dvd (σ : Equiv.Perm (ZMod n)) :
    Function.minimalPeriod (tr n) σ ∣ n :=
  (isPeriodicPt_tr σ).minimalPeriod_dvd

/-- Two members of the decomposition leaving `0` along the same arc coincide. -/
private lemma eq_of_apply_zero (hF : IsCyclicHamDecomp n F) (hσ : σ ∈ F) (hτ : τ ∈ F)
    (h : σ 0 = τ 0) : σ = τ :=
  (hF.2.1 0 _ ((hF.1 σ hσ).2.2 0)).unique ⟨hσ, rfl⟩ ⟨hτ, h.symm⟩

private lemma iterate_inj (hF : IsCyclicHamDecomp n F) (hσ : σ ∈ F) {i j : ℕ}
    (hi : i < Function.minimalPeriod (tr n) σ) (hj : j < Function.minimalPeriod (tr n) σ)
    (h : ((tr n)^[i] σ) 0 = ((tr n)^[j] σ) 0) : i = j :=
  Function.iterate_injOn_Iio_minimalPeriod hi hj
    (eq_of_apply_zero hF (iterate_tr_mem hF hσ i) (iterate_tr_mem hF hσ j) h)

/-- Conjugates of members of the decomposition with different periods leave `0` along different
arcs. -/
private lemma apply_zero_ne [NeZero n] (hF : IsCyclicHamDecomp n F) (hσ : σ ∈ F) (hτ : τ ∈ F)
    (hd : Function.minimalPeriod (tr n) σ ≠ Function.minimalPeriod (tr n) τ) (i j : ℕ) :
    ((tr n)^[i] σ) 0 ≠ ((tr n)^[j] τ) 0 := by
  intro h
  apply hd
  have he := eq_of_apply_zero hF (iterate_tr_mem hF hσ i) (iterate_tr_mem hF hτ j) h
  rw [← Function.minimalPeriod_apply_iterate
      (Function.mk_mem_periodicPts (NeZero.pos n) (isPeriodicPt_tr σ)) i, he,
    Function.minimalPeriod_apply_iterate
      (Function.mk_mem_periodicPts (NeZero.pos n) (isPeriodicPt_tr τ)) j]

private lemma arc_iterate (hF : IsCyclicHamDecomp n F) (hσ : σ ∈ F) (j : ℕ) :
    (((tr n)^[j] σ) 0).val ∈ Finset.Icc 1 ((n - 1) / 2) := by
  have hA := (hF.1 _ (iterate_tr_mem hF hσ j)).2.2 0
  unfold IsArc at hA
  rwa [sub_zero] at hA

private lemma minimalPeriod_tr_le [NeZero n] (hF : IsCyclicHamDecomp n F) (hσ : σ ∈ F) :
    Function.minimalPeriod (tr n) σ ≤ (n - 1) / 2 := by
  have key := Finset.card_le_card_of_injOn (s := Finset.range (Function.minimalPeriod (tr n) σ))
    (t := Finset.Icc 1 ((n - 1) / 2)) (fun j => (((tr n)^[j] σ) 0).val)
    (fun j _ => arc_iterate hF hσ j) ?_
  · simpa using key
  · intro i hi j hj hij
    rw [Finset.coe_range] at hi hj
    exact iterate_inj hF hσ hi hj (ZMod.val_injective _ hij)

/-- A permutation equal to its `k`-th conjugate commutes with translation by `k`. -/
private lemma comm_of_dvd {k : ℕ} (hk : Function.minimalPeriod (tr n) σ ∣ k) (x : ZMod n) :
    σ (x + k) = σ x + k := by
  have h : (tr n)^[k] σ = σ := Function.isPeriodicPt_iff_minimalPeriod_dvd.2 hk
  have hx := DFunLike.congr_fun h (x + k)
  rw [tr_iterate_apply, add_sub_cancel_right] at hx
  exact hx.symm

private lemma dvd_of_pow_apply_zero [NeZero n] (hσ : IsHamCycle n σ) {k : ℕ} (h : (σ ^ k) 0 = 0) :
    n ∣ k := by
  obtain ⟨hcyc, hmove, -⟩ := hσ
  have hsupp : σ.support = Finset.univ :=
    Finset.eq_univ_of_forall fun x => Equiv.Perm.mem_support.2 (hmove x)
  have hord : orderOf σ = n := by
    rw [hcyc.orderOf, hsupp, Finset.card_univ, ZMod.card]
  exact hord ▸ orderOf_dvd_of_pow_eq_one ((hcyc.pow_eq_one_iff' (hmove 0)).2 h)

private lemma pow_self_apply_zero [NeZero n] (hσ : IsHamCycle n σ) : (σ ^ n) 0 = 0 := by
  obtain ⟨hcyc, hmove, -⟩ := hσ
  have hsupp : σ.support = Finset.univ :=
    Finset.eq_univ_of_forall fun x => Equiv.Perm.mem_support.2 (hmove x)
  have hord : orderOf σ = n := by
    rw [hcyc.orderOf, hsupp, Finset.card_univ, ZMod.card]
  have h1 := pow_orderOf_eq_one σ
  rw [hord] at h1
  rw [h1]
  rfl

private lemma pow_apply_zero_of_comm {a : ZMod n} (h0 : σ 0 = a)
    (hc : ∀ x, σ (x + a) = σ x + a) (j : ℕ) : (σ ^ j) 0 = j * a := by
  have hstep : ∀ i : ℕ, σ (i * a) = i * a + a := by
    intro i
    induction i with
    | zero => simp [h0]
    | succ i ih => rw [Nat.cast_succ, add_one_mul, hc, ih]
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hstep, Nat.cast_succ, add_one_mul]

private lemma sub_shift {a : ZMod n} (hc : ∀ x, σ (x + a) = σ x + a) (q : ℕ) (r : ZMod n) :
    σ (r + q * a) - (r + q * a) = σ r - r := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.cast_succ, add_one_mul, ← add_assoc, hc, ← ih]
    ring

/-- A permutation commuting with translation by `3` is of the form `step3`. -/
private lemma eq_step3 [NeZero n] (hc : ∀ x, σ (x + 3) = σ x + 3) (x : ZMod n) :
    σ x = step3 (σ 0) (σ 1 - 1) (σ 2 - 2) x := by
  have hx : ((x.val % 3 : ℕ) : ZMod n) + ((x.val / 3 : ℕ) : ZMod n) * 3 = x := by
    have := congrArg (Nat.cast : ℕ → ZMod n) (Nat.mod_add_div x.val 3)
    push_cast at this
    rwa [ZMod.natCast_zmod_val, mul_comm] at this
  have key := sub_shift hc (x.val / 3) ((x.val % 3 : ℕ) : ZMod n)
  rw [hx] at key
  unfold step3
  rcases (by omega : x.val % 3 = 0 ∨ x.val % 3 = 1 ∨ x.val % 3 = 2) with hr | hr | hr
  · rw [ite_eq_left hr]
    rw [hr, Nat.cast_zero, sub_zero] at key
    exact eq_add_of_sub_eq' key
  · rw [ite_eq_right (by omega), ite_eq_left hr]
    rw [hr, Nat.cast_one] at key
    exact eq_add_of_sub_eq' key
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [hr, Nat.cast_ofNat] at key
    exact eq_add_of_sub_eq' key

/-- The conjugates of a permutation commuting with translation by `3` leave `0` along the arcs
`σ 2 - 2` and `σ 1 - 1`. -/
private lemma period3_apply (hc : ∀ x, σ (x + 3) = σ x + 3) :
    ((tr n)^[1] σ) 0 = σ 2 - 2 ∧ ((tr n)^[2] σ) 0 = σ 1 - 1 := by
  rw [tr_iterate_apply, tr_iterate_apply, Nat.cast_one, Nat.cast_ofNat]
  have h1 := hc (0 - 1)
  have h2 := hc (0 - 2)
  rw [show (0 : ZMod n) - 1 + 3 = 2 by ring] at h1
  rw [show (0 : ZMod n) - 2 + 3 = 1 by ring] at h2
  constructor
  · rw [h1]
    ring
  · rw [h2]
    ring

end General

/-! ### `T_15` -/

/-- For admissible, pairwise distinct arcs `5, s₁, s₂`, the orbit of `0` under `step3 5 s₁ s₂`
either misses `0` at time `15` or returns to `0` before time `15`. -/
private def Short15 (s₁ s₂ : ZMod 15) : Prop :=
  s₁.val ∈ Finset.Icc 1 ((15 - 1) / 2) → s₂.val ∈ Finset.Icc 1 ((15 - 1) / 2) →
    s₁ ≠ 5 → s₂ ≠ 5 → s₁ ≠ s₂ → (step3 5 s₁ s₂)^[15] 0 = 0 →
    ∃ k < 15, 0 < k ∧ (step3 5 s₁ s₂)^[k] 0 = 0

private instance (s₁ s₂ : ZMod 15) : Decidable (Short15 s₁ s₂) := by
  unfold Short15
  infer_instance

private lemma short15 : ∀ s₁ s₂ : ZMod 15, Short15 s₁ s₂ := by
  decide

/-- The carousel tournament `T_15` has no cyclic Hamilton cycle decomposition. -/
theorem no_cyclic_ham_decomp_15 :
    ¬ ∃ F : Set (Equiv.Perm (ZMod 15)), IsCyclicHamDecomp 15 F := by
  rintro ⟨F, hF⟩
  obtain ⟨σ, ⟨hσF, hσ0⟩, -⟩ := hF.2.1 0 5 (by unfold IsArc; decide)
  have hσ := hF.1 σ hσF
  have hdivs : ∀ e < 8, e ∣ 15 → e ∣ 5 ∨ e = 3 := by decide
  have hd_le := minimalPeriod_tr_le hF hσF
  rcases hdivs _ (by omega) (minimalPeriod_tr_dvd σ) with h5 | h3
  · -- `σ` commutes with `x ↦ x + 5`, so `σ ^ 3` fixes `0`
    have hc : ∀ x : ZMod 15, σ (x + 5) = σ x + 5 := fun x => by
      have := comm_of_dvd h5 x
      rwa [Nat.cast_ofNat] at this
    have := dvd_of_pow_apply_zero hσ (k := 3) (by rw [pow_apply_zero_of_comm hσ0 hc]; decide)
    exact absurd this (by decide)
  · -- `σ` commutes with `x ↦ x + 3`
    have hc : ∀ x : ZMod 15, σ (x + 3) = σ x + 3 := fun x => by
      have := comm_of_dvd (dvd_of_eq h3) x
      rwa [Nat.cast_ofNat] at this
    obtain ⟨e1, e2⟩ := period3_apply hc
    have hform := eq_step3 hc
    rw [hσ0] at hform
    have hinj : ∀ i j, i < 3 → j < 3 → ((tr 15)^[i] σ) 0 = ((tr 15)^[j] σ) 0 → i = j :=
      fun i j hi hj h => iterate_inj hF hσF (by omega) (by omega) h
    have hs₁5 : σ 1 - 1 ≠ 5 := fun h =>
      absurd (hinj 2 0 (by norm_num) (by norm_num) (by rw [e2, h]; exact hσ0.symm)) (by norm_num)
    have hs₂5 : σ 2 - 2 ≠ 5 := fun h =>
      absurd (hinj 1 0 (by norm_num) (by norm_num) (by rw [e1, h]; exact hσ0.symm)) (by norm_num)
    have hs₁₂ : σ 1 - 1 ≠ σ 2 - 2 := fun h =>
      absurd (hinj 2 1 (by norm_num) (by norm_num) (by rw [e2, e1, h])) (by norm_num)
    have hg : ⇑σ = step3 5 (σ 1 - 1) (σ 2 - 2) := funext hform
    obtain ⟨k, hk15, hk0, hk⟩ := short15 _ _ (hσ.2.2 1) (hσ.2.2 2) hs₁5 hs₂5 hs₁₂
      (by rw [← hg, ← Equiv.Perm.coe_pow]; exact pow_self_apply_zero hσ)
    have := dvd_of_pow_apply_zero hσ (k := k) (by rw [Equiv.Perm.coe_pow, hg]; exact hk)
    omega

/-! ### `T_21` -/

/-- For admissible, pairwise distinct arcs `7, s₁, s₂` with `s₁ + s₂ ≡ 6 (mod 7)`, the orbit of
`0` under `step3 7 s₁ s₂` either misses `0` at time `21` or returns to `0` before time `21`. -/
private def Short21 (s₁ s₂ : ZMod 21) : Prop :=
  s₁.val ∈ Finset.Icc 1 ((21 - 1) / 2) → s₂.val ∈ Finset.Icc 1 ((21 - 1) / 2) →
    s₁ ≠ 7 → s₂ ≠ 7 → s₁ ≠ s₂ → 3 * (48 - s₁ - s₂) = 0 → (step3 7 s₁ s₂)^[21] 0 = 0 →
    ∃ k < 21, 0 < k ∧ (step3 7 s₁ s₂)^[k] 0 = 0

private instance (s₁ s₂ : ZMod 21) : Decidable (Short21 s₁ s₂) := by
  unfold Short21
  infer_instance

private lemma short21 : ∀ s₁ s₂ : ZMod 21, Short21 s₁ s₂ := by
  decide

/-- The arcs leaving `0` in `T_21`. -/
private def arcs21 : Finset (ZMod 21) :=
  Finset.univ.filter fun x => x.val ∈ Finset.Icc 1 ((21 - 1) / 2)

private lemma card_arcs21 : arcs21.card = 10 := by
  decide

private lemma sum_arcs21 : ∑ x ∈ arcs21, x = 55 := by
  decide

/-- The carousel tournament `T_21` has no cyclic Hamilton cycle decomposition. -/
theorem no_cyclic_ham_decomp_21 :
    ¬ ∃ F : Set (Equiv.Perm (ZMod 21)), IsCyclicHamDecomp 21 F := by
  rintro ⟨F, hF⟩
  have hdivs : ∀ e < 11, e ∣ 21 → e = 1 ∨ e = 3 ∨ e = 7 := by decide
  -- the cycle `σ` through `0 → 7` has period `3`
  obtain ⟨σ, ⟨hσF, hσ0⟩, -⟩ := hF.2.1 0 7 (by unfold IsArc; decide)
  have hσ := hF.1 σ hσF
  have hσ7 : ¬ Function.minimalPeriod (tr 21) σ ∣ 7 := fun h7 => by
    have hc : ∀ x : ZMod 21, σ (x + 7) = σ x + 7 := fun x => by
      have := comm_of_dvd h7 x
      rwa [Nat.cast_ofNat] at this
    have := dvd_of_pow_apply_zero hσ (k := 3) (by rw [pow_apply_zero_of_comm hσ0 hc]; decide)
    exact absurd this (by decide)
  have hσd : Function.minimalPeriod (tr 21) σ = 3 := by
    have := minimalPeriod_tr_le hF hσF
    rcases hdivs _ (by omega) (minimalPeriod_tr_dvd σ) with h | h | h
    · exact absurd (by rw [h]; exact one_dvd 7) hσ7
    · exact h
    · exact absurd (dvd_of_eq h) hσ7
  -- the cycle `τ` through `0 → 3` has period `7`
  obtain ⟨τ, ⟨hτF, hτ0⟩, -⟩ := hF.2.1 0 3 (by unfold IsArc; decide)
  have hτ := hF.1 τ hτF
  have hτ3 : ¬ Function.minimalPeriod (tr 21) τ ∣ 3 := fun h3 => by
    have hc : ∀ x : ZMod 21, τ (x + 3) = τ x + 3 := fun x => by
      have := comm_of_dvd h3 x
      rwa [Nat.cast_ofNat] at this
    have := dvd_of_pow_apply_zero hτ (k := 7) (by rw [pow_apply_zero_of_comm hτ0 hc]; decide)
    exact absurd this (by decide)
  have hτd : Function.minimalPeriod (tr 21) τ = 7 := by
    have := minimalPeriod_tr_le hF hτF
    rcases hdivs _ (by omega) (minimalPeriod_tr_dvd τ) with h | h | h
    · exact absurd (by rw [h]; exact one_dvd 3) hτ3
    · exact absurd (dvd_of_eq h) hτ3
    · exact h
  -- structure of `σ`
  have hcσ : ∀ x : ZMod 21, σ (x + 3) = σ x + 3 := fun x => by
    have := comm_of_dvd (dvd_of_eq hσd) x
    rwa [Nat.cast_ofNat] at this
  obtain ⟨e1, e2⟩ := period3_apply hcσ
  have hform := eq_step3 hcσ
  rw [hσ0] at hform
  have hinjσ : ∀ i j, i < 3 → j < 3 → ((tr 21)^[i] σ) 0 = ((tr 21)^[j] σ) 0 → i = j :=
    fun i j hi hj h => iterate_inj hF hσF (by omega) (by omega) h
  have hs₁7 : σ 1 - 1 ≠ 7 := fun h =>
    absurd (hinjσ 2 0 (by norm_num) (by norm_num) (by rw [e2, h]; exact hσ0.symm)) (by norm_num)
  have hs₂7 : σ 2 - 2 ≠ 7 := fun h =>
    absurd (hinjσ 1 0 (by norm_num) (by norm_num) (by rw [e1, h]; exact hσ0.symm)) (by norm_num)
  have hs₁₂ : σ 1 - 1 ≠ σ 2 - 2 := fun h =>
    absurd (hinjσ 2 1 (by norm_num) (by norm_num) (by rw [e2, e1, h])) (by norm_num)
  -- structure of `τ`: `3 (c 0 + ⋯ + c 6) = 0`
  have hcτ : ∀ x : ZMod 21, τ (x + 7) = τ x + 7 := fun x => by
    have := comm_of_dvd (dvd_of_eq hτd) x
    rwa [Nat.cast_ofNat] at this
  have hper : ∀ k : ℕ, τ (-((7 + k : ℕ) : ZMod 21)) - -((7 + k : ℕ) : ZMod 21) =
      τ (-(k : ZMod 21)) - -(k : ZMod 21) := by
    intro k
    have := hcτ (-((7 + k : ℕ) : ZMod 21))
    rw [show -((7 + k : ℕ) : ZMod 21) + 7 = -(k : ZMod 21) by push_cast; ring] at this
    rw [this]
    push_cast
    ring
  have hsum0 : ∑ x : ZMod 21, (τ (-x) - -x) = 0 := by
    have h1 := Equiv.sum_comp ((Equiv.neg (ZMod 21)).trans τ) (fun x => x)
    have h2 := Equiv.sum_comp (Equiv.neg (ZMod 21)) (fun x => x)
    simp only [Equiv.trans_apply, Equiv.neg_apply] at h1 h2
    rw [Finset.sum_sub_distrib, h1, h2, sub_self]
  have hV : 3 * ∑ k ∈ Finset.range 7, ((tr 21)^[k] τ) 0 = 0 := by
    have h := sum_range_mul_of_periodic
      (fun k : ℕ => τ (-(k : ZMod 21)) - -(k : ZMod 21)) 7 hper 3
    simp only [Nat.reduceMul] at h
    rw [← sum_zmod_eq_sum_range (fun x : ZMod 21 => τ (-x) - -x), hsum0, nsmul_eq_mul,
      Nat.cast_ofNat] at h
    have hv : ∀ k : ℕ, ((tr 21)^[k] τ) 0 = τ (-(k : ZMod 21)) - -(k : ZMod 21) := fun k => by
      rw [tr_iterate_apply, zero_sub]
      ring
    rw [Finset.sum_congr rfl fun k _ => hv k]
    exact h.symm
  -- the `3 + 7` arcs used by the conjugates of `σ` and `τ` are all of the arcs
  set A := (Finset.range 3).image fun i => ((tr 21)^[i] σ) 0 with hA
  set B := (Finset.range 7).image fun j => ((tr 21)^[j] τ) 0 with hB
  have hinjA : Set.InjOn (fun i => ((tr 21)^[i] σ) 0) (Finset.range 3 : Set ℕ) :=
    fun i hi j hj h => hinjσ i j (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) h
  have hinjB : Set.InjOn (fun j => ((tr 21)^[j] τ) 0) (Finset.range 7 : Set ℕ) :=
    fun i hi j hj h => iterate_inj hF hτF (by rw [hτd]; exact Finset.mem_range.1 hi)
      (by rw [hτd]; exact Finset.mem_range.1 hj) h
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hxA
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hxB
    exact apply_zero_ne hF hσF hτF (by rw [hσd, hτd]; decide) i j hj.symm
  have hsub : A ∪ B ⊆ arcs21 := by
    intro x hx
    rw [arcs21, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_union.1 hx with hx | hx
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact arc_iterate hF hσF i
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
      exact arc_iterate hF hτF j
  have hAB : A ∪ B = arcs21 := by
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [card_arcs21, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinjA,
      Finset.card_image_of_injOn hinjB, Finset.card_range, Finset.card_range]
  have hsum : 7 + (σ 2 - 2) + (σ 1 - 1) + ∑ k ∈ Finset.range 7, ((tr 21)^[k] τ) 0 = 55 := by
    rw [← sum_arcs21, ← hAB, Finset.sum_union hdisj, Finset.sum_image hinjA,
      Finset.sum_image hinjB, Finset.sum_range_succ (fun i => ((tr 21)^[i] σ) 0) 2,
      Finset.sum_range_succ (fun i => ((tr 21)^[i] σ) 0) 1, Finset.sum_range_one, ← e1, ← e2]
    rw [show ((tr 21)^[0] σ) 0 = 7 from hσ0]
  have h48 : 3 * (48 - (σ 1 - 1) - (σ 2 - 2)) = 0 := by
    rw [← hV, eq_sub_of_add_eq' hsum]
    ring
  have hg : ⇑σ = step3 7 (σ 1 - 1) (σ 2 - 2) := funext hform
  obtain ⟨k, hk21, hk0, hk⟩ := short21 _ _ (hσ.2.2 1) (hσ.2.2 2) hs₁7 hs₂7 hs₁₂ h48
    (by rw [← hg, ← Equiv.Perm.coe_pow]; exact pow_self_apply_zero hσ)
  have := dvd_of_pow_apply_zero hσ (k := k) (by rw [Equiv.Perm.coe_pow, hg]; exact hk)
  omega

end AutoMath.OpenDiscovery
