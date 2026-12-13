import AutoMath.OpenDiscovery.Statement

/-!
# Carousel tournaments of prime-power order — Formal Proof

Let `n = p ^ k` with `p` an odd prime and `k ≥ 2`, and suppose `F` were a cyclic Hamilton cycle
decomposition of `T_n`. Put `a = p ^ (k - 1)`, an arc length of `T_n`, and let `σ ∈ F` be the
cycle through the arc `0 → a`.

* Conjugating by `x ↦ x + 1` keeps `σ` inside `F`; the `j`-fold conjugate is
  `x ↦ σ (x - j) + j`. Its minimal period `d` divides `n`.
* Distinct conjugates in `F` leave `0` along distinct arcs, and only `(n - 1) / 2` arcs leave
  `0`, so `d ≤ (n - 1) / 2 < n`. Hence `d` is a proper divisor of `p ^ k` and divides `a`.
* Therefore `σ` commutes with translation by `a`, so `σ (j * a) = (j + 1) * a`, and
  `(σ ^ p) 0 = p * a = 0`. A cycle moving every point has order `n = p ^ k`, but `σ ^ p = 1`
  forces `p ^ k ∣ p`, which is impossible for `k ≥ 2`.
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

/-- Main theorem: for an odd prime `p` and `k ≥ 2`, the carousel tournament `T_{p^k}` has no
cyclic Hamilton cycle decomposition. -/
theorem target_proof : TargetProp := by
  intro p k hp hp2 hk hF
  obtain ⟨F, hHam, hUniq, hInv⟩ := hF
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  -- the distinguished arc length `a = p ^ (k - 1)`
  set a : ℕ := p ^ (k - 1) with ha_def
  have hpk : p ^ k = p * a := by
    rw [ha_def, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
  have ha_pos : 0 < a := pow_pos hp.pos _
  have h3a : 3 * a ≤ p * a := Nat.mul_le_mul_right a hp3
  have ha_lt : a < p ^ k := by
    rw [hpk]
    omega
  have ha_le : a ≤ (p ^ k - 1) / 2 := by
    rw [Nat.le_div_iff_mul_le (by norm_num), hpk]
    omega
  have harc : IsArc (p ^ k) 0 (a : ZMod (p ^ k)) := by
    unfold IsArc
    rw [sub_zero, ZMod.val_natCast, Nat.mod_eq_of_lt ha_lt]
    exact Finset.mem_Icc.2 ⟨ha_pos, ha_le⟩
  obtain ⟨σ, ⟨hσF, hσ0⟩, -⟩ := hUniq 0 _ harc
  -- every conjugate of `σ` by a translation lies in `F`
  have hiterF : ∀ j : ℕ, (tr (p ^ k))^[j] σ ∈ F := by
    intro j
    induction j with
    | zero => simpa using hσF
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact hInv _ ih
  -- conjugating `p ^ k` times returns `σ`
  have hper : Function.IsPeriodicPt (tr (p ^ k)) (p ^ k) σ := by
    change (tr (p ^ k))^[p ^ k] σ = σ
    ext x
    rw [tr_iterate_apply, ZMod.natCast_self, sub_zero, add_zero]
  set d := Function.minimalPeriod (tr (p ^ k)) σ with hd_def
  have hd_dvd : d ∣ p ^ k := hper.minimalPeriod_dvd
  -- the first `d` conjugates leave `0` along distinct arcs, so `d ≤ (p ^ k - 1) / 2`
  have hd_le : d ≤ (p ^ k - 1) / 2 := by
    have key := Finset.card_le_card_of_injOn (s := Finset.range d)
      (t := Finset.Icc 1 ((p ^ k - 1) / 2))
      (fun j => (((tr (p ^ k))^[j] σ) 0).val) ?_ ?_
    · simpa using key
    · intro j _
      have hA := (hHam _ (hiterF j)).2.2 0
      unfold IsArc at hA
      simpa using hA
    · intro i hi j hj hij
      rw [Finset.coe_range] at hi hj
      have hval : ((tr (p ^ k))^[i] σ) 0 = ((tr (p ^ k))^[j] σ) 0 := ZMod.val_injective _ hij
      have hA : IsArc (p ^ k) 0 (((tr (p ^ k))^[i] σ) 0) := (hHam _ (hiterF i)).2.2 0
      have heq : (tr (p ^ k))^[i] σ = (tr (p ^ k))^[j] σ :=
        (hUniq 0 _ hA).unique ⟨hiterF i, rfl⟩ ⟨hiterF j, hval.symm⟩
      exact Function.iterate_injOn_Iio_minimalPeriod hi hj heq
  -- hence `d` is a proper divisor of `p ^ k`, so it divides `a = p ^ (k - 1)`
  have hd_dvd_a : d ∣ a := by
    obtain ⟨i, hi, hdi⟩ := (Nat.dvd_prime_pow hp).1 hd_dvd
    have hik : i ≠ k := by
      rintro rfl
      have hpos : 0 < p ^ i := pow_pos hp.pos _
      have := Nat.div_le_self (p ^ i - 1) 2
      omega
    rw [hdi, ha_def]
    exact pow_dvd_pow p (by omega)
  -- so `σ` commutes with translation by `a`
  have hcomm : ∀ x : ZMod (p ^ k), σ (x - a) + a = σ x := by
    have hpa : (tr (p ^ k))^[a] σ = σ :=
      Function.isPeriodicPt_iff_minimalPeriod_dvd.2 hd_dvd_a
    intro x
    have hx := DFunLike.congr_fun hpa x
    rwa [tr_iterate_apply] at hx
  have hstep : ∀ j : ℕ, σ ((j : ZMod (p ^ k)) * a) = ((j : ZMod (p ^ k)) + 1) * a := by
    intro j
    induction j with
    | zero => simpa using hσ0
    | succ j ih =>
      have hx := hcomm (((j : ZMod (p ^ k)) + 1) * a)
      rw [show ((j : ZMod (p ^ k)) + 1) * a - a = (j : ZMod (p ^ k)) * a by ring, ih] at hx
      rw [Nat.cast_succ, ← hx]
      ring
  have hpow : ∀ j : ℕ, (σ ^ j) 0 = (j : ZMod (p ^ k)) * a := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, hstep, Nat.cast_succ]
  have hfix : (σ ^ p) 0 = 0 := by
    rw [hpow, ← Nat.cast_mul, ← hpk, ZMod.natCast_self]
  obtain ⟨hcyc, hmove, -⟩ := hHam σ hσF
  have hσp : σ ^ p = 1 := (hcyc.pow_eq_one_iff' (hmove 0)).2 hfix
  have hsupp : σ.support = Finset.univ :=
    Finset.eq_univ_of_forall fun x => Equiv.Perm.mem_support.2 (hmove x)
  have hord : orderOf σ = p ^ k := by
    rw [hcyc.orderOf, hsupp, Finset.card_univ, ZMod.card]
  have hdvd : p ^ k ∣ p := hord ▸ orderOf_dvd_of_pow_eq_one hσp
  have hle : p ^ k ≤ p := Nat.le_of_dvd hp.pos hdvd
  have hpp : p * p ≤ p := by
    rw [← pow_two]
    exact le_trans (Nat.pow_le_pow_right hp.pos hk) hle
  have h3p : 3 * p ≤ p * p := Nat.mul_le_mul_right p hp3
  omega

/-- Corollary: it is not the case that every carousel tournament `T_n` (`n` odd, `n ≥ 3`) has a
cyclic Hamilton cycle decomposition; `T_9` has none. -/
theorem not_all_odd_orders :
    ¬ ∀ n : ℕ, Odd n → 3 ≤ n → ∃ F : Set (Equiv.Perm (ZMod n)), IsCyclicHamDecomp n F := by
  intro h
  exact target_proof 3 2 Nat.prime_three (by decide) le_rfl (h 9 ⟨4, rfl⟩ (by norm_num))

end AutoMath.OpenDiscovery
