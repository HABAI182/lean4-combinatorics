import AutoMath.OpenDiscovery.AllOdd.WBase

/-!
# `INTRO(5)` and `INTRO(7)` on a base with a class spare

The prime introduction `INTRO(p)` of `SquareFree/Intro.lean` (`exists_introDecomp`) and the
preservation lemma `inv_of_intro` apply to an arbitrary decomposition `D(m)` with `p ∤ m`; they
never use that `m` is square-free. This file feeds them the finite `TABLE` M-blocks:

* `P = 7`, `w = v m⁻¹ ∈ {1, 2, 5}`: templates `T2`, the explicit walk `walk72`, and `T1`
  (`mBlockSpec_seven`);
* `P = 5`, `w = 4`: template `T1` (`exists_mBlock_five`), plus a fourth free row for the gcd fix.

## Main results

* `invP_intro_seven` — `Inv_P(m)` with a class spare for `7` gives `Inv_P(7 m)`.
* `invP_intro_five` — a free anchor pair, a class spare for `5` and a fourth free row give
  `Inv_P(5 m)`.
-/

namespace AutoMath.OpenDiscovery.AllOdd

open Finset AutoMath.OpenDiscovery.SquareFree

/-- **M-block for `P = 7`** in each class `w ∈ {1, 2, 5}` (Theorem M in the form of
`SquareFree/MBlock.lean`). -/
theorem mBlockSpec_seven {m v : ℕ} (hm : Odd m) (hpm : ¬ 7 ∣ m) (hv1 : 1 ≤ v)
    (hvk : v ≤ (m - 1) / 2) (hvm : Nat.Coprime v m)
    (hw : (v : ZMod 7) * (m : ZMod 7)⁻¹ = 1 ∨ (v : ZMod 7) * (m : ZMod 7)⁻¹ = 2 ∨
      (v : ZMod 7) * (m : ZMod 7)⁻¹ = 5) :
    MBlockSpec m 7 v := by
  have key : ∀ W : ℕ, (v : ZMod 7) * (m : ZMod 7)⁻¹ = (W : ZMod 7) → W < 7 →
      ((v : ZMod (2 * 3 + 1)) * (m : ZMod (2 * 3 + 1))⁻¹).val = W := fun W hW hW7 => by
    change ((v : ZMod 7) * (m : ZMod 7)⁻¹).val = W
    rw [hW, ZMod.val_natCast, Nat.mod_eq_of_lt hW7]
  have h7 : (2 * 3 + 1).Prime := by decide
  rcases hw with hw | hw | hw
  · exact exists_block_of_walk (h := 3) h7 hm hpm hv1 hvk hvm (key 1 hw (by omega)) le_rfl
      (T2_valid le_rfl rfl) (T2B_orient le_rfl rfl le_rfl le_rfl)
  · exact exists_block_of_walk (h := 3) h7 hm hpm hv1 hvk hvm (key 2 hw (by omega))
      (by omega) walk72 orient72
  · exact exists_block_of_walk (h := 3) h7 hm hpm hv1 hvk hvm (key 5 hw (by omega))
      (by omega) (T1_valid (by omega)) (T1F_orient (by omega) le_rfl le_rfl)

/-- **`INTRO(7)` from free rows.** A free anchor pair `u, fold m (2u)` and a free row `v`
outside it with `ClassOK 7 m v` give `Inv_P(7 m)`. -/
theorem invP_intro_seven_of {m : ℕ} (hm : Odd m) (hm5 : 5 ≤ m) (hpm : ¬ 7 ∣ m) (D : Decomp m)
    {u v : ℕ} (hu : D.IsFree u) (hu' : D.IsFree (SquareFree.fold m (2 * u))) (hv : D.IsFree v)
    (hvu : v ≠ u) (hvu' : v ≠ SquareFree.fold m (2 * u)) (hcls : ClassOK 7 m v) :
    Nonempty (InvP (7 * m)) := by
  have hp : Nat.Prime 7 := by decide
  obtain ⟨hv1, hvk, -⟩ := Decomp.isFree_iff.mp hv
  have hw : (v : ZMod 7) * (m : ZMod 7)⁻¹ = 1 ∨ (v : ZMod 7) * (m : ZMod 7)⁻¹ = 2 ∨
      (v : ZMod 7) * (m : ZMod 7)⁻¹ = 5 := by
    rcases hcls with ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩
    · omega
    · exact h
    · omega
  have hM := mBlockSpec_seven hm hpm hv1 hvk hv.coprime hw
  obtain ⟨D', h1, h2, -⟩ := exists_introDecomp (g := 0) hm hm5 hp (by omega) hpm D hu hu'
    hv hvu hvu' hM (Or.inl le_rfl)
  obtain ⟨hu1, huk, -⟩ := Decomp.isFree_iff.mp hu
  obtain ⟨I⟩ := inv_of_intro hm hm5 hp (by omega) hpm hu1 huk h1 h2 hu.coprime
    (Or.inl ⟨le_rfl, rfl⟩)
  exact ⟨invP_of_invSF I (by omega) (by rw [Nat.mul_comm]; exact hm.mul (by decide))⟩

/-- **`INTRO(7)` on `Inv_P(m)` with a class spare.** -/
theorem invP_intro_seven {m : ℕ} (hm : Odd m) (hm5 : 5 ≤ m) (hpm : ¬ 7 ∣ m) (I : InvP m)
    (hcs : HasClassSpare I.decomp I.u 7) : Nonempty (InvP (7 * m)) := by
  obtain ⟨v, hv, hvu, hvu', hcls⟩ := hcs
  exact invP_intro_seven_of hm hm5 hpm I.decomp I.hu I.hu' hv hvu hvu' hcls

/-- **`INTRO(5)` from free rows.** A free anchor pair `u, fold m (2u)`, a free row `v` outside
it with `ClassOK 5 m v`, and a fourth free row `g` give `Inv_P(5 m)`. -/
theorem invP_intro_five_of {m : ℕ} (hm : Odd m) (hm5 : 5 ≤ m) (hpm : ¬ 5 ∣ m) (D : Decomp m)
    {u v g : ℕ} (hu : D.IsFree u) (hu' : D.IsFree (SquareFree.fold m (2 * u))) (hv : D.IsFree v)
    (hvu : v ≠ u) (hvu' : v ≠ SquareFree.fold m (2 * u)) (hcls : ClassOK 5 m v) (hg : D.IsFree g)
    (hgu : g ≠ u) (hgu' : g ≠ SquareFree.fold m (2 * u)) (hgv : g ≠ v) :
    Nonempty (InvP (5 * m)) := by
  have hp : Nat.Prime 5 := by decide
  obtain ⟨hv1, hvk, -⟩ := Decomp.isFree_iff.mp hv
  have hw : (v : ZMod 5) * (m : ZMod 5)⁻¹ = 4 := by
    rcases hcls with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact h
    · omega
    · omega
  have hM : MBlockSpec m 5 v :=
    exists_mBlock_five m v hm (by omega) hpm hv1 hvk hv.coprime hw
  obtain ⟨D', h1, h2, h3⟩ := exists_introDecomp hm hm5 hp le_rfl hpm D hu hu' hv hvu hvu'
    hM (Or.inr ⟨hg, hgu, hgu', hgv⟩)
  obtain ⟨hu1, huk, -⟩ := Decomp.isFree_iff.mp hu
  obtain ⟨hg1, hgk, -⟩ := Decomp.isFree_iff.mp hg
  obtain ⟨I⟩ := inv_of_intro hm hm5 hp le_rfl hpm hu1 huk h1 h2 hu.coprime
    (Or.inr ⟨hg1, hgk, hgu, hgu', h3 g hg hgu hgu' hgv⟩)
  exact ⟨invP_of_invSF I (by omega) (by rw [Nat.mul_comm]; exact hm.mul (by decide))⟩

/-- **`W(3; P)` with its free small units** (the construction of `W_three`): for `P = p ^ a`
(`p ≥ 5` prime, `a ≥ 2`, `3 P ∉ {75, 147, 375}`) there is a decomposition of `T_{3P}` in which
every unit `y ≤ 19` (`3 ∤ y`, `p ∤ y`) is free. -/
theorem W_three_free {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) (ha : 2 ≤ a)
    (hexc : 3 * p ^ a ≠ 75 ∧ 3 * p ^ a ≠ 147 ∧ 3 * p ^ a ≠ 375) :
    ∃ D : Decomp (p ^ a * 3), ∀ y, 1 ≤ y → y ≤ 19 → ¬ 3 ∣ y → ¬ p ∣ y → D.IsFree y := by
  rw [show 3 * p ^ a = p ^ a * 3 from mul_comm _ _] at hexc
  have hP : Odd (p ^ a) := (hp.odd_of_ne_two hp2).pow
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    by_contra h
    have : p = 4 := by omega
    exact absurd (this ▸ hp) (by decide)
  have hcases : (p = 5 ∧ 625 ≤ p ^ a) ∨ (p = 7 ∧ 343 ≤ p ^ a) ∨ (11 ≤ p ∧ 121 ≤ p ^ a) := by
    rcases (show p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 ∨ 11 ≤ p by omega)
      with h | h | h | h | h | h | h
    · subst h
      rcases (show a = 2 ∨ a = 3 ∨ 4 ≤ a by omega) with h | h | h
      · subst h; norm_num at hexc
      · subst h; norm_num at hexc
      · exact Or.inl ⟨rfl, le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)⟩
    · exact absurd (h ▸ hp) (by decide)
    · subst h
      rcases (show a = 2 ∨ 3 ≤ a by omega) with h | h
      · subst h; norm_num at hexc
      · exact Or.inr (Or.inl ⟨rfl, le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)⟩)
    · exact absurd (h ▸ hp) (by decide)
    · exact absurd (h ▸ hp) (by decide)
    · exact absurd (h ▸ hp) (by decide)
    · refine Or.inr (Or.inr ⟨h, le_trans ?_ (Nat.pow_le_pow_right hp.pos ha)⟩)
      rw [pow_two]
      exact Nat.mul_le_mul h h
  have h121 : 121 ≤ p ^ a := by omega
  have h3P : ¬ 3 ∣ p ^ a := fun h => hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
    (Nat.prime_three.dvd_of_dvd_pow h)).symm
  obtain ⟨B, Sf, Sb, hB, hprot⟩ := zone_three_ge_83 (p ^ a) hP (by omega) h3P
  obtain ⟨D, hD⟩ := exists_W_decomp (X := 19) (c := 2) Nat.prime_three le_rfl hp hp3 hB hP
    (by
      have hd := Nat.div_mul_le_self ((p ^ a * 3 - 1) / 2) (p * 3)
      generalize (p ^ a * 3 - 1) / 2 / (p * 3) = D0 at hd ⊢
      generalize p ^ a = P at hd hcases ⊢
      rcases hcases with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨h1, h⟩
      · omega
      · omega
      · have := Nat.mul_le_mul_left D0 (show 11 * 3 ≤ p * 3 by omega)
        omega)
    (fun h _ => Or.inl (exists_plan_generic (q := 3) (by norm_num)
      (fun k hk1 hk2 => not_dvd_of_lt (by omega) (by omega)) h))
  have hfree : ∀ y, 1 ≤ y → y ≤ 19 → ¬ 3 ∣ y → ¬ p ∣ y → D.IsFree y :=
    fun y h1 h2 h3 h4 => Decomp.isFree_iff.mpr ⟨h1, by omega, fun hu => by
      rcases hD y hu with h | h | h
      · exact hprot y h1 h2 h3 h
      · exact h4 h
      · omega⟩
  exact ⟨D, hfree⟩

/-- **`15 p ^ a`** (`p ≥ 7` prime, `a ≥ 2`, `3 p ^ a ≠ 147`): `INTRO(5)` on `W(3; p ^ a)` with
anchor `(1, 2)`, a class spare `v ∈ {4, 8, 7, 17, 16}` and a fourth free row `4` or `8`. -/
theorem invP_fifteen {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hp5 : p ≠ 5)
    (ha : 2 ≤ a) (h147 : 3 * p ^ a ≠ 147) : Nonempty (InvP (5 * (p ^ a * 3))) := by
  have hexc : 3 * p ^ a ≠ 75 ∧ 3 * p ^ a ≠ 147 ∧ 3 * p ^ a ≠ 375 := by
    refine ⟨fun h => ?_, h147, fun h => ?_⟩
    · have h5 : 5 ∣ p ^ a := ⟨5, by omega⟩
      exact hp5 ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp
        ((show Nat.Prime 5 by decide).dvd_of_dvd_pow h5)).symm
    · have h5 : 5 ∣ p ^ a := ⟨25, by omega⟩
      exact hp5 ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp
        ((show Nat.Prime 5 by decide).dvd_of_dvd_pow h5)).symm
  obtain ⟨D, hfree⟩ := W_three_free hp hp2 hp3 ha hexc
  have hP : Odd (p ^ a) := (hp.odd_of_ne_two hp2).pow
  have hp5' : 5 ≤ p := by
    have := hp.two_le
    by_contra h
    have : p = 4 := by omega
    exact absurd (this ▸ hp) (by decide)
  have hpa : 5 ^ 2 ≤ p ^ a :=
    le_trans (Nat.pow_le_pow_left hp5' 2) (Nat.pow_le_pow_right (by omega) ha)
  have hn : 25 ≤ p ^ a * 3 := by omega
  have hm : Odd (p ^ a * 3) := hP.mul (by decide)
  have h5 : ¬ 5 ∣ p ^ a * 3 := fun h => by
    rcases (Nat.Prime.dvd_mul (by decide)).mp h with h | h
    · exact hp5 ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp
        ((show Nat.Prime 5 by decide).dvd_of_dvd_pow h)).symm
    · omega
  have hpow : ∀ k, 1 ≤ 2 ^ k → 2 ^ k ≤ 19 → D.IsFree (2 ^ k) := fun k h1 h2 =>
    hfree _ h1 h2 (fun h => absurd ((Nat.prime_dvd_prime_iff_eq Nat.prime_three
      Nat.prime_two).mp (Nat.prime_three.dvd_of_dvd_pow h)) (by norm_num))
      (not_dvd_two_pow hp hp2 k)
  have hf1 : D.IsFree 1 := hfree 1 le_rfl (by norm_num) (by norm_num)
    (not_dvd_of_lt one_pos (by omega))
  have hf2 : D.IsFree (SquareFree.fold (p ^ a * 3) (2 * 1)) := by
    rw [fold_eq_self (by omega)]; exact hpow 1 (by norm_num) (by norm_num)
  have hfo : SquareFree.fold (p ^ a * 3) (2 * 1) = 2 := fold_eq_self (by omega)
  have hf4 : D.IsFree 4 := hpow 2 (by norm_num) (by norm_num)
  have hf8 : D.IsFree 8 := hpow 3 (by norm_num) (by norm_num)
  have hf16 : D.IsFree 16 := hpow 4 (by norm_num) (by norm_num)
  have hr0 : (p ^ a * 3) % 5 ≠ 0 := fun h => h5 (Nat.dvd_of_mod_eq_zero h)
  have hr := Nat.mod_lt (p ^ a * 3) (show 0 < 5 by norm_num)
  rcases (show (p ^ a * 3) % 5 = 1 ∨ (p ^ a * 3) % 5 = 2 ∨ (p ^ a * 3) % 5 = 3 ∨
      (p ^ a * 3) % 5 = 4 by omega) with h | h | h | h
  · exact invP_intro_five_of hm (by omega) h5 D hf1 hf2 hf4 (by norm_num) (by rw [hfo]; norm_num)
      (classOK_five_of h (by decide +kernel)) hf8 (by norm_num) (by rw [hfo]; norm_num)
      (by norm_num)
  · exact invP_intro_five_of hm (by omega) h5 D hf1 hf2 hf8 (by norm_num) (by rw [hfo]; norm_num)
      (classOK_five_of h (by decide +kernel)) hf4 (by norm_num) (by rw [hfo]; norm_num)
      (by norm_num)
  · by_cases hp7 : p = 7
    · have hf17 : D.IsFree 17 := hfree 17 (by norm_num) (by norm_num) (by norm_num)
        (not_dvd_prime hp (by decide) (by omega))
      exact invP_intro_five_of hm (by omega) h5 D hf1 hf2 hf17 (by norm_num)
        (by rw [hfo]; norm_num) (classOK_five_of h (by decide +kernel)) hf4 (by norm_num)
        (by rw [hfo]; norm_num) (by norm_num)
    · have hf7 : D.IsFree 7 := hfree 7 (by norm_num) (by norm_num) (by norm_num)
        (not_dvd_prime hp (by decide) hp7)
      exact invP_intro_five_of hm (by omega) h5 D hf1 hf2 hf7 (by norm_num)
        (by rw [hfo]; norm_num) (classOK_five_of h (by decide +kernel)) hf4 (by norm_num)
        (by rw [hfo]; norm_num) (by norm_num)
  · exact invP_intro_five_of hm (by omega) h5 D hf1 hf2 hf16 (by norm_num)
      (by rw [hfo]; norm_num) (classOK_five_of h (by decide +kernel)) hf4 (by norm_num)
      (by rw [hfo]; norm_num) (by norm_num)

/-- **`21 p ^ a`** (`p ∉ {3, 7}` odd prime, `a ≥ 2`, `3 p ^ a ∉ {75, 375}`): `INTRO(7)` on
`W(3; p ^ a)` with its class spare (Lemma G). -/
theorem invP_twentyone {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hp7 : p ≠ 7)
    (ha : 2 ≤ a) (h75 : 3 * p ^ a ≠ 75) (h375 : 3 * p ^ a ≠ 375) :
    Nonempty (InvP (7 * (3 * p ^ a))) := by
  have h147 : 3 * p ^ a ≠ 147 := fun h => by
    have h7 : 7 ∣ p ^ a := ⟨7, by omega⟩
    exact hp7 ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp
      ((show Nat.Prime 7 by decide).dvd_of_dvd_pow h7)).symm
  obtain ⟨I, -, -, -, -, h7⟩ := W_three hp hp2 hp3 ha ⟨h75, h147, h375⟩
  have hP : Odd (p ^ a) := (hp.odd_of_ne_two hp2).pow
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    by_contra h
    have : p = 4 := by omega
    exact absurd (this ▸ hp) (by decide)
  have hpa : p ≤ p ^ a := Nat.le_self_pow (by omega) p
  refine invP_intro_seven ((show Odd 3 by decide).mul hP) (by omega) (fun h => ?_) I (h7 hp7)
  rcases (Nat.Prime.dvd_mul (by decide)).mp h with h | h
  · omega
  · exact hp7 ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp
      ((show Nat.Prime 7 by decide).dvd_of_dvd_pow h)).symm

end AutoMath.OpenDiscovery.AllOdd
