import AutoMath.OpenDiscovery.AllOdd.IntroP

/-!
# The `G`-block selection of `INTRO(P)`: Theorem 3 without selection hypotheses

PART 1 (scaffolding): fill lemma, slots of the conjugated walk, the two-selection gcd fix and
the assembly with dropped copies.
-/

namespace AutoMath.OpenDiscovery.AllOdd

open Finset AutoMath.OpenDiscovery.SquareFree

/-! ### Filling slots injectively -/

section Fill

/-- **Fill lemma.** If the mandatory values `M ⊆ A` are at most as many as the slots `S`, and
the slots at most as many as the admissible values `A`, there is an injective filling of `S` by
admissible values whose image contains `M`. -/
theorem exists_fill {S A M : Finset ℕ} (hMA : M ⊆ A) (hMS : M.card ≤ S.card)
    (hSA : S.card ≤ A.card) :
    ∃ f : ℕ → ℕ, (∀ i ∈ S, f i ∈ A) ∧ Set.InjOn f S ∧ ∀ c ∈ M, ∃ i ∈ S, f i = c := by
  classical
  obtain ⟨T, hMT, hTA, hTc⟩ := exists_subsuperset_card_eq hMA hMS hSA
  let e : S ≃ T := S.equivFin.trans ((finCongr hTc.symm).trans T.equivFin.symm)
  refine ⟨fun i => if h : i ∈ S then (e ⟨i, h⟩).1 else 0, fun i hi => ?_, fun i hi j hj h => ?_,
    fun c hc => ?_⟩
  · simp only [hi, dite_true]
    exact hTA (e ⟨i, hi⟩).2
  · simp only [mem_coe] at hi hj
    simp only [hi, hj, dite_true] at h
    have := e.injective (Subtype.ext h)
    exact congrArg Subtype.val this
  · refine ⟨(e.symm ⟨c, hMT hc⟩).1, (e.symm ⟨c, hMT hc⟩).2, ?_⟩
    simp only [(e.symm ⟨c, hMT hc⟩).2, dite_true, Subtype.coe_eta, Equiv.apply_symm_apply]

end Fill

/-! ### The slots of the conjugated walk -/

section Slots

variable {k lam : ℕ}

/-- The extra points of `T3`: the jump `(k + 1) / 2` and the last point `2k`. -/
def isExt (k x : ℕ) : Bool := decide (x = (k + 1) / 2 ∨ x = 2 * k)

theorem res_eq_of_row_ori {x x' : ℕ} (hr : rowAt k lam x = rowAt k lam x')
    (ho : oriAt k lam x = oriAt k lam x') : res k lam x = res k lam x' := by
  have h := natCast_rowAt (k := k) (lam := lam) x
  have h' := natCast_rowAt (k := k) (lam := lam) x'
  rw [← hr, ← ho] at h'
  rw [h'] at h
  cases hx : oriAt k lam x
  · simp only [hx, Bool.false_eq_true, ↓reduceIte, neg_inj] at h
    exact h.symm
  · simp only [hx, ↓reduceIte] at h
    exact h.symm

/-- Within one conjugated walk, a point is determined by its row, orientation and extra flag. -/
theorem slot_unique (hk : 2 ≤ k) (hlam : Nat.Coprime lam (2 * k + 1)) {x x' : ℕ}
    (hx : x ≤ 2 * k) (hx' : x' ≤ 2 * k) (hr : rowAt k lam x = rowAt k lam x')
    (ho : oriAt k lam x = oriAt k lam x') (he : isExt k x = isExt k x') : x = x' := by
  by_contra hne
  have hmv := (res_eq_iff (by omega) hlam hx hx').mp (res_eq_of_row_ori hr ho)
  have e1 := mem_regular_iff (k := k) hx
  have e2 := mem_regular_iff (k := k) hx'
  unfold isExt at he
  rcases extra_xor hk hx hx' hne hmv with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := e2.mp h2
    simp only [h1, decide_true, this, decide_false, Bool.true_eq_false] at he
  · have := e1.mp h1
    simp only [this, decide_false, h2, decide_true, Bool.false_eq_true] at he

/-- The extra points carry the row and orientation of `0` or are the last point `2k`. -/
theorem ext_cases (hk : 1 ≤ k) {x : ℕ} (hx : isExt k x = true) :
    (rowAt k lam x = rowAt k lam 0 ∧ oriAt k lam x = oriAt k lam 0) ∨ x = 2 * k := by
  unfold isExt at hx
  rcases of_decide_eq_true hx with h | h
  · subst h
    exact Or.inl ⟨rowAt_jump hk, oriAt_jump hk⟩
  · exact Or.inr h

/-- Every row occurs at a non-extra point with each orientation (the row of `0` only with the
orientation of `0`). -/
theorem exists_slot_false (hk : 2 ≤ k) (hlam : Nat.Coprime lam (2 * k + 1)) {y : ℕ}
    (hy1 : 1 ≤ y) (hyk : y ≤ k) (o : Bool) (h : y ≠ rowAt k lam 0 ∨ o = oriAt k lam 0) :
    ∃ x ≤ 2 * k, rowAt k lam x = y ∧ oriAt k lam x = o ∧ isExt k x = false := by
  obtain ⟨x, hx, hr, ho⟩ := exists_regular hk hlam hy1 hyk o h
  have hx2 := regular_le hx
  refine ⟨x, hx2, hr, ho, ?_⟩
  unfold isExt
  exact decide_eq_false ((mem_regular_iff hx2).mp hx)

/-- A point on the row of `0` has the orientation of `0`. -/
theorem ori_of_row_zero (hk : 1 ≤ k) (hlam : Nat.Coprime lam (2 * k + 1)) {x : ℕ}
    (hx : x ≤ 2 * k) (h : rowAt k lam x = rowAt k lam 0) : oriAt k lam x = oriAt k lam 0 := by
  have := (rowAt_eq_zero_iff hk hlam hx).mp h
  rw [← mv_zero hk] at this
  exact oriAt_eq_of_mv_eq this

/-- The row of `2k` differs from the row of `0` (for `k ≥ 2`). -/
theorem rowAt_last_ne_zero (hk : 2 ≤ k) (hlam : Nat.Coprime lam (2 * k + 1)) :
    rowAt k lam (2 * k) ≠ rowAt k lam 0 := by
  intro h
  have := (rowAt_eq_zero_iff (by omega) hlam le_rfl).mp h
  rw [mv_last (by omega)] at this
  omega

end Slots

/-! ### The gcd fix with two selections -/

section TwoFix

variable {k p a lam : ℕ}

/-- **Two-selection gcd fix.** If two admissible selections have step-index sums in different
classes modulo `p`, one of the two `G`-blocks is good. -/
theorem good_of_two (hk : 1 ≤ k) (hp : p.Prime) (hp2 : p ≠ 2) (ha : 1 ≤ a)
    (hlam : Nat.Coprime lam (2 * k + 1)) {cc₁ cc₂ : ℕ → ℕ}
    (hval₁ : ∀ x ≤ 2 * k, ValidC (p ^ a) (oriAt k lam x) (cc₁ x))
    (hinj₁ : ∀ x ≤ 2 * k, ∀ x' ≤ 2 * k, x ≠ x' → mv k x = mv k x' → cc₁ x ≠ cc₁ x')
    (hval₂ : ∀ x ≤ 2 * k, ValidC (p ^ a) (oriAt k lam x) (cc₂ x))
    (hinj₂ : ∀ x ≤ 2 * k, ∀ x' ≤ 2 * k, x ≠ x' → mv k x = mv k x' → cc₂ x ≠ cc₂ x')
    (hne : ¬ (∑ x ∈ range (2 * k + 1), cc₁ x) ≡ (∑ x ∈ range (2 * k + 1), cc₂ x) [MOD p]) :
    (Gblk k (p ^ a) lam cc₁).Good ∨ (Gblk k (p ^ a) lam cc₂).Good := by
  by_contra h
  rw [not_or] at h
  have d₁ : p ∣ (∑ x ∈ range (2 * k + 1), Lx k lam cc₁ x) / (2 * k + 1) := by
    by_contra hd
    exact h.1 (GblkP_good hk hp hp2 ha hlam hval₁ hinj₁ hd)
  have d₂ : p ∣ (∑ x ∈ range (2 * k + 1), Lx k lam cc₂ x) / (2 * k + 1) := by
    by_contra hd
    exact h.2 (GblkP_good hk hp hp2 ha hlam hval₂ hinj₂ hd)
  have e := sum_div_add_sum_cc hk hlam (fun x hx => (hval₁ x hx).2) (fun x hx => (hval₂ x hx).2)
  refine hne ?_
  have m₁ := (Nat.modEq_zero_iff_dvd.mpr d₁).add_right (∑ x ∈ range (2 * k + 1), cc₂ x)
  have m₂ := (Nat.modEq_zero_iff_dvd.mpr d₂).add_right (∑ x ∈ range (2 * k + 1), cc₁ x)
  rw [e, zero_add] at m₁
  rw [zero_add] at m₂
  exact (m₂.symm.trans m₁)

/-- Switching the selection on a set `X` of points from the constant `c₁` to `c₂`. -/
theorem sum_switch {n : ℕ} {X : Finset ℕ} (hX : X ⊆ range n) {cc₁ cc₂ : ℕ → ℕ} {c₁ c₂ : ℕ}
    (h₁ : ∀ x ∈ X, cc₁ x = c₁) (h₂ : ∀ x ∈ X, cc₂ x = c₂)
    (hout : ∀ x ∈ range n, x ∉ X → cc₁ x = cc₂ x) :
    ∑ x ∈ range n, cc₁ x + X.card * c₂ = ∑ x ∈ range n, cc₂ x + X.card * c₁ := by
  rw [← sum_sdiff hX, ← sum_sdiff (f := cc₂) hX, sum_congr rfl h₁, sum_congr rfl h₂,
    sum_const, sum_const, smul_eq_mul, smul_eq_mul,
    sum_congr rfl fun x hx => hout x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2]
  ring

/-- Switching on a set of size prime to `p` between indices of distinct classes changes the class
of the index sum. -/
theorem not_modEq_switch (hp : p.Prime) {n : ℕ} {X : Finset ℕ} (hX : X ⊆ range n)
    {cc₁ cc₂ : ℕ → ℕ} {c₁ c₂ : ℕ} (h₁ : ∀ x ∈ X, cc₁ x = c₁) (h₂ : ∀ x ∈ X, cc₂ x = c₂)
    (hout : ∀ x ∈ range n, x ∉ X → cc₁ x = cc₂ x) (hXp : ¬ p ∣ X.card)
    (hc : c₁ % p ≠ c₂ % p) :
    ¬ (∑ x ∈ range n, cc₁ x) ≡ (∑ x ∈ range n, cc₂ x) [MOD p] := by
  intro hmod
  have e := sum_switch hX h₁ h₂ hout
  have h1 : ∑ x ∈ range n, cc₁ x + X.card * c₂ ≡ ∑ x ∈ range n, cc₂ x + X.card * c₂ [MOD p] :=
    hmod.add_right _
  rw [e] at h1
  have h2 := Nat.ModEq.add_left_cancel' _ h1
  have hcop : Nat.Coprime p X.card := (Nat.Prime.coprime_iff_not_dvd hp).mpr hXp
  exact hc (Nat.ModEq.cancel_left_of_coprime hcop h2)

end TwoFix

/-! ### Assembly with one dropped copy per old block -/

section DropAssembly

variable {m : ℕ} {Hol : ℕ → Prop}

/-- The forward copy indices kept: good (`p ∤ κ + c m`) and not dropped. -/
abbrev FwdIdxD (D : PDecomp m Hol) (P p : ℕ) (dropF : D.ι → ℕ → Prop) : Type :=
  {ic : D.ι × ℕ // ic.2 ≤ (P - 1) / 2 ∧ ¬ p ∣ kappa (D.blk ic.1) + ic.2 * m ∧
    ¬ dropF ic.1 ic.2}

/-- The backward copy indices kept. -/
abbrev BwdIdxD (D : PDecomp m Hol) (P p : ℕ) (dropB : D.ι → ℕ → Prop) : Type :=
  {ic : D.ι × ℕ // 1 ≤ ic.2 ∧ ic.2 ≤ (P - 1) / 2 ∧ ¬ p ∣ ic.2 * m - kappa (D.blk ic.1) ∧
    ¬ dropB ic.1 ic.2}

/-- The blocks of `INTRO(P)` with dropped copies. -/
noncomputable def introPBlkD (D : PDecomp m Hol) (P p : ℕ) (dropF dropB : D.ι → ℕ → Prop)
    {γ : Type} (G : γ → Block (P * m)) (BM : Block (P * m)) :
    FwdIdxD D P p dropF ⊕ BwdIdxD D P p dropB ⊕ Option γ → Block (P * m)
  | Sum.inl a => fwdCopy (D.blk a.1.1) P a.1.2
  | Sum.inr (Sum.inl b) => bwdCopy (D.blk b.1.1) P b.1.2
  | Sum.inr (Sum.inr (some j)) => G j
  | Sum.inr (Sum.inr none) => BM

variable {p e : ℕ}

/-- **Theorem 3 assembly with dropped copies.** As `exists_introP`, except that the `G`-blocks
may also contain the lifts of a used row at *dropped* copy indices (`dropF`, `dropB`); the
copies at dropped indices are omitted and must be covered by the `G`-blocks. -/
theorem exists_introP_drop (hm : Odd m) (hp : p.Prime) (hp2 : p ≠ 2) (he : 1 ≤ e)
    (D : PDecomp m Hol) {v : ℕ} (hv1 : 1 ≤ v) (hvk : v ≤ (m - 1) / 2) (hvU : ¬ D.Uses v)
    {BM : Block (p ^ e * m)} {Sf Sb : Finset ℕ} (hBM : IsMBlock m (p ^ e) v BM Sf Sb)
    (dropF dropB : D.ι → ℕ → Prop)
    {γ : Type} (G : γ → Block (p ^ e * m)) (hG : ∀ j, (G j).Good)
    (hGdisj : ∀ j j' r r', (G j).step r = (G j').step r' → j = j')
    (hGM : ∀ j r r', (G j).step r ≠ BM.step r')
    (hGF : ∀ j r i r' c, (G j).step r = fwdLift m ((D.blk i).step r') c →
      p ∣ kappa (D.blk i) + c * m ∨ dropF i c)
    (hGB : ∀ j r i r' c, 1 ≤ c → (G j).step r = bwdLift m ((D.blk i).step r') c →
      p ∣ c * m - kappa (D.blk i) ∨ dropB i c)
    (hcovF : ∀ i r c, c ≤ (p ^ e - 1) / 2 → (p ∣ kappa (D.blk i) + c * m ∨ dropF i c) →
      ∃ j r', (G j).step r' = fwdLift m ((D.blk i).step r) c)
    (hcovB : ∀ i r c, 1 ≤ c → c ≤ (p ^ e - 1) / 2 →
      (p ∣ c * m - kappa (D.blk i) ∨ dropB i c) →
      ∃ j r', (G j).step r' = bwdLift m ((D.blk i).step r) c)
    (hcovA : ∀ y, 1 ≤ y → y ≤ (m - 1) / 2 → ¬ D.Uses y → ∀ z ∈ lifts m (p ^ e) y, p ∣ z →
      (∃ j r, (G j).step r = z) ∨ z ∈ BM.range) :
    ∃ D' : PDecomp (p ^ e * m) (fun z => Hol (SquareFree.fold m z) ∧ ¬ p ∣ z),
      ∀ y, 1 ≤ y → y ≤ (m - 1) / 2 → ¬ D.Uses y → ∀ z ∈ lifts m (p ^ e) y,
        (D'.Uses z ↔ (∃ j r, (G j).step r = z) ∨ z ∈ BM.range) := by
  classical
  have hPo : Odd (p ^ e) := (hp.odd_of_ne_two hp2).pow
  have hstep : ∀ (i : D.ι) r, 1 ≤ (D.blk i).step r ∧ (D.blk i).step r ≤ (m - 1) / 2 :=
    fun i r => step_le (D.good i) r
  have hvB : ∀ (i : D.ι) r, (D.blk i).step r ≠ v := fun i r h => hvU ⟨i, r, h⟩
  have hfoldM : ∀ z ∈ BM.range, SquareFree.fold m z = 0 ∨ SquareFree.fold m z = v := by
    intro z hz
    rcases (hBM.range_iff z).mp hz with ⟨c, -, -, rfl⟩ | ⟨c, -, rfl⟩ | ⟨c, hc, rfl⟩
    · left
      unfold SquareFree.fold
      rw [Nat.mul_mod_left]
      omega
    · exact Or.inr (fold_fwdLift hm hvk c)
    · exact Or.inr (fold_bwdLift hm hv1 hvk (mem_Icc.mp (hBM.bwd_sub hc)).1)
  have hMstep : ∀ r' {y : ℕ}, 1 ≤ y → y ≤ (m - 1) / 2 → y ≠ v → ∀ {z},
      z ∈ lifts m (p ^ e) y → BM.step r' ≠ z := by
    intro r' y hy1 hyk hyv z hz h
    have hf := fold_of_mem_lifts hm hy1 hyk hz
    rcases hfoldM z ⟨r', h⟩ with h0 | h0 <;> omega
  refine ⟨⟨_, introPBlkD D (p ^ e) p dropF dropB G BM, ?_, ?_, ?_⟩, ?_⟩
  · rintro (⟨⟨i, c⟩, hc, hne, -⟩ | ⟨⟨i, c⟩, hc1, hc, hne, -⟩ | t)
    · exact (fwdCopyP_good_iff (D.good i) hm hp hp2 he hc).mpr hne
    · exact (bwdCopyP_good_iff (D.good i) hm hp hp2 he hc1 hc).mpr hne
    · rcases t with _ | j
      · exact hBM.good
      · exact hG j
  · intro a ha hcop hH
    obtain ⟨ha1, ha2⟩ := mem_Icc.mp ha
    rcases mem_Icc_cases hPo hm ha1 ha2 with ⟨c, hc1, hc, rfl⟩ | ⟨-, hy1, hyk, hmem⟩
    · obtain ⟨r, hr⟩ := (hBM.range_iff (c * m)).mpr (Or.inl ⟨c, hc1, hc, rfl⟩)
      exact ⟨Sum.inr (Sum.inr none), r, hr⟩
    · by_cases hU : D.Uses (SquareFree.fold m a)
      · obtain ⟨i, r, hr⟩ := hU
        rw [← hr] at hmem
        rcases mem_lifts.mp hmem with ⟨c, hc, hca⟩ | ⟨c, hc1, hc, hca⟩
        · by_cases hbad : p ∣ kappa (D.blk i) + c * m ∨ dropF i c
          · obtain ⟨j, r', hr'⟩ := hcovF i r c hc hbad
            exact ⟨Sum.inr (Sum.inr (some j)), r', hr'.trans hca⟩
          · rw [not_or] at hbad
            exact ⟨Sum.inl ⟨(i, c), hc, hbad.1, hbad.2⟩, r, hca⟩
        · by_cases hbad : p ∣ c * m - kappa (D.blk i) ∨ dropB i c
          · obtain ⟨j, r', hr'⟩ := hcovB i r c hc1 hc hbad
            exact ⟨Sum.inr (Sum.inr (some j)), r', hr'.trans hca⟩
          · rw [not_or] at hbad
            refine ⟨Sum.inr (Sum.inl ⟨(i, c), hc1, hc, hbad.1, hbad.2⟩), (D.blk i).tau r, ?_⟩
            change bwdLift m ((D.blk i).step (tauInv (D.blk i) ((D.blk i).tau r))) c = a
            rw [tauInv_tau (D.good i)]
            exact hca
      · by_cases hpa : p ∣ a
        · rcases hcovA _ hy1 hyk hU a hmem hpa with ⟨j, r, hr⟩ | ⟨r, hr⟩
          · exact ⟨Sum.inr (Sum.inr (some j)), r, hr⟩
          · exact ⟨Sum.inr (Sum.inr none), r, hr⟩
        · exfalso
          have hnH : ¬ Hol (SquareFree.fold m a) := fun h => hH ⟨h, hpa⟩
          have hcopy : Nat.Coprime (SquareFree.fold m a) m := by
            by_contra hc
            obtain ⟨i, r, hr⟩ := D.cov _ (mem_Icc.mpr ⟨hy1, hyk⟩) hc hnH
            exact hU ⟨i, r, hr⟩
          exact hcop ((coprime_mul_of_mem_liftsP hp hm hyk hcopy hmem he).mpr hpa)
  · rintro (⟨⟨i, c⟩, hc, hne, hd⟩ | ⟨⟨i, c⟩, hc1, hc, hne, hd⟩ | t)
      (⟨⟨i', c'⟩, hc', hne', hd'⟩ | ⟨⟨i', c'⟩, hc1', hc', hne', hd'⟩ | t') r r' h
    · obtain ⟨h1, h2⟩ := fwdCopy_step_inj (D.good i) (D.good i') hm h
      have := D.disj _ _ _ _ h1
      subst this h2
      rfl
    · exact absurd h (fwdCopy_step_ne_bwdCopy_step (D.good i) (D.good i') hm hc1' r r')
    · exfalso
      rcases t' with _ | j
      · have h' : BM.step r' = fwdLift m ((D.blk i).step r) c := h.symm
        exact hMstep r' (hstep i r).1 (hstep i r).2 (hvB i r)
          (mem_lifts.mpr (Or.inl ⟨c, hc, rfl⟩)) h'
      · have h' : (G j).step r' = fwdLift m ((D.blk i).step r) c := h.symm
        exact (hGF j r' i r c h').elim hne hd
    · exact absurd h.symm (fwdCopy_step_ne_bwdCopy_step (D.good i') (D.good i) hm hc1 r' r)
    · obtain ⟨h1, h2⟩ := bwdCopy_step_inj (D.good i) (D.good i') hm hc1 hc1' h
      have := D.disj _ _ _ _ h1
      subst this h2
      rfl
    · exfalso
      have hs := hstep i (tauInv (D.blk i) r)
      rcases t' with _ | j
      · have h' : BM.step r' = bwdLift m ((D.blk i).step (tauInv (D.blk i) r)) c := h.symm
        exact hMstep r' hs.1 hs.2 (hvB i _) (mem_lifts.mpr (Or.inr ⟨c, hc1, hc, rfl⟩)) h'
      · have h' : (G j).step r' = bwdLift m ((D.blk i).step (tauInv (D.blk i) r)) c := h.symm
        exact (hGB j r' i _ c hc1 h').elim hne hd
    · exfalso
      rcases t with _ | j
      · have h' : BM.step r = fwdLift m ((D.blk i').step r') c' := h
        exact hMstep r (hstep i' r').1 (hstep i' r').2 (hvB i' r')
          (mem_lifts.mpr (Or.inl ⟨c', hc', rfl⟩)) h'
      · have h' : (G j).step r = fwdLift m ((D.blk i').step r') c' := h
        exact (hGF j r i' r' c' h').elim hne' hd'
    · exfalso
      have hs := hstep i' (tauInv (D.blk i') r')
      rcases t with _ | j
      · have h' : BM.step r = bwdLift m ((D.blk i').step (tauInv (D.blk i') r')) c' := h
        exact hMstep r hs.1 hs.2 (hvB i' _) (mem_lifts.mpr (Or.inr ⟨c', hc1', hc', rfl⟩)) h'
      · have h' : (G j).step r = bwdLift m ((D.blk i').step (tauInv (D.blk i') r')) c' := h
        exact (hGB j r i' _ c' hc1' h').elim hne' hd'
    · rcases t with _ | j <;> rcases t' with _ | j'
      · rfl
      · have h' : BM.step r = (G j').step r' := h
        exact absurd h'.symm (hGM j' r' r)
      · have h' : (G j).step r = BM.step r' := h
        exact absurd h' (hGM j r r')
      · have h' : (G j).step r = (G j').step r' := h
        rw [hGdisj j j' r r' h']
  · intro y hy1 hyk hyU z hz
    have hfz := fold_of_mem_lifts hm hy1 hyk hz
    constructor
    · rintro ⟨⟨⟨i, c⟩, hc, hne, _⟩ | ⟨⟨i, c⟩, hc1, hc, hne, _⟩ | t, r, hr⟩
      · exfalso
        have hr' : fwdLift m ((D.blk i).step r) c = z := hr
        refine hyU ⟨i, r, ?_⟩
        rw [← hfz, ← hr']
        exact (fold_fwdLift hm (hstep i r).2 c).symm
      · exfalso
        have hr' : bwdLift m ((D.blk i).step (tauInv (D.blk i) r)) c = z := hr
        have hs := hstep i (tauInv (D.blk i) r)
        refine hyU ⟨i, tauInv (D.blk i) r, ?_⟩
        rw [← hfz, ← hr']
        exact (fold_bwdLift hm hs.1 hs.2 hc1).symm
      · rcases t with _ | j
        · exact Or.inr ⟨r, hr⟩
        · exact Or.inl ⟨j, r, hr⟩
    · rintro (⟨j, r, hr⟩ | ⟨r, hr⟩)
      · exact ⟨Sum.inr (Sum.inr (some j)), r, hr⟩
      · exact ⟨Sum.inr (Sum.inr none), r, hr⟩

end DropAssembly

/-! ### The selection data -/

/-- The valid parameters of the orientation `o`: `[0, K]` forward, `[1, K]` backward. -/
def valIdx (P : ℕ) (o : Bool) : Finset ℕ :=
  if o then range ((P - 1) / 2 + 1) else Icc 1 ((P - 1) / 2)

theorem mem_valIdx {P : ℕ} {o : Bool} {c : ℕ} : c ∈ valIdx P o ↔ ValidC P o c := by
  unfold valIdx ValidC
  cases o <;> simp [and_comm]

/-- The mandatory (bad) parameters of a row of reduced sum `κ` in orientation `o`. -/
def badO (m p κ : ℕ) (o : Bool) (c : ℕ) : Prop := if o then p ∣ κ + c * m else p ∣ c * m - κ

instance badO.decidable (m p κ : ℕ) (o : Bool) : DecidablePred (badO m p κ o) := fun c => by
  unfold badO
  infer_instance

theorem badO_self {m p y : ℕ} {o : Bool} {c : ℕ} : badO m p y o c ↔ p ∣ liftO m y o c := by
  cases o <;> rfl

/-- The data of a family of `g` `G`-blocks: the number `gP` of blocks with `λ = m - 2u`, the
rows `u, u₂, v`, the reduced sums `kap`, the unit keys `key`, the block `β` of the extra of each
unit, the fixer of each block (`none` = row `u₂`, `some t` = the unit `t`), and the fillings of
the slots of every row. -/
structure SelData where
  /-- the number of `G`-blocks -/
  g : ℕ
  /-- the number of blocks with `λ = m - 2u` -/
  gP : ℕ
  /-- the anchor row -/
  u : ℕ
  /-- the second anchor row `fold m (2u)` -/
  u2 : ℕ
  /-- the M-row -/
  v : ℕ
  /-- the reduced sum of the unit of a row -/
  kap : ℕ → ℕ
  /-- the key of the unit of a row -/
  key : ℕ → ℕ
  /-- the block receiving the extra of a unit -/
  β : ℕ → ℕ
  /-- the fixer of each block -/
  fixer : ℕ → Option ℕ
  /-- row `u` -/
  fu : Bool → ℕ → ℕ
  /-- row `u₂`, plain slots -/
  f2 : Bool → ℕ → ℕ
  /-- row `u₂`, first fix candidate -/
  a2 : Bool → ℕ → ℕ
  /-- row `u₂`, second fix candidate -/
  b2 : Bool → ℕ → ℕ
  /-- row `v` -/
  fv : Bool → ℕ → ℕ
  /-- major mandatory parameters of a unit -/
  maj : ℕ → ℕ → ℕ
  /-- minor mandatory parameters of a unit -/
  mnr : ℕ → ℕ → ℕ
  /-- the major orientation of a unit -/
  omaj : ℕ → Bool
  /-- first extra candidate of a unit -/
  exA : ℕ → ℕ
  /-- second extra candidate of a unit -/
  exB : ℕ → ℕ

namespace SelData

variable (S : SelData)

/-- The scaling of block `i`: `m - 2u` for `i < gP`, else `2u`. -/
def lam (k i : ℕ) : ℕ := if i < S.gP then 2 * k + 1 - 2 * S.u else 2 * S.u

/-- The orientation of the two `u`-slots of block `i`. -/
def ou (i : ℕ) : Bool := decide (i < S.gP)

/-- The orientation of the two `u₂`-slots of the `+1` moves of block `i`. -/
def od (k i : ℕ) : Bool := oriAt k (S.lam k i) (2 * k)

/-- The number of blocks whose `u`-slots have orientation `o`. -/
def nU (o : Bool) : ℕ := if o then S.gP else S.g - S.gP

/-- The number of the `u`-slot `(i, f)` among the slots of orientation `o`. -/
def slotU (o : Bool) (i : ℕ) (f : Bool) : ℕ :=
  2 * (if o then i else i - S.gP) + (if f then 1 else 0)

/-- The plain slots of `u₂` in orientation `o`: `i < g` (the `±1` slot of block `i`) and `g + i`
(the extra `+1` slot of a block `i` not fixed by `u₂`). -/
def PS (k : ℕ) (o : Bool) : Finset ℕ :=
  range S.g ∪ ((range S.g).filter (fun i => S.od k i = o ∧ S.fixer i ≠ none)).image (S.g + ·)

/-- The blocks fixed by `u₂` whose extra `u₂`-slot has orientation `o`. -/
def FB (k : ℕ) (o : Bool) : Finset ℕ :=
  (range S.g).filter (fun i => S.fixer i = none ∧ S.od k i = o)

/-- The index of the minor slot of block `i ≠ β`. -/
def mIdx (β i : ℕ) : ℕ := if i < β then i else i - 1

/-- The parameter selected in block `i` with fix choice `b`, for the slot `(y, o, f)`. -/
def sel (i : ℕ) (b : Bool) (y : ℕ) (o f : Bool) : ℕ :=
  if y = S.u then S.fu o (S.slotU o i f)
  else if y = S.u2 then
    (if f then (if S.fixer i = none then (if b then S.a2 o i else S.b2 o i) else S.f2 o (S.g + i))
      else S.f2 o i)
  else if y = S.v then S.fv o i
  else if o = S.omaj (S.kap y) then S.maj (S.kap y) i
  else if i = S.β (S.key y) then
    (if S.fixer i = some (S.key y) ∧ b = false then S.exB (S.kap y) else S.exA (S.kap y))
  else S.mnr (S.kap y) (mIdx (S.β (S.key y)) i)

/-- The selection of block `i` with fix choice `b`. -/
def cc (k i : ℕ) (b : Bool) (x : ℕ) : ℕ :=
  S.sel i b (rowAt k (S.lam k i) x) (oriAt k (S.lam k i) x) (isExt k x)

/-- A unit row: a row of `[1, k]` other than `u, u₂, v`. -/
abbrev IsUnit (k y : ℕ) : Prop := 1 ≤ y ∧ y ≤ k ∧ y ≠ S.u ∧ y ≠ S.u2 ∧ y ≠ S.v

/-- The slots that occur in block `i`. -/
def SlotOK (k i y : ℕ) (o f : Bool) : Prop :=
  1 ≤ y ∧ y ≤ k ∧ (y = S.u → o = S.ou i) ∧
    (f = true → (y = S.u ∧ o = S.ou i) ∨ (y = S.u2 ∧ o = S.od k i))

theorem isUnit_of {k y : ℕ} {o f : Bool} {i : ℕ} (h : S.SlotOK k i y o f) (hu : y ≠ S.u)
    (hu2 : y ≠ S.u2) (hv : y ≠ S.v) : S.IsUnit k y := ⟨h.1, h.2.1, hu, hu2, hv⟩

theorem mIdx_lt' {β i g : ℕ} (hβ : β < g) (hi : i < g) (hne : i ≠ β) :
    SelData.mIdx β i < g - 1 := by
  unfold SelData.mIdx
  split_ifs <;> omega

theorem mIdx_inj' {β i j : ℕ} (hi : i ≠ β) (hj : j ≠ β)
    (h : SelData.mIdx β i = SelData.mIdx β j) : i = j := by
  unfold SelData.mIdx at h
  split_ifs at h <;> omega

theorem mem_PS_lt {k : ℕ} {o : Bool} {i : ℕ} (hi : i < S.g) : i ∈ S.PS k o :=
  mem_union_left _ (mem_range.mpr hi)

theorem mem_PS_add {k : ℕ} {o : Bool} {i : ℕ} (hi : i < S.g) (ho : S.od k i = o)
    (hf : S.fixer i ≠ none) : S.g + i ∈ S.PS k o :=
  mem_union_right _ (mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_range.mpr hi, ho, hf⟩, rfl⟩)

theorem mem_FB {k : ℕ} {o : Bool} {i : ℕ} (hi : i < S.g) (ho : S.od k i = o)
    (hf : S.fixer i = none) :
    i ∈ S.FB k o := mem_filter.mpr ⟨mem_range.mpr hi, hf, ho⟩

end SelData

/-- local `if` rewriting -/
theorem iteT {α : Type*} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := by simp [h]

/-- local `if` rewriting -/
theorem iteF {α : Type*} {c : Prop} [Decidable c] (h : ¬ c) (a b : α) :
    (if c then a else b) = b := by simp [h]

/-- **The specification of a selection.** -/
structure SelSpec (k p e : ℕ) {Hol : ℕ → Prop} (D : PDecomp (2 * k + 1) Hol)
    (R Sf Sb : Finset ℕ) (S : SelData) : Prop where
  hk : 2 ≤ k
  hp : p.Prime
  hp2 : p ≠ 2
  he : 1 ≤ e
  hpm : ¬ p ∣ 2 * k + 1
  hu1 : 1 ≤ S.u
  huk : S.u ≤ k
  hucop : Nat.Coprime S.u (2 * k + 1)
  hu2 : S.u2 = fold (2 * k + 1) (2 * S.u)
  huU : ¬ D.Uses S.u
  hu2U : ¬ D.Uses S.u2
  hv1 : 1 ≤ S.v
  hvk : S.v ≤ k
  hvU : ¬ D.Uses S.v
  hvu : S.v ≠ S.u
  hvu2 : S.v ≠ S.u2
  hg : 1 ≤ S.g
  hgP : S.gP ≤ S.g
  fu_val : ∀ o j, j < 2 * S.nU o →
    ValidC (p ^ e) o (S.fu o j) ∧ liftO (2 * k + 1) S.u o (S.fu o j) ∉ R
  fu_inj : ∀ o j j', j < 2 * S.nU o → j' < 2 * S.nU o → S.fu o j = S.fu o j' → j = j'
  fu_cov : ∀ o c, ValidC (p ^ e) o c → p ∣ liftO (2 * k + 1) S.u o c →
    ∃ j < 2 * S.nU o, S.fu o j = c
  f2_val : ∀ o j, j ∈ S.PS k o →
    ValidC (p ^ e) o (S.f2 o j) ∧ liftO (2 * k + 1) S.u2 o (S.f2 o j) ∉ R
  f2_inj : ∀ o j j', j ∈ S.PS k o → j' ∈ S.PS k o → S.f2 o j = S.f2 o j' → j = j'
  f2_cov : ∀ o c, ValidC (p ^ e) o c → p ∣ liftO (2 * k + 1) S.u2 o c →
    ∃ j ∈ S.PS k o, S.f2 o j = c
  a2_val : ∀ o i, i ∈ S.FB k o →
    ValidC (p ^ e) o (S.a2 o i) ∧ liftO (2 * k + 1) S.u2 o (S.a2 o i) ∉ R
  b2_val : ∀ o i, i ∈ S.FB k o →
    ValidC (p ^ e) o (S.b2 o i) ∧ liftO (2 * k + 1) S.u2 o (S.b2 o i) ∉ R
  a2_inj : ∀ o i i', i ∈ S.FB k o → i' ∈ S.FB k o → S.a2 o i = S.a2 o i' → i = i'
  b2_inj : ∀ o i i', i ∈ S.FB k o → i' ∈ S.FB k o → S.b2 o i = S.b2 o i' → i = i'
  ab_ne : ∀ o i i', i ∈ S.FB k o → i' ∈ S.FB k o → S.a2 o i ≠ S.b2 o i'
  af_ne : ∀ o i j, i ∈ S.FB k o → j ∈ S.PS k o → S.a2 o i ≠ S.f2 o j
  bf_ne : ∀ o i j, i ∈ S.FB k o → j ∈ S.PS k o → S.b2 o i ≠ S.f2 o j
  ab_cls : ∀ o i, i ∈ S.FB k o → S.a2 o i % p ≠ S.b2 o i % p
  fv_val : ∀ o i, i < S.g → ValidC (p ^ e) o (S.fv o i) ∧ S.fv o i ∉ (if o then Sf else Sb)
  fv_inj : ∀ o i i', i < S.g → i' < S.g → S.fv o i = S.fv o i' → i = i'
  fv_cov : ∀ o c, ValidC (p ^ e) o c → c ∉ (if o then Sf else Sb) →
    p ∣ liftO (2 * k + 1) S.v o c → ∃ i < S.g, S.fv o i = c
  maj_val : ∀ y, S.IsUnit k y → ∀ i < S.g, ValidC (p ^ e) (S.omaj (S.kap y)) (S.maj (S.kap y) i) ∧
    badO (2 * k + 1) p (S.kap y) (S.omaj (S.kap y)) (S.maj (S.kap y) i)
  maj_inj : ∀ y, S.IsUnit k y → ∀ i i', i < S.g → i' < S.g →
    S.maj (S.kap y) i = S.maj (S.kap y) i' → i = i'
  maj_cov : ∀ y, S.IsUnit k y → ∀ c, ValidC (p ^ e) (S.omaj (S.kap y)) c →
    badO (2 * k + 1) p (S.kap y) (S.omaj (S.kap y)) c → ∃ i < S.g, S.maj (S.kap y) i = c
  mnr_val : ∀ y, S.IsUnit k y → ∀ i < S.g - 1,
    ValidC (p ^ e) (!S.omaj (S.kap y)) (S.mnr (S.kap y) i) ∧
      badO (2 * k + 1) p (S.kap y) (!S.omaj (S.kap y)) (S.mnr (S.kap y) i)
  mnr_inj : ∀ y, S.IsUnit k y → ∀ i i', i < S.g - 1 → i' < S.g - 1 →
    S.mnr (S.kap y) i = S.mnr (S.kap y) i' → i = i'
  mnr_cov : ∀ y, S.IsUnit k y → ∀ c, ValidC (p ^ e) (!S.omaj (S.kap y)) c →
    badO (2 * k + 1) p (S.kap y) (!S.omaj (S.kap y)) c → ∃ i < S.g - 1, S.mnr (S.kap y) i = c
  exA_val : ∀ y, S.IsUnit k y → ValidC (p ^ e) (!S.omaj (S.kap y)) (S.exA (S.kap y)) ∧
    ¬ badO (2 * k + 1) p (S.kap y) (!S.omaj (S.kap y)) (S.exA (S.kap y))
  exB_val : ∀ y, S.IsUnit k y → ValidC (p ^ e) (!S.omaj (S.kap y)) (S.exB (S.kap y)) ∧
    ¬ badO (2 * k + 1) p (S.kap y) (!S.omaj (S.kap y)) (S.exB (S.kap y))
  ex_cls : ∀ y, S.IsUnit k y → S.exA (S.kap y) % p ≠ S.exB (S.kap y) % p
  kap_used : ∀ i r, S.kap ((D.blk i).step r) = kappa (D.blk i)
  kap_unused : ∀ y, ¬ D.Uses y → S.kap y = y
  key_same : ∀ i r r', S.key ((D.blk i).step r) = S.key ((D.blk i).step r')
  key_kap : ∀ y y', S.IsUnit k y → S.IsUnit k y' → S.key y = S.key y' → S.kap y = S.kap y'
  β_lt : ∀ t, S.β t < S.g
  fixer_β : ∀ i t, S.fixer i = some t → S.β t = i
  fixer_unit : ∀ i t, i < S.g → S.fixer i = some t →
    ¬ p ∣ ((Icc 1 k).filter (fun y => S.IsUnit k y ∧ S.key y = t)).card

namespace SelSpec

variable {k p e : ℕ} {Hol : ℕ → Prop} {D : PDecomp (2 * k + 1) Hol} {R Sf Sb : Finset ℕ}
  {S : SelData} (H : SelSpec k p e D R Sf Sb S)
include H

theorem hk1 : 1 ≤ k := by have := H.hk; omega

theorem hu2_ne : S.u2 ≠ S.u := by
  rw [H.hu2]
  exact (anchor H.hk H.hu1 H.huk H.hucop).1.symm

theorem hu2_1 : 1 ≤ S.u2 := by rw [H.hu2]; exact (anchor H.hk H.hu1 H.huk H.hucop).2.1

theorem hu2_k : S.u2 ≤ k := by rw [H.hu2]; exact (anchor H.hk H.hu1 H.huk H.hucop).2.2.1

theorem lam_coprime (i : ℕ) : Nat.Coprime (S.lam k i) (2 * k + 1) := by
  obtain ⟨-, -, -, -, hc2, -, -, -, hc3, -⟩ := anchor H.hk H.hu1 H.huk H.hucop
  unfold SelData.lam
  split_ifs
  · exact hc3
  · exact hc2

theorem rowAt_zero (i : ℕ) : rowAt k (S.lam k i) 0 = S.u := by
  obtain ⟨-, -, -, -, -, hfold2, -, -, -, hfold3, -⟩ := anchor H.hk H.hu1 H.huk H.hucop
  rw [rowAt, res, mv_zero H.hk1, Int.cast_natCast, ← Nat.cast_mul, ZMod.val_natCast, fold_mod]
  unfold SelData.lam
  split_ifs
  · exact hfold3
  · exact hfold2

theorem oriAt_zero (i : ℕ) : oriAt k (S.lam k i) 0 = S.ou i := by
  obtain ⟨-, -, -, -, -, -, hmod2, -, -, -, -, hmod3⟩ := anchor H.hk H.hu1 H.huk H.hucop
  have huk := H.huk
  rw [oriAt, res, mv_zero H.hk1, Int.cast_natCast, ← Nat.cast_mul, ZMod.val_natCast]
  unfold SelData.lam SelData.ou
  split_ifs with h
  · rw [hmod3, decide_eq_true huk, decide_eq_true h]
  · rw [hmod2, decide_eq_false (by omega), decide_eq_false h]

theorem rowAt_last (i : ℕ) : rowAt k (S.lam k i) (2 * k) = S.u2 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hfold3', -⟩ := anchor H.hk H.hu1 H.huk H.hucop
  rw [rowAt, res, mv_last H.hk1, Int.cast_one, mul_one, ZMod.val_natCast, fold_mod, H.hu2]
  unfold SelData.lam
  split_ifs
  · exact hfold3'
  · rfl

/-- Every point of block `i` gives a slot that occurs in block `i`. -/
theorem slotOK_point (i : ℕ) {x : ℕ} (hx : x ≤ 2 * k) :
    S.SlotOK k i (rowAt k (S.lam k i) x) (oriAt k (S.lam k i) x) (isExt k x) := by
  have hb := rowAt_mem H.hk1 (H.lam_coprime i) hx
  have hk' : (2 * k + 1 - 1) / 2 = k := by omega
  rw [hk'] at hb
  refine ⟨hb.1, hb.2, fun h => ?_, fun h => ?_⟩
  · rw [← H.oriAt_zero i]
    exact ori_of_row_zero H.hk1 (H.lam_coprime i) hx (h.trans (H.rowAt_zero i).symm)
  · rcases ext_cases (lam := S.lam k i) H.hk1 h with ⟨h1, h2⟩ | h1
    · exact Or.inl ⟨h1.trans (H.rowAt_zero i), h2.trans (H.oriAt_zero i)⟩
    · subst h1
      exact Or.inr ⟨H.rowAt_last i, rfl⟩

theorem slotU_lt {i : ℕ} (hi : i < S.g) (f : Bool) : S.slotU (S.ou i) i f < 2 * S.nU (S.ou i) := by
  have := H.hgP
  unfold SelData.slotU SelData.nU SelData.ou
  by_cases h : i < S.gP
  · simp only [h, decide_true, ↓reduceIte]
    cases f <;> simp <;> omega
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    cases f <;> simp <;> omega

/-! #### Validity of the selection -/

theorem sel_valid {i : ℕ} (hi : i < S.g) (b : Bool) {y : ℕ} {o f : Bool}
    (hs : S.SlotOK k i y o f) : ValidC (p ^ e) o (S.sel i b y o f) := by
  have hu2u := H.hu2_ne
  unfold SelData.sel
  by_cases hyu : y = S.u
  · rw [iteT hyu]
    have ho := hs.2.2.1 hyu
    subst ho
    exact (H.fu_val _ _ (H.slotU_lt hi f)).1
  rw [iteF hyu]
  by_cases hyu2 : y = S.u2
  · rw [iteT hyu2]
    cases f
    · exact (H.f2_val o i (S.mem_PS_lt hi)).1
    · have ho : o = S.od k i := by
        rcases hs.2.2.2 rfl with ⟨h1, -⟩ | ⟨-, h2⟩
        · exact absurd h1 hyu
        · exact h2
      simp only [↓reduceIte]
      split_ifs with hfix
      · exact (H.a2_val o i (S.mem_FB hi ho.symm hfix)).1
      · exact (H.b2_val o i (S.mem_FB hi ho.symm hfix)).1
      · exact (H.f2_val o _ (S.mem_PS_add hi ho.symm hfix)).1
  rw [iteF hyu2]
  by_cases hyv : y = S.v
  · rw [iteT hyv]
    exact (H.fv_val o i hi).1
  rw [iteF hyv]
  have hU := S.isUnit_of hs hyu hyu2 hyv
  split_ifs with h1 h2 h3
  · rw [h1]
    exact (H.maj_val y hU i hi).1
  · have ho : o = !S.omaj (S.kap y) := by
      cases o <;> cases hc : S.omaj (S.kap y) <;> simp_all
    rw [ho]
    exact (H.exB_val y hU).1
  · have ho : o = !S.omaj (S.kap y) := by
      cases o <;> cases hc : S.omaj (S.kap y) <;> simp_all
    rw [ho]
    exact (H.exA_val y hU).1
  · have ho : o = !S.omaj (S.kap y) := by
      cases o <;> cases hc : S.omaj (S.kap y) <;> simp_all
    rw [ho]
    exact (H.mnr_val y hU _ (SelData.mIdx_lt' (H.β_lt _) hi h2)).1

end SelSpec

namespace SelData

variable (S : SelData)

theorem sel_u (i : ℕ) (b : Bool) (o f : Bool) : S.sel i b S.u o f = S.fu o (S.slotU o i f) := by
  simp [sel]

theorem sel_u2 (h : S.u2 ≠ S.u) (i : ℕ) (b : Bool) (o f : Bool) :
    S.sel i b S.u2 o f = (if f then (if S.fixer i = none then (if b then S.a2 o i else S.b2 o i)
      else S.f2 o (S.g + i)) else S.f2 o i) := by
  simp [sel, h]

theorem sel_v (h1 : S.v ≠ S.u) (h2 : S.v ≠ S.u2) (i : ℕ) (b : Bool) (o f : Bool) :
    S.sel i b S.v o f = S.fv o i := by
  simp [sel, h1, h2]

theorem sel_unit {y : ℕ} (h1 : y ≠ S.u) (h2 : y ≠ S.u2) (h3 : y ≠ S.v) (i : ℕ) (b : Bool)
    (o f : Bool) : S.sel i b y o f = (if o = S.omaj (S.kap y) then S.maj (S.kap y) i
      else if i = S.β (S.key y) then
        (if S.fixer i = some (S.key y) ∧ b = false then S.exB (S.kap y) else S.exA (S.kap y))
      else S.mnr (S.kap y) (mIdx (S.β (S.key y)) i)) := by
  simp only [sel, h1, h2, h3, ↓reduceIte]

theorem eq_not_of_ne {o o' : Bool} (h : ¬ o = o') : o = !o' := by
  cases o <;> cases o' <;> simp_all

end SelData

namespace SelSpec

variable {k p e : ℕ} {Hol : ℕ → Prop} {D : PDecomp (2 * k + 1) Hol} {R Sf Sb : Finset ℕ}
  {S : SelData} (H : SelSpec k p e D R Sf Sb S)
include H

/-! #### Injectivity of the selection -/

/-- The two slots of one row and orientation in one block get distinct parameters. -/
theorem sel_ne_within {i : ℕ} (hi : i < S.g) (b : Bool) {y : ℕ} {o : Bool}
    (ht : S.SlotOK k i y o true) : S.sel i b y o false ≠ S.sel i b y o true := by
  rcases ht.2.2.2 rfl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [S.sel_u, S.sel_u]
    intro h
    have := H.fu_inj _ _ _ (H.slotU_lt hi false) (H.slotU_lt hi true) h
    unfold SelData.slotU at this
    simp at this
  · rw [S.sel_u2 H.hu2_ne, S.sel_u2 H.hu2_ne]
    simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs with hfix
    · exact (H.af_ne _ _ _ (S.mem_FB hi rfl hfix) (S.mem_PS_lt hi)).symm
    · exact (H.bf_ne _ _ _ (S.mem_FB hi rfl hfix) (S.mem_PS_lt hi)).symm
    · intro h
      have := H.f2_inj _ _ _ (S.mem_PS_lt hi) (S.mem_PS_add hi rfl hfix) h
      have := H.hg
      omega

/-- Slots of distinct blocks get distinct parameters (for any fix choices). -/
theorem sel_ne_cross {i j : ℕ} (hi : i < S.g) (hj : j < S.g) (hij : i ≠ j) (b b' : Bool)
    {y : ℕ} {o f f' : Bool} (hs : S.SlotOK k i y o f) (hs' : S.SlotOK k j y o f') :
    S.sel i b y o f ≠ S.sel j b' y o f' := by
  by_cases hyu : y = S.u
  · subst hyu
    have ho := hs.2.2.1 rfl
    have ho' := hs'.2.2.1 rfl
    rw [S.sel_u, S.sel_u]
    intro h
    have h1 := H.slotU_lt hi f
    have h2 := H.slotU_lt hj f'
    rw [← ho] at h1
    rw [← ho'] at h2
    have := H.fu_inj _ _ _ h1 h2 h
    unfold SelData.ou at ho ho'
    unfold SelData.slotU at this
    cases o <;> cases f <;> cases f' <;> simp at ho ho' this <;> omega
  by_cases hyu2 : y = S.u2
  · subst hyu2
    rw [S.sel_u2 H.hu2_ne, S.sel_u2 H.hu2_ne]
    have hod : ∀ {l : ℕ} {f₀ : Bool}, S.SlotOK k l S.u2 o f₀ → f₀ = true → S.od k l = o :=
      fun {l f₀} hl hf => by
        rcases hl.2.2.2 hf with ⟨h1, -⟩ | ⟨-, h2⟩
        · exact absurd h1 hyu
        · exact h2.symm
    have hg := H.hg
    cases f <;> cases f'
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact fun h => hij (H.f2_inj _ _ _ (S.mem_PS_lt hi) (S.mem_PS_lt hj) h)
    · have hj' := hod hs' rfl
      simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs with hfix
      · exact (H.af_ne _ _ _ (S.mem_FB hj hj' hfix) (S.mem_PS_lt hi)).symm
      · exact (H.bf_ne _ _ _ (S.mem_FB hj hj' hfix) (S.mem_PS_lt hi)).symm
      · intro h
        have := H.f2_inj _ _ _ (S.mem_PS_lt hi) (S.mem_PS_add hj hj' hfix) h
        omega
    · have hi' := hod hs rfl
      simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs with hfix
      · exact H.af_ne _ _ _ (S.mem_FB hi hi' hfix) (S.mem_PS_lt hj)
      · exact H.bf_ne _ _ _ (S.mem_FB hi hi' hfix) (S.mem_PS_lt hj)
      · intro h
        have := H.f2_inj _ _ _ (S.mem_PS_add hi hi' hfix) (S.mem_PS_lt hj) h
        omega
    · have hi' := hod hs rfl
      have hj' := hod hs' rfl
      simp only [↓reduceIte]
      by_cases hfi : S.fixer i = none <;> by_cases hfj : S.fixer j = none <;>
        simp only [hfi, hfj, ↓reduceIte]
      · have mi := S.mem_FB hi hi' hfi
        have mj := S.mem_FB hj hj' hfj
        cases b <;> cases b' <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact fun h => hij (H.b2_inj _ _ _ mi mj h)
        · exact (H.ab_ne _ _ _ mj mi).symm
        · exact H.ab_ne _ _ _ mi mj
        · exact fun h => hij (H.a2_inj _ _ _ mi mj h)
      · have mi := S.mem_FB hi hi' hfi
        have mj := S.mem_PS_add hj hj' hfj
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact H.bf_ne _ _ _ mi mj
        · exact H.af_ne _ _ _ mi mj
      · have mi := S.mem_PS_add hi hi' hfi
        have mj := S.mem_FB hj hj' hfj
        cases b' <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact (H.bf_ne _ _ _ mj mi).symm
        · exact (H.af_ne _ _ _ mj mi).symm
      · intro h
        have := H.f2_inj _ _ _ (S.mem_PS_add hi hi' hfi) (S.mem_PS_add hj hj' hfj) h
        omega
  by_cases hyv : y = S.v
  · subst hyv
    rw [S.sel_v H.hvu H.hvu2, S.sel_v H.hvu H.hvu2]
    exact fun h => hij (H.fv_inj _ _ _ hi hj h)
  have hU := S.isUnit_of hs hyu hyu2 hyv
  rw [S.sel_unit hyu hyu2 hyv, S.sel_unit hyu hyu2 hyv]
  by_cases ho : o = S.omaj (S.kap y)
  · simp only [ho, ↓reduceIte]
    exact fun h => hij (H.maj_inj y hU _ _ hi hj h)
  simp only [ho, ↓reduceIte]
  have ho' := SelData.eq_not_of_ne ho
  have hβ := H.β_lt (S.key y)
  have hbadX : ∀ c, (c = S.exA (S.kap y) ∨ c = S.exB (S.kap y)) → ∀ l, l < S.g - 1 →
      c ≠ S.mnr (S.kap y) l := by
    rintro c hc l hl rfl
    have hb := (H.mnr_val y hU l hl).2
    rcases hc with hc | hc
    · exact (H.exA_val y hU).2 (hc ▸ hb)
    · exact (H.exB_val y hU).2 (hc ▸ hb)
  by_cases hiβ : i = S.β (S.key y) <;> by_cases hjβ : j = S.β (S.key y)
  · exact absurd (hiβ.trans hjβ.symm) hij
  · simp only [hiβ, ↓reduceIte]
    have hl := SelData.mIdx_lt' hβ hj hjβ
    split_ifs
    · exact hbadX _ (Or.inr rfl) _ hl
    · exact hbadX _ (Or.inl rfl) _ hl
  · simp only [hjβ, ↓reduceIte]
    have hl := SelData.mIdx_lt' hβ hi hiβ
    split_ifs
    · exact (hbadX _ (Or.inr rfl) _ hl).symm
    · exact (hbadX _ (Or.inl rfl) _ hl).symm
  · simp only [hiβ, hjβ, ↓reduceIte]
    intro h
    exact hij (SelData.mIdx_inj' hiβ hjβ (H.mnr_inj y hU _ _ (SelData.mIdx_lt' hβ hi hiβ)
      (SelData.mIdx_lt' hβ hj hjβ) h))

/-! #### The walks -/

theorem cc_valid {i : ℕ} (hi : i < S.g) (b : Bool) {x : ℕ} (hx : x ≤ 2 * k) :
    ValidC (p ^ e) (oriAt k (S.lam k i) x) (S.cc k i b x) :=
  H.sel_valid hi b (H.slotOK_point i hx)

theorem cc_inj {i : ℕ} (hi : i < S.g) (b : Bool) :
    ∀ x ≤ 2 * k, ∀ x' ≤ 2 * k, x ≠ x' → mv k x = mv k x' → S.cc k i b x ≠ S.cc k i b x' := by
  intro x hx x' hx' hne hmv
  have hres := (res_eq_iff H.hk1 (H.lam_coprime i) hx hx').mpr hmv
  have hr := rowAt_eq_of_res_eq hres
  have ho := oriAt_eq_of_res_eq hres
  unfold SelData.cc
  rw [hr, ho]
  have e1 := mem_regular_iff (k := k) hx
  have e2 := mem_regular_iff (k := k) hx'
  rcases extra_xor H.hk hx hx' hne hmv with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have ht : isExt k x = true := decide_eq_true h1
    have hf : isExt k x' = false := decide_eq_false (e2.mp h2)
    rw [ht, hf]
    have hs := H.slotOK_point i hx
    rw [hr, ho, ht] at hs
    exact (H.sel_ne_within hi b hs).symm
  · have ht : isExt k x' = true := decide_eq_true h2
    have hf : isExt k x = false := decide_eq_false (e1.mp h1)
    rw [ht, hf]
    have hs := H.slotOK_point i hx'
    rw [ht] at hs
    exact H.sel_ne_within hi b hs

theorem Lx_ne_cross {i j : ℕ} (hi : i < S.g) (hj : j < S.g) (hij : i ≠ j) (b b' : Bool)
    {x x' : ℕ} (hx : x ≤ 2 * k) (hx' : x' ≤ 2 * k) :
    Lx k (S.lam k i) (S.cc k i b) x ≠ Lx k (S.lam k j) (S.cc k j b') x' := by
  intro h
  have hs := H.slotOK_point i hx
  have hs' := H.slotOK_point j hx'
  have hv := H.cc_valid hi b hx
  have hv' := H.cc_valid hj b' hx'
  have h1 : rowAt k (S.lam k i) x ≤ (2 * k + 1 - 1) / 2 := by have := hs.2.1; omega
  have h2 : rowAt k (S.lam k j) x' ≤ (2 * k + 1 - 1) / 2 := by have := hs'.2.1; omega
  obtain ⟨hy, hor, hc⟩ := liftO_inj ⟨k, rfl⟩ hs.1 h1 hs'.1 h2 hv.2 hv'.2 h
  unfold SelData.cc at hc
  rw [← hy, ← hor] at hs' hc
  exact H.sel_ne_cross hi hj hij b b' hs hs' hc

end SelSpec

namespace SelData

variable (S : SelData)

/-- The selection depends on the fix choice only at the fix slots. -/
theorem sel_indep {i : ℕ} {y : ℕ} {o f : Bool} (h1 : ¬ (y = S.u2 ∧ f = true ∧ S.fixer i = none))
    (h2 : ¬ (y ≠ S.u ∧ y ≠ S.u2 ∧ y ≠ S.v ∧ o ≠ S.omaj (S.kap y) ∧ i = S.β (S.key y) ∧
      S.fixer i = some (S.key y))) :
    S.sel i true y o f = S.sel i false y o f := by
  unfold sel
  split_ifs <;> simp_all

end SelData

namespace SelSpec

variable {k p e : ℕ} {Hol : ℕ → Prop} {D : PDecomp (2 * k + 1) Hol} {R Sf Sb : Finset ℕ}
  {S : SelData} (H : SelSpec k p e D R Sf Sb S)
include H

/-! #### The gcd fix -/

/-- The rows of the unit `t`. -/
def unitRows (k : ℕ) (S : SelData) (t : ℕ) : Finset ℕ :=
  (Icc 1 k).filter (fun y => S.IsUnit k y ∧ S.key y = t)

theorem isExt_false_of_unit {i x : ℕ} (hx : x ≤ 2 * k) (hU : S.IsUnit k (rowAt k (S.lam k i) x)) :
    isExt k x = false := by
  by_contra h
  rw [Bool.not_eq_false] at h
  rcases (H.slotOK_point i hx).2.2.2 h with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact hU.2.2.1 h1
  · exact hU.2.2.2.1 h1

/-- The fix slots of a block fixed by the unit `t`: one per row of `t`. -/
theorem card_fixSlots {i t : ℕ} :
    ((range (2 * k + 1)).filter (fun x => S.IsUnit k (rowAt k (S.lam k i) x) ∧
      S.key (rowAt k (S.lam k i) x) = t ∧
      oriAt k (S.lam k i) x = !S.omaj (S.kap (rowAt k (S.lam k i) x)))).card =
      (unitRows k S t).card := by
  refine card_bij (fun x _ => rowAt k (S.lam k i) x) (fun x hx => ?_) (fun x hx x' hx' h => ?_)
    (fun y hy => ?_)
  · obtain ⟨-, hU, ht, -⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hU.1, hU.2.1⟩, hU, ht⟩
  · obtain ⟨hxr, hU, -, ho⟩ := mem_filter.mp hx
    obtain ⟨hxr', -, -, ho'⟩ := mem_filter.mp hx'
    have hxk : x ≤ 2 * k := by have := mem_range.mp hxr; omega
    have hxk' : x' ≤ 2 * k := by have := mem_range.mp hxr'; omega
    have h' : rowAt k (S.lam k i) x = rowAt k (S.lam k i) x' := h
    refine slot_unique H.hk (H.lam_coprime i) hxk hxk' h' (by rw [ho, ho', h']) ?_
    rw [H.isExt_false_of_unit hxk hU, H.isExt_false_of_unit hxk' (h' ▸ hU)]
  · obtain ⟨hy, hU, ht⟩ := mem_filter.mp hy
    obtain ⟨x, hx, hr, ho, -⟩ := exists_slot_false H.hk (H.lam_coprime i) hU.1 hU.2.1
      (!S.omaj (S.kap y)) (Or.inl (by rw [H.rowAt_zero]; exact hU.2.2.1))
    refine ⟨x, mem_filter.mpr ⟨mem_range.mpr (by omega), hr ▸ hU, hr ▸ ht, ?_⟩, hr⟩
    rw [ho, hr]

/-- **The fix.** In every block, the two fix choices give index sums in distinct classes
modulo `p`. -/
theorem fix_ne {i : ℕ} (hi : i < S.g) :
    ¬ (∑ x ∈ range (2 * k + 1), S.cc k i true x) ≡ (∑ x ∈ range (2 * k + 1), S.cc k i false x)
      [MOD p] := by
  have hu2u := H.hu2_ne
  cases hfix : S.fixer i with
  | none =>
    refine not_modEq_switch H.hp (X := {2 * k}) (c₁ := S.a2 (S.od k i) i)
      (c₂ := S.b2 (S.od k i) i) (singleton_subset_iff.mpr (mem_range.mpr (by omega)))
      (fun x hx => ?_) (fun x hx => ?_) (fun x hx hxX => ?_) (by
        rw [card_singleton]; exact Nat.Prime.not_dvd_one H.hp)
      (H.ab_cls _ _ (S.mem_FB hi rfl hfix))
    · rw [mem_singleton.mp hx]
      unfold SelData.cc
      rw [H.rowAt_last, S.sel_u2 hu2u]
      simp [isExt, hfix, SelData.od]
    · rw [mem_singleton.mp hx]
      unfold SelData.cc
      rw [H.rowAt_last, S.sel_u2 hu2u]
      simp [isExt, hfix, SelData.od]
    · unfold SelData.cc
      refine S.sel_indep (fun ⟨h1, h2, _⟩ => ?_) (fun ⟨_, _, _, _, _, h⟩ => by simp [hfix] at h)
      rcases ext_cases (lam := S.lam k i) H.hk1 h2 with ⟨h3, -⟩ | h3
      · rw [H.rowAt_zero] at h3
        exact hu2u (h1.symm.trans h3)
      · exact hxX (mem_singleton.mpr h3)
  | some t =>
    have hβ := H.fixer_β i t hfix
    have hcard := H.fixer_unit i t hi hfix
    obtain ⟨y₀, hy₀⟩ : (unitRows k S t).Nonempty := by
      rw [← card_pos]
      by_contra h0
      exact hcard (by unfold unitRows at h0; rw [Nat.eq_zero_of_not_pos h0]; exact dvd_zero p)
    obtain ⟨-, hU₀, ht₀⟩ := mem_filter.mp hy₀
    set X := (range (2 * k + 1)).filter (fun x => S.IsUnit k (rowAt k (S.lam k i) x) ∧
      S.key (rowAt k (S.lam k i) x) = t ∧
      oriAt k (S.lam k i) x = !S.omaj (S.kap (rowAt k (S.lam k i) x))) with hX
    have hval : ∀ x ∈ X, ∀ b, S.cc k i b x =
        if b then S.exA (S.kap y₀) else S.exB (S.kap y₀) := by
      intro x hx b
      obtain ⟨-, hU, ht, ho⟩ := mem_filter.mp hx
      have hk := H.key_kap _ _ hU hU₀ (ht.trans ht₀.symm)
      unfold SelData.cc
      rw [S.sel_unit hU.2.2.1 hU.2.2.2.1 hU.2.2.2.2, ho, hk]
      have hne : ¬ (!S.omaj (S.kap y₀)) = S.omaj (S.kap y₀) := by
        cases S.omaj (S.kap y₀) <;> decide
      simp only [hne, ↓reduceIte, ht, hβ, hfix, true_and]
      cases b <;> simp
    refine not_modEq_switch H.hp (X := X) (c₁ := S.exA (S.kap y₀)) (c₂ := S.exB (S.kap y₀))
      (filter_subset _ _) (fun x hx => hval x hx true) (fun x hx => hval x hx false)
      (fun x hx hxX => ?_) ?_ (H.ex_cls y₀ hU₀)
    · unfold SelData.cc
      refine S.sel_indep (fun ⟨_, _, h⟩ => by simp [hfix] at h) ?_
      rintro ⟨h1, h2, h3, h4, -, h6⟩
      rw [hfix] at h6
      have hxk : x ≤ 2 * k := by have := mem_range.mp hx; omega
      have hs := H.slotOK_point i hxk
      refine hxX (mem_filter.mpr ⟨hx, ⟨hs.1, hs.2.1, h1, h2, h3⟩, (Option.some.inj h6).symm,
        SelData.eq_not_of_ne h4⟩)
    · rw [hX, H.card_fixSlots]
      exact hcard

/-- **Choice of the fixes**: every block can be made good. -/
theorem exists_choice : ∃ ch : ℕ → Bool, ∀ i < S.g,
    (Gblk k (p ^ e) (S.lam k i) (S.cc k i (ch i))).Good := by
  classical
  refine ⟨fun i => decide (Gblk k (p ^ e) (S.lam k i) (S.cc k i true)).Good, fun i hi => ?_⟩
  beta_reduce
  by_cases h' : (Gblk k (p ^ e) (S.lam k i) (S.cc k i true)).Good
  · rw [decide_eq_true h']
    exact h'
  · rw [decide_eq_false h']
    rcases good_of_two H.hk1 H.hp H.hp2 H.he (H.lam_coprime i)
      (fun x hx => H.cc_valid hi true hx) (H.cc_inj hi true) (fun x hx => H.cc_valid hi false hx)
      (H.cc_inj hi false) (H.fix_ne hi) with h | h
    · exact absurd h h'
    · exact h

end SelSpec

namespace SelSpec

variable {k p e : ℕ} {Hol : ℕ → Prop} {D : PDecomp (2 * k + 1) Hol} {R Sf Sb : Finset ℕ}
  {S : SelData} (H : SelSpec k p e D R Sf Sb S)
include H

/-! #### Coverage -/

/-- Decoding a step of a `G`-block as a lift. -/
theorem decode {j : ℕ} (b : Bool) {x y c : ℕ} {o : Bool} (hj : j < S.g) (hx : x ≤ 2 * k)
    (hy1 : 1 ≤ y) (hyk : y ≤ k) (hc : o = false → 1 ≤ c)
    (h : Lx k (S.lam k j) (S.cc k j b) x = liftO (2 * k + 1) y o c) :
    rowAt k (S.lam k j) x = y ∧ oriAt k (S.lam k j) x = o ∧
      S.sel j b y o (isExt k x) = c := by
  have hs := H.slotOK_point j hx
  have hv := H.cc_valid hj b hx
  have h1 : rowAt k (S.lam k j) x ≤ (2 * k + 1 - 1) / 2 := by have := hs.2.1; omega
  have h2 : y ≤ (2 * k + 1 - 1) / 2 := by omega
  obtain ⟨hr, ho, hcc⟩ := liftO_inj ⟨k, rfl⟩ hs.1 h1 hy1 h2 hv.2 hc h
  refine ⟨hr, ho, ?_⟩
  unfold SelData.cc at hcc
  rw [hr, ho] at hcc
  exact hcc

/-- A point of block `j` on the slot `(y, o, false)`, `y ≠ u`. -/
theorem exists_point {j y : ℕ} (o : Bool) (hy1 : 1 ≤ y) (hyk : y ≤ k) (hyu : y ≠ S.u) :
    ∃ x ≤ 2 * k, rowAt k (S.lam k j) x = y ∧ oriAt k (S.lam k j) x = o ∧ isExt k x = false :=
  exists_slot_false H.hk (H.lam_coprime j) hy1 hyk o (Or.inl (by rw [H.rowAt_zero]; exact hyu))

/-- Every mandatory parameter of a unit lies in some block. -/
theorem cov_unit (ch : ℕ → Bool) {y : ℕ} (hU : S.IsUnit k y) {o : Bool} {c : ℕ}
    (hc : ValidC (p ^ e) o c) (hbad : badO (2 * k + 1) p (S.kap y) o c) :
    ∃ j < S.g, ∃ x ≤ 2 * k, Lx k (S.lam k j) (S.cc k j (ch j)) x = liftO (2 * k + 1) y o c := by
  by_cases ho : o = S.omaj (S.kap y)
  · rw [ho] at hc hbad
    obtain ⟨j, hj, hjc⟩ := H.maj_cov y hU c hc hbad
    obtain ⟨x, hx, hr, hor, hf⟩ := H.exists_point (j := j) o hU.1 hU.2.1 hU.2.2.1
    refine ⟨j, hj, x, hx, ?_⟩
    unfold Lx SelData.cc
    rw [hr, hor, hf, S.sel_unit hU.2.2.1 hU.2.2.2.1 hU.2.2.2.2, iteT ho, hjc]
  · have ho' := SelData.eq_not_of_ne ho
    rw [ho'] at hc hbad
    obtain ⟨l, hl, hlc⟩ := H.mnr_cov y hU c hc hbad
    set β := S.β (S.key y)
    have hβ : β < S.g := H.β_lt _
    refine ⟨if l < β then l else l + 1, by split_ifs <;> omega, ?_⟩
    obtain ⟨x, hx, hr, hor, hf⟩ := H.exists_point (j := if l < β then l else l + 1) o hU.1 hU.2.1
      hU.2.2.1
    refine ⟨x, hx, ?_⟩
    unfold Lx SelData.cc
    rw [hr, hor, hf, S.sel_unit hU.2.2.1 hU.2.2.2.1 hU.2.2.2.2, iteF ho]
    have hne : (if l < β then l else l + 1) ≠ β := by split_ifs <;> omega
    have hm : SelData.mIdx β (if l < β then l else l + 1) = l := by
      unfold SelData.mIdx
      split_ifs <;> omega
    rw [iteF hne, hm, hlc]

end SelSpec

/-- The parameter of the dropped copy of the unit of the row `y`, for the fix choices `ch`. -/
def dropVal (S : SelData) (ch : ℕ → Bool) (y : ℕ) : ℕ :=
  if S.fixer (S.β (S.key y)) = some (S.key y) ∧ ch (S.β (S.key y)) = false then S.exB (S.kap y)
  else S.exA (S.kap y)

namespace SelSpec

variable {k p e : ℕ} {Hol : ℕ → Prop} {D : PDecomp (2 * k + 1) Hol} {R Sf Sb : Finset ℕ}
  {S : SelData} (H : SelSpec k p e D R Sf Sb S)
include H

/-- The dropped copy of a unit is covered by the block `β`. -/
theorem cov_drop (ch : ℕ → Bool) {y : ℕ} (hU : S.IsUnit k y) {o : Bool}
    (ho : S.omaj (S.kap y) = !o) :
    ∃ j < S.g, ∃ x ≤ 2 * k, Lx k (S.lam k j) (S.cc k j (ch j)) x =
      liftO (2 * k + 1) y o (dropVal S ch y) := by
  refine ⟨S.β (S.key y), H.β_lt _, ?_⟩
  obtain ⟨x, hx, hr, hor, hf⟩ := H.exists_point (j := S.β (S.key y)) o hU.1 hU.2.1 hU.2.2.1
  refine ⟨x, hx, ?_⟩
  have hne : ¬ o = S.omaj (S.kap y) := by rw [ho]; cases o <;> decide
  unfold Lx SelData.cc
  rw [hr, hor, hf, S.sel_unit hU.2.2.1 hU.2.2.2.1 hU.2.2.2.2, iteF hne, iteT rfl]
  rfl

/-- The parameter selected for a unit slot: a mandatory one, or the dropped one. -/
theorem sel_unit_cases (ch : ℕ → Bool) {j y : ℕ} (hj : j < S.g) (hU : S.IsUnit k y) {o f : Bool} :
    badO (2 * k + 1) p (S.kap y) o (S.sel j (ch j) y o f) ∨
      (S.omaj (S.kap y) = !o ∧ j = S.β (S.key y) ∧ S.sel j (ch j) y o f = dropVal S ch y) := by
  rw [S.sel_unit hU.2.2.1 hU.2.2.2.1 hU.2.2.2.2]
  by_cases ho : o = S.omaj (S.kap y)
  · rw [iteT ho]
    left
    rw [ho]
    exact (H.maj_val y hU j hj).2
  · rw [iteF ho]
    have ho' : S.omaj (S.kap y) = !o := by
      rw [SelData.eq_not_of_ne ho, Bool.not_not]
    by_cases hjβ : j = S.β (S.key y)
    · rw [iteT hjβ]
      right
      refine ⟨ho', hjβ, ?_⟩
      unfold dropVal
      rw [← hjβ]
    · rw [iteF hjβ]
      left
      have := (H.mnr_val y hU _ (SelData.mIdx_lt' (H.β_lt _) hj hjβ)).2
      rwa [← SelData.eq_not_of_ne ho] at this

/-- A step of a `G`-block that is a lift of the row `y` is the lift selected for a slot of `y`. -/
theorem lift_cases {j : ℕ} (hj : j < S.g) (b : Bool) {x y z : ℕ} (hx : x ≤ 2 * k)
    (hy1 : 1 ≤ y) (hyk : y ≤ k) (hz : z ∈ lifts (2 * k + 1) (p ^ e) y)
    (h : Lx k (S.lam k j) (S.cc k j b) x = z) :
    ∃ o f, S.SlotOK k j y o f ∧ z = liftO (2 * k + 1) y o (S.sel j b y o f) := by
  have hs := H.slotOK_point j hx
  have hv := H.cc_valid hj b hx
  have hf1 := fold_liftO (m := 2 * k + 1) ⟨k, rfl⟩ hs.1 (by have := hs.2.1; omega) hv.2
  have hf2 := fold_of_mem_lifts (m := 2 * k + 1) ⟨k, rfl⟩ hy1 (by omega) hz
  have hry : rowAt k (S.lam k j) x = y := by
    rw [← hf1, ← hf2, ← h]
    rfl
  refine ⟨oriAt k (S.lam k j) x, isExt k x, hry ▸ hs, ?_⟩
  rw [← h]
  unfold Lx SelData.cc
  rw [hry]

/-- No step of a `G`-block is an arc length of the M-block. -/
theorem lx_not_mem_BM {BM : Block (p ^ e * (2 * k + 1))}
    (hBM : IsMBlock (2 * k + 1) (p ^ e) S.v BM Sf Sb) {j : ℕ} (hj : j < S.g) (b : Bool) {x : ℕ}
    (hx : x ≤ 2 * k) : Lx k (S.lam k j) (S.cc k j b) x ∉ BM.range := by
  intro hmem
  have hs := H.slotOK_point j hx
  have hv := H.cc_valid hj b hx
  have hm : Odd (2 * k + 1) := ⟨k, rfl⟩
  have hrk : rowAt k (S.lam k j) x ≤ (2 * k + 1 - 1) / 2 := by have := hs.2.1; omega
  rcases hBM.mem_range_cases hmem with ⟨c, -, -, hc⟩ | hl
  · have hd : 2 * k + 1 ∣ Lx k (S.lam k j) (S.cc k j b) x := hc ▸ dvd_mul_left _ c
    exact not_dvd_liftO hm hs.1 hrk hv.2 hd
  · have hf1 := fold_liftO hm hs.1 hrk hv.2
    have hf2 := fold_of_mem_lifts hm H.hv1 (by have := H.hvk; omega) hl
    have hrv : rowAt k (S.lam k j) x = S.v := by
      unfold Lx at hf2
      rw [hf1] at hf2
      exact hf2
    unfold Lx SelData.cc at hmem
    rw [hrv, S.sel_v H.hvu H.hvu2] at hmem
    have hfv := (H.fv_val (oriAt k (S.lam k j) x) j hj)
    cases ho : oriAt k (S.lam k j) x
    · rw [ho] at hmem hfv
      have := (hBM.bwdLift_mem_range_iff hm H.hv1 (by have := H.hvk; omega) (hfv.1.2 rfl)).mp hmem
      simp only [Bool.false_eq_true, ↓reduceIte] at hfv
      exact hfv.2 this
    · rw [ho] at hmem hfv
      have := (hBM.fwdLift_mem_range_iff hm H.hv1 (by have := H.hvk; omega) _).mp hmem
      simp only [↓reduceIte] at hfv
      exact hfv.2 this

end SelSpec

namespace SelSpec

variable {k p e : ℕ} {Hol : ℕ → Prop} {D : PDecomp (2 * k + 1) Hol} {R Sf Sb : Finset ℕ}
  {S : SelData} (H : SelSpec k p e D R Sf Sb S)
include H

theorem slotU_surj {o : Bool} {j' : ℕ} (h : j' < 2 * S.nU o) :
    ∃ j < S.g, ∃ f, S.ou j = o ∧ S.slotU o j f = j' := by
  have := H.hgP
  unfold SelData.nU at h
  unfold SelData.ou SelData.slotU
  cases o
  · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    refine ⟨S.gP + j' / 2, by omega, decide (j' % 2 = 1), by simp, ?_⟩
    by_cases hj : j' % 2 = 1 <;> simp [hj] <;> omega
  · simp only [↓reduceIte] at h ⊢
    refine ⟨j' / 2, by omega, decide (j' % 2 = 1), by simp; omega, ?_⟩
    by_cases hj : j' % 2 = 1 <;> simp [hj] <;> omega

/-- The two points of the `u`-slots of block `j`: `0` and the jump `(k + 1) / 2`. -/
theorem point_u (j : ℕ) (f : Bool) :
    (if f then (k + 1) / 2 else 0) ≤ 2 * k ∧
      rowAt k (S.lam k j) (if f then (k + 1) / 2 else 0) = S.u ∧
      oriAt k (S.lam k j) (if f then (k + 1) / 2 else 0) = S.ou j ∧
      isExt k (if f then (k + 1) / 2 else 0) = f := by
  have hk := H.hk
  cases f
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨by omega, H.rowAt_zero j, H.oriAt_zero j, ?_⟩
    unfold isExt
    exact decide_eq_false (by omega)
  · simp only [↓reduceIte]
    refine ⟨by omega, (rowAt_jump H.hk1).trans (H.rowAt_zero j),
      (oriAt_jump H.hk1).trans (H.oriAt_zero j), ?_⟩
    unfold isExt
    exact decide_eq_true (Or.inl rfl)

omit H in
theorem card_PS_FB (o : Bool) :
    (S.PS k o).card + (S.FB k o).card ≤
      S.g + ((range S.g).filter (fun i => S.od k i = o)).card := by
  classical
  set s := (range S.g).filter (fun i => S.od k i = o)
  have h1 : (S.PS k o).card ≤ S.g + (s.filter (fun i => S.fixer i ≠ none)).card := by
    refine (card_union_le _ _).trans ?_
    rw [card_range]
    refine Nat.add_le_add_left (card_image_le.trans (le_of_eq ?_)) _
    congr 1
    ext i
    simp [s, and_assoc]
  have h2 : (S.FB k o).card = (s.filter (fun i => ¬ S.fixer i ≠ none)).card := by
    congr 1
    ext i
    simp [SelData.FB, s]
    tauto
  have h3 := card_filter_add_card_filter_not (s := s) (fun i => S.fixer i ≠ none)
  omega

omit H in
theorem card_od : ((range S.g).filter (fun i => S.od k i = true)).card +
    ((range S.g).filter (fun i => S.od k i = false)).card = S.g := by
  have h := card_filter_add_card_filter_not (s := range S.g) (fun i => S.od k i = true)
  rw [card_range] at h
  have e : (range S.g).filter (fun i => S.od k i = false) =
      (range S.g).filter (fun a => ¬ S.od k a = true) := filter_congr (fun i _ => by simp)
  rw [e]
  exact h

/-- A lift of a row other than `v` is not an arc length of the M-block. -/
theorem not_mem_BM {BM : Block (p ^ e * (2 * k + 1))}
    (hBM : IsMBlock (2 * k + 1) (p ^ e) S.v BM Sf Sb) {y z : ℕ} (hy1 : 1 ≤ y) (hyk : y ≤ k)
    (hyv : y ≠ S.v) (hz : z ∈ lifts (2 * k + 1) (p ^ e) y) : z ∉ BM.range := by
  intro hmem
  have hm : Odd (2 * k + 1) := ⟨k, rfl⟩
  obtain ⟨o, c, hc, rfl⟩ := exists_liftO_of_mem_lifts hz
  rcases hBM.mem_range_cases hmem with ⟨c', -, -, hc'⟩ | hl
  · have hd : 2 * k + 1 ∣ liftO (2 * k + 1) y o c := hc' ▸ dvd_mul_left _ c'
    exact not_dvd_liftO hm hy1 (by omega) hc.2 hd
  · exact hyv ((fold_of_mem_lifts hm hy1 (by omega) hz).symm.trans
      (fold_of_mem_lifts hm H.hv1 (by have := H.hvk; omega) hl))

end SelSpec

/-- **Theorem 3 from a selection.** A selection meeting `SelSpec` gives, together with an M-block
on `v`, a decomposition with holes of `T_{p^e m}`; the reserved lifts of `u, u₂` stay free; at
most `2g` lifts of `u`, `3g` lifts of `u₂`, `g` forward and `g` backward lifts of every other
unused row are used, and at most one non-`p`-divisible lift of every other unused row. -/
theorem exists_introP_of_spec {k p e : ℕ} {Hol : ℕ → Prop} {D : PDecomp (2 * k + 1) Hol}
    {R Sf Sb : Finset ℕ} {S : SelData} (H : SelSpec k p e D R Sf Sb S)
    {BM : Block (p ^ e * (2 * k + 1))} (hBM : IsMBlock (2 * k + 1) (p ^ e) S.v BM Sf Sb) :
    ∃ D' : PDecomp (p ^ e * (2 * k + 1)) (fun z => Hol (fold (2 * k + 1) z) ∧ ¬ p ∣ z),
      (∀ z ∈ R, (z ∈ lifts (2 * k + 1) (p ^ e) S.u ∨ z ∈ lifts (2 * k + 1) (p ^ e) S.u2) →
        ¬ D'.Uses z) ∧
      (∀ s : Finset ℕ, (∀ z ∈ s, D'.Uses z) → s ⊆ lifts (2 * k + 1) (p ^ e) S.u →
        s.card ≤ 2 * S.g) ∧
      (∀ s : Finset ℕ, (∀ z ∈ s, D'.Uses z) → s ⊆ lifts (2 * k + 1) (p ^ e) S.u2 →
        s.card ≤ 3 * S.g) ∧
      (∀ y, S.IsUnit k y → ¬ D.Uses y →
        (∀ s : Finset ℕ, (∀ z ∈ s, D'.Uses z) → s ⊆ fwdLifts (2 * k + 1) (p ^ e) y →
          s.card ≤ S.g) ∧
        (∀ s : Finset ℕ, (∀ z ∈ s, D'.Uses z) → s ⊆ bwdLifts (2 * k + 1) (p ^ e) y →
          s.card ≤ S.g) ∧
        (∀ s : Finset ℕ, (∀ z ∈ s, D'.Uses z ∧ ¬ p ∣ z) → s ⊆ lifts (2 * k + 1) (p ^ e) y →
          s.card ≤ 1)) := by
  classical
  obtain ⟨ch, hch⟩ := H.exists_choice
  have hm : Odd (2 * k + 1) := ⟨k, rfl⟩
  have hvk' : S.v ≤ (2 * k + 1 - 1) / 2 := by have := H.hvk; omega
  have hxle : ∀ r : ZMod (2 * k + 1), ∀ lam : ℕ,
      ((lam : ZMod (2 * k + 1))⁻¹ * r).val ≤ 2 * k := fun r lam =>
    Nat.le_of_lt_succ (ZMod.val_lt _)
  have hGof : ∀ j < S.g, ∀ x ≤ 2 * k, ∃ (j' : Fin S.g)
      (r : ZMod (Gblk k (p ^ e) (S.lam k j') (S.cc k j' (ch j'))).d),
      (Gblk k (p ^ e) (S.lam k j') (S.cc k j' (ch j'))).step r =
        Lx k (S.lam k j) (S.cc k j (ch j)) x := by
    intro j hj x hx
    obtain ⟨r, hr⟩ := (mem_Gblk_range (p := p ^ e) (H.lam_coprime j)
      (cc := S.cc k j (ch j))).mpr ⟨x, hx, rfl⟩
    exact ⟨⟨j, hj⟩, r, hr⟩
  have hDU : ∀ (i : D.ι) r, S.IsUnit k ((D.blk i).step r) := by
    intro i r
    have hs := step_le (D.good i) r
    refine ⟨hs.1, by omega, fun h => H.huU ⟨i, r, h⟩, fun h => H.hu2U ⟨i, r, h⟩,
      fun h => H.hvU ⟨i, r, h⟩⟩
  let dropF : D.ι → ℕ → Prop := fun i c => ∃ r,
    S.omaj (S.kap ((D.blk i).step r)) = false ∧ c = dropVal S ch ((D.blk i).step r)
  let dropB : D.ι → ℕ → Prop := fun i c => ∃ r,
    S.omaj (S.kap ((D.blk i).step r)) = true ∧ c = dropVal S ch ((D.blk i).step r)
  have hdrop : ∀ (i : D.ι) r r₀, dropVal S ch ((D.blk i).step r) =
      dropVal S ch ((D.blk i).step r₀) ∧
      S.kap ((D.blk i).step r) = S.kap ((D.blk i).step r₀) := by
    intro i r r₀
    have hkap : S.kap ((D.blk i).step r) = S.kap ((D.blk i).step r₀) := by
      rw [H.kap_used, H.kap_used]
    refine ⟨?_, hkap⟩
    unfold dropVal
    rw [hkap, H.key_same i r r₀]
  obtain ⟨D', hacc⟩ := exists_introP_drop hm H.hp H.hp2 H.he D H.hv1 hvk' H.hvU hBM dropF dropB
    (fun j : Fin S.g => Gblk k (p ^ e) (S.lam k j) (S.cc k j (ch j))) (fun j => hch j j.2)
    (by
      intro j j' r r' h
      by_contra hne
      exact H.Lx_ne_cross j.2 j'.2 (fun h' => hne (Fin.ext h')) (ch j) (ch j') (hxle _ _)
        (hxle _ _) h)
    (fun j r r' h => H.lx_not_mem_BM hBM j.2 (ch j) (hxle _ _) ⟨r', h.symm⟩)
    (by
      intro j r i r' c h
      have hU := hDU i r'
      obtain ⟨-, -, hsel⟩ := H.decode (ch j) (o := true) j.2 (hxle _ _) hU.1 hU.2.1
        (fun h => absurd h (by decide)) h
      rcases H.sel_unit_cases ch j.2 hU (o := true) (f := isExt k _) with hb | ⟨ho, -, hd⟩
      · left
        rw [hsel, H.kap_used] at hb
        exact hb
      · right
        exact ⟨r', ho, hsel ▸ hd⟩)
    (by
      intro j r i r' c hc1 h
      have hU := hDU i r'
      obtain ⟨-, -, hsel⟩ := H.decode (ch j) (o := false) j.2 (hxle _ _) hU.1 hU.2.1
        (fun _ => hc1) h
      rcases H.sel_unit_cases ch j.2 hU (o := false) (f := isExt k _) with hb | ⟨ho, -, hd⟩
      · left
        rw [hsel, H.kap_used] at hb
        exact hb
      · right
        exact ⟨r', ho, hsel ▸ hd⟩)
    (by
      intro i r c hc hbad
      have hU := hDU i r
      rcases hbad with hb | ⟨r₀, ho, hcv⟩
      · obtain ⟨j, hj, x, hx, hLx⟩ := H.cov_unit ch hU (o := true) (c := c)
          ⟨hc, fun h => absurd h (by decide)⟩ (by
            change p ∣ S.kap _ + c * (2 * k + 1)
            rw [H.kap_used]
            exact hb)
        obtain ⟨j', r', hr'⟩ := hGof j hj x hx
        exact ⟨j', r', hr'.trans hLx⟩
      · obtain ⟨hdv, hkap⟩ := hdrop i r r₀
        obtain ⟨j, hj, x, hx, hLx⟩ := H.cov_drop ch hU (o := true) (by rw [hkap, ho]; rfl)
        obtain ⟨j', r', hr'⟩ := hGof j hj x hx
        refine ⟨j', r', hr'.trans ?_⟩
        rw [hLx, hcv, ← hdv]
        rfl)
    (by
      intro i r c hc1 hc hbad
      have hU := hDU i r
      rcases hbad with hb | ⟨r₀, ho, hcv⟩
      · obtain ⟨j, hj, x, hx, hLx⟩ := H.cov_unit ch hU (o := false) (c := c)
          ⟨hc, fun _ => hc1⟩ (by
            change p ∣ c * (2 * k + 1) - S.kap _
            rw [H.kap_used]
            exact hb)
        obtain ⟨j', r', hr'⟩ := hGof j hj x hx
        exact ⟨j', r', hr'.trans hLx⟩
      · obtain ⟨hdv, hkap⟩ := hdrop i r r₀
        obtain ⟨j, hj, x, hx, hLx⟩ := H.cov_drop ch hU (o := false) (by rw [hkap, ho]; rfl)
        obtain ⟨j', r', hr'⟩ := hGof j hj x hx
        refine ⟨j', r', hr'.trans ?_⟩
        rw [hLx, hcv, ← hdv]
        rfl)
    (by
      intro y hy1 hyk hyU z hz hpz
      have hyk' : y ≤ k := by omega
      obtain ⟨o, c, hc, rfl⟩ := exists_liftO_of_mem_lifts hz
      by_cases hyu : y = S.u
      · subst hyu
        obtain ⟨j', hj', hfu⟩ := H.fu_cov o c hc hpz
        obtain ⟨j, hj, f, hoj, hsl⟩ := H.slotU_surj hj'
        obtain ⟨hx, hr, hor, hf⟩ := H.point_u j f
        obtain ⟨j₁, r₁, hr₁⟩ := hGof j hj _ hx
        refine Or.inl ⟨j₁, r₁, hr₁.trans ?_⟩
        unfold Lx SelData.cc
        rw [hr, hor, hf, hoj, S.sel_u, hsl, hfu]
      by_cases hyu2 : y = S.u2
      · subst hyu2
        obtain ⟨j', hj', hfc⟩ := H.f2_cov o c hc hpz
        rcases mem_union.mp hj' with hj' | hj'
        · have hj := mem_range.mp hj'
          obtain ⟨x, hx, hr, hor, hf⟩ := H.exists_point (j := j') o hy1 hyk' hyu
          obtain ⟨j₁, r₁, hr₁⟩ := hGof j' hj x hx
          refine Or.inl ⟨j₁, r₁, hr₁.trans ?_⟩
          unfold Lx SelData.cc
          rw [hr, hor, hf, S.sel_u2 H.hu2_ne]
          simp only [Bool.false_eq_true, ↓reduceIte, hfc]
        · obtain ⟨i, hi, rfl⟩ := mem_image.mp hj'
          obtain ⟨hi, hod, hfix⟩ := mem_filter.mp hi
          have hi := mem_range.mp hi
          obtain ⟨j₁, r₁, hr₁⟩ := hGof i hi (2 * k) le_rfl
          refine Or.inl ⟨j₁, r₁, hr₁.trans ?_⟩
          have hext : isExt k (2 * k) = true := decide_eq_true (Or.inr rfl)
          unfold Lx SelData.cc
          rw [H.rowAt_last, show oriAt k (S.lam k i) (2 * k) = o from hod, hext,
            S.sel_u2 H.hu2_ne]
          simp only [↓reduceIte, hfix, hfc]
      by_cases hyv : y = S.v
      · subst hyv
        by_cases hS : c ∈ (if o then Sf else Sb)
        · right
          cases o
          · simp only [Bool.false_eq_true, ↓reduceIte] at hS
            exact (hBM.bwdLift_mem_range_iff hm H.hv1 hvk' (hc.2 rfl)).mpr hS
          · simp only [↓reduceIte] at hS
            exact (hBM.fwdLift_mem_range_iff hm H.hv1 hvk' c).mpr hS
        · obtain ⟨i, hi, hfv⟩ := H.fv_cov o c hc hS hpz
          obtain ⟨x, hx, hr, hor, hf⟩ := H.exists_point (j := i) o hy1 hyk' hyu
          obtain ⟨j₁, r₁, hr₁⟩ := hGof i hi x hx
          refine Or.inl ⟨j₁, r₁, hr₁.trans ?_⟩
          unfold Lx SelData.cc
          rw [hr, hor, S.sel_v H.hvu H.hvu2, hfv]
      · have hU : S.IsUnit k y := ⟨hy1, hyk', hyu, hyu2, hyv⟩
        obtain ⟨j, hj, x, hx, hLx⟩ := H.cov_unit ch hU hc (by
          rw [H.kap_unused y hyU]
          exact badO_self.mpr hpz)
        obtain ⟨j', r', hr'⟩ := hGof j hj x hx
        exact Or.inl ⟨j', r', hr'.trans hLx⟩)
  -- the accounting
  have hGcase : ∀ {y z : ℕ}, 1 ≤ y → y ≤ k → y ≠ S.v → ¬ D.Uses y →
      z ∈ lifts (2 * k + 1) (p ^ e) y → D'.Uses z →
      ∃ j < S.g, ∃ o f, S.SlotOK k j y o f ∧
        z = liftO (2 * k + 1) y o (S.sel j (ch j) y o f) := by
    intro y z hy1 hyk hyv hyU hz hu
    rcases (hacc y hy1 (by omega) hyU z hz).mp hu with ⟨j, r, hr⟩ | hM
    · obtain ⟨o, f, hs, hzv⟩ := H.lift_cases j.2 (ch j) (hxle _ _) hy1 hyk hz hr
      exact ⟨j, j.2, o, f, hs, hzv⟩
    · exact absurd hM (H.not_mem_BM hBM hy1 hyk hyv hz)
  have hu2v : S.u2 ≠ S.v := fun h => H.hvu2 h.symm
  have huv : S.u ≠ S.v := fun h => H.hvu h.symm
  refine ⟨D', ?_, ?_, ?_, ?_⟩
  · -- the reserved lifts stay free
    intro z hzR hzl hu
    rcases hzl with hz | hz
    · obtain ⟨j, hj, o, f, hs, rfl⟩ := hGcase H.hu1 H.huk huv H.huU hz hu
      have ho := hs.2.2.1 rfl
      subst ho
      rw [S.sel_u] at hzR
      exact (H.fu_val _ _ (H.slotU_lt hj f)).2 hzR
    · obtain ⟨j, hj, o, f, hs, rfl⟩ := hGcase H.hu2_1 H.hu2_k hu2v H.hu2U hz hu
      rw [S.sel_u2 H.hu2_ne] at hzR
      cases f
      · simp only [Bool.false_eq_true, ↓reduceIte] at hzR
        exact (H.f2_val o j (S.mem_PS_lt hj)).2 hzR
      · have hod : S.od k j = o := by
          rcases hs.2.2.2 rfl with ⟨h1, -⟩ | ⟨-, h2⟩
          · exact absurd h1 H.hu2_ne
          · exact h2.symm
        simp only [↓reduceIte] at hzR
        split_ifs at hzR with hfix
        · exact (H.a2_val o j (S.mem_FB hj hod hfix)).2 hzR
        · exact (H.b2_val o j (S.mem_FB hj hod hfix)).2 hzR
        · exact (H.f2_val o _ (S.mem_PS_add hj hod hfix)).2 hzR
  · -- row `u`
    intro s hs hsl
    let T : Finset ℕ :=
      (range (2 * S.gP)).image (fun j => liftO (2 * k + 1) S.u true (S.fu true j)) ∪
        (range (2 * (S.g - S.gP))).image (fun j => liftO (2 * k + 1) S.u false (S.fu false j))
    have hsub : s ⊆ T := by
      intro z hz
      obtain ⟨j, hj, o, f, hsl', rfl⟩ := hGcase H.hu1 H.huk huv H.huU (hsl hz) (hs z hz)
      have ho := hsl'.2.2.1 rfl
      have hlt := H.slotU_lt hj f
      rw [← ho] at hlt
      rw [S.sel_u]
      cases o
      · exact mem_union_right _ (mem_image.mpr ⟨_, mem_range.mpr hlt, rfl⟩)
      · exact mem_union_left _ (mem_image.mpr ⟨_, mem_range.mpr hlt, rfl⟩)
    have hT : T.card ≤ 2 * S.g := by
      refine (card_union_le _ _).trans ?_
      have h1 := card_image_le (s := range (2 * S.gP))
        (f := fun j => liftO (2 * k + 1) S.u true (S.fu true j))
      have h2 := card_image_le (s := range (2 * (S.g - S.gP)))
        (f := fun j => liftO (2 * k + 1) S.u false (S.fu false j))
      rw [card_range] at h1 h2
      have := H.hgP
      omega
    exact (card_le_card hsub).trans hT
  · -- row `u₂`
    intro s hs hsl
    let T : Bool → Finset ℕ := fun o =>
      (S.PS k o).image (fun j => liftO (2 * k + 1) S.u2 o (S.f2 o j)) ∪
        (S.FB k o).image (fun i => liftO (2 * k + 1) S.u2 o
          (if ch i then S.a2 o i else S.b2 o i))
    have hsub : s ⊆ T true ∪ T false := by
      intro z hz
      obtain ⟨j, hj, o, f, hsl', rfl⟩ := hGcase H.hu2_1 H.hu2_k hu2v H.hu2U (hsl hz) (hs z hz)
      have hT : liftO (2 * k + 1) S.u2 o (S.sel j (ch j) S.u2 o f) ∈ T o := by
        rw [S.sel_u2 H.hu2_ne]
        cases f
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact mem_union_left _ (mem_image.mpr ⟨j, S.mem_PS_lt hj, rfl⟩)
        · have hod : S.od k j = o := by
            rcases hsl'.2.2.2 rfl with ⟨h1, -⟩ | ⟨-, h2⟩
            · exact absurd h1 H.hu2_ne
            · exact h2.symm
          simp only [↓reduceIte]
          split_ifs with hfix
          · exact mem_union_right _ (mem_image.mpr ⟨j, S.mem_FB hj hod hfix, by simp_all⟩)
          · exact mem_union_right _ (mem_image.mpr ⟨j, S.mem_FB hj hod hfix, by simp_all⟩)
          · exact mem_union_left _ (mem_image.mpr ⟨_, S.mem_PS_add hj hod hfix, rfl⟩)
      cases o
      · exact mem_union_right _ hT
      · exact mem_union_left _ hT
    have hT : ∀ o, (T o).card ≤ (S.PS k o).card + (S.FB k o).card := fun o =>
      (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
    have h1 := SelSpec.card_PS_FB (k := k) (S := S) true
    have h2 := SelSpec.card_PS_FB (k := k) (S := S) false
    have h3 := SelSpec.card_od (k := k) (S := S)
    have := (card_le_card hsub).trans (card_union_le _ _)
    have := hT true
    have := hT false
    omega
  · -- the other unused rows
    intro y hU hyU
    have hUc : ∀ {z}, z ∈ lifts (2 * k + 1) (p ^ e) y → D'.Uses z →
        ∃ j < S.g, ∃ o, z = liftO (2 * k + 1) y o (S.sel j (ch j) y o false) := by
      intro z hz hu
      obtain ⟨j, hj, o, f, hsl', rfl⟩ := hGcase hU.1 hU.2.1 hU.2.2.2.2 hyU hz hu
      cases f
      · exact ⟨j, hj, o, rfl⟩
      · rcases hsl'.2.2.2 rfl with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact absurd h1 hU.2.2.1
        · exact absurd h1 hU.2.2.2.1
    have hyk : y ≤ (2 * k + 1 - 1) / 2 := by have := hU.2.1; omega
    refine ⟨fun s hs hsl => ?_, fun s hs hsl => ?_, fun s hs hsl => ?_⟩
    · have hsub : s ⊆ (range S.g).image (fun j => fwdLift (2 * k + 1) y
          (S.sel j (ch j) y true false)) := by
        intro z hz
        have hzl : z ∈ lifts (2 * k + 1) (p ^ e) y := mem_union_left _ (hsl hz)
        obtain ⟨j, hj, o, hzo⟩ := hUc hzl (hs z hz)
        obtain ⟨c, -, hc⟩ := mem_image.mp (hsl hz)
        have hv := H.sel_valid hj (ch j) (y := y) (o := o) (f := false)
          ⟨hU.1, hU.2.1, fun h => absurd h hU.2.2.1, fun h => absurd h (by decide)⟩
        obtain ⟨-, ho, -⟩ := liftO_inj hm hU.1 hyk hU.1 hyk (o := true) (o' := o)
          (fun h => absurd h (by decide)) hv.2 (hc.trans hzo)
        subst ho
        exact mem_image.mpr ⟨j, mem_range.mpr hj, hzo.symm⟩
      exact (card_le_card hsub).trans (card_image_le.trans (by rw [card_range]))
    · have hsub : s ⊆ (range S.g).image (fun j => bwdLift (2 * k + 1) y
          (S.sel j (ch j) y false false)) := by
        intro z hz
        have hzl : z ∈ lifts (2 * k + 1) (p ^ e) y := mem_union_right _ (hsl hz)
        obtain ⟨j, hj, o, hzo⟩ := hUc hzl (hs z hz)
        obtain ⟨c, hc1, hc⟩ := mem_image.mp (hsl hz)
        have hv := H.sel_valid hj (ch j) (y := y) (o := o) (f := false)
          ⟨hU.1, hU.2.1, fun h => absurd h hU.2.2.1, fun h => absurd h (by decide)⟩
        obtain ⟨-, ho, -⟩ := liftO_inj hm hU.1 hyk hU.1 hyk (o := false) (o' := o)
          (fun _ => (mem_Icc.mp hc1).1) hv.2 (hc.trans hzo)
        subst ho
        exact mem_image.mpr ⟨j, mem_range.mpr hj, hzo.symm⟩
      exact (card_le_card hsub).trans (card_image_le.trans (by rw [card_range]))
    · have hsub : s ⊆ {liftO (2 * k + 1) y (!S.omaj (S.kap y)) (dropVal S ch y)} := by
        intro z hz
        obtain ⟨hu, hpz⟩ := hs z hz
        obtain ⟨j, hj, o, rfl⟩ := hUc (hsl hz) hu
        rcases H.sel_unit_cases ch hj hU (o := o) (f := false) with hb | ⟨ho, -, hd⟩
        · rw [H.kap_unused y hyU] at hb
          exact absurd (badO_self.mp hb) hpz
        · rw [hd, ho, Bool.not_not]
          exact mem_singleton_self _
      exact (card_le_card hsub).trans (card_singleton _).le

/-! ### Residue classes of the parameters -/

section Classes

variable {m p : ℕ}

theorem mod_ne_of_lt {p t a b : ℕ} (hab : a < b) (hb : b < a + p) :
    (t + a) % p ≠ (t + b) % p := by
  intro h
  have h1 : (t + a) % p = (t + a + (b - a)) % p := by rw [h]; congr 1; omega
  have h2 := Nat.sub_mod_eq_zero_of_mod_eq h1.symm
  rw [show t + a + (b - a) - (t + a) = b - a by omega] at h2
  have := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero h2)
  omega

/-- The bad parameters of a row (reduced sum `κ ≤ m`) in one orientation form one class
modulo `p`. -/
theorem exists_bad_class (hp : p.Prime) (hpm : ¬ p ∣ m) {κ : ℕ} (hκ : κ ≤ m) (o : Bool) :
    ∃ t < p, ∀ c, (o = false → 1 ≤ c) → (badO m p κ o c ↔ c % p = t) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hcop := coprime_of_prime hp hpm
  cases o
  · refine ⟨(((0 : ZMod p) + (κ : ZMod p)) * (m : ZMod p)⁻¹).val, ZMod.val_lt _, fun c hc => ?_⟩
    have hcm : κ ≤ c * m := hκ.trans (by have := Nat.mul_le_mul_right m (hc rfl); omega)
    change p ∣ c * m - κ ↔ _
    rw [← ZMod.natCast_eq_zero_iff, bwd_cast_eq_iff hcop hcm]
  · refine ⟨(((0 : ZMod p) - (κ : ZMod p)) * (m : ZMod p)⁻¹).val, ZMod.val_lt _, fun c _ => ?_⟩
    change p ∣ κ + c * m ↔ _
    rw [← ZMod.natCast_eq_zero_iff, fwd_cast_eq_iff hcop]

theorem valIdx_true (P : ℕ) : valIdx P true = range ((P - 1) / 2 + 1) := rfl

theorem valIdx_false (P : ℕ) : valIdx P false = Icc 1 ((P - 1) / 2) := rfl

theorem card_valIdx (P : ℕ) (o : Bool) :
    (valIdx P o).card = (P - 1) / 2 + if o then 1 else 0 := by
  cases o <;> simp [valIdx]

/-- Every class modulo `p` contains at least `(N - 1) / 2` valid parameters. -/
theorem card_class_ge {p N : ℕ} (hp : Odd p) (hN : Odd N) (o : Bool) {r : ℕ} (hr : r < p) :
    (N - 1) / 2 ≤ ((valIdx (p * N) o).filter (fun c => c % p = r)).card := by
  cases o
  · have := card_bwd_class hp hN hr
    rw [valIdx_false]
    split_ifs at this <;> omega
  · have := card_fwd_class hp hN hr
    rw [valIdx_true]
    omega

/-- The bad parameters of the two orientations number `N` in total, `(N ± 1) / 2` each. -/
theorem card_bad (hp : p.Prime) (hp2 : p ≠ 2) {N : ℕ} (hN : Odd N) (hpm : ¬ p ∣ m) {κ : ℕ}
    (hκ : κ ≤ m) :
    ((valIdx (p * N) true).filter (badO m p κ true)).card +
        ((valIdx (p * N) false).filter (badO m p κ false)).card = N ∧
      (((valIdx (p * N) true).filter (badO m p κ true)).card = (N + 1) / 2 ∨
        ((valIdx (p * N) true).filter (badO m p κ true)).card = (N - 1) / 2) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨h1, h2⟩ := card_badIdx (odd_of_prime hp hp2) hN (coprime_of_prime hp hpm) hκ
  have eF : (valIdx (p * N) true).filter (badO m p κ true) = badFwdIdx m (p * N) p κ := rfl
  have eB : (valIdx (p * N) false).filter (badO m p κ false) = badBwdIdx m (p * N) p κ := rfl
  rw [eF, eB]
  refine ⟨h1, ?_⟩
  rcases h2 with ⟨h, -⟩ | ⟨h, -⟩
  · exact Or.inr h
  · exact Or.inl h

/-- Two valid parameters, not bad, in distinct classes modulo `p`. -/
theorem exists_ex (hp : 3 ≤ p) {P κ : ℕ} {o : Bool} {t : ℕ}
    (hcls : ∀ c, (o = false → 1 ≤ c) → (badO m p κ o c ↔ c % p = t))
    (hK : (if o then 2 else 3) ≤ (P - 1) / 2 ∨
      (1 ≤ (P - 1) / 2 + (if o then 1 else 0) - 1 ∧ ∀ c ∈ valIdx P o, ¬ badO m p κ o c)) :
    ∃ a b, ValidC P o a ∧ ¬ badO m p κ o a ∧ ValidC P o b ∧ ¬ badO m p κ o b ∧
      a % p ≠ b % p := by
  set lo := if o then 0 else 1 with hlo
  have hlo1 : o = false → 1 ≤ lo := fun h => by rw [hlo, h]; simp
  have hv : ∀ c, lo ≤ c → c ≤ (P - 1) / 2 → ValidC P o c := fun c h1 h2 =>
    ⟨h2, fun h => (hlo1 h).trans h1⟩
  have hcl : ∀ c, lo ≤ c → (badO m p κ o c ↔ c % p = t) := fun c h =>
    hcls c fun ho => (hlo1 ho).trans h
  have hdist : ∀ a b, a < b → b < a + p → a % p ≠ b % p := fun a b h1 h2 => by
    have := mod_ne_of_lt (t := 0) h1 h2
    simpa using this
  rcases hK with hK | ⟨hK, hnb⟩
  · have hK' : lo + 2 ≤ (P - 1) / 2 := by
      cases o <;> simp only [hlo, Bool.false_eq_true, ↓reduceIte] at hK ⊢ <;> omega
    by_cases h0 : lo % p = t
    · have h1 : (lo + 1) % p ≠ t := by
        rw [← h0]; exact (hdist lo (lo + 1) (by omega) (by omega)).symm
      have h2 : (lo + 2) % p ≠ t := by
        rw [← h0]; exact (hdist lo (lo + 2) (by omega) (by omega)).symm
      exact ⟨lo + 1, lo + 2, hv _ (by omega) (by omega), fun h => h1 ((hcl _ (by omega)).mp h),
        hv _ (by omega) (by omega), fun h => h2 ((hcl _ (by omega)).mp h),
        hdist _ _ (by omega) (by omega)⟩
    · by_cases h1 : (lo + 1) % p = t
      · have h2 : (lo + 2) % p ≠ t := by
          rw [← h1]; exact (hdist (lo + 1) (lo + 2) (by omega) (by omega)).symm
        exact ⟨lo, lo + 2, hv _ le_rfl (by omega), fun h => h0 ((hcl _ le_rfl).mp h),
          hv _ (by omega) (by omega), fun h => h2 ((hcl _ (by omega)).mp h),
          hdist _ _ (by omega) (by omega)⟩
      · exact ⟨lo, lo + 1, hv _ le_rfl (by omega), fun h => h0 ((hcl _ le_rfl).mp h),
          hv _ (by omega) (by omega), fun h => h1 ((hcl _ (by omega)).mp h),
          hdist _ _ (by omega) (by omega)⟩
  · have hK' : lo + 1 ≤ (P - 1) / 2 := by
      cases o <;> simp only [hlo, Bool.false_eq_true, ↓reduceIte, add_zero] at hK ⊢ <;> omega
    exact ⟨lo, lo + 1, hv _ le_rfl (by omega), hnb _ (mem_valIdx.mpr (hv _ le_rfl (by omega))),
      hv _ (by omega) hK', hnb _ (mem_valIdx.mpr (hv _ (by omega) hK')),
      hdist _ _ (by omega) (by omega)⟩

end Classes

end AutoMath.OpenDiscovery.AllOdd
