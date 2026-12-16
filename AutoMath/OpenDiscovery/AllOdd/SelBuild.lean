import AutoMath.OpenDiscovery.AllOdd.Persist

/-!
# Constructing the selection of `INTRO(P)` (`SelSpec`) unconditionally

`GSelect.lean` proves Theorem 3 (`exists_introP_of_spec`) from a selection `SelSpec`. This file
constructs such a selection explicitly, for every odd prime power `P = p ^ e ∉ {3, 5, 7, 9}` with
`p ∤ m`, from

* **H1** a free anchor pair `u`, `u₂ = fold m (2u)`,
* **H2** a free spare `v ∉ {u, u₂}` carrying an M-block with the `v`-budget
  `g ≤ K + 1 - |Sf|`, `g ≤ K - |Sb|`,
* a reserved set `R` of at most two lifts, none divisible by `p`, at most one of them a lift
  of `u₂` (the anchor pair `(u', fold (P m) (2u'))` of Lemma P).

The construction (all `g = (N + 1) / 2` blocks are fixed by row `u₂`):

* `g₊ = ⌈M₊(u) / 2⌉` blocks of scaling `m - 2u`, where `M₊(u)` is the number of `p`-divisible
  forward lifts of `u` (Lemma L3, row `u`);
* row `u`: the `2 g₊` forward and `2 (g - g₊)` backward slots are filled injectively, covering
  the `p`-divisible lifts, avoiding `R`;
* row `u₂`: in each orientation the `g` plain slots cover the `p`-divisible lifts and each block
  fixed in that orientation gets two candidates from two distinct non-mandatory classes
  modulo `p` (Lemma L4/L4′: the classes have `≥ (N - 1) / 2` members, the fixed blocks of one
  orientation number `≤ ⌈g / 2⌉`);
* row `v`: `g` slots per orientation outside the M-block, covering the `p`-divisible lifts;
* units: for each reduced sum `κ`, the `g` major and `g - 1` minor mandatory parameters are
  enumerated, and the extra has two candidates in distinct classes (`exists_ex`).

## Main results

* `exists_triple_fill` — the abstract fill with two class pools.
* `exists_selSpec` — **the selection exists** (no `E`-certificate is needed for `P ≥ 11`).
* `introP_unconditional` — Theorem 3 without selection hypotheses, with the lift accounting.
* `introP_invP` — Lemma P without selection hypotheses: `InvP m` gives `InvP (P m)`.
-/

namespace AutoMath.OpenDiscovery.AllOdd

open Finset AutoMath.OpenDiscovery.SquareFree

/-! ### Abstract fills -/

section AbstractFill

/-- **Fill with two class pools.** Given pairwise disjoint pools `M` (mandatory), `A₁`, `A₂`,
`A₃`, with every element of `A₁` and every element of `A₂` in distinct classes modulo `p`,
the fixed blocks `FB` get injective candidates `a₂ ∈ A₁`, `b₂ ∈ A₂`, and the plain slots `PS`
get an injective filling covering `M`, avoiding all candidates. -/
theorem exists_triple_fill {PS FB M A₁ A₂ A₃ : Finset ℕ} {p : ℕ}
    (h12 : Disjoint A₁ A₂) (h13 : Disjoint A₁ A₃) (h23 : Disjoint A₂ A₃)
    (hM1 : Disjoint M A₁) (hM2 : Disjoint M A₂) (hM3 : Disjoint M A₃)
    (hMPS : M.card ≤ PS.card) (hF1 : FB.card ≤ A₁.card) (hF2 : FB.card ≤ A₂.card)
    (hPS : PS.card + 2 * FB.card ≤ M.card + A₁.card + A₂.card + A₃.card)
    (hcls : ∀ a ∈ A₁, ∀ b ∈ A₂, a % p ≠ b % p) :
    ∃ f₂ a₂ b₂ : ℕ → ℕ,
      (∀ j ∈ PS, f₂ j ∈ M ∪ A₁ ∪ A₂ ∪ A₃) ∧ Set.InjOn f₂ PS ∧
      (∀ c ∈ M, ∃ j ∈ PS, f₂ j = c) ∧
      (∀ i ∈ FB, a₂ i ∈ A₁) ∧ Set.InjOn a₂ FB ∧
      (∀ i ∈ FB, b₂ i ∈ A₂) ∧ Set.InjOn b₂ FB ∧
      (∀ i ∈ FB, ∀ j ∈ PS, a₂ i ≠ f₂ j) ∧ (∀ i ∈ FB, ∀ j ∈ PS, b₂ i ≠ f₂ j) ∧
      (∀ i ∈ FB, ∀ i' ∈ FB, a₂ i ≠ b₂ i') ∧ (∀ i ∈ FB, a₂ i % p ≠ b₂ i % p) := by
  classical
  obtain ⟨a₂, ha₂A, ha₂I, -⟩ := exists_fill (S := FB) (A := A₁) (M := ∅) (empty_subset _)
    (by simp) hF1
  obtain ⟨b₂, hb₂A, hb₂I, -⟩ := exists_fill (S := FB) (A := A₂) (M := ∅) (empty_subset _)
    (by simp) hF2
  set I₁ := FB.image a₂ with hI₁
  set I₂ := FB.image b₂ with hI₂
  set X := M ∪ (A₁ \ I₁) ∪ (A₂ \ I₂) ∪ A₃ with hX
  have hc1 : A₁.card - FB.card ≤ (A₁ \ I₁).card :=
    (Nat.sub_le_sub_left card_image_le _).trans (le_card_sdiff _ _)
  have hc2 : A₂.card - FB.card ≤ (A₂ \ I₂).card :=
    (Nat.sub_le_sub_left card_image_le _).trans (le_card_sdiff _ _)
  have hd1 : Disjoint M (A₁ \ I₁) := disjoint_of_subset_right sdiff_subset hM1
  have hd2 : Disjoint (M ∪ (A₁ \ I₁)) (A₂ \ I₂) :=
    disjoint_union_left.mpr ⟨disjoint_of_subset_right sdiff_subset hM2,
      disjoint_of_subset_left sdiff_subset (disjoint_of_subset_right sdiff_subset h12)⟩
  have hd3 : Disjoint (M ∪ (A₁ \ I₁) ∪ (A₂ \ I₂)) A₃ :=
    disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hM3,
      disjoint_of_subset_left sdiff_subset h13⟩, disjoint_of_subset_left sdiff_subset h23⟩
  have hXc : M.card + (A₁ \ I₁).card + (A₂ \ I₂).card + A₃.card = X.card := by
    rw [hX, card_union_of_disjoint hd3, card_union_of_disjoint hd2, card_union_of_disjoint hd1]
  obtain ⟨f₂, hf₂A, hf₂I, hf₂C⟩ := exists_fill (S := PS) (A := X) (M := M)
    (fun c hc => by rw [hX]; exact mem_union_left _ (mem_union_left _ (mem_union_left _ hc)))
    hMPS (by omega)
  have hXI₁ : ∀ x ∈ X, x ∉ I₁ := by
    intro x hx hxI
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hxI
    have hA := ha₂A i hi
    rcases mem_union.mp hx with hx | hx
    · rcases mem_union.mp hx with hx | hx
      · rcases mem_union.mp hx with hx | hx
        · exact disjoint_left.mp hM1 hx hA
        · exact (mem_sdiff.mp hx).2 hxI
      · exact disjoint_left.mp h12 hA (mem_sdiff.mp hx).1
    · exact disjoint_left.mp h13 hA hx
  have hXI₂ : ∀ x ∈ X, x ∉ I₂ := by
    intro x hx hxI
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hxI
    have hA := hb₂A i hi
    rcases mem_union.mp hx with hx | hx
    · rcases mem_union.mp hx with hx | hx
      · rcases mem_union.mp hx with hx | hx
        · exact disjoint_left.mp hM2 hx hA
        · exact disjoint_left.mp h12 (mem_sdiff.mp hx).1 hA
      · exact (mem_sdiff.mp hx).2 hxI
    · exact disjoint_left.mp h23 hA hx
  have hXs : X ⊆ M ∪ A₁ ∪ A₂ ∪ A₃ :=
    union_subset_union (union_subset_union (union_subset_union subset_rfl sdiff_subset)
      sdiff_subset) subset_rfl
  refine ⟨f₂, a₂, b₂, fun j hj => hXs (hf₂A j hj), hf₂I, hf₂C, ha₂A, ha₂I, hb₂A, hb₂I,
    fun i hi j hj h => hXI₁ _ (hf₂A j hj) (h ▸ mem_image_of_mem a₂ hi),
    fun i hi j hj h => hXI₂ _ (hf₂A j hj) (h ▸ mem_image_of_mem b₂ hi),
    fun i hi i' hi' h => disjoint_left.mp h12 (ha₂A i hi) (h ▸ hb₂A i' hi'),
    fun i hi => hcls _ (ha₂A i hi) _ (hb₂A i hi)⟩

end AbstractFill

/-! ### Mandatory parameters, reserved hits and classes of a row -/

section RowPools

variable {m p N y : ℕ}

/-- The mandatory (`p`-divisible) parameters of row `y` in orientation `o`. -/
def mandC (m P p y : ℕ) (o : Bool) : Finset ℕ :=
  (valIdx P o).filter (fun c => p ∣ liftO m y o c)

/-- The parameters of row `y` in orientation `o` whose lift is reserved. -/
def hitC (m P y : ℕ) (R : Finset ℕ) (o : Bool) : Finset ℕ :=
  (valIdx P o).filter (fun c => liftO m y o c ∈ R)

/-- The available non-mandatory parameters of row `y` in orientation `o`. -/
def availC (m P p y : ℕ) (R : Finset ℕ) (o : Bool) : Finset ℕ :=
  (valIdx P o).filter (fun c => ¬ p ∣ liftO m y o c ∧ liftO m y o c ∉ R)

theorem mandC_eq_bad {P : ℕ} (o : Bool) :
    mandC m P p y o = (valIdx P o).filter (badO m p y o) :=
  filter_congr fun _ _ => badO_self.symm

theorem liftO_injOn (hm : Odd m) (hy1 : 1 ≤ y) (hyk : y ≤ (m - 1) / 2) {P : ℕ} (o : Bool) :
    Set.InjOn (liftO m y o) (valIdx P o : Set ℕ) := fun _ hc _ hc' h =>
  (liftO_inj hm hy1 hyk hy1 hyk (mem_valIdx.mp (mem_coe.mp hc)).2
    (mem_valIdx.mp (mem_coe.mp hc')).2 h).2.2

theorem card_hitC_le (hm : Odd m) (hy1 : 1 ≤ y) (hyk : y ≤ (m - 1) / 2) {P : ℕ}
    (R : Finset ℕ) (o : Bool) : (hitC m P y R o).card ≤ R.card :=
  card_le_card_of_injOn (liftO m y o) (fun _ hc => (mem_filter.mp (mem_coe.mp hc)).2)
    ((liftO_injOn hm hy1 hyk o).mono fun _ hc => (mem_filter.mp (mem_coe.mp hc)).1)

theorem card_hitC_le_one (hm : Odd m) (hy1 : 1 ≤ y) (hyk : y ≤ (m - 1) / 2) {P : ℕ}
    {R : Finset ℕ} (hR1 : ∀ z ∈ R, ∀ z' ∈ R, z ∈ lifts m P y → z' ∈ lifts m P y → z = z')
    (o : Bool) : (hitC m P y R o).card ≤ 1 := by
  refine card_le_one.mpr fun c hc c' hc' => ?_
  obtain ⟨hcv, hcR⟩ := mem_filter.mp hc
  obtain ⟨hcv', hcR'⟩ := mem_filter.mp hc'
  exact liftO_injOn hm hy1 hyk o hcv hcv' (hR1 _ hcR _ hcR'
    (liftO_mem_lifts (mem_valIdx.mp hcv)) (liftO_mem_lifts (mem_valIdx.mp hcv')))

/-- Every valid parameter is mandatory, reserved or available. -/
theorem card_valIdx_le (P : ℕ) (R : Finset ℕ) (o : Bool) :
    (valIdx P o).card ≤ (mandC m P p y o).card + (availC m P p y R o).card +
      (hitC m P y R o).card := by
  classical
  have hsub : valIdx P o ⊆ mandC m P p y o ∪ availC m P p y R o ∪ hitC m P y R o := by
    intro c hc
    by_cases h1 : p ∣ liftO m y o c
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hc, h1⟩))
    by_cases h2 : liftO m y o c ∈ R
    · exact mem_union_right _ (mem_filter.mpr ⟨hc, h2⟩)
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hc, h1, h2⟩))
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))

/-- The mandatory parameters of a row form one class modulo `p`. -/
theorem exists_mand_class (hp : p.Prime) (hpm : ¬ p ∣ m) (hyk : y ≤ m) {P : ℕ} (o : Bool) :
    ∃ t < p, ∀ c ∈ valIdx P o, (p ∣ liftO m y o c ↔ c % p = t) := by
  obtain ⟨t, ht, h⟩ := exists_bad_class hp hpm hyk o
  exact ⟨t, ht, fun c hc => badO_self.symm.trans (h c (mem_valIdx.mp hc).2)⟩

/-- The mandatory parameters of a row number `N` in total, `(N ± 1) / 2` per orientation. -/
theorem card_mandC (hp : p.Prime) (hp2 : p ≠ 2) (hN : Odd N) (hpm : ¬ p ∣ m) (hyk : y ≤ m) :
    (mandC m (p * N) p y true).card + (mandC m (p * N) p y false).card = N ∧
      ((mandC m (p * N) p y true).card = (N + 1) / 2 ∨
        (mandC m (p * N) p y true).card = (N - 1) / 2) := by
  rw [mandC_eq_bad, mandC_eq_bad]
  exact card_bad hp hp2 hN hpm hyk

theorem card_mandC_le (hp : p.Prime) (hp2 : p ≠ 2) (hN : Odd N) (hpm : ¬ p ∣ m) (hyk : y ≤ m)
    (o : Bool) : (mandC m (p * N) p y o).card ≤ (N + 1) / 2 := by
  obtain ⟨h1, h2⟩ := card_mandC (y := y) hp hp2 hN hpm hyk
  obtain ⟨t, rfl⟩ := hN
  cases o <;> omega

/-- `|valIdx P o| ≥ K`. -/
theorem card_valIdx_ge (P : ℕ) (o : Bool) : (P - 1) / 2 ≤ (valIdx P o).card := by
  rw [card_valIdx]
  split_ifs <;> omega

/-- **Two pool classes.** For `p = 3`, or `p ≥ 5` avoiding a class set `H` with `|H| ≤ 1`,
there are two distinct non-mandatory classes. -/
theorem exists_two_classes (hp3 : 3 ≤ p) (t₀ : ℕ) {H : Finset ℕ} (hH : H.card ≤ 1) :
    ∃ t₁ t₂, t₁ < p ∧ t₂ < p ∧ t₁ ≠ t₂ ∧ t₁ ≠ t₀ ∧ t₂ ≠ t₀ ∧
      (5 ≤ p → t₁ ∉ H ∧ t₂ ∉ H) := by
  classical
  set S : Finset ℕ := if 5 ≤ p then H else ∅ with hS
  have hSc : S.card ≤ if 5 ≤ p then 1 else 0 := by
    rw [hS]; split_ifs
    · exact hH
    · simp
  set X := range p \ insert t₀ S with hX
  have hXc : 1 < X.card := by
    have h1 : (range p).card - (insert t₀ S).card ≤ X.card := le_card_sdiff _ _
    have h2 := card_insert_le t₀ S
    rw [card_range] at h1
    split_ifs at hSc with h5 <;> omega
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hXc
  obtain ⟨har, han⟩ := mem_sdiff.mp ha
  obtain ⟨hbr, hbn⟩ := mem_sdiff.mp hb
  have hSH : 5 ≤ p → S = H := fun h5 => by rw [hS]; simp [h5]
  refine ⟨a, b, mem_range.mp har, mem_range.mp hbr, hab, fun h => han (h ▸ mem_insert_self _ _),
    fun h => hbn (h ▸ mem_insert_self _ _), fun h5 => ⟨fun h => han ?_, fun h => hbn ?_⟩⟩
  · rw [hSH h5]; exact mem_insert_of_mem h
  · rw [hSH h5]; exact mem_insert_of_mem h

end RowPools

/-! ### Row `u₂`: plain slots and the two fix candidates (L4, L4′) -/

section RowU2

variable {m p N y : ℕ}

theorem mem_availC {P : ℕ} {R : Finset ℕ} {o : Bool} {c : ℕ} :
    c ∈ availC m P p y R o ↔ c ∈ valIdx P o ∧ ¬ p ∣ liftO m y o c ∧ liftO m y o c ∉ R :=
  mem_filter

/-- The valid parameters of a non-mandatory class outside the reserved hits are available. -/
theorem class_sdiff_sub_avail {P t t₀ : ℕ} {R : Finset ℕ} {o : Bool}
    (h₀ : ∀ c ∈ valIdx P o, (p ∣ liftO m y o c ↔ c % p = t₀)) (ht : t ≠ t₀) :
    ((valIdx P o).filter (· % p = t)) \ hitC m P y R o ⊆
      (availC m P p y R o).filter (· % p = t) := by
  intro c hc
  obtain ⟨hc1, hc2⟩ := mem_sdiff.mp hc
  obtain ⟨hcv, hct⟩ := mem_filter.mp hc1
  refine mem_filter.mpr ⟨mem_availC.mpr ⟨hcv, fun h => ht (hct ▸ (h₀ c hcv).mp h), fun h =>
    hc2 (mem_filter.mpr ⟨hcv, h⟩)⟩, hct⟩

/-- The conclusion of the row-`u₂` selection in orientation `o`. -/
def U2Sel (m P p y : ℕ) (R : Finset ℕ) (o : Bool) (PS FB : Finset ℕ) : Prop :=
  ∃ f₂ a₂ b₂ : ℕ → ℕ,
    (∀ j ∈ PS, ValidC P o (f₂ j) ∧ liftO m y o (f₂ j) ∉ R) ∧ Set.InjOn f₂ PS ∧
    (∀ c, ValidC P o c → p ∣ liftO m y o c → ∃ j ∈ PS, f₂ j = c) ∧
    (∀ i ∈ FB, ValidC P o (a₂ i) ∧ liftO m y o (a₂ i) ∉ R) ∧ Set.InjOn a₂ FB ∧
    (∀ i ∈ FB, ValidC P o (b₂ i) ∧ liftO m y o (b₂ i) ∉ R) ∧ Set.InjOn b₂ FB ∧
    (∀ i ∈ FB, ∀ j ∈ PS, a₂ i ≠ f₂ j) ∧ (∀ i ∈ FB, ∀ j ∈ PS, b₂ i ≠ f₂ j) ∧
    (∀ i ∈ FB, ∀ i' ∈ FB, a₂ i ≠ b₂ i') ∧ (∀ i ∈ FB, a₂ i % p ≠ b₂ i % p)

/-- **Row `u₂` (L4/L4′).** In orientation `o`, the plain slots `PS` (`|PS| = g`) get an
injective filling covering the mandatory parameters, and each fixed block of `FB`
(`|FB| ≤ ⌈g / 2⌉`) gets two candidates in distinct classes modulo `p`; all values are valid,
pairwise distinct across the three roles, and avoid the reserved set `R` (at most one reserved
lift of the row). -/
theorem exists_u2_sel (hm : Odd m) (hp : p.Prime) (hp2 : p ≠ 2) (hN : Odd N)
    (hpm : ¬ p ∣ m) (hy1 : 1 ≤ y) (hyk : y ≤ (m - 1) / 2)
    (hNK : N + 4 ≤ (p * N - 1) / 2)
    (hcase : N = 1 ∨ (5 ≤ p ∧ 5 ≤ N) ∨ (p = 3 ∧ 9 ≤ N))
    {R : Finset ℕ} (hRp : ∀ z ∈ R, ¬ p ∣ z)
    (hR1 : ∀ z ∈ R, ∀ z' ∈ R, z ∈ lifts m (p * N) y → z' ∈ lifts m (p * N) y → z = z')
    (o : Bool) {PS FB : Finset ℕ} (hPS : PS.card = (N + 1) / 2)
    (hFB : FB.card ≤ ((N + 1) / 2 + 1) / 2) :
    U2Sel m (p * N) p y R o PS FB := by
  classical
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hpo : Odd p := odd_of_prime hp hp2
  set P := p * N with hPdef
  set M := mandC m P p y o with hM
  set Av := availC m P p y R o with hAv
  set Ht := hitC m P y R o with hHt
  have hHc : Ht.card ≤ 1 := card_hitC_le_one hm hy1 hyk hR1 o
  have hMc : M.card ≤ (N + 1) / 2 := card_mandC_le hp hp2 hN hpm (by omega) o
  have hV : (valIdx P o).card ≤ M.card + Av.card + Ht.card := card_valIdx_le P R o
  have hVg := card_valIdx_ge P o
  -- the general shape: pools inside `Av`
  have key : ∀ A₁ A₂ A₃ : Finset ℕ, A₁ ⊆ Av → A₂ ⊆ Av → A₃ ⊆ Av → Av ⊆ A₁ ∪ A₂ ∪ A₃ →
      Disjoint A₁ A₂ → Disjoint A₁ A₃ → Disjoint A₂ A₃ → FB.card ≤ A₁.card →
      FB.card ≤ A₂.card → (∀ a ∈ A₁, ∀ b ∈ A₂, a % p ≠ b % p) → U2Sel m P p y R o PS FB := by
    intro A₁ A₂ A₃ h1 h2 h3 hcov d12 d13 d23 hF1 hF2 hcls
    have hdM : ∀ A ⊆ Av, Disjoint M A := fun A hA => disjoint_left.mpr fun c hcM hcA =>
      (mem_availC.mp (hA hcA)).2.1 (mem_filter.mp hcM).2
    have hcard : Av.card ≤ A₁.card + A₂.card + A₃.card :=
      (card_le_card hcov).trans ((card_union_le _ _).trans
        (Nat.add_le_add_right (card_union_le _ _) _))
    obtain ⟨f₂, a₂, b₂, hf, hfI, hfC, ha, haI, hb, hbI, haf, hbf, hab, hcl⟩ :=
      exists_triple_fill (PS := PS) (FB := FB) (M := M) (p := p) d12 d13 d23 (hdM _ h1)
        (hdM _ h2) (hdM _ h3) (by omega) hF1 hF2 (by omega) hcls
    have hval : ∀ c ∈ M ∪ A₁ ∪ A₂ ∪ A₃, ValidC P o c ∧ liftO m y o c ∉ R := by
      intro c hc
      rcases mem_union.mp hc with hc | hc
      · rcases mem_union.mp hc with hc | hc
        · rcases mem_union.mp hc with hc | hc
          · obtain ⟨hcv, hcp⟩ := mem_filter.mp hc
            exact ⟨mem_valIdx.mp hcv, fun h => hRp _ h hcp⟩
          · obtain ⟨hcv, -, hcR⟩ := mem_availC.mp (h1 hc)
            exact ⟨mem_valIdx.mp hcv, hcR⟩
        · obtain ⟨hcv, -, hcR⟩ := mem_availC.mp (h2 hc)
          exact ⟨mem_valIdx.mp hcv, hcR⟩
      · obtain ⟨hcv, -, hcR⟩ := mem_availC.mp (h3 hc)
        exact ⟨mem_valIdx.mp hcv, hcR⟩
    have hsub : ∀ A ⊆ Av, A ⊆ M ∪ A₁ ∪ A₂ ∪ A₃ := fun A hA c hc => by
      rcases mem_union.mp (hcov (hA hc)) with h | h
      · rcases mem_union.mp h with h | h
        · exact mem_union_left _ (mem_union_left _ (mem_union_right _ h))
        · exact mem_union_left _ (mem_union_right _ h)
      · exact mem_union_right _ h
    exact ⟨f₂, a₂, b₂, fun j hj => hval _ (hf j hj), hfI,
      fun c hc hcp => hfC c (mem_filter.mpr ⟨mem_valIdx.mpr hc, hcp⟩),
      fun i hi => hval _ (hsub _ h1 (ha i hi)), haI,
      fun i hi => hval _ (hsub _ h2 (hb i hi)), hbI, haf, hbf, hab, hcl⟩
  rcases hcase with hN1 | hcase
  · -- `N = 1`: any two available parameters lie in distinct classes
    subst hN1
    have hP1 : P = p := by rw [hPdef, mul_one]
    have hAv2 : 1 < Av.card := by omega
    obtain ⟨x, hx, x', hx', hxx⟩ := one_lt_card.mp hAv2
    have hxv := (mem_valIdx.mp (mem_availC.mp hx).1).1
    have hxv' := (mem_valIdx.mp (mem_availC.mp hx').1).1
    refine key {x} {x'} (Av \ {x, x'}) (singleton_subset_iff.mpr hx)
      (singleton_subset_iff.mpr hx') sdiff_subset (fun c hc => ?_)
      (disjoint_singleton.mpr hxx) (disjoint_singleton_left.mpr (by simp))
      (disjoint_singleton_left.mpr (by simp)) (by rw [card_singleton]; omega)
      (by rw [card_singleton]; omega) (fun a ha b hb => ?_)
    · by_cases h1 : c = x
      · exact mem_union_left _ (mem_union_left _ (mem_singleton.mpr h1))
      by_cases h2 : c = x'
      · exact mem_union_left _ (mem_union_right _ (mem_singleton.mpr h2))
      exact mem_union_right _ (mem_sdiff.mpr ⟨hc, by simp [h1, h2]⟩)
    · rw [mem_singleton.mp ha, mem_singleton.mp hb, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
      exact hxx
  · -- `N ≥ 5`: two non-mandatory classes
    obtain ⟨t₀, -, h₀⟩ := exists_mand_class (m := m) (y := y) (P := P) hp hpm (by omega) o
    obtain ⟨t₁, t₂, ht₁, ht₂, h12, h10, h20, h5⟩ :=
      exists_two_classes hp3 t₀ (H := Ht.image (· % p)) (card_image_le.trans hHc)
    have hcls : ∀ t < p, t ≠ t₀ → (N - 1) / 2 ≤ (Av.filter (· % p = t)).card + Ht.card ∧
        (t ∉ Ht.image (· % p) → (N - 1) / 2 ≤ (Av.filter (· % p = t)).card) := by
      intro t ht ht0
      have hge : (N - 1) / 2 ≤ ((valIdx P o).filter (· % p = t)).card := card_class_ge hpo hN o ht
      have hsub : ((valIdx P o).filter (· % p = t)) \ Ht ⊆ Av.filter (· % p = t) :=
        class_sdiff_sub_avail h₀ ht0
      refine ⟨?_, fun hnot => ?_⟩
      · have := le_card_sdiff Ht ((valIdx P o).filter (· % p = t))
        have := card_le_card hsub
        omega
      · have hdis : ((valIdx P o).filter (· % p = t)) \ Ht = (valIdx P o).filter (· % p = t) :=
          sdiff_eq_self_of_disjoint (disjoint_left.mpr fun c hc hcH =>
            hnot (mem_image.mpr ⟨c, hcH, (mem_filter.mp hc).2⟩))
        rw [hdis] at hsub
        exact hge.trans (card_le_card hsub)
    obtain ⟨c11, c12⟩ := hcls t₁ ht₁ h10
    obtain ⟨c21, c22⟩ := hcls t₂ ht₂ h20
    have hF1 : FB.card ≤ (Av.filter (· % p = t₁)).card := by
      rcases hcase with ⟨hp5, hN5⟩ | ⟨rfl, hN9⟩
      · have := c12 (h5 hp5).1
        obtain ⟨s, rfl⟩ := hN
        omega
      · obtain ⟨s, rfl⟩ := hN
        omega
    have hF2 : FB.card ≤ (Av.filter (· % p = t₂)).card := by
      rcases hcase with ⟨hp5, hN5⟩ | ⟨rfl, hN9⟩
      · have := c22 (h5 hp5).2
        obtain ⟨s, rfl⟩ := hN
        omega
      · obtain ⟨s, rfl⟩ := hN
        omega
    refine key (Av.filter (· % p = t₁)) (Av.filter (· % p = t₂))
      (Av.filter (fun c => c % p ≠ t₁ ∧ c % p ≠ t₂)) (filter_subset _ _) (filter_subset _ _)
      (filter_subset _ _) (fun c hc => ?_) ?_ ?_ ?_ hF1 hF2 ?_
    · by_cases h1 : c % p = t₁
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hc, h1⟩))
      by_cases h2 : c % p = t₂
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hc, h2⟩))
      exact mem_union_right _ (mem_filter.mpr ⟨hc, h1, h2⟩)
    · exact disjoint_filter.mpr fun c _ h1 h2 => h12 (h1.symm.trans h2)
    · exact disjoint_filter.mpr fun c _ h1 h2 => h2.1 h1
    · exact disjoint_filter.mpr fun c _ h1 h2 => h2.2 h1
    · intro a ha b hb
      rw [(mem_filter.mp ha).2, (mem_filter.mp hb).2]
      exact h12

end RowU2

/-! ### Units: major and minor mandatory parameters and the extra candidates -/

section Units

variable {m p N : ℕ}

/-- The selection data of a unit of reduced sum `κ`. -/
def UnitSel (m P p g κ : ℕ) (om : Bool) (mj mn : ℕ → ℕ) (xa xb : ℕ) : Prop :=
  (∀ i < g, ValidC P om (mj i) ∧ badO m p κ om (mj i)) ∧
  (∀ i i', i < g → i' < g → mj i = mj i' → i = i') ∧
  (∀ c, ValidC P om c → badO m p κ om c → ∃ i < g, mj i = c) ∧
  (∀ i < g - 1, ValidC P (!om) (mn i) ∧ badO m p κ (!om) (mn i)) ∧
  (∀ i i', i < g - 1 → i' < g - 1 → mn i = mn i' → i = i') ∧
  (∀ c, ValidC P (!om) c → badO m p κ (!om) c → ∃ i < g - 1, mn i = c) ∧
  (ValidC P (!om) xa ∧ ¬ badO m p κ (!om) xa) ∧ (ValidC P (!om) xb ∧ ¬ badO m p κ (!om) xb) ∧
  xa % p ≠ xb % p

/-- An enumeration of a finite set of exactly `n` parameters. -/
theorem exists_enum {B : Finset ℕ} {n : ℕ} (hB : B.card = n) :
    ∃ f : ℕ → ℕ, (∀ i < n, f i ∈ B) ∧ (∀ i i', i < n → i' < n → f i = f i' → i = i') ∧
      ∀ c ∈ B, ∃ i < n, f i = c := by
  obtain ⟨f, hf, hfI, hfC⟩ := exists_fill (S := range n) (A := B) (M := B) subset_rfl
    (by rw [card_range, hB]) (by rw [card_range, hB])
  refine ⟨f, fun i hi => hf i (mem_range.mpr hi), fun i i' hi hi' h =>
    hfI (mem_coe.mpr (mem_range.mpr hi)) (mem_coe.mpr (mem_range.mpr hi')) h,
    fun c hc => ?_⟩
  obtain ⟨i, hi, rfl⟩ := hfC c hc
  exact ⟨i, mem_range.mp hi, rfl⟩

/-- **Units.** For every reduced sum `κ ≤ m` there are a major orientation with exactly `g`
mandatory parameters, enumerations of the `g` major and `g - 1` minor mandatory parameters, and
two non-mandatory minor parameters in distinct classes modulo `p`. -/
theorem exists_unitSel (hp : p.Prime) (hp2 : p ≠ 2) (hN : Odd N) (hpm : ¬ p ∣ m)
    (hK : 3 ≤ (p * N - 1) / 2) (κ : ℕ) :
    ∃ (om : Bool) (mj mn : ℕ → ℕ) (xa xb : ℕ),
      κ ≤ m → UnitSel m (p * N) p ((N + 1) / 2) κ om mj mn xa xb := by
  by_cases hκ : κ ≤ m
  swap
  · exact ⟨true, id, id, 0, 0, fun h => absurd h hκ⟩
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have build : ∀ om : Bool,
      ((valIdx (p * N) om).filter (badO m p κ om)).card = (N + 1) / 2 →
      ((valIdx (p * N) (!om)).filter (badO m p κ (!om))).card = (N + 1) / 2 - 1 →
      ∃ (mj mn : ℕ → ℕ) (xa xb : ℕ), UnitSel m (p * N) p ((N + 1) / 2) κ om mj mn xa xb := by
    intro om h1 h2
    obtain ⟨mj, hmj, hmjI, hmjC⟩ := exists_enum h1
    obtain ⟨mn, hmn, hmnI, hmnC⟩ := exists_enum h2
    obtain ⟨t, -, ht⟩ := exists_bad_class hp hpm hκ (!om)
    obtain ⟨xa, xb, hxa, hxa', hxb, hxb', hx⟩ := exists_ex (P := p * N) hp3 ht
      (Or.inl (by cases om <;> simp <;> omega))
    refine ⟨mj, mn, xa, xb, fun i hi => ?_, hmjI, fun c hc hb => hmjC c
      (mem_filter.mpr ⟨mem_valIdx.mpr hc, hb⟩), fun i hi => ?_, hmnI, fun c hc hb => hmnC c
      (mem_filter.mpr ⟨mem_valIdx.mpr hc, hb⟩), ⟨hxa, hxa'⟩, ⟨hxb, hxb'⟩, hx⟩
    · obtain ⟨h1, h2⟩ := mem_filter.mp (hmj i hi)
      exact ⟨mem_valIdx.mp h1, h2⟩
    · obtain ⟨h1, h2⟩ := mem_filter.mp (hmn i hi)
      exact ⟨mem_valIdx.mp h1, h2⟩
  obtain ⟨hsum, hF⟩ := card_bad (N := N) hp hp2 hN hpm hκ
  obtain ⟨s, rfl⟩ := hN
  by_cases hF1 : ((valIdx (p * (2 * s + 1)) true).filter (badO m p κ true)).card =
      (2 * s + 1 + 1) / 2
  · obtain ⟨mj, mn, xa, xb, h⟩ := build true hF1 (by rw [Bool.not_true]; omega)
    exact ⟨true, mj, mn, xa, xb, fun _ => h⟩
  · obtain ⟨mj, mn, xa, xb, h⟩ := build false (by omega) (by rw [Bool.not_false]; omega)
    exact ⟨false, mj, mn, xa, xb, fun _ => h⟩

end Units

/-! ### Auxiliary facts: the last orientation, `κ ≤ k`, the cases of `N`, rows `u` and `v` -/

section Aux

/-- The orientation of the last point of the conjugated walk: the residue is `λ`. -/
theorem oriAt_last {k : ℕ} (hk : 1 ≤ k) {lam : ℕ} (hlam : lam < 2 * k + 1) :
    oriAt k lam (2 * k) = decide (lam ≤ k) := by
  rw [oriAt, res, mv_last hk, Int.cast_one, mul_one, ZMod.val_natCast, Nat.mod_eq_of_lt hlam]

/-- The two scalings `m - 2u` and `2u` give opposite orientations at the last point. -/
theorem oriAt_last_ne {k u : ℕ} (hk : 1 ≤ k) (hu1 : 1 ≤ u) (huk : u ≤ k) :
    oriAt k (2 * k + 1 - 2 * u) (2 * k) ≠ oriAt k (2 * u) (2 * k) := by
  rw [oriAt_last hk (by omega), oriAt_last hk (by omega)]
  by_cases h : 2 * u ≤ k
  · rw [decide_eq_false (by omega), decide_eq_true h]; decide
  · rw [decide_eq_true (by omega), decide_eq_false h]; decide

/-- The reduced step sum of a good block of `T_m` is at most `(m - 1) / 2`. -/
theorem kappa_le {m : ℕ} {B : Block m} (hB : B.Good) : kappa B ≤ (m - 1) / 2 := by
  unfold kappa
  refine Nat.div_le_of_le_mul ?_
  have h := Finset.sum_le_card_nsmul (univ : Finset (ZMod B.d)) B.step ((m - 1) / 2)
    (fun r _ => (step_le hB r).2)
  rw [card_univ, ZMod.card, smul_eq_mul] at h
  exact h

/-- The cases of `N = p ^ (e - 1)` for `P = p ^ e ∉ {3, 9}`. -/
theorem N_cases {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (h3 : p ^ e ≠ 3) (h9 : p ^ e ≠ 9) :
    p ^ (e - 1) = 1 ∨ (5 ≤ p ∧ 5 ≤ p ^ (e - 1)) ∨ (p = 3 ∧ 9 ≤ p ^ (e - 1)) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  rcases Nat.lt_or_ge e 2 with he | he
  · left; rw [show e - 1 = 0 by omega, pow_zero]
  right
  have hNp : p ≤ p ^ (e - 1) :=
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (e - 1) := Nat.pow_le_pow_right hp.pos (by omega)
  rcases Nat.lt_or_ge p 5 with hp5 | hp5
  · right
    have hp3' : p = 3 := by
      rcases (show p = 3 ∨ p = 4 by omega) with h | h
      · exact h
      · exact absurd (h ▸ hp) (by decide)
    subst hp3'
    refine ⟨rfl, ?_⟩
    rcases Nat.lt_or_ge e 3 with he3 | he3
    · obtain rfl : e = 2 := by omega
      exact absurd rfl h9
    · calc 9 = 3 ^ 2 := rfl
        _ ≤ 3 ^ (e - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  · exact Or.inl ⟨hp5, hp5.trans hNp⟩

/-- **Row `u` / row `v` fill.** In orientation `o`, `n` slots get an injective filling by valid
parameters avoiding the excluded set `X` and covering every valid non-excluded parameter with
`p`-divisible lift, provided the mandatory ones fit (`≤ n`) and `n + |X'| ≤ |valIdx|`, where `X'`
are the excluded valid parameters. -/
theorem exists_row_fill {m P p y : ℕ} (o : Bool) (Ex : ℕ → Prop) [DecidablePred Ex] {n : ℕ}
    (hM : ((valIdx P o).filter (fun c => ¬ Ex c ∧ p ∣ liftO m y o c)).card ≤ n)
    (hn : n + ((valIdx P o).filter Ex).card ≤ (valIdx P o).card) :
    ∃ f : ℕ → ℕ, (∀ j < n, ValidC P o (f j) ∧ ¬ Ex (f j)) ∧
      (∀ j j', j < n → j' < n → f j = f j' → j = j') ∧
      ∀ c, ValidC P o c → ¬ Ex c → p ∣ liftO m y o c → ∃ j < n, f j = c := by
  classical
  set A := (valIdx P o).filter (fun c => ¬ Ex c) with hA
  have hAc : (valIdx P o).card = A.card + ((valIdx P o).filter Ex).card := by
    rw [hA, add_comm, card_filter_add_card_filter_not]
  obtain ⟨f, hf, hfI, hfC⟩ := exists_fill (S := range n) (A := A)
    (M := (valIdx P o).filter (fun c => ¬ Ex c ∧ p ∣ liftO m y o c))
    (fun c hc => by
      obtain ⟨h1, h2, -⟩ := mem_filter.mp hc
      exact mem_filter.mpr ⟨h1, h2⟩) (by rw [card_range]; exact hM) (by rw [card_range]; omega)
  refine ⟨f, fun j hj => ?_, fun j j' hj hj' h => hfI (mem_coe.mpr (mem_range.mpr hj))
    (mem_coe.mpr (mem_range.mpr hj')) h, fun c hc hE hp => ?_⟩
  · obtain ⟨h1, h2⟩ := mem_filter.mp (hf j (mem_range.mpr hj))
    exact ⟨mem_valIdx.mp h1, h2⟩
  · obtain ⟨j, hj, rfl⟩ := hfC c (mem_filter.mpr ⟨mem_valIdx.mpr hc, hE, hp⟩)
    exact ⟨j, mem_range.mp hj, rfl⟩

end Aux

/-! ### Assembling the selection -/

namespace SelData

theorem PS_of_none (S : SelData) (h : ∀ i, S.fixer i = none) (k : ℕ) (o : Bool) :
    S.PS k o = range S.g := by
  unfold SelData.PS
  rw [filter_false_of_mem (fun i _ hi => hi.2 (h i)), image_empty, union_empty]

theorem FB_of_none (S : SelData) (h : ∀ i, S.fixer i = none) (k : ℕ) (o : Bool) :
    S.FB k o = (range S.g).filter (fun i => S.od k i = o) :=
  filter_congr fun i _ => by simp [h i]

end SelData

section Build

/-- The reduced sum attached to a row: `κ` of its block if used, the row itself otherwise. -/
noncomputable def kapOf {m : ℕ} {Hol : ℕ → Prop} (D : PDecomp m Hol) (y : ℕ) : ℕ :=
  by classical exact if h : D.Uses y then kappa (D.blk (Classical.choose h)) else y

theorem kapOf_used {m : ℕ} {Hol : ℕ → Prop} (D : PDecomp m Hol) (i : D.ι) (r : ZMod (D.blk i).d) :
    kapOf D ((D.blk i).step r) = kappa (D.blk i) := by
  have h : D.Uses ((D.blk i).step r) := ⟨i, r, rfl⟩
  unfold kapOf
  simp only [h, ↓reduceDIte]
  obtain ⟨r', hr'⟩ := Classical.choose_spec h
  rw [D.disj _ _ _ _ hr']

theorem kapOf_unused {m : ℕ} {Hol : ℕ → Prop} (D : PDecomp m Hol) {y : ℕ} (h : ¬ D.Uses y) :
    kapOf D y = y := by
  unfold kapOf
  simp only [h, ↓reduceDIte]

theorem kapOf_le {m : ℕ} {Hol : ℕ → Prop} (D : PDecomp m Hol) {y : ℕ} (hy : y ≤ (m - 1) / 2) :
    kapOf D y ≤ (m - 1) / 2 := by
  by_cases h : D.Uses y
  · obtain ⟨i, r, rfl⟩ := h
    rw [kapOf_used]
    exact kappa_le (D.good i)
  · rw [kapOf_unused D h]
    exact hy

/-- **The selection exists (H1, H2 with the `v`-budget, reserved anchor pair).** For every odd
prime power `P = p ^ e ∉ {3, 5, 7, 9}` with `p ∤ m`, a free anchor pair `u, u₂ = fold m (2u)`,
a free spare `v ∉ {u, u₂}` whose M-block leaves `g` lifts of `v` per orientation, and a reserved
set `R` of at most two lifts prime to `p`, at most one of them a lift of `u₂`, there is a
selection `SelSpec` with `g = (N + 1) / 2` blocks, anchor `u` and spare `v`. -/
theorem exists_selSpec {k p e : ℕ} {Hol : ℕ → Prop} (D : PDecomp (2 * k + 1) Hol)
    (hk : 2 ≤ k) (hp : p.Prime) (hp2 : p ≠ 2) (he : 1 ≤ e) (hpm : ¬ p ∣ 2 * k + 1)
    (h3 : p ^ e ≠ 3) (h5 : p ^ e ≠ 5) (h7 : p ^ e ≠ 7) (h9 : p ^ e ≠ 9)
    {u v : ℕ} (hu1 : 1 ≤ u) (huk : u ≤ k) (hucop : Nat.Coprime u (2 * k + 1))
    (huU : ¬ D.Uses u) (hu2U : ¬ D.Uses (fold (2 * k + 1) (2 * u)))
    (hv1 : 1 ≤ v) (hvk : v ≤ k) (hvU : ¬ D.Uses v) (hvu : v ≠ u)
    (hvu2 : v ≠ fold (2 * k + 1) (2 * u))
    {R Sf Sb : Finset ℕ} (hRc : R.card ≤ 2) (hRp : ∀ z ∈ R, ¬ p ∣ z)
    (hR2 : ∀ z ∈ R, ∀ z' ∈ R, z ∈ lifts (2 * k + 1) (p ^ e) (fold (2 * k + 1) (2 * u)) →
      z' ∈ lifts (2 * k + 1) (p ^ e) (fold (2 * k + 1) (2 * u)) → z = z')
    (hvf : (p ^ (e - 1) + 1) / 2 ≤ (p ^ e - 1) / 2 + 1 - Sf.card)
    (hvb : (p ^ (e - 1) + 1) / 2 ≤ (p ^ e - 1) / 2 - Sb.card) :
    ∃ S : SelData, SelSpec k p e D R Sf Sb S ∧ S.u = u ∧ S.v = v ∧
      S.g = (p ^ (e - 1) + 1) / 2 := by
  classical
  obtain ⟨N, hN⟩ : ∃ N, N = p ^ (e - 1) := ⟨_, rfl⟩
  rw [← hN] at hvf hvb ⊢
  have hPN : p ^ e = p * N := hN ▸ pow_eq_mul_pow_pred he
  have hNo : Odd N := hN ▸ (odd_of_prime hp hp2).pow
  have hNK : N + 4 ≤ (p ^ e - 1) / 2 := hN ▸ L3_K_ge hp hp2 he h3 h5 h7 h9
  have hcase := N_cases hp hp2 h3 h9
  rw [← hN] at hcase
  have hm : Odd (2 * k + 1) := ⟨k, rfl⟩
  have hmk : (2 * k + 1 - 1) / 2 = k := by omega
  obtain ⟨hne, h21, h2k, -⟩ := anchor hk hu1 huk hucop
  set u₂ := fold (2 * k + 1) (2 * u) with hu₂
  set g := (N + 1) / 2 with hg
  have hg1 : 1 ≤ g := by obtain ⟨t, rfl⟩ := hNo; omega
  have hgN : g ≤ N := by obtain ⟨t, rfl⟩ := hNo; omega
  -- the number of blocks of scaling `m - 2u` (Lemma L3, row `u`)
  have hMu := card_mandC (m := 2 * k + 1) (y := u) hp hp2 hNo hpm (by omega)
  rw [← hPN] at hMu
  set gP := ((mandC (2 * k + 1) (p ^ e) p u true).card + 1) / 2 with hgP
  have hgPg : gP ≤ (g + 1) / 2 ∧ g - gP ≤ (g + 1) / 2 ∧ gP ≤ g ∧
      (mandC (2 * k + 1) (p ^ e) p u true).card ≤ 2 * gP ∧
      (mandC (2 * k + 1) (p ^ e) p u false).card ≤ 2 * (g - gP) := by
    obtain ⟨t, rfl⟩ := hNo
    omega
  -- row `u`
  have hfu : ∀ o : Bool, ∃ f : ℕ → ℕ,
      (∀ j < 2 * (if o then gP else g - gP), ValidC (p ^ e) o (f j) ∧
        ¬ liftO (2 * k + 1) u o (f j) ∈ R) ∧
      (∀ j j', j < 2 * (if o then gP else g - gP) → j' < 2 * (if o then gP else g - gP) →
        f j = f j' → j = j') ∧
      ∀ c, ValidC (p ^ e) o c → ¬ liftO (2 * k + 1) u o c ∈ R → p ∣ liftO (2 * k + 1) u o c →
        ∃ j < 2 * (if o then gP else g - gP), f j = c := by
    intro o
    refine exists_row_fill o (fun c => liftO (2 * k + 1) u o c ∈ R)
      ((card_le_card (t := mandC (2 * k + 1) (p ^ e) p u o) fun c hc => ?_).trans ?_) ?_
    · obtain ⟨h1, -, h2⟩ := mem_filter.mp hc
      exact mem_filter.mpr ⟨h1, h2⟩
    · cases o <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    · have h1 : ((valIdx (p ^ e) o).filter (fun c => liftO (2 * k + 1) u o c ∈ R)).card ≤ 2 :=
        (card_hitC_le hm hu1 (by omega) R o).trans hRc
      have h2 := card_valIdx_ge (p ^ e) o
      cases o <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  choose fu hfu using hfu
  -- row `v`
  have hfv : ∀ o : Bool, ∃ f : ℕ → ℕ,
      (∀ j < g, ValidC (p ^ e) o (f j) ∧ ¬ f j ∈ (if o then Sf else Sb)) ∧
      (∀ j j', j < g → j' < g → f j = f j' → j = j') ∧
      ∀ c, ValidC (p ^ e) o c → ¬ c ∈ (if o then Sf else Sb) → p ∣ liftO (2 * k + 1) v o c →
        ∃ j < g, f j = c := by
    intro o
    have hMv := card_mandC_le (m := 2 * k + 1) (y := v) hp hp2 hNo hpm (by omega) o
    rw [← hPN] at hMv
    refine exists_row_fill o (fun c => c ∈ (if o then Sf else Sb))
      ((card_le_card (t := mandC (2 * k + 1) (p ^ e) p v o) fun c hc => ?_).trans hMv) ?_
    · obtain ⟨h1, -, h2⟩ := mem_filter.mp hc
      exact mem_filter.mpr ⟨h1, h2⟩
    · have h1 : ((valIdx (p ^ e) o).filter (· ∈ (if o then Sf else Sb))).card ≤
          (if o then Sf else Sb).card := card_le_card (fun c hc => (mem_filter.mp hc).2)
      have h2 := card_valIdx (p ^ e) o
      cases o <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢ <;> omega
  choose fv hfv using hfv
  -- row `u₂`
  set FBs : Bool → Finset ℕ := fun o => (range g).filter
    (fun i => oriAt k (if i < gP then 2 * k + 1 - 2 * u else 2 * u) (2 * k) = o) with hFBs
  have hFBc : ∀ o, (FBs o).card ≤ (g + 1) / 2 := by
    intro o
    have hne' := oriAt_last_ne (k := k) (by omega) hu1 huk
    by_cases ho : oriAt k (2 * k + 1 - 2 * u) (2 * k) = o
    · refine (card_le_card fun i hi => ?_).trans ((card_range gP).le.trans hgPg.1)
      obtain ⟨-, hi⟩ := mem_filter.mp hi
      refine mem_range.mpr (by_contra fun h => ?_)
      simp only [h, ↓reduceIte] at hi
      exact hne' (ho.trans hi.symm)
    · refine (card_le_card fun i hi => ?_).trans ((Nat.card_Ico gP g).le.trans hgPg.2.1)
      obtain ⟨hi1, hi⟩ := mem_filter.mp hi
      refine mem_Ico.mpr ⟨by_contra fun h => ?_, mem_range.mp hi1⟩
      simp only [show i < gP by omega, ↓reduceIte] at hi
      exact ho hi
  have hR1 : ∀ z ∈ R, ∀ z' ∈ R, z ∈ lifts (2 * k + 1) (p * N) u₂ →
      z' ∈ lifts (2 * k + 1) (p * N) u₂ → z = z' := by rw [← hPN]; exact hR2
  have hf2 : ∀ o, U2Sel (2 * k + 1) (p ^ e) p u₂ R o (range g) (FBs o) := by
    intro o
    rw [hPN]
    exact exists_u2_sel hm hp hp2 hNo hpm h21 (by omega) (hPN ▸ hNK) hcase hRp hR1 o
      (card_range g) (hFBc o)
  unfold U2Sel at hf2
  choose f2 a2 b2 hf2 using hf2
  -- units
  have hunit : ∀ κ, ∃ (om : Bool) (mj mn : ℕ → ℕ) (xa xb : ℕ),
      κ ≤ 2 * k + 1 → UnitSel (2 * k + 1) (p ^ e) p g κ om mj mn xa xb := by
    intro κ
    rw [hPN]
    exact exists_unitSel hp hp2 hNo hpm (by rw [← hPN]; omega) κ
  choose omaj maj mnr exA exB hU using hunit
  have hkap : ∀ y, y ≤ k → kapOf D y ≤ 2 * k + 1 := fun y hy => by
    have := kapOf_le D (m := 2 * k + 1) (y := y) (by omega)
    omega
  set S : SelData := SelData.mk g gP u u₂ v (kapOf D) (kapOf D) (fun _ => 0) (fun _ => none) fu
    f2 a2 b2 fv maj mnr omaj exA exB with hS
  refine ⟨S, ?_, rfl, rfl, rfl⟩
  have hPS : ∀ o, S.PS k o = range g := fun o => SelData.PS_of_none S (fun _ => rfl) k o
  have hFB : ∀ o, S.FB k o = FBs o := fun o => SelData.FB_of_none S (fun _ => rfl) k o
  refine ⟨hk,
    hp,
    hp2,
    he,
    hpm,
    hu1,
    huk,
    hucop,
    rfl,
    huU,
    hu2U,
    hv1,
    hvk,
    hvU,
    hvu,
    hvu2,
    hg1,
    hgPg.2.2.1,
    fun o j hj => (hfu o).1 j hj,
    fun o j j' hj hj' h => (hfu o).2.1 j j' hj hj' h,
    fun o c hc hpc => (hfu o).2.2 c hc (fun h => hRp _ h hpc) hpc,
    fun o j hj => (hf2 o).1 j (by rw [hPS] at hj; exact hj),
    fun o j j' hj hj' h => (hf2 o).2.1 (by rw [hPS] at hj; exact hj)
      (by rw [hPS] at hj'; exact hj') h,
    fun o c hc hpc => (by rw [hPS]; exact (hf2 o).2.2.1 c hc hpc),
    fun o i hi => (hf2 o).2.2.2.1 i (by rw [hFB] at hi; exact hi),
    fun o i hi => (hf2 o).2.2.2.2.2.1 i (by rw [hFB] at hi; exact hi),
    fun o i i' hi hi' h => (hf2 o).2.2.2.2.1 (by rw [hFB] at hi; exact hi)
      (by rw [hFB] at hi'; exact hi') h,
    fun o i i' hi hi' h => (hf2 o).2.2.2.2.2.2.1 (by rw [hFB] at hi; exact hi)
      (by rw [hFB] at hi'; exact hi') h,
    fun o i i' hi hi' => (hf2 o).2.2.2.2.2.2.2.2.2.1 i (by rw [hFB] at hi; exact hi) i'
      (by rw [hFB] at hi'; exact hi'),
    fun o i j hi hj => (hf2 o).2.2.2.2.2.2.2.1 i (by rw [hFB] at hi; exact hi) j
      (by rw [hPS] at hj; exact hj),
    fun o i j hi hj => (hf2 o).2.2.2.2.2.2.2.2.1 i (by rw [hFB] at hi; exact hi) j
      (by rw [hPS] at hj; exact hj),
    fun o i hi => (hf2 o).2.2.2.2.2.2.2.2.2.2 i (by rw [hFB] at hi; exact hi),
    fun o i hi => (hfv o).1 i hi,
    fun o i i' hi hi' h => (hfv o).2.1 i i' hi hi' h,
    fun o c hc hS hpc => (hfv o).2.2 c hc hS hpc,
    fun y hy i hi => (hU _ (hkap y hy.2.1)).1 i hi,
    fun y hy i i' hi hi' h => (hU _ (hkap y hy.2.1)).2.1 i i' hi hi' h,
    fun y hy c hc hb => (hU _ (hkap y hy.2.1)).2.2.1 c hc hb,
    fun y hy i hi => (hU _ (hkap y hy.2.1)).2.2.2.1 i hi,
    fun y hy i i' hi hi' h => (hU _ (hkap y hy.2.1)).2.2.2.2.1 i i' hi hi' h,
    fun y hy c hc hb => (hU _ (hkap y hy.2.1)).2.2.2.2.2.1 c hc hb,
    fun y hy => (hU _ (hkap y hy.2.1)).2.2.2.2.2.2.1,
    fun y hy => (hU _ (hkap y hy.2.1)).2.2.2.2.2.2.2.1,
    fun y hy => (hU _ (hkap y hy.2.1)).2.2.2.2.2.2.2.2,
    fun i r => kapOf_used D i r,
    fun y hy => kapOf_unused D hy,
    fun i r r' => (kapOf_used D i r).trans (kapOf_used D i r').symm,
    fun _ _ _ _ h => h,
    fun _ => hg1,
    ?_, ?_⟩
  · intro i t h
    exact absurd h (by simp [hS])
  · intro i t _ h
    exact absurd h (by simp [hS])

end Build

/-! ### Theorem 3 and Lemma P without selection hypotheses -/

section Unconditional

/-- **Theorem 3 (`INTRO(P)`), unconditional.** For `P = p ^ e ∉ {3, 5, 7, 9}`, `p ∤ m`, a
decomposition with holes `D` of `T_m` (`m = 2k + 1 ≥ 5`), a free anchor pair `u`,
`u₂ = fold m (2u)`, a free spare `v ∉ {u, u₂}` with an M-block `BM`, and a reserved set `R`
(at most two lifts prime to `p`, at most one a lift of `u₂`), there is a decomposition with
holes of `T_{P m}` such that the reserved lifts of `u`, `u₂` stay free, at most `2g` lifts of
`u` and `3g` of `u₂` are used (`g = (N + 1) / 2`), and every other unused row loses at most `g`
forward and `g` backward lifts and at most one lift prime to `p`. -/
theorem introP_unconditional {k p e : ℕ} {Hol : ℕ → Prop} (D : PDecomp (2 * k + 1) Hol)
    (hk : 2 ≤ k) (hp : p.Prime) (hp2 : p ≠ 2) (he : 1 ≤ e) (hpm : ¬ p ∣ 2 * k + 1)
    (h3 : p ^ e ≠ 3) (h5 : p ^ e ≠ 5) (h7 : p ^ e ≠ 7) (h9 : p ^ e ≠ 9)
    {u v : ℕ} (hu1 : 1 ≤ u) (huk : u ≤ k) (hucop : Nat.Coprime u (2 * k + 1))
    (huU : ¬ D.Uses u) (hu2U : ¬ D.Uses (fold (2 * k + 1) (2 * u)))
    (hv1 : 1 ≤ v) (hvk : v ≤ k) (hvU : ¬ D.Uses v) (hvu : v ≠ u)
    (hvu2 : v ≠ fold (2 * k + 1) (2 * u))
    {R Sf Sb : Finset ℕ} (hRc : R.card ≤ 2) (hRp : ∀ z ∈ R, ¬ p ∣ z)
    (hR2 : ∀ z ∈ R, ∀ z' ∈ R, z ∈ lifts (2 * k + 1) (p ^ e) (fold (2 * k + 1) (2 * u)) →
      z' ∈ lifts (2 * k + 1) (p ^ e) (fold (2 * k + 1) (2 * u)) → z = z')
    {BM : Block (p ^ e * (2 * k + 1))} (hBM : IsMBlock (2 * k + 1) (p ^ e) v BM Sf Sb) :
    ∃ D' : PDecomp (p ^ e * (2 * k + 1)) (fun z => Hol (fold (2 * k + 1) z) ∧ ¬ p ∣ z),
      (∀ z ∈ R, (z ∈ lifts (2 * k + 1) (p ^ e) u ∨
          z ∈ lifts (2 * k + 1) (p ^ e) (fold (2 * k + 1) (2 * u))) → ¬ D'.Uses z) ∧
      (∀ s : Finset ℕ, (∀ z ∈ s, D'.Uses z) → s ⊆ lifts (2 * k + 1) (p ^ e) u →
        s.card ≤ 2 * ((p ^ (e - 1) + 1) / 2)) ∧
      (∀ s : Finset ℕ, (∀ z ∈ s, D'.Uses z) →
        s ⊆ lifts (2 * k + 1) (p ^ e) (fold (2 * k + 1) (2 * u)) →
        s.card ≤ 3 * ((p ^ (e - 1) + 1) / 2)) ∧
      (∀ y, 1 ≤ y → y ≤ k → y ≠ u → y ≠ fold (2 * k + 1) (2 * u) → y ≠ v → ¬ D.Uses y →
        (∀ s : Finset ℕ, (∀ z ∈ s, D'.Uses z) → s ⊆ fwdLifts (2 * k + 1) (p ^ e) y →
          s.card ≤ (p ^ (e - 1) + 1) / 2) ∧
        (∀ s : Finset ℕ, (∀ z ∈ s, D'.Uses z) → s ⊆ bwdLifts (2 * k + 1) (p ^ e) y →
          s.card ≤ (p ^ (e - 1) + 1) / 2) ∧
        (∀ s : Finset ℕ, (∀ z ∈ s, D'.Uses z ∧ ¬ p ∣ z) → s ⊆ lifts (2 * k + 1) (p ^ e) y →
          s.card ≤ 1)) := by
  obtain ⟨-, hbf, hbb⟩ := mBlock_v_budget hBM hp hp2 he h3 h5 h7 h9
  obtain ⟨S, H, hSu, hSv, hSg⟩ := exists_selSpec D hk hp hp2 he hpm h3 h5 h7 h9 hu1 huk hucop
    huU hu2U hv1 hvk hvU hvu hvu2 hRc hRp hR2 hbf hbb
  subst hSu hSv
  obtain ⟨D', h1, h2, h3', h4⟩ := exists_introP_of_spec H hBM
  have hu2 : S.u2 = fold (2 * k + 1) (2 * S.u) := H.hu2
  rw [hu2] at h1 h3'
  rw [hSg] at h2 h3' h4
  exact ⟨D', h1, h2, h3', fun y hy1 hyk hyu hyu2 hyv hyU =>
    h4 y ⟨hy1, hyk, hyu, by rw [hu2]; exact hyu2, hyv⟩ hyU⟩

/-- **Lemma P, unconditional.** For `I : Inv_P(m)` (`m = 2k + 1 ≥ 5`) with prime-power
spare-safety and an odd prime power `P = p ^ e ∉ {3, 5, 7, 9}` with `p ∤ m`, `INTRO(P)` gives
`Inv_P(P m)` with anchor `anchorLift m p u` and prime-power spare-safety. -/
theorem introP_invP {k p e : ℕ} (I : InvP (2 * k + 1)) (hI : I.PowSafe) (hk : 2 ≤ k)
    (hp : p.Prime) (hp2 : p ≠ 2) (he : 1 ≤ e) (hpm : ¬ p ∣ 2 * k + 1)
    (h3 : p ^ e ≠ 3) (h5 : p ^ e ≠ 5) (h7 : p ^ e ≠ 7) (h9 : p ^ e ≠ 9) :
    ∃ J : InvP (p ^ e * (2 * k + 1)), J.u = anchorLift (2 * k + 1) p I.u ∧ J.PowSafe := by
  classical
  have hm : Odd (2 * k + 1) := ⟨k, rfl⟩
  have hmk : (2 * k + 1 - 1) / 2 = k := by omega
  have hK : p ^ (e - 1) + 4 ≤ (p ^ e - 1) / 2 := L3_K_ge hp hp2 he h3 h5 h7 h9
  have hP11 : 11 ≤ p ^ e := by
    have h := hK
    have h1 : 1 ≤ p ^ (e - 1) := Nat.one_le_pow _ _ hp.pos
    generalize p ^ e = P at h ⊢
    generalize p ^ (e - 1) = M at h h1
    omega
  set D := PDecomp.ofDecomp I.decomp with hD
  have hfreeU : ∀ {y}, I.decomp.IsFree y → ¬ D.Uses y := fun hy h =>
    hy.2.2 (Decomp.mem_used.mpr h)
  have hu1 := I.hu.1
  have huk : I.u ≤ k := by have := I.hu.2.1; omega
  have hucop := coprime_of_isFree I.hu
  -- the spare with `P ∤ w`
  obtain ⟨w, hwF, hwu, hwu2, hwP⟩ : ∃ w, I.decomp.IsFree w ∧ w ≠ I.u ∧
      w ≠ fold (2 * k + 1) (2 * I.u) ∧ ¬ p ^ e ∣ w := by
    rcases hI p e hp he hP11 hpm with h | ⟨g, hg, hgP⟩
    · exact ⟨I.v, I.hv, I.hvu, I.hvu', h⟩
    · obtain ⟨hgF, hgu, hgu2, -⟩ := I.hg g hg
      exact ⟨g, hgF, hgu, hgu2, hgP⟩
  have hw1 := hwF.1
  have hwk : w ≤ k := by have := hwF.2.1; omega
  obtain ⟨BM, Sf, Sb, hBM⟩ := exists_mBlockP_of_odd_ge_11 (2 * k + 1) (p ^ e) w hm
    (odd_of_prime hp hp2).pow hP11
    (Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpm)) hw1 hwF.2.1
    (coprime_of_isFree hwF) hwP
  -- the reserved anchor pair
  have hK1 : 1 ≤ (p ^ e - 1) / 2 := by omega
  obtain ⟨hA1, hA2, hpA1, hpA2, -, -, -⟩ := persist_anchor (m := 2 * k + 1) hm (by omega) hp hp2
    hpm he hK1 hu1 (by omega) hucop
  obtain ⟨hne, h21, h2k, -⟩ := anchor hk hu1 huk hucop
  set a := anchorLift (2 * k + 1) p I.u with ha
  set a₂ := fold (p ^ e * (2 * k + 1)) (2 * a) with ha₂
  set R : Finset ℕ := {a, a₂} with hR
  have hRp : ∀ z ∈ R, ¬ p ∣ z := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact hpA1
    · rw [mem_singleton.mp hz]; exact hpA2
  have hR2 : ∀ z ∈ R, ∀ z' ∈ R, z ∈ lifts (2 * k + 1) (p ^ e) (fold (2 * k + 1) (2 * I.u)) →
      z' ∈ lifts (2 * k + 1) (p ^ e) (fold (2 * k + 1) (2 * I.u)) → z = z' := by
    have hnot : a ∉ lifts (2 * k + 1) (p ^ e) (fold (2 * k + 1) (2 * I.u)) := fun h =>
      ne_of_mem_lifts hm hu1 (by omega) h21 (by omega) hne hA1 h rfl
    intro z hz z' hz' h h'
    rcases mem_insert.mp hz with rfl | hz
    · exact absurd h hnot
    rcases mem_insert.mp hz' with rfl | hz'
    · exact absurd h' hnot
    rw [mem_singleton.mp hz, mem_singleton.mp hz']
  obtain ⟨-, hbf, hbb⟩ := mBlock_v_budget hBM hp hp2 he h3 h5 h7 h9
  obtain ⟨S, H, hSu, hSv, hSg⟩ := exists_selSpec D hk hp hp2 he hpm h3 h5 h7 h9 hu1 huk hucop
    (hfreeU I.hu) (hfreeU I.hu') hw1 hwk (hfreeU hwF) hwu hwu2 card_le_two hRp hR2 hbf hbb
  rw [← hSv] at hBM
  exact introP_preserve I H hSu hSg (mem_insert_self _ _)
    (mem_insert_of_mem (mem_singleton_self _)) hBM h3 h5 h7 h9

/-- `Nonempty` form of `introP_invP`. -/
theorem introP_invP_nonempty {k p e : ℕ} (I : InvP (2 * k + 1)) (hI : I.PowSafe) (hk : 2 ≤ k)
    (hp : p.Prime) (hp2 : p ≠ 2) (he : 1 ≤ e) (hpm : ¬ p ∣ 2 * k + 1)
    (h3 : p ^ e ≠ 3) (h5 : p ^ e ≠ 5) (h7 : p ^ e ≠ 7) (h9 : p ^ e ≠ 9) :
    Nonempty (InvP (p ^ e * (2 * k + 1))) :=
  let ⟨J, _⟩ := introP_invP I hI hk hp hp2 he hpm h3 h5 h7 h9
  ⟨J⟩

end Unconditional

end AutoMath.OpenDiscovery.AllOdd
