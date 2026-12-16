import AutoMath.OpenDiscovery.SquareFree.MBlock

/-!
# Theorem `M_P`: the M-block for an arbitrary odd modulus `P`

Let `m ≥ 3` be odd, `P = 2h + 1` odd with `gcd (P, m) = 1`, and `v ∈ [1, (m - 1) / 2]` a row with
`gcd (v, m) = 1` and `P ∤ v`. Put `w = v m⁻¹ ∈ ZMod P` and `W = w.val`.

The block assembly of `SquareFree/MBlock.lean` (`exists_block_of_walk`) assumed `P` prime, but
it only ever used the primality to get `gcd (m, P) = 1`. Every auxiliary lemma it relies on
(`stp_cast`, `stp_inj`, `stp_mem`, `stp_not_dvd`, `stp_mod_m`, `card_bwd`, …) is stated for an
arbitrary odd modulus `2h + 1` and a coprimality hypothesis, so they are reused here directly.
Only the final assembly is redone, with a sharper conclusion that records exactly which lifts the
block uses.

## Main results

* `IsMBlock` — the properties of an M-block: a good `P`-block of `T_{Pm}` whose arc lengths are
  exactly the multiples `m, 2m, …, Km` (`K = h`) together with the forward lifts `v + c m`,
  `c ∈ Sf`, and the backward lifts `c m - v`, `c ∈ Sb`; `|Sf| + |Sb| = K + 1`, the balance
  `2|Sf| - (K + 1) ∈ {±1, ±2}` holds, hence `|Sf|, |Sb| ≤ (K + 3) / 2`.
* `exists_mBlockP_of_orient` — **orientation freedom**: every valid walk together with every valid
  orientation of its extras yields such a block, with `Sf`, `Sb` the lift indices assigned by the
  orientation, and the arc lengths of the block are exactly the values of the walk.
* `exists_mBlockP_of_odd_ge_11` — **Theorem `M_P`** for every odd `P ≥ 11` (no primality).
* `exists_mBlockP_five`, `exists_mBlockP_seven`, `exists_mBlockP_nine` — the finite `TABLE`:
  `P = 5, w = 4`; `P = 7, w ∈ {1, 2, 5}`; `P = 9, w ∈ {4, 7, 8}`, with the exact lift counts
  `(|Sf|, |Sb|) = (2, 1), (3, 1), (3, 2)`. The cases `(7, 2)` and `(9, 4)` use explicit walks
  checked by `decide`.
-/

namespace AutoMath.OpenDiscovery.AllOdd

open Finset AutoMath.OpenDiscovery.SquareFree

/-! ### The M-block predicate -/

/-- `B` is an M-block on the row `v`: a good `P`-block containing exactly the multiples
`c m` (`1 ≤ c ≤ K`), the forward lifts `v + c m` (`c ∈ Sf`) and the backward lifts `c m - v`
(`c ∈ Sb`), with `|Sf| + |Sb| = K + 1` and `2 |Sf| - (K + 1) ∈ {±1, ±2}`. -/
structure IsMBlock (m P v : ℕ) (B : Block (P * m)) (Sf Sb : Finset ℕ) : Prop where
  d_eq : B.d = P
  good : B.Good
  fwd_sub : Sf ⊆ range ((P - 1) / 2 + 1)
  bwd_sub : Sb ⊆ Icc 1 ((P - 1) / 2)
  card_add : Sf.card + Sb.card = (P - 1) / 2 + 1
  bal : Sf.card + Sf.card = (P - 1) / 2 + 2 ∨ Sf.card + Sf.card = (P - 1) / 2 ∨
    Sf.card + Sf.card = (P - 1) / 2 + 3 ∨ Sf.card + Sf.card + 1 = (P - 1) / 2
  range_iff : ∀ x, x ∈ B.range ↔ (∃ c, 1 ≤ c ∧ c ≤ (P - 1) / 2 ∧ x = c * m) ∨
    (∃ c ∈ Sf, x = fwdLift m v c) ∨ (∃ c ∈ Sb, x = bwdLift m v c)
  not_dvd : ∀ x ∈ B.range, ¬ P ∣ x

/-- The conclusion of Theorem `M_P` for `(m, P, v)`. -/
def MBlockPSpec (m P v : ℕ) : Prop :=
  ∃ (B : Block (P * m)) (Sf Sb : Finset ℕ), IsMBlock m P v B Sf Sb

namespace IsMBlock

variable {m P v : ℕ} {B : Block (P * m)} {Sf Sb : Finset ℕ}

/-- At most `(K + 3) / 2` forward lifts are used. -/
theorem card_fwd_le (hB : IsMBlock m P v B Sf Sb) : Sf.card ≤ ((P - 1) / 2 + 3) / 2 := by
  have := hB.bal
  omega

/-- At most `(K + 3) / 2` backward lifts are used. -/
theorem card_bwd_le (hB : IsMBlock m P v B Sf Sb) : Sb.card ≤ ((P - 1) / 2 + 3) / 2 := by
  have := hB.bal
  have := hB.card_add
  omega

/-- The forward lift `v + c m` is an arc length of `B` iff `c ∈ Sf`. -/
theorem fwdLift_mem_range_iff (hB : IsMBlock m P v B Sf Sb) (hm : Odd m) (hv1 : 1 ≤ v)
    (hvk : v ≤ (m - 1) / 2) (c : ℕ) : fwdLift m v c ∈ B.range ↔ c ∈ Sf := by
  have hm' := Nat.odd_iff.mp hm
  rw [hB.range_iff]
  constructor
  · rintro (⟨c', -, -, h⟩ | ⟨c', hc', h⟩ | ⟨c', hc', h⟩)
    · exact absurd (h ▸ dvd_mul_left m c') (not_dvd_fwdLift hv1 (by omega) c)
    · rwa [(fwdLift_inj (by omega) (by omega) h).2]
    · have := mem_Icc.mp (hB.bwd_sub hc')
      exact absurd h (fwdLift_ne_bwdLift hm hvk hv1 hvk this.1)
  · intro hc
    exact Or.inr (Or.inl ⟨c, hc, rfl⟩)

/-- The backward lift `c m - v` (`c ≥ 1`) is an arc length of `B` iff `c ∈ Sb`. -/
theorem bwdLift_mem_range_iff (hB : IsMBlock m P v B Sf Sb) (hm : Odd m) (hv1 : 1 ≤ v)
    (hvk : v ≤ (m - 1) / 2) {c : ℕ} (hc : 1 ≤ c) : bwdLift m v c ∈ B.range ↔ c ∈ Sb := by
  have hm' := Nat.odd_iff.mp hm
  rw [hB.range_iff]
  constructor
  · rintro (⟨c', -, -, h⟩ | ⟨c', hc', h⟩ | ⟨c', hc', h⟩)
    · exact absurd (h ▸ dvd_mul_left m c') (not_dvd_bwdLift hv1 (by omega) hc)
    · exact absurd h.symm (fwdLift_ne_bwdLift hm hvk hv1 hvk hc)
    · have := mem_Icc.mp (hB.bwd_sub hc')
      rwa [(bwdLift_inj hv1 (by omega) hv1 (by omega) hc this.1 h).2]
  · intro hc'
    exact Or.inr (Or.inr ⟨c, hc', rfl⟩)

/-- Every arc length of `B` is a multiple `c m` (`1 ≤ c ≤ K`) or a lift of `v`. -/
theorem mem_range_cases (hB : IsMBlock m P v B Sf Sb) {x : ℕ} (hx : x ∈ B.range) :
    (∃ c, 1 ≤ c ∧ c ≤ (P - 1) / 2 ∧ x = c * m) ∨ x ∈ lifts m P v := by
  rcases (hB.range_iff x).mp hx with h | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
  · exact Or.inl h
  · have := mem_range.mp (hB.fwd_sub hc)
    exact Or.inr (mem_lifts.mpr (Or.inl ⟨c, by omega, rfl⟩))
  · have := mem_Icc.mp (hB.bwd_sub hc)
    exact Or.inr (mem_lifts.mpr (Or.inr ⟨c, this.1, this.2, rfl⟩))

/-- Every multiple `c m` (`1 ≤ c ≤ K`) is an arc length of `B`. -/
theorem mul_mem_range (hB : IsMBlock m P v B Sf Sb) {c : ℕ} (hc1 : 1 ≤ c) (hc : c ≤ (P - 1) / 2) :
    c * m ∈ B.range :=
  (hB.range_iff _).mpr (Or.inl ⟨c, hc1, hc, rfl⟩)

end IsMBlock

/-! ### Orientation freedom -/

/-- The forward lift indices assigned by an orientation. -/
def fwdIdx (h W : ℕ) (M : ℕ → ℤ) (des o : ℕ → Prop) [DecidablePred des] [DecidablePred o] :
    Finset ℕ :=
  ((range (2 * h + 1)).filter (fun t => ¬ des t ∧ o t)).image (fun t => cF h W (M t))

/-- The backward lift indices assigned by an orientation. -/
def bwdIdx (h W : ℕ) (M : ℕ → ℤ) (des o : ℕ → Prop) [DecidablePred des] [DecidablePred o] :
    Finset ℕ :=
  ((range (2 * h + 1)).filter (fun t => ¬ des t ∧ ¬ o t)).image (fun t => cB h W (M t))

/-- `W = (v m⁻¹).val` lies in `[1, P - 1]` when `P ∤ v`. -/
theorem exists_W_of_coprime {m v h : ℕ} (hcop : Nat.Coprime m (2 * h + 1))
    (hpv : ¬ (2 * h + 1) ∣ v) :
    1 ≤ ((v : ZMod (2 * h + 1)) * (m : ZMod (2 * h + 1))⁻¹).val ∧
      ((v : ZMod (2 * h + 1)) * (m : ZMod (2 * h + 1))⁻¹).val ≤ 2 * h := by
  have hlt := ZMod.val_lt ((v : ZMod (2 * h + 1)) * (m : ZMod (2 * h + 1))⁻¹)
  refine ⟨Nat.one_le_iff_ne_zero.mpr fun h0 => hpv ?_, by omega⟩
  rw [← ZMod.natCast_eq_zero_iff, natCast_v hcop, h0, Nat.cast_zero, mul_zero]

section Assembly

variable {h m v W F : ℕ} {Y : ℕ → ℕ} {M : ℕ → ℤ} {des o : ℕ → Prop} [DecidablePred des]
  [DecidablePred o]

/-- **Orientation freedom / block assembly for an arbitrary odd modulus.** A valid walk on
`ZMod (2h + 1)` with a valid orientation of its extras yields an M-block whose used lift
indices
are exactly those assigned by the orientation, and whose arc lengths are exactly the values of
the walk. Only `gcd (m, 2h + 1) = 1` is assumed. -/
theorem exists_mBlockP_of_orient (hcop : Nat.Coprime m (2 * h + 1)) (hm : Odd m)
    (hv1 : 1 ≤ v) (hvk : v ≤ (m - 1) / 2) (hvm : Nat.Coprime v m)
    (hW : ((v : ZMod (2 * h + 1)) * (m : ZMod (2 * h + 1))⁻¹).val = W)
    (hT : WalkValid h Y M des) (hO : OrientValid h W M des o F) :
    ∃ B : Block ((2 * h + 1) * m),
      IsMBlock m (2 * h + 1) v B (fwdIdx h W M des o) (bwdIdx h W M des o) ∧
      (fwdIdx h W M des o).card = F ∧
      ∀ x, x ∈ B.range ↔ ∃ t ≤ 2 * h, stp h W m v M des o t = x := by
  have hm' := Nat.odd_iff.mp hm
  have hvle : v ≤ m := by omega
  have hvW : (v : ZMod (2 * h + 1)) = m * W := by rw [← hW]; exact natCast_v hcop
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
  have hrange : ∀ x, x ∈ B.range ↔ ∃ t ≤ 2 * h, stp h W m v M des o t = x := by
    intro x
    constructor
    · rintro ⟨r, rfl⟩
      exact ⟨_, hsymm r, (hBstep r).symm⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨e ⟨t, by omega⟩, hstep _⟩
  -- the index sets
  have hFinj : Set.InjOn (fun t => cF h W (M t))
      ((range (2 * h + 1)).filter (fun t => ¬ des t ∧ o t) : Set ℕ) := by
    intro t ht t' ht' e'
    rw [mem_coe, mem_filter, mem_range] at ht ht'
    apply stp_inj hT hO hm hv1 hvk (show t ≤ 2 * h by omega) (show t' ≤ 2 * h by omega)
    rw [stp_of_fwd ht.2.1 ht.2.2, stp_of_fwd ht'.2.1 ht'.2.2]
    exact congrArg (fwdLift m v) e'
  have hBinj : Set.InjOn (fun t => cB h W (M t))
      ((range (2 * h + 1)).filter (fun t => ¬ des t ∧ ¬ o t) : Set ℕ) := by
    intro t ht t' ht' e'
    rw [mem_coe, mem_filter, mem_range] at ht ht'
    apply stp_inj hT hO hm hv1 hvk (show t ≤ 2 * h by omega) (show t' ≤ 2 * h by omega)
    rw [stp_of_bwd ht.2.1 ht.2.2, stp_of_bwd ht'.2.1 ht'.2.2]
    exact congrArg (bwdLift m v) e'
  have hcF : (fwdIdx h W M des o).card = F := by
    rw [fwdIdx, card_image_of_injOn hFinj, hO.card]
  have hcB : (bwdIdx h W M des o).card = h + 1 - F := by
    rw [bwdIdx, card_image_of_injOn hBinj, card_bwd hT hO]
  have hbal := hO.bal
  refine ⟨B, ⟨rfl, hgood, ?_, ?_, ?_, ?_, ?_, ?_⟩, hcF, hrange⟩
  · intro c hc
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hc
    rw [mem_filter, mem_range] at ht
    rw [mem_range, hh2]
    have := (cF_spec (hO.fwd t (by omega) ht.2.1 ht.2.2)).1
    omega
  · intro c hc
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hc
    rw [mem_filter, mem_range] at ht
    rw [mem_Icc, hh2]
    have := cB_spec (hO.bwd t (by omega) ht.2.1 ht.2.2)
    omega
  · rw [hcF, hcB, hh2]
    omega
  · rw [hcF, hh2]
    exact hbal
  · intro x
    rw [hrange, hh2]
    constructor
    · rintro ⟨t, ht, rfl⟩
      by_cases hd : des t
      · obtain ⟨h1, h2, h3⟩ := stp_des (W := W) (m := m) (v := v) (o := o) hT ht hd
        exact Or.inl ⟨_, h2, h3, h1⟩
      by_cases ho : o t
      · refine Or.inr (Or.inl ⟨_, mem_image.mpr ⟨t, ?_, rfl⟩, stp_of_fwd hd ho⟩)
        exact mem_filter.mpr ⟨mem_range.mpr (by omega), hd, ho⟩
      · refine Or.inr (Or.inr ⟨_, mem_image.mpr ⟨t, ?_, rfl⟩, stp_of_bwd hd ho⟩)
        exact mem_filter.mpr ⟨mem_range.mpr (by omega), hd, ho⟩
    · rintro (⟨c, hc1, hc, rfl⟩ | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩)
      · obtain ⟨t, ht, hd, hM⟩ := hT.des_cov c hc1 hc
        exact ⟨t, ht, by rw [stp_of_des hd, hM, Int.toNat_natCast]⟩
      · obtain ⟨t, ht, rfl⟩ := mem_image.mp hc
        rw [mem_filter, mem_range] at ht
        exact ⟨t, by omega, stp_of_fwd ht.2.1 ht.2.2⟩
      · obtain ⟨t, ht, rfl⟩ := mem_image.mp hc
        rw [mem_filter, mem_range] at ht
        exact ⟨t, by omega, stp_of_bwd ht.2.1 ht.2.2⟩
  · intro x hx
    obtain ⟨t, ht, rfl⟩ := (hrange x).mp hx
    exact stp_not_dvd hT hO hcop hvW hvle ht

/-- Orientation freedom, packaged as `MBlockPSpec` with the exact forward count. -/
theorem mBlockPSpec_of_orient (hcop : Nat.Coprime m (2 * h + 1)) (hm : Odd m)
    (hv1 : 1 ≤ v) (hvk : v ≤ (m - 1) / 2) (hvm : Nat.Coprime v m)
    (hW : ((v : ZMod (2 * h + 1)) * (m : ZMod (2 * h + 1))⁻¹).val = W)
    (hT : WalkValid h Y M des) (hO : OrientValid h W M des o F) :
    ∃ (B : Block ((2 * h + 1) * m)) (Sf Sb : Finset ℕ), IsMBlock m (2 * h + 1) v B Sf Sb ∧
      Sf.card = F ∧ Sb.card = h + 1 - F := by
  obtain ⟨B, hB, hF, -⟩ := exists_mBlockP_of_orient hcop hm hv1 hvk hvm hW hT hO
  refine ⟨B, _, _, hB, hF, ?_⟩
  have := hB.card_add
  rw [hF, show (2 * h + 1 - 1) / 2 = h by omega] at this
  omega

end Assembly

/-! ### Theorem `M_P` -/

/-- **Theorem `M_P`.** For every odd `P ≥ 11` (not necessarily prime) with `gcd (P, m) = 1` and
every row `v` prime to `m` with `P ∤ v`, there is an M-block: a good `P`-block of `T_{Pm}`
containing exactly `M = {m, 2m, …, Km}` and `K + 1` lifts of `v`, at most `(K + 3) / 2` of each
orientation. -/
theorem exists_mBlockP_of_odd_ge_11 (m P v : ℕ) (hm_odd : Odd m) (hP : Odd P) (hP11 : 11 ≤ P)
    (hPm : Nat.Coprime P m) (hv1 : 1 ≤ v) (hvk : v ≤ (m - 1) / 2) (hvm : Nat.Coprime v m)
    (hPv : ¬ P ∣ v) : MBlockPSpec m P v := by
  obtain ⟨h, rfl⟩ := hP
  rw [show 2 * h + 1 = 2 * h + 1 from rfl] at hPm
  have hcop : Nat.Coprime m (2 * h + 1) := hPm.symm
  obtain ⟨hW1, hW2⟩ := exists_W_of_coprime (m := m) hcop hPv
  obtain ⟨W, hW⟩ : ∃ W, ((v : ZMod (2 * h + 1)) * (m : ZMod (2 * h + 1))⁻¹).val = W := ⟨_, rfl⟩
  rw [hW] at hW1 hW2
  have key : ∀ {Y : ℕ → ℕ} {M : ℕ → ℤ} {des o : ℕ → Prop} {F : ℕ} [DecidablePred des]
      [DecidablePred o], WalkValid h Y M des → OrientValid h W M des o F →
      MBlockPSpec m (2 * h + 1) v := fun hT hO => by
    obtain ⟨B, Sf, Sb, hB, -⟩ := mBlockPSpec_of_orient hcop hm_odd hv1 hvk hvm hW hT hO
    exact ⟨B, Sf, Sb, hB⟩
  rcases Nat.even_or_odd h with ⟨q, hq⟩ | ⟨q, hq⟩
  · -- `h` even, `h ≥ 6`
    have hh : 6 ≤ h := by omega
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

/-! ### The finite `TABLE` for `P ∈ {5, 7, 9}` -/

/-- An explicit walk on `ZMod 7` for `w = 2`: vertices `0, 4, 6, 2, 3, 5, 1`. -/
def Y72 (t : ℕ) : ℕ := [0, 4, 6, 2, 3, 5, 1].getD t 0

/-- The signed moves of `Y72`. -/
def M72 (t : ℕ) : ℤ := [-3, 2, 3, 1, 2, 3, -1].getD t 0

/-- The designated times of `Y72` (moves `2, 3, 1`). -/
def des72 (t : ℕ) : Prop := t = 1 ∨ t = 2 ∨ t = 3

instance : DecidablePred des72 := fun _ => by unfold des72; infer_instance

/-- The forward extras of `Y72` (moves `-3, 2, 3`; the move `-1` is backward). -/
def o72 (t : ℕ) : Prop := t = 0 ∨ t = 4 ∨ t = 5

instance : DecidablePred o72 := fun _ => by unfold o72; infer_instance

theorem walk72 : WalkValid 3 Y72 M72 des72 where
  Y_le := by decide
  Y_inj := by decide
  step := by unfold StepRel; decide
  wrap := by unfold StepRel; decide
  M_le := by decide
  des_pos := by decide
  des_inj := by decide
  des_cov := by
    intro j hj1 hj
    rcases (show j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl
    · exact ⟨3, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩

theorem orient72 : OrientValid 3 2 M72 des72 o72 3 where
  fwd := by unfold FA; decide
  bwd := by unfold BA; decide
  dup t ht t' ht' hd hd' hne e := by
    have key : ∀ t ≤ 6, ∀ t' ≤ 6, (¬ des72 t ∧ ¬ des72 t' ∧ t ≠ t' ∧ M72 t = M72 t') →
        (o72 t ↔ ¬ o72 t') := by decide
    exact key t ht t' ht' ⟨hd, hd', hne, e⟩
  card := by decide
  bal := by omega
  left := by omega

/-- An explicit walk on `ZMod 9` for `w = 4`: vertices `0, 2, 3, 1, 5, 8, 7, 6, 4`. -/
def Y94 (t : ℕ) : ℕ := [0, 2, 3, 1, 5, 8, 7, 6, 4].getD t 0

/-- The signed moves of `Y94`. -/
def M94 (t : ℕ) : ℤ := [2, 1, -2, 4, 3, -1, -1, -2, -4].getD t 0

/-- The designated times of `Y94` (moves `2, 1, 4, 3`). -/
def des94 (t : ℕ) : Prop := t = 0 ∨ t = 1 ∨ t = 3 ∨ t = 4

instance : DecidablePred des94 := fun _ => by unfold des94; infer_instance

/-- The forward extras of `Y94` (moves `-2, -1, -4`; the moves `-1, -2` are also backward). -/
def o94 (t : ℕ) : Prop := t = 2 ∨ t = 5 ∨ t = 8

instance : DecidablePred o94 := fun _ => by unfold o94; infer_instance

theorem walk94 : WalkValid 4 Y94 M94 des94 where
  Y_le := by decide
  Y_inj := by decide
  step := by unfold StepRel; decide
  wrap := by unfold StepRel; decide
  M_le := by decide
  des_pos := by decide
  des_inj := by decide
  des_cov := by
    intro j hj1 hj
    rcases (show j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by omega) with rfl | rfl | rfl | rfl
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨4, by decide⟩
    · exact ⟨3, by decide⟩

theorem orient94 : OrientValid 4 4 M94 des94 o94 3 where
  fwd := by unfold FA; decide
  bwd := by unfold BA; decide
  dup t ht t' ht' hd hd' hne e := by
    have key : ∀ t ≤ 8, ∀ t' ≤ 8, (¬ des94 t ∧ ¬ des94 t' ∧ t ≠ t' ∧ M94 t = M94 t') →
        (o94 t ↔ ¬ o94 t') := by decide
    exact key t ht t' ht' ⟨hd, hd', hne, e⟩
  card := by decide
  bal := by omega
  left := by omega

/-- **`TABLE`, `P = 5`.** If `v m⁻¹ = 4` in `ZMod 5`, the walk `T1` gives an M-block using two
forward and one backward lift of `v`. -/
theorem exists_mBlockP_five (m v : ℕ) (hm_odd : Odd m) (hPm : Nat.Coprime 5 m) (hv1 : 1 ≤ v)
    (hvk : v ≤ (m - 1) / 2) (hvm : Nat.Coprime v m)
    (hw : (v : ZMod 5) * (m : ZMod 5)⁻¹ = 4) :
    ∃ (B : Block (5 * m)) (Sf Sb : Finset ℕ), IsMBlock m 5 v B Sf Sb ∧ Sf.card = 2 ∧
      Sb.card = 1 := by
  have hW : ((v : ZMod (2 * 2 + 1)) * (m : ZMod (2 * 2 + 1))⁻¹).val = 4 := by
    change ((v : ZMod 5) * (m : ZMod 5)⁻¹).val = 4
    rw [hw]
    rfl
  exact mBlockPSpec_of_orient (h := 2) hPm.symm hm_odd hv1 hvk hvm hW (T1_valid le_rfl)
    (T1F_orient le_rfl le_rfl le_rfl)

/-- **`TABLE`, `P = 7`.** If `v m⁻¹ ∈ {1, 2, 5}` in `ZMod 7`, there is an M-block using three
forward and one backward lift of `v` (templates `T2`, explicit, `T1`). -/
theorem exists_mBlockP_seven (m v : ℕ) (hm_odd : Odd m) (hPm : Nat.Coprime 7 m) (hv1 : 1 ≤ v)
    (hvk : v ≤ (m - 1) / 2) (hvm : Nat.Coprime v m)
    (hw : (v : ZMod 7) * (m : ZMod 7)⁻¹ = 1 ∨ (v : ZMod 7) * (m : ZMod 7)⁻¹ = 2 ∨
      (v : ZMod 7) * (m : ZMod 7)⁻¹ = 5) :
    ∃ (B : Block (7 * m)) (Sf Sb : Finset ℕ), IsMBlock m 7 v B Sf Sb ∧ Sf.card = 3 ∧
      Sb.card = 1 := by
  have key : ∀ W : ℕ, (v : ZMod 7) * (m : ZMod 7)⁻¹ = (W : ZMod 7) → W < 7 →
      ((v : ZMod (2 * 3 + 1)) * (m : ZMod (2 * 3 + 1))⁻¹).val = W := fun W hW hW7 => by
    change ((v : ZMod 7) * (m : ZMod 7)⁻¹).val = W
    rw [hW, ZMod.val_natCast, Nat.mod_eq_of_lt hW7]
  rcases hw with hw | hw | hw
  · exact mBlockPSpec_of_orient (h := 3) hPm.symm hm_odd hv1 hvk hvm (key 1 hw (by omega))
      (T2_valid le_rfl rfl) (T2B_orient le_rfl rfl le_rfl le_rfl)
  · exact mBlockPSpec_of_orient (h := 3) hPm.symm hm_odd hv1 hvk hvm (key 2 hw (by omega))
      walk72 orient72
  · exact mBlockPSpec_of_orient (h := 3) hPm.symm hm_odd hv1 hvk hvm (key 5 hw (by omega))
      (T1_valid (by omega)) (T1F_orient (by omega) le_rfl le_rfl)

/-- **`TABLE`, `P = 9`.** If `v m⁻¹ ∈ {4, 7, 8}` in `ZMod 9`, there is an M-block using three
forward and two backward lifts of `v` (templates explicit, `T1`, `T5`). -/
theorem exists_mBlockP_nine (m v : ℕ) (hm_odd : Odd m) (hPm : Nat.Coprime 9 m) (hv1 : 1 ≤ v)
    (hvk : v ≤ (m - 1) / 2) (hvm : Nat.Coprime v m)
    (hw : (v : ZMod 9) * (m : ZMod 9)⁻¹ = 4 ∨ (v : ZMod 9) * (m : ZMod 9)⁻¹ = 7 ∨
      (v : ZMod 9) * (m : ZMod 9)⁻¹ = 8) :
    ∃ (B : Block (9 * m)) (Sf Sb : Finset ℕ), IsMBlock m 9 v B Sf Sb ∧ Sf.card = 3 ∧
      Sb.card = 2 := by
  have key : ∀ W : ℕ, (v : ZMod 9) * (m : ZMod 9)⁻¹ = (W : ZMod 9) → W < 9 →
      ((v : ZMod (2 * 4 + 1)) * (m : ZMod (2 * 4 + 1))⁻¹).val = W := fun W hW hW9 => by
    change ((v : ZMod 9) * (m : ZMod 9)⁻¹).val = W
    rw [hW, ZMod.val_natCast, Nat.mod_eq_of_lt hW9]
  rcases hw with hw | hw | hw
  · exact mBlockPSpec_of_orient (h := 4) hPm.symm hm_odd hv1 hvk hvm (key 4 hw (by omega))
      walk94 orient94
  · exact mBlockPSpec_of_orient (h := 4) hPm.symm hm_odd hv1 hvk hvm (key 7 hw (by omega))
      (T1_valid (by omega)) (T1F_orient (by omega) (by omega) le_rfl)
  · exact mBlockPSpec_of_orient (h := 4) hPm.symm hm_odd hv1 hvk hvm (key 8 hw (by omega))
      (T5_valid le_rfl rfl) (T5F_orient le_rfl rfl le_rfl le_rfl)

end AutoMath.OpenDiscovery.AllOdd
