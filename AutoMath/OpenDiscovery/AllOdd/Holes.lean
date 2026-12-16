import AutoMath.OpenDiscovery.AllOdd.Persist
import AutoMath.OpenDiscovery.SquareFree.Bases

/-!
# Holes → `p`-blocks (Lemma H) and the constant-residue block toolkit

Let `n = Q P` with `Q = q ^ b`, `P = p ^ a` (`p ≠ q` odd primes). The base `D(Q)^holes` has no
blocks at all: every non-unit of `T_Q` is a multiple of `q`, i.e. a *hole*. After `INTRO(P)`
(`exists_introP_of_spec`) the only uncovered non-units are the non-`p`-divisible lifts of the
hole rows; they are multiples of `q`, and in each class `t ≢ 0 (mod p)` they are tiled by
constant-residue `p`-blocks completed by units of the same class.

## Main results

* `setBlock`, `setBlock_good` — a set of `d` arc lengths of `T_n`, all `≡ t (mod d)` with
  `gcd(t, d) = 1` and `gcd(Σ, n) = d`, is a good block (the walk is `r ↦ r + t` on `ZMod d`).
* `gcd_eq_prime_of` — `gcd(Σ, d ^ a M) = d` from `d ∣ Σ`, `d² ∤ Σ` (or `a = 1`), `gcd(Σ, M) = 1`.
* `exists_subset_not_dvd` — **Subset Lemmas A/B** (exchange): among `≥ k + 1` units prime to `p`,
  some `k`-subset has sum prime to `p`, if `p ∤ k` or the units meet two classes modulo `p`.
* `exists_tiling` — the greedy tiling of a set of chunk elements by blocks of size `d`.
* `pBlock_good` — **the constant-residue `p`-block**: `p` elements of `[1, (P Q - 1) / 2]`, all
  `≡ t ≢ 0 (mod p)`, with `q ∤ Σ` and `p² ∤ Σ`, form a good `p`-block of `T_{P Q}`;
  `not_dvd_sum_of_holes`, `not_dvd_sum_of_one_unit` (`q ∤ Σ` is automatic with one unit).
* `exists_pFill` — **Lemma PL / depth lemma**: a filler set avoiding `q ∣ Σ` and `p² ∣ Σ` exists
  as soon as the pool exceeds the largest class modulo `q` plus the largest class modulo `p²`;
  `exists_pTiling` — the resulting tiling of a class of hole lifts by good `p`-blocks.
* `holesBase` — the base `D(Q)^holes` (no blocks, holes `q ∣ y`); `exists_decomp_of_fill` —
  completing a decomposition with holes by a family of tiles covering the holes.
* `PL1_slope_pos`, `FB_slope_pos` — the positive slopes (iii) of the supply conditions;
  `EXC_H` — the 15 finite exceptions of §10.

The selection (`SelSpec`) needed to run `INTRO(P)` on `D(Q)^holes` is a hypothesis of
`exists_introP_of_spec`; it is not constructed here.
-/

namespace AutoMath.OpenDiscovery.AllOdd
open Finset AutoMath.OpenDiscovery.SquareFree

theorem tau_iterate_const {n : ℕ} (B : Block n) {t : ℕ} (h : ∀ r, (B.step r : ZMod B.d) = t)
    (k : ℕ) : B.tau^[k] 0 = (k : ZMod B.d) * t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Block.tau, h]
    push_cast
    ring

theorem good_of_const {n : ℕ} (B : Block n) {t : ℕ} (h : ∀ r, (B.step r : ZMod B.d) = t)
    (ht : Nat.Coprime t B.d) (hmem : ∀ r, B.step r ∈ Icc 1 ((n - 1) / 2))
    (hinj : Function.Injective B.step) (hgcd : Nat.gcd (∑ r, B.step r) n = B.d) : B.Good := by
  refine ⟨hmem, hinj, fun r => ?_, ?_, hgcd⟩
  · refine ⟨(r * (t : ZMod B.d)⁻¹).val, ZMod.val_lt _, ?_⟩
    rw [tau_iterate_const B h, ZMod.natCast_zmod_val, mul_assoc, mul_comm _ (t : ZMod B.d),
      ZMod.coe_mul_inv_eq_one t ht, mul_one]
  · rw [tau_iterate_const B h, ZMod.natCast_self, zero_mul]

/-- The block with the arc lengths of a finite set `S` (in increasing order). -/
def setBlock (n : ℕ) (S : Finset ℕ) (h : 0 < S.card ∧ S.card ∣ n) : Block n :=
  blockL n (S.sort (· ≤ ·)) (by rw [length_sort]; exact h)

theorem setBlock_d {n : ℕ} {S : Finset ℕ} (h : 0 < S.card ∧ S.card ∣ n) :
    (setBlock n S h).d = S.card := length_sort _

theorem setBlock_step_mem {n : ℕ} {S : Finset ℕ} (h : 0 < S.card ∧ S.card ∣ n)
    (r : ZMod (setBlock n S h).d) : (setBlock n S h).step r ∈ S :=
  (mem_sort (· ≤ ·)).mp (step_mem_blockL _ r)

theorem setBlock_range {n : ℕ} {S : Finset ℕ} (h : 0 < S.card ∧ S.card ∣ n) (x : ℕ) :
    (∃ r, (setBlock n S h).step r = x) ↔ x ∈ S := by
  refine ⟨fun ⟨r, hr⟩ => hr ▸ setBlock_step_mem h r, fun hx => ?_⟩
  have hx' : x ∈ S.sort (· ≤ ·) := (mem_sort _).mpr hx
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx'
  refine ⟨(i : ZMod (S.sort (· ≤ ·)).length), ?_⟩
  change (S.sort (· ≤ ·)).getD ((i : ZMod (S.sort (· ≤ ·)).length)).val 0 = _
  rw [ZMod.val_natCast_of_lt hi, getD_of_lt hi]

theorem setBlock_sum {n : ℕ} {S : Finset ℕ} (h : 0 < S.card ∧ S.card ∣ n) :
    ∑ r, (setBlock n S h).step r = ∑ x ∈ S, x := by
  have : NeZero (S.sort (· ≤ ·)).length := ⟨by rw [length_sort]; omega⟩
  change ∑ r : ZMod (S.sort (· ≤ ·)).length, (S.sort (· ≤ ·)).getD r.val 0 = _
  rw [sum_zmod_val (fun i => (S.sort (· ≤ ·)).getD i 0), sum_range_getD]
  conv_rhs => rw [← sort_toFinset S (· ≤ ·)]
  rw [List.sum_toFinset _ (sort_nodup _ _), List.map_id']

theorem setBlock_inj {n : ℕ} {S : Finset ℕ} (h : 0 < S.card ∧ S.card ∣ n) :
    Function.Injective (setBlock n S h).step := by
  intro r r' hr
  change (S.sort (· ≤ ·)).getD r.val 0 = (S.sort (· ≤ ·)).getD r'.val 0 at hr
  rw [getD_of_lt (ZMod.val_lt r), getD_of_lt (ZMod.val_lt r')] at hr
  exact ZMod.val_injective _ ((List.Nodup.getElem_inj_iff (sort_nodup _ _)).mp hr)

/-- **Constant-residue blocks.** A set `S` of `d = |S|` arc lengths of `T_n` (`d ∣ n`), all
congruent to a fixed `t` prime to `d` modulo `d`, with `gcd(Σ S, n) = d`, is a good block. -/
theorem setBlock_good {n t : ℕ} {S : Finset ℕ} (h : 0 < S.card ∧ S.card ∣ n)
    (hmem : ∀ x ∈ S, 1 ≤ x ∧ x ≤ (n - 1) / 2) (hres : ∀ x ∈ S, x % S.card = t % S.card)
    (ht : Nat.Coprime t S.card) (hgcd : Nat.gcd (∑ x ∈ S, x) n = S.card) :
    (setBlock n S h).Good := by
  have hd := setBlock_d h
  refine good_of_const _ (t := t) (fun r => ?_) (hd ▸ ht) (fun r => ?_) (setBlock_inj h) ?_
  · rw [ZMod.natCast_eq_natCast_iff', hd]
    exact hres _ (setBlock_step_mem h r)
  · exact mem_Icc.mpr (hmem _ (setBlock_step_mem h r))
  · rw [setBlock_sum, hgcd, hd]


/-- `gcd(Σ, d ^ a M) = d` for a prime `d ∤ M` when `d ∣ Σ`, `Σ` is prime to `M`, and
`d² ∤ Σ` unless `a = 1`. -/
theorem gcd_eq_prime_of {S d M a : ℕ} (hd : d.Prime) (hdM : ¬ d ∣ M) (ha : 1 ≤ a) (hS : d ∣ S)
    (h2 : ¬ d ^ 2 ∣ S ∨ a = 1) (hM : Nat.Coprime S M) : Nat.gcd S (d ^ a * M) = d := by
  have hcop : Nat.Coprime (d ^ a) M :=
    Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd hd).mpr hdM)
  rw [Nat.Coprime.gcd_mul S hcop, hM.gcd_eq_one, mul_one]
  obtain ⟨s, rfl⟩ := hS
  rw [show d ^ a = d * d ^ (a - 1) by rw [← pow_succ']; congr 1; omega, Nat.gcd_mul_left]
  have : Nat.gcd s (d ^ (a - 1)) = 1 := by
    rcases h2 with h2 | h2
    · refine Nat.Coprime.pow_right _ ((Nat.coprime_comm).mp
        ((Nat.Prime.coprime_iff_not_dvd hd).mpr fun hs => h2 ?_))
      rw [pow_two]
      exact Nat.mul_dvd_mul_left d hs
    · subst h2; simp
  rw [this, mul_one]

/-- Termwise congruent sums are congruent. -/
theorem sum_modEq_sum {d : ℕ} {S : Finset ℕ} {f g : ℕ → ℕ} (h : ∀ x ∈ S, f x ≡ g x [MOD d]) :
    ∑ x ∈ S, f x ≡ ∑ x ∈ S, g x [MOD d] := by
  unfold Nat.ModEq
  rw [sum_nat_mod, sum_congr rfl h, ← sum_nat_mod]

/-- The sum of a set of integers all congruent to `t` modulo `d`, of size `d`, is divisible by
`d`. -/
theorem dvd_sum_of_const {d t : ℕ} {S : Finset ℕ} (hcard : S.card = d)
    (hres : ∀ x ∈ S, x % d = t % d) : d ∣ ∑ x ∈ S, x := by
  rw [← Nat.modEq_zero_iff_dvd]
  have : ∑ x ∈ S, x ≡ ∑ _x ∈ S, t [MOD d] := sum_modEq_sum fun x hx => hres x hx
  rw [sum_const, hcard, smul_eq_mul] at this
  exact this.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right d t))

/-! ### The exchange lemma (Subset Lemmas A and B) -/

/-- **Exchange lemma.** Let `U` be a set of at least `k + 1` integers prime to the prime `p`.
If `p ∤ k`, or `U` meets two classes modulo `p`, some `k`-subset of `U` has sum prime to `p`. -/
theorem exists_subset_not_dvd {p : ℕ} (hp : p.Prime) {U : Finset ℕ} {k : ℕ} (hk : 1 ≤ k)
    (hU : k + 1 ≤ U.card) (hu : ∀ x ∈ U, ¬ p ∣ x)
    (h : ¬ p ∣ k ∨ ∃ x ∈ U, ∃ y ∈ U, x % p ≠ y % p) :
    ∃ V ⊆ U, V.card = k ∧ ¬ p ∣ ∑ x ∈ V, x := by
  classical
  obtain ⟨S, hSU, hSc⟩ := exists_subset_card_eq (show k ≤ U.card by omega)
  by_cases hS : p ∣ ∑ x ∈ S, x
  swap
  · exact ⟨S, hSU, hSc, hS⟩
  by_contra hno
  have hswap : ∀ s ∈ S, ∀ y ∈ U, y ∉ S → s % p = y % p := by
    intro s hs y hy hyS
    by_contra hne
    refine hno ⟨insert y (S.erase s), ?_, ?_, fun hd => hne ?_⟩
    · exact insert_subset hy ((erase_subset _ _).trans hSU)
    · rw [card_insert_of_notMem (fun h => hyS (mem_of_mem_erase h)), card_erase_of_mem hs]
      omega
    · rw [sum_insert (fun h => hyS (mem_of_mem_erase h))] at hd
      have h1 := sum_erase_add S (fun x => x) hs
      have e1 : y + ∑ x ∈ S.erase s, x ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hd
      have e2 : s + ∑ x ∈ S.erase s, x ≡ 0 [MOD p] := by
        rw [add_comm, h1]; exact Nat.modEq_zero_iff_dvd.mpr hS
      exact (Nat.ModEq.add_right_cancel' _ (e2.trans e1.symm))
  obtain ⟨y₀, hy₀⟩ : (U \ S).Nonempty := by
    rw [← card_pos, card_sdiff_of_subset hSU]; omega
  obtain ⟨hy₀U, hy₀S⟩ := mem_sdiff.mp hy₀
  have hall : ∀ s ∈ S, s % p = y₀ % p := fun s hs => hswap s hs y₀ hy₀U hy₀S
  rcases h with hk' | ⟨x, hx, y, hy, hxy⟩
  · have hsum : ∑ x ∈ S, x ≡ ∑ _x ∈ S, y₀ [MOD p] := sum_modEq_sum fun s hs => hall s hs
    rw [sum_const, hSc, smul_eq_mul] at hsum
    have := (Nat.modEq_zero_iff_dvd.mpr hS).symm.trans hsum
    rcases (Nat.Prime.dvd_mul hp).mp ((Nat.modEq_zero_iff_dvd).mp this.symm) with h1 | h1
    · exact hk' h1
    · exact hu y₀ hy₀U h1
  · obtain ⟨s₀, hs₀⟩ : S.Nonempty := by rw [← card_pos]; omega
    have hU' : ∀ z ∈ U, z % p = y₀ % p := by
      intro z hz
      by_cases hzS : z ∈ S
      · exact hall z hzS
      · exact (hswap s₀ hs₀ z hz hzS).symm.trans (hall s₀ hs₀)
    exact hxy ((hU' x hx).trans (hU' y hy).symm)

/-! ### Tiling a class -/

/-- **Greedy tiling.** Chunks of the prescribed sizes `s` of `H` are completed by `d - s` fillers
taken from `W`, as long as a filler set making the block admissible (`Ok`) exists whenever at
least `d - s + E` fillers remain. -/
theorem exists_tiling {d E : ℕ} (Ok : Finset ℕ → Prop) {H₀ U : Finset ℕ}
    (hdisj : Disjoint H₀ U) :
    ∀ (sizes : List ℕ) (H W : Finset ℕ), H ⊆ H₀ → W ⊆ U → sizes.sum = H.card →
      (∀ s ∈ sizes, s ≤ d) → (sizes.map (d - ·)).sum + E ≤ W.card →
      (∀ s ∈ sizes, ∀ C ⊆ H₀, C.card = s → ∀ W' ⊆ U, d - s + E ≤ W'.card →
        ∃ V ⊆ W', V.card = d - s ∧ Ok (C ∪ V)) →
      ∃ L : List (Finset ℕ), L.Pairwise Disjoint ∧ (∀ S ∈ L, S.card = d ∧ S ⊆ H ∪ W ∧ Ok S) ∧
        ∀ x ∈ H, ∃ S ∈ L, x ∈ S := by
  classical
  intro sizes
  induction sizes with
  | nil =>
    intro H W _ _ hs _ _ _
    refine ⟨[], List.Pairwise.nil, by simp, fun x hx => ?_⟩
    simp only [List.sum_nil] at hs
    exact absurd (card_eq_zero.mp hs.symm ▸ hx) (notMem_empty x)
  | cons s rest ih =>
    intro H W hH hW hs hsd hWc hfill
    simp only [List.sum_cons, List.map_cons] at hs hWc
    obtain ⟨C, hCH, hCc⟩ := exists_subset_card_eq (show s ≤ H.card by omega)
    have hsd0 := hsd s List.mem_cons_self
    obtain ⟨V, hVW, hVc, hOk⟩ := hfill s List.mem_cons_self C (hCH.trans hH) hCc W hW
      (by omega)
    obtain ⟨L, hLp, hLS, hLc⟩ := ih (H \ C) (W \ V) (sdiff_subset.trans hH)
      (sdiff_subset.trans hW) (by rw [card_sdiff_of_subset hCH]; omega)
      (fun t ht => hsd t (List.mem_cons_of_mem _ ht))
      (by rw [card_sdiff_of_subset hVW]; omega)
      (fun t ht => hfill t (List.mem_cons_of_mem _ ht))
    have hCV : Disjoint C V :=
      disjoint_of_subset_left (hCH.trans hH) (disjoint_of_subset_right (hVW.trans hW) hdisj)
    refine ⟨(C ∪ V) :: L, List.pairwise_cons.mpr ⟨fun S hS => ?_, hLp⟩, ?_, ?_⟩
    · refine disjoint_of_subset_right (hLS S hS).2.1 ?_
      rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
      refine ⟨⟨disjoint_sdiff, disjoint_of_subset_left (hCH.trans hH)
        (disjoint_of_subset_right (sdiff_subset.trans hW) hdisj)⟩,
        ⟨disjoint_of_subset_right (sdiff_subset.trans hH)
          (disjoint_of_subset_left (hVW.trans hW) hdisj.symm), disjoint_sdiff⟩⟩
    · intro S hS
      rcases List.mem_cons.mp hS with rfl | hS
      · refine ⟨by rw [card_union_of_disjoint hCV]; omega, union_subset_union hCH hVW, hOk⟩
      · obtain ⟨h1, h2, h3⟩ := hLS S hS
        exact ⟨h1, h2.trans (union_subset_union sdiff_subset sdiff_subset), h3⟩
    · intro x hx
      by_cases hxC : x ∈ C
      · exact ⟨C ∪ V, List.mem_cons_self, mem_union_left _ hxC⟩
      · obtain ⟨S, hS, hxS⟩ := hLc x (mem_sdiff.mpr ⟨hx, hxC⟩)
        exact ⟨S, List.mem_cons_of_mem _ hS, hxS⟩


/-! ### The constant-residue `p`-block -/

section PBlock

variable {p q a b t : ℕ}

/-- **`pBlock_good`.** Let `p ≠ q` be primes, `a ≥ 1`, `n = p ^ a q ^ b`. A set `S` of `p`
elements of `[1, (n - 1) / 2]`, all `≡ t ≢ 0 (mod p)`, with `q ∤ Σ S` and `p² ∤ Σ S`, is a good
`p`-block of `T_n` (`gcd(Σ, n) = p`), whose arc lengths are exactly `S`. -/
theorem pBlock_good (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (ha : 1 ≤ a) {S : Finset ℕ}
    (hcard : S.card = p) (hmem : ∀ x ∈ S, 1 ≤ x ∧ x ≤ (p ^ a * q ^ b - 1) / 2)
    (hres : ∀ x ∈ S, x % p = t % p) (ht : ¬ p ∣ t) (hqS : ¬ q ∣ ∑ x ∈ S, x)
    (hpS : ¬ p ^ 2 ∣ ∑ x ∈ S, x) :
    ∃ B : Block (p ^ a * q ^ b), B.d = p ∧ B.Good ∧ ∀ x, (∃ r, B.step r = x) ↔ x ∈ S := by
  have h : 0 < S.card ∧ S.card ∣ p ^ a * q ^ b :=
    ⟨by rw [hcard]; exact hp.pos, by rw [hcard]; exact (dvd_pow_self p (by omega)).mul_right _⟩
  refine ⟨setBlock _ S h, by rw [setBlock_d, hcard], setBlock_good (t := t) h hmem
    (by rw [hcard]; exact hres) ?_ ?_, setBlock_range h⟩
  · rw [hcard, Nat.coprime_comm]; exact (Nat.Prime.coprime_iff_not_dvd hp).mpr ht
  · rw [hcard]
    refine gcd_eq_prime_of hp (fun hd => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp
      (hp.dvd_of_dvd_pow hd))) ha (dvd_sum_of_const hcard hres) (Or.inl hpS)
      (Nat.Coprime.pow_right _ ((Nat.coprime_comm).mp
        ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqS)))

/-- A block made of `j` multiples of `q` (the hole lifts `Hs`) and units `Us` has `q ∤ Σ` as soon
as `q ∤ Σ Us`. -/
theorem not_dvd_sum_of_holes {Hs Us : Finset ℕ} (hd : Disjoint Hs Us) (hH : ∀ x ∈ Hs, q ∣ x)
    (hU : ¬ q ∣ ∑ x ∈ Us, x) : ¬ q ∣ ∑ x ∈ Hs ∪ Us, x := by
  rw [sum_union hd]
  exact fun h => hU ((Nat.dvd_add_right (dvd_sum hH)).mp h)

/-- With a single unit (`p - j = 1`) the condition `q ∤ Σ` is automatic. -/
theorem not_dvd_sum_of_one_unit {u : ℕ} (hu : ¬ q ∣ u) : ¬ q ∣ ∑ x ∈ ({u} : Finset ℕ), x := by
  rwa [sum_singleton]

end PBlock

/-! ### Lemma PL and the depth lemma -/

section PFill

/-- If `m ∣ a + x` then `x` lies in the class `-a` modulo `m`. -/
theorem mod_eq_of_dvd_add {m a x : ℕ} (hm : 0 < m) (h : m ∣ a + x) :
    x % m = (m - a % m) % m := by
  have e := (Nat.dvd_iff_mod_eq_zero).mp h
  rw [Nat.add_mod] at e
  have h1 := Nat.mod_lt a hm
  have h2 := Nat.mod_lt x hm
  generalize a % m = u at *
  generalize x % m = v at *
  rcases Nat.eq_zero_or_pos u with h0 | h0
  · subst h0
    rw [zero_add, Nat.mod_eq_of_lt h2] at e
    rw [e, Nat.sub_zero, Nat.mod_self]
  · rw [Nat.mod_eq_of_lt (by omega : m - u < m)]
    rcases Nat.lt_or_ge (u + v) m with h3 | h3
    · rw [Nat.mod_eq_of_lt h3] at e; omega
    · rw [Nat.mod_eq_sub_mod h3, Nat.mod_eq_of_lt (by omega)] at e; omega

/-- **Lemma PL / depth lemma.** Let `W` be a pool in which at most `cq` elements share a class
modulo `q` and at most `cp` elements share a class modulo `p²`. If `|W| ≥ k + cq + cp`
(`k ≥ 1`), then for every base sum `σ` some `k`-subset `V ⊆ W` has `q ∤ σ + Σ V` and
`p² ∤ σ + Σ V`: take any `k - 1` elements, then a last one outside the single bad class modulo
`q` and the single bad class modulo `p²`. -/
theorem exists_pFill {p q k cq cp σ : ℕ} (hq : 0 < q) (hp : 0 < p) {W : Finset ℕ} (hk : 1 ≤ k)
    (hW : k + cq + cp ≤ W.card) (hcq : ∀ r, (W.filter (· % q = r)).card ≤ cq)
    (hcp : ∀ r, (W.filter (· % (p ^ 2) = r)).card ≤ cp) :
    ∃ V ⊆ W, V.card = k ∧ ¬ q ∣ σ + ∑ x ∈ V, x ∧ ¬ p ^ 2 ∣ σ + ∑ x ∈ V, x := by
  classical
  obtain ⟨V₀, hV₀W, hV₀c⟩ := exists_subset_card_eq (show k - 1 ≤ W.card by omega)
  set τ := σ + ∑ x ∈ V₀, x
  have hp2 : 0 < p ^ 2 := pow_pos hp 2
  set R := W \ V₀
  have hRc : cq + cp + 1 ≤ R.card := by rw [card_sdiff_of_subset hV₀W]; omega
  have hsub : R.filter (fun x => q ∣ τ + x ∨ p ^ 2 ∣ τ + x) ⊆
      W.filter (· % q = (q - τ % q) % q) ∪
        W.filter (· % (p ^ 2) = (p ^ 2 - τ % p ^ 2) % p ^ 2) := by
    intro x hx
    obtain ⟨hxR, hx'⟩ := mem_filter.mp hx
    have hxW := (mem_sdiff.mp hxR).1
    rcases hx' with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨hxW, mod_eq_of_dvd_add hq h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hxW, mod_eq_of_dvd_add hp2 h⟩)
  have hbad := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (hcq _) (hcp _)))
  obtain ⟨x, hxR, hxg⟩ : ∃ x ∈ R, ¬ (q ∣ τ + x ∨ p ^ 2 ∣ τ + x) := by
    by_contra hno
    have hall : ∀ x ∈ R, q ∣ τ + x ∨ p ^ 2 ∣ τ + x := fun x hx => by
      by_contra h
      exact hno ⟨x, hx, h⟩
    rw [filter_true_of_mem hall] at hbad
    omega
  obtain ⟨hxW, hxV⟩ := mem_sdiff.mp hxR
  refine ⟨insert x V₀, insert_subset hxW hV₀W, by rw [card_insert_of_notMem hxV]; omega, ?_⟩
  rw [sum_insert hxV, show σ + (x + ∑ y ∈ V₀, y) = τ + x by ring]
  exact not_or.mp hxg

/-- **Tiling a class of hole lifts by `p`-blocks.** The chunks (of hole lifts, multiples of `q`)
of the prescribed sizes are completed by units of the pool `U` to blocks of size `p` with
`q ∤ Σ` and `p² ∤ Σ`, provided the pool exceeds the total demand plus the class bounds. -/
theorem exists_pTiling {p q cq cp : ℕ} (hq : 0 < q) (hp : 0 < p) {H U : Finset ℕ}
    (hdisj : Disjoint H U) (sizes : List ℕ) (hsum : sizes.sum = H.card)
    (hsz : ∀ s ∈ sizes, s < p)
    (hU : (sizes.map (p - ·)).sum + (cq + cp) ≤ U.card)
    (hcq : ∀ r, (U.filter (· % q = r)).card ≤ cq)
    (hcp : ∀ r, (U.filter (· % (p ^ 2) = r)).card ≤ cp) :
    ∃ L : List (Finset ℕ), L.Pairwise Disjoint ∧
      (∀ S ∈ L, S.card = p ∧ S ⊆ H ∪ U ∧ ¬ q ∣ ∑ x ∈ S, x ∧ ¬ p ^ 2 ∣ ∑ x ∈ S, x) ∧
      ∀ x ∈ H, ∃ S ∈ L, x ∈ S := by
  classical
  obtain ⟨L, hLp, hLS, hLc⟩ := exists_tiling (d := p) (E := cq + cp)
    (fun S => ¬ q ∣ ∑ x ∈ S, x ∧ ¬ p ^ 2 ∣ ∑ x ∈ S, x) hdisj sizes H U subset_rfl subset_rfl
    hsum (fun s hs => (hsz s hs).le) hU (fun s hs C hC _ W' hW' hW'c => by
      obtain ⟨V, hVW, hVc, h1, h2⟩ := exists_pFill (σ := ∑ x ∈ C, x) (k := p - s) hq hp
        (by have := hsz s hs; omega) (by omega)
        (fun r => (card_le_card (filter_subset_filter _ hW')).trans (hcq r))
        (fun r => (card_le_card (filter_subset_filter _ hW')).trans (hcp r))
      have hCV : Disjoint C V := disjoint_of_subset_left hC
        (disjoint_of_subset_right (hVW.trans hW') hdisj)
      exact ⟨V, hVW, hVc, by rw [sum_union hCV]; exact ⟨h1, h2⟩⟩)
  exact ⟨L, hLp, fun S hS => ⟨(hLS S hS).1, (hLS S hS).2.1, (hLS S hS).2.2⟩, hLc⟩

end PFill

/-! ### `D(Q)^holes` and completing a decomposition with holes -/

section Fill

/-- **`D(Q)^holes`.** For `Q = q ^ b` the empty family is a decomposition of `T_Q` with holes
`q ∣ y`: every non-unit of `T_Q` is a multiple of `q`. -/
def holesBase (q b : ℕ) (hq : q.Prime) : PDecomp (q ^ b) (fun y => q ∣ y) where
  ι := Empty
  blk := Empty.elim
  good := fun i => i.elim
  cov := fun _ _ hx hnq => absurd ((Nat.Coprime.pow_right b
    ((Nat.coprime_comm).mp ((Nat.Prime.coprime_iff_not_dvd hq).mpr hnq)))) hx
  disj := fun i => i.elim

theorem holesBase_not_uses (q b : ℕ) (hq : q.Prime) (y : ℕ) : ¬ (holesBase q b hq).Uses y :=
  fun ⟨i, _, _⟩ => i.elim

/-- **Completing a decomposition with holes.** A decomposition with holes `Hol` of `T_n`
together with a pairwise disjoint family of good blocks, given by their sets of arc lengths,
disjoint from the old arc lengths and covering every non-unit hole, is a decomposition of
`T_n`; its arc lengths are the old ones and those of the family. -/
theorem exists_decomp_of_fill {n : ℕ} {Hol : ℕ → Prop} (D : PDecomp n Hol)
    (L : List (Finset ℕ)) (hpw : L.Pairwise Disjoint)
    (hblk : ∀ S ∈ L, ∃ B : Block n, B.Good ∧ ∀ x, (∃ r, B.step r = x) ↔ x ∈ S)
    (hdisj : ∀ S ∈ L, ∀ x ∈ S, ¬ D.Uses x)
    (hcov : ∀ x ∈ Icc 1 ((n - 1) / 2), ¬ Nat.Coprime x n → Hol x → ∃ S ∈ L, x ∈ S) :
    ∃ D' : Decomp n, ∀ y, D'.Uses y ↔ D.Uses y ∨ ∃ S ∈ L, y ∈ S := by
  classical
  have hb : ∀ i : Fin L.length, ∃ B : Block n, B.Good ∧ ∀ x, (∃ r, B.step r = x) ↔ x ∈ L.get i :=
    fun i => hblk _ (List.get_mem _ _)
  choose G hGg hGr using hb
  refine ⟨{ ι := D.ι ⊕ Fin L.length
            blk := fun o => o.elim D.blk G
            good := fun o => by cases o with
              | inl i => exact D.good i
              | inr j => exact hGg j
            cov := fun x hx hxn => ?_
            disj := ?_ }, fun y => ?_⟩
  · by_cases hH : Hol x
    · obtain ⟨S, hS, hxS⟩ := hcov x hx hxn hH
      obtain ⟨j, rfl⟩ := List.get_of_mem hS
      obtain ⟨r, hr⟩ := (hGr j x).mpr hxS
      exact ⟨Sum.inr j, r, hr⟩
    · obtain ⟨i, r, hr⟩ := D.cov x hx hxn hH
      exact ⟨Sum.inl i, r, hr⟩
  · intro o o' r r' h
    cases o with
    | inl i =>
      cases o' with
      | inl i' => exact congrArg Sum.inl (D.disj i i' r r' h)
      | inr j' =>
        exact absurd ⟨i, r, rfl⟩ (hdisj _ (List.get_mem _ _) _ ((hGr j' _).mp ⟨r', h.symm⟩))
    | inr j =>
      cases o' with
      | inl i' =>
        exact absurd ⟨i', r', rfl⟩ (hdisj _ (List.get_mem _ _) _ ((hGr j _).mp ⟨r, h⟩))
      | inr j' =>
        have hm := (hGr j _).mp ⟨r, rfl⟩
        have hm' := (hGr j' _).mp ⟨r', h.symm⟩
        by_contra hne
        have hjj : j ≠ j' := fun e => hne (by rw [e])
        have hd := List.pairwise_iff_getElem.mp hpw
        rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hjj) with hlt | hlt
        · exact disjoint_left.mp (hd j j' j.isLt j'.isLt hlt) hm hm'
        · exact disjoint_left.mp (hd j' j j'.isLt j.isLt hlt) hm' hm
  · constructor
    · rintro ⟨o, r, hr⟩
      cases o with
      | inl i => exact Or.inl ⟨i, r, hr⟩
      | inr j => exact Or.inr ⟨_, List.get_mem _ _, (hGr j y).mp ⟨r, hr⟩⟩
    · rintro (⟨i, r, hr⟩ | ⟨S, hS, hyS⟩)
      · exact ⟨Sum.inl i, r, hr⟩
      · obtain ⟨j, rfl⟩ := List.get_of_mem hS
        obtain ⟨r, hr⟩ := (hGr j y).mpr hyS
        exact ⟨Sum.inr j, r, hr⟩

end Fill

/-! ### Supply conditions: slopes and exceptions -/

section Thresholds

/-- **(iii), `PL1`.** The slope `R (1/2 - 1/(2p)) - 3/(2(p - 1))` of `PL1` in `N` is positive,
i.e. `3 p < R (p - 1)²`, for `R ≥ 2` (`R ≥ 4` when `p = 3`). -/
theorem PL1_slope_pos {p R : ℕ} (hp : 3 ≤ p) (hR : 2 ≤ R) (h3 : p = 3 → 4 ≤ R) :
    3 * p < R * (p - 1) ^ 2 := by
  rcases (show p = 3 ∨ 4 ≤ p by omega) with h | h
  · subst h; have := h3 rfl; norm_num; omega
  · obtain ⟨s, rfl⟩ : ∃ s, p = s + 4 := ⟨p - 4, by omega⟩
    rw [show s + 4 - 1 = s + 3 by omega]
    have h1 := Nat.mul_le_mul_right ((s + 3) ^ 2) hR
    have h2 : (s + 3) ^ 2 = s * s + 6 * s + 9 := by ring
    omega

/-- **(iii), `FB`.** The slope `(f_r - 1)(1 - 1/p) - (3 + h_r)/(p - 1)` of `FB` is positive, i.e.
`p (3 + h_r) < (f_r - 1)(p - 1)²`, when `h_r ≥ 1` and `f_r ≥ 2 h_r + 1` (`q ≥ 3`) and, for
`p = 3` (so `q ≥ 5`), `f_r ≥ 4 h_r + 2`. -/
theorem FB_slope_pos {p fr hr : ℕ} (hp : 3 ≤ p) (hh : 1 ≤ hr) (hf : 2 * hr + 1 ≤ fr)
    (h3 : p = 3 → 4 * hr + 2 ≤ fr) : p * (3 + hr) < (fr - 1) * (p - 1) ^ 2 := by
  rcases (show p = 3 ∨ 4 ≤ p by omega) with h | h
  · subst h; have := h3 rfl; norm_num; omega
  · obtain ⟨s, rfl⟩ : ∃ s, p = s + 4 := ⟨p - 4, by omega⟩
    rw [show s + 4 - 1 = s + 3 by omega]
    have h1 : (s + 4) * (3 + hr) ≤ (s + 4) * (4 * hr) := Nat.mul_le_mul_left _ (by omega)
    have h2 : 2 * hr * (3 * (s + 3)) ≤ 2 * hr * ((s + 3) ^ 2) :=
      Nat.mul_le_mul_left _ (by rw [pow_two]; exact Nat.mul_le_mul_right _ (by omega))
    have h4 : 2 * hr * ((s + 3) ^ 2) ≤ (fr - 1) * (s + 3) ^ 2 :=
      Nat.mul_le_mul_right _ (by omega)
    have e1 : (s + 4) * (4 * hr) = 4 * (hr * s) + 16 * hr := by ring
    have e2 : 2 * hr * (3 * (s + 3)) = 6 * (hr * s) + 18 * hr := by ring
    omega

/-- The finite exceptions `EXC_H` of Lemma H (§10), each `n = Q P` with both exponents `≥ 2`. -/
def EXC_H : List ℕ :=
  [225, 441, 675, 1089, 1125, 1225, 1323, 1521, 2025, 2601, 3025, 3249, 4225, 4761, 5929]

/-- Every entry of `EXC_H` is a product of two prime powers with exponents `≥ 2`, the smaller
first. -/
theorem EXC_H_shape : EXC_H = [3 ^ 2 * 5 ^ 2, 3 ^ 2 * 7 ^ 2, 3 ^ 3 * 5 ^ 2, 3 ^ 2 * 11 ^ 2,
    3 ^ 2 * 5 ^ 3, 5 ^ 2 * 7 ^ 2, 3 ^ 3 * 7 ^ 2, 3 ^ 2 * 13 ^ 2, 3 ^ 4 * 5 ^ 2, 3 ^ 2 * 17 ^ 2,
    5 ^ 2 * 11 ^ 2, 3 ^ 2 * 19 ^ 2, 5 ^ 2 * 13 ^ 2, 3 ^ 2 * 23 ^ 2, 7 ^ 2 * 11 ^ 2] := by
  decide

end Thresholds

end AutoMath.OpenDiscovery.AllOdd
