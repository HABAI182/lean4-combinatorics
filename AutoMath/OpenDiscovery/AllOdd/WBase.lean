import AutoMath.OpenDiscovery.AllOdd.Holes
import AutoMath.OpenDiscovery.AllOdd.ZoneW

/-!
# The two-prime bases `W(q; P)`, `q ∈ {3, 5, 7}` (Section 5; Lemmas S and G)

For `P = p ^ a` (`p ≠ q` odd primes) the base `W(q; P)` is a decomposition of `T_{P q}` made of

* the M-block of Theorem `M_P` on the row `v = 1` of `T_q` (protected by Lemmas Z3/Z5/Z7,
  `ZoneW.lean`), which takes every multiple of `q`;
* constant-residue `q`-blocks: in each class `t ∈ [1, q - 1]` modulo `q` the multiples of `p`
  left by the M-block are chunked and completed by units `> X_q` of the same class
  (`X₃ = 19`, `X₅ = 32`, `X₇ = 5`), with `p ∤ Σ` (Subset Lemmas A/B).

## Main results

* `qBlock_good` — `q` elements of `[1, (q P - 1) / 2]`, all `≡ t ≢ 0 (mod q)`, with `p ∤ Σ`,
  form a good `q`-block of `T_{q P}`.
* `exists_decomp_of_tiles` — the M-block and the tiles form a decomposition.
* `exists_plan_generic`, `exists_plan_five_three`, `exists_plan_seven_three` — chunk plans with
  `p ∤ q - s`; `exists_class_tiles` — **Lemma S** for one class (supply versus demand, via the
  CRT count `card_crt_le` and the M-block count `card_used_cls`).
* `exists_W_decomp` — `W(q; P)`: every arc length is in the M-block, a multiple of `p`, or `> X`
  (so no filler is a unit `≤ X`).
* **Lemma G.** `W_three`: `Inv_P(3 P)` with anchor `(1, 2)`, spare `4`, and class spares for
  `INTRO(5)` (`p ≠ 5`) and `INTRO(7)` (`p ≠ 7`), for all `P` with `3 P ∉ {75, 147, 375}`;
  `W_five`: `Inv_P(5 P)` with anchor `(1, 2)` or `(4, 8)`, spare `3` or `7`, and a class spare
  for `INTRO(7)` when `p = 3`, for `5 P ∉ {45, 135, 245, 405, 1215}`; `W_seven`:
  `Inv_P(7 · 3 ^ a)` with anchor `(2, 4)` and spare `5` for `a ≥ 5`.
-/

namespace AutoMath.OpenDiscovery.AllOdd

open Finset AutoMath.OpenDiscovery.SquareFree

/-! ### The constant-residue `q`-block -/

/-- **`qBlock_good`.** For primes `q ≠ p` and `a ≥ 1`, a set `S` of `q` elements of
`[1, (q p ^ a - 1) / 2]`, all `≡ t ≢ 0 (mod q)`, with `p ∤ Σ S`, is a good `q`-block of
`T_{q p ^ a}` whose arc lengths are exactly `S`. (`p ∤ Σ` only depends on the units of `S`:
`not_dvd_sum_of_holes`.) -/
theorem qBlock_good {q p a t : ℕ} (hq : q.Prime) (hp : p.Prime) (hpq : p ≠ q) {S : Finset ℕ}
    (hcard : S.card = q) (hmem : ∀ x ∈ S, 1 ≤ x ∧ x ≤ (q * p ^ a - 1) / 2)
    (hres : ∀ x ∈ S, x % q = t % q) (ht : ¬ q ∣ t) (hpS : ¬ p ∣ ∑ x ∈ S, x) :
    ∃ B : Block (q * p ^ a), B.d = q ∧ B.Good ∧ ∀ x, (∃ r, B.step r = x) ↔ x ∈ S := by
  have h : 0 < S.card ∧ S.card ∣ q * p ^ a :=
    ⟨by rw [hcard]; exact hq.pos, by rw [hcard]; exact dvd_mul_right q _⟩
  refine ⟨setBlock _ S h, by rw [setBlock_d, hcard], setBlock_good (t := t) h hmem
    (by rw [hcard]; exact hres) ?_ ?_, setBlock_range h⟩
  · rw [hcard, Nat.coprime_comm]; exact (Nat.Prime.coprime_iff_not_dvd hq).mpr ht
  · rw [hcard, show q * p ^ a = q ^ 1 * p ^ a by ring]
    exact gcd_eq_prime_of hq (fun hd => hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp
      (hq.dvd_of_dvd_pow hd)).symm) le_rfl (dvd_sum_of_const hcard hres) (Or.inr rfl)
      (Nat.Coprime.pow_right _ ((Nat.coprime_comm).mp
        ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpS)))

/-! ### Assembling `W(q; P)` from an M-block and tiles -/

section WAssembly

variable {q p a : ℕ}

theorem tile_card_pos {L : List (Finset ℕ)} {S : Finset ℕ} (hS : S ∈ L)
    (hL : ∀ S ∈ L, S.card = q) (hq : q.Prime) (n : ℕ) (hqn : q ∣ n) :
    0 < S.card ∧ S.card ∣ n := by
  rw [hL S hS]; exact ⟨hq.pos, hqn⟩

/-- Every multiple of `q` in `[1, (P q - 1) / 2]` is an arc length of the M-block. -/
theorem IsMBlock.mem_of_dvd {P : ℕ} {B : Block (P * q)} {Sf Sb : Finset ℕ}
    (hB : IsMBlock q P 1 B Sf Sb) {x : ℕ} (hx1 : 1 ≤ x)
    (hx : x ≤ (P * q - 1) / 2) (hqx : q ∣ x) : x ∈ B.range := by
  obtain ⟨c, rfl⟩ := hqx
  have hc1 : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · subst h; omega
    · exact h
  have hcK : c ≤ (P - 1) / 2 := by
    by_contra hc
    have h3 : P ≤ 2 * c := by omega
    have : P * q ≤ 2 * c * q := Nat.mul_le_mul_right q h3
    have : 2 * c * q = q * c * 2 := by ring
    have := Nat.div_mul_le_self (P * q - 1) 2
    omega
  exact (Nat.mul_comm c q) ▸ hB.mul_mem_range hc1 hcK

/-- The set of a tile index. -/
def tileSet (L : ℕ → List (Finset ℕ)) (j : Σ t : Fin q, Fin (L t).length) : Finset ℕ :=
  (L j.1).get j.2

theorem tileSet_mem (L : ℕ → List (Finset ℕ)) (j : Σ t : Fin q, Fin (L t).length) :
    tileSet L j ∈ L j.1 := List.get_mem _ _

/-- The `q`-blocks of the tiles. -/
noncomputable def tileBlk (hq : q.Prime) (n : ℕ) (hqn : q ∣ n) (L : ℕ → List (Finset ℕ))
    (hL : ∀ t, ∀ S ∈ L t, S.card = q) (j : Σ t : Fin q, Fin (L t).length) : Block n :=
  setBlock n (tileSet L j) (tile_card_pos (tileSet_mem L j) (hL j.1) hq n hqn)

theorem tileBlk_mem {hq : q.Prime} {n : ℕ} {hqn : q ∣ n} {L : ℕ → List (Finset ℕ)}
    {hL : ∀ t, ∀ S ∈ L t, S.card = q} (j : Σ t : Fin q, Fin (L t).length) (x : ℕ) :
    (∃ r, (tileBlk hq n hqn L hL j).step r = x) ↔ x ∈ tileSet L j :=
  setBlock_range _ x

/-- **Assembly of `W(q; P)`.** The M-block `B` (covering the multiples of `q`) together with
tiles `L t` of constant residue `t` modulo `q` covering the multiples of `p` outside `B` is a
decomposition of `T_{P q}`, whose arc lengths are those of `B` and of the tiles. -/
theorem exists_decomp_of_tiles (hq : q.Prime) (hp : p.Prime) (hpq : p ≠ q)
    {B : Block (p ^ a * q)} {Sf Sb : Finset ℕ} (hB : IsMBlock q (p ^ a) 1 B Sf Sb)
    (L : ℕ → List (Finset ℕ)) (hpw : ∀ t, (L t).Pairwise Disjoint)
    (hL : ∀ t, ∀ S ∈ L t, S.card = q ∧ ¬ p ∣ ∑ x ∈ S, x ∧ ∀ x ∈ S,
      1 ≤ x ∧ x ≤ (p ^ a * q - 1) / 2 ∧ x % q = t ∧ ¬ q ∣ x ∧ x ∉ B.range)
    (hcov : ∀ x, 1 ≤ x → x ≤ (p ^ a * q - 1) / 2 → p ∣ x → ¬ q ∣ x → x ∉ B.range →
      ∃ S ∈ L (x % q), x ∈ S) :
    ∃ D : Decomp (p ^ a * q), ∀ y, D.Uses y → y ∈ B.range ∨ ∃ t, ∃ S ∈ L t, y ∈ S := by
  classical
  have hqn : q ∣ p ^ a * q := dvd_mul_left q _
  have hLc : ∀ t, ∀ S ∈ L t, S.card = q := fun t S hS => (hL t S hS).1
  let G := tileBlk hq (p ^ a * q) hqn L hLc
  have hGgood : ∀ j, (G j).Good := by
    intro j
    obtain ⟨hc, hsum, hx⟩ := hL j.1 _ (tileSet_mem L j)
    obtain ⟨x₀, hx₀⟩ : (tileSet L j).Nonempty := by rw [← card_pos, hc]; exact hq.pos
    obtain ⟨-, -, hx₀t, hx₀q, -⟩ := hx x₀ hx₀
    refine setBlock_good (t := j.1) _ (fun x hx' => ⟨(hx x hx').1, (hx x hx').2.1⟩)
      (fun x hx' => by rw [hc, (hx x hx').2.2.1, Nat.mod_eq_of_lt j.1.isLt]) ?_ ?_
    · rw [hc, ← hx₀t, Nat.coprime_comm]
      refine (Nat.Prime.coprime_iff_not_dvd hq).mpr fun h => hx₀q ?_
      exact (Nat.dvd_mod_iff (dvd_refl q)).mp h
    · rw [hc, show p ^ a * q = q ^ 1 * p ^ a by ring]
      refine gcd_eq_prime_of hq (fun h => hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp
        (hq.dvd_of_dvd_pow h)).symm) le_rfl (dvd_sum_of_const hc (t := j.1) fun x hx' => ?_)
        (Or.inr rfl) (Nat.Coprime.pow_right _ ((Nat.coprime_comm).mp
          ((Nat.Prime.coprime_iff_not_dvd hp).mpr hsum)))
      rw [(hx x hx').2.2.1, Nat.mod_eq_of_lt j.1.isLt]
  have hmemG : ∀ j r, (G j).step r ∈ tileSet L j := fun j r =>
    (tileBlk_mem j _).mp ⟨r, rfl⟩
  refine ⟨{ ι := Option (Σ t : Fin q, Fin (L t).length)
            blk := fun o => o.elim B G
            good := fun o => by cases o with
              | none => exact hB.good
              | some j => exact hGgood j
            cov := ?_
            disj := ?_ }, ?_⟩
  · intro x hx hxn
    obtain ⟨hx1, hx2⟩ := mem_Icc.mp hx
    by_cases hBx : x ∈ B.range
    · obtain ⟨r, hr⟩ := hBx
      exact ⟨none, r, hr⟩
    have hdiv : q ∣ x ∨ p ∣ x := by
      by_contra hc
      rw [not_or] at hc
      refine hxn (Nat.Coprime.mul_right (Nat.Coprime.pow_right _ ?_) ?_)
      · exact (Nat.coprime_comm).mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hc.2)
      · exact (Nat.coprime_comm).mp ((Nat.Prime.coprime_iff_not_dvd hq).mpr hc.1)
    rcases hdiv with hqx | hpx
    · exact absurd (hB.mem_of_dvd hx1 hx2 hqx) hBx
    · by_cases hqx : q ∣ x
      · exact absurd (hB.mem_of_dvd hx1 hx2 hqx) hBx
      obtain ⟨S, hS, hxS⟩ := hcov x hx1 hx2 hpx hqx hBx
      obtain ⟨i, rfl⟩ := List.get_of_mem hS
      obtain ⟨r, hr⟩ := (tileBlk_mem (hq := hq) (hqn := hqn) (hL := hLc)
        ⟨⟨x % q, Nat.mod_lt _ hq.pos⟩, i⟩ x).mpr hxS
      exact ⟨some ⟨⟨x % q, Nat.mod_lt _ hq.pos⟩, i⟩, r, hr⟩
  · intro o o' r r' h
    cases o with
    | none =>
      cases o' with
      | none => rfl
      | some j' =>
        exfalso
        have := ((hL j'.1 _ (tileSet_mem L j')).2.2 _ (hmemG j' r')).2.2.2.2
        exact this ⟨r, h⟩
    | some j =>
      cases o' with
      | none =>
        exfalso
        have := ((hL j.1 _ (tileSet_mem L j)).2.2 _ (hmemG j r)).2.2.2.2
        exact this ⟨r', h.symm⟩
      | some j' =>
        change (G j).step r = (G j').step r' at h
        have hx := (hL j.1 _ (tileSet_mem L j)).2.2 _ (hmemG j r)
        have hx' := (hL j'.1 _ (tileSet_mem L j')).2.2 _ (hmemG j' r')
        rw [h] at hx
        obtain ⟨t, i⟩ := j
        obtain ⟨t', i'⟩ := j'
        have htt : t = t' := Fin.ext (hx.2.2.1.symm.trans hx'.2.2.1)
        subst htt
        by_contra hne
        have hii : i ≠ i' := fun e => hne (by rw [e])
        have hd := List.pairwise_iff_getElem.mp (hpw t) 
        have hm := hmemG ⟨t, i⟩ r
        have hm' := hmemG ⟨t, i'⟩ r'
        change (G ⟨t, i⟩).step r = (G ⟨t, i'⟩).step r' at h
        rw [h] at hm
        rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hii) with hlt | hlt
        · exact disjoint_left.mp (hd i i' i.isLt i'.isLt hlt) hm hm'
        · exact disjoint_left.mp (hd i' i i'.isLt i.isLt hlt) hm' hm
  · rintro y ⟨o, r, hr⟩
    cases o with
    | none => exact Or.inl ⟨r, hr⟩
    | some j => exact Or.inr ⟨j.1, _, tileSet_mem L j, hr ▸ hmemG j r⟩

end WAssembly


/-! ### Chunk plans -/

section Plans

/-- The fillers needed by a list of chunk sizes for blocks of size `q`. -/
def needs (q : ℕ) (sizes : List ℕ) : ℕ := (sizes.map (q - ·)).sum

/-- A chunk plan for `h` multiples: sizes summing to `h`, each in `[1, q - 1]` with `p ∤ q - s`,
needing at most `h / (q - 1) + c` fillers. -/
def IsPlan (q p c h : ℕ) (sizes : List ℕ) : Prop :=
  sizes.sum = h ∧ (∀ s ∈ sizes, 1 ≤ s ∧ s < q ∧ ¬ p ∣ q - s) ∧ needs q sizes ≤ h / (q - 1) + c

theorem needs_append (q : ℕ) (A B : List ℕ) : needs q (A ++ B) = needs q A + needs q B := by
  simp [needs]

theorem needs_replicate (q j s : ℕ) : needs q (List.replicate j s) = j * (q - s) := by
  simp [needs, List.map_replicate, List.sum_replicate]

theorem isPlan_of {q p c h j : ℕ} (T : List ℕ) (hq : 2 ≤ q) (hp1 : ¬ p ∣ 1)
    (hT : ∀ s ∈ T, 1 ≤ s ∧ s < q ∧ ¬ p ∣ q - s) (hsum : j * (q - 1) + T.sum = h)
    (hneed : j + needs q T ≤ h / (q - 1) + c) :
    IsPlan q p c h (List.replicate j (q - 1) ++ T) := by
  refine ⟨?_, fun s hs => ?_, ?_⟩
  · rw [List.sum_append, List.sum_replicate, smul_eq_mul, ← hsum]
  · rcases List.mem_append.mp hs with hs | hs
    · rw [(List.eq_of_mem_replicate hs)]
      exact ⟨by omega, by omega, by rwa [show q - (q - 1) = 1 by omega]⟩
    · exact hT s hs
  · rw [needs_append, needs_replicate, show q - (q - 1) = 1 by omega, mul_one]
    exact hneed

/-- Plans when `p ∤ k` for every `k ∈ [1, q - 1]` (e.g. `q < p`): full chunks plus one
partial chunk, `c = q - 1`. -/
theorem exists_plan_generic {q p : ℕ} (hq : 2 ≤ q) (hp : ∀ k, 1 ≤ k → k < q → ¬ p ∣ k)
    (h : ℕ) : ∃ sizes, IsPlan q p (q - 1) h sizes := by
  have hp1 := hp 1 le_rfl (by omega)
  rcases Nat.eq_zero_or_pos (h % (q - 1)) with hr | hr
  · refine ⟨_, isPlan_of (j := h / (q - 1)) [] hq hp1 (by simp) ?_ ?_⟩
    · have := Nat.div_add_mod h (q - 1)
      rw [List.sum_nil, add_zero, mul_comm]; omega
    · simp [needs]
  · refine ⟨_, isPlan_of (j := h / (q - 1)) [h % (q - 1)] hq hp1 ?_ ?_ ?_⟩
    · intro s hs
      rw [List.mem_singleton.mp hs]
      have := Nat.mod_lt h (show 0 < q - 1 by omega)
      exact ⟨hr, by omega, hp _ (by omega) (by omega)⟩
    · have := Nat.div_add_mod h (q - 1)
      rw [List.sum_singleton, mul_comm]; omega
    · have := Nat.mod_lt h (show 0 < q - 1 by omega)
      simp [needs]; omega

/-- Plans for `q = 5`, `p = 3`: sizes in `{1, 3, 4}`, `c = 8`. -/
theorem exists_plan_five_three (h : ℕ) : ∃ sizes, IsPlan 5 3 8 h sizes := by
  have e := Nat.div_add_mod h 4
  have hlt := Nat.mod_lt h (show 0 < 4 by omega)
  have key : ∀ T : List ℕ, (∀ s ∈ T, 1 ≤ s ∧ s < 5 ∧ ¬ 3 ∣ 5 - s) → T.sum = h % 4 →
      needs 5 T ≤ 8 → ∃ sizes, IsPlan 5 3 8 h sizes := fun T hT hs hn =>
    ⟨_, isPlan_of (j := h / 4) T (by norm_num) (by norm_num) hT
      (by simp only [Nat.reduceSub]; omega) (by simp only [Nat.reduceSub]; omega)⟩
  rcases (show h % 4 = 0 ∨ h % 4 = 1 ∨ h % 4 = 2 ∨ h % 4 = 3 by omega) with hr | hr | hr | hr
  · exact key [] (by simp) (by simp [hr]) (by simp [needs])
  · exact key [1] (by decide) (by simp [hr]) (by decide)
  · exact key [1, 1] (by decide) (by simp [hr]) (by decide)
  · exact key [3] (by decide) (by simp [hr]) (by decide)

/-- Plans for `q = 7`, `p = 3`, `h ≠ 1`: sizes in `{2, 3, 5, 6}`, `c = 10`. -/
theorem exists_plan_seven_three {h : ℕ} (h1 : h ≠ 1) : ∃ sizes, IsPlan 7 3 10 h sizes := by
  have e := Nat.div_add_mod h 6
  have hlt := Nat.mod_lt h (show 0 < 6 by omega)
  have key : ∀ (j : ℕ) (T : List ℕ), (∀ s ∈ T, 1 ≤ s ∧ s < 7 ∧ ¬ 3 ∣ 7 - s) →
      j * 6 + T.sum = h → j + needs 7 T ≤ h / 6 + 10 → ∃ sizes, IsPlan 7 3 10 h sizes :=
    fun j T hT hs hn => ⟨_, isPlan_of (j := j) T (by norm_num) (by norm_num) hT hs hn⟩
  rcases (show h % 6 = 0 ∨ h % 6 = 1 ∨ h % 6 = 2 ∨ h % 6 = 3 ∨ h % 6 = 4 ∨ h % 6 = 5 by omega)
    with hr | hr | hr | hr | hr | hr
  · exact key (h / 6) [] (by simp) (by simp; omega) (by simp [needs])
  · have : 1 ≤ h / 6 := by omega
    exact key (h / 6 - 1) [5, 2] (by decide) (by simp; omega) (by simp [needs]; omega)
  · exact key (h / 6) [2] (by decide) (by simp; omega) (by simp [needs])
  · exact key (h / 6) [3] (by decide) (by simp; omega) (by simp [needs])
  · exact key (h / 6) [2, 2] (by decide) (by simp; omega) (by simp [needs])
  · exact key (h / 6) [5] (by decide) (by simp; omega) (by simp [needs])

end Plans


/-! ### Counting the classes -/

section Counting

/-- The integers of `[1, kn]` congruent to `t` modulo `q`. -/
def cls (kn q t : ℕ) : Finset ℕ := (Icc 1 kn).filter (fun x => x % q = t)

theorem mem_cls {kn q t x : ℕ} : x ∈ cls kn q t ↔ (1 ≤ x ∧ x ≤ kn) ∧ x % q = t := by
  simp [cls]

theorem card_cls_ge {q K kn t : ℕ} (ht1 : 1 ≤ t) (htq : t < q) (hkn : q * K ≤ kn) :
    K ≤ (cls kn q t).card := by
  have hsub : (range K).image (fun c => t + q * c) ⊆ cls kn q t := by
    intro x hx
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hx
    have hc' := mem_range.mp hc
    have : q * (c + 1) ≤ q * K := Nat.mul_le_mul_left q hc'
    rw [mul_add, mul_one] at this
    refine mem_cls.mpr ⟨⟨by omega, by omega⟩, ?_⟩
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt htq]
  have hinj : Function.Injective (fun c => t + q * c) := fun c c' h => by
    have : q * c = q * c' := by simpa using h
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  have := card_le_card hsub
  rwa [card_image_of_injective _ hinj, card_range] at this

theorem card_small_le {q t X kn : ℕ} :
    ((cls kn q t).filter (· ≤ X)).card ≤ X / q + 1 := by
  have := card_le_card_of_injOn (fun x => x / q) (s := (cls kn q t).filter (· ≤ X))
    (t := range (X / q + 1))
    (fun x hx => by
      have := (mem_filter.mp (mem_coe.mp hx)).2
      exact mem_coe.mpr (mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right this))))
    (fun x hx y hy h => by
      have hx' := (mem_cls.mp (mem_filter.mp (mem_coe.mp hx)).1).2
      have hy' := (mem_cls.mp (mem_filter.mp (mem_coe.mp hy)).1).2
      have e1 := Nat.div_add_mod x q
      have e2 := Nat.div_add_mod y q
      simp only at h
      rw [h, hx'] at e1
      rw [hy'] at e2
      omega)
  rwa [card_range] at this

/-- **CRT count.** At most `kn / (p q) + 1` integers of `[1, kn]` lie in a given class modulo
`q` and a given class modulo `p`, for coprime `p, q`. -/
theorem card_crt_le {p q kn t c : ℕ} (hpq : Nat.Coprime p q) :
    ((Icc 1 kn).filter (fun x => x % q = t ∧ x % p = c)).card ≤ kn / (p * q) + 1 := by
  have := card_le_card_of_injOn (fun x => x / (p * q))
    (s := (Icc 1 kn).filter (fun x => x % q = t ∧ x % p = c)) (t := range (kn / (p * q) + 1))
    (fun x hx => by
      have := (mem_Icc.mp (mem_filter.mp (mem_coe.mp hx)).1).2
      exact mem_coe.mpr (mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right this))))
    (fun x hx y hy h => by
      obtain ⟨-, hxq, hxp⟩ := mem_filter.mp (mem_coe.mp hx)
      obtain ⟨-, hyq, hyp⟩ := mem_filter.mp (mem_coe.mp hy)
      have hm : x ≡ y [MOD p * q] :=
        (Nat.modEq_and_modEq_iff_modEq_mul hpq).mp ⟨hxp.trans hyp.symm, hxq.trans hyq.symm⟩
      have e1 := Nat.div_add_mod x (p * q)
      have e2 := Nat.div_add_mod y (p * q)
      simp only at h
      unfold Nat.ModEq at hm
      rw [h, hm] at e1
      omega)
  rwa [card_range] at this

theorem bwdLift_one_mod {q c : ℕ} (hq : 2 ≤ q) (hc : 1 ≤ c) : bwdLift q 1 c % q = q - 1 := by
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  unfold bwdLift
  rw [show (c' + 1) * q - 1 = (q - 1) + q * c' by rw [add_mul, one_mul, mul_comm]; omega,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

theorem fwdLift_one_mod {q c : ℕ} (hq : 2 ≤ q) : fwdLift q 1 c % q = 1 := by
  unfold fwdLift
  rw [mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

open Classical in
/-- The M-block of `W(q; P)` uses at most `(K + 3) / 2` integers of a class `t ≢ 0`, and none
unless `t ≡ ±1 (mod q)`. -/
theorem card_used_cls {q P kn t : ℕ} {B : Block (P * q)} {Sf Sb : Finset ℕ}
    (hB : IsMBlock q P 1 B Sf Sb) (hq : 3 ≤ q) (ht1 : 1 ≤ t) :
    ((cls kn q t).filter (· ∈ B.range)).card ≤ ((P - 1) / 2 + 3) / 2 ∧
      (t ≠ 1 → t ≠ q - 1 → ((cls kn q t).filter (· ∈ B.range)).card = 0) := by
  classical
  have hcases : ∀ x ∈ (cls kn q t).filter (· ∈ B.range),
      (t = 1 ∧ x ∈ Sf.image (fwdLift q 1)) ∨ (t = q - 1 ∧ x ∈ Sb.image (bwdLift q 1)) := by
    intro x hx
    obtain ⟨hxc, hxB⟩ := mem_filter.mp hx
    have hxt := (mem_cls.mp hxc).2
    rcases (hB.range_iff x).mp hxB with ⟨c, -, -, rfl⟩ | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
    · rw [Nat.mul_mod_left] at hxt; omega
    · exact Or.inl ⟨by rw [← hxt, fwdLift_one_mod (by omega)], mem_image_of_mem _ hc⟩
    · have := (mem_Icc.mp (hB.bwd_sub hc)).1
      exact Or.inr ⟨by rw [← hxt, bwdLift_one_mod (by omega) this], mem_image_of_mem _ hc⟩
  refine ⟨?_, fun h1 h2 => card_eq_zero.mpr (eq_empty_of_forall_notMem fun x hx => ?_)⟩
  · by_cases h1 : t = 1
    · refine (card_le_card (t := Sf.image (fwdLift q 1)) (fun x hx => ?_)).trans
        (card_image_le.trans hB.card_fwd_le)
      rcases hcases x hx with h | h
      · exact h.2
      · omega
    · refine (card_le_card (t := Sb.image (bwdLift q 1)) (fun x hx => ?_)).trans
        (card_image_le.trans hB.card_bwd_le)
      rcases hcases x hx with h | h
      · exact absurd h.1 h1
      · exact h.2
  · rcases hcases x hx with h | h
    · exact h1 h.1
    · exact h2 h.1

end Counting


/-! ### Tiling one class modulo `q` -/

section ClassTiling

/-- **Tiling one class (Lemma S).** Let `t ∈ [1, q - 1]` and let `Used` be the integers taken by
the M-block. The multiples of `p` of `cls kn q t` outside `Used` are tiled by `q`-sets of
constant residue `t` with sum prime to `p`, completed by units `> X` outside `Used`, provided
the supply `A` of the class beats the demand of a chunk plan. -/
theorem exists_class_tiles {q p kn X t A c : ℕ} (hq : q.Prime) (hp : p.Prime) (hpq : p ≠ q)
    (Used : ℕ → Prop) [DecidablePred Used] (ht1 : 1 ≤ t) (htq : t < q)
    (hA : A + ((cls kn q t).filter (· ≤ X)).card + ((cls kn q t).filter Used).card ≤
      (cls kn q t).card)
    (hsup : kn / (p * q) + 1 + (kn / (p * q) + 1) / (q - 1) + c + 1 ≤ A)
    (hplan : ∀ h ≤ kn / (p * q) + 1, (∃ sizes, IsPlan q p c h sizes) ∨
      (h = 1 ∧ kn / (p * q) + 2 < A ∧ q + 1 ≤ A)) :
    ∃ L : List (Finset ℕ), L.Pairwise Disjoint ∧
      (∀ S ∈ L, S.card = q ∧ ¬ p ∣ ∑ x ∈ S, x ∧ ∀ x ∈ S,
        1 ≤ x ∧ x ≤ kn ∧ x % q = t ∧ ¬ q ∣ x ∧ ¬ Used x ∧ (p ∣ x ∨ X < x)) ∧
      ∀ x, 1 ≤ x → x ≤ kn → x % q = t → p ∣ x → ¬ Used x → ∃ S ∈ L, x ∈ S := by
  classical
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  set Hs := (cls kn q t).filter (fun x => p ∣ x ∧ ¬ Used x) with hHs
  set Us := (cls kn q t).filter (fun x => ¬ p ∣ x ∧ ¬ Used x ∧ X < x) with hUs
  set hm := kn / (p * q) + 1 with hhm
  have hHc : Hs.card ≤ hm := by
    refine (card_le_card fun x hx => ?_).trans (card_crt_le (t := t) (c := 0) hcop)
    obtain ⟨hxc, hxp, -⟩ := mem_filter.mp hx
    obtain ⟨hx1, hxt⟩ := mem_cls.mp hxc
    exact mem_filter.mpr ⟨mem_Icc.mpr hx1, hxt, Nat.mod_eq_zero_of_dvd hxp⟩
  have hUc : A ≤ Us.card + Hs.card := by
    have hsub : cls kn q t ⊆ (((cls kn q t).filter (· ≤ X) ∪ (cls kn q t).filter Used) ∪ Hs)
        ∪ Us := by
      intro x hx
      by_cases h1 : x ≤ X
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hx, h1⟩)))
      by_cases h2 : Used x
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx, h2⟩)))
      by_cases h3 : p ∣ x
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx, h3, h2⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨hx, h3, h2, by omega⟩)
    have := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _))
    omega
  have hdisj : Disjoint Hs Us := disjoint_filter.mpr fun x _ h1 h2 => h2.1 h1.1
  have hUnit : ∀ x ∈ Us, ¬ p ∣ x := fun x hx => (mem_filter.mp hx).2.1
  have hprops : ∀ S ⊆ Hs ∪ Us, ∀ x ∈ S,
      1 ≤ x ∧ x ≤ kn ∧ x % q = t ∧ ¬ q ∣ x ∧ ¬ Used x ∧ (p ∣ x ∨ X < x) := by
    intro S hS x hx
    have hxt : ∀ {Q : ℕ → Prop} [DecidablePred Q], x ∈ (cls kn q t).filter Q →
        1 ≤ x ∧ x ≤ kn ∧ x % q = t ∧ ¬ q ∣ x := fun h => by
      obtain ⟨⟨h1, h2⟩, h3⟩ := mem_cls.mp (mem_filter.mp h).1
      exact ⟨h1, h2, h3, fun hd => by rw [Nat.mod_eq_zero_of_dvd hd] at h3; omega⟩
    rcases mem_union.mp (hS hx) with h | h
    · obtain ⟨a1, a2, a3, a4⟩ := hxt h
      exact ⟨a1, a2, a3, a4, (mem_filter.mp h).2.2, Or.inl (mem_filter.mp h).2.1⟩
    · obtain ⟨a1, a2, a3, a4⟩ := hxt h
      exact ⟨a1, a2, a3, a4, (mem_filter.mp h).2.2.1, Or.inr (mem_filter.mp h).2.2.2⟩
  have hsumC : ∀ C ⊆ Hs, p ∣ ∑ x ∈ C, x := fun C hC =>
    dvd_sum fun x hx => (mem_filter.mp (hC hx)).2.1
  have hOk : ∀ C ⊆ Hs, ∀ V ⊆ Us, ¬ p ∣ ∑ x ∈ V, x → ¬ p ∣ ∑ x ∈ C ∪ V, x := by
    intro C hC V hV hVs hd
    rw [sum_union (disjoint_of_subset_left hC (disjoint_of_subset_right hV hdisj))] at hd
    exact hVs ((Nat.dvd_add_right (hsumC C hC)).mp hd)
  have hcovH : ∀ x, 1 ≤ x → x ≤ kn → x % q = t → p ∣ x → ¬ Used x → x ∈ Hs := fun x h1 h2 h3
    h4 h5 => mem_filter.mpr ⟨mem_cls.mpr ⟨⟨h1, h2⟩, h3⟩, h4, h5⟩
  rcases hplan Hs.card hHc with ⟨sizes, hsum, hsz, hneed⟩ | ⟨h1, hA2, hA3⟩
  · have hq2 := hq.two_le
    obtain ⟨L, hLp, hLS, hLc⟩ := exists_tiling (d := q) (E := 1) (fun S => ¬ p ∣ ∑ x ∈ S, x)
      hdisj sizes Hs Us subset_rfl subset_rfl hsum (fun s hs => (hsz s hs).2.1.le)
      (by
        have : Hs.card / (q - 1) ≤ hm / (q - 1) := Nat.div_le_div_right hHc
        unfold needs at hneed
        omega)
      (fun s hs C hC hCc W' hW' hW'c => by
        obtain ⟨V, hVW, hVc, hVs⟩ := exists_subset_not_dvd hp (k := q - s)
          (by have := (hsz s hs).2.1; omega) hW'c (fun x hx => hUnit x (hW' hx))
          (Or.inl (hsz s hs).2.2)
        exact ⟨V, hVW, hVc, hOk C hC V (hVW.trans hW') hVs⟩)
    refine ⟨L, hLp, fun S hS => ⟨(hLS S hS).1, (hLS S hS).2.2, hprops S (hLS S hS).2.1⟩,
      fun x h1 h2 h3 h4 h5 => hLc x (hcovH x h1 h2 h3 h4 h5)⟩
  · -- a single multiple: `q - 1` fillers from a pool meeting two classes modulo `p`
    have hUs : hm + 1 ≤ Us.card := by omega
    obtain ⟨x₀, hx₀⟩ : Us.Nonempty := by rw [← card_pos]; omega
    have hmix : ∃ x ∈ Us, ∃ y ∈ Us, x % p ≠ y % p := by
      by_contra hno
      push Not at hno
      have : Us.card ≤ hm := by
        refine (card_le_card fun x hx => ?_).trans (card_crt_le (t := t) (c := x₀ % p) hcop)
        obtain ⟨hxc, -⟩ := mem_filter.mp hx
        obtain ⟨hx1, hxt⟩ := mem_cls.mp hxc
        exact mem_filter.mpr ⟨mem_Icc.mpr hx1, hxt, hno x hx x₀ hx₀⟩
      omega
    obtain ⟨V, hVU, hVc, hVs⟩ := exists_subset_not_dvd hp (k := q - 1)
      (by have := hq.two_le; omega) (by have := hq.two_le; omega) hUnit (Or.inr hmix)
    have hcard : (Hs ∪ V).card = q := by
      rw [card_union_of_disjoint (disjoint_of_subset_right hVU hdisj), h1, hVc]
      have := hq.two_le; omega
    refine ⟨[Hs ∪ V], List.pairwise_singleton _ _, fun S hS => ?_, fun x h1' h2 h3 h4 h5 =>
      ⟨Hs ∪ V, List.mem_singleton_self _, mem_union_left _ (hcovH x h1' h2 h3 h4 h5)⟩⟩
    rw [List.mem_singleton.mp hS]
    exact ⟨hcard, hOk Hs subset_rfl V hVU hVs, hprops _ (union_subset_union subset_rfl hVU)⟩

end ClassTiling


/-! ### The base `W(q; P)` -/

section WBase

open Classical in
/-- **`W(q; P)`.** An M-block of `W(q; P)` (on the row `1` of `T_q`) and, for every class
`t ∈ [1, q - 1]`, enough units above `X` give a decomposition of `T_{P q}`, every arc length of
which is in the M-block, a multiple of `p`, or `> X`. -/
theorem exists_W_decomp {q p a X c : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) (hp : p.Prime) (hpq : p ≠ q)
    {B : Block (p ^ a * q)} {Sf Sb : Finset ℕ} (hB : IsMBlock q (p ^ a) 1 B Sf Sb)
    (hP : Odd (p ^ a))
    (hsup : (p ^ a * q - 1) / 2 / (p * q) + 1 + ((p ^ a * q - 1) / 2 / (p * q) + 1) / (q - 1) +
      c + 1 + (X / q + 1) + ((p ^ a - 1) / 2 + 3) / 2 ≤ (p ^ a - 1) / 2)
    (hplan : ∀ h ≤ (p ^ a * q - 1) / 2 / (p * q) + 1, (∃ sizes, IsPlan q p c h sizes) ∨
      (h = 1 ∧ (p ^ a * q - 1) / 2 / (p * q) + 2 + (X / q + 1) + ((p ^ a - 1) / 2 + 3) / 2 <
        (p ^ a - 1) / 2 ∧ q + 1 + (X / q + 1) + ((p ^ a - 1) / 2 + 3) / 2 ≤ (p ^ a - 1) / 2)) :
    ∃ D : Decomp (p ^ a * q), ∀ y, D.Uses y → y ∈ B.range ∨ p ∣ y ∨ X < y := by
  have hqK : q * ((p ^ a - 1) / 2) ≤ (p ^ a * q - 1) / 2 := by
    obtain ⟨j, hj⟩ := hP
    have hKj : (p ^ a - 1) / 2 = j := by rw [hj]; omega
    have e : p ^ a * q = 2 * (q * j) + q := by rw [hj]; ring
    rw [hKj, e]
    omega
  generalize hkn : (p ^ a * q - 1) / 2 = kn at hsup hplan hqK
  generalize hK : (p ^ a - 1) / 2 = K at hsup hplan hqK
  have hcls : ∀ t, 1 ≤ t → t < q → ∃ L : List (Finset ℕ), L.Pairwise Disjoint ∧
      (∀ S ∈ L, S.card = q ∧ ¬ p ∣ ∑ x ∈ S, x ∧ ∀ x ∈ S,
        1 ≤ x ∧ x ≤ kn ∧ x % q = t ∧ ¬ q ∣ x ∧ ¬ x ∈ B.range ∧ (p ∣ x ∨ X < x)) ∧
      ∀ x, 1 ≤ x → x ≤ kn → x % q = t → p ∣ x → ¬ x ∈ B.range → ∃ S ∈ L, x ∈ S := by
    intro t ht1 htq
    have h1 := card_cls_ge (kn := kn) ht1 htq hqK
    have h2 := card_small_le (q := q) (t := t) (X := X) (kn := kn)
    have h3 := (card_used_cls (kn := kn) hB hq3 ht1).1
    rw [hK] at h3
    have hf0 := Nat.zero_le (kn / (p * q))
    have hg0 := Nat.zero_le ((kn / (p * q) + 1) / (q - 1))
    refine exists_class_tiles (A := K - (X / q + 1) - (K + 3) / 2) (c := c) hq hp hpq
      (· ∈ B.range) ht1 htq
      (by omega) (by omega) fun h hh => ?_
    rcases hplan h hh with h' | ⟨e1, e2, e3⟩
    · exact Or.inl h'
    · exact Or.inr ⟨e1, by omega, by omega⟩
  have hcls' : ∀ t, ∃ L : List (Finset ℕ), L.Pairwise Disjoint ∧
      (∀ S ∈ L, S.card = q ∧ ¬ p ∣ ∑ x ∈ S, x ∧ ∀ x ∈ S,
        1 ≤ x ∧ x ≤ kn ∧ x % q = t ∧ ¬ q ∣ x ∧ ¬ x ∈ B.range ∧ (p ∣ x ∨ X < x)) ∧
      (1 ≤ t → t < q →
        ∀ x, 1 ≤ x → x ≤ kn → x % q = t → p ∣ x → ¬ x ∈ B.range → ∃ S ∈ L, x ∈ S) := by
    intro t
    by_cases ht : 1 ≤ t ∧ t < q
    · obtain ⟨L, h1, h2, h3⟩ := hcls t ht.1 ht.2
      exact ⟨L, h1, h2, fun _ _ => h3⟩
    · exact ⟨[], List.Pairwise.nil, by simp, fun h1 h2 => absurd ⟨h1, h2⟩ ht⟩
  choose L hLp hLS hLc using hcls'
  obtain ⟨D, hD⟩ := exists_decomp_of_tiles hq hp hpq hB L hLp
    (fun t S hS => ⟨(hLS t S hS).1, (hLS t S hS).2.1, fun x hx =>
      let h := (hLS t S hS).2.2 x hx; ⟨h.1, hkn ▸ h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩⟩)
    (fun x h1 h2 h3 h4 h5 => hLc (x % q) (by
        by_contra h0
        exact h4 (Nat.dvd_of_mod_eq_zero (by omega)))
      (Nat.mod_lt _ hq.pos) x h1 (hkn ▸ h2) rfl h3 h5)
  refine ⟨D, fun y hy => ?_⟩
  rcases hD y hy with h | ⟨t, S, hS, hyS⟩
  · exact Or.inl h
  · exact Or.inr ((hLS t S hS).2.2 y hyS).2.2.2.2.2

end WBase

/-! ### Lemma G: the invariants of the bases -/

section LemmaG

theorem fold_eq_self {n x : ℕ} (h : 2 * x < n) : SquareFree.fold n x = x := by
  unfold SquareFree.fold
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem isPlan_mono {q p c c' h : ℕ} {sizes : List ℕ} (hs : IsPlan q p c h sizes) (hc : c ≤ c') :
    IsPlan q p c' h sizes :=
  ⟨hs.1, hs.2.1, hs.2.2.trans (by omega)⟩

theorem not_dvd_of_lt {p y : ℕ} (hy0 : 0 < y) (hy : y < p) : ¬ p ∣ y := fun h => by
  have := Nat.le_of_dvd hy0 h
  omega

theorem not_dvd_two_pow {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (k : ℕ) : ¬ p ∣ 2 ^ k := fun h =>
  hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))

theorem not_dvd_prime {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r) : ¬ p ∣ r :=
  fun h => hpr ((Nat.prime_dvd_prime_iff_eq hp hr).mp h)

theorem classOK_five_of {n v r : ℕ} (hr : n % 5 = r)
    (h : ((v : ℕ) : ZMod 5) * ((r : ℕ) : ZMod 5)⁻¹ = 4) : ClassOK 5 n v :=
  Or.inl ⟨rfl, by rw [← ZMod.natCast_mod n 5, hr]; exact h⟩

theorem classOK_seven_of {n v r : ℕ} (hr : n % 7 = r)
    (h : ((v : ℕ) : ZMod 7) * ((r : ℕ) : ZMod 7)⁻¹ = 1 ∨
      ((v : ℕ) : ZMod 7) * ((r : ℕ) : ZMod 7)⁻¹ = 2 ∨
      ((v : ℕ) : ZMod 7) * ((r : ℕ) : ZMod 7)⁻¹ = 5) : ClassOK 7 n v :=
  Or.inr (Or.inl ⟨rfl, by rw [← ZMod.natCast_mod n 7, hr]; exact h⟩)

/-- The invariant from a decomposition with a free anchor pair `u, u₂ = 2u` (`4u < n`) and a
free spare `v < 11`. -/
def invP_of_free {n : ℕ} (D : Decomp n) (u v : ℕ) (h4 : 4 * u < n) (hu : D.IsFree u)
    (hu2 : D.IsFree (2 * u)) (hv : D.IsFree v) (h0 : 1 ≤ u) (hvu : v ≠ u) (hvu2 : v ≠ 2 * u)
    (hv11 : v < 11) : InvP n where
  decomp := D
  u := u
  v := v
  g? := none
  hu := hu
  hu' := by rw [fold_eq_self (by omega)]; exact hu2
  huu' := by rw [fold_eq_self (by omega)]; omega
  hv := hv
  hvu := hvu
  hvu' := by rw [fold_eq_self (by omega)]; exact hvu2
  hg := fun _ h => by cases h
  hsafe := spareSafe_of_spareSafeP (spareSafeP_of_lt_eleven none ⟨by
    by_contra h0'
    exact (Decomp.isFree_iff.mp hv).1.not_gt (by omega), hv11⟩)

theorem invP_of_free_u {n : ℕ} (D : Decomp n) (u v : ℕ) (h4 : 4 * u < n) (hu : D.IsFree u)
    (hu2 : D.IsFree (2 * u)) (hv : D.IsFree v) (h0 : 1 ≤ u) (hvu : v ≠ u) (hvu2 : v ≠ 2 * u)
    (hv11 : v < 11) :
    (invP_of_free D u v h4 hu hu2 hv h0 hvu hvu2 hv11).u = u ∧
      (invP_of_free D u v h4 hu hu2 hv h0 hvu hvu2 hv11).v = v ∧
      (invP_of_free D u v h4 hu hu2 hv h0 hvu hvu2 hv11).decomp = D ∧
      (invP_of_free D u v h4 hu hu2 hv h0 hvu hvu2 hv11).PowSafe :=
  ⟨rfl, rfl, rfl, spareSafeP_of_lt_eleven none ⟨(Decomp.isFree_iff.mp hv).1, hv11⟩⟩

/-- A class spare from a free row outside `{u, 2u}`. -/
theorem hasClassSpare_of {n : ℕ} {D : Decomp n} {u P' v : ℕ} (h4 : 4 * u < n)
    (hv : D.IsFree v) (h1 : v ≠ u) (h2 : v ≠ 2 * u) (h : ClassOK P' n v) :
    HasClassSpare D u P' :=
  ⟨v, hv, h1, by rw [fold_eq_self (by omega)]; exact h2, h⟩

/-- **`W(7; 3 ^ a)`, `a ≥ 5`.** `Inv_P(7 · 3 ^ a)` with anchor `(2, 4)` and spare `5`. -/
theorem W_seven {a : ℕ} (ha : 5 ≤ a) :
    ∃ I : InvP (7 * 3 ^ a), I.u = 2 ∧ I.v = 5 ∧ I.PowSafe := by
  rw [show 7 * 3 ^ a = 3 ^ a * 7 from mul_comm _ _]
  have hP : Odd (3 ^ a) := Odd.pow ⟨1, rfl⟩
  have hPb : 3 ^ a = 243 ∨ 729 ≤ 3 ^ a := by
    rcases (show a = 5 ∨ 6 ≤ a by omega) with h | h
    · subst h; norm_num
    · exact Or.inr (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) h))
  have hp7 : Nat.Prime 7 := by decide
  have h7 : ¬ 7 ∣ 3 ^ a := fun h => absurd ((Nat.prime_dvd_prime_iff_eq hp7
    Nat.prime_three).mp (hp7.dvd_of_dvd_pow h)) (by norm_num)
  obtain ⟨B, Sf, Sb, hB, -, -, h2, h4, h5⟩ := zone_seven (3 ^ a) hP (by omega) h7
  obtain ⟨D, hD⟩ := exists_W_decomp (X := 5) (c := 10) hp7 (by norm_num)
    Nat.prime_three (by norm_num) hB hP (by omega) (fun h hh => by
      by_cases h1 : h = 1
      · exact Or.inr ⟨h1, by omega, by omega⟩
      · exact Or.inl (exists_plan_seven_three h1))
  have hfree : ∀ y, 1 ≤ y → y ≤ 5 → y ∉ B.range → ¬ 3 ∣ y → D.IsFree y :=
    fun y h1 h2' hB' h3 => Decomp.isFree_iff.mpr ⟨h1, by omega, fun hu => by
      rcases hD y hu with h | h | h
      · exact hB' h
      · exact h3 h
      · omega⟩
  have := invP_of_free_u D 2 5 (by omega) (hfree 2 (by norm_num) (by norm_num) h2 (by norm_num))
    (hfree 4 (by norm_num) (by norm_num) h4 (by norm_num))
    (hfree 5 (by norm_num) (by norm_num) h5 (by norm_num)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  exact ⟨_, this.1, this.2.1, this.2.2.2⟩

/-- **`W(3; P)`, Lemma G (G1 + G2).** For `P = p ^ a` (`p ≥ 5` prime, `a ≥ 2`) with
`3 P ∉ {75, 147, 375}`: `Inv_P(3 P)` with anchor `(1, 2)` and spare `4`, together with a class
spare for `INTRO(5)` (`p ≠ 5`) and for `INTRO(7)` (`p ≠ 7`) among the units `≤ 19`. -/
theorem W_three {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) (ha : 2 ≤ a)
    (hexc : 3 * p ^ a ≠ 75 ∧ 3 * p ^ a ≠ 147 ∧ 3 * p ^ a ≠ 375) :
    ∃ I : InvP (3 * p ^ a), I.u = 1 ∧ I.v = 4 ∧ I.PowSafe ∧
      (p ≠ 5 → HasClassSpare I.decomp I.u 5) ∧ (p ≠ 7 → HasClassSpare I.decomp I.u 7) := by
  rw [show 3 * p ^ a = p ^ a * 3 from mul_comm _ _] at hexc ⊢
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
  have hn : 4 * 1 < p ^ a * 3 := by omega
  have hpow : ∀ k, 1 ≤ 2 ^ k → 2 ^ k ≤ 19 → D.IsFree (2 ^ k) := fun k h1 h2 =>
    hfree _ h1 h2 (fun h => absurd ((Nat.prime_dvd_prime_iff_eq Nat.prime_three
      Nat.prime_two).mp (Nat.prime_three.dvd_of_dvd_pow h)) (by norm_num))
      (not_dvd_two_pow hp hp2 k)
  have hf1 : D.IsFree 1 := hfree 1 le_rfl (by norm_num) (by norm_num) (not_dvd_of_lt one_pos
    (by omega))
  have hf2 : D.IsFree 2 := hpow 1 (by norm_num) (by norm_num)
  have hf4 : D.IsFree 4 := hpow 2 (by norm_num) (by norm_num)
  have hf8 : D.IsFree 8 := hpow 3 (by norm_num) (by norm_num)
  have hf16 : D.IsFree 16 := hpow 4 (by norm_num) (by norm_num)
  obtain ⟨hu, hv, hdec, hps⟩ := invP_of_free_u D 1 4 hn hf1 hf2 hf4 le_rfl (by norm_num)
    (by norm_num) (by norm_num)
  refine ⟨_, hu, hv, hps, fun hp5' => ?_, fun hp7' => ?_⟩
  · rw [hu, hdec]
    have h5 : ¬ 5 ∣ p ^ a * 3 := fun h => by
      rcases (Nat.Prime.dvd_mul (by decide)).mp h with h | h
      · exact hp5' ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp
          ((show Nat.Prime 5 by decide).dvd_of_dvd_pow h)).symm
      · omega
    have hr := Nat.mod_lt (p ^ a * 3) (show 0 < 5 by norm_num)
    have hr0 : (p ^ a * 3) % 5 ≠ 0 := fun h => h5 (Nat.dvd_of_mod_eq_zero h)
    rcases (show (p ^ a * 3) % 5 = 1 ∨ (p ^ a * 3) % 5 = 2 ∨ (p ^ a * 3) % 5 = 3 ∨
        (p ^ a * 3) % 5 = 4 by omega) with h | h | h | h
    · exact hasClassSpare_of hn hf4 (by norm_num) (by norm_num)
        (classOK_five_of h (by decide +kernel))
    · exact hasClassSpare_of hn hf8 (by norm_num) (by norm_num)
        (classOK_five_of h (by decide +kernel))
    · by_cases hp7 : p = 7
      · have hf17 : D.IsFree 17 := hfree 17 (by norm_num) (by norm_num) (by norm_num)
          (not_dvd_prime hp (by decide) (by omega))
        exact hasClassSpare_of hn hf17 (by norm_num) (by norm_num)
          (classOK_five_of h (by decide +kernel))
      · have hf7 : D.IsFree 7 := hfree 7 (by norm_num) (by norm_num) (by norm_num)
          (not_dvd_prime hp (by decide) hp7)
        exact hasClassSpare_of hn hf7 (by norm_num) (by norm_num)
          (classOK_five_of h (by decide +kernel))
    · exact hasClassSpare_of hn hf16 (by norm_num) (by norm_num)
        (classOK_five_of h (by decide +kernel))
  · rw [hu, hdec]
    have h7 : ¬ 7 ∣ p ^ a * 3 := fun h => by
      rcases (Nat.Prime.dvd_mul (by decide)).mp h with h | h
      · exact hp7' ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp
          ((show Nat.Prime 7 by decide).dvd_of_dvd_pow h)).symm
      · omega
    have hr := Nat.mod_lt (p ^ a * 3) (show 0 < 7 by norm_num)
    have hr0 : (p ^ a * 3) % 7 ≠ 0 := fun h => h7 (Nat.dvd_of_mod_eq_zero h)
    rcases (show (p ^ a * 3) % 7 = 1 ∨ (p ^ a * 3) % 7 = 2 ∨ (p ^ a * 3) % 7 = 3 ∨
        (p ^ a * 3) % 7 = 4 ∨ (p ^ a * 3) % 7 = 5 ∨ (p ^ a * 3) % 7 = 6 by omega)
      with h | h | h | h | h | h
    · exact hasClassSpare_of hn hf8 (by norm_num) (by norm_num)
        (classOK_seven_of h (by decide +kernel))
    · exact hasClassSpare_of hn hf16 (by norm_num) (by norm_num)
        (classOK_seven_of h (by decide +kernel))
    · exact hasClassSpare_of hn hf8 (by norm_num) (by norm_num)
        (classOK_seven_of h (by decide +kernel))
    · exact hasClassSpare_of hn hf4 (by norm_num) (by norm_num)
        (classOK_seven_of h (by decide +kernel))
    · exact hasClassSpare_of hn hf4 (by norm_num) (by norm_num)
        (classOK_seven_of h (by decide +kernel))
    · exact hasClassSpare_of hn hf16 (by norm_num) (by norm_num)
        (classOK_seven_of h (by decide +kernel))

/-- **`W(5; P)`, Lemma G.** For `P = p ^ a` (`p ≠ 5` odd prime, `a ≥ 2`) with
`5 P ∉ {45, 135, 245, 405, 1215}`: `Inv_P(5 P)` with anchor `(1, 2)` or `(4, 8)` and spare `3`
or `7`, together with a class spare for `INTRO(7)` when `P = 3 ^ a`. -/
theorem W_five {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5) (ha : 2 ≤ a)
    (hexc : 5 * p ^ a ≠ 45 ∧ 5 * p ^ a ≠ 135 ∧ 5 * p ^ a ≠ 245 ∧ 5 * p ^ a ≠ 405 ∧
      5 * p ^ a ≠ 1215) :
    ∃ I : InvP (5 * p ^ a), (I.u = 1 ∨ I.u = 4) ∧ (I.v = 3 ∨ I.v = 7) ∧ I.PowSafe ∧
      (p = 3 → HasClassSpare I.decomp I.u 7) := by
  rw [show 5 * p ^ a = p ^ a * 5 from mul_comm _ _] at hexc ⊢
  have hP : Odd (p ^ a) := (hp.odd_of_ne_two hp2).pow
  have hcases : (p = 3 ∧ 729 ≤ p ^ a) ∨ (p = 7 ∧ 343 ≤ p ^ a) ∨ (11 ≤ p ∧ 121 ≤ p ^ a) := by
    have := hp.two_le
    rcases (show p = 3 ∨ p = 4 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 ∨ 11 ≤ p by omega)
      with h | h | h | h | h | h | h | h
    · subst h
      rcases (show a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ 6 ≤ a by omega) with h | h | h | h | h
      · subst h; norm_num at hexc
      · subst h; norm_num at hexc
      · subst h; norm_num at hexc
      · subst h; norm_num at hexc
      · exact Or.inl ⟨rfl, le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)⟩
    · exact absurd (h ▸ hp) (by decide)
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
  have hp5' : Nat.Prime 5 := by decide
  have h5P : ¬ 5 ∣ p ^ a := fun h => hp5 ((Nat.prime_dvd_prime_iff_eq hp5' hp).mp
    (hp5'.dvd_of_dvd_pow h)).symm
  obtain ⟨B, Sf, Sb, hB, h1B, h4B, hrow, -, -⟩ := zone_five (p ^ a) hP (by omega) h5P
  have hrow' : ∀ x, x ≤ 32 → x % 5 = 2 ∨ x % 5 = 3 → x ∉ B.range := by
    intro x hx hx5
    refine hrow x (mem_lifts.mpr ?_)
    rcases hx5 with h | h
    · exact Or.inl ⟨x / 5, by omega, by unfold fwdLift; omega⟩
    · exact Or.inr ⟨(x + 2) / 5, by omega, by omega, by unfold bwdLift; omega⟩
  obtain ⟨D, hD⟩ := exists_W_decomp (X := 32) (c := 8) hp5' (by norm_num) hp hp5 hB hP
    (by
      have hd := Nat.div_mul_le_self ((p ^ a * 5 - 1) / 2) (p * 5)
      generalize (p ^ a * 5 - 1) / 2 / (p * 5) = D0 at hd ⊢
      generalize p ^ a = P at hd hcases ⊢
      rcases hcases with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨h1, h⟩
      · omega
      · omega
      · have := Nat.mul_le_mul_left D0 (show 11 * 5 ≤ p * 5 by omega)
        omega)
    (fun h _ => by
      rcases hcases with ⟨rfl, -⟩ | ⟨h7, -⟩ | ⟨h11, -⟩
      · exact Or.inl (exists_plan_five_three h)
      · obtain ⟨sz, hsz⟩ := exists_plan_generic (q := 5) (p := p) (by norm_num)
          (fun k hk1 hk2 => not_dvd_of_lt (by omega) (by omega)) h
        exact Or.inl ⟨sz, isPlan_mono hsz (by norm_num)⟩
      · obtain ⟨sz, hsz⟩ := exists_plan_generic (q := 5) (p := p) (by norm_num)
          (fun k hk1 hk2 => not_dvd_of_lt (by omega) (by omega)) h
        exact Or.inl ⟨sz, isPlan_mono hsz (by norm_num)⟩)
  have hfree : ∀ y, 1 ≤ y → y ≤ 32 → y ∉ B.range → ¬ p ∣ y → D.IsFree y :=
    fun y h1 h2 hB' h4 => Decomp.isFree_iff.mpr ⟨h1, by omega, fun hu => by
      rcases hD y hu with h | h | h
      · exact hB' h
      · exact h4 h
      · omega⟩
  have hfr : ∀ y, 1 ≤ y → y ≤ 32 → y % 5 = 2 ∨ y % 5 = 3 → ¬ p ∣ y → D.IsFree y :=
    fun y h1 h2 h3 h4 => hfree y h1 h2 (hrow' y h2 h3) h4
  have hpow : ∀ k, 2 ^ k ≤ 32 → (2 ^ k) % 5 = 2 ∨ (2 ^ k) % 5 = 3 → D.IsFree (2 ^ k) :=
    fun k h1 h2 => hfr _ (Nat.one_le_two_pow) h1 h2 (not_dvd_two_pow hp hp2 k)
  -- the spare
  obtain ⟨v, hv37, hfv⟩ : ∃ v, (v = 3 ∨ v = 7) ∧ D.IsFree v := by
    by_cases h3 : p = 3
    · exact ⟨7, Or.inr rfl, hfr 7 (by norm_num) (by norm_num) (by norm_num)
        (not_dvd_prime hp (by decide) (by omega))⟩
    · exact ⟨3, Or.inl rfl, hfr 3 (by norm_num) (by norm_num) (by norm_num)
        (not_dvd_prime hp Nat.prime_three h3)⟩
  -- the class spare for `INTRO(7)` on `W(5; 3 ^ a)`
  have hcs : p = 3 → ∃ w, D.IsFree w ∧ w ≠ 1 ∧ w ≠ 2 ∧ w ≠ 4 ∧ w ≠ 8 ∧
      ClassOK 7 (p ^ a * 5) w := by
    rintro rfl
    have hp7 : Nat.Prime 7 := by decide
    have h7 : ¬ 7 ∣ 3 ^ a * 5 := fun h => by
      rcases (Nat.Prime.dvd_mul hp7).mp h with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hp7 Nat.prime_three).mp
          (hp7.dvd_of_dvd_pow h)) (by norm_num)
      · omega
    have hr := Nat.mod_lt (3 ^ a * 5) (show 0 < 7 by norm_num)
    have hr0 : (3 ^ a * 5) % 7 ≠ 0 := fun h => h7 (Nat.dvd_of_mod_eq_zero h)
    have hw : ∀ w, 1 ≤ w → w ≤ 32 → w % 5 = 2 ∨ w % 5 = 3 → w % 3 ≠ 0 → D.IsFree w :=
      fun w h1 h2 h3 h4 => hfr w h1 h2 h3 fun h => h4 (Nat.mod_eq_zero_of_dvd h)
    rcases (show (3 ^ a * 5) % 7 = 1 ∨ (3 ^ a * 5) % 7 = 2 ∨ (3 ^ a * 5) % 7 = 3 ∨
        (3 ^ a * 5) % 7 = 4 ∨ (3 ^ a * 5) % 7 = 5 ∨ (3 ^ a * 5) % 7 = 6 by omega)
      with h | h | h | h | h | h
    · exact ⟨22, hw 22 (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num,
        by norm_num, by norm_num, by norm_num, classOK_seven_of h (by decide +kernel)⟩
    · exact ⟨23, hw 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num,
        by norm_num, by norm_num, by norm_num, classOK_seven_of h (by decide +kernel)⟩
    · exact ⟨17, hw 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num,
        by norm_num, by norm_num, by norm_num, classOK_seven_of h (by decide +kernel)⟩
    · exact ⟨32, hw 32 (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num,
        by norm_num, by norm_num, by norm_num, classOK_seven_of h (by decide +kernel)⟩
    · exact ⟨17, hw 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num,
        by norm_num, by norm_num, by norm_num, classOK_seven_of h (by decide +kernel)⟩
    · exact ⟨13, hw 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num), by norm_num,
        by norm_num, by norm_num, by norm_num, classOK_seven_of h (by decide +kernel)⟩
  have hv11 : v < 11 := by omega
  -- the anchor
  have hP5 := Nat.mod_lt (p ^ a) (show 0 < 5 by norm_num)
  have hP50 : (p ^ a) % 5 ≠ 0 := fun h => h5P (Nat.dvd_of_mod_eq_zero h)
  rcases (show p ^ a % 5 = 1 ∨ p ^ a % 5 = 2 ∨ p ^ a % 5 = 3 ∨ p ^ a % 5 = 4 by omega)
    with h | h | h | h
  all_goals first
    | (have hf1 : D.IsFree 1 := hfree 1 le_rfl (by norm_num) (h1B (by omega))
          (not_dvd_of_lt one_pos hp.one_lt)
       have hn : 4 * 1 < p ^ a * 5 := by omega
       obtain ⟨hu, hv, hdec, hps⟩ := invP_of_free_u D 1 v hn hf1
         (hpow 1 (by norm_num) (by norm_num)) hfv le_rfl (by omega) (by omega) hv11
       refine ⟨_, Or.inl hu, by rw [hv]; exact hv37, hps, fun h3 => ?_⟩
       obtain ⟨w, hw, h1, h2, -, -, hc⟩ := hcs h3
       rw [hu, hdec]
       exact hasClassSpare_of hn hw h1 h2 hc)
    | (have hf4 : D.IsFree 4 := hfree 4 (by norm_num) (by norm_num) (h4B (by omega))
          (not_dvd_two_pow hp hp2 2)
       have hn : 4 * 4 < p ^ a * 5 := by omega
       obtain ⟨hu, hv, hdec, hps⟩ := invP_of_free_u D 4 v hn hf4
         (hpow 3 (by norm_num) (by norm_num)) hfv (by norm_num) (by omega) (by omega) hv11
       refine ⟨_, Or.inr hu, by rw [hv]; exact hv37, hps, fun h3 => ?_⟩
       obtain ⟨w, hw, -, -, h4, h8, hc⟩ := hcs h3
       rw [hu, hdec]
       exact hasClassSpare_of hn hw h4 h8 hc)

end LemmaG

end AutoMath.OpenDiscovery.AllOdd
