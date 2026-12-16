import AutoMath.OpenDiscovery.AllOdd.Intro57

/-!
# A fast checker for seed tables

The decidable predicate `SeedOK n Ls` of `SquareFree/Bases.lean` checks duplicate-freeness of
the flattened table with `List.Nodup` (quadratic in the number `M` of entries) and coverage with
repeated membership tests (`O(H M)`, `H = (n - 1) / 2`). For the larger seed tables this is too
slow for the kernel.

This file gives a Boolean checker `seedB` that is quasi-linear:

* duplicate-freeness: sort with a merge sort (`sortF`, `O(M log M)`) and check that the result
  is strictly increasing (`ascB`);
* coverage: one simultaneous scan of `[1, H]` and of the sorted list (`covB`, `O(H + M)`);
* the per-block conditions `GoodL` with the same sorting test for the two `Nodup` conditions
  (`goodB`).

Soundness (`seedOK_of_seedB`) only uses that the sort returns a permutation of its input; whether
it really sorts is checked by `ascB` at evaluation time.

## Main results

* `seedOK_of_seedB` — `seedB n Ls = true → SeedOK n Ls`.
* `SeedP`, `invP_of_seed` — a checked table with a free anchor pair and a free spare `< 11`
  gives `Inv_P(n)` with prime-power spare-safety.
-/

namespace AutoMath.OpenDiscovery.AllOdd

open AutoMath.OpenDiscovery.SquareFree

/-! ### Merge sort with fuel -/

section Sorting

/-- Merge two lists (fuel `f`; with too little fuel the rest is appended). -/
def mergeF : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, x :: xs, [] => x :: xs
  | f + 1, x :: xs, y :: ys =>
    cond (Nat.ble x y) (x :: mergeF f xs (y :: ys)) (y :: mergeF f (x :: xs) ys)

theorem mergeF_perm : ∀ (f : ℕ) (xs ys : List ℕ), (mergeF f xs ys).Perm (xs ++ ys)
  | 0, _, _ => List.Perm.refl _
  | _ + 1, [], _ => List.Perm.refl _
  | _ + 1, _ :: _, [] => by rw [List.append_nil]; exact List.Perm.refl _
  | f + 1, x :: xs, y :: ys => by
    unfold mergeF
    cases Nat.ble x y
    · exact ((mergeF_perm f (x :: xs) ys).cons y).trans List.perm_middle.symm
    · exact (mergeF_perm f xs (y :: ys)).cons x

/-- Split a list into the entries at even and at odd positions. -/
def splitF : List ℕ → List ℕ × List ℕ
  | [] => ([], [])
  | [a] => ([a], [])
  | a :: b :: t =>
    match splitF t with
    | (l, r) => (a :: l, b :: r)

theorem splitF_perm : ∀ l : List ℕ, ((splitF l).1 ++ (splitF l).2).Perm l
  | [] => List.Perm.refl _
  | [_] => List.Perm.refl _
  | a :: b :: t => by
    have ih := splitF_perm t
    rcases h : splitF t with ⟨l, r⟩
    rw [h] at ih
    simp only [splitF, h, List.cons_append]
    exact (List.perm_middle.trans (ih.cons b)).cons a

/-- Merge sort with recursion depth `f`. -/
def sortF : ℕ → List ℕ → List ℕ
  | 0, l => l
  | _ + 1, [] => []
  | _ + 1, [a] => [a]
  | f + 1, a :: b :: t =>
    match splitF (a :: b :: t) with
    | (xs, ys) => mergeF (t.length + 2) (sortF f xs) (sortF f ys)

theorem sortF_perm : ∀ (f : ℕ) (l : List ℕ), (sortF f l).Perm l
  | 0, _ => List.Perm.refl _
  | _ + 1, [] => List.Perm.refl _
  | _ + 1, [_] => List.Perm.refl _
  | f + 1, a :: b :: t => by
    have hs := splitF_perm (a :: b :: t)
    rcases h : splitF (a :: b :: t) with ⟨xs, ys⟩
    rw [h] at hs
    simp only [sortF, h]
    exact (mergeF_perm _ _ _).trans
      (((sortF_perm f xs).append (sortF_perm f ys)).trans hs)

/-- The list is strictly increasing. -/
def ascB : List ℕ → Bool
  | a :: b :: t => Nat.blt a b && ascB (b :: t)
  | _ => true

theorem ascB_pairwise : ∀ l : List ℕ, ascB l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: t, h => by
    simp only [ascB, Bool.and_eq_true, Nat.blt_eq] at h
    have ih := ascB_pairwise (b :: t) h.2
    refine List.Pairwise.cons (fun x hx => ?_) ih
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact Nat.lt_trans h.1 (List.rel_of_pairwise_cons ih hx)

/-- A list whose merge sort is strictly increasing has no duplicates. -/
theorem nodup_of_ascB {l : List ℕ} (f : ℕ) (h : ascB (sortF f l) = true) : l.Nodup :=
  (sortF_perm f l).nodup_iff.mp ((ascB_pairwise _ h).imp Nat.ne_of_lt)

end Sorting

/-! ### Coverage by one scan -/

section Cover

/-- Scan `a, a + 1, …, a + c - 1` against the sorted list `S`: each non-unit of `n` must occur. -/
def covB (n : ℕ) : ℕ → ℕ → List ℕ → Bool
  | 0, _, _ => true
  | c + 1, a, S =>
    match S.dropWhile (fun x => Nat.blt x a) with
    | [] => Nat.beq (Nat.gcd a n) 1 && covB n c (a + 1) []
    | b :: S' => (Nat.beq (Nat.gcd a n) 1 || Nat.beq b a) && covB n c (a + 1) (b :: S')

theorem mem_of_covB {n : ℕ} : ∀ (c a : ℕ) (S : List ℕ), covB n c a S = true →
    ∀ x, a ≤ x → x < a + c → Nat.gcd x n ≠ 1 → x ∈ S
  | 0, _, _, _, _, h1, h2, _ => absurd h2 (by omega)
  | c + 1, a, S, h, x, h1, h2, hx => by
    have hsub : S.dropWhile (fun x => Nat.blt x a) ⊆ S := (List.dropWhile_suffix _).subset
    unfold covB at h
    revert hsub
    generalize S.dropWhile (fun x => Nat.blt x a) = D at h
    intro hsub
    rcases D with _ | ⟨b, S'⟩
    · simp only [Bool.and_eq_true, Nat.beq_eq] at h
      rcases Nat.eq_or_lt_of_le h1 with rfl | h1
      · exact absurd h.1 hx
      · exact absurd (mem_of_covB c (a + 1) [] h.2 x h1 (by omega) hx) (List.not_mem_nil)
    · simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at h
      rcases Nat.eq_or_lt_of_le h1 with rfl | h1
      · rcases h.1 with h' | h'
        · exact absurd h' hx
        · exact hsub (h' ▸ List.mem_cons_self)
      · exact hsub (mem_of_covB c (a + 1) (b :: S') h.2 x h1 (by omega) hx)

end Cover

/-! ### The checker -/

section Check

/-- Boolean form of `GoodL`, with the two `Nodup` conditions checked by sorting. -/
def goodB (n : ℕ) (L : List ℕ) : Bool :=
  Nat.blt 0 L.length && Nat.beq (n % L.length) 0 &&
    L.all (fun s => Nat.ble 1 s && Nat.ble s ((n - 1) / 2)) && ascB (sortF 30 L) &&
    ascB (sortF 30 (orbitL L L.length 0)) && Nat.beq ((nxtL L)^[L.length] 0) 0 &&
    Nat.beq (Nat.gcd L.sum n) L.length

theorem goodL_of_goodB {n : ℕ} {L : List ℕ} (h : goodB n L = true) : GoodL n L := by
  simp only [goodB, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, List.all_eq_true,
    Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h0, hd⟩, hb⟩, hn⟩, ho⟩, hi⟩, hg⟩ := h
  exact ⟨h0, Nat.dvd_of_mod_eq_zero hd, hb, nodup_of_ascB 30 hn, nodup_of_ascB 30 ho, hi, hg⟩

/-- **The fast seed checker.** -/
def seedB (n : ℕ) (Ls : List (List ℕ)) : Bool :=
  Ls.all (goodB n) && ascB (sortF 30 Ls.flatten) && covB n ((n - 1) / 2) 1 (sortF 30 Ls.flatten)

/-- **Soundness of the fast checker.** -/
theorem seedOK_of_seedB {n : ℕ} {Ls : List (List ℕ)} (h : seedB n Ls = true) : SeedOK n Ls := by
  simp only [seedB, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hg, hn⟩, hc⟩ := h
  refine ⟨fun L hL => goodL_of_goodB (hg L hL), fun a ha ha1 hac => ?_, nodup_of_ascB 30 hn⟩
  have hmem := mem_of_covB _ _ _ hc a ha1 (by rw [List.mem_range] at ha; omega) hac
  exact List.mem_flatten.mp ((sortF_perm 30 _).mem_iff.mp hmem)

end Check

/-! ### `Inv_P` from a seed table -/

/-- Decidable data for `Inv_P(n)` on a seed table: a free anchor pair `u ≠ fold n (2u)` and a
free spare `v ∈ [1, 10]` outside it. -/
def SeedP (n : ℕ) (Ls : List (List ℕ)) (u v : ℕ) : Prop :=
  FreeL n Ls u ∧ FreeL n Ls (fold n (2 * u)) ∧ FreeL n Ls v ∧ fold n (2 * u) ≠ u ∧ v ≠ u ∧
    v ≠ fold n (2 * u) ∧ 1 ≤ v ∧ v < 11

instance (n : ℕ) (Ls : List (List ℕ)) (u v : ℕ) : Decidable (SeedP n Ls u v) := by
  unfold SeedP; infer_instance

/-- A free row of a checked table is free in its decomposition. -/
theorem seed_isFree {n : ℕ} {Ls : List (List ℕ)} (h : SeedOK n Ls) {y : ℕ} (hy : FreeL n Ls y) :
    (seedDecomp n Ls h).IsFree y :=
  seedDecomp_isFree h hy.1 hy.2.1 hy.2.2

/-- **`Inv_P` from a seed table.** -/
theorem invP_of_seed {n : ℕ} {Ls : List (List ℕ)} {u v : ℕ} (h : SeedOK n Ls)
    (h' : SeedP n Ls u v) : ∃ I : InvP n, I.PowSafe := by
  obtain ⟨hu, hu2, hv, huu, hvu, hvu2, hv1, hv11⟩ := h'
  exact ⟨{ decomp := seedDecomp n Ls h
           u := u
           v := v
           g? := none
           hu := seed_isFree h hu
           hu' := seed_isFree h hu2
           huu' := huu
           hv := seed_isFree h hv
           hvu := hvu
           hvu' := hvu2
           hg := fun _ hg => by cases hg
           hsafe := spareSafe_of_spareSafeP (spareSafeP_of_lt_eleven none ⟨hv1, hv11⟩) },
    spareSafeP_of_lt_eleven none ⟨hv1, hv11⟩⟩

end AutoMath.OpenDiscovery.AllOdd
