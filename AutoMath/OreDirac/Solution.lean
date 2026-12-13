import AutoMath.OreDirac.Statement
import Mathlib.Tactic.Ring

/-!
# Ore's Theorem (1960) & Dirac's Theorem (1952) — Formal Proof

Proves `AutoMath.OreDirac.TargetProp` (Ore's Theorem, 1960) by strong induction on the number of
non-edges, using the classical path-reversal ("Ore twist") and pigeonhole principle on `Fin n`,
and deduces Dirac's Theorem (1952) as an immediate corollary (`dirac_theorem`).
-/

namespace AutoMath.OreDirac

open SimpleGraph

private def nextFin {n : ℕ} (hn : 0 < n) (i : Fin n) : Fin n :=
  ⟨if i.1 + 1 < n then i.1 + 1 else 0, by split_ifs <;> omega⟩

private lemma fin_sub_val_eq_one_iff {n : ℕ} (hn : 2 ≤ n) (i j : Fin n) :
    (i - j).1 = 1 ↔ i = nextFin (by omega) j := by
  have hsub_val : (i - j).1 = (n - j.1 + i.1) % n := rfl
  rw [hsub_val]
  constructor
  · intro h
    ext
    dsimp only [nextFin]
    split_ifs with hj
    · by_cases hij : i.1 < j.1
      · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
      · have : n - j.1 + i.1 = n + (i.1 - j.1) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h; omega
    · have hj_last : j.1 = n - 1 := by omega
      rw [hj_last] at h
      by_cases hi : i.1 + 1 < n
      · have : n - (n - 1) + i.1 = i.1 + 1 := by omega
        rw [this, Nat.mod_eq_of_lt hi] at h; omega
      · have hi_last : i.1 = n - 1 := by omega
        rw [hi_last] at h
        have : n - (n - 1) + (n - 1) = n := by omega
        rw [this, Nat.mod_self] at h; omega
  · intro h
    subst h
    dsimp only [nextFin]
    split_ifs with hj
    · have : n - j.1 + (j.1 + 1) = n + 1 := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    · have hj_last : j.1 = n - 1 := by omega
      rw [hj_last]
      have : n - (n - 1) + 0 = 1 := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]

private lemma isHamiltonian_of_cycle_fn {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (h3 : 3 ≤ Fintype.card V)
    (f : Fin (Fintype.card V) → V) (hf : Function.Injective f)
    (hadj : ∀ i : Fin (Fintype.card V), G.Adj (f i) (f (nextFin (by omega) i))) :
    G.IsHamiltonian := by
  rw [isHamiltonian_iff_cycleGraph_isContained h3]
  refine ⟨⟨⟨f, ?_⟩, hf⟩⟩
  intro i j hij
  rcases cycleGraph_adj'.mp hij with h | h
  · rw [fin_sub_val_eq_one_iff (by omega)] at h
    rw [h, adj_comm]
    exact hadj j
  · rw [fin_sub_val_eq_one_iff (by omega)] at h
    rw [h]
    exact hadj i

private lemma exists_cycle_fn_of_isHamiltonian {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (h3 : 3 ≤ Fintype.card V) (hH : G.IsHamiltonian) :
    ∃ f : Fin (Fintype.card V) → V,
      Function.Injective f ∧
      ∀ i : Fin (Fintype.card V), G.Adj (f i) (f (nextFin (by omega) i)) := by
  rw [isHamiltonian_iff_cycleGraph_isContained h3] at hH
  obtain ⟨c⟩ := hH
  refine ⟨c, c.injective, fun i => ?_⟩
  apply c.toHom.map_rel
  rw [cycleGraph_adj']
  right
  exact (fin_sub_val_eq_one_iff (by omega) (nextFin (by omega) i) i).mpr rfl

private lemma ore_twist {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h3 : 3 ≤ Fintype.card V)
    (f : Fin (Fintype.card V) → V) (hf : Function.Injective f)
    (hpath : ∀ k : ℕ, (hk : k + 1 < Fintype.card V) →
      G.Adj (f ⟨k, by omega⟩) (f ⟨k + 1, hk⟩))
    (hdeg : Fintype.card V ≤
      G.degree (f ⟨0, by omega⟩) + G.degree (f ⟨Fintype.card V - 1, by omega⟩)) :
    G.IsHamiltonian := by
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, Fintype.card_fin (Fintype.card V)⟩
  have hsurj : Function.Surjective f := hbij.2
  let u : V := f ⟨0, by omega⟩
  let v : V := f ⟨Fintype.card V - 1, by omega⟩
  let A : Finset (Fin (Fintype.card V - 1)) :=
    Finset.univ.filter fun i => G.Adj u (f ⟨i.1 + 1, by omega⟩)
  let B : Finset (Fin (Fintype.card V - 1)) :=
    Finset.univ.filter fun i => G.Adj (f ⟨i.1, by omega⟩) v
  -- |A| = deg(u)
  have hA_card : A.card = G.degree u := by
    rw [← card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun i _ => f ⟨i.1 + 1, by omega⟩) ?_ ?_ ?_
    · intro i hi
      rw [mem_neighborFinset]
      exact (Finset.mem_filter.mp hi).2
    · intro i₁ _ i₂ _ heq
      have hfin := congrArg Fin.val (hf heq)
      simp only at hfin
      exact Fin.ext (by omega)
    · intro w hw
      rw [mem_neighborFinset] at hw
      obtain ⟨j, rfl⟩ := hsurj w
      have hj0 : j.1 ≠ 0 := by
        intro h0
        have : j = ⟨0, by omega⟩ := Fin.ext h0
        rw [this] at hw
        exact G.ne_of_adj hw rfl
      refine ⟨⟨j.1 - 1, by omega⟩, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have hj' : (⟨j.1 - 1 + 1, by omega⟩ : Fin (Fintype.card V)) = j := by
          ext; simp only; omega
        rwa [hj']
      · congr 1
        ext; simp only; omega
  -- |B| = deg(v)
  have hB_card : B.card = G.degree v := by
    rw [← card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun i _ => f ⟨i.1, by omega⟩) ?_ ?_ ?_
    · intro i hi
      rw [mem_neighborFinset, adj_comm]
      exact (Finset.mem_filter.mp hi).2
    · intro i₁ _ i₂ _ heq
      have hfin := congrArg Fin.val (hf heq)
      exact Fin.ext hfin
    · intro w hw
      rw [mem_neighborFinset] at hw
      obtain ⟨j, rfl⟩ := hsurj w
      have hjn : j.1 ≠ Fintype.card V - 1 := by
        intro hlast
        have : j = ⟨Fintype.card V - 1, by omega⟩ := Fin.ext hlast
        rw [this] at hw
        exact G.ne_of_adj hw rfl
      refine ⟨⟨j.1, by omega⟩, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [adj_comm]
        exact hw
      · rfl
  -- Pigeonhole: A ∩ B is nonempty
  have hinter_pos : 0 < (A ∩ B).card := by
    have hunion : (A ∪ B).card ≤ Fintype.card V - 1 := by
      calc (A ∪ B).card ≤ (Finset.univ : Finset (Fin (Fintype.card V - 1))).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = Fintype.card V - 1 := Fintype.card_fin (Fintype.card V - 1)
    have hadd := Finset.card_union_add_card_inter A B
    have hAB : Fintype.card V ≤ A.card + B.card := by
      rw [hA_card, hB_card]
      exact hdeg
    omega
  obtain ⟨k, hk⟩ := Finset.card_pos.mp hinter_pos
  have hkA : G.Adj u (f ⟨k.1 + 1, by omega⟩) :=
    (Finset.mem_filter.mp (Finset.mem_inter.mp hk).1).2
  have hkB : G.Adj (f ⟨k.1, by omega⟩) v :=
    (Finset.mem_filter.mp (Finset.mem_inter.mp hk).2).2
  -- Twisted cycle bijection g : Fin (Fintype.card V) → V
  let g : Fin (Fintype.card V) → V := fun j =>
    if hjk : j.1 ≤ k.1 then f j else f ⟨Fintype.card V + k.1 - j.1, by omega⟩
  refine isHamiltonian_of_cycle_fn G h3 g ?_ ?_
  · intro j₁ j₂ heq
    dsimp only [g] at heq
    split_ifs at heq with h1 h2 h2
    · exact hf heq
    · have := congrArg Fin.val (hf heq); simp only at this; omega
    · have := congrArg Fin.val (hf heq); simp only at this; omega
    · have := congrArg Fin.val (hf heq); simp only at this
      exact Fin.ext (by omega)
  · intro j
    dsimp only [g, nextFin]
    by_cases hjlt : j.1 < k.1
    · have hlt : j.1 + 1 < Fintype.card V := by omega
      have h1 : j.1 ≤ k.1 := by omega
      have h2 : j.1 + 1 ≤ k.1 := by omega
      simp only [dite_eq_left h1, ite_eq_left hlt, dite_eq_left h2]
      exact hpath j.1 hlt
    · by_cases hjeq : j.1 = k.1
      · have hlt : j.1 + 1 < Fintype.card V := by omega
        have h1 : j.1 ≤ k.1 := by omega
        have h2 : ¬ j.1 + 1 ≤ k.1 := by omega
        simp only [dite_eq_left h1, ite_eq_left hlt, dite_eq_right h2]
        have h1f : f j = f ⟨k.1, by omega⟩ := congrArg f (Fin.ext hjeq)
        have h2f : f ⟨Fintype.card V + k.1 - (j.1 + 1), by omega⟩ =
            f ⟨Fintype.card V - 1, by omega⟩ :=
          congrArg f (by ext; simp only; omega)
        rw [h1f, h2f]
        exact hkB
      · by_cases hjlast : j.1 + 1 < Fintype.card V
        · have h1 : ¬ j.1 ≤ k.1 := by omega
          have h2 : ¬ j.1 + 1 ≤ k.1 := by omega
          simp only [dite_eq_right h1, ite_eq_left hjlast, dite_eq_right h2]
          rw [adj_comm]
          have hgoal := hpath (Fintype.card V + k.1 - (j.1 + 1)) (by omega)
          convert hgoal using 2
          ext; simp only; omega
        · have hjval : j.1 = Fintype.card V - 1 := by omega
          have h1 : ¬ j.1 ≤ k.1 := by omega
          have h2 : 0 ≤ k.1 := by omega
          simp only [dite_eq_right h1, ite_eq_right hjlast, dite_eq_left h2]
          have hidx : (⟨Fintype.card V + k.1 - j.1, by omega⟩ : Fin (Fintype.card V)) =
              ⟨k.1 + 1, by omega⟩ := by ext; simp only; omega
          rw [hidx, adj_comm]
          exact hkA

private lemma ore_aux :
    ∀ m : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V),
      letI := Classical.decRel G.Adj
      (⊤ : SimpleGraph V).edgeFinset.card - G.edgeFinset.card = m →
      3 ≤ Fintype.card V →
      (∀ u v : V, u ≠ v → ¬ G.Adj u v → Fintype.card V ≤ G.degree u + G.degree v) →
      G.IsHamiltonian := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro V _ _ G hm h3 hore
    classical
    by_cases htop : G = ⊤
    · rw [htop]
      exact isHamiltonian_top h3
    · have hex : ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v := by
        by_contra h
        push Not at h
        apply htop
        ext u v
        simp only [top_adj]
        exact ⟨fun hadj => G.ne_of_adj hadj, fun hne => h u v hne⟩
      obtain ⟨u, v, huv_ne, huv_nadj⟩ := hex
      let G' : SimpleGraph V := G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
      have hle : G ≤ G' := le_sup_left
      have hG'_adj : ∀ x y : V,
          G'.Adj x y ↔ G.Adj x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
        intro x y
        simp only [G', sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff',
          Prod.mk.injEq, Prod.swap_prod_mk]
        constructor
        · rintro (h | ⟨h | h, _⟩)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
        · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact Or.inl h
          · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, huv_ne⟩
          · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, huv_ne.symm⟩
      have hcard_lt : (⊤ : SimpleGraph V).edgeFinset.card - G'.edgeFinset.card < m := by
        have hsub1 : G.edgeFinset ⊆ G'.edgeFinset := edgeFinset_mono hle
        have hsub2 : G'.edgeFinset ⊆ (⊤ : SimpleGraph V).edgeFinset := edgeFinset_mono le_top
        have hmem : s(u, v) ∈ G'.edgeFinset := by
          rw [mem_edgeFinset]
          exact (hG'_adj u v).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        have hnmem : s(u, v) ∉ G.edgeFinset := by
          rw [mem_edgeFinset]
          exact huv_nadj
        have hlt : G.edgeFinset.card < G'.edgeFinset.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨hsub1, fun heq => hnmem (heq ▸ hmem)⟩)
        have hle_top : G'.edgeFinset.card ≤ (⊤ : SimpleGraph V).edgeFinset.card :=
          Finset.card_le_card hsub2
        omega
      have hore' : ∀ x y : V, x ≠ y → ¬ G'.Adj x y →
          Fintype.card V ≤ G'.degree x + G'.degree y := by
        intro x y hxy hnadj'
        have hnadj : ¬ G.Adj x y := fun h => hnadj' (hle h)
        have hdx : G.degree x ≤ G'.degree x := degree_le_of_le hle
        have hdy : G.degree y ≤ G'.degree y := degree_le_of_le hle
        have hsum := hore x y hxy hnadj
        omega
      have hH' : G'.IsHamiltonian := by
        refine ih _ (by convert hcard_lt) G' rfl h3 fun x y hne hn => ?_
        convert hore' x y hne hn
      obtain ⟨f, hf, hadj'⟩ := exists_cycle_fn_of_isHamiltonian G' h3 hH'
      by_cases hall : ∀ i : Fin (Fintype.card V), G.Adj (f i) (f (nextFin (by omega) i))
      · exact isHamiltonian_of_cycle_fn G h3 f hf hall
      · push Not at hall
        obtain ⟨idx, hidx_nadj⟩ := hall
        -- Rotate f so that f idx is at position n - 1 and nextFin idx is at position 0
        let rot : Fin (Fintype.card V) → Fin (Fintype.card V) := fun j =>
          ⟨(j.1 + idx.1 + 1) % Fintype.card V, Nat.mod_lt _ (by omega)⟩
        let f' : Fin (Fintype.card V) → V := fun j => f (rot j)
        have hmod_step : ∀ a : ℕ, a < Fintype.card V →
            (a + idx.1 + 1) % Fintype.card V =
              if a + idx.1 + 1 < Fintype.card V then a + idx.1 + 1
              else a + idx.1 + 1 - Fintype.card V := by
          intro a ha
          split_ifs with hlt
          · exact Nat.mod_eq_of_lt hlt
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have hrot_inj : Function.Injective rot := by
          intro j₁ j₂ heq
          have hv := congrArg Fin.val heq
          dsimp only [rot] at hv
          rw [hmod_step j₁.1 j₁.2, hmod_step j₂.1 j₂.2] at hv
          split_ifs at hv <;> exact Fin.ext (by omega)
        have hf' : Function.Injective f' := hf.comp hrot_inj
        have hnext_mod : ∀ i : Fin (Fintype.card V),
            (nextFin (by omega) i).1 = (i.1 + 1) % Fintype.card V := by
          intro i
          dsimp only [nextFin]
          split_ifs with h
          · exact (Nat.mod_eq_of_lt h).symm
          · have : i.1 + 1 = Fintype.card V := by omega
            rw [this, Nat.mod_self]
        have hrot_next : ∀ j : Fin (Fintype.card V),
            rot (nextFin (by omega) j) = nextFin (by omega) (rot j) := by
          intro j
          apply Fin.ext
          rw [hnext_mod (rot j)]
          dsimp only [rot]
          rw [hnext_mod j]
          calc ((j.1 + 1) % Fintype.card V + idx.1 + 1) % Fintype.card V
              = ((j.1 + 1) % Fintype.card V + (idx.1 + 1)) % Fintype.card V := by ring_nf
            _ = (j.1 + 1 + (idx.1 + 1)) % Fintype.card V := Nat.mod_add_mod _ _ _
            _ = (j.1 + idx.1 + 1 + 1) % Fintype.card V := by ring_nf
            _ = ((j.1 + idx.1 + 1) % Fintype.card V + 1) % Fintype.card V :=
                  (Nat.mod_add_mod _ _ _).symm
        have hrot_0 : rot ⟨0, by omega⟩ = nextFin (by omega) idx := by
          apply Fin.ext
          rw [hnext_mod idx]
          dsimp only [rot]
          simp
        have hrot_last : rot ⟨Fintype.card V - 1, by omega⟩ = idx := by
          ext
          dsimp only [rot]
          have : Fintype.card V - 1 + idx.1 + 1 = Fintype.card V + idx.1 := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt idx.2]
        have hidx_eq :
            (f idx = u ∧ f (nextFin (by omega) idx) = v) ∨
            (f idx = v ∧ f (nextFin (by omega) idx) = u) := by
          rcases (hG'_adj _ _).mp (hadj' idx) with h | h
          · exact False.elim (hidx_nadj h)
          · exact h
        have hdeg' : Fintype.card V ≤
            G.degree (f' ⟨0, by omega⟩) + G.degree (f' ⟨Fintype.card V - 1, by omega⟩) := by
          have hdeg_eq : ∀ {x y : V}, x = y → G.degree x = G.degree y := by
            rintro x _ rfl; rfl
          have hd0 : G.degree (f' ⟨0, by omega⟩) = G.degree (f (nextFin (by omega) idx)) :=
            hdeg_eq (congrArg f hrot_0)
          have hdl : G.degree (f' ⟨Fintype.card V - 1, by omega⟩) = G.degree (f idx) :=
            hdeg_eq (congrArg f hrot_last)
          rw [hd0, hdl]
          rcases hidx_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [hdeg_eq h1, hdeg_eq h2, add_comm]
            exact hore u v huv_ne huv_nadj
          · rw [hdeg_eq h1, hdeg_eq h2]
            exact hore u v huv_ne huv_nadj
        have hpath' : ∀ k : ℕ, (hk : k + 1 < Fintype.card V) →
            G.Adj (f' ⟨k, by omega⟩) (f' ⟨k + 1, hk⟩) := by
          intro k hk
          have hstep : (⟨k + 1, hk⟩ : Fin (Fintype.card V)) =
              nextFin (by omega) ⟨k, by omega⟩ := by
            ext; dsimp only [nextFin]; simp only [ite_eq_left hk]
          have hadj_step : G'.Adj (f' ⟨k, by omega⟩) (f' ⟨k + 1, hk⟩) := by
            dsimp only [f']
            rw [hstep, hrot_next]
            exact hadj' _
          rcases (hG'_adj _ _).mp hadj_step with h | h
          · exact h
          · exfalso
            have hne_last : (⟨k, by omega⟩ : Fin (Fintype.card V)) ≠
                ⟨Fintype.card V - 1, by omega⟩ := by
              intro heq; have := congrArg Fin.val heq; simp only at this; omega
            have hne_k_0_or : k = 0 →
                (⟨k + 1, hk⟩ : Fin (Fintype.card V)) ≠ ⟨Fintype.card V - 1, by omega⟩ := by
              intro hk0 heq; have := congrArg Fin.val heq; simp only at this; omega
            have hf0 : f' ⟨0, by omega⟩ = f (nextFin (by omega) idx) := by
              dsimp only [f']; rw [hrot_0]
            have hflast : f' ⟨Fintype.card V - 1, by omega⟩ = f idx := by
              dsimp only [f']; rw [hrot_last]
            rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases hidx_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact hne_last (hf' (ha.trans (h1.symm.trans hflast.symm)))
            · have hk0 : (⟨k, by omega⟩ : Fin (Fintype.card V)) = ⟨0, by omega⟩ :=
                hf' (ha.trans (h2.symm.trans hf0.symm))
              exact hne_k_0_or (congrArg Fin.val hk0)
                (hf' (hb.trans (h1.symm.trans hflast.symm)))
            · have hk0 : (⟨k, by omega⟩ : Fin (Fintype.card V)) = ⟨0, by omega⟩ :=
                hf' (ha.trans (h2.symm.trans hf0.symm))
              exact hne_k_0_or (congrArg Fin.val hk0)
                (hf' (hb.trans (h1.symm.trans hflast.symm)))
            · exact hne_last (hf' (ha.trans (h1.symm.trans hflast.symm)))
        exact ore_twist G h3 f' hf' hpath' hdeg'

/-- Main theorem: Ore's Theorem (1960). -/
theorem target_proof : TargetProp := by
  intro V _ _ G _ h3 hore
  refine ore_aux _ G rfl h3 fun u v hne hnadj => ?_
  convert hore u v hne hnadj

/--
Corollary: Dirac's Theorem (1952).
Every simple graph `G` on `n ≥ 3` vertices in which every vertex has degree at least `n / 2`
(stated integrally as `n ≤ 2 * G.degree v`) is Hamiltonian.
-/
theorem dirac_theorem {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h3 : 3 ≤ Fintype.card V)
    (hdirac : ∀ v : V, Fintype.card V ≤ 2 * G.degree v) :
    G.IsHamiltonian := by
  refine target_proof G h3 fun u v _ _ => ?_
  have hu := hdirac u
  have hv := hdirac v
  omega

end AutoMath.OreDirac
