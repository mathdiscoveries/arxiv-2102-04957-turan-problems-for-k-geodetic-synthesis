/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import KGeodeticTuran.RouteSpace
public import KGeodeticTuran.ClassifyModels

set_option autoImplicit false

@[expose] public section

namespace KGeodeticTuran

open Digraph

variable {V : Type}

private lemma walk_adj_of_length_one_cls {G : Digraph V} {u v : V} (w : G.Walk u v) (h : w.length = 1) :
    G.adj u v := by
  cases w with
  | nil => simp [Walk.length] at h
  | cons hadj r =>
      cases r with
      | nil => exact hadj
      | cons _ _ => simp [Walk.length] at h

private lemma vert_congr_cls {G : Digraph V} {A B : Finset V} {r : ℕ} (P : PathPacking G A B r)
    {i₁ i₂ : Fin r} (hi : i₁ = i₂) (a₁ : Fin (P.len i₁)) (a₂ : Fin (P.len i₂)) (ha : a₁.val = a₂.val) :
    P.vert i₁ a₁ = P.vert i₂ a₂ := by
  subst hi; exact congrArg (P.vert i₁) (Fin.ext ha)

/-! ### Step 5.1: Relabeling Helper and Exhaustive Necessity for `n = kr + 1` -/

/-- Relabel `Fin r` via a bijection `σ : Fin r ≃ Fin r` placing `i0` at `0`, `S` at `{1, ..., |S|}`,
    and `univ \ ({i0} ∪ S)` at `{|S| + 1, ..., r - 1}`. -/
private lemma exists_relabel_with_subset {r : ℕ} (hr : 1 ≤ r) (i0 : Fin r) (S : Finset (Fin r))
    (hi0 : i0 ∉ S) :
    ∃ σ : Fin r ≃ Fin r,
      σ ⟨0, hr⟩ = i0 ∧
      (∀ j : Fin r, 1 ≤ j.val → j.val ≤ S.card → σ j ∈ S) ∧
      (∀ j : Fin r, S.card < j.val → σ j ≠ i0 ∧ σ j ∉ S) := by
  classical
  let T : Finset (Fin r) := (Finset.univ.erase i0) \ S
  have hS_sub : S ⊆ Finset.univ.erase i0 := fun x hx =>
    Finset.mem_erase.mpr ⟨fun h => hi0 (h ▸ hx), Finset.mem_univ _⟩
  have hS_le : S.card ≤ r - 1 := by
    have := Finset.card_le_card hS_sub
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this
    exact this
  have hT_card : T.card = r - 1 - S.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card hS_sub
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h1
    dsimp [T]; omega
  let eS : Fin S.card ≃ {x : Fin r // x ∈ S} := (Fintype.equivFinOfCardEq (by simp)).symm
  let eT : Fin (r - 1 - S.card) ≃ {x : Fin r // x ∈ T} := (Fintype.equivFinOfCardEq (by simp [hT_card])).symm
  let f : Fin r → Fin r := fun j =>
    if h0 : j.val = 0 then i0
    else if hle : j.val ≤ S.card then (eS ⟨j.val - 1, by omega⟩).1
    else (eT ⟨j.val - 1 - S.card, by have := j.isLt; omega⟩).1
  have hf_inj : Function.Injective f := by
    intro a b hab
    dsimp only [f] at hab
    split_ifs at hab with ha0 hb0 hal hbl hbl' hal'
    · exact Fin.ext (ha0.trans hb0.symm)
    · exact absurd (hab ▸ (eS _).2) hi0
    · exact absurd hab ((Finset.mem_erase.mp (Finset.mem_sdiff.mp (eT _).2).1).1.symm)
    · exact absurd (hab.symm ▸ (eS _).2) hi0
    · have := congrArg Fin.val (eS.injective (Subtype.ext hab)); dsimp at this; exact Fin.ext (by omega)
    · exact absurd (hab ▸ (eS _).2) (Finset.mem_sdiff.mp (eT _).2).2
    · exact absurd hab.symm ((Finset.mem_erase.mp (Finset.mem_sdiff.mp (eT _).2).1).1.symm)
    · exact absurd (hab.symm ▸ (eS _).2) (Finset.mem_sdiff.mp (eT _).2).2
    · have := congrArg Fin.val (eT.injective (Subtype.ext hab)); dsimp at this; exact Fin.ext (by omega)
  let σ : Fin r ≃ Fin r := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
  refine ⟨σ, by simp [σ, f], fun j hj1 hjle => ?_, fun j hjgt => ?_⟩
  · have hne0 : j.val ≠ 0 := by omega
    simp only [σ, Equiv.ofBijective_apply, f, hne0, hjle, ↓reduceDIte]
    exact (eS _).2
  · have hne0 : j.val ≠ 0 := by omega
    have hnotle : ¬ j.val ≤ S.card := by omega
    simp only [σ, Equiv.ofBijective_apply, f, hne0, hnotle, ↓reduceDIte]
    have hm := Finset.mem_sdiff.mp (eT ⟨j.val - 1 - S.card, by have := j.isLt; omega⟩).2
    exact ⟨(Finset.mem_erase.mp hm.1).1, hm.2⟩

/-- Convert an isomorphism `G ≅ (B_krt k r t).rev` (`t < r`) into an `ExtremalIdx r` witness. -/
private lemma exists_idx_of_iso_B_rev {k r t : ℕ} (hk : 2 ≤ k) (hr : 2 ≤ r) (ht : t < r)
    {G : Digraph V} (φ : G.Iso (B_krt k r t).rev) :
    ∃ idx : ExtremalIdx r, Nonempty (G.Iso (extremalDigraph k r idx)) := by
  by_cases ht0 : t = 0
  · subst ht0
    obtain ⟨ψ⟩ := B_krt_zero_self_converse hk hr
    exact ⟨Sum.inl (Sum.inl ⟨0, by omega⟩), ⟨φ.trans ψ.symm⟩⟩
  · by_cases htl : t = r - 1
    · subst htl
      obtain ⟨ψ⟩ := B_krt_last_self_converse hk hr
      exact ⟨Sum.inl (Sum.inl ⟨r - 1, by omega⟩), ⟨φ.trans ψ.symm⟩⟩
    · refine ⟨Sum.inl (Sum.inr ⟨t - 1, by omega⟩), ?_⟩
      have hteq : (⟨t - 1, by omega⟩ : Fin (r - 2)).val + 1 = t := by dsimp; omega
      simpa [extremalDigraph, hteq] using Nonempty.intro φ

/-- Case 1 (`D_* = 1, h = 0`) of Step 5.1: `G` is isomorphic to `extremalDigraph k r idx` for some `idx`. -/
private lemma classify_case1 [Fintype V] [DecidableEq V] {G : Digraph V} {k r : ℕ}
    (hk : 2 ≤ k) (hr : 4 ≤ r) (hcard : Fintype.card V = k * r + 1)
    (hgeo : G.IsKGeodetic k) (E : ExtremalPackingData G k)
    (hD1 : totalExcess E.packing = 1) (hH0 : (remSet E.packing).card = 0) :
    ∃ idx : ExtremalIdx r, Nonempty (G.Iso (extremalDigraph k r idx)) := by
  classical
  let P := E.packing
  have hr_eq : Fintype.card V / k = r := by
    rw [hcard, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
  have hH_empty : remSet P = ∅ := Finset.card_eq_zero.mp hH0
  -- There is a unique index `i0 : Fin (Fintype.card V / k)` with `pathExcess P i0 = 1`; all others have `0`!
  have hex_i0 : ∃ i0 : Fin (Fintype.card V / k), pathExcess P i0 = 1 ∧
      ∀ i : Fin (Fintype.card V / k), i ≠ i0 → pathExcess P i = 0 := by
    have hne : ∃ i0, 0 < pathExcess P i0 := by
      by_contra hall; push Not at hall
      have h0 : totalExcess P = 0 := Finset.sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (hall i)
      dsimp only [P] at h0; omega
    obtain ⟨i0, hi0pos⟩ := hne
    have hi0_1 : pathExcess P i0 = 1 := by have := E.excess_le_one i0; dsimp only [P] at *; omega
    refine ⟨i0, hi0_1, fun i hne => ?_⟩
    have hsum := Finset.sum_le_sum_of_subset (f := pathExcess P) (Finset.subset_univ ({i0, i} : Finset _))
    rw [Finset.sum_pair hne.symm, hi0_1] at hsum
    dsimp only [P, totalExcess] at hD1 hsum ⊢; omega
  obtain ⟨i0, hi0_exc, hother_exc⟩ := hex_i0
  have hlen_i0 : P.packing.len i0 = k + 1 := by
    have := P.len_ge_k i0; dsimp [pathExcess] at hi0_exc; omega
  have hlen_other : ∀ i, i ≠ i0 → P.packing.len i = k := fun i hne => by
    have := P.len_ge_k i; have := hother_exc i hne; dsimp [pathExcess] at *; omega
  -- Every route has length 1 (since `remSet P = ∅`)!
  have hroute_len1 : ∀ γ : Route P, γ.walk.length = 1 := fun γ => by
    have hle := (γ.internalVerts_nodup_and_length P hk hgeo).2.1
    rw [hH_empty, Finset.card_empty] at hle
    have hpos := γ.pos_len; omega
  -- Helper: a single nonchain arc between path vertices is a length-1 route, giving `(9)` and `(10)`!
  have hnc_bounds : ∀ (i j : Fin (Fintype.card V / k)) (x : Fin (P.packing.len i)) (y : Fin (P.packing.len j)),
      isNonchainArc P (P.packing.vert i x) (P.packing.vert j y) →
      k - 1 ≤ x.val ∧ y.val ≤ pathExcess P j ∧ (i = j → i = i0 ∧ x.val = k ∧ y.val = 0) := by
    intro i j x y hnc
    let γ : Route P := {
      startIdx := i, startPos := x, endIdx := j, endPos := y
      walk := .single hnc.1, pos_len := by simp,
      single_nonchain := fun _ => hnc, internals_in_H := fun z hz => by simp at hz
    }
    have hb := γ.pos_bounds P hk hgeo
    have hxge : k - 1 ≤ x.val := by dsimp [γ] at hb; omega
    have hyle : y.val ≤ pathExcess P j := by dsimp [γ] at hb; omega
    refine ⟨hxge, hyle, ?_⟩
    rintro rfl
    have hret := γ.return_pos_diff P hk hgeo rfl
    dsimp [γ] at hret
    have hii0 : i = i0 := by
      by_contra hne
      have hxlt : x.val < k := by have := hlen_other i hne; have := x.isLt; omega
      omega
    have hxlt : x.val < k + 1 := by have := congrArg P.packing.len hii0; have := x.isLt; omega
    exact ⟨hii0, by omega, by omega⟩
  -- Forced return on `i0`: `(i0, k) → (i0, 0)`!
  have hret_i0 : G.adj (P.packing.vert i0 ⟨k, by rw [hlen_i0]; omega⟩) (P.packing.vert i0 ⟨0, P.packing.pos i0⟩) := by
    obtain ⟨γ, hγs, hγe⟩ := E.forced_return i0 hi0_exc
    have h1 := hroute_len1 γ
    have hadj := walk_adj_of_length_one_cls γ.walk h1
    have hnc := γ.single_nonchain h1
    obtain ⟨_, _, hret⟩ := hnc_bounds γ.startIdx γ.endIdx γ.startPos γ.endPos hnc
    obtain ⟨_, hxk, hy0⟩ := hret (hγs.trans hγe.symm)
    have h1' : P.packing.vert γ.startIdx γ.startPos = P.packing.vert i0 ⟨k, by rw [hlen_i0]; omega⟩ :=
      vert_congr_cls P.packing hγs γ.startPos ⟨k, by rw [hlen_i0]; omega⟩ hxk
    have h2' : P.packing.vert γ.endIdx γ.endPos = P.packing.vert i0 ⟨0, P.packing.pos i0⟩ :=
      vert_congr_cls P.packing hγe γ.endPos ⟨0, P.packing.pos i0⟩ hy0
    rwa [h1', h2'] at hadj
  have hlen1_lowFree : ∀ γ : Route P, γ.isLowFree P := by
    intro γ
    have h1 := hroute_len1 γ
    have hb := γ.pos_bounds P hk hgeo
    have hlenj := P.len_ge_k γ.endIdx
    dsimp [Route.isLowFree, Route.lowCount, lastPos, pathExcess] at hb ⊢
    omega
  have hcross_exists : ∀ i j : Fin (Fintype.card V / k), i ≠ j →
      ∃ (x : Fin (P.packing.len i)) (y : Fin (P.packing.len j)),
        isNonchainArc P (P.packing.vert i x) (P.packing.vert j y) := by
    intro i j hne
    obtain ⟨γ, hγs, hγe, _⟩ := E.forced_cross i j hne
    have h1 := hroute_len1 γ
    have hnc := γ.single_nonchain h1
    have hx_lt : γ.startPos.val < P.packing.len i := by
      have := congrArg E.packing.packing.len hγs; have := γ.startPos.isLt; dsimp only [P] at *; omega
    have hy_lt : γ.endPos.val < P.packing.len j := by
      have := congrArg E.packing.packing.len hγe; have := γ.endPos.isLt; dsimp only [P] at *; omega
    have h1' : P.packing.vert γ.startIdx γ.startPos = P.packing.vert i ⟨γ.startPos.val, hx_lt⟩ :=
      vert_congr_cls P.packing hγs γ.startPos ⟨γ.startPos.val, hx_lt⟩ rfl
    have h2' : P.packing.vert γ.endIdx γ.endPos = P.packing.vert j ⟨γ.endPos.val, hy_lt⟩ :=
      vert_congr_cls P.packing hγe γ.endPos ⟨γ.endPos.val, hy_lt⟩ rfl
    rw [h1', h2'] at hnc
    exact ⟨⟨γ.startPos.val, hx_lt⟩, ⟨γ.endPos.val, hy_lt⟩, hnc⟩
  have hcross_unique : ∀ (i j : Fin (Fintype.card V / k)), i ≠ j →
      ∀ (x₁ x₂ : Fin (P.packing.len i)) (y₁ y₂ : Fin (P.packing.len j)),
        isNonchainArc P (P.packing.vert i x₁) (P.packing.vert j y₁) →
        isNonchainArc P (P.packing.vert i x₂) (P.packing.vert j y₂) →
        x₁ = x₂ ∧ y₁ = y₂ := by
    intro i j hne x₁ x₂ y₁ y₂ hnc1 hnc2
    have hb1 := hnc_bounds i j x₁ y₁ hnc1
    have hb2 := hnc_bounds i j x₂ y₂ hnc2
    let xmin : Fin (P.packing.len i) := ⟨min x₁.val x₂.val, lt_of_le_of_lt (Nat.min_le_left _ _) x₁.isLt⟩
    let ymax : Fin (P.packing.len j) := ⟨max y₁.val y₂.val, max_lt y₁.isLt y₂.isLt⟩
    let W₁ := (((P.packing.isChain i).walk xmin x₁ (Nat.min_le_left _ _)).append (.single hnc1.1)).append
      ((P.packing.isChain j).walk y₁ ymax (Nat.le_max_left _ _))
    let W₂ := (((P.packing.isChain i).walk xmin x₂ (Nat.min_le_right _ _)).append (.single hnc2.1)).append
      ((P.packing.isChain j).walk y₂ ymax (Nat.le_max_right _ _))
    have hsum_d : pathExcess P i + pathExcess P j ≤ 1 := by
      have := Finset.sum_le_sum_of_subset (f := pathExcess P) (Finset.subset_univ ({i, j} : Finset _))
      rw [Finset.sum_pair hne] at this; dsimp only [P, totalExcess] at hD1 this ⊢; omega
    have hW1 : W₁.length ≤ k := by
      dsimp [W₁]; rw [Walk.length_append, Walk.length_append, Walk.length_single, IsChain.walk_length, IsChain.walk_length]
      have := x₁.isLt; have := x₂.isLt; dsimp [xmin, ymax, pathExcess] at *; simp only [Nat.min_def, Nat.max_def]; split_ifs <;> omega
    have hW2 : W₂.length ≤ k := by
      dsimp [W₂]; rw [Walk.length_append, Walk.length_append, Walk.length_single, IsChain.walk_length, IsChain.walk_length]
      have := x₁.isLt; have := x₂.isLt; dsimp [xmin, ymax, pathExcess] at *; simp only [Nat.min_def, Nat.max_def]; split_ifs <;> omega
    have hWeq := hgeo _ _ W₁ W₂ hW1 hW2
    have harcs := congrArg Walk.arcs hWeq
    dsimp [W₁, W₂] at harcs
    rw [Walk.arcs_append, Walk.arcs_append, Walk.arcs_append, Walk.arcs_append, Walk.arcs_single, Walk.arcs_single] at harcs
    have htake : ∀ (a b : List (V × V)) (e : V × V),
        (∀ p ∈ a, isChainArc P p.1 p.2) → ¬ isChainArc P e.1 e.2 →
        (a ++ [e] ++ b).takeWhile (fun p => decide (isChainArc P p.1 p.2)) = a := by
      intro a b e ha hne'; induction a with
      | nil =>
          have hfalse : decide (isChainArc P e.1 e.2) = false := decide_eq_false hne'
          simp only [List.nil_append, List.cons_append, List.takeWhile_cons, hfalse, Bool.false_eq_true, ↓reduceIte]
      | cons x xs ih =>
          have htrue : decide (isChainArc P x.1 x.2) = true := decide_eq_true (ha x (List.mem_cons_self ..))
          simp only [List.append_assoc, List.cons_append, List.takeWhile_cons, htrue, ↓reduceIte]
          congr 1; simpa [List.append_assoc] using ih (fun p hp => ha p (List.mem_cons_of_mem _ hp))
    have hch_eq : ∀ (a b : Fin (P.packing.len i)) (hab : a.val ≤ b.val),
        ∀ e ∈ ((P.packing.isChain i).walk a b hab).arcs, isChainArc P e.1 e.2 := by
      intro a b hab e he
      have haux : ∀ (d : ℕ) (a' : Fin (P.packing.len i)) (hd : a'.val + d = b.val),
          ∀ e ∈ (IsChain.walkAux (P.packing.isChain i) d a' (by have := b.isLt; omega)).arcs, isChainArc P e.1 e.2 := by
        intro d; induction d with
        | zero => intro _ _ _ he'; simp [IsChain.walkAux, Walk.arcs, Walk.arcs_castEnd] at he'
        | succ d ih =>
            intro a' hd e' he'; simp only [IsChain.walkAux, Walk.arcs, Walk.arcs_castEnd, List.mem_cons] at he'
            rcases he' with rfl | he''
            · exact ⟨i, a', by have := b.isLt; omega, rfl, rfl⟩
            · exact ih ⟨a'.val + 1, by have := b.isLt; omega⟩ (by dsimp; omega) e' he''
      unfold IsChain.walk at he; rw [Walk.arcs_castEnd] at he
      exact haux (b.val - a.val) a (by omega) e he
    have ha_eq : ((P.packing.isChain i).walk xmin x₁ (Nat.min_le_left _ _)).arcs =
        ((P.packing.isChain i).walk xmin x₂ (Nat.min_le_right _ _)).arcs := by
      have h1 := htake ((P.packing.isChain i).walk xmin x₁ (Nat.min_le_left _ _)).arcs
        ((P.packing.isChain j).walk y₁ ymax (Nat.le_max_left _ _)).arcs
        (P.packing.vert i x₁, P.packing.vert j y₁) (hch_eq xmin x₁ (Nat.min_le_left _ _)) hnc1.2
      have h2 := htake ((P.packing.isChain i).walk xmin x₂ (Nat.min_le_right _ _)).arcs
        ((P.packing.isChain j).walk y₂ ymax (Nat.le_max_right _ _)).arcs
        (P.packing.vert i x₂, P.packing.vert j y₂) (hch_eq xmin x₂ (Nat.min_le_right _ _)) hnc2.2
      rw [harcs] at h1; exact h1.symm.trans h2
    have hlen_a := congrArg List.length ha_eq
    rw [Walk.length_arcs, Walk.length_arcs, IsChain.walk_length, IsChain.walk_length] at hlen_a
    have hx_eq : x₁ = x₂ := Fin.ext (by dsimp [xmin] at hlen_a; omega)
    have hrest : (P.packing.vert i x₁ = P.packing.vert i x₂ ∧ P.packing.vert j y₁ = P.packing.vert j y₂) ∧
        ((P.packing.isChain j).walk y₁ ymax (Nat.le_max_left _ _)).arcs =
        ((P.packing.isChain j).walk y₂ ymax (Nat.le_max_right _ _)).arcs := by
      simpa [List.append_assoc, ha_eq] using harcs
    exact ⟨hx_eq, P.packing.nodup_intra j hrest.1.2⟩
  -- Define `S_out` and `S_in'` inside `Fin (Fintype.card V / k)`!
  let S_out : Finset (Fin (Fintype.card V / k)) :=
    (Finset.univ.erase i0).filter fun j =>
      G.adj (P.packing.vert i0 ⟨k - 1, by rw [hlen_i0]; omega⟩) (P.packing.vert j ⟨0, P.packing.pos j⟩)
  let S_in' : Finset (Fin (Fintype.card V / k)) :=
    (Finset.univ.erase i0).filter fun i =>
      G.adj (P.packing.vert i ⟨P.packing.len i - 1, Nat.sub_lt (P.packing.pos i) Nat.one_pos⟩)
            (P.packing.vert i0 ⟨1, by rw [hlen_i0]; omega⟩)
  -- For any `i ≠ i0, j ≠ i0` with `i ≠ j`, the unique nonchain arc `P_i → P_j` is `(i, k-1) → (j, 0)`!
  have hother_adj : ∀ (i j : Fin (Fintype.card V / k)), i ≠ i0 → j ≠ i0 → i ≠ j →
      G.adj (P.packing.vert i ⟨P.packing.len i - 1, Nat.sub_lt (P.packing.pos i) Nat.one_pos⟩)
            (P.packing.vert j ⟨0, P.packing.pos j⟩) := by
    intro i j hi0 hj0 hij
    obtain ⟨x, y, hnc⟩ := hcross_exists i j hij
    obtain ⟨hxge, hyle, _⟩ := hnc_bounds i j x y hnc
    have hx : x = ⟨P.packing.len i - 1, Nat.sub_lt (P.packing.pos i) Nat.one_pos⟩ :=
      Fin.ext (by have := hlen_other i hi0; have := x.isLt; dsimp; omega)
    have hy : y = ⟨0, P.packing.pos j⟩ := Fin.ext (by have := hother_exc j hj0; dsimp; omega)
    rw [← hx, ← hy]; exact hnc.1
  -- Key collision lemma: `i ∈ S_in' → j ∈ S_out → i = j`!
  have hSin_Sout : ∀ i ∈ S_in', ∀ j ∈ S_out, i = j := by
    intro i hi j hj
    by_contra hne
    have hi0 : i ≠ i0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hi).1).1
    have hj0 : j ≠ i0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hj).1).1
    have hadj_in := (Finset.mem_filter.mp hi).2
    have hadj_out := (Finset.mem_filter.mp hj).2
    have hadj_dir := hother_adj i j hi0 hj0 hne
    let w_mid := (P.packing.isChain i0).walk ⟨1, by rw [hlen_i0]; omega⟩ ⟨k - 1, by rw [hlen_i0]; omega⟩ (by dsimp; omega)
    let w_long := (Walk.cons hadj_in w_mid).append (.single hadj_out)
    have hlen_long : w_long.length = k := by
      dsimp [w_long, w_mid]; rw [Walk.length_append, Walk.length_single, Walk.length, IsChain.walk_length]; dsimp; omega
    have hweq := hgeo _ _ w_long (.single hadj_dir) (by omega) (by simp; omega)
    have := congrArg Walk.length hweq
    rw [hlen_long, Walk.length_single] at this; omega
  -- Helper: characterize EVERY adjacency of `G` in terms of `S_out` and `S_in'`!
  have hnc_of_ne : ∀ {i j} (x : Fin (P.packing.len i)) (y : Fin (P.packing.len j)),
      i ≠ j → G.adj (P.packing.vert i x) (P.packing.vert j y) →
      isNonchainArc P (P.packing.vert i x) (P.packing.vert j y) := by
    intro i j x y hne hadj
    refine ⟨hadj, ?_⟩
    rintro ⟨i', x', _, h1, h2⟩
    have hi1 : i = i' := by by_contra h; exact P.packing.disjoint_inter i i' h _ _ h1
    have hi2 : j = i' := by by_contra h; exact P.packing.disjoint_inter j i' h _ _ h2
    exact hne (hi1.trans hi2.symm)
  have hfrom_i0 : ∀ j, j ≠ i0 →
      (j ∈ S_out ∧ G.adj (P.packing.vert i0 ⟨k - 1, by rw [hlen_i0]; omega⟩) (P.packing.vert j ⟨0, P.packing.pos j⟩) ∧
        ¬ G.adj (P.packing.vert i0 ⟨k, by rw [hlen_i0]; omega⟩) (P.packing.vert j ⟨0, P.packing.pos j⟩)) ∨
      (j ∉ S_out ∧ ¬ G.adj (P.packing.vert i0 ⟨k - 1, by rw [hlen_i0]; omega⟩) (P.packing.vert j ⟨0, P.packing.pos j⟩) ∧
        G.adj (P.packing.vert i0 ⟨k, by rw [hlen_i0]; omega⟩) (P.packing.vert j ⟨0, P.packing.pos j⟩)) := by
    intro j hj0
    obtain ⟨x, y, hnc⟩ := hcross_exists i0 j (Ne.symm hj0)
    obtain ⟨hxge, hyle, _⟩ := hnc_bounds i0 j x y hnc
    have hy0 : y = ⟨0, P.packing.pos j⟩ := Fin.ext (by have := hother_exc j hj0; dsimp; omega)
    rw [hy0] at hnc
    have hxlt : x.val < k + 1 := by rw [← hlen_i0]; exact x.isLt
    by_cases hxk1 : x.val = k - 1
    · left
      have hxfin : x = ⟨k - 1, by rw [hlen_i0]; omega⟩ := Fin.ext hxk1
      rw [hxfin] at hnc
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ _⟩, hnc.1⟩, hnc.1, fun hk_adj => ?_⟩
      have huniq := (hcross_unique i0 j (Ne.symm hj0) _ _ _ _ hnc (hnc_of_ne _ _ (Ne.symm hj0) hk_adj)).1
      have := congrArg Fin.val huniq; dsimp at this; omega
    · right
      have hxk : x.val = k := by omega
      have hxfin : x = ⟨k, by rw [hlen_i0]; omega⟩ := Fin.ext hxk
      rw [hxfin] at hnc
      have hnot : ¬ G.adj (P.packing.vert i0 ⟨k - 1, by rw [hlen_i0]; omega⟩) (P.packing.vert j ⟨0, P.packing.pos j⟩) := by
        intro hk1_adj
        have huniq := (hcross_unique i0 j (Ne.symm hj0) _ _ _ _ hnc (hnc_of_ne _ _ (Ne.symm hj0) hk1_adj)).1
        have := congrArg Fin.val huniq; dsimp at this; omega
      exact ⟨fun hmem => hnot (Finset.mem_filter.mp hmem).2, hnot, hnc.1⟩
  have hto_i0 : ∀ i, i ≠ i0 →
      (i ∈ S_in' ∧ G.adj (P.packing.vert i ⟨P.packing.len i - 1, Nat.sub_lt (P.packing.pos i) Nat.one_pos⟩) (P.packing.vert i0 ⟨1, by rw [hlen_i0]; omega⟩) ∧
        ¬ G.adj (P.packing.vert i ⟨P.packing.len i - 1, Nat.sub_lt (P.packing.pos i) Nat.one_pos⟩) (P.packing.vert i0 ⟨0, P.packing.pos i0⟩)) ∨
      (i ∉ S_in' ∧ ¬ G.adj (P.packing.vert i ⟨P.packing.len i - 1, Nat.sub_lt (P.packing.pos i) Nat.one_pos⟩) (P.packing.vert i0 ⟨1, by rw [hlen_i0]; omega⟩) ∧
        G.adj (P.packing.vert i ⟨P.packing.len i - 1, Nat.sub_lt (P.packing.pos i) Nat.one_pos⟩) (P.packing.vert i0 ⟨0, P.packing.pos i0⟩)) := by
    intro i hi0
    obtain ⟨x, y, hnc⟩ := hcross_exists i i0 hi0
    obtain ⟨hxge, hyle, _⟩ := hnc_bounds i i0 x y hnc
    have hxend : x = ⟨P.packing.len i - 1, Nat.sub_lt (P.packing.pos i) Nat.one_pos⟩ :=
      Fin.ext (by have := hlen_other i hi0; have := x.isLt; dsimp; omega)
    rw [hxend] at hnc
    by_cases hy1 : y.val = 1
    · left
      have hyfin : y = ⟨1, by rw [hlen_i0]; omega⟩ := Fin.ext hy1
      rw [hyfin] at hnc
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ _⟩, hnc.1⟩, hnc.1, fun h0_adj => ?_⟩
      have huniq := (hcross_unique i i0 hi0 _ _ _ _ hnc (hnc_of_ne _ _ hi0 h0_adj)).2
      have := congrArg Fin.val huniq; dsimp at this; omega
    · right
      have hy0 : y.val = 0 := by omega
      have hyfin : y = ⟨0, P.packing.pos i0⟩ := Fin.ext hy0
      rw [hyfin] at hnc
      have hnot : ¬ G.adj (P.packing.vert i ⟨P.packing.len i - 1, Nat.sub_lt (P.packing.pos i) Nat.one_pos⟩) (P.packing.vert i0 ⟨1, by rw [hlen_i0]; omega⟩) := by
        intro h1_adj
        have huniq := (hcross_unique i i0 hi0 _ _ _ _ hnc (hnc_of_ne _ _ hi0 h1_adj)).2
        have := congrArg Fin.val huniq; dsimp at this; omega
      exact ⟨fun hmem => hnot (Finset.mem_filter.mp hmem).2, hnot, hnc.1⟩
  -- Helper: build vertex bijection `Option (Fin r × Fin k) ≃ V` from any `σ : Fin r ≃ Fin (Fintype.card V / k)` with `σ 0 = i0`!
  let buildEquiv (σ : Fin r ≃ Fin (Fintype.card V / k)) (hσ0 : σ ⟨0, by omega⟩ = i0) :
      Option (Fin r × Fin k) ≃ V := by
    let f : Option (Fin r × Fin k) → V := fun v => match v with
      | none => P.packing.vert i0 ⟨k, by rw [hlen_i0]; omega⟩
      | some (i, j) => P.packing.vert (σ i) ⟨j.val, lt_of_lt_of_le j.isLt (P.len_ge_k (σ i))⟩
    have hf_inj : Function.Injective f := by
      intro a b hab
      cases a with
      | none =>
          cases b with
          | none => rfl
          | some q =>
              rcases q with ⟨i, j⟩
              by_cases hi : σ i = i0
              · dsimp [f] at hab
                have hcast : P.packing.vert (σ i) ⟨j.val, lt_of_lt_of_le j.isLt (P.len_ge_k (σ i))⟩ =
                    P.packing.vert i0 ⟨j.val, by rw [hlen_i0]; have := j.isLt; omega⟩ :=
                  vert_congr_cls P.packing hi _ _ rfl
                rw [hcast] at hab
                have hv := congrArg Fin.val (P.packing.nodup_intra i0 hab); dsimp at hv; have := j.isLt; omega
              · exact absurd hab (P.packing.disjoint_inter i0 (σ i) (Ne.symm hi) _ _)
      | some p =>
          cases b with
          | none =>
              rcases p with ⟨i, j⟩
              by_cases hi : σ i = i0
              · dsimp [f] at hab
                have hcast : P.packing.vert (σ i) ⟨j.val, lt_of_lt_of_le j.isLt (P.len_ge_k (σ i))⟩ =
                    P.packing.vert i0 ⟨j.val, by rw [hlen_i0]; have := j.isLt; omega⟩ :=
                  vert_congr_cls P.packing hi _ _ rfl
                rw [hcast] at hab
                have hv := congrArg Fin.val (P.packing.nodup_intra i0 hab); dsimp at hv; have := j.isLt; omega
              · exact absurd hab (P.packing.disjoint_inter (σ i) i0 hi _ _)
          | some q =>
              rcases p with ⟨i₁, j₁⟩; rcases q with ⟨i₂, j₂⟩
              dsimp [f] at hab
              have hσeq : σ i₁ = σ i₂ := by
                by_contra hne; exact P.packing.disjoint_inter (σ i₁) (σ i₂) hne _ _ hab
              have hi_eq := σ.injective hσeq; subst hi_eq
              have hv := congrArg Fin.val (P.packing.nodup_intra (σ i₁) hab)
              exact congrArg some (Prod.ext rfl (Fin.ext hv))
    exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hf_inj, by rw [card_option_fin_prod, hcard]⟩)
  -- Helper: `G.adj (P.vert i x) (P.vert j y)` iff chain arc OR nonchain arc!
  have hG_adj_iff : ∀ (i j : Fin (Fintype.card V / k)) (x : Fin (P.packing.len i)) (y : Fin (P.packing.len j)),
      G.adj (P.packing.vert i x) (P.packing.vert j y) ↔
      (i = j ∧ y.val = x.val + 1) ∨
      (i = i0 ∧ j = i0 ∧ x.val = k ∧ y.val = 0) ∨
      (i ≠ i0 ∧ j ≠ i0 ∧ i ≠ j ∧ x.val + 1 = k ∧ y.val = 0) ∨
      (i = i0 ∧ j ≠ i0 ∧ ((j ∈ S_out ∧ x.val + 1 = k ∧ y.val = 0) ∨ (j ∉ S_out ∧ x.val = k ∧ y.val = 0))) ∨
      (i ≠ i0 ∧ j = i0 ∧ ((i ∈ S_in' ∧ x.val + 1 = k ∧ y.val = 1) ∨ (i ∉ S_in' ∧ x.val + 1 = k ∧ y.val = 0))) := by
    intro i j x y
    constructor
    · intro hadj
      by_cases hch : isChainArc P (P.packing.vert i x) (P.packing.vert j y)
      · rcases hch with ⟨i', x', hx', h1, h2⟩
        have hi1 : i = i' := by by_contra h; exact P.packing.disjoint_inter i i' h _ _ h1
        have hi2 : j = i' := by by_contra h; exact P.packing.disjoint_inter j i' h _ _ h2
        subst hi1; subst hi2
        have hx1 := congrArg Fin.val (P.packing.nodup_intra _ h1)
        have hx2 := congrArg Fin.val (P.packing.nodup_intra _ h2)
        dsimp at hx1 hx2; exact Or.inl ⟨rfl, by omega⟩
      · have hnc : isNonchainArc P (P.packing.vert i x) (P.packing.vert j y) := ⟨hadj, hch⟩
        obtain ⟨hxge, hyle, hret⟩ := hnc_bounds i j x y hnc
        by_cases hij : i = j
        · subst hij
          obtain ⟨hii0, hxk, hy0⟩ := hret rfl
          exact Or.inr (Or.inl ⟨hii0, hii0, hxk, hy0⟩)
        · by_cases hi0 : i = i0
          · subst i
            have hj0 : j ≠ i0 := Ne.symm hij
            have hy0 : y.val = 0 := by have := hother_exc j hj0; omega
            have hyfin : y = ⟨0, P.packing.pos j⟩ := Fin.ext hy0
            rw [hyfin] at hadj
            have hxlt : x.val < k + 1 := by rw [← hlen_i0]; exact x.isLt
            rcases hfrom_i0 j hj0 with ⟨hmem, _, hnotk⟩ | ⟨hnmem, hnotk1, _⟩
            · have hxk1 : x.val + 1 = k := by
                by_contra hne; have hxk : x.val = k := by omega
                have hxfin : x = ⟨k, by rw [hlen_i0]; omega⟩ := Fin.ext hxk
                rw [hxfin] at hadj; exact hnotk hadj
              exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hj0, Or.inl ⟨hmem, hxk1, hy0⟩⟩)))
            · have hxk : x.val = k := by
                by_contra hne; have hxk1 : x.val = k - 1 := by omega
                have hxfin : x = ⟨k - 1, by rw [hlen_i0]; omega⟩ := Fin.ext hxk1
                rw [hxfin] at hadj; exact hnotk1 hadj
              exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hj0, Or.inr ⟨hnmem, hxk, hy0⟩⟩)))
          · by_cases hj0 : j = i0
            · subst j
              have hxend : x.val + 1 = k := by have := hlen_other i hi0; have := x.isLt; omega
              have hxfin : x = ⟨P.packing.len i - 1, Nat.sub_lt (P.packing.pos i) Nat.one_pos⟩ :=
                Fin.ext (by have := hlen_other i hi0; dsimp; omega)
              rw [hxfin] at hadj
              rcases hto_i0 i hi0 with ⟨hmem, _, hnot0⟩ | ⟨hnmem, hnot1, _⟩
              · have hy1 : y.val = 1 := by
                  by_contra hne; have hy0 : y.val = 0 := by omega
                  have hyfin : y = ⟨0, P.packing.pos i0⟩ := Fin.ext hy0
                  rw [hyfin] at hadj; exact hnot0 hadj
                exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hi0, rfl, Or.inl ⟨hmem, hxend, hy1⟩⟩)))
              · have hy0 : y.val = 0 := by
                  by_contra hne; have hy1 : y.val = 1 := by omega
                  have hyfin : y = ⟨1, by rw [hlen_i0]; omega⟩ := Fin.ext hy1
                  rw [hyfin] at hadj; exact hnot1 hadj
                exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hi0, rfl, Or.inr ⟨hnmem, hxend, hy0⟩⟩)))
            · have hxend : x.val + 1 = k := by have := hlen_other i hi0; have := x.isLt; omega
              have hy0 : y.val = 0 := by have := hother_exc j hj0; omega
              exact Or.inr (Or.inr (Or.inl ⟨hi0, hj0, hij, hxend, hy0⟩))
    · rintro (⟨hij, hstep⟩ | ⟨hi_eq, hj_eq, hxk, hy0⟩ | ⟨hi0, hj0, hij, hxend, hy0⟩ |
        ⟨hi_eq, hj0, ⟨hmem, hxk1, hy0⟩ | ⟨hnmem, hxk, hy0⟩⟩ |
        ⟨hi0, hj_eq, ⟨hmem, hxend, hy1⟩ | ⟨hnmem, hxend, hy0⟩⟩)
      · subst hij
        have hch := P.packing.isChain i x (by have := y.isLt; omega)
        have hfin : (⟨x.val + 1, by have := y.isLt; omega⟩ : Fin (P.packing.len i)) = y := Fin.ext hstep.symm
        rwa [hfin] at hch
      · subst i; subst j
        have hxfin : x = ⟨k, by rw [hlen_i0]; omega⟩ := Fin.ext hxk
        have hyfin : y = ⟨0, P.packing.pos i0⟩ := Fin.ext hy0
        rw [hxfin, hyfin]; exact hret_i0
      · have hxfin : x = ⟨P.packing.len i - 1, Nat.sub_lt (P.packing.pos i) Nat.one_pos⟩ :=
          Fin.ext (by have := hlen_other i hi0; dsimp; omega)
        have hyfin : y = ⟨0, P.packing.pos j⟩ := Fin.ext hy0
        rw [hxfin, hyfin]; exact hother_adj i j hi0 hj0 hij
      · subst i
        have hxfin : x = ⟨k - 1, by rw [hlen_i0]; omega⟩ := Fin.ext (by dsimp; omega)
        have hyfin : y = ⟨0, P.packing.pos j⟩ := Fin.ext hy0
        rw [hxfin, hyfin]; exact (Finset.mem_filter.mp hmem).2
      · subst i
        have hxfin : x = ⟨k, by rw [hlen_i0]; omega⟩ := Fin.ext hxk
        have hyfin : y = ⟨0, P.packing.pos j⟩ := Fin.ext hy0
        rw [hxfin, hyfin]
        rcases hfrom_i0 j hj0 with ⟨hm, _, _⟩ | ⟨_, _, hk_adj⟩
        · exact absurd hm hnmem
        · exact hk_adj
      · subst j
        have hxfin : x = ⟨P.packing.len i - 1, Nat.sub_lt (P.packing.pos i) Nat.one_pos⟩ :=
          Fin.ext (by have := hlen_other i hi0; dsimp; omega)
        have hyfin : y = ⟨1, by rw [hlen_i0]; omega⟩ := Fin.ext hy1
        rw [hxfin, hyfin]; exact (Finset.mem_filter.mp hmem).2
      · subst j
        have hxfin : x = ⟨P.packing.len i - 1, Nat.sub_lt (P.packing.pos i) Nat.one_pos⟩ :=
          Fin.ext (by have := hlen_other i hi0; dsimp; omega)
        have hyfin : y = ⟨0, P.packing.pos i0⟩ := Fin.ext hy0
        rw [hxfin, hyfin]
        rcases hto_i0 i hi0 with ⟨hm, _, _⟩ | ⟨_, _, h0_adj⟩
        · exact absurd hm hnmem
        · exact h0_adj
  -- Now split into the 3 exhaustive cases for `(S_in', S_out)`:
  let eFin : Fin r ≃ Fin (Fintype.card V / k) := Equiv.cast (congrArg Fin hr_eq.symm)
  by_cases hSin_empty : S_in' = ∅
  · -- Subcase 1: `S_in' = ∅` -> `G ≅ B_krt k r S_out.card`!
    let S_r : Finset (Fin r) := S_out.map eFin.symm.toEmbedding
    have hi0_not : eFin.symm i0 ∉ S_r := by
      intro h; obtain ⟨x, hx, heq⟩ := Finset.mem_map.mp h
      have hxi : x = i0 := eFin.symm.injective heq
      exact (Finset.mem_erase.mp (Finset.mem_filter.mp (hxi ▸ hx)).1).1 rfl
    obtain ⟨σ0, hσ0_0, hσ0_in, hσ0_out⟩ := exists_relabel_with_subset (by omega : 1 ≤ r) (eFin.symm i0) S_r hi0_not
    let σ : Fin r ≃ Fin (Fintype.card V / k) := σ0.trans eFin
    have hσ_0 : σ ⟨0, by omega⟩ = i0 := by simp [σ, hσ0_0]
    have ht_lt : S_out.card < r := by
      have hle : S_out.card ≤ (Finset.univ.erase i0).card := Finset.card_le_card (Finset.filter_subset _ _)
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hle; omega
    have hSr_card : S_r.card = S_out.card := Finset.card_map _
    have hσ_in : ∀ j : Fin r, 1 ≤ j.val → j.val ≤ S_out.card → σ j ∈ S_out := fun j h1 h2 => by
      have hm := hσ0_in j h1 (by omega)
      obtain ⟨x, hx, heq⟩ := Finset.mem_map.mp hm
      have : σ j = x := by dsimp [σ]; rw [← heq]; simp
      rwa [this]
    have hσ_out : ∀ j : Fin r, S_out.card < j.val → σ j ≠ i0 ∧ σ j ∉ S_out := fun j hgt => by
      obtain ⟨hne, hnot⟩ := hσ0_out j (by omega)
      refine ⟨fun h => hne (eFin.injective (by simpa [σ] using h)), fun h => hnot ?_⟩
      exact Finset.mem_map.mpr ⟨σ j, h, by simp [σ]⟩
    let eqv := buildEquiv σ hσ_0
    refine ⟨Sum.inl (Sum.inl ⟨S_out.card, ht_lt⟩), ⟨(⟨eqv, fun u v => ?_⟩ : (B_krt k r S_out.card).Iso G).symm⟩⟩
    -- Check `(B_krt k r S_out.card).adj u v ↔ G.adj (eqv u) (eqv v)`!
    cases u with
    | none =>
        cases v with
        | none =>
            simp only [B_krt, false_iff, eqv, buildEquiv, Equiv.ofBijective_apply]
            rw [hG_adj_iff]; omega
        | some q =>
            rcases q with ⟨i', j'⟩
            simp only [B_krt, eqv, buildEquiv, Equiv.ofBijective_apply]
            rw [hG_adj_iff]
            have h0_iff : σ i' = i0 ↔ i'.val = 0 := by
              rw [← hσ_0]; exact ⟨fun h => congrArg Fin.val (σ.injective h), fun h => congrArg σ (Fin.ext h)⟩
            constructor
            · rintro ⟨hj0, hi'0 | hi'gt⟩
              · exact Or.inr (Or.inl ⟨rfl, h0_iff.mpr hi'0, rfl, hj0⟩)
              · obtain ⟨hne0, hnotS⟩ := hσ_out i' hi'gt
                exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hne0, Or.inr ⟨hnotS, rfl, hj0⟩⟩)))
            · rintro (⟨_, hs⟩ | ⟨_, hσi0, _, hj0⟩ | ⟨hne, _, _, _, _⟩ | ⟨_, hne0, ⟨_, hk1, _⟩ | ⟨hnotS, _, hj0⟩⟩ | ⟨hne, _, _⟩)
              · have := j'.isLt; dsimp at hs; omega
              · exact ⟨hj0, Or.inl (h0_iff.mp hσi0)⟩
              · exact absurd rfl hne
              · dsimp at hk1; omega
              · refine ⟨hj0, Or.inr ?_⟩
                by_contra hle; push Not at hle
                have hi'ne0 : i'.val ≠ 0 := fun h0 => hne0 (h0_iff.mpr h0)
                exact hnotS (hσ_in i' (by omega) hle)
              · exact absurd rfl hne
    | some p =>
        rcases p with ⟨i, j⟩
        cases v with
        | none =>
            simp only [B_krt, eqv, buildEquiv, Equiv.ofBijective_apply]
            rw [hG_adj_iff]
            have h0_iff : σ i = i0 ↔ i.val = 0 := by
              rw [← hσ_0]; exact ⟨fun h => congrArg Fin.val (σ.injective h), fun h => congrArg σ (Fin.ext h)⟩
            constructor
            · rintro ⟨hi0, hend⟩; exact Or.inl ⟨h0_iff.mpr hi0, by dsimp; omega⟩
            · rintro (⟨hσi0, hs⟩ | ⟨_, _, hxk, hk0⟩ | ⟨_, hne0, _, _, _⟩ | ⟨_, hne0, _⟩ | ⟨_, _, ⟨_, _, hk1⟩ | ⟨_, _, hk0⟩⟩)
              · exact ⟨h0_iff.mp hσi0, by dsimp at hs; omega⟩
              · dsimp at hk0; omega
              · exact absurd rfl hne0
              · exact absurd rfl hne0
              · dsimp at hk1; omega
              · dsimp at hk0; omega
        | some q =>
            rcases q with ⟨i', j'⟩
            simp only [B_krt, eqv, buildEquiv, Equiv.ofBijective_apply]
            rw [hG_adj_iff]
            have h0i : σ i = i0 ↔ i.val = 0 := by
              rw [← hσ_0]; exact ⟨fun h => congrArg Fin.val (σ.injective h), fun h => congrArg σ (Fin.ext h)⟩
            have h0i' : σ i' = i0 ↔ i'.val = 0 := by
              rw [← hσ_0]; exact ⟨fun h => congrArg Fin.val (σ.injective h), fun h => congrArg σ (Fin.ext h)⟩
            have hne_iff : σ i ≠ σ i' ↔ i ≠ i' := ⟨fun h heq => h (congrArg σ heq), fun h heq => h (σ.injective heq)⟩
            constructor
            · rintro (⟨rfl, hs⟩ | ⟨hne, hend, hj0, hbr⟩)
              · exact Or.inl ⟨rfl, hs⟩
              · by_cases hi0 : i.val = 0
                · have hmem : σ i' ∈ S_out := by
                    rcases hbr with hne0 | ⟨h1, h2⟩
                    · exact absurd hi0 hne0
                    · exact hσ_in i' h1 h2
                  exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h0i.mpr hi0, fun h => hne (Fin.ext (hi0.trans (h0i'.mp h).symm)),
                    Or.inl ⟨hmem, hend, hj0⟩⟩)))
                · by_cases hi'0 : i'.val = 0
                  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨fun h => hi0 (h0i.mp h), h0i'.mpr hi'0,
                      Or.inr ⟨by rw [hSin_empty]; simp, hend, hj0⟩⟩)))
                  · exact Or.inr (Or.inr (Or.inl ⟨fun h => hi0 (h0i.mp h), fun h => hi'0 (h0i'.mp h),
                      hne_iff.mpr hne, hend, hj0⟩))
            · rintro (⟨heq, hs⟩ | ⟨_, _, hxk, _⟩ | ⟨hi0, hj0, hne, hend, hj0'⟩ |
                ⟨hi0, hj0, ⟨hmem, hend, hj0'⟩ | ⟨_, hxk, _⟩⟩ |
                ⟨hi0, hj0, ⟨hmem, _, _⟩ | ⟨_, hend, hj0'⟩⟩)
              · exact Or.inl ⟨σ.injective heq, hs⟩
              · have := j.isLt; dsimp at hxk; omega
              · exact Or.inr ⟨hne_iff.mp hne, hend, hj0', Or.inl (fun h => hi0 (h0i.mpr h))⟩
              · refine Or.inr ⟨fun h => hj0 (h ▸ hi0), hend, hj0', Or.inr ⟨?_, ?_⟩⟩
                · have : i'.val ≠ 0 := fun h => hj0 (h0i'.mpr h); omega
                · by_contra hgt; push Not at hgt; exact (hσ_out i' hgt).2 hmem
              · have := j.isLt; dsimp at hxk; omega
              · rw [hSin_empty] at hmem; simp at hmem
              · exact Or.inr ⟨fun h => hi0 (h.symm ▸ hj0), hend, hj0', Or.inl (fun h => hi0 (h0i.mpr h))⟩
  · -- `S_in' ≠ ∅`: either `S_out = ∅` (`(B_krt k r |S_in'|).rev`) or `S_in' = S_out = {i*}` (`C_kr k r`)!
    obtain ⟨iStar, hiStar⟩ := Finset.nonempty_iff_ne_empty.mpr hSin_empty
    by_cases hSout_empty : S_out = ∅
    · -- Subcase 2: `S_out = ∅, S_in' ≠ ∅` -> `G ≅ (B_krt k r S_in'.card).rev`!
      let S_r : Finset (Fin r) := S_in'.map eFin.symm.toEmbedding
      have hi0_not : eFin.symm i0 ∉ S_r := by
        intro h; obtain ⟨x, hx, heq⟩ := Finset.mem_map.mp h
        have hxi : x = i0 := eFin.symm.injective heq
        exact (Finset.mem_erase.mp (Finset.mem_filter.mp (hxi ▸ hx)).1).1 rfl
      obtain ⟨σ0, hσ0_0, hσ0_in, hσ0_out⟩ := exists_relabel_with_subset (by omega : 1 ≤ r) (eFin.symm i0) S_r hi0_not
      let σ : Fin r ≃ Fin (Fintype.card V / k) := σ0.trans eFin
      have hσ_0 : σ ⟨0, by omega⟩ = i0 := by simp [σ, hσ0_0]
      have ht_lt : S_in'.card < r := by
        have hle : S_in'.card ≤ (Finset.univ.erase i0).card := Finset.card_le_card (Finset.filter_subset _ _)
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hle; omega
      have hSr_card : S_r.card = S_in'.card := Finset.card_map _
      have hσ_in : ∀ i : Fin r, 1 ≤ i.val → i.val ≤ S_in'.card → σ i ∈ S_in' := fun i h1 h2 => by
        have hm := hσ0_in i h1 (by omega)
        obtain ⟨x, hx, heq⟩ := Finset.mem_map.mp hm
        have : σ i = x := by dsimp [σ]; rw [← heq]; simp
        rwa [this]
      have hσ_out : ∀ i : Fin r, S_in'.card < i.val → σ i ≠ i0 ∧ σ i ∉ S_in' := fun i hgt => by
        obtain ⟨hne, hnot⟩ := hσ0_out i (by omega)
        refine ⟨fun h => hne (eFin.injective (by simpa [σ] using h)), fun h => hnot ?_⟩
        exact Finset.mem_map.mpr ⟨σ i, h, by simp [σ]⟩
      -- Map `Option (Fin r × Fin k) ≃ V` by reversing EVERY chain:
      -- `none ↦ P[i0, 0]`, `some (0, j) ↦ P[i0, k - j]`, `some (i, j) ↦ P[σ i, k - 1 - j]` (`i ≠ 0`)!
      let fRev : Option (Fin r × Fin k) → V := fun v => match v with
        | none => P.packing.vert i0 ⟨0, P.packing.pos i0⟩
        | some (i, j) =>
            if hi : i.val = 0 then
              P.packing.vert i0 ⟨k - j.val, by rw [hlen_i0]; have := j.isLt; omega⟩
            else
              P.packing.vert (σ i) ⟨k - 1 - j.val, by
                have hne : σ i ≠ i0 := fun h => hi (congrArg Fin.val (σ.injective (h.trans hσ_0.symm)))
                rw [hlen_other (σ i) hne]; have := j.isLt; omega⟩
      have hfRev_inj : Function.Injective fRev := by
        intro a b hab
        cases a with
        | none =>
            cases b with
            | none => rfl
            | some q =>
                rcases q with ⟨i, j⟩; dsimp only [fRev] at hab; split_ifs at hab with hi
                · have hv := congrArg Fin.val (P.packing.nodup_intra i0 hab); dsimp at hv; have := j.isLt; omega
                · have hne : σ i ≠ i0 := fun h => hi (congrArg Fin.val (σ.injective (h.trans hσ_0.symm)))
                  exact absurd hab (P.packing.disjoint_inter i0 (σ i) hne.symm _ _)
        | some p =>
            rcases p with ⟨i₁, j₁⟩
            cases b with
            | none =>
                dsimp only [fRev] at hab; split_ifs at hab with hi
                · have hv := congrArg Fin.val (P.packing.nodup_intra i0 hab); dsimp at hv; have := j₁.isLt; omega
                · have hne : σ i₁ ≠ i0 := fun h => hi (congrArg Fin.val (σ.injective (h.trans hσ_0.symm)))
                  exact absurd hab (P.packing.disjoint_inter (σ i₁) i0 hne _ _)
            | some q =>
                rcases q with ⟨i₂, j₂⟩; dsimp only [fRev] at hab
                split_ifs at hab with h1 h2 h2'
                · have hv := congrArg Fin.val (P.packing.nodup_intra i0 hab)
                  dsimp only at hv
                  have := j₁.isLt; have := j₂.isLt
                  exact congrArg some (Prod.ext (Fin.ext (h1.trans h2.symm)) (Fin.ext (by dsimp only; omega)))
                · have hne : σ i₂ ≠ i0 := fun h => h2 (congrArg Fin.val (σ.injective (h.trans hσ_0.symm)))
                  exact absurd hab (P.packing.disjoint_inter i0 (σ i₂) hne.symm _ _)
                · have hne : σ i₁ ≠ i0 := fun h => h1 (congrArg Fin.val (σ.injective (h.trans hσ_0.symm)))
                  exact absurd hab (P.packing.disjoint_inter (σ i₁) i0 hne _ _)
                · have hσeq : σ i₁ = σ i₂ := by
                    by_contra hne; exact P.packing.disjoint_inter (σ i₁) (σ i₂) hne _ _ hab
                  have hi_eq := σ.injective hσeq; subst hi_eq
                  have hv := congrArg Fin.val (P.packing.nodup_intra _ hab)
                  dsimp only at hv
                  have := j₁.isLt; have := j₂.isLt
                  exact congrArg some (Prod.ext rfl (Fin.ext (by dsimp only; omega)))
      let eqvRev : Option (Fin r × Fin k) ≃ V :=
        Equiv.ofBijective fRev ((Fintype.bijective_iff_injective_and_card fRev).mpr
          ⟨hfRev_inj, by rw [card_option_fin_prod, hcard]⟩)
      have hiso : (B_krt k r S_in'.card).rev.Iso G := {
        toEquiv := eqvRev
        map_adj_iff := fun u v => by
          change (B_krt k r S_in'.card).adj v u ↔ G.adj (fRev u) (fRev v)
          have h0_iff : ∀ a : Fin r, σ a = i0 ↔ a.val = 0 := fun a => by
            rw [← hσ_0]; exact ⟨fun h => congrArg Fin.val (σ.injective h), fun h => congrArg σ (Fin.ext h)⟩
          cases u with
          | none =>
              cases v with
              | none =>
                  simp only [B_krt, false_iff, fRev]; rw [hG_adj_iff]; omega
              | some q =>
                  rcases q with ⟨i', j'⟩
                  dsimp only [fRev, B_krt]
                  by_cases hi'0 : i'.val = 0
                  · conv_rhs => simp only [hi'0, ↓reduceDIte]
                    rw [hG_adj_iff]
                    constructor
                    · rintro ⟨_, hend⟩; exact Or.inl ⟨rfl, by have := j'.isLt; dsimp; omega⟩
                    · rintro (⟨_, hs⟩ | ⟨_, _, hxk, _⟩ | ⟨h, _, _, _, _⟩ | ⟨_, h, _⟩ | ⟨h, _, _⟩)
                      · exact ⟨hi'0, by have := j'.isLt; dsimp at hs; omega⟩
                      · dsimp at hxk; omega
                      · exact absurd rfl h
                      · exact absurd rfl h
                      · exact absurd rfl h
                  · conv_rhs => simp only [hi'0, ↓reduceDIte]
                    rw [hG_adj_iff]
                    have hne0 : σ i' ≠ i0 := fun h => hi'0 ((h0_iff i').mp h)
                    constructor
                    · rintro ⟨h0, _⟩; exact absurd h0 hi'0
                    · rintro (⟨h, _⟩ | ⟨_, h, _, _⟩ | ⟨h, _, _, _, _⟩ | ⟨_, _, ⟨_, hk1, _⟩ | ⟨_, hxk, _⟩⟩ | ⟨h, _, _⟩)
                      · exact absurd h.symm hne0
                      · exact absurd h hne0
                      · exact absurd rfl h
                      · dsimp at hk1; omega
                      · dsimp at hxk; omega
                      · exact absurd rfl h
          | some p =>
              rcases p with ⟨i, j⟩
              cases v with
              | none =>
                  dsimp only [fRev, B_krt]
                  by_cases hi0 : i.val = 0
                  · conv_rhs => simp only [hi0, ↓reduceDIte]
                    rw [hG_adj_iff]
                    constructor
                    · rintro ⟨hj0, _⟩; exact Or.inr (Or.inl ⟨rfl, rfl, by dsimp; omega, rfl⟩)
                    · rintro (⟨_, hs⟩ | ⟨_, _, hxk, _⟩ | ⟨h, _, _, _, _⟩ | ⟨_, h, _⟩ | ⟨h, _, _⟩)
                      · dsimp at hs; omega
                      · exact ⟨by have := j.isLt; dsimp at hxk; omega, Or.inl hi0⟩
                      · exact absurd rfl h
                      · exact absurd rfl h
                      · exact absurd rfl h
                  · conv_rhs => simp only [hi0, ↓reduceDIte]
                    rw [hG_adj_iff]
                    have hne0 : σ i ≠ i0 := fun h => hi0 ((h0_iff i).mp h)
                    constructor
                    · rintro ⟨hj0, h0 | hgt⟩
                      · exact absurd h0 hi0
                      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hne0, rfl,
                          Or.inr ⟨(hσ_out i hgt).2, by have := j.isLt; dsimp; omega, rfl⟩⟩)))
                    · rintro (⟨h, _⟩ | ⟨h, _, _, _⟩ | ⟨_, h, _, _, _⟩ | ⟨h, _, _⟩ |
                        ⟨_, _, ⟨_, _, hk1⟩ | ⟨hnmem, hend, _⟩⟩)
                      · exact absurd h hne0
                      · exact absurd h hne0
                      · exact absurd rfl h
                      · exact absurd h hne0
                      · dsimp at hk1; omega
                      · refine ⟨by have := j.isLt; dsimp at hend; omega, Or.inr ?_⟩
                        by_contra hle; push Not at hle
                        exact hnmem (hσ_in i (by omega) hle)
              | some q =>
                  rcases q with ⟨i', j'⟩
                  dsimp only [fRev, B_krt]
                  by_cases hi0 : i.val = 0 <;> by_cases hi'0 : i'.val = 0
                  · conv_rhs => simp only [hi0, hi'0, ↓reduceDIte]
                    rw [hG_adj_iff]
                    have hii' : i = i' := Fin.ext (hi0.trans hi'0.symm)
                    constructor
                    · rintro (⟨_, hs⟩ | ⟨hne, _, _, _⟩)
                      · exact Or.inl ⟨rfl, by have := j.isLt; have := j'.isLt; dsimp; omega⟩
                      · exact absurd hii'.symm hne
                    · rintro (⟨_, hs⟩ | ⟨_, _, _, h0⟩ | ⟨h, _, _, _, _⟩ | ⟨_, h, _⟩ | ⟨h, _, _⟩)
                      · exact Or.inl ⟨hii'.symm, by have := j.isLt; have := j'.isLt; dsimp at hs; omega⟩
                      · have := j'.isLt; dsimp at h0; omega
                      · exact absurd rfl h
                      · exact absurd rfl h
                      · exact absurd rfl h
                  · conv_rhs => simp only [hi0, hi'0, ↓reduceDIte]
                    rw [hG_adj_iff]
                    have hne0 : σ i' ≠ i0 := fun h => hi'0 ((h0_iff i').mp h)
                    have hneii' : i' ≠ i := fun h => hi'0 (by rw [h]; exact hi0)
                    constructor
                    · rintro (⟨h, _⟩ | ⟨_, hend, hj0, _⟩)
                      · exact absurd h hneii'
                      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hne0,
                          Or.inr ⟨by rw [hSout_empty]; simp, by dsimp; omega, by have := j'.isLt; dsimp; omega⟩⟩)))
                    · rintro (⟨h, _⟩ | ⟨_, h, _, _⟩ | ⟨h, _, _, _, _⟩ |
                        ⟨_, _, ⟨hmem, _, _⟩ | ⟨_, hxk, hy0⟩⟩ | ⟨h, _, _⟩)
                      · exact absurd h.symm hne0
                      · exact absurd h hne0
                      · exact absurd rfl h
                      · rw [hSout_empty] at hmem; simp at hmem
                      · exact Or.inr ⟨hneii', by have := j'.isLt; dsimp at hy0; omega,
                          by have := j.isLt; dsimp at hxk; omega, Or.inl hi'0⟩
                      · exact absurd rfl h
                  · conv_rhs => simp only [hi0, hi'0, ↓reduceDIte]
                    rw [hG_adj_iff]
                    have hne0 : σ i ≠ i0 := fun h => hi0 ((h0_iff i).mp h)
                    have hneii' : i' ≠ i := fun h => hi0 (by rw [← h]; exact hi'0)
                    constructor
                    · rintro (⟨h, _⟩ | ⟨_, hend, hj0, hbr⟩)
                      · exact absurd h hneii'
                      · have hmem : σ i ∈ S_in' := by
                          rcases hbr with h | ⟨h1, h2⟩
                          · exact absurd hi'0 h
                          · exact hσ_in i h1 h2
                        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hne0, rfl,
                          Or.inl ⟨hmem, by have := j.isLt; dsimp; omega, by dsimp; omega⟩⟩)))
                    · rintro (⟨h, _⟩ | ⟨h, _, _, _⟩ | ⟨_, h, _, _, _⟩ | ⟨h, _, _⟩ |
                        ⟨_, _, ⟨hmem, hend, hy1⟩ | ⟨_, _, hy0⟩⟩)
                      · exact absurd h hne0
                      · exact absurd h hne0
                      · exact absurd rfl h
                      · exact absurd h hne0
                      · refine Or.inr ⟨hneii', by have := j'.isLt; dsimp at hy1; omega,
                          by have := j.isLt; dsimp at hend; omega, Or.inr ⟨by omega, ?_⟩⟩
                        by_contra hgt; push Not at hgt; exact (hσ_out i hgt).2 hmem
                      · have := j'.isLt; dsimp at hy0; omega
                  · conv_rhs => simp only [hi0, hi'0, ↓reduceDIte]
                    rw [hG_adj_iff]
                    have hne0 : σ i ≠ i0 := fun h => hi0 ((h0_iff i).mp h)
                    have hne0' : σ i' ≠ i0 := fun h => hi'0 ((h0_iff i').mp h)
                    constructor
                    · rintro (⟨rfl, hs⟩ | ⟨hne, hend, hj0, _⟩)
                      · exact Or.inl ⟨rfl, by have := j.isLt; have := j'.isLt; dsimp; omega⟩
                      · exact Or.inr (Or.inr (Or.inl ⟨hne0, hne0', fun h => hne (σ.injective h.symm),
                          by have := j.isLt; dsimp; omega, by have := j'.isLt; dsimp; omega⟩))
                    · rintro (⟨heq, hs⟩ | ⟨h, _, _, _⟩ | ⟨_, _, hne, hend, hy0⟩ | ⟨h, _, _⟩ | ⟨_, h, _⟩)
                      · exact Or.inl ⟨(σ.injective heq).symm, by have := j.isLt; have := j'.isLt; dsimp at hs; omega⟩
                      · exact absurd h hne0
                      · exact Or.inr ⟨fun h => hne (congrArg σ h.symm), by have := j'.isLt; dsimp at hy0; omega,
                          by have := j.isLt; dsimp at hend; omega, Or.inl hi'0⟩
                      · exact absurd h hne0
                      · exact absurd h hne0'
      }
      exact exists_idx_of_iso_B_rev hk (by omega) ht_lt hiso.symm
    · -- Subcase 3: Both `S_in'` and `S_out` are nonempty! By `hSin_Sout`, `S_in' = S_out = {iStar}` -> `G ≅ C_kr k r`!
      obtain ⟨jStar, hjStar⟩ := Finset.nonempty_iff_ne_empty.mpr hSout_empty
      have hij_eq : iStar = jStar := hSin_Sout iStar hiStar jStar hjStar
      subst hij_eq
      have hSin_eq : S_in' = {iStar} := by
        ext i; simp only [Finset.mem_singleton]
        exact ⟨fun hi => hSin_Sout i hi iStar hjStar, fun h => h ▸ hiStar⟩
      have hSout_eq : S_out = {iStar} := by
        ext j; simp only [Finset.mem_singleton]
        exact ⟨fun hj => (hSin_Sout iStar hiStar j hj).symm, fun h => h ▸ hjStar⟩
      have hiStar_ne0 : iStar ≠ i0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hiStar).1).1
      obtain ⟨σ0, hσ0_0, hσ0_in, hσ0_out⟩ := exists_relabel_with_subset (by omega : 1 ≤ r)
        (eFin.symm i0) {eFin.symm iStar} (by simp [eFin.symm.injective.ne hiStar_ne0.symm])
      let σ : Fin r ≃ Fin (Fintype.card V / k) := σ0.trans eFin
      have hσ_0 : σ ⟨0, by omega⟩ = i0 := by simp [σ, hσ0_0]
      have hσ_1 : σ ⟨1, by omega⟩ = iStar := by
        have hm := hσ0_in ⟨1, by omega⟩ (by dsimp; omega) (by simp)
        simp only [Finset.mem_singleton] at hm
        dsimp [σ]; rw [hm]; simp
      have h0_iff : ∀ a : Fin r, σ a = i0 ↔ a.val = 0 := fun a => by
        rw [← hσ_0]; exact ⟨fun h => congrArg Fin.val (σ.injective h), fun h => congrArg σ (Fin.ext h)⟩
      have h1_iff : ∀ a : Fin r, σ a = iStar ↔ a.val = 1 := fun a => by
        rw [← hσ_1]; exact ⟨fun h => congrArg Fin.val (σ.injective h), fun h => congrArg σ (Fin.ext h)⟩
      let eqv := buildEquiv σ hσ_0
      refine ⟨Sum.inr false, ⟨(⟨eqv, fun u v => ?_⟩ : (C_kr k r).Iso G).symm⟩⟩
      cases u with
      | none =>
          cases v with
          | none => simp only [C_kr, false_iff, eqv, buildEquiv, Equiv.ofBijective_apply]; rw [hG_adj_iff]; omega
          | some q =>
              rcases q with ⟨i', j'⟩
              simp only [C_kr, eqv, buildEquiv, Equiv.ofBijective_apply]; rw [hG_adj_iff]
              constructor
              · rintro ⟨hj0, hne1⟩
                by_cases hi'0 : i'.val = 0
                · exact Or.inr (Or.inl ⟨rfl, (h0_iff i').mpr hi'0, rfl, hj0⟩)
                · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, fun h => hi'0 ((h0_iff i').mp h),
                    Or.inr ⟨by rw [hSout_eq]; simp [h1_iff, hne1], rfl, hj0⟩⟩)))
              · rintro (⟨_, hs⟩ | ⟨_, h0, _, hj0⟩ | ⟨h, _, _, _, _⟩ | ⟨_, hne0, ⟨_, hk1, _⟩ | ⟨hnotS, _, hj0⟩⟩ | ⟨h, _, _⟩)
                · have := j'.isLt; dsimp at hs; omega
                · exact ⟨hj0, by have := (h0_iff i').mp h0; omega⟩
                · exact absurd rfl h
                · dsimp at hk1; omega
                · rw [hSout_eq, Finset.mem_singleton, h1_iff] at hnotS; exact ⟨hj0, hnotS⟩
                · exact absurd rfl h
      | some p =>
          rcases p with ⟨i, j⟩
          cases v with
          | none =>
              simp only [C_kr, eqv, buildEquiv, Equiv.ofBijective_apply]; rw [hG_adj_iff]
              constructor
              · rintro ⟨hi0, hend⟩; exact Or.inl ⟨(h0_iff i).mpr hi0, by dsimp; omega⟩
              · rintro (⟨h0, hs⟩ | ⟨_, _, _, hk0⟩ | ⟨_, h, _, _, _⟩ | ⟨_, h, _⟩ | ⟨_, _, ⟨_, _, hk1⟩ | ⟨_, _, hk0⟩⟩)
                · exact ⟨(h0_iff i).mp h0, by dsimp at hs; omega⟩
                · dsimp at hk0; omega
                · exact absurd rfl h
                · exact absurd rfl h
                · dsimp at hk1; omega
                · dsimp at hk0; omega
          | some q =>
              rcases q with ⟨i', j'⟩
              simp only [C_kr, eqv, buildEquiv, Equiv.ofBijective_apply]; rw [hG_adj_iff]
              constructor
              · rintro (⟨rfl, hs⟩ | ⟨hi0, hi'1, hend, hj0⟩ | ⟨hi1, hi'0, hend, hj1⟩ | ⟨hne, hi_ne0, hnot10, hend, hj0⟩)
                · exact Or.inl ⟨rfl, hs⟩
                · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨(h0_iff i).mpr hi0, fun h => by have := (h0_iff i').mp h; omega,
                    Or.inl ⟨by rw [hSout_eq, Finset.mem_singleton, h1_iff]; exact hi'1, hend, hj0⟩⟩)))
                · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨fun h => by have := (h0_iff i).mp h; omega, (h0_iff i').mpr hi'0,
                    Or.inl ⟨by rw [hSin_eq, Finset.mem_singleton, h1_iff]; exact hi1, hend, hj1⟩⟩)))
                · by_cases hi'0 : i'.val = 0
                  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨fun h => hi_ne0 ((h0_iff i).mp h), (h0_iff i').mpr hi'0,
                      Or.inr ⟨by rw [hSin_eq, Finset.mem_singleton, h1_iff]; exact fun h1 => hnot10 ⟨h1, hi'0⟩, hend, hj0⟩⟩)))
                  · exact Or.inr (Or.inr (Or.inl ⟨fun h => hi_ne0 ((h0_iff i).mp h), fun h => hi'0 ((h0_iff i').mp h),
                      fun h => hne (σ.injective h), hend, hj0⟩))
              · rintro (⟨heq, hs⟩ | ⟨_, _, hxk, _⟩ | ⟨hi0, hi'0, hne, hend, hj0⟩ |
                  ⟨hi0, hi'0, ⟨hmem, hend, hj0⟩ | ⟨_, hxk, _⟩⟩ |
                  ⟨hi0, hi'0, ⟨hmem, hend, hj1⟩ | ⟨hnmem, hend, hj0⟩⟩)
                · exact Or.inl ⟨σ.injective heq, hs⟩
                · have := j.isLt; dsimp at hxk; omega
                · exact Or.inr (Or.inr (Or.inr ⟨fun h => hne (congrArg σ h), fun h => hi0 ((h0_iff i).mpr h),
                    fun ⟨_, h0⟩ => hi'0 ((h0_iff i').mpr h0), hend, hj0⟩))
                · rw [hSout_eq, Finset.mem_singleton, h1_iff] at hmem
                  exact Or.inr (Or.inl ⟨(h0_iff i).mp hi0, hmem, hend, hj0⟩)
                · have := j.isLt; dsimp at hxk; omega
                · rw [hSin_eq, Finset.mem_singleton, h1_iff] at hmem
                  exact Or.inr (Or.inr (Or.inl ⟨hmem, (h0_iff i').mp hi'0, hend, hj1⟩))
                · rw [hSin_eq, Finset.mem_singleton, h1_iff] at hnmem
                  exact Or.inr (Or.inr (Or.inr ⟨fun h => hi0 (h.symm ▸ hi'0), fun h => hi0 ((h0_iff i).mpr h),
                    fun ⟨h1, _⟩ => hnmem h1, hend, hj0⟩))

/-- Pure natural-number arithmetic helper for Case 2 (`Δ₂ ≥ 2` analysis). -/
private lemma case2_delta2_analysis (a0 a1 b0 b1 c : ℕ) (isK2 : Bool)
    (ha : 1 ≤ a0 + a1) (hb : 1 ≤ b0 + b1) (ha1 : a1 ≤ 1) (hb1 : b1 ≤ 1)
    (hc1 : c ≤ a0) (hc2 : c ≤ b0)
    (hineq : (a0 + a1) * (b0 + b1) + a0 * a1 + b0 * b1 + 2 ≤
      (a0 + a1) + (b0 + b1) + c + (if isK2 then a1 * b1 else 0)) :
    (a1 = 0 ∧ b1 = 0 ∧
      ((a0 = 1 ∧ c = 1 ∧ 1 ≤ b0) ∨ (b0 = 1 ∧ c = 1 ∧ 1 ≤ a0) ∨ (a0 = 2 ∧ b0 = 2 ∧ c = 2))) ∨
    (isK2 = true ∧ a1 = 1 ∧ b1 = 1 ∧ a0 = 0 ∧ b0 = 0 ∧ c = 0) := by
  have h00 : ∀ x y z : ℕ, 1 ≤ x → 1 ≤ y → z ≤ x → z ≤ y → x * y + 2 ≤ x + y + z →
      (x = 1 ∧ z = 1) ∨ (y = 1 ∧ z = 1) ∨ (x = 2 ∧ y = 2 ∧ z = 2) := by
    intro x y z hx hy hzx hzy hle
    by_cases hx1 : x = 1
    · left; subst hx1; simp at hle; omega
    · by_cases hy1 : y = 1
      · right; left; subst hy1; simp at hle; omega
      · right; right
        have h22 : 2 ≤ x ∧ 2 ≤ y := ⟨by omega, by omega⟩
        by_cases hxy : x ≤ y
        · have hy2 : y = 2 := by nlinarith
          have hx2 : x = 2 := by omega
          subst hx2; subst hy2; simp at hle; omega
        · have hx2 : x = 2 := by nlinarith
          have hy2 : y = 2 := by omega
          subst hx2; subst hy2; simp at hle; omega
  cases isK2 <;> interval_cases a1 <;> interval_cases b1
  · left; rcases h00 a0 b0 c (by omega) (by omega) hc1 hc2 (by simpa using hineq) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · exact ⟨rfl, rfl, Or.inl ⟨h1, h2, by omega⟩⟩
    · exact ⟨rfl, rfl, Or.inr (Or.inl ⟨h1, h2, by omega⟩)⟩
    · exact ⟨rfl, rfl, Or.inr (Or.inr ⟨h1, h2, h3⟩)⟩
  · exfalso; simp at hineq; nlinarith
  · exfalso; simp at hineq; nlinarith
  · exfalso; simp at hineq; nlinarith
  · left; rcases h00 a0 b0 c (by omega) (by omega) hc1 hc2 (by simpa using hineq) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · exact ⟨rfl, rfl, Or.inl ⟨h1, h2, by omega⟩⟩
    · exact ⟨rfl, rfl, Or.inr (Or.inl ⟨h1, h2, by omega⟩)⟩
    · exact ⟨rfl, rfl, Or.inr (Or.inr ⟨h1, h2, h3⟩)⟩
  · exfalso; simp at hineq; nlinarith
  · exfalso; simp at hineq; nlinarith
  · right; simp at hineq
    have hb0 : b0 = 0 := by nlinarith
    have ha0 : a0 = 0 := by nlinarith
    exact ⟨rfl, rfl, rfl, ha0, hb0, by omega⟩

/-- Build `Option (Fin r × Fin k) ≃ V` sending `none ↦ w` and `some (i, j) ↦ P[σ i, j]` when every chain has order `k`. -/
private noncomputable def buildWEquiv [Fintype V] [DecidableEq V] {G : Digraph V} {k r : ℕ}
    {E : CleanEndpointData G k} (P : MinPathPacking G k E) (w : V) (hw_mem : w ∈ remSet P)
    (hlen_k : ∀ i : Fin (Fintype.card V / k), P.packing.len i = k)
    (hcard : Fintype.card V = k * r + 1)
    (σ : Fin r ≃ Fin (Fintype.card V / k)) : Option (Fin r × Fin k) ≃ V := by
  let f : Option (Fin r × Fin k) → V := fun v => match v with
    | none => w
    | some (i, j) => P.packing.vert (σ i) ⟨j.val, by rw [hlen_k]; exact j.isLt⟩
  have hf_inj : Function.Injective f := by
    intro a b hab
    cases a with
    | none => cases b with
        | none => rfl
        | some q =>
            dsimp only [f] at hab
            exact absurd (hab.symm ▸ hw_mem) (vert_not_mem_remSet P (σ q.1) _)
    | some p => cases b with
        | none =>
            dsimp only [f] at hab
            exact absurd (hab ▸ hw_mem) (vert_not_mem_remSet P (σ p.1) _)
        | some q =>
            dsimp only [f] at hab
            have hσeq : σ p.1 = σ q.1 := by
              by_contra h; exact P.packing.disjoint_inter (σ p.1) (σ q.1) h _ _ hab
            have hi := σ.injective hσeq
            rcases p with ⟨i₁, j₁⟩; rcases q with ⟨i₂, j₂⟩; dsimp only at hi; subst hi
            have hv := congrArg Fin.val (P.packing.nodup_intra (σ i₁) hab)
            dsimp only at hv
            exact congrArg some (Prod.ext rfl (Fin.ext hv))
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf_inj, by rw [card_option_fin_prod, hcard]⟩)

private lemma buildWEquiv_none [Fintype V] [DecidableEq V] {G : Digraph V} {k r : ℕ}
    {E : CleanEndpointData G k} (P : MinPathPacking G k E) (w : V) (hw_mem : w ∈ remSet P)
    (hlen_k : ∀ i : Fin (Fintype.card V / k), P.packing.len i = k)
    (hcard : Fintype.card V = k * r + 1)
    (σ : Fin r ≃ Fin (Fintype.card V / k)) :
    buildWEquiv P w hw_mem hlen_k hcard σ none = w := rfl

private lemma buildWEquiv_some [Fintype V] [DecidableEq V] {G : Digraph V} {k r : ℕ}
    {E : CleanEndpointData G k} (P : MinPathPacking G k E) (w : V) (hw_mem : w ∈ remSet P)
    (hlen_k : ∀ i : Fin (Fintype.card V / k), P.packing.len i = k)
    (hcard : Fintype.card V = k * r + 1)
    (σ : Fin r ≃ Fin (Fintype.card V / k)) (i : Fin r) (j : Fin k) :
    buildWEquiv P w hw_mem hlen_k hcard σ (some (i, j)) =
      P.packing.vert (σ i) ⟨j.val, by rw [hlen_k]; exact j.isLt⟩ := rfl

/-- Case 2 (`a0 = c = 1`, `A1 = B1 = ∅`). The proof uses `B_krt k r S_out.card` to exhibit an index `idx` with `G ≅ extremalDigraph k r idx`. -/
private lemma case2_iso_B [Fintype V] [DecidableEq V] {G : Digraph V} {k r : ℕ}
    (hk : 2 ≤ k) (hr : 4 ≤ r) (hcard : Fintype.card V = k * r + 1)
    {E : CleanEndpointData G k} (P : MinPathPacking G k E) (w : V) (hw_mem : w ∈ remSet P)
    (hr_eq : Fintype.card V / k = r)
    (hlen_k : ∀ i : Fin (Fintype.card V / k), P.packing.len i = k)
    (A0 A1 B0 B1 : Finset (Fin (Fintype.card V / k)))
    (F_miss : Finset (Fin (Fintype.card V / k) × Fin (Fintype.card V / k)))
    (hA1_e : A1 = ∅) (hB1_e : B1 = ∅)
    (hF_eq : F_miss = (A0 ×ˢ B0).filter fun ij => ij.1 ≠ ij.2)
    (ha1 : A0.card = 1) (hc1 : (A0 ∩ B0).card = 1)
    (hG_adj : ∀ u v : V, G.adj u v ↔
      (∃ (i : Fin (Fintype.card V / k)) (x : Fin (P.packing.len i)) (hx : x.val + 1 < P.packing.len i),
        u = P.packing.vert i x ∧ v = P.packing.vert i ⟨x.val + 1, hx⟩) ∨
      (∃ i ∈ A0, u = P.packing.vert i ⟨k - 1, by rw [hlen_k]; omega⟩ ∧ v = w) ∨
      (∃ i ∈ A1, u = P.packing.vert i ⟨k - 2, by rw [hlen_k]; omega⟩ ∧ v = w) ∨
      (∃ j ∈ B0, u = w ∧ v = P.packing.vert j ⟨0, P.packing.pos j⟩) ∨
      (∃ j ∈ B1, u = w ∧ v = P.packing.vert j ⟨1, by rw [hlen_k]; omega⟩) ∨
      (∃ (i j : Fin (Fintype.card V / k)), i ≠ j ∧ (i, j) ∉ F_miss ∧
        u = P.packing.vert i ⟨k - 1, by rw [hlen_k]; omega⟩ ∧ v = P.packing.vert j ⟨0, P.packing.pos j⟩)) :
    ∃ idx : ExtremalIdx r, Nonempty (G.Iso (extremalDigraph k r idx)) := by
  classical
  let eFin : Fin r ≃ Fin (Fintype.card V / k) := Equiv.cast (congrArg Fin hr_eq.symm)
  obtain ⟨i0, hA0_eq⟩ := Finset.card_eq_one.mp ha1
  have hi0_B0 : i0 ∈ B0 := by
    have hsub_inter : A0 ∩ B0 = A0 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have : i0 ∈ A0 ∩ B0 := by rw [hsub_inter, hA0_eq]; exact Finset.mem_singleton_self i0
    exact (Finset.mem_inter.mp this).2
  let S_out := Finset.univ \ B0
  have hi0_not_S : i0 ∉ S_out := fun h => (Finset.mem_sdiff.mp h).2 hi0_B0
  let S_r := S_out.map eFin.symm.toEmbedding
  obtain ⟨σ0, hσ0_0, hσ0_in, hσ0_out⟩ := exists_relabel_with_subset (by omega : 1 ≤ r) (eFin.symm i0) S_r
    (by intro h; obtain ⟨x, hx, heq⟩ := Finset.mem_map.mp h; exact hi0_not_S (eFin.symm.injective heq ▸ hx))
  let σ := σ0.trans eFin
  have hσ_0 : σ ⟨0, by omega⟩ = i0 := by simp [σ, hσ0_0]
  have hS_card : S_out.card = r - B0.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ B0)
    rw [Finset.card_univ, Fintype.card_fin] at h1; dsimp [S_out]; omega
  have ht_lt : S_out.card < r := by have := Finset.card_pos.mpr ⟨i0, hi0_B0⟩; omega
  have hSr_card : S_r.card = S_out.card := Finset.card_map _
  have h0_iff : ∀ a : Fin r, σ a = i0 ↔ a.val = 0 := fun a => by
    rw [← hσ_0]; exact ⟨fun h => congrArg Fin.val (σ.injective h), fun h => congrArg σ (Fin.ext h)⟩
  have hB0_iff : ∀ a : Fin r, σ a ∈ B0 ↔ a.val = 0 ∨ S_out.card < a.val := fun a => by
    constructor
    · intro hB
      by_cases ha0 : a.val = 0
      · exact Or.inl ha0
      · refine Or.inr ?_; by_contra hle; push Not at hle
        have hm := hσ0_in a (by omega) (by omega)
        obtain ⟨x, hx, heq⟩ := Finset.mem_map.mp hm
        have : σ a = x := by dsimp [σ]; rw [← heq]; simp
        exact (Finset.mem_sdiff.mp (this ▸ hx)).2 hB
    · rintro (ha0 | hgt)
      · rw [(h0_iff a).mpr ha0]; exact hi0_B0
      · obtain ⟨_, hnot⟩ := hσ0_out a (by omega)
        by_contra hnotB
        exact hnot (Finset.mem_map.mpr ⟨σ a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotB⟩, by simp [σ]⟩)
  let eqv := buildWEquiv P w hw_mem hlen_k hcard σ
  refine ⟨Sum.inl (Sum.inl ⟨S_out.card, ht_lt⟩), ⟨(⟨eqv, fun u v => ?_⟩ : (B_krt k r S_out.card).Iso G).symm⟩⟩
  cases u with
  | none =>
      cases v with
      | none =>
          dsimp only [B_krt, eqv]
          rw [buildWEquiv_none, hG_adj, false_iff]
          rintro (hch | ⟨i, _, h1, _⟩ | ⟨i, _, h1, _⟩ | ⟨j, _, _, h2⟩ | ⟨j, _, _, h2⟩ | ⟨i, _, _, _, h1, _⟩)
          · exact (Finset.mem_sdiff.mp hw_mem).2 (isChainArc_endpoints_mem P hch).1
          · exact vert_not_mem_remSet P i _ (h1 ▸ hw_mem)
          · exact vert_not_mem_remSet P i _ (h1 ▸ hw_mem)
          · exact vert_not_mem_remSet P j _ (h2 ▸ hw_mem)
          · exact vert_not_mem_remSet P j _ (h2 ▸ hw_mem)
          · exact vert_not_mem_remSet P i _ (h1 ▸ hw_mem)
      | some q =>
          rcases q with ⟨i', j'⟩
          dsimp only [B_krt, eqv]
          rw [buildWEquiv_none, buildWEquiv_some, hG_adj]
          constructor
          · rintro ⟨hj0, hbr⟩
            refine Or.inr (Or.inr (Or.inr (Or.inl ⟨σ i', (hB0_iff i').mpr hbr, rfl, ?_⟩)))
            congr 1; exact Fin.ext hj0
          · rintro (hch | ⟨i, _, h1, _⟩ | ⟨i, _, h1, _⟩ | ⟨j, hj, _, h2⟩ | ⟨j, hj, _, _⟩ | ⟨i, _, _, _, h1, _⟩)
            · exact absurd (isChainArc_endpoints_mem P hch).1 (Finset.mem_sdiff.mp hw_mem).2
            · exact absurd (h1 ▸ hw_mem) (vert_not_mem_remSet P i _)
            · exact absurd (h1 ▸ hw_mem) (vert_not_mem_remSet P i _)
            · have hσ : σ i' = j := by by_contra h; exact P.packing.disjoint_inter (σ i') j h _ _ h2
              subst hσ; have hv := congrArg Fin.val (P.packing.nodup_intra (σ i') h2); dsimp at hv
              exact ⟨hv, (hB0_iff i').mp hj⟩
            · rw [hB1_e] at hj; simp at hj
            · exact absurd (h1 ▸ hw_mem) (vert_not_mem_remSet P i _)
  | some p =>
      rcases p with ⟨i, j⟩
      cases v with
      | none =>
          dsimp only [B_krt, eqv]
          rw [buildWEquiv_some, buildWEquiv_none, hG_adj]
          constructor
          · rintro ⟨hi0, hend⟩
            refine Or.inr (Or.inl ⟨σ i, by rw [hA0_eq, Finset.mem_singleton, h0_iff]; exact hi0, ?_, rfl⟩)
            congr 1; exact Fin.ext (by dsimp; omega)
          · rintro (hch | ⟨i', hi', h1, _⟩ | ⟨i', hi', _, _⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨_, j', _, _, _, h2⟩)
            · exact absurd (isChainArc_endpoints_mem P hch).2 (Finset.mem_sdiff.mp hw_mem).2
            · have hσ : σ i = i' := by by_contra h; exact P.packing.disjoint_inter (σ i) i' h _ _ h1
              subst hσ; have hv := congrArg Fin.val (P.packing.nodup_intra (σ i) h1); dsimp at hv
              rw [hA0_eq, Finset.mem_singleton, h0_iff] at hi'
              exact ⟨hi', by omega⟩
            · rw [hA1_e] at hi'; simp at hi'
            · exact absurd (h1.symm ▸ hw_mem) (vert_not_mem_remSet P (σ i) _)
            · exact absurd (h1.symm ▸ hw_mem) (vert_not_mem_remSet P (σ i) _)
            · exact absurd (h2 ▸ hw_mem) (vert_not_mem_remSet P j' _)
      | some q =>
          rcases q with ⟨i', j'⟩
          dsimp only [B_krt, eqv]
          rw [buildWEquiv_some, buildWEquiv_some, hG_adj]
          constructor
          · rintro (⟨rfl, hs⟩ | ⟨hne, hend, hj0, hbr⟩)
            · refine Or.inl ⟨σ i, ⟨j.val, by rw [hlen_k]; exact j.isLt⟩,
                by have := hlen_k (σ i); have := j'.isLt; dsimp; omega, rfl, ?_⟩
              congr 1; exact Fin.ext (by dsimp; omega)
            · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨σ i, σ i', fun h => hne (σ.injective h), ?_,
                by congr 1; exact Fin.ext (by dsimp; omega), by congr 1; exact Fin.ext hj0⟩))))
              rw [hF_eq]; simp only [Finset.mem_filter, Finset.mem_product, hA0_eq, Finset.mem_singleton,
                h0_iff, hB0_iff]
              rintro ⟨⟨hi0, h0 | hgt⟩, _⟩
              · exact hne (Fin.ext (hi0.trans h0.symm))
              · rcases hbr with h | ⟨_, hle⟩
                · exact h hi0
                · omega
          · rintro (⟨i1, x1, hx1, h1, h2⟩ | ⟨_, _, _, h2⟩ | ⟨_, _, _, h2⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨i1, j1, hne, hnotM, h1, h2⟩)
            · have hσ1 : σ i = i1 := by by_contra h; exact P.packing.disjoint_inter (σ i) i1 h _ _ h1
              have hσ2 : σ i' = i1 := by by_contra h; exact P.packing.disjoint_inter (σ i') i1 h _ _ h2
              have hi_eq : i = i' := σ.injective (hσ1.trans hσ2.symm)
              subst hi_eq; subst hσ1
              have hv1 := congrArg Fin.val (P.packing.nodup_intra _ h1)
              have hv2 := congrArg Fin.val (P.packing.nodup_intra _ h2)
              dsimp at hv1 hv2; exact Or.inl ⟨rfl, by omega⟩
            · exact absurd (h2.symm ▸ hw_mem) (vert_not_mem_remSet P (σ i') _)
            · exact absurd (h2.symm ▸ hw_mem) (vert_not_mem_remSet P (σ i') _)
            · exact absurd (h1.symm ▸ hw_mem) (vert_not_mem_remSet P (σ i) _)
            · exact absurd (h1.symm ▸ hw_mem) (vert_not_mem_remSet P (σ i) _)
            · have hσ1 : σ i = i1 := by by_contra h; exact P.packing.disjoint_inter (σ i) i1 h _ _ h1
              have hσ2 : σ i' = j1 := by by_contra h; exact P.packing.disjoint_inter (σ i') j1 h _ _ h2
              subst hσ1; subst hσ2
              have hv1 := congrArg Fin.val (P.packing.nodup_intra (σ i) h1)
              have hv2 := congrArg Fin.val (P.packing.nodup_intra (σ i') h2)
              dsimp at hv1 hv2
              refine Or.inr ⟨fun h => hne (congrArg σ h), by omega, hv2, ?_⟩
              by_cases hi0 : i.val = 0
              · right
                have hi'ne0 : i'.val ≠ 0 := fun h => hne (congrArg σ (Fin.ext (hi0.trans h.symm)))
                refine ⟨by omega, ?_⟩
                by_contra hgt; push Not at hgt
                apply hnotM; rw [hF_eq]
                exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨by rw [hA0_eq, Finset.mem_singleton, h0_iff]; exact hi0,
                  (hB0_iff i').mpr (Or.inr hgt)⟩, hne⟩
              · exact Or.inl hi0

/-- Case 2 (`b0 = c = 1`, `A1 = B1 = ∅`). The proof uses `(B_krt k r S_in.card).rev` to exhibit an index `idx` with `G ≅ extremalDigraph k r idx`. -/
private lemma case2_iso_B_rev [Fintype V] [DecidableEq V] {G : Digraph V} {k r : ℕ}
    (hk : 2 ≤ k) (hr : 4 ≤ r) (hcard : Fintype.card V = k * r + 1)
    {E : CleanEndpointData G k} (P : MinPathPacking G k E) (w : V) (hw_mem : w ∈ remSet P)
    (hr_eq : Fintype.card V / k = r)
    (hlen_k : ∀ i : Fin (Fintype.card V / k), P.packing.len i = k)
    (A0 A1 B0 B1 : Finset (Fin (Fintype.card V / k)))
    (F_miss : Finset (Fin (Fintype.card V / k) × Fin (Fintype.card V / k)))
    (hA1_e : A1 = ∅) (hB1_e : B1 = ∅)
    (hF_eq : F_miss = (A0 ×ˢ B0).filter fun ij => ij.1 ≠ ij.2)
    (hb1 : B0.card = 1) (hc1 : (A0 ∩ B0).card = 1)
    (hG_adj : ∀ u v : V, G.adj u v ↔
      (∃ (i : Fin (Fintype.card V / k)) (x : Fin (P.packing.len i)) (hx : x.val + 1 < P.packing.len i),
        u = P.packing.vert i x ∧ v = P.packing.vert i ⟨x.val + 1, hx⟩) ∨
      (∃ i ∈ A0, u = P.packing.vert i ⟨k - 1, by rw [hlen_k]; omega⟩ ∧ v = w) ∨
      (∃ i ∈ A1, u = P.packing.vert i ⟨k - 2, by rw [hlen_k]; omega⟩ ∧ v = w) ∨
      (∃ j ∈ B0, u = w ∧ v = P.packing.vert j ⟨0, P.packing.pos j⟩) ∨
      (∃ j ∈ B1, u = w ∧ v = P.packing.vert j ⟨1, by rw [hlen_k]; omega⟩) ∨
      (∃ (i j : Fin (Fintype.card V / k)), i ≠ j ∧ (i, j) ∉ F_miss ∧
        u = P.packing.vert i ⟨k - 1, by rw [hlen_k]; omega⟩ ∧ v = P.packing.vert j ⟨0, P.packing.pos j⟩)) :
    ∃ idx : ExtremalIdx r, Nonempty (G.Iso (extremalDigraph k r idx)) := by
  classical
  let eFin : Fin r ≃ Fin (Fintype.card V / k) := Equiv.cast (congrArg Fin hr_eq.symm)
  obtain ⟨j0, hB0_eq⟩ := Finset.card_eq_one.mp hb1
  have hj0_A0 : j0 ∈ A0 := by
    have hsub_inter : A0 ∩ B0 = B0 := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    have : j0 ∈ A0 ∩ B0 := by rw [hsub_inter, hB0_eq]; exact Finset.mem_singleton_self j0
    exact (Finset.mem_inter.mp this).1
  let S_in := Finset.univ \ A0
  have hj0_not_S : j0 ∉ S_in := fun h => (Finset.mem_sdiff.mp h).2 hj0_A0
  let S_r := S_in.map eFin.symm.toEmbedding
  obtain ⟨σ0, hσ0_0, hσ0_in, hσ0_out⟩ := exists_relabel_with_subset (by omega : 1 ≤ r) (eFin.symm j0) S_r
    (by intro h; obtain ⟨x, hx, heq⟩ := Finset.mem_map.mp h; exact hj0_not_S (eFin.symm.injective heq ▸ hx))
  let σ := σ0.trans eFin
  have hσ_0 : σ ⟨0, by omega⟩ = j0 := by simp [σ, hσ0_0]
  have hS_card : S_in.card = r - A0.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A0)
    rw [Finset.card_univ, Fintype.card_fin] at h1; dsimp [S_in]; omega
  have ht_lt : S_in.card < r := by have := Finset.card_pos.mpr ⟨j0, hj0_A0⟩; omega
  have hSr_card : S_r.card = S_in.card := Finset.card_map _
  have h0_iff : ∀ a : Fin r, σ a = j0 ↔ a.val = 0 := fun a => by
    rw [← hσ_0]; exact ⟨fun h => congrArg Fin.val (σ.injective h), fun h => congrArg σ (Fin.ext h)⟩
  have hA0_iff : ∀ a : Fin r, σ a ∈ A0 ↔ a.val = 0 ∨ S_in.card < a.val := fun a => by
    constructor
    · intro hA
      by_cases ha0 : a.val = 0
      · exact Or.inl ha0
      · refine Or.inr ?_; by_contra hle; push Not at hle
        have hm := hσ0_in a (by omega) (by omega)
        obtain ⟨x, hx, heq⟩ := Finset.mem_map.mp hm
        have : σ a = x := by dsimp [σ]; rw [← heq]; simp
        exact (Finset.mem_sdiff.mp (this ▸ hx)).2 hA
    · rintro (ha0 | hgt)
      · rw [(h0_iff a).mpr ha0]; exact hj0_A0
      · obtain ⟨_, hnot⟩ := hσ0_out a (by omega)
        by_contra hnotA
        exact hnot (Finset.mem_map.mpr ⟨σ a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotA⟩, by simp [σ]⟩)
  let eqv := (flipFixNoneEquiv k r).trans (buildWEquiv P w hw_mem hlen_k hcard σ)
  have hiso : (B_krt k r S_in.card).rev.Iso G := {
    toEquiv := eqv
    map_adj_iff := fun u v => by
      change (B_krt k r S_in.card).adj v u ↔ G.adj (eqv u) (eqv v)
      cases u with
      | none =>
          cases v with
          | none =>
              dsimp only [B_krt, eqv, Equiv.trans_apply, flipFixNoneEquiv, Equiv.coe_fn_mk]
              rw [buildWEquiv_none, hG_adj, false_iff]
              rintro (hch | ⟨i, _, h1, _⟩ | ⟨i, _, h1, _⟩ | ⟨j, _, _, h2⟩ | ⟨j, _, _, h2⟩ | ⟨i, _, _, _, h1, _⟩)
              · exact (Finset.mem_sdiff.mp hw_mem).2 (isChainArc_endpoints_mem P hch).1
              · exact vert_not_mem_remSet P i _ (h1 ▸ hw_mem)
              · exact vert_not_mem_remSet P i _ (h1 ▸ hw_mem)
              · exact vert_not_mem_remSet P j _ (h2 ▸ hw_mem)
              · exact vert_not_mem_remSet P j _ (h2 ▸ hw_mem)
              · exact vert_not_mem_remSet P i _ (h1 ▸ hw_mem)
          | some q =>
              rcases q with ⟨i', j'⟩
              dsimp only [B_krt, eqv, Equiv.trans_apply, flipFixNoneEquiv, Equiv.coe_fn_mk]
              rw [buildWEquiv_none, buildWEquiv_some, hG_adj]
              constructor
              · rintro ⟨hi'0, hend⟩
                refine Or.inr (Or.inr (Or.inr (Or.inl ⟨σ i', by rw [hB0_eq, Finset.mem_singleton, h0_iff]; exact hi'0, rfl, ?_⟩)))
                congr 1; exact Fin.ext (by dsimp; omega)
              · rintro (hch | ⟨i, _, h1, _⟩ | ⟨i, _, h1, _⟩ | ⟨j, hj, _, h2⟩ | ⟨j, hj, _, _⟩ | ⟨i, _, _, _, h1, _⟩)
                · exact absurd (isChainArc_endpoints_mem P hch).1 (Finset.mem_sdiff.mp hw_mem).2
                · exact absurd (h1 ▸ hw_mem) (vert_not_mem_remSet P i _)
                · exact absurd (h1 ▸ hw_mem) (vert_not_mem_remSet P i _)
                · have hσ : σ i' = j := by by_contra h; exact P.packing.disjoint_inter (σ i') j h _ _ h2
                  subst hσ; have hv := congrArg Fin.val (P.packing.nodup_intra (σ i') h2); dsimp at hv
                  rw [hB0_eq, Finset.mem_singleton, h0_iff] at hj
                  exact ⟨hj, by have := j'.isLt; omega⟩
                · rw [hB1_e] at hj; simp at hj
                · exact absurd (h1 ▸ hw_mem) (vert_not_mem_remSet P i _)
      | some p =>
          rcases p with ⟨i, j⟩
          cases v with
          | none =>
              dsimp only [B_krt, eqv, Equiv.trans_apply, flipFixNoneEquiv, Equiv.coe_fn_mk]
              rw [buildWEquiv_some, buildWEquiv_none, hG_adj]
              constructor
              · rintro ⟨hj0, hbr⟩
                refine Or.inr (Or.inl ⟨σ i, (hA0_iff i).mpr hbr, ?_, rfl⟩)
                congr 1; exact Fin.ext (by dsimp; omega)
              · rintro (hch | ⟨i', hi', h1, _⟩ | ⟨i', hi', _, _⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨_, j', _, _, _, h2⟩)
                · exact absurd (isChainArc_endpoints_mem P hch).2 (Finset.mem_sdiff.mp hw_mem).2
                · have hσ : σ i = i' := by by_contra h; exact P.packing.disjoint_inter (σ i) i' h _ _ h1
                  subst hσ; have hv := congrArg Fin.val (P.packing.nodup_intra (σ i) h1); dsimp at hv
                  exact ⟨by have := j.isLt; omega, (hA0_iff i).mp hi'⟩
                · rw [hA1_e] at hi'; simp at hi'
                · exact absurd (h1.symm ▸ hw_mem) (vert_not_mem_remSet P (σ i) _)
                · exact absurd (h1.symm ▸ hw_mem) (vert_not_mem_remSet P (σ i) _)
                · exact absurd (h2 ▸ hw_mem) (vert_not_mem_remSet P j' _)
          | some q =>
              rcases q with ⟨i', j'⟩
              dsimp only [B_krt, eqv, Equiv.trans_apply, flipFixNoneEquiv, Equiv.coe_fn_mk]
              rw [buildWEquiv_some, buildWEquiv_some, hG_adj]
              constructor
              · rintro (⟨rfl, hs⟩ | ⟨hne, hend, hj0, hbr⟩)
                · refine Or.inl ⟨σ i', ⟨k - 1 - j.val, by rw [hlen_k]; have := j.isLt; omega⟩,
                    by have := hlen_k (σ i'); have := j.isLt; dsimp; omega, rfl, ?_⟩
                  congr 1; exact Fin.ext (by have := j.isLt; have := j'.isLt; dsimp; omega)
                · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨σ i, σ i', fun h => hne (σ.injective h.symm), ?_,
                    by congr 1; exact Fin.ext (by dsimp; omega),
                    by congr 1; exact Fin.ext (by have := j'.isLt; dsimp; omega)⟩))))
                  rw [hF_eq]; simp only [Finset.mem_filter, Finset.mem_product, hB0_eq, Finset.mem_singleton,
                    h0_iff, hA0_iff]
                  rintro ⟨⟨h0 | hgt, hi'0⟩, _⟩
                  · exact hne (Fin.ext (hi'0.trans h0.symm))
                  · rcases hbr with h | ⟨_, hle⟩
                    · exact h hi'0
                    · omega
              · rintro (⟨i1, x1, hx1, h1, h2⟩ | ⟨_, _, _, h2⟩ | ⟨_, _, _, h2⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨i1, j1, hne, hnotM, h1, h2⟩)
                · have hσ1 : σ i = i1 := by by_contra h; exact P.packing.disjoint_inter (σ i) i1 h _ _ h1
                  have hσ2 : σ i' = i1 := by by_contra h; exact P.packing.disjoint_inter (σ i') i1 h _ _ h2
                  have hi_eq : i' = i := σ.injective (hσ2.trans hσ1.symm)
                  subst hi_eq; subst hσ1
                  have hv1 := congrArg Fin.val (P.packing.nodup_intra _ h1)
                  have hv2 := congrArg Fin.val (P.packing.nodup_intra _ h2)
                  dsimp at hv1 hv2; have := j.isLt; have := j'.isLt
                  exact Or.inl ⟨rfl, by omega⟩
                · exact absurd (h2.symm ▸ hw_mem) (vert_not_mem_remSet P (σ i') _)
                · exact absurd (h2.symm ▸ hw_mem) (vert_not_mem_remSet P (σ i') _)
                · exact absurd (h1.symm ▸ hw_mem) (vert_not_mem_remSet P (σ i) _)
                · exact absurd (h1.symm ▸ hw_mem) (vert_not_mem_remSet P (σ i) _)
                · have hσ1 : σ i = i1 := by by_contra h; exact P.packing.disjoint_inter (σ i) i1 h _ _ h1
                  have hσ2 : σ i' = j1 := by by_contra h; exact P.packing.disjoint_inter (σ i') j1 h _ _ h2
                  subst hσ1; subst hσ2
                  have hv1 := congrArg Fin.val (P.packing.nodup_intra (σ i) h1)
                  have hv2 := congrArg Fin.val (P.packing.nodup_intra (σ i') h2)
                  dsimp at hv1 hv2; have := j.isLt; have := j'.isLt
                  refine Or.inr ⟨fun h => hne (congrArg σ h.symm), by omega, by omega, ?_⟩
                  by_cases hi'0 : i'.val = 0
                  · right
                    have hine0 : i.val ≠ 0 := fun h => hne (congrArg σ (Fin.ext (h.trans hi'0.symm)))
                    refine ⟨by omega, ?_⟩
                    by_contra hgt; push Not at hgt
                    apply hnotM; rw [hF_eq]
                    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(hA0_iff i).mpr (Or.inr hgt),
                      by rw [hB0_eq, Finset.mem_singleton, h0_iff]; exact hi'0⟩, hne⟩
                  · exact Or.inl hi'0
  }
  exact exists_idx_of_iso_B_rev hk (by omega) ht_lt hiso.symm

/-- Case 2 (`a0 = b0 = c = 2`, `A1 = B1 = ∅`). The proof uses `D_kr k r` to exhibit an index `idx` with `G ≅ extremalDigraph k r idx`. -/
private lemma case2_iso_D [Fintype V] [DecidableEq V] {G : Digraph V} {k r : ℕ}
    (hk : 2 ≤ k) (hr : 4 ≤ r) (hcard : Fintype.card V = k * r + 1)
    {E : CleanEndpointData G k} (P : MinPathPacking G k E) (w : V) (hw_mem : w ∈ remSet P)
    (hr_eq : Fintype.card V / k = r)
    (hlen_k : ∀ i : Fin (Fintype.card V / k), P.packing.len i = k)
    (A0 A1 B0 B1 : Finset (Fin (Fintype.card V / k)))
    (F_miss : Finset (Fin (Fintype.card V / k) × Fin (Fintype.card V / k)))
    (hA1_e : A1 = ∅) (hB1_e : B1 = ∅)
    (hF_eq : F_miss = (A0 ×ˢ B0).filter fun ij => ij.1 ≠ ij.2)
    (ha2 : A0.card = 2) (hb2 : B0.card = 2) (hc2 : (A0 ∩ B0).card = 2)
    (hG_adj : ∀ u v : V, G.adj u v ↔
      (∃ (i : Fin (Fintype.card V / k)) (x : Fin (P.packing.len i)) (hx : x.val + 1 < P.packing.len i),
        u = P.packing.vert i x ∧ v = P.packing.vert i ⟨x.val + 1, hx⟩) ∨
      (∃ i ∈ A0, u = P.packing.vert i ⟨k - 1, by rw [hlen_k]; omega⟩ ∧ v = w) ∨
      (∃ i ∈ A1, u = P.packing.vert i ⟨k - 2, by rw [hlen_k]; omega⟩ ∧ v = w) ∨
      (∃ j ∈ B0, u = w ∧ v = P.packing.vert j ⟨0, P.packing.pos j⟩) ∨
      (∃ j ∈ B1, u = w ∧ v = P.packing.vert j ⟨1, by rw [hlen_k]; omega⟩) ∨
      (∃ (i j : Fin (Fintype.card V / k)), i ≠ j ∧ (i, j) ∉ F_miss ∧
        u = P.packing.vert i ⟨k - 1, by rw [hlen_k]; omega⟩ ∧ v = P.packing.vert j ⟨0, P.packing.pos j⟩)) :
    ∃ idx : ExtremalIdx r, Nonempty (G.Iso (extremalDigraph k r idx)) := by
  classical
  let eFin : Fin r ≃ Fin (Fintype.card V / k) := Equiv.cast (congrArg Fin hr_eq.symm)
  have hA_eq_B : A0 = B0 := by
    have h1 : A0 ∩ B0 = A0 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have h2 : A0 ∩ B0 = B0 := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact h1.symm.trans h2
  obtain ⟨i1, i2, hne12, hA0_pair⟩ := Finset.card_eq_two.mp ha2
  obtain ⟨σ0, hσ0_0, hσ0_in, _⟩ := exists_relabel_with_subset (by omega : 1 ≤ r)
    (eFin.symm i1) {eFin.symm i2} (by simp [hne12])
  let σ := σ0.trans eFin
  have hσ_0 : σ ⟨0, by omega⟩ = i1 := by simp [σ, hσ0_0]
  have hσ_1 : σ ⟨1, by omega⟩ = i2 := by
    have hm := hσ0_in ⟨1, by omega⟩ (by dsimp; omega) (by simp)
    simp only [Finset.mem_singleton] at hm; dsimp [σ]; rw [hm]; simp
  have hlt2_iff : ∀ a : Fin r, σ a ∈ A0 ↔ a.val < 2 := fun a => by
    rw [hA0_pair, Finset.mem_insert, Finset.mem_singleton, ← hσ_0, ← hσ_1]
    constructor
    · rintro (h | h)
      · have := congrArg Fin.val (σ.injective h); dsimp at this; omega
      · have := congrArg Fin.val (σ.injective h); dsimp at this; omega
    · intro hlt
      rcases Nat.eq_zero_or_pos a.val with h0 | hp
      · left; exact congrArg σ (Fin.ext h0)
      · right; exact congrArg σ (Fin.ext (by dsimp; omega))
  let eqv := buildWEquiv P w hw_mem hlen_k hcard σ
  refine ⟨Sum.inr true, ⟨(⟨eqv, fun u v => ?_⟩ : (D_kr k r).Iso G).symm⟩⟩
  cases u with
  | none =>
      cases v with
      | none =>
          dsimp only [D_kr, eqv]
          rw [buildWEquiv_none, hG_adj, false_iff]
          rintro (hch | ⟨i, _, h1, _⟩ | ⟨i, _, h1, _⟩ | ⟨j, _, _, h2⟩ | ⟨j, _, _, h2⟩ | ⟨i, _, _, _, h1, _⟩)
          · exact (Finset.mem_sdiff.mp hw_mem).2 (isChainArc_endpoints_mem P hch).1
          · exact vert_not_mem_remSet P i _ (h1 ▸ hw_mem)
          · exact vert_not_mem_remSet P i _ (h1 ▸ hw_mem)
          · exact vert_not_mem_remSet P j _ (h2 ▸ hw_mem)
          · exact vert_not_mem_remSet P j _ (h2 ▸ hw_mem)
          · exact vert_not_mem_remSet P i _ (h1 ▸ hw_mem)
      | some q =>
          rcases q with ⟨i', j'⟩
          dsimp only [D_kr, eqv]
          rw [buildWEquiv_none, buildWEquiv_some, hG_adj]
          constructor
          · rintro ⟨hlt, hj0⟩
            refine Or.inr (Or.inr (Or.inr (Or.inl ⟨σ i', hA_eq_B ▸ (hlt2_iff i').mpr hlt, rfl, ?_⟩)))
            congr 1; exact Fin.ext hj0
          · rintro (hch | ⟨i, _, h1, _⟩ | ⟨i, _, h1, _⟩ | ⟨j, hj, _, h2⟩ | ⟨j, hj, _, _⟩ | ⟨i, _, _, _, h1, _⟩)
            · exact absurd (isChainArc_endpoints_mem P hch).1 (Finset.mem_sdiff.mp hw_mem).2
            · exact absurd (h1 ▸ hw_mem) (vert_not_mem_remSet P i _)
            · exact absurd (h1 ▸ hw_mem) (vert_not_mem_remSet P i _)
            · have hσ : σ i' = j := by by_contra h; exact P.packing.disjoint_inter (σ i') j h _ _ h2
              subst hσ; have hv := congrArg Fin.val (P.packing.nodup_intra (σ i') h2); dsimp at hv
              exact ⟨(hlt2_iff i').mp (hA_eq_B.symm ▸ hj), hv⟩
            · rw [hB1_e] at hj; simp at hj
            · exact absurd (h1 ▸ hw_mem) (vert_not_mem_remSet P i _)
  | some p =>
      rcases p with ⟨i, j⟩
      cases v with
      | none =>
          dsimp only [D_kr, eqv]
          rw [buildWEquiv_some, buildWEquiv_none, hG_adj]
          constructor
          · rintro ⟨hlt, hend⟩
            refine Or.inr (Or.inl ⟨σ i, (hlt2_iff i).mpr hlt, ?_, rfl⟩)
            congr 1; exact Fin.ext (by dsimp; omega)
          · rintro (hch | ⟨i', hi', h1, _⟩ | ⟨i', hi', _, _⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨_, j', _, _, _, h2⟩)
            · exact absurd (isChainArc_endpoints_mem P hch).2 (Finset.mem_sdiff.mp hw_mem).2
            · have hσ : σ i = i' := by by_contra h; exact P.packing.disjoint_inter (σ i) i' h _ _ h1
              subst hσ; have hv := congrArg Fin.val (P.packing.nodup_intra (σ i) h1); dsimp at hv
              exact ⟨(hlt2_iff i).mp hi', by omega⟩
            · rw [hA1_e] at hi'; simp at hi'
            · exact absurd (h1.symm ▸ hw_mem) (vert_not_mem_remSet P (σ i) _)
            · exact absurd (h1.symm ▸ hw_mem) (vert_not_mem_remSet P (σ i) _)
            · exact absurd (h2 ▸ hw_mem) (vert_not_mem_remSet P j' _)
      | some q =>
          rcases q with ⟨i', j'⟩
          dsimp only [D_kr, eqv]
          rw [buildWEquiv_some, buildWEquiv_some, hG_adj]
          constructor
          · rintro (⟨rfl, hs⟩ | ⟨hne, hnot, hend, hj0⟩)
            · refine Or.inl ⟨σ i, ⟨j.val, by rw [hlen_k]; exact j.isLt⟩,
                by have := hlen_k (σ i); have := j'.isLt; dsimp; omega, rfl, ?_⟩
              congr 1; exact Fin.ext (by dsimp; omega)
            · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨σ i, σ i', fun h => hne (σ.injective h), ?_,
                by congr 1; exact Fin.ext (by dsimp; omega), by congr 1; exact Fin.ext hj0⟩))))
              rw [hF_eq]; simp only [Finset.mem_filter, Finset.mem_product, ← hA_eq_B, hlt2_iff]
              rintro ⟨⟨h1, h2⟩, _⟩; exact hnot ⟨h1, h2⟩
          · rintro (⟨i1, x1, hx1, h1, h2⟩ | ⟨_, _, _, h2⟩ | ⟨_, _, _, h2⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨i1, j1, hne, hnotM, h1, h2⟩)
            · have hσ1 : σ i = i1 := by by_contra h; exact P.packing.disjoint_inter (σ i) i1 h _ _ h1
              have hσ2 : σ i' = i1 := by by_contra h; exact P.packing.disjoint_inter (σ i') i1 h _ _ h2
              have hi_eq : i = i' := σ.injective (hσ1.trans hσ2.symm)
              subst hi_eq; subst hσ1
              have hv1 := congrArg Fin.val (P.packing.nodup_intra _ h1)
              have hv2 := congrArg Fin.val (P.packing.nodup_intra _ h2)
              dsimp at hv1 hv2; exact Or.inl ⟨rfl, by omega⟩
            · exact absurd (h2.symm ▸ hw_mem) (vert_not_mem_remSet P (σ i') _)
            · exact absurd (h2.symm ▸ hw_mem) (vert_not_mem_remSet P (σ i') _)
            · exact absurd (h1.symm ▸ hw_mem) (vert_not_mem_remSet P (σ i) _)
            · exact absurd (h1.symm ▸ hw_mem) (vert_not_mem_remSet P (σ i) _)
            · have hσ1 : σ i = i1 := by by_contra h; exact P.packing.disjoint_inter (σ i) i1 h _ _ h1
              have hσ2 : σ i' = j1 := by by_contra h; exact P.packing.disjoint_inter (σ i') j1 h _ _ h2
              subst hσ1; subst hσ2
              have hv1 := congrArg Fin.val (P.packing.nodup_intra (σ i) h1)
              have hv2 := congrArg Fin.val (P.packing.nodup_intra (σ i') h2)
              dsimp at hv1 hv2
              refine Or.inr ⟨fun h => hne (congrArg σ h), fun ⟨h1', h2'⟩ => hnotM ?_, by omega, hv2⟩
              rw [hF_eq]
              exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(hlt2_iff i).mpr h1',
                hA_eq_B ▸ (hlt2_iff i').mpr h2'⟩, hne⟩

/-- Case 2 (`k = 2`, `a1 = b1 = 1`, `A0 = B0 = ∅`, `F_miss = ∅`): `G ≅ A_2r r`. -/
private lemma case2_iso_A [Fintype V] [DecidableEq V] {G : Digraph V} {r : ℕ}
    (hr : 4 ≤ r) (hcard : Fintype.card V = 2 * r + 1)
    {E : CleanEndpointData G 2} (P : MinPathPacking G 2 E) (w : V) (hw_mem : w ∈ remSet P)
    (hr_eq : Fintype.card V / 2 = r)
    (hlen_k : ∀ i : Fin (Fintype.card V / 2), P.packing.len i = 2)
    (A0 A1 B0 B1 : Finset (Fin (Fintype.card V / 2)))
    (F_miss : Finset (Fin (Fintype.card V / 2) × Fin (Fintype.card V / 2)))
    (hA0_e : A0 = ∅) (hB0_e : B0 = ∅) (hF_empty : F_miss = ∅)
    (hA1_1 : A1.card = 1) (hB1_1 : B1.card = 1)
    (hA1_B1 : ∀ i, i ∈ A1 → i ∉ B1)
    (hG_adj : ∀ u v : V, G.adj u v ↔
      (∃ (i : Fin (Fintype.card V / 2)) (x : Fin (P.packing.len i)) (hx : x.val + 1 < P.packing.len i),
        u = P.packing.vert i x ∧ v = P.packing.vert i ⟨x.val + 1, hx⟩) ∨
      (∃ i ∈ A0, u = P.packing.vert i ⟨2 - 1, by rw [hlen_k]; omega⟩ ∧ v = w) ∨
      (∃ i ∈ A1, u = P.packing.vert i ⟨2 - 2, by rw [hlen_k]; omega⟩ ∧ v = w) ∨
      (∃ j ∈ B0, u = w ∧ v = P.packing.vert j ⟨0, P.packing.pos j⟩) ∨
      (∃ j ∈ B1, u = w ∧ v = P.packing.vert j ⟨1, by rw [hlen_k]; omega⟩) ∨
      (∃ (i j : Fin (Fintype.card V / 2)), i ≠ j ∧ (i, j) ∉ F_miss ∧
        u = P.packing.vert i ⟨2 - 1, by rw [hlen_k]; omega⟩ ∧ v = P.packing.vert j ⟨0, P.packing.pos j⟩)) :
    Nonempty (G.Iso (A_2r r)) := by
  classical
  let eFin : Fin r ≃ Fin (Fintype.card V / 2) := Equiv.cast (congrArg Fin hr_eq.symm)
  obtain ⟨i1, hA1_eq⟩ := Finset.card_eq_one.mp hA1_1
  obtain ⟨i2, hB1_eq⟩ := Finset.card_eq_one.mp hB1_1
  have hne12 : i1 ≠ i2 := fun h => hA1_B1 i1 (by rw [hA1_eq]; exact Finset.mem_singleton_self i1)
    (by rw [h, hB1_eq]; exact Finset.mem_singleton_self i2)
  obtain ⟨σ0, hσ0_0, hσ0_in, _⟩ := exists_relabel_with_subset (by omega : 1 ≤ r)
    (eFin.symm i1) {eFin.symm i2} (by simp [hne12])
  let σ := σ0.trans eFin
  have hσ_0 : σ ⟨0, by omega⟩ = i1 := by simp [σ, hσ0_0]
  have hσ_1 : σ ⟨1, by omega⟩ = i2 := by
    have hm := hσ0_in ⟨1, by omega⟩ (by dsimp; omega) (by simp)
    simp only [Finset.mem_singleton] at hm; dsimp [σ]; rw [hm]; simp
  have h0_iff : ∀ a : Fin r, σ a = i1 ↔ a.val = 0 := fun a => by
    rw [← hσ_0]; exact ⟨fun h => congrArg Fin.val (σ.injective h), fun h => congrArg σ (Fin.ext h)⟩
  have h1_iff : ∀ a : Fin r, σ a = i2 ↔ a.val = 1 := fun a => by
    rw [← hσ_1]; exact ⟨fun h => congrArg Fin.val (σ.injective h), fun h => congrArg σ (Fin.ext h)⟩
  let eqv := buildWEquiv P w hw_mem hlen_k hcard σ
  refine ⟨(⟨eqv, fun u v => ?_⟩ : (A_2r r).Iso G).symm⟩
  cases u with
  | none =>
      cases v with
      | none =>
          dsimp only [A_2r, eqv]
          rw [buildWEquiv_none, hG_adj, false_iff]
          rintro (hch | ⟨i, _, h1, _⟩ | ⟨i, _, h1, _⟩ | ⟨j, _, _, h2⟩ | ⟨j, _, _, h2⟩ | ⟨i, _, _, _, h1, _⟩)
          · exact (Finset.mem_sdiff.mp hw_mem).2 (isChainArc_endpoints_mem P hch).1
          · exact vert_not_mem_remSet P i _ (h1 ▸ hw_mem)
          · exact vert_not_mem_remSet P i _ (h1 ▸ hw_mem)
          · exact vert_not_mem_remSet P j _ (h2 ▸ hw_mem)
          · exact vert_not_mem_remSet P j _ (h2 ▸ hw_mem)
          · exact vert_not_mem_remSet P i _ (h1 ▸ hw_mem)
      | some q =>
          rcases q with ⟨i', j'⟩
          dsimp only [A_2r, eqv]
          rw [buildWEquiv_none, buildWEquiv_some, hG_adj]
          constructor
          · rintro ⟨hi1, hj1⟩
            refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨σ i', by rw [hB1_eq, Finset.mem_singleton, h1_iff]; exact hi1,
              rfl, by congr 1; exact Fin.ext hj1⟩))))
          · rintro (hch | ⟨i, _, h1, _⟩ | ⟨i, _, h1, _⟩ | ⟨j, hj, _, _⟩ | ⟨j, hj, _, h2⟩ | ⟨i, _, _, _, h1, _⟩)
            · exact absurd (isChainArc_endpoints_mem P hch).1 (Finset.mem_sdiff.mp hw_mem).2
            · exact absurd (h1 ▸ hw_mem) (vert_not_mem_remSet P i _)
            · exact absurd (h1 ▸ hw_mem) (vert_not_mem_remSet P i _)
            · rw [hB0_e] at hj; simp at hj
            · have hσ : σ i' = j := by by_contra h; exact P.packing.disjoint_inter (σ i') j h _ _ h2
              subst hσ; have hv := congrArg Fin.val (P.packing.nodup_intra (σ i') h2); dsimp at hv
              rw [hB1_eq, Finset.mem_singleton, h1_iff] at hj
              exact ⟨hj, hv⟩
            · exact absurd (h1 ▸ hw_mem) (vert_not_mem_remSet P i _)
  | some p =>
      rcases p with ⟨i, j⟩
      cases v with
      | none =>
          dsimp only [A_2r, eqv]
          rw [buildWEquiv_some, buildWEquiv_none, hG_adj]
          constructor
          · rintro ⟨hi0, hj0⟩
            refine Or.inr (Or.inr (Or.inl ⟨σ i, by rw [hA1_eq, Finset.mem_singleton, h0_iff]; exact hi0,
              by congr 1; exact Fin.ext hj0, rfl⟩))
          · rintro (hch | ⟨i', hi', _, _⟩ | ⟨i', hi', h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨_, j', _, _, _, h2⟩)
            · exact absurd (isChainArc_endpoints_mem P hch).2 (Finset.mem_sdiff.mp hw_mem).2
            · rw [hA0_e] at hi'; simp at hi'
            · have hσ : σ i = i' := by by_contra h; exact P.packing.disjoint_inter (σ i) i' h _ _ h1
              subst hσ; have hv := congrArg Fin.val (P.packing.nodup_intra (σ i) h1); dsimp at hv
              rw [hA1_eq, Finset.mem_singleton, h0_iff] at hi'
              exact ⟨hi', hv⟩
            · exact absurd (h1.symm ▸ hw_mem) (vert_not_mem_remSet P (σ i) _)
            · exact absurd (h1.symm ▸ hw_mem) (vert_not_mem_remSet P (σ i) _)
            · exact absurd (h2 ▸ hw_mem) (vert_not_mem_remSet P j' _)
      | some q =>
          rcases q with ⟨i', j'⟩
          dsimp only [A_2r, G_kr, eqv]
          rw [buildWEquiv_some, buildWEquiv_some, hG_adj]
          constructor
          · rintro (⟨rfl, hs⟩ | ⟨hne, hend, hj0⟩)
            · refine Or.inl ⟨σ i, ⟨j.val, by rw [hlen_k]; exact j.isLt⟩,
                by have := hlen_k (σ i); have := j'.isLt; dsimp; omega, rfl, ?_⟩
              congr 1; exact Fin.ext (by dsimp; omega)
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨σ i, σ i', fun h => hne (σ.injective h),
                by rw [hF_empty]; simp, by congr 1; exact Fin.ext (by dsimp; omega), by congr 1; exact Fin.ext hj0⟩))))
          · rintro (⟨i1, x1, hx1, h1, h2⟩ | ⟨_, _, _, h2⟩ | ⟨_, _, _, h2⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨i1, j1, hne, _, h1, h2⟩)
            · have hσ1 : σ i = i1 := by by_contra h; exact P.packing.disjoint_inter (σ i) i1 h _ _ h1
              have hσ2 : σ i' = i1 := by by_contra h; exact P.packing.disjoint_inter (σ i') i1 h _ _ h2
              have hi_eq : i = i' := σ.injective (hσ1.trans hσ2.symm)
              subst hi_eq; subst hσ1
              have hv1 := congrArg Fin.val (P.packing.nodup_intra _ h1)
              have hv2 := congrArg Fin.val (P.packing.nodup_intra _ h2)
              dsimp at hv1 hv2; exact Or.inl ⟨rfl, by omega⟩
            · exact absurd (h2.symm ▸ hw_mem) (vert_not_mem_remSet P (σ i') _)
            · exact absurd (h2.symm ▸ hw_mem) (vert_not_mem_remSet P (σ i') _)
            · exact absurd (h1.symm ▸ hw_mem) (vert_not_mem_remSet P (σ i) _)
            · exact absurd (h1.symm ▸ hw_mem) (vert_not_mem_remSet P (σ i) _)
            · have hσ1 : σ i = i1 := by by_contra h; exact P.packing.disjoint_inter (σ i) i1 h _ _ h1
              have hσ2 : σ i' = j1 := by by_contra h; exact P.packing.disjoint_inter (σ i') j1 h _ _ h2
              subst hσ1; subst hσ2
              have hv1 := congrArg Fin.val (P.packing.nodup_intra (σ i) h1)
              have hv2 := congrArg Fin.val (P.packing.nodup_intra (σ i') h2)
              dsimp at hv1 hv2
              exact Or.inr ⟨fun h => hne (congrArg σ h), by omega, hv2⟩

/-- Case 2 (`D_* = 0, h = 1`) of Step 5.1: `G` is isomorphic to either `extremalDigraph k r idx`
    or (when `k = 2`) `A_2r r`. -/
private lemma classify_case2 [Fintype V] [DecidableEq V] {G : Digraph V} {k r : ℕ}
    (hk : 2 ≤ k) (hr : 4 ≤ r) (hcard : Fintype.card V = k * r + 1)
    (hgeo : G.IsKGeodetic k) (hdeg : G.NoSourceNoSink)
    (hedge : G.edgeCount = targetSize (k * r + 1) k)
    (E : ExtremalPackingData G k)
    (hD0 : totalExcess E.packing = 0) (hH1 : (remSet E.packing).card = 1) :
    (∃ idx : ExtremalIdx r, Nonempty (G.Iso (extremalDigraph k r idx))) ∨
    (k = 2 ∧ ∃ h2 : k = 2, Nonempty (G.Iso (h2 ▸ A_2r r))) := by
  classical
  let P := E.packing
  have hr_eq : Fintype.card V / k = r := by
    rw [hcard, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
  obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hH1
  have hw_mem : w ∈ remSet P := by rw [hw_eq]; exact Finset.mem_singleton_self w
  have hlen_k : ∀ i : Fin (Fintype.card V / k), P.packing.len i = k := fun i => by
    have hle : pathExcess P i ≤ totalExcess P :=
      Finset.single_le_sum (f := pathExcess P) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have := P.len_ge_k i; dsimp only [P, pathExcess] at *; omega
  have hexc0 : ∀ i : Fin (Fintype.card V / k), pathExcess P i = 0 := fun i => by
    have := hlen_k i; dsimp [pathExcess]; omega
  -- Total nonchain arcs `e = r * (r - 1) + 2`!
  have hnc_total : (Finset.univ.filter fun e : V × V => isNonchainArc P e.1 e.2).card = r * (r - 1) + 2 := by
    have hd := edgeCount_eq_chain_add_nonchain P (by omega)
    have hD0' : totalExcess P = 0 := hD0
    rw [targetSize_kr_plus_one hk] at hedge
    rw [hedge, hr_eq, hD0'] at hd
    have hk1 : 1 ≤ k := by omega
    have hr1 : 1 ≤ r := by omega
    have hmul : r * (k - 1) + r * (r - 1) = r ^ 2 + (k - 2) * r := by zify [hk, hk1, hr1]; ring
    omega
  -- `w` has no self-loop, and every vertex ≠ w lies on some `P_i`!
  have hno_loop : ¬ G.adj w w := fun h => hgeo.no_closed_walk (.single h) (by simp) (by simp; omega)
  have hvert_of_ne_w : ∀ v : V, v ≠ w → ∃ (i : Fin (Fintype.card V / k)) (j : Fin k),
      v = P.packing.vert i ⟨j.val, by rw [hlen_k]; exact j.isLt⟩ := by
    intro v hne
    have hmem : v ∈ allPathVerts P := by
      by_contra hnot
      have : v ∈ remSet P := (mem_remSet_iff P v).mpr hnot
      rw [hw_eq, Finset.mem_singleton] at this; exact hne this
    obtain ⟨i, x, rfl⟩ := (mem_allPathVerts_iff P v).mp hmem
    exact ⟨i, ⟨x.val, by have := hlen_k i; have := x.isLt; omega⟩, rfl⟩
  -- Every arc into `w` leaves from `(i, k - 1)` or `(i, k - 2)`, and every arc out of `w` enters `(j, 0)` or `(j, 1)`!
  obtain ⟨j_out, y_out, hadj_w_out⟩ : ∃ (j : Fin (Fintype.card V / k)) (y : Fin (P.packing.len j)), G.adj w (P.packing.vert j y) := by
    obtain ⟨v, hv⟩ := hdeg.1 w
    have hne : v ≠ w := fun h => hno_loop (h ▸ hv)
    obtain ⟨j, y, rfl⟩ := hvert_of_ne_w v hne
    exact ⟨j, ⟨y.val, by rw [hlen_k]; exact y.isLt⟩, hv⟩
  obtain ⟨i_in, x_in, hadj_in_w⟩ : ∃ (i : Fin (Fintype.card V / k)) (x : Fin (P.packing.len i)), G.adj (P.packing.vert i x) w := by
    obtain ⟨u, hu⟩ := hdeg.2 w
    have hne : u ≠ w := fun h => hno_loop (h ▸ hu)
    obtain ⟨i, x, rfl⟩ := hvert_of_ne_w u hne
    exact ⟨i, ⟨x.val, by rw [hlen_k]; exact x.isLt⟩, hu⟩
  have hin_w_pos : ∀ (i : Fin (Fintype.card V / k)) (x : Fin (P.packing.len i)),
      G.adj (P.packing.vert i x) w → k - 2 ≤ x.val := by
    intro i x hadj
    let γ : Route P := {
      startIdx := i, startPos := x, endIdx := j_out, endPos := y_out
      walk := .cons hadj (.single hadj_w_out)
      pos_len := by simp [Walk.length, Walk.single]
      single_nonchain := fun h => by simp [Walk.length, Walk.single] at h
      internals_in_H := fun z hz => by simp [Walk.internalVerts, Walk.single] at hz; subst hz; exact hw_mem
    }
    have hb := (γ.pos_bounds P hk hgeo).2.1
    dsimp [γ, Walk.length, Walk.single] at hb; omega
  have hout_w_pos : ∀ (j : Fin (Fintype.card V / k)) (y : Fin (P.packing.len j)),
      G.adj w (P.packing.vert j y) → y.val ≤ 1 := by
    intro j y hadj
    let γ : Route P := {
      startIdx := i_in, startPos := x_in, endIdx := j, endPos := y
      walk := .cons hadj_in_w (.single hadj)
      pos_len := by simp [Walk.length, Walk.single]
      single_nonchain := fun h => by simp [Walk.length, Walk.single] at h
      internals_in_H := fun z hz => by simp [Walk.internalVerts, Walk.single] at hz; subst hz; exact hw_mem
    }
    have hb := (γ.pos_bounds P hk hgeo).2.2.2
    have := hexc0 j
    dsimp [γ, Walk.length, Walk.single] at hb; omega
  -- By `unique_prefix_in_H` and `unique_suffix_in_H`, each `P_i` sends AT MOST ONE arc to `w` and receives AT MOST ONE arc from `w`!
  have hin_w_uniq : ∀ (i : Fin (Fintype.card V / k)) (x₁ x₂ : Fin (P.packing.len i)),
      G.adj (P.packing.vert i x₁) w → G.adj (P.packing.vert i x₂) w → x₁ = x₂ := fun i x₁ x₂ h1 h2 =>
    (unique_prefix_in_H P hk hgeo hdeg hw_mem i (.single h1) (.single h2)
      (by simp) (by simp)
      (fun z hz => by simp at hz) (fun z hz => by simp at hz)).1
  have hout_w_uniq : ∀ (j : Fin (Fintype.card V / k)) (y₁ y₂ : Fin (P.packing.len j)),
      G.adj w (P.packing.vert j y₁) → G.adj w (P.packing.vert j y₂) → y₁ = y₂ := fun j y₁ y₂ h1 h2 =>
    (unique_suffix_in_H P hk hgeo hdeg hw_mem j (.single h1) (.single h2)
      (by simp) (by simp)
      (fun z hz => by simp at hz) (fun z hz => by simp at hz)).1
  -- Define `A0, A1, B0, B1 ⊆ Fin (Fintype.card V / k)`!
  let A0 : Finset (Fin (Fintype.card V / k)) :=
    Finset.univ.filter fun i => G.adj (P.packing.vert i ⟨k - 1, by rw [hlen_k]; omega⟩) w
  let A1 : Finset (Fin (Fintype.card V / k)) :=
    Finset.univ.filter fun i => G.adj (P.packing.vert i ⟨k - 2, by rw [hlen_k]; omega⟩) w
  let B0 : Finset (Fin (Fintype.card V / k)) :=
    Finset.univ.filter fun j => G.adj w (P.packing.vert j ⟨0, P.packing.pos j⟩)
  let B1 : Finset (Fin (Fintype.card V / k)) :=
    Finset.univ.filter fun j => G.adj w (P.packing.vert j ⟨1, by rw [hlen_k]; omega⟩)
  have hA01_disj : Disjoint A0 A1 := Finset.disjoint_left.mpr fun i h0 h1 => by
    have heq := hin_w_uniq i _ _ (Finset.mem_filter.mp h0).2 (Finset.mem_filter.mp h1).2
    have := congrArg Fin.val heq; dsimp at this; omega
  have hB01_disj : Disjoint B0 B1 := Finset.disjoint_left.mpr fun j h0 h1 => by
    have heq := hout_w_uniq j _ _ (Finset.mem_filter.mp h0).2 (Finset.mem_filter.mp h1).2
    have := congrArg Fin.val heq; dsimp at this; omega
  -- `|A1| ≤ 1` by (P1), `|B1| ≤ 1` by (P2)!
  have hA1_le1 : A1.card ≤ 1 := Finset.card_le_one.mpr fun i₁ h1 i₂ h2 => by
    let w1 := ((P.packing.isChain i₁).walk ⟨0, P.packing.pos i₁⟩ ⟨k - 2, by rw [hlen_k]; omega⟩ (Nat.zero_le _)).append
      (.single (Finset.mem_filter.mp h1).2)
    let w2 := ((P.packing.isChain i₂).walk ⟨0, P.packing.pos i₂⟩ ⟨k - 2, by rw [hlen_k]; omega⟩ (Nat.zero_le _)).append
      (.single (Finset.mem_filter.mp h2).2)
    have heq := E.endpoints.hP1 _ (P.packing.start_mem i₁) _ (P.packing.start_mem i₂) w
      ⟨w1, by dsimp [w1]; rw [Walk.length_append, Walk.length_single, IsChain.walk_length]; dsimp; omega⟩
      ⟨w2, by dsimp [w2]; rw [Walk.length_append, Walk.length_single, IsChain.walk_length]; dsimp; omega⟩
    by_contra hne; exact P.packing.disjoint_inter i₁ i₂ hne _ _ heq
  have hB1_le1 : B1.card ≤ 1 := Finset.card_le_one.mpr fun j₁ h1 j₂ h2 => by
    have hj1k := hlen_k j₁; have hj2k := hlen_k j₂
    let w1 := Walk.cons (Finset.mem_filter.mp h1).2
      ((P.packing.isChain j₁).walk ⟨1, by rw [hlen_k]; omega⟩ ⟨P.packing.len j₁ - 1, Nat.sub_lt (P.packing.pos j₁) Nat.one_pos⟩ (by dsimp; omega))
    let w2 := Walk.cons (Finset.mem_filter.mp h2).2
      ((P.packing.isChain j₂).walk ⟨1, by rw [hlen_k]; omega⟩ ⟨P.packing.len j₂ - 1, Nat.sub_lt (P.packing.pos j₂) Nat.one_pos⟩ (by dsimp; omega))
    have heq := E.endpoints.hP2 _ (P.packing.end_mem j₁) _ (P.packing.end_mem j₂) w
      ⟨w1, by dsimp [w1]; rw [Walk.length, IsChain.walk_length]; dsimp; omega⟩
      ⟨w2, by dsimp [w2]; rw [Walk.length, IsChain.walk_length]; dsimp; omega⟩
    by_contra hne; exact P.packing.disjoint_inter j₁ j₂ hne _ _ heq
  -- Disjointness from (10): `A1 ∩ (B0 ∪ B1) = ∅` and `B1 ∩ (A0 ∪ A1) = ∅`!
  have hA1_B : ∀ i, i ∈ A1 → i ∉ B0 ∧ i ∉ B1 := fun i hi => by
    constructor <;> intro hb
    · let γ : Route P := ⟨i, ⟨k - 2, by rw [hlen_k]; omega⟩, i, ⟨0, P.packing.pos i⟩,
        .cons (Finset.mem_filter.mp hi).2 (.single (Finset.mem_filter.mp hb).2),
        by simp [Walk.length, Walk.single], fun h => by simp [Walk.length, Walk.single] at h,
        fun z hz => by simp [Walk.internalVerts, Walk.single] at hz; subst hz; exact hw_mem⟩
      have hret := (γ.return_pos_diff P hk hgeo rfl).2
      dsimp [γ, Walk.length, Walk.single] at hret; omega
    · let γ : Route P := ⟨i, ⟨k - 2, by rw [hlen_k]; omega⟩, i, ⟨1, by rw [hlen_k]; omega⟩,
        .cons (Finset.mem_filter.mp hi).2 (.single (Finset.mem_filter.mp hb).2),
        by simp [Walk.length, Walk.single], fun h => by simp [Walk.length, Walk.single] at h,
        fun z hz => by simp [Walk.internalVerts, Walk.single] at hz; subst hz; exact hw_mem⟩
      have hret := (γ.return_pos_diff P hk hgeo rfl).2
      dsimp [γ, Walk.length, Walk.single] at hret; omega
  have hB1_A0 : ∀ i, i ∈ B1 → i ∉ A0 := fun i hi ha => by
    let γ : Route P := ⟨i, ⟨k - 1, by rw [hlen_k]; omega⟩, i, ⟨1, by rw [hlen_k]; omega⟩,
      .cons (Finset.mem_filter.mp ha).2 (.single (Finset.mem_filter.mp hi).2),
      by simp [Walk.length, Walk.single], fun h => by simp [Walk.length, Walk.single] at h,
      fun z hz => by simp [Walk.internalVerts, Walk.single] at hz; subst hz; exact hw_mem⟩
    have hret := (γ.return_pos_diff P hk hgeo rfl).2
    dsimp [γ, Walk.length, Walk.single] at hret; omega
  -- Direct nonchain arcs between paths: every such arc is `(i, k - 1) → (j, 0)` with `i ≠ j`!
  let E_dir : Finset (Fin (Fintype.card V / k) × Fin (Fintype.card V / k)) :=
    Finset.univ.filter fun ij => ij.1 ≠ ij.2 ∧
      G.adj (P.packing.vert ij.1 ⟨k - 1, by rw [hlen_k]; omega⟩) (P.packing.vert ij.2 ⟨0, P.packing.pos ij.2⟩)
  let F_miss : Finset (Fin (Fintype.card V / k) × Fin (Fintype.card V / k)) :=
    Finset.univ.filter fun ij => ij.1 ≠ ij.2 ∧
      ¬ G.adj (P.packing.vert ij.1 ⟨k - 1, by rw [hlen_k]; omega⟩) (P.packing.vert ij.2 ⟨0, P.packing.pos ij.2⟩)
  -- Exact nonchain arc count: `E_dir.card + (A0.card + A1.card) + (B0.card + B1.card) = r * (r - 1) + 2`!
  have hnc_sum : E_dir.card + (A0.card + A1.card) + (B0.card + B1.card) = r * (r - 1) + 2 := by
    let E_nc := Finset.univ.filter fun e : V × V => isNonchainArc P e.1 e.2
    let E_inW := E_nc.filter fun e => e.2 = w
    let E_outW := E_nc.filter fun e => e.1 = w
    let E_PP := E_nc.filter fun e => e.1 ≠ w ∧ e.2 ≠ w
    have hpart : E_nc = (E_inW ∪ E_outW) ∪ E_PP := by
      ext ⟨u, v⟩; simp only [E_inW, E_outW, E_PP, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro h
        by_cases hv : v = w
        · exact Or.inl (Or.inl ⟨h, hv⟩)
        · by_cases hu : u = w
          · exact Or.inl (Or.inr ⟨h, hu⟩)
          · exact Or.inr ⟨h, hu, hv⟩
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    have hd1 : Disjoint E_inW E_outW := Finset.disjoint_left.mpr fun e h1 h2 => by
      obtain ⟨h1', he2⟩ := Finset.mem_filter.mp h1
      obtain ⟨_, he1⟩ := Finset.mem_filter.mp h2
      have ha : G.adj e.1 e.2 := (Finset.mem_filter.mp h1').2.1
      rw [he1, he2] at ha; exact hno_loop ha
    have hd2 : Disjoint (E_inW ∪ E_outW) E_PP := Finset.disjoint_left.mpr fun e h1 h2 => by
      have h2' := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with h | h
      · exact h2'.2 (Finset.mem_filter.mp h).2
      · exact h2'.1 (Finset.mem_filter.mp h).2
    have hchoose_eq : ∀ (u : V) (hu : u ≠ w) (i : Fin (Fintype.card V / k)) (x : Fin (P.packing.len i)),
        u = P.packing.vert i x → (hvert_of_ne_w u hu).choose = i := by
      intro u hu i x hux
      obtain ⟨t, hspec⟩ := (hvert_of_ne_w u hu).choose_spec
      by_contra hne
      exact P.packing.disjoint_inter i _ (Ne.symm hne) x ⟨t.val, by rw [hlen_k]; exact t.isLt⟩ (hux.symm.trans hspec)
    have hcard_inW : E_inW.card = (A0 ∪ A1).card := by
      refine Finset.card_bij (fun e he => (hvert_of_ne_w e.1 (fun h => by
        obtain ⟨h1', he2⟩ := Finset.mem_filter.mp he
        have ha : G.adj e.1 e.2 := (Finset.mem_filter.mp h1').2.1
        rw [h, he2] at ha; exact hno_loop ha)).choose) ?_ ?_ ?_
      · intro ⟨u, v⟩ he
        have hv : v = w := (Finset.mem_filter.mp he).2
        have hadj : G.adj u w := hv ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.1
        have hne : u ≠ w := fun h => hno_loop (h ▸ hadj)
        obtain ⟨j, hu⟩ := (hvert_of_ne_w u hne).choose_spec
        let i := (hvert_of_ne_w u hne).choose
        have hpos := hin_w_pos i ⟨j.val, by rw [hlen_k]; exact j.isLt⟩ (hu ▸ hadj)
        have hjlt := j.isLt
        by_cases h1 : j.val = k - 1
        · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
          have hfin : (⟨j.val, by rw [hlen_k]; exact j.isLt⟩ : Fin (P.packing.len i)) = ⟨k - 1, by rw [hlen_k]; omega⟩ := Fin.ext h1
          rwa [hu, hfin] at hadj
        · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
          have hfin : (⟨j.val, by rw [hlen_k]; exact j.isLt⟩ : Fin (P.packing.len i)) = ⟨k - 2, by rw [hlen_k]; omega⟩ := Fin.ext (by dsimp at hpos ⊢; omega)
          rwa [hu, hfin] at hadj
      · intro ⟨u₁, v₁⟩ h1 ⟨u₂, v₂⟩ h2 heq
        have hv1 : v₁ = w := (Finset.mem_filter.mp h1).2
        have hv2 : v₂ = w := (Finset.mem_filter.mp h2).2
        have ha1 : G.adj u₁ w := hv1 ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.1
        have ha2 : G.adj u₂ w := hv2 ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2.1
        have hne1 : u₁ ≠ w := fun h => hno_loop (h ▸ ha1)
        have hne2 : u₂ ≠ w := fun h => hno_loop (h ▸ ha2)
        let i₁ := (hvert_of_ne_w u₁ hne1).choose
        let i₂ := (hvert_of_ne_w u₂ hne2).choose
        obtain ⟨j₁, hu1⟩ := (hvert_of_ne_w u₁ hne1).choose_spec
        obtain ⟨j₂, hu2⟩ := (hvert_of_ne_w u₂ hne2).choose_spec
        have hi_eq : i₁ = i₂ := heq
        have hj_eq : j₁ = j₂ := by
          have ha2' : G.adj (P.packing.vert i₂ ⟨j₂.val, by rw [hlen_k]; exact j₂.isLt⟩) w := hu2 ▸ ha2
          have hcast : P.packing.vert i₂ ⟨j₂.val, by rw [hlen_k]; exact j₂.isLt⟩ =
              P.packing.vert i₁ ⟨j₂.val, by rw [hlen_k]; exact j₂.isLt⟩ :=
            vert_congr_cls P.packing hi_eq.symm _ _ rfl
          rw [hcast] at ha2'
          have hv := congrArg Fin.val (hin_w_uniq i₁ _ _ (hu1 ▸ ha1) ha2')
          exact Fin.ext hv
        exact Prod.ext (hu1.trans ((vert_congr_cls P.packing hi_eq _ _ (congrArg Fin.val hj_eq)).trans hu2.symm))
          (hv1.trans hv2.symm)
      · intro i hi
        rcases Finset.mem_union.mp hi with h0 | h1
        · have hadj := (Finset.mem_filter.mp h0).2
          refine ⟨(P.packing.vert i ⟨k - 1, by rw [hlen_k]; omega⟩, w),
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, isNonchainArc_of_right_rem P hadj hw_mem⟩, rfl⟩,
            hchoose_eq _ (fun h => vert_not_mem_remSet P i _ (h ▸ hw_mem)) i _ rfl⟩
        · have hadj := (Finset.mem_filter.mp h1).2
          refine ⟨(P.packing.vert i ⟨k - 2, by rw [hlen_k]; omega⟩, w),
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, isNonchainArc_of_right_rem P hadj hw_mem⟩, rfl⟩,
            hchoose_eq _ (fun h => vert_not_mem_remSet P i _ (h ▸ hw_mem)) i _ rfl⟩
    have hcard_outW : E_outW.card = (B0 ∪ B1).card := by
      refine Finset.card_bij (fun e he => (hvert_of_ne_w e.2 (fun h => by
        obtain ⟨h1', he1⟩ := Finset.mem_filter.mp he
        have ha : G.adj e.1 e.2 := (Finset.mem_filter.mp h1').2.1
        rw [he1, h] at ha; exact hno_loop ha)).choose) ?_ ?_ ?_
      · intro ⟨u, v⟩ he
        have hu : u = w := (Finset.mem_filter.mp he).2
        have hadj : G.adj w v := hu ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.1
        have hne : v ≠ w := fun h => hno_loop (h ▸ hadj)
        obtain ⟨j, hv⟩ := (hvert_of_ne_w v hne).choose_spec
        let i := (hvert_of_ne_w v hne).choose
        have hpos := hout_w_pos i ⟨j.val, by rw [hlen_k]; exact j.isLt⟩ (hv ▸ hadj)
        by_cases h0 : j.val = 0
        · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
          have hfin : (⟨j.val, by rw [hlen_k]; exact j.isLt⟩ : Fin (P.packing.len i)) = ⟨0, P.packing.pos i⟩ := Fin.ext h0
          rwa [hv, hfin] at hadj
        · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
          have hfin : (⟨j.val, by rw [hlen_k]; exact j.isLt⟩ : Fin (P.packing.len i)) = ⟨1, by rw [hlen_k]; omega⟩ := Fin.ext (by dsimp at hpos ⊢; omega)
          rwa [hv, hfin] at hadj
      · intro ⟨u₁, v₁⟩ h1 ⟨u₂, v₂⟩ h2 heq
        have hu1 : u₁ = w := (Finset.mem_filter.mp h1).2
        have hu2 : u₂ = w := (Finset.mem_filter.mp h2).2
        have ha1 : G.adj w v₁ := hu1 ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.1
        have ha2 : G.adj w v₂ := hu2 ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2.1
        have hne1 : v₁ ≠ w := fun h => hno_loop (h ▸ ha1)
        have hne2 : v₂ ≠ w := fun h => hno_loop (h ▸ ha2)
        let i₁ := (hvert_of_ne_w v₁ hne1).choose
        let i₂ := (hvert_of_ne_w v₂ hne2).choose
        obtain ⟨j₁, hv1⟩ := (hvert_of_ne_w v₁ hne1).choose_spec
        obtain ⟨j₂, hv2⟩ := (hvert_of_ne_w v₂ hne2).choose_spec
        have hi_eq : i₁ = i₂ := heq
        have hj_eq : j₁ = j₂ := by
          have ha2' : G.adj w (P.packing.vert i₂ ⟨j₂.val, by rw [hlen_k]; exact j₂.isLt⟩) := hv2 ▸ ha2
          have hcast : P.packing.vert i₂ ⟨j₂.val, by rw [hlen_k]; exact j₂.isLt⟩ =
              P.packing.vert i₁ ⟨j₂.val, by rw [hlen_k]; exact j₂.isLt⟩ :=
            vert_congr_cls P.packing hi_eq.symm _ _ rfl
          rw [hcast] at ha2'
          have hv := congrArg Fin.val (hout_w_uniq i₁ _ _ (hv1 ▸ ha1) ha2')
          exact Fin.ext hv
        exact Prod.ext (hu1.trans hu2.symm)
          (hv1.trans ((vert_congr_cls P.packing hi_eq _ _ (congrArg Fin.val hj_eq)).trans hv2.symm))
      · intro j hj
        rcases Finset.mem_union.mp hj with h0 | h1
        · have hadj := (Finset.mem_filter.mp h0).2
          refine ⟨(w, P.packing.vert j ⟨0, P.packing.pos j⟩),
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, isNonchainArc_of_left_rem P hadj hw_mem⟩, rfl⟩,
            hchoose_eq _ (fun h => vert_not_mem_remSet P j _ (h ▸ hw_mem)) j _ rfl⟩
        · have hadj := (Finset.mem_filter.mp h1).2
          refine ⟨(w, P.packing.vert j ⟨1, by rw [hlen_k]; omega⟩),
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, isNonchainArc_of_left_rem P hadj hw_mem⟩, rfl⟩,
            hchoose_eq _ (fun h => vert_not_mem_remSet P j _ (h ▸ hw_mem)) j _ rfl⟩
    have hcard_PP : E_PP.card = E_dir.card := by
      refine Finset.card_bij (fun e he =>
        ((hvert_of_ne_w e.1 (Finset.mem_filter.mp he).2.1).choose,
         (hvert_of_ne_w e.2 (Finset.mem_filter.mp he).2.2).choose)) ?_ ?_ ?_
      · intro ⟨u, v⟩ he
        have he1 := Finset.mem_filter.mp he
        have hnc : isNonchainArc P u v := (Finset.mem_filter.mp he1.1).2
        obtain ⟨huw, hvw⟩ := he1.2
        obtain ⟨x, hu⟩ := (hvert_of_ne_w u huw).choose_spec
        obtain ⟨y, hv⟩ := (hvert_of_ne_w v hvw).choose_spec
        let i := (hvert_of_ne_w u huw).choose
        let j := (hvert_of_ne_w v hvw).choose
        let γ : Route P := ⟨i, ⟨x.val, by rw [hlen_k]; exact x.isLt⟩, j, ⟨y.val, by rw [hlen_k]; exact y.isLt⟩,
          .single (hu ▸ hv ▸ hnc.1), by simp, fun _ => hu ▸ hv ▸ hnc,
          fun z hz => by simp at hz⟩
        have hb := γ.pos_bounds P hk hgeo
        have hne : i ≠ j := by
          intro heq; have hret := γ.return_pos_diff P hk hgeo heq
          have := x.isLt; dsimp [γ, Walk.length, Walk.single] at hret; omega
        have hxend : x.val = k - 1 := by have := x.isLt; dsimp [γ, Walk.length, Walk.single] at hb; omega
        have hy0 : y.val = 0 := by have := hexc0 j; dsimp [γ, Walk.length, Walk.single] at hb; omega
        have hadj' : G.adj (P.packing.vert i ⟨k - 1, by rw [hlen_k]; omega⟩) (P.packing.vert j ⟨0, P.packing.pos j⟩) := by
          have hfx : (⟨x.val, by rw [hlen_k]; exact x.isLt⟩ : Fin (P.packing.len i)) = ⟨k - 1, by rw [hlen_k]; omega⟩ := Fin.ext hxend
          have hfy : (⟨y.val, by rw [hlen_k]; exact y.isLt⟩ : Fin (P.packing.len j)) = ⟨0, P.packing.pos j⟩ := Fin.ext hy0
          rw [← hfx, ← hfy, ← hu, ← hv]; exact hnc.1
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hadj'⟩
      · intro ⟨u₁, v₁⟩ h1 ⟨u₂, v₂⟩ h2 heq
        have huw1 := (Finset.mem_filter.mp h1).2.1; have hvw1 := (Finset.mem_filter.mp h1).2.2
        have huw2 := (Finset.mem_filter.mp h2).2.1; have hvw2 := (Finset.mem_filter.mp h2).2.2
        have hnc1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
        have hnc2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
        obtain ⟨x₁, hu1⟩ := (hvert_of_ne_w u₁ huw1).choose_spec; obtain ⟨y₁, hv1⟩ := (hvert_of_ne_w v₁ hvw1).choose_spec
        obtain ⟨x₂, hu2⟩ := (hvert_of_ne_w u₂ huw2).choose_spec; obtain ⟨y₂, hv2⟩ := (hvert_of_ne_w v₂ hvw2).choose_spec
        have hxy : ∀ (u v : V) (huw : u ≠ w) (hvw : v ≠ w) (hnc : isNonchainArc P u v) (x y : Fin k),
            u = P.packing.vert (hvert_of_ne_w u huw).choose ⟨x.val, by rw [hlen_k]; exact x.isLt⟩ →
            v = P.packing.vert (hvert_of_ne_w v hvw).choose ⟨y.val, by rw [hlen_k]; exact y.isLt⟩ →
            x.val = k - 1 ∧ y.val = 0 := by
          intro u v huw hvw hnc x y hu hv
          let γ : Route P := ⟨_, ⟨x.val, by rw [hlen_k]; exact x.isLt⟩, _, ⟨y.val, by rw [hlen_k]; exact y.isLt⟩,
            .single (hu ▸ hv ▸ hnc.1), by simp, fun _ => hu ▸ hv ▸ hnc,
            fun z hz => by simp at hz⟩
          have hb := γ.pos_bounds P hk hgeo
          have := hexc0 (hvert_of_ne_w v hvw).choose; have := x.isLt
          dsimp [γ, Walk.length, Walk.single] at hb; omega
        obtain ⟨hx1, hy1⟩ := hxy u₁ v₁ huw1 hvw1 hnc1 x₁ y₁ hu1 hv1
        obtain ⟨hx2, hy2⟩ := hxy u₂ v₂ huw2 hvw2 hnc2 x₂ y₂ hu2 hv2
        rcases Prod.mk.inj heq with ⟨hi, hj⟩
        have hfx : x₁ = x₂ := Fin.ext (hx1.trans hx2.symm)
        have hfy : y₁ = y₂ := Fin.ext (hy1.trans hy2.symm)
        exact Prod.ext
          (hu1.trans ((vert_congr_cls P.packing hi _ _ (congrArg Fin.val hfx)).trans hu2.symm))
          (hv1.trans ((vert_congr_cls P.packing hj _ _ (congrArg Fin.val hfy)).trans hv2.symm))
      · intro ⟨i, j⟩ hij
        obtain ⟨hne, hadj⟩ := (Finset.mem_filter.mp hij).2
        have hnc : isNonchainArc P (P.packing.vert i ⟨k - 1, by rw [hlen_k]; omega⟩) (P.packing.vert j ⟨0, P.packing.pos j⟩) := by
          refine ⟨hadj, ?_⟩
          rintro ⟨i', x', _, h1, h2⟩
          have hi1 : i = i' := by by_contra h; exact P.packing.disjoint_inter i i' h _ _ h1
          have hi2 : j = i' := by by_contra h; exact P.packing.disjoint_inter j i' h _ _ h2
          exact hne (hi1.trans hi2.symm)
        have h1ne : P.packing.vert i ⟨k - 1, by rw [hlen_k]; omega⟩ ≠ w := fun h =>
          vert_not_mem_remSet P i _ (h ▸ hw_mem)
        have h2ne : P.packing.vert j ⟨0, P.packing.pos j⟩ ≠ w := fun h =>
          vert_not_mem_remSet P j _ (h ▸ hw_mem)
        refine ⟨(P.packing.vert i ⟨k - 1, by rw [hlen_k]; omega⟩, P.packing.vert j ⟨0, P.packing.pos j⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnc⟩, h1ne, h2ne⟩, ?_⟩
        obtain ⟨_, hs1⟩ := (hvert_of_ne_w _ h1ne).choose_spec
        obtain ⟨_, hs2⟩ := (hvert_of_ne_w _ h2ne).choose_spec
        refine Prod.ext ?_ ?_
        · by_contra h; exact P.packing.disjoint_inter i _ (Ne.symm h) _ _ hs1
        · by_contra h; exact P.packing.disjoint_inter j _ (Ne.symm h) _ _ hs2
    have hsum := congrArg Finset.card hpart
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hcard_inW, hcard_outW, hcard_PP,
      Finset.card_union_of_disjoint hA01_disj, Finset.card_union_of_disjoint hB01_disj] at hsum
    dsimp [E_nc] at hsum; omega
  -- Total off-diagonal pairs: `E_dir.card + F_miss.card = r * (r - 1)`!
  have hEF_sum : E_dir.card + F_miss.card = r * (r - 1) := by
    let S_diag : Finset (Fin (Fintype.card V / k) × Fin (Fintype.card V / k)) :=
      Finset.univ.filter fun ij => ij.1 = ij.2
    let S_off : Finset (Fin (Fintype.card V / k) × Fin (Fintype.card V / k)) :=
      Finset.univ.filter fun ij => ij.1 ≠ ij.2
    have hunion : E_dir ∪ F_miss = S_off := by
      ext ij; simp only [E_dir, F_miss, S_off, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    have hdisj : Disjoint E_dir F_miss := Finset.disjoint_left.mpr fun ij h1 h2 =>
      (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
    have hoff : S_off.card = r * (r - 1) := by
      have hdiag : S_diag.card = r := by
        rw [← hr_eq]; conv_rhs => rw [← Fintype.card_fin (Fintype.card V / k), ← Finset.card_univ]
        refine Finset.card_bij (fun ij _ => ij.1) (fun _ _ => Finset.mem_univ _)
          (fun a ha b hb h => by simp only [S_diag, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb; exact Prod.ext h (ha.symm.trans (h.trans hb)))
          (fun i _ => ⟨(i, i), by simp [S_diag], rfl⟩)
      have hu2 : S_diag ∪ S_off = Finset.univ := by
        ext ij; simp only [S_diag, S_off, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      have hd2 : Disjoint S_diag S_off :=
        Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hs := congrArg Finset.card hu2
      have hrr : Fintype.card V / k * (Fintype.card V / k) = r * r := by rw [hr_eq]
      rw [Finset.card_union_of_disjoint hd2, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, hdiag, hrr] at hs
      have hr1 : 1 ≤ r := by omega
      have hmul : r * (r - 1) + r = r * r := by zify [hr1]; ring
      omega
    rw [← hoff, ← hunion, Finset.card_union_of_disjoint hdisj]
  -- Define the forbidden sets (1)-(6) inside `F_miss`!
  let F1 := (A0 ×ˢ B0).filter fun ij => ij.1 ≠ ij.2
  let F2 := A0 ×ˢ B1
  let F3 := A1 ×ˢ B0
  let F4 := if k = 2 then (∅ : Finset (Fin (Fintype.card V / k) × Fin (Fintype.card V / k))) else A1 ×ˢ B1
  let F5 := A0 ×ˢ A1
  let F6 := B1 ×ˢ B0
  have hF_sub : F1 ∪ F2 ∪ F3 ∪ F4 ∪ F5 ∪ F6 ⊆ F_miss := by
    intro ⟨i, j⟩ hij
    have hmk_miss : i ≠ j → ¬ G.adj (P.packing.vert i ⟨k - 1, by rw [hlen_k]; omega⟩) (P.packing.vert j ⟨0, P.packing.pos j⟩) →
        (i, j) ∈ F_miss := fun hne hnot => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hnot⟩
    simp only [Finset.mem_union] at hij
    rcases hij with (((((h1 | h2) | h3) | h4) | h5) | h6)
    · obtain ⟨hp, hne⟩ := Finset.mem_filter.mp h1
      obtain ⟨hi, hj⟩ := Finset.mem_product.mp hp
      refine hmk_miss hne fun hadj => ?_
      have heq := hgeo _ _ (.cons (Finset.mem_filter.mp hi).2 (.single (Finset.mem_filter.mp hj).2))
        (.single hadj) (by simp [Walk.length]; omega) (by simp; omega)
      have := congrArg Walk.length heq; simp [Walk.length, Walk.single] at this
    · obtain ⟨hi, hj⟩ := Finset.mem_product.mp h2
      have hne : i ≠ j := fun h => hB1_A0 j hj (h ▸ hi)
      refine hmk_miss hne fun hadj => ?_
      have hlj := hlen_k j
      have hch := P.packing.isChain j ⟨0, P.packing.pos j⟩ (by dsimp; omega)
      have hfin : (⟨(⟨0, P.packing.pos j⟩ : Fin (P.packing.len j)).val + 1, by dsimp; omega⟩ : Fin (P.packing.len j)) =
          ⟨1, by rw [hlen_k]; omega⟩ := Fin.ext rfl
      rw [hfin] at hch
      have heq := hgeo _ _ (.cons (Finset.mem_filter.mp hi).2 (.single (Finset.mem_filter.mp hj).2))
        (.cons hadj (.single hch)) (by simp [Walk.length]; omega) (by simp [Walk.length]; omega)
      have hs := congrArg Walk.support heq; simp only [Walk.support, Walk.single, List.cons.injEq] at hs
      exact vert_not_mem_remSet P j _ (hs.2.1 ▸ hw_mem)
    · obtain ⟨hi, hj⟩ := Finset.mem_product.mp h3
      have hne : i ≠ j := fun h => (hA1_B i hi).1 (h ▸ hj)
      refine hmk_miss hne fun hadj => ?_
      have hli := hlen_k i
      have hch := P.packing.isChain i ⟨k - 2, by rw [hlen_k]; omega⟩ (by dsimp; omega)
      have hfin : (⟨(⟨k - 2, by rw [hlen_k]; omega⟩ : Fin (P.packing.len i)).val + 1, by dsimp; omega⟩ : Fin (P.packing.len i)) =
          ⟨k - 1, by rw [hlen_k]; omega⟩ := Fin.ext (by dsimp; omega)
      rw [hfin] at hch
      have heq := hgeo _ _ (.cons (Finset.mem_filter.mp hi).2 (.single (Finset.mem_filter.mp hj).2))
        (.cons hch (.single hadj)) (by simp [Walk.length]; omega) (by simp [Walk.length]; omega)
      have hs := congrArg Walk.support heq; simp only [Walk.support, Walk.single, List.cons.injEq] at hs
      exact vert_not_mem_remSet P i _ (hs.2.1 ▸ hw_mem)
    · by_cases hk2 : k = 2
      · simp [F4, hk2] at h4
      · simp only [F4, hk2, ↓reduceIte, Finset.mem_product] at h4
        obtain ⟨hi, hj⟩ := h4
        have hne : i ≠ j := fun h => (hA1_B i hi).2 (h ▸ hj)
        refine hmk_miss hne fun hadj => ?_
        have hli := hlen_k i; have hlj := hlen_k j
        have hchi := P.packing.isChain i ⟨k - 2, by rw [hlen_k]; omega⟩ (by dsimp; omega)
        have hfi : (⟨(⟨k - 2, by rw [hlen_k]; omega⟩ : Fin (P.packing.len i)).val + 1, by dsimp; omega⟩ : Fin (P.packing.len i)) =
            ⟨k - 1, by rw [hlen_k]; omega⟩ := Fin.ext (by dsimp; omega)
        rw [hfi] at hchi
        have hchj := P.packing.isChain j ⟨0, P.packing.pos j⟩ (by dsimp; omega)
        have hfj : (⟨(⟨0, P.packing.pos j⟩ : Fin (P.packing.len j)).val + 1, by dsimp; omega⟩ : Fin (P.packing.len j)) =
            ⟨1, by rw [hlen_k]; omega⟩ := Fin.ext rfl
        rw [hfj] at hchj
        have heq := hgeo _ _ (.cons (Finset.mem_filter.mp hi).2 (.single (Finset.mem_filter.mp hj).2))
          (.cons hchi (.cons hadj (.single hchj))) (by simp [Walk.length]; omega) (by simp [Walk.length]; omega)
        have := congrArg Walk.length heq; simp [Walk.length, Walk.single] at this
    · obtain ⟨hi, hj⟩ := Finset.mem_product.mp h5
      have hne : i ≠ j := fun h => Finset.disjoint_left.mp hA01_disj hi (h ▸ hj)
      refine hmk_miss hne fun hadj => ?_
      let w_long := (Walk.cons hadj ((P.packing.isChain j).walk ⟨0, P.packing.pos j⟩ ⟨k - 2, by rw [hlen_k]; omega⟩ (Nat.zero_le _))).append
        (.single (Finset.mem_filter.mp hj).2)
      have hlen_l : w_long.length = k := by
        dsimp [w_long]; rw [Walk.length_append, Walk.length_single, Walk.length, IsChain.walk_length]; dsimp; omega
      have heq := hgeo _ _ w_long (.single (Finset.mem_filter.mp hi).2) (by omega) (by simp; omega)
      have := congrArg Walk.length heq; rw [hlen_l, Walk.length_single] at this; omega
    · obtain ⟨hi, hj⟩ := Finset.mem_product.mp h6
      have hne : i ≠ j := fun h => Finset.disjoint_left.mp hB01_disj hj (h ▸ hi)
      refine hmk_miss hne fun hadj => ?_
      let w_long := (Walk.cons (Finset.mem_filter.mp hi).2
        ((P.packing.isChain i).walk ⟨1, by rw [hlen_k]; omega⟩ ⟨k - 1, by rw [hlen_k]; omega⟩ (by dsimp; omega))).append (.single hadj)
      have hlen_l : w_long.length = k := by
        dsimp [w_long]; rw [Walk.length_append, Walk.length_single, Walk.length, IsChain.walk_length]; dsimp; omega
      have heq := hgeo _ _ w_long (.single (Finset.mem_filter.mp hj).2) (by omega) (by simp; omega)
      have := congrArg Walk.length heq; rw [hlen_l, Walk.length_single] at this; omega
  -- Pairwise disjointness of `F1..F6`!
  have hF_disj : (F1 ∪ F2 ∪ F3 ∪ F4 ∪ F5 ∪ F6).card =
      F1.card + F2.card + F3.card + F4.card + F5.card + F6.card := by
    have hd12 : Disjoint F1 F2 := Finset.disjoint_left.mpr fun ⟨i, j⟩ h1 h2 =>
      Finset.disjoint_left.mp hB01_disj (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_product.mp h2).2
    have hd12_3 : Disjoint (F1 ∪ F2) F3 := Finset.disjoint_left.mpr fun ⟨i, j⟩ h12 h3 => by
      have hi1 := (Finset.mem_product.mp h3).1
      rcases Finset.mem_union.mp h12 with h1 | h2
      · exact Finset.disjoint_left.mp hA01_disj (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).1 hi1
      · exact Finset.disjoint_left.mp hA01_disj (Finset.mem_product.mp h2).1 hi1
    have hd123_4 : Disjoint (F1 ∪ F2 ∪ F3) F4 := Finset.disjoint_left.mpr fun ⟨i, j⟩ h123 h4 => by
      by_cases hk2 : k = 2
      · simp [F4, hk2] at h4
      · simp only [F4, hk2, ↓reduceIte, Finset.mem_product] at h4
        simp only [Finset.mem_union] at h123
        rcases h123 with (h1 | h2) | h3
        · exact Finset.disjoint_left.mp hA01_disj (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).1 h4.1
        · exact Finset.disjoint_left.mp hA01_disj (Finset.mem_product.mp h2).1 h4.1
        · exact Finset.disjoint_left.mp hB01_disj (Finset.mem_product.mp h3).2 h4.2
    have hd1234_5 : Disjoint (F1 ∪ F2 ∪ F3 ∪ F4) F5 := Finset.disjoint_left.mpr fun ⟨i, j⟩ h1234 h5 => by
      have hjA1 := (Finset.mem_product.mp h5).2
      simp only [Finset.mem_union] at h1234
      rcases h1234 with ((h1 | h2) | h3) | h4
      · exact (hA1_B j hjA1).1 (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).2
      · exact (hA1_B j hjA1).2 (Finset.mem_product.mp h2).2
      · exact Finset.disjoint_left.mp hA01_disj (Finset.mem_product.mp h5).1 (Finset.mem_product.mp h3).1
      · by_cases hk2 : k = 2
        · simp [F4, hk2] at h4
        · simp only [F4, hk2, ↓reduceIte, Finset.mem_product] at h4
          exact Finset.disjoint_left.mp hA01_disj (Finset.mem_product.mp h5).1 h4.1
    have hd12345_6 : Disjoint (F1 ∪ F2 ∪ F3 ∪ F4 ∪ F5) F6 := Finset.disjoint_left.mpr fun ⟨i, j⟩ h12345 h6 => by
      have hiB1 := (Finset.mem_product.mp h6).1
      simp only [Finset.mem_union] at h12345
      rcases h12345 with (((h1 | h2) | h3) | h4) | h5
      · exact hB1_A0 i hiB1 (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).1
      · exact hB1_A0 i hiB1 (Finset.mem_product.mp h2).1
      · exact (hA1_B i (Finset.mem_product.mp h3).1).2 hiB1
      · by_cases hk2 : k = 2
        · simp [F4, hk2] at h4
        · simp only [F4, hk2, ↓reduceIte, Finset.mem_product] at h4
          exact (hA1_B i h4.1).2 hiB1
      · exact hB1_A0 i hiB1 (Finset.mem_product.mp h5).1
    rw [Finset.card_union_of_disjoint hd12345_6, Finset.card_union_of_disjoint hd1234_5,
      Finset.card_union_of_disjoint hd123_4, Finset.card_union_of_disjoint hd12_3,
      Finset.card_union_of_disjoint hd12]
  -- Exact cardinalities of `F1..F6`:
  have hF1_card : F1.card + (A0 ∩ B0).card = A0.card * B0.card := by
    have hdiag : ((A0 ×ˢ B0).filter fun ij => ij.1 = ij.2).card = (A0 ∩ B0).card := by
      refine Finset.card_bij (fun ij _ => ij.1)
        (fun ij h => by simp only [Finset.mem_filter, Finset.mem_product] at h; exact Finset.mem_inter.mpr ⟨h.1.1, h.2 ▸ h.1.2⟩)
        (fun a ha b hb h => by simp only [Finset.mem_filter] at ha hb; exact Prod.ext h (ha.2.symm.trans (h.trans hb.2)))
        (fun i hi => ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr (Finset.mem_inter.mp hi), rfl⟩, rfl⟩)
    have hu : ((A0 ×ˢ B0).filter fun ij => ij.1 = ij.2) ∪ F1 = A0 ×ˢ B0 := by
      ext ij; simp only [F1, Finset.mem_union, Finset.mem_filter]; tauto
    have hd : Disjoint ((A0 ×ˢ B0).filter fun ij => ij.1 = ij.2) F1 :=
      Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hs := congrArg Finset.card hu
    rw [Finset.card_union_of_disjoint hd, hdiag, Finset.card_product] at hs; omega
  have hF_lower : (A0.card + A1.card) * (B0.card + B1.card) + A0.card * A1.card + B0.card * B1.card ≤
      F_miss.card + (A0 ∩ B0).card + (if decide (k = 2) then A1.card * B1.card else 0) := by
    have hle := Finset.card_le_card hF_sub
    rw [hF_disj] at hle
    have h2 : F2.card = A0.card * B1.card := Finset.card_product A0 B1
    have h3 : F3.card = A1.card * B0.card := Finset.card_product A1 B0
    have h5 : F5.card = A0.card * A1.card := Finset.card_product A0 A1
    have h6 : F6.card = B1.card * B0.card := Finset.card_product B1 B0
    have hmul_ab : (A0.card + A1.card) * (B0.card + B1.card) =
        A0.card * B0.card + A0.card * B1.card + A1.card * B0.card + A1.card * B1.card := by ring
    have hmul_b : B1.card * B0.card = B0.card * B1.card := Nat.mul_comm _ _
    by_cases hk2 : k = 2
    · have h4 : F4.card = 0 := by simp [F4, hk2]
      simp only [hk2, decide_true, ↓reduceIte]
      omega
    · have h4 : F4.card = A1.card * B1.card := by simp [F4, hk2, Finset.card_product]
      simp only [hk2, decide_false, Bool.false_eq_true, ↓reduceIte]
      omega
  have ha_pos : 1 ≤ A0.card + A1.card := by
    have hpos := hin_w_pos i_in x_in hadj_in_w
    have hxlt : x_in.val < k := by have := hlen_k i_in; have := x_in.isLt; omega
    by_cases h1 : x_in.val = k - 1
    · have : i_in ∈ A0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hfin : x_in = ⟨k - 1, by rw [hlen_k]; omega⟩ := Fin.ext h1; rwa [← hfin]⟩
      have := Finset.card_pos.mpr ⟨i_in, this⟩; omega
    · have : i_in ∈ A1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hfin : x_in = ⟨k - 2, by rw [hlen_k]; omega⟩ := Fin.ext (by dsimp; omega); rwa [← hfin]⟩
      have := Finset.card_pos.mpr ⟨i_in, this⟩; omega
  have hb_pos : 1 ≤ B0.card + B1.card := by
    have hpos := hout_w_pos j_out y_out hadj_w_out
    by_cases h0 : y_out.val = 0
    · have : j_out ∈ B0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hfin : y_out = ⟨0, P.packing.pos j_out⟩ := Fin.ext h0; rwa [← hfin]⟩
      have := Finset.card_pos.mpr ⟨j_out, this⟩; omega
    · have : j_out ∈ B1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hfin : y_out = ⟨1, by rw [hlen_k]; omega⟩ := Fin.ext (by dsimp; omega); rwa [← hfin]⟩
      have := Finset.card_pos.mpr ⟨j_out, this⟩; omega
  have hDelta2 : (A0.card + A1.card) * (B0.card + B1.card) + A0.card * A1.card + B0.card * B1.card + 2 ≤
      (A0.card + A1.card) + (B0.card + B1.card) + (A0 ∩ B0).card + (if decide (k = 2) then A1.card * B1.card else 0) := by
    omega
  have hcases := case2_delta2_analysis A0.card A1.card B0.card B1.card (A0 ∩ B0).card (decide (k = 2))
    ha_pos hb_pos hA1_le1 hB1_le1 (Finset.card_le_card Finset.inter_subset_left)
    (Finset.card_le_card Finset.inter_subset_right) hDelta2
  -- Helper: exact `F_miss` equality when `F_miss.card = (F1 ∪ F2 ∪ F3 ∪ F4 ∪ F5 ∪ F6).card`!
  -- Helper: characterize EVERY adjacency of `G` once `F_miss = F1 ∪ ... ∪ F6`!
  have hG_adj_case2 : (F_miss = F1 ∪ F2 ∪ F3 ∪ F4 ∪ F5 ∪ F6) →
      ∀ u v : V, G.adj u v ↔
        (∃ (i : Fin (Fintype.card V / k)) (x : Fin (P.packing.len i)) (hx : x.val + 1 < P.packing.len i),
          u = P.packing.vert i x ∧ v = P.packing.vert i ⟨x.val + 1, hx⟩) ∨
        (∃ i ∈ A0, u = P.packing.vert i ⟨k - 1, by rw [hlen_k]; omega⟩ ∧ v = w) ∨
        (∃ i ∈ A1, u = P.packing.vert i ⟨k - 2, by rw [hlen_k]; omega⟩ ∧ v = w) ∨
        (∃ j ∈ B0, u = w ∧ v = P.packing.vert j ⟨0, P.packing.pos j⟩) ∨
        (∃ j ∈ B1, u = w ∧ v = P.packing.vert j ⟨1, by rw [hlen_k]; omega⟩) ∨
        (∃ (i j : Fin (Fintype.card V / k)), i ≠ j ∧ (i, j) ∉ F_miss ∧
          u = P.packing.vert i ⟨k - 1, by rw [hlen_k]; omega⟩ ∧ v = P.packing.vert j ⟨0, P.packing.pos j⟩) := by
    intro _ u v
    constructor
    · intro hadj
      by_cases hch : isChainArc P u v
      · exact Or.inl hch
      · by_cases hvw : v = w
        · subst v
          have huw : u ≠ w := fun h => hno_loop (h ▸ hadj)
          obtain ⟨x, hu⟩ := (hvert_of_ne_w u huw).choose_spec
          let i := (hvert_of_ne_w u huw).choose
          have hpos := hin_w_pos i ⟨x.val, by rw [hlen_k]; exact x.isLt⟩ (hu ▸ hadj)
          have hxlt := x.isLt
          by_cases hx1 : x.val = k - 1
          · have hfx : (⟨x.val, by rw [hlen_k]; exact x.isLt⟩ : Fin (P.packing.len i)) = ⟨k - 1, by rw [hlen_k]; omega⟩ := Fin.ext hx1
            rw [hfx] at hu
            exact Or.inr (Or.inl ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu ▸ hadj⟩, hu, rfl⟩)
          · have hfx : (⟨x.val, by rw [hlen_k]; exact x.isLt⟩ : Fin (P.packing.len i)) = ⟨k - 2, by rw [hlen_k]; omega⟩ := Fin.ext (by dsimp at hpos ⊢; omega)
            rw [hfx] at hu
            exact Or.inr (Or.inr (Or.inl ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu ▸ hadj⟩, hu, rfl⟩))
        · by_cases huw : u = w
          · subst u
            obtain ⟨y, hv⟩ := (hvert_of_ne_w v hvw).choose_spec
            let j := (hvert_of_ne_w v hvw).choose
            have hpos := hout_w_pos j ⟨y.val, by rw [hlen_k]; exact y.isLt⟩ (hv ▸ hadj)
            by_cases hy0 : y.val = 0
            · have hfy : (⟨y.val, by rw [hlen_k]; exact y.isLt⟩ : Fin (P.packing.len j)) = ⟨0, P.packing.pos j⟩ := Fin.ext hy0
              rw [hfy] at hv
              exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv ▸ hadj⟩, rfl, hv⟩)))
            · have hfy : (⟨y.val, by rw [hlen_k]; exact y.isLt⟩ : Fin (P.packing.len j)) = ⟨1, by rw [hlen_k]; omega⟩ := Fin.ext (by dsimp at hpos ⊢; omega)
              rw [hfy] at hv
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv ▸ hadj⟩, rfl, hv⟩))))
          · obtain ⟨x, hu⟩ := (hvert_of_ne_w u huw).choose_spec
            obtain ⟨y, hv⟩ := (hvert_of_ne_w v hvw).choose_spec
            let i := (hvert_of_ne_w u huw).choose
            let j := (hvert_of_ne_w v hvw).choose
            let γ : Route P := ⟨i, ⟨x.val, by rw [hlen_k]; exact x.isLt⟩, j, ⟨y.val, by rw [hlen_k]; exact y.isLt⟩,
              .single (hu ▸ hv ▸ hadj), by simp, fun _ => ⟨hu ▸ hv ▸ hadj, hu ▸ hv ▸ hch⟩,
              fun z hz => by simp at hz⟩
            have hb := γ.pos_bounds P hk hgeo
            have hne : i ≠ j := by
              intro heq; have hret := γ.return_pos_diff P hk hgeo heq
              have := x.isLt; dsimp [γ, Walk.length] at hret; omega
            have hxend : x.val = k - 1 := by have := x.isLt; dsimp [γ, Walk.length] at hb; omega
            have hy0 : y.val = 0 := by have := hexc0 j; dsimp [γ, Walk.length] at hb; omega
            have hfx : (⟨x.val, by rw [hlen_k]; exact x.isLt⟩ : Fin (P.packing.len i)) = ⟨k - 1, by rw [hlen_k]; omega⟩ := Fin.ext hxend
            have hfy : (⟨y.val, by rw [hlen_k]; exact y.isLt⟩ : Fin (P.packing.len j)) = ⟨0, P.packing.pos j⟩ := Fin.ext hy0
            rw [hfx] at hu; rw [hfy] at hv
            have hnotM : (i, j) ∉ F_miss := fun hm => (Finset.mem_filter.mp hm).2.2 (hu ▸ hv ▸ hadj)
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, j, hne, hnotM, hu, hv⟩))))
    · rintro (hch | ⟨i, hi, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩ | ⟨i, j, hne, hnotM, rfl, rfl⟩)
      · exact isChainArc_adj P hch
      · exact (Finset.mem_filter.mp hi).2
      · exact (Finset.mem_filter.mp hi).2
      · exact (Finset.mem_filter.mp hj).2
      · exact (Finset.mem_filter.mp hj).2
      · by_contra hnot; exact hnotM (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hnot⟩)
  rcases hcases with ⟨hA1_0, hB1_0, hsub⟩ | ⟨hk2_b, hA1_1, hB1_1, hA0_0, hB0_0, hc_0⟩
  · -- `(a1, b1) = (0, 0)`: `A1 = B1 = ∅`, `F_miss = F1 = (A0 × B0) \ diag`!
    left
    have hA1_e : A1 = ∅ := Finset.card_eq_zero.mp hA1_0
    have hB1_e : B1 = ∅ := Finset.card_eq_zero.mp hB1_0
    have hF_eq : F_miss = F1 := by
      have hsub1 : F1 ⊆ F_miss := fun x hx => hF_sub (by simp [hx])
      have hcard_eq : F_miss.card = F1.card := by
        have hF1le := Finset.card_le_card hsub1
        rcases hsub with ⟨ha1, hc1, _⟩ | ⟨hb1, hc1, _⟩ | ⟨ha2, hb2, hc2⟩
        · rw [ha1, one_mul] at hF1_card; omega
        · rw [hb1, mul_one] at hF1_card; omega
        · rw [ha2, hb2] at hF1_card; omega
      exact (Finset.eq_of_subset_of_card_le hsub1 (le_of_eq hcard_eq)).symm
    have hF_all : F_miss = F1 ∪ F2 ∪ F3 ∪ F4 ∪ F5 ∪ F6 := by
      rw [hF_eq]; ext x; simp [F2, F3, F4, F5, F6, hA1_e, hB1_e]
    have hG_adj := hG_adj_case2 hF_all
    rcases hsub with ⟨ha1, hc1, _⟩ | ⟨hb1, hc1, _⟩ | ⟨ha2, hb2, hc2⟩
    · exact case2_iso_B hk hr hcard P w hw_mem hr_eq hlen_k A0 A1 B0 B1 F_miss hA1_e hB1_e hF_eq ha1 hc1 hG_adj
    · exact case2_iso_B_rev hk hr hcard P w hw_mem hr_eq hlen_k A0 A1 B0 B1 F_miss hA1_e hB1_e hF_eq hb1 hc1 hG_adj
    · exact case2_iso_D hk hr hcard P w hw_mem hr_eq hlen_k A0 A1 B0 B1 F_miss hA1_e hB1_e hF_eq ha2 hb2 hc2 hG_adj
  · -- `(a1, b1) = (1, 1)` at `k = 2`: `A0 = B0 = ∅`, `A1 = {i1}`, `B1 = {i2}`, `F_miss = ∅` -> `G ≅ A_2r r`!
    right
    have hk2 : k = 2 := of_decide_eq_true hk2_b
    have hA0_e : A0 = ∅ := Finset.card_eq_zero.mp hA0_0
    have hB0_e : B0 = ∅ := Finset.card_eq_zero.mp hB0_0
    have hF_empty : F_miss = ∅ := Finset.card_eq_zero.mp (by omega)
    have hF_all : F_miss = F1 ∪ F2 ∪ F3 ∪ F4 ∪ F5 ∪ F6 := by
      rw [hF_empty]; ext x; simp [F1, F2, F3, F4, F5, F6, hA0_e, hB0_e, hk2]
    have hG_adj := hG_adj_case2 hF_all
    refine ⟨hk2, hk2, ?_⟩
    subst hk2
    exact case2_iso_A hr hcard P w hw_mem hr_eq hlen_k A0 A1 B0 B1 F_miss hA0_e hB0_e hF_empty
      hA1_1 hB1_1 (fun i hi => (hA1_B i hi).2) hG_adj

/-! ### Final Theorems `C4` and `C5` (Theorem 2 of `target.md`) -/

/-- Proof of Theorem 2 (`k ≥ 3`, `C4`: `classification_kr_plus_one_ge_three`). -/
theorem classification_kr_plus_one_ge_three {k r : ℕ}
    (hk : 3 ≤ k) (hn : thresholdN k ≤ k * r + 1) :
    Fintype.card (ExtremalIdx r) = 2 * r ∧
    (∀ idx : ExtremalIdx r,
      Fintype.card (Option (Fin r × Fin k)) = k * r + 1 ∧
      (extremalDigraph k r idx).edgeCount = targetSize (k * r + 1) k ∧
      (extremalDigraph k r idx).StronglyConnected ∧
      (extremalDigraph k r idx).IsKGeodetic k) ∧
    (∀ idx₁ idx₂ : ExtremalIdx r, idx₁ ≠ idx₂ →
      IsEmpty ((extremalDigraph k r idx₁).Iso (extremalDigraph k r idx₂))) ∧
    (Nonempty ((B_krt k r 0).Iso (B_krt k r 0).rev) ∧
      Nonempty ((B_krt k r (r - 1)).Iso (B_krt k r (r - 1)).rev) ∧
      Nonempty ((C_kr k r).Iso (C_kr k r).rev) ∧
      Nonempty ((D_kr k r).Iso (D_kr k r).rev)) ∧
    (∀ {V : Type} [Fintype V] (G : Digraph V),
      Fintype.card V = k * r + 1 → G.IsKGeodetic k → G.NoSourceNoSink →
      G.edgeCount = targetSize (k * r + 1) k →
      ∃! idx : ExtremalIdx r, Nonempty (G.Iso (extremalDigraph k r idx))) := by
  have hk2 : 2 ≤ k := by omega
  have hr4 : 4 ≤ r := by
    have hpow : 1 ≤ k ^ 22 := Nat.one_le_pow 22 k (by omega)
    have hN : thresholdN k = k * (100000 * k ^ 22) := by unfold thresholdN; ring
    rw [hN] at hn
    nlinarith
  refine ⟨card_extremalIdx (by omega), ?_, extremalDigraph_pairwise_noniso hk2 hr4,
    ⟨B_krt_zero_self_converse hk2 (by omega), B_krt_last_self_converse hk2 (by omega),
     C_kr_self_converse hk2 (by omega), D_kr_self_converse hk2 (by omega)⟩, ?_⟩
  · intro idx
    refine ⟨card_option_fin_prod r k, ?_, ?_, ?_⟩
    · rcases idx with (t | t) | b
      · exact B_krt_edgeCount hk2 (by omega) t.isLt
      · rw [extremalDigraph, edgeCount_rev]; exact B_krt_edgeCount hk2 (by omega) (by have := t.isLt; omega)
      · cases b
        · exact C_kr_edgeCount hk2 (by omega)
        · exact D_kr_edgeCount hk2 (by omega)
    · rcases idx with (t | t) | b
      · exact B_krt_stronglyConnected hk2 (by omega) t.isLt
      · exact (B_krt_stronglyConnected hk2 (by omega) (by have := t.isLt; omega)).rev
      · cases b
        · exact C_kr_stronglyConnected hk2 (by omega)
        · exact D_kr_stronglyConnected hk2 (by omega)
    · rcases idx with (t | t) | b
      · exact B_krt_isKGeodetic hk2 (by omega) t.isLt
      · exact (B_krt_isKGeodetic hk2 (by omega) (by have := t.isLt; omega)).rev
      · cases b
        · exact C_kr_isKGeodetic hk2 (by omega)
        · exact D_kr_isKGeodetic hk2 (by omega)
  · intro V _ G hcard hgeo hdeg hedge
    classical
    obtain ⟨E⟩ := extract_extremal_packing_data hk2 (hcard ▸ hn) hgeo hdeg (hcard ▸ hedge)
    have hsum1 : totalExcess E.packing + (remSet E.packing).card = 1 := by
      rw [totalExcess_add_remSet_card E.packing (by omega), hcard, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hex : ∃ idx : ExtremalIdx r, Nonempty (G.Iso (extremalDigraph k r idx)) := by
      by_cases hD : totalExcess E.packing = 1
      · exact classify_case1 hk2 hr4 hcard hgeo E hD (by omega)
      · rcases classify_case2 hk2 hr4 hcard hgeo hdeg hedge E (by omega) (by omega) with h | ⟨hk_eq, _⟩
        · exact h
        · omega
    obtain ⟨idx, hidx⟩ := hex
    refine ⟨idx, hidx, fun idx' hidx' => ?_⟩
    by_contra hne
    obtain ⟨φ⟩ := hidx; obtain ⟨ψ⟩ := hidx'
    exact (extremalDigraph_pairwise_noniso hk2 hr4 idx' idx hne).false (ψ.symm.trans φ)

/-- Proof of Theorem 2 (`k = 2`, `C5`: `classification_kr_plus_one_eq_two`). -/
theorem classification_kr_plus_one_eq_two {r : ℕ}
    (hn : thresholdN 2 ≤ 2 * r + 1) :
    Fintype.card (Option (ExtremalIdx r)) = 2 * r + 1 ∧
    (∀ idx : Option (ExtremalIdx r),
      Fintype.card (Option (Fin r × Fin 2)) = 2 * r + 1 ∧
      (extremalDigraph2 r idx).edgeCount = targetSize (2 * r + 1) 2 ∧
      (extremalDigraph2 r idx).StronglyConnected ∧
      (extremalDigraph2 r idx).IsKGeodetic 2) ∧
    (∀ idx₁ idx₂ : Option (ExtremalIdx r), idx₁ ≠ idx₂ →
      IsEmpty ((extremalDigraph2 r idx₁).Iso (extremalDigraph2 r idx₂))) ∧
    (Nonempty ((B_krt 2 r 0).Iso (B_krt 2 r 0).rev) ∧
      Nonempty ((B_krt 2 r (r - 1)).Iso (B_krt 2 r (r - 1)).rev) ∧
      Nonempty ((C_kr 2 r).Iso (C_kr 2 r).rev) ∧
      Nonempty ((D_kr 2 r).Iso (D_kr 2 r).rev) ∧
      Nonempty ((A_2r r).Iso (A_2r r).rev)) ∧
    (∀ {V : Type} [Fintype V] (G : Digraph V),
      Fintype.card V = 2 * r + 1 → G.IsKGeodetic 2 → G.NoSourceNoSink →
      G.edgeCount = targetSize (2 * r + 1) 2 →
      ∃! idx : Option (ExtremalIdx r), Nonempty (G.Iso (extremalDigraph2 r idx))) := by
  have hr4 : 4 ≤ r := by unfold thresholdN at hn; omega
  refine ⟨card_option_extremalIdx (by omega), ?_, extremalDigraph2_pairwise_noniso hr4,
    ⟨B_krt_zero_self_converse (by omega) (by omega), B_krt_last_self_converse (by omega) (by omega),
     C_kr_self_converse (by omega) (by omega), D_kr_self_converse (by omega) (by omega),
     A_2r_self_converse (by omega)⟩, ?_⟩
  · intro idx
    refine ⟨card_option_fin_prod r 2, ?_, ?_, ?_⟩
    · cases idx with
      | none => exact A_2r_edgeCount (by omega)
      | some idx' =>
          rcases idx' with (t | t) | b
          · exact B_krt_edgeCount (by omega) (by omega) t.isLt
          · rw [extremalDigraph2, extremalDigraph, edgeCount_rev]
            exact B_krt_edgeCount (by omega) (by omega) (by have := t.isLt; omega)
          · cases b
            · exact C_kr_edgeCount (by omega) (by omega)
            · exact D_kr_edgeCount (by omega) (by omega)
    · cases idx with
      | none => exact A_2r_stronglyConnected (by omega)
      | some idx' =>
          rcases idx' with (t | t) | b
          · exact B_krt_stronglyConnected (by omega) (by omega) t.isLt
          · exact (B_krt_stronglyConnected (by omega) (by omega) (by have := t.isLt; omega)).rev
          · cases b
            · exact C_kr_stronglyConnected (by omega) (by omega)
            · exact D_kr_stronglyConnected (by omega) (by omega)
    · cases idx with
      | none => exact A_2r_isKGeodetic (by omega)
      | some idx' =>
          rcases idx' with (t | t) | b
          · exact B_krt_isKGeodetic (by omega) (by omega) t.isLt
          · exact (B_krt_isKGeodetic (by omega) (by omega) (by have := t.isLt; omega)).rev
          · cases b
            · exact C_kr_isKGeodetic (by omega) (by omega)
            · exact D_kr_isKGeodetic (by omega) (by omega)
  · intro V _ G hcard hgeo hdeg hedge
    classical
    obtain ⟨E⟩ := extract_extremal_packing_data (by omega : 2 ≤ 2) (hcard ▸ hn) hgeo hdeg (hcard ▸ hedge)
    have hsum1 : totalExcess E.packing + (remSet E.packing).card = 1 := by
      rw [totalExcess_add_remSet_card E.packing (by omega), hcard, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hex : ∃ idx : Option (ExtremalIdx r), Nonempty (G.Iso (extremalDigraph2 r idx)) := by
      by_cases hD : totalExcess E.packing = 1
      · obtain ⟨idx', hidx'⟩ := classify_case1 (by omega) hr4 hcard hgeo E hD (by omega)
        exact ⟨some idx', hidx'⟩
      · rcases classify_case2 (by omega) hr4 hcard hgeo hdeg hedge E (by omega) (by omega) with ⟨idx', hidx'⟩ | ⟨_, h2, hiso⟩
        · exact ⟨some idx', hidx'⟩
        · exact ⟨none, by simpa [extremalDigraph2] using hiso⟩
    obtain ⟨idx, hidx⟩ := hex
    refine ⟨idx, hidx, fun idx' hidx' => ?_⟩
    by_contra hne
    obtain ⟨φ⟩ := hidx; obtain ⟨ψ⟩ := hidx'
    exact (extremalDigraph2_pairwise_noniso hr4 idx' idx hne).false (ψ.symm.trans φ)

end KGeodeticTuran
