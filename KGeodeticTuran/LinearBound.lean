/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import KGeodeticTuran.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Positivity

set_option autoImplicit false

@[expose] public section

namespace KGeodeticTuran

open Digraph

variable {V : Type}

/-! ### Step 2.2: Depth-`k` walk tree and Identity (1) -/

/-- Vertices reachable from `u` by a directed walk of exact length `t`. -/
noncomputable def walkLayer [Fintype V] (G : Digraph V) (u : V) (t : ℕ) : Finset V := by
  classical exact Finset.univ.filter fun w : V => ∃ p : G.Walk u w, p.length = t

lemma mem_walkLayer [Fintype V] (G : Digraph V) (u w : V) (t : ℕ) :
    w ∈ walkLayer G u t ↔ ∃ p : G.Walk u w, p.length = t := by
  classical simp [walkLayer]

lemma walkLayer_zero [Fintype V] (G : Digraph V) (u : V) :
    walkLayer G u 0 = {u} := by
  classical
  ext w
  simp only [mem_walkLayer, Finset.mem_singleton]
  constructor
  · rintro ⟨p, hp⟩
    cases p with
    | nil => rfl
    | cons _ _ => simp [Walk.length] at hp
  · rintro rfl; exact ⟨.nil, rfl⟩

lemma walkLayer_one [Fintype V] (G : Digraph V) (u : V) :
    walkLayer G u 1 = G.outN u := by
  classical
  ext w
  simp only [mem_walkLayer, mem_outN]
  constructor
  · rintro ⟨p, hp⟩
    cases p with
    | nil => simp [Walk.length] at hp
    | cons h q =>
        cases q with
        | nil => exact h
        | cons _ _ => simp [Walk.length] at hp
  · intro h; exact ⟨.single h, rfl⟩

lemma walkLayer_succ_eq_biUnion [Fintype V] [DecidableEq V] (G : Digraph V) (u : V) (t : ℕ) :
    walkLayer G u (t + 1) = (walkLayer G u t).biUnion (fun w => G.outN w) := by
  ext v
  simp only [mem_walkLayer, Finset.mem_biUnion, mem_outN]
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨w, q, hadj, _, hqlen⟩ := Walk.split_last p (by omega)
    exact ⟨w, ⟨q, by omega⟩, hadj⟩
  · rintro ⟨w, ⟨q, hq⟩, hadj⟩
    exact ⟨q.append (.single hadj), by rw [Walk.length_append, Walk.length_single, hq]⟩

lemma walkLayer_succ_card [Fintype V] {G : Digraph V} {k : ℕ}
    (hgeo : G.IsKGeodetic k) (u : V) {t : ℕ} (ht : t < k) :
    (walkLayer G u (t + 1)).card = ∑ w ∈ walkLayer G u t, G.outDeg w := by
  classical
  rw [walkLayer_succ_eq_biUnion, Finset.card_biUnion]
  · rfl
  · intro w₁ hw₁ w₂ hw₂ hne
    refine Finset.disjoint_left.mpr fun v hv₁ hv₂ => ?_
    obtain ⟨q₁, hq₁⟩ := (mem_walkLayer G u w₁ t).mp hw₁
    obtain ⟨q₂, hq₂⟩ := (mem_walkLayer G u w₂ t).mp hw₂
    have ha₁ : G.adj w₁ v := (mem_outN G w₁ v).mp hv₁
    have ha₂ : G.adj w₂ v := (mem_outN G w₂ v).mp hv₂
    have heq := hgeo u v (q₁.append (.single ha₁)) (q₂.append (.single ha₂))
      (by rw [Walk.length_append, Walk.length_single, hq₁]; omega)
      (by rw [Walk.length_append, Walk.length_single, hq₂]; omega)
    exact hne (Walk.append_single_inj q₁ ha₁ q₂ ha₂ heq)

lemma walkLayer_pairwiseDisjoint [Fintype V] {G : Digraph V} {k : ℕ}
    (hgeo : G.IsKGeodetic k) (u : V) :
    Set.PairwiseDisjoint (Finset.range (k + 1) : Set ℕ) (fun t => walkLayer G u t) := by
  intro t₁ ht₁ t₂ ht₂ hne
  simp only [Finset.mem_coe, Finset.mem_range] at ht₁ ht₂
  refine Finset.disjoint_left.mpr fun w hw₁ hw₂ => ?_
  obtain ⟨p₁, hp₁⟩ := (mem_walkLayer G u w t₁).mp hw₁
  obtain ⟨p₂, hp₂⟩ := (mem_walkLayer G u w t₂).mp hw₂
  have heq := hgeo u w p₁ p₂ (by omega) (by omega)
  have hlen := congrArg Walk.length heq
  omega

lemma walkLayer_card_mono [Fintype V] {G : Digraph V} {k : ℕ}
    (hgeo : G.IsKGeodetic k) (hout : ∀ w : V, ∃ z : V, G.adj w z) (u : V)
    {t : ℕ} (ht : t < k) :
    (walkLayer G u t).card ≤ (walkLayer G u (t + 1)).card := by
  rw [walkLayer_succ_card hgeo u ht]
  calc (walkLayer G u t).card = ∑ _w ∈ walkLayer G u t, 1 := by simp
    _ ≤ ∑ w ∈ walkLayer G u t, G.outDeg w := by
        refine Finset.sum_le_sum fun w _ => ?_
        obtain ⟨z, hz⟩ := hout w
        exact Finset.card_pos.mpr ⟨z, (mem_outN G w z).mpr hz⟩

lemma walkLayer_card_ge_outDeg [Fintype V] {G : Digraph V} {k : ℕ}
    (hgeo : G.IsKGeodetic k) (hout : ∀ w : V, ∃ z : V, G.adj w z) (u : V)
    {t : ℕ} (h1 : 1 ≤ t) (ht : t ≤ k) :
    G.outDeg u ≤ (walkLayer G u t).card := by
  induction t with
  | zero => omega
  | succ t ih =>
      by_cases ht0 : t = 0
      · subst ht0; rw [walkLayer_one]; rfl
      · exact le_trans (ih (by omega) (by omega)) (walkLayer_card_mono hgeo hout u (by omega))

/-- Double-sum identity: `∑_{s=1}^k ∑_{t=1}^{s-1} g(t) = ∑_{t=1}^{k-1} (k - t) * g(t)`. -/
private lemma sum_Ico_triangular (k : ℕ) (g : ℕ → ℕ) :
    ∑ s ∈ Finset.Ico 1 (k + 1), ∑ t ∈ Finset.Ico 1 s, g t =
    ∑ t ∈ Finset.Ico 1 k, (k - t) * g t := by
  induction k with
  | zero => simp
  | succ m ihm =>
      rw [Finset.sum_Ico_succ_top (by omega), ihm]
      by_cases hm0 : m = 0
      · subst hm0; simp
      · have hleft : (∑ t ∈ Finset.Ico 1 m, (m - t) * g t) + ∑ t ∈ Finset.Ico 1 (m + 1), g t =
            (∑ t ∈ Finset.Ico 1 m, ((m - t) * g t + g t)) + g m := by
          rw [Finset.sum_Ico_succ_top (by omega), ← add_assoc, ← Finset.sum_add_distrib]
        rw [hleft, Finset.sum_Ico_succ_top (by omega)]
        have hcongr : ∑ t ∈ Finset.Ico 1 m, ((m - t) * g t + g t) =
            ∑ t ∈ Finset.Ico 1 m, (m + 1 - t) * g t := by
          refine Finset.sum_congr rfl fun t ht => ?_
          simp only [Finset.mem_Ico] at ht
          have : m + 1 - t = (m - t) + 1 := by omega
          rw [this, add_mul, one_mul]
        rw [hcongr]
        have hm1 : m + 1 - m = 1 := by omega
        rw [hm1, one_mul]

/-- Identity (1) from Step 2.2:
    `1 + k * d⁺(u) + ∑_{t=1}^{k-1} (k - t) ∑_{w ∈ L_t(u)} (d⁺(w) - 1) ≤ n`. -/
lemma walkTree_identity_le [Fintype V] {G : Digraph V} {k : ℕ}
    (hgeo : G.IsKGeodetic k) (hout : ∀ w : V, ∃ z : V, G.adj w z) (u : V) :
    1 + k * G.outDeg u +
      ∑ t ∈ Finset.Ico 1 k, (k - t) * ∑ w ∈ walkLayer G u t, (G.outDeg w - 1) ≤
      Fintype.card V := by
  classical
  have hlayer_diff : ∀ t < k,
      (walkLayer G u (t + 1)).card = (walkLayer G u t).card +
        ∑ w ∈ walkLayer G u t, (G.outDeg w - 1) := by
    intro t ht
    rw [walkLayer_succ_card hgeo u ht]
    have h1 : ∀ w ∈ walkLayer G u t, 1 ≤ G.outDeg w := fun w _ => by
      obtain ⟨z, hz⟩ := hout w
      exact Finset.card_pos.mpr ⟨z, (mem_outN G w z).mpr hz⟩
    have hsum : ∑ w ∈ walkLayer G u t, G.outDeg w =
        ∑ w ∈ walkLayer G u t, (1 + (G.outDeg w - 1)) :=
      Finset.sum_congr rfl fun w hw => by have := h1 w hw; omega
    rw [hsum, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  have hlayer_formula : ∀ s, 1 ≤ s → s ≤ k →
      (walkLayer G u s).card = G.outDeg u +
        ∑ t ∈ Finset.Ico 1 s, ∑ w ∈ walkLayer G u t, (G.outDeg w - 1) := by
    intro s hs hsk
    induction s with
    | zero => omega
    | succ s ih =>
        by_cases hs0 : s = 0
        · subst hs0; simp [walkLayer_one, outDeg]
        · rw [hlayer_diff s (by omega), ih (by omega) (by omega),
            Finset.sum_Ico_succ_top (by omega)]
          omega
  have hsum_all : ∑ s ∈ Finset.range (k + 1), (walkLayer G u s).card =
      1 + k * G.outDeg u +
        ∑ t ∈ Finset.Ico 1 k, (k - t) * ∑ w ∈ walkLayer G u t, (G.outDeg w - 1) := by
    rw [Finset.sum_range_succ']
    have h0 : (walkLayer G u 0).card = 1 := by rw [walkLayer_zero, Finset.card_singleton]
    rw [h0]
    have hshift : ∑ s ∈ Finset.range k, (walkLayer G u (s + 1)).card =
        ∑ s ∈ Finset.Ico 1 (k + 1), (walkLayer G u s).card := by
      refine Finset.sum_bij (fun s _ => s + 1) ?_ ?_ ?_ ?_
      · intro s hs; simp only [Finset.mem_range] at hs; simp only [Finset.mem_Ico]; omega
      · intro a _ b _ h; omega
      · intro b hb; simp only [Finset.mem_Ico] at hb; exact ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    rw [hshift]
    have hsub : ∑ s ∈ Finset.Ico 1 (k + 1), (walkLayer G u s).card =
        ∑ s ∈ Finset.Ico 1 (k + 1),
          (G.outDeg u + ∑ t ∈ Finset.Ico 1 s, ∑ w ∈ walkLayer G u t, (G.outDeg w - 1)) :=
      Finset.sum_congr rfl fun s hs => by
        simp only [Finset.mem_Ico] at hs
        exact hlayer_formula s hs.1 (by omega)
    rw [hsub, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
    have hksub : k + 1 - 1 = k := by omega
    rw [hksub, sum_Ico_triangular]
    omega
  rw [← hsum_all, ← Finset.card_biUnion (walkLayer_pairwiseDisjoint hgeo u)]
  exact Finset.card_le_univ _

/-! ### Step 2.3: High-out-degree set `V₀`, distance coloring, and Claim 2.1 -/

/-- High-out-degree vertex set `V₀ = {v : d⁺(v) ≥ √n}`. -/
noncomputable def highOutSet [Fintype V] (G : Digraph V) : Finset V := by
  classical exact Finset.univ.filter fun v : V => Real.sqrt (Fintype.card V : ℝ) ≤ (G.outDeg v : ℝ)

/-- Distance coloring `c(v) = min(k - 1, dist(v, S))`, used with `S = highOutSet G` in the main bound. -/
noncomputable def distColor [Fintype V] (G : Digraph V) (k : ℕ) (S : Finset V) (v : V) : ℕ := by
  classical
  exact if h : ∃ d < k - 1, ∃ w ∈ S, ∃ p : G.Walk v w, p.length ≤ d
    then Nat.find h
    else k - 1

lemma distColor_le [Fintype V] (G : Digraph V) (k : ℕ) (S : Finset V) (v : V) :
    distColor G k S v ≤ k - 1 := by
  classical
  unfold distColor
  split_ifs with h
  · exact le_of_lt (Nat.find_spec h).1
  · exact le_rfl

lemma distColor_eq_zero_iff [Fintype V] (G : Digraph V) {k : ℕ} (hk : 2 ≤ k)
    (S : Finset V) (v : V) :
    distColor G k S v = 0 ↔ v ∈ S := by
  classical
  unfold distColor
  split_ifs with h
  · constructor
    · intro h0
      have hspec := (Nat.find_spec h).2
      rw [h0] at hspec
      rcases hspec with ⟨w, hw, p, hp⟩
      cases p with
      | nil => exact hw
      | cons _ _ => simp [Walk.length] at hp
    · intro hv
      refine Nat.eq_zero_of_le_zero (Nat.find_min' h ⟨by omega, v, hv, .nil, le_rfl⟩)
  · constructor
    · intro h0; omega
    · intro hv
      exact absurd ⟨0, by omega, v, hv, .nil, le_rfl⟩ h

lemma distColor_adj_le [Fintype V] (G : Digraph V) (k : ℕ) (S : Finset V)
    {u v : V} (hadj : G.adj u v) :
    distColor G k S u ≤ distColor G k S v + 1 := by
  classical
  by_cases hlt : distColor G k S v + 1 < k - 1
  · have hv_lt : distColor G k S v < k - 1 := by omega
    have hv_ex : ∃ d < k - 1, ∃ w ∈ S, ∃ p : G.Walk v w, p.length ≤ d := by
      by_contra hnot
      have : distColor G k S v = k - 1 := by unfold distColor; simp [hnot]
      omega
    have hspec := (Nat.find_spec hv_ex).2
    have hv_eq : distColor G k S v = Nat.find hv_ex := by unfold distColor; simp [hv_ex]
    have hv_find_lt : Nat.find hv_ex + 1 < k - 1 := by omega
    rcases hspec with ⟨w, hw, p, hp⟩
    have hu_ex : ∃ d < k - 1, ∃ w ∈ S, ∃ p : G.Walk u w, p.length ≤ d :=
      ⟨Nat.find hv_ex + 1, hv_find_lt, w, hw, .cons hadj p, Nat.add_le_add_right hp 1⟩
    have hu_le : Nat.find hu_ex ≤ Nat.find hv_ex + 1 :=
      Nat.find_min' hu_ex ⟨hv_find_lt, w, hw, .cons hadj p, Nat.add_le_add_right hp 1⟩
    have hu_eq : distColor G k S u = Nat.find hu_ex := by unfold distColor; simp [hu_ex]
    omega
  · have := distColor_le G k S u; omega

lemma distColor_walk_le [Fintype V] (G : Digraph V) (k : ℕ) (S : Finset V)
    {u v : V} (p : G.Walk u v) :
    distColor G k S u ≤ distColor G k S v + p.length := by
  induction p with
  | nil => simp [Walk.length]
  | cons hadj q ih =>
      have := distColor_adj_le G k S hadj
      simp [Walk.length]; omega

lemma distColor_exists_shortest_walk [Fintype V] (G : Digraph V) (k : ℕ) (S : Finset V)
    {v : V} (hlt : distColor G k S v < k - 1) :
    ∃ w ∈ S, ∃ p : G.Walk v w, p.length = distColor G k S v := by
  classical
  have hv_ex : ∃ d < k - 1, ∃ w ∈ S, ∃ p : G.Walk v w, p.length ≤ d := by
    by_contra hnot
    have : distColor G k S v = k - 1 := by unfold distColor; simp [hnot]
    omega
  have hv_eq : distColor G k S v = Nat.find hv_ex := by unfold distColor; simp [hv_ex]
  rcases (Nat.find_spec hv_ex).2 with ⟨w, hw, p, hp⟩
  refine ⟨w, hw, p, le_antisymm (hv_eq ▸ hp) ?_⟩
  by_contra hlt'
  push Not at hlt'
  have hmin := Nat.find_min' hv_ex ⟨by omega, w, hw, p, le_rfl⟩
  omega

/-- Color class `V_c = {v : distColor v = c}`. -/
noncomputable def colorClass [Fintype V] (G : Digraph V) (k : ℕ) (S : Finset V) (c : ℕ) : Finset V := by
  classical exact Finset.univ.filter fun v : V => distColor G k S v = c

/-- Heavy jump arcs `H_arcs = {(u, v) ∈ E : c(u) = 0 ∧ c(v) = k - 1}`. -/
noncomputable def heavyArcs [Fintype V] (G : Digraph V) (k : ℕ) (S : Finset V) : Finset (V × V) := by
  classical
  exact Finset.univ.filter fun p : V × V =>
    G.adj p.1 p.2 ∧ distColor G k S p.1 = 0 ∧ distColor G k S p.2 = k - 1

/-- Claim 2.1 (part 1): any walk of length `≤ k` contains at most one arc of `heavyArcs`. -/
lemma walk_at_most_one_heavyArc [Fintype V] (G : Digraph V) (k : ℕ) (S : Finset V)
    {x y : V} {u₁ v₁ u₂ v₂ : V}
    (p₁ : G.Walk x u₁) (h₁ : (u₁, v₁) ∈ heavyArcs G k S)
    (q : G.Walk v₁ u₂) (h₂ : (u₂, v₂) ∈ heavyArcs G k S)
    (p₂ : G.Walk v₂ y)
    (hlen : p₁.length + 1 + q.length + 1 + p₂.length ≤ k) : False := by
  classical
  simp only [heavyArcs, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
  have hdist := distColor_walk_le G k S q
  rw [h₁.2.2, h₂.2.1] at hdist
  omega

/-- Unique heavy-arc split of a walk of length `≤ k`, proved cleanly via pattern matching
    without dependent-elimination issues! -/
lemma unique_heavyArc_split [Fintype V] (G : Digraph V) (k : ℕ) (S : Finset V) :
    ∀ {a b : V} {x₁ y₁ x₂ y₂ : V}
      (p₁ : G.Walk a x₁) (e₁ : G.adj x₁ y₁) (q₁ : G.Walk y₁ b)
      (p₂ : G.Walk a x₂) (e₂ : G.adj x₂ y₂) (q₂ : G.Walk y₂ b),
      (x₁, y₁) ∈ heavyArcs G k S → (x₂, y₂) ∈ heavyArcs G k S →
      p₁.append (.cons e₁ q₁) = p₂.append (.cons e₂ q₂) →
      p₁.length + 1 + q₁.length ≤ k →
      p₁.length = p₂.length ∧ q₁.length = q₂.length ∧ x₁ = x₂ ∧ y₁ = y₂ := by
  intro a b x₁ y₁ x₂ y₂ p₁ e₁ q₁ p₂ e₂ q₂ hH₁ hH₂ hEq hL
  have htot := congrArg Walk.length hEq
  simp only [Walk.length_append, Walk.length] at htot
  suffices h3 : p₁.length = p₂.length ∧ x₁ = x₂ ∧ y₁ = y₂ by
    exact ⟨h3.1, by omega, h3.2.1, h3.2.2⟩
  have hrec : ∀ {a b x₁ y₁ x₂ y₂ : V}
      (p₁ : G.Walk a x₁) (e₁ : G.adj x₁ y₁) (q₁ : G.Walk y₁ b)
      (p₂ : G.Walk a x₂) (e₂ : G.adj x₂ y₂) (q₂ : G.Walk y₂ b),
      (x₁, y₁) ∈ heavyArcs G k S → (x₂, y₂) ∈ heavyArcs G k S →
      (p₁.append (.cons e₁ q₁)).support = (p₂.append (.cons e₂ q₂)).support →
      p₁.length + 1 + q₁.length ≤ k →
      p₁.length = p₂.length ∧ x₁ = x₂ ∧ y₁ = y₂ := by
    intro a b x₁ y₁ x₂ y₂ p₁
    induction p₁ with
    | nil =>
        intro e₁ q₁ p₂ e₂ q₂ hH₁ hH₂ hSup hL'
        cases p₂ with
        | nil =>
            simp only [Walk.append, Walk.support, List.cons.injEq] at hSup
            have hy : y₁ = y₂ := Option.some.inj (by rw [← q₁.head_support, hSup.2, q₂.head_support])
            exact ⟨rfl, rfl, hy⟩
        | cons e' r₂ =>
            rename_i v'
            exfalso
            have htot' := congrArg List.length hSup
            simp only [Walk.length_support, Walk.length_append, Walk.length] at htot' hL'
            simp only [Walk.append, Walk.support, List.cons.injEq] at hSup
            have hv' : y₁ = v' := Option.some.inj (by
              rw [← q₁.head_support, hSup.2, (r₂.append (.cons e₂ q₂)).head_support])
            have hr2len : (hv' ▸ r₂ : G.Walk y₁ x₂).length = r₂.length := by cases hv'; rfl
            exact walk_at_most_one_heavyArc G k S .nil hH₁ (hv' ▸ r₂) hH₂ q₂
              (by rw [hr2len]; simp [Walk.length]; omega)
    | cons e' r₁ ih =>
        rename_i a₁ v₁ x₁'
        intro e₁ q₁ p₂ e₂ q₂ hH₁ hH₂ hSup hL'
        cases p₂ with
        | nil =>
            exfalso
            have htot' := congrArg List.length hSup
            simp only [Walk.length_support, Walk.length_append, Walk.length] at htot' hL'
            simp only [Walk.append, Walk.support, List.cons.injEq] at hSup
            have hv1 : v₁ = y₂ := Option.some.inj (by
              rw [← (r₁.append (.cons e₁ q₁)).head_support, hSup.2, q₂.head_support])
            have hr1len : (hv1.symm ▸ r₁ : G.Walk y₂ x₁').length = r₁.length := by cases hv1; rfl
            exact walk_at_most_one_heavyArc G k S .nil hH₂ (hv1.symm ▸ r₁) hH₁ q₁
              (by rw [hr1len]; simp [Walk.length]; omega)
        | cons e'' r₂ =>
            rename_i v₂
            simp only [Walk.append, Walk.support, List.cons.injEq] at hSup
            have hv : v₁ = v₂ := Option.some.inj (by
              rw [← (r₁.append (.cons e₁ q₁)).head_support, hSup.2, (r₂.append (.cons e₂ q₂)).head_support])
            subst hv
            obtain ⟨hl, hx', hy'⟩ := ih e₁ q₁ r₂ e₂ q₂ hH₁ hH₂ hSup.2 (by simp [Walk.length] at hL'; omega)
            exact ⟨by simp [Walk.length, hl], hx', hy'⟩
  exact hrec p₁ e₁ q₁ p₂ e₂ q₂ hH₁ hH₂ (congrArg Walk.support hEq) hL

/-- Helper: cardinality of `{(i, j) | i + j ≤ k - 2}` equals `k * (k - 1) / 2`. -/
lemma pair_sum_le_card (k : ℕ) (hk : 2 ≤ k) :
    ((Finset.range k ×ˢ Finset.range k).filter fun ij : ℕ × ℕ => ij.1 + ij.2 ≤ k - 2).card =
    k * (k - 1) / 2 := by
  have haux : ∀ m : ℕ,
      ((Finset.range (m + 2) ×ˢ Finset.range (m + 2)).filter fun ij : ℕ × ℕ => ij.1 + ij.2 ≤ m).card =
      (m + 2) * (m + 1) / 2 := by
    intro m
    induction m with
    | zero => decide
    | succ m ih =>
        have hsub :
            ((Finset.range (m + 3) ×ˢ Finset.range (m + 3)).filter fun ij : ℕ × ℕ => ij.1 + ij.2 ≤ m + 1) =
            ((Finset.range (m + 2) ×ˢ Finset.range (m + 2)).filter fun ij : ℕ × ℕ => ij.1 + ij.2 ≤ m) ∪
            ((Finset.range (m + 2)).image fun i => (i, m + 1 - i)) := by
          ext ⟨i, j⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_union,
            Finset.mem_image, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨hi, hj⟩, hle⟩
            by_cases heq : i + j = m + 1
            · right; exact ⟨i, by omega, rfl, by omega⟩
            · left; exact ⟨⟨by omega, by omega⟩, by omega⟩
          · rintro (⟨⟨hi, hj⟩, hle⟩ | ⟨a, ha, rfl, rfl⟩) <;> exact ⟨⟨by omega, by omega⟩, by omega⟩
        have hdisj : Disjoint
            ((Finset.range (m + 2) ×ˢ Finset.range (m + 2)).filter fun ij : ℕ × ℕ => ij.1 + ij.2 ≤ m)
            ((Finset.range (m + 2)).image fun i => (i, m + 1 - i)) := by
          refine Finset.disjoint_left.mpr fun ⟨i, j⟩ h1 h2 => ?_
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h1
          simp only [Finset.mem_image, Finset.mem_range, Prod.mk.injEq] at h2
          rcases h2 with ⟨a, ha, rfl, rfl⟩; omega
        change ((Finset.range (m + 3) ×ˢ Finset.range (m + 3)).filter fun ij : ℕ × ℕ => ij.1 + ij.2 ≤ m + 1).card =
          (m + 3) * (m + 2) / 2
        rw [hsub, Finset.card_union_of_disjoint hdisj, ih,
          Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h), Finset.card_range]
        have h1 : (m + 3) * (m + 2) = (m + 2) * (m + 1) + 2 * (m + 2) := by ring
        rw [h1, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
  have := haux (k - 2)
  have hk1 : k - 2 + 2 = k := by omega
  have hk2 : k - 2 + 1 = k - 1 := by omega
  rw [hk1, hk2] at this
  exact this

/-- Claim 2.1 (injective counting of strictly color-increasing pairs):
    `k * (k - 1) / 2 * |H_arcs| ≤ ∑_{0 ≤ c < d < k} n_c * n_d`. -/
lemma heavyArcs_pair_count_le [Fintype V] {G : Digraph V} {k : ℕ}
    (hk : 2 ≤ k) (hgeo : G.IsKGeodetic k) (hdeg : G.NoSourceNoSink) (S : Finset V) :
    (k * (k - 1) / 2) * (heavyArcs G k S).card ≤
      (Finset.univ.filter fun p : V × V => distColor G k S p.1 < distColor G k S p.2).card := by
  classical
  have hbwd : ∀ (u : V) (i : ℕ), ∃ x : V, ∃ p : G.Walk x u, p.length = i := by
    intro u i
    obtain ⟨x, p, hp⟩ := exists_walk_of_length (G := G.rev) hdeg.2 u i
    exact ⟨x, p.reverse, (Walk.length_reverse (G := G.rev) p).trans hp⟩
  have hfwd : ∀ (v : V) (j : ℕ), ∃ y : V, ∃ q : G.Walk v y, q.length = j :=
    fun v j => exists_walk_of_length hdeg.1 v j
  choose bStart bWalk bLen using hbwd
  choose fEnd fWalk fLen using hfwd
  let idxSet : Finset (ℕ × ℕ) :=
    (Finset.range k ×ˢ Finset.range k).filter fun ij => ij.1 + ij.2 ≤ k - 2
  rw [← pair_sum_le_card k hk, ← Finset.card_product]
  have hpair_inj : ∀ {u₁ v₁ u₂ v₂ x₁ y₁ x₂ y₂ : V} (i₁ j₁ i₂ j₂ : ℕ),
      (u₁, v₁) ∈ heavyArcs G k S → (u₂, v₂) ∈ heavyArcs G k S →
      (p₁ : G.Walk x₁ u₁) → (q₁ : G.Walk v₁ y₁) →
      (p₂ : G.Walk x₂ u₂) → (q₂ : G.Walk v₂ y₂) →
      p₁.length = i₁ → q₁.length = j₁ → p₂.length = i₂ → q₂.length = j₂ →
      i₁ + j₁ ≤ k - 2 → i₂ + j₂ ≤ k - 2 → x₁ = x₂ → y₁ = y₂ →
      i₁ = i₂ ∧ j₁ = j₂ ∧ u₁ = u₂ ∧ v₁ = v₂ := by
    intro u₁ v₁ u₂ v₂ x₁ y₁ x₂ y₂ i₁ j₁ i₂ j₂ he1 he2 p₁ q₁ p₂ q₂ hp1 hq1 hp2 hq2 hl1 hl2 hx hy
    subst hx; subst hy
    have ha1 : G.adj u₁ v₁ := (Finset.mem_filter.mp he1).2.1
    have ha2 : G.adj u₂ v₂ := (Finset.mem_filter.mp he2).2.1
    have hweq := hgeo x₁ y₁ (p₁.append (.cons ha1 q₁)) (p₂.append (.cons ha2 q₂))
      (by rw [Walk.length_append, Walk.length, hp1, hq1]; omega)
      (by rw [Walk.length_append, Walk.length, hp2, hq2]; omega)
    obtain ⟨hpi, hqj, hu, hv⟩ := unique_heavyArc_split G k S p₁ ha1 q₁ p₂ ha2 q₂ he1 he2 hweq
      (by rw [hp1, hq1]; omega)
    exact ⟨by omega, by omega, hu, hv⟩
  refine Finset.card_le_card_of_injOn
    (fun z : (ℕ × ℕ) × (V × V) => (bStart z.2.1 z.1.1, fEnd z.2.2 z.1.2)) ?_ ?_
  · rintro ⟨⟨i, j⟩, ⟨u, v⟩⟩ hz
    simp only [Finset.mem_coe, Finset.mem_product, heavyArcs, Finset.mem_filter,
      Finset.mem_range, Finset.mem_univ, true_and] at hz ⊢
    have hcu : distColor G k S (bStart u i) ≤ i := by
      have := distColor_walk_le G k S (bWalk u i); rw [hz.2.2.1, bLen] at this; omega
    have hcv : k - 1 ≤ distColor G k S (fEnd v j) + j := by
      have := distColor_walk_le G k S (fWalk v j); rw [hz.2.2.2, fLen] at this; exact this
    omega
  · rintro ⟨⟨i₁, j₁⟩, ⟨u₁, v₁⟩⟩ hz₁ ⟨⟨i₂, j₂⟩, ⟨u₂, v₂⟩⟩ hz₂ heq
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter,
      Finset.mem_range] at hz₁ hz₂
    rcases Prod.mk.inj heq with ⟨hx, hy⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hpair_inj i₁ j₁ i₂ j₂ hz₁.2 hz₂.2
      (bWalk u₁ i₁) (fWalk v₁ j₁) (bWalk u₂ i₂) (fWalk v₂ j₂)
      (bLen u₁ i₁) (fLen v₁ j₁) (bLen u₂ i₂) (fLen v₂ j₂) hz₁.1.2 hz₂.1.2 hx hy
    rfl

/-- Partition identity for color classes: `2 * incPairs + ∑ n_c² = n²` and `∑ n_c = n`. -/
lemma colorClass_sum_and_pairs [Fintype V] (G : Digraph V) {k : ℕ} (hk : 2 ≤ k) (S : Finset V) :
    (∑ c ∈ Finset.range k, (colorClass G k S c).card) = Fintype.card V ∧
    2 * (Finset.univ.filter fun p : V × V => distColor G k S p.1 < distColor G k S p.2).card +
      ∑ c ∈ Finset.range k, (colorClass G k S c).card ^ 2 = (Fintype.card V) ^ 2 := by
  classical
  have hsum_nc : (∑ c ∈ Finset.range k, (colorClass G k S c).card) = Fintype.card V := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_range, colorClass, Finset.mem_filter,
        Finset.mem_univ, true_and, iff_true]
      exact ⟨distColor G k S v, Nat.lt_of_le_of_lt (distColor_le G k S v) (by omega), rfl⟩
    · intro c₁ _ c₂ _ hne
      refine Finset.disjoint_left.mpr fun v h1 h2 => ?_
      simp only [colorClass, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.symm.trans h2)
  refine ⟨hsum_nc, ?_⟩
  have heq_card : (Finset.univ.filter fun p : V × V => distColor G k S p.1 = distColor G k S p.2).card =
      ∑ c ∈ Finset.range k, (colorClass G k S c).card ^ 2 := by
    have hbi : (Finset.univ.filter fun p : V × V => distColor G k S p.1 = distColor G k S p.2) =
        (Finset.range k).biUnion (fun c => colorClass G k S c ×ˢ colorClass G k S c) := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_product, colorClass]
      constructor
      · intro heq
        exact ⟨distColor G k S u, Nat.lt_of_le_of_lt (distColor_le G k S u) (by omega), rfl, heq.symm⟩
      · rintro ⟨c, _, hu, hv⟩; exact hu.trans hv.symm
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun c _ => by rw [Finset.card_product, sq]
    · intro c₁ _ c₂ _ hne
      refine Finset.disjoint_left.mpr fun ⟨u, _⟩ h1 h2 => ?_
      simp only [Finset.mem_product, colorClass, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.1.symm.trans h2.1)
  have hgt_card : (Finset.univ.filter fun p : V × V => distColor G k S p.2 < distColor G k S p.1).card =
      (Finset.univ.filter fun p : V × V => distColor G k S p.1 < distColor G k S p.2).card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) (fun _ hp => by simpa using hp)
      (fun _ _ _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun p hp => ⟨(p.2, p.1), by simpa using hp, rfl⟩)
  have hpart : (Finset.univ : Finset (V × V)).card =
      (Finset.univ.filter fun p : V × V => distColor G k S p.1 < distColor G k S p.2).card +
      (Finset.univ.filter fun p : V × V => distColor G k S p.2 < distColor G k S p.1).card +
      (Finset.univ.filter fun p : V × V => distColor G k S p.1 = distColor G k S p.2).card := by
    have hunion : (Finset.univ : Finset (V × V)) =
        ((Finset.univ.filter fun p : V × V => distColor G k S p.1 < distColor G k S p.2) ∪
         (Finset.univ.filter fun p : V × V => distColor G k S p.2 < distColor G k S p.1)) ∪
         (Finset.univ.filter fun p : V × V => distColor G k S p.1 = distColor G k S p.2) := by
      ext ⟨u, v⟩
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      omega
    have hdisj1 : Disjoint
        (Finset.univ.filter fun p : V × V => distColor G k S p.1 < distColor G k S p.2)
        (Finset.univ.filter fun p : V × V => distColor G k S p.2 < distColor G k S p.1) := by
      refine Finset.disjoint_left.mpr fun p h1 h2 => ?_
      have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2; omega
    have hdisj2 : Disjoint
        ((Finset.univ.filter fun p : V × V => distColor G k S p.1 < distColor G k S p.2) ∪
         (Finset.univ.filter fun p : V × V => distColor G k S p.2 < distColor G k S p.1))
        (Finset.univ.filter fun p : V × V => distColor G k S p.1 = distColor G k S p.2) := by
      refine Finset.disjoint_left.mpr fun p h1 h2 => ?_
      have b := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with h1' | h1'
      · have a := (Finset.mem_filter.mp h1').2; omega
      · have a := (Finset.mem_filter.mp h1').2; omega
    have hcard := congrArg Finset.card hunion
    rw [hcard, Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1]
  rw [Finset.card_univ, Fintype.card_prod, ← sq, heq_card, hgt_card] at hpart
  omega

/-- Claim 2.1 (variance bound (2) in `ℝ`):
    `∑_{c=0}^{k-1} (n_c - R)^2 ≤ k * (k - 1) * E` where `R = n / k` and `E = R^2 - h`. -/
lemma color_variance_bound [Fintype V] {G : Digraph V} {k : ℕ}
    (hk : 2 ≤ k) (hgeo : G.IsKGeodetic k) (hdeg : G.NoSourceNoSink) (S : Finset V) :
    let n : ℝ := (Fintype.card V : ℝ)
    let R : ℝ := n / (k : ℝ)
    let h : ℝ := ((heavyArcs G k S).card : ℝ)
    let E : ℝ := R ^ 2 - h
    (∑ c ∈ Finset.range k, ((colorClass G k S c).card - R) ^ 2) ≤
      (k : ℝ) * ((k : ℝ) - 1) * E := by
  classical
  intro n R h E
  have hpair := heavyArcs_pair_count_le hk hgeo hdeg S
  obtain ⟨hsum_nc, hdouble⟩ := colorClass_sum_and_pairs G hk S
  have h2div : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have : (m + m) * (m + m - 1) = 2 * (m * (m + m - 1)) := by ring
      rw [this, Nat.mul_div_right _ (by decide)]
    · have : (2 * m + 1) * (2 * m + 1 - 1) = 2 * ((2 * m + 1) * m) := by
        have h1 : 2 * m + 1 - 1 = 2 * m := by omega
        rw [h1]; ring
      rw [this, Nat.mul_div_right _ (by decide)]
  have hnat : k * (k - 1) * (heavyArcs G k S).card +
      ∑ c ∈ Finset.range k, (colorClass G k S c).card ^ 2 ≤ (Fintype.card V) ^ 2 := by
    have h2p : k * (k - 1) * (heavyArcs G k S).card ≤
        2 * (Finset.univ.filter fun p : V × V => distColor G k S p.1 < distColor G k S p.2).card := by
      calc k * (k - 1) * (heavyArcs G k S).card
          = 2 * ((k * (k - 1) / 2) * (heavyArcs G k S).card) := by rw [← mul_assoc, h2div]
        _ ≤ _ := Nat.mul_le_mul_left 2 hpair
    omega
  have hreal : (k : ℝ) * ((k : ℝ) - 1) * h +
      ∑ c ∈ Finset.range k, ((colorClass G k S c).card : ℝ) ^ 2 ≤ n ^ 2 := by
    have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hcast : ((k * (k - 1) * (heavyArcs G k S).card +
        ∑ c ∈ Finset.range k, (colorClass G k S c).card ^ 2 : ℕ) : ℝ) ≤
        ((Fintype.card V ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    push_cast [hk1] at hcast
    exact hcast
  have hsum_real : (∑ c ∈ Finset.range k, ((colorClass G k S c).card : ℝ)) = n := by
    dsimp [n]; exact_mod_cast hsum_nc
  have hk_ne : (k : ℝ) ≠ 0 := by positivity
  have hvar : ∑ c ∈ Finset.range k, (((colorClass G k S c).card : ℝ) - R) ^ 2 =
      (∑ c ∈ Finset.range k, ((colorClass G k S c).card : ℝ) ^ 2) - n ^ 2 / (k : ℝ) := by
    have hexp : ∑ c ∈ Finset.range k, (((colorClass G k S c).card : ℝ) - R) ^ 2 =
        (∑ c ∈ Finset.range k, ((colorClass G k S c).card : ℝ) ^ 2) -
        2 * R * (∑ c ∈ Finset.range k, ((colorClass G k S c).card : ℝ)) +
        (k : ℝ) * R ^ 2 := by
      have : ∀ c : ℕ, (((colorClass G k S c).card : ℝ) - R) ^ 2 =
          ((colorClass G k S c).card : ℝ) ^ 2 + (-2 * R * ((colorClass G k S c).card : ℝ) + R ^ 2) :=
        fun _ => by ring
      simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
      ring
    rw [hexp, hsum_real]
    dsimp [R]; field_simp; ring
  rw [hvar]
  have hE : (k : ℝ) * ((k : ℝ) - 1) * E = n ^ 2 - n ^ 2 / (k : ℝ) - (k : ℝ) * ((k : ℝ) - 1) * h := by
    dsimp [E, R]; field_simp
  linarith

/-! ### Steps 2.4 & 2.5: Master inequality (6) and Theorem 1(1) (`C1`) -/

/-- Master inequality (6) when `V₀ ≠ ∅` and `n ≥ 4 k^2`:
    `m ≤ R^2 - E / 2 + 2 n + K √(n E)` where `K = (k - 1) + (k + 1) √(k(k - 1))`. -/
lemma edgeCount_master_ineq [Fintype V] {G : Digraph V} {k : ℕ}
    (hk : 2 ≤ k) (hn4 : 4 * k ^ 2 ≤ Fintype.card V)
    (hgeo : G.IsKGeodetic k) (hdeg : G.NoSourceNoSink)
    (hV0 : (highOutSet G).Nonempty) :
    let n : ℝ := (Fintype.card V : ℝ)
    let R : ℝ := n / (k : ℝ)
    let h : ℝ := ((heavyArcs G k (highOutSet G)).card : ℝ)
    let E : ℝ := R ^ 2 - h
    let C : ℝ := Real.sqrt ((k : ℝ) * ((k : ℝ) - 1))
    let K : ℝ := ((k : ℝ) - 1) + ((k : ℝ) + 1) * C
    0 ≤ E ∧ (G.edgeCount : ℝ) ≤ R ^ 2 - E / 2 + 2 * n + K * Real.sqrt (n * E) := by
  classical
  intro n R h E C K
  let V0 := highOutSet G
  let D : ℝ := Real.sqrt n
  have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < n := by
    have h16 : 16 ≤ Fintype.card V := by nlinarith
    dsimp [n]; exact_mod_cast (by omega : 0 < Fintype.card V)
  have hD_ge : 2 * (k : ℝ) ≤ D := by
    have h4 : (2 * (k : ℝ)) ^ 2 ≤ n := by
      have hcast : ((4 * k ^ 2 : ℕ) : ℝ) ≤ n := Nat.cast_le.mpr hn4
      push_cast at hcast; linarith
    calc 2 * (k : ℝ) = Real.sqrt ((2 * (k : ℝ)) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt n := Real.sqrt_le_sqrt h4
  have hD_pos : 0 < D := by linarith
  have hC_nonneg : 0 ≤ C := Real.sqrt_nonneg _
  have hC_sq : C ^ 2 = (k : ℝ) * ((k : ℝ) - 1) := by
    dsimp [C]; exact Real.sq_sqrt (by nlinarith)
  have hvar := color_variance_bound hk hgeo hdeg V0
  have hvar_nonneg : 0 ≤ ∑ c ∈ Finset.range k, (((colorClass G k V0 c).card : ℝ) - R) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hkk1_pos : (0 : ℝ) < (k : ℝ) * ((k : ℝ) - 1) := by nlinarith
  have hE_nonneg : 0 ≤ E := by dsimp only at hvar; nlinarith
  have hnc_dev : ∀ c < k, |((colorClass G k V0 c).card : ℝ) - R| ≤ C * Real.sqrt E := by
    intro c hc
    have hterm : (((colorClass G k V0 c).card : ℝ) - R) ^ 2 ≤
        ∑ d ∈ Finset.range k, (((colorClass G k V0 d).card : ℝ) - R) ^ 2 :=
      Finset.single_le_sum (f := fun d => (((colorClass G k V0 d).card : ℝ) - R) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr hc)
    have hsq : (((colorClass G k V0 c).card : ℝ) - R) ^ 2 ≤ (C * Real.sqrt E) ^ 2 := by
      rw [mul_pow, hC_sq, Real.sq_sqrt hE_nonneg]; exact le_trans hterm hvar
    have := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq (mul_nonneg hC_nonneg (Real.sqrt_nonneg _))] at this
    exact this
  have hV_nonempty : (Finset.univ : Finset V).Nonempty := hV0.mono (Finset.subset_univ _)
  obtain ⟨uStar, _, huStar_max⟩ := Finset.exists_max_image Finset.univ (fun u => G.outDeg u) hV_nonempty
  let Δ : ℝ := (G.outDeg uStar : ℝ)
  have hΔ_le_R : Δ ≤ R := by
    have h1 := one_add_mul_outDeg_le hgeo hdeg.1 uStar
    have h1r : 1 + (k : ℝ) * Δ ≤ n := by dsimp [Δ, n]; exact_mod_cast h1
    dsimp [R]; rw [le_div_iff₀ hk_pos]; linarith
  have hV0_eq_c0 : V0 = colorClass G k V0 0 := by
    ext v; simp [colorClass, distColor_eq_zero_iff G hk V0 v]
  let a : ℝ := (V0.card : ℝ)
  have ha_dev : |a - R| ≤ C * Real.sqrt E := by
    have h0 := hnc_dev 0 (by omega)
    dsimp [a]; rw [hV0_eq_c0]; exact h0
  have hh_le_aΔ : h ≤ a * Δ := by
    have hcard : (heavyArcs G k V0).card ≤ V0.card * G.outDeg uStar := by
      have hsub : heavyArcs G k V0 ⊆ V0.biUnion (fun u => (G.outN u).image fun v => (u, v)) := by
        intro ⟨u, v⟩ hp
        simp only [heavyArcs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine Finset.mem_biUnion.mpr ⟨u, (distColor_eq_zero_iff G hk V0 u).mp hp.2.1,
          Finset.mem_image.mpr ⟨v, (mem_outN G u v).mpr hp.1, rfl⟩⟩
      calc (heavyArcs G k V0).card
          ≤ (V0.biUnion fun u => (G.outN u).image fun v => (u, v)).card := Finset.card_le_card hsub
        _ ≤ ∑ u ∈ V0, ((G.outN u).image fun v => (u, v)).card := Finset.card_biUnion_le
        _ ≤ ∑ u ∈ V0, G.outDeg u := Finset.sum_le_sum fun _ _ => Finset.card_image_le
        _ ≤ ∑ _u ∈ V0, G.outDeg uStar := Finset.sum_le_sum fun u _ => huStar_max u (Finset.mem_univ u)
        _ = V0.card * G.outDeg uStar := by simp
    dsimp [h, a, Δ]; exact_mod_cast hcard
  have hR_sub_Δ : R - Δ ≤ (1 + C) * Real.sqrt E := by
    have hR_pos : 0 < R := div_pos hn_pos hk_pos
    have ha_le : a ≤ R + C * Real.sqrt E := by linarith [(abs_le.mp ha_dev).2]
    have hΔ_nonneg : 0 ≤ Δ := Nat.cast_nonneg _
    have hstep1 : R ^ 2 - E ≤ (R + C * Real.sqrt E) * Δ := by
      have : R ^ 2 - E = h := by dsimp [E]; ring
      rw [this]; exact le_trans hh_le_aΔ (mul_le_mul_of_nonneg_right ha_le hΔ_nonneg)
    have hstep2 : R ^ 2 - E ≤ R * Δ + C * R * Real.sqrt E := by
      have : C * Real.sqrt E * Δ ≤ C * Real.sqrt E * R :=
        mul_le_mul_of_nonneg_left hΔ_le_R (mul_nonneg hC_nonneg (Real.sqrt_nonneg _))
      linarith
    have hE_le_R2 : E ≤ R ^ 2 := by
      dsimp [E]; have : (0 : ℝ) ≤ h := Nat.cast_nonneg _; linarith
    have hE_div : E / R ≤ Real.sqrt E := by
      rw [div_le_iff₀ hR_pos]
      have h1 : Real.sqrt E ≤ R := by
        calc Real.sqrt E ≤ Real.sqrt (R ^ 2) := Real.sqrt_le_sqrt hE_le_R2
          _ = R := Real.sqrt_sq (le_of_lt hR_pos)
      calc E = Real.sqrt E * Real.sqrt E := (Real.mul_self_sqrt hE_nonneg).symm
        _ ≤ Real.sqrt E * R := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
    have hdiv : R - Δ ≤ E / R + C * Real.sqrt E := by
      rw [← sub_nonneg]
      have : E / R + C * Real.sqrt E - (R - Δ) = (R * Δ + C * R * Real.sqrt E - (R ^ 2 - E)) / R := by
        field_simp; ring
      rw [this]; exact div_nonneg (by linarith) (le_of_lt hR_pos)
    linarith
  let E1 : Finset (V × V) := Finset.univ.filter fun p : V × V =>
    G.adj p.1 p.2 ∧ distColor G k V0 p.1 = 0 ∧ distColor G k V0 p.2 ≤ k - 2
  let E2 : Finset (V × V) := Finset.univ.filter fun p : V × V =>
    G.adj p.1 p.2 ∧ 1 ≤ distColor G k V0 p.1
  have hedge_part : G.edgeCount = (heavyArcs G k V0).card + E1.card + E2.card := by
    unfold edgeCount
    have hunion : (Finset.univ.filter fun p : V × V => G.adj p.1 p.2) =
        (heavyArcs G k V0 ∪ E1) ∪ E2 := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, heavyArcs, E1, E2]
      have hcv := distColor_le G k V0 v
      constructor
      · intro hadj
        by_cases hu0 : distColor G k V0 u = 0
        · by_cases hvk : distColor G k V0 v = k - 1
          · exact Or.inl (Or.inl ⟨hadj, hu0, hvk⟩)
          · exact Or.inl (Or.inr ⟨hadj, hu0, by omega⟩)
        · exact Or.inr ⟨hadj, by omega⟩
      · rintro ((⟨h, _, _⟩ | ⟨h, _, _⟩) | ⟨h, _⟩) <;> exact h
    have hdisj1 : Disjoint (heavyArcs G k V0) E1 := by
      refine Finset.disjoint_left.mpr fun p h1 h2 => ?_
      have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2; omega
    have hdisj2 : Disjoint (heavyArcs G k V0 ∪ E1) E2 := by
      refine Finset.disjoint_left.mpr fun p h1 h2 => ?_
      have b := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with h1' | h1'
      · have a := (Finset.mem_filter.mp h1').2; omega
      · have a := (Finset.mem_filter.mp h1').2; omega
    have hcard := congrArg Finset.card hunion
    rw [hcard, Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1]
  let m1 : ℝ := (E1.card : ℝ)
  let m2 : ℝ := (E2.card : ℝ)
  -- Step 2.4(1): Bound on `m₁`.
  have hm1_bound : m1 ≤ C * Real.sqrt (n * E) + E / 2 := by
    let B1 : V → Finset V := fun u => (G.outN u).filter fun v => distColor G k V0 v ≤ k - 2
    have hsum_B1 : ∑ u ∈ V0, (B1 u).card = E1.card := by
      have hbi : E1 = V0.biUnion (fun u => (B1 u).image fun v => (u, v)) := by
        ext ⟨u, v⟩
        simp only [E1, B1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_image, Prod.mk.injEq, mem_outN]
        constructor
        · rintro ⟨hadj, hu0, hcv⟩
          exact ⟨u, (distColor_eq_zero_iff G hk V0 u).mp hu0, v, ⟨hadj, hcv⟩, rfl, rfl⟩
        · rintro ⟨u', hu', v', ⟨hadj, hcv⟩, rfl, rfl⟩
          exact ⟨hadj, (distColor_eq_zero_iff G hk V0 u').mpr hu', hcv⟩
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun u _ =>
          (Finset.card_image_of_injective (B1 u) fun _ _ h => congrArg Prod.snd h).symm
      · intro u₁ _ u₂ _ hne
        refine Finset.disjoint_left.mpr fun ⟨x, y⟩ h1 h2 => ?_
        obtain ⟨_, _, h1'⟩ := Finset.mem_image.mp h1
        obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2
        exact hne ((congrArg Prod.fst h1').trans (congrArg Prod.fst h2').symm)
    have hsum_out : ∑ u ∈ V0, G.outDeg u = (heavyArcs G k V0).card + E1.card := by
      have hbi : heavyArcs G k V0 ∪ E1 = V0.biUnion (fun u => (G.outN u).image fun v => (u, v)) := by
        ext ⟨u, v⟩
        simp only [Finset.mem_union, heavyArcs, E1, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq, mem_outN]
        have hcv := distColor_le G k V0 v
        constructor
        · rintro (⟨hadj, hu0, _⟩ | ⟨hadj, hu0, _⟩) <;>
          exact ⟨u, (distColor_eq_zero_iff G hk V0 u).mp hu0, v, hadj, rfl, rfl⟩
        · rintro ⟨u', hu', v', hadj, rfl, rfl⟩
          by_cases hvk : distColor G k V0 v' = k - 1
          · exact Or.inl ⟨hadj, (distColor_eq_zero_iff G hk V0 u').mpr hu', hvk⟩
          · exact Or.inr ⟨hadj, (distColor_eq_zero_iff G hk V0 u').mpr hu', by omega⟩
      rw [← Finset.card_union_of_disjoint, hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.card_image_of_injective (G.outN u) fun _ _ h => congrArg Prod.snd h]; rfl
      · intro u₁ _ u₂ _ hne
        refine Finset.disjoint_left.mpr fun ⟨x, y⟩ h1 h2 => ?_
        obtain ⟨_, _, h1'⟩ := Finset.mem_image.mp h1
        obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2
        exact hne ((congrArg Prod.fst h1').trans (congrArg Prod.fst h2').symm)
      · refine Finset.disjoint_left.mpr fun p h1 h2 => ?_
        have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2; omega
    have hu_bound : ∀ u ∈ V0,
        (1 : ℝ) + (k : ℝ) * (G.outDeg u : ℝ) + ((B1 u).card : ℝ) * (D - 1) ≤ n := by
      intro u _
      have hid := walkTree_identity_le hgeo hdeg.1 u
      have hid_r : (1 : ℝ) + (k : ℝ) * (G.outDeg u : ℝ) +
          ∑ t ∈ Finset.Ico 1 k, ((k - t : ℕ) : ℝ) *
            ∑ w ∈ walkLayer G u t, ((G.outDeg w - 1 : ℕ) : ℝ) ≤ n := by
        dsimp [n]; exact_mod_cast hid
      have hw_ex : ∀ v ∈ B1 u, ∃ w ∈ V0, ∃ p : G.Walk v w, p.length = distColor G k V0 v := by
        intro v hv
        simp only [B1, Finset.mem_filter] at hv
        exact distColor_exists_shortest_walk G k V0 (by omega)
      let Ssig : Finset (Σ _t : ℕ, V) := (Finset.Ico 1 k).sigma (fun t => walkLayer G u t)
      have hterm_ge : ((B1 u).card : ℝ) * (D - 1) ≤
          ∑ s ∈ Ssig, ((G.outDeg s.2 - 1 : ℕ) : ℝ) := by
        have hfn : ∀ v : V, ∃ w : V, v ∈ B1 u →
            w ∈ V0 ∧ ∃ p : G.Walk v w, p.length = distColor G k V0 v := by
          intro v
          by_cases hv : v ∈ B1 u
          · obtain ⟨w, hw, p, hp⟩ := hw_ex v hv; exact ⟨w, fun _ => ⟨hw, p, hp⟩⟩
          · exact ⟨u, fun h => absurd h hv⟩
        choose wOf hwOf using hfn
        let emb : V → Σ _t : ℕ, V := fun v => ⟨1 + distColor G k V0 v, wOf v⟩
        have hemb_mem : ∀ v ∈ B1 u, emb v ∈ Ssig := by
          intro v hv
          obtain ⟨_, p, hp⟩ := hwOf v hv
          have hv' := Finset.mem_filter.mp hv
          have hadj : G.adj u v := (mem_outN G u v).mp hv'.1
          simp only [Ssig, Finset.mem_sigma, Finset.mem_Ico, mem_walkLayer, emb]
          exact ⟨⟨by omega, by omega⟩, .cons hadj p, by simp [Walk.length, hp]; omega⟩
        have hemb_inj_aux : ∀ (v₁ v₂ : V) (h₁ : G.adj u v₁) (h₂ : G.adj u v₂)
            (w₁ w₂ : V) (p₁ : G.Walk v₁ w₁) (p₂ : G.Walk v₂ w₂),
            p₁.length + 1 ≤ k → p₂.length + 1 ≤ k → w₁ = w₂ → v₁ = v₂ := by
          intro v₁ v₂ h₁ h₂ w₁ w₂ p₁ p₂ hl₁ hl₂ hweq
          subst hweq
          have heq := hgeo u w₁ (.cons h₁ p₁) (.cons h₂ p₂) hl₁ hl₂
          have hs := congrArg Walk.support heq
          simp only [Walk.support, List.cons.injEq] at hs
          exact Option.some.inj (by rw [← p₁.head_support, hs.2, p₂.head_support])
        have hemb_inj : Set.InjOn emb (B1 u) := by
          intro v₁ hv₁ v₂ hv₂ heq
          obtain ⟨_, p₁, hp₁⟩ := hwOf v₁ hv₁
          obtain ⟨_, p₂, hp₂⟩ := hwOf v₂ hv₂
          have h1' := Finset.mem_filter.mp hv₁
          have h2' := Finset.mem_filter.mp hv₂
          have ha₁ : G.adj u v₁ := (mem_outN G u v₁).mp h1'.1
          have ha₂ : G.adj u v₂ := (mem_outN G u v₂).mp h2'.1
          have hw_eq : wOf v₁ = wOf v₂ := by
            have := congrArg Sigma.snd heq; simpa [emb] using this
          exact hemb_inj_aux v₁ v₂ ha₁ ha₂ (wOf v₁) (wOf v₂) p₁ p₂ (by omega) (by omega) hw_eq
        have hsub : (B1 u).image emb ⊆ Ssig := Finset.image_subset_iff.mpr hemb_mem
        calc ((B1 u).card : ℝ) * (D - 1)
            = ∑ _v ∈ B1 u, (D - 1) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ v ∈ B1 u, ((G.outDeg (emb v).2 - 1 : ℕ) : ℝ) := by
              refine Finset.sum_le_sum fun v hv => ?_
              have hwV0 : (emb v).2 ∈ V0 := (hwOf v hv).1
              have hgeD : D ≤ (G.outDeg (emb v).2 : ℝ) := (Finset.mem_filter.mp hwV0).2
              have hge1 : 1 ≤ G.outDeg (emb v).2 := by
                obtain ⟨z, hz⟩ := hdeg.1 (emb v).2
                exact Finset.card_pos.mpr ⟨z, (mem_outN G _ z).mpr hz⟩
              rw [Nat.cast_sub hge1, Nat.cast_one]; linarith
          _ = ∑ s ∈ (B1 u).image emb, ((G.outDeg s.2 - 1 : ℕ) : ℝ) := by
              rw [Finset.sum_image hemb_inj]
          _ ≤ ∑ s ∈ Ssig, ((G.outDeg s.2 - 1 : ℕ) : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _
      have hsig_le : ∑ s ∈ Ssig, ((G.outDeg s.2 - 1 : ℕ) : ℝ) ≤
          ∑ t ∈ Finset.Ico 1 k, ((k - t : ℕ) : ℝ) *
            ∑ w ∈ walkLayer G u t, ((G.outDeg w - 1 : ℕ) : ℝ) := by
        rw [Finset.sum_sigma]
        refine Finset.sum_le_sum fun t ht => ?_
        have hkt : (1 : ℝ) ≤ ((k - t : ℕ) : ℝ) := by
          simp only [Finset.mem_Ico] at ht; exact_mod_cast (by omega : 1 ≤ k - t)
        calc ∑ w ∈ walkLayer G u t, ((G.outDeg w - 1 : ℕ) : ℝ)
            = 1 * ∑ w ∈ walkLayer G u t, ((G.outDeg w - 1 : ℕ) : ℝ) := (one_mul _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_right hkt (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
      linarith
    have hsum_u := Finset.sum_le_sum hu_bound
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
      ← Finset.sum_mul] at hsum_u
    have hsum_B1_r : (∑ u ∈ V0, ((B1 u).card : ℝ)) = m1 := by dsimp [m1]; exact_mod_cast hsum_B1
    have hsum_out_r : (∑ u ∈ V0, (G.outDeg u : ℝ)) = h + m1 := by dsimp [h, m1]; exact_mod_cast hsum_out
    rw [hsum_B1_r, hsum_out_r] at hsum_u
    have hm1_nonneg : 0 ≤ m1 := Nat.cast_nonneg _
    have hm1_mul : m1 * D ≤ m1 * (D + (k : ℝ) - 1) := by nlinarith
    have ha_le : a ≤ R + C * Real.sqrt E := by linarith [(abs_le.mp ha_dev).2]
    have ha_nonneg : 0 ≤ a := Nat.cast_nonneg _
    have hR_k : (k : ℝ) * R = n := by dsimp [R]; field_simp
    have hnum : a * n - a - (k : ℝ) * h ≤ n * C * Real.sqrt E + (k : ℝ) * E := by
      have hhE : h = R ^ 2 - E := by dsimp [E]; ring
      rw [hhE]
      have : (k : ℝ) * R ^ 2 = n * R := by rw [sq, ← mul_assoc, hR_k]
      nlinarith
    have hm1D : m1 * D ≤ n * C * Real.sqrt E + (k : ℝ) * E := by dsimp [a] at hnum ⊢; linarith
    have hsqrt_prod : Real.sqrt (n * E) = D * Real.sqrt E := Real.sqrt_mul (le_of_lt hn_pos) E
    have hD_sq : D * D = n := Real.mul_self_sqrt (le_of_lt hn_pos)
    have hfinal : m1 * D ≤ (C * Real.sqrt (n * E) + E / 2) * D := by
      rw [hsqrt_prod]
      have : (C * (D * Real.sqrt E) + E / 2) * D = n * C * Real.sqrt E + (D / 2) * E := by
        calc (C * (D * Real.sqrt E) + E / 2) * D
            = (D * D) * C * Real.sqrt E + (D / 2) * E := by ring
          _ = n * C * Real.sqrt E + (D / 2) * E := by rw [hD_sq]
      rw [this]; nlinarith
    exact le_of_mul_le_mul_right hfinal hD_pos
  -- Step 2.4(2): Bound on `m₂`.
  have hm2_bound : m2 ≤ 2 * n + (((k : ℝ) - 1) * (1 + C) + C) * Real.sqrt (n * E) := by
    let I : Finset V := (Finset.range k).biUnion (fun t => walkLayer G uStar t)
    have hI_disj : Set.PairwiseDisjoint (Finset.range k : Set ℕ) (fun t => walkLayer G uStar t) :=
      (walkLayer_pairwiseDisjoint hgeo uStar).subset (Finset.range_mono (Nat.le_succ k))
    have hI_card_eq : I.card = ∑ t ∈ Finset.range k, (walkLayer G uStar t).card :=
      Finset.card_biUnion hI_disj
    have hI_out_sum : ∑ w ∈ I, G.outDeg w ≤ Fintype.card V - 1 := by
      rw [Finset.sum_biUnion hI_disj]
      have hcongr : ∑ t ∈ Finset.range k, ∑ w ∈ walkLayer G uStar t, G.outDeg w =
          ∑ t ∈ Finset.range k, (walkLayer G uStar (t + 1)).card :=
        Finset.sum_congr rfl fun t ht =>
          (walkLayer_succ_card hgeo uStar (Finset.mem_range.mp ht)).symm
      rw [hcongr]
      have htot : 1 + ∑ t ∈ Finset.range k, (walkLayer G uStar (t + 1)).card =
          ∑ t ∈ Finset.range (k + 1), (walkLayer G uStar t).card := by
        rw [Finset.sum_range_succ', walkLayer_zero, Finset.card_singleton]; omega
      have hle := Finset.card_le_univ ((Finset.range (k + 1)).biUnion (fun t => walkLayer G uStar t))
      rw [Finset.card_biUnion (walkLayer_pairwiseDisjoint hgeo uStar)] at hle
      omega
    have hIV0_bound : ((I ∩ V0).card : ℝ) * D ≤ n := by
      calc ((I ∩ V0).card : ℝ) * D
          = ∑ _w ∈ I ∩ V0, D := by simp
        _ ≤ ∑ w ∈ I ∩ V0, (G.outDeg w : ℝ) :=
            Finset.sum_le_sum fun w hw => (Finset.mem_filter.mp (Finset.mem_inter.mp hw).2).2
        _ ≤ ∑ w ∈ I, (G.outDeg w : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun _ _ _ => Nat.cast_nonneg _
        _ ≤ n := by dsimp [n]; exact_mod_cast le_trans hI_out_sum (Nat.sub_le _ _)
    have hI_ge : (1 : ℝ) + ((k : ℝ) - 1) * Δ ≤ (I.card : ℝ) := by
      have hnat : 1 + (k - 1) * G.outDeg uStar ≤ I.card := by
        rw [hI_card_eq]
        obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        have hsub_eq : k - 1 = k' := by omega
        rw [hsub_eq, hk', Finset.sum_range_succ', walkLayer_zero, Finset.card_singleton]
        have htail : k' * G.outDeg uStar ≤
            ∑ t ∈ Finset.range k', (walkLayer G uStar (t + 1)).card := by
          calc k' * G.outDeg uStar
              = ∑ _t ∈ Finset.range k', G.outDeg uStar := by simp
            _ ≤ ∑ t ∈ Finset.range k', (walkLayer G uStar (t + 1)).card :=
                Finset.sum_le_sum fun t ht =>
                  walkLayer_card_ge_outDeg hgeo hdeg.1 uStar (by omega)
                    (by have := Finset.mem_range.mp ht; omega)
        omega
      have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hcast : ((1 + (k - 1) * G.outDeg uStar : ℕ) : ℝ) ≤ (I.card : ℝ) := Nat.cast_le.mpr hnat
      push_cast [hk1] at hcast
      exact hcast
    have hm2_eq : E2.card = ∑ w ∈ Finset.univ \ V0, G.outDeg w := by
      have hbi : E2 = (Finset.univ \ V0).biUnion (fun u => (G.outN u).image fun v => (u, v)) := by
        ext ⟨u, v⟩
        simp only [E2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_sdiff, Finset.mem_image, Prod.mk.injEq, mem_outN]
        have h0 := distColor_eq_zero_iff G hk V0 u
        constructor
        · rintro ⟨hadj, hge1⟩
          exact ⟨u, fun hu => by have := h0.mpr hu; omega, v, hadj, rfl, rfl⟩
        · rintro ⟨u', hu', v', hadj, rfl, rfl⟩
          exact ⟨hadj, by by_contra hlt; exact hu' (h0.mp (by omega))⟩
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun u _ =>
          Finset.card_image_of_injective (G.outN u) fun _ _ h => congrArg Prod.snd h
      · intro u₁ _ u₂ _ hne
        refine Finset.disjoint_left.mpr fun ⟨x, y⟩ h1 h2 => ?_
        obtain ⟨_, _, h1'⟩ := Finset.mem_image.mp h1
        obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2
        exact hne ((congrArg Prod.fst h1').trans (congrArg Prod.fst h2').symm)
    have hsplit_sdiff : Finset.univ \ V0 = (I \ V0) ∪ (Finset.univ \ (I ∪ V0)) := by
      ext w; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]; tauto
    have hdisj_sdiff : Disjoint (I \ V0) (Finset.univ \ (I ∪ V0)) := by
      refine Finset.disjoint_left.mpr fun w h1 h2 => ?_
      simp only [Finset.mem_sdiff, Finset.mem_union] at h1 h2; tauto
    have hm2_split : m2 = (∑ w ∈ I \ V0, (G.outDeg w : ℝ)) +
        (∑ w ∈ Finset.univ \ (I ∪ V0), (G.outDeg w : ℝ)) := by
      have hnat : E2.card = (∑ w ∈ I \ V0, G.outDeg w) + (∑ w ∈ Finset.univ \ (I ∪ V0), G.outDeg w) := by
        rw [hm2_eq, hsplit_sdiff, Finset.sum_union hdisj_sdiff]
      dsimp [m2]; exact_mod_cast hnat
    have hpart1 : ∑ w ∈ I \ V0, (G.outDeg w : ℝ) ≤ n := by
      have hnat : ∑ w ∈ I \ V0, G.outDeg w ≤ Fintype.card V :=
        le_trans (Finset.sum_le_sum_of_subset Finset.sdiff_subset) (le_trans hI_out_sum (Nat.sub_le _ _))
      dsimp [n]; exact_mod_cast hnat
    have hpart2 : ∑ w ∈ Finset.univ \ (I ∪ V0), (G.outDeg w : ℝ) ≤
        ((Finset.univ \ (I ∪ V0)).card : ℝ) * D := by
      calc ∑ w ∈ Finset.univ \ (I ∪ V0), (G.outDeg w : ℝ)
          ≤ ∑ _w ∈ Finset.univ \ (I ∪ V0), D := by
            refine Finset.sum_le_sum fun w hw => ?_
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or] at hw
            have hnot : ¬ (D ≤ (G.outDeg w : ℝ)) := by
              intro hle; exact hw.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hle⟩)
            linarith
        _ = _ := by simp
    have hrem_card : ((Finset.univ \ (I ∪ V0)).card : ℝ) =
        n - (I.card : ℝ) - a + ((I ∩ V0).card : ℝ) := by
      have h1 : (Finset.univ \ (I ∪ V0)).card + (I ∪ V0).card = Fintype.card V := by
        rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ]
      have h2 := Finset.card_union_add_card_inter I V0
      have h1r : ((Finset.univ \ (I ∪ V0)).card : ℝ) + ((I ∪ V0).card : ℝ) = n := by dsimp [n]; exact_mod_cast h1
      have h2r : ((I ∪ V0).card : ℝ) + ((I ∩ V0).card : ℝ) = (I.card : ℝ) + a := by dsimp [a]; exact_mod_cast h2
      linarith
    have hrem_le : ((Finset.univ \ (I ∪ V0)).card : ℝ) ≤
        (((k : ℝ) - 1) * (1 + C) + C) * Real.sqrt E + ((I ∩ V0).card : ℝ) := by
      rw [hrem_card]
      have hR_sub_a : R - a ≤ C * Real.sqrt E := by linarith [(abs_le.mp ha_dev).1]
      have hn_eq : n = ((k : ℝ) - 1) * R + R := by dsimp [R]; field_simp; ring
      have hterm1 : ((k : ℝ) - 1) * (R - Δ) ≤ ((k : ℝ) - 1) * ((1 + C) * Real.sqrt E) :=
        mul_le_mul_of_nonneg_left hR_sub_Δ (by linarith)
      linarith
    have hsqrt_prod : Real.sqrt (n * E) = D * Real.sqrt E := Real.sqrt_mul (le_of_lt hn_pos) E
    have hpart2' : ((Finset.univ \ (I ∪ V0)).card : ℝ) * D ≤
        (((k : ℝ) - 1) * (1 + C) + C) * Real.sqrt (n * E) + n := by
      calc ((Finset.univ \ (I ∪ V0)).card : ℝ) * D
          ≤ ((((k : ℝ) - 1) * (1 + C) + C) * Real.sqrt E + ((I ∩ V0).card : ℝ)) * D :=
            mul_le_mul_of_nonneg_right hrem_le (le_of_lt hD_pos)
        _ = (((k : ℝ) - 1) * (1 + C) + C) * (D * Real.sqrt E) + ((I ∩ V0).card : ℝ) * D := by ring
        _ ≤ (((k : ℝ) - 1) * (1 + C) + C) * Real.sqrt (n * E) + n := by
            rw [hsqrt_prod]; linarith
    linarith
  have hm_eq : (G.edgeCount : ℝ) = h + m1 + m2 := by dsimp [h, m1, m2]; exact_mod_cast hedge_part
  have hh_eq : h = R ^ 2 - E := by dsimp [E]; ring
  have hK_eq : K = C + (((k : ℝ) - 1) * (1 + C) + C) := by dsimp [K]; ring
  refine ⟨hE_nonneg, ?_⟩
  rw [hm_eq, hh_eq, hK_eq]
  linarith

/-- Analytic radical bound (Step 2.5): for all `k ≥ 2`, `K^2 / 2 + 2 < k^4`. -/
lemma linear_error_K_bound {k : ℕ} (hk : 2 ≤ k) :
    let C : ℝ := Real.sqrt ((k : ℝ) * ((k : ℝ) - 1))
    let K : ℝ := ((k : ℝ) - 1) + ((k : ℝ) + 1) * C
    K ^ 2 / 2 + 2 < (k : ℝ) ^ 4 := by
  intro C K
  have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hC_nonneg : 0 ≤ C := Real.sqrt_nonneg _
  have hC_sq : C ^ 2 = (k : ℝ) * ((k : ℝ) - 1) := Real.sq_sqrt (by nlinarith)
  have hC_lt : C < (k : ℝ) - 1 / 2 := by
    have hsq : C ^ 2 < ((k : ℝ) - 1 / 2) ^ 2 := by rw [hC_sq]; nlinarith
    have := Real.sqrt_lt_sqrt (sq_nonneg C) hsq
    rwa [Real.sqrt_sq hC_nonneg, Real.sqrt_sq (by linarith)] at this
  have hK_def : K = ((k : ℝ) - 1) + ((k : ℝ) + 1) * C := rfl
  have hK_nonneg : 0 ≤ K := by dsimp [K]; nlinarith
  by_cases hk5 : 5 ≤ k
  · have hk5_r : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk5
    have hK_lt : K < (13 / 10 : ℝ) * (k : ℝ) ^ 2 := by
      dsimp [K]
      have h1 : ((k : ℝ) + 1) * C < ((k : ℝ) + 1) * ((k : ℝ) - 1 / 2) :=
        mul_lt_mul_of_pos_left hC_lt (by linarith)
      nlinarith
    have hK2 : K ^ 2 < ((13 / 10 : ℝ) * (k : ℝ) ^ 2) ^ 2 := by nlinarith
    have hk4_ge : (625 : ℝ) ≤ (k : ℝ) ^ 4 := by
      have := pow_le_pow_left₀ (by norm_num) hk5_r 4
      norm_num at this; exact this
    nlinarith
  · interval_cases k
    · have hC2 : C ^ 2 = 2 := by rw [hC_sq]; norm_num
      have h6C : 6 * C < 9 := by nlinarith
      have hK2 : K ^ 2 = 19 + 6 * C := by rw [hK_def]; push_cast; nlinarith [hC2]
      nlinarith
    · have hC2 : C ^ 2 = 6 := by rw [hC_sq]; norm_num
      have h16C : 16 * C < 40 := by nlinarith
      have hK2 : K ^ 2 = 100 + 16 * C := by rw [hK_def]; push_cast; nlinarith [hC2]
      nlinarith
    · have hC2 : C ^ 2 = 12 := by rw [hC_sq]; norm_num
      have h30C : 30 * C < 104 := by nlinarith
      have hK2 : K ^ 2 = 309 + 30 * C := by rw [hK_def]; push_cast; nlinarith [hC2]
      nlinarith

/-- `C1` (Theorem 1(1)): Universal linear-error upper bound `|E(G)| ≤ n² / k² + k⁴ n`
    for every `k ≥ 2` and every source- and sink-free `k`-geodetic digraph of order `n ≥ 1`. -/
theorem linear_error_upper_bound {V : Type} [Fintype V] (G : Digraph V) {k : ℕ}
    (hk : 2 ≤ k) (hn : 1 ≤ Fintype.card V)
    (hgeo : G.IsKGeodetic k) (hdeg : G.NoSourceNoSink) :
    (G.edgeCount : ℝ) ≤
      (Fintype.card V : ℝ) ^ 2 / (k : ℝ) ^ 2 + (k : ℝ) ^ 4 * (Fintype.card V : ℝ) := by
  classical
  let n : ℝ := (Fintype.card V : ℝ)
  have hn_pos : 0 < n := by dsimp [n]; exact_mod_cast hn
  have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  by_cases hV0 : (highOutSet G).Nonempty
  · by_cases hn4 : 4 * k ^ 2 ≤ Fintype.card V
    · obtain ⟨hE_nonneg, hmaster⟩ := edgeCount_master_ineq hk hn4 hgeo hdeg hV0
      let C : ℝ := Real.sqrt ((k : ℝ) * ((k : ℝ) - 1))
      let K : ℝ := ((k : ℝ) - 1) + ((k : ℝ) + 1) * C
      let R : ℝ := n / (k : ℝ)
      let E : ℝ := R ^ 2 - ((heavyArcs G k (highOutSet G)).card : ℝ)
      have hsq_comp : -E / 2 + K * Real.sqrt (n * E) ≤ K ^ 2 / 2 * n := by
        have hsqrt : Real.sqrt (n * E) = Real.sqrt n * Real.sqrt E :=
          Real.sqrt_mul (le_of_lt hn_pos) E
        have hsqE : Real.sqrt E ^ 2 = E := Real.sq_sqrt hE_nonneg
        have hsqn : Real.sqrt n ^ 2 = n := Real.sq_sqrt (le_of_lt hn_pos)
        have hnn : 0 ≤ (Real.sqrt E - K * Real.sqrt n) ^ 2 := sq_nonneg _
        rw [hsqrt]
        nlinarith
      have hK_lt := linear_error_K_bound hk
      have hR2 : R ^ 2 = n ^ 2 / (k : ℝ) ^ 2 := by dsimp [R]; ring
      dsimp only at hmaster hK_lt
      nlinarith
    · push Not at hn4
      have hdeg_sum : k * G.edgeCount ≤ Fintype.card V * (Fintype.card V - 1) := by
        rw [edgeCount_eq_sum_outDeg, Finset.mul_sum]
        calc ∑ u : V, k * G.outDeg u
            ≤ ∑ _u : V, (Fintype.card V - 1) := by
              refine Finset.sum_le_sum fun u _ => ?_
              have := one_add_mul_outDeg_le hgeo hdeg.1 u; omega
          _ = Fintype.card V * (Fintype.card V - 1) := by simp
      have hcast : (k : ℝ) * (G.edgeCount : ℝ) ≤ n * (n - 1) := by
        have h1 : ((k * G.edgeCount : ℕ) : ℝ) ≤ ((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℝ) :=
          Nat.cast_le.mpr hdeg_sum
        have hn1 : ((Fintype.card V - 1 : ℕ) : ℝ) = n - 1 := by
          dsimp [n]; rw [Nat.cast_sub hn, Nat.cast_one]
        push_cast [hn1] at h1; exact h1
      have hn4_r : n < 4 * (k : ℝ) ^ 2 := by
        have hcast' : (Fintype.card V : ℝ) < ((4 * k ^ 2 : ℕ) : ℝ) := Nat.cast_lt.mpr hn4
        push_cast at hcast'; exact hcast'
      have hk3 : 4 * (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 5 := by
        have hk3' : (8 : ℝ) ≤ (k : ℝ) ^ 3 := by
          have := pow_le_pow_left₀ (by norm_num) hk_r 3
          norm_num at this; exact this
        have hmul : 4 * (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 * (k : ℝ) ^ 2 := by nlinarith [sq_nonneg (k : ℝ)]
        linarith
      have hdiv_nn : 0 ≤ n ^ 2 / (k : ℝ) ^ 2 := by positivity
      have hm_lt : (G.edgeCount : ℝ) ≤ (k : ℝ) ^ 4 * n := by
        have h1 : (k : ℝ) * (G.edgeCount : ℝ) ≤ (k : ℝ) * ((k : ℝ) ^ 4 * n) := by nlinarith
        exact le_of_mul_le_mul_left h1 (by linarith)
      dsimp [n] at hm_lt hdiv_nn ⊢; linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hV0
    have hm_le : (G.edgeCount : ℝ) ≤ n * Real.sqrt n := by
      have hsum : (G.edgeCount : ℝ) = ∑ u : V, (G.outDeg u : ℝ) := by
        exact_mod_cast edgeCount_eq_sum_outDeg G
      rw [hsum]
      calc ∑ u : V, (G.outDeg u : ℝ)
          ≤ ∑ _u : V, Real.sqrt n := by
            refine Finset.sum_le_sum fun u _ => ?_
            have hnot : u ∉ highOutSet G := by rw [hV0]; exact Finset.notMem_empty u
            simp only [highOutSet, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
            exact le_of_lt hnot
        _ = n * Real.sqrt n := by simp [n]
    have hsq_nn : 0 ≤ n * (Real.sqrt n / (k : ℝ) - (k : ℝ) / 2) ^ 2 :=
      mul_nonneg (le_of_lt hn_pos) (sq_nonneg _)
    have hsqn : Real.sqrt n ^ 2 = n := Real.sq_sqrt (le_of_lt hn_pos)
    have hid : n * Real.sqrt n =
        n ^ 2 / (k : ℝ) ^ 2 + (k : ℝ) ^ 2 / 4 * n -
        n * (Real.sqrt n / (k : ℝ) - (k : ℝ) / 2) ^ 2 := by
      have hk_ne : (k : ℝ) ≠ 0 := by linarith
      field_simp
      nlinarith
    have hk24 : (k : ℝ) ^ 2 / 4 ≤ (k : ℝ) ^ 4 := by
      have hk2 : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
      nlinarith
    dsimp [n] at hm_le hid hsq_nn hn_pos ⊢
    nlinarith

end KGeodeticTuran
