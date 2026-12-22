/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import KGeodeticTuran

set_option autoImplicit false

@[expose] public section

namespace KGeodeticTuran

open Digraph

/-! ### Definition Calibrations (Affirmative and Negative) -/

/-- A directed 3-cycle on `Fin 3` used as a minimal calibration digraph. -/
def cycle3 : Digraph (Fin 3) where
  adj u v := (u.val + 1) % 3 = v.val

/-- A single directed arc `0 → 1` on `Fin 2` (has a source and a sink). -/
def singleArc2 : Digraph (Fin 2) where
  adj u v := u.val = 0 ∧ v.val = 1

/-- A bidirectional 2-cycle `0 ↔ 1` on `Fin 2` (fails `2`-geodecity). -/
def twoCycle2 : Digraph (Fin 2) where
  adj u v := u ≠ v

/-- Empty digraph on `Fin 2`. -/
def empty2 : Digraph (Fin 2) where
  adj _ _ := False

lemma sanity_walk_length_pos :
    let w : Digraph.Walk singleArc2 ⟨0, by omega⟩ ⟨1, by omega⟩ := .single ⟨rfl, rfl⟩
    Digraph.Walk.length w = 1 := rfl

lemma sanity_walk_length_neg :
    let w : Digraph.Walk singleArc2 ⟨0, by omega⟩ ⟨0, by omega⟩ := .nil
    Digraph.Walk.length w ≠ 1 := by decide

lemma sanity_isKGeodetic_pos : Digraph.IsKGeodetic cycle3 2 := by
  intro u v w₁ w₂ hl1 hl2
  cases w₁ with
  | nil =>
      cases w₂ with
      | nil => rfl
      | cons h₂ r₂ =>
          cases r₂ with
          | nil => dsimp [cycle3] at h₂; omega
          | cons h₂' r₂' =>
              cases r₂' with
              | nil => dsimp [cycle3] at h₂ h₂'; omega
              | cons _ _ => simp [Walk.length] at hl2
  | cons h₁ r₁ =>
      cases r₁ with
      | nil =>
          cases w₂ with
          | nil => dsimp [cycle3] at h₁; omega
          | cons h₂ r₂ =>
              cases r₂ with
              | nil => rfl
              | cons h₂' r₂' =>
                  cases r₂' with
                  | nil => dsimp [cycle3] at h₁ h₂ h₂'; omega
                  | cons _ _ => simp [Walk.length] at hl2
      | cons h₁' r₁' =>
          cases r₁' with
          | cons _ _ => simp [Walk.length] at hl1
          | nil =>
              cases w₂ with
              | nil => dsimp [cycle3] at h₁ h₁'; omega
              | cons h₂ r₂ =>
                  cases r₂ with
                  | nil => dsimp [cycle3] at h₁ h₁' h₂; omega
                  | cons h₂' r₂' =>
                      cases r₂' with
                      | cons _ _ => simp [Walk.length] at hl2
                      | nil =>
                          have hmid : _ = _ := Fin.ext (h₁.symm.trans h₂)
                          cases hmid; rfl

lemma sanity_isKGeodetic_neg : ¬ Digraph.IsKGeodetic twoCycle2 2 := by
  intro hgeo
  have h1 : twoCycle2.adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by dsimp [twoCycle2]; decide
  have h2 : twoCycle2.adj ⟨1, by omega⟩ ⟨0, by omega⟩ := by dsimp [twoCycle2]; decide
  exact hgeo.no_closed_walk (.cons h1 (.single h2)) (by simp [Walk.length]) (by simp [Walk.length])

lemma sanity_noSourceNoSink_pos : Digraph.NoSourceNoSink cycle3 := by
  refine ⟨fun u => ⟨⟨(u.val + 1) % 3, Nat.mod_lt _ (by omega)⟩, rfl⟩,
    fun v => ⟨⟨(v.val + 2) % 3, Nat.mod_lt _ (by omega)⟩, by have := v.isLt; dsimp [cycle3]; omega⟩⟩

lemma sanity_noSourceNoSink_neg : ¬ Digraph.NoSourceNoSink singleArc2 := by
  rintro ⟨hout, _⟩
  obtain ⟨v, hv⟩ := hout ⟨1, by omega⟩
  exact absurd hv.1 (by decide)

lemma sanity_stronglyConnected_pos : Digraph.StronglyConnected cycle3 := by
  intro u v
  have h01 : cycle3.adj ⟨0, by omega⟩ ⟨1, by omega⟩ := rfl
  have h12 : cycle3.adj ⟨1, by omega⟩ ⟨2, by omega⟩ := rfl
  have h20 : cycle3.adj ⟨2, by omega⟩ ⟨0, by omega⟩ := rfl
  fin_cases u <;> fin_cases v
  · exact ⟨.nil⟩
  · exact ⟨.single h01⟩
  · exact ⟨.cons h01 (.single h12)⟩
  · exact ⟨.cons h12 (.single h20)⟩
  · exact ⟨.nil⟩
  · exact ⟨.single h12⟩
  · exact ⟨.single h20⟩
  · exact ⟨.cons h20 (.single h01)⟩
  · exact ⟨.nil⟩

lemma sanity_stronglyConnected_neg : ¬ Digraph.StronglyConnected singleArc2 := by
  intro hsc
  obtain ⟨w⟩ := hsc ⟨1, by omega⟩ ⟨0, by omega⟩
  cases w with
  | cons h _ => exact absurd h.1 (by decide)

lemma sanity_isHamiltonian_pos : Digraph.IsHamiltonian cycle3 := by
  refine ⟨by simp, finCongr (Fintype.card_fin 3), fun i => ?_⟩
  simp [cycle3]

lemma sanity_isHamiltonian_neg : ¬ Digraph.IsHamiltonian empty2 := by
  rintro ⟨hpos, e, hadj⟩
  exact hadj ⟨0, hpos⟩

lemma sanity_edgeCount_pos : Digraph.edgeCount (G_kr 3 3) = 12 := by
  rw [G_kr_edgeCount (by omega) (by omega)]
  decide

lemma sanity_edgeCount_neg : Digraph.edgeCount (G_kr 3 3) ≠ 11 := by
  rw [G_kr_edgeCount (by omega) (by omega)]; omega

lemma sanity_iso_pos : Nonempty (Digraph.Iso (B_krt 2 3 0) (Digraph.rev (B_krt 2 3 0))) :=
  B_krt_zero_self_converse (by omega) (by omega)

lemma sanity_iso_neg : ¬ Nonempty (Digraph.Iso empty2 singleArc2) := by
  rintro ⟨φ⟩
  have hadj : singleArc2.adj ⟨0, by omega⟩ ⟨1, by omega⟩ := ⟨rfl, rfl⟩
  have h := (φ.map_adj_iff (φ.toEquiv.symm ⟨0, by omega⟩) (φ.toEquiv.symm ⟨1, by omega⟩)).mpr (by simpa using hadj)
  exact h

lemma sanity_rev_pos : (Digraph.rev singleArc2).adj ⟨1, by omega⟩ ⟨0, by omega⟩ := ⟨rfl, rfl⟩

lemma sanity_rev_neg : ¬ (Digraph.rev singleArc2).adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
  intro h; exact absurd h.1 (by decide)

lemma sanity_underlying_pos : (Digraph.underlying singleArc2).Adj ⟨1, by omega⟩ ⟨0, by omega⟩ :=
  ⟨by decide, Or.inr ⟨rfl, rfl⟩⟩

lemma sanity_underlying_neg : ¬ (Digraph.underlying singleArc2).Adj ⟨0, by omega⟩ ⟨0, by omega⟩ :=
  singleArc2.underlying.loopless.irrefl _

lemma sanity_targetSize_pos : targetSize 9 3 = 12 ∧ targetSize 10 3 = 14 := by
  decide

lemma sanity_targetSize_neg : targetSize 9 3 ≠ 11 := by
  decide

lemma sanity_thresholdN_pos : thresholdN 2 = 100000 * 2 ^ 23 := rfl

lemma sanity_thresholdN_neg : thresholdN 2 ≠ 0 := by
  unfold thresholdN; positivity

lemma sanity_G_kr_pos :
    (G_kr 3 3).adj (⟨0, by omega⟩, ⟨2, by omega⟩) (⟨1, by omega⟩, ⟨0, by omega⟩) :=
  Or.inr ⟨by decide, rfl, rfl⟩

lemma sanity_G_kr_neg :
    ¬ (G_kr 3 3).adj (⟨0, by omega⟩, ⟨2, by omega⟩) (⟨0, by omega⟩, ⟨0, by omega⟩) := by
  rintro (⟨_, hs⟩ | ⟨hne, _, _⟩)
  · dsimp at hs; omega
  · exact hne rfl

lemma sanity_B_krt_pos :
    (B_krt 2 3 1).edgeCount = targetSize 7 2 ∧
    (B_krt 2 3 1).adj (some (⟨0, by omega⟩, ⟨1, by omega⟩)) none :=
  ⟨B_krt_edgeCount (by omega) (by omega) (by omega), ⟨rfl, rfl⟩⟩

lemma sanity_B_krt_neg :
    ¬ (B_krt 2 3 1).adj none (some (⟨1, by omega⟩, ⟨0, by omega⟩)) := by
  rintro ⟨_, h0 | hgt⟩
  · simp at h0
  · simp at hgt

lemma sanity_C_kr_pos :
    (C_kr 3 3).edgeCount = targetSize 10 3 ∧
    (C_kr 3 3).adj (some (⟨1, by omega⟩, ⟨2, by omega⟩)) (some (⟨0, by omega⟩, ⟨1, by omega⟩)) :=
  ⟨C_kr_edgeCount (by omega) (by omega), Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))⟩

lemma sanity_C_kr_neg :
    ¬ (C_kr 3 3).adj none (some (⟨1, by omega⟩, ⟨0, by omega⟩)) := by
  rintro ⟨_, hne⟩; exact hne rfl

lemma sanity_D_kr_pos :
    (D_kr 3 3).edgeCount = targetSize 10 3 ∧
    (D_kr 3 3).adj (some (⟨0, by omega⟩, ⟨2, by omega⟩)) none :=
  ⟨D_kr_edgeCount (by omega) (by omega), ⟨by decide, rfl⟩⟩

lemma sanity_D_kr_neg :
    ¬ (D_kr 3 3).adj (some (⟨0, by omega⟩, ⟨2, by omega⟩)) (some (⟨1, by omega⟩, ⟨0, by omega⟩)) := by
  rintro (⟨h, _⟩ | ⟨_, hnot, _, _⟩)
  · exact absurd h (by decide)
  · exact hnot ⟨by decide, by decide⟩

lemma sanity_A_2r_pos :
    (A_2r 3).edgeCount = targetSize 7 2 ∧
    (A_2r 3).adj (some (⟨0, by omega⟩, ⟨0, by omega⟩)) none ∧
    (A_2r 3).adj none (some (⟨1, by omega⟩, ⟨1, by omega⟩)) :=
  ⟨A_2r_edgeCount (by omega), ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

lemma sanity_A_2r_neg :
    ¬ (A_2r 3).adj (some (⟨1, by omega⟩, ⟨0, by omega⟩)) none := by
  rintro ⟨h0, _⟩; simp at h0

lemma sanity_extremalIdx_and_digraphs_pos :
    Fintype.card (ExtremalIdx 4) = 8 ∧
    Fintype.card (Option (ExtremalIdx 4)) = 9 ∧
    extremalDigraph 3 4 (Sum.inr false) = C_kr 3 4 ∧
    extremalDigraph2 4 none = A_2r 4 :=
  ⟨card_extremalIdx (by omega), card_option_extremalIdx (by omega), rfl, rfl⟩

lemma sanity_extremalDigraph_neg :
    ¬ Nonempty (Digraph.Iso (extremalDigraph 3 4 (Sum.inr false)) (extremalDigraph 3 4 (Sum.inr true))) :=
  not_nonempty_iff.mpr (extremalDigraph_pairwise_noniso (by omega) (by omega) _ _ (by decide))

lemma sanity_extremalDigraph2_neg :
    ¬ Nonempty (Digraph.Iso (extremalDigraph2 4 none) (extremalDigraph2 4 (some (Sum.inr true)))) :=
  not_nonempty_iff.mpr (extremalDigraph2_pairwise_noniso (by omega) _ _ (by decide))

lemma sanity_vertH_and_H_k_pos :
    Fintype.card (VertH 3) = 9 ∧
    (H_k 3).edgeCount = 12 ∧
    (H_k 3).IsHamiltonian ∧
    (H_k 3).IsKGeodetic 3 := by
  obtain ⟨h1, h2, _, _, h5, _, h7, _, _⟩ := non_uniqueness_three_k (k := 3) (by omega)
  exact ⟨h1, h2, h5, h7⟩

lemma sanity_H_k_neg : ¬ Nonempty (Digraph.Iso (H_k 3) (G_kr 3 3)) :=
  not_nonempty_iff.mpr (non_uniqueness_three_k (k := 3) (by omega)).2.2.2.2.2.2.2.2

/-! ### Kernel Non-Vacuity and Premise-Satisfiability Witnesses (`C1`–`C6`) -/

theorem linear_error_upper_bound_nonvacuous :
    ∃ (V : Type) (inst : Fintype V) (G : KGeodeticTuran.Digraph V) (k : ℕ)
      (_ : 2 ≤ k) (_ : 1 ≤ Fintype.card V) (_ : G.IsKGeodetic k) (_ : G.NoSourceNoSink), True :=
  ⟨Fin 3, inferInstance, cycle3, 2, le_rfl, by simp, sanity_isKGeodetic_pos, sanity_noSourceNoSink_pos, trivial⟩

theorem extremal_size_exact_nonvacuous :
    ∃ (k : ℕ) (n : ℕ) (_ : 2 ≤ k) (_ : KGeodeticTuran.thresholdN k ≤ n), True :=
  ⟨2, thresholdN 2, le_rfl, le_rfl, trivial⟩

theorem extremal_strongly_connected_and_div_unique_nonvacuous :
    ∃ (V : Type) (inst : Fintype V) (G : KGeodeticTuran.Digraph V) (k : ℕ)
      (_ : 2 ≤ k) (_ : KGeodeticTuran.thresholdN k ≤ Fintype.card V)
      (_ : G.IsKGeodetic k) (_ : G.NoSourceNoSink)
      (_ : G.edgeCount = KGeodeticTuran.targetSize (Fintype.card V) k), True := by
  obtain ⟨G, hgeo, hsc, hedge⟩ := (extremal_size_exact (k := 2) (n := thresholdN 2) le_rfl le_rfl).2
  have hdeg : G.NoSourceNoSink := by
    refine ⟨fun u => ?_, fun v => ?_⟩
    · obtain ⟨v, hvne⟩ : ∃ v : Fin (thresholdN 2), v ≠ u := by
        by_cases h0 : u = ⟨0, by unfold thresholdN; omega⟩
        · exact ⟨⟨1, by unfold thresholdN; omega⟩, by rw [h0]; intro h; have hv := congrArg Fin.val h; dsimp at hv; omega⟩
        · exact ⟨⟨0, by unfold thresholdN; omega⟩, Ne.symm h0⟩
      obtain ⟨w⟩ := hsc u v
      cases w with
      | nil => exact absurd rfl hvne
      | cons h _ => exact ⟨_, h⟩
    · obtain ⟨u, hune⟩ : ∃ u : Fin (thresholdN 2), u ≠ v := by
        by_cases h0 : v = ⟨0, by unfold thresholdN; omega⟩
        · exact ⟨⟨1, by unfold thresholdN; omega⟩, by rw [h0]; intro h; have hv := congrArg Fin.val h; dsimp at hv; omega⟩
        · exact ⟨⟨0, by unfold thresholdN; omega⟩, Ne.symm h0⟩
      obtain ⟨w⟩ := hsc u v
      have hpos : 1 ≤ w.length := by
        cases w with
        | nil => exact absurd rfl hune
        | cons _ _ => simp [Walk.length]
      obtain ⟨x, _, hlast, _, _⟩ := Walk.split_last w hpos
      exact ⟨x, hlast⟩
  exact ⟨Fin (thresholdN 2), inferInstance, G, 2, le_rfl, by simp, hgeo, hdeg, by simpa using hedge, trivial⟩

theorem classification_kr_plus_one_ge_three_nonvacuous :
    ∃ (k : ℕ) (r : ℕ) (_ : 3 ≤ k) (_ : KGeodeticTuran.thresholdN k ≤ k * r + 1), True :=
  ⟨3, thresholdN 3, le_rfl, by omega, trivial⟩

theorem classification_kr_plus_one_eq_two_nonvacuous :
    ∃ (r : ℕ) (_ : KGeodeticTuran.thresholdN 2 ≤ 2 * r + 1), True :=
  ⟨thresholdN 2, by omega, trivial⟩

theorem non_uniqueness_three_k_nonvacuous :
    ∃ (k : ℕ) (_ : 3 ≤ k), True :=
  ⟨3, le_rfl, trivial⟩

lemma sanity_hyp_satisfiable_C4 :
    ∃ (k r : ℕ) (G : Digraph (Option (Fin r × Fin k)))
      (_ : 3 ≤ k) (_ : thresholdN k ≤ k * r + 1)
      (_ : Fintype.card (Option (Fin r × Fin k)) = k * r + 1)
      (_ : Digraph.IsKGeodetic G k) (_ : Digraph.NoSourceNoSink G)
      (_ : Digraph.edgeCount G = targetSize (k * r + 1) k), True := by
  let r := thresholdN 3
  have hn : thresholdN 3 ≤ 3 * r + 1 := by dsimp [r]; omega
  obtain ⟨_, hall, _, _, _⟩ := classification_kr_plus_one_ge_three (k := 3) (r := r) le_rfl hn
  obtain ⟨hcard, hedge, hsc, hgeo⟩ := hall (Sum.inr false)
  have hdeg : (extremalDigraph 3 r (Sum.inr false)).NoSourceNoSink := by
    refine ⟨fun u => ?_, fun v => ?_⟩
    · obtain ⟨v, hvne⟩ : ∃ v, v ≠ u := by
        cases u with
        | none => exact ⟨some (⟨0, by dsimp [r]; unfold thresholdN; omega⟩, ⟨0, by omega⟩), by simp⟩
        | some _ => exact ⟨none, by simp⟩
      obtain ⟨w⟩ := hsc u v
      cases w with
      | nil => exact absurd rfl hvne
      | cons h _ => exact ⟨_, h⟩
    · obtain ⟨u, hune⟩ : ∃ u, u ≠ v := by
        cases v with
        | none => exact ⟨some (⟨0, by dsimp [r]; unfold thresholdN; omega⟩, ⟨0, by omega⟩), by simp⟩
        | some _ => exact ⟨none, by simp⟩
      obtain ⟨w⟩ := hsc u v
      have hpos : 1 ≤ w.length := by cases w with | nil => exact absurd rfl hune | cons _ _ => simp [Walk.length]
      obtain ⟨x, _, hlast, _, _⟩ := Walk.split_last w hpos
      exact ⟨x, hlast⟩
  exact ⟨3, r, extremalDigraph 3 r (Sum.inr false), le_rfl, hn, hcard, hgeo, hdeg, hedge, trivial⟩

lemma sanity_hyp_satisfiable_C5 :
    ∃ (r : ℕ) (G : Digraph (Option (Fin r × Fin 2)))
      (_ : thresholdN 2 ≤ 2 * r + 1)
      (_ : Fintype.card (Option (Fin r × Fin 2)) = 2 * r + 1)
      (_ : Digraph.IsKGeodetic G 2) (_ : Digraph.NoSourceNoSink G)
      (_ : Digraph.edgeCount G = targetSize (2 * r + 1) 2), True := by
  let r := thresholdN 2
  have hn : thresholdN 2 ≤ 2 * r + 1 := by dsimp [r]; omega
  obtain ⟨_, hall, _, _, _⟩ := classification_kr_plus_one_eq_two (r := r) hn
  obtain ⟨hcard, hedge, hsc, hgeo⟩ := hall none
  have hdeg : (extremalDigraph2 r none).NoSourceNoSink := by
    refine ⟨fun u => ?_, fun v => ?_⟩
    · obtain ⟨v, hvne⟩ : ∃ v, v ≠ u := by
        cases u with
        | none => exact ⟨some (⟨0, by dsimp [r]; unfold thresholdN; omega⟩, ⟨0, by omega⟩), by simp⟩
        | some _ => exact ⟨none, by simp⟩
      obtain ⟨w⟩ := hsc u v
      cases w with
      | nil => exact absurd rfl hvne
      | cons h _ => exact ⟨_, h⟩
    · obtain ⟨u, hune⟩ : ∃ u, u ≠ v := by
        cases v with
        | none => exact ⟨some (⟨0, by dsimp [r]; unfold thresholdN; omega⟩, ⟨0, by omega⟩), by simp⟩
        | some _ => exact ⟨none, by simp⟩
      obtain ⟨w⟩ := hsc u v
      have hpos : 1 ≤ w.length := by cases w with | nil => exact absurd rfl hune | cons _ _ => simp [Walk.length]
      obtain ⟨x, _, hlast, _, _⟩ := Walk.split_last w hpos
      exact ⟨x, hlast⟩
  exact ⟨r, extremalDigraph2 r none, hn, hcard, hgeo, hdeg, hedge, trivial⟩

end KGeodeticTuran
