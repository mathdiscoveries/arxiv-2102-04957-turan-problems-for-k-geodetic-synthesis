/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import KGeodeticTuran.LowerBound

set_option autoImplicit false

@[expose] public section

namespace KGeodeticTuran

open Digraph

/-! ### Step 5.2 & 5.3: Cardinalities, Edge Counts, Strong Connectivity, `k`-Geodecity,
    Self-Converseness, and Pairwise Non-Isomorphism of the `n = kr + 1` Extremal Models -/

lemma card_extremalIdx {r : ℕ} (hr : 2 ≤ r) : Fintype.card (ExtremalIdx r) = 2 * r := by
  simp only [ExtremalIdx, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
  omega

lemma card_option_extremalIdx {r : ℕ} (hr : 2 ≤ r) :
    Fintype.card (Option (ExtremalIdx r)) = 2 * r + 1 := by
  rw [Fintype.card_option, card_extremalIdx hr]

lemma card_option_fin_prod (r k : ℕ) :
    Fintype.card (Option (Fin r × Fin k)) = k * r + 1 := by
  simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  ring

lemma targetSize_kr_plus_one {k r : ℕ} (hk : 2 ≤ k) :
    targetSize (k * r + 1) k = r ^ 2 + (k - 2) * r + 2 := by
  have hdiv : (k * r + 1) / k = r := by
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
  have hmod : (k * r + 1) % k = 1 := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  unfold targetSize
  rw [hdiv, hmod]

/-! ### Bidegrees and Edge Counts of `B_krt`, `C_kr`, `D_kr`, `A_2r` -/

/-- Exact out-degree of every vertex of `B_krt k r t` (`0 ≤ t < r`, `k ≥ 2`). -/
lemma B_krt_outDeg {k r t : ℕ} (hk : 2 ≤ k) (hr : 2 ≤ r) (ht : t < r)
    (v : Option (Fin r × Fin k)) :
    (B_krt k r t).outDeg v = match v with
      | none => r - t
      | some (i, j) =>
          if j.val + 1 < k then 1
          else if i.val = 0 then t + 1
          else r - 1 := by
  classical
  unfold outDeg
  cases v with
  | none =>
      have hcard_f : ((Finset.univ : Finset (Fin r)).filter fun i' : Fin r => i'.val = 0 ∨ t < i'.val).card = r - t := by
        have hcomp : ((Finset.univ : Finset (Fin r)).filter fun i' : Fin r => 1 ≤ i'.val ∧ i'.val ≤ t).card = t := by
          conv_rhs => rw [← Fintype.card_fin t, ← Finset.card_univ]
          refine Finset.card_bij (fun i' hi' => (⟨i'.val - 1, by
              have := (Finset.mem_filter.mp hi').2; omega⟩ : Fin t))
            (fun _ _ => Finset.mem_univ _)
            (fun a ha b hb h => by
              have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
              have hv := congrArg (Fin.val (n := t)) h; dsimp at hv; exact Fin.ext (by omega))
            (fun a _ => ⟨⟨a.val + 1, by have := a.isLt; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by have := a.isLt; dsimp; omega⟩,
              Fin.ext (by simp)⟩)
        have hunion : ((Finset.univ : Finset (Fin r)).filter fun i' : Fin r => i'.val = 0 ∨ t < i'.val) ∪
            ((Finset.univ : Finset (Fin r)).filter fun i' : Fin r => 1 ≤ i'.val ∧ i'.val ≤ t) = Finset.univ := by
          ext i'; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun _ => trivial, fun _ => by omega⟩
        have hdisj : Disjoint ((Finset.univ : Finset (Fin r)).filter fun i' : Fin r => i'.val = 0 ∨ t < i'.val)
            ((Finset.univ : Finset (Fin r)).filter fun i' : Fin r => 1 ≤ i'.val ∧ i'.val ≤ t) :=
          Finset.disjoint_left.mpr fun i' h1 h2 => by
            have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
        have hsum := congrArg Finset.card hunion
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_fin, hcomp] at hsum
        omega
      rw [← hcard_f]
      refine Finset.card_bij (fun w hw => match w with | some (i', _) => i' | none => ⟨0, by omega⟩) ?_ ?_ ?_
      · intro w hw; rw [mem_outN] at hw
        cases w with
        | none => exact False.elim hw
        | some p => exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw.2⟩
      · intro w₁ hw₁ w₂ hw₂ h; rw [mem_outN] at hw₁ hw₂
        cases w₁ with
        | none => exact False.elim hw₁
        | some p₁ =>
            cases w₂ with
            | none => exact False.elim hw₂
            | some p₂ =>
                dsimp at h
                exact congrArg some (Prod.ext h (Fin.ext (hw₁.1.trans hw₂.1.symm)))
      · intro i' hi'
        exact ⟨some (i', ⟨0, by omega⟩), (mem_outN _ _ _).mpr ⟨rfl, (Finset.mem_filter.mp hi').2⟩, rfl⟩
  | some p =>
      rcases p with ⟨i, j⟩
      by_cases hlt : j.val + 1 < k
      · simp only [hlt, ↓reduceIte]
        have hset : (B_krt k r t).outN (some (i, j)) = {some (i, ⟨j.val + 1, hlt⟩)} := by
          ext w; rw [mem_outN, Finset.mem_singleton]
          cases w with
          | none =>
              constructor
              · rintro ⟨_, hend⟩; omega
              · intro h; cases h
          | some q =>
              rcases q with ⟨i', j'⟩
              constructor
              · rintro (⟨rfl, hstep⟩ | ⟨_, hend, _, _⟩)
                · exact congrArg some (Prod.ext rfl (Fin.ext hstep))
                · omega
              · intro h; injection h with h'; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
                exact Or.inl ⟨rfl, rfl⟩
        rw [hset, Finset.card_singleton]
      · simp only [hlt, ↓reduceIte]
        have hend : j.val + 1 = k := by have := j.isLt; omega
        by_cases hi0 : i.val = 0
        · simp only [hi0, ↓reduceIte]
          have hcard_t : ((Finset.univ : Finset (Fin r)).filter fun i' : Fin r => 1 ≤ i'.val ∧ i'.val ≤ t).card = t := by
            conv_rhs => rw [← Fintype.card_fin t, ← Finset.card_univ]
            refine Finset.card_bij (fun i' hi' => (⟨i'.val - 1, by have := (Finset.mem_filter.mp hi').2; omega⟩ : Fin t))
              (fun _ _ => Finset.mem_univ _)
              (fun a ha b hb h => by
                have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
                have hv := congrArg (Fin.val (n := t)) h; dsimp at hv; exact Fin.ext (by omega))
              (fun a _ => ⟨⟨a.val + 1, by have := a.isLt; omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by have := a.isLt; dsimp; omega⟩,
                Fin.ext (by simp)⟩)
          have hset : (B_krt k r t).outN (some (i, j)) =
              insert none (((Finset.univ : Finset (Fin r)).filter fun i' : Fin r => 1 ≤ i'.val ∧ i'.val ≤ t).image
                fun i' => some (i', ⟨0, by omega⟩)) := by
            ext w; rw [mem_outN, Finset.mem_insert, Finset.mem_image]
            cases w with
            | none => simp [B_krt, hi0, hend]
            | some q =>
                rcases q with ⟨i', j'⟩
                constructor
                · rintro (⟨rfl, hstep⟩ | ⟨hne, _, hj'0, hbranch⟩)
                  · have := j'.isLt; omega
                  · right
                    have hbr : 1 ≤ i'.val ∧ i'.val ≤ t := hbranch.resolve_left (not_not.mpr hi0)
                    exact ⟨i', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbr⟩,
                      congrArg some (Prod.ext rfl (Fin.ext hj'0.symm))⟩
                · rintro (h | ⟨i'', hi'', heq⟩)
                  · cases h
                  · injection heq with h'; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
                    have hbr := (Finset.mem_filter.mp hi'').2
                    exact Or.inr ⟨fun he => by rw [he] at hi0; omega, hend, rfl, Or.inr hbr⟩
          rw [hset, Finset.card_insert_of_notMem (by simp),
            Finset.card_image_of_injective _ (fun a b h => by injection h with h'; exact (Prod.mk.inj h').1),
            hcard_t]
        · simp only [hi0, ↓reduceIte]
          have hcard_ne : ((Finset.univ : Finset (Fin r)).filter fun i' : Fin r => i' ≠ i).card = r - 1 := by
            have : ((Finset.univ : Finset (Fin r)).filter fun i' : Fin r => i' ≠ i) = Finset.univ.erase i := by
              ext i'; simp [Finset.mem_erase]
            rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          rw [← hcard_ne]
          refine Finset.card_bij (fun w hw => match w with | some (i', _) => i' | none => i) ?_ ?_ ?_
          · intro w hw; rw [mem_outN] at hw
            cases w with
            | none => exact absurd hw.1 hi0
            | some q =>
                rcases q with ⟨i', j'⟩
                rcases hw with ⟨rfl, hstep⟩ | ⟨hne, _, _, _⟩
                · have := j'.isLt; omega
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne.symm⟩
          · intro w₁ hw₁ w₂ hw₂ h; rw [mem_outN] at hw₁ hw₂
            cases w₁ with
            | none => exact absurd hw₁.1 hi0
            | some p₁ =>
                cases w₂ with
                | none => exact absurd hw₂.1 hi0
                | some p₂ =>
                    dsimp at h
                    have h01 : p₁.2.val = 0 := by
                      rcases hw₁ with ⟨_, hs⟩ | ⟨_, _, h0, _⟩
                      · have := p₁.2.isLt; omega
                      · exact h0
                    have h02 : p₂.2.val = 0 := by
                      rcases hw₂ with ⟨_, hs⟩ | ⟨_, _, h0, _⟩
                      · have := p₂.2.isLt; omega
                      · exact h0
                    exact congrArg some (Prod.ext h (Fin.ext (h01.trans h02.symm)))
          · intro i' hi'
            have hne : i' ≠ i := (Finset.mem_filter.mp hi').2
            exact ⟨some (i', ⟨0, by omega⟩),
              (mem_outN _ _ _).mpr (Or.inr ⟨hne.symm, hend, rfl, Or.inl hi0⟩), rfl⟩

/-- Exact in-degree of every vertex of `B_krt k r t` (`0 ≤ t < r`, `k ≥ 2`). -/
lemma B_krt_inDeg {k r t : ℕ} (hk : 2 ≤ k) (hr : 2 ≤ r) (_ht : t < r)
    (v : Option (Fin r × Fin k)) :
    (B_krt k r t).inDeg v = match v with
      | none => 1
      | some (i, j) =>
          if 0 < j.val then 1
          else if i.val = 0 then r
          else r - 1 := by
  classical
  unfold inDeg
  cases v with
  | none =>
      have hset : (B_krt k r t).inN none = {some (⟨0, by omega⟩, ⟨k - 1, by omega⟩)} := by
        ext u; rw [mem_inN, Finset.mem_singleton]
        cases u with
        | none => simp [B_krt]
        | some p =>
            rcases p with ⟨i, j⟩
            constructor
            · rintro ⟨hi0, hend⟩
              exact congrArg some (Prod.ext (Fin.ext hi0) (Fin.ext (by dsimp; omega)))
            · intro h; injection h with h'; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
              exact ⟨rfl, by dsimp; omega⟩
      rw [hset, Finset.card_singleton]
  | some p =>
      rcases p with ⟨i, j⟩
      by_cases hpos : 0 < j.val
      · simp only [hpos, ↓reduceIte]
        have hset : (B_krt k r t).inN (some (i, j)) = {some (i, ⟨j.val - 1, by have := j.isLt; omega⟩)} := by
          ext u; rw [mem_inN, Finset.mem_singleton]
          cases u with
          | none =>
              constructor
              · rintro ⟨hj0, _⟩; omega
              · intro h; cases h
          | some q =>
              rcases q with ⟨i', j'⟩
              constructor
              · rintro (⟨rfl, hstep⟩ | ⟨_, _, hj0, _⟩)
                · exact congrArg some (Prod.ext rfl (Fin.ext (by dsimp; omega)))
                · omega
              · intro h; injection h with h'; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
                exact Or.inl ⟨rfl, by dsimp; omega⟩
        rw [hset, Finset.card_singleton]
      · simp only [hpos, ↓reduceIte]
        have hj0 : j.val = 0 := by omega
        by_cases hi0 : i.val = 0
        · simp only [hi0, ↓reduceIte]
          -- Every `i' ≠ 0` sends `(i', k - 1) → (0, 0)`, PLUS `none → (0, 0)`: total `r`!
          have hset : (B_krt k r t).inN (some (i, j)) =
              insert none (((Finset.univ : Finset (Fin r)).filter fun i' : Fin r => i' ≠ i).image
                fun i' => some (i', ⟨k - 1, by omega⟩)) := by
            ext u; rw [mem_inN, Finset.mem_insert, Finset.mem_image]
            cases u with
            | none => simp [B_krt, hj0, hi0]
            | some q =>
                rcases q with ⟨i', j'⟩
                constructor
                · rintro (⟨rfl, hstep⟩ | ⟨hne, hend, _, _⟩)
                  · omega
                  · right
                    exact ⟨i', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩,
                      congrArg some (Prod.ext rfl (Fin.ext (by dsimp; omega)))⟩
                · rintro (h | ⟨i'', hi'', heq⟩)
                  · cases h
                  · injection heq with h'; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
                    have hne : i'' ≠ i := (Finset.mem_filter.mp hi'').2
                    exact Or.inr ⟨hne, by dsimp; omega, hj0, Or.inl (fun h0 => hne (Fin.ext (h0.trans hi0.symm)))⟩
          have hcard_ne : ((Finset.univ : Finset (Fin r)).filter fun i' : Fin r => i' ≠ i).card = r - 1 := by
            have : ((Finset.univ : Finset (Fin r)).filter fun i' : Fin r => i' ≠ i) = Finset.univ.erase i := by
              ext i'; simp [Finset.mem_erase]
            rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          rw [hset, Finset.card_insert_of_notMem (by simp),
            Finset.card_image_of_injective _ (fun a b h => by injection h with h'; exact (Prod.mk.inj h').1),
            hcard_ne]
          omega
        · simp only [hi0, ↓reduceIte]
          -- If `i.val ≤ t`: `(i', k - 1)` for all `i' ≠ i` (`r - 1` arcs, none does not send).
          -- If `t < i.val`: `(i', k - 1)` for `i' ∉ {0, i}` (`r - 2` arcs) + `none` (`1` arc) = `r - 1`!
          have hcard_ne : ((Finset.univ : Finset (Fin r)).filter fun i' : Fin r => i' ≠ i).card = r - 1 := by
            have : ((Finset.univ : Finset (Fin r)).filter fun i' : Fin r => i' ≠ i) = Finset.univ.erase i := by
              ext i'; simp [Finset.mem_erase]
            rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          rw [← hcard_ne]
          refine Finset.card_bij (fun u _ => match u with | some (i', _) => i' | none => ⟨0, by omega⟩) ?_ ?_ ?_
          · intro u hu; rw [mem_inN] at hu
            cases u with
            | none => exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hi0 (congrArg Fin.val h).symm⟩
            | some q =>
                rcases q with ⟨i', j'⟩
                rcases hu with ⟨rfl, hstep⟩ | ⟨hne, _, _, _⟩
                · omega
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
          · intro u₁ hu₁ u₂ hu₂ h; rw [mem_inN] at hu₁ hu₂
            cases u₁ with
            | none =>
                cases u₂ with
                | none => rfl
                | some q₂ =>
                    dsimp at h
                    have hq20 : q₂.1.val = 0 := congrArg Fin.val h.symm
                    rcases hu₂ with ⟨rfl, _⟩ | ⟨_, _, _, hbr⟩
                    · omega
                    · rcases hbr with hne0 | ⟨_, hle⟩
                      · exact absurd hq20 hne0
                      · rcases hu₁.2 with h0 | hgt
                        · exact absurd h0 hi0
                        · omega
            | some q₁ =>
                cases u₂ with
                | none =>
                    dsimp at h
                    have hq10 : q₁.1.val = 0 := congrArg Fin.val h
                    rcases hu₁ with ⟨rfl, _⟩ | ⟨_, _, _, hbr⟩
                    · omega
                    · rcases hbr with hne0 | ⟨_, hle⟩
                      · exact absurd hq10 hne0
                      · rcases hu₂.2 with h0 | hgt
                        · exact absurd h0 hi0
                        · omega
                | some q₂ =>
                    dsimp at h
                    have h1 : q₁.2.val + 1 = k := by
                      rcases hu₁ with ⟨_, hs⟩ | ⟨_, he, _, _⟩
                      · omega
                      · exact he
                    have h2 : q₂.2.val + 1 = k := by
                      rcases hu₂ with ⟨_, hs⟩ | ⟨_, he, _, _⟩
                      · omega
                      · exact he
                    exact congrArg some (Prod.ext h (Fin.ext (by omega)))
          · intro i' hi'
            have hne : i' ≠ i := (Finset.mem_filter.mp hi').2
            by_cases hi'0 : i'.val = 0
            · by_cases hit : i.val ≤ t
              · refine ⟨some (i', ⟨k - 1, by omega⟩),
                  (mem_inN _ _ _).mpr (Or.inr ⟨hne, by dsimp; omega, hj0, Or.inr ⟨by omega, hit⟩⟩), rfl⟩
              · refine ⟨none, (mem_inN _ _ _).mpr ⟨hj0, Or.inr (by omega)⟩, Fin.ext hi'0.symm⟩
            · refine ⟨some (i', ⟨k - 1, by omega⟩),
                (mem_inN _ _ _).mpr (Or.inr ⟨hne, by dsimp; omega, hj0, Or.inl hi'0⟩), rfl⟩

lemma B_krt_edgeCount {k r t : ℕ} (hk : 2 ≤ k) (hr : 2 ≤ r) (ht : t < r) :
    (B_krt k r t).edgeCount = targetSize (k * r + 1) k := by
  rw [targetSize_kr_plus_one hk, edgeCount_eq_sum_outDeg, Fintype.sum_option, Fintype.sum_prod_type]
  simp_rw [B_krt_outDeg hk hr ht]
  have hsum_j : ∀ i : Fin r,
      (∑ j : Fin k, if j.val + 1 < k then 1 else if i.val = 0 then t + 1 else r - 1) =
      (k - 1) + (if i.val = 0 then t + 1 else r - 1) := by
    intro i
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [Fin.sum_univ_castSucc]
    have h1 : (∑ j : Fin k', if (j.castSucc : Fin (k' + 1)).val + 1 < k' + 1 then 1
        else if i.val = 0 then t + 1 else r - 1) = k' := by
      calc _ = ∑ _j : Fin k', 1 := Finset.sum_congr rfl fun j _ => by
              simp only [Fin.val_castSucc, show j.val + 1 < k' + 1 by have := j.isLt; omega, ↓reduceIte]
        _ = k' := by simp
    have h2 : (if (Fin.last k').val + 1 < k' + 1 then 1 else if i.val = 0 then t + 1 else r - 1) =
        (if i.val = 0 then t + 1 else r - 1) := by
      dsimp [Fin.last]; simp
    rw [h1, h2, Nat.add_sub_cancel]
  simp_rw [hsum_j, Finset.sum_add_distrib]
  have h1 : (∑ _i : Fin r, (k - 1)) = r * (k - 1) := by simp
  have h2 : (∑ i : Fin r, if i.val = 0 then t + 1 else r - 1) = (t + 1) + (r - 1) * (r - 1) := by
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.add_sub_cancel]
  rw [h1, h2]
  have hk1 : 1 ≤ k := by omega
  have hr1 : 1 ≤ r := by omega
  have ht_le : t ≤ r := le_of_lt ht
  zify [hk, hk1, hr1, ht_le]; ring

/-- Exact out-degree of every vertex of `C_kr k r` (`r ≥ 3`, `k ≥ 2`). -/
lemma C_kr_outDeg {k r : ℕ} (hk : 2 ≤ k) (hr : 3 ≤ r) (v : Option (Fin r × Fin k)) :
    (C_kr k r).outDeg v = match v with
      | none => r - 1
      | some (i, j) =>
          if j.val + 1 < k then 1
          else if i.val = 0 then 2
          else r - 1 := by
  classical
  unfold outDeg
  cases v with
  | none =>
      have hcard_ne : ((Finset.univ : Finset (Fin r)).filter fun i' : Fin r => i'.val ≠ 1).card = r - 1 := by
        have : ((Finset.univ : Finset (Fin r)).filter fun i' : Fin r => i'.val ≠ 1) = Finset.univ.erase ⟨1, by omega⟩ := by
          ext i'; simp [Finset.mem_erase, Fin.ext_iff]
        rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      rw [← hcard_ne]
      refine Finset.card_bij (fun w _ => match w with | some (i', _) => i' | none => ⟨1, by omega⟩) ?_ ?_ ?_
      · intro w hw; rw [mem_outN] at hw
        cases w with
        | none => exact False.elim hw
        | some q => exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw.2⟩
      · intro w₁ hw₁ w₂ hw₂ h; rw [mem_outN] at hw₁ hw₂
        cases w₁ with
        | none => exact False.elim hw₁
        | some p₁ =>
            cases w₂ with
            | none => exact False.elim hw₂
            | some p₂ =>
                dsimp at h; exact congrArg some (Prod.ext h (Fin.ext (hw₁.1.trans hw₂.1.symm)))
      · intro i' hi'
        exact ⟨some (i', ⟨0, by omega⟩), (mem_outN _ _ _).mpr ⟨rfl, (Finset.mem_filter.mp hi').2⟩, rfl⟩
  | some p =>
      rcases p with ⟨i, j⟩
      by_cases hlt : j.val + 1 < k
      · simp only [hlt, ↓reduceIte]
        have hset : (C_kr k r).outN (some (i, j)) = {some (i, ⟨j.val + 1, hlt⟩)} := by
          ext w; rw [mem_outN, Finset.mem_singleton]
          cases w with
          | none =>
              constructor
              · rintro ⟨_, he⟩; omega
              · intro h; cases h
          | some q =>
              rcases q with ⟨i', j'⟩
              constructor
              · rintro (⟨rfl, hs⟩ | ⟨_, _, he, _⟩ | ⟨_, _, he, _⟩ | ⟨_, _, _, he, _⟩)
                · exact congrArg some (Prod.ext rfl (Fin.ext hs))
                · omega
                · omega
                · omega
              · intro h; injection h with h'; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
                exact Or.inl ⟨rfl, rfl⟩
        rw [hset, Finset.card_singleton]
      · simp only [hlt, ↓reduceIte]
        have hend : j.val + 1 = k := by have := j.isLt; omega
        by_cases hi0 : i.val = 0
        · simp only [hi0, ↓reduceIte]
          have hset : (C_kr k r).outN (some (i, j)) = {none, some (⟨1, by omega⟩, ⟨0, by omega⟩)} := by
            ext w; rw [mem_outN, Finset.mem_insert, Finset.mem_singleton]
            cases w with
            | none => simp [C_kr, hi0, hend]
            | some q =>
                rcases q with ⟨i', j'⟩
                constructor
                · rintro (⟨rfl, hs⟩ | ⟨_, hi'1, _, hj'0⟩ | ⟨h1, _, _, _⟩ | ⟨_, hne0, _, _, _⟩)
                  · have := j'.isLt; omega
                  · right; exact congrArg some (Prod.ext (Fin.ext hi'1) (Fin.ext hj'0))
                  · omega
                  · exact absurd hi0 hne0
                · rintro (h | h)
                  · cases h
                  · injection h with h'; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
                    exact Or.inr (Or.inl ⟨hi0, rfl, hend, rfl⟩)
          rw [hset, Finset.card_pair (by simp)]
        · simp only [hi0, ↓reduceIte]
          have hcard_ne : ((Finset.univ : Finset (Fin r)).filter fun i' : Fin r => i' ≠ i).card = r - 1 := by
            have : ((Finset.univ : Finset (Fin r)).filter fun i' : Fin r => i' ≠ i) = Finset.univ.erase i := by
              ext i'; simp [Finset.mem_erase]
            rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          rw [← hcard_ne]
          refine Finset.card_bij (fun w _ => match w with | some (i', _) => i' | none => i) ?_ ?_ ?_
          · intro w hw; rw [mem_outN] at hw
            cases w with
            | none => exact absurd hw.1 hi0
            | some q =>
                rcases q with ⟨i', j'⟩
                rcases hw with ⟨rfl, hs⟩ | ⟨h0, _, _, _⟩ | ⟨hi1, hi'0, _, _⟩ | ⟨hne, _, _, _, _⟩
                · have := j'.isLt; omega
                · exact absurd h0 hi0
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => by dsimp at h; subst h; omega⟩
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne.symm⟩
          · intro w₁ hw₁ w₂ hw₂ h; rw [mem_outN] at hw₁ hw₂
            cases w₁ with
            | none => exact absurd hw₁.1 hi0
            | some p₁ =>
                cases w₂ with
                | none => exact absurd hw₂.1 hi0
                | some p₂ =>
                    dsimp at h
                    have hj_det : ∀ q : Fin r × Fin k, (C_kr k r).adj (some (i, j)) (some q) →
                        q.2.val = if i.val = 1 ∧ q.1.val = 0 then 1 else 0 := by
                      rintro ⟨i', j'⟩ hadj
                      rcases hadj with ⟨rfl, hs⟩ | ⟨h0, _, _, _⟩ | ⟨hi1, hi'0, _, hj1⟩ | ⟨_, _, hnot, _, hj0⟩
                      · have := j'.isLt; omega
                      · exact absurd h0 hi0
                      · simp [hi1, hi'0, hj1]
                      · simp [hnot, hj0]
                    have h1 := hj_det p₁ hw₁
                    have h2 := hj_det p₂ hw₂
                    rw [h] at h1
                    exact congrArg some (Prod.ext h (Fin.ext (h1.trans h2.symm)))
          · intro i' hi'
            have hne : i' ≠ i := (Finset.mem_filter.mp hi').2
            by_cases h10 : i.val = 1 ∧ i'.val = 0
            · exact ⟨some (i', ⟨1, by omega⟩),
                (mem_outN _ _ _).mpr (Or.inr (Or.inr (Or.inl ⟨h10.1, h10.2, hend, rfl⟩))), rfl⟩
            · exact ⟨some (i', ⟨0, by omega⟩),
                (mem_outN _ _ _).mpr (Or.inr (Or.inr (Or.inr ⟨hne.symm, hi0, h10, hend, rfl⟩))), rfl⟩

/-- Exact in-degree of every vertex of `C_kr k r` (`r ≥ 3`, `k ≥ 2`). -/
lemma C_kr_inDeg {k r : ℕ} (hk : 2 ≤ k) (hr : 3 ≤ r) (v : Option (Fin r × Fin k)) :
    (C_kr k r).inDeg v = match v with
      | none => 1
      | some (i, j) =>
          if j.val = 0 then r - 1
          else if i.val = 0 ∧ j.val = 1 then 2
          else 1 := by
  classical
  unfold inDeg
  cases v with
  | none =>
      have hset : (C_kr k r).inN none = {some (⟨0, by omega⟩, ⟨k - 1, by omega⟩)} := by
        ext u; rw [mem_inN, Finset.mem_singleton]
        cases u with
        | none => simp [C_kr]
        | some p =>
            rcases p with ⟨i, j⟩
            constructor
            · rintro ⟨hi0, hend⟩; exact congrArg some (Prod.ext (Fin.ext hi0) (Fin.ext (by dsimp; omega)))
            · intro h; injection h with h'; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
              exact ⟨rfl, by dsimp; omega⟩
      rw [hset, Finset.card_singleton]
  | some p =>
      rcases p with ⟨i, j⟩
      by_cases hj0 : j.val = 0
      · simp only [hj0, ↓reduceIte]
        have hcard_ne : ((Finset.univ : Finset (Fin r)).filter fun i' : Fin r => i' ≠ i).card = r - 1 := by
          have : ((Finset.univ : Finset (Fin r)).filter fun i' : Fin r => i' ≠ i) = Finset.univ.erase i := by
            ext i'; simp [Finset.mem_erase]
          rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        rw [← hcard_ne]
        by_cases hi0 : i.val = 0
        · -- `i = 0, j = 0`: receives from `none` + `(i', k - 1)` for `i' ≥ 2` (`r - 2 + 1 = r - 1`)!
          refine Finset.card_bij (fun u _ => match u with | some (i', _) => i' | none => ⟨1, by omega⟩) ?_ ?_ ?_
          · intro u hu; rw [mem_inN] at hu
            cases u with
            | none => exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => by rw [← h] at hi0; dsimp at hi0; omega⟩
            | some q =>
                rcases q with ⟨i', j'⟩
                rcases hu with ⟨rfl, hs⟩ | ⟨_, h1, _, _⟩ | ⟨_, _, _, h1⟩ | ⟨hne, _, _, _, _⟩
                · omega
                · omega
                · omega
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
          · intro u₁ hu₁ u₂ hu₂ h; rw [mem_inN] at hu₁ hu₂
            cases u₁ with
            | none =>
                cases u₂ with
                | none => rfl
                | some q₂ =>
                    dsimp at h
                    have hq21 : q₂.1.val = 1 := congrArg Fin.val h.symm
                    rcases hu₂ with ⟨rfl, _⟩ | ⟨_, h1, _, _⟩ | ⟨_, _, _, h1⟩ | ⟨_, _, hnot, _, _⟩
                    · omega
                    · omega
                    · omega
                    · exact absurd ⟨hq21, hi0⟩ hnot
            | some q₁ =>
                cases u₂ with
                | none =>
                    dsimp at h
                    have hq11 : q₁.1.val = 1 := congrArg Fin.val h
                    rcases hu₁ with ⟨rfl, _⟩ | ⟨_, h1, _, _⟩ | ⟨_, _, _, h1⟩ | ⟨_, _, hnot, _, _⟩
                    · omega
                    · omega
                    · omega
                    · exact absurd ⟨hq11, hi0⟩ hnot
                | some q₂ =>
                    dsimp at h
                    have h1 : q₁.2.val + 1 = k := by
                      rcases hu₁ with ⟨_, _⟩ | ⟨_, h1, _, _⟩ | ⟨_, _, _, h1⟩ | ⟨_, _, _, he, _⟩
                      · omega
                      · omega
                      · omega
                      · exact he
                    have h2 : q₂.2.val + 1 = k := by
                      rcases hu₂ with ⟨_, _⟩ | ⟨_, h1, _, _⟩ | ⟨_, _, _, h1⟩ | ⟨_, _, _, he, _⟩
                      · omega
                      · omega
                      · omega
                      · exact he
                    exact congrArg some (Prod.ext h (Fin.ext (by omega)))
          · intro i' hi'
            have hne : i' ≠ i := (Finset.mem_filter.mp hi').2
            by_cases hi'1 : i'.val = 1
            · exact ⟨none, (mem_inN _ _ _).mpr ⟨hj0, by omega⟩, Fin.ext hi'1.symm⟩
            · refine ⟨some (i', ⟨k - 1, by omega⟩),
                (mem_inN _ _ _).mpr (Or.inr (Or.inr (Or.inr ⟨hne,
                  fun h0 => hne (Fin.ext (h0.trans hi0.symm)),
                  fun ⟨h1, _⟩ => hi'1 h1, by dsimp; omega, hj0⟩))), rfl⟩
        · -- `i ≠ 0, j = 0`:
          -- If `i = 1`: receives from `(i', k - 1)` for all `i' ≠ 1` (`r - 1`)!
          -- If `i ≥ 2`: receives from `none` + `(i', k - 1)` for `i' ∉ {0, i}` (`r - 1`)!
          refine Finset.card_bij (fun u _ => match u with | some (i', _) => i' | none => ⟨0, by omega⟩) ?_ ?_ ?_
          · intro u hu; rw [mem_inN] at hu
            cases u with
            | none => exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hi0 (congrArg Fin.val h).symm⟩
            | some q =>
                rcases q with ⟨i', j'⟩
                rcases hu with ⟨rfl, _⟩ | ⟨h0, h1, _, _⟩ | ⟨_, _, _, h1⟩ | ⟨hne, _, _, _, _⟩
                · omega
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => by dsimp at h; subst h; omega⟩
                · omega
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
          · intro u₁ hu₁ u₂ hu₂ h; rw [mem_inN] at hu₁ hu₂
            cases u₁ with
            | none =>
                cases u₂ with
                | none => rfl
                | some q₂ =>
                    dsimp at h
                    have hq20 : q₂.1.val = 0 := congrArg Fin.val h.symm
                    rcases hu₂ with ⟨rfl, _⟩ | ⟨_, h1, _, _⟩ | ⟨_, _, _, h1⟩ | ⟨_, hne0, _, _, _⟩
                    · omega
                    · exact absurd h1 hu₁.2
                    · omega
                    · exact absurd hq20 hne0
            | some q₁ =>
                cases u₂ with
                | none =>
                    dsimp at h
                    have hq10 : q₁.1.val = 0 := congrArg Fin.val h
                    rcases hu₁ with ⟨rfl, _⟩ | ⟨_, h1, _, _⟩ | ⟨_, _, _, h1⟩ | ⟨_, hne0, _, _, _⟩
                    · omega
                    · exact absurd h1 hu₂.2
                    · omega
                    · exact absurd hq10 hne0
                | some q₂ =>
                    dsimp at h
                    have h1 : q₁.2.val + 1 = k := by
                      rcases hu₁ with ⟨_, _⟩ | ⟨_, _, he, _⟩ | ⟨_, _, _, h1⟩ | ⟨_, _, _, he, _⟩
                      · omega
                      · exact he
                      · omega
                      · exact he
                    have h2 : q₂.2.val + 1 = k := by
                      rcases hu₂ with ⟨_, _⟩ | ⟨_, _, he, _⟩ | ⟨_, _, _, h1⟩ | ⟨_, _, _, he, _⟩
                      · omega
                      · exact he
                      · omega
                      · exact he
                    exact congrArg some (Prod.ext h (Fin.ext (by omega)))
          · intro i' hi'
            have hne : i' ≠ i := (Finset.mem_filter.mp hi').2
            by_cases hi'0 : i'.val = 0
            · by_cases hi1 : i.val = 1
              · exact ⟨some (i', ⟨k - 1, by omega⟩),
                  (mem_inN _ _ _).mpr (Or.inr (Or.inl ⟨hi'0, hi1, by dsimp; omega, hj0⟩)), rfl⟩
              · exact ⟨none, (mem_inN _ _ _).mpr ⟨hj0, hi1⟩, Fin.ext hi'0.symm⟩
            · exact ⟨some (i', ⟨k - 1, by omega⟩),
                (mem_inN _ _ _).mpr (Or.inr (Or.inr (Or.inr ⟨hne, hi'0, fun ⟨_, h0⟩ => hi0 h0, by dsimp; omega, hj0⟩))), rfl⟩
      · simp only [hj0, ↓reduceIte]
        by_cases h01 : i.val = 0 ∧ j.val = 1
        · simp only [h01, and_self, ↓reduceIte]
          have hset : (C_kr k r).inN (some (i, j)) =
              {some (i, ⟨0, by omega⟩), some (⟨1, by omega⟩, ⟨k - 1, by omega⟩)} := by
            ext u; rw [mem_inN, Finset.mem_insert, Finset.mem_singleton]
            cases u with
            | none =>
                constructor
                · rintro ⟨h0, _⟩; omega
                · intro h; simp at h
            | some q =>
                rcases q with ⟨i', j'⟩
                constructor
                · rintro (⟨rfl, hs⟩ | ⟨_, _, _, h0⟩ | ⟨hi'1, _, he, _⟩ | ⟨_, _, _, _, h0⟩)
                  · left; exact congrArg some (Prod.ext rfl (Fin.ext (by dsimp; omega)))
                  · omega
                  · right; exact congrArg some (Prod.ext (Fin.ext hi'1) (Fin.ext (by dsimp; omega)))
                  · omega
                · rintro (h | h)
                  · injection h with h'; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
                    exact Or.inl ⟨rfl, by dsimp; omega⟩
                  · injection h with h'; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
                    exact Or.inr (Or.inr (Or.inl ⟨rfl, h01.1, by dsimp; omega, h01.2⟩))
          rw [hset, Finset.card_pair]
          intro h; injection h with h'; have := congrArg (fun q : Fin r × Fin k => q.1.val) h'; dsimp at this; omega
        · simp only [h01, ↓reduceIte]
          have hset : (C_kr k r).inN (some (i, j)) = {some (i, ⟨j.val - 1, by have := j.isLt; omega⟩)} := by
            ext u; rw [mem_inN, Finset.mem_singleton]
            cases u with
            | none =>
                constructor
                · rintro ⟨h0, _⟩; omega
                · intro h; cases h
            | some q =>
                rcases q with ⟨i', j'⟩
                constructor
                · rintro (⟨rfl, hs⟩ | ⟨_, _, _, h0⟩ | ⟨_, hi0, _, hj1⟩ | ⟨_, _, _, _, h0⟩)
                  · exact congrArg some (Prod.ext rfl (Fin.ext (by dsimp; omega)))
                  · omega
                  · exact absurd ⟨hi0, hj1⟩ h01
                  · omega
                · intro h; injection h with h'; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
                  exact Or.inl ⟨rfl, by dsimp; omega⟩
          rw [hset, Finset.card_singleton]

lemma C_kr_edgeCount {k r : ℕ} (hk : 2 ≤ k) (hr : 3 ≤ r) :
    (C_kr k r).edgeCount = targetSize (k * r + 1) k := by
  rw [targetSize_kr_plus_one hk, edgeCount_eq_sum_outDeg, Fintype.sum_option, Fintype.sum_prod_type]
  simp_rw [C_kr_outDeg hk hr]
  have hsum_j : ∀ i : Fin r,
      (∑ j : Fin k, if j.val + 1 < k then 1 else if i.val = 0 then 2 else r - 1) =
      (k - 1) + (if i.val = 0 then 2 else r - 1) := by
    intro i
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [Fin.sum_univ_castSucc]
    have h1 : (∑ j : Fin k', if (j.castSucc : Fin (k' + 1)).val + 1 < k' + 1 then 1
        else if i.val = 0 then 2 else r - 1) = k' := by
      calc _ = ∑ _j : Fin k', 1 := Finset.sum_congr rfl fun j _ => by
              simp only [Fin.val_castSucc, show j.val + 1 < k' + 1 by have := j.isLt; omega, ↓reduceIte]
        _ = k' := by simp
    have h2 : (if (Fin.last k').val + 1 < k' + 1 then 1 else if i.val = 0 then 2 else r - 1) =
        (if i.val = 0 then 2 else r - 1) := by
      dsimp [Fin.last]; simp
    rw [h1, h2, Nat.add_sub_cancel]
  simp_rw [hsum_j, Finset.sum_add_distrib]
  have h1 : (∑ _i : Fin r, (k - 1)) = r * (k - 1) := by simp
  have h2 : (∑ i : Fin r, if i.val = 0 then 2 else r - 1) = 2 + (r - 1) * (r - 1) := by
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.add_sub_cancel]
  rw [h1, h2]
  have hk1 : 1 ≤ k := by omega
  have hr1 : 1 ≤ r := by omega
  zify [hk, hk1, hr1]; ring

/-- Exact out-degree of every vertex of `D_kr k r` (`r ≥ 3`, `k ≥ 2`). -/
lemma D_kr_outDeg {k r : ℕ} (hk : 2 ≤ k) (hr : 3 ≤ r) (v : Option (Fin r × Fin k)) :
    (D_kr k r).outDeg v = match v with
      | none => 2
      | some (_, j) => if j.val + 1 < k then 1 else r - 1 := by
  classical
  unfold outDeg
  cases v with
  | none =>
      have hset : (D_kr k r).outN none =
          {some (⟨0, by omega⟩, ⟨0, by omega⟩), some (⟨1, by omega⟩, ⟨0, by omega⟩)} := by
        ext w; rw [mem_outN, Finset.mem_insert, Finset.mem_singleton]
        cases w with
        | none => simp [D_kr]
        | some q =>
            rcases q with ⟨i', j'⟩
            constructor
            · rintro ⟨hlt, hj0⟩
              rcases Nat.eq_zero_or_pos i'.val with h0 | hp
              · left; exact congrArg some (Prod.ext (Fin.ext h0) (Fin.ext hj0))
              · right; exact congrArg some (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext hj0))
            · rintro (h | h) <;> (injection h with h'; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩; exact ⟨by dsimp; omega, rfl⟩)
      rw [hset, Finset.card_pair]
      intro h; injection h with h'; have := congrArg (fun q : Fin r × Fin k => q.1.val) h'; dsimp at this; omega
  | some p =>
      rcases p with ⟨i, j⟩
      by_cases hlt : j.val + 1 < k
      · simp only [hlt, ↓reduceIte]
        have hset : (D_kr k r).outN (some (i, j)) = {some (i, ⟨j.val + 1, hlt⟩)} := by
          ext w; rw [mem_outN, Finset.mem_singleton]
          cases w with
          | none =>
              constructor
              · rintro ⟨_, he⟩; omega
              · intro h; cases h
          | some q =>
              rcases q with ⟨i', j'⟩
              constructor
              · rintro (⟨rfl, hs⟩ | ⟨_, _, he, _⟩)
                · exact congrArg some (Prod.ext rfl (Fin.ext hs))
                · omega
              · intro h; injection h with h'; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
                exact Or.inl ⟨rfl, rfl⟩
        rw [hset, Finset.card_singleton]
      · simp only [hlt, ↓reduceIte]
        have hend : j.val + 1 = k := by have := j.isLt; omega
        have hcard_ne : ((Finset.univ : Finset (Fin r)).filter fun i' : Fin r => i' ≠ i).card = r - 1 := by
          have : ((Finset.univ : Finset (Fin r)).filter fun i' : Fin r => i' ≠ i) = Finset.univ.erase i := by
            ext i'; simp [Finset.mem_erase]
          rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        rw [← hcard_ne]
        let partner : Fin r := ⟨1 - i.val, by omega⟩
        refine Finset.card_bij (fun w _ => match w with | some (i', _) => i' | none => partner) ?_ ?_ ?_
        · intro w hw; rw [mem_outN] at hw
          cases w with
          | none =>
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => ?_⟩
              have := congrArg Fin.val h; dsimp [partner] at this; omega
          | some q =>
              rcases q with ⟨i', j'⟩
              rcases hw with ⟨rfl, hs⟩ | ⟨hne, _, _, _⟩
              · have := j'.isLt; omega
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne.symm⟩
        · intro w₁ hw₁ w₂ hw₂ h; rw [mem_outN] at hw₁ hw₂
          cases w₁ with
          | none =>
              cases w₂ with
              | none => rfl
              | some q₂ =>
                  dsimp at h
                  have hlt2 : q₂.1.val < 2 := by have := congrArg Fin.val h; dsimp [partner] at this; omega
                  rcases hw₂ with ⟨rfl, hs⟩ | ⟨_, hnot, _, _⟩
                  · have := q₂.2.isLt; omega
                  · exact absurd ⟨hw₁.1, hlt2⟩ hnot
          | some q₁ =>
              cases w₂ with
              | none =>
                  dsimp at h
                  have hlt1 : q₁.1.val < 2 := by have := congrArg Fin.val h; dsimp [partner] at this; omega
                  rcases hw₁ with ⟨rfl, hs⟩ | ⟨_, hnot, _, _⟩
                  · have := q₁.2.isLt; omega
                  · exact absurd ⟨hw₂.1, hlt1⟩ hnot
              | some q₂ =>
                  dsimp at h
                  have h01 : q₁.2.val = 0 := by
                    rcases hw₁ with ⟨_, hs⟩ | ⟨_, _, _, h0⟩
                    · have := q₁.2.isLt; omega
                    · exact h0
                  have h02 : q₂.2.val = 0 := by
                    rcases hw₂ with ⟨_, hs⟩ | ⟨_, _, _, h0⟩
                    · have := q₂.2.isLt; omega
                    · exact h0
                  exact congrArg some (Prod.ext h (Fin.ext (h01.trans h02.symm)))
        · intro i' hi'
          have hne : i' ≠ i := (Finset.mem_filter.mp hi').2
          by_cases hboth : i.val < 2 ∧ i'.val < 2
          · refine ⟨none, (mem_outN _ _ _).mpr ⟨hboth.1, hend⟩, Fin.ext ?_⟩
            dsimp [partner]; have hne_v : i'.val ≠ i.val := fun h => hne (Fin.ext h); omega
          · exact ⟨some (i', ⟨0, by omega⟩),
              (mem_outN _ _ _).mpr (Or.inr ⟨hne.symm, hboth, hend, rfl⟩), rfl⟩

lemma D_kr_edgeCount {k r : ℕ} (hk : 2 ≤ k) (hr : 3 ≤ r) :
    (D_kr k r).edgeCount = targetSize (k * r + 1) k := by
  rw [targetSize_kr_plus_one hk, edgeCount_eq_sum_outDeg, Fintype.sum_option, Fintype.sum_prod_type]
  simp_rw [D_kr_outDeg hk hr]
  have hsum_j : (∑ j : Fin k, if j.val + 1 < k then 1 else r - 1) = (k - 1) + (r - 1) := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [Fin.sum_univ_castSucc]
    have h1 : (∑ j : Fin k', if (j.castSucc : Fin (k' + 1)).val + 1 < k' + 1 then 1 else r - 1) = k' := by
      calc _ = ∑ _j : Fin k', 1 := Finset.sum_congr rfl fun j _ => by
              simp only [Fin.val_castSucc, show j.val + 1 < k' + 1 by have := j.isLt; omega, ↓reduceIte]
        _ = k' := by simp
    have h2 : (if (Fin.last k').val + 1 < k' + 1 then 1 else r - 1) = r - 1 := by
      dsimp [Fin.last]; simp
    rw [h1, h2, Nat.add_sub_cancel]
  simp_rw [hsum_j, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hk1 : 1 ≤ k := by omega
  have hr1 : 1 ≤ r := by omega
  zify [hk, hk1, hr1]; ring

/-- Exact out-degree of every vertex of `A_2r r` (`r ≥ 3`). -/
lemma A_2r_outDeg {r : ℕ} (hr : 3 ≤ r) (v : Option (Fin r × Fin 2)) :
    (A_2r r).outDeg v = match v with
      | none => 1
      | some (i, j) =>
          if j.val = 0 then (if i.val = 0 then 2 else 1)
          else r - 1 := by
  classical
  unfold outDeg
  cases v with
  | none =>
      have hset : (A_2r r).outN none = {some (⟨1, by omega⟩, ⟨1, by omega⟩)} := by
        ext w; rw [mem_outN, Finset.mem_singleton]
        cases w with
        | none => simp [A_2r]
        | some q =>
            rcases q with ⟨i', j'⟩
            constructor
            · rintro ⟨hi1, hj1⟩; exact congrArg some (Prod.ext (Fin.ext hi1) (Fin.ext hj1))
            · intro h; injection h with h'; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
      rw [hset, Finset.card_singleton]
  | some p =>
      rcases p with ⟨i, j⟩
      by_cases hj0 : j.val = 0
      · simp only [hj0, ↓reduceIte]
        by_cases hi0 : i.val = 0
        · simp only [hi0, ↓reduceIte]
          have hset : (A_2r r).outN (some (i, j)) = {none, some (i, ⟨1, by omega⟩)} := by
            ext w; rw [mem_outN, Finset.mem_insert, Finset.mem_singleton]
            cases w with
            | none => dsimp [A_2r]; simp [hi0, hj0]
            | some q =>
                rcases q with ⟨i', j'⟩
                constructor
                · rintro (⟨rfl, hs⟩ | ⟨_, he, _⟩)
                  · right; exact congrArg some (Prod.ext rfl (Fin.ext (by dsimp at hs ⊢; omega)))
                  · dsimp at he; omega
                · rintro (h | h)
                  · cases h
                  · injection h with h'; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
                    exact Or.inl ⟨rfl, by dsimp; omega⟩
          rw [hset, Finset.card_pair (by simp)]
        · simp only [hi0, ↓reduceIte]
          have hset : (A_2r r).outN (some (i, j)) = {some (i, ⟨1, by omega⟩)} := by
            ext w; rw [mem_outN, Finset.mem_singleton]
            cases w with
            | none => dsimp [A_2r]; simp [hi0]
            | some q =>
                rcases q with ⟨i', j'⟩
                constructor
                · rintro (⟨rfl, hs⟩ | ⟨_, he, _⟩)
                  · exact congrArg some (Prod.ext rfl (Fin.ext (by dsimp at hs ⊢; omega)))
                  · dsimp at he; omega
                · intro h; injection h with h'; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
                  exact Or.inl ⟨rfl, by dsimp; omega⟩
          rw [hset, Finset.card_singleton]
      · simp only [hj0, ↓reduceIte]
        have hj1 : j.val = 1 := by have := j.isLt; omega
        have hcard_ne : ((Finset.univ : Finset (Fin r)).filter fun i' : Fin r => i' ≠ i).card = r - 1 := by
          have : ((Finset.univ : Finset (Fin r)).filter fun i' : Fin r => i' ≠ i) = Finset.univ.erase i := by
            ext i'; simp [Finset.mem_erase]
          rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        rw [← hcard_ne]
        refine Finset.card_bij (fun w _ => match w with | some (i', _) => i' | none => i) ?_ ?_ ?_
        · intro w hw; rw [mem_outN] at hw
          cases w with
          | none => exact absurd hw.2 hj0
          | some q =>
              rcases q with ⟨i', j'⟩
              rcases hw with ⟨rfl, hs⟩ | ⟨hne, _, _⟩
              · have := j'.isLt; dsimp at hs; omega
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne.symm⟩
        · intro w₁ hw₁ w₂ hw₂ h; rw [mem_outN] at hw₁ hw₂
          cases w₁ with
          | none => exact absurd hw₁.2 hj0
          | some p₁ =>
              cases w₂ with
              | none => exact absurd hw₂.2 hj0
              | some p₂ =>
                  dsimp at h
                  have h01 : p₁.2.val = 0 := by
                    rcases hw₁ with ⟨_, hs⟩ | ⟨_, _, h0⟩
                    · have := p₁.2.isLt; dsimp at hs; omega
                    · exact h0
                  have h02 : p₂.2.val = 0 := by
                    rcases hw₂ with ⟨_, hs⟩ | ⟨_, _, h0⟩
                    · have := p₂.2.isLt; dsimp at hs; omega
                    · exact h0
                  exact congrArg some (Prod.ext h (Fin.ext (h01.trans h02.symm)))
        · intro i' hi'
          have hne : i' ≠ i := (Finset.mem_filter.mp hi').2
          exact ⟨some (i', ⟨0, by omega⟩),
            (mem_outN _ _ _).mpr (Or.inr ⟨hne.symm, by dsimp; omega, rfl⟩), rfl⟩

lemma A_2r_edgeCount {r : ℕ} (hr : 3 ≤ r) :
    (A_2r r).edgeCount = targetSize (2 * r + 1) 2 := by
  rw [targetSize_kr_plus_one (by omega), edgeCount_eq_sum_outDeg, Fintype.sum_option, Fintype.sum_prod_type]
  simp_rw [A_2r_outDeg hr]
  have hsum_j : ∀ i : Fin r,
      (∑ j : Fin 2, if j.val = 0 then (if i.val = 0 then 2 else 1) else r - 1) =
      (if i.val = 0 then 2 else 1) + (r - 1) := by
    intro i; rw [Fin.sum_univ_two]; simp
  simp_rw [hsum_j, Finset.sum_add_distrib]
  have h1 : (∑ i : Fin r, if i.val = 0 then 2 else 1) = 2 + (r - 1) := by
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    rw [Fin.sum_univ_succ]; simp
  have h2 : (∑ _i : Fin r, (r - 1)) = r * (r - 1) := by simp
  rw [h1, h2]
  have hr1 : 1 ≤ r := by omega
  zify [hr1]; ring

/-! ### Self-Converseness Isomorphisms (Step 5.3 Part 1) -/

private def involEquiv {α : Type} (f : α → α) (hf : ∀ x, f (f x) = x) : α ≃ α :=
  ⟨f, f, hf, hf⟩

/-- Flip equiv used for self-converseness of `B_krt k r 0` and `C_kr k r`:
    reverses `P_0` of order `k + 1` (`0 ↔ none`, `j ↔ k - j` for `1 ≤ j < k`)
    and reverses each `P_i` (`i ≥ 1`) of order `k` (`j ↔ k - 1 - j`). -/
private def flipChain0Equiv {k r : ℕ} (hk : 2 ≤ k) (hr : 2 ≤ r) :
    Option (Fin r × Fin k) ≃ Option (Fin r × Fin k) :=
  involEquiv (fun v => match v with
    | none => some (⟨0, by omega⟩, ⟨0, by omega⟩)
    | some (i, j) =>
        if i.val = 0 then
          if h0 : j.val = 0 then none
          else some (i, ⟨k - j.val, by omega⟩)
        else some (i, ⟨k - 1 - j.val, by have := j.isLt; omega⟩))
    (by
      intro v
      cases v with
      | none => simp
      | some p =>
          rcases p with ⟨i, j⟩
          by_cases hi0 : i.val = 0
          · by_cases hj0 : j.val = 0
            · simp only [hi0, hj0, ↓reduceIte, ↓reduceDIte]
              congr 1; exact Prod.ext (Fin.ext hi0.symm) (Fin.ext hj0.symm)
            · simp only [hi0, hj0, ↓reduceIte, ↓reduceDIte]
              have hne : k - j.val ≠ 0 := by have := j.isLt; omega
              simp only [hne, ↓reduceDIte]
              congr 1; exact Prod.ext rfl (Fin.ext (by have := j.isLt; dsimp; omega))
          · simp only [hi0, ↓reduceIte]
            congr 1; exact Prod.ext rfl (Fin.ext (by have := j.isLt; dsimp; omega)))

/-- Flip equiv fixing `none` and reversing every `P_i` (`j ↔ k - 1 - j`):
    gives self-converseness of `B_krt k r (r - 1)` and `D_kr k r`. -/
def flipFixNoneEquiv (k r : ℕ) : Option (Fin r × Fin k) ≃ Option (Fin r × Fin k) where
  toFun v := match v with
    | none => none
    | some (i, j) => some (i, ⟨k - 1 - j.val, by have := j.isLt; omega⟩)
  invFun v := match v with
    | none => none
    | some (i, j) => some (i, ⟨k - 1 - j.val, by have := j.isLt; omega⟩)
  left_inv v := by
    cases v with
    | none => rfl
    | some p =>
        rcases p with ⟨i, j⟩
        dsimp; congr 1; exact Prod.ext rfl (Fin.ext (by have := j.isLt; dsimp; omega))
  right_inv v := by
    cases v with
    | none => rfl
    | some p =>
        rcases p with ⟨i, j⟩
        dsimp; congr 1; exact Prod.ext rfl (Fin.ext (by have := j.isLt; dsimp; omega))

lemma B_krt_zero_self_converse {k r : ℕ} (hk : 2 ≤ k) (hr : 2 ≤ r) :
    Nonempty ((B_krt k r 0).Iso (B_krt k r 0).rev) := by
  let φ := flipChain0Equiv hk hr
  have hdir : ∀ u v, (B_krt k r 0).adj u v → (B_krt k r 0).adj (φ v) (φ u) := by
    intro u v hadj
    cases u with
    | none =>
        cases v with
        | none => exact False.elim hadj
        | some p =>
            rcases p with ⟨i', j'⟩
            rcases hadj with ⟨hj'0, hi'0 | hpos⟩
            · -- `none → some (0, 0)` flips to `none → some (0, 0)`!
              have hφv : φ (some (i', j')) = none := by simp [φ, flipChain0Equiv, involEquiv, hi'0, hj'0]
              have hφu : φ none = some (⟨0, by omega⟩, ⟨0, by omega⟩) := rfl
              rw [hφv, hφu]; exact ⟨rfl, Or.inl rfl⟩
            · -- `none → some (i', 0)` (`i' > 0`) flips to `some (i', k - 1) → some (0, 0)`!
              have hne0 : i'.val ≠ 0 := by omega
              have hφv : φ (some (i', j')) = some (i', ⟨k - 1, by omega⟩) := by
                simp only [φ, flipChain0Equiv, involEquiv, Equiv.coe_fn_mk, hne0, ↓reduceIte]
                congr 1; exact Prod.ext rfl (Fin.ext (by dsimp; omega))
              have hφu : φ none = some (⟨0, by omega⟩, ⟨0, by omega⟩) := rfl
              rw [hφv, hφu]
              exact Or.inr ⟨fun h => hne0 (congrArg Fin.val h), by dsimp; omega, rfl, Or.inl hne0⟩
    | some p =>
        rcases p with ⟨i, j⟩
        cases v with
        | none =>
            rcases hadj with ⟨hi0, hend⟩
            have hne0 : j.val ≠ 0 := by omega
            have hφu : φ (some (i, j)) = some (i, ⟨1, by omega⟩) := by
              simp only [φ, flipChain0Equiv, involEquiv, Equiv.coe_fn_mk, hi0, ↓reduceIte, hne0, ↓reduceDIte]
              congr 1; exact Prod.ext rfl (Fin.ext (by dsimp; omega))
            have hφv : φ none = some (⟨0, by omega⟩, ⟨0, by omega⟩) := rfl
            rw [hφv, hφu]
            exact Or.inl ⟨Fin.ext hi0.symm, rfl⟩
        | some q =>
            rcases q with ⟨i', j'⟩
            rcases hadj with ⟨rfl, hstep⟩ | ⟨hne, hend, hj'0, hbr⟩
            · by_cases hi0 : i.val = 0
              · by_cases hj0 : j.val = 0
                · have hj'1 : j'.val = 1 := by omega
                  have hφu : φ (some (i, j)) = none := by simp [φ, flipChain0Equiv, involEquiv, hi0, hj0]
                  have hφv : φ (some (i, j')) = some (i, ⟨k - 1, by omega⟩) := by
                    simp only [φ, flipChain0Equiv, involEquiv, Equiv.coe_fn_mk, hi0, ↓reduceIte,
                      show j'.val ≠ 0 by omega, ↓reduceDIte]
                    congr 1; exact Prod.ext rfl (Fin.ext (by dsimp; omega))
                  rw [hφv, hφu]; exact ⟨hi0, by dsimp; omega⟩
                · have hj'ne : j'.val ≠ 0 := by omega
                  have hφu : φ (some (i, j)) = some (i, ⟨k - j.val, by omega⟩) := by
                    simp [φ, flipChain0Equiv, involEquiv, hi0, hj0]
                  have hφv : φ (some (i, j')) = some (i, ⟨k - j'.val, by omega⟩) := by
                    simp [φ, flipChain0Equiv, involEquiv, hi0, hj'ne]
                  rw [hφv, hφu]; exact Or.inl ⟨rfl, by have := j'.isLt; dsimp; omega⟩
              · have hφu : φ (some (i, j)) = some (i, ⟨k - 1 - j.val, by have := j.isLt; omega⟩) := by
                  simp [φ, flipChain0Equiv, involEquiv, hi0]
                have hφv : φ (some (i, j')) = some (i, ⟨k - 1 - j'.val, by have := j'.isLt; omega⟩) := by
                  simp [φ, flipChain0Equiv, involEquiv, hi0]
                rw [hφv, hφu]; exact Or.inl ⟨rfl, by have := j'.isLt; dsimp; omega⟩
            · have hi_ne0 : i.val ≠ 0 := by
                rcases hbr with h | ⟨h1, h0⟩
                · exact h
                · omega
              have hφu : φ (some (i, j)) = some (i, ⟨0, by omega⟩) := by
                simp only [φ, flipChain0Equiv, involEquiv, Equiv.coe_fn_mk, hi_ne0, ↓reduceIte]
                congr 1; exact Prod.ext rfl (Fin.ext (by dsimp; omega))
              by_cases hi'0 : i'.val = 0
              · have hφv : φ (some (i', j')) = none := by simp [φ, flipChain0Equiv, involEquiv, hi'0, hj'0]
                rw [hφv, hφu]; exact ⟨rfl, Or.inr (by omega)⟩
              · have hφv : φ (some (i', j')) = some (i', ⟨k - 1, by omega⟩) := by
                  simp only [φ, flipChain0Equiv, involEquiv, Equiv.coe_fn_mk, hi'0, ↓reduceIte]
                  congr 1; exact Prod.ext rfl (Fin.ext (by dsimp; omega))
                rw [hφv, hφu]
                exact Or.inr ⟨hne.symm, by dsimp; omega, rfl, Or.inl hi'0⟩
  refine ⟨⟨φ, fun u v => ⟨hdir u v, fun h => ?_⟩⟩⟩
  have h2 := hdir (φ v) (φ u) h
  have hinv : ∀ x, φ (φ x) = x := φ.left_inv
  rwa [hinv, hinv] at h2

lemma B_krt_last_self_converse {k r : ℕ} (hk : 2 ≤ k) (hr : 2 ≤ r) :
    Nonempty ((B_krt k r (r - 1)).Iso (B_krt k r (r - 1)).rev) := by
  let φ := flipFixNoneEquiv k r
  have hdir : ∀ u v, (B_krt k r (r - 1)).adj u v → (B_krt k r (r - 1)).adj (φ v) (φ u) := by
    intro u v hadj
    cases u with
    | none =>
        cases v with
        | none => exact False.elim hadj
        | some p =>
            rcases p with ⟨i', j'⟩
            have hi'0 : i'.val = 0 := by
              rcases hadj.2 with h | h
              · exact h
              · have := i'.isLt; omega
            have hφv : φ (some (i', j')) = some (i', ⟨k - 1, by omega⟩) :=
              congrArg some (Prod.ext rfl (Fin.ext (by change k - 1 - j'.val = k - 1; have := hadj.1; omega)))
            rw [hφv]; exact ⟨hi'0, by dsimp; omega⟩
    | some p =>
        rcases p with ⟨i, j⟩
        cases v with
        | none =>
            have hφu : φ (some (i, j)) = some (i, ⟨0, by omega⟩) :=
              congrArg some (Prod.ext rfl (Fin.ext (by change k - 1 - j.val = 0; have := hadj.2; omega)))
            rw [hφu]; exact ⟨rfl, Or.inl hadj.1⟩
        | some q =>
            rcases q with ⟨i', j'⟩
            rcases hadj with ⟨rfl, hstep⟩ | ⟨hne, hend, hj'0, _⟩
            · exact Or.inl ⟨rfl, by have := j'.isLt; dsimp [φ, flipFixNoneEquiv]; omega⟩
            · refine Or.inr ⟨hne.symm, by dsimp [φ, flipFixNoneEquiv]; omega, by dsimp [φ, flipFixNoneEquiv]; omega, ?_⟩
              by_cases hi'0 : i'.val = 0
              · right; have hi_ne : i.val ≠ 0 := fun h => hne (Fin.ext (h.trans hi'0.symm))
                have := i.isLt; omega
              · left; exact hi'0
  refine ⟨⟨φ, fun u v => ⟨hdir u v, fun h => ?_⟩⟩⟩
  have h2 := hdir (φ v) (φ u) h
  have hinv : ∀ x, φ (φ x) = x := φ.left_inv
  rwa [hinv, hinv] at h2

lemma C_kr_self_converse {k r : ℕ} (hk : 2 ≤ k) (hr : 3 ≤ r) :
    Nonempty ((C_kr k r).Iso (C_kr k r).rev) := by
  let φ := flipChain0Equiv hk (by omega : 2 ≤ r)
  have hdir : ∀ u v, (C_kr k r).adj u v → (C_kr k r).adj (φ v) (φ u) := by
    intro u v hadj
    cases u with
    | none =>
        cases v with
        | none => exact False.elim hadj
        | some p =>
            rcases p with ⟨i', j'⟩
            rcases hadj with ⟨hj'0, hne1⟩
            by_cases hi'0 : i'.val = 0
            · have hφv : φ (some (i', j')) = none := by simp [φ, flipChain0Equiv, involEquiv, hi'0, hj'0]
              rw [hφv]; exact ⟨rfl, by dsimp; omega⟩
            · have hφv : φ (some (i', j')) = some (i', ⟨k - 1, by omega⟩) := by
                simp only [φ, flipChain0Equiv, involEquiv, Equiv.coe_fn_mk, hi'0, ↓reduceIte]
                congr 1; exact Prod.ext rfl (Fin.ext (by dsimp; omega))
              rw [hφv]
              exact Or.inr (Or.inr (Or.inr ⟨fun h => hi'0 (congrArg Fin.val h), hi'0,
                fun ⟨h1, _⟩ => hne1 h1, by dsimp; omega, rfl⟩))
    | some p =>
        rcases p with ⟨i, j⟩
        cases v with
        | none =>
            rcases hadj with ⟨hi0, hend⟩
            have hne0 : j.val ≠ 0 := by omega
            have hφu : φ (some (i, j)) = some (i, ⟨1, by omega⟩) := by
              simp only [φ, flipChain0Equiv, involEquiv, Equiv.coe_fn_mk, hi0, ↓reduceIte, hne0, ↓reduceDIte]
              congr 1; exact Prod.ext rfl (Fin.ext (by dsimp; omega))
            rw [hφu]; exact Or.inl ⟨Fin.ext hi0.symm, rfl⟩
        | some q =>
            rcases q with ⟨i', j'⟩
            rcases hadj with ⟨rfl, hstep⟩ | ⟨hi0, hi'1, hend, hj'0⟩ | ⟨hi1, hi'0, hend, hj'1⟩ | ⟨hne, hi_ne0, hnot10, hend, hj'0⟩
            · by_cases hi0 : i.val = 0
              · by_cases hj0 : j.val = 0
                · have hφu : φ (some (i, j)) = none := by simp [φ, flipChain0Equiv, involEquiv, hi0, hj0]
                  have hφv : φ (some (i, j')) = some (i, ⟨k - 1, by omega⟩) := by
                    simp only [φ, flipChain0Equiv, involEquiv, Equiv.coe_fn_mk, hi0, ↓reduceIte,
                      show j'.val ≠ 0 by omega, ↓reduceDIte]
                    congr 1; exact Prod.ext rfl (Fin.ext (by dsimp; omega))
                  rw [hφv, hφu]; exact ⟨hi0, by dsimp; omega⟩
                · have hφu : φ (some (i, j)) = some (i, ⟨k - j.val, by omega⟩) := by
                    simp [φ, flipChain0Equiv, involEquiv, hi0, hj0]
                  have hφv : φ (some (i, j')) = some (i, ⟨k - j'.val, by omega⟩) := by
                    simp [φ, flipChain0Equiv, involEquiv, hi0, show j'.val ≠ 0 by omega]
                  rw [hφv, hφu]; exact Or.inl ⟨rfl, by have := j'.isLt; dsimp; omega⟩
              · have hφu : φ (some (i, j)) = some (i, ⟨k - 1 - j.val, by have := j.isLt; omega⟩) := by
                  simp [φ, flipChain0Equiv, involEquiv, hi0]
                have hφv : φ (some (i, j')) = some (i, ⟨k - 1 - j'.val, by have := j'.isLt; omega⟩) := by
                  simp [φ, flipChain0Equiv, involEquiv, hi0]
                rw [hφv, hφu]; exact Or.inl ⟨rfl, by have := j'.isLt; dsimp; omega⟩
            · -- `(0, k-1) → (1, 0)` flips to `(1, k-1) → (0, 1)`!
              have hφu : φ (some (i, j)) = some (i, ⟨1, by omega⟩) := by
                simp only [φ, flipChain0Equiv, involEquiv, Equiv.coe_fn_mk, hi0, ↓reduceIte,
                  show j.val ≠ 0 by omega, ↓reduceDIte]
                congr 1; exact Prod.ext rfl (Fin.ext (by dsimp; omega))
              have hφv : φ (some (i', j')) = some (i', ⟨k - 1, by omega⟩) := by
                simp only [φ, flipChain0Equiv, involEquiv, Equiv.coe_fn_mk, show i'.val ≠ 0 by omega, ↓reduceIte]
                congr 1; exact Prod.ext rfl (Fin.ext (by dsimp; omega))
              rw [hφv, hφu]; exact Or.inr (Or.inr (Or.inl ⟨hi'1, hi0, by dsimp; omega, rfl⟩))
            · -- `(1, k-1) → (0, 1)` flips to `(0, k-1) → (1, 0)`!
              have hφu : φ (some (i, j)) = some (i, ⟨0, by omega⟩) := by
                simp only [φ, flipChain0Equiv, involEquiv, Equiv.coe_fn_mk, show i.val ≠ 0 by omega, ↓reduceIte]
                congr 1; exact Prod.ext rfl (Fin.ext (by dsimp; omega))
              have hφv : φ (some (i', j')) = some (i', ⟨k - 1, by omega⟩) := by
                simp only [φ, flipChain0Equiv, involEquiv, Equiv.coe_fn_mk, hi'0, ↓reduceIte,
                  show j'.val ≠ 0 by omega, ↓reduceDIte]
                congr 1; exact Prod.ext rfl (Fin.ext (by dsimp; omega))
              rw [hφv, hφu]; exact Or.inr (Or.inl ⟨hi'0, hi1, by dsimp; omega, rfl⟩)
            · -- `(i, k-1) → (i', 0)` (`i ≠ 0, ¬(i=1 ∧ i'=0)`)
              have hφu : φ (some (i, j)) = some (i, ⟨0, by omega⟩) := by
                simp only [φ, flipChain0Equiv, involEquiv, Equiv.coe_fn_mk, hi_ne0, ↓reduceIte]
                congr 1; exact Prod.ext rfl (Fin.ext (by dsimp; omega))
              by_cases hi'0 : i'.val = 0
              · have hφv : φ (some (i', j')) = none := by simp [φ, flipChain0Equiv, involEquiv, hi'0, hj'0]
                rw [hφv, hφu]; exact ⟨rfl, fun h1 => hnot10 ⟨h1, hi'0⟩⟩
              · have hφv : φ (some (i', j')) = some (i', ⟨k - 1, by omega⟩) := by
                  simp only [φ, flipChain0Equiv, involEquiv, Equiv.coe_fn_mk, hi'0, ↓reduceIte]
                  congr 1; exact Prod.ext rfl (Fin.ext (by dsimp; omega))
                rw [hφv, hφu]
                exact Or.inr (Or.inr (Or.inr ⟨hne.symm, hi'0, fun ⟨_, h0⟩ => hi_ne0 h0, by dsimp; omega, rfl⟩))
  refine ⟨⟨φ, fun u v => ⟨hdir u v, fun h => ?_⟩⟩⟩
  have h2 := hdir (φ v) (φ u) h
  have hinv : ∀ x, φ (φ x) = x := φ.left_inv
  rwa [hinv, hinv] at h2

lemma D_kr_self_converse {k r : ℕ} (_hk : 2 ≤ k) (_hr : 3 ≤ r) :
    Nonempty ((D_kr k r).Iso (D_kr k r).rev) := by
  let φ := flipFixNoneEquiv k r
  have hdir : ∀ u v, (D_kr k r).adj u v → (D_kr k r).adj (φ v) (φ u) := by
    intro u v hadj
    cases u with
    | none =>
        cases v with
        | none => exact False.elim hadj
        | some p =>
            rcases p with ⟨i', j'⟩
            exact ⟨hadj.1, by change (k - 1 - j'.val) + 1 = k; have := hadj.2; omega⟩
    | some p =>
        rcases p with ⟨i, j⟩
        cases v with
        | none => exact ⟨hadj.1, by change k - 1 - j.val = 0; have := hadj.2; omega⟩
        | some q =>
            rcases q with ⟨i', j'⟩
            rcases hadj with ⟨rfl, hs⟩ | ⟨hne, hnot, hend, hj'0⟩
            · exact Or.inl ⟨rfl, by have := j'.isLt; change k - 1 - j.val = k - 1 - j'.val + 1; omega⟩
            · exact Or.inr ⟨hne.symm, fun ⟨h1, h2⟩ => hnot ⟨h2, h1⟩,
                by change (k - 1 - j'.val) + 1 = k; omega, by change k - 1 - j.val = 0; omega⟩
  refine ⟨⟨φ, fun u v => ⟨hdir u v, fun h => ?_⟩⟩⟩
  have h2 := hdir (φ v) (φ u) h
  have hinv : ∀ x, φ (φ x) = x := φ.left_inv
  rwa [hinv, hinv] at h2

lemma A_2r_self_converse {r : ℕ} (hr : 3 ≤ r) :
    Nonempty ((A_2r r).Iso (A_2r r).rev) := by
  let swap01 : Fin r → Fin r := fun i =>
    if i.val = 0 then ⟨1, by omega⟩ else if i.val = 1 then ⟨0, by omega⟩ else i
  have hswap_inv : ∀ i : Fin r, swap01 (swap01 i) = i := fun i => by
    dsimp [swap01]
    by_cases h0 : i.val = 0
    · simp only [h0, ↓reduceIte]; exact Fin.ext (by dsimp; omega)
    · by_cases h1 : i.val = 1
      · simp only [h1, ↓reduceIte]; exact Fin.ext (by dsimp; omega)
      · simp only [h0, h1, ↓reduceIte]
  let φ : Option (Fin r × Fin 2) ≃ Option (Fin r × Fin 2) :=
    involEquiv (fun v => match v with
      | none => none
      | some (i, j) => some (swap01 i, ⟨1 - j.val, by have := j.isLt; omega⟩))
      (fun v => by
        cases v with
        | none => rfl
        | some p =>
            rcases p with ⟨i, j⟩
            dsimp; congr 1; exact Prod.ext (hswap_inv i) (Fin.ext (by have := j.isLt; dsimp; omega)))
  have hswap_inj : Function.Injective swap01 := Function.LeftInverse.injective hswap_inv
  have hdir : ∀ u v, (A_2r r).adj u v → (A_2r r).adj (φ v) (φ u) := by
    intro u v hadj
    cases u with
    | none =>
        cases v with
        | none => exact False.elim hadj
        | some q =>
            rcases q with ⟨i', j'⟩
            have hi'1 : i'.val = 1 := hadj.1
            have hj'1 : j'.val = 1 := hadj.2
            change (swap01 i').val = 0 ∧ 1 - j'.val = 0
            exact ⟨by simp [swap01, hi'1], by omega⟩
    | some p =>
        rcases p with ⟨i, j⟩
        cases v with
        | none =>
            have hi0 : i.val = 0 := hadj.1
            have hj0 : j.val = 0 := hadj.2
            change (swap01 i).val = 1 ∧ 1 - j.val = 1
            exact ⟨by dsimp [swap01]; simp only [hi0, ↓reduceIte], by omega⟩
        | some q =>
            rcases q with ⟨i', j'⟩
            rcases hadj with ⟨rfl, hs⟩ | ⟨hne, hend, hj'0⟩
            · exact Or.inl ⟨rfl, by have := j'.isLt; change 1 - j.val = (1 - j'.val) + 1; dsimp at hs; omega⟩
            · exact Or.inr ⟨fun h => hne (hswap_inj h.symm),
                by change (1 - j'.val) + 1 = 2; dsimp at hj'0; omega,
                by change 1 - j.val = 0; dsimp at hend; omega⟩
  refine ⟨⟨φ, fun u v => ⟨hdir u v, fun h => ?_⟩⟩⟩
  have h2 := hdir (φ v) (φ u) h
  have hinv : ∀ x, φ (φ x) = x := φ.left_inv
  rwa [hinv, hinv] at h2

/-! ### Strong Connectivity of `B_krt`, `C_kr`, `D_kr`, `A_2r` -/

/-- Helper: walk along chain `i` inside `B_krt`, `C_kr`, `D_kr`, or `A_2r` when chain arcs exist. -/
private lemma option_chain_walk {k r : ℕ} {G : Digraph (Option (Fin r × Fin k))}
    (hstep : ∀ (i : Fin r) (j : Fin k) (hj : j.val + 1 < k), G.adj (some (i, j)) (some (i, ⟨j.val + 1, hj⟩)))
    (i : Fin r) (a b : Fin k) (hab : a.val ≤ b.val) :
    Nonempty (G.Walk (some (i, a)) (some (i, b))) := by
  have haux : ∀ (d : ℕ) (a : Fin k) (hd : a.val + d < k),
      Nonempty (G.Walk (some (i, a)) (some (i, ⟨a.val + d, hd⟩))) := by
    intro d
    induction d with
    | zero => intro a _; exact ⟨.nil⟩
    | succ d ih =>
        intro a hd
        obtain ⟨w⟩ := ih ⟨a.val + 1, by omega⟩ (by dsimp; omega)
        have heq : (some (i, ⟨a.val + 1 + d, by omega⟩) : Option (Fin r × Fin k)) =
            some (i, ⟨a.val + (d + 1), hd⟩) := congrArg some (Prod.ext rfl (Fin.ext (by dsimp; omega)))
        exact ⟨.cons (hstep i a (by omega)) (Walk.castEnd heq w)⟩
  obtain ⟨w⟩ := haux (b.val - a.val) a (by have := b.isLt; omega)
  have heq : (some (i, ⟨a.val + (b.val - a.val), by have := b.isLt; omega⟩) : Option (Fin r × Fin k)) =
      some (i, b) := congrArg some (Prod.ext rfl (Fin.ext (by dsimp; omega)))
  exact ⟨Walk.castEnd heq w⟩

lemma B_krt_stronglyConnected {k r t : ℕ} (hk : 2 ≤ k) (hr : 3 ≤ r) (_ht : t < r) :
    (B_krt k r t).StronglyConnected := by
  let hub : Option (Fin r × Fin k) := some (⟨0, by omega⟩, ⟨0, by omega⟩)
  have hch : ∀ (i : Fin r) (a b : Fin k), a.val ≤ b.val →
      Nonempty ((B_krt k r t).Walk (some (i, a)) (some (i, b))) := fun i a b hab =>
    option_chain_walk (fun i' j hj => Or.inl ⟨rfl, rfl⟩) i a b hab
  have hto : ∀ u, Nonempty ((B_krt k r t).Walk u hub) := by
    intro u
    cases u with
    | none =>
        have h1 : (B_krt k r t).adj none hub := ⟨rfl, Or.inl rfl⟩
        exact ⟨.single h1⟩
    | some p =>
        rcases p with ⟨i, j⟩
        obtain ⟨w1⟩ := hch i j ⟨k - 1, by omega⟩ (by have := j.isLt; dsimp; omega)
        by_cases hi0 : i.val = 0
        · have h1 : (B_krt k r t).adj (some (i, ⟨k - 1, by omega⟩)) none := ⟨hi0, by dsimp; omega⟩
          have h2 : (B_krt k r t).adj none hub := ⟨rfl, Or.inl rfl⟩
          exact ⟨(w1.append (.single h1)).append (.single h2)⟩
        · have h1 : (B_krt k r t).adj (some (i, ⟨k - 1, by omega⟩)) hub :=
            Or.inr ⟨fun h => hi0 (congrArg Fin.val h), by dsimp; omega, rfl, Or.inl hi0⟩
          exact ⟨w1.append (.single h1)⟩
  have hfrom : ∀ v, Nonempty ((B_krt k r t).Walk hub v) := by
    intro v
    obtain ⟨w0⟩ := hch ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨k - 1, by omega⟩ (Nat.zero_le _)
    have h0n : (B_krt k r t).adj (some (⟨0, by omega⟩, ⟨k - 1, by omega⟩)) none := ⟨rfl, by dsimp; omega⟩
    cases v with
    | none => exact ⟨w0.append (.single h0n)⟩
    | some q =>
        rcases q with ⟨i, j⟩
        obtain ⟨w2⟩ := hch i ⟨0, by omega⟩ j (Nat.zero_le _)
        by_cases hi0 : i.val = 0
        · have heq : (some (⟨0, by omega⟩, ⟨0, by omega⟩) : Option (Fin r × Fin k)) = some (i, ⟨0, by omega⟩) :=
            congrArg some (Prod.ext (Fin.ext hi0.symm) rfl)
          exact ⟨Walk.castStart heq.symm w2⟩
        · by_cases hit : i.val ≤ t
          · have hjmp : (B_krt k r t).adj (some (⟨0, by omega⟩, ⟨k - 1, by omega⟩)) (some (i, ⟨0, by omega⟩)) :=
              Or.inr ⟨fun h => hi0 (congrArg Fin.val h).symm, by dsimp; omega, rfl, Or.inr ⟨by omega, hit⟩⟩
            exact ⟨(w0.append (.single hjmp)).append w2⟩
          · have hjmp : (B_krt k r t).adj none (some (i, ⟨0, by omega⟩)) := ⟨rfl, Or.inr (by omega)⟩
            exact ⟨((w0.append (.single h0n)).append (.single hjmp)).append w2⟩
  intro u v; obtain ⟨w1⟩ := hto u; obtain ⟨w2⟩ := hfrom v; exact ⟨w1.append w2⟩

lemma C_kr_stronglyConnected {k r : ℕ} (hk : 2 ≤ k) (hr : 3 ≤ r) :
    (C_kr k r).StronglyConnected := by
  let hub : Option (Fin r × Fin k) := some (⟨0, by omega⟩, ⟨0, by omega⟩)
  have hch : ∀ (i : Fin r) (a b : Fin k), a.val ≤ b.val →
      Nonempty ((C_kr k r).Walk (some (i, a)) (some (i, b))) := fun i a b hab =>
    option_chain_walk (fun i' j hj => Or.inl ⟨rfl, rfl⟩) i a b hab
  have hto : ∀ u, Nonempty ((C_kr k r).Walk u hub) := by
    intro u
    cases u with
    | none => exact ⟨.single ⟨rfl, by dsimp; omega⟩⟩
    | some p =>
        rcases p with ⟨i, j⟩
        obtain ⟨w1⟩ := hch i j ⟨k - 1, by omega⟩ (by have := j.isLt; dsimp; omega)
        by_cases hi0 : i.val = 0
        · have h1 : (C_kr k r).adj (some (i, ⟨k - 1, by omega⟩)) none := ⟨hi0, by dsimp; omega⟩
          have h2 : (C_kr k r).adj none hub := ⟨rfl, by dsimp; omega⟩
          exact ⟨(w1.append (.single h1)).append (.single h2)⟩
        · by_cases hi1 : i.val = 1
          · obtain ⟨w01⟩ := hch ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨k - 1, by omega⟩ (by dsimp; omega)
            have h1 : (C_kr k r).adj (some (i, ⟨k - 1, by omega⟩)) (some (⟨0, by omega⟩, ⟨1, by omega⟩)) :=
              Or.inr (Or.inr (Or.inl ⟨hi1, rfl, by dsimp; omega, rfl⟩))
            have h2 : (C_kr k r).adj (some (⟨0, by omega⟩, ⟨k - 1, by omega⟩)) none := ⟨rfl, by dsimp; omega⟩
            have h3 : (C_kr k r).adj none hub := ⟨rfl, by dsimp; omega⟩
            exact ⟨(((w1.append (.single h1)).append w01).append (.single h2)).append (.single h3)⟩
          · have h1 : (C_kr k r).adj (some (i, ⟨k - 1, by omega⟩)) hub :=
              Or.inr (Or.inr (Or.inr ⟨fun h => hi0 (congrArg Fin.val h), hi0, fun ⟨h, _⟩ => hi1 h, by dsimp; omega, rfl⟩))
            exact ⟨w1.append (.single h1)⟩
  have hfrom : ∀ v, Nonempty ((C_kr k r).Walk hub v) := by
    intro v
    obtain ⟨w0⟩ := hch ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨k - 1, by omega⟩ (Nat.zero_le _)
    have h0n : (C_kr k r).adj (some (⟨0, by omega⟩, ⟨k - 1, by omega⟩)) none := ⟨rfl, by dsimp; omega⟩
    cases v with
    | none => exact ⟨w0.append (.single h0n)⟩
    | some q =>
        rcases q with ⟨i, j⟩
        obtain ⟨w2⟩ := hch i ⟨0, by omega⟩ j (Nat.zero_le _)
        by_cases hi1 : i.val = 1
        · have h1 : (C_kr k r).adj (some (⟨0, by omega⟩, ⟨k - 1, by omega⟩)) (some (i, ⟨0, by omega⟩)) :=
            Or.inr (Or.inl ⟨rfl, hi1, by dsimp; omega, rfl⟩)
          exact ⟨(w0.append (.single h1)).append w2⟩
        · have h1 : (C_kr k r).adj none (some (i, ⟨0, by omega⟩)) := ⟨rfl, hi1⟩
          exact ⟨((w0.append (.single h0n)).append (.single h1)).append w2⟩
  intro u v; obtain ⟨w1⟩ := hto u; obtain ⟨w2⟩ := hfrom v; exact ⟨w1.append w2⟩

lemma D_kr_stronglyConnected {k r : ℕ} (hk : 2 ≤ k) (hr : 3 ≤ r) :
    (D_kr k r).StronglyConnected := by
  let hub : Option (Fin r × Fin k) := some (⟨2, by omega⟩, ⟨0, by omega⟩)
  have hch : ∀ (i : Fin r) (a b : Fin k), a.val ≤ b.val →
      Nonempty ((D_kr k r).Walk (some (i, a)) (some (i, b))) := fun i a b hab =>
    option_chain_walk (fun i' j hj => Or.inl ⟨rfl, rfl⟩) i a b hab
  have hto : ∀ u, Nonempty ((D_kr k r).Walk u hub) := by
    intro u
    cases u with
    | none =>
        obtain ⟨w0⟩ := hch ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨k - 1, by omega⟩ (Nat.zero_le _)
        have h1 : (D_kr k r).adj none (some (⟨0, by omega⟩, ⟨0, by omega⟩)) := ⟨by dsimp; omega, rfl⟩
        have h2 : (D_kr k r).adj (some (⟨0, by omega⟩, ⟨k - 1, by omega⟩)) hub :=
          Or.inr ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega,
            by rintro ⟨_, h⟩; dsimp at h; omega, by dsimp; omega, rfl⟩
        exact ⟨((Walk.single h1).append w0).append (.single h2)⟩
    | some p =>
        rcases p with ⟨i, j⟩
        obtain ⟨w1⟩ := hch i j ⟨k - 1, by omega⟩ (by have := j.isLt; dsimp; omega)
        by_cases hi2 : i.val = 2
        · have heq : some (i, ⟨0, by omega⟩) = hub := congrArg some (Prod.ext (Fin.ext hi2) rfl)
          have h1 : (D_kr k r).adj (some (i, ⟨k - 1, by omega⟩)) (some (⟨0, by omega⟩, ⟨0, by omega⟩)) :=
            Or.inr ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega,
              by rintro ⟨h, _⟩; omega, by dsimp; omega, rfl⟩
          obtain ⟨w0⟩ := hch ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨k - 1, by omega⟩ (Nat.zero_le _)
          have h2 : (D_kr k r).adj (some (⟨0, by omega⟩, ⟨k - 1, by omega⟩)) hub :=
            Or.inr ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega,
              by rintro ⟨_, h⟩; dsimp at h; omega, by dsimp; omega, rfl⟩
          exact ⟨((w1.append (.single h1)).append w0).append (.single h2)⟩
        · have h1 : (D_kr k r).adj (some (i, ⟨k - 1, by omega⟩)) hub :=
            Or.inr ⟨fun h => hi2 (congrArg Fin.val h), by rintro ⟨_, h⟩; dsimp at h; omega, by dsimp; omega, rfl⟩
          exact ⟨w1.append (.single h1)⟩
  have hfrom : ∀ v, Nonempty ((D_kr k r).Walk hub v) := by
    intro v
    obtain ⟨w2⟩ := hch ⟨2, by omega⟩ ⟨0, by omega⟩ ⟨k - 1, by omega⟩ (Nat.zero_le _)
    cases v with
    | none =>
        have h1 : (D_kr k r).adj (some (⟨2, by omega⟩, ⟨k - 1, by omega⟩)) (some (⟨0, by omega⟩, ⟨0, by omega⟩)) :=
          Or.inr ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega,
            by rintro ⟨h, _⟩; dsimp at h; omega, by dsimp; omega, rfl⟩
        obtain ⟨w0⟩ := hch ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨k - 1, by omega⟩ (Nat.zero_le _)
        have h2 : (D_kr k r).adj (some (⟨0, by omega⟩, ⟨k - 1, by omega⟩)) none := ⟨by dsimp; omega, by dsimp; omega⟩
        exact ⟨((w2.append (.single h1)).append w0).append (.single h2)⟩
    | some q =>
        rcases q with ⟨i, j⟩
        obtain ⟨wi⟩ := hch i ⟨0, by omega⟩ j (Nat.zero_le _)
        by_cases hi2 : i.val = 2
        · have heq : some (i, ⟨0, by omega⟩) = hub := congrArg some (Prod.ext (Fin.ext hi2) rfl)
          exact ⟨Walk.castStart heq wi⟩
        · have h1 : (D_kr k r).adj (some (⟨2, by omega⟩, ⟨k - 1, by omega⟩)) (some (i, ⟨0, by omega⟩)) :=
            Or.inr ⟨fun h => hi2 (congrArg Fin.val h).symm, by rintro ⟨h, _⟩; dsimp at h; omega, by dsimp; omega, rfl⟩
          exact ⟨(w2.append (.single h1)).append wi⟩
  intro u v; obtain ⟨w1⟩ := hto u; obtain ⟨w2⟩ := hfrom v; exact ⟨w1.append w2⟩

lemma A_2r_stronglyConnected {r : ℕ} (hr : 3 ≤ r) : (A_2r r).StronglyConnected := by
  -- Lift `G_kr r 2` walks (since `G_kr r 2` is strongly connected!) and connect `none` via `some (0, 0) → none → some (1, 1)`!
  have hGsc : ∀ u v : Fin r × Fin 2, Nonempty ((A_2r r).Walk (some u) (some v)) := by
    intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    have hch : ∀ i : Fin r, (A_2r r).adj (some (i, ⟨0, by omega⟩)) (some (i, ⟨1, by omega⟩)) :=
      fun i => Or.inl ⟨rfl, rfl⟩
    have hjmp : ∀ i j : Fin r, i ≠ j → (A_2r r).adj (some (i, ⟨1, by omega⟩)) (some (j, ⟨0, by omega⟩)) :=
      fun i j hne => Or.inr ⟨hne, rfl, rfl⟩
    have hto1 : ∀ (i : Fin r) (j : Fin 2), Nonempty ((A_2r r).Walk (some (i, j)) (some (i, ⟨1, by decide⟩))) := by
      intro i j
      rcases Nat.eq_zero_or_pos j.val with h0 | h1
      · have hj : j = ⟨0, by decide⟩ := Fin.ext h0; subst hj; exact ⟨.single (hch i)⟩
      · have hj : j = ⟨1, by decide⟩ := Fin.ext (by dsimp; have := j.isLt; omega); subst hj; exact ⟨.nil⟩
    have hfrom0 : ∀ (i : Fin r) (j : Fin 2), Nonempty ((A_2r r).Walk (some (i, ⟨0, by decide⟩)) (some (i, j))) := by
      intro i j
      rcases Nat.eq_zero_or_pos j.val with h0 | h1
      · have hj : j = ⟨0, by decide⟩ := Fin.ext h0; subst hj; exact ⟨.nil⟩
      · have hj : j = ⟨1, by decide⟩ := Fin.ext (by dsimp; have := j.isLt; omega); subst hj; exact ⟨.single (hch i)⟩
    obtain ⟨w1⟩ := hto1 i₁ j₁
    obtain ⟨w2⟩ := hfrom0 i₂ j₂
    by_cases hij : i₁ = i₂
    · subst hij
      let k3 : Fin r := ⟨if i₁.val = 0 then 1 else 0, by split_ifs <;> omega⟩
      have hne : i₁ ≠ k3 := fun h => by have := congrArg Fin.val h; dsimp [k3] at this; split_ifs at this <;> omega
      exact ⟨(((w1.append (.single (hjmp i₁ k3 hne))).append (.single (hch k3))).append
        (.single (hjmp k3 i₁ hne.symm))).append w2⟩
    · exact ⟨(w1.append (.single (hjmp i₁ i₂ hij))).append w2⟩
  intro u v
  cases u with
  | none =>
      cases v with
      | none => exact ⟨.nil⟩
      | some q =>
          obtain ⟨w⟩ := hGsc (⟨1, by omega⟩, ⟨1, by decide⟩) q
          have h1 : (A_2r r).adj none (some (⟨1, by omega⟩, ⟨1, by decide⟩)) := ⟨rfl, rfl⟩
          exact ⟨.cons h1 w⟩
  | some p =>
      cases v with
      | none =>
          obtain ⟨w⟩ := hGsc p (⟨0, by omega⟩, ⟨0, by decide⟩)
          have h1 : (A_2r r).adj (some (⟨0, by omega⟩, ⟨0, by decide⟩)) none := ⟨rfl, rfl⟩
          exact ⟨w.append (.single h1)⟩
      | some q => exact hGsc p q

/-! ### `k`-Geodecity of `B_krt`, `C_kr`, `D_kr`, `A_2r` (Step 5.2) -/

/-- Chain index `0..r-1` for `B_krt` and `C_kr` (`none` belongs to chain `0` at position `k`). -/
private def optChain {k r : ℕ} (hr : 1 ≤ r) : Option (Fin r × Fin k) → Fin r
  | none => ⟨0, hr⟩
  | some (i, _) => i

/-- Position `0..k` along its chain for `B_krt` and `C_kr` (`none` has position `k`). -/
private def optPos {k r : ℕ} : Option (Fin r × Fin k) → ℕ
  | none => k
  | some (_, j) => j.val

private lemma optChain_pos_inj {k r : ℕ} (hr : 1 ≤ r) {u v : Option (Fin r × Fin k)}
    (hc : optChain hr u = optChain hr v) (hp : optPos u = optPos v) : u = v := by
  cases u with
  | none =>
      cases v with
      | none => rfl
      | some q => dsimp [optPos] at hp; have := q.2.isLt; omega
  | some p =>
      cases v with
      | none => dsimp [optPos] at hp; have := p.2.isLt; omega
      | some q =>
          dsimp [optChain, optPos] at hc hp
          exact congrArg some (Prod.ext hc (Fin.ext hp))

/-- Count jump (non-chain) arcs along a walk in `B_krt` or `C_kr`. -/
private def countJumps {k r : ℕ} (hr : 1 ≤ r) {G : Digraph (Option (Fin r × Fin k))} :
    ∀ {u v : Option (Fin r × Fin k)}, G.Walk u v → ℕ
  | _, _, .nil => 0
  | u, _, .cons (v := v) _ p =>
      (if optChain hr u = optChain hr v ∧ optPos v = optPos u + 1 then 0 else 1) + countJumps hr p

private lemma countJumps_zero_eq {k r : ℕ} (hr : 1 ≤ r) {G : Digraph (Option (Fin r × Fin k))}
    {u v : Option (Fin r × Fin k)} (p : G.Walk u v) (hz : countJumps hr p = 0) :
    optChain hr u = optChain hr v ∧ optPos v = optPos u + p.length := by
  induction p with
  | nil => simp [Walk.length]
  | @cons a b c _ r ih =>
      simp only [countJumps] at hz
      have hstep : optChain hr a = optChain hr b ∧ optPos b = optPos a + 1 := by
        by_contra h; simp only [h, ↓reduceIte] at hz; omega
      have hrz : countJumps hr r = 0 := by simp only [hstep] at hz; omega
      obtain ⟨hc, hp⟩ := ih hrz
      exact ⟨hstep.1.trans hc, by simp [Walk.length]; omega⟩

/-- Two 0-jump walks with the same endpoints are equal (because each step uniquely increments `optPos` on the same chain). -/
private lemma walk_eq_of_countJumps_zero {k r : ℕ} (hr : 1 ≤ r) {G : Digraph (Option (Fin r × Fin k))}
    {u v : Option (Fin r × Fin k)} (w₁ w₂ : G.Walk u v)
    (h1 : countJumps hr w₁ = 0) (h2 : countJumps hr w₂ = 0) : w₁ = w₂ := by
  induction w₁ with
  | nil =>
      obtain ⟨_, hp2⟩ := countJumps_zero_eq hr w₂ h2
      cases w₂ with
      | nil => rfl
      | cons _ _ => simp [Walk.length] at hp2
  | @cons a b₁ c ha₁ r₁ ih =>
      simp only [countJumps] at h1
      have hs1 : optChain hr a = optChain hr b₁ ∧ optPos b₁ = optPos a + 1 := by
        by_contra h; simp only [h, ↓reduceIte] at h1; omega
      have hr1z : countJumps hr r₁ = 0 := by simp only [hs1] at h1; omega
      cases w₂ with
      | nil =>
          obtain ⟨_, hp1⟩ := countJumps_zero_eq hr (.cons ha₁ r₁) (by simp [countJumps, hs1, hr1z])
          simp [Walk.length] at hp1
      | @cons _ b₂ _ ha₂ r₂ =>
          simp only [countJumps] at h2
          have hs2 : optChain hr a = optChain hr b₂ ∧ optPos b₂ = optPos a + 1 := by
            by_contra h; simp only [h, ↓reduceIte] at h2; omega
          have hr2z : countJumps hr r₂ = 0 := by simp only [hs2] at h2; omega
          have hb_eq : b₁ = b₂ := optChain_pos_inj hr (hs1.1.symm.trans hs2.1) (hs1.2.trans hs2.2.symm)
          subst hb_eq
          exact congrArg (Walk.cons ha₁) (ih r₂ hr1z hr2z)

/-- Split a walk with `countJumps ≥ 1` at its FIRST jump arc. -/
private lemma split_first_jump {k r : ℕ} (hr : 1 ≤ r) {G : Digraph (Option (Fin r × Fin k))}
    {u v : Option (Fin r × Fin k)} (w : G.Walk u v) (hpos : 1 ≤ countJumps hr w) :
    ∃ (a b : Option (Fin r × Fin k)) (p : G.Walk u a) (h : G.adj a b) (q : G.Walk b v),
      w = p.append (.cons h q) ∧ countJumps hr p = 0 ∧
      ¬ (optChain hr a = optChain hr b ∧ optPos b = optPos a + 1) ∧
      countJumps hr w = 1 + countJumps hr q := by
  induction w with
  | nil => simp [countJumps] at hpos
  | cons hadj r ih =>
      rename_i x y z
      by_cases hch : optChain hr x = optChain hr y ∧ optPos y = optPos x + 1
      · have hrpos : 1 ≤ countJumps hr r := by simp [countJumps, hch] at hpos; exact hpos
        obtain ⟨a, b, p, h, q, heq, hpz, hnj, hjcnt⟩ := ih hrpos
        refine ⟨a, b, .cons hadj p, h, q, by simp [Walk.append, heq], by simp [countJumps, hch, hpz],
          hnj, by simp [countJumps, hch, hjcnt]⟩
      · exact ⟨x, y, .nil, hadj, r, rfl, rfl, hch, by simp [countJumps, hch]⟩

lemma B_krt_isKGeodetic {k r t : ℕ} (hk : 2 ≤ k) (hr : 3 ≤ r) (_ht : t < r) :
    (B_krt k r t).IsKGeodetic k := by
  have hr1 : 1 ≤ r := by omega
  -- Every jump arc in `B_krt` has `optPos a ≥ k - 1` and `optPos b = 0`, and is unique per `(optChain a, optChain b)`!
  have hjump_props : ∀ a b : Option (Fin r × Fin k), (B_krt k r t).adj a b →
      ¬ (optChain hr1 a = optChain hr1 b ∧ optPos b = optPos a + 1) →
      k - 1 ≤ optPos a ∧ optPos b = 0 ∧ (optChain hr1 a = optChain hr1 b → optPos a = k) := by
    intro a b hadj hnj
    cases a with
    | none =>
        cases b with
        | none => exact False.elim hadj
        | some q => exact ⟨by dsimp [optPos]; omega, hadj.1, fun _ => rfl⟩
    | some p =>
        rcases p with ⟨i, j⟩
        cases b with
        | none =>
            exfalso; apply hnj
            exact ⟨Fin.ext hadj.1, by dsimp [optPos]; have := hadj.2; omega⟩
        | some q =>
            rcases q with ⟨i', j'⟩
            rcases hadj with ⟨rfl, hs⟩ | ⟨hne, hend, hj'0, _⟩
            · exact absurd ⟨rfl, hs⟩ hnj
            · exact ⟨by dsimp [optPos]; omega, hj'0, fun h => absurd h hne⟩
  have hjump_unique : ∀ a₁ b₁ a₂ b₂ : Option (Fin r × Fin k),
      (B_krt k r t).adj a₁ b₁ → ¬ (optChain hr1 a₁ = optChain hr1 b₁ ∧ optPos b₁ = optPos a₁ + 1) →
      (B_krt k r t).adj a₂ b₂ → ¬ (optChain hr1 a₂ = optChain hr1 b₂ ∧ optPos b₂ = optPos a₂ + 1) →
      optChain hr1 a₁ = optChain hr1 a₂ → optChain hr1 b₁ = optChain hr1 b₂ → a₁ = a₂ ∧ b₁ = b₂ := by
    intro a₁ b₁ a₂ b₂ h1 hnj1 h2 hnj2 hca hcb
    obtain ⟨_, hb1_0, _⟩ := hjump_props a₁ b₁ h1 hnj1
    obtain ⟨_, hb2_0, _⟩ := hjump_props a₂ b₂ h2 hnj2
    have hb_eq : b₁ = b₂ := optChain_pos_inj hr1 hcb (hb1_0.trans hb2_0.symm)
    subst hb_eq
    -- Determine `a₁ = a₂` from `optChain a₁ = optChain a₂` and adjacency to `b₁` (at pos `0`)!
    cases b₁ with
    | none => simp [optPos] at hb1_0; omega
    | some q =>
        rcases q with ⟨i', j'⟩
        cases a₁ with
        | none =>
            cases a₂ with
            | none => exact ⟨rfl, rfl⟩
            | some p₂ =>
                rcases p₂ with ⟨i₂, j₂⟩
                dsimp [optChain] at hca
                have hi₂0 : i₂.val = 0 := congrArg Fin.val hca.symm
                rcases h2 with ⟨rfl, hs⟩ | ⟨hne, _, _, hbr⟩
                · dsimp [optPos] at hb1_0; omega
                · rcases hbr with hne0 | ⟨_, hle⟩
                  · exact absurd hi₂0 hne0
                  · rcases h1.2 with h0 | hgt
                    · exact absurd (Fin.ext (hi₂0.trans h0.symm)) hne
                    · omega
        | some p₁ =>
            rcases p₁ with ⟨i₁, j₁⟩
            cases a₂ with
            | none =>
                dsimp [optChain] at hca
                have hi₁0 : i₁.val = 0 := congrArg Fin.val hca
                rcases h1 with ⟨rfl, hs⟩ | ⟨hne, _, _, hbr⟩
                · dsimp [optPos] at hb1_0; omega
                · rcases hbr with hne0 | ⟨_, hle⟩
                  · exact absurd hi₁0 hne0
                  · rcases h2.2 with h0 | hgt
                    · exact absurd (Fin.ext (hi₁0.trans h0.symm)) hne
                    · omega
            | some p₂ =>
                rcases p₂ with ⟨i₂, j₂⟩
                dsimp [optChain] at hca; subst hca
                have h1e : j₁.val + 1 = k := by
                  rcases h1 with ⟨_, hs⟩ | ⟨_, he, _, _⟩
                  · dsimp [optPos] at hb1_0; omega
                  · exact he
                have h2e : j₂.val + 1 = k := by
                  rcases h2 with ⟨_, hs⟩ | ⟨_, he, _, _⟩
                  · dsimp [optPos] at hb1_0; omega
                  · exact he
                exact ⟨congrArg some (Prod.ext rfl (Fin.ext (by dsimp at h1e h2e ⊢; omega))), rfl⟩
  -- Every walk of length `≤ k` has `countJumps ≤ 1`!
  have hjumps_le_one : ∀ {u v} (w : (B_krt k r t).Walk u v), w.length ≤ k → countJumps hr1 w ≤ 1 := by
    intro u v w hlen
    by_contra hgt; push Not at hgt
    obtain ⟨a₁, b₁, p₁, h₁, q₁, hw1, hp1z, hnj1, hj1⟩ := split_first_jump hr1 w (by omega)
    obtain ⟨a₂, b₂, p₂, h₂, q₂, hq1, hp2z, hnj2, hj2⟩ := split_first_jump hr1 q₁ (by omega)
    obtain ⟨_, hb1_0, _⟩ := hjump_props a₁ b₁ h₁ hnj1
    obtain ⟨ha2_ge, _, _⟩ := hjump_props a₂ b₂ h₂ hnj2
    obtain ⟨_, hp2_pos⟩ := countJumps_zero_eq hr1 p₂ hp2z
    have hw_len : w.length = p₁.length + 1 + p₂.length + 1 + q₂.length := by
      rw [hw1, hq1, Walk.length_append, Walk.length, Walk.length_append, Walk.length]; omega
    omega
  intro u v w₁ w₂ hl1 hl2
  have hj1 := hjumps_le_one w₁ hl1
  have hj2 := hjumps_le_one w₂ hl2
  rcases Nat.eq_zero_or_pos (countJumps hr1 w₁) with hz1 | hp1 <;>
    rcases Nat.eq_zero_or_pos (countJumps hr1 w₂) with hz2 | hp2
  · exact walk_eq_of_countJumps_zero hr1 w₁ w₂ hz1 hz2
  · exfalso
    obtain ⟨hc, hp⟩ := countJumps_zero_eq hr1 w₁ hz1
    obtain ⟨a, b, p, h, q, hw2, hpz, hnj, hjq⟩ := split_first_jump hr1 w₂ hp2
    have hqz : countJumps hr1 q = 0 := by omega
    obtain ⟨hcp, hpp⟩ := countJumps_zero_eq hr1 p hpz
    obtain ⟨hcq, hpq⟩ := countJumps_zero_eq hr1 q hqz
    obtain ⟨_, hb0, hret⟩ := hjump_props a b h hnj
    have ha_k : optPos a = k := hret (hcp.symm.trans (hc.trans hcq.symm))
    have hlen2 : w₂.length = p.length + 1 + q.length := by rw [hw2, Walk.length_append, Walk.length]; omega
    omega
  · exfalso
    obtain ⟨hc, hp⟩ := countJumps_zero_eq hr1 w₂ hz2
    obtain ⟨a, b, p, h, q, hw1, hpz, hnj, hjq⟩ := split_first_jump hr1 w₁ hp1
    have hqz : countJumps hr1 q = 0 := by omega
    obtain ⟨hcp, hpp⟩ := countJumps_zero_eq hr1 p hpz
    obtain ⟨hcq, hpq⟩ := countJumps_zero_eq hr1 q hqz
    obtain ⟨_, hb0, hret⟩ := hjump_props a b h hnj
    have ha_k : optPos a = k := hret (hcp.symm.trans (hc.trans hcq.symm))
    have hlen1 : w₁.length = p.length + 1 + q.length := by rw [hw1, Walk.length_append, Walk.length]; omega
    omega
  · obtain ⟨a₁, b₁, p₁, h₁, q₁, hw1, hp1z, hnj1, hjq1⟩ := split_first_jump hr1 w₁ hp1
    obtain ⟨a₂, b₂, p₂, h₂, q₂, hw2, hp2z, hnj2, hjq2⟩ := split_first_jump hr1 w₂ hp2
    have hq1z : countJumps hr1 q₁ = 0 := by omega
    have hq2z : countJumps hr1 q₂ = 0 := by omega
    obtain ⟨hcp1, _⟩ := countJumps_zero_eq hr1 p₁ hp1z
    obtain ⟨hcq1, _⟩ := countJumps_zero_eq hr1 q₁ hq1z
    obtain ⟨hcp2, _⟩ := countJumps_zero_eq hr1 p₂ hp2z
    obtain ⟨hcq2, _⟩ := countJumps_zero_eq hr1 q₂ hq2z
    obtain ⟨rfl, rfl⟩ := hjump_unique a₁ b₁ a₂ b₂ h₁ hnj1 h₂ hnj2 (hcp1.symm.trans hcp2) (hcq1.trans hcq2.symm)
    have hp_eq := walk_eq_of_countJumps_zero hr1 p₁ p₂ hp1z hp2z
    have hq_eq := walk_eq_of_countJumps_zero hr1 q₁ q₂ hq1z hq2z
    rw [hw1, hw2, hp_eq, hq_eq]

lemma C_kr_isKGeodetic {k r : ℕ} (hk : 2 ≤ k) (hr : 3 ≤ r) : (C_kr k r).IsKGeodetic k := by
  have hr1 : 1 ≤ r := by omega
  have hjump_props : ∀ a b : Option (Fin r × Fin k), (C_kr k r).adj a b →
      ¬ (optChain hr1 a = optChain hr1 b ∧ optPos b = optPos a + 1) →
      k - 1 ≤ optPos a ∧
      ((optPos b = 0 ∧ (optChain hr1 a = optChain hr1 b → optPos a = k ∧ (optChain hr1 a).val = 0)) ∨
       (a = some (⟨1, by omega⟩, ⟨k - 1, by omega⟩) ∧ b = some (⟨0, by omega⟩, ⟨1, by omega⟩))) := by
    intro a b hadj hnj
    cases a with
    | none =>
        cases b with
        | none => exact False.elim hadj
        | some q => exact ⟨by dsimp [optPos]; omega, Or.inl ⟨hadj.1, fun _ => ⟨rfl, rfl⟩⟩⟩
    | some p =>
        rcases p with ⟨i, j⟩
        cases b with
        | none => exfalso; exact hnj ⟨Fin.ext hadj.1, by dsimp [optPos]; have := hadj.2; omega⟩
        | some q =>
            rcases q with ⟨i', j'⟩
            rcases hadj with ⟨rfl, hs⟩ | ⟨hi0, hi'1, hend, hj'0⟩ | ⟨hi1, hi'0, hend, hj'1⟩ | ⟨hne, _, _, hend, hj'0⟩
            · exact absurd ⟨rfl, hs⟩ hnj
            · exact ⟨by dsimp [optPos]; omega, Or.inl ⟨hj'0, fun h => by have := congrArg Fin.val h; dsimp [optChain] at this; omega⟩⟩
            · exact ⟨by dsimp [optPos]; omega, Or.inr ⟨congrArg some (Prod.ext (Fin.ext hi1) (Fin.ext (by dsimp; omega))),
                congrArg some (Prod.ext (Fin.ext hi'0) (Fin.ext hj'1))⟩⟩
            · exact ⟨by dsimp [optPos]; omega, Or.inl ⟨hj'0, fun h => absurd h hne⟩⟩
  have hjump_unique : ∀ a₁ b₁ a₂ b₂ : Option (Fin r × Fin k),
      (C_kr k r).adj a₁ b₁ → ¬ (optChain hr1 a₁ = optChain hr1 b₁ ∧ optPos b₁ = optPos a₁ + 1) →
      (C_kr k r).adj a₂ b₂ → ¬ (optChain hr1 a₂ = optChain hr1 b₂ ∧ optPos b₂ = optPos a₂ + 1) →
      optChain hr1 a₁ = optChain hr1 a₂ → optChain hr1 b₁ = optChain hr1 b₂ → a₁ = a₂ ∧ b₁ = b₂ := by
    intro a₁ b₁ a₂ b₂ h1 hnj1 h2 hnj2 hca hcb
    -- Every jump in `C_kr` has its exact `(optPos a, optPos b)` uniquely determined by `(optChain a, optChain b)`!
    have hdet : ∀ a b, (C_kr k r).adj a b → ¬ (optChain hr1 a = optChain hr1 b ∧ optPos b = optPos a + 1) →
        optPos a = (if (optChain hr1 a).val = 0 ∧ (optChain hr1 b).val ≠ 1 then k else k - 1) ∧
        optPos b = (if (optChain hr1 a).val = 1 ∧ (optChain hr1 b).val = 0 then 1 else 0) := by
      intro a b hadj hnj
      cases a with
      | none =>
          cases b with
          | none => exact False.elim hadj
          | some q => simp [optChain, optPos, hadj.1, hadj.2]
      | some p =>
          rcases p with ⟨i, j⟩
          cases b with
          | none => exfalso; exact hnj ⟨Fin.ext hadj.1, by dsimp [optPos]; have := hadj.2; omega⟩
          | some q =>
              rcases q with ⟨i', j'⟩
              rcases hadj with ⟨rfl, hs⟩ | ⟨hi0, hi'1, hend, hj'0⟩ | ⟨hi1, hi'0, hend, hj'1⟩ | ⟨_, hne0, hnot, hend, hj'0⟩
              · exact absurd ⟨rfl, hs⟩ hnj
              · simp [optChain, optPos, hi0, hi'1, hj'0]; omega
              · simp [optChain, optPos, hi1, hi'0, hj'1]; omega
              · simp [optChain, optPos, hne0, hnot, hj'0]; omega
    obtain ⟨ha1, hb1⟩ := hdet a₁ b₁ h1 hnj1
    obtain ⟨ha2, hb2⟩ := hdet a₂ b₂ h2 hnj2
    rw [hca, hcb] at ha1 hb1
    exact ⟨optChain_pos_inj hr1 hca (ha1.trans ha2.symm), optChain_pos_inj hr1 hcb (hb1.trans hb2.symm)⟩
  -- Characterize walks with `countJumps ≥ 2` and `length ≤ k`: ONLY the unique walk `W*` from `(1, k-1)` to `(1, 0)`!
  have htwo_jumps : ∀ {u v} (w : (C_kr k r).Walk u v), w.length ≤ k → 2 ≤ countJumps hr1 w →
      u = some (⟨1, by omega⟩, ⟨k - 1, by omega⟩) ∧ v = some (⟨1, by omega⟩, ⟨0, by omega⟩) ∧
      countJumps hr1 w = 2 ∧
      ∃ (h1 : (C_kr k r).adj u (some (⟨0, by omega⟩, ⟨1, by omega⟩)))
        (mid : (C_kr k r).Walk (some (⟨0, by omega⟩, ⟨1, by omega⟩)) (some (⟨0, by omega⟩, ⟨k - 1, by omega⟩)))
        (h2 : (C_kr k r).adj (some (⟨0, by omega⟩, ⟨k - 1, by omega⟩)) v),
        countJumps hr1 mid = 0 ∧ w = .cons h1 (mid.append (.single h2)) := by
    intro u v w hlen hge2
    obtain ⟨a₁, b₁, p₁, h₁, q₁, hw1, hp1z, hnj1, hj1⟩ := split_first_jump hr1 w (by omega)
    obtain ⟨a₂, b₂, p₂, h₂, q₂, hq1, hp2z, hnj2, hj2⟩ := split_first_jump hr1 q₁ (by omega)
    obtain ⟨_, hbr1⟩ := hjump_props a₁ b₁ h₁ hnj1
    obtain ⟨ha2_ge, hbr2⟩ := hjump_props a₂ b₂ h₂ hnj2
    obtain ⟨hcp1, hpp1⟩ := countJumps_zero_eq hr1 p₁ hp1z
    obtain ⟨hcp2, hpp2⟩ := countJumps_zero_eq hr1 p₂ hp2z
    have hw_len : w.length = p₁.length + 1 + p₂.length + 1 + q₂.length := by
      rw [hw1, hq1, Walk.length_append, Walk.length, Walk.length_append, Walk.length]; omega
    rcases hbr1 with ⟨hb1_0, _⟩ | ⟨rfl, rfl⟩
    · omega
    · -- `a₁ = (1, k-1)`, `b₁ = (0, 1)`, so `p₂.length ≥ k - 2`, forcing `p₁.length = 0`, `q₂.length = 0`, `optPos a₂ = k - 1`!
      have hb1_pos : optPos (some (⟨0, by omega⟩, ⟨1, by omega⟩) : Option (Fin r × Fin k)) = 1 := rfl
      rw [hb1_pos] at hpp2
      have hp1_0 : p₁.length = 0 := by omega
      have hq2_0 : q₂.length = 0 := by omega
      have ha2_pos : optPos a₂ = k - 1 := by omega
      cases p₁ with
      | cons _ _ => simp [Walk.length] at hp1_0
      | nil =>
          cases q₂ with
          | cons _ _ => simp [Walk.length] at hq2_0
          | nil =>
              have ha2_eq : a₂ = some (⟨0, hr1⟩, ⟨k - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hk) Nat.one_pos⟩) :=
                optChain_pos_inj hr1 hcp2.symm ha2_pos
              subst ha2_eq
              -- The only jump arc from `(0, k - 1)` is to `(1, 0)`!
              have h1r : 1 < r := by omega
              have h0k : 0 < k := by omega
              have hv_eq : v = some (⟨1, h1r⟩, ⟨0, h0k⟩) := by
                cases v with
                | none => exfalso; exact hnj2 ⟨rfl, by dsimp [optPos]; omega⟩
                | some q =>
                    rcases q with ⟨i', j'⟩
                    rcases h₂ with ⟨rfl, hs⟩ | ⟨_, hi'1, _, hj'0⟩ | ⟨h1, _, _, _⟩ | ⟨_, hne0, _, _, _⟩
                    · exact absurd ⟨rfl, hs⟩ hnj2
                    · exact congrArg some (Prod.ext (Fin.ext hi'1) (Fin.ext hj'0))
                    · dsimp at h1; omega
                    · exact absurd rfl hne0
              subst hv_eq
              refine ⟨rfl, rfl, by simp [hj1, hj2, countJumps], h₁, p₂, h₂, hp2z, ?_⟩
              simp [hw1, hq1, Walk.append, Walk.single]
  intro u v w₁ w₂ hl1 hl2
  by_cases h2_1 : 2 ≤ countJumps hr1 w₁
  · obtain ⟨rfl, rfl, _, h1a, mida, h2a, hmidaz, hw1eq⟩ := htwo_jumps w₁ hl1 h2_1
    by_cases h2_2 : 2 ≤ countJumps hr1 w₂
    · obtain ⟨_, _, _, h1b, midb, h2b, hmidbz, hw2eq⟩ := htwo_jumps w₂ hl2 h2_2
      rw [hw1eq, hw2eq, walk_eq_of_countJumps_zero hr1 mida midb hmidaz hmidbz]
    · exfalso
      rcases Nat.eq_zero_or_pos (countJumps hr1 w₂) with hz2 | hp2
      · obtain ⟨_, hp⟩ := countJumps_zero_eq hr1 w₂ hz2
        dsimp [optPos] at hp; omega
      · obtain ⟨a, b, p, h, q, hw2, hpz, hnj, hjq⟩ := split_first_jump hr1 w₂ hp2
        have hqz : countJumps hr1 q = 0 := by omega
        obtain ⟨hcp, _⟩ := countJumps_zero_eq hr1 p hpz
        obtain ⟨hcq, _⟩ := countJumps_zero_eq hr1 q hqz
        obtain ⟨_, hbr⟩ := hjump_props a b h hnj
        rcases hbr with ⟨_, hret⟩ | ⟨_, hb0⟩
        · have := (hret (hcp.symm.trans hcq.symm)).2
          rw [← hcp] at this; dsimp [optChain] at this; omega
        · rw [hb0] at hcq; dsimp [optChain] at hcq
          have := congrArg Fin.val hcq; dsimp at this; omega
  · by_cases h2_2 : 2 ≤ countJumps hr1 w₂
    · exfalso
      obtain ⟨rfl, rfl, _, _, _, _, _, _⟩ := htwo_jumps w₂ hl2 h2_2
      rcases Nat.eq_zero_or_pos (countJumps hr1 w₁) with hz1 | hp1
      · obtain ⟨_, hp⟩ := countJumps_zero_eq hr1 w₁ hz1
        dsimp [optPos] at hp; omega
      · obtain ⟨a, b, p, h, q, hw1, hpz, hnj, hjq⟩ := split_first_jump hr1 w₁ hp1
        have hqz : countJumps hr1 q = 0 := by omega
        obtain ⟨hcp, _⟩ := countJumps_zero_eq hr1 p hpz
        obtain ⟨hcq, _⟩ := countJumps_zero_eq hr1 q hqz
        obtain ⟨_, hbr⟩ := hjump_props a b h hnj
        rcases hbr with ⟨_, hret⟩ | ⟨_, hb0⟩
        · have := (hret (hcp.symm.trans hcq.symm)).2
          rw [← hcp] at this; dsimp [optChain] at this; omega
        · rw [hb0] at hcq; dsimp [optChain] at hcq
          have := congrArg Fin.val hcq; dsimp at this; omega
    · -- Both walks have `countJumps ≤ 1`!
      rcases Nat.eq_zero_or_pos (countJumps hr1 w₁) with hz1 | hp1 <;>
        rcases Nat.eq_zero_or_pos (countJumps hr1 w₂) with hz2 | hp2
      · exact walk_eq_of_countJumps_zero hr1 w₁ w₂ hz1 hz2
      · exfalso
        obtain ⟨hc, hp⟩ := countJumps_zero_eq hr1 w₁ hz1
        obtain ⟨a, b, p, h, q, hw2, hpz, hnj, hjq⟩ := split_first_jump hr1 w₂ hp2
        have hqz : countJumps hr1 q = 0 := by omega
        obtain ⟨hcp, hpp⟩ := countJumps_zero_eq hr1 p hpz
        obtain ⟨hcq, hpq⟩ := countJumps_zero_eq hr1 q hqz
        obtain ⟨_, hbr⟩ := hjump_props a b h hnj
        rcases hbr with ⟨hb0, hret⟩ | ⟨ha1, hb0⟩
        · have ha_k := (hret (hcp.symm.trans (hc.trans hcq.symm))).1
          have hlen2 : w₂.length = p.length + 1 + q.length := by rw [hw2, Walk.length_append, Walk.length]; omega
          omega
        · rw [ha1] at hcp; rw [hb0] at hcq
          have heq := hcp.symm.trans (hc.trans hcq.symm)
          have := congrArg Fin.val heq; dsimp [optChain] at this; omega
      · exfalso
        obtain ⟨hc, hp⟩ := countJumps_zero_eq hr1 w₂ hz2
        obtain ⟨a, b, p, h, q, hw1, hpz, hnj, hjq⟩ := split_first_jump hr1 w₁ hp1
        have hqz : countJumps hr1 q = 0 := by omega
        obtain ⟨hcp, hpp⟩ := countJumps_zero_eq hr1 p hpz
        obtain ⟨hcq, hpq⟩ := countJumps_zero_eq hr1 q hqz
        obtain ⟨_, hbr⟩ := hjump_props a b h hnj
        rcases hbr with ⟨hb0, hret⟩ | ⟨ha1, hb0⟩
        · have ha_k := (hret (hcp.symm.trans (hc.trans hcq.symm))).1
          have hlen1 : w₁.length = p.length + 1 + q.length := by rw [hw1, Walk.length_append, Walk.length]; omega
          omega
        · rw [ha1] at hcp; rw [hb0] at hcq
          have heq := hcp.symm.trans (hc.trans hcq.symm)
          have := congrArg Fin.val heq; dsimp [optChain] at this; omega
      · obtain ⟨a₁, b₁, p₁, h₁, q₁, hw1, hp1z, hnj1, hjq1⟩ := split_first_jump hr1 w₁ hp1
        obtain ⟨a₂, b₂, p₂, h₂, q₂, hw2, hp2z, hnj2, hjq2⟩ := split_first_jump hr1 w₂ hp2
        have hq1z : countJumps hr1 q₁ = 0 := by omega
        have hq2z : countJumps hr1 q₂ = 0 := by omega
        obtain ⟨hcp1, _⟩ := countJumps_zero_eq hr1 p₁ hp1z
        obtain ⟨hcq1, _⟩ := countJumps_zero_eq hr1 q₁ hq1z
        obtain ⟨hcp2, _⟩ := countJumps_zero_eq hr1 p₂ hp2z
        obtain ⟨hcq2, _⟩ := countJumps_zero_eq hr1 q₂ hq2z
        obtain ⟨rfl, rfl⟩ := hjump_unique a₁ b₁ a₂ b₂ h₁ hnj1 h₂ hnj2 (hcp1.symm.trans hcp2) (hcq1.trans hcq2.symm)
        rw [hw1, hw2, walk_eq_of_countJumps_zero hr1 p₁ p₂ hp1z hp2z,
          walk_eq_of_countJumps_zero hr1 q₁ q₂ hq1z hq2z]

lemma D_kr_isKGeodetic {k r : ℕ} (hk : 2 ≤ k) (_hr : 3 ≤ r) : (D_kr k r).IsKGeodetic k := by
  -- Helper: split a walk at length `m ≤ w.length`.
  have hsplit_at : ∀ {u v : Option (Fin r × Fin k)} (w : (D_kr k r).Walk u v) (m : ℕ), m ≤ w.length →
      ∃ (mid : Option (Fin r × Fin k)) (p : (D_kr k r).Walk u mid) (q : (D_kr k r).Walk mid v),
        p.length = m ∧ p.append q = w := by
    intro u v w m
    induction m generalizing u with
    | zero => intro _; exact ⟨u, .nil, w, rfl, rfl⟩
    | succ m ih =>
        intro hle
        cases w with
        | nil => simp [Walk.length] at hle
        | cons hadj r =>
            obtain ⟨mid, p, q, hpl, happ⟩ := ih r (by simp [Walk.length] at hle; omega)
            exact ⟨mid, .cons hadj p, q, by simp [Walk.length, hpl], by simp [Walk.append, happ]⟩
  -- Helper: a walk `w` from `some (i, j)` with `j + w.length < k` stays on chain `i`.
  have hstay_from : ∀ {i : Fin r} {j : Fin k} {v : Option (Fin r × Fin k)} (w : (D_kr k r).Walk (some (i, j)) v),
      j.val + w.length < k → ∃ j' : Fin k, j'.val = j.val + w.length ∧ v = some (i, j') := by
    have haux : ∀ {u v : Option (Fin r × Fin k)} (w : (D_kr k r).Walk u v),
        ∀ (i : Fin r) (j : Fin k), u = some (i, j) → j.val + w.length < k →
        ∃ j' : Fin k, j'.val = j.val + w.length ∧ v = some (i, j') := by
      intro u v w
      induction w with
      | nil => intro i j heq _; exact ⟨j, by simp [Walk.length], heq⟩
      | @cons _ b _ hadj r ih =>
          intro i j heq hlt; subst heq
          cases b with
          | none => have := hadj.2; simp [Walk.length] at hlt; omega
          | some q =>
              rcases q with ⟨i', j'⟩
              rcases hadj with ⟨rfl, hs⟩ | ⟨_, _, he, _⟩
              · obtain ⟨jf, hjf, rfl⟩ := ih i j' rfl (by simp [Walk.length] at hlt; omega)
                exact ⟨jf, by simp [Walk.length]; omega, rfl⟩
              · simp [Walk.length] at hlt; omega
    intro i j v w hlt; exact haux w i j rfl hlt
  have hstay_eq : ∀ {i : Fin r} {j j' : Fin k} (w₁ w₂ : (D_kr k r).Walk (some (i, j)) (some (i, j'))),
      j.val + w₁.length < k → j.val + w₂.length < k → w₁ = w₂ := by
    have haux : ∀ {u v : Option (Fin r × Fin k)} (w₁ w₂ : (D_kr k r).Walk u v),
        ∀ (i : Fin r) (j j' : Fin k), u = some (i, j) → v = some (i, j') →
        j.val + w₁.length < k → j.val + w₂.length < k → w₁ = w₂ := by
      intro u v w₁
      induction w₁ with
      | nil =>
          intro w₂ i j j' hu hv _ h2; subst hu
          injection hv with h'; cases (Prod.mk.inj h').2
          obtain ⟨jf, hjf, heq⟩ := hstay_from w₂ h2
          cases w₂ with
          | nil => rfl
          | cons _ _ =>
              injection heq with h''; have := congrArg (fun p : Fin r × Fin k => p.2.val) h''
              dsimp at this; simp [Walk.length] at hjf; omega
      | @cons _ b₁ _ ha₁ r₁ ih =>
          intro w₂ i j j' hu hv h1 h2; subst hu; subst hv
          cases b₁ with
          | none => have := ha₁.2; simp [Walk.length] at h1; omega
          | some q₁ =>
              rcases q₁ with ⟨i₁, j₁⟩
              rcases ha₁ with ⟨rfl, hs1⟩ | ⟨_, _, he, _⟩
              · have hstep1 : (D_kr k r).adj (some (i, j)) (some (i, j₁)) := Or.inl ⟨rfl, hs1⟩
                cases w₂ with
                | nil =>
                    obtain ⟨jf, hjf, heq⟩ := hstay_from (.cons hstep1 r₁) h1
                    injection heq with h'; have := congrArg (fun p : Fin r × Fin k => p.2.val) h'
                    dsimp at this; simp [Walk.length] at hjf; omega
                | @cons _ b₂ _ ha₂ r₂ =>
                    cases b₂ with
                    | none => have := ha₂.2; simp [Walk.length] at h2; omega
                    | some q₂ =>
                        rcases q₂ with ⟨i₂, j₂⟩
                        rcases ha₂ with ⟨rfl, hs2⟩ | ⟨_, _, he, _⟩
                        · have hj_eq : j₁ = j₂ := Fin.ext (hs1.trans hs2.symm)
                          subst hj_eq
                          exact congrArg (Walk.cons hstep1) (ih r₂ i j₁ j' rfl rfl
                            (by simp [Walk.length] at h1; omega) (by simp [Walk.length] at h2; omega))
                        · simp [Walk.length] at h2; omega
              · simp [Walk.length] at h1; omega
    intro i j j' w₁ w₂ h1 h2; exact haux w₁ w₂ i j j' rfl rfl h1 h2
  -- Helper: walk of length `≤ k` starting at `none`!
  have hfrom_none : ∀ {v : Option (Fin r × Fin k)} (w₁ w₂ : (D_kr k r).Walk none v),
      w₁.length ≤ k → w₂.length ≤ k → w₁ = w₂ := by
    intro v w₁ w₂ hl1 hl2
    cases w₁ with
    | nil =>
        cases w₂ with
        | nil => rfl
        | cons h₂ r₂ =>
            rename_i b₂
            cases b₂ with
            | none => exact False.elim h₂
            | some q₂ =>
                rcases q₂ with ⟨i₂, j₂⟩
                obtain ⟨_, _, heq⟩ := hstay_from r₂ (by simp [Walk.length] at hl2; have := h₂.2; omega)
                cases heq
    | cons h₁ r₁ =>
        rename_i b₁
        cases b₁ with
        | none => exact False.elim h₁
        | some q₁ =>
            rcases q₁ with ⟨i₁, j₁⟩
            obtain ⟨jf1, _, heq1⟩ := hstay_from r₁ (by simp [Walk.length] at hl1; have := h₁.2; omega)
            subst heq1
            cases w₂ with
            | cons h₂ r₂ =>
                rename_i b₂
                cases b₂ with
                | none => exact False.elim h₂
                | some q₂ =>
                    rcases q₂ with ⟨i₂, j₂⟩
                    obtain ⟨jf2, _, heq2⟩ := hstay_from r₂ (by simp [Walk.length] at hl2; have := h₂.2; omega)
                    injection heq2 with h'; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
                    have hj_eq : j₁ = j₂ := Fin.ext (h₁.2.trans h₂.2.symm)
                    subst hj_eq
                    exact congrArg (Walk.cons h₁) (hstay_eq r₁ r₂
                      (by simp [Walk.length] at hl1; have := h₁.2; omega)
                      (by simp [Walk.length] at hl2; have := h₂.2; omega))
  -- Split any walk `w : Walk (some (i, a)) v` of length `≤ k`: either `a + w.length < k` (pure chain walk),
  -- OR it reaches `(i, k - 1)` in `k - 1 - a` chain steps and takes a transition (length 1 direct jump, or length 1 to `none`,
  -- or length 2 through `none` to `(j, 0)`) followed by a pure chain suffix!
  have hsplit_some : ∀ {i : Fin r} {a : Fin k} {v : Option (Fin r × Fin k)} (w : (D_kr k r).Walk (some (i, a)) v),
      w.length ≤ k →
      (a.val + w.length < k) ∨
      (∃ (p : (D_kr k r).Walk (some (i, a)) (some (i, ⟨k - 1, by omega⟩)))
         (q : (D_kr k r).Walk (some (i, ⟨k - 1, by omega⟩)) v),
         p.length = k - 1 - a.val ∧ 1 ≤ q.length ∧ w = p.append q) := by
    intro i a v w hlen
    by_cases hlt : a.val + w.length < k
    · exact Or.inl hlt
    · right
      obtain ⟨mid, p, q, hplen, happ⟩ := hsplit_at w (k - 1 - a.val) (by omega)
      have hp_lt : a.val + p.length < k := by omega
      obtain ⟨jm, hjm, rfl⟩ := hstay_from p hp_lt
      have hjm_eq : jm = ⟨k - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) hk) Nat.one_pos⟩ := Fin.ext (by dsimp; omega)
      subst hjm_eq
      have hqpos : 1 ≤ q.length := by
        have := congrArg Walk.length happ; rw [Walk.length_append] at this; omega
      exact ⟨p, q, hplen, hqpos, happ.symm⟩
  intro u v w₁ w₂ hl1 hl2
  cases u with
  | none => exact hfrom_none w₁ w₂ hl1 hl2
  | some p =>
      rcases p with ⟨i, a⟩
      -- Helper: any positive-length walk `q` from `some (i, k - 1)` of length `≤ k` is uniquely determined by `v`!
      have hfrom_end : ∀ {v : Option (Fin r × Fin k)} (q₁ q₂ : (D_kr k r).Walk (some (i, ⟨k - 1, by omega⟩)) v),
          1 ≤ q₁.length → 1 ≤ q₂.length → q₁.length ≤ k → q₂.length ≤ k → q₁ = q₂ := by
        intro v q₁ q₂ h1pos h2pos h1le h2le
        cases q₁ with
        | nil => simp [Walk.length] at h1pos
        | cons h₁ r₁ =>
            rename_i b₁
            cases q₂ with
            | nil => simp [Walk.length] at h2pos
            | cons h₂ r₂ =>
                rename_i b₂
                cases b₁ with
                | none =>
                    cases b₂ with
                    | none => exact congrArg (Walk.cons h₁) (hfrom_none r₁ r₂ (by simp [Walk.length] at h1le; omega)
                        (by simp [Walk.length] at h2le; omega))
                    | some q2v =>
                        rcases q2v with ⟨i₂, j₂⟩
                        rcases h₂ with ⟨rfl, hs⟩ | ⟨hne, hnot, _, hj2_0⟩
                        · have := j₂.isLt; dsimp at hs; omega
                        · obtain ⟨jf2, _, heq2⟩ := hstay_from r₂ (by simp [Walk.length] at h2le; omega)
                          subst heq2
                          -- `r₁ : Walk none (some (i₂, jf2))` must step to `some (i₁, 0)` with `i₁ < 2`, forcing `i₂ = i₁ < 2`,
                          -- contradicting `hnot : ¬(i < 2 ∧ i₂ < 2)` (since `h₁.1 : i < 2`)!
                          cases r₁ with
                          | cons h1' r1' =>
                              rename_i b1'
                              cases b1' with
                              | none => exact False.elim h1'
                              | some q1' =>
                                  rcases q1' with ⟨i₁, j₁⟩
                                  obtain ⟨_, _, heq1⟩ := hstay_from r1' (by simp [Walk.length] at h1le; have := h1'.2; omega)
                                  injection heq1 with h'; rcases Prod.mk.inj h' with ⟨rfl, _⟩
                                  exact absurd ⟨h₁.1, h1'.1⟩ hnot
                | some q1v =>
                    rcases q1v with ⟨i₁, j₁⟩
                    rcases h₁ with ⟨rfl, hs⟩ | ⟨hne1, hnot1, _, hj1_0⟩
                    · have := j₁.isLt; dsimp at hs; omega
                    · obtain ⟨jf1, _, heq1⟩ := hstay_from r₁ (by simp [Walk.length] at h1le; omega)
                      subst heq1
                      cases b₂ with
                      | none =>
                          cases r₂ with
                          | cons h2' r2' =>
                              rename_i b2'
                              cases b2' with
                              | none => exact False.elim h2'
                              | some q2' =>
                                  rcases q2' with ⟨i₂, j₂⟩
                                  obtain ⟨_, _, heq2⟩ := hstay_from r2' (by simp [Walk.length] at h2le; have := h2'.2; omega)
                                  injection heq2 with h'; rcases Prod.mk.inj h' with ⟨rfl, _⟩
                                  exact absurd ⟨h₂.1, h2'.1⟩ hnot1
                      | some q2v =>
                          rcases q2v with ⟨i₂, j₂⟩
                          rcases h₂ with ⟨rfl, hs⟩ | ⟨hne2, hnot2, _, hj2_0⟩
                          · have := j₂.isLt; dsimp at hs; omega
                          · obtain ⟨jf2, _, heq2⟩ := hstay_from r₂ (by simp [Walk.length] at h2le; omega)
                            injection heq2 with h'; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
                            have hj_eq : j₁ = j₂ := Fin.ext (hj1_0.trans hj2_0.symm)
                            subst hj_eq
                            have hstep1 : (D_kr k r).adj (some (i, ⟨k - 1, by omega⟩)) (some (i₁, j₁)) :=
                              Or.inr ⟨hne1, hnot1, by dsimp; omega, hj1_0⟩
                            exact congrArg (Walk.cons hstep1)
                              (hstay_eq r₁ r₂ (by simp [Walk.length] at h1le; omega) (by simp [Walk.length] at h2le; omega))
      -- Helper: a pure chain walk (`a + w₁.length < k`) cannot share endpoint with a post-`k-1` walk (`w₂ = p₂.append q₂`) of length `≤ k`!
      have hcons_pos : ∀ {u₀ v₀ : Option (Fin r × Fin k)} (q : (D_kr k r).Walk u₀ v₀), 1 ≤ q.length →
          ∃ (b₀ : Option (Fin r × Fin k)) (h : (D_kr k r).adj u₀ b₀) (r : (D_kr k r).Walk b₀ v₀), q = .cons h r := by
        intro u₀ v₀ q hq
        cases q with
        | nil => simp [Walk.length] at hq
        | cons h r => exact ⟨_, h, r, rfl⟩
      have hno_cross : ∀ {w₁ w₂ : (D_kr k r).Walk (some (i, a)) v},
          a.val + w₁.length < k → w₂.length ≤ k →
          ∀ (p₂ : (D_kr k r).Walk (some (i, a)) (some (i, ⟨k - 1, by omega⟩)))
            (q₂ : (D_kr k r).Walk (some (i, ⟨k - 1, by omega⟩)) v),
            p₂.length = k - 1 - a.val → 1 ≤ q₂.length → w₂ = p₂.append q₂ → False := by
        intro w₁ w₂ hlt1 hl2 p₂ q₂ hp2 hq2pos hw2
        obtain ⟨jf, hjf, hv_eq⟩ := hstay_from w₁ hlt1
        have hq2le : q₂.length ≤ a.val + 1 := by
          have := congrArg Walk.length hw2; rw [Walk.length_append] at this; omega
        obtain ⟨b₂, h₂, r₂, hq2_eq⟩ := hcons_pos q₂ hq2pos
        rw [hq2_eq] at hq2le
        cases b₂ with
        | none =>
            have hr2pos : 1 ≤ r₂.length := by
              cases r₂ with
              | nil => cases hv_eq
              | cons _ _ => simp [Walk.length]
            obtain ⟨b2', h2', r2', hr2_eq⟩ := hcons_pos r₂ hr2pos
            rw [hr2_eq] at hq2le
            cases b2' with
            | none => exact False.elim h2'
            | some q2' =>
                rcases q2' with ⟨i₂, j₂⟩
                obtain ⟨jf2, hjf2, heq2⟩ := hstay_from r2' (by simp [Walk.length] at hq2le; have := a.isLt; have := h2'.2; omega)
                rw [hv_eq] at heq2
                injection heq2 with h'; rcases Prod.mk.inj h' with ⟨rfl, rfl⟩
                simp [Walk.length] at hq2le; have := h2'.2; omega
        | some q2v =>
            rcases q2v with ⟨i₂, j₂⟩
            rcases h₂ with ⟨rfl, hs⟩ | ⟨hne, _, _, hj2_0⟩
            · have := j₂.isLt; dsimp at hs; omega
            · obtain ⟨_, _, heq2⟩ := hstay_from r₂ (by simp [Walk.length] at hq2le; have := a.isLt; omega)
              rw [hv_eq] at heq2
              injection heq2 with h'; exact hne (Prod.mk.inj h').1
      rcases hsplit_some w₁ hl1 with h1 | ⟨p₁, q₁, hp1, hq1p, hw1⟩ <;>
        rcases hsplit_some w₂ hl2 with h2 | ⟨p₂, q₂, hp2, hq2p, hw2⟩
      · obtain ⟨jf, _, rfl⟩ := hstay_from w₁ h1
        exact hstay_eq w₁ w₂ h1 h2
      · exact False.elim (hno_cross h1 hl2 p₂ q₂ hp2 hq2p hw2)
      · exact False.elim (hno_cross h2 hl1 p₁ q₁ hp1 hq1p hw1)
      · have hp_eq := hstay_eq p₁ p₂ (by omega) (by omega)
        have hq1le : q₁.length ≤ k := by have := congrArg Walk.length hw1; rw [Walk.length_append] at this; omega
        have hq2le : q₂.length ≤ k := by have := congrArg Walk.length hw2; rw [Walk.length_append] at this; omega
        rw [hw1, hw2, hp_eq, hfrom_end q₁ q₂ hq1p hq2p hq1le hq2le]

lemma A_2r_isKGeodetic {r : ℕ} (_hr : 3 ≤ r) : (A_2r r).IsKGeodetic 2 := by
  -- Helper: any walk of length `≤ 2` in `A_2r` has length `0, 1,` or `2`!
  -- First, note `G_kr r 2` is `2`-geodetic (proved directly by length `≤ 2` case split).
  have h1_ne_0 : ∀ {u v : Option (Fin r × Fin 2)}, (A_2r r).adj u v → u ≠ v := by
    intro u v h heq; subst heq
    cases u with
    | none => exact h
    | some p =>
        rcases p with ⟨i, j⟩
        rcases h with ⟨_, hs⟩ | ⟨hne, _, _⟩
        · dsimp at hs; omega
        · exact hne rfl
  have h2_no_cyc : ∀ {u x : Option (Fin r × Fin 2)}, (A_2r r).adj u x → (A_2r r).adj x u → False := by
    intro u x h1 h2
    cases u with
    | none =>
        cases x with
        | none => exact h1
        | some p => exact absurd (h1.1.symm.trans h2.1) (by omega)
    | some p =>
        cases x with
        | none => exact absurd (h2.1.symm.trans h1.1) (by omega)
        | some q =>
            rcases p with ⟨i, j⟩; rcases q with ⟨i', j'⟩
            rcases h1 with ⟨rfl, hs1⟩ | ⟨hne1, he1, h01⟩ <;> rcases h2 with ⟨hii, hs2⟩ | ⟨hne2, he2, h02⟩
            · dsimp at hs1 hs2; omega
            · exact hne2 rfl
            · exact hne1 hii.symm
            · dsimp at he1 h01 he2 h02; omega
  have h2_ne_1 : ∀ {u x v : Option (Fin r × Fin 2)},
      (A_2r r).adj u x → (A_2r r).adj x v → (A_2r r).adj u v → False := by
    intro u x v h1 h2 h3
    cases u with
    | none =>
        cases v with
        | none => exact h3
        | some pv =>
            rcases pv with ⟨iv, jv⟩
            cases x with
            | none => exact h1
            | some px =>
                rcases px with ⟨ix, jx⟩
                rcases h2 with ⟨rfl, hs⟩ | ⟨_, _, h0⟩
                · have := h1.2; have := h3.2; dsimp at hs; omega
                · have := h3.2; dsimp at h0; omega
    | some pu =>
        rcases pu with ⟨iu, ju⟩
        cases v with
        | none =>
            cases x with
            | none => exact h2
            | some px =>
                rcases px with ⟨ix, jx⟩
                rcases h1 with ⟨rfl, hs⟩ | ⟨_, he, _⟩
                · have := h2.2; dsimp at hs; omega
                · have := h3.2; dsimp at he; omega
        | some pv =>
            rcases pv with ⟨iv, jv⟩
            cases x with
            | none =>
                -- `pu = (0, 0)`, `pv = (1, 1)`: cannot have `(G_kr r 2).adj (0, 0) (1, 1)`!
                rcases h3 with ⟨hii, _⟩ | ⟨_, he, _⟩
                · have := congrArg Fin.val hii; dsimp at this; have := h1.1; have := h2.1; omega
                · dsimp at he; have := h1.2; omega
            | some px =>
                rcases px with ⟨ix, jx⟩
                rcases h1 with ⟨rfl, hs1⟩ | ⟨hne1, he1, h01⟩ <;> rcases h2 with ⟨hii2, hs2⟩ | ⟨hne2, he2, h02⟩
                · have := jv.isLt; dsimp at hs1 hs2; omega
                · rcases h3 with ⟨_, hs3⟩ | ⟨_, he3, _⟩
                  · dsimp at hs1 hs3 h02; omega
                  · dsimp at hs1 he3; omega
                · rcases h3 with ⟨hii3, _⟩ | ⟨_, _, h03⟩
                  · exact hne1 (hii3.trans hii2.symm)
                  · dsimp at hs2 h01 h03; omega
                · dsimp at h01 he2; omega
  have h2_uniq : ∀ {u x₁ x₂ v : Option (Fin r × Fin 2)},
      (A_2r r).adj u x₁ → (A_2r r).adj x₁ v → (A_2r r).adj u x₂ → (A_2r r).adj x₂ v → x₁ = x₂ := by
    intro u x₁ x₂ v ha1 hb1 ha2 hb2
    cases u with
    | none =>
        cases x₁ with
        | none => exact False.elim ha1
        | some p₁ =>
            cases x₂ with
            | none => exact False.elim ha2
            | some p₂ => exact congrArg some (Prod.ext (Fin.ext (ha1.1.trans ha2.1.symm)) (Fin.ext (ha1.2.trans ha2.2.symm)))
    | some pu =>
        rcases pu with ⟨iu, ju⟩
        cases v with
        | none =>
            cases x₁ with
            | none => exact False.elim hb1
            | some p₁ =>
                cases x₂ with
                | none => exact False.elim hb2
                | some p₂ => exact congrArg some (Prod.ext (Fin.ext (hb1.1.trans hb2.1.symm)) (Fin.ext (hb1.2.trans hb2.2.symm)))
        | some pv =>
            rcases pv with ⟨iv, jv⟩
            cases x₁ with
            | none =>
                cases x₂ with
                | none => rfl
                | some p₂ =>
                    rcases p₂ with ⟨i₂, j₂⟩
                    rcases ha2 with ⟨rfl, _⟩ | ⟨_, he2, _⟩
                    · rcases hb2 with ⟨hii, _⟩ | ⟨_, _, h0⟩
                      · have := congrArg Fin.val hii; dsimp at this; have := ha1.1; have := hb1.1; omega
                      · dsimp at h0; have := hb1.2; omega
                    · dsimp at he2; have := ha1.2; omega
            | some p₁ =>
                rcases p₁ with ⟨i₁, j₁⟩
                cases x₂ with
                | none =>
                    rcases ha1 with ⟨rfl, _⟩ | ⟨_, he1, _⟩
                    · rcases hb1 with ⟨hii, _⟩ | ⟨_, _, h0⟩
                      · have := congrArg Fin.val hii; dsimp at this; have := ha2.1; have := hb2.1; omega
                      · dsimp at h0; have := hb2.2; omega
                    · dsimp at he1; have := ha2.2; omega
                | some p₂ =>
                    rcases p₂ with ⟨i₂, j₂⟩
                    rcases ha1 with ⟨rfl, hs1⟩ | ⟨hne1, he1, h01⟩ <;> rcases ha2 with ⟨hii2, hs2⟩ | ⟨hne2, he2, h02⟩
                    · dsimp at hii2 hs1 hs2
                      exact congrArg some (Prod.ext hii2 (Fin.ext (hs1.trans hs2.symm)))
                    · dsimp at hs1 he2; have := j₁.isLt; omega
                    · dsimp at he1 hs2; have := j₂.isLt; omega
                    · rcases hb1 with ⟨rfl, _⟩ | ⟨_, he1', _⟩
                      · rcases hb2 with ⟨hii2', _⟩ | ⟨_, he2', _⟩
                        · exact congrArg some (Prod.ext hii2'.symm (Fin.ext (h01.trans h02.symm)))
                        · dsimp at h02 he2'; omega
                      · dsimp at h01 he1'; omega
  intro u v w₁ w₂ hl1 hl2
  cases w₁ with
  | nil =>
      cases w₂ with
      | nil => rfl
      | cons ha₂ r₂ =>
          cases r₂ with
          | nil => exact absurd rfl (h1_ne_0 ha₂)
          | cons hb₂ r₂' =>
              cases r₂' with
              | nil => exact False.elim (h2_no_cyc ha₂ hb₂)
              | cons _ _ => simp [Walk.length] at hl2
  | cons ha₁ r₁ =>
      cases r₁ with
      | nil =>
          cases w₂ with
          | nil => exact absurd rfl (h1_ne_0 ha₁)
          | cons ha₂ r₂ =>
              cases r₂ with
              | nil => rfl
              | cons hb₂ r₂' =>
                  cases r₂' with
                  | nil => exact False.elim (h2_ne_1 ha₂ hb₂ ha₁)
                  | cons _ _ => simp [Walk.length] at hl2
      | cons hb₁ r₁' =>
          cases r₁' with
          | cons _ _ => simp [Walk.length] at hl1
          | nil =>
              cases w₂ with
              | nil => exact False.elim (h2_no_cyc ha₁ hb₁)
              | cons ha₂ r₂ =>
                  cases r₂ with
                  | nil => exact False.elim (h2_ne_1 ha₁ hb₁ ha₂)
                  | cons hb₂ r₂' =>
                      cases r₂' with
                      | cons _ _ => simp [Walk.length] at hl2
                      | nil =>
                          have hx := h2_uniq ha₁ hb₁ ha₂ hb₂
                          subst hx; rfl

/-! ### Pairwise Non-Isomorphism of All Listed Extremal Digraphs (`r ≥ 4`, Step 5.3 Part 2) -/

/-- Exact in-degree of every vertex of `D_kr k r` (by self-converseness). -/
lemma D_kr_inDeg {k r : ℕ} (hk : 2 ≤ k) (hr : 3 ≤ r) (v : Option (Fin r × Fin k)) :
    (D_kr k r).inDeg v = match v with
      | none => 2
      | some (_, j) => if j.val = 0 then r - 1 else 1 := by
  have h1 : ∀ u, (D_kr k r).inDeg u = (D_kr k r).outDeg (flipFixNoneEquiv k r u) := by
    intro u
    let φ0 : (D_kr k r).Iso (D_kr k r).rev := {
      toEquiv := flipFixNoneEquiv k r
      map_adj_iff := fun a b => by
        have hdir : ∀ x y, (D_kr k r).adj x y → (D_kr k r).adj (flipFixNoneEquiv k r y) (flipFixNoneEquiv k r x) := by
          intro x y hadj
          cases x with
          | none =>
              cases y with
              | none => exact hadj
              | some q =>
                  rcases q with ⟨i', j'⟩
                  exact ⟨hadj.1, by change (k - 1 - j'.val) + 1 = k; have := hadj.2; omega⟩
          | some p =>
              rcases p with ⟨i, j⟩
              cases y with
              | none => exact ⟨hadj.1, by change k - 1 - j.val = 0; have := hadj.2; omega⟩
              | some q =>
                  rcases q with ⟨i', j'⟩
                  rcases hadj with ⟨rfl, hs⟩ | ⟨hne, hnot, hend, hj0⟩
                  · exact Or.inl ⟨rfl, by have := j'.isLt; change k - 1 - j.val = (k - 1 - j'.val) + 1; omega⟩
                  · exact Or.inr ⟨hne.symm, fun ⟨h1, h2⟩ => hnot ⟨h2, h1⟩,
                      by change (k - 1 - j'.val) + 1 = k; omega, by change k - 1 - j.val = 0; omega⟩
        refine ⟨hdir a b, fun h' => ?_⟩
        have h2 := hdir _ _ h'
        have hinv : ∀ x, flipFixNoneEquiv k r (flipFixNoneEquiv k r x) = x := (flipFixNoneEquiv k r).left_inv
        rwa [hinv, hinv] at h2
    }
    have hdeg := inDeg_of_iso φ0 u
    rw [← outDeg_eq_inDeg_rev] at hdeg
    exact hdeg
  rw [h1, D_kr_outDeg hk hr]
  cases v with
  | none => rfl
  | some p =>
      rcases p with ⟨i, j⟩
      change (if (k - 1 - j.val) + 1 < k then 1 else r - 1) = (if j.val = 0 then r - 1 else 1)
      by_cases hj0 : j.val = 0
      · simp only [hj0, ↓reduceIte, Nat.sub_zero, show ¬(k - 1 + 1 < k) by omega]
      · have hlt : k - 1 - j.val + 1 < k := by have := j.isLt; omega
        simp only [hj0, ↓reduceIte, hlt]

/-- Exact in-degree of every vertex of `A_2r r` (`r ≥ 3`). -/
lemma A_2r_inDeg {r : ℕ} (hr : 3 ≤ r) (v : Option (Fin r × Fin 2)) :
    (A_2r r).inDeg v = match v with
      | none => 1
      | some (i, j) =>
          if j.val = 1 then (if i.val = 1 then 2 else 1)
          else r - 1 := by
  classical
  let swap01 : Fin r → Fin r := fun i =>
    if i.val = 0 then ⟨1, by omega⟩ else if i.val = 1 then ⟨0, by omega⟩ else i
  have hswap_inv : ∀ i : Fin r, swap01 (swap01 i) = i := fun i => by
    dsimp [swap01]
    by_cases h0 : i.val = 0
    · simp only [h0, ↓reduceIte]; exact Fin.ext (by dsimp; omega)
    · by_cases h1 : i.val = 1
      · simp only [h1, ↓reduceIte]; exact Fin.ext (by dsimp; omega)
      · simp only [h0, h1, ↓reduceIte]
  let e0 : Option (Fin r × Fin 2) ≃ Option (Fin r × Fin 2) :=
    involEquiv (fun v => match v with
      | none => none
      | some (i, j) => some (swap01 i, ⟨1 - j.val, by have := j.isLt; omega⟩))
      (fun v => by
        cases v with
        | none => rfl
        | some p => dsimp; congr 1; exact Prod.ext (hswap_inv p.1) (Fin.ext (by have := p.2.isLt; dsimp; omega)))
  let φ0 : (A_2r r).Iso (A_2r r).rev := {
    toEquiv := e0
    map_adj_iff := fun a b => by
      have hswap_inj : Function.Injective swap01 := Function.LeftInverse.injective hswap_inv
      have hdir : ∀ x y, (A_2r r).adj x y → (A_2r r).adj (e0 y) (e0 x) := by
        intro x y hadj
        cases x with
        | none =>
            cases y with
            | none => exact hadj
            | some q =>
                rcases q with ⟨i', j'⟩
                have hi'1 : i'.val = 1 := hadj.1
                have hj'1 : j'.val = 1 := hadj.2
                change (swap01 i').val = 0 ∧ 1 - j'.val = 0
                exact ⟨by simp [swap01, hi'1], by omega⟩
        | some p =>
            rcases p with ⟨i, j⟩
            cases y with
            | none =>
                have hi0 : i.val = 0 := hadj.1
                have hj0 : j.val = 0 := hadj.2
                change (swap01 i).val = 1 ∧ 1 - j.val = 1
                exact ⟨by dsimp [swap01]; simp only [hi0, ↓reduceIte], by omega⟩
            | some q =>
                rcases q with ⟨i', j'⟩
                rcases hadj with ⟨rfl, hs⟩ | ⟨hne, he, h0⟩
                · exact Or.inl ⟨rfl, by have := j'.isLt; change 1 - j.val = (1 - j'.val) + 1; dsimp at hs; omega⟩
                · exact Or.inr ⟨fun h => hne (hswap_inj h.symm),
                    by change (1 - j'.val) + 1 = 2; dsimp at h0; omega,
                    by change 1 - j.val = 0; dsimp at he; omega⟩
      refine ⟨hdir a b, fun h' => ?_⟩
      have h2 := hdir _ _ h'
      have hinv : ∀ x, e0 (e0 x) = x := e0.left_inv
      rwa [hinv, hinv] at h2
  }
  have hdeg := inDeg_of_iso φ0 v
  rw [← outDeg_eq_inDeg_rev, A_2r_outDeg hr] at hdeg
  rw [hdeg]
  cases v with
  | none => rfl
  | some p =>
      rcases p with ⟨i, j⟩
      dsimp [φ0, e0, involEquiv, swap01]
      by_cases hj1 : j.val = 1
      · simp only [hj1, ↓reduceIte, Nat.sub_self]
        by_cases hi1 : i.val = 1
        · simp [hi1]
        · by_cases hi0 : i.val = 0
          · simp [hi0]
          · simp [hi0, hi1]
      · have hj0 : j.val = 0 := by have := j.isLt; omega
        simp [hj0]

/-- The `2r` models indexed by `ExtremalIdx r` are pairwise non-isomorphic for `k ≥ 2` and `r ≥ 4`. -/
lemma extremalDigraph_pairwise_noniso {k r : ℕ} (hk : 2 ≤ k) (hr : 4 ≤ r)
    (idx₁ idx₂ : ExtremalIdx r) (hne : idx₁ ≠ idx₂) :
    IsEmpty ((extremalDigraph k r idx₁).Iso (extremalDigraph k r idx₂)) := by
  have hB_inR : ∀ t < r, ∃ v, (B_krt k r t).inDeg v = r := fun t ht =>
    ⟨some (⟨0, by omega⟩, ⟨0, by omega⟩), by rw [B_krt_inDeg hk (by omega) ht]; simp⟩
  have hB_outR : ∀ t < r, (∃ v, (B_krt k r t).outDeg v = r) ↔ t = 0 ∨ t = r - 1 := fun t ht => by
    constructor
    · rintro ⟨v, hv⟩
      rw [B_krt_outDeg hk (by omega) ht] at hv
      cases v with
      | none => dsimp at hv; omega
      | some p =>
          rcases p with ⟨i, j⟩; dsimp at hv
          split_ifs at hv <;> omega
    · rintro (rfl | rfl)
      · exact ⟨none, by rw [B_krt_outDeg hk (by omega) ht]; simp⟩
      · exact ⟨some (⟨0, by omega⟩, ⟨k - 1, by omega⟩), by
          rw [B_krt_outDeg hk (by omega) ht]; simp [show ¬(k - 1 + 1 < k) by omega]; omega⟩
  have hC_no_inR : ∀ v, (C_kr k r).inDeg v ≠ r := fun v => by
    rw [C_kr_inDeg hk (by omega)]; cases v with | none => dsimp; omega | some p => dsimp; split_ifs <;> omega
  have hC_no_outR : ∀ v, (C_kr k r).outDeg v ≠ r := fun v => by
    rw [C_kr_outDeg hk (by omega)]; cases v with | none => dsimp; omega | some p => dsimp; split_ifs <;> omega
  have hD_no_inR : ∀ v, (D_kr k r).inDeg v ≠ r := fun v => by
    rw [D_kr_inDeg hk (by omega)]; cases v with | none => dsimp; omega | some p => dsimp; split_ifs <;> omega
  have hD_no_outR : ∀ v, (D_kr k r).outDeg v ≠ r := fun v => by
    rw [D_kr_outDeg hk (by omega)]; cases v with | none => dsimp; omega | some p => dsimp; split_ifs <;> omega
  -- Helper: `B_krt k r t₁ ≅ B_krt k r t₂ → t₁ = t₂` (`t₁, t₂ < r`)!
  have hB_inj : ∀ t₁ t₂, t₁ < r → t₂ < r → (B_krt k r t₁).Iso (B_krt k r t₂) → t₁ = t₂ := by
    intro t₁ t₂ ht1 ht2 φ
    have houtR_iff : (t₁ = 0 ∨ t₁ = r - 1) ↔ (t₂ = 0 ∨ t₂ = r - 1) := by
      rw [← hB_outR t₁ ht1, ← hB_outR t₂ ht2]
      exact ⟨fun ⟨v, hv⟩ => ⟨φ.toEquiv v, (outDeg_of_iso φ v).symm.trans hv⟩,
        fun ⟨w, hw⟩ => ⟨φ.toEquiv.symm w, (outDeg_of_iso φ.symm w).symm.trans hw⟩⟩
    by_cases h1end : t₁ = 0 ∨ t₁ = r - 1
    · have h2end := houtR_iff.mp h1end
      have hadj_B0 : ∃ u v, (B_krt k r 0).outDeg u = r ∧ (B_krt k r 0).inDeg v = r ∧ (B_krt k r 0).adj u v :=
        ⟨none, some (⟨0, by omega⟩, ⟨0, by omega⟩),
          by rw [B_krt_outDeg hk (by omega) (by omega)]; simp,
          by rw [B_krt_inDeg hk (by omega) (by omega)]; simp, ⟨rfl, Or.inl rfl⟩⟩
      have hno_Br1 : ¬ ∃ u v, (B_krt k r (r - 1)).outDeg u = r ∧ (B_krt k r (r - 1)).inDeg v = r ∧
          (B_krt k r (r - 1)).adj u v := by
        rintro ⟨u, v, hu, hv, hadj⟩
        rw [B_krt_outDeg hk (by omega) (by omega)] at hu
        rw [B_krt_inDeg hk (by omega) (by omega)] at hv
        cases u with
        | none => dsimp at hu; omega
        | some pu =>
            cases v with
            | none => dsimp at hv; omega
            | some pv =>
                dsimp at hu hv
                have hu0 : pu.1.val = 0 ∧ pu.2.val + 1 = k := by
                  by_cases hlt : pu.2.val + 1 < k
                  · simp [hlt] at hu; omega
                  · simp only [hlt, ↓reduceIte] at hu
                    split_ifs at hu with h0
                    · exact ⟨h0, by have := pu.2.isLt; omega⟩
                    · omega
                have hv0 : pv.1.val = 0 ∧ pv.2.val = 0 := by
                  by_cases hp : 0 < pv.2.val
                  · simp [hp] at hv; omega
                  · simp only [hp, ↓reduceIte] at hv
                    split_ifs at hv with h0
                    · exact ⟨h0, by omega⟩
                    · omega
                rcases hadj with ⟨_, hs⟩ | ⟨hne, _, _, _⟩
                · omega
                · exact hne (Fin.ext (hu0.1.trans hv0.1.symm))
      rcases h1end with rfl | rfl <;> rcases h2end with rfl | rfl
      · rfl
      · exfalso; rcases hadj_B0 with ⟨u, v, hu, hv, ha⟩
        exact hno_Br1 ⟨φ.toEquiv u, φ.toEquiv v, (outDeg_of_iso φ u).symm.trans hu,
          (inDeg_of_iso φ v).symm.trans hv, (φ.map_adj_iff u v).mp ha⟩
      · exfalso; rcases hadj_B0 with ⟨u, v, hu, hv, ha⟩
        exact hno_Br1 ⟨φ.toEquiv.symm u, φ.toEquiv.symm v,
          (outDeg_of_iso φ.symm u).symm.trans hu,
          (inDeg_of_iso φ.symm v).symm.trans hv,
          (φ.map_adj_iff _ _).mpr (by simpa using ha)⟩
      · rfl
    · have h2end : ¬ (t₂ = 0 ∨ t₂ = r - 1) := mt houtR_iff.mpr h1end
      have hchar : ∀ t, 1 ≤ t → t ≤ r - 2 → ∀ v : Option (Fin r × Fin k),
          (2 ≤ (B_krt k r t).outDeg v ∧ ∃ u, (B_krt k r t).adj u v ∧ 2 ≤ (B_krt k r t).outDeg u) ↔ v = none := by
        intro t ht1 ht2 v
        constructor
        · rintro ⟨hv2, u, hadj, hu2⟩
          cases v with
          | none => rfl
          | some pv =>
              rcases pv with ⟨iv, jv⟩
              exfalso
              rw [B_krt_outDeg hk (by omega) (by omega)] at hv2
              dsimp at hv2
              have hv_end : jv.val + 1 = k := by
                by_contra hlt; have : jv.val + 1 < k := by have := jv.isLt; omega
                simp [this] at hv2
              cases u with
              | none => have := hadj.1; omega
              | some pu =>
                  rcases pu with ⟨iu, ju⟩
                  rcases hadj with ⟨rfl, hs⟩ | ⟨_, _, h0, _⟩
                  · rw [B_krt_outDeg hk (by omega) (by omega)] at hu2
                    dsimp at hu2
                    have : ju.val + 1 < k := by omega
                    simp [this] at hu2
                  · omega
        · rintro rfl
          refine ⟨by rw [B_krt_outDeg hk (by omega) (by omega)]; dsimp; omega,
            some (⟨0, by omega⟩, ⟨k - 1, by omega⟩), ⟨rfl, by dsimp; omega⟩, ?_⟩
          rw [B_krt_outDeg hk (by omega) (by omega)]
          simp [show ¬(k - 1 + 1 < k) by omega]; omega
      have hnone_map : φ.toEquiv none = none := by
        rw [← hchar t₂ (by omega) (by omega)]
        obtain ⟨hv, u, hadj, hu⟩ := (hchar t₁ (by omega) (by omega) none).mpr rfl
        exact ⟨by rw [← outDeg_of_iso φ none]; exact hv, φ.toEquiv u, (φ.map_adj_iff u none).mp hadj,
          by rw [← outDeg_of_iso φ u]; exact hu⟩
      have hout_eq := (outDeg_of_iso φ none).symm
      rw [hnone_map, B_krt_outDeg hk (by omega) ht1, B_krt_outDeg hk (by omega) ht2] at hout_eq
      dsimp at hout_eq; omega
  -- Helper: `C_kr k r ≇ D_kr k r` (split `k ≥ 3` vs `k = 2`)!
  have hCD_noniso : IsEmpty ((C_kr k r).Iso (D_kr k r)) := ⟨fun φ => by
    let w := φ.toEquiv.symm none
    have hw_in : (C_kr k r).inDeg w = 2 := by
      rw [inDeg_of_iso φ w]; simp only [w, Equiv.apply_symm_apply]; rw [D_kr_inDeg hk (by omega)]
    have hw_out : (C_kr k r).outDeg w = 2 := by
      rw [outDeg_of_iso φ w]; simp only [w, Equiv.apply_symm_apply]; rw [D_kr_outDeg hk (by omega)]
    have hD_in_out : ∀ u, (D_kr k r).adj u none → (D_kr k r).outDeg u = r - 1 := by
      intro u hu; cases u with
      | none => exact False.elim hu
      | some p =>
          have hend : p.2.val + 1 = k := hu.2
          rw [D_kr_outDeg hk (by omega)]; dsimp; simp [show ¬(p.2.val + 1 < k) by omega]
    have hw_in_out : ∀ u, (C_kr k r).adj u w → (C_kr k r).outDeg u = r - 1 := by
      intro u hu
      have h1 : (D_kr k r).adj (φ.toEquiv u) none := by
        have := (φ.map_adj_iff u w).mp hu; simpa [w] using this
      rw [outDeg_of_iso φ u]; exact hD_in_out _ h1
    rw [C_kr_inDeg hk (by omega)] at hw_in
    rw [C_kr_outDeg hk (by omega)] at hw_out
    cases hw_eq : w with
    | none => rw [hw_eq] at hw_in; dsimp at hw_in; omega
    | some p =>
        rw [hw_eq] at hw_in hw_out hw_in_out
        rcases p with ⟨i, j⟩; dsimp at hw_in hw_out
        by_cases hj0 : j.val = 0
        · simp [hj0] at hw_in; omega
        · simp only [hj0, ↓reduceIte] at hw_in
          by_cases h01 : i.val = 0 ∧ j.val = 1
          · have hadj_u : (C_kr k r).adj (some (i, ⟨0, by omega⟩)) (some (i, j)) := Or.inl ⟨rfl, by dsimp; omega⟩
            have hout_u := hw_in_out (some (i, ⟨0, by omega⟩)) hadj_u
            rw [C_kr_outDeg hk (by omega)] at hout_u
            dsimp at hout_u
            have : (0 : ℕ) + 1 < k := by omega
            simp [this] at hout_u; omega
          · simp [h01] at hw_in
  ⟩
  -- Now dispatch all pairs of `ExtremalIdx r`!
  refine ⟨fun φ => ?_⟩
  rcases idx₁ with (t₁ | t₁) | b₁ <;> rcases idx₂ with (t₂ | t₂) | b₂
  · exact hne (congrArg (Sum.inl ∘ Sum.inl) (Fin.ext (hB_inj t₁.val t₂.val t₁.isLt t₂.isLt φ)))
  · obtain ⟨v, hv⟩ := hB_inR t₁.val t₁.isLt
    have h2 : (B_krt k r (t₂.val + 1)).outDeg (φ.toEquiv v) = r := by
      have h := (inDeg_of_iso φ v).symm; dsimp [extremalDigraph] at h; rw [← outDeg_eq_inDeg_rev] at h; exact h.trans hv
    have := (hB_outR (t₂.val + 1) (by have := t₂.isLt; omega)).mp ⟨φ.toEquiv v, h2⟩
    have := t₂.isLt; omega
  · obtain ⟨v, hv⟩ := hB_inR t₁.val t₁.isLt
    have h2 := (inDeg_of_iso φ v).symm.trans hv
    cases b₂
    · exact hC_no_inR _ h2
    · exact hD_no_inR _ h2
  · obtain ⟨v, hv⟩ := hB_inR t₂.val t₂.isLt
    have h1 : (B_krt k r (t₁.val + 1)).outDeg (φ.toEquiv.symm v) = r := by
      have h := (inDeg_of_iso φ.symm v).symm; dsimp [extremalDigraph] at h; rw [← outDeg_eq_inDeg_rev] at h; exact h.trans hv
    have := (hB_outR (t₁.val + 1) (by have := t₁.isLt; omega)).mp ⟨φ.toEquiv.symm v, h1⟩
    have := t₁.isLt; omega
  · have heq := hB_inj (t₁.val + 1) (t₂.val + 1) (by have := t₁.isLt; omega) (by have := t₂.isLt; omega) φ.rev
    exact hne (congrArg (Sum.inl ∘ Sum.inr) (Fin.ext (by omega)))
  · obtain ⟨v, hv⟩ := hB_inR (t₁.val + 1) (by have := t₁.isLt; omega)
    have h1 : (B_krt k r (t₁.val + 1)).rev.outDeg v = r := by rw [← inDeg_eq_outDeg_rev]; exact hv
    have h2 := (outDeg_of_iso φ v).symm.trans h1
    cases b₂
    · exact hC_no_outR _ h2
    · exact hD_no_outR _ h2
  · obtain ⟨v, hv⟩ := hB_inR t₂.val t₂.isLt
    have h1 := (inDeg_of_iso φ.symm v).symm.trans hv
    cases b₁
    · exact hC_no_inR _ h1
    · exact hD_no_inR _ h1
  · obtain ⟨v, hv⟩ := hB_inR (t₂.val + 1) (by have := t₂.isLt; omega)
    have h2 : (B_krt k r (t₂.val + 1)).rev.outDeg v = r := by rw [← inDeg_eq_outDeg_rev]; exact hv
    have h1 := (outDeg_of_iso φ.symm v).symm.trans h2
    cases b₁
    · exact hC_no_outR _ h1
    · exact hD_no_outR _ h1
  · cases b₁ <;> cases b₂
    · exact hne rfl
    · exact hCD_noniso.false φ
    · exact hCD_noniso.false φ.symm
    · exact hne rfl

/-- `A_2r r` is non-isomorphic to every `extremalDigraph 2 r idx` (`r ≥ 4`). -/
lemma A_2r_noniso_extremalDigraph {r : ℕ} (hr : 4 ≤ r) (idx : ExtremalIdx r) :
    IsEmpty ((A_2r r).Iso (extremalDigraph 2 r idx)) := ⟨fun φ => by
  have hA_no_inR : ∀ v, (A_2r r).inDeg v ≠ r := fun v => by
    rw [A_2r_inDeg (by omega)]; cases v with | none => dsimp; omega | some p => dsimp; split_ifs <;> omega
  have hA_no_outR : ∀ v, (A_2r r).outDeg v ≠ r := fun v => by
    rw [A_2r_outDeg (by omega)]; cases v with | none => dsimp; omega | some p => dsimp; split_ifs <;> omega
  have hA_bideg : ∃ v, (A_2r r).inDeg v = r - 1 ∧ (A_2r r).outDeg v = 2 :=
    ⟨some (⟨0, by omega⟩, ⟨0, by decide⟩),
      by rw [A_2r_inDeg (by omega)]; simp,
      by rw [A_2r_outDeg (by omega)]; simp⟩
  let v0 : Option (Fin r × Fin 2) := some (⟨0, by omega⟩, ⟨0, by decide⟩)
  rcases idx with (t | t) | b
  · have hB : (B_krt 2 r t.val).inDeg v0 = r := by rw [B_krt_inDeg (by omega) (by omega) t.isLt]; simp [v0]
    exact hA_no_inR _ ((inDeg_of_iso φ.symm v0).symm.trans hB)
  · have h1 : (B_krt 2 r (t.val + 1)).rev.outDeg v0 = r := by
      rw [← inDeg_eq_outDeg_rev, B_krt_inDeg (by omega) (by omega) (by have := t.isLt; omega)]; simp [v0]
    exact hA_no_outR _ ((outDeg_of_iso φ.symm v0).symm.trans h1)
  · rcases hA_bideg with ⟨v, hvin, hvout⟩
    have hin := (inDeg_of_iso φ v).symm.trans hvin
    have hout := (outDeg_of_iso φ v).symm.trans hvout
    cases b
    · dsimp [extremalDigraph] at hin hout
      rw [C_kr_inDeg (by omega) (by omega)] at hin
      rw [C_kr_outDeg (by omega) (by omega)] at hout
      cases hfv : φ.toEquiv v with
      | none => rw [hfv] at hin; dsimp at hin; omega
      | some p =>
          rw [hfv] at hin hout; rcases p with ⟨i, j⟩; dsimp at hin hout
          by_cases hj0 : j.val = 0
          · simp [hj0] at hout
          · simp only [hj0, ↓reduceIte] at hin; split_ifs at hin <;> omega
    · dsimp [extremalDigraph] at hin hout
      rw [D_kr_inDeg (by omega) (by omega)] at hin
      rw [D_kr_outDeg (by omega) (by omega)] at hout
      cases hfv : φ.toEquiv v with
      | none => rw [hfv] at hin; dsimp at hin; omega
      | some p =>
          rw [hfv] at hin hout; rcases p with ⟨i, j⟩; dsimp at hin hout
          by_cases hj0 : j.val = 0
          · simp [hj0] at hout
          · simp [hj0] at hin; omega
⟩

lemma extremalDigraph2_pairwise_noniso {r : ℕ} (hr : 4 ≤ r)
    (idx₁ idx₂ : Option (ExtremalIdx r)) (hne : idx₁ ≠ idx₂) :
    IsEmpty ((extremalDigraph2 r idx₁).Iso (extremalDigraph2 r idx₂)) := by
  cases idx₁ with
  | none =>
      cases idx₂ with
      | none => exact absurd rfl hne
      | some i₂ => exact A_2r_noniso_extremalDigraph hr i₂
  | some i₁ =>
      cases idx₂ with
      | none => exact ⟨fun φ => (A_2r_noniso_extremalDigraph hr i₁).false φ.symm⟩
      | some i₂ => exact extremalDigraph_pairwise_noniso (by omega) hr i₁ i₂ (fun h => hne (congrArg some h))

end KGeodeticTuran
