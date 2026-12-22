/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import KGeodeticTuran.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Zify

set_option autoImplicit false

@[expose] public section

namespace KGeodeticTuran

open Digraph

/-! ### Section 1: Lower Bound Construction (`f(n, k)`) -/

/-- Chain order `k + 1` for `i < s` and `k` for `i ≥ s`. -/
def chainLen (k s i : ℕ) : ℕ := if i < s then k + 1 else k

/-- Helper vertex type for the Section 1 lower-bound construction: `r` chains where chains
    `i < s` have order `k + 1` and chains `i ≥ s` have order `k`. -/
abbrev LowerVert (k r s : ℕ) := (i : Fin r) × Fin (chainLen k s i.val)

/-- Section 1 lower-bound digraph on `LowerVert k r s` (`r ≥ max 2 s`, `s < k`, `k ≥ 2`). -/
def lowerDigraph (k r s : ℕ) : Digraph (LowerVert k r s) where
  adj u v :=
    (u.1 = v.1 ∧ v.2.val = u.2.val + 1) ∨
    ((u.1 ≠ v.1 ∨ u.1.val < s) ∧ u.2.val + 1 = chainLen k s u.1.val ∧ v.2.val = 0)

lemma card_lowerVert {k r s : ℕ} (hsr : s ≤ r) :
    Fintype.card (LowerVert k r s) = k * r + s := by
  classical
  simp only [Fintype.card_sigma, Fintype.card_fin]
  simp only [chainLen]
  have hsplit : ∑ i : Fin r, (if i.val < s then k + 1 else k) =
      ∑ i : Fin r, (k + if i.val < s then 1 else 0) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> omega
  rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_comm r k]
  have hfilt : ∑ i : Fin r, (if i.val < s then 1 else 0) = s := by
    rw [Finset.sum_boole]
    have hcard : (Finset.univ.filter fun i : Fin r => i.val < s).card = s := by
      conv_rhs => rw [← Fintype.card_fin s, ← Finset.card_univ]
      refine Finset.card_bij (fun (i : Fin r) hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin s))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val (n := s)) h))
        (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt hsr⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩)
    simpa using hcard
  omega

/-- Counting jumps (non-chain arcs) along a walk in `lowerDigraph k r s`:
    an arc `u → v` in `lowerDigraph` is a jump iff `v.2.val = 0`. -/
private def walkJumps {k r s : ℕ} :
    ∀ {u v : LowerVert k r s}, (lowerDigraph k r s).Walk u v → ℕ
  | _, _, .nil => 0
  | _, _, .cons (v := v) _ p => (if v.2.val = 0 then 1 else 0) + walkJumps p

private lemma walk_no_jump_eq {k r s : ℕ} {u v : LowerVert k r s}
    (p : (lowerDigraph k r s).Walk u v) (hj : walkJumps p = 0) :
    u.1 = v.1 ∧ v.2.val = u.2.val + p.length := by
  induction p with
  | nil => simp [Walk.length]
  | cons h p ih =>
      rename_i a b c
      simp only [walkJumps] at hj
      have hb0 : b.2.val ≠ 0 := by intro h0; simp [h0] at hj
      have hjp : walkJumps p = 0 := by simp [hb0] at hj; exact hj
      rcases h with ⟨hab, hval⟩ | ⟨_, _, h0⟩
      · obtain ⟨hbc, hlen⟩ := ih hjp
        exact ⟨hab.trans hbc, by simp [Walk.length]; omega⟩
      · exact absurd h0 hb0

private lemma walk_no_jump_unique {k r s : ℕ} :
    ∀ {u v : LowerVert k r s} (p q : (lowerDigraph k r s).Walk u v),
      walkJumps p = 0 → walkJumps q = 0 → p = q
  | _, _, .nil, .nil, _, _ => rfl
  | _, _, .nil, .cons h q, _, hq => by
      obtain ⟨_, hlen⟩ := walk_no_jump_eq (.cons h q) hq
      simp [Walk.length] at hlen
  | _, _, .cons h p, .nil, hp, _ => by
      obtain ⟨_, hlen⟩ := walk_no_jump_eq (.cons h p) hp
      simp [Walk.length] at hlen
  | a, _, .cons (v := b) h p, .cons (v := b') h' q', hp, hq => by
      simp only [walkJumps] at hp hq
      have hb0 : b.2.val ≠ 0 := by intro h0; simp [h0] at hp
      have hb0' : b'.2.val ≠ 0 := by intro h0; simp [h0] at hq
      have hjp : walkJumps p = 0 := by simp [hb0] at hp; exact hp
      have hjq' : walkJumps q' = 0 := by simp [hb0'] at hq; exact hq
      have hs1 : a.1 = b.1 ∧ b.2.val = a.2.val + 1 := by
        rcases h with h1 | ⟨_, _, h0⟩
        · exact h1
        · exact absurd h0 hb0
      have hs2 : a.1 = b'.1 ∧ b'.2.val = a.2.val + 1 := by
        rcases h' with h1 | ⟨_, _, h0⟩
        · exact h1
        · exact absurd h0 hb0'
      have hbb' : b = b' := by
        rcases b with ⟨bi, bj⟩; rcases b' with ⟨bi', bj'⟩
        have hi : bi = bi' := hs1.1.symm.trans hs2.1
        subst hi
        exact Sigma.ext rfl (heq_of_eq (Fin.ext (hs1.2.trans hs2.2.symm)))
      subst hbb'
      exact congrArg (Walk.cons h) (walk_no_jump_unique p q' hjp hjq')

private lemma walk_ge_two_jumps_length {k r s : ℕ} (_hk : 2 ≤ k)
    {u v : LowerVert k r s} (p : (lowerDigraph k r s).Walk u v) (hj : 2 ≤ walkJumps p) :
    k + 1 ≤ p.length := by
  have hp_len : ∀ {x y : LowerVert k r s} (q : (lowerDigraph k r s).Walk x y),
      1 ≤ walkJumps q → k - x.2.val ≤ q.length := by
    intro x y q hq
    induction q with
    | nil => simp [walkJumps] at hq
    | cons hx q' ihq =>
        rename_i x₀ x₁ x₂
        simp only [walkJumps] at hq
        by_cases hx1 : x₁.2.val = 0
        · rcases hx with ⟨_, hv⟩ | ⟨_, hend, _⟩
          · omega
          · have hcl : k ≤ chainLen k s x₀.1.val := by unfold chainLen; split_ifs <;> omega
            simp [Walk.length]; omega
        · simp only [hx1, ↓reduceIte] at hq
          rcases hx with ⟨_, hv⟩ | ⟨_, _, h0⟩
          · have := ihq (by omega)
            simp [Walk.length]; omega
          · exact absurd h0 hx1
  induction p with
  | nil => simp [walkJumps] at hj
  | cons hadj p ih =>
      rename_i a b c
      simp only [walkJumps] at hj
      by_cases hb0 : b.2.val = 0
      · simp only [hb0, ↓reduceIte] at hj
        have h1 := hp_len p (by omega)
        simp only [Walk.length, hb0, Nat.sub_zero] at h1 ⊢
        omega
      · simp only [hb0, ↓reduceIte] at hj
        have := ih (by omega)
        simp [Walk.length]; omega

/-- Split a walk with `walkJumps p = 1` at its unique jump. -/
private lemma walk_one_jump_decomp {k r s : ℕ} {u v : LowerVert k r s}
    (p : (lowerDigraph k r s).Walk u v) (hj : walkJumps p = 1) :
    ∃ (e : LowerVert k r s) (st : LowerVert k r s)
      (p₁ : (lowerDigraph k r s).Walk u e) (hadj : (lowerDigraph k r s).adj e st)
      (p₂ : (lowerDigraph k r s).Walk st v),
      e.1 = u.1 ∧ e.2.val + 1 = chainLen k s u.1.val ∧
      st.1 = v.1 ∧ st.2.val = 0 ∧
      (u.1 ≠ v.1 ∨ u.1.val < s) ∧
      walkJumps p₁ = 0 ∧ walkJumps p₂ = 0 ∧
      p = p₁.append (.cons hadj p₂) := by
  induction p with
  | nil => simp [walkJumps] at hj
  | cons h p ih =>
      rename_i a b c
      simp only [walkJumps] at hj
      by_cases hb0 : b.2.val = 0
      · simp only [hb0, ↓reduceIte] at hj
        have hjp : walkJumps p = 0 := by omega
        have h' := h
        rcases h' with ⟨_, hv⟩ | ⟨hcond, hend, _⟩
        · omega
        · obtain ⟨hbc, _⟩ := walk_no_jump_eq p hjp
          refine ⟨a, b, .nil, h, p, rfl, hend, hbc, hb0, ?_, rfl, hjp, rfl⟩
          simpa [hbc] using hcond
      · simp only [hb0, ↓reduceIte] at hj
        have hjp : walkJumps p = 1 := by omega
        have h' := h
        rcases h' with ⟨hab, hval⟩ | ⟨_, _, h0⟩
        · obtain ⟨e, st, p₁, hadj, p₂, he1, he2, hst1, hst2, hcond, hj1, hj2, heq⟩ := ih hjp
          refine ⟨e, st, .cons h p₁, hadj, p₂, he1.trans hab.symm, ?_, hst1, hst2, ?_, ?_, hj2, ?_⟩
          · rw [hab]; exact he2
          · rw [hab]; exact hcond
          · simp [walkJumps, hb0, hj1]
          · rw [heq]; rfl
        · exact absurd h0 hb0

lemma lowerDigraph_isKGeodetic {k r s : ℕ} (hk : 2 ≤ k) :
    (lowerDigraph k r s).IsKGeodetic k := by
  intro u v w₁ w₂ h1 h2
  have hj1 : walkJumps w₁ ≤ 1 := by
    by_contra hgt; push Not at hgt
    have := walk_ge_two_jumps_length hk w₁ (by omega); omega
  have hj2 : walkJumps w₂ ≤ 1 := by
    by_contra hgt; push Not at hgt
    have := walk_ge_two_jumps_length hk w₂ (by omega); omega
  have hne01 : ∀ {x y : LowerVert k r s} (p₀ p₁ : (lowerDigraph k r s).Walk x y),
      walkJumps p₀ = 0 → walkJumps p₁ = 1 → p₁.length ≤ k → False := by
    intro x y p₀ p₁ h0 h1' hl1
    obtain ⟨hxy, hvy⟩ := walk_no_jump_eq p₀ h0
    obtain ⟨e, st, q₁, hadj, q₂, he1, he2, hst1, hst2, hcond, hq1, hq2, rfl⟩ :=
      walk_one_jump_decomp p₁ h1'
    have hxs : x.1.val < s := by
      rcases hcond with hne | hlt
      · exact absurd hxy hne
      · exact hlt
    have hcl : chainLen k s x.1.val = k + 1 := by unfold chainLen; simp [hxs]
    obtain ⟨_, hlen1⟩ := walk_no_jump_eq q₁ hq1
    obtain ⟨_, hlen2⟩ := walk_no_jump_eq q₂ hq2
    simp only [Walk.length_append, Walk.length] at hl1
    omega
  interval_cases hj1_val : walkJumps w₁ <;> interval_cases hj2_val : walkJumps w₂
  · exact walk_no_jump_unique w₁ w₂ hj1_val hj2_val
  · exact absurd (hne01 w₁ w₂ hj1_val hj2_val h2) False.elim
  · exact absurd (hne01 w₂ w₁ hj2_val hj1_val h1) False.elim
  · obtain ⟨e₁, st₁, p₁, h₁, q₁, he1a, he1b, hst1a, hst1b, _, hp1, hq1, rfl⟩ :=
      walk_one_jump_decomp w₁ hj1_val
    obtain ⟨e₂, st₂, p₂, h₂, q₂, he2a, he2b, hst2a, hst2b, _, hp2, hq2, rfl⟩ :=
      walk_one_jump_decomp w₂ hj2_val
    have he : e₁ = e₂ := by
      rcases e₁ with ⟨i₁, j₁⟩; rcases e₂ with ⟨i₂, j₂⟩
      have hi : i₁ = i₂ := he1a.trans he2a.symm
      subst hi
      have h1 : j₁.val + 1 = chainLen k s u.1.val := he1b
      have h2 : j₂.val + 1 = chainLen k s u.1.val := he2b
      exact Sigma.ext rfl (heq_of_eq (Fin.ext (by omega)))
    have hst : st₁ = st₂ := by
      rcases st₁ with ⟨i₁, j₁⟩; rcases st₂ with ⟨i₂, j₂⟩
      have hi : i₁ = i₂ := hst1a.trans hst2a.symm
      subst hi
      exact Sigma.ext rfl (heq_of_eq (Fin.ext (hst1b.trans hst2b.symm)))
    subst he; subst hst
    rw [walk_no_jump_unique p₁ p₂ hp1 hp2, walk_no_jump_unique q₁ q₂ hq1 hq2]

private lemma lowerDigraph_chain_walk {k r s : ℕ} (i : Fin r) (a b : ℕ)
    (ha : a ≤ b) (hb : b < chainLen k s i.val) :
    Nonempty ((lowerDigraph k r s).Walk ⟨i, ⟨a, lt_of_le_of_lt ha hb⟩⟩ ⟨i, ⟨b, hb⟩⟩) := by
  induction b with
  | zero =>
      have : a = 0 := by omega
      subst this; exact ⟨.nil⟩
  | succ b ih =>
      by_cases hab : a = b + 1
      · subst hab; exact ⟨.nil⟩
      · obtain ⟨p⟩ := ih (by omega) (by omega)
        have hstep : (lowerDigraph k r s).adj ⟨i, ⟨b, by omega⟩⟩ ⟨i, ⟨b + 1, hb⟩⟩ :=
          Or.inl ⟨rfl, rfl⟩
        exact ⟨p.append (.single hstep)⟩

lemma lowerDigraph_stronglyConnected {k r s : ℕ} (hk : 2 ≤ k) (hr : 2 ≤ r) :
    (lowerDigraph k r s).StronglyConnected := by
  intro u v
  have hcl : ∀ i : Fin r, 1 ≤ chainLen k s i.val := fun i => by
    unfold chainLen; split_ifs <;> omega
  have hcl_u : 1 ≤ chainLen k s u.1.val := hcl u.1
  have hu_lt : u.2.val < chainLen k s u.1.val := u.2.isLt
  have hv_lt : v.2.val < chainLen k s v.1.val := v.2.isLt
  let e_u : LowerVert k r s := ⟨u.1, ⟨chainLen k s u.1.val - 1, by omega⟩⟩
  let st_v : LowerVert k r s := ⟨v.1, ⟨0, hcl v.1⟩⟩
  obtain ⟨p1⟩ := lowerDigraph_chain_walk (k := k) (r := r) (s := s) u.1 u.2.val
    (chainLen k s u.1.val - 1) (by omega) (by omega)
  obtain ⟨p2⟩ := lowerDigraph_chain_walk (k := k) (r := r) (s := s) v.1 0 v.2.val
    (Nat.zero_le _) hv_lt
  have hjump : Nonempty ((lowerDigraph k r s).Walk e_u st_v) := by
    by_cases huv : u.1 ≠ v.1
    · refine ⟨.single (Or.inr ⟨Or.inl huv, ?_, rfl⟩)⟩
      dsimp [e_u]; omega
    · push Not at huv
      let w : Fin r := if u.1.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hwu : u.1 ≠ w := by
        intro heq; dsimp [w] at heq
        split_ifs at heq with h0
        · have := congrArg Fin.val heq; dsimp at this; omega
        · have := congrArg Fin.val heq; dsimp at this; exact h0 this
      have hcl_w : 1 ≤ chainLen k s w.val := hcl w
      let st_w : LowerVert k r s := ⟨w, ⟨0, hcl_w⟩⟩
      let e_w : LowerVert k r s := ⟨w, ⟨chainLen k s w.val - 1, by omega⟩⟩
      obtain ⟨pw⟩ := lowerDigraph_chain_walk (k := k) (r := r) (s := s) w 0
        (chainLen k s w.val - 1) (Nat.zero_le _) (by omega)
      have hj1 : (lowerDigraph k r s).adj e_u st_w :=
        Or.inr ⟨Or.inl hwu, by dsimp [e_u]; omega, rfl⟩
      have hj2 : (lowerDigraph k r s).adj e_w st_v :=
        Or.inr ⟨Or.inl (by rw [← huv]; exact hwu.symm), by dsimp [e_w]; omega, rfl⟩
      exact ⟨(Walk.single hj1).append (pw.append (Walk.single hj2))⟩
  obtain ⟨pj⟩ := hjump
  exact ⟨(p1.append pj).append p2⟩

lemma lowerDigraph_edgeCount {k r s : ℕ} (hk : 2 ≤ k) (hsr : s ≤ r) :
    (lowerDigraph k r s).edgeCount = r ^ 2 + (k - 2) * r + 2 * s := by
  classical
  rw [edgeCount_eq_sum_outDeg]
  have hout : ∀ u : LowerVert k r s,
      (lowerDigraph k r s).outDeg u =
      if u.2.val + 1 < chainLen k s u.1.val then 1
      else if u.1.val < s then r else r - 1 := by
    intro u
    unfold outDeg
    by_cases hlt : u.2.val + 1 < chainLen k s u.1.val
    · simp only [hlt, ↓reduceIte]
      have hset : (lowerDigraph k r s).outN u = {⟨u.1, ⟨u.2.val + 1, hlt⟩⟩} := by
        ext v
        rw [mem_outN, Finset.mem_singleton]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨_, hend, _⟩)
          · rcases v with ⟨vi, vj⟩; dsimp at h1 h2; subst h1
            exact Sigma.ext rfl (heq_of_eq (Fin.ext h2))
          · omega
        · intro hv; subst hv; exact Or.inl ⟨rfl, rfl⟩
      rw [hset, Finset.card_singleton]
    · simp only [hlt, ↓reduceIte]
      have hu_lt : u.2.val < chainLen k s u.1.val := u.2.isLt
      have hend : u.2.val + 1 = chainLen k s u.1.val := by omega
      by_cases hus : u.1.val < s
      · simp only [hus, ↓reduceIte]
        have hr_eq : (Finset.univ : Finset (Fin r)).card = r := by simp
        conv_rhs => rw [← hr_eq]
        refine Finset.card_bij (fun (v : LowerVert k r s) _ => v.1) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro v₁ hv₁ v₂ hv₂ h1
          rw [mem_outN] at hv₁ hv₂
          have h01 : v₁.2.val = 0 := by
            rcases hv₁ with ⟨h1', h⟩ | ⟨_, _, h⟩
            · have hlt1 := v₁.2.isLt
              have hcl : chainLen k s v₁.1.val = chainLen k s u.1.val := by rw [h1']
              omega
            · exact h
          have h02 : v₂.2.val = 0 := by
            rcases hv₂ with ⟨h2', h⟩ | ⟨_, _, h⟩
            · have hlt2 := v₂.2.isLt
              have hcl : chainLen k s v₂.1.val = chainLen k s u.1.val := by rw [h2']
              omega
            · exact h
          rcases v₁ with ⟨i₁, j₁⟩; rcases v₂ with ⟨i₂, j₂⟩
          have hi : i₁ = i₂ := h1
          subst hi
          exact Sigma.ext rfl (heq_of_eq (Fin.ext (h01.trans h02.symm)))
        · intro i _
          have hpos : 0 < chainLen k s i.val := by unfold chainLen; split_ifs <;> omega
          refine ⟨⟨i, ⟨0, hpos⟩⟩, (mem_outN _ _ _).mpr (Or.inr ⟨Or.inr hus, hend, rfl⟩), rfl⟩
      · simp only [hus, ↓reduceIte]
        have hcard_ne : (Finset.univ.filter fun i : Fin r => i ≠ u.1).card = r - 1 := by
          have : (Finset.univ.filter fun i : Fin r => i ≠ u.1) = Finset.univ.erase u.1 := by
            ext i; simp [Finset.mem_erase]
          rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        conv_rhs => rw [← hcard_ne]
        refine Finset.card_bij (fun (v : LowerVert k r s) _ => v.1) ?_ ?_ ?_
        · intro v hv
          rw [mem_outN] at hv
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases hv with ⟨h1', h⟩ | ⟨hcond, _, _⟩
          · have hlt1 := v.2.isLt
            have hcl : chainLen k s v.1.val = chainLen k s u.1.val := by rw [h1']
            omega
          · rcases hcond with hne | hlt'
            · exact hne.symm
            · exact absurd hlt' hus
        · intro v₁ hv₁ v₂ hv₂ h1
          rw [mem_outN] at hv₁ hv₂
          have h01 : v₁.2.val = 0 := by
            rcases hv₁ with ⟨h1', h⟩ | ⟨_, _, h⟩
            · have hlt1 := v₁.2.isLt
              have hcl : chainLen k s v₁.1.val = chainLen k s u.1.val := by rw [h1']
              omega
            · exact h
          have h02 : v₂.2.val = 0 := by
            rcases hv₂ with ⟨h2', h⟩ | ⟨_, _, h⟩
            · have hlt2 := v₂.2.isLt
              have hcl : chainLen k s v₂.1.val = chainLen k s u.1.val := by rw [h2']
              omega
            · exact h
          rcases v₁ with ⟨i₁, j₁⟩; rcases v₂ with ⟨i₂, j₂⟩
          have hi : i₁ = i₂ := h1
          subst hi
          exact Sigma.ext rfl (heq_of_eq (Fin.ext (h01.trans h02.symm)))
        · intro i hi
          have hne : i ≠ u.1 := (Finset.mem_filter.mp hi).2
          have hpos : 0 < chainLen k s i.val := by unfold chainLen; split_ifs <;> omega
          refine ⟨⟨i, ⟨0, hpos⟩⟩, (mem_outN _ _ _).mpr (Or.inr ⟨Or.inl hne.symm, hend, rfl⟩), rfl⟩
  simp_rw [hout]
  rw [Fintype.sum_sigma]
  have hinner : ∀ i : Fin r,
      (∑ j : Fin (chainLen k s i.val),
        if j.val + 1 < chainLen k s i.val then 1
        else if i.val < s then r else r - 1) =
      if i.val < s then k + r else (k - 1) + (r - 1) := by
    intro i
    by_cases his : i.val < s
    · have hcl : chainLen k s i.val = k + 1 := by unfold chainLen; simp [his]
      have hcast : ∀ (m : ℕ) (hm : m = k + 1),
          (∑ j : Fin m, if j.val + 1 < m then 1 else r) = k + r := by
        intro m hm; subst hm
        rw [Fin.sum_univ_castSucc]
        have h0 : ∀ j : Fin k, (if j.val + 1 < k + 1 then 1 else r) = 1 := fun j => by
          have := j.isLt; simp only [show j.val + 1 < k + 1 by omega, ↓reduceIte]
        simp [Finset.sum_const]
      simp only [his, ↓reduceIte]
      exact hcast (chainLen k s i.val) hcl
    · have hcl : chainLen k s i.val = k := by unfold chainLen; simp [his]
      have hcast : ∀ (m : ℕ) (hm : m = k),
          (∑ j : Fin m, if j.val + 1 < m then 1 else r - 1) = (k - 1) + (r - 1) := by
        intro m hm; subst hm
        obtain ⟨k', hk'⟩ : ∃ k', m = k' + 1 := ⟨m - 1, by omega⟩
        subst hk'
        rw [Fin.sum_univ_castSucc]
        simp [Finset.sum_const]
      simp only [his, ↓reduceIte]
      exact hcast (chainLen k s i.val) hcl
  simp_rw [hinner]
  have hsum : (∑ i : Fin r, if i.val < s then k + r else (k - 1) + (r - 1)) =
      (∑ i : Fin r, ((k - 1) + (r - 1))) + ∑ i : Fin r, (if i.val < s then 2 else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases his : i.val < s
    · have hr1 : 1 ≤ r := by omega
      simp only [his, ↓reduceIte]; omega
    · simp only [his, ↓reduceIte]; omega
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have h2s : (∑ i : Fin r, if i.val < s then 2 else 0) = 2 * s := by
    have : (∑ i : Fin r, if i.val < s then 2 else 0) =
        2 * (∑ i : Fin r, if i.val < s then 1 else 0) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; split_ifs <;> omega
    rw [this, Finset.sum_boole]
    have hcard : (Finset.univ.filter fun i : Fin r => i.val < s).card = s := by
      conv_rhs => rw [← Fintype.card_fin s, ← Finset.card_univ]
      refine Finset.card_bij (fun (i : Fin r) hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin s))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val (n := s)) h))
        (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt hsr⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩)
    simp only [Nat.cast_id]
    rw [hcard]
  rw [h2s]
  by_cases hr0 : r = 0
  · subst hr0; simp at hsr; subst hsr; simp
  · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
    have hk1 : 1 ≤ k := by omega
    have hmul : r * (k - 1 + (r - 1)) = r ^ 2 + (k - 2) * r := by
      zify [hk, hk1, hr1]; ring
    omega

/-- Lower bound attainment on `Fin n` for every `k ≥ 2` and `n ≥ k^2`. -/
theorem lower_bound_attained {k n : ℕ} (hk : 2 ≤ k) (hn : k ^ 2 ≤ n) :
    ∃ G : Digraph (Fin n),
      G.IsKGeodetic k ∧ G.StronglyConnected ∧ G.edgeCount = targetSize n k := by
  let r := n / k
  let s := n % k
  have hs : s < k := Nat.mod_lt n (by omega)
  have hdiv : k * r + s = n := Nat.div_add_mod n k
  have hrk : k ≤ r := by
    have : k * k ≤ k * r + s := by nlinarith
    nlinarith
  have hr2 : 2 ≤ r := by omega
  have hsr : s ≤ r := by omega
  have hcard : Fintype.card (LowerVert k r s) = n := by
    rw [card_lowerVert hsr, hdiv]
  let e : LowerVert k r s ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let G : Digraph (Fin n) := ⟨fun u v => (lowerDigraph k r s).adj (e.symm u) (e.symm v)⟩
  let φ : (lowerDigraph k r s).Iso G := ⟨e, fun u v => by simp [G]⟩
  refine ⟨G, (lowerDigraph_isKGeodetic hk).of_iso φ,
    (lowerDigraph_stronglyConnected hk hr2).of_iso φ, ?_⟩
  rw [← edgeCount_of_iso φ, lowerDigraph_edgeCount hk hsr]
  rfl

/-! ### Properties of `G_kr` -/

lemma G_kr_edgeCount {r k : ℕ} (hk : 2 ≤ k) (hr : 1 ≤ r) :
    (G_kr r k).edgeCount = r ^ 2 + (k - 2) * r := by
  classical
  rw [edgeCount_eq_sum_outDeg]
  have hout : ∀ u : Fin r × Fin k,
      (G_kr r k).outDeg u = if u.2.val + 1 < k then 1 else r - 1 := by
    intro ⟨i, j⟩
    unfold outDeg
    by_cases hlt : j.val + 1 < k
    · simp only [hlt, ↓reduceIte]
      have hset : (G_kr r k).outN (i, j) = {(i, ⟨j.val + 1, hlt⟩)} := by
        ext ⟨i', j'⟩
        rw [mem_outN, Finset.mem_singleton]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨_, hend, _⟩)
          · dsimp only at h1 h2; subst h1; exact Prod.ext rfl (Fin.ext h2)
          · dsimp only at hend; omega
        · intro h; cases h; exact Or.inl ⟨rfl, rfl⟩
      rw [hset, Finset.card_singleton]
    · simp only [hlt, ↓reduceIte]
      have hend : j.val + 1 = k := by have := j.isLt; omega
      have hcard_ne : (Finset.univ.filter fun i' : Fin r => i' ≠ i).card = r - 1 := by
        have : (Finset.univ.filter fun i' : Fin r => i' ≠ i) = Finset.univ.erase i := by
          ext i'; simp [Finset.mem_erase]
        rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      conv_rhs => rw [← hcard_ne]
      refine Finset.card_bij (fun (v : Fin r × Fin k) _ => v.1) ?_ ?_ ?_
      · intro v hv
        rw [mem_outN] at hv
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases hv with ⟨_, h2⟩ | ⟨hne, _, _⟩
        · dsimp only at h2; have := v.2.isLt; omega
        · exact hne.symm
      · intro v₁ hv₁ v₂ hv₂ h1
        rw [mem_outN] at hv₁ hv₂
        have h01 : v₁.2.val = 0 := by
          rcases hv₁ with ⟨_, h⟩ | ⟨_, _, h⟩
          · dsimp only at h; have := v₁.2.isLt; omega
          · exact h
        have h02 : v₂.2.val = 0 := by
          rcases hv₂ with ⟨_, h⟩ | ⟨_, _, h⟩
          · dsimp only at h; have := v₂.2.isLt; omega
          · exact h
        exact Prod.ext h1 (Fin.ext (h01.trans h02.symm))
      · intro i' hi'
        have hne : i' ≠ i := (Finset.mem_filter.mp hi').2
        exact ⟨(i', ⟨0, by omega⟩), (mem_outN _ _ _).mpr (Or.inr ⟨hne.symm, hend, rfl⟩), rfl⟩
  simp_rw [hout]
  rw [Fintype.sum_prod_type]
  dsimp only
  have hinner : (∑ j : Fin k, if j.val + 1 < k then 1 else r - 1) = (k - 1) + (r - 1) := by
    obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    subst hk'
    rw [Fin.sum_univ_castSucc]
    have h1 : (∑ j : Fin k', if (j.castSucc : Fin (k' + 1)).val + 1 < k' + 1 then 1 else r - 1) = k' := by
      calc (∑ j : Fin k', if (j.castSucc : Fin (k' + 1)).val + 1 < k' + 1 then 1 else r - 1)
          = ∑ _j : Fin k', 1 := Finset.sum_congr rfl fun j _ => by
              simp only [Fin.val_castSucc, show j.val + 1 < k' + 1 by have := j.isLt; omega, ↓reduceIte]
        _ = k' := by simp
    have h2 : (if (Fin.last k').val + 1 < k' + 1 then 1 else r - 1) = r - 1 := by
      dsimp [Fin.last]; simp
    rw [h1, h2, Nat.add_sub_cancel]
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hk1 : 1 ≤ k := by omega
  zify [hk, hk1, hr]; ring

/-! ### Section 6: Proof of Theorem 3 (`C6`: Non-Uniqueness at `n = 3k`) -/

lemma card_vertH {k : ℕ} (hk : 3 ≤ k) : Fintype.card (VertH k) = 3 * k := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  omega

/-- Out-degree of every vertex of `H_k`: `2` on `{a₀, a₁, a₂}`, `1` everywhere else. -/
private lemma H_k_outDeg {k : ℕ} (hk : 3 ≤ k) (u : VertH k) :
    (H_k k).outDeg u = match u with
      | Sum.inl x => if x.val < 3 then 2 else 1
      | Sum.inr _ => 1 := by
  classical
  unfold outDeg
  cases u with
  | inl x =>
      fin_cases x <;> dsimp only
      · have hs : (H_k k).outN (Sum.inl 0) = {Sum.inl 3, Sum.inl 4} := by
          ext v; rw [mem_outN]; cases v with
          | inl y => fin_cases y <;> simp [H_k]
          | inr p => rcases p with ⟨c, j⟩; simp [H_k]
        change ((H_k k).outN (Sum.inl 0)).card = 2
        rw [hs, Finset.card_pair (by intro h; cases h)]
      · have hs : (H_k k).outN (Sum.inl 1) = {Sum.inl 3, Sum.inl 4} := by
          ext v; rw [mem_outN]; cases v with
          | inl y => fin_cases y <;> simp [H_k]
          | inr p => rcases p with ⟨c, j⟩; simp [H_k]
        change ((H_k k).outN (Sum.inl 1)).card = 2
        rw [hs, Finset.card_pair (by intro h; cases h)]
      · have hs : (H_k k).outN (Sum.inl 2) = {Sum.inl 1, Sum.inl 5} := by
          ext v; rw [mem_outN]; cases v with
          | inl y => fin_cases y <;> simp [H_k]
          | inr p => rcases p with ⟨c, j⟩; simp [H_k]
        change ((H_k k).outN (Sum.inl 2)).card = 2
        rw [hs, Finset.card_pair (by intro h; cases h)]
      · have hs : (H_k k).outN (Sum.inl 3) = {Sum.inr (0, ⟨0, by omega⟩)} := by
          ext v; rw [mem_outN, Finset.mem_singleton]; cases v with
          | inl y => fin_cases y <;> simp [H_k]
          | inr p =>
              rcases p with ⟨c, j⟩
              simp only [Sum.inr.injEq, Prod.mk.injEq, H_k]
              constructor
              · rintro ⟨hj, hc⟩
                have hc0 : c = 0 := by
                  rcases hc with ⟨_, hc0⟩ | ⟨h4, _⟩ | ⟨h5, _⟩
                  · exact Fin.ext hc0
                  · simp at h4
                  · simp at h5
                exact ⟨hc0, Fin.ext hj⟩
              · rintro ⟨rfl, hj⟩; exact ⟨congrArg Fin.val hj, Or.inl ⟨rfl, rfl⟩⟩
        change ((H_k k).outN (Sum.inl 3)).card = 1
        rw [hs, Finset.card_singleton]
      · have hs : (H_k k).outN (Sum.inl 4) = {Sum.inr (1, ⟨0, by omega⟩)} := by
          ext v; rw [mem_outN, Finset.mem_singleton]; cases v with
          | inl y => fin_cases y <;> simp [H_k]
          | inr p =>
              rcases p with ⟨c, j⟩
              simp only [Sum.inr.injEq, Prod.mk.injEq, H_k]
              constructor
              · rintro ⟨hj, hc⟩
                have hc1 : c = 1 := by
                  rcases hc with ⟨h3, _⟩ | ⟨_, hc1⟩ | ⟨h5, _⟩
                  · simp at h3
                  · exact Fin.ext hc1
                  · simp at h5
                exact ⟨hc1, Fin.ext hj⟩
              · rintro ⟨rfl, hj⟩; exact ⟨congrArg Fin.val hj, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
        change ((H_k k).outN (Sum.inl 4)).card = 1
        rw [hs, Finset.card_singleton]
      · have hs : (H_k k).outN (Sum.inl 5) = {Sum.inr (2, ⟨0, by omega⟩)} := by
          ext v; rw [mem_outN, Finset.mem_singleton]; cases v with
          | inl y => fin_cases y <;> simp [H_k]
          | inr p =>
              rcases p with ⟨c, j⟩
              simp only [Sum.inr.injEq, Prod.mk.injEq, H_k]
              constructor
              · rintro ⟨hj, hc⟩
                have hc2 : c = 2 := by
                  rcases hc with ⟨h3, _⟩ | ⟨h4, _⟩ | ⟨_, hc2⟩
                  · simp at h3
                  · simp at h4
                  · exact Fin.ext hc2
                exact ⟨hc2, Fin.ext hj⟩
              · rintro ⟨rfl, hj⟩; exact ⟨congrArg Fin.val hj, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
        change ((H_k k).outN (Sum.inl 5)).card = 1
        rw [hs, Finset.card_singleton]
  | inr p =>
      rcases p with ⟨c, j⟩
      by_cases hlt : j.val + 1 < k - 2
      · have hs : (H_k k).outN (Sum.inr (c, j)) = {Sum.inr (c, ⟨j.val + 1, hlt⟩)} := by
          ext v; rw [mem_outN, Finset.mem_singleton]; cases v with
          | inl y =>
              simp only [H_k]
              constructor
              · rintro ⟨heq, _⟩; omega
              · intro h; exact nomatch h
          | inr q =>
              rcases q with ⟨c', j'⟩
              simp only [Sum.inr.injEq, Prod.mk.injEq, H_k]
              constructor
              · rintro ⟨rfl, hj'⟩; exact ⟨rfl, Fin.ext hj'⟩
              · rintro ⟨rfl, hj'⟩; exact ⟨rfl, congrArg Fin.val hj'⟩
        rw [hs, Finset.card_singleton]
      · have hend : j.val + 1 = k - 2 := by omega
        let target : Fin 6 := if c.val = 0 then 5 else if c.val = 1 then 2 else 0
        have hs : (H_k k).outN (Sum.inr (c, j)) = {Sum.inl target} := by
          ext v; rw [mem_outN, Finset.mem_singleton]; cases v with
          | inl y =>
              simp only [Sum.inl.injEq, H_k, target]
              fin_cases c <;> fin_cases y <;> simp [hend]
          | inr q =>
              rcases q with ⟨c', j'⟩
              simp only [H_k]
              constructor
              · rintro ⟨_, hj'⟩; omega
              · intro h; exact nomatch h
        rw [hs, Finset.card_singleton]

lemma H_k_edgeCount {k : ℕ} (hk : 3 ≤ k) : (H_k k).edgeCount = 3 * k + 3 := by
  classical
  rw [edgeCount_eq_sum_outDeg]
  simp_rw [H_k_outDeg hk]
  rw [Fintype.sum_sum_type]
  have h1 : (∑ x : Fin 6, if x.val < 3 then 2 else 1) = 9 := by decide
  have h2 : (∑ _ : Fin 3 × Fin (k - 2), (1 : ℕ)) = 3 * (k - 2) := by
    simp [Finset.sum_const, Fintype.card_prod]
  rw [h1, h2]; omega

/-- Explicit bijection `Fin (3 * k) ≃ VertH k` enumerating the Hamiltonian cycle of `H_k`. -/
private def hamToVert {k : ℕ} (hk : 3 ≤ k) (i : Fin (3 * k)) : VertH k :=
  if i.val = 0 then Sum.inl 0
  else if i.val = 1 then Sum.inl 4
  else if h2 : i.val < k then Sum.inr (1, ⟨i.val - 2, by omega⟩)
  else if i.val = k then Sum.inl 2
  else if i.val = k + 1 then Sum.inl 1
  else if i.val = k + 2 then Sum.inl 3
  else if h6 : i.val < 2 * k + 1 then Sum.inr (0, ⟨i.val - (k + 3), by omega⟩)
  else if i.val = 2 * k + 1 then Sum.inl 5
  else Sum.inr (2, ⟨i.val - (2 * k + 2), by omega⟩)

private def vertToHam {k : ℕ} (hk : 3 ≤ k) : VertH k → Fin (3 * k)
  | Sum.inl x =>
      if x.val = 0 then ⟨0, by omega⟩
      else if x.val = 4 then ⟨1, by omega⟩
      else if x.val = 2 then ⟨k, by omega⟩
      else if x.val = 1 then ⟨k + 1, by omega⟩
      else if x.val = 3 then ⟨k + 2, by omega⟩
      else ⟨2 * k + 1, by omega⟩
  | Sum.inr (c, j) =>
      if c.val = 1 then ⟨j.val + 2, by omega⟩
      else if c.val = 0 then ⟨k + 3 + j.val, by omega⟩
      else ⟨2 * k + 2 + j.val, by omega⟩

private lemma hamToVert_0 {k : ℕ} (hk : 3 ≤ k) (i : Fin (3 * k)) (h : i.val = 0) :
    hamToVert hk i = Sum.inl 0 := by unfold hamToVert; simp [h]
private lemma hamToVert_1 {k : ℕ} (hk : 3 ≤ k) (i : Fin (3 * k)) (h : i.val = 1) :
    hamToVert hk i = Sum.inl 4 := by unfold hamToVert; split_ifs <;> first | omega | rfl
private lemma hamToVert_p1 {k : ℕ} (hk : 3 ≤ k) (i : Fin (3 * k)) (h1 : 2 ≤ i.val) (h2 : i.val < k) :
    hamToVert hk i = Sum.inr (1, ⟨i.val - 2, by omega⟩) := by
  unfold hamToVert; split_ifs <;> first | omega | rfl
private lemma hamToVert_k {k : ℕ} (hk : 3 ≤ k) (i : Fin (3 * k)) (h : i.val = k) :
    hamToVert hk i = Sum.inl 2 := by
  unfold hamToVert; split_ifs <;> first | omega | rfl
private lemma hamToVert_k1 {k : ℕ} (hk : 3 ≤ k) (i : Fin (3 * k)) (h : i.val = k + 1) :
    hamToVert hk i = Sum.inl 1 := by
  unfold hamToVert; split_ifs <;> first | omega | rfl
private lemma hamToVert_k2 {k : ℕ} (hk : 3 ≤ k) (i : Fin (3 * k)) (h : i.val = k + 2) :
    hamToVert hk i = Sum.inl 3 := by
  unfold hamToVert; split_ifs <;> first | omega | rfl
private lemma hamToVert_p0 {k : ℕ} (hk : 3 ≤ k) (i : Fin (3 * k)) (h1 : k + 3 ≤ i.val) (h2 : i.val < 2 * k + 1) :
    hamToVert hk i = Sum.inr (0, ⟨i.val - (k + 3), by omega⟩) := by
  unfold hamToVert; split_ifs <;> first | omega | rfl
private lemma hamToVert_2k1 {k : ℕ} (hk : 3 ≤ k) (i : Fin (3 * k)) (h : i.val = 2 * k + 1) :
    hamToVert hk i = Sum.inl 5 := by
  unfold hamToVert; split_ifs <;> first | omega | rfl
private lemma hamToVert_p2 {k : ℕ} (hk : 3 ≤ k) (i : Fin (3 * k)) (h1 : 2 * k + 2 ≤ i.val) :
    hamToVert hk i = Sum.inr (2, ⟨i.val - (2 * k + 2), by omega⟩) := by
  unfold hamToVert; split_ifs <;> first | omega | rfl

private def hamEquiv {k : ℕ} (hk : 3 ≤ k) : Fin (3 * k) ≃ VertH k where
  toFun := hamToVert hk
  invFun := vertToHam hk
  left_inv i := by
    apply Fin.ext
    by_cases h0 : i.val = 0
    · rw [hamToVert_0 hk i h0]; simp [vertToHam, h0]
    by_cases h1 : i.val = 1
    · rw [hamToVert_1 hk i h1]; simp [vertToHam, h1]
    by_cases h2 : i.val < k
    · rw [hamToVert_p1 hk i (by omega) h2]; simp [vertToHam]; omega
    by_cases h3 : i.val = k
    · rw [hamToVert_k hk i h3]; simp [vertToHam, h3]
    by_cases h4 : i.val = k + 1
    · rw [hamToVert_k1 hk i h4]; simp [vertToHam, h4]
    by_cases h5 : i.val = k + 2
    · rw [hamToVert_k2 hk i h5]; simp [vertToHam, h5]
    by_cases h6 : i.val < 2 * k + 1
    · rw [hamToVert_p0 hk i (by omega) h6]; simp [vertToHam]; omega
    by_cases h7 : i.val = 2 * k + 1
    · rw [hamToVert_2k1 hk i h7]; simp [vertToHam, h7]
    · rw [hamToVert_p2 hk i (by omega)]; simp [vertToHam]; omega
  right_inv v := by
    cases v with
    | inl x =>
        fin_cases x
        · exact hamToVert_0 hk _ rfl
        · exact hamToVert_k1 hk _ rfl
        · exact hamToVert_k hk _ rfl
        · exact hamToVert_k2 hk _ rfl
        · exact hamToVert_1 hk _ rfl
        · exact hamToVert_2k1 hk _ rfl
    | inr p =>
        rcases p with ⟨c, j⟩
        fin_cases c
        · dsimp [vertToHam]; rw [hamToVert_p0 hk _ (by dsimp; omega) (by dsimp; have := j.isLt; omega)]
          exact congrArg Sum.inr (Prod.ext rfl (Fin.ext (by dsimp; omega)))
        · dsimp [vertToHam]; rw [hamToVert_p1 hk _ (by dsimp; omega) (by dsimp; have := j.isLt; omega)]
          exact congrArg Sum.inr (Prod.ext rfl (Fin.ext (by dsimp; omega)))
        · dsimp [vertToHam]; rw [hamToVert_p2 hk _ (by dsimp; omega)]
          exact congrArg Sum.inr (Prod.ext rfl (Fin.ext (by dsimp; omega)))

lemma H_k_isHamiltonian {k : ℕ} (hk : 3 ≤ k) : (H_k k).IsHamiltonian := by
  have hcard : Fintype.card (VertH k) = 3 * k := card_vertH hk
  have hpos : 0 < Fintype.card (VertH k) := by omega
  let e : Fin (Fintype.card (VertH k)) ≃ VertH k :=
    (Fin.castOrderIso hcard).toEquiv.trans (hamEquiv hk)
  refine ⟨hpos, e, fun i => ?_⟩
  have hstep : ∀ (m : Fin (3 * k)),
      (H_k k).adj (hamToVert hk m) (hamToVert hk ⟨(m.val + 1) % (3 * k), Nat.mod_lt _ (by omega)⟩) := by
    intro m
    let nxt : Fin (3 * k) := ⟨(m.val + 1) % (3 * k), Nat.mod_lt _ (by omega)⟩
    have hm_lt : m.val < 3 * k := m.isLt
    by_cases hlast : m.val + 1 = 3 * k
    · have hn0 : nxt.val = 0 := by dsimp [nxt]; rw [hlast, Nat.mod_self]
      rw [hamToVert_p2 hk m (by omega), hamToVert_0 hk nxt hn0]
      exact ⟨by dsimp; omega, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
    · have hnval : nxt.val = m.val + 1 := Nat.mod_eq_of_lt (by omega)
      by_cases h0 : m.val = 0
      · rw [hamToVert_0 hk m h0, hamToVert_1 hk nxt (by omega)]; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      by_cases h1 : m.val = 1
      · rw [hamToVert_1 hk m h1, hamToVert_p1 hk nxt (by omega) (by omega)]
        exact ⟨by dsimp; omega, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      by_cases h2 : m.val + 1 < k
      · rw [hamToVert_p1 hk m (by omega) (by omega), hamToVert_p1 hk nxt (by omega) (by omega)]
        exact ⟨rfl, by dsimp; omega⟩
      by_cases h2e : m.val + 1 = k
      · rw [hamToVert_p1 hk m (by omega) (by omega), hamToVert_k hk nxt (by omega)]
        exact ⟨by dsimp; omega, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      by_cases h3 : m.val = k
      · rw [hamToVert_k hk m h3, hamToVert_k1 hk nxt (by omega)]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
      by_cases h4 : m.val = k + 1
      · rw [hamToVert_k1 hk m h4, hamToVert_k2 hk nxt (by omega)]
        exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      by_cases h5 : m.val = k + 2
      · rw [hamToVert_k2 hk m h5, hamToVert_p0 hk nxt (by omega) (by omega)]
        exact ⟨by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩
      by_cases h6 : m.val + 1 < 2 * k + 1
      · rw [hamToVert_p0 hk m (by omega) (by omega), hamToVert_p0 hk nxt (by omega) (by omega)]
        exact ⟨rfl, by dsimp; omega⟩
      by_cases h6e : m.val + 1 = 2 * k + 1
      · rw [hamToVert_p0 hk m (by omega) (by omega), hamToVert_2k1 hk nxt (by omega)]
        exact ⟨by dsimp; omega, Or.inl ⟨rfl, rfl⟩⟩
      by_cases h7 : m.val = 2 * k + 1
      · rw [hamToVert_2k1 hk m h7, hamToVert_p2 hk nxt (by omega)]
        exact ⟨by dsimp; omega, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
      · rw [hamToVert_p2 hk m (by omega), hamToVert_p2 hk nxt (by omega)]
        exact ⟨rfl, by dsimp; omega⟩
  have hres := hstep (Fin.cast hcard i)
  have hfin : (⟨((Fin.cast hcard i).val + 1) % (3 * k), Nat.mod_lt _ (by omega)⟩ : Fin (3 * k)) =
      Fin.cast hcard ⟨(i.val + 1) % Fintype.card (VertH k), Nat.mod_lt _ hpos⟩ := by
    apply Fin.ext; simp [hcard]
  rw [hfin] at hres
  exact hres

lemma IsHamiltonian.stronglyConnected {V : Type} [Fintype V] {G : Digraph V}
    (h : G.IsHamiltonian) : G.StronglyConnected := by
  obtain ⟨hpos, e, hadj⟩ := h
  have hwalk : ∀ (a : Fin (Fintype.card V)) (d : ℕ),
      Nonempty (G.Walk (e a) (e ⟨(a.val + d) % Fintype.card V, Nat.mod_lt _ hpos⟩)) := by
    intro a d
    induction d with
    | zero =>
        have : (⟨(a.val + 0) % Fintype.card V, Nat.mod_lt _ hpos⟩ : Fin (Fintype.card V)) = a :=
          Fin.ext (by simpa using Nat.mod_eq_of_lt a.isLt)
        rw [this]; exact ⟨.nil⟩
    | succ d ih =>
        obtain ⟨p⟩ := ih
        let cur : Fin (Fintype.card V) := ⟨(a.val + d) % Fintype.card V, Nat.mod_lt _ hpos⟩
        have hstep := hadj cur
        have hmod : (cur.val + 1) % Fintype.card V = (a.val + (d + 1)) % Fintype.card V := by
          dsimp [cur]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
        have hfin : (⟨(cur.val + 1) % Fintype.card V, Nat.mod_lt _ hpos⟩ : Fin (Fintype.card V)) =
            ⟨(a.val + (d + 1)) % Fintype.card V, Nat.mod_lt _ hpos⟩ := Fin.ext hmod
        rw [hfin] at hstep
        exact ⟨p.append (.single hstep)⟩
  intro u v
  let a := e.symm u
  let b := e.symm v
  let d := (b.val + Fintype.card V - a.val) % Fintype.card V
  obtain ⟨p⟩ := hwalk a d
  have hfin : (⟨(a.val + d) % Fintype.card V, Nat.mod_lt _ hpos⟩ : Fin (Fintype.card V)) = b := by
    apply Fin.ext
    dsimp [d]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hsum : a.val + (b.val + Fintype.card V - a.val) = b.val + Fintype.card V := by
      have := a.isLt; omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt]
  rw [hfin] at p
  simpa [a, b] using (⟨p⟩ : Nonempty _)

/-- Deterministic unique successor function on non-branching vertices of `H_k` (`V \ {a₀, a₁, a₂}`). -/
private def H_k_next {k : ℕ} (hk : 3 ≤ k) : VertH k → VertH k
  | Sum.inl u =>
      if u.val = 3 then Sum.inr (0, ⟨0, by omega⟩)
      else if u.val = 4 then Sum.inr (1, ⟨0, by omega⟩)
      else if u.val = 5 then Sum.inr (2, ⟨0, by omega⟩)
      else Sum.inl u
  | Sum.inr (c, j) =>
      if hlt : j.val + 1 < k - 2 then Sum.inr (c, ⟨j.val + 1, hlt⟩)
      else if c.val = 0 then Sum.inl 5
      else if c.val = 1 then Sum.inl 2
      else Sum.inl 0

private def isBranch {k : ℕ} : VertH k → Prop
  | Sum.inl u => u.val < 3
  | Sum.inr _ => False

private lemma H_k_nonbranch_adj_unique {k : ℕ} (hk : 3 ≤ k) {u v : VertH k}
    (hnb : ¬ isBranch u) (hadj : (H_k k).adj u v) : v = H_k_next hk u := by
  cases u with
  | inl x =>
      fin_cases x
      · exact absurd (by decide : (0 : Fin 6).val < 3) hnb
      · exact absurd (by decide : (1 : Fin 6).val < 3) hnb
      · exact absurd (by decide : (2 : Fin 6).val < 3) hnb
      · cases v with
        | inl y => fin_cases y <;> simp [H_k] at hadj
        | inr p =>
            rcases p with ⟨c, j⟩
            simp only [H_k] at hadj
            rcases hadj with ⟨hj, hc⟩
            have hc0 : c = 0 := by
              rcases hc with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
              · exact Fin.ext h
              · simp at h
              · simp at h
            subst hc0; simp only [H_k_next]; exact congrArg Sum.inr (Prod.ext rfl (Fin.ext hj))
      · cases v with
        | inl y => fin_cases y <;> simp [H_k] at hadj
        | inr p =>
            rcases p with ⟨c, j⟩
            simp only [H_k] at hadj
            rcases hadj with ⟨hj, hc⟩
            have hc1 : c = 1 := by
              rcases hc with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
              · simp at h
              · exact Fin.ext h
              · simp at h
            subst hc1; simp only [H_k_next]; exact congrArg Sum.inr (Prod.ext rfl (Fin.ext hj))
      · cases v with
        | inl y => fin_cases y <;> simp [H_k] at hadj
        | inr p =>
            rcases p with ⟨c, j⟩
            simp only [H_k] at hadj
            rcases hadj with ⟨hj, hc⟩
            have hc2 : c = 2 := by
              rcases hc with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
              · simp at h
              · simp at h
              · exact Fin.ext h
            subst hc2; simp only [H_k_next]; exact congrArg Sum.inr (Prod.ext rfl (Fin.ext hj))
  | inr p =>
      rcases p with ⟨c, j⟩
      cases v with
      | inl y =>
          simp only [H_k] at hadj
          have hnotlt : ¬ (j.val + 1 < k - 2) := by omega
          unfold H_k_next
          simp only [hnotlt, ↓reduceDIte]
          fin_cases c <;> fin_cases y <;> simp at hadj ⊢
      | inr q =>
          rcases q with ⟨c', j'⟩
          simp only [H_k] at hadj
          rcases hadj with ⟨rfl, hj'⟩
          have hlt : j.val + 1 < k - 2 := by omega
          unfold H_k_next
          simp only [hlt, ↓reduceDIte]
          exact congrArg Sum.inr (Prod.ext rfl (Fin.ext hj'))

private def nonbranchRank {k : ℕ} : VertH k → ℕ
  | Sum.inl u =>
      if u.val = 3 then 0
      else if u.val = 5 then k - 1
      else 0
  | Sum.inr (c, j) =>
      if c.val = 0 then j.val + 1
      else if c.val = 1 then j.val + 1
      else k + j.val

private lemma H_k_nonbranch_rank_lt {k : ℕ} (hk : 3 ≤ k) {u v : VertH k}
    (hu : ¬ isBranch u) (hv : ¬ isBranch v) (hadj : (H_k k).adj u v) :
    nonbranchRank u < nonbranchRank v := by
  have hv_eq := H_k_nonbranch_adj_unique hk hu hadj
  subst hv_eq
  cases u with
  | inl x =>
      fin_cases x
      · exact absurd (by decide : (0 : Fin 6).val < 3) hu
      · exact absurd (by decide : (1 : Fin 6).val < 3) hu
      · exact absurd (by decide : (2 : Fin 6).val < 3) hu
      · simp [H_k_next, nonbranchRank]
      · simp [H_k_next, nonbranchRank]
      · simp [H_k_next, nonbranchRank]; omega
  | inr p =>
      rcases p with ⟨c, j⟩
      by_cases hlt : j.val + 1 < k - 2
      · fin_cases c <;> simp [H_k_next, hlt, nonbranchRank]
      · fin_cases c
        · simp [H_k_next, hlt, nonbranchRank]; omega
        · simp [H_k_next, hlt, isBranch] at hv
        · simp [H_k_next, hlt, isBranch] at hv

private lemma H_k_closed_walk_visits_branch {k : ℕ} (hk : 3 ≤ k) {u : VertH k}
    (p : (H_k k).Walk u u) (hpos : 1 ≤ p.length) :
    ∃ z : VertH k, isBranch z ∧ ∃ q : (H_k k).Walk z z, q.length = p.length := by
  have haux : ∀ {a b : VertH k} (w : (H_k k).Walk a b),
      (∃ z : VertH k, isBranch z ∧
        ∃ (p₁ : (H_k k).Walk a z) (p₂ : (H_k k).Walk z b), p₁.length + p₂.length = w.length) ∨
      (¬ isBranch a ∧ ¬ isBranch b ∧ (1 ≤ w.length → nonbranchRank a < nonbranchRank b)) := by
    intro a b w
    induction w with
    | nil =>
        rename_i a₀
        by_cases ha : isBranch a₀
        · exact Or.inl ⟨a₀, ha, .nil, .nil, rfl⟩
        · exact Or.inr ⟨ha, ha, fun h => by simp [Walk.length] at h⟩
    | cons hadj w ih =>
        rename_i x y z
        by_cases hx : isBranch x
        · exact Or.inl ⟨x, hx, .nil, .cons hadj w, by simp [Walk.length]⟩
        · rcases ih with ⟨b₀, hb₀, p₁, p₂, hlen⟩ | ⟨hy, hz', hrank⟩
          · exact Or.inl ⟨b₀, hb₀, .cons hadj p₁, p₂, by simp [Walk.length]; omega⟩
          · refine Or.inr ⟨hx, hz', fun _ => ?_⟩
            have hlt := H_k_nonbranch_rank_lt hk hx hy hadj
            cases w with
            | nil => exact hlt
            | cons _ _ => exact lt_trans hlt (hrank (by simp [Walk.length]))
  rcases haux p with ⟨z, hz, p₁, p₂, hlen⟩ | ⟨_, _, hrank⟩
  · exact ⟨z, hz, p₂.append p₁, by rw [Walk.length_append]; omega⟩
  · exact absurd (hrank hpos) (lt_irrefl _)

/-- Explicit vertex at depth `m` (`0 ≤ m ≤ k - 1`) along path `c ∈ {0, 1, 2}` from `b_c`. -/
private def pathVert {k : ℕ} (hk : 3 ≤ k) (c : Fin 3) (m : ℕ) (_hm : m ≤ k - 1) : VertH k :=
  if h0 : m = 0 then
    if c.val = 0 then Sum.inl 3 else if c.val = 1 then Sum.inl 4 else Sum.inl 5
  else if hlt : m ≤ k - 2 then
    Sum.inr (c, ⟨m - 1, by omega⟩)
  else
    if c.val = 0 then Sum.inl 5 else if c.val = 1 then Sum.inl 2 else Sum.inl 0

private lemma pathVert_next {k : ℕ} (hk : 3 ≤ k) (c : Fin 3) (m : ℕ) (hm : m < k - 1) :
    ¬ isBranch (pathVert hk c m (le_of_lt hm)) ∧
    H_k_next hk (pathVert hk c m (le_of_lt hm)) = pathVert hk c (m + 1) (by omega) := by
  unfold pathVert
  by_cases h0 : m = 0
  · subst h0
    have h1 : ¬ (0 + 1 = 0) := by omega
    have h2 : 0 + 1 ≤ k - 2 := by omega
    fin_cases c <;> simp [isBranch, H_k_next, h1, h2]
  · have hm_le : m ≤ k - 2 := by omega
    have hm1_ne0 : ¬ (m + 1 = 0) := by omega
    simp only [h0, hm_le, hm1_ne0, ↓reduceDIte]
    refine ⟨by simp [isBranch], ?_⟩
    by_cases hnext : m + 1 ≤ k - 2
    · have hlt' : m - 1 + 1 < k - 2 := by omega
      simp only [H_k_next, hlt', hnext, ↓reduceDIte]
      exact congrArg Sum.inr (Prod.ext rfl (Fin.ext (by dsimp; omega)))
    · have hnotlt : ¬ (m - 1 + 1 < k - 2) := by omega
      simp only [H_k_next, hnotlt, hnext, ↓reduceDIte]

private lemma pathVert_walk_eq {k : ℕ} (hk : 3 ≤ k) (c : Fin 3) :
    ∀ {x y : VertH k} (q : (H_k k).Walk x y) (m : ℕ) (hm : m + q.length ≤ k - 1),
      x = pathVert hk c m (by omega) → y = pathVert hk c (m + q.length) hm := by
  intro x y q
  induction q with
  | nil => intro m hm hx; simpa [Walk.length] using hx
  | cons hadj q' ih =>
      intro m hm hx
      simp only [Walk.length] at hm ⊢
      obtain ⟨hnb, hnxt⟩ := pathVert_next hk c m (by omega)
      rw [hx] at hadj
      have hb_eq := (H_k_nonbranch_adj_unique hk hnb hadj).trans hnxt
      have hrec := ih (m + 1) (by omega) hb_eq
      have heq : m + 1 + q'.length = m + (q'.length + 1) := by omega
      simpa [heq] using hrec

private lemma pathVert_inj {k : ℕ} (hk : 3 ≤ k) (c : Fin 3)
    (m₁ m₂ : ℕ) (h1 : m₁ ≤ k - 1) (h2 : m₂ ≤ k - 1)
    (heq : pathVert hk c m₁ h1 = pathVert hk c m₂ h2) : m₁ = m₂ := by
  unfold pathVert at heq
  split_ifs at heq with a1 a2 b1 b2 <;>
    first
    | omega
    | (fin_cases c <;> simp at heq <;> omega)

private lemma pathVert_walk_unique {k : ℕ} (hk : 3 ≤ k) (c : Fin 3) :
    ∀ {u v : VertH k} (p q : (H_k k).Walk u v) (m : ℕ) (hm : m ≤ k - 1),
      u = pathVert hk c m hm → m + p.length ≤ k - 1 → m + q.length ≤ k - 1 → p = q := by
  intro u v p
  induction p with
  | nil =>
      intro q m hm hu _ hq
      have hv := pathVert_walk_eq hk c q m hq hu
      have hlen : m = m + q.length := pathVert_inj hk c m (m + q.length) hm hq (hu.symm.trans hv)
      cases q with
      | nil => rfl
      | cons _ _ => simp [Walk.length] at hlen
  | cons h p ih =>
      rename_i a b w
      intro q m hm hu hp hq
      cases q with
      | nil =>
          have hv := pathVert_walk_eq hk c (.cons h p) m hp hu
          have hlen : m = m + (Walk.cons h p).length := pathVert_inj hk c m _ hm hp (hu.symm.trans hv)
          simp [Walk.length] at hlen
      | cons h' q' =>
          rename_i b'
          simp only [Walk.length] at hp hq
          obtain ⟨hnb, hnxt⟩ := pathVert_next hk c m (by omega)
          have hnb_a : ¬ isBranch a := hu.symm ▸ hnb
          have hb1 : b = pathVert hk c (m + 1) (by omega) :=
            (H_k_nonbranch_adj_unique hk hnb_a h).trans (by rw [hu, hnxt])
          have hb2 : b' = pathVert hk c (m + 1) (by omega) :=
            (H_k_nonbranch_adj_unique hk hnb_a h').trans (by rw [hu, hnxt])
          have hbb' : b = b' := hb1.trans hb2.symm
          subst hbb'
          exact congrArg (Walk.cons h) (ih q' (m + 1) (by omega) hb1 (by omega) (by omega))

private lemma H_k_walk_from_b0_eq {k : ℕ} (hk : 3 ≤ k) {v : VertH k}
    (p : (H_k k).Walk (Sum.inl 3) v) (hl : p.length ≤ k - 1) :
    v = pathVert hk 0 p.length hl := by
  have := pathVert_walk_eq hk 0 p 0 (by omega) (by simp [pathVert])
  simpa using this

private lemma H_k_walk_from_b1_eq {k : ℕ} (hk : 3 ≤ k) {v : VertH k}
    (p : (H_k k).Walk (Sum.inl 4) v) (hl : p.length ≤ k - 1) :
    v = pathVert hk 1 p.length hl := by
  have := pathVert_walk_eq hk 1 p 0 (by omega) (by simp [pathVert])
  simpa using this

private lemma H_k_walk_from_b2_eq {k : ℕ} (hk : 3 ≤ k) {v : VertH k}
    (p : (H_k k).Walk (Sum.inl 5) v) (hl : p.length ≤ k - 1) :
    v = pathVert hk 2 p.length hl := by
  have := pathVert_walk_eq hk 2 p 0 (by omega) (by simp [pathVert])
  simpa using this

private lemma H_k_walk_from_b0_unique {k : ℕ} (hk : 3 ≤ k) {v : VertH k}
    (p q : (H_k k).Walk (Sum.inl 3) v) (hp : p.length ≤ k - 1) (hq : q.length ≤ k - 1) : p = q :=
  pathVert_walk_unique hk 0 p q 0 (by omega) (by simp [pathVert]) (by omega) (by omega)

private lemma H_k_walk_from_b1_unique {k : ℕ} (hk : 3 ≤ k) {v : VertH k}
    (p q : (H_k k).Walk (Sum.inl 4) v) (hp : p.length ≤ k - 1) (hq : q.length ≤ k - 1) : p = q :=
  pathVert_walk_unique hk 1 p q 0 (by omega) (by simp [pathVert]) (by omega) (by omega)

private lemma H_k_walk_from_b2_unique {k : ℕ} (hk : 3 ≤ k) {v : VertH k}
    (p q : (H_k k).Walk (Sum.inl 5) v) (hp : p.length ≤ k - 1) (hq : q.length ≤ k - 1) : p = q :=
  pathVert_walk_unique hk 2 p q 0 (by omega) (by simp [pathVert]) (by omega) (by omega)

private lemma pathVert_disjoint_01 {k : ℕ} (hk : 3 ≤ k) (m₁ m₂ : ℕ) (h1 : m₁ ≤ k - 1) (h2 : m₂ ≤ k - 1) :
    pathVert hk 0 m₁ h1 ≠ pathVert hk 1 m₂ h2 := by
  unfold pathVert
  split_ifs <;> simp_all

private lemma pathVert_ne_inl {k : ℕ} (hk : 3 ≤ k) (c : Fin 3) (m : ℕ) (hm : m ≤ k - 1)
    (y : Fin 6) (hy : (c = 0 → y ≠ 3 ∧ y ≠ 5) ∧ (c = 1 → y ≠ 4 ∧ y ≠ 2) ∧ (c = 2 → y ≠ 5 ∧ y ≠ 0)) :
    pathVert hk c m hm ≠ Sum.inl y := by
  unfold pathVert; fin_cases c <;> split_ifs <;> simp_all [ne_comm]

private lemma H_k_branch_walk_unique {k : ℕ} (hk : 3 ≤ k) {z v : VertH k}
    (hz : isBranch z) (w₁ w₂ : (H_k k).Walk z v) (h1 : w₁.length ≤ k) (h2 : w₂.length ≤ k) :
    w₁ = w₂ := by
  have h_adj_a0 : ∀ {x : VertH k}, (H_k k).adj (Sum.inl 0) x → x = Sum.inl 3 ∨ x = Sum.inl 4 := by
    intro x hx; cases x with
    | inl y => fin_cases y <;> simp [H_k] at hx ⊢
    | inr p => rcases p with ⟨_, _⟩; simp [H_k] at hx
  have h_adj_a1 : ∀ {x : VertH k}, (H_k k).adj (Sum.inl 1) x → x = Sum.inl 3 ∨ x = Sum.inl 4 := by
    intro x hx; cases x with
    | inl y => fin_cases y <;> simp [H_k] at hx ⊢
    | inr p => rcases p with ⟨_, _⟩; simp [H_k] at hx
  have h_adj_a2 : ∀ {x : VertH k}, (H_k k).adj (Sum.inl 2) x → x = Sum.inl 5 ∨ x = Sum.inl 1 := by
    intro x hx; cases x with
    | inl y => fin_cases y <;> simp [H_k] at hx ⊢
    | inr p => rcases p with ⟨_, _⟩; simp [H_k] at hx
  cases z with
  | inr _ => exact absurd hz id
  | inl u =>
      fin_cases u
      · -- z = a₀ (0)
        cases w₁ with
        | nil =>
            cases w₂ with
            | nil => rfl
            | cons h p =>
                simp [Walk.length] at h2
                rcases h_adj_a0 h with rfl | rfl
                · exact absurd (H_k_walk_from_b0_eq hk p (by omega)).symm (pathVert_ne_inl hk 0 _ _ 0 (by decide))
                · exact absurd (H_k_walk_from_b1_eq hk p (by omega)).symm (pathVert_ne_inl hk 1 _ _ 0 (by decide))
        | cons h1a p1 =>
            cases w₂ with
            | nil =>
                simp [Walk.length] at h1
                rcases h_adj_a0 h1a with rfl | rfl
                · exact absurd (H_k_walk_from_b0_eq hk p1 (by omega)).symm (pathVert_ne_inl hk 0 _ _ 0 (by decide))
                · exact absurd (H_k_walk_from_b1_eq hk p1 (by omega)).symm (pathVert_ne_inl hk 1 _ _ 0 (by decide))
            | cons h2a p2 =>
                simp [Walk.length] at h1 h2
                rcases h_adj_a0 h1a with rfl | rfl <;> rcases h_adj_a0 h2a with rfl | rfl
                · exact congrArg (Walk.cons h1a) (H_k_walk_from_b0_unique hk p1 p2 (by omega) (by omega))
                · exact absurd ((H_k_walk_from_b0_eq hk p1 (by omega)).symm.trans (H_k_walk_from_b1_eq hk p2 (by omega)))
                    (pathVert_disjoint_01 hk _ _ _ _)
                · exact absurd ((H_k_walk_from_b0_eq hk p2 (by omega)).symm.trans (H_k_walk_from_b1_eq hk p1 (by omega)))
                    (pathVert_disjoint_01 hk _ _ _ _)
                · exact congrArg (Walk.cons h1a) (H_k_walk_from_b1_unique hk p1 p2 (by omega) (by omega))
      · -- z = a₁ (1)
        cases w₁ with
        | nil =>
            cases w₂ with
            | nil => rfl
            | cons h p =>
                simp [Walk.length] at h2
                rcases h_adj_a1 h with rfl | rfl
                · exact absurd (H_k_walk_from_b0_eq hk p (by omega)).symm (pathVert_ne_inl hk 0 _ _ 1 (by decide))
                · exact absurd (H_k_walk_from_b1_eq hk p (by omega)).symm (pathVert_ne_inl hk 1 _ _ 1 (by decide))
        | cons h1a p1 =>
            cases w₂ with
            | nil =>
                simp [Walk.length] at h1
                rcases h_adj_a1 h1a with rfl | rfl
                · exact absurd (H_k_walk_from_b0_eq hk p1 (by omega)).symm (pathVert_ne_inl hk 0 _ _ 1 (by decide))
                · exact absurd (H_k_walk_from_b1_eq hk p1 (by omega)).symm (pathVert_ne_inl hk 1 _ _ 1 (by decide))
            | cons h2a p2 =>
                simp [Walk.length] at h1 h2
                rcases h_adj_a1 h1a with rfl | rfl <;> rcases h_adj_a1 h2a with rfl | rfl
                · exact congrArg (Walk.cons h1a) (H_k_walk_from_b0_unique hk p1 p2 (by omega) (by omega))
                · exact absurd ((H_k_walk_from_b0_eq hk p1 (by omega)).symm.trans (H_k_walk_from_b1_eq hk p2 (by omega)))
                    (pathVert_disjoint_01 hk _ _ _ _)
                · exact absurd ((H_k_walk_from_b0_eq hk p2 (by omega)).symm.trans (H_k_walk_from_b1_eq hk p1 (by omega)))
                    (pathVert_disjoint_01 hk _ _ _ _)
                · exact congrArg (Walk.cons h1a) (H_k_walk_from_b1_unique hk p1 p2 (by omega) (by omega))
      · -- z = a₂ (2)
        have ha1_ne_b2 : ∀ {y : VertH k} (q : (H_k k).Walk (Sum.inl 1) y), q.length ≤ k - 1 →
            ∀ (m : ℕ) (hm : m ≤ k - 1), y ≠ pathVert hk 2 m hm := by
          intro y q hql m hm heq
          cases q with
          | nil => exact pathVert_ne_inl hk 2 m hm 1 (by decide) heq.symm
          | cons ha q' =>
              simp [Walk.length] at hql
              rcases h_adj_a1 ha with rfl | rfl
              · have hy0 := H_k_walk_from_b0_eq hk q' (by omega)
                have hlt : q'.length ≤ k - 2 := by omega
                have := hy0.symm.trans heq
                unfold pathVert at this
                split_ifs at this <;> simp_all
              · have hy1 := H_k_walk_from_b1_eq hk q' (by omega)
                have hlt : q'.length ≤ k - 2 := by omega
                have := hy1.symm.trans heq
                unfold pathVert at this
                split_ifs at this <;> simp_all
        have ha1_ne_a2 : ∀ (q : (H_k k).Walk (Sum.inl 1) (Sum.inl 2)), q.length ≤ k - 1 → False := by
          intro q hql
          cases q with
          | cons ha q' =>
              simp [Walk.length] at hql
              rcases h_adj_a1 ha with rfl | rfl
              · have hy0 := H_k_walk_from_b0_eq hk q' (by omega)
                exact pathVert_ne_inl hk 0 _ _ 2 (by decide) hy0.symm
              · have hy1 := H_k_walk_from_b1_eq hk q' (by omega)
                have hlt : q'.length ≤ k - 2 := by omega
                unfold pathVert at hy1
                split_ifs at hy1 <;> simp_all
        cases w₁ with
        | nil =>
            cases w₂ with
            | nil => rfl
            | cons h p =>
                simp [Walk.length] at h2
                rcases h_adj_a2 h with rfl | rfl
                · exact absurd (H_k_walk_from_b2_eq hk p (by omega)).symm (pathVert_ne_inl hk 2 _ _ 2 (by decide))
                · exact (ha1_ne_a2 p (by omega)).elim
        | cons h1a p1 =>
            cases w₂ with
            | nil =>
                simp [Walk.length] at h1
                rcases h_adj_a2 h1a with rfl | rfl
                · exact absurd (H_k_walk_from_b2_eq hk p1 (by omega)).symm (pathVert_ne_inl hk 2 _ _ 2 (by decide))
                · exact (ha1_ne_a2 p1 (by omega)).elim
            | cons h2a p2 =>
                simp [Walk.length] at h1 h2
                rcases h_adj_a2 h1a with rfl | rfl <;> rcases h_adj_a2 h2a with rfl | rfl
                · exact congrArg (Walk.cons h1a) (H_k_walk_from_b2_unique hk p1 p2 (by omega) (by omega))
                · exact absurd (H_k_walk_from_b2_eq hk p1 (by omega)) (ha1_ne_b2 p2 (by omega) _ _)
                · exact absurd (H_k_walk_from_b2_eq hk p2 (by omega)) (ha1_ne_b2 p1 (by omega) _ _)
                · refine congrArg (Walk.cons h1a) ?_
                  cases p1 with
                  | nil =>
                      cases p2 with
                      | nil => rfl
                      | cons hb q2 =>
                          simp [Walk.length] at h2
                          rcases h_adj_a1 hb with rfl | rfl
                          · exact absurd (H_k_walk_from_b0_eq hk q2 (by omega)).symm (pathVert_ne_inl hk 0 _ _ 1 (by decide))
                          · exact absurd (H_k_walk_from_b1_eq hk q2 (by omega)).symm (pathVert_ne_inl hk 1 _ _ 1 (by decide))
                  | cons hb1 q1 =>
                      cases p2 with
                      | nil =>
                          simp [Walk.length] at h1
                          rcases h_adj_a1 hb1 with rfl | rfl
                          · exact absurd (H_k_walk_from_b0_eq hk q1 (by omega)).symm (pathVert_ne_inl hk 0 _ _ 1 (by decide))
                          · exact absurd (H_k_walk_from_b1_eq hk q1 (by omega)).symm (pathVert_ne_inl hk 1 _ _ 1 (by decide))
                      | cons hb2 q2 =>
                          simp [Walk.length] at h1 h2
                          rcases h_adj_a1 hb1 with rfl | rfl <;> rcases h_adj_a1 hb2 with rfl | rfl
                          · exact congrArg (Walk.cons hb1) (H_k_walk_from_b0_unique hk q1 q2 (by omega) (by omega))
                          · exact absurd ((H_k_walk_from_b0_eq hk q1 (by omega)).symm.trans (H_k_walk_from_b1_eq hk q2 (by omega)))
                              (pathVert_disjoint_01 hk _ _ _ _)
                          · exact absurd ((H_k_walk_from_b0_eq hk q2 (by omega)).symm.trans (H_k_walk_from_b1_eq hk q1 (by omega)))
                              (pathVert_disjoint_01 hk _ _ _ _)
                          · exact congrArg (Walk.cons hb1) (H_k_walk_from_b1_unique hk q1 q2 (by omega) (by omega))
      · exact absurd hz (by simp [isBranch])
      · exact absurd hz (by simp [isBranch])
      · exact absurd hz (by simp [isBranch])

lemma H_k_isKGeodetic {k : ℕ} (hk : 3 ≤ k) : (H_k k).IsKGeodetic k := by
  intro u v w₁ w₂ h1 h2
  induction w₁ with
  | nil =>
      cases w₂ with
      | nil => rfl
      | cons h p =>
          exfalso
          obtain ⟨z, hz, q, hq⟩ := H_k_closed_walk_visits_branch hk (.cons h p) (by simp [Walk.length])
          have heq := H_k_branch_walk_unique hk hz q .nil (by omega) (Nat.zero_le k)
          rw [heq] at hq
          simp [Walk.length] at hq
  | cons h1a p1 ih =>
      rename_i a b c
      cases w₂ with
      | nil =>
          exfalso
          obtain ⟨z, hz, q, hq⟩ := H_k_closed_walk_visits_branch hk (.cons h1a p1) (by simp [Walk.length])
          have heq := H_k_branch_walk_unique hk hz q .nil (by omega) (Nat.zero_le k)
          rw [heq] at hq
          simp [Walk.length] at hq
      | cons h2a p2 =>
          rename_i b'
          by_cases ha : isBranch a
          · exact H_k_branch_walk_unique hk ha (.cons h1a p1) (.cons h2a p2) h1 h2
          · have hbb' : b = b' :=
              (H_k_nonbranch_adj_unique hk ha h1a).trans (H_k_nonbranch_adj_unique hk ha h2a).symm
            subst hbb'
            simp [Walk.length] at h1 h2
            exact congrArg (Walk.cons h1a) (ih p2 (by omega) (by omega))

/-- Undirected degree in `G.underlying`. -/
private noncomputable def underDeg {W : Type} [Fintype W] (G : Digraph W) (u : W) : ℕ := by
  classical exact (Finset.univ.filter fun w : W => G.underlying.Adj u w).card

private lemma G_kr_underDeg_internal {k : ℕ} (hk : 3 ≤ k)
    (i : Fin 3) (j : Fin k) (hj0 : j.val ≠ 0) (hjk : j.val + 1 ≠ k) :
    underDeg (G_kr 3 k) (i, j) = 2 := by
  classical
  unfold underDeg
  have hj_lt : j.val < k := j.isLt
  have hset : (Finset.univ.filter fun w : Fin 3 × Fin k => (G_kr 3 k).underlying.Adj (i, j) w) =
      {(i, ⟨j.val - 1, by omega⟩), (i, ⟨j.val + 1, by omega⟩)} := by
    ext ⟨i', j'⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    change ((i, j) ≠ (i', j') ∧ ((G_kr 3 k).adj (i, j) (i', j') ∨ (G_kr 3 k).adj (i', j') (i, j))) ↔ _
    constructor
    · rintro ⟨_, (⟨h1, h2⟩ | ⟨_, hend, _⟩) | (⟨h1, h2⟩ | ⟨_, _, h0⟩)⟩
      · dsimp only at h1 h2; subst h1; right; exact Prod.ext rfl (Fin.ext h2)
      · dsimp only at hend; omega
      · dsimp only at h1 h2; subst h1; left; exact Prod.ext rfl (Fin.ext (by dsimp; omega))
      · dsimp only at h0; omega
    · rintro (h | h)
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        refine ⟨fun heq => by have := congrArg (fun p : Fin 3 × Fin k => p.2.val) heq; dsimp at this; omega,
          Or.inr (Or.inl ⟨rfl, by dsimp; omega⟩)⟩
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        refine ⟨fun heq => by have := congrArg (fun p : Fin 3 × Fin k => p.2.val) heq; dsimp at this; omega,
          Or.inl (Or.inl ⟨rfl, rfl⟩)⟩
  rw [hset, Finset.card_pair]
  intro heq
  have := congrArg (fun p : Fin 3 × Fin k => p.2.val) heq
  dsimp at this; omega

private lemma H_k_underDeg_hub {k : ℕ} (hk : 3 ≤ k) (u : Fin 6)
    (hu : u.val = 0 ∨ u.val = 1 ∨ u.val = 3 ∨ u.val = 4) :
    3 ≤ underDeg (H_k k) (Sum.inl u) := by
  classical
  unfold underDeg
  rcases hu with h | h | h | h
  · have hsub : ({Sum.inl 3, Sum.inl 4, Sum.inr (2, ⟨k - 3, by omega⟩)} : Finset (VertH k)) ⊆
        Finset.univ.filter fun w : VertH k => (H_k k).underlying.Adj (Sum.inl u) w := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩
      change Sum.inl u ≠ w ∧ ((H_k k).adj (Sum.inl u) w ∨ (H_k k).adj w (Sum.inl u))
      rcases hw with rfl | rfl | rfl
      · exact ⟨fun heq => by have := congrArg Fin.val (Sum.inl.inj heq); omega, Or.inl (Or.inl ⟨h, rfl⟩)⟩
      · exact ⟨fun heq => by have := congrArg Fin.val (Sum.inl.inj heq); omega, Or.inl (Or.inr (Or.inl ⟨h, rfl⟩))⟩
      · exact ⟨(fun heq => nomatch heq), Or.inr ⟨by dsimp; omega, Or.inr (Or.inr ⟨rfl, h⟩)⟩⟩
    calc 3 = ({Sum.inl 3, Sum.inl 4, Sum.inr (2, ⟨k - 3, by omega⟩)} : Finset (VertH k)).card := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair] <;> simp
      _ ≤ _ := Finset.card_le_card hsub
  · have hsub : ({Sum.inl 3, Sum.inl 4, Sum.inl 2} : Finset (VertH k)) ⊆
        Finset.univ.filter fun w : VertH k => (H_k k).underlying.Adj (Sum.inl u) w := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩
      change Sum.inl u ≠ w ∧ ((H_k k).adj (Sum.inl u) w ∨ (H_k k).adj w (Sum.inl u))
      rcases hw with rfl | rfl | rfl
      · exact ⟨fun heq => by have := congrArg Fin.val (Sum.inl.inj heq); omega, Or.inl (Or.inr (Or.inr (Or.inl ⟨h, rfl⟩)))⟩
      · exact ⟨fun heq => by have := congrArg Fin.val (Sum.inl.inj heq); omega, Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, rfl⟩))))⟩
      · exact ⟨fun heq => by have := congrArg Fin.val (Sum.inl.inj heq); omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, h⟩)))))⟩
    calc 3 = ({Sum.inl 3, Sum.inl 4, Sum.inl 2} : Finset (VertH k)).card := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair] <;> simp
      _ ≤ _ := Finset.card_le_card hsub
  · have hsub : ({Sum.inl 0, Sum.inl 1, Sum.inr (0, ⟨0, by omega⟩)} : Finset (VertH k)) ⊆
        Finset.univ.filter fun w : VertH k => (H_k k).underlying.Adj (Sum.inl u) w := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩
      change Sum.inl u ≠ w ∧ ((H_k k).adj (Sum.inl u) w ∨ (H_k k).adj w (Sum.inl u))
      rcases hw with rfl | rfl | rfl
      · exact ⟨fun heq => by have := congrArg Fin.val (Sum.inl.inj heq); omega, Or.inr (Or.inl ⟨rfl, h⟩)⟩
      · exact ⟨fun heq => by have := congrArg Fin.val (Sum.inl.inj heq); omega, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩)))⟩
      · exact ⟨(fun heq => nomatch heq), Or.inl ⟨rfl, Or.inl ⟨h, rfl⟩⟩⟩
    calc 3 = ({Sum.inl 0, Sum.inl 1, Sum.inr (0, ⟨0, by omega⟩)} : Finset (VertH k)).card := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair] <;> simp
      _ ≤ _ := Finset.card_le_card hsub
  · have hsub : ({Sum.inl 0, Sum.inl 1, Sum.inr (1, ⟨0, by omega⟩)} : Finset (VertH k)) ⊆
        Finset.univ.filter fun w : VertH k => (H_k k).underlying.Adj (Sum.inl u) w := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩
      change Sum.inl u ≠ w ∧ ((H_k k).adj (Sum.inl u) w ∨ (H_k k).adj w (Sum.inl u))
      rcases hw with rfl | rfl | rfl
      · exact ⟨fun heq => by have := congrArg Fin.val (Sum.inl.inj heq); omega, Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))⟩
      · exact ⟨fun heq => by have := congrArg Fin.val (Sum.inl.inj heq); omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))))⟩
      · exact ⟨(fun heq => nomatch heq), Or.inl ⟨rfl, Or.inr (Or.inl ⟨h, rfl⟩)⟩⟩
    calc 3 = ({Sum.inl 0, Sum.inl 1, Sum.inr (1, ⟨0, by omega⟩)} : Finset (VertH k)).card := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair] <;> simp
      _ ≤ _ := Finset.card_le_card hsub

lemma H_k_underlying_not_iso_G_kr {k : ℕ} (hk : 3 ≤ k) :
    ¬ ∃ e : VertH k ≃ Fin 3 × Fin k,
      ∀ u v : VertH k, (H_k k).underlying.Adj u v ↔ (G_kr 3 k).underlying.Adj (e u) (e v) := by
  classical
  rintro ⟨e, he⟩
  have hend : ∀ u : Fin 6, (u.val = 0 ∨ u.val = 1 ∨ u.val = 3 ∨ u.val = 4) →
      (e (Sum.inl u)).2.val = 0 ∨ (e (Sum.inl u)).2.val + 1 = k := by
    intro u hu
    by_contra hmid
    push Not at hmid
    have hdeg2 := G_kr_underDeg_internal hk (e (Sum.inl u)).1 (e (Sum.inl u)).2 hmid.1 hmid.2
    rw [Prod.mk.eta] at hdeg2
    have hdeg_eq : underDeg (H_k k) (Sum.inl u) = underDeg (G_kr 3 k) (e (Sum.inl u)) := by
      unfold underDeg
      refine Finset.card_bij (fun w _ => e w) ?_ ?_ ?_
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        exact (he _ _).mp hw
      · intro w₁ _ w₂ _ h; exact e.injective h
      · intro w hw
        refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        exact (he _ _).mpr (by simpa using hw)
    have hge3 := H_k_underDeg_hub hk u hu
    omega
  let x₀ := e (Sum.inl 0)
  let x₁ := e (Sum.inl 1)
  let y₀ := e (Sum.inl 3)
  let y₁ := e (Sum.inl 4)
  have hx₀ := hend 0 (Or.inl rfl)
  have hx₁ := hend 1 (Or.inr (Or.inl rfl))
  have hy₀ := hend 3 (Or.inr (Or.inr (Or.inl rfl)))
  have hy₁ := hend 4 (Or.inr (Or.inr (Or.inr rfl)))
  have hadj00 : (G_kr 3 k).underlying.Adj x₀ y₀ :=
    (he _ _).mp ⟨(fun h => by cases h), Or.inl (Or.inl ⟨rfl, rfl⟩)⟩
  have hadj01 : (G_kr 3 k).underlying.Adj x₀ y₁ :=
    (he _ _).mp ⟨(fun h => by cases h), Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  have hadj10 : (G_kr 3 k).underlying.Adj x₁ y₀ :=
    (he _ _).mp ⟨(fun h => by cases h), Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
  have hadj11 : (G_kr 3 k).underlying.Adj x₁ y₁ :=
    (he _ _).mp ⟨(fun h => by cases h), Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩
  have hne_x : x₀ ≠ x₁ := fun h => by have := e.injective h; exact nomatch this
  have hne_y : y₀ ≠ y₁ := fun h => by have := e.injective h; exact nomatch this
  have hend_adj : ∀ {p q : Fin 3 × Fin k},
      (p.2.val = 0 ∨ p.2.val + 1 = k) → (q.2.val = 0 ∨ q.2.val + 1 = k) →
      (G_kr 3 k).underlying.Adj p q →
      p.1 ≠ q.1 ∧ ((p.2.val = 0 ∧ q.2.val + 1 = k) ∨ (p.2.val + 1 = k ∧ q.2.val = 0)) := by
    intro p q hp hq hadj
    rcases hadj with ⟨_, (⟨h1, h2⟩ | ⟨hne, h1, h2⟩) | (⟨h1, h2⟩ | ⟨hne, h1, h2⟩)⟩
    · rcases hp with hp | hp <;> rcases hq with hq | hq <;> omega
    · exact ⟨hne, Or.inr ⟨h1, h2⟩⟩
    · rcases hp with hp | hp <;> rcases hq with hq | hq <;> omega
    · exact ⟨hne.symm, Or.inl ⟨h2, h1⟩⟩
  have h00 := hend_adj hx₀ hy₀ hadj00
  have h01 := hend_adj hx₀ hy₁ hadj01
  have h10 := hend_adj hx₁ hy₀ hadj10
  have h11 := hend_adj hx₁ hy₁ hadj11
  have hy_end : (y₀.2.val = 0 ∧ y₁.2.val = 0) ∨ (y₀.2.val + 1 = k ∧ y₁.2.val + 1 = k) := by
    rcases h00.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h01.2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> first | omega | exact Or.inl ⟨h2, h4⟩ | exact Or.inr ⟨h2, h4⟩
  have hx_end : (x₀.2.val = 0 ∧ x₁.2.val = 0) ∨ (x₀.2.val + 1 = k ∧ x₁.2.val + 1 = k) := by
    rcases h00.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h10.2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> first | omega | exact Or.inl ⟨h1, h3⟩ | exact Or.inr ⟨h1, h3⟩
  have hx1_ne : x₀.1 ≠ x₁.1 := by
    intro h1; apply hne_x
    exact Prod.ext h1 (Fin.ext (by rcases hx_end with ⟨a, b⟩ | ⟨a, b⟩ <;> omega))
  have hy1_ne : y₀.1 ≠ y₁.1 := by
    intro h1; apply hne_y
    exact Prod.ext h1 (Fin.ext (by rcases hy_end with ⟨a, b⟩ | ⟨a, b⟩ <;> omega))
  have hx0_ne_y0 : x₀.1 ≠ y₀.1 := h00.1
  have hx0_ne_y1 : x₀.1 ≠ y₁.1 := h01.1
  have hx1_ne_y0 : x₁.1 ≠ y₀.1 := h10.1
  have hx1_ne_y1 : x₁.1 ≠ y₁.1 := h11.1
  omega

/-- `C6` (Theorem 3): For every `k ≥ 3`, `H_k` has order `3k`, size `3k + 3 = |E(G(3k, k))| = f(3k, k)`,
    is Hamiltonian, strongly connected, and `k`-geodetic, and its underlying undirected graph is
    not isomorphic to that of `G(3k, k)` (hence `H_k ≇ G(3k, k)`). -/
theorem non_uniqueness_three_k {k : ℕ} (hk : 3 ≤ k) :
    Fintype.card (VertH k) = 3 * k ∧
    (H_k k).edgeCount = 3 * k + 3 ∧
    (H_k k).edgeCount = (G_kr 3 k).edgeCount ∧
    (H_k k).edgeCount = targetSize (3 * k) k ∧
    (H_k k).IsHamiltonian ∧
    (H_k k).StronglyConnected ∧
    (H_k k).IsKGeodetic k ∧
    (¬ ∃ e : VertH k ≃ Fin 3 × Fin k,
      ∀ u v : VertH k, (H_k k).underlying.Adj u v ↔ (G_kr 3 k).underlying.Adj (e u) (e v)) ∧
    IsEmpty ((H_k k).Iso (G_kr 3 k)) := by
  have hham := H_k_isHamiltonian hk
  have hnot_undir := H_k_underlying_not_iso_G_kr hk
  refine ⟨card_vertH hk, H_k_edgeCount hk, ?_, ?_, hham, IsHamiltonian.stronglyConnected hham,
    H_k_isKGeodetic hk, hnot_undir, ?_⟩
  · rw [H_k_edgeCount hk, G_kr_edgeCount (by omega) (by omega)]; omega
  · rw [H_k_edgeCount hk]
    unfold targetSize
    have hdiv : 3 * k / k = 3 := Nat.mul_div_left 3 (by omega)
    have hmod : 3 * k % k = 0 := Nat.mul_mod_left 3 k
    rw [hdiv, hmod]; omega
  · refine ⟨fun φ => hnot_undir ⟨φ.toEquiv, fun u v => ?_⟩⟩
    change (u ≠ v ∧ ((H_k k).adj u v ∨ (H_k k).adj v u)) ↔
      (φ.toEquiv u ≠ φ.toEquiv v ∧ ((G_kr 3 k).adj (φ.toEquiv u) (φ.toEquiv v) ∨
        (G_kr 3 k).adj (φ.toEquiv v) (φ.toEquiv u)))
    exact and_congr (by constructor <;> intro h heq <;> exact h (by first | exact φ.toEquiv.injective heq | exact congrArg φ.toEquiv heq))
      (or_congr (φ.map_adj_iff u v) (φ.map_adj_iff v u))

end KGeodeticTuran
