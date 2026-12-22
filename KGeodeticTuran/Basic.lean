/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import KGeodeticTuran.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

set_option autoImplicit false

@[expose] public section

namespace KGeodeticTuran

namespace Digraph

variable {V W U : Type}

/-! ### Walk combinators -/

/-- Concatenate two directed walks. -/
def Walk.append {G : Digraph V} : ∀ {u v w : V}, G.Walk u v → G.Walk v w → G.Walk u w
  | _, _, _, .nil, q => q
  | _, _, _, .cons h p, q => .cons h (p.append q)

lemma Walk.length_append {G : Digraph V} {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    (p.append q).length = p.length + q.length := by
  induction p with
  | nil => simp [Walk.append, Walk.length]
  | cons _ _ ih => simp [Walk.append, Walk.length, ih]; omega

lemma Walk.append_nil {G : Digraph V} {u v : V} (p : G.Walk u v) :
    p.append .nil = p := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [Walk.append, ih]

lemma Walk.append_assoc {G : Digraph V} {u v w z : V}
    (p : G.Walk u v) (q : G.Walk v w) (r : G.Walk w z) :
    (p.append q).append r = p.append (q.append r) := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [Walk.append, ih]

/-- Single-arc walk. -/
def Walk.single {G : Digraph V} {u v : V} (h : G.adj u v) : G.Walk u v :=
  .cons h .nil

@[simp] lemma Walk.length_single {G : Digraph V} {u v : V} (h : G.adj u v) :
    (Walk.single h).length = 1 := rfl

/-- Cast the endpoint of a walk along an equality. -/
def Walk.castEnd {G : Digraph V} {u v₁ v₂ : V} (h : v₁ = v₂) (p : G.Walk u v₁) : G.Walk u v₂ :=
  h ▸ p

@[simp] lemma Walk.length_castEnd {G : Digraph V} {u v₁ v₂ : V} (h : v₁ = v₂) (p : G.Walk u v₁) :
    (Walk.castEnd h p).length = p.length := by
  subst h; rfl

/-- Cast the start vertex of a walk along an equality. -/
def Walk.castStart {G : Digraph V} {u₁ u₂ v : V} (h : u₁ = u₂) (p : G.Walk u₁ v) : G.Walk u₂ v :=
  h ▸ p

@[simp] lemma Walk.length_castStart {G : Digraph V} {u₁ u₂ v : V} (h : u₁ = u₂) (p : G.Walk u₁ v) :
    (Walk.castStart h p).length = p.length := by
  subst h; rfl

/-- Reverse a walk in `G` to a walk in `G.rev`. -/
def Walk.reverse {G : Digraph V} : ∀ {u v : V}, G.Walk u v → G.rev.Walk v u
  | _, _, .nil => .nil
  | _, _, .cons h p => p.reverse.append (.single (G := G.rev) h)

lemma Walk.length_reverse {G : Digraph V} {u v : V} (p : G.Walk u v) :
    p.reverse.length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [Walk.reverse, Walk.length_append, Walk.length, Walk.single, ih]

lemma Walk.reverse_append {G : Digraph V} {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    (p.append q).reverse = q.reverse.append p.reverse := by
  induction p with
  | nil => simp [Walk.append, Walk.reverse, Walk.append_nil]
  | cons _ _ ih => simp [Walk.append, Walk.reverse, ih, Walk.append_assoc]

lemma rev_rev (G : Digraph V) : G.rev.rev = G := rfl

lemma Walk.reverse_reverse {G : Digraph V} {u v : V} (p : G.Walk u v) :
    p.reverse.reverse = p := by
  induction p with
  | nil => rfl
  | cons h p ih =>
      simp only [Walk.reverse, Walk.reverse_append, ih]
      rfl

/-- List of vertices visited by a walk (starting at `u`, ending at `v`, length `p.length + 1`). -/
def Walk.support {G : Digraph V} : ∀ {u v : V}, G.Walk u v → List V
  | u, _, .nil => [u]
  | u, _, .cons _ p => u :: p.support

@[simp] lemma Walk.support_castEnd {G : Digraph V} {u v₁ v₂ : V} (h : v₁ = v₂) (p : G.Walk u v₁) :
    (Walk.castEnd h p).support = p.support := by
  subst h; rfl

@[simp] lemma Walk.support_castStart {G : Digraph V} {u₁ u₂ v : V} (h : u₁ = u₂) (p : G.Walk u₁ v) :
    (Walk.castStart h p).support = p.support := by
  subst h; rfl

lemma Walk.length_support {G : Digraph V} {u v : V} (p : G.Walk u v) :
    p.support.length = p.length + 1 := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [Walk.support, Walk.length, ih]

lemma Walk.head_mem_support {G : Digraph V} {u v : V} (p : G.Walk u v) :
    u ∈ p.support := by
  cases p <;> simp [Walk.support]

lemma Walk.end_mem_support {G : Digraph V} {u v : V} (p : G.Walk u v) :
    v ∈ p.support := by
  induction p with
  | nil => simp [Walk.support]
  | cons _ _ ih => exact List.mem_cons_of_mem _ ih

lemma Walk.head_support {G : Digraph V} {u v : V} (p : G.Walk u v) :
    p.support.head? = some u := by
  cases p <;> rfl

lemma Walk.getLast?_support {G : Digraph V} {u v : V} (p : G.Walk u v) :
    p.support.getLast? = some v := by
  induction p with
  | nil => rfl
  | cons _ p ih =>
      simp only [Walk.support]
      have hne : p.support ≠ [] := by cases p <;> simp [Walk.support]
      rw [List.getLast?_cons_of_ne_nil hne]
      exact ih

lemma Walk.support_append_single {G : Digraph V} {u w v : V} (q : G.Walk u w) (h : G.adj w v) :
    (q.append (.single h)).support = q.support ++ [v] := by
  induction q with
  | nil => rfl
  | cons _ _ ih => simp [Walk.append, Walk.support, ih]

lemma Walk.split_last {G : Digraph V} {u v : V} (p : G.Walk u v) (hpos : 1 ≤ p.length) :
    ∃ (w : V) (q : G.Walk u w) (h : G.adj w v), p = q.append (.single h) ∧ q.length + 1 = p.length := by
  induction p with
  | nil => simp [Walk.length] at hpos
  | cons hadj r ih =>
      rename_i a b c
      cases r with
      | nil => exact ⟨a, .nil, hadj, rfl, rfl⟩
      | cons hadj2 r2 =>
          obtain ⟨w, q, hlast, heq, hlen⟩ := ih (by simp [Walk.length])
          exact ⟨w, .cons hadj q, hlast, congrArg (Walk.cons hadj) heq, by simp [Walk.length, hlen]⟩

lemma Walk.append_single_inj {G : Digraph V} {u w₁ w₂ v : V}
    (q₁ : G.Walk u w₁) (h₁ : G.adj w₁ v) (q₂ : G.Walk u w₂) (h₂ : G.adj w₂ v)
    (heq : q₁.append (.single h₁) = q₂.append (.single h₂)) : w₁ = w₂ := by
  have hs := congrArg Walk.support heq
  rw [Walk.support_append_single, Walk.support_append_single] at hs
  have hqs : q₁.support = q₂.support := List.append_inj_left' hs rfl
  exact Option.some.inj (by rw [← q₁.getLast?_support, hqs, q₂.getLast?_support])

lemma Walk.support_injective {G : Digraph V} :
    ∀ {u v : V} {w₁ w₂ : G.Walk u v}, w₁.support = w₂.support → w₁ = w₂
  | _, _, .nil, .nil, _ => rfl
  | _, _, .nil, .cons _ p, h => by
      have hl := congrArg List.length h; simp [Walk.length_support, Walk.length] at hl
  | _, _, .cons _ p, .nil, h => by
      have hl := congrArg List.length h; simp [Walk.length_support, Walk.length] at hl
  | _, _, .cons (v := v₁) h₁ p₁, .cons (v := v₂) h₂ p₂, h => by
      simp only [Walk.support, List.cons.injEq] at h
      have hv : v₁ = v₂ := Option.some.inj (by rw [← p₁.head_support, h.2, p₂.head_support])
      subst hv
      exact congrArg (Walk.cons h₁) (Walk.support_injective h.2)

/-- Map a walk along a digraph isomorphism. -/
def Walk.mapIso {G : Digraph V} {H : Digraph W} (φ : G.Iso H) :
    ∀ {u v : V}, G.Walk u v → H.Walk (φ.toEquiv u) (φ.toEquiv v)
  | _, _, .nil => .nil
  | _, _, .cons h p => .cons ((φ.map_adj_iff _ _).mp h) (p.mapIso φ)

lemma Walk.length_mapIso {G : Digraph V} {H : Digraph W} (φ : G.Iso H)
    {u v : V} (p : G.Walk u v) : (p.mapIso φ).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [Walk.mapIso, Walk.length, ih]

lemma Walk.support_mapIso {G : Digraph V} {H : Digraph W} (φ : G.Iso H)
    {u v : V} (p : G.Walk u v) : (p.mapIso φ).support = p.support.map φ.toEquiv := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [Walk.mapIso, Walk.support, ih]

lemma Walk.mapIso_injective {G : Digraph V} {H : Digraph W} (φ : G.Iso H)
    {u v : V} {w₁ w₂ : G.Walk u v} (h : w₁.mapIso φ = w₂.mapIso φ) : w₁ = w₂ := by
  apply Walk.support_injective
  have hs := congrArg Walk.support h
  rw [Walk.support_mapIso, Walk.support_mapIso] at hs
  exact List.map_injective_iff.mpr φ.toEquiv.injective hs

/-- Inverse of a digraph isomorphism. -/
def Iso.symm {G : Digraph V} {H : Digraph W} (φ : G.Iso H) : H.Iso G where
  toEquiv := φ.toEquiv.symm
  map_adj_iff u v := by
    have h := φ.map_adj_iff (φ.toEquiv.symm u) (φ.toEquiv.symm v)
    simpa using h.symm

/-- Composition of digraph isomorphisms. -/
def Iso.trans {G : Digraph V} {H : Digraph W} {K : Digraph U}
    (φ : G.Iso H) (ψ : H.Iso K) : G.Iso K where
  toEquiv := φ.toEquiv.trans ψ.toEquiv
  map_adj_iff u v := (φ.map_adj_iff u v).trans (ψ.map_adj_iff _ _)

/-- Identity digraph isomorphism. -/
def Iso.refl (G : Digraph V) : G.Iso G where
  toEquiv := Equiv.refl V
  map_adj_iff _ _ := Iff.rfl

/-- Reversing both sides of a digraph isomorphism. -/
def Iso.rev {G : Digraph V} {H : Digraph W} (φ : G.Iso H) : G.rev.Iso H.rev where
  toEquiv := φ.toEquiv
  map_adj_iff u v := φ.map_adj_iff v u

/-! ### Invariance under `rev` and `Iso` -/

lemma IsKGeodetic.rev {G : Digraph V} {k : ℕ} (h : G.IsKGeodetic k) :
    G.rev.IsKGeodetic k := by
  intro u v w₁ w₂ h1 h2
  have h1' : w₁.reverse.length ≤ k := by rw [Walk.length_reverse]; exact h1
  have h2' : w₂.reverse.length ≤ k := by rw [Walk.length_reverse]; exact h2
  have heq : w₁.reverse = w₂.reverse := h v u w₁.reverse w₂.reverse h1' h2'
  have hrev := congrArg Walk.reverse heq
  rw [Walk.reverse_reverse, Walk.reverse_reverse] at hrev
  exact hrev

lemma IsKGeodetic.of_iso {G : Digraph V} {H : Digraph W} {k : ℕ}
    (φ : G.Iso H) (h : G.IsKGeodetic k) : H.IsKGeodetic k := by
  intro u v w₁ w₂ h1 h2
  apply Walk.mapIso_injective φ.symm
  exact h _ _ (w₁.mapIso φ.symm) (w₂.mapIso φ.symm)
    (by rw [Walk.length_mapIso]; exact h1) (by rw [Walk.length_mapIso]; exact h2)

lemma NoSourceNoSink.rev {G : Digraph V} (h : G.NoSourceNoSink) : G.rev.NoSourceNoSink :=
  ⟨h.2, h.1⟩

lemma NoSourceNoSink.of_iso {G : Digraph V} {H : Digraph W}
    (φ : G.Iso H) (h : G.NoSourceNoSink) : H.NoSourceNoSink := by
  constructor
  · intro u
    obtain ⟨v, hv⟩ := h.1 (φ.toEquiv.symm u)
    exact ⟨φ.toEquiv v, by simpa using (φ.map_adj_iff _ _).mp hv⟩
  · intro v
    obtain ⟨u, hu⟩ := h.2 (φ.toEquiv.symm v)
    exact ⟨φ.toEquiv u, by simpa using (φ.map_adj_iff _ _).mp hu⟩

lemma StronglyConnected.rev {G : Digraph V} (h : G.StronglyConnected) :
    G.rev.StronglyConnected := fun u v =>
  let ⟨p⟩ := h v u
  ⟨p.reverse⟩

lemma StronglyConnected.of_iso {G : Digraph V} {H : Digraph W}
    (φ : G.Iso H) (h : G.StronglyConnected) : H.StronglyConnected := fun u v => by
  obtain ⟨p⟩ := h (φ.toEquiv.symm u) (φ.toEquiv.symm v)
  have q := p.mapIso φ
  simp only [Equiv.apply_symm_apply] at q
  exact ⟨q⟩

lemma StronglyConnected.noSourceNoSink {G : Digraph V} [Fintype V]
    (hcard : 2 ≤ Fintype.card V) (hsc : G.StronglyConnected) : G.NoSourceNoSink := by
  have hex : ∀ u : V, ∃ w : V, w ≠ u := by
    intro u
    by_contra hall
    push Not at hall
    have hle : Fintype.card V ≤ 1 := by
      rw [Fintype.card_le_one_iff]
      intro a b
      rw [hall a, hall b]
    omega
  constructor
  · intro u
    obtain ⟨w, hwu⟩ := hex u
    obtain ⟨p⟩ := hsc u w
    cases p with
    | nil => exact absurd rfl hwu
    | cons hadj _ => exact ⟨_, hadj⟩
  · intro v
    obtain ⟨w, hwv⟩ := hex v
    obtain ⟨p⟩ := hsc w v
    have pr := p.reverse
    cases pr with
    | nil => exact absurd rfl hwv
    | cons hadj _ => exact ⟨_, hadj⟩

lemma edgeCount_rev [Fintype V] (G : Digraph V) : G.rev.edgeCount = G.edgeCount := by
  classical
  unfold edgeCount
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact hp
  · intro p₁ _ p₂ _ h
    exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  · intro p hp
    refine ⟨(p.2, p.1), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact hp

lemma edgeCount_of_iso [Fintype V] [Fintype W] {G : Digraph V} {H : Digraph W}
    (φ : G.Iso H) : G.edgeCount = H.edgeCount := by
  classical
  unfold edgeCount
  refine Finset.card_bij (fun p _ => (φ.toEquiv p.1, φ.toEquiv p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact (φ.map_adj_iff p.1 p.2).mp hp
  · intro p₁ _ p₂ _ h
    exact Prod.ext (φ.toEquiv.injective (congrArg Prod.fst h))
      (φ.toEquiv.injective (congrArg Prod.snd h))
  · intro p hp
    refine ⟨(φ.toEquiv.symm p.1, φ.toEquiv.symm p.2), ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact (φ.map_adj_iff _ _).mpr (by simpa using hp)

/-! ### Degree helpers and basic `k`-geodecity consequences -/

/-- Out-neighborhood finset `N⁺(u)`. -/
noncomputable def outN [Fintype V] (G : Digraph V) (u : V) : Finset V := by
  classical exact Finset.univ.filter (fun v => G.adj u v)

/-- In-neighborhood finset `N⁻(v)`. -/
noncomputable def inN [Fintype V] (G : Digraph V) (v : V) : Finset V := by
  classical exact Finset.univ.filter (fun u => G.adj u v)

/-- Out-degree `d⁺(u)`. -/
noncomputable def outDeg [Fintype V] (G : Digraph V) (u : V) : ℕ := (G.outN u).card

/-- In-degree `d⁻(v)`. -/
noncomputable def inDeg [Fintype V] (G : Digraph V) (v : V) : ℕ := (G.inN v).card

lemma mem_outN [Fintype V] (G : Digraph V) (u v : V) : v ∈ G.outN u ↔ G.adj u v := by
  classical simp [outN]

lemma mem_inN [Fintype V] (G : Digraph V) (u v : V) : u ∈ G.inN v ↔ G.adj u v := by
  classical simp [inN]

lemma outDeg_eq_inDeg_rev [Fintype V] (G : Digraph V) (u : V) :
    G.outDeg u = G.rev.inDeg u := by
  have heq : G.outN u = G.rev.inN u := by
    ext v; simp [mem_outN, mem_inN, rev]
  exact congrArg Finset.card heq

lemma inDeg_eq_outDeg_rev [Fintype V] (G : Digraph V) (u : V) :
    G.inDeg u = G.rev.outDeg u := by
  have heq : G.inN u = G.rev.outN u := by
    ext v; simp [mem_outN, mem_inN, rev]
  exact congrArg Finset.card heq

lemma edgeCount_eq_sum_outDeg [Fintype V] (G : Digraph V) :
    G.edgeCount = ∑ u : V, G.outDeg u := by
  classical
  unfold edgeCount
  have hbi : (Finset.univ.filter fun p : V × V => G.adj p.1 p.2) =
      (Finset.univ : Finset V).biUnion fun u => (G.outN u).image (fun v => (u, v)) := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_image, Prod.mk.injEq, mem_outN]
    constructor
    · intro h; exact ⟨u, v, h, rfl, rfl⟩
    · rintro ⟨u', v', h, rfl, rfl⟩; exact h
  rw [hbi, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
    rfl
  · intro u₁ _ u₂ _ hne
    refine Finset.disjoint_left.mpr fun ⟨a, b⟩ h1 h2 => ?_
    obtain ⟨_, _, h1'⟩ := Finset.mem_image.mp h1
    obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2
    exact hne ((congrArg Prod.fst h1').trans (congrArg Prod.fst h2').symm)

lemma edgeCount_eq_sum_inDeg [Fintype V] (G : Digraph V) :
    G.edgeCount = ∑ v : V, G.inDeg v := by
  rw [← edgeCount_rev, edgeCount_eq_sum_outDeg]
  refine Finset.sum_congr rfl fun v _ => ?_
  exact (inDeg_eq_outDeg_rev G v).symm

lemma outDeg_of_iso [Fintype V] [Fintype W] {G : Digraph V} {H : Digraph W}
    (φ : G.Iso H) (u : V) : G.outDeg u = H.outDeg (φ.toEquiv u) := by
  classical
  unfold outDeg
  refine Finset.card_bij (fun v _ => φ.toEquiv v) ?_ ?_ ?_
  · intro v hv
    rw [mem_outN] at hv ⊢
    exact (φ.map_adj_iff u v).mp hv
  · intro v₁ _ v₂ _ h; exact φ.toEquiv.injective h
  · intro w hw
    refine ⟨φ.toEquiv.symm w, ?_, φ.toEquiv.apply_symm_apply w⟩
    rw [mem_outN] at hw ⊢
    exact (φ.map_adj_iff _ _).mpr (by simpa using hw)

lemma inDeg_of_iso [Fintype V] [Fintype W] {G : Digraph V} {H : Digraph W}
    (φ : G.Iso H) (v : V) : G.inDeg v = H.inDeg (φ.toEquiv v) := by
  rw [inDeg_eq_outDeg_rev, inDeg_eq_outDeg_rev]
  exact outDeg_of_iso φ.rev v

lemma IsKGeodetic.loopless {G : Digraph V} {k : ℕ} (hk : 1 ≤ k) (h : G.IsKGeodetic k) (u : V) :
    ¬ G.adj u u := by
  intro hadj
  have heq := h u u (.single hadj) .nil (by simpa using hk) (Nat.zero_le k)
  exact nomatch heq

lemma IsKGeodetic.no_two_cycle {G : Digraph V} {k : ℕ} (hk : 2 ≤ k) (h : G.IsKGeodetic k)
    {u v : V} (huv : G.adj u v) (hvu : G.adj v u) : False := by
  have heq := h u u (.cons huv (.single hvu)) .nil (by simpa [Walk.length] using hk) (Nat.zero_le k)
  exact nomatch heq

lemma IsKGeodetic.no_closed_walk {G : Digraph V} {k : ℕ} (h : G.IsKGeodetic k)
    {u : V} (p : G.Walk u u) (hpos : 1 ≤ p.length) (hle : p.length ≤ k) : False := by
  have heq := h u u p .nil hle (Nat.zero_le k)
  rw [heq] at hpos
  simp [Walk.length] at hpos

/-- Extending a vertex forward by `t` steps using `δ⁺ ≥ 1`. -/
lemma exists_walk_of_length {G : Digraph V} (hout : ∀ u : V, ∃ v : V, G.adj u v)
    (u : V) (t : ℕ) : ∃ (v : V) (p : G.Walk u v), p.length = t := by
  induction t generalizing u with
  | zero => exact ⟨u, .nil, rfl⟩
  | succ t ih =>
      obtain ⟨w, huw⟩ := hout u
      obtain ⟨v, p, hp⟩ := ih w
      exact ⟨v, .cons huw p, by simp [Walk.length, hp]⟩

private lemma cons_walk_inj_first {G : Digraph V} {k : ℕ} (hgeo : G.IsKGeodetic k)
    {u v₁ v₂ w : V} (h₁ : G.adj u v₁) (h₂ : G.adj u v₂)
    (p₁ : G.Walk v₁ w) (p₂ : G.Walk v₂ w)
    (hl₁ : p₁.length + 1 ≤ k) (hl₂ : p₂.length + 1 ≤ k) :
    v₁ = v₂ ∧ p₁.length = p₂.length := by
  have heq := hgeo u w (.cons h₁ p₁) (.cons h₂ p₂) hl₁ hl₂
  have hl := congrArg Walk.length heq
  simp only [Walk.length] at hl
  cases heq
  exact ⟨rfl, by omega⟩

/-- Maximum out-degree bound (Step 2.1): `1 + k * d⁺(u) ≤ n`. -/
lemma one_add_mul_outDeg_le [Fintype V] {G : Digraph V} {k : ℕ}
    (hgeo : G.IsKGeodetic k) (hout : ∀ u : V, ∃ v : V, G.adj u v) (u : V) :
    1 + k * G.outDeg u ≤ Fintype.card V := by
  classical
  have hwalk : ∀ (v : V) (t : ℕ), ∃ w : V, ∃ p : G.Walk v w, p.length = t :=
    fun v t => exists_walk_of_length hout v t
  choose endpt wlk hwlen using hwalk
  let f : Option ({v : V // v ∈ G.outN u} × Fin k) → V
    | none => u
    | some (v, t) => endpt v.1 t.val
  have hne_u : ∀ (v : V) (hv : v ∈ G.outN u) (t : Fin k), endpt v t.val ≠ u := by
    intro v hv t hab
    have hvadj : G.adj u v := (mem_outN G u v).mp hv
    have haux : ∀ (w : V) (p : G.Walk v w), p.length = t.val → w = u → False := by
      intro w p hp hwu
      subst hwu
      exact hgeo.no_closed_walk (.cons hvadj p) (by simp [Walk.length]) (by simp [Walk.length, hp]; omega)
    exact haux (endpt v t.val) (wlk v t.val) (hwlen v t.val) hab
  have hpair_eq : ∀ (v₁ v₂ : V) (h₁ : G.adj u v₁) (h₂ : G.adj u v₂)
      (w₁ w₂ : V) (p₁ : G.Walk v₁ w₁) (p₂ : G.Walk v₂ w₂),
      p₁.length < k → p₂.length < k → w₁ = w₂ → v₁ = v₂ ∧ p₁.length = p₂.length := by
    intro v₁ v₂ h₁ h₂ w₁ w₂ p₁ p₂ hl₁ hl₂ hweq
    subst hweq
    exact cons_walk_inj_first hgeo h₁ h₂ p₁ p₂ (by omega) (by omega)
  have hf_inj : Function.Injective f := by
    intro a b hab
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some bt => exact absurd hab.symm (hne_u bt.1.1 bt.1.2 bt.2)
    | some at_ =>
      cases b with
      | none => exact absurd hab (hne_u at_.1.1 at_.1.2 at_.2)
      | some bt =>
        rcases at_ with ⟨⟨v₁, hv₁⟩, t₁⟩
        rcases bt with ⟨⟨v₂, hv₂⟩, t₂⟩
        dsimp [f] at hab
        have h1adj : G.adj u v₁ := (mem_outN G u v₁).mp hv₁
        have h2adj : G.adj u v₂ := (mem_outN G u v₂).mp hv₂
        obtain ⟨hv_eq, ht_eq⟩ := hpair_eq v₁ v₂ h1adj h2adj _ _ (wlk v₁ t₁.val) (wlk v₂ t₂.val)
          (by rw [hwlen]; exact t₁.isLt) (by rw [hwlen]; exact t₂.isLt) hab
        rw [hwlen, hwlen] at ht_eq
        congr 1
        exact Prod.ext (Subtype.ext hv_eq) (Fin.ext ht_eq)
  have hcard := Fintype.card_le_of_injective f hf_inj
  simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] at hcard
  unfold outDeg
  rw [mul_comm] at hcard
  omega

lemma one_add_mul_inDeg_le [Fintype V] {G : Digraph V} {k : ℕ}
    (hgeo : G.IsKGeodetic k) (hin : ∀ v : V, ∃ u : V, G.adj u v) (v : V) :
    1 + k * G.inDeg v ≤ Fintype.card V := by
  rw [inDeg_eq_outDeg_rev]
  exact one_add_mul_outDeg_le hgeo.rev hin v

end Digraph

end KGeodeticTuran
