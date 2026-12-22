/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import KGeodeticTuran.Routes
public import KGeodeticTuran.LowerBound
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Dimension.RankNullity

set_option autoImplicit false

@[expose] public section

namespace KGeodeticTuran

open Digraph

variable {V : Type}

/-! ### Step 4.4: Coboundary Isomorphism, Suffix-Exchange Bound, and Inequality `(11)` -/

/-- Rank-nullity helper via `quotKerEquivRange` and `Submodule.finrank_quotient_add_finrank`. -/
private lemma finrank_range_add_ker {A B : Type} [AddCommGroup A] [Module ℝ A] [Module.Finite ℝ A]
    [AddCommGroup B] [Module ℝ B] (L : A →ₗ[ℝ] B) :
    Module.finrank ℝ (LinearMap.range L) + Module.finrank ℝ (LinearMap.ker L) = Module.finrank ℝ A := by
  rw [← L.quotKerEquivRange.finrank_eq]
  exact Submodule.finrank_quotient_add_finrank (LinearMap.ker L)

/-- General finite-dimensional span bound: the span of a `Fintype`-indexed family has
    `finrank ≤ Fintype.card ι`. -/
private lemma finrank_span_range_le {ι E : Type} [Fintype ι] [DecidableEq ι]
    [AddCommGroup E] [Module ℝ E] [Module.Finite ℝ E] (f : ι → E) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range f)) ≤ Fintype.card ι := by
  let L : (ι → ℝ) →ₗ[ℝ] E := {
    toFun := fun c => ∑ i : ι, c i • f i
    map_add' := fun c₁ c₂ => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    map_smul' := fun r c => by
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul]
  }
  have hsub : Submodule.span ℝ (Set.range f) ≤ LinearMap.range L := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨Pi.single i (1 : ℝ), ?_⟩
    dsimp [L]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hne; simp [Pi.single_eq_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ i) h
  calc Module.finrank ℝ (Submodule.span ℝ (Set.range f))
      ≤ Module.finrank ℝ (LinearMap.range L) := Submodule.finrank_mono hsub
    _ ≤ Module.finrank ℝ (ι → ℝ) := by
        have := finrank_range_add_ker L; omega
    _ = Fintype.card ι := Module.finrank_fintype_fun_eq_card ℝ

/-- Extract the underlying arc of a length-1 walk without dependent-elimination issues. -/
private lemma walk_adj_of_length_one {G : Digraph V} {u v : V} (w : G.Walk u v) (h : w.length = 1) :
    G.adj u v := by
  cases w with
  | nil => simp [Walk.length] at h
  | cons hadj r =>
      cases r with
      | nil => exact hadj
      | cons _ _ => simp [Walk.length] at h

/-- Extract the first step of a positive-length walk without dependent-elimination issues. -/
private lemma walk_first_arc {G : Digraph V} {u v : V} (w : G.Walk u v) (h : 1 ≤ w.length) :
    ∃ x : V, G.adj u x ∧ (u, x) ∈ w.arcs := by
  cases w with
  | nil => simp [Walk.length] at h
  | cons hadj _ => exact ⟨_, hadj, List.mem_cons_self ..⟩

/-- Congruence lemma for `PathPacking.vert` across index equalities. -/
private lemma vert_congr {G : Digraph V} {A B : Finset V} {r : ℕ} (P : PathPacking G A B r)
    {i₁ i₂ : Fin r} (hi : i₁ = i₂) (a₁ : Fin (P.len i₁)) (a₂ : Fin (P.len i₂)) (ha : a₁.val = a₂.val) :
    P.vert i₁ a₁ = P.vert i₂ a₂ := by
  subst hi; exact congrArg (P.vert i₁) (Fin.ext ha)

/-- Walks with identical vertex supports have identical arc lists. -/
private lemma walk_arcs_eq_of_support_eq {G : Digraph V} {u₁ v₁ u₂ v₂ : V}
    (p₁ : G.Walk u₁ v₁) (p₂ : G.Walk u₂ v₂) (h : p₁.support = p₂.support) :
    p₁.arcs = p₂.arcs := by
  induction p₁ generalizing u₂ v₂ with
  | nil =>
      cases p₂ with
      | nil => rfl
      | cons _ _ =>
          have hl := congrArg List.length h
          simp [Walk.length_support, Walk.length] at hl
  | cons h₁ r₁ ih =>
      cases p₂ with
      | nil =>
          have hl := congrArg List.length h
          simp [Walk.length_support, Walk.length] at hl
      | cons h₂ r₂ =>
          simp only [Walk.support, List.cons.injEq] at h
          rcases h with ⟨rfl, hr⟩
          have hhd := congrArg List.head? hr
          rw [Walk.head_support, Walk.head_support] at hhd
          cases Option.some.inj hhd
          simp only [Walk.arcs]
          exact congrArg (List.cons _) (ih r₂ hr)

/-- Helper: concatenate vertex supports of two walks. -/
private lemma walk_support_append {G : Digraph V} {u v w : V}
    (p₁ : G.Walk u v) (p₂ : G.Walk v w) :
    (p₁.append p₂).support = p₁.support ++ p₂.support.tail := by
  induction p₁ with
  | nil => cases p₂ <;> rfl
  | cons _ _ ih => simp [Walk.append, Walk.support, ih]

section RouteSpaceAnalysis

variable [Fintype V] [DecidableEq V] {G : Digraph V} {k : ℕ} {D : CleanEndpointData G k}
variable (P : MinPathPacking G k D)

/-- Nonchain-arc incidence vector `1_γ ∈ ℝ^e` of a route `γ`. -/
def routeVec (γ : Route P) : NonchainArc P → ℝ :=
  fun e => ((γ.walk.arcs.count e.1 : ℕ) : ℝ)

/-- Extend a weight vector `ω : NonchainArc P → ℝ` by `0` outside nonchain arcs. -/
noncomputable def extNonchainWeight (ω : NonchainArc P → ℝ) : V × V → ℝ := by
  classical exact fun e => if h : isNonchainArc P e.1 e.2 then ω ⟨e, h⟩ else 0

open Classical in
lemma sum_mul_routeVec_eq_walkSum (ω : NonchainArc P → ℝ) (γ : Route P) :
    ∑ e : NonchainArc P, ω e * routeVec P γ e = γ.walk.walkSum (extNonchainWeight P ω) := by
  have haux : ∀ {u v : V} (w : G.Walk u v), (∀ e ∈ w.arcs, isNonchainArc P e.1 e.2) →
      ∑ e : NonchainArc P, ω e * ((w.arcs.count e.1 : ℕ) : ℝ) = w.walkSum (extNonchainWeight P ω) := by
    intro u v w
    induction w with
    | nil => intro _; simp [Walk.arcs, Walk.walkSum]
    | cons hadj p ih =>
        rename_i a b c
        intro hnc
        have hab : isNonchainArc P a b := hnc (a, b) (List.mem_cons_self ..)
        let e0 : NonchainArc P := ⟨(a, b), hab⟩
        have hterm : ∀ e : NonchainArc P,
            ω e * (((Walk.cons hadj p).arcs.count e.1 : ℕ) : ℝ) =
            (if e = e0 then ω e else 0) + ω e * ((p.arcs.count e.1 : ℕ) : ℝ) := by
          intro e
          simp only [Walk.arcs]
          by_cases he : e = e0
          · subst he
            have hcnt : List.count (a, b) ((a, b) :: p.arcs) = p.arcs.count (a, b) + 1 := by simp
            rw [hcnt]; push_cast; simp [e0]; ring
          · have hne : (a, b) ≠ e.1 := fun h => he (Subtype.ext h.symm)
            have hcnt : List.count e.1 ((a, b) :: p.arcs) = p.arcs.count e.1 := by
              rw [List.count_cons, beq_eq_false_iff_ne.mpr hne]; simp
            simp only [hcnt, he, ↓reduceIte, zero_add]
        simp_rw [hterm]
        rw [Finset.sum_add_distrib, ih (fun e he => hnc e (List.mem_cons_of_mem _ he))]
        have hsingle : (∑ e : NonchainArc P, if e = e0 then ω e else 0) = ω e0 := by
          simp
        rw [hsingle]
        simp [Walk.walkSum, extNonchainWeight, hab, e0]
  exact haux γ.walk (fun e he => γ.arcs_nonchain P he)

/-- Route subspace `S = span {1_γ : γ a route} ≤ ℝ^e`. -/
def routeSubspace : Submodule ℝ (NonchainArc P → ℝ) :=
  Submodule.span ℝ (Set.range (routeVec P))

/-- Coboundary linear map `δ : (H → ℝ) →ₗ[ℝ] (NonchainArc P → ℝ)` extending `φ` by `0` outside `H`. -/
def coboundaryMap : ({w : V // w ∈ remSet P} → ℝ) →ₗ[ℝ] (NonchainArc P → ℝ) where
  toFun φ e :=
    (if hv : e.1.2 ∈ remSet P then φ ⟨e.1.2, hv⟩ else 0) -
    (if hu : e.1.1 ∈ remSet P then φ ⟨e.1.1, hu⟩ else 0)
  map_add' φ₁ φ₂ := by
    ext e; dsimp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' r φ := by
    ext e; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

open Classical in
/-- Lemma 4.2 (lower bound half): `e ≤ dim S + h`. -/
lemma card_nonchainArc_le_finrank_add_remSet (hk : 2 ≤ k) (hgeo : G.IsKGeodetic k)
    (hdeg : G.NoSourceNoSink) :
    Fintype.card (NonchainArc P) ≤ Module.finrank ℝ (routeSubspace P) + (remSet P).card := by
  let S := routeSubspace P
  let b := Module.finBasis ℝ S
  -- Evaluate `ω : NonchainArc P → ℝ` against the basis vectors `b t` of `S`.
  let evalS : (NonchainArc P → ℝ) →ₗ[ℝ] (Fin (Module.finrank ℝ S) → ℝ) := {
    toFun := fun ω t => ∑ e : NonchainArc P, ω e * (b t).1 e
    map_add' := fun ω₁ ω₂ => by
      ext t; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    map_smul' := fun r ω => by
      ext t; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum]
  }
  -- Every `ω ∈ ker evalS` lies in `range (coboundaryMap P)`!
  have hker_sub : LinearMap.ker evalS ≤ LinearMap.range (coboundaryMap P) := by
    intro ω hω
    have hω_basis : ∀ t : Fin (Module.finrank ℝ S), ∑ e : NonchainArc P, ω e * (b t).1 e = 0 :=
      fun t => congrFun (LinearMap.mem_ker.mp hω) t
    have hω_S : ∀ v : S, ∑ e : NonchainArc P, ω e * v.1 e = 0 := by
      intro v
      have hv : v = ∑ t : Fin (Module.finrank ℝ S), (b.repr v t) • b t := (b.sum_repr v).symm
      have hv_apply : ∀ e : NonchainArc P, v.1 e = ∑ t : Fin (Module.finrank ℝ S), b.repr v t * (b t).1 e := by
        intro e
        have h1 : v.1 = (∑ t : Fin (Module.finrank ℝ S), (b.repr v t) • b t).1 := congrArg Subtype.val hv
        rw [h1, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun t _ => rfl
      simp_rw [hv_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun t _ => ?_
      have hpull : (∑ e : NonchainArc P, ω e * (b.repr v t * (b t).1 e)) =
          b.repr v t * ∑ e : NonchainArc P, ω e * (b t).1 e := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hpull, hω_basis t, mul_zero]
    have hω_route : ∀ γ : Route P, γ.walk.walkSum (extNonchainWeight P ω) = 0 := by
      intro γ
      rw [← sum_mul_routeVec_eq_walkSum P ω γ]
      exact hω_S ⟨routeVec P γ, Submodule.subset_span ⟨γ, rfl⟩⟩
    -- For each `w ∈ remSet P`, choose a fixed prefix `P_w` and fixed suffix `S_w`.
    have hexP : ∀ w : {v : V // v ∈ remSet P},
        ∃ (i : Fin (Fintype.card V / k)) (x : Fin (P.packing.len i))
          (π : G.Walk (P.packing.vert i x) w.1),
          1 ≤ π.length ∧ ∀ z ∈ π.internalVerts, z ∈ remSet P :=
      fun w => exists_prefix_in_H P hk hgeo hdeg w.2
    have hexS : ∀ w : {v : V // v ∈ remSet P},
        ∃ (j : Fin (Fintype.card V / k)) (y : Fin (P.packing.len j))
          (σ : G.Walk w.1 (P.packing.vert j y)),
          1 ≤ σ.length ∧ ∀ z ∈ σ.internalVerts, z ∈ remSet P :=
      fun w => exists_suffix_in_H P hk hgeo hdeg w.2
    choose pI pX pW hpLen hpH using hexP
    choose sJ sY sW hsLen hsH using hexS
    -- Define potential `φ(w) = - (sW w).walkSum (extNonchainWeight P ω)`.
    let φ : {w : V // w ∈ remSet P} → ℝ := fun w => - (sW w).walkSum (extNonchainWeight P ω)
    -- Any prefix `π` from `(i, x)` to `w ∈ remSet P` satisfies `π.walkSum = φ w`!
    have hpref_val : ∀ (w : {v : V // v ∈ remSet P})
        (i : Fin (Fintype.card V / k)) (x : Fin (P.packing.len i))
        (π : G.Walk (P.packing.vert i x) w.1),
        1 ≤ π.length → (∀ z ∈ π.internalVerts, z ∈ remSet P) →
        π.walkSum (extNonchainWeight P ω) = φ w := by
      intro w i x π hπlen hπH
      let γ : Route P := {
        startIdx := i, startPos := x, endIdx := sJ w, endPos := sY w
        walk := π.append (sW w)
        pos_len := by rw [Walk.length_append]; omega
        single_nonchain := fun h1 => by
          rw [Walk.length_append] at h1; have := hsLen w; omega
        internals_in_H := fun z hz => by
          rw [Walk.internalVerts_append π (sW w) hπlen (hsLen w)] at hz
          rcases List.mem_append.mp hz with h1 | h2
          · exact hπH z h1
          · rcases List.mem_cons.mp h2 with rfl | h3
            · exact w.2
            · exact hsH w z h3
      }
      have h0 := hω_route γ
      dsimp [γ] at h0
      rw [Walk.walkSum_append] at h0
      dsimp [φ]; linarith
    refine ⟨φ, ?_⟩
    ext ⟨⟨u, v⟩, hnc⟩
    dsimp [coboundaryMap]
    have hω_eq : extNonchainWeight P ω (u, v) = ω ⟨(u, v), hnc⟩ := by
      simp [extNonchainWeight, hnc]
    by_cases hu : u ∈ remSet P <;> by_cases hv : v ∈ remSet P
    · -- Both in `H`: extend `pW ⟨u, hu⟩` by `(u, v)` to get a prefix to `v`!
      simp only [hu, hv, ↓reduceDIte]
      have h1 := hpref_val ⟨u, hu⟩ (pI ⟨u, hu⟩) (pX ⟨u, hu⟩) (pW ⟨u, hu⟩) (hpLen ⟨u, hu⟩) (hpH ⟨u, hu⟩)
      let πv : G.Walk (P.packing.vert (pI ⟨u, hu⟩) (pX ⟨u, hu⟩)) v := (pW ⟨u, hu⟩).append (.single hnc.1)
      have h2 := hpref_val ⟨v, hv⟩ (pI ⟨u, hu⟩) (pX ⟨u, hu⟩) πv
        (by dsimp [πv]; rw [Walk.length_append, Walk.length_single]; omega)
        (fun z hz => by
          dsimp [πv] at hz
          rw [Walk.internalVerts_append _ _ (hpLen ⟨u, hu⟩) (by simp)] at hz
          rcases List.mem_append.mp hz with h1' | h2'
          · exact hpH ⟨u, hu⟩ z h1'
          · simp only [Walk.internalVerts_single, List.mem_singleton] at h2'
            subst h2'; exact hu)
      dsimp [πv] at h2
      rw [Walk.walkSum_append, Walk.walkSum_single, hω_eq, h1] at h2
      linarith
    · -- `u ∈ H, v ∉ H`: `(pW ⟨u, hu⟩).append (.single hnc.1)` is a route!
      simp only [hu, hv, ↓reduceDIte]
      obtain ⟨j, y, rfl⟩ := (mem_allPathVerts_iff P v).mp (by simpa [remSet] using hv)
      have h1 := hpref_val ⟨u, hu⟩ (pI ⟨u, hu⟩) (pX ⟨u, hu⟩) (pW ⟨u, hu⟩) (hpLen ⟨u, hu⟩) (hpH ⟨u, hu⟩)
      let γ : Route P := {
        startIdx := pI ⟨u, hu⟩, startPos := pX ⟨u, hu⟩, endIdx := j, endPos := y
        walk := (pW ⟨u, hu⟩).append (.single hnc.1)
        pos_len := by rw [Walk.length_append, Walk.length_single]; omega
        single_nonchain := fun hlen => by
          rw [Walk.length_append, Walk.length_single] at hlen; have := hpLen ⟨u, hu⟩; omega
        internals_in_H := fun z hz => by
          rw [Walk.internalVerts_append _ _ (hpLen ⟨u, hu⟩) (by simp)] at hz
          rcases List.mem_append.mp hz with h1' | h2'
          · exact hpH ⟨u, hu⟩ z h1'
          · simp only [Walk.internalVerts_single, List.mem_singleton] at h2'
            subst h2'; exact hu
      }
      have h0 := hω_route γ
      dsimp [γ] at h0
      rw [Walk.walkSum_append, Walk.walkSum_single, hω_eq, h1] at h0
      linarith
    · -- `u ∉ H, v ∈ H`: `.single hnc.1` is a prefix to `v`!
      simp only [hu, hv, ↓reduceDIte]
      obtain ⟨i, x, rfl⟩ := (mem_allPathVerts_iff P u).mp (by simpa [remSet] using hu)
      have h1 := hpref_val ⟨v, hv⟩ i x (.single hnc.1) (by simp)
        (fun z hz => by simp at hz)
      rw [Walk.walkSum_single, hω_eq] at h1
      linarith
    · -- Both outside `H`: `.single hnc.1` is a length-1 route!
      simp only [hu, hv, ↓reduceDIte]
      obtain ⟨i, x, rfl⟩ := (mem_allPathVerts_iff P u).mp (by simpa [remSet] using hu)
      obtain ⟨j, y, rfl⟩ := (mem_allPathVerts_iff P v).mp (by simpa [remSet] using hv)
      let γ : Route P := {
        startIdx := i, startPos := x, endIdx := j, endPos := y
        walk := .single hnc.1
        pos_len := by simp
        single_nonchain := fun _ => hnc
        internals_in_H := fun z hz => by simp at hz
      }
      have h0 := hω_route γ
      dsimp [γ] at h0
      rw [Walk.walkSum_single, hω_eq] at h0
      linarith
  -- Combine rank-nullity on `evalS` and `coboundaryMap P`!
  have h1 := finrank_range_add_ker evalS
  have h2 : Module.finrank ℝ (LinearMap.range evalS) ≤ Module.finrank ℝ S := by
    calc Module.finrank ℝ (LinearMap.range evalS)
        ≤ Module.finrank ℝ (Fin (Module.finrank ℝ S) → ℝ) := Submodule.finrank_le _
      _ = Module.finrank ℝ S := by rw [Module.finrank_fintype_fun_eq_card ℝ, Fintype.card_fin]
  have h3 : Module.finrank ℝ (LinearMap.ker evalS) ≤ (remSet P).card := by
    calc Module.finrank ℝ (LinearMap.ker evalS)
        ≤ Module.finrank ℝ (LinearMap.range (coboundaryMap P)) := Submodule.finrank_mono hker_sub
      _ ≤ Module.finrank ℝ ({w : V // w ∈ remSet P} → ℝ) := by
          have := finrank_range_add_ker (coboundaryMap P); omega
      _ = Fintype.card {w : V // w ∈ remSet P} := Module.finrank_fintype_fun_eq_card ℝ
      _ = (remSet P).card := Fintype.card_coe _
  calc Fintype.card (NonchainArc P)
      = Module.finrank ℝ (NonchainArc P → ℝ) := (Module.finrank_fintype_fun_eq_card ℝ).symm
    _ = Module.finrank ℝ (LinearMap.range evalS) + Module.finrank ℝ (LinearMap.ker evalS) := h1.symm
    _ ≤ Module.finrank ℝ (routeSubspace P) + (remSet P).card := Nat.add_le_add h2 h3

/-- A route `γ` has a high point at `w ∈ H` if it splits through `w` with both `L(w) ≥ k` and `R(w) ≥ k`. -/
def isHighPointAt (γ : Route P) (w : V) : Prop :=
  ∃ (p₁ : G.Walk (P.packing.vert γ.startIdx γ.startPos) w)
    (p₂ : G.Walk w (P.packing.vert γ.endIdx γ.endPos)),
    1 ≤ p₁.length ∧ 1 ≤ p₂.length ∧ p₁.append p₂ = γ.walk ∧
    k ≤ γ.startPos.val + p₁.length ∧ k ≤ p₂.length + (lastPos P γ.endIdx - γ.endPos.val)

/-- A route `γ` has a low point at `w ∈ H` if it splits through `w` with both `L(w) ≤ k - 1` and `R(w) ≤ k - 1`. -/
def isLowPointAt (γ : Route P) (w : V) : Prop :=
  ∃ (p₁ : G.Walk (P.packing.vert γ.startIdx γ.startPos) w)
    (p₂ : G.Walk w (P.packing.vert γ.endIdx γ.endPos)),
    1 ≤ p₁.length ∧ 1 ≤ p₂.length ∧ p₁.append p₂ = γ.walk ∧
    γ.startPos.val + p₁.length ≤ k - 1 ∧ p₂.length + (lastPos P γ.endIdx - γ.endPos.val) ≤ k - 1

/-- Ordered pairs `(i, j)` with `i ≠ j` admitting a low-free route from `P_i` to `P_j`. -/
noncomputable def lowFreeCrossPairs : Finset (Fin (Fintype.card V / k) × Fin (Fintype.card V / k)) := by
  classical
  exact Finset.univ.filter fun ij =>
    ij.1 ≠ ij.2 ∧ ∃ γ : Route P, γ.startIdx = ij.1 ∧ γ.endIdx = ij.2 ∧ γ.isLowFree P

/-- Paths `i` with `d_i > 0` admitting a return route. -/
noncomputable def posReturnPaths : Finset (Fin (Fintype.card V / k)) := by
  classical
  exact Finset.univ.filter fun i =>
    0 < pathExcess P i ∧ ∃ γ : Route P, γ.startIdx = i ∧ γ.endIdx = i

/-- Helper: suffix exchange of two routes `γ₁, γ₂` at an internal vertex `w ∈ H`. -/
private lemma suffix_exchange {γ₁ γ₂ : Route P} {w : V} (hw : w ∈ remSet P)
    (p₁ : G.Walk (P.packing.vert γ₁.startIdx γ₁.startPos) w)
    (s₁ : G.Walk w (P.packing.vert γ₁.endIdx γ₁.endPos))
    (hp₁ : 1 ≤ p₁.length) (hs₁ : 1 ≤ s₁.length) (happ₁ : p₁.append s₁ = γ₁.walk)
    (p₂ : G.Walk (P.packing.vert γ₂.startIdx γ₂.startPos) w)
    (s₂ : G.Walk w (P.packing.vert γ₂.endIdx γ₂.endPos))
    (hp₂ : 1 ≤ p₂.length) (hs₂ : 1 ≤ s₂.length) (happ₂ : p₂.append s₂ = γ₂.walk) :
    ∃ (γ₁' γ₂' : Route P),
      γ₁'.startIdx = γ₁.startIdx ∧ γ₁'.startPos.val = γ₁.startPos.val ∧
      γ₁'.endIdx = γ₂.endIdx ∧ γ₁'.endPos.val = γ₂.endPos.val ∧
      γ₁'.walk.length = p₁.length + s₂.length ∧
      γ₂'.startIdx = γ₂.startIdx ∧ γ₂'.startPos.val = γ₂.startPos.val ∧
      γ₂'.endIdx = γ₁.endIdx ∧ γ₂'.endPos.val = γ₁.endPos.val ∧
      γ₂'.walk.length = p₂.length + s₁.length ∧
      routeVec P γ₁ + routeVec P γ₂ = routeVec P γ₁' + routeVec P γ₂' := by
  have hp₁H : ∀ z ∈ p₁.internalVerts, z ∈ remSet P := fun z hz =>
    γ₁.internals_in_H z (by rw [← happ₁, Walk.internalVerts_append p₁ s₁ hp₁ hs₁]; exact List.mem_append_left _ hz)
  have hs₁H : ∀ z ∈ s₁.internalVerts, z ∈ remSet P := fun z hz =>
    γ₁.internals_in_H z (by
      rw [← happ₁, Walk.internalVerts_append p₁ s₁ hp₁ hs₁]
      exact List.mem_append_right _ (List.mem_cons_of_mem _ hz))
  have hp₂H : ∀ z ∈ p₂.internalVerts, z ∈ remSet P := fun z hz =>
    γ₂.internals_in_H z (by rw [← happ₂, Walk.internalVerts_append p₂ s₂ hp₂ hs₂]; exact List.mem_append_left _ hz)
  have hs₂H : ∀ z ∈ s₂.internalVerts, z ∈ remSet P := fun z hz =>
    γ₂.internals_in_H z (by
      rw [← happ₂, Walk.internalVerts_append p₂ s₂ hp₂ hs₂]
      exact List.mem_append_right _ (List.mem_cons_of_mem _ hz))
  let γ₁' : Route P := {
    startIdx := γ₁.startIdx, startPos := γ₁.startPos, endIdx := γ₂.endIdx, endPos := γ₂.endPos
    walk := p₁.append s₂
    pos_len := by rw [Walk.length_append]; omega
    single_nonchain := fun h => by rw [Walk.length_append] at h; omega
    internals_in_H := fun z hz => by
      rw [Walk.internalVerts_append p₁ s₂ hp₁ hs₂] at hz
      rcases List.mem_append.mp hz with h1 | h2
      · exact hp₁H z h1
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact hw
        · exact hs₂H z h3
  }
  let γ₂' : Route P := {
    startIdx := γ₂.startIdx, startPos := γ₂.startPos, endIdx := γ₁.endIdx, endPos := γ₁.endPos
    walk := p₂.append s₁
    pos_len := by rw [Walk.length_append]; omega
    single_nonchain := fun h => by rw [Walk.length_append] at h; omega
    internals_in_H := fun z hz => by
      rw [Walk.internalVerts_append p₂ s₁ hp₂ hs₁] at hz
      rcases List.mem_append.mp hz with h1 | h2
      · exact hp₂H z h1
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact hw
        · exact hs₁H z h3
  }
  refine ⟨γ₁', γ₂', rfl, rfl, rfl, rfl, Walk.length_append p₁ s₂,
    rfl, rfl, rfl, rfl, Walk.length_append p₂ s₁, ?_⟩
  ext e
  dsimp only [Pi.add_apply, routeVec, γ₁', γ₂']
  rw [← happ₁, ← happ₂, Walk.arcs_append, Walk.arcs_append, Walk.arcs_append, Walk.arcs_append,
    List.count_append, List.count_append, List.count_append, List.count_append]
  push_cast; ring

/-- Step 4.4 main bound:
    `G.edgeCount ≤ r(k - 1) + D_* + |lowFreeCrossPairs| + |posReturnPaths| + 2 * |H| ≤ targetSize n k`. -/
theorem route_space_sharp_bound (hk : 2 ≤ k) (hgeo : G.IsKGeodetic k) (hdeg : G.NoSourceNoSink) :
    G.edgeCount ≤ (Fintype.card V / k) * (k - 1) + totalExcess P +
      (lowFreeCrossPairs P).card + (posReturnPaths P).card + 2 * (remSet P).card ∧
    (lowFreeCrossPairs P).card ≤ (Fintype.card V / k) * (Fintype.card V / k - 1) ∧
    (posReturnPaths P).card ≤ (Finset.univ.filter fun i : Fin (Fintype.card V / k) => 0 < pathExcess P i).card ∧
    (Finset.univ.filter fun i : Fin (Fintype.card V / k) => 0 < pathExcess P i).card ≤ totalExcess P ∧
    G.edgeCount ≤ targetSize (Fintype.card V) k := by
  classical
  let r := Fintype.card V / k
  let S := routeSubspace P
  let U : Submodule ℝ (NonchainArc P → ℝ) :=
    Submodule.span ℝ {v | ∃ γ : Route P,
      ((γ.startIdx ≠ γ.endIdx ∧ γ.isLowFree P) ∨ (γ.startIdx = γ.endIdx ∧ 0 < pathExcess P γ.startIdx)) ∧
      v = routeVec P γ}
  have hU_le_S : U ≤ S := by
    rw [Submodule.span_le]
    rintro v ⟨γ, _, rfl⟩
    exact Submodule.subset_span ⟨γ, rfl⟩
  let U' : Submodule ℝ S := U.comap S.subtype
  -- (1) Bound `finrank ℝ U' ≤ |lowFreeCrossPairs| + |posReturnPaths|`!
  have hfinrank_U' : Module.finrank ℝ U' ≤ (lowFreeCrossPairs P).card + (posReturnPaths P).card := by
    -- Pick one canonical route per element of `lowFreeCrossPairs` and per element of `posReturnPaths`.
    have hch_cross : ∀ p : {ij // ij ∈ lowFreeCrossPairs P},
        ∃ γ : Route P, γ.startIdx = p.1.1 ∧ γ.endIdx = p.1.2 ∧ γ.isLowFree P := fun p =>
      (Finset.mem_filter.mp p.2).2.2
    have hch_ret : ∀ i : {i // i ∈ posReturnPaths P},
        ∃ γ : Route P, γ.startIdx = i.1 ∧ γ.endIdx = i.1 := fun i =>
      (Finset.mem_filter.mp i.2).2.2
    choose crossR hcrossR using hch_cross
    choose retR hretR using hch_ret
    let genU : ({ij // ij ∈ lowFreeCrossPairs P} ⊕ {i // i ∈ posReturnPaths P}) → (NonchainArc P → ℝ) :=
      Sum.elim (fun p => routeVec P (crossR p)) (fun i => routeVec P (retR i))
    have hU_sub_gen : U ≤ Submodule.span ℝ (Set.range genU) := by
      rw [Submodule.span_le]
      rintro v ⟨γ, hcond, rfl⟩
      rcases hcond with ⟨hne, hlf⟩ | ⟨hret, hdpos⟩
      · have hmem : (γ.startIdx, γ.endIdx) ∈ lowFreeCrossPairs P :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, γ, rfl, rfl, hlf⟩
        let p : {ij // ij ∈ lowFreeCrossPairs P} := ⟨(γ.startIdx, γ.endIdx), hmem⟩
        obtain ⟨hi0, hj0, hlf0⟩ := hcrossR p
        have huniq := unique_lowFree_cross_route P hk hgeo hdeg γ (crossR p) hi0.symm hj0.symm hne hlf hlf0
        have hvec : routeVec P γ = routeVec P (crossR p) := by
          ext e; dsimp [routeVec]; rw [walk_arcs_eq_of_support_eq γ.walk (crossR p).walk huniq.2.2]
        rw [hvec]; exact Submodule.subset_span ⟨Sum.inl p, rfl⟩
      · have hmem : γ.startIdx ∈ posReturnPaths P :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdpos, γ, rfl, hret.symm⟩
        let p : {i // i ∈ posReturnPaths P} := ⟨γ.startIdx, hmem⟩
        obtain ⟨hi0, hj0⟩ := hretR p
        have huniq := unique_return_route P hk hgeo hdeg γ (retR p) hret (hi0.trans hj0.symm) hi0.symm
        have hvec : routeVec P γ = routeVec P (retR p) := by
          ext e; dsimp [routeVec]; rw [walk_arcs_eq_of_support_eq γ.walk (retR p).walk huniq.2.2]
        rw [hvec]; exact Submodule.subset_span ⟨Sum.inr p, rfl⟩
    have hU'_le_U : Module.finrank ℝ U' ≤ Module.finrank ℝ U := by
      let f : U' →ₗ[ℝ] U := {
        toFun := fun x => ⟨x.1.1, x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
      }
      have hf_inj : Function.Injective f := fun a b h =>
        Subtype.ext (Subtype.ext (congrArg (fun x : U => x.1) h))
      exact LinearMap.finrank_le_finrank_of_injective hf_inj
    calc Module.finrank ℝ U'
        ≤ Module.finrank ℝ U := hU'_le_U
      _ ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range genU)) := Submodule.finrank_mono hU_sub_gen
      _ ≤ Fintype.card ({ij // ij ∈ lowFreeCrossPairs P} ⊕ {i // i ∈ posReturnPaths P}) :=
          finrank_span_range_le genU
      _ = (lowFreeCrossPairs P).card + (posReturnPaths P).card := by
          rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
  -- (2) Bound `finrank ℝ (S ⧸ U') ≤ (remSet P).card` via suffix-exchange induction!
  have hfinrank_quot : Module.finrank ℝ (S ⧸ U') ≤ (remSet P).card := by
    let mkQ : Route P → S ⧸ U' := fun γ =>
      Submodule.Quotient.mk ⟨routeVec P γ, Submodule.subset_span ⟨γ, rfl⟩⟩
    have hmkQ_zero_of_U : ∀ γ : Route P, routeVec P γ ∈ U → mkQ γ = 0 := fun γ h =>
      (Submodule.Quotient.mk_eq_zero U').mpr h
    have hmkQ_add : ∀ γ₁ γ₂ γ₁' γ₂' : Route P,
        routeVec P γ₁ + routeVec P γ₂ = routeVec P γ₁' + routeVec P γ₂' →
        mkQ γ₁ + mkQ γ₂ = mkQ γ₁' + mkQ γ₂' := by
      intro γ₁ γ₂ γ₁' γ₂' h
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      congr 1; exact Subtype.ext h
    -- High points `W ⊆ remSet P` of `d_i = 0` returns!
    let W : Finset V := (remSet P).filter fun w =>
      ∃ γ : Route P, γ.startIdx = γ.endIdx ∧ pathExcess P γ.startIdx = 0 ∧ isHighPointAt P γ w
    have hch_W : ∀ w : {v : V // v ∈ remSet P},
        ∃ γ : Route P, w.1 ∈ W → γ.startIdx = γ.endIdx ∧ pathExcess P γ.startIdx = 0 ∧ isHighPointAt P γ w.1 := by
      intro w
      by_cases hw : w.1 ∈ W
      · obtain ⟨γ, h1, h2, h3⟩ := (Finset.mem_filter.mp hw).2
        exact ⟨γ, fun _ => ⟨h1, h2, h3⟩⟩
      · -- Dummy route (exists from `w` via prefix + suffix, or we just return `0` in `genQ` directly!)
        obtain ⟨i, x, π, hπlen, hπH⟩ := exists_prefix_in_H P hk hgeo hdeg w.2
        obtain ⟨j, y, σ, hσlen, hσH⟩ := exists_suffix_in_H P hk hgeo hdeg w.2
        exact ⟨⟨i, x, j, y, π.append σ, by rw [Walk.length_append]; omega,
          fun h1 => by rw [Walk.length_append] at h1; omega,
          fun z hz => by
            rw [Walk.internalVerts_append π σ hπlen hσlen] at hz
            rcases List.mem_append.mp hz with h1 | h2
            · exact hπH z h1
            · rcases List.mem_cons.mp h2 with rfl | h3
              · exact w.2
              · exact hσH z h3⟩, fun h => absurd h hw⟩
    choose retW hretW using hch_W
    -- Low-point witnesses on `remSet P \ W`!
    have hch_L : ∀ w : {v : V // v ∈ remSet P},
        ∃ q : S ⧸ U', ∀ γ : Route P, w.1 ∉ W → isLowPointAt P γ w.1 → mkQ γ = q := by
      intro w
      by_cases hex : ∃ γ : Route P, isLowPointAt P γ w.1
      · rcases hex with ⟨γ₀, hγ₀⟩
        refine ⟨mkQ γ₀, fun γ _ hγ => ?_⟩
        -- By (P1) and (P2) + `unique_prefix_in_H` / `unique_suffix_in_H`, `γ` and `γ₀` have identical support!
        obtain ⟨p₁, s₁, hp₁, hs₁, happ₁, hL₁, hR₁⟩ := hγ
        obtain ⟨p₀, s₀, hp₀, hs₀, happ₀, hL₀, hR₀⟩ := hγ₀
        have hp₁H : ∀ z ∈ p₁.internalVerts, z ∈ remSet P := fun z hz =>
          γ.internals_in_H z (by rw [← happ₁, Walk.internalVerts_append p₁ s₁ hp₁ hs₁]; exact List.mem_append_left _ hz)
        have hs₁H : ∀ z ∈ s₁.internalVerts, z ∈ remSet P := fun z hz =>
          γ.internals_in_H z (by
            rw [← happ₁, Walk.internalVerts_append p₁ s₁ hp₁ hs₁]
            exact List.mem_append_right _ (List.mem_cons_of_mem _ hz))
        have hp₀H : ∀ z ∈ p₀.internalVerts, z ∈ remSet P := fun z hz =>
          γ₀.internals_in_H z (by rw [← happ₀, Walk.internalVerts_append p₀ s₀ hp₀ hs₀]; exact List.mem_append_left _ hz)
        have hs₀H : ∀ z ∈ s₀.internalVerts, z ∈ remSet P := fun z hz =>
          γ₀.internals_in_H z (by
            rw [← happ₀, Walk.internalVerts_append p₀ s₀ hp₀ hs₀]
            exact List.mem_append_right _ (List.mem_cons_of_mem _ hz))
        -- (P1) forces `γ.startIdx = γ₀.startIdx`!
        let wA₁ := ((P.packing.isChain γ.startIdx).walk ⟨0, P.packing.pos _⟩ γ.startPos (Nat.zero_le _)).append p₁
        let wA₀ := ((P.packing.isChain γ₀.startIdx).walk ⟨0, P.packing.pos _⟩ γ₀.startPos (Nat.zero_le _)).append p₀
        have hA_eq := D.hP1 _ (P.packing.start_mem γ.startIdx) _ (P.packing.start_mem γ₀.startIdx) w.1
          ⟨wA₁, by dsimp [wA₁]; rw [Walk.length_append, IsChain.walk_length]; dsimp; omega⟩
          ⟨wA₀, by dsimp [wA₀]; rw [Walk.length_append, IsChain.walk_length]; dsimp; omega⟩
        have hi_eq : γ.startIdx = γ₀.startIdx := by
          by_contra hne; exact P.packing.disjoint_inter _ _ hne _ _ hA_eq
        -- (P2) forces `γ.endIdx = γ₀.endIdx`!
        let wB₁ := s₁.append ((P.packing.isChain γ.endIdx).walk γ.endPos
          ⟨P.packing.len γ.endIdx - 1, Nat.sub_lt (P.packing.pos _) Nat.one_pos⟩ (by have := γ.endPos.isLt; dsimp; omega))
        let wB₀ := s₀.append ((P.packing.isChain γ₀.endIdx).walk γ₀.endPos
          ⟨P.packing.len γ₀.endIdx - 1, Nat.sub_lt (P.packing.pos _) Nat.one_pos⟩ (by have := γ₀.endPos.isLt; dsimp; omega))
        have hB_eq := D.hP2 _ (P.packing.end_mem γ.endIdx) _ (P.packing.end_mem γ₀.endIdx) w.1
          ⟨wB₁, by dsimp [wB₁, lastPos] at hR₁ ⊢; rw [Walk.length_append, IsChain.walk_length]; dsimp; omega⟩
          ⟨wB₀, by dsimp [wB₀, lastPos] at hR₀ ⊢; rw [Walk.length_append, IsChain.walk_length]; dsimp; omega⟩
        have hj_eq : γ.endIdx = γ₀.endIdx := by
          by_contra hne; exact P.packing.disjoint_inter _ _ hne _ _ hB_eq
        -- Now `unique_prefix_in_H` and `unique_suffix_in_H` force `p₁.support = p₀.support` and `s₁.support = s₀.support`!
        let x₀' : Fin (P.packing.len γ.startIdx) := ⟨γ₀.startPos.val, by rw [hi_eq]; exact γ₀.startPos.isLt⟩
        let y₀' : Fin (P.packing.len γ.endIdx) := ⟨γ₀.endPos.val, by rw [hj_eq]; exact γ₀.endPos.isLt⟩
        have hx₀_eq : P.packing.vert γ₀.startIdx γ₀.startPos = P.packing.vert γ.startIdx x₀' :=
          vert_congr P.packing hi_eq.symm γ₀.startPos x₀' rfl
        have hy₀_eq : P.packing.vert γ₀.endIdx γ₀.endPos = P.packing.vert γ.endIdx y₀' :=
          vert_congr P.packing hj_eq.symm γ₀.endPos y₀' rfl
        have hp_eq := (unique_prefix_in_H P hk hgeo hdeg w.2 γ.startIdx p₁ (Walk.castStart hx₀_eq p₀)
          hp₁ (by rw [Walk.length_castStart]; exact hp₀) hp₁H (by simpa [Walk.internalVerts_castStart] using hp₀H)).2
        have hs_eq := (unique_suffix_in_H P hk hgeo hdeg w.2 γ.endIdx s₁ (Walk.castEnd hy₀_eq s₀)
          hs₁ (by rw [Walk.length_castEnd]; exact hs₀) hs₁H (by simpa [Walk.internalVerts_castEnd] using hs₀H)).2
        rw [Walk.support_castStart] at hp_eq
        rw [Walk.support_castEnd] at hs_eq
        have hsupp_eq : γ.walk.support = γ₀.walk.support := by
          rw [← happ₁, ← happ₀, walk_support_append, walk_support_append, hp_eq, hs_eq]
        have hvec_eq : routeVec P γ = routeVec P γ₀ := by
          ext e; dsimp [routeVec]; rw [walk_arcs_eq_of_support_eq γ.walk γ₀.walk hsupp_eq]
        dsimp [mkQ]; congr 1; exact Subtype.ext hvec_eq
      · refine ⟨0, fun γ _ hγ => absurd ⟨γ, hγ⟩ hex⟩
    choose lowQ hlowQ using hch_L
    let genQ : {v : V // v ∈ remSet P} → S ⧸ U' :=
      fun w => if w.1 ∈ W then mkQ (retW w) else lowQ w
    let T : Submodule ℝ (S ⧸ U') := Submodule.span ℝ (Set.range genQ)
    -- Subclaim A: Every `d_i = 0` return lies in `T`!
    have hzero_ret_mem : ∀ γ : Route P, γ.startIdx = γ.endIdx → pathExcess P γ.startIdx = 0 → mkQ γ ∈ T := by
      intro γ hret hd0
      obtain ⟨w, p₁, s₁, hwH, hp₁, hs₁, happ₁, hL₁, hR₁⟩ := γ.return_zero_has_high_point P hk hgeo hret hd0
      have hwW : w ∈ W := Finset.mem_filter.mpr ⟨hwH, γ, hret, hd0, p₁, s₁, hp₁, hs₁, happ₁, hL₁, hR₁⟩
      let wSub : {v : V // v ∈ remSet P} := ⟨w, hwH⟩
      have hgen_mem : mkQ (retW wSub) ∈ T := by
        have : mkQ (retW wSub) = genQ wSub := by simp [genQ, hwW, wSub]
        rw [this]; exact Submodule.subset_span ⟨wSub, rfl⟩
      obtain ⟨hret2, hd02, p₂, s₂, hp₂, hs₂, happ₂, hL₂, hR₂⟩ := hretW wSub hwW
      by_cases hsame : γ.startIdx = (retW wSub).startIdx
      · have huniq := unique_return_route P hk hgeo hdeg γ (retW wSub) hret hret2 hsame
        have hvec : routeVec P γ = routeVec P (retW wSub) := by
          ext e; dsimp [routeVec]; rw [walk_arcs_eq_of_support_eq γ.walk (retW wSub).walk huniq.2.2]
        have hmk : mkQ γ = mkQ (retW wSub) := by dsimp [mkQ]; congr 1; exact Subtype.ext hvec
        rwa [hmk]
      · -- Suffix exchange produces two low-free cross-path routes!
        obtain ⟨γ₁', γ₂', hi₁, hx₁, hj₁, hy₁, hlen₁, hi₂, hx₂, hj₂, hy₂, hlen₂, hsum⟩ :=
          suffix_exchange P hwH p₁ s₁ hp₁ hs₁ happ₁ p₂ s₂ hp₂ hs₂ happ₂
        have hne1 : γ₁'.startIdx ≠ γ₁'.endIdx := by rw [hi₁, hj₁, ← hret2]; exact hsame
        have hne2 : γ₂'.startIdx ≠ γ₂'.endIdx := by rw [hi₂, hj₂, ← hret]; exact Ne.symm hsame
        have hlf1 : γ₁'.isLowFree P := by
          have hlen_j1 : P.packing.len γ₁'.endIdx = P.packing.len (retW wSub).endIdx := congrArg P.packing.len hj₁
          dsimp [Route.isLowFree, Route.lowCount, lastPos] at hR₂ ⊢; omega
        have hlf2 : γ₂'.isLowFree P := by
          have hlen_j2 : P.packing.len γ₂'.endIdx = P.packing.len γ.endIdx := congrArg P.packing.len hj₂
          dsimp [Route.isLowFree, Route.lowCount, lastPos] at hR₁ ⊢; omega
        have h1z : mkQ γ₁' = 0 := hmkQ_zero_of_U γ₁' (Submodule.subset_span ⟨γ₁', Or.inl ⟨hne1, hlf1⟩, rfl⟩)
        have h2z : mkQ γ₂' = 0 := hmkQ_zero_of_U γ₂' (Submodule.subset_span ⟨γ₂', Or.inl ⟨hne2, hlf2⟩, rfl⟩)
        have hadd := hmkQ_add γ (retW wSub) γ₁' γ₂' hsum
        rw [h1z, h2z, add_zero] at hadd
        have hneg : mkQ γ = - mkQ (retW wSub) := eq_neg_of_add_eq_zero_left hadd
        rw [hneg]; exact T.neg_mem hgen_mem
    -- Subclaim B: Strong induction on `m = γ.lowCount P` shows `mkQ γ ∈ T` for EVERY route `γ`!
    have hall_mem : ∀ (m : ℕ) (γ : Route P), γ.lowCount P = m → mkQ γ ∈ T := by
      intro m
      induction m using Nat.strong_induction_on with
      | h m ih =>
          intro γ hcnt
          by_cases hm0 : m = 0
          · have hlf : γ.isLowFree P := by dsimp [Route.isLowFree]; omega
            by_cases hret : γ.startIdx = γ.endIdx
            · by_cases hd0 : pathExcess P γ.startIdx = 0
              · exact hzero_ret_mem γ hret hd0
              · rw [hmkQ_zero_of_U γ (Submodule.subset_span ⟨γ, Or.inr ⟨hret, by omega⟩, rfl⟩)]
                exact T.zero_mem
            · rw [hmkQ_zero_of_U γ (Submodule.subset_span ⟨γ, Or.inl ⟨hret, hlf⟩, rfl⟩)]
              exact T.zero_mem
          · -- `m ≥ 1`: construct an explicit low point `w ∈ remSet P` at step `a := k - 1 - γ.startPos.val`!
            obtain ⟨_, hx_ge, _, hy_le⟩ := γ.pos_bounds P hk hgeo
            have hS_lt : γ.startPos.val + γ.walk.length + (lastPos P γ.endIdx - γ.endPos.val) < 2 * k - 1 := by
              dsimp [Route.lowCount] at hcnt; omega
            have hlen_j := P.len_ge_k γ.endIdx
            have hy_lt_j := γ.endPos.isLt
            have hx_lt_k : γ.startPos.val + 1 ≤ k - 1 := by
              dsimp [lastPos, pathExcess] at hS_lt hy_le; omega
            let a := k - 1 - γ.startPos.val
            have ha_pos : 1 ≤ a := by dsimp [a]; omega
            have ha_lt : a < γ.walk.length := by dsimp [a]; omega
            obtain ⟨w, p₁, s₁, hp₁len, happ₁⟩ := Walk.split_at γ.walk a (by omega)
            have hs₁len : s₁.length = γ.walk.length - a := by
              have := congrArg Walk.length happ₁; rw [Walk.length_append] at this; omega
            have hw_int : w ∈ γ.walk.internalVerts := by
              rw [← happ₁, Walk.internalVerts_append p₁ s₁ (by omega) (by omega)]
              exact List.mem_append_right _ (List.mem_cons_self ..)
            have hwH : w ∈ remSet P := γ.internals_in_H w hw_int
            have hL₁ : γ.startPos.val + p₁.length ≤ k - 1 := by dsimp [a] at hp₁len; omega
            have hR₁ : s₁.length + (lastPos P γ.endIdx - γ.endPos.val) ≤ k - 1 := by
              dsimp [a] at hs₁len; omega
            let wSub : {v : V // v ∈ remSet P} := ⟨w, hwH⟩
            by_cases hwW : w ∈ W
            · -- Suffix exchange with `retW wSub` strictly reduces `lowCount` on both new routes!
              obtain ⟨hret2, hd02, p₂, s₂, hp₂, hs₂, happ₂, hL₂, hR₂⟩ := hretW wSub hwW
              obtain ⟨γ₁', γ₂', hi₁, hx₁, hj₁, hy₁, hlen₁, hi₂, hx₂, hj₂, hy₂, hlen₂, hsum⟩ :=
                suffix_exchange P hwH p₁ s₁ (by omega) (by omega) happ₁ p₂ s₂ hp₂ hs₂ happ₂
              have hlt1 : γ₁'.lowCount P < m := by
                have hlen_j1 : P.packing.len γ₁'.endIdx = P.packing.len (retW wSub).endIdx := congrArg P.packing.len hj₁
                dsimp [Route.lowCount, lastPos] at hcnt hR₂ ⊢; omega
              have hlt2 : γ₂'.lowCount P < m := by
                have hlen_j2 : P.packing.len γ₂'.endIdx = P.packing.len γ.endIdx := congrArg P.packing.len hj₂
                dsimp [Route.lowCount, lastPos] at hcnt hR₁ ⊢; omega
              have h1mem := ih (γ₁'.lowCount P) hlt1 γ₁' rfl
              have h2mem := ih (γ₂'.lowCount P) hlt2 γ₂' rfl
              have hret_mem : mkQ (retW wSub) ∈ T := by
                have : mkQ (retW wSub) = genQ wSub := by simp [genQ, hwW, wSub]
                rw [this]; exact Submodule.subset_span ⟨wSub, rfl⟩
              have hadd := hmkQ_add γ (retW wSub) γ₁' γ₂' hsum
              have heq : mkQ γ = mkQ γ₁' + mkQ γ₂' - mkQ (retW wSub) := by
                rw [← hadd]; abel
              rw [heq]
              exact T.sub_mem (T.add_mem h1mem h2mem) hret_mem
            · -- `w ∉ W`: `mkQ γ = lowQ wSub = genQ wSub ∈ T`!
              have hlow : isLowPointAt P γ w := ⟨p₁, s₁, by omega, by omega, happ₁, hL₁, hR₁⟩
              have heq := hlowQ wSub γ hwW hlow
              have hgen : lowQ wSub = genQ wSub := by simp [genQ, hwW, wSub]
              rw [heq, hgen]; exact Submodule.subset_span ⟨wSub, rfl⟩
    -- Therefore `T = ⊤`!
    have hT_top : T = ⊤ := by
      rw [eq_top_iff]
      intro q _
      obtain ⟨⟨v, hvS⟩, rfl⟩ := Submodule.Quotient.mk_surjective U' q
      have hv_ind : ∀ x (hx : x ∈ S), Submodule.Quotient.mk (p := U') ⟨x, hx⟩ ∈ T := by
        intro x hx
        refine Submodule.span_induction (p := fun y hy => Submodule.Quotient.mk (p := U') ⟨y, hy⟩ ∈ T)
          ?_ ?_ ?_ ?_ hx
        · rintro _ ⟨γ, rfl⟩; exact hall_mem (γ.lowCount P) γ rfl
        · exact T.zero_mem
        · intro a b ha hb iha ihb
          exact T.add_mem iha ihb
        · intro c a ha iha
          exact T.smul_mem c iha
      exact hv_ind v hvS
    calc Module.finrank ℝ (S ⧸ U')
        = Module.finrank ℝ (⊤ : Submodule ℝ (S ⧸ U')) := (finrank_top ℝ (S ⧸ U')).symm
      _ = Module.finrank ℝ T := by rw [hT_top]
      _ ≤ Fintype.card {v : V // v ∈ remSet P} := finrank_span_range_le genQ
      _ = (remSet P).card := Fintype.card_coe _
  -- Combine `e ≤ finrank S + h` with `finrank S = finrank U' + finrank (S ⧸ U')`!
  have hS_split : Module.finrank ℝ (S ⧸ U') + Module.finrank ℝ U' = Module.finrank ℝ S :=
    Submodule.finrank_quotient_add_finrank U'
  have he_le := card_nonchainArc_le_finrank_add_remSet P hk hgeo hdeg
  have hnc_card : (Finset.univ.filter fun e : V × V => isNonchainArc P e.1 e.2).card =
      Fintype.card (NonchainArc P) := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr {
      toFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
      invFun := fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
    }
  have hedge_decomp := edgeCount_eq_chain_add_nonchain P (by omega)
  have hbound1 : G.edgeCount ≤ r * (k - 1) + totalExcess P +
      (lowFreeCrossPairs P).card + (posReturnPaths P).card + 2 * (remSet P).card := by
    dsimp only [r, S] at hS_split hfinrank_U' hfinrank_quot ⊢; omega
  have hbound2 : (lowFreeCrossPairs P).card ≤ r * (r - 1) := by
    have hsub : lowFreeCrossPairs P ⊆ (Finset.univ : Finset (Fin r × Fin r)).filter fun ij => ij.1 ≠ ij.2 :=
      fun ij hij => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hij).2.1⟩
    have hoff : ((Finset.univ : Finset (Fin r × Fin r)).filter fun ij => ij.1 ≠ ij.2).card = r * (r - 1) := by
      have hdiag : ((Finset.univ : Finset (Fin r × Fin r)).filter fun ij => ij.1 = ij.2).card = r := by
        conv_rhs => rw [← Fintype.card_fin r, ← Finset.card_univ]
        refine Finset.card_bij (fun ij _ => ij.1) (fun _ _ => Finset.mem_univ _)
          (fun a ha b hb h => by simp at ha hb; exact Prod.ext h (ha.symm.trans (h.trans hb)))
          (fun i _ => ⟨(i, i), by simp, rfl⟩)
      have hunion : ((Finset.univ : Finset (Fin r × Fin r)).filter fun ij => ij.1 = ij.2) ∪
          ((Finset.univ : Finset (Fin r × Fin r)).filter fun ij => ij.1 ≠ ij.2) = Finset.univ := by
        ext ij; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      have hdisj : Disjoint ((Finset.univ : Finset (Fin r × Fin r)).filter fun ij => ij.1 = ij.2)
          ((Finset.univ : Finset (Fin r × Fin r)).filter fun ij => ij.1 ≠ ij.2) :=
        Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hsum := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, hdiag] at hsum
      have hmul : r * (r - 1) + r = r * r := by
        by_cases hr0 : r = 0
        · simp [hr0]
        · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0; zify [hr1]; ring
      omega
    exact le_trans (Finset.card_le_card hsub) (le_of_eq hoff)
  have hbound3 : (posReturnPaths P).card ≤ (Finset.univ.filter fun i : Fin r => 0 < pathExcess P i).card :=
    Finset.card_le_card fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1⟩
  have hbound4 : (Finset.univ.filter fun i : Fin r => 0 < pathExcess P i).card ≤ totalExcess P := by
    calc (Finset.univ.filter fun i : Fin r => 0 < pathExcess P i).card
        = ∑ _i ∈ Finset.univ.filter (fun i : Fin r => 0 < pathExcess P i), 1 := by simp
      _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin r => 0 < pathExcess P i), pathExcess P i :=
          Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
      _ ≤ ∑ i : Fin r, pathExcess P i := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hbound5 : G.edgeCount ≤ targetSize (Fintype.card V) k := by
    have hmod := totalExcess_add_remSet_card P (by omega)
    have htarget : targetSize (Fintype.card V) k = r ^ 2 + (k - 2) * r + 2 * (Fintype.card V % k) := rfl
    have hmul : r * (k - 1) + r * (r - 1) = r ^ 2 + (k - 2) * r := by
      by_cases hr0 : r = 0
      · simp [hr0]
      · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
        have hk1 : 1 ≤ k := by omega
        zify [hk, hk1, hr1]; ring
    omega
  exact ⟨hbound1, hbound2, hbound3, hbound4, hbound5⟩

end RouteSpaceAnalysis

/-! ### Exported Extremal Packing Data (`(E1)–(E2)`) for Step 4.5 and Section 5 -/

/-- Full extremal packing data at equality `G.edgeCount = targetSize n k`, exporting
    `CleanEndpointData`, `MinPathPacking`, `(E1)` (`d_i ≤ 1`), and `(E2)` (forced low-free
    cross-path routes and forced `d_i = 1` returns) for Step 4.5 and `Classify.lean`. -/
structure ExtremalPackingData [Fintype V] [DecidableEq V] (G : Digraph V) (k : ℕ) where
  endpoints : CleanEndpointData G k
  packing : MinPathPacking G k endpoints
  excess_le_one : ∀ i : Fin (Fintype.card V / k), pathExcess packing i ≤ 1
  forced_cross : ∀ i j : Fin (Fintype.card V / k), i ≠ j →
    ∃ γ : Route packing, γ.startIdx = i ∧ γ.endIdx = j ∧ γ.isLowFree packing
  forced_return : ∀ i : Fin (Fintype.card V / k), pathExcess packing i = 1 →
    ∃ γ : Route packing, γ.startIdx = i ∧ γ.endIdx = i

/-- Extract `ExtremalPackingData G k` whenever `G` achieves `G.edgeCount = targetSize n k`. -/
theorem extract_extremal_packing_data [Fintype V] [DecidableEq V] {G : Digraph V} {k : ℕ}
    (hk : 2 ≤ k) (hn : thresholdN k ≤ Fintype.card V)
    (hgeo : G.IsKGeodetic k) (hdeg : G.NoSourceNoSink)
    (hedge : G.edgeCount = targetSize (Fintype.card V) k) :
    Nonempty (ExtremalPackingData G k) := by
  classical
  obtain ⟨D⟩ := extract_clean_chains_and_endpoints hk hn hgeo hdeg (le_of_eq hedge.symm)
  obtain ⟨P⟩ := exists_min_path_packing hk hgeo hdeg D
  obtain ⟨hb1, hb2, hb3, hb4, _⟩ := route_space_sharp_bound P hk hgeo hdeg
  let r := Fintype.card V / k
  have hmod := totalExcess_add_remSet_card P (by omega)
  have htarget : targetSize (Fintype.card V) k = r ^ 2 + (k - 2) * r + 2 * (Fintype.card V % k) := rfl
  have hmul : r * (k - 1) + r * (r - 1) = r ^ 2 + (k - 2) * r := by
    by_cases hr0 : r = 0
    · simp [hr0]
    · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
      have hk1 : 1 ≤ k := by omega
      zify [hk, hk1, hr1]; ring
  -- All four bounds hold with equality!
  have heq_cross : (lowFreeCrossPairs P).card = r * (r - 1) := by dsimp [r] at htarget hmul ⊢; omega
  have heq_ret : (posReturnPaths P).card = (Finset.univ.filter fun i : Fin r => 0 < pathExcess P i).card := by
    dsimp [r] at htarget hmul ⊢; omega
  have heq_pos : (Finset.univ.filter fun i : Fin r => 0 < pathExcess P i).card = totalExcess P := by
    dsimp [r] at htarget hmul ⊢; omega
  -- (E1): Every `d_i ≤ 1`!
  have hd_le_one : ∀ i : Fin r, pathExcess P i ≤ 1 := by
    intro i
    by_contra hgt; push Not at hgt
    have hlt : (Finset.univ.filter fun j : Fin r => 0 < pathExcess P j).card < totalExcess P := by
      calc (Finset.univ.filter fun j : Fin r => 0 < pathExcess P j).card
          = ∑ _j ∈ Finset.univ.filter (fun j : Fin r => 0 < pathExcess P j), 1 := by simp
        _ < ∑ j ∈ Finset.univ.filter (fun j : Fin r => 0 < pathExcess P j), pathExcess P j :=
            Finset.sum_lt_sum (fun j hj => (Finset.mem_filter.mp hj).2)
              ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, by omega⟩
        _ ≤ ∑ j : Fin r, pathExcess P j := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    omega
  -- (E2a): Every off-diagonal `(i, j)` lies in `lowFreeCrossPairs P`!
  have hforced_cross : ∀ i j : Fin r, i ≠ j →
      ∃ γ : Route P, γ.startIdx = i ∧ γ.endIdx = j ∧ γ.isLowFree P := by
    have hsub : lowFreeCrossPairs P ⊆ (Finset.univ : Finset (Fin r × Fin r)).filter fun ij => ij.1 ≠ ij.2 :=
      fun ij hij => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hij).2.1⟩
    have hoff : ((Finset.univ : Finset (Fin r × Fin r)).filter fun ij => ij.1 ≠ ij.2).card = r * (r - 1) := by
      have hdiag : ((Finset.univ : Finset (Fin r × Fin r)).filter fun ij => ij.1 = ij.2).card = r := by
        conv_rhs => rw [← Fintype.card_fin r, ← Finset.card_univ]
        refine Finset.card_bij (fun ij _ => ij.1) (fun _ _ => Finset.mem_univ _)
          (fun a ha b hb h => by simp at ha hb; exact Prod.ext h (ha.symm.trans (h.trans hb)))
          (fun i _ => ⟨(i, i), by simp, rfl⟩)
      have hunion : ((Finset.univ : Finset (Fin r × Fin r)).filter fun ij => ij.1 = ij.2) ∪
          ((Finset.univ : Finset (Fin r × Fin r)).filter fun ij => ij.1 ≠ ij.2) = Finset.univ := by
        ext ij; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      have hdisj : Disjoint ((Finset.univ : Finset (Fin r × Fin r)).filter fun ij => ij.1 = ij.2)
          ((Finset.univ : Finset (Fin r × Fin r)).filter fun ij => ij.1 ≠ ij.2) :=
        Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hsum := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, hdiag] at hsum
      have hmul' : r * (r - 1) + r = r * r := by
        by_cases hr0 : r = 0
        · simp [hr0]
        · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0; zify [hr1]; ring
      omega
    have heq_set : lowFreeCrossPairs P = (Finset.univ : Finset (Fin r × Fin r)).filter fun ij => ij.1 ≠ ij.2 :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    intro i j hne
    have hmem : (i, j) ∈ lowFreeCrossPairs P := by
      rw [heq_set]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    exact (Finset.mem_filter.mp hmem).2.2
  -- (E2b): Every `i` with `d_i = 1` lies in `posReturnPaths P`!
  have hforced_ret : ∀ i : Fin r, pathExcess P i = 1 →
      ∃ γ : Route P, γ.startIdx = i ∧ γ.endIdx = i := by
    have hsub : posReturnPaths P ⊆ Finset.univ.filter fun i : Fin r => 0 < pathExcess P i :=
      fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1⟩
    have heq_set : posReturnPaths P = Finset.univ.filter fun i : Fin r => 0 < pathExcess P i :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    intro i hd1
    have hmem : i ∈ posReturnPaths P := by
      rw [heq_set]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    exact (Finset.mem_filter.mp hmem).2.2
  exact ⟨⟨D, P, hd_le_one, hforced_cross, hforced_ret⟩⟩

/-! ### Proof of Theorem 1(2) (`C2`: `extremal_size_exact`) -/

theorem extremal_size_exact {k n : ℕ} (hk : 2 ≤ k) (hn : thresholdN k ≤ n) :
    (∀ {V : Type} [Fintype V] (G : Digraph V),
      Fintype.card V = n → G.IsKGeodetic k → G.NoSourceNoSink →
      G.edgeCount ≤ targetSize n k) ∧
    (∃ G : Digraph (Fin n),
      G.IsKGeodetic k ∧ G.StronglyConnected ∧ G.edgeCount = targetSize n k) := by
  refine ⟨?_, ?_⟩
  · intro V _ G hcard hgeo hdeg
    classical
    subst hcard
    by_cases hm : targetSize (Fintype.card V) k ≤ G.edgeCount
    · obtain ⟨D⟩ := extract_clean_chains_and_endpoints hk hn hgeo hdeg hm
      obtain ⟨P⟩ := exists_min_path_packing hk hgeo hdeg D
      exact (route_space_sharp_bound P hk hgeo hdeg).2.2.2.2
    · omega
  · have hk2 : k ^ 2 ≤ n := by
      have hpow : k ^ 2 ≤ k ^ 23 := Nat.pow_le_pow_right (by omega) (by omega)
      have hN : thresholdN k = 100000 * k ^ 23 := rfl
      omega
    exact lower_bound_attained hk hk2

/-! ### Step 4.5: Automatic Strong Connectivity & `k ∣ n` Uniqueness (`C3`) -/

/-- Helper for Step 4.5: given `E : ExtremalPackingData G k`, every vertex of `G` reaches the
    clean chain `P_c0` (`c0` corresponding to `D.Q 0`). -/
private lemma all_reach_first_clean_chain [Fintype V] [DecidableEq V] {G : Digraph V} {k : ℕ}
    (hk : 2 ≤ k) (hgeo : G.IsKGeodetic k) (hdeg : G.NoSourceNoSink)
    (E : ExtremalPackingData G k) :
    let P := E.packing
    let c0 := (P.clean_absorbed ⟨0, by have := E.endpoints.hp2; omega⟩).choose
    ∀ u : V, Nonempty (G.Walk u (P.packing.vert c0 ⟨0, P.packing.pos c0⟩)) := by
  intro P c0
  -- First, any two clean chains reach each other (and every clean chain has `len = k`, leaving only from `k-1` and entering only at `0`).
  have hclean_entry : ∀ (idx : Fin E.endpoints.p),
      let i := (P.clean_absorbed idx).choose
      ∀ (x : Fin (P.packing.len i)) (z : V), G.adj z (P.packing.vert i x) →
        z ∉ pathVertSet P i → x.val = 0 := by
    intro idx i x z hadj hnot
    obtain ⟨hlen, hvert⟩ := (P.clean_absorbed idx).choose_spec
    have hxlt : x.val < k := by have := x.isLt; dsimp [i] at this; omega
    have hveq : P.packing.vert i x = E.endpoints.Q idx ⟨x.val, hxlt⟩ := by
      simpa using hvert ⟨x.val, hxlt⟩
    by_contra hx0
    have hdeg1 : G.inDeg (E.endpoints.Q idx ⟨x.val, hxlt⟩) = 1 :=
      (E.endpoints.hQ_clean idx).2.2 ⟨x.val, hxlt⟩ (by dsimp; omega)
    have hadj_prev : G.adj (E.endpoints.Q idx ⟨x.val - 1, by omega⟩) (E.endpoints.Q idx ⟨x.val, hxlt⟩) := by
      have hstep := (E.endpoints.hQ_clean idx).1 ⟨x.val - 1, by omega⟩ (by dsimp; omega)
      have hfin : (⟨(⟨x.val - 1, by omega⟩ : Fin k).val + 1, by dsimp; omega⟩ : Fin k) = ⟨x.val, hxlt⟩ :=
        Fin.ext (by dsimp; omega)
      rwa [hfin] at hstep
    rw [hveq] at hadj
    have hz_eq := Finset.card_le_one.mp (le_of_eq hdeg1) z ((mem_inN G _ _).mpr hadj) _ ((mem_inN G _ _).mpr hadj_prev)
    rw [hz_eq] at hnot
    have hprev_eq := hvert ⟨x.val - 1, by omega⟩
    exact hnot (Finset.mem_image.mpr ⟨⟨x.val - 1, by omega⟩, Finset.mem_univ _, hprev_eq⟩)
  -- For any route `γ` ending on a clean chain `i_c` (with `γ.startIdx ≠ i_c`), `γ.endPos.val = 0`!
  have hroute_to_clean : ∀ (idx : Fin E.endpoints.p) (γ : Route P),
      let ic := (P.clean_absorbed idx).choose
      γ.endIdx = ic → γ.endPos.val = 0 := by
    intro idx γ ic hend
    by_cases h1 : γ.walk.length = 1
    · have hadj : G.adj (P.packing.vert γ.startIdx γ.startPos) (P.packing.vert γ.endIdx γ.endPos) :=
        walk_adj_of_length_one γ.walk h1
      have hnc := γ.single_nonchain h1
      obtain ⟨hlen, hvert⟩ := (P.clean_absorbed idx).choose_spec
      have hlen_end : P.packing.len γ.endIdx = k := (congrArg P.packing.len hend).trans hlen
      have hylt : γ.endPos.val < k := by have := γ.endPos.isLt; omega
      by_contra hy0
      have hy_fin : P.packing.vert γ.endIdx γ.endPos = E.endpoints.Q idx ⟨γ.endPos.val, hylt⟩ := by
        have h1' : P.packing.vert γ.endIdx γ.endPos = P.packing.vert ic ⟨γ.endPos.val, by dsimp [ic]; omega⟩ :=
          vert_congr P.packing hend γ.endPos ⟨γ.endPos.val, by dsimp [ic]; omega⟩ rfl
        exact h1'.trans (hvert ⟨γ.endPos.val, hylt⟩)
      have hdeg1 : G.inDeg (E.endpoints.Q idx ⟨γ.endPos.val, hylt⟩) = 1 :=
        (E.endpoints.hQ_clean idx).2.2 ⟨γ.endPos.val, hylt⟩ (by dsimp; omega)
      have hadj_prev : G.adj (E.endpoints.Q idx ⟨γ.endPos.val - 1, by omega⟩) (E.endpoints.Q idx ⟨γ.endPos.val, hylt⟩) := by
        have hstep := (E.endpoints.hQ_clean idx).1 ⟨γ.endPos.val - 1, by omega⟩ (by dsimp; omega)
        have hfin : (⟨(⟨γ.endPos.val - 1, by omega⟩ : Fin k).val + 1, by dsimp; omega⟩ : Fin k) = ⟨γ.endPos.val, hylt⟩ :=
          Fin.ext (by dsimp; omega)
        rwa [hfin] at hstep
      have hstart_eq : P.packing.vert γ.startIdx γ.startPos = E.endpoints.Q idx ⟨γ.endPos.val - 1, by omega⟩ :=
        Finset.card_le_one.mp (le_of_eq hdeg1) _ ((mem_inN G _ _).mpr (hy_fin ▸ hadj)) _ ((mem_inN G _ _).mpr hadj_prev)
      have hch : isChainArc P (P.packing.vert γ.startIdx γ.startPos) (P.packing.vert γ.endIdx γ.endPos) := by
        refine ⟨ic, ⟨γ.endPos.val - 1, by dsimp [ic]; omega⟩, by dsimp [ic]; omega,
          hstart_eq.trans (hvert ⟨γ.endPos.val - 1, by omega⟩).symm, ?_⟩
        rw [hy_fin, ← hvert ⟨γ.endPos.val, hylt⟩]
        congr 1; exact Fin.ext (by dsimp; omega)
      exact hnc.2 hch
    · -- `γ.walk.length ≥ 2`: last internal vertex `w_last ∈ remSet P`, hence `w_last ∉ pathVertSet P ic`!
      obtain ⟨w_last, q, hlast', hqeq, hqlen⟩ := Walk.split_last γ.walk γ.pos_len
      have hw_mem : w_last ∈ γ.walk.internalVerts := by
        rw [hqeq, Walk.internalVerts_append q (.single hlast') (by omega) (by simp)]
        exact List.mem_append_right _ (List.mem_cons_self ..)
      have hwH : w_last ∈ remSet P := γ.internals_in_H w_last hw_mem
      have hw_not_P : w_last ∉ pathVertSet P ic := fun h => by
        obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp h
        exact vert_not_mem_remSet P ic c hwH
      have hylen : γ.endPos.val < P.packing.len ic := by
        have := congrArg P.packing.len hend; have := γ.endPos.isLt; omega
      have hcast : P.packing.vert γ.endIdx γ.endPos = P.packing.vert ic ⟨γ.endPos.val, hylen⟩ :=
        vert_congr P.packing hend γ.endPos ⟨γ.endPos.val, hylen⟩ rfl
      exact hclean_entry idx ⟨γ.endPos.val, hylen⟩ w_last (hcast ▸ hlast') hw_not_P
  -- Every vertex on any path `P_i` reaches `P_{c0}[0]`!
  have hpath_reaches : ∀ (i : Fin (Fintype.card V / k)) (x : Fin (P.packing.len i)),
      Nonempty (G.Walk (P.packing.vert i x) (P.packing.vert c0 ⟨0, P.packing.pos c0⟩)) := by
    intro i x
    -- First walk along `P_i` from `x` to `lastPos i`.
    let toEnd := (P.packing.isChain i).walk x ⟨P.packing.len i - 1, Nat.sub_lt (P.packing.pos i) Nat.one_pos⟩
      (by have := x.isLt; dsimp; omega)
    -- Sufficient to show `P_i[lastPos i]` reaches `P_{c0}[0]`.
    suffices hend_reach : Nonempty (G.Walk (P.packing.vert i ⟨P.packing.len i - 1, Nat.sub_lt (P.packing.pos i) Nat.one_pos⟩)
        (P.packing.vert c0 ⟨0, P.packing.pos c0⟩)) by
      obtain ⟨w⟩ := hend_reach; exact ⟨toEnd.append w⟩
    -- Notice: if `i ≠ c0`, we ALREADY have a forced low-free route `γ` from `P_i` to `P_{c0}`, which lands at `P_{c0}[0]`!
    -- Wait: `γ` leaves `P_i` at some `x' ≤ lastPos i`, NOT necessarily `lastPos i` — so use the Step 4.5 argument!
    -- Pick an out-arc from `P_i[lastPos i]` and extend through `H` to a route `R₁` landing at `(j, y)`!
    obtain ⟨v_next, hv_adj⟩ := hdeg.1 (P.packing.vert i ⟨P.packing.len i - 1, Nat.sub_lt (P.packing.pos i) Nat.one_pos⟩)
    have hR1 : ∃ γ₁ : Route P, γ₁.startIdx = i ∧ γ₁.startPos.val = P.packing.len i - 1 := by
      by_cases hvH : v_next ∈ remSet P
      · obtain ⟨j, y, σ, hσlen, hσH⟩ := exists_suffix_in_H P hk hgeo hdeg hvH
        refine ⟨⟨i, ⟨P.packing.len i - 1, Nat.sub_lt (P.packing.pos i) Nat.one_pos⟩, j, y,
          Walk.cons hv_adj σ, by simp [Walk.length],
          fun h1 => by simp [Walk.length] at h1; omega,
          fun z hz => by
            have : (.cons hv_adj σ : G.Walk _ _).internalVerts = v_next :: σ.internalVerts := by
              cases σ with
              | nil => simp [Walk.length] at hσlen
              | cons _ _ => rfl
            rw [this] at hz
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact hvH
            · exact hσH z hz'⟩, rfl, rfl⟩
      · obtain ⟨j, y, rfl⟩ := (mem_allPathVerts_iff P v_next).mp (by simpa [remSet] using hvH)
        have hnc : isNonchainArc P (P.packing.vert i ⟨P.packing.len i - 1, Nat.sub_lt (P.packing.pos i) Nat.one_pos⟩)
            (P.packing.vert j y) := by
          refine ⟨hv_adj, ?_⟩
          rintro ⟨i', x', hx', h1, _⟩
          have hii' : i = i' := by
            by_contra hne; exact P.packing.disjoint_inter i i' hne _ _ h1
          subst hii'
          have hx_eq := congrArg Fin.val (P.packing.nodup_intra i h1)
          dsimp at hx_eq; omega
        exact ⟨⟨i, ⟨P.packing.len i - 1, Nat.sub_lt (P.packing.pos i) Nat.one_pos⟩, j, y,
          .single hv_adj, by simp, fun _ => hnc,
          fun z hz => by simp at hz⟩, rfl, rfl⟩
    obtain ⟨R₁, hR1_s, hR1_x⟩ := hR1
    let j := R₁.endIdx
    let y := R₁.endPos
    -- Helper: any clean chain `c_idx` reaches `c0` (using forced route to `c0`, landing at `(c0, 0)`!).
    have hclean_to_c0 : ∀ idx : Fin E.endpoints.p,
        let ic := (P.clean_absorbed idx).choose
        ∀ pos : Fin (P.packing.len ic),
          Nonempty (G.Walk (P.packing.vert ic pos) (P.packing.vert c0 ⟨0, P.packing.pos c0⟩)) := by
      intro idx ic pos
      by_cases hic : ic = c0
      · let idx1 : Fin E.endpoints.p := ⟨1, by have := E.endpoints.hp2; omega⟩
        let c1 := (P.clean_absorbed idx1).choose
        have hc1_ne : c0 ≠ c1 := by
          intro heq
          have h0 := (P.clean_absorbed ⟨0, by have := E.endpoints.hp2; omega⟩).choose_spec.2 ⟨0, by omega⟩
          have h1 := (P.clean_absorbed idx1).choose_spec.2 ⟨0, by omega⟩
          have hveq : E.endpoints.Q ⟨0, by have := E.endpoints.hp2; omega⟩ ⟨0, by omega⟩ =
              E.endpoints.Q idx1 ⟨0, by omega⟩ := by
            rw [← h0, ← h1]
            exact vert_congr P.packing heq
              ⟨0, by have := (P.clean_absorbed ⟨0, by have := E.endpoints.hp2; omega⟩).choose_spec.1; dsimp [c0] at *; omega⟩
              ⟨0, by have := (P.clean_absorbed idx1).choose_spec.1; dsimp [c1] at *; omega⟩ rfl
          exact E.endpoints.hQ_disj _ _ (by intro h; have := congrArg Fin.val h; dsimp [idx1] at this; omega) _ _ hveq
        obtain ⟨γ01, h01s, h01e, _⟩ := E.forced_cross c0 c1 hc1_ne
        obtain ⟨γ10, h10s, h10e, _⟩ := E.forced_cross c1 c0 (Ne.symm hc1_ne)
        have h10_end0 := hroute_to_clean ⟨0, by have := E.endpoints.hp2; omega⟩ γ10 h10e
        have h01_end0 := hroute_to_clean idx1 γ01 h01e
        have hpos_lt_c0 : pos.val < P.packing.len c0 := by have := congrArg P.packing.len hic; have := pos.isLt; omega
        have hpos_cast : P.packing.vert ic pos = P.packing.vert c0 ⟨pos.val, hpos_lt_c0⟩ :=
          vert_congr P.packing hic pos ⟨pos.val, hpos_lt_c0⟩ rfl
        have hlen_c0 : P.packing.len c0 = k := (P.clean_absorbed ⟨0, by have := E.endpoints.hp2; omega⟩).choose_spec.1
        have hvert0 := (P.clean_absorbed ⟨0, by have := E.endpoints.hp2; omega⟩).choose_spec.2
        have h01_x_ge : pos.val ≤ γ01.startPos.val := by
          have hpos_lt : pos.val < k := by omega
          have hx_last : γ01.startPos.val = k - 1 := by
            by_contra hne_last
            have hlen_s : E.packing.packing.len γ01.startIdx = k :=
              (congrArg E.packing.packing.len h01s).trans hlen_c0
            have hxlt : γ01.startPos.val < k := by have := γ01.startPos.isLt; omega
            have hdeg1 : G.outDeg (E.endpoints.Q ⟨0, by have := E.endpoints.hp2; omega⟩ ⟨γ01.startPos.val, hxlt⟩) = 1 :=
              (E.endpoints.hQ_clean ⟨0, by have := E.endpoints.hp2; omega⟩).2.1 ⟨γ01.startPos.val, hxlt⟩ (by dsimp; omega)
            obtain ⟨v_nxt, hadj, harc⟩ := walk_first_arc γ01.walk γ01.pos_len
            have hst : P.packing.vert γ01.startIdx γ01.startPos =
                E.endpoints.Q ⟨0, by have := E.endpoints.hp2; omega⟩ ⟨γ01.startPos.val, hxlt⟩ :=
              (vert_congr P.packing h01s γ01.startPos ⟨γ01.startPos.val, by omega⟩ rfl).trans
                (hvert0 ⟨γ01.startPos.val, hxlt⟩)
            have hadj_next : G.adj (E.endpoints.Q ⟨0, by have := E.endpoints.hp2; omega⟩ ⟨γ01.startPos.val, hxlt⟩)
                (E.endpoints.Q ⟨0, by have := E.endpoints.hp2; omega⟩ ⟨γ01.startPos.val + 1, by omega⟩) :=
              (E.endpoints.hQ_clean ⟨0, by have := E.endpoints.hp2; omega⟩).1 ⟨γ01.startPos.val, hxlt⟩ (by dsimp; omega)
            have hv_eq := Finset.card_le_one.mp (le_of_eq hdeg1) v_nxt ((mem_outN G _ _).mpr (hst ▸ hadj)) _ ((mem_outN G _ _).mpr hadj_next)
            have hnc := γ01.arcs_nonchain P harc
            have hch : isChainArc P (P.packing.vert γ01.startIdx γ01.startPos) v_nxt := by
              refine ⟨c0, ⟨γ01.startPos.val, by omega⟩, by dsimp; omega,
                hst.trans (hvert0 ⟨γ01.startPos.val, hxlt⟩).symm,
                hv_eq.trans (hvert0 ⟨γ01.startPos.val + 1, by omega⟩).symm⟩
            exact hnc.2 hch
          omega
        have h01s_lt : γ01.startPos.val < P.packing.len c0 := by
          have := congrArg E.packing.packing.len h01s; have := γ01.startPos.isLt; dsimp only [P] at *; omega
        have h10s_lt : γ10.startPos.val < P.packing.len c1 := by
          have := congrArg E.packing.packing.len h10s; have := γ10.startPos.isLt; dsimp only [P] at *; omega
        let w1 := (P.packing.isChain c0).walk ⟨pos.val, hpos_lt_c0⟩ ⟨γ01.startPos.val, h01s_lt⟩ (by dsimp; omega)
        let w2 := (P.packing.isChain c1).walk ⟨0, P.packing.pos c1⟩ ⟨γ10.startPos.val, h10s_lt⟩ (Nat.zero_le _)
        have hstart01 : P.packing.vert c0 ⟨γ01.startPos.val, h01s_lt⟩ = P.packing.vert γ01.startIdx γ01.startPos :=
          vert_congr P.packing h01s.symm ⟨γ01.startPos.val, h01s_lt⟩ γ01.startPos rfl
        have hend01 : P.packing.vert γ01.endIdx γ01.endPos = P.packing.vert c1 ⟨0, P.packing.pos c1⟩ :=
          vert_congr P.packing h01e γ01.endPos ⟨0, P.packing.pos c1⟩ h01_end0
        have hstart10 : P.packing.vert c1 ⟨γ10.startPos.val, h10s_lt⟩ = P.packing.vert γ10.startIdx γ10.startPos :=
          vert_congr P.packing h10s.symm ⟨γ10.startPos.val, h10s_lt⟩ γ10.startPos rfl
        have hend10 : P.packing.vert γ10.endIdx γ10.endPos = P.packing.vert c0 ⟨0, P.packing.pos c0⟩ :=
          vert_congr P.packing h10e γ10.endPos ⟨0, P.packing.pos c0⟩ h10_end0
        exact ⟨(((Walk.castStart hpos_cast.symm (Walk.castEnd hstart01 w1)).append
          (Walk.castEnd hend01 γ01.walk)).append
          (Walk.castEnd hstart10 w2)).append (Walk.castEnd hend10 γ10.walk)⟩
      · -- `ic ≠ c0`: follow `P_{ic}` to `k - 1`, then forced route `γ` to `(c0, 0)`!
        obtain ⟨γ, hγs, hγe, _⟩ := E.forced_cross ic c0 hic
        have hγ_end0 := hroute_to_clean ⟨0, by have := E.endpoints.hp2; omega⟩ γ hγe
        have hlen_ic : P.packing.len ic = k := (P.clean_absorbed idx).choose_spec.1
        have hvert_ic := (P.clean_absorbed idx).choose_spec.2
        have hx_last : γ.startPos.val = k - 1 := by
          by_contra hne_last
          have hlen_s : E.packing.packing.len γ.startIdx = k :=
            (congrArg E.packing.packing.len hγs).trans hlen_ic
          have hxlt : γ.startPos.val < k := by have := γ.startPos.isLt; omega
          have hdeg1 : G.outDeg (E.endpoints.Q idx ⟨γ.startPos.val, hxlt⟩) = 1 :=
            (E.endpoints.hQ_clean idx).2.1 ⟨γ.startPos.val, hxlt⟩ (by dsimp; omega)
          obtain ⟨v_nxt, hadj, harc⟩ := walk_first_arc γ.walk γ.pos_len
          have hst : P.packing.vert γ.startIdx γ.startPos = E.endpoints.Q idx ⟨γ.startPos.val, hxlt⟩ :=
            (vert_congr P.packing hγs γ.startPos ⟨γ.startPos.val, by omega⟩ rfl).trans
              (hvert_ic ⟨γ.startPos.val, hxlt⟩)
          have hadj_next : G.adj (E.endpoints.Q idx ⟨γ.startPos.val, hxlt⟩)
              (E.endpoints.Q idx ⟨γ.startPos.val + 1, by omega⟩) :=
            (E.endpoints.hQ_clean idx).1 ⟨γ.startPos.val, hxlt⟩ (by dsimp; omega)
          have hv_eq := Finset.card_le_one.mp (le_of_eq hdeg1) v_nxt ((mem_outN G _ _).mpr (hst ▸ hadj)) _ ((mem_outN G _ _).mpr hadj_next)
          have hnc := γ.arcs_nonchain P harc
          exact hnc.2 ⟨ic, ⟨γ.startPos.val, by omega⟩, by dsimp; omega,
            hst.trans (hvert_ic ⟨γ.startPos.val, hxlt⟩).symm,
            hv_eq.trans (hvert_ic ⟨γ.startPos.val + 1, by omega⟩).symm⟩
        have hpos_le : pos.val ≤ γ.startPos.val := by have := pos.isLt; omega
        have hγs_lt : γ.startPos.val < P.packing.len ic := by
          have := congrArg E.packing.packing.len hγs; have := γ.startPos.isLt; dsimp only [P] at *; omega
        let w1 := (P.packing.isChain ic).walk pos ⟨γ.startPos.val, hγs_lt⟩ (by dsimp; exact hpos_le)
        have hst : P.packing.vert ic ⟨γ.startPos.val, hγs_lt⟩ = P.packing.vert γ.startIdx γ.startPos :=
          vert_congr P.packing hγs.symm ⟨γ.startPos.val, hγs_lt⟩ γ.startPos rfl
        have hend : P.packing.vert γ.endIdx γ.endPos = P.packing.vert c0 ⟨0, P.packing.pos c0⟩ :=
          vert_congr P.packing hγe γ.endPos ⟨0, P.packing.pos c0⟩ hγ_end0
        exact ⟨(Walk.castEnd hst w1).append (Walk.castEnd hend γ.walk)⟩
    -- Now route `R₁` starts at `(i, lastPos i)` and lands at `(j, y)`!
    have hR1_start : P.packing.vert i ⟨P.packing.len i - 1, Nat.sub_lt (P.packing.pos i) Nat.one_pos⟩ =
        P.packing.vert R₁.startIdx R₁.startPos :=
      vert_congr P.packing hR1_s.symm _ R₁.startPos hR1_x.symm
    by_cases hjc0 : j = c0
    · have hy_lt_c0 : y.val < P.packing.len c0 := by
        have := congrArg E.packing.packing.len hjc0; have := y.isLt; dsimp only [P, j, y] at *; omega
      obtain ⟨w_clean⟩ := hclean_to_c0 ⟨0, by have := E.endpoints.hp2; omega⟩ ⟨y.val, hy_lt_c0⟩
      have hcast : P.packing.vert j y = P.packing.vert c0 ⟨y.val, hy_lt_c0⟩ :=
        vert_congr P.packing hjc0 y ⟨y.val, hy_lt_c0⟩ rfl
      exact ⟨(Walk.castStart hR1_start.symm (Walk.castEnd hcast R₁.walk)).append w_clean⟩
    · -- `j ≠ c0`: pick forced low-free route `R₂` from `P_j` to `P_{c0}` (landing at `(c0, 0)`)!
      obtain ⟨R₂, hR2_s, hR2_e, _⟩ := E.forced_cross j c0 hjc0
      have hR2_end0 := hroute_to_clean ⟨0, by have := E.endpoints.hp2; omega⟩ R₂ hR2_e
      have hR2_end_eq : P.packing.vert R₂.endIdx R₂.endPos = P.packing.vert c0 ⟨0, P.packing.pos c0⟩ :=
        vert_congr P.packing hR2_e R₂.endPos ⟨0, P.packing.pos c0⟩ hR2_end0
      by_cases hmeet : ∃ w ∈ R₁.walk.internalVerts, w ∈ R₂.walk.internalVerts
      · rcases hmeet with ⟨w, hw1, hw2⟩
        obtain ⟨p₁, _, _, _, _⟩ := Walk.split_at_internal R₁.walk hw1
        obtain ⟨_, s₂, _, _, _⟩ := Walk.split_at_internal R₂.walk hw2
        exact ⟨(Walk.castStart hR1_start.symm p₁).append (Walk.castEnd hR2_end_eq s₂)⟩
      · push Not at hmeet
        obtain ⟨hnd1, _, _⟩ := R₁.internalVerts_nodup_and_length P hk hgeo
        obtain ⟨hnd2, _, _⟩ := R₂.internalVerts_nodup_and_length P hk hgeo
        have hdisj : Disjoint R₁.walk.internalVerts.toFinset R₂.walk.internalVerts.toFinset :=
          Finset.disjoint_left.mpr fun w h1 h2 => hmeet w (List.mem_toFinset.mp h1) (List.mem_toFinset.mp h2)
        have hsub : R₁.walk.internalVerts.toFinset ∪ R₂.walk.internalVerts.toFinset ⊆ remSet P := by
          intro w hw; rcases Finset.mem_union.mp hw with h1 | h2
          · exact R₁.internals_in_H w (List.mem_toFinset.mp h1)
          · exact R₂.internals_in_H w (List.mem_toFinset.mp h2)
        have hsum_int : (R₁.walk.length - 1) + (R₂.walk.length - 1) ≤ (remSet P).card := by
          have hc := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint hdisj, List.toFinset_card_of_nodup hnd1,
            List.toFinset_card_of_nodup hnd2,
            R₁.walk.length_internalVerts R₁.pos_len, R₂.walk.length_internalVerts R₂.pos_len] at hc
          exact hc
        have hb1 := R₁.pos_bounds P hk hgeo
        have hb2 := R₂.pos_bounds P hk hgeo
        have hd_h := excess_add_remSet_lt_k P (by omega) j
        have hpos1 := R₁.pos_len
        have hpos2 := R₂.pos_len
        have hy_le_x' : y.val ≤ R₂.startPos.val := by
          dsimp [j, y, pathExcess] at hd_h hb1 hb2 ⊢; omega
        have hR2s_lt : R₂.startPos.val < P.packing.len j := by
          have := congrArg E.packing.packing.len hR2_s; have := R₂.startPos.isLt; dsimp only [P] at *; omega
        let w_mid := (P.packing.isChain j).walk y ⟨R₂.startPos.val, hR2s_lt⟩ (by dsimp; exact hy_le_x')
        have hmid_end : P.packing.vert j ⟨R₂.startPos.val, hR2s_lt⟩ = P.packing.vert R₂.startIdx R₂.startPos :=
          vert_congr P.packing hR2_s.symm ⟨R₂.startPos.val, hR2s_lt⟩ R₂.startPos rfl
        exact ⟨((Walk.castStart hR1_start.symm R₁.walk).append (Walk.castEnd hmid_end w_mid)).append
          (Walk.castEnd hR2_end_eq R₂.walk)⟩
  -- Finally, any `u ∈ V` is either on some `P_i` or in `remSet P` (reaching some `P_i` via `exists_suffix_in_H`)!
  intro u
  by_cases huH : u ∈ remSet P
  · obtain ⟨j, y, σ, _, _⟩ := exists_suffix_in_H P hk hgeo hdeg huH
    obtain ⟨w⟩ := hpath_reaches j y
    exact ⟨σ.append w⟩
  · obtain ⟨i, x, rfl⟩ := (mem_allPathVerts_iff P u).mp (by simpa [remSet] using huH)
    exact hpath_reaches i x

/-- Proof of Theorem 1(3) (`C3`: `extremal_strongly_connected_and_div_unique`):
    Every extremal `k`-geodetic digraph (`n ≥ N(k)`, `δ⁺, δ⁻ ≥ 1`) is strongly connected,
    and when `k ∣ n` it is uniquely isomorphic to `G_kr (n / k) k`. -/
theorem extremal_strongly_connected_and_div_unique {V : Type} [Fintype V] (G : Digraph V) {k : ℕ}
    (hk : 2 ≤ k) (hn : thresholdN k ≤ Fintype.card V)
    (hgeo : G.IsKGeodetic k) (hdeg : G.NoSourceNoSink)
    (hedge : G.edgeCount = targetSize (Fintype.card V) k) :
    G.StronglyConnected ∧
    (k ∣ Fintype.card V → Nonempty (G.Iso (G_kr (Fintype.card V / k) k))) := by
  classical
  obtain ⟨E⟩ := extract_extremal_packing_data hk hn hgeo hdeg hedge
  let P := E.packing
  -- Part 1: Strong connectivity!
  -- Every vertex reaches `P_{c0}[0]` in `G`, AND every vertex reaches `P_{c0}^rev[0]` in `G.rev`!
  -- Since `P_{c0}[0]` and `P_{c0}[k-1]` lie on the same clean chain `P_{c0}`, `P_{c0}[0]` reaches `P_{c0}[k-1]`,
  -- and in `G.rev` every `v` reaches `P_{c0}[k-1]` (so in `G`, `P_{c0}[k-1]` reaches every `v`)!
  have hsc : G.StronglyConnected := by
    let idx0 : Fin E.endpoints.p := ⟨0, by have := E.endpoints.hp2; omega⟩
    let c0 := (P.clean_absorbed idx0).choose
    have hreach_to := all_reach_first_clean_chain hk hgeo hdeg E
    -- Build `E.rev : ExtremalPackingData G.rev k` using `P.rev`!
    -- Wait: instead of constructing `E.rev` manually, simply run `extract_extremal_packing_data` on `G.rev`?
    -- NO! We need the SAME clean chain `c0` (or ANY vertex `z₀` in `G` that reaches `c0` AND is reached from `c0_rev`)!
    -- OH!! EVEN BETTER!!
    -- In `G`, EVERY vertex `u` reaches `z₁ := P_{c0}[0]`!
    -- In `G.rev`, `extract_extremal_packing_data` gives a vertex `z₂` such that EVERY vertex `v` reaches `z₂` in `G.rev`,
    -- i.e. `z₂` reaches EVERY vertex `v` in `G`!
    -- In particular, `z₁` reaches `z₁`... WAIT: `z₂` reaches `z₁` AND `z₁` reaches `z₂`?!
    -- YES!! `z₁` is reached BY EVERY VERTEX (so `z₂` reaches `z₁`), AND `z₂` reaches EVERY VERTEX (so `z₂` reaches `z₁`,
    -- wait: we need `z₁` reaches `z₂`, which is AUTOMATIC because `z₂` is a vertex of `G` and `z₁` reaches... wait:
    -- `all_reach_first_clean_chain` gives `∀ u, u ↝ z₁` (EVERY vertex reaches `z₁`) and on `G.rev` gives
    -- `∀ v, z₂ ↝ v` (i.e. `z₂` reaches EVERY vertex)!
    -- To go `u ↝ v`, we need `u ↝ z₁ ↝ z₂ ↝ v` — so we ONLY need `z₁ ↝ z₂`, wait: `z₂` reaches `z₁`, NOT `z₁` reaches `z₂`!
    -- HAHA GOOD CATCH!! That's WHY we use the SAME `P.rev` (whose `c0` IS the SAME clean chain `P_{c0}`!)!
    -- Let's check: `P.rev` has `clean_absorbed idx0` choosing the EXACT SAME index `c0`!
    -- So `z₁ = P_{c0}[0]` reaches `z₂ = P_{c0}[k - 1]` ALONG `P_{c0}` in `k - 1` steps,
    -- AND `z₂ = P_{c0}[k - 1] = P.rev_{c0}[0]` reaches EVERY vertex `v` in `G`!!
    -- Let's verify `E_rev : ExtremalPackingData G.rev k` on `P.rev` in 8 lines!
    have hedge_rev : G.rev.edgeCount = targetSize (Fintype.card V) k := by
      rw [edgeCount_rev]; exact hedge
    let E_rev : ExtremalPackingData G.rev k := {
      endpoints := E.endpoints.rev
      packing := P.rev
      excess_le_one := E.excess_le_one
      forced_cross := fun i j hne => by
        obtain ⟨γ, hγs, hγe, hlf⟩ := E.forced_cross j i (Ne.symm hne)
        have hlen_rev : (γ.rev P).walk.length = γ.walk.length := by
          dsimp [Route.rev]; rw [Walk.length_castEnd, Walk.length_castStart, Walk.length_reverse]
        refine ⟨γ.rev P, hγe, hγs, ?_⟩
        dsimp [Route.isLowFree, Route.lowCount, lastPos] at hlf ⊢
        rw [hlen_rev]
        dsimp [Route.rev, MinPathPacking.rev, PathPacking.rev]
        have hx := γ.startPos.isLt; have hy := γ.endPos.isLt
        have hi := P.len_ge_k γ.startIdx; have hj := P.len_ge_k γ.endIdx
        dsimp only [P] at *
        omega
      forced_return := fun i hd1 => by
        obtain ⟨γ, hγs, hγe⟩ := E.forced_return i hd1
        exact ⟨γ.rev P, hγe, hγs⟩
    }
    have hreach_from_rev := all_reach_first_clean_chain hk hgeo.rev hdeg.rev E_rev
    have hz2_eq : P.rev.packing.vert (P.rev.clean_absorbed idx0).choose ⟨0, P.rev.packing.pos _⟩ =
        P.packing.vert c0 ⟨P.packing.len c0 - 1, Nat.sub_lt (P.packing.pos c0) Nat.one_pos⟩ := by
      have h1 := (P.rev.clean_absorbed idx0).choose_spec.2 ⟨0, by omega⟩
      have h2 := (P.clean_absorbed idx0).choose_spec.2 ⟨k - 1, by omega⟩
      have hlen0 : P.packing.len c0 = k := (P.clean_absorbed idx0).choose_spec.1
      have hlen0_rev : P.rev.packing.len (P.rev.clean_absorbed idx0).choose = k :=
        (P.rev.clean_absorbed idx0).choose_spec.1
      have h1' : P.rev.packing.vert (P.rev.clean_absorbed idx0).choose ⟨0, P.rev.packing.pos _⟩ =
          E.endpoints.Q idx0 ⟨k - 1, by omega⟩ := by
        have hfin : (⟨0, P.rev.packing.pos (P.rev.clean_absorbed idx0).choose⟩ :
              Fin (P.rev.packing.len (P.rev.clean_absorbed idx0).choose)) =
            ⟨(⟨0, by omega⟩ : Fin k).val, by dsimp; omega⟩ := Fin.ext rfl
        rw [hfin, h1]
        rfl
      rw [h1', ← h2]
      exact congrArg (P.packing.vert c0) (Fin.ext (by dsimp; omega))
    intro u v
    obtain ⟨w1⟩ := hreach_to u
    let w_mid : G.Walk (P.packing.vert c0 ⟨0, P.packing.pos c0⟩)
        (P.packing.vert c0 ⟨P.packing.len c0 - 1, Nat.sub_lt (P.packing.pos c0) Nat.one_pos⟩) :=
      (P.packing.isChain c0).walk ⟨0, P.packing.pos c0⟩
        ⟨P.packing.len c0 - 1, Nat.sub_lt (P.packing.pos c0) Nat.one_pos⟩ (Nat.zero_le _)
    obtain ⟨w2_rev⟩ := hreach_from_rev v
    let w2r : G.Walk (P.rev.packing.vert (P.rev.clean_absorbed idx0).choose ⟨0, P.rev.packing.pos _⟩) v :=
      w2_rev.reverse
    let w2 : G.Walk (P.packing.vert c0 ⟨P.packing.len c0 - 1, Nat.sub_lt (P.packing.pos c0) Nat.one_pos⟩) v :=
      Walk.castStart hz2_eq w2r
    exact ⟨(w1.append w_mid).append w2⟩
  refine ⟨hsc, ?_⟩
  -- Part 2: `k ∣ n` uniqueness (`G ≅ G_kr (n / k) k`)!
  intro hdvd
  let r := Fintype.card V / k
  have hmod0 : Fintype.card V % k = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have hsum0 : totalExcess P + (remSet P).card = 0 := by
    rw [totalExcess_add_remSet_card P (by omega), hmod0]
  have hH_empty : remSet P = ∅ := Finset.card_eq_zero.mp (by omega)
  have hd_zero : ∀ i : Fin r, pathExcess P i = 0 := fun i => by
    have hle : pathExcess P i ≤ totalExcess P :=
      Finset.single_le_sum (f := pathExcess P) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have hlen_k : ∀ i : Fin r, P.packing.len i = k := fun i => by
    have := P.len_ge_k i; have := hd_zero i; dsimp [pathExcess] at *; omega
  let fVert : Fin r × Fin k → V := fun ij => P.packing.vert ij.1 ⟨ij.2.val, by rw [hlen_k]; exact ij.2.isLt⟩
  have hf_inj : Function.Injective fVert := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
    by_cases hi : i₁ = i₂
    · subst hi
      have h := congrArg Fin.val (P.packing.nodup_intra i₁ heq)
      exact Prod.ext rfl (Fin.ext h)
    · exact absurd heq (P.packing.disjoint_inter i₁ i₂ hi _ _)
  have hcard_eq : Fintype.card (Fin r × Fin k) = Fintype.card V := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have hdiv := Nat.div_add_mod (Fintype.card V) k; rw [hmod0] at hdiv; dsimp [r]; nlinarith
  let eEquiv : Fin r × Fin k ≃ V := Equiv.ofBijective fVert
    ((Fintype.bijective_iff_injective_and_card fVert).mpr ⟨hf_inj, hcard_eq⟩)
  have hadj_iff : ∀ u v : Fin r × Fin k, G.adj (fVert u) (fVert v) ↔ (G_kr r k).adj u v := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    constructor
    · intro hadj
      by_cases hch : isChainArc P (fVert (i₁, j₁)) (fVert (i₂, j₂))
      · rcases hch with ⟨i, x, hx, h1, h2⟩
        have hi1 : i₁ = i := by by_contra hne; exact P.packing.disjoint_inter i₁ i hne _ _ h1
        have hi2 : i₂ = i := by by_contra hne; exact P.packing.disjoint_inter i₂ i hne _ _ h2
        subst hi1; subst hi2
        have hj1 := congrArg Fin.val (P.packing.nodup_intra _ h1)
        have hj2 := congrArg Fin.val (P.packing.nodup_intra _ h2)
        dsimp [G_kr, fVert] at hj1 hj2 ⊢
        exact Or.inl ⟨rfl, by omega⟩
      · let γ : Route P := {
          startIdx := i₁, startPos := ⟨j₁.val, by rw [hlen_k]; exact j₁.isLt⟩
          endIdx := i₂, endPos := ⟨j₂.val, by rw [hlen_k]; exact j₂.isLt⟩
          walk := .single hadj
          pos_len := by simp
          single_nonchain := fun _ => ⟨hadj, hch⟩
          internals_in_H := fun z hz => by simp at hz
        }
        have hb := γ.pos_bounds P hk hgeo
        have hlen1 : γ.walk.length = 1 := rfl
        have hd2 := hd_zero i₂
        have hj1_end : j₁.val + 1 = k := by
          have := j₁.isLt; dsimp [γ] at hb; omega
        have hj2_0 : j₂.val = 0 := by
          dsimp [γ] at hb; omega
        have hne : i₁ ≠ i₂ := by
          intro rfl
          have hret := γ.return_pos_diff P hk hgeo rfl
          dsimp [γ] at hret; omega
        exact Or.inr ⟨hne, hj1_end, hj2_0⟩
    · rintro (⟨rfl, hstep⟩ | ⟨hne, hj1_end, hj2_0⟩)
      · dsimp only at hstep
        have hlen1 := hlen_k i₁
        have hch := P.packing.isChain i₁ ⟨j₁.val, by have := j₁.isLt; omega⟩ (by dsimp; have := j₂.isLt; omega)
        have hfin : (⟨j₁.val + 1, by have := j₂.isLt; omega⟩ : Fin (P.packing.len i₁)) =
            ⟨j₂.val, by have := j₂.isLt; omega⟩ := Fin.ext (by dsimp; omega)
        rwa [hfin] at hch
      · dsimp only at hne hj1_end hj2_0
        obtain ⟨γ, hγs, hγe, _⟩ := E.forced_cross i₁ i₂ hne
        have hlen_le : γ.walk.length ≤ 1 := by
          have := (γ.internalVerts_nodup_and_length P hk hgeo).2.1
          rw [hH_empty, Finset.card_empty] at this; omega
        have hlen_eq : γ.walk.length = 1 := by have := γ.pos_len; omega
        have hb := γ.pos_bounds P hk hgeo
        have hx_eq : γ.startPos.val = j₁.val := by
          have := congrArg E.packing.packing.len hγs; have := hlen_k i₁; have := γ.startPos.isLt
          dsimp only [P] at *; omega
        have hy_eq : γ.endPos.val = j₂.val := by
          have := congrArg E.packing.packing.len hγe; have := hlen_k i₂
          dsimp only [P, pathExcess] at *; omega
        have hadj := walk_adj_of_length_one γ.walk hlen_eq
        have h1 : P.packing.vert γ.startIdx γ.startPos = fVert (i₁, j₁) :=
          vert_congr P.packing hγs γ.startPos ⟨j₁.val, by rw [hlen_k]; exact j₁.isLt⟩ hx_eq
        have h2 : P.packing.vert γ.endIdx γ.endPos = fVert (i₂, j₂) :=
          vert_congr P.packing hγe γ.endPos ⟨j₂.val, by rw [hlen_k]; exact j₂.isLt⟩ hy_eq
        rwa [h1, h2] at hadj
  exact ⟨⟨eEquiv.symm, fun u v => by
    have h := hadj_iff (eEquiv.symm u) (eEquiv.symm v)
    have hu : fVert (eEquiv.symm u) = u := eEquiv.apply_symm_apply u
    have hv : fVert (eEquiv.symm v) = v := eEquiv.apply_symm_apply v
    rw [hu, hv] at h
    exact h⟩⟩

end KGeodeticTuran
