/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import KGeodeticTuran.Menger

set_option autoImplicit false

@[expose] public section

namespace KGeodeticTuran

open Digraph

variable {V : Type}

/-! ### Walk combinators for routes: arcs, internal vertices, splitting, and arc sums -/

namespace Digraph

/-- Ordered list of directed arcs traversed by a walk. -/
def Walk.arcs {G : Digraph V} : ∀ {u v : V}, G.Walk u v → List (V × V)
  | _, _, .nil => []
  | u, _, .cons (v := v) _ p => (u, v) :: p.arcs

@[simp] lemma Walk.arcs_nil {G : Digraph V} {u : V} : (Walk.nil (G := G) (u := u)).arcs = [] := rfl

@[simp] lemma Walk.arcs_single {G : Digraph V} {u v : V} (h : G.adj u v) :
    (Walk.single h).arcs = [(u, v)] := rfl

lemma Walk.arcs_append {G : Digraph V} {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    (p.append q).arcs = p.arcs ++ q.arcs := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [Walk.append, Walk.arcs, ih]

lemma Walk.length_arcs {G : Digraph V} {u v : V} (p : G.Walk u v) :
    p.arcs.length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [Walk.arcs, Walk.length, ih]

@[simp] lemma Walk.arcs_castEnd {G : Digraph V} {u v₁ v₂ : V} (h : v₁ = v₂) (p : G.Walk u v₁) :
    (Walk.castEnd h p).arcs = p.arcs := by
  subst h; rfl

@[simp] lemma Walk.arcs_castStart {G : Digraph V} {u₁ u₂ v : V} (h : u₁ = u₂) (p : G.Walk u₁ v) :
    (Walk.castStart h p).arcs = p.arcs := by
  subst h; rfl

lemma Walk.arcs_adj {G : Digraph V} {u v : V} (p : G.Walk u v) {e : V × V} (he : e ∈ p.arcs) :
    G.adj e.1 e.2 := by
  induction p with
  | nil => simp [Walk.arcs] at he
  | cons hadj p ih =>
      simp only [Walk.arcs, List.mem_cons] at he
      rcases he with rfl | he'
      · exact hadj
      · exact ih he'

lemma Walk.arcs_reverse {G : Digraph V} {u v : V} (p : G.Walk u v) :
    p.reverse.arcs = (p.arcs.map fun e => (e.2, e.1)).reverse := by
  induction p with
  | nil => rfl
  | cons hadj p ih =>
      simp [Walk.reverse, Walk.arcs_append, Walk.arcs, Walk.single, ih]

/-- Internal vertices of a walk (all vertices strictly between its first and last vertex). -/
def Walk.internalVerts {G : Digraph V} : ∀ {u v : V}, G.Walk u v → List V
  | _, _, .nil => []
  | _, _, .cons _ .nil => []
  | _, _, .cons (v := v) _ (.cons h₂ p) => v :: (Walk.cons h₂ p).internalVerts

@[simp] lemma Walk.internalVerts_nil {G : Digraph V} {u : V} :
    (Walk.nil (G := G) (u := u)).internalVerts = [] := rfl

@[simp] lemma Walk.internalVerts_single {G : Digraph V} {u v : V} (h : G.adj u v) :
    (Walk.single h).internalVerts = [] := rfl

@[simp] lemma Walk.internalVerts_castEnd {G : Digraph V} {u v₁ v₂ : V} (h : v₁ = v₂) (p : G.Walk u v₁) :
    (Walk.castEnd h p).internalVerts = p.internalVerts := by
  subst h; rfl

@[simp] lemma Walk.internalVerts_castStart {G : Digraph V} {u₁ u₂ v : V} (h : u₁ = u₂) (p : G.Walk u₁ v) :
    (Walk.castStart h p).internalVerts = p.internalVerts := by
  subst h; rfl

lemma Walk.length_internalVerts {G : Digraph V} {u v : V} (p : G.Walk u v) (hpos : 1 ≤ p.length) :
    p.internalVerts.length = p.length - 1 := by
  induction p with
  | nil => simp [Walk.length] at hpos
  | cons _ r ih =>
      cases r with
      | nil => rfl
      | cons h₂ r₂ =>
          have h := ih (by simp [Walk.length])
          simp only [Walk.internalVerts, List.length_cons, Walk.length] at h ⊢
          omega

lemma Walk.internalVerts_append {G : Digraph V} {u w v : V} (p : G.Walk u w) (q : G.Walk w v)
    (hp : 1 ≤ p.length) (hq : 1 ≤ q.length) :
    (p.append q).internalVerts = p.internalVerts ++ w :: q.internalVerts := by
  induction p with
  | nil => simp [Walk.length] at hp
  | cons h₁ r ih =>
      cases r with
      | nil =>
          cases q with
          | nil => simp [Walk.length] at hq
          | cons _ _ => rfl
      | cons h₂ r₂ =>
          have h := ih q (by simp [Walk.length]) hq
          simp only [Walk.append, Walk.internalVerts] at h ⊢
          exact congrArg (List.cons _) h

lemma Walk.support_eq_internalVerts {G : Digraph V} {u v : V} (p : G.Walk u v) (hp : 1 ≤ p.length) :
    p.support = u :: (p.internalVerts ++ [v]) := by
  induction p with
  | nil => simp [Walk.length] at hp
  | cons _ r ih =>
      cases r with
      | nil => rfl
      | cons h₂ r₂ =>
          have h := ih (by simp [Walk.length])
          simp only [Walk.support, Walk.internalVerts, List.cons_append] at h ⊢
          exact congrArg (List.cons _) h

lemma Walk.mem_support_of_mem_internalVerts {G : Digraph V} {u v z : V}
    (p : G.Walk u v) (hz : z ∈ p.internalVerts) : z ∈ p.support := by
  have hp : 1 ≤ p.length := by
    cases p with
    | nil => simp [Walk.internalVerts] at hz
    | cons _ _ => simp [Walk.length]
  rw [p.support_eq_internalVerts hp]
  exact List.mem_cons_of_mem _ (List.mem_append_left _ hz)

lemma Walk.internalVerts_reverse {G : Digraph V} {u v : V} (p : G.Walk u v) :
    p.reverse.internalVerts = p.internalVerts.reverse := by
  induction p with
  | nil => rfl
  | cons h r ih =>
      cases r with
      | nil => rfl
      | cons h₂ r₂ =>
          have hrpos : 1 ≤ (Walk.cons h₂ r₂).reverse.length := by
            rw [Walk.length_reverse]; simp [Walk.length]
          have h1 : (Walk.cons h (.cons h₂ r₂)).reverse =
              (Walk.cons h₂ r₂).reverse.append (.single (G := G.rev) h) := rfl
          rw [h1, Walk.internalVerts_append _ _ hrpos (by simp [Walk.single, Walk.length]), ih]
          simp [Walk.internalVerts, Walk.single]

/-- Split a walk `p` at exact step `a ≤ p.length`. -/
lemma Walk.split_at {G : Digraph V} : ∀ {u v : V} (p : G.Walk u v) (a : ℕ), a ≤ p.length →
    ∃ (w : V) (p₁ : G.Walk u w) (p₂ : G.Walk w v), p₁.length = a ∧ p₁.append p₂ = p
  | u, _, p, 0, _ => ⟨u, .nil, p, rfl, rfl⟩
  | _, _, .nil, a + 1, ha => by simp [Walk.length] at ha
  | _, _, .cons hadj p', a + 1, ha => by
      obtain ⟨w, q₁, q₂, hlen, happ⟩ := Walk.split_at p' a (by simp [Walk.length] at ha; omega)
      exact ⟨w, .cons hadj q₁, q₂, by simp [Walk.length, hlen], by simp [Walk.append, happ]⟩

/-- Every internal vertex splits `p` into two positive-length subwalks. -/
lemma Walk.split_at_internal {G : Digraph V} {u v z : V} (p : G.Walk u v)
    (hz : z ∈ p.internalVerts) :
    ∃ (p₁ : G.Walk u z) (p₂ : G.Walk z v),
      1 ≤ p₁.length ∧ 1 ≤ p₂.length ∧ p₁.append p₂ = p := by
  induction p with
  | nil => simp [Walk.internalVerts] at hz
  | cons h₁ r ih =>
      cases r with
      | nil => simp [Walk.internalVerts] at hz
      | cons h₂ r₂ =>
          simp only [Walk.internalVerts, List.mem_cons] at hz
          rcases hz with rfl | hz'
          · exact ⟨.single h₁, .cons h₂ r₂, by simp [Walk.single, Walk.length], by simp [Walk.length], rfl⟩
          · obtain ⟨q₁, q₂, hq₁, hq₂, happ⟩ := ih hz'
            exact ⟨.cons h₁ q₁, q₂, by simp [Walk.length], hq₂, by simp [Walk.append, happ]⟩

/-- Every vertex in `p.support` splits `p` into `p₁.append p₂ = p`. -/
lemma Walk.split_at_support {G : Digraph V} {u v z : V} (p : G.Walk u v)
    (hz : z ∈ p.support) :
    ∃ (p₁ : G.Walk u z) (p₂ : G.Walk z v), p₁.append p₂ = p := by
  induction p with
  | nil =>
      simp only [Walk.support, List.mem_singleton] at hz; subst hz
      exact ⟨.nil, .nil, rfl⟩
  | cons h₁ r ih =>
      simp only [Walk.support, List.mem_cons] at hz
      rcases hz with rfl | hz'
      · exact ⟨.nil, .cons h₁ r, rfl⟩
      · obtain ⟨q₁, q₂, happ⟩ := ih hz'
        exact ⟨.cons h₁ q₁, q₂, by simp [Walk.append, happ]⟩

/-- First vertex in `p.support` satisfying a decidable predicate `P`. -/
lemma Walk.first_mem_support {G : Digraph V} {u v : V} (P : V → Prop) [DecidablePred P]
    (p : G.Walk u v) (hex : ∃ z ∈ p.support, P z) :
    ∃ (z : V) (p₁ : G.Walk u z) (p₂ : G.Walk z v),
      P z ∧ p₁.append p₂ = p ∧ ∀ w ∈ p₁.support, P w → w = z := by
  induction p with
  | nil =>
      rcases hex with ⟨z, hz, hPz⟩
      simp only [Walk.support, List.mem_singleton] at hz; subst hz
      exact ⟨z, .nil, .nil, hPz, rfl, fun w hw _ => by simpa [Walk.support] using hw⟩
  | cons hadj r ih =>
      rename_i a b c
      by_cases hPa : P a
      · exact ⟨a, .nil, .cons hadj r, hPa, rfl, fun w hw _ => by simpa [Walk.support] using hw⟩
      · have hex' : ∃ z ∈ r.support, P z := by
          rcases hex with ⟨z, hz, hPz⟩
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact absurd hPz hPa
          · exact ⟨z, hz', hPz⟩
        obtain ⟨z, q₁, q₂, hPz, happ, hfirst⟩ := ih hex'
        refine ⟨z, .cons hadj q₁, q₂, hPz, by simp [Walk.append, happ], fun w hw hPw => ?_⟩
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact absurd hPw hPa
        · exact hfirst w hw' hPw

/-- Additive sum of an arc weight function along a walk. -/
def Walk.walkSum {G : Digraph V} (ω : V × V → ℝ) : ∀ {u v : V}, G.Walk u v → ℝ
  | _, _, .nil => 0
  | u, _, .cons (v := v) _ p => ω (u, v) + p.walkSum ω

@[simp] lemma Walk.walkSum_nil {G : Digraph V} (ω : V × V → ℝ) {u : V} :
    (Walk.nil (G := G) (u := u)).walkSum ω = 0 := rfl

@[simp] lemma Walk.walkSum_single {G : Digraph V} (ω : V × V → ℝ) {u v : V} (h : G.adj u v) :
    (Walk.single h).walkSum ω = ω (u, v) := by
  simp [Walk.single, Walk.walkSum]

lemma Walk.walkSum_append {G : Digraph V} (ω : V × V → ℝ) {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) :
    (p.append q).walkSum ω = p.walkSum ω + q.walkSum ω := by
  induction p with
  | nil => simp [Walk.append, Walk.walkSum]
  | cons _ _ ih => simp [Walk.append, Walk.walkSum, ih, add_assoc]

lemma Walk.mem_support_append_left {G : Digraph V} {u v w z : V}
    (p : G.Walk u v) (q : G.Walk v w) (hz : z ∈ p.support) :
    z ∈ (p.append q).support := by
  induction p with
  | nil =>
      simp only [Walk.support, List.mem_singleton] at hz; subst hz
      exact q.head_mem_support
  | cons _ _ ih =>
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih q hz')

lemma Walk.mem_support_append_right {G : Digraph V} {u v w z : V}
    (p : G.Walk u v) (q : G.Walk v w) (hz : z ∈ q.support) :
    z ∈ (p.append q).support := by
  induction p with
  | nil => exact hz
  | cons _ _ ih => exact List.mem_cons_of_mem _ (ih q hz)

lemma Walk.mem_support_append_or {G : Digraph V} {u v w z : V}
    (p : G.Walk u v) (q : G.Walk v w) (hz : z ∈ (p.append q).support) :
    z ∈ p.support ∨ z ∈ q.support := by
  induction p with
  | nil => exact Or.inr hz
  | cons _ _ ih =>
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact Or.inl (List.mem_cons_self ..)
      · rcases ih q hz' with h1 | h2
        · exact Or.inl (List.mem_cons_of_mem _ h1)
        · exact Or.inr h2

lemma Walk.support_eq_of_arcs_eq {G : Digraph V} {a₁ b₁ a₂ b₂ : V}
    (p₁ : G.Walk a₁ b₁) (p₂ : G.Walk a₂ b₂) (hp₁ : 1 ≤ p₁.length) (ha : p₁.arcs = p₂.arcs) :
    p₁.support = p₂.support := by
  induction p₁ generalizing a₂ b₂ with
  | nil => simp [Walk.length] at hp₁
  | cons h₁ r₁ ih =>
      cases p₂ with
      | nil => simp [Walk.arcs] at ha
      | cons h₂ r₂ =>
          simp only [Walk.arcs, List.cons.injEq] at ha
          rcases Prod.mk.inj ha.1 with ⟨rfl, rfl⟩
          cases r₁ with
          | nil =>
              cases r₂ with
              | nil => rfl
              | cons _ _ => simp [Walk.arcs] at ha
          | cons _ _ =>
              simp only [Walk.support]
              exact congrArg (List.cons _) (ih r₂ (by simp [Walk.length]) ha.2)

end Digraph

/-! ### Reversal of `CleanEndpointData`, `PathPacking`, and `MinPathPacking` -/

/-- Reverse a chain of order `m` from `G` to `G.rev`. -/
def revChain {m : ℕ} (f : Fin m → V) : Fin m → V :=
  fun i => f ⟨m - 1 - i.val, by have := i.isLt; omega⟩

lemma revChain_isChain {G : Digraph V} {m : ℕ} {f : Fin m → V} (hf : IsChain G m f) :
    IsChain G.rev m (revChain f) := by
  intro i hi
  dsimp [revChain, Digraph.rev]
  have hstep := hf ⟨m - 1 - (i.val + 1), by omega⟩ (by dsimp; omega)
  have hfin : (⟨m - 1 - (i.val + 1) + 1, by omega⟩ : Fin m) = ⟨m - 1 - i.val, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rwa [hfin] at hstep

lemma revChain_isClean [Fintype V] {G : Digraph V} {k : ℕ} {f : Fin k → V}
    (hf : IsCleanChain G k f) : IsCleanChain G.rev k (revChain f) := by
  refine ⟨revChain_isChain hf.1, fun i hi => ?_, fun i hi => ?_⟩
  · rw [← inDeg_eq_outDeg_rev]
    exact hf.2.2 ⟨k - 1 - i.val, by omega⟩ (by dsimp; omega)
  · rw [← outDeg_eq_inDeg_rev]
    exact hf.2.1 ⟨k - 1 - i.val, by omega⟩ (by dsimp; omega)

/-- Reverse `CleanEndpointData G k` to `CleanEndpointData G.rev k` (swapping `A ↔ B`). -/
def CleanEndpointData.rev [Fintype V] {G : Digraph V} {k : ℕ}
    (D : CleanEndpointData G k) : CleanEndpointData G.rev k where
  p := D.p
  hp2 := D.hp2
  hpr := D.hpr
  Q := fun i => revChain (D.Q i)
  hQ_clean := fun i => revChain_isClean (D.hQ_clean i)
  hQ_disj := fun i j hne a b => D.hQ_disj i j hne _ _
  A := D.B
  B := D.A
  hA_card := D.hB_card
  hB_card := D.hA_card
  hQ_start_A := fun i hk => by
    have hfin : (⟨k - 1 - 0, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ := Fin.ext rfl
    simpa [revChain, hfin] using D.hQ_end_B i hk
  hQ_end_B := fun i hk => by
    have hfin : (⟨k - 1 - (k - 1), by omega⟩ : Fin k) = ⟨0, hk⟩ := Fin.ext (by dsimp; omega)
    simpa [revChain, hfin] using D.hQ_start_A i hk
  hP1 := fun b₁ hb₁ b₂ hb₂ u ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ =>
    D.hP2 b₁ hb₁ b₂ hb₂ u ⟨w₁.reverse, le_of_eq_of_le w₁.length_reverse hw₁⟩
      ⟨w₂.reverse, le_of_eq_of_le w₂.length_reverse hw₂⟩
  hP2 := fun a₁ ha₁ a₂ ha₂ v ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ =>
    D.hP1 a₁ ha₁ a₂ ha₂ v ⟨w₁.reverse, le_of_eq_of_le w₁.length_reverse hw₁⟩
      ⟨w₂.reverse, le_of_eq_of_le w₂.length_reverse hw₂⟩
  hP3 := fun b hb a ha w =>
    le_of_le_of_eq (D.hP3 a ha b hb w.reverse) w.length_reverse

/-- Reverse a `PathPacking G A B r` into `PathPacking G.rev B A r`. -/
def PathPacking.rev {G : Digraph V} {A B : Finset V} {r : ℕ}
    (P : PathPacking G A B r) : PathPacking G.rev B A r where
  len := P.len
  pos := P.pos
  vert := fun i => revChain (P.vert i)
  isChain := fun i => revChain_isChain (P.isChain i)
  start_mem := fun i => by
    have hfin : (⟨P.len i - 1 - 0, by have := P.pos i; omega⟩ : Fin (P.len i)) =
        ⟨P.len i - 1, Nat.sub_lt (P.pos i) Nat.one_pos⟩ := Fin.ext rfl
    simpa [revChain, hfin] using P.end_mem i
  end_mem := fun i => by
    have hfin : (⟨P.len i - 1 - (P.len i - 1), by have := P.pos i; omega⟩ : Fin (P.len i)) =
        ⟨0, P.pos i⟩ := Fin.ext (by dsimp; omega)
    simpa [revChain, hfin] using P.start_mem i
  nodup_intra := fun i a b hab => by
    have hval := congrArg Fin.val (P.nodup_intra i hab)
    dsimp at hval; have := a.isLt; have := b.isLt; exact Fin.ext (by omega)
  disjoint_inter := fun i j hne a b => P.disjoint_inter i j hne _ _

/-- Reverse a `MinPathPacking G k D` into `MinPathPacking G.rev k D.rev`. -/
def MinPathPacking.rev [Fintype V] {G : Digraph V} {k : ℕ} {D : CleanEndpointData G k}
    (P : MinPathPacking G k D) : MinPathPacking G.rev k D.rev where
  packing := P.packing.rev
  min_total := fun P' => P.min_total P'.rev
  len_ge_k := P.len_ge_k
  clean_absorbed := fun idx => by
    obtain ⟨i, hlen, hvert⟩ := P.clean_absorbed idx
    refine ⟨i, hlen, fun j => ?_⟩
    dsimp [PathPacking.rev, CleanEndpointData.rev, revChain]
    have hfin : (⟨P.packing.len i - 1 - j.val, by have := j.isLt; omega⟩ : Fin (P.packing.len i)) =
        ⟨(⟨k - 1 - j.val, by have := j.isLt; omega⟩ : Fin k).val, by have := j.isLt; omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hfin]
    exact hvert ⟨k - 1 - j.val, by have := j.isLt; omega⟩

/-! ### Packing geometry: `excess`, `remSet` (`H`), chain/nonchain arcs, and acyclicity -/

section PackingGeometry

variable [Fintype V] [DecidableEq V] {G : Digraph V} {k : ℕ} {D : CleanEndpointData G k}
variable (P : MinPathPacking G k D)

/-- Excess `d_i = |V(P_i)| - k ≥ 0` of path `P_i`. -/
def pathExcess (i : Fin (Fintype.card V / k)) : ℕ := P.packing.len i - k

/-- Total excess `D_* = ∑_i d_i`. -/
def totalExcess : ℕ := ∑ i : Fin (Fintype.card V / k), pathExcess P i

/-- Last index `K_i = |V(P_i)| - 1 = k - 1 + d_i` of path `P_i`. -/
def lastPos (i : Fin (Fintype.card V / k)) : ℕ := P.packing.len i - 1

/-- Vertex set `V(P_i)` of the `i`-th path. -/
def pathVertSet (i : Fin (Fintype.card V / k)) : Finset V :=
  Finset.univ.image (P.packing.vert i)

/-- Union `⋃_i V(P_i)` of all path vertices. -/
def allPathVerts : Finset V :=
  Finset.univ.biUnion (pathVertSet P)

/-- Remainder vertex set `H = V \ ⋃_i V(P_i)`. -/
def remSet : Finset V :=
  Finset.univ \ allPathVerts P

/-- Chain-arc predicate: an arc `(u, v)` stepping from `P_i[x]` to `P_i[x + 1]`. -/
def isChainArc (u v : V) : Prop :=
  ∃ (i : Fin (Fintype.card V / k)) (x : Fin (P.packing.len i)) (hx : x.val + 1 < P.packing.len i),
    u = P.packing.vert i x ∧ v = P.packing.vert i ⟨x.val + 1, hx⟩

/-- Nonchain-arc predicate: an arc of `G` that is not a chain arc. -/
def isNonchainArc (u v : V) : Prop :=
  G.adj u v ∧ ¬ isChainArc P u v

/-- Subtype of all nonchain arcs of `G` relative to `P`. -/
abbrev NonchainArc : Type := {e : V × V // isNonchainArc P e.1 e.2}

lemma pathVertSet_card (i : Fin (Fintype.card V / k)) :
    (pathVertSet P i).card = P.packing.len i := by
  rw [pathVertSet, Finset.card_image_of_injective _ (P.packing.nodup_intra i),
    Finset.card_univ, Fintype.card_fin]

lemma allPathVerts_card :
    (allPathVerts P).card = (Fintype.card V / k) * k + totalExcess P := by
  rw [allPathVerts, Finset.card_biUnion]
  · simp_rw [pathVertSet_card]
    have hsum : ∑ i : Fin (Fintype.card V / k), P.packing.len i =
        ∑ i : Fin (Fintype.card V / k), (k + pathExcess P i) :=
      Finset.sum_congr rfl fun i _ => by have := P.len_ge_k i; dsimp [pathExcess]; omega
    rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rfl
  · intro i _ j _ hne
    refine Finset.disjoint_left.mpr fun v h1 h2 => ?_
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨b, _, heq⟩ := Finset.mem_image.mp h2
    exact P.packing.disjoint_inter i j hne a b heq.symm

lemma totalExcess_add_remSet_card (_hk : 1 ≤ k) :
    totalExcess P + (remSet P).card = Fintype.card V % k := by
  have h1 : (remSet P).card + (allPathVerts P).card = Fintype.card V := by
    have := Finset.card_sdiff_add_card_eq_card (s := allPathVerts P) (t := Finset.univ) (Finset.subset_univ _)
    simpa [remSet] using this
  have h2 := allPathVerts_card P
  have hdiv := Nat.div_add_mod (Fintype.card V) k
  rw [mul_comm] at hdiv
  omega

lemma remSet_card_lt_k (hk : 1 ≤ k) : (remSet P).card < k := by
  have h1 := totalExcess_add_remSet_card P hk
  have h2 := Nat.mod_lt (Fintype.card V) (by omega : 0 < k)
  omega

lemma excess_add_remSet_lt_k (hk : 1 ≤ k) (i : Fin (Fintype.card V / k)) :
    pathExcess P i + (remSet P).card < k := by
  have hle : pathExcess P i ≤ totalExcess P :=
    Finset.single_le_sum (f := pathExcess P) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have h1 := totalExcess_add_remSet_card P hk
  have h2 := Nat.mod_lt (Fintype.card V) (by omega : 0 < k)
  omega

lemma two_excess_add_remSet_lt_k (hk : 1 ≤ k) {i j : Fin (Fintype.card V / k)} (hne : i ≠ j) :
    pathExcess P i + pathExcess P j + (remSet P).card < k := by
  have hsub : ({i, j} : Finset (Fin (Fintype.card V / k))) ⊆ Finset.univ := Finset.subset_univ _
  have hle : pathExcess P i + pathExcess P j ≤ totalExcess P := by
    have hsum := Finset.sum_le_sum_of_subset (f := pathExcess P) hsub
    rwa [Finset.sum_pair hne] at hsum
  have h1 := totalExcess_add_remSet_card P hk
  have h2 := Nat.mod_lt (Fintype.card V) (by omega : 0 < k)
  omega

lemma vert_mem_allPathVerts (i : Fin (Fintype.card V / k)) (x : Fin (P.packing.len i)) :
    P.packing.vert i x ∈ allPathVerts P :=
  Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩

lemma vert_not_mem_remSet (i : Fin (Fintype.card V / k)) (x : Fin (P.packing.len i)) :
    P.packing.vert i x ∉ remSet P :=
  fun h => (Finset.mem_sdiff.mp h).2 (vert_mem_allPathVerts P i x)

lemma mem_allPathVerts_iff (v : V) :
    v ∈ allPathVerts P ↔ ∃ (i : Fin (Fintype.card V / k)) (x : Fin (P.packing.len i)), v = P.packing.vert i x := by
  simp only [allPathVerts, pathVertSet, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨i, x, h⟩; exact ⟨i, x, h.symm⟩
  · rintro ⟨i, x, h⟩; exact ⟨i, x, h.symm⟩

lemma mem_remSet_iff (v : V) : v ∈ remSet P ↔ v ∉ allPathVerts P := by
  simp [remSet]

lemma isChainArc_adj {u v : V} (h : isChainArc P u v) : G.adj u v := by
  have _ : DecidableEq V := ‹DecidableEq V›
  rcases h with ⟨i, x, hx, rfl, rfl⟩
  exact P.packing.isChain i x hx

lemma isChainArc_endpoints_mem {u v : V} (h : isChainArc P u v) :
    u ∈ allPathVerts P ∧ v ∈ allPathVerts P := by
  rcases h with ⟨i, x, hx, rfl, rfl⟩
  exact ⟨vert_mem_allPathVerts P i x, vert_mem_allPathVerts P i ⟨x.val + 1, hx⟩⟩

lemma isNonchainArc_of_left_rem {u v : V} (hadj : G.adj u v) (hu : u ∈ remSet P) :
    isNonchainArc P u v :=
  ⟨hadj, fun hc => (Finset.mem_sdiff.mp hu).2 (isChainArc_endpoints_mem P hc).1⟩

lemma isNonchainArc_of_right_rem {u v : V} (hadj : G.adj u v) (hv : v ∈ remSet P) :
    isNonchainArc P u v :=
  ⟨hadj, fun hc => (Finset.mem_sdiff.mp hv).2 (isChainArc_endpoints_mem P hc).2⟩

lemma allPathVerts_rev : allPathVerts P.rev = allPathVerts P := by
  ext v
  simp only [mem_allPathVerts_iff, MinPathPacking.rev, PathPacking.rev, revChain]
  constructor
  · rintro ⟨i, x, rfl⟩; exact ⟨i, _, rfl⟩
  · rintro ⟨i, x, rfl⟩
    refine ⟨i, ⟨P.packing.len i - 1 - x.val, by have := x.isLt; omega⟩, ?_⟩
    congr 1; exact Fin.ext (by have := x.isLt; dsimp; omega)

lemma remSet_rev : remSet P.rev = remSet P := by
  simp [remSet, allPathVerts_rev]

omit [DecidableEq V] in
lemma isChainArc_rev_iff (u v : V) : isChainArc P.rev u v ↔ isChainArc P v u := by
  have hlen : ∀ i, P.rev.packing.len i = P.packing.len i := fun _ => rfl
  constructor
  · rintro ⟨i, x, hx, rfl, rfl⟩
    have hx' : x.val + 1 < P.packing.len i := by simpa only [hlen] using hx
    dsimp [MinPathPacking.rev, PathPacking.rev, revChain]
    refine ⟨i, ⟨P.packing.len i - 1 - (x.val + 1), by omega⟩, by dsimp; omega, rfl, ?_⟩
    congr 1; exact Fin.ext (by dsimp; omega)
  · rintro ⟨i, x, hx, rfl, rfl⟩
    have hx1 : P.packing.len i - 1 - (x.val + 1) < P.rev.packing.len i := by rw [hlen]; omega
    have hx2 : P.packing.len i - 1 - (x.val + 1) + 1 < P.rev.packing.len i := by rw [hlen]; omega
    refine ⟨i, ⟨P.packing.len i - 1 - (x.val + 1), hx1⟩, hx2, ?_, ?_⟩
    · dsimp [MinPathPacking.rev, PathPacking.rev, revChain]
      congr 1; exact Fin.ext (by dsimp; omega)
    · dsimp [MinPathPacking.rev, PathPacking.rev, revChain]
      congr 1; exact Fin.ext (by dsimp; omega)

open Classical in
/-- Exact edge decomposition: `|E(G)| = r(k - 1) + D_* + |NonchainArc|`. -/
lemma edgeCount_eq_chain_add_nonchain (hk : 1 ≤ k) :
    G.edgeCount = (Fintype.card V / k) * (k - 1) + totalExcess P +
      (Finset.univ.filter fun e : V × V => isNonchainArc P e.1 e.2).card := by
  let E_all := Finset.univ.filter fun e : V × V => G.adj e.1 e.2
  let E_ch := Finset.univ.filter fun e : V × V => isChainArc P e.1 e.2
  let E_nc := Finset.univ.filter fun e : V × V => isNonchainArc P e.1 e.2
  have hunion : E_all = E_ch ∪ E_nc := by
    ext ⟨u, v⟩
    simp only [E_all, E_ch, E_nc, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    simp only [isNonchainArc]
    constructor
    · intro h; by_cases hc : isChainArc P u v
      · exact Or.inl hc
      · exact Or.inr ⟨h, hc⟩
    · rintro (hc | ⟨h, _⟩)
      · exact isChainArc_adj P hc
      · exact h
  have hdisj : Disjoint E_ch E_nc :=
    Finset.disjoint_left.mpr fun e h1 h2 => (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2
  have hch_card : E_ch.card = (Fintype.card V / k) * (k - 1) + totalExcess P := by
    let S := (Finset.univ : Finset (Fin (Fintype.card V / k))).biUnion fun i =>
      (Finset.univ : Finset (Fin (P.packing.len i - 1))).image fun x =>
        (P.packing.vert i ⟨x.val, by have := x.isLt; omega⟩,
         P.packing.vert i ⟨x.val + 1, by have := x.isLt; omega⟩)
    have hEq : E_ch = S := by
      ext ⟨u, v⟩
      simp only [E_ch, S, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_biUnion, Finset.mem_image]
      simp only [isChainArc]
      constructor
      · rintro ⟨i, x, hx, rfl, rfl⟩
        exact ⟨i, ⟨x.val, by omega⟩, rfl⟩
      · rintro ⟨i, x, h⟩
        rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact ⟨i, ⟨x.val, by have := x.isLt; omega⟩, by have := x.isLt; dsimp; omega, rfl, rfl⟩
    rw [hEq, Finset.card_biUnion]
    · have hterm : ∀ i : Fin (Fintype.card V / k),
          ((Finset.univ : Finset (Fin (P.packing.len i - 1))).image fun x =>
            (P.packing.vert i ⟨x.val, by have := x.isLt; omega⟩,
             P.packing.vert i ⟨x.val + 1, by have := x.isLt; omega⟩)).card =
          (k - 1) + pathExcess P i := by
        intro i
        rw [Finset.card_image_of_injective]
        · rw [Finset.card_univ, Fintype.card_fin]
          have := P.len_ge_k i; dsimp [pathExcess]; omega
        · intro a b hab
          have h1 := congrArg Fin.val (P.packing.nodup_intra i (congrArg Prod.fst hab))
          dsimp at h1; exact Fin.ext h1
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      rfl
    · intro i _ j _ hne
      refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨b, _, heq⟩ := Finset.mem_image.mp h2
      exact P.packing.disjoint_inter i j hne _ _ (congrArg Prod.fst heq).symm
  have hEall : G.edgeCount = E_all.card := rfl
  rw [hEall, hunion, Finset.card_union_of_disjoint hdisj, hch_card]

/-! ### Acyclicity of `G[H]` and existence of prefixes and suffixes -/

/-- Any walk all of whose vertices lie in `H = remSet P` has `Nodup` support and length `< |H|`. -/
lemma walk_in_remSet_nodup (hk : 2 ≤ k) (hgeo : G.IsKGeodetic k)
    {u v : V} (w : G.Walk u v) (hH : ∀ z ∈ w.support, z ∈ remSet P) :
    w.support.Nodup ∧ w.length < (remSet P).card := by
  have hlt_k : (remSet P).card < k := remSet_card_lt_k P (by omega)
  have hnodup : w.support.Nodup := by
    by_contra hdup
    -- Induct on `w` to extract a minimal positive-length closed walk inside `remSet P` with nodup prefix!
    suffices hcyc : ∀ {a b : V} (q : G.Walk a b), (∀ z ∈ q.support, z ∈ remSet P) →
        ¬ q.support.Nodup → False from hcyc w hH hdup
    intro a b q
    induction q with
    | nil => intro _ hnd; exact hnd (List.nodup_singleton _)
    | cons hadj r ih =>
        rename_i x y z
        intro hqH hnd
        have hrH : ∀ t ∈ r.support, t ∈ remSet P := fun t ht => hqH t (List.mem_cons_of_mem _ ht)
        by_cases hrnd : r.support.Nodup
        · -- Then `x ∈ r.support`! Splitting `r` at `x` gives a closed walk `c : G.Walk x x`
          -- of length `1 ≤ c.length ≤ r.support.length ≤ (remSet P).card < k`!
          have hx_in : x ∈ r.support := by
            by_contra hnot; exact hnd (List.nodup_cons.mpr ⟨hnot, hrnd⟩)
          obtain ⟨r₁, r₂, happ⟩ := Walk.split_at_support r hx_in
          have hr_len : r.support.length ≤ (remSet P).card := by
            have := List.toFinset_card_of_nodup hrnd
            have hsub : r.support.toFinset ⊆ remSet P := fun t ht => hrH t (List.mem_toFinset.mp ht)
            have hle := Finset.card_le_card hsub
            omega
          have hr1_le : r₁.length + 1 ≤ r.length + 1 := by
            have := congrArg Walk.length happ; rw [Walk.length_append] at this; omega
          have hr_slen := r.length_support
          let cyc : G.Walk x x := .cons hadj r₁
          exact hgeo.no_closed_walk cyc (by simp [cyc, Walk.length])
            (by dsimp [cyc]; simp only [Walk.length]; omega)
        · exact ih hrH hrnd
  refine ⟨hnodup, ?_⟩
  have hcard := List.toFinset_card_of_nodup hnodup
  have hsub : w.support.toFinset ⊆ remSet P := fun t ht => hH t (List.mem_toFinset.mp ht)
  have hle := Finset.card_le_card hsub
  have hsl := w.length_support
  omega

/-- Every `w ∈ H` admits a positive-length walk from some `(i, x)` on `P_i` to `w`
    with all internal vertices in `H`. -/
lemma exists_prefix_in_H (hk : 2 ≤ k) (hgeo : G.IsKGeodetic k) (hdeg : G.NoSourceNoSink)
    {w : V} (hw : w ∈ remSet P) :
    ∃ (i : Fin (Fintype.card V / k)) (x : Fin (P.packing.len i)) (π : G.Walk (P.packing.vert i x) w),
      1 ≤ π.length ∧ ∀ z ∈ π.internalVerts, z ∈ remSet P := by
  classical
  let S : Finset ℕ := (Finset.range ((remSet P).card + 1)).filter fun m =>
    ∃ (u : V) (q : G.Walk u w), q.length = m ∧ ∀ z ∈ q.support, z ∈ remSet P
  have hSne : S.Nonempty := by
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _), w, .nil, rfl, ?_⟩⟩
    intro z hz; simp [Walk.support] at hz; subst hz; exact hw
  let M := S.max' hSne
  obtain ⟨u, q, hqlen, hqH⟩ := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
  obtain ⟨p, hp_adj⟩ := hdeg.2 u
  have hp_not_H : p ∉ remSet P := by
    intro hpH
    let q' : G.Walk p w := .cons hp_adj q
    have hq'H : ∀ z ∈ q'.support, z ∈ remSet P := fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact hpH
      · exact hqH z hz'
    have hlt := (walk_in_remSet_nodup P hk hgeo q' hq'H).2
    have hq'len : q'.length = M + 1 := by
      change q.length + 1 = M + 1; rw [hqlen]
    have hmem : M + 1 ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), p, q', hq'len, hq'H⟩
    have hle := Finset.le_max' S (M + 1) hmem
    omega
  obtain ⟨i, x, rfl⟩ := (mem_allPathVerts_iff P p).mp (by
    simpa [remSet] using hp_not_H)
  refine ⟨i, x, .cons hp_adj q, by simp [Walk.length], fun z hz => ?_⟩
  cases q with
  | nil => simp [Walk.internalVerts] at hz
  | cons h₂ r =>
      have hzm : z ∈ (Walk.cons h₂ r).support := by
        simp only [Walk.internalVerts, List.mem_cons] at hz
        rcases hz with rfl | hz'
        · exact Walk.head_mem_support _
        · exact Walk.mem_support_of_mem_internalVerts _ hz'
      exact hqH z hzm

/-- Dual: every `w ∈ H` admits a positive-length walk from `w` to some `(j, y)` on `P_j`
    with all internal vertices in `H`. -/
lemma exists_suffix_in_H (hk : 2 ≤ k) (hgeo : G.IsKGeodetic k) (hdeg : G.NoSourceNoSink)
    {w : V} (hw : w ∈ remSet P) :
    ∃ (j : Fin (Fintype.card V / k)) (y : Fin (P.packing.len j)) (σ : G.Walk w (P.packing.vert j y)),
      1 ≤ σ.length ∧ ∀ z ∈ σ.internalVerts, z ∈ remSet P := by
  have hw' : w ∈ remSet P.rev := by rwa [remSet_rev]
  obtain ⟨j, y', π, hlen, hH⟩ := exists_prefix_in_H P.rev hk hgeo.rev hdeg.rev hw'
  have hy'_lt : y'.val < P.packing.len j := y'.isLt
  let y : Fin (P.packing.len j) := ⟨P.packing.len j - 1 - y'.val, by omega⟩
  have hveq : P.rev.packing.vert j y' = P.packing.vert j y := rfl
  let πr : G.Walk w (P.rev.packing.vert j y') := π.reverse
  have hπr_len : πr.length = π.length := π.length_reverse
  have hπr_int : πr.internalVerts = π.internalVerts.reverse := π.internalVerts_reverse
  refine ⟨j, y, Walk.castEnd hveq πr, by rw [Walk.length_castEnd, hπr_len]; exact hlen,
    fun z hz => ?_⟩
  rw [Walk.internalVerts_castEnd, hπr_int, List.mem_reverse] at hz
  have := hH z hz
  rwa [remSet_rev] at this

/-! ### Routes, Step 4.2 position inequalities `(9)` & `(10)`, low points, and high points -/

/-- A route relative to `P`: a positive-length walk of nonchain arcs from `(i, x)` on `P_i`
    to `(j, y)` on `P_j`, with all internal vertices in `H = remSet P`. -/
structure Route where
  startIdx : Fin (Fintype.card V / k)
  startPos : Fin (P.packing.len startIdx)
  endIdx : Fin (Fintype.card V / k)
  endPos : Fin (P.packing.len endIdx)
  walk : G.Walk (P.packing.vert startIdx startPos) (P.packing.vert endIdx endPos)
  pos_len : 1 ≤ walk.length
  single_nonchain : walk.length = 1 →
    isNonchainArc P (P.packing.vert startIdx startPos) (P.packing.vert endIdx endPos)
  internals_in_H : ∀ z ∈ walk.internalVerts, z ∈ remSet P

/-- Reverse a route of `P` to a route of `P.rev`. -/
def Route.rev (γ : Route P) : Route P.rev where
  startIdx := γ.endIdx
  startPos := ⟨P.packing.len γ.endIdx - 1 - γ.endPos.val,
    by change _ < P.packing.len γ.endIdx; have := γ.endPos.isLt; omega⟩
  endIdx := γ.startIdx
  endPos := ⟨P.packing.len γ.startIdx - 1 - γ.startPos.val,
    by change _ < P.packing.len γ.startIdx; have := γ.startPos.isLt; omega⟩
  walk :=
    have h1 : P.packing.vert γ.endIdx γ.endPos =
        P.rev.packing.vert γ.endIdx ⟨P.packing.len γ.endIdx - 1 - γ.endPos.val,
          by change _ < P.packing.len γ.endIdx; have := γ.endPos.isLt; omega⟩ := by
      dsimp [MinPathPacking.rev, PathPacking.rev, revChain]
      congr 1; exact Fin.ext (by have := γ.endPos.isLt; dsimp; omega)
    have h2 : P.packing.vert γ.startIdx γ.startPos =
        P.rev.packing.vert γ.startIdx ⟨P.packing.len γ.startIdx - 1 - γ.startPos.val,
          by change _ < P.packing.len γ.startIdx; have := γ.startPos.isLt; omega⟩ := by
      dsimp [MinPathPacking.rev, PathPacking.rev, revChain]
      congr 1; exact Fin.ext (by have := γ.startPos.isLt; dsimp; omega)
    Walk.castEnd h2 (Walk.castStart h1 γ.walk.reverse)
  pos_len := by rw [Walk.length_castEnd, Walk.length_castStart, Walk.length_reverse]; exact γ.pos_len
  single_nonchain := fun hlen => by
    rw [Walk.length_castEnd, Walk.length_castStart, Walk.length_reverse] at hlen
    have hnc := γ.single_nonchain hlen
    have h1 : P.rev.packing.vert γ.endIdx ⟨P.packing.len γ.endIdx - 1 - γ.endPos.val,
        by change _ < P.packing.len γ.endIdx; have := γ.endPos.isLt; omega⟩ =
        P.packing.vert γ.endIdx γ.endPos := by
      dsimp [MinPathPacking.rev, PathPacking.rev, revChain]
      congr 1; exact Fin.ext (by have := γ.endPos.isLt; dsimp; omega)
    have h2 : P.rev.packing.vert γ.startIdx ⟨P.packing.len γ.startIdx - 1 - γ.startPos.val,
        by change _ < P.packing.len γ.startIdx; have := γ.startPos.isLt; omega⟩ =
        P.packing.vert γ.startIdx γ.startPos := by
      dsimp [MinPathPacking.rev, PathPacking.rev, revChain]
      congr 1; exact Fin.ext (by have := γ.startPos.isLt; dsimp; omega)
    rw [h1, h2]
    exact ⟨hnc.1, fun hc => hnc.2 ((isChainArc_rev_iff P _ _).mp hc)⟩
  internals_in_H := fun z hz => by
    rw [Walk.internalVerts_castEnd, Walk.internalVerts_castStart, Walk.internalVerts_reverse,
      List.mem_reverse] at hz
    rw [remSet_rev]
    exact γ.internals_in_H z hz

omit [DecidableEq V] in
private lemma packing_vert_congr {i₁ i₂ : Fin (Fintype.card V / k)} (hi : i₁ = i₂)
    (a₁ : Fin (P.packing.len i₁)) (a₂ : Fin (P.packing.len i₂)) (ha : a₁.val = a₂.val) :
    P.packing.vert i₁ a₁ = P.packing.vert i₂ a₂ := by
  subst hi; exact congrArg (P.packing.vert i₁) (Fin.ext ha)

omit [DecidableEq V] in
private lemma chain_walk_arcs_are_chain (i : Fin (Fintype.card V / k))
    (a b : Fin (P.packing.len i)) (hab : a.val ≤ b.val) :
    ∀ e ∈ ((P.packing.isChain i).walk a b hab).arcs, isChainArc P e.1 e.2 := by
  have haux : ∀ (d : ℕ) (a' : Fin (P.packing.len i)) (hd : a'.val + d = b.val),
      ∀ e ∈ (IsChain.walkAux (P.packing.isChain i) d a' (by have := b.isLt; omega)).arcs, isChainArc P e.1 e.2 := by
    intro d; induction d with
    | zero => intro _ _ _ he; simp [IsChain.walkAux, Walk.arcs, Walk.arcs_castEnd] at he
    | succ d ih =>
        intro a' hd e he
        simp only [IsChain.walkAux, Walk.arcs, Walk.arcs_castEnd, List.mem_cons] at he
        rcases he with rfl | he'
        · exact ⟨i, a', by have := b.isLt; omega, rfl, rfl⟩
        · exact ih ⟨a'.val + 1, by have := b.isLt; omega⟩ (by dsimp; omega) e he'
  intro e he
  unfold IsChain.walk at he
  rw [Walk.arcs_castEnd] at he
  exact haux (b.val - a.val) a (by omega) e he

/-- Every arc of a route is a nonchain arc. -/
lemma Route.arcs_nonchain (γ : Route P) {e : V × V} (he : e ∈ γ.walk.arcs) :
    isNonchainArc P e.1 e.2 := by
  have hadj : G.adj e.1 e.2 := γ.walk.arcs_adj he
  by_cases h1 : γ.walk.length = 1
  · have hsingle : ∀ {u v : V} (w : G.Walk u v), w.length = 1 → e ∈ w.arcs → e = (u, v) := by
      intro u v w hw hew
      cases w with
      | nil => simp [Walk.length] at hw
      | cons _ r =>
          cases r with
          | nil => simp only [Walk.arcs, List.mem_singleton] at hew; exact hew
          | cons _ _ => simp [Walk.length] at hw
    have heq := hsingle γ.walk h1 he
    rw [heq]; exact γ.single_nonchain h1
  · -- Length ≥ 2: every arc has at least one endpoint in `γ.walk.internalVerts ⊆ remSet P`!
    have haux : ∀ {u v : V} (p : G.Walk u v), 2 ≤ p.length →
        (∀ z ∈ p.internalVerts, z ∈ remSet P) →
        ∀ a ∈ p.arcs, a.1 ∈ remSet P ∨ a.2 ∈ remSet P := by
      intro u v p hp hH a ha
      induction p with
      | nil => simp [Walk.length] at hp
      | @cons x y _ h₁ r ih =>
          cases r with
          | nil => simp [Walk.length] at hp
          | cons h₂ r₂ =>
              have hyH : y ∈ remSet P := hH y (by simp [Walk.internalVerts])
              rw [Walk.arcs, List.mem_cons] at ha
              rcases ha with rfl | ha'
              · exact Or.inr hyH
              · cases r₂ with
                | nil =>
                    simp only [Walk.arcs, List.mem_cons, List.not_mem_nil, or_false] at ha'
                    rw [ha']; exact Or.inl hyH
                | cons h₃ r₃ =>
                    exact ih (by simp [Walk.length]) (fun t ht => hH t (List.mem_cons_of_mem _ ht)) ha'
    have h2 : 2 ≤ γ.walk.length := by have := γ.pos_len; omega
    rcases haux γ.walk h2 γ.internals_in_H e he with hL | hR
    · exact isNonchainArc_of_left_rem P hadj hL
    · exact isNonchainArc_of_right_rem P hadj hR

/-- Every route has `Nodup` internal vertices and length `ℓ ≤ |H| + 1 ≤ k`. -/
lemma Route.internalVerts_nodup_and_length (hk : 2 ≤ k) (hgeo : G.IsKGeodetic k) (γ : Route P) :
    γ.walk.internalVerts.Nodup ∧ γ.walk.length ≤ (remSet P).card + 1 ∧ γ.walk.length ≤ k := by
  have hlt_k : (remSet P).card < k := remSet_card_lt_k P (by omega)
  have haux : ∀ {u v : V} (w : G.Walk u v), 1 ≤ w.length →
      (∀ z ∈ w.internalVerts, z ∈ remSet P) →
      w.internalVerts.Nodup ∧ w.length ≤ (remSet P).card + 1 ∧ w.length ≤ k := by
    intro u v w hwpos hwH
    cases w with
    | nil => simp [Walk.length] at hwpos
    | cons hadj r =>
        cases r with
        | nil =>
            refine ⟨List.nodup_nil, by simp [Walk.length], by simp [Walk.length]; omega⟩
        | cons h₂ r₂ =>
            obtain ⟨w_end, q, hlast, hqeq, hqlen⟩ := Walk.split_last (.cons h₂ r₂) (by simp [Walk.length])
            have hqsupp : q.support = (Walk.cons hadj (.cons h₂ r₂)).internalVerts := by
              have h1 := congrArg Walk.support hqeq
              rw [Walk.support_append_single] at h1
              have h2 := (Walk.cons hadj (.cons h₂ r₂)).support_eq_internalVerts (by simp [Walk.length])
              rw [Walk.support, List.cons.injEq] at h2
              have h3 : q.support ++ [v] =
                  (Walk.cons hadj (.cons h₂ r₂)).internalVerts ++ [v] := by
                rw [← h1, h2.2]
              exact List.append_inj_left' h3 rfl
            have hqH : ∀ z ∈ q.support, z ∈ remSet P := fun z hz => by
              rw [hqsupp] at hz; exact hwH z hz
            obtain ⟨hnd, hql⟩ := walk_in_remSet_nodup P hk hgeo q hqH
            rw [hqsupp] at hnd
            have hlen_eq : (Walk.cons hadj (.cons h₂ r₂)).length = q.length + 2 := by
              simp only [Walk.length] at hqlen ⊢; omega
            exact ⟨hnd, by omega, by omega⟩
  exact haux γ.walk γ.pos_len γ.internals_in_H

/-- Step 4.2, Inequality `(9)`: Every route of length `ℓ` from `(i, x)` to `(j, y)` satisfies
    `y < k`, `k - ℓ ≤ x`, `d_i ≤ x`, and `y ≤ d_j + ℓ - 1`. -/
lemma Route.pos_bounds (hk : 2 ≤ k) (hgeo : G.IsKGeodetic k) (γ : Route P) :
    γ.endPos.val < k ∧ k ≤ γ.startPos.val + γ.walk.length ∧
    pathExcess P γ.startIdx ≤ γ.startPos.val ∧
    γ.endPos.val ≤ pathExcess P γ.endIdx + γ.walk.length - 1 := by
  have hlen_le_h : γ.walk.length ≤ (remSet P).card + 1 := (γ.internalVerts_nodup_and_length P hk hgeo).2.1
  have hpos : 1 ≤ γ.walk.length := γ.pos_len
  -- Subclaim 1: if `y < k`, then `k ≤ x + ℓ` by (P1)!
  have hsub1 : γ.endPos.val < k → k ≤ γ.startPos.val + γ.walk.length := by
    intro hy_lt
    by_contra hlt; push Not at hlt
    let w1 : G.Walk (P.packing.vert γ.startIdx ⟨0, P.packing.pos _⟩) (P.packing.vert γ.endIdx γ.endPos) :=
      ((P.packing.isChain γ.startIdx).walk ⟨0, P.packing.pos _⟩ γ.startPos (Nat.zero_le _)).append γ.walk
    let w2 : G.Walk (P.packing.vert γ.endIdx ⟨0, P.packing.pos _⟩) (P.packing.vert γ.endIdx γ.endPos) :=
      (P.packing.isChain γ.endIdx).walk ⟨0, P.packing.pos _⟩ γ.endPos (Nat.zero_le _)
    have hw1_len : w1.length ≤ k - 1 := by
      dsimp [w1]; rw [Walk.length_append, IsChain.walk_length]; dsimp; omega
    have hw2_len : w2.length ≤ k - 1 := by
      dsimp [w2]; rw [IsChain.walk_length]; dsimp; omega
    have hstart_eq := D.hP1 _ (P.packing.start_mem γ.startIdx) _ (P.packing.start_mem γ.endIdx) _
      ⟨w1, hw1_len⟩ ⟨w2, hw2_len⟩
    have hij : γ.startIdx = γ.endIdx := by
      by_contra hne; exact P.packing.disjoint_inter _ _ hne _ _ hstart_eq
    -- Then `w1` and `w2` are two walks of length ≤ k - 1 from the same start to the same end,
    -- hence `w1 = w2` by `hgeo`; yet `w1.arcs` contains a nonchain arc while `w2.arcs` has only chain arcs!
    have hweq : Walk.castStart hstart_eq w1 = w2 :=
      hgeo _ _ _ _ (by rw [Walk.length_castStart]; omega) (by omega)
    -- First arc of `γ.walk` is in `w1.arcs` and is nonchain, whereas every arc of `w2.arcs` is chain!
    have hne_arcs : γ.walk.arcs ≠ [] := by
      intro hemp; have := γ.walk.length_arcs; rw [hemp] at this; simp at this; omega
    obtain ⟨e0, es, hes⟩ := List.exists_cons_of_ne_nil hne_arcs
    have he0_in_w1 : e0 ∈ (Walk.castStart hstart_eq w1).arcs := by
      rw [Walk.arcs_castStart]; dsimp [w1]; rw [Walk.arcs_append, hes]
      exact List.mem_append_right _ (List.mem_cons_self ..)
    rw [hweq] at he0_in_w1
    have hch := chain_walk_arcs_are_chain P γ.endIdx ⟨0, P.packing.pos _⟩ γ.endPos (Nat.zero_le _) e0 he0_in_w1
    have hnc := γ.arcs_nonchain P (by rw [hes]; exact List.mem_cons_self ..)
    exact hnc.2 hch
  -- Subclaim 2: if `d_i ≤ x`, then `y ≤ d_j + ℓ - 1` by (P2)!
  have hsub2 : pathExcess P γ.startIdx ≤ γ.startPos.val →
      γ.endPos.val ≤ pathExcess P γ.endIdx + γ.walk.length - 1 := by
    intro hx_ge
    by_contra hgt; push Not at hgt
    let w1 : G.Walk (P.packing.vert γ.startIdx γ.startPos) (P.packing.vert γ.endIdx ⟨P.packing.len γ.endIdx - 1, Nat.sub_lt (P.packing.pos _) Nat.one_pos⟩) :=
      γ.walk.append ((P.packing.isChain γ.endIdx).walk γ.endPos ⟨P.packing.len γ.endIdx - 1, Nat.sub_lt (P.packing.pos _) Nat.one_pos⟩ (by have := γ.endPos.isLt; dsimp; omega))
    let w2 : G.Walk (P.packing.vert γ.startIdx γ.startPos) (P.packing.vert γ.startIdx ⟨P.packing.len γ.startIdx - 1, Nat.sub_lt (P.packing.pos _) Nat.one_pos⟩) :=
      (P.packing.isChain γ.startIdx).walk γ.startPos ⟨P.packing.len γ.startIdx - 1, Nat.sub_lt (P.packing.pos _) Nat.one_pos⟩ (by have := γ.startPos.isLt; dsimp; omega)
    have hlen_j := P.len_ge_k γ.endIdx
    have hlen_i := P.len_ge_k γ.startIdx
    have hw1_len : w1.length ≤ k - 1 := by
      dsimp [w1, pathExcess] at hgt ⊢; rw [Walk.length_append, IsChain.walk_length]; dsimp; omega
    have hw2_len : w2.length ≤ k - 1 := by
      dsimp [w2, pathExcess] at hx_ge ⊢; rw [IsChain.walk_length]; dsimp; omega
    have hend_eq := D.hP2 _ (P.packing.end_mem γ.endIdx) _ (P.packing.end_mem γ.startIdx) _
      ⟨w1, hw1_len⟩ ⟨w2, hw2_len⟩
    have hweq : Walk.castEnd hend_eq w1 = w2 :=
      hgeo _ _ _ _ (by rw [Walk.length_castEnd]; omega) (by omega)
    have hne_arcs : γ.walk.arcs ≠ [] := by
      intro hemp; have := γ.walk.length_arcs; rw [hemp] at this; simp at this; omega
    obtain ⟨e0, es, hes⟩ := List.exists_cons_of_ne_nil hne_arcs
    have he0_in_w1 : e0 ∈ (Walk.castEnd hend_eq w1).arcs := by
      rw [Walk.arcs_castEnd]; dsimp [w1]; rw [Walk.arcs_append, hes]
      exact List.mem_append_left _ (List.mem_cons_self ..)
    rw [hweq] at he0_in_w1
    exact (γ.arcs_nonchain P (by rw [hes]; exact List.mem_cons_self ..)).2
      (chain_walk_arcs_are_chain P γ.startIdx _ _ _ e0 he0_in_w1)
  -- Now prove `y < k` by contradiction!
  have hy_lt : γ.endPos.val < k := by
    by_contra hy_ge; push Not at hy_ge
    have hd_j_h : pathExcess P γ.endIdx + (remSet P).card < k := excess_add_remSet_lt_k P (by omega) γ.endIdx
    -- `y ≥ k ≥ d_j + h + 1 ≥ d_j + ℓ`, so `hsub2` forces `x < d_i`!
    have hx_lt : γ.startPos.val < pathExcess P γ.startIdx := by
      by_contra hx_ge; push Not at hx_ge
      have := hsub2 hx_ge; omega
    by_cases hij : γ.startIdx = γ.endIdx
    · -- Same path: replace segment `(i, x) .. (i, y)` by shorter route `γ.walk` through `H`,
      -- contradicting `P.min_total`!
      have hshort : γ.walk.length < γ.endPos.val - γ.startPos.val := by
        have hd_i_h : pathExcess P γ.startIdx + (remSet P).card < k := excess_add_remSet_lt_k P (by omega) γ.startIdx
        omega
      -- Build strictly shorter `PathPacking` by replacing path `γ.startIdx` with `P_i[0..x] ++ γ.walk ++ P_i[y..K_i]`!
      let i := γ.startIdx
      have hy_pos : γ.endPos.val < P.packing.len i := by dsimp [i]; rw [hij]; exact γ.endPos.isLt
      let yFin : Fin (P.packing.len i) := ⟨γ.endPos.val, hy_pos⟩
      have hy_eq : P.packing.vert γ.endIdx γ.endPos = P.packing.vert i yFin :=
        packing_vert_congr P hij.symm γ.endPos yFin rfl
      let w_new : G.Walk (P.packing.vert i ⟨0, P.packing.pos i⟩)
          (P.packing.vert i ⟨P.packing.len i - 1, Nat.sub_lt (P.packing.pos i) Nat.one_pos⟩) :=
        (((P.packing.isChain i).walk ⟨0, P.packing.pos i⟩ γ.startPos (Nat.zero_le _)).append
          (Walk.castEnd hy_eq γ.walk)).append
          ((P.packing.isChain i).walk yFin ⟨P.packing.len i - 1, Nat.sub_lt (P.packing.pos i) Nat.one_pos⟩ (by dsimp [yFin]; omega))
      have hw_new_len : w_new.length + 1 < P.packing.len i := by
        dsimp [w_new]
        rw [Walk.length_append, Walk.length_append, Walk.length_castEnd,
          IsChain.walk_length, IsChain.walk_length]
        dsimp [yFin]; omega
      -- All vertices of `w_new` lie in `V(P_i) ∪ remSet P`, hence disjoint from every `P_j` (`j ≠ i`)!
      have hw_new_sub : ∀ z ∈ w_new.support, z ∈ pathVertSet P i ∨ z ∈ remSet P := by
        have hmem_app : ∀ {a b c : V} (r₁ : G.Walk a b) (r₂ : G.Walk b c) (z : V),
            z ∈ (r₁.append r₂).support → z ∈ r₁.support ∨ z ∈ r₂.support := by
          intro a b c r₁ r₂ z hz
          induction r₁ with
          | nil => exact Or.inr hz
          | cons _ _ ih =>
              rcases List.mem_cons.mp hz with rfl | hz'
              · exact Or.inl (List.mem_cons_self ..)
              · rcases ih r₂ hz' with h1 | h2
                · exact Or.inl (List.mem_cons_of_mem _ h1)
                · exact Or.inr h2
        intro z hz
        rcases hmem_app _ _ z hz with hz12 | hz3
        · rcases hmem_app _ _ z hz12 with hz1 | hz2
          · obtain ⟨c, _, _, rfl⟩ := (P.packing.isChain i).mem_support_walk _ _ _ z hz1
            exact Or.inl (Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩)
          · rw [Walk.support_castEnd, γ.walk.support_eq_internalVerts γ.pos_len] at hz2
            rcases List.mem_cons.mp hz2 with rfl | hz2'
            · exact Or.inl (Finset.mem_image.mpr ⟨γ.startPos, Finset.mem_univ _, rfl⟩)
            · rcases List.mem_append.mp hz2' with hzint | hzend
              · exact Or.inr (γ.internals_in_H z hzint)
              · simp only [List.mem_singleton] at hzend; subst hzend
                rw [hy_eq]
                exact Or.inl (Finset.mem_image.mpr ⟨yFin, Finset.mem_univ _, rfl⟩)
        · obtain ⟨c, _, _, rfl⟩ := (P.packing.isChain i).mem_support_walk _ _ _ z hz3
          exact Or.inl (Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩)
      -- Truncate `w_new` to a simple walk `q_new` (still strictly shorter than `P.packing.len i - 1`!)
      have hsimple : ∃ q : G.Walk (P.packing.vert i ⟨0, P.packing.pos i⟩)
          (P.packing.vert i ⟨P.packing.len i - 1, Nat.sub_lt (P.packing.pos i) Nat.one_pos⟩),
          q.support.Nodup ∧ (∀ z ∈ q.support, z ∈ w_new.support) ∧ q.length ≤ w_new.length := by
        have haux : ∀ {a b : V} (p : G.Walk a b),
            ∃ q : G.Walk a b, q.support.Nodup ∧ (∀ z ∈ q.support, z ∈ p.support) ∧ q.length ≤ p.length := by
          intro a b p
          induction p with
          | nil => exact ⟨.nil, List.nodup_singleton _, fun _ h => h, le_rfl⟩
          | cons h p' ih =>
              rename_i a₁ a₂ a₃
              obtain ⟨q, hnd, hsub, hql⟩ := ih
              by_cases ha : a₁ ∈ q.support
              · obtain ⟨_, q₂, happ⟩ := Walk.split_at_support q ha
                have hq2_sub : ∀ z ∈ q₂.support, z ∈ q.support := fun z hz => by
                  rw [← happ]
                  have : ∀ {x y w : V} (r₁ : G.Walk x y) (r₂ : G.Walk y w), z ∈ r₂.support → z ∈ (r₁.append r₂).support := by
                    intro x y w r₁ r₂ hzr; induction r₁ with
                    | nil => exact hzr
                    | cons _ _ ihr => exact List.mem_cons_of_mem _ (ihr r₂ hzr)
                  exact this _ _ hz
                have hq2_nd : q₂.support.Nodup := by
                  have hsubl : List.Sublist q₂.support q.support := by
                    rw [← happ]
                    have : ∀ {x y w : V} (r₁ : G.Walk x y) (r₂ : G.Walk y w), List.Sublist r₂.support (r₁.append r₂).support := by
                      intro x y w r₁ r₂; induction r₁ with
                      | nil => exact List.Sublist.refl _
                      | cons _ _ ihr => exact List.Sublist.cons _ (ihr r₂)
                    exact this _ _
                  exact hnd.sublist hsubl
                have hq2_len : q₂.length ≤ q.length := by
                  have := congrArg Walk.length happ; rw [Walk.length_append] at this; omega
                exact ⟨q₂, hq2_nd, fun z hz => List.mem_cons_of_mem _ (hsub z (hq2_sub z hz)),
                  by simp [Walk.length]; omega⟩
              · exact ⟨.cons h q, List.nodup_cons.mpr ⟨ha, hnd⟩,
                  fun z hz => by
                    rcases List.mem_cons.mp hz with rfl | hz'
                    · exact List.mem_cons_self ..
                    · exact List.mem_cons_of_mem _ (hsub z hz'),
                  by simp [Walk.length]; omega⟩
        exact haux w_new
      obtain ⟨q, hqnd, hqsub, hqlen⟩ := hsimple
      -- Turn `q` into a `Fin (q.length + 1) → V` chain via `Walk.support.get`!
      let qVert : Fin (q.length + 1) → V := fun t => q.support.get ⟨t.val, by rw [q.length_support]; exact t.isLt⟩
      have hqVert_zero : qVert ⟨0, Nat.succ_pos _⟩ = P.packing.vert i ⟨0, P.packing.pos i⟩ := by
        have hzero : ∀ {a b : V} (r : G.Walk a b),
            r.support.get ⟨0, by rw [r.length_support]; exact Nat.succ_pos _⟩ = a := by
          intro a b r; cases r <;> rfl
        exact hzero q
      have hqVert_last : qVert ⟨q.length, Nat.lt_succ_self _⟩ =
          P.packing.vert i ⟨P.packing.len i - 1, Nat.sub_lt (P.packing.pos i) Nat.one_pos⟩ := by
        have hlast : ∀ {a b : V} (r : G.Walk a b),
            r.support.get ⟨r.length, by rw [r.length_support]; exact Nat.lt_succ_self _⟩ = b := by
          intro a b r; induction r with
          | nil => rfl
          | cons _ r' ih => exact ih
        exact hlast q
      have hqVert_chain : IsChain G (q.length + 1) qVert := by
        have hch : ∀ {a b : V} (r : G.Walk a b) (t : Fin (r.length + 1)) (ht : t.val + 1 < r.length + 1),
            G.adj (r.support.get ⟨t.val, by rw [r.length_support]; exact t.isLt⟩)
                  (r.support.get ⟨t.val + 1, by rw [r.length_support]; exact ht⟩) := by
          intro a b r
          induction r with
          | nil => intro t ht; simp [Walk.length] at ht
          | cons hadj r' ih =>
              intro t ht
              rcases Nat.eq_zero_or_pos t.val with h0 | hpos
              · have h1 : (⟨t.val, by rw [Walk.length_support]; exact t.isLt⟩ : Fin (Walk.cons hadj r').support.length) =
                    ⟨0, by simp [Walk.support]⟩ := Fin.ext h0
                have h2 : (⟨t.val + 1, by rw [Walk.length_support]; exact ht⟩ : Fin (Walk.cons hadj r').support.length) =
                    ⟨1, by rw [Walk.length_support]; simp only [Walk.length] at ht ⊢; omega⟩ := Fin.ext (by dsimp; omega)
                rw [h1, h2]
                cases r' with
                | nil => exact hadj
                | cons _ _ => exact hadj
              · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
                have h1 : (⟨t.val, by rw [Walk.length_support]; exact t.isLt⟩ : Fin (Walk.cons hadj r').support.length) =
                    ⟨m + 1, by rw [Walk.length_support]; have := t.isLt; omega⟩ := Fin.ext hm
                have h2 : (⟨t.val + 1, by rw [Walk.length_support]; exact ht⟩ : Fin (Walk.cons hadj r').support.length) =
                    ⟨(m + 1) + 1, by rw [Walk.length_support]; omega⟩ := Fin.ext (by dsimp; omega)
                rw [h1, h2]
                exact ih ⟨m, by simp only [Walk.length] at ht; omega⟩ (by dsimp; simp only [Walk.length] at ht; omega)
        exact hch q
      have hqVert_inj : Function.Injective qVert := fun a b hab => by
        have h := congrArg Fin.val ((List.nodup_iff_injective_get.mp hqnd) hab)
        dsimp at h; exact Fin.ext h
      have hqVert_mem : ∀ t, qVert t ∈ w_new.support := fun t => hqsub _ (List.get_mem _ _)
      -- Construct modified packing `P'` replacing only path `i` with `qVert`!
      let P' : PathPacking G D.A D.B (Fintype.card V / k) := {
        len := fun j => if j = i then q.length + 1 else P.packing.len j
        pos := fun j => by
          split_ifs
          · exact Nat.succ_pos _
          · exact P.packing.pos j
        vert := fun j t => if hj : j = i then
            qVert ⟨t.val, by have := t.isLt; simp only [hj, ↓reduceIte] at this; exact this⟩
          else
            P.packing.vert j ⟨t.val, by have := t.isLt; simp only [hj, ↓reduceIte] at this; exact this⟩
        isChain := fun j t ht => by
          dsimp only
          split_ifs with hj
          · exact hqVert_chain ⟨t.val, by have := t.isLt; simp only [hj, ↓reduceIte] at this; exact this⟩
              (by dsimp; simp only [hj, ↓reduceIte] at ht; exact ht)
          · exact P.packing.isChain j ⟨t.val, by have := t.isLt; simp only [hj, ↓reduceIte] at this; exact this⟩
              (by dsimp; simp only [hj, ↓reduceIte] at ht; exact ht)
        start_mem := fun j => by
          dsimp only; split_ifs with hj
          · rw [hqVert_zero]; exact P.packing.start_mem i
          · exact P.packing.start_mem j
        end_mem := fun j => by
          dsimp only; split_ifs with hj
          · have hfin : (⟨q.length + 1 - 1, by omega⟩ : Fin (q.length + 1)) =
                ⟨q.length, Nat.lt_succ_self _⟩ := Fin.ext (by simp)
            rw [hfin, hqVert_last]; exact P.packing.end_mem i
          · exact P.packing.end_mem j
        nodup_intra := fun j a b hab => by
          dsimp only at hab; split_ifs at hab with hj
          · have h := congrArg Fin.val (hqVert_inj hab); dsimp at h; exact Fin.ext h
          · have h := congrArg Fin.val (P.packing.nodup_intra j hab); dsimp at h; exact Fin.ext h
        disjoint_inter := fun j₁ j₂ hne a b hab => by
          by_cases h1 : j₁ = i
          · have h2 : j₂ ≠ i := fun h => hne (h1.trans h.symm)
            simp only [h1, h2, ↓reduceDIte] at hab
            rcases hw_new_sub _ (hqVert_mem _) with hpi | hrem
            · obtain ⟨c, _, hc⟩ := Finset.mem_image.mp hpi
              exact P.packing.disjoint_inter i j₂ (Ne.symm h2) c _ (hc.trans hab)
            · rw [hab] at hrem; exact vert_not_mem_remSet P j₂ _ hrem
          · by_cases h2 : j₂ = i
            · simp only [h1, h2, ↓reduceDIte] at hab
              rcases hw_new_sub _ (hqVert_mem _) with hpi | hrem
              · obtain ⟨c, _, hc⟩ := Finset.mem_image.mp hpi
                exact P.packing.disjoint_inter j₁ i h1 _ c (hab.trans hc.symm)
              · rw [← hab] at hrem; exact vert_not_mem_remSet P j₁ _ hrem
            · simp only [h1, h2, ↓reduceDIte] at hab
              exact P.packing.disjoint_inter j₁ j₂ hne _ _ hab
      }
      have hmin := P.min_total P'
      have hlt_sum : (∑ j : Fin (Fintype.card V / k), P'.len j) <
          ∑ j : Fin (Fintype.card V / k), P.packing.len j := by
        refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
        · dsimp [P']; split_ifs with hj
          · subst hj; omega
          · exact le_rfl
        · dsimp [P']; simp only [↓reduceIte]; omega
      omega
    · -- `i ≠ j`: `(i, 0) .. (i, x) ++ γ.walk ++ (j, y) .. (j, K_j)` is an `A`-to-`B` walk of length `< k - 1`,
      -- contradicting `(P3)`!
      let w_ab := (((P.packing.isChain γ.startIdx).walk ⟨0, P.packing.pos _⟩ γ.startPos (Nat.zero_le _)).append γ.walk).append
        ((P.packing.isChain γ.endIdx).walk γ.endPos ⟨P.packing.len γ.endIdx - 1, Nat.sub_lt (P.packing.pos _) Nat.one_pos⟩ (by have := γ.endPos.isLt; dsimp; omega))
      have hp3 := D.hP3 _ (P.packing.start_mem γ.startIdx) _ (P.packing.end_mem γ.endIdx) w_ab
      have hlen_ab : w_ab.length = γ.startPos.val + γ.walk.length + (P.packing.len γ.endIdx - 1 - γ.endPos.val) := by
        dsimp [w_ab]; rw [Walk.length_append, Walk.length_append, IsChain.walk_length, IsChain.walk_length]; simp
      have htwo := two_excess_add_remSet_lt_k P (by omega) hij
      dsimp [pathExcess] at hx_lt htwo
      have hi_k := P.len_ge_k γ.startIdx
      have hj_k := P.len_ge_k γ.endIdx
      omega
  have hx_ge_k : k ≤ γ.startPos.val + γ.walk.length := hsub1 hy_lt
  have hx_ge_d : pathExcess P γ.startIdx ≤ γ.startPos.val := by
    have := excess_add_remSet_lt_k P (by omega) γ.startIdx; omega
  exact ⟨hy_lt, hx_ge_k, hx_ge_d, hsub2 hx_ge_d⟩

/-- Exact low-point count `max(0, 2k - 1 - (x + ℓ + (K_j - y)))` of a route `γ`. -/
def Route.lowCount (γ : Route P) : ℕ :=
  (2 * k - 1) - (γ.startPos.val + γ.walk.length + (lastPos P γ.endIdx - γ.endPos.val))

/-- A route is low-free iff `lowCount = 0`, i.e., `2k - 1 ≤ x + ℓ + (K_j - y)`. -/
def Route.isLowFree (γ : Route P) : Prop :=
  γ.lowCount P = 0

/-- Step 4.2, Inequality `(10)`: Every return (`i = j`) satisfies `y < x` and `k + 1 ≤ ℓ + (x - y)`. -/
lemma Route.return_pos_diff (hk : 2 ≤ k) (hgeo : G.IsKGeodetic k)
    (γ : Route P) (hret : γ.startIdx = γ.endIdx) :
    γ.endPos.val < γ.startPos.val ∧ k + 1 ≤ γ.walk.length + (γ.startPos.val - γ.endPos.val) := by
  obtain ⟨_, hx_ge, _, hy_le⟩ := γ.pos_bounds P hk hgeo
  have hlen_le_k : γ.walk.length ≤ k := (γ.internalVerts_nodup_and_length P hk hgeo).2.2
  have hlen_le_h : γ.walk.length ≤ (remSet P).card + 1 := (γ.internalVerts_nodup_and_length P hk hgeo).2.1
  have hpos := γ.pos_len
  let i := γ.startIdx
  have hy_lt_len : γ.endPos.val < P.packing.len i := by dsimp [i]; rw [hret]; exact γ.endPos.isLt
  let yFin : Fin (P.packing.len i) := ⟨γ.endPos.val, hy_lt_len⟩
  have hy_eq : P.packing.vert γ.endIdx γ.endPos = P.packing.vert i yFin :=
    packing_vert_congr P hret.symm γ.endPos yFin rfl
  have hlt : γ.endPos.val < γ.startPos.val := by
    by_contra hge; push Not at hge
    by_cases heq : γ.endPos.val = γ.startPos.val
    · -- Closed walk of length `1 ≤ ℓ ≤ k`!
      have hveq : P.packing.vert γ.endIdx γ.endPos = P.packing.vert i γ.startPos :=
        hy_eq.trans (congrArg (P.packing.vert i) (Fin.ext heq))
      exact hgeo.no_closed_walk (Walk.castEnd hveq γ.walk)
        (by rw [Walk.length_castEnd]; exact hpos)
        (by rw [Walk.length_castEnd]; exact hlen_le_k)
    · -- `x < y`: chain segment `(i, x) .. (i, y)` has length `y - x ≤ d_i + 2ℓ - 1 - k ≤ ℓ - 1 < k`,
      -- competing with `γ.walk` of length `ℓ ≤ k`!
      have hd_h := excess_add_remSet_lt_k P (by omega) γ.endIdx
      have hchain_len : γ.endPos.val - γ.startPos.val ≤ k := by omega
      let w_ch : G.Walk (P.packing.vert i γ.startPos) (P.packing.vert i yFin) :=
        (P.packing.isChain i).walk γ.startPos yFin (by dsimp [yFin]; omega)
      have hweq : Walk.castEnd hy_eq γ.walk = w_ch :=
        hgeo _ _ _ _ (by rw [Walk.length_castEnd]; exact hlen_le_k)
          (by dsimp [w_ch]; rw [IsChain.walk_length]; dsimp [yFin]; omega)
      -- First arc of `γ.walk` is nonchain, whereas every arc of `w_ch` is chain!
      have hne_arcs : γ.walk.arcs ≠ [] := by
        intro hemp; have := γ.walk.length_arcs; rw [hemp] at this; simp at this; omega
      obtain ⟨e0, es, hes⟩ := List.exists_cons_of_ne_nil hne_arcs
      have he0_in : e0 ∈ w_ch.arcs := by
        rw [← hweq, Walk.arcs_castEnd, hes]; exact List.mem_cons_self ..
      have hch := chain_walk_arcs_are_chain P i γ.startPos yFin (by dsimp [yFin]; omega) e0 he0_in
      exact (γ.arcs_nonchain P (by rw [hes]; exact List.mem_cons_self ..)).2 hch
  refine ⟨hlt, ?_⟩
  -- Concatenate `γ.walk` with chain segment `(i, y) .. (i, x)` to form a closed walk of length `ℓ + (x - y)`!
  let cyc : G.Walk (P.packing.vert i γ.startPos) (P.packing.vert i γ.startPos) :=
    (Walk.castEnd hy_eq γ.walk).append ((P.packing.isChain i).walk yFin γ.startPos (by dsimp [yFin]; omega))
  by_contra hle; push Not at hle
  exact hgeo.no_closed_walk cyc
    (by dsimp [cyc]; rw [Walk.length_append, Walk.length_castEnd, IsChain.walk_length]; omega)
    (by dsimp [cyc]; rw [Walk.length_append, Walk.length_castEnd, IsChain.walk_length]; dsimp [yFin]; omega)

/-- Every return route is low-free. -/
lemma Route.return_isLowFree (hk : 2 ≤ k) (hgeo : G.IsKGeodetic k)
    (γ : Route P) (hret : γ.startIdx = γ.endIdx) : γ.isLowFree P := by
  obtain ⟨hlt, hdiff⟩ := γ.return_pos_diff P hk hgeo hret
  have hlen := P.len_ge_k γ.endIdx
  have hy_lt := γ.endPos.isLt
  dsimp [Route.isLowFree, Route.lowCount, lastPos]
  omega

/-- Every return on a path with `d_i = 0` has at least one high point `w ∈ remSet P`
    (with prefix length `a` satisfying `x + a ≥ k` and `(ℓ - a) + (K_i - y) ≥ k`). -/
lemma Route.return_zero_has_high_point (hk : 2 ≤ k) (hgeo : G.IsKGeodetic k)
    (γ : Route P) (hret : γ.startIdx = γ.endIdx) (hd0 : pathExcess P γ.startIdx = 0) :
    ∃ (w : V) (p₁ : G.Walk (P.packing.vert γ.startIdx γ.startPos) w)
      (p₂ : G.Walk w (P.packing.vert γ.endIdx γ.endPos)),
      w ∈ remSet P ∧ 1 ≤ p₁.length ∧ 1 ≤ p₂.length ∧ p₁.append p₂ = γ.walk ∧
      k ≤ γ.startPos.val + p₁.length ∧ k ≤ p₂.length + (lastPos P γ.endIdx - γ.endPos.val) := by
  obtain ⟨hlt, hdiff⟩ := γ.return_pos_diff P hk hgeo hret
  have hlen_i : P.packing.len γ.startIdx = k := by
    have := P.len_ge_k γ.startIdx; dsimp [pathExcess] at hd0; omega
  have hlen_j : P.packing.len γ.endIdx = k := (congrArg P.packing.len hret.symm).trans hlen_i
  have hx_lt : γ.startPos.val < k := by have := γ.startPos.isLt; omega
  let a := k - γ.startPos.val
  have ha_pos : 1 ≤ a := by dsimp [a]; omega
  have ha_lt : a < γ.walk.length := by dsimp [a]; omega
  obtain ⟨w, p₁, p₂, hp₁len, happ⟩ := Walk.split_at γ.walk a (by omega)
  have hp₂len : p₂.length = γ.walk.length - a := by
    have := congrArg Walk.length happ; rw [Walk.length_append] at this; omega
  have hw_int : w ∈ γ.walk.internalVerts := by
    rw [← happ, Walk.internalVerts_append p₁ p₂ (by omega) (by omega)]
    exact List.mem_append_right _ (List.mem_cons_self ..)
  refine ⟨w, p₁, p₂, γ.internals_in_H w hw_int, by omega, by omega, happ, by omega, ?_⟩
  dsimp [lastPos]; omega

/-! ### Step 4.3: Unique prefixes, unique suffixes, and route uniqueness bounds -/

/-- Step 4.3 (1): For any `w ∈ H` and any path `P_i`, all route prefixes from `P_i` to `w` coincide! -/
lemma unique_prefix_in_H (hk : 2 ≤ k) (hgeo : G.IsKGeodetic k) (hdeg : G.NoSourceNoSink)
    {w : V} (hw : w ∈ remSet P) (i : Fin (Fintype.card V / k))
    {x₁ x₂ : Fin (P.packing.len i)}
    (π₁ : G.Walk (P.packing.vert i x₁) w) (π₂ : G.Walk (P.packing.vert i x₂) w)
    (h1len : 1 ≤ π₁.length) (h2len : 1 ≤ π₂.length)
    (h1H : ∀ z ∈ π₁.internalVerts, z ∈ remSet P)
    (h2H : ∀ z ∈ π₂.internalVerts, z ∈ remSet P) :
    x₁ = x₂ ∧ π₁.support = π₂.support := by
  -- Helper: prove the ordered version `x₁.val ≤ x₂.val → x₁ = x₂ ∧ π₁.support = π₂.support`.
  suffices hord : ∀ {y₁ y₂ : Fin (P.packing.len i)}
      (q₁ : G.Walk (P.packing.vert i y₁) w) (q₂ : G.Walk (P.packing.vert i y₂) w),
      1 ≤ q₁.length → 1 ≤ q₂.length →
      (∀ z ∈ q₁.internalVerts, z ∈ remSet P) → (∀ z ∈ q₂.internalVerts, z ∈ remSet P) →
      y₁.val ≤ y₂.val → y₁ = y₂ ∧ q₁.support = q₂.support by
    by_cases hle : x₁.val ≤ x₂.val
    · exact hord π₁ π₂ h1len h2len h1H h2H hle
    · obtain ⟨heq, hsupp⟩ := hord π₂ π₁ h2len h1len h2H h1H (by omega)
      exact ⟨heq.symm, hsupp.symm⟩
  intro y₁ y₂ q₁ q₂ hq1len hq2len hq1H hq2H hyle
  -- Extract the pure-`H` tails of `q₁` and `q₂` after their first step out of `P_i`!
  cases q₁ with
  | nil => simp [Walk.length] at hq1len
  | @cons _ v₁ _ h₁ r₁ =>
      cases q₂ with
      | nil => simp [Walk.length] at hq2len
      | @cons _ v₂ _ h₂ r₂ =>
          have hr1H : ∀ z ∈ r₁.support, z ∈ remSet P := by
            intro z hz
            have hs := (Walk.cons h₁ r₁).support_eq_internalVerts (by simp [Walk.length])
            simp only [Walk.support, List.cons.injEq] at hs
            rw [hs.2] at hz
            rcases List.mem_append.mp hz with hint | hend
            · exact hq1H z hint
            · simp only [List.mem_singleton] at hend; subst hend; exact hw
          have hr2H : ∀ z ∈ r₂.support, z ∈ remSet P := by
            intro z hz
            have hs := (Walk.cons h₂ r₂).support_eq_internalVerts (by simp [Walk.length])
            simp only [Walk.support, List.cons.injEq] at hs
            rw [hs.2] at hz
            rcases List.mem_append.mp hz with hint | hend
            · exact hq2H z hint
            · simp only [List.mem_singleton] at hend; subst hend; exact hw
          -- Let `z ∈ H` be the FIRST vertex on `r₁` that also lies on `r₂` (exists since `w` lies on both!).
          have hhit : ∃ z ∈ r₁.support, z ∈ r₂.support := ⟨w, r₁.end_mem_support, r₂.end_mem_support⟩
          obtain ⟨z, r₁a, r₁b, hz_in_r2, hr1_app, hfirst⟩ := Walk.first_mem_support (fun t => t ∈ r₂.support) r₁ hhit
          obtain ⟨r₂a, r₂b, hr2_app⟩ := Walk.split_at_support r₂ hz_in_r2
          have hzH : z ∈ remSet P := by
            have hmid : ∀ {a b c : V} (p₁ : G.Walk a b) (p₂ : G.Walk b c), b ∈ (p₁.append p₂).support := by
              intro a b c p₁ p₂
              induction p₁ with
              | nil => exact p₂.head_mem_support
              | cons _ _ ih => exact List.mem_cons_of_mem _ (ih p₂)
            exact hr1H z (by rw [← hr1_app]; exact hmid r₁a r₁b)
          -- First show the prefix truncations `π₁' = .cons h₁ r₁a` and `π₂' = .cons h₂ r₂a` coincide (`y₁ = y₂` and `r₁a = r₂a`)!
          let π₁' : G.Walk (P.packing.vert i y₁) z := .cons h₁ r₁a
          let π₂' : G.Walk (P.packing.vert i y₂) z := .cons h₂ r₂a
          have hπ_eq : y₁ = y₂ ∧ π₁'.support = π₂'.support := by
            -- Choose a suffix `σ` from `z ∈ H` to some `(j, y)` on `P_j` inside `H`!
            obtain ⟨j, y, σ, hσlen, hσH⟩ := exists_suffix_in_H P hk hgeo hdeg hzH
            -- Apply `(9)` to the route `π₁'.append σ` to get `y₁ ≥ k - (π₁'.length + σ.length)`!
            have hπ1'_H : ∀ t ∈ π₁'.internalVerts, t ∈ remSet P := fun t ht => by
              have ht' : t ∈ r₁a.support := by
                cases r₁a with
                | nil => simp [π₁', Walk.internalVerts] at ht
                | cons _ _ =>
                    simp only [π₁', Walk.internalVerts, List.mem_cons] at ht
                    rcases ht with rfl | ht''
                    · exact Walk.head_mem_support _
                    · exact Walk.mem_support_of_mem_internalVerts _ ht''
              exact hr1H t (hr1_app ▸ Walk.mem_support_append_left r₁a r₁b ht')
            let γ1 : Route P := {
              startIdx := i, startPos := y₁, endIdx := j, endPos := y
              walk := π₁'.append σ
              pos_len := by rw [Walk.length_append]; omega
              single_nonchain := fun h1 => by rw [Walk.length_append] at h1; simp [π₁', Walk.length] at h1; omega
              internals_in_H := fun t ht => by
                rw [Walk.internalVerts_append π₁' σ (by simp [π₁', Walk.length]) hσlen] at ht
                rcases List.mem_append.mp ht with h1' | h2'
                · exact hπ1'_H t h1'
                · rcases List.mem_cons.mp h2' with rfl | h3'
                  · exact hzH
                  · exact hσH t h3'
            }
            have hy1_ge : k ≤ y₁.val + (π₁'.length + σ.length) := by
              have h9 := (γ1.pos_bounds P hk hgeo).2.1
              dsimp [γ1] at h9; rwa [Walk.length_append] at h9
            have hr1a_H : ∀ t ∈ r₁a.support, t ∈ remSet P := fun t ht =>
              hr1H t (hr1_app ▸ Walk.mem_support_append_left r₁a r₁b ht)
            have hr2a_H : ∀ t ∈ r₂a.support, t ∈ remSet P := fun t ht =>
              hr2H t (hr2_app ▸ Walk.mem_support_append_left r₂a r₂b ht)
            have hr1a_nd := (walk_in_remSet_nodup P hk hgeo r₁a hr1a_H).1
            have hr2a_nd := (walk_in_remSet_nodup P hk hgeo r₂a hr2a_H).1
            -- Also `σ` without its last vertex is a pure-`H` walk starting at `z` of length `σ.length - 1`!
            obtain ⟨σ_last, σ_H, _, hσ_eq, hσ_len⟩ := Walk.split_last σ hσlen
            have hσH_supp : σ_H.support = z :: σ.internalVerts := by
              have h1 := congrArg Walk.support hσ_eq
              rw [Walk.support_append_single] at h1
              have h2 := σ.support_eq_internalVerts hσlen
              have h3 : σ_H.support ++ [P.packing.vert j y] = (z :: σ.internalVerts) ++ [P.packing.vert j y] := by
                rw [← h1, List.cons_append, ← h2]
              exact List.append_inj_left' h3 rfl
            have hσH_in : ∀ t ∈ σ_H.support, t ∈ remSet P := fun t ht => by
              rw [hσH_supp] at ht
              rcases List.mem_cons.mp ht with rfl | ht'
              · exact hzH
              · exact hσH t ht'
            have hσH_nd := (walk_in_remSet_nodup P hk hgeo σ_H hσH_in).1
            -- Concatenate `(r₁a.support.erase z)`, `(r₂a.support.erase z)`, and `σ_H.support` — all pairwise disjoint in `remSet P`!
            let S1 : Finset V := r₁a.support.toFinset.erase z
            let S2 : Finset V := r₂a.support.toFinset.erase z
            let S3 : Finset V := σ_H.support.toFinset
            have hS1_card : S1.card = r₁a.length := by
              rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr r₁a.end_mem_support),
                List.toFinset_card_of_nodup hr1a_nd, r₁a.length_support]; omega
            have hS2_card : S2.card = r₂a.length := by
              rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr r₂a.end_mem_support),
                List.toFinset_card_of_nodup hr2a_nd, r₂a.length_support]; omega
            have hS3_card : S3.card = σ.length := by
              rw [List.toFinset_card_of_nodup hσH_nd, σ_H.length_support]; omega
            have hS12 : Disjoint S1 S2 := by
              refine Finset.disjoint_left.mpr fun t ht1 ht2 => ?_
              have ht1' := Finset.mem_erase.mp ht1
              have ht2' := Finset.mem_erase.mp ht2
              have ht_r2 : t ∈ r₂.support :=
                hr2_app ▸ Walk.mem_support_append_left r₂a r₂b (List.mem_toFinset.mp ht2'.2)
              exact ht1'.1 (hfirst t (List.mem_toFinset.mp ht1'.2) ht_r2)
            have hS13 : Disjoint S1 S3 := by
              refine Finset.disjoint_left.mpr fun t ht1 ht3 => ?_
              have ht1' := Finset.mem_erase.mp ht1
              obtain ⟨p_vt, p_tz, hp1⟩ := Walk.split_at_support r₁a (List.mem_toFinset.mp ht1'.2)
              obtain ⟨q_zt, q_tl, hq3⟩ := Walk.split_at_support σ_H (List.mem_toFinset.mp ht3)
              have hp_pos : 1 ≤ p_tz.length := by
                cases p_tz with
                | nil => exact absurd rfl ht1'.1
                | cons _ _ => simp [Walk.length]
              have hcyc_H : ∀ x' ∈ (p_tz.append q_zt).support, x' ∈ remSet P := fun x' hx' => by
                rcases Walk.mem_support_append_or p_tz q_zt hx' with h1' | h2'
                · exact hr1a_H x' (hp1 ▸ Walk.mem_support_append_right p_vt p_tz h1')
                · exact hσH_in x' (hq3 ▸ Walk.mem_support_append_left q_zt q_tl h2')
              have hnd := (walk_in_remSet_nodup P hk hgeo (p_tz.append q_zt) hcyc_H).1
              cases hc : p_tz.append q_zt with
              | nil => have := congrArg Walk.length hc; rw [Walk.length_append] at this; simp [Walk.length] at this; omega
              | cons _ rest =>
                  rw [hc] at hnd
                  exact (List.nodup_cons.mp hnd).1 rest.end_mem_support
            have hS23 : Disjoint S2 S3 := by
              refine Finset.disjoint_left.mpr fun t ht2 ht3 => ?_
              have ht2' := Finset.mem_erase.mp ht2
              obtain ⟨p_vt, p_tz, hp2⟩ := Walk.split_at_support r₂a (List.mem_toFinset.mp ht2'.2)
              obtain ⟨q_zt, q_tl, hq3⟩ := Walk.split_at_support σ_H (List.mem_toFinset.mp ht3)
              have hp_pos : 1 ≤ p_tz.length := by
                cases p_tz with
                | nil => exact absurd rfl ht2'.1
                | cons _ _ => simp [Walk.length]
              have hcyc_H : ∀ x' ∈ (p_tz.append q_zt).support, x' ∈ remSet P := fun x' hx' => by
                rcases Walk.mem_support_append_or p_tz q_zt hx' with h1' | h2'
                · exact hr2a_H x' (hp2 ▸ Walk.mem_support_append_right p_vt p_tz h1')
                · exact hσH_in x' (hq3 ▸ Walk.mem_support_append_left q_zt q_tl h2')
              have hnd := (walk_in_remSet_nodup P hk hgeo (p_tz.append q_zt) hcyc_H).1
              cases hc : p_tz.append q_zt with
              | nil => have := congrArg Walk.length hc; rw [Walk.length_append] at this; simp [Walk.length] at this; omega
              | cons _ rest =>
                  rw [hc] at hnd
                  exact (List.nodup_cons.mp hnd).1 rest.end_mem_support
            have hsum_le_h : r₁a.length + r₂a.length + σ.length ≤ (remSet P).card := by
              have hsub : S1 ∪ S2 ∪ S3 ⊆ remSet P := by
                intro t ht
                rcases Finset.mem_union.mp ht with h12 | h3
                · rcases Finset.mem_union.mp h12 with h1' | h2'
                  · exact hr1a_H t (List.mem_toFinset.mp (Finset.mem_erase.mp h1').2)
                  · exact hr2a_H t (List.mem_toFinset.mp (Finset.mem_erase.mp h2').2)
                · exact hσH_in t (List.mem_toFinset.mp h3)
              have hcard := Finset.card_le_card hsub
              rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hS13, hS23⟩),
                Finset.card_union_of_disjoint hS12, hS1_card, hS2_card, hS3_card] at hcard
              exact hcard
            -- Now compare the two walks from `(i, y₁)` to `z`: `π₁'` and `P_i[y₁..y₂].append π₂'`!
            let w_alt : G.Walk (P.packing.vert i y₁) z :=
              ((P.packing.isChain i).walk y₁ y₂ hyle).append π₂'
            have hπ1'_len : π₁'.length ≤ k := by
              have h1 := (walk_in_remSet_nodup P hk hgeo r₁a hr1a_H).2
              have h2 := remSet_card_lt_k P (by omega)
              dsimp [π₁']; simp only [Walk.length]; omega
            have hw_alt_len : w_alt.length ≤ k := by
              have hd_h := excess_add_remSet_lt_k P (by omega) i
              have hy2_lt := y₂.isLt
              dsimp [w_alt, π₁', π₂', pathExcess] at hy1_ge hd_h ⊢
              rw [Walk.length_append, IsChain.walk_length]
              simp only [Walk.length] at hy1_ge ⊢
              omega
            have hweq : π₁' = w_alt := hgeo _ _ π₁' w_alt hπ1'_len hw_alt_len
            have hy_eq : y₁ = y₂ := by
              by_contra hne
              have hlt : y₁.val < y₂.val := by omega
              -- First step of `w_alt` lands at `P_i[y₁ + 1] ∈ allPathVerts P`, whereas first step of `π₁'` lands at `v₁ ∈ remSet P`!
              have hsupp := congrArg Walk.support hweq
              have hv1_H : v₁ ∈ remSet P := hr1H v₁ r₁.head_mem_support
              have hstep_alt : (w_alt.support.tail).head? = some (P.packing.vert i ⟨y₁.val + 1, by have := y₂.isLt; omega⟩) := by
                dsimp [w_alt]
                have h1 : ∀ {a b : V} (p : G.Walk a b) (q : G.Walk b z),
                    (p.append q).support.tail.head? = if p.length = 0 then q.support.tail.head? else p.support.tail.head? := by
                  intro a b p q; cases p <;> simp [Walk.append, Walk.support, Walk.length, Walk.head_support]
                rw [h1]
                have hpos : ((P.packing.isChain i).walk y₁ y₂ hyle).length ≠ 0 := by
                  rw [IsChain.walk_length]; omega
                simp only [hpos, ↓reduceIte]
                have hfirst_ch : ∀ (a b : Fin (P.packing.len i)) (h : a.val < b.val),
                    ((P.packing.isChain i).walk a b (le_of_lt h)).support.tail.head? =
                    some (P.packing.vert i ⟨a.val + 1, by have := b.isLt; omega⟩) := by
                  intro a b hab
                  have hstep : ∀ (m : ℕ) (a' : Fin (P.packing.len i)) (hm : a'.val + (m + 1) < P.packing.len i),
                      (IsChain.walkAux (P.packing.isChain i) (m + 1) a' hm).support.tail.head? =
                      some (P.packing.vert i ⟨a'.val + 1, by omega⟩) := by
                    intro m a' hm; simp [IsChain.walkAux, Walk.support, Walk.head_support]
                  unfold IsChain.walk
                  rw [Walk.support_castEnd]
                  have hm_eq : b.val - a.val = (b.val - a.val - 1) + 1 := by omega
                  have haux_eq : ∀ (n₁ n₂ : ℕ) (h12 : n₁ = n₂) (hn1 : a.val + n₁ < P.packing.len i) (hn2 : a.val + n₂ < P.packing.len i),
                      (IsChain.walkAux (P.packing.isChain i) n₁ a hn1).support =
                      (IsChain.walkAux (P.packing.isChain i) n₂ a hn2).support := by
                    intro n₁ n₂ h12 _ _; subst h12; rfl
                  rw [haux_eq (b.val - a.val) ((b.val - a.val - 1) + 1) hm_eq _ (by have := b.isLt; omega)]
                  exact hstep (b.val - a.val - 1) a (by have := b.isLt; omega)
                exact hfirst_ch y₁ y₂ hlt
              have hstep_π1 : π₁'.support.tail.head? = some v₁ := by
                simp [π₁', Walk.support, Walk.head_support]
              rw [hsupp] at hstep_π1
              have hv1_eq := Option.some.inj (hstep_π1.symm.trans hstep_alt)
              rw [hv1_eq] at hv1_H
              exact vert_not_mem_remSet P i _ hv1_H
            subst hy_eq
            have hnil : (P.packing.isChain i).walk y₁ y₁ hyle = .nil := by
              have h1 : ((P.packing.isChain i).walk y₁ y₁ hyle).length = 0 := by
                rw [IsChain.walk_length]; omega
              cases h : (P.packing.isChain i).walk y₁ y₁ hyle with
              | nil => rfl
              | cons _ _ => rw [h] at h1; simp [Walk.length] at h1
            dsimp [w_alt] at hweq
            rw [hnil] at hweq
            exact ⟨rfl, congrArg Walk.support hweq⟩
          obtain ⟨rfl, hπsupp⟩ := hπ_eq
          have hr1b_H : ∀ t ∈ r₁b.support, t ∈ remSet P := fun t ht =>
            hr1H t (hr1_app ▸ Walk.mem_support_append_right r₁a r₁b ht)
          have hr2b_H : ∀ t ∈ r₂b.support, t ∈ remSet P := fun t ht =>
            hr2H t (hr2_app ▸ Walk.mem_support_append_right r₂a r₂b ht)
          have hr1b_lt := (walk_in_remSet_nodup P hk hgeo r₁b hr1b_H).2
          have hr2b_lt := (walk_in_remSet_nodup P hk hgeo r₂b hr2b_H).2
          have hlt_k := remSet_card_lt_k P (by omega)
          have hreq : r₁b = r₂b := hgeo z w r₁b r₂b (by omega) (by omega)
          have hr1a_eq_r2a : r₁a.support = r₂a.support := by
            simp only [π₁', π₂', Walk.support, List.cons.injEq] at hπsupp
            exact hπsupp.2
          have hsupp_app : ∀ {a b c : V} (p₁ : G.Walk a b) (p₂ : G.Walk b c),
              (p₁.append p₂).support = p₁.support ++ p₂.support.tail := by
            intro a b c p₁ p₂
            induction p₁ with
            | nil => cases p₂ <;> rfl
            | cons _ _ ih => simp [Walk.append, Walk.support, ih]
          refine ⟨rfl, ?_⟩
          simp only [Walk.support]
          congr 1
          rw [← hr1_app, ← hr2_app, hsupp_app, hsupp_app, hr1a_eq_r2a, hreq]

/-- Step 4.3 (1) dual: For any `w ∈ H` and any path `P_j`, all route suffixes from `w` to `P_j` coincide! -/
lemma unique_suffix_in_H (hk : 2 ≤ k) (hgeo : G.IsKGeodetic k) (hdeg : G.NoSourceNoSink)
    {w : V} (hw : w ∈ remSet P) (j : Fin (Fintype.card V / k))
    {y₁ y₂ : Fin (P.packing.len j)}
    (σ₁ : G.Walk w (P.packing.vert j y₁)) (σ₂ : G.Walk w (P.packing.vert j y₂))
    (h1len : 1 ≤ σ₁.length) (h2len : 1 ≤ σ₂.length)
    (h1H : ∀ z ∈ σ₁.internalVerts, z ∈ remSet P)
    (h2H : ∀ z ∈ σ₂.internalVerts, z ∈ remSet P) :
    y₁ = y₂ ∧ σ₁.support = σ₂.support := by
  let y₁' : Fin (P.rev.packing.len j) := ⟨P.packing.len j - 1 - y₁.val,
    by change _ < P.packing.len j; have := y₁.isLt; omega⟩
  let y₂' : Fin (P.rev.packing.len j) := ⟨P.packing.len j - 1 - y₂.val,
    by change _ < P.packing.len j; have := y₂.isLt; omega⟩
  have heq1 : P.packing.vert j y₁ = P.rev.packing.vert j y₁' := by
    dsimp [MinPathPacking.rev, PathPacking.rev, revChain, y₁']
    congr 1; exact Fin.ext (by have := y₁.isLt; dsimp; omega)
  have heq2 : P.packing.vert j y₂ = P.rev.packing.vert j y₂' := by
    dsimp [MinPathPacking.rev, PathPacking.rev, revChain, y₂']
    congr 1; exact Fin.ext (by have := y₂.isLt; dsimp; omega)
  have h := unique_prefix_in_H P.rev hk hgeo.rev hdeg.rev (by rwa [remSet_rev]) j
    (Walk.castStart heq1 σ₁.reverse) (Walk.castStart heq2 σ₂.reverse)
    (by rw [Walk.length_castStart, Walk.length_reverse]; exact h1len)
    (by rw [Walk.length_castStart, Walk.length_reverse]; exact h2len)
    (fun z hz => by
      rw [Walk.internalVerts_castStart, Walk.internalVerts_reverse, List.mem_reverse] at hz
      rw [remSet_rev]; exact h1H z hz)
    (fun z hz => by
      rw [Walk.internalVerts_castStart, Walk.internalVerts_reverse, List.mem_reverse] at hz
      rw [remSet_rev]; exact h2H z hz)
  have hy_eq : y₁ = y₂ := by
    have hv := congrArg Fin.val h.1; dsimp [y₁', y₂'] at hv
    have := y₁.isLt; have := y₂.isLt; exact Fin.ext (by omega)
  have hrev_supp : ∀ {a b : V} (p : G.Walk a b), p.reverse.support = p.support.reverse := by
    intro a b p
    induction p with
    | nil => rfl
    | cons hadj r ih =>
        have hsupp_app : ∀ {x y z : V} (p₁ : G.rev.Walk x y) (p₂ : G.rev.Walk y z),
            (p₁.append p₂).support = p₁.support ++ p₂.support.tail := by
          intro x y z p₁ p₂; induction p₁ with
          | nil => cases p₂ <;> rfl
          | cons _ _ ihp => simp [Walk.append, Walk.support, ihp]
        simp only [Walk.reverse, hsupp_app, ih, Walk.single, Walk.support, List.tail_cons, List.reverse_cons]
  have hs := h.2
  rw [Walk.support_castStart, Walk.support_castStart, hrev_supp, hrev_supp] at hs
  exact ⟨hy_eq, List.reverse_injective hs⟩

/-- Two routes with the same `(startIdx, endIdx)` either have identical endpoints and support,
    or have completely disjoint internal vertices in `H`! -/
lemma routes_same_pair_eq_or_disjoint_interiors (hk : 2 ≤ k) (hgeo : G.IsKGeodetic k)
    (hdeg : G.NoSourceNoSink) (γ₁ γ₂ : Route P)
    (hi : γ₁.startIdx = γ₂.startIdx) (hj : γ₁.endIdx = γ₂.endIdx) :
    (γ₁.startPos.val = γ₂.startPos.val ∧ γ₁.endPos.val = γ₂.endPos.val ∧ γ₁.walk.support = γ₂.walk.support) ∨
    (∀ w ∈ γ₁.walk.internalVerts, w ∉ γ₂.walk.internalVerts) := by
  by_cases hmeet : ∃ w ∈ γ₁.walk.internalVerts, w ∈ γ₂.walk.internalVerts
  · left
    rcases hmeet with ⟨w, hw1, hw2⟩
    have hwH : w ∈ remSet P := γ₁.internals_in_H w hw1
    obtain ⟨p₁, s₁, hp1, hs1, happ1⟩ := Walk.split_at_internal γ₁.walk hw1
    obtain ⟨p₂, s₂, hp2, hs2, happ2⟩ := Walk.split_at_internal γ₂.walk hw2
    have hp1H : ∀ z ∈ p₁.internalVerts, z ∈ remSet P := fun z hz =>
      γ₁.internals_in_H z (by rw [← happ1, Walk.internalVerts_append p₁ s₁ hp1 hs1]; exact List.mem_append_left _ hz)
    have hs1H : ∀ z ∈ s₁.internalVerts, z ∈ remSet P := fun z hz =>
      γ₁.internals_in_H z (by
        rw [← happ1, Walk.internalVerts_append p₁ s₁ hp1 hs1]
        exact List.mem_append_right _ (List.mem_cons_of_mem _ hz))
    have hp2H : ∀ z ∈ p₂.internalVerts, z ∈ remSet P := fun z hz =>
      γ₂.internals_in_H z (by rw [← happ2, Walk.internalVerts_append p₂ s₂ hp2 hs2]; exact List.mem_append_left _ hz)
    have hs2H : ∀ z ∈ s₂.internalVerts, z ∈ remSet P := fun z hz =>
      γ₂.internals_in_H z (by
        rw [← happ2, Walk.internalVerts_append p₂ s₂ hp2 hs2]
        exact List.mem_append_right _ (List.mem_cons_of_mem _ hz))
    let i := γ₁.startIdx
    let j := γ₁.endIdx
    have hx2_lt : γ₂.startPos.val < P.packing.len i := by dsimp [i]; rw [hi]; exact γ₂.startPos.isLt
    have hy2_lt : γ₂.endPos.val < P.packing.len j := by dsimp [j]; rw [hj]; exact γ₂.endPos.isLt
    let x₂' : Fin (P.packing.len i) := ⟨γ₂.startPos.val, hx2_lt⟩
    let y₂' : Fin (P.packing.len j) := ⟨γ₂.endPos.val, hy2_lt⟩
    have hx2_eq : P.packing.vert γ₂.startIdx γ₂.startPos = P.packing.vert i x₂' :=
      packing_vert_congr P hi.symm γ₂.startPos x₂' rfl
    have hy2_eq : P.packing.vert γ₂.endIdx γ₂.endPos = P.packing.vert j y₂' :=
      packing_vert_congr P hj.symm γ₂.endPos y₂' rfl
    obtain ⟨hx_eq, hp_supp⟩ := unique_prefix_in_H P hk hgeo hdeg hwH i p₁ (Walk.castStart hx2_eq p₂)
      hp1 (by rw [Walk.length_castStart]; exact hp2) hp1H (by simpa [Walk.internalVerts_castStart] using hp2H)
    obtain ⟨hy_eq, hs_supp⟩ := unique_suffix_in_H P hk hgeo hdeg hwH j s₁ (Walk.castEnd hy2_eq s₂)
      hs1 (by rw [Walk.length_castEnd]; exact hs2) hs1H (by simpa [Walk.internalVerts_castEnd] using hs2H)
    have hsupp_app : ∀ {a b c : V} (r₁ : G.Walk a b) (r₂ : G.Walk b c),
        (r₁.append r₂).support = r₁.support ++ r₂.support.tail := by
      intro a b c r₁ r₂; induction r₁ with
      | nil => cases r₂ <;> rfl
      | cons _ _ ih => simp [Walk.append, Walk.support, ih]
    rw [Walk.support_castStart] at hp_supp
    rw [Walk.support_castEnd] at hs_supp
    refine ⟨congrArg Fin.val hx_eq, congrArg Fin.val hy_eq, ?_⟩
    rw [← happ1, ← happ2, hsupp_app, hsupp_app, hp_supp, hs_supp]
  · right; push Not at hmeet; exact hmeet

omit [DecidableEq V] in
/-- Helper: two walks `(chain prefix) ++ (route) ++ (chain suffix)` can have the same support ONLY if
    their route subwalks have the same support! -/
private lemma extended_route_eq_implies_route_eq
    (a₁ b₁ a₂ b₂ : List (V × V)) (r₁ r₂ : List (V × V))
    (ha₁ : ∀ e ∈ a₁, isChainArc P e.1 e.2) (hb₁ : ∀ e ∈ b₁, isChainArc P e.1 e.2)
    (ha₂ : ∀ e ∈ a₂, isChainArc P e.1 e.2) (hb₂ : ∀ e ∈ b₂, isChainArc P e.1 e.2)
    (hr₁ : ∀ e ∈ r₁, ¬ isChainArc P e.1 e.2) (hr₂ : ∀ e ∈ r₂, ¬ isChainArc P e.1 e.2)
    (hr₁_ne : r₁ ≠ []) (hr₂_ne : r₂ ≠ [])
    (heq : a₁ ++ r₁ ++ b₁ = a₂ ++ r₂ ++ b₂) :
    a₁.length = a₂.length ∧ r₁ = r₂ := by
  classical
  -- First show `a₁.length = a₂.length` by counting leading chain arcs!
  have htake : ∀ (a r b : List (V × V)),
      (∀ e ∈ a, isChainArc P e.1 e.2) → (∀ e ∈ r, ¬ isChainArc P e.1 e.2) → r ≠ [] →
      (a ++ r ++ b).takeWhile (fun e => decide (isChainArc P e.1 e.2)) = a := by
    intro a r b ha hr hrne
    induction a with
    | nil =>
        obtain ⟨e0, rs, rfl⟩ := List.exists_cons_of_ne_nil hrne
        have hfalse : decide (isChainArc P e0.1 e0.2) = false := decide_eq_false (hr e0 (List.mem_cons_self ..))
        simp only [List.nil_append, List.cons_append, List.takeWhile_cons, hfalse,
          Bool.false_eq_true, ↓reduceIte]
    | cons x xs ih =>
        have htrue : decide (isChainArc P x.1 x.2) = true := decide_eq_true (ha x (List.mem_cons_self ..))
        simp only [List.append_assoc, List.cons_append, List.takeWhile_cons, htrue, ↓reduceIte]
        congr 1
        simpa [List.append_assoc] using ih (fun e he => ha e (List.mem_cons_of_mem _ he))
  have ha_eq : a₁ = a₂ := by
    have h1 := htake a₁ r₁ b₁ ha₁ hr₁ hr₁_ne
    have h2 := htake a₂ r₂ b₂ ha₂ hr₂ hr₂_ne
    rw [heq] at h1; exact h1.symm.trans h2
  subst ha_eq
  have hrb : r₁ ++ b₁ = r₂ ++ b₂ := (List.append_right_inj a₁).mp (by simpa [List.append_assoc] using heq)
  have htake_r : ∀ (r b : List (V × V)),
      (∀ e ∈ r, ¬ isChainArc P e.1 e.2) → (∀ e ∈ b, isChainArc P e.1 e.2) →
      (r ++ b).takeWhile (fun e => decide (¬ isChainArc P e.1 e.2)) = r := by
    intro r b hr hb
    induction r with
    | nil =>
        cases b with
        | nil => rfl
        | cons x xs =>
            have hfalse : decide (¬ isChainArc P x.1 x.2) = false :=
              decide_eq_false (not_not.mpr (hb x (List.mem_cons_self ..)))
            simp only [List.nil_append, List.takeWhile_cons, hfalse, Bool.false_eq_true, ↓reduceIte]
    | cons x xs ih =>
        have htrue : decide (¬ isChainArc P x.1 x.2) = true :=
          decide_eq_true (hr x (List.mem_cons_self ..))
        simp only [List.cons_append, List.takeWhile_cons, htrue, ↓reduceIte,
          ih (fun e he => hr e (List.mem_cons_of_mem _ he))]
  have hr_eq : r₁ = r₂ := by
    have h1 := htake_r r₁ b₁ hr₁ hb₁
    have h2 := htake_r r₂ b₂ hr₂ hb₂
    rw [hrb] at h1; exact h1.symm.trans h2
  exact ⟨rfl, hr_eq⟩

/-- Step 4.3 (2a): For `i ≠ j`, there is at most one low-free route from `P_i` to `P_j`! -/
lemma unique_lowFree_cross_route (hk : 2 ≤ k) (hgeo : G.IsKGeodetic k) (hdeg : G.NoSourceNoSink)
    (γ₁ γ₂ : Route P) (hi : γ₁.startIdx = γ₂.startIdx) (hj : γ₁.endIdx = γ₂.endIdx)
    (hne : γ₁.startIdx ≠ γ₁.endIdx)
    (hlf1 : γ₁.isLowFree P) (hlf2 : γ₂.isLowFree P) :
    γ₁.startPos.val = γ₂.startPos.val ∧ γ₁.endPos.val = γ₂.endPos.val ∧ γ₁.walk.support = γ₂.walk.support := by
  rcases routes_same_pair_eq_or_disjoint_interiors P hk hgeo hdeg γ₁ γ₂ hi hj with heq | hdisj
  · exact heq
  · -- Disjoint interiors in `H`: `(ℓ₁ - 1) + (ℓ₂ - 1) ≤ h`!
    obtain ⟨hnd1, _, _⟩ := γ₁.internalVerts_nodup_and_length P hk hgeo
    obtain ⟨hnd2, _, _⟩ := γ₂.internalVerts_nodup_and_length P hk hgeo
    have hdisj_fs : Disjoint γ₁.walk.internalVerts.toFinset γ₂.walk.internalVerts.toFinset :=
      Finset.disjoint_left.mpr fun w h1 h2 => hdisj w (List.mem_toFinset.mp h1) (List.mem_toFinset.mp h2)
    have hunion_sub : γ₁.walk.internalVerts.toFinset ∪ γ₂.walk.internalVerts.toFinset ⊆ remSet P := by
      intro w hw; rcases Finset.mem_union.mp hw with h1 | h2
      · exact γ₁.internals_in_H w (List.mem_toFinset.mp h1)
      · exact γ₂.internals_in_H w (List.mem_toFinset.mp h2)
    have hsum_int : (γ₁.walk.length - 1) + (γ₂.walk.length - 1) ≤ (remSet P).card := by
      have hcard := Finset.card_le_card hunion_sub
      rw [Finset.card_union_of_disjoint hdisj_fs, List.toFinset_card_of_nodup hnd1,
        List.toFinset_card_of_nodup hnd2,
        γ₁.walk.length_internalVerts γ₁.pos_len, γ₂.walk.length_internalVerts γ₂.pos_len] at hcard
      exact hcard
    let i := γ₁.startIdx
    let j := γ₁.endIdx
    let x₁ : Fin (P.packing.len i) := γ₁.startPos
    let x₂ : Fin (P.packing.len i) := ⟨γ₂.startPos.val, by dsimp [i]; rw [hi]; exact γ₂.startPos.isLt⟩
    let y₁ : Fin (P.packing.len j) := γ₁.endPos
    let y₂ : Fin (P.packing.len j) := ⟨γ₂.endPos.val, by dsimp [j]; rw [hj]; exact γ₂.endPos.isLt⟩
    let xmin : Fin (P.packing.len i) := ⟨min x₁.val x₂.val, lt_of_le_of_lt (Nat.min_le_left _ _) x₁.isLt⟩
    let ymax : Fin (P.packing.len j) := ⟨max y₁.val y₂.val, max_lt y₁.isLt y₂.isLt⟩
    have hx2_eq : P.packing.vert γ₂.startIdx γ₂.startPos = P.packing.vert i x₂ :=
      packing_vert_congr P hi.symm γ₂.startPos x₂ rfl
    have hy2_eq : P.packing.vert γ₂.endIdx γ₂.endPos = P.packing.vert j y₂ :=
      packing_vert_congr P hj.symm γ₂.endPos y₂ rfl
    let r₂w : G.Walk (P.packing.vert i x₂) (P.packing.vert j y₂) := Walk.castEnd hy2_eq (Walk.castStart hx2_eq γ₂.walk)
    let W₁ : G.Walk (P.packing.vert i xmin) (P.packing.vert j ymax) :=
      (((P.packing.isChain i).walk xmin x₁ (Nat.min_le_left _ _)).append γ₁.walk).append
        ((P.packing.isChain j).walk y₁ ymax (Nat.le_max_left _ _))
    let W₂ : G.Walk (P.packing.vert i xmin) (P.packing.vert j ymax) :=
      (((P.packing.isChain i).walk xmin x₂ (Nat.min_le_right _ _)).append r₂w).append
        ((P.packing.isChain j).walk y₂ ymax (Nat.le_max_right _ _))
    have htwo := two_excess_add_remSet_lt_k P (by omega) hne
    have hpos1 := γ₁.pos_len
    have hpos2 := γ₂.pos_len
    have hlen_i := P.len_ge_k i
    have hlen_j := P.len_ge_k j
    have hb1 := γ₁.pos_bounds P hk hgeo
    have hb2 := γ₂.pos_bounds P hk hgeo
    have hlen2_j : P.packing.len γ₂.endIdx = P.packing.len γ₁.endIdx := congrArg P.packing.len hj.symm
    have hlen2_i : P.packing.len γ₂.startIdx = P.packing.len γ₁.startIdx := congrArg P.packing.len hi.symm
    have hlen_i' : k ≤ P.packing.len γ₁.startIdx := hlen_i
    have hlen_j' : k ≤ P.packing.len γ₁.endIdx := hlen_j
    have hW1_le : W₁.length ≤ k := by
      dsimp [W₁]
      rw [Walk.length_append, Walk.length_append, IsChain.walk_length, IsChain.walk_length]
      dsimp [Route.isLowFree, Route.lowCount, lastPos, pathExcess, xmin, ymax, x₁, x₂, y₁, y₂, i, j] at hlf1 hlf2 htwo hb1 hb2 ⊢
      have hx1_lt := γ₁.startPos.isLt
      have hx2_lt : γ₂.startPos.val < P.packing.len γ₁.startIdx := x₂.isLt
      have hy1_lt := γ₁.endPos.isLt
      have hy2_lt : γ₂.endPos.val < P.packing.len γ₁.endIdx := y₂.isLt
      simp only [Nat.min_def, Nat.max_def]
      split_ifs <;> omega
    have hW2_le : W₂.length ≤ k := by
      dsimp [W₂, r₂w]
      rw [Walk.length_append, Walk.length_append, Walk.length_castEnd, Walk.length_castStart,
        IsChain.walk_length, IsChain.walk_length]
      dsimp [Route.isLowFree, Route.lowCount, lastPos, pathExcess, xmin, ymax, x₁, x₂, y₁, y₂, i, j] at hlf1 hlf2 htwo hb1 hb2 ⊢
      have hx1_lt := γ₁.startPos.isLt
      have hx2_lt : γ₂.startPos.val < P.packing.len γ₁.startIdx := x₂.isLt
      have hy1_lt := γ₁.endPos.isLt
      have hy2_lt : γ₂.endPos.val < P.packing.len γ₁.endIdx := y₂.isLt
      simp only [Nat.min_def, Nat.max_def]
      split_ifs <;> omega
    have hWeq : W₁ = W₂ := hgeo _ _ W₁ W₂ hW1_le hW2_le
    have harcs := congrArg Walk.arcs hWeq
    dsimp [W₁, W₂, r₂w] at harcs
    rw [Walk.arcs_append, Walk.arcs_append, Walk.arcs_append, Walk.arcs_append,
      Walk.arcs_castEnd, Walk.arcs_castStart] at harcs
    have hne1 : γ₁.walk.arcs ≠ [] := fun h => by have := γ₁.walk.length_arcs; rw [h] at this; simp at this; omega
    have hne2 : γ₂.walk.arcs ≠ [] := fun h => by have := γ₂.walk.length_arcs; rw [h] at this; simp at this; omega
    obtain ⟨hpref_len, hr_arcs⟩ := extended_route_eq_implies_route_eq P _ _ _ _ γ₁.walk.arcs γ₂.walk.arcs
      (chain_walk_arcs_are_chain P i xmin x₁ _) (chain_walk_arcs_are_chain P j y₁ ymax _)
      (chain_walk_arcs_are_chain P i xmin x₂ _) (chain_walk_arcs_are_chain P j y₂ ymax _)
      (fun e he => (γ₁.arcs_nonchain P he).2) (fun e he => (γ₂.arcs_nonchain P he).2)
      hne1 hne2 harcs
    have hsupp_eq := Walk.support_eq_of_arcs_eq γ₁.walk γ₂.walk hpos1 hr_arcs
    have hx_eq : x₁.val = x₂.val := by
      rw [Walk.length_arcs, Walk.length_arcs, IsChain.walk_length, IsChain.walk_length] at hpref_len
      dsimp [xmin] at hpref_len; omega
    have hy_eq : y₁.val = y₂.val := by
      have hlast : γ₁.walk.support.getLast? = γ₂.walk.support.getLast? := congrArg List.getLast? hsupp_eq
      rw [Walk.getLast?_support, Walk.getLast?_support] at hlast
      have hveq : P.packing.vert j y₁ = P.packing.vert j y₂ := (Option.some.inj hlast).trans hy2_eq
      exact congrArg Fin.val (P.packing.nodup_intra j hveq)
    exact ⟨hx_eq, hy_eq, hsupp_eq⟩

/-- Step 4.3 (2b): For each `i`, there is at most one return route from `P_i` to `P_i`! -/
lemma unique_return_route (hk : 2 ≤ k) (hgeo : G.IsKGeodetic k) (hdeg : G.NoSourceNoSink)
    (γ₁ γ₂ : Route P) (hi1 : γ₁.startIdx = γ₁.endIdx) (hi2 : γ₂.startIdx = γ₂.endIdx)
    (hsame : γ₁.startIdx = γ₂.startIdx) :
    γ₁.startPos.val = γ₂.startPos.val ∧ γ₁.endPos.val = γ₂.endPos.val ∧ γ₁.walk.support = γ₂.walk.support := by
  have hj : γ₁.endIdx = γ₂.endIdx := hi1.symm.trans (hsame.trans hi2)
  rcases routes_same_pair_eq_or_disjoint_interiors P hk hgeo hdeg γ₁ γ₂ hsame hj with heq | hdisj
  · exact heq
  · obtain ⟨hnd1, _, _⟩ := γ₁.internalVerts_nodup_and_length P hk hgeo
    obtain ⟨hnd2, _, _⟩ := γ₂.internalVerts_nodup_and_length P hk hgeo
    have hdisj_fs : Disjoint γ₁.walk.internalVerts.toFinset γ₂.walk.internalVerts.toFinset :=
      Finset.disjoint_left.mpr fun w h1 h2 => hdisj w (List.mem_toFinset.mp h1) (List.mem_toFinset.mp h2)
    have hunion_sub : γ₁.walk.internalVerts.toFinset ∪ γ₂.walk.internalVerts.toFinset ⊆ remSet P := by
      intro w hw; rcases Finset.mem_union.mp hw with h1 | h2
      · exact γ₁.internals_in_H w (List.mem_toFinset.mp h1)
      · exact γ₂.internals_in_H w (List.mem_toFinset.mp h2)
    have hsum_int : (γ₁.walk.length - 1) + (γ₂.walk.length - 1) ≤ (remSet P).card := by
      have hcard := Finset.card_le_card hunion_sub
      rw [Finset.card_union_of_disjoint hdisj_fs, List.toFinset_card_of_nodup hnd1,
        List.toFinset_card_of_nodup hnd2,
        γ₁.walk.length_internalVerts γ₁.pos_len, γ₂.walk.length_internalVerts γ₂.pos_len] at hcard
      exact hcard
    let i := γ₁.startIdx
    let x₁ : Fin (P.packing.len i) := γ₁.startPos
    let x₂ : Fin (P.packing.len i) := ⟨γ₂.startPos.val, by dsimp [i]; rw [hsame]; exact γ₂.startPos.isLt⟩
    let y₁ : Fin (P.packing.len i) := ⟨γ₁.endPos.val, by dsimp [i]; rw [hi1]; exact γ₁.endPos.isLt⟩
    let y₂ : Fin (P.packing.len i) := ⟨γ₂.endPos.val, by dsimp [i]; rw [hsame, hi2]; exact γ₂.endPos.isLt⟩
    let xmin : Fin (P.packing.len i) := ⟨min x₁.val x₂.val, lt_of_le_of_lt (Nat.min_le_left _ _) x₁.isLt⟩
    let ymax : Fin (P.packing.len i) := ⟨max y₁.val y₂.val, max_lt y₁.isLt y₂.isLt⟩
    have hy1_eq : P.packing.vert γ₁.endIdx γ₁.endPos = P.packing.vert i y₁ :=
      packing_vert_congr P hi1.symm γ₁.endPos y₁ rfl
    have hx2_eq : P.packing.vert γ₂.startIdx γ₂.startPos = P.packing.vert i x₂ :=
      packing_vert_congr P hsame.symm γ₂.startPos x₂ rfl
    have hy2_eq : P.packing.vert γ₂.endIdx γ₂.endPos = P.packing.vert i y₂ :=
      packing_vert_congr P (hi2.symm.trans hsame.symm) γ₂.endPos y₂ rfl
    let r₁w : G.Walk (P.packing.vert i x₁) (P.packing.vert i y₁) := Walk.castEnd hy1_eq γ₁.walk
    let r₂w : G.Walk (P.packing.vert i x₂) (P.packing.vert i y₂) := Walk.castEnd hy2_eq (Walk.castStart hx2_eq γ₂.walk)
    let W₁ : G.Walk (P.packing.vert i xmin) (P.packing.vert i ymax) :=
      (((P.packing.isChain i).walk xmin x₁ (Nat.min_le_left _ _)).append r₁w).append
        ((P.packing.isChain i).walk y₁ ymax (Nat.le_max_left _ _))
    let W₂ : G.Walk (P.packing.vert i xmin) (P.packing.vert i ymax) :=
      (((P.packing.isChain i).walk xmin x₂ (Nat.min_le_right _ _)).append r₂w).append
        ((P.packing.isChain i).walk y₂ ymax (Nat.le_max_right _ _))
    have hd_h := excess_add_remSet_lt_k P (by omega) i
    have hpos1 := γ₁.pos_len
    have hpos2 := γ₂.pos_len
    have hlen_i := P.len_ge_k i
    have hb1 := γ₁.pos_bounds P hk hgeo
    have hb2 := γ₂.pos_bounds P hk hgeo
    have hr1 := γ₁.return_pos_diff P hk hgeo hi1
    have hr2 := γ₂.return_pos_diff P hk hgeo hi2
    have hx1_lt := γ₁.startPos.isLt
    have hx2_lt : γ₂.startPos.val < P.packing.len γ₁.startIdx := x₂.isLt
    have hy1_lt : γ₁.endPos.val < P.packing.len γ₁.startIdx := y₁.isLt
    have hy2_lt : γ₂.endPos.val < P.packing.len γ₁.startIdx := y₂.isLt
    have hlen1_eq : P.packing.len γ₁.endIdx = P.packing.len γ₁.startIdx := congrArg P.packing.len hi1.symm
    have hlen2_eq : P.packing.len γ₂.endIdx = P.packing.len γ₁.startIdx := congrArg P.packing.len (hi2.symm.trans hsame.symm)
    have hlen2s_eq : P.packing.len γ₂.startIdx = P.packing.len γ₁.startIdx := congrArg P.packing.len hsame.symm
    have hlen_i' : k ≤ P.packing.len γ₁.startIdx := hlen_i
    have hW1_le : W₁.length ≤ k := by
      dsimp [W₁, r₁w]
      rw [Walk.length_append, Walk.length_append, Walk.length_castEnd,
        IsChain.walk_length, IsChain.walk_length]
      dsimp [pathExcess, xmin, ymax, x₁, x₂, y₁, y₂, i] at hd_h hb1 hb2 hr1 hr2 ⊢
      simp only [Nat.min_def, Nat.max_def]
      split_ifs <;> omega
    have hW2_le : W₂.length ≤ k := by
      dsimp [W₂, r₂w]
      rw [Walk.length_append, Walk.length_append, Walk.length_castEnd, Walk.length_castStart,
        IsChain.walk_length, IsChain.walk_length]
      dsimp [pathExcess, xmin, ymax, x₁, x₂, y₁, y₂, i] at hd_h hb1 hb2 hr1 hr2 ⊢
      simp only [Nat.min_def, Nat.max_def]
      split_ifs <;> omega
    have hWeq : W₁ = W₂ := hgeo _ _ W₁ W₂ hW1_le hW2_le
    have harcs := congrArg Walk.arcs hWeq
    dsimp [W₁, W₂, r₁w, r₂w] at harcs
    rw [Walk.arcs_append, Walk.arcs_append, Walk.arcs_append, Walk.arcs_append,
      Walk.arcs_castEnd, Walk.arcs_castEnd, Walk.arcs_castStart] at harcs
    have hne1 : γ₁.walk.arcs ≠ [] := fun h => by have := γ₁.walk.length_arcs; rw [h] at this; simp at this; omega
    have hne2 : γ₂.walk.arcs ≠ [] := fun h => by have := γ₂.walk.length_arcs; rw [h] at this; simp at this; omega
    obtain ⟨hpref_len, hr_arcs⟩ := extended_route_eq_implies_route_eq P _ _ _ _ γ₁.walk.arcs γ₂.walk.arcs
      (chain_walk_arcs_are_chain P i xmin x₁ _) (chain_walk_arcs_are_chain P i y₁ ymax _)
      (chain_walk_arcs_are_chain P i xmin x₂ _) (chain_walk_arcs_are_chain P i y₂ ymax _)
      (fun e he => (γ₁.arcs_nonchain P he).2) (fun e he => (γ₂.arcs_nonchain P he).2)
      hne1 hne2 harcs
    have hsupp_eq := Walk.support_eq_of_arcs_eq γ₁.walk γ₂.walk hpos1 hr_arcs
    have hx_eq : x₁.val = x₂.val := by
      rw [Walk.length_arcs, Walk.length_arcs, IsChain.walk_length, IsChain.walk_length] at hpref_len
      dsimp [xmin] at hpref_len; omega
    have hy_eq : y₁.val = y₂.val := by
      have hlast : γ₁.walk.support.getLast? = γ₂.walk.support.getLast? := congrArg List.getLast? hsupp_eq
      rw [Walk.getLast?_support, Walk.getLast?_support] at hlast
      have hveq : P.packing.vert i y₁ = P.packing.vert i y₂ :=
        hy1_eq.symm.trans ((Option.some.inj hlast).trans hy2_eq)
      exact congrArg Fin.val (P.packing.nodup_intra i hveq)
    exact ⟨hx_eq, hy_eq, hsupp_eq⟩

end PackingGeometry

end KGeodeticTuran
