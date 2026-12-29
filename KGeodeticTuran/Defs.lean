/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Basic.Real.Basic

set_option autoImplicit false

@[expose] public section

namespace KGeodeticTuran

/-- A directed graph on vertex type `V` without parallel arcs (arcs are ordered pairs in `V × V`). -/
structure Digraph (V : Type) where
  adj : V → V → Prop

/-- Directed walks in a digraph `G` from `u` to `v`. -/
inductive Digraph.Walk {V : Type} (G : Digraph V) : V → V → Type
  | nil {u : V} : Digraph.Walk G u u
  | cons {u v w : V} (h : G.adj u v) (p : Digraph.Walk G v w) : Digraph.Walk G u w

/-- Number of arcs traversed by a directed walk. -/
def Digraph.Walk.length {V : Type} {G : Digraph V} : ∀ {u v : V}, G.Walk u v → ℕ
  | _, _, .nil => 0
  | _, _, .cons _ p => p.length + 1

/-- A digraph is `k`-geodetic if every ordered pair `(u, v)` has at most one walk of length `≤ k`. -/
def Digraph.IsKGeodetic {V : Type} (G : Digraph V) (k : ℕ) : Prop :=
  ∀ u v : V, ∀ (w₁ w₂ : G.Walk u v), w₁.length ≤ k → w₂.length ≤ k → w₁ = w₂

/-- Positive minimum out-degree and in-degree (`δ⁺(G) ≥ 1` and `δ⁻(G) ≥ 1`: no sources or sinks). -/
def Digraph.NoSourceNoSink {V : Type} (G : Digraph V) : Prop :=
  (∀ u : V, ∃ v : V, G.adj u v) ∧ (∀ v : V, ∃ u : V, G.adj u v)

/-- Strong connectivity: every ordered pair of vertices is joined by a directed walk. -/
def Digraph.StronglyConnected {V : Type} (G : Digraph V) : Prop :=
  ∀ u v : V, Nonempty (G.Walk u v)

/-- Hamiltonicity: a finite digraph admits a directed cycle visiting every vertex once. -/
def Digraph.IsHamiltonian {V : Type} [Fintype V] (G : Digraph V) : Prop :=
  ∃ (hpos : 0 < Fintype.card V) (e : Fin (Fintype.card V) ≃ V),
    ∀ i : Fin (Fintype.card V),
      G.adj (e i) (e ⟨(i.val + 1) % Fintype.card V, Nat.mod_lt _ hpos⟩)

open Classical in
/-- Number of directed arcs `|E(G)|` of a finite digraph. -/
noncomputable def Digraph.edgeCount {V : Type} [Fintype V] (G : Digraph V) : ℕ :=
  (Finset.univ.filter fun p : V × V => G.adj p.1 p.2).card

/-- Directed digraph isomorphism: a vertex bijection preserving arcs in both directions. -/
structure Digraph.Iso {V W : Type} (G : Digraph V) (H : Digraph W) where
  toEquiv : V ≃ W
  map_adj_iff : ∀ u v : V, G.adj u v ↔ H.adj (toEquiv u) (toEquiv v)

/-- Converse digraph `G^rev` obtained by reversing every arc. -/
def Digraph.rev {V : Type} (G : Digraph V) : Digraph V where
  adj u v := G.adj v u

/-- Underlying undirected simple graph `Ḡ`: `{u, v}` is an edge iff `u ≠ v` and `u → v` or `v → u`. -/
def Digraph.underlying {V : Type} (G : Digraph V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (G.adj u v ∨ G.adj v u)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Extremal size formula `f(n, k) = ⌊n/k⌋² + (k - 2)⌊n/k⌋ + 2(n mod k)`. -/
def targetSize (n k : ℕ) : ℕ :=
  (n / k) ^ 2 + (k - 2) * (n / k) + 2 * (n % k)

/-- Explicit polynomial threshold `N(k) = 10^5 k^23`. -/
def thresholdN (k : ℕ) : ℕ :=
  100000 * k ^ 23

/-- The canonical extremal digraph `G(kr, k)` on `Fin r × Fin k` (`r` chains of order `k`). -/
def G_kr (r k : ℕ) : Digraph (Fin r × Fin k) where
  adj u v :=
    (u.1 = v.1 ∧ v.2.val = u.2.val + 1) ∨
    (u.1 ≠ v.1 ∧ u.2.val + 1 = k ∧ v.2.val = 0)

/-- The `n = kr + 1` extremal family `B_{k;r,t}` (`0 ≤ t ≤ r - 1`) on `Option (Fin r × Fin k)`.
    `some (i, j)` represents `u_{i+1, j}` (`0 ≤ i < r, 0 ≤ j < k`) and `none` represents `u_{1, k}`. -/
def B_krt (k r t : ℕ) : Digraph (Option (Fin r × Fin k)) where
  adj
    | some (i, j), some (i', j') =>
        (i = i' ∧ j'.val = j.val + 1) ∨
        (i ≠ i' ∧ j.val + 1 = k ∧ j'.val = 0 ∧
          (i.val ≠ 0 ∨ (1 ≤ i'.val ∧ i'.val ≤ t)))
    | some (i, j), none => i.val = 0 ∧ j.val + 1 = k
    | none, some (i', j') => j'.val = 0 ∧ (i'.val = 0 ∨ t < i'.val)
    | none, none => False

/-- The `n = kr + 1` extremal digraph `C_{k;r}` on `Option (Fin r × Fin k)`. -/
def C_kr (k r : ℕ) : Digraph (Option (Fin r × Fin k)) where
  adj
    | some (i, j), some (i', j') =>
        (i = i' ∧ j'.val = j.val + 1) ∨
        (i.val = 0 ∧ i'.val = 1 ∧ j.val + 1 = k ∧ j'.val = 0) ∨
        (i.val = 1 ∧ i'.val = 0 ∧ j.val + 1 = k ∧ j'.val = 1) ∨
        (i ≠ i' ∧ i.val ≠ 0 ∧ ¬(i.val = 1 ∧ i'.val = 0) ∧ j.val + 1 = k ∧ j'.val = 0)
    | some (i, j), none => i.val = 0 ∧ j.val + 1 = k
    | none, some (i', j') => j'.val = 0 ∧ i'.val ≠ 1
    | none, none => False

/-- The `n = kr + 1` extremal digraph `D_{k;r}` on `Option (Fin r × Fin k)` (`none` is `w`). -/
def D_kr (k r : ℕ) : Digraph (Option (Fin r × Fin k)) where
  adj
    | some (i, j), some (i', j') =>
        (i = i' ∧ j'.val = j.val + 1) ∨
        (i ≠ i' ∧ ¬(i.val < 2 ∧ i'.val < 2) ∧ j.val + 1 = k ∧ j'.val = 0)
    | some (i, j), none => i.val < 2 ∧ j.val + 1 = k
    | none, some (i', j') => i'.val < 2 ∧ j'.val = 0
    | none, none => False

/-- The additional `k = 2` extremal digraph `A_{2;r}` on `Option (Fin r × Fin 2)` (`none` is `w`). -/
def A_2r (r : ℕ) : Digraph (Option (Fin r × Fin 2)) where
  adj
    | some u, some v => (G_kr r 2).adj u v
    | some (i, j), none => i.val = 0 ∧ j.val = 0
    | none, some (i', j') => i'.val = 1 ∧ j'.val = 1
    | none, none => False

/-- Index type for the `2r` extremal digraph classes at `n = kr + 1` (`k ≥ 3`, `kr + 1 ≥ thresholdN k`).
    `inl (inl t)` for `B_{k;r,t}` (`0 ≤ t < r`), `inl (inr t)` for `B'_{k;r,t+1}` (`1 ≤ t+1 ≤ r-2`),
    `inr false` for `C_{k;r}`, and `inr true` for `D_{k;r}`. -/
abbrev ExtremalIdx (r : ℕ) := (Fin r ⊕ Fin (r - 2)) ⊕ Bool

/-- The `2r` extremal digraphs for `n = kr + 1` (`k ≥ 3`, `kr + 1 ≥ thresholdN k`), all on `Option (Fin r × Fin k)`. -/
def extremalDigraph (k r : ℕ) : ExtremalIdx r → Digraph (Option (Fin r × Fin k))
  | Sum.inl (Sum.inl t) => B_krt k r t.val
  | Sum.inl (Sum.inr t) => (B_krt k r (t.val + 1)).rev
  | Sum.inr false => C_kr k r
  | Sum.inr true => D_kr k r

/-- The `2r + 1` extremal digraphs for `n = 2r + 1` (`k = 2`, `2r + 1 ≥ thresholdN 2`), adding `none ↦ A_{2;r}`. -/
def extremalDigraph2 (r : ℕ) : Option (ExtremalIdx r) → Digraph (Option (Fin r × Fin 2))
  | some idx => extremalDigraph 2 r idx
  | none => A_2r r

/-- Vertex set of the `3k`-vertex non-uniqueness digraph `H_k` (`k ≥ 3`):
    `inl 0..2 = a₀..a₂`, `inl 3..5 = b₀..b₂`, `inr (c, j) = p_{c, j+1}` (`0 ≤ j < k - 2`). -/
abbrev VertH (k : ℕ) := Fin 6 ⊕ (Fin 3 × Fin (k - 2))

/-- The Hamiltonian `k`-geodetic digraph `H_k` of order `3k` and size `3k + 3` (`k ≥ 3`). -/
def H_k (k : ℕ) : Digraph (VertH k) where
  adj
    | Sum.inl u, Sum.inl v =>
        (u.val = 0 ∧ v.val = 3) ∨ (u.val = 0 ∧ v.val = 4) ∨
        (u.val = 1 ∧ v.val = 3) ∨ (u.val = 1 ∧ v.val = 4) ∨
        (u.val = 2 ∧ v.val = 5) ∨ (u.val = 2 ∧ v.val = 1)
    | Sum.inl u, Sum.inr (c, j) =>
        j.val = 0 ∧
        ((u.val = 3 ∧ c.val = 0) ∨ (u.val = 4 ∧ c.val = 1) ∨ (u.val = 5 ∧ c.val = 2))
    | Sum.inr (c, j), Sum.inr (c', j') =>
        c = c' ∧ j'.val = j.val + 1
    | Sum.inr (c, j), Sum.inl v =>
        j.val + 1 = k - 2 ∧
        ((c.val = 0 ∧ v.val = 5) ∨ (c.val = 1 ∧ v.val = 2) ∨ (c.val = 2 ∧ v.val = 0))

end KGeodeticTuran
