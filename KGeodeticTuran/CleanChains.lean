/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import KGeodeticTuran.LinearBound
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Zify

set_option autoImplicit false

@[expose] public section

namespace KGeodeticTuran

open Digraph

variable {V : Type}

/-! ### Explicit polynomials in `k` and Lemma 3.1 -/

/-- Explicit constants from Section 3 of `proof.md`. -/
def constA0 (k : ℕ) : ℕ := (2 * k ^ 2 + 3 * k) ^ 2
def constM1 (k : ℕ) : ℕ := k * (1 + k * (k - 1) / 2) * constA0 k
def constJ1 (k : ℕ) : ℕ := (12 * k - 7) * constM1 k
def constD0 (k : ℕ) : ℕ := (2 * k + 1) * (k + 1) * constJ1 k

/-- Lemma 3.1: `D₀ + (5/2) k² D₀² + 2 < 10^5 k^22` for all `k ≥ 2`,
    stated in exact integer arithmetic (`2 * D₀ + 5 * k² * D₀² + 4 < 2 * 10^5 * k^22`). -/
lemma threshold_dominance {k : ℕ} (hk : 2 ≤ k) :
    2 * constD0 k + 5 * k ^ 2 * (constD0 k) ^ 2 + 4 < 2 * (100000 * k ^ 22) := by
  by_cases hk5 : 5 ≤ k
  · have hA0 : 25 * constA0 k ≤ 169 * k ^ 4 := by
      unfold constA0
      have h1 : 5 * (2 * k ^ 2 + 3 * k) ≤ 13 * k ^ 2 := by nlinarith
      have h2 : (5 * (2 * k ^ 2 + 3 * k)) ^ 2 ≤ (13 * k ^ 2) ^ 2 := Nat.pow_le_pow_left h1 2
      nlinarith
    have hbin : 2 * (1 + k * (k - 1) / 2) ≤ k ^ 2 := by
      have h2 : 2 * (k * (k - 1) / 2) ≤ k * (k - 1) := Nat.mul_div_le _ 2
      have hk1' : 1 ≤ k := by omega
      have hk1 : k * (k - 1) + k = k ^ 2 := by zify [hk1']; ring
      omega
    have hM1 : 50 * constM1 k ≤ 169 * k ^ 7 := by
      unfold constM1
      calc 50 * (k * (1 + k * (k - 1) / 2) * constA0 k)
          = k * (2 * (1 + k * (k - 1) / 2)) * (25 * constA0 k) := by ring
        _ ≤ k * k ^ 2 * (169 * k ^ 4) := Nat.mul_le_mul (Nat.mul_le_mul_left k hbin) hA0
        _ = 169 * k ^ 7 := by ring
    have hJ1 : 50 * constJ1 k ≤ 2028 * k ^ 8 := by
      unfold constJ1
      have h12 : 12 * k - 7 ≤ 12 * k := Nat.sub_le _ _
      calc 50 * ((12 * k - 7) * constM1 k)
          = (12 * k - 7) * (50 * constM1 k) := by ring
        _ ≤ (12 * k) * (169 * k ^ 7) := Nat.mul_le_mul h12 hM1
        _ = 2028 * k ^ 8 := by ring
    have hD0_fac : 25 * ((2 * k + 1) * (k + 1)) ≤ 66 * k ^ 2 := by nlinarith
    have hD0 : 1250 * constD0 k ≤ 133848 * k ^ 10 := by
      unfold constD0
      calc 1250 * ((2 * k + 1) * (k + 1) * constJ1 k)
          = (25 * ((2 * k + 1) * (k + 1))) * (50 * constJ1 k) := by ring
        _ ≤ (66 * k ^ 2) * (2028 * k ^ 8) := Nat.mul_le_mul hD0_fac hJ1
        _ = 133848 * k ^ 10 := by ring
    have hD0_simple : constD0 k ≤ 108 * k ^ 10 := by
      have : 1250 * constD0 k ≤ 1250 * (108 * k ^ 10) := by
        calc 1250 * constD0 k ≤ 133848 * k ^ 10 := hD0
          _ ≤ 135000 * k ^ 10 := Nat.mul_le_mul_right _ (by decide)
          _ = 1250 * (108 * k ^ 10) := by ring
      exact Nat.le_of_mul_le_mul_left this (by decide)
    have hD0_sq : (constD0 k) ^ 2 ≤ 11664 * k ^ 20 := by
      calc (constD0 k) ^ 2 ≤ (108 * k ^ 10) ^ 2 := Nat.pow_le_pow_left hD0_simple 2
        _ = 11664 * k ^ 20 := by ring
    have h5 : 5 * k ^ 2 * (constD0 k) ^ 2 ≤ 58320 * k ^ 22 := by
      calc 5 * k ^ 2 * (constD0 k) ^ 2
          ≤ 5 * k ^ 2 * (11664 * k ^ 20) := Nat.mul_le_mul_left _ hD0_sq
        _ = 58320 * k ^ 22 := by ring
    have hk10 : k ^ 10 ≤ k ^ 22 := Nat.pow_le_pow_right (by omega) (by omega)
    have h2D0 : 2 * constD0 k ≤ 216 * k ^ 22 := by
      calc 2 * constD0 k ≤ 2 * (108 * k ^ 10) := Nat.mul_le_mul_left 2 hD0_simple
        _ = 216 * k ^ 10 := by ring
        _ ≤ 216 * k ^ 22 := Nat.mul_le_mul_left 216 hk10
    have hk22 : 1 ≤ k ^ 22 := Nat.one_le_pow 22 k (by omega)
    omega
  · interval_cases k <;> norm_num [constD0, constJ1, constM1, constA0]

/-! ### Clean chains and endpoint sets -/

/-- A sequence of `b` vertices with an arc of `G` at each successive step. The vertices need not be distinct here:
    `IsChain.injective` gives distinctness when `G` is `k`-geodetic and `b ≤ k + 1`. -/
def IsChain (G : Digraph V) (b : ℕ) (Q : Fin b → V) : Prop :=
  ∀ (i : Fin b) (h : i.val + 1 < b), G.adj (Q i) (Q ⟨i.val + 1, h⟩)

/-- A sequence satisfying `IsChain G k Q` with out-degree `1` at each non-last position and in-degree `1` at each
    non-first position. In a `k`-geodetic digraph it is a clean path on `k` distinct vertices. -/
def IsCleanChain [Fintype V] (G : Digraph V) (k : ℕ) (Q : Fin k → V) : Prop :=
  IsChain G k Q ∧
  (∀ i : Fin k, i.val + 1 < k → G.outDeg (Q i) = 1) ∧
  (∀ i : Fin k, 0 < i.val → G.inDeg (Q i) = 1)

/-- Auxiliary walk along a chain `Q` of exact length `d` starting at `a`. -/
def IsChain.walkAux {G : Digraph V} {m : ℕ} {Q : Fin m → V} (hQ : IsChain G m Q) :
    ∀ (d : ℕ) (a : Fin m) (h : a.val + d < m), G.Walk (Q a) (Q ⟨a.val + d, h⟩)
  | 0, a, _ => Walk.castEnd (congrArg Q (Fin.ext (Nat.add_zero a.val).symm)) .nil
  | d + 1, a, h =>
      let ha1 : a.val + 1 < m := by omega
      let q := hQ.walkAux d ⟨a.val + 1, ha1⟩ (by dsimp; omega)
      .cons (hQ a ha1) (Walk.castEnd (congrArg Q (Fin.ext (by dsimp; omega))) q)

lemma IsChain.walkAux_length {G : Digraph V} {m : ℕ} {Q : Fin m → V} (hQ : IsChain G m Q) :
    ∀ (d : ℕ) (a : Fin m) (h : a.val + d < m), (hQ.walkAux d a h).length = d
  | 0, _, _ => by simp [IsChain.walkAux, Walk.length]
  | d + 1, a, h => by
      simp [IsChain.walkAux, Walk.length, hQ.walkAux_length d ⟨a.val + 1, by omega⟩ (by dsimp; omega)]

lemma IsChain.mem_support_walkAux {G : Digraph V} {m : ℕ} {Q : Fin m → V} (hQ : IsChain G m Q) :
    ∀ (d : ℕ) (a : Fin m) (h : a.val + d < m) (z : V),
      z ∈ (hQ.walkAux d a h).support → ∃ c : Fin m, a.val ≤ c.val ∧ c.val ≤ a.val + d ∧ z = Q c
  | 0, a, _, z, hz => by
      simp [IsChain.walkAux, Walk.support] at hz
      exact ⟨a, le_rfl, by omega, hz⟩
  | d + 1, a, h, z, hz => by
      simp only [IsChain.walkAux, Walk.support, List.mem_cons, Walk.support_castEnd] at hz
      rcases hz with rfl | hz'
      · exact ⟨a, le_rfl, by omega, rfl⟩
      · obtain ⟨c, hc1, hc2, rfl⟩ := hQ.mem_support_walkAux d ⟨a.val + 1, by omega⟩ (by dsimp; omega) z hz'
        exact ⟨c, by dsimp at hc1; omega, by dsimp at hc2; omega, rfl⟩

/-- Directed walk along a chain `Q` from index `a` to index `b` (`a ≤ b`). -/
def IsChain.walk {G : Digraph V} {m : ℕ} {Q : Fin m → V} (hQ : IsChain G m Q)
    (a b : Fin m) (hab : a.val ≤ b.val) : G.Walk (Q a) (Q b) :=
  Walk.castEnd (congrArg Q (Fin.ext (by dsimp; omega))) (hQ.walkAux (b.val - a.val) a (by have := b.isLt; omega))

lemma IsChain.walk_length {G : Digraph V} {m : ℕ} {Q : Fin m → V} (hQ : IsChain G m Q)
    (a b : Fin m) (hab : a.val ≤ b.val) :
    (hQ.walk a b hab).length = b.val - a.val := by
  simp [IsChain.walk, IsChain.walkAux_length]

lemma IsChain.mem_support_walk {G : Digraph V} {m : ℕ} {Q : Fin m → V} (hQ : IsChain G m Q)
    (a b : Fin m) (hab : a.val ≤ b.val) (z : V) (hz : z ∈ (hQ.walk a b hab).support) :
    ∃ c : Fin m, a.val ≤ c.val ∧ c.val ≤ b.val ∧ z = Q c := by
  simp only [IsChain.walk, Walk.support_castEnd] at hz
  obtain ⟨c, hc1, hc2, rfl⟩ := hQ.mem_support_walkAux (b.val - a.val) a (by have := b.isLt; omega) z hz
  exact ⟨c, hc1, by omega, rfl⟩

private lemma no_closed_walk_of_eq {G : Digraph V} {k : ℕ} (hgeo : G.IsKGeodetic k)
    {x y : V} (p : G.Walk x y) (hxy : x = y) (hpos : 1 ≤ p.length) (hle : p.length ≤ k) : False := by
  subst hxy
  exact hgeo.no_closed_walk p hpos hle

lemma IsChain.injective {G : Digraph V} {k m : ℕ} (hgeo : G.IsKGeodetic k)
    {Q : Fin m → V} (hQ : IsChain G m Q) (hm : m ≤ k + 1) : Function.Injective Q := by
  intro a b hab
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact no_closed_walk_of_eq hgeo (hQ.walk a b (le_of_lt hlt)) hab
      (by rw [hQ.walk_length]; omega) (by rw [hQ.walk_length]; have := b.isLt; omega)
  · exact no_closed_walk_of_eq hgeo (hQ.walk b a (le_of_lt hgt)) hab.symm
      (by rw [hQ.walk_length]; omega) (by rw [hQ.walk_length]; have := a.isLt; omega)

/-- Data from Section 3: `p ≥ 2` pairwise vertex-disjoint clean sequences of `k` vertices, sets `A, B` of `r = ⌊n / k⌋`
    vertices containing their starts and ends, endpoint uniqueness (`hP1`, `hP2`) and `(P3)`. In a `k`-geodetic digraph
    the sequences are paths, and endpoint uniqueness gives `(P1)` and `(P2)`. -/
structure CleanEndpointData [Fintype V] (G : Digraph V) (k : ℕ) where
  p : ℕ
  hp2 : 2 ≤ p
  hpr : p ≤ Fintype.card V / k
  Q : Fin p → Fin k → V
  hQ_clean : ∀ i : Fin p, IsCleanChain G k (Q i)
  hQ_disj : ∀ i j : Fin p, i ≠ j → ∀ a b : Fin k, Q i a ≠ Q j b
  A : Finset V
  B : Finset V
  hA_card : A.card = Fintype.card V / k
  hB_card : B.card = Fintype.card V / k
  hQ_start_A : ∀ (i : Fin p) (hk : 0 < k), Q i ⟨0, hk⟩ ∈ A
  hQ_end_B : ∀ (i : Fin p) (hk : 0 < k), Q i ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ ∈ B
  hP1 : ∀ a₁ ∈ A, ∀ a₂ ∈ A, ∀ v : V,
    (∃ w₁ : G.Walk a₁ v, w₁.length ≤ k - 1) →
    (∃ w₂ : G.Walk a₂ v, w₂.length ≤ k - 1) → a₁ = a₂
  hP2 : ∀ b₁ ∈ B, ∀ b₂ ∈ B, ∀ u : V,
    (∃ w₁ : G.Walk u b₁, w₁.length ≤ k - 1) →
    (∃ w₂ : G.Walk u b₂, w₂.length ≤ k - 1) → b₁ = b₂
  hP3 : ∀ a ∈ A, ∀ b ∈ B, ∀ w : G.Walk a b, k - 1 ≤ w.length

/-- Pure real quadratic-root bound factored out to keep `deficit_linear_bound` fast. -/
private lemma sqrt_quad_bound (x y c : ℝ) (hy : 0 ≤ y) (hc : 3 ≤ c)
    (hq : x ^ 2 ≤ 5 * y ^ 2 + 2 * c * (y * x)) : x ≤ (2 * c + 1) * y := by
  have hsq_le : (x - c * y) ^ 2 ≤ ((c + 1) * y) ^ 2 := by nlinarith
  have h := Real.sqrt_le_sqrt hsq_le
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq (mul_nonneg (by linarith) hy)] at h
  linarith [le_abs_self (x - c * y)]

open Classical in
/-- Helper: partition the arcs of `G` across `U` and `X = univ \ U` without unfolding `U`. -/
private lemma edgeCount_quad_partition [Fintype V] [DecidableEq V] (G : Digraph V) (U : Finset V) :
    let X := Finset.univ \ U
    G.edgeCount =
      (Finset.univ.filter fun uv : V × V => G.adj uv.1 uv.2 ∧ uv.1 ∈ U ∧ uv.2 ∈ U).card +
      (Finset.univ.filter fun uv : V × V => G.adj uv.1 uv.2 ∧ uv.1 ∈ U ∧ uv.2 ∈ X).card +
      (Finset.univ.filter fun uv : V × V => G.adj uv.1 uv.2 ∧ uv.1 ∈ X ∧ uv.2 ∈ U).card +
      (Finset.univ.filter fun uv : V × V => G.adj uv.1 uv.2 ∧ uv.1 ∈ X ∧ uv.2 ∈ X).card := by
  intro X
  let E_all := Finset.univ.filter fun uv : V × V => G.adj uv.1 uv.2
  let E_UU := Finset.univ.filter fun uv : V × V => G.adj uv.1 uv.2 ∧ uv.1 ∈ U ∧ uv.2 ∈ U
  let E_UX := Finset.univ.filter fun uv : V × V => G.adj uv.1 uv.2 ∧ uv.1 ∈ U ∧ uv.2 ∈ X
  let E_XU := Finset.univ.filter fun uv : V × V => G.adj uv.1 uv.2 ∧ uv.1 ∈ X ∧ uv.2 ∈ U
  let E_XX := Finset.univ.filter fun uv : V × V => G.adj uv.1 uv.2 ∧ uv.1 ∈ X ∧ uv.2 ∈ X
  have hX_iff : ∀ v : V, v ∈ X ↔ v ∉ U := fun v => by simp [X]
  have hunion : E_all = ((E_UU ∪ E_UX) ∪ E_XU) ∪ E_XX := by
    ext ⟨u, v⟩
    simp only [E_UU, E_UX, E_XU, E_XX, E_all, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, hX_iff]
    tauto
  have hdisj1 : Disjoint E_UU E_UX :=
    Finset.disjoint_left.mpr fun z h1 h2 =>
      (hX_iff z.2).mp (Finset.mem_filter.mp h2).2.2.2 (Finset.mem_filter.mp h1).2.2.2
  have hdisj2 : Disjoint (E_UU ∪ E_UX) E_XU :=
    Finset.disjoint_left.mpr fun z h1 h2 => by
      have hzX : z.1 ∉ U := (hX_iff z.1).mp (Finset.mem_filter.mp h2).2.2.1
      rcases Finset.mem_union.mp h1 with h1' | h1'
      · exact hzX (Finset.mem_filter.mp h1').2.2.1
      · exact hzX (Finset.mem_filter.mp h1').2.2.1
  have hdisj3 : Disjoint ((E_UU ∪ E_UX) ∪ E_XU) E_XX :=
    Finset.disjoint_left.mpr fun z h1 h2 => by
      have hz1 : z.1 ∉ U := (hX_iff z.1).mp (Finset.mem_filter.mp h2).2.2.1
      have hz2 : z.2 ∉ U := (hX_iff z.2).mp (Finset.mem_filter.mp h2).2.2.2
      rcases Finset.mem_union.mp h1 with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1' | h1'
        · exact hz1 (Finset.mem_filter.mp h1').2.2.1
        · exact hz1 (Finset.mem_filter.mp h1').2.2.1
      · exact hz2 (Finset.mem_filter.mp h3).2.2.2
  have hEall : G.edgeCount = E_all.card := rfl
  rw [hEall, hunion, Finset.card_union_of_disjoint hdisj3, Finset.card_union_of_disjoint hdisj2,
    Finset.card_union_of_disjoint hdisj1]

/-- Helper for Step 3.4: assemble `CleanEndpointData G k` from clean chains and full safe sets. -/
private lemma build_clean_endpoint_data [Fintype V] [DecidableEq V] {G : Digraph V} {k p : ℕ}
    (hk : 2 ≤ k) (hgeo : G.IsKGeodetic k) (hp2 : 2 ≤ p) (hpr : p ≤ Fintype.card V / k)
    (Q : Fin p → Fin k → V)
    (hQ_clean : ∀ i : Fin p, IsCleanChain G k (Q i))
    (hQ_disj : ∀ i j : Fin p, i ≠ j → ∀ a b : Fin k, Q i a ≠ Q j b)
    (iStar jStar : Fin p)
    (Splus_i Sminus_j : Finset V)
    (hSp_card : Splus_i.card = Fintype.card V / k - p)
    (hSm_card : Sminus_j.card = Fintype.card V / k - p)
    (hSp_sub : ∀ x ∈ Splus_i,
      x ∉ (Finset.univ.biUnion fun i : Fin p => Finset.univ.image (Q i)) ∧
      G.adj (Q iStar ⟨k - 1, by omega⟩) x ∧
      (∀ (j : Fin p) (w : G.Walk x (Q j ⟨0, by omega⟩)), k ≤ w.length))
    (hSm_sub : ∀ y ∈ Sminus_j,
      y ∉ (Finset.univ.biUnion fun i : Fin p => Finset.univ.image (Q i)) ∧
      G.adj y (Q jStar ⟨0, by omega⟩) ∧
      (∀ (i : Fin p) (w : G.Walk (Q i ⟨k - 1, by omega⟩) y), k ≤ w.length)) :
    Nonempty (CleanEndpointData G k) := by
  classical
  have hk_pos_nat : 0 < k := by omega
  let Uclean : Finset V := Finset.univ.biUnion fun i : Fin p => Finset.univ.image (Q i)
  let aOf : Fin p → V := fun i => Q i ⟨0, hk_pos_nat⟩
  let eOf : Fin p → V := fun i => Q i ⟨k - 1, by omega⟩
  have hclean_out : ∀ (i : Fin p) (j : Fin k) (v : V), G.adj (Q i j) v →
      (∃ hj : j.val + 1 < k, v = Q i ⟨j.val + 1, hj⟩) ∨ j.val + 1 = k := by
    intro i j v hadj
    by_cases hj : j.val + 1 < k
    · left
      have hdeg1 : G.outDeg (Q i j) = 1 := (hQ_clean i).2.1 j hj
      have h1 : v ∈ G.outN (Q i j) := (mem_outN G _ _).mpr hadj
      have h2 : Q i ⟨j.val + 1, hj⟩ ∈ G.outN (Q i j) := (mem_outN G _ _).mpr ((hQ_clean i).1 j hj)
      exact ⟨hj, Finset.card_le_one.mp (le_of_eq hdeg1) v h1 _ h2⟩
    · right; have := j.isLt; omega
  have hclean_in : ∀ (i : Fin p) (j : Fin k) (u : V), G.adj u (Q i j) →
      (∃ hj : 0 < j.val, u = Q i ⟨j.val - 1, by omega⟩) ∨ j.val = 0 := by
    intro i j u hadj
    by_cases hpos : 0 < j.val
    · left
      have hdeg1 : G.inDeg (Q i j) = 1 := (hQ_clean i).2.2 j hpos
      have h2 : Q i ⟨j.val - 1, by omega⟩ ∈ G.inN (Q i j) := (mem_inN G _ _).mpr (by
        have hstep := (hQ_clean i).1 ⟨j.val - 1, by omega⟩ (by dsimp; have := j.isLt; omega)
        have hfin : (⟨(⟨j.val - 1, by omega⟩ : Fin k).val + 1, by dsimp; have := j.isLt; omega⟩ : Fin k) = j :=
          Fin.ext (by dsimp; omega)
        rwa [hfin] at hstep)
      exact ⟨hpos, Finset.card_le_one.mp (le_of_eq hdeg1) u ((mem_inN G _ _).mpr hadj) _ h2⟩
    · right; omega
  have hsafeOut_not_U : ∀ {x z : V},
      x ∉ Uclean → (∀ (j : Fin p) (w : G.Walk x (aOf j)), k ≤ w.length) →
      ∀ (w : G.Walk x z), w.length ≤ k - 1 → z ∉ Uclean := by
    suffices h : ∀ (m : ℕ) {x z : V},
        x ∉ Uclean → (∀ (j : Fin p) (w : G.Walk x (aOf j)), k ≤ w.length) →
        ∀ (w : G.Walk x z), w.length = m → m ≤ k - 1 → z ∉ Uclean from
      fun {x z} hx hsf w hlen => h w.length hx hsf w rfl hlen
    intro m
    induction m with
    | zero =>
        intro x z hx _ w hlen _
        cases w with
        | nil => exact hx
        | cons _ _ => simp [Walk.length] at hlen
    | succ m ih =>
        intro x z hx hsf w hlen hle hzU
        obtain ⟨u, w', hadj, _, hw'len⟩ := Walk.split_last w (by omega)
        have huNotU : u ∉ Uclean := ih hx hsf w' (by omega) (by omega)
        obtain ⟨idx, _, hzQ⟩ := Finset.mem_biUnion.mp hzU
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hzQ
        rcases hclean_in idx j u hadj with ⟨hjpos, hu_eq⟩ | hj0
        · exact huNotU (by rw [hu_eq]; exact Finset.mem_biUnion.mpr ⟨idx, Finset.mem_univ _,
            Finset.mem_image.mpr ⟨⟨j.val - 1, by omega⟩, Finset.mem_univ _, rfl⟩⟩)
        · have hj_eq : j = ⟨0, hk_pos_nat⟩ := Fin.ext hj0
          have hwalk := hsf idx (Walk.castEnd (congrArg (Q idx) hj_eq) w)
          rw [Walk.length_castEnd] at hwalk; omega
  have hsafeIn_not_U : ∀ {y z : V},
      y ∉ Uclean → (∀ (i : Fin p) (w : G.Walk (eOf i) y), k ≤ w.length) →
      ∀ (w : G.Walk z y), w.length ≤ k - 1 → z ∉ Uclean := by
    intro y z hy hsf w hlen
    induction w with
    | nil => exact hy
    | cons hadj w' ih =>
        rename_i u₁ u₂ u₃
        have hu2NotU : u₂ ∉ Uclean := ih hy hsf (by simp only [Walk.length] at hlen; omega)
        intro hu1U
        obtain ⟨idx, _, hu1Q⟩ := Finset.mem_biUnion.mp hu1U
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu1Q
        rcases hclean_out idx j u₂ hadj with ⟨hjlt, hu2_eq⟩ | hjend
        · exact hu2NotU (by rw [hu2_eq]; exact Finset.mem_biUnion.mpr ⟨idx, Finset.mem_univ _,
            Finset.mem_image.mpr ⟨⟨j.val + 1, hjlt⟩, Finset.mem_univ _, rfl⟩⟩)
        · have hj_eq : j = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          have hwalk := hsf idx (Walk.castStart (congrArg (Q idx) hj_eq) (.cons hadj w'))
          rw [Walk.length_castStart] at hwalk; omega
  have hwalk_from_start : ∀ (i : Fin p) {z : V} (w : G.Walk (aOf i) z) (hl : w.length ≤ k - 1),
      z = Q i ⟨w.length, by omega⟩ := by
    intro i z w hl
    have haux : ∀ {a b : V} (r : G.Walk a b) (j : Fin k),
        a = Q i j → ∀ (hlt : j.val + r.length < k), b = Q i ⟨j.val + r.length, hlt⟩ := by
      intro a b r
      induction r with
      | nil => intro j ha _; subst ha; simp [Walk.length]
      | cons hadj r' ih =>
          rename_i u₁ u₂ u₃
          intro j ha hlt
          rw [ha] at hadj
          have hlt' : j.val + (r'.length + 1) < k := hlt
          rcases hclean_out i j u₂ hadj with ⟨hjlt, rfl⟩ | hend
          · have hrec := ih ⟨j.val + 1, hjlt⟩ rfl (by dsimp; omega)
            have hfin : (⟨j.val + 1 + r'.length, by omega⟩ : Fin k) = ⟨j.val + (r'.length + 1), hlt'⟩ :=
              Fin.ext (by dsimp; omega)
            simpa [Walk.length, hfin] using hrec
          · omega
    simpa [aOf] using haux w ⟨0, hk_pos_nat⟩ rfl (by dsimp; omega)
  have hwalk_to_end : ∀ (j : Fin p) {z : V} (w : G.Walk z (eOf j)) (hl : w.length ≤ k - 1),
      z = Q j ⟨k - 1 - w.length, by omega⟩ := by
    intro j z w hl
    have haux : ∀ {a b : V} (r : G.rev.Walk a b) (idx : Fin k),
        a = Q j idx → r.length ≤ idx.val → b = Q j ⟨idx.val - r.length, by omega⟩ := by
      intro a b r
      induction r with
      | nil => intro idx ha _; subst ha; simp [Walk.length]
      | cons hadj r' ih =>
          rename_i u₁ u₂ u₃
          intro idx ha hle
          rw [ha] at hadj
          simp [Walk.length] at hle
          rcases hclean_in j idx u₂ hadj with ⟨hpos, rfl⟩ | hzero
          · have hrec := ih ⟨idx.val - 1, by omega⟩ rfl (by dsimp; omega)
            have hfin : (⟨idx.val - 1 - r'.length, by omega⟩ : Fin k) = ⟨idx.val - (r'.length + 1), by omega⟩ :=
              Fin.ext (by dsimp; omega)
            simpa [Walk.length, hfin] using hrec
          · omega
    have h := haux w.reverse ⟨k - 1, by omega⟩ rfl (by rw [Walk.length_reverse]; dsimp; exact hl)
    simpa [Walk.length_reverse] using h
  let startsSet : Finset V := Finset.univ.image aOf
  let endsSet : Finset V := Finset.univ.image eOf
  let A : Finset V := startsSet ∪ Splus_i
  let B : Finset V := endsSet ∪ Sminus_j
  have hstarts_card : startsSet.card = p := by
    rw [Finset.card_image_of_injective _ (fun i j h => by
      by_contra hne; exact hQ_disj i j hne ⟨0, hk_pos_nat⟩ ⟨0, hk_pos_nat⟩ h),
      Finset.card_univ, Fintype.card_fin]
  have hends_card : endsSet.card = p := by
    rw [Finset.card_image_of_injective _ (fun i j h => by
      by_contra hne; exact hQ_disj i j hne ⟨k - 1, by omega⟩ ⟨k - 1, by omega⟩ h),
      Finset.card_univ, Fintype.card_fin]
  have hA_disj : Disjoint startsSet Splus_i := Finset.disjoint_left.mpr fun z h1 h2 => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
    exact (hSp_sub _ h2).1 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
      Finset.mem_image.mpr ⟨⟨0, hk_pos_nat⟩, Finset.mem_univ _, rfl⟩⟩)
  have hB_disj : Disjoint endsSet Sminus_j := Finset.disjoint_left.mpr fun z h1 h2 => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
    exact (hSm_sub _ h2).1 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
      Finset.mem_image.mpr ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, rfl⟩⟩)
  have hA_card : A.card = Fintype.card V / k := by
    rw [Finset.card_union_of_disjoint hA_disj, hstarts_card, hSp_card]; omega
  have hB_card : B.card = Fintype.card V / k := by
    rw [Finset.card_union_of_disjoint hB_disj, hends_card, hSm_card]; omega
  refine ⟨⟨p, hp2, hpr, Q, hQ_clean, hQ_disj, A, B, hA_card, hB_card,
    fun i _ => Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩),
    fun i _ => Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩),
    ?_, ?_, ?_⟩⟩
  · -- (P1)
    intro a₁ ha₁ a₂ ha₂ v ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩
    rcases Finset.mem_union.mp ha₁ with h1 | h1 <;> rcases Finset.mem_union.mp ha₂ with h2 | h2
    · obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp h2
      have hv1 := hwalk_from_start i₁ w₁ hw₁
      have hv2 := hwalk_from_start i₂ w₂ hw₂
      by_contra hne
      exact hQ_disj i₁ i₂ (fun h => hne (congrArg aOf h)) ⟨w₁.length, by omega⟩ ⟨w₂.length, by omega⟩
        (hv1.symm.trans hv2)
    · obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp h1
      have hvU : v ∈ Uclean := by
        rw [hwalk_from_start i₁ w₁ hw₁]
        exact Finset.mem_biUnion.mpr ⟨i₁, Finset.mem_univ _,
          Finset.mem_image.mpr ⟨⟨w₁.length, by omega⟩, Finset.mem_univ _, rfl⟩⟩
      exact absurd hvU (hsafeOut_not_U (hSp_sub _ h2).1 (hSp_sub _ h2).2.2 w₂ hw₂)
    · obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp h2
      have hvU : v ∈ Uclean := by
        rw [hwalk_from_start i₂ w₂ hw₂]
        exact Finset.mem_biUnion.mpr ⟨i₂, Finset.mem_univ _,
          Finset.mem_image.mpr ⟨⟨w₂.length, by omega⟩, Finset.mem_univ _, rfl⟩⟩
      exact absurd hvU (hsafeOut_not_U (hSp_sub _ h1).1 (hSp_sub _ h1).2.2 w₁ hw₁)
    · have ha1_adj : G.adj (eOf iStar) a₁ := (hSp_sub _ h1).2.1
      have ha2_adj : G.adj (eOf iStar) a₂ := (hSp_sub _ h2).2.1
      have heq := hgeo (eOf iStar) v (.cons ha1_adj w₁) (.cons ha2_adj w₂)
        (by simp [Walk.length]; omega) (by simp [Walk.length]; omega)
      have hs := congrArg Walk.support heq
      simp only [Walk.support, List.cons.injEq] at hs
      exact Option.some.inj (by rw [← w₁.head_support, hs.2, w₂.head_support])
  · -- (P2)
    intro b₁ hb₁ b₂ hb₂ u ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩
    rcases Finset.mem_union.mp hb₁ with h1 | h1 <;> rcases Finset.mem_union.mp hb₂ with h2 | h2
    · obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp h2
      have hu1 := hwalk_to_end j₁ w₁ hw₁
      have hu2 := hwalk_to_end j₂ w₂ hw₂
      by_contra hne
      exact hQ_disj j₁ j₂ (fun h => hne (congrArg eOf h)) ⟨k - 1 - w₁.length, by omega⟩
        ⟨k - 1 - w₂.length, by omega⟩ (hu1.symm.trans hu2)
    · obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp h1
      have huU : u ∈ Uclean := by
        rw [hwalk_to_end j₁ w₁ hw₁]
        exact Finset.mem_biUnion.mpr ⟨j₁, Finset.mem_univ _,
          Finset.mem_image.mpr ⟨⟨k - 1 - w₁.length, by omega⟩, Finset.mem_univ _, rfl⟩⟩
      exact absurd huU (hsafeIn_not_U (hSm_sub _ h2).1 (hSm_sub _ h2).2.2 w₂ hw₂)
    · obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp h2
      have huU : u ∈ Uclean := by
        rw [hwalk_to_end j₂ w₂ hw₂]
        exact Finset.mem_biUnion.mpr ⟨j₂, Finset.mem_univ _,
          Finset.mem_image.mpr ⟨⟨k - 1 - w₂.length, by omega⟩, Finset.mem_univ _, rfl⟩⟩
      exact absurd huU (hsafeIn_not_U (hSm_sub _ h1).1 (hSm_sub _ h1).2.2 w₁ hw₁)
    · have hb1_adj : G.adj b₁ (aOf jStar) := (hSm_sub _ h1).2.1
      have hb2_adj : G.adj b₂ (aOf jStar) := (hSm_sub _ h2).2.1
      have heq := hgeo u (aOf jStar) (w₁.append (.single hb1_adj)) (w₂.append (.single hb2_adj))
        (by rw [Walk.length_append, Walk.length_single]; omega)
        (by rw [Walk.length_append, Walk.length_single]; omega)
      exact Walk.append_single_inj w₁ hb1_adj w₂ hb2_adj heq
  · -- (P3)
    intro a ha b hb w
    by_contra hlt; push Not at hlt
    rcases Finset.mem_union.mp ha with h1 | h1 <;> rcases Finset.mem_union.mp hb with h2 | h2
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h2
      have hloc := hwalk_from_start i w (by omega)
      by_cases hij : i = j
      · subst hij
        have hloc' : Q i ⟨k - 1, by omega⟩ = Q i ⟨w.length, by omega⟩ := hloc
        have hval := congrArg Fin.val ((hQ_clean i).1.injective hgeo (by omega) hloc')
        dsimp at hval; omega
      · exact hQ_disj j i (Ne.symm hij) ⟨k - 1, by omega⟩ ⟨w.length, by omega⟩ hloc
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
      have hbU : b ∈ Uclean := by
        rw [hwalk_from_start i w (by omega)]
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
          Finset.mem_image.mpr ⟨⟨w.length, by omega⟩, Finset.mem_univ _, rfl⟩⟩
      exact (hSm_sub _ h2).1 hbU
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h2
      have hbNotU := hsafeOut_not_U (hSp_sub _ h1).1 (hSp_sub _ h1).2.2 w (by omega)
      exact hbNotU (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
        Finset.mem_image.mpr ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, rfl⟩⟩)
    · have ha_adj : G.adj (eOf iStar) a := (hSp_sub _ h1).2.1
      have := (hSm_sub _ h2).2.2 iStar (.cons ha_adj w)
      simp [Walk.length] at this; omega

/-- Pure natural-number inequality `|P| + |Q| ≤ |P × Q \ diag| + 2` for nonempty finite sets. -/
private lemma nat_pair_cover_ineq (a b c d : ℕ) (h : d + c = a * b)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hca : c ≤ a) (hcb : c ≤ b) : a + b ≤ d + 2 := by
  have haux : ∀ x y : ℕ, 2 ≤ x → 2 ≤ y → 2 * x + y ≤ x * y + 2 := by
    intro x y hx hy; zify; nlinarith
  by_cases hab : a ≤ b
  · by_cases ha1 : a = 1
    · subst ha1; omega
    · have h2 := haux a b (by omega) (by omega); omega
  · by_cases hb1 : b = 1
    · subst hb1; omega
    · have h2 := haux b a (by omega) (by omega); rw [Nat.mul_comm b a] at h2; omega

/-- Step 3.1: For a source- and sink-free `k`-geodetic digraph with `k ≥ 2`, `n ≥ N(k)` and `m ≥ f(n, k)`,
    `V₀ ≠ ∅` and `E ≤ A₀ n = k A₀ R`. -/
lemma deficit_linear_bound [Fintype V] {G : Digraph V} {k : ℕ}
    (hk : 2 ≤ k) (hn : thresholdN k ≤ Fintype.card V)
    (hgeo : G.IsKGeodetic k) (hdeg : G.NoSourceNoSink)
    (hm : targetSize (Fintype.card V) k ≤ G.edgeCount) :
    let n : ℝ := (Fintype.card V : ℝ)
    let R : ℝ := n / (k : ℝ)
    let E : ℝ := R ^ 2 - ((heavyArcs G k (highOutSet G)).card : ℝ)
    (highOutSet G).Nonempty ∧ 0 ≤ E ∧ E ≤ (constA0 k : ℝ) * n := by
  classical
  intro n R E
  have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hn_ge_N : (100000 : ℝ) * (k : ℝ) ^ 23 ≤ n := by
    have : ((thresholdN k : ℕ) : ℝ) ≤ n := Nat.cast_le.mpr hn
    unfold thresholdN at this; push_cast at this; exact this
  have hn_pos : 0 < n := by
    have : (1 : ℝ) ≤ (k : ℝ) ^ 23 := one_le_pow₀ (by linarith)
    linarith
  have hn4 : 4 * k ^ 2 ≤ Fintype.card V := by
    have hk2 : k ^ 2 ≤ k ^ 23 := Nat.pow_le_pow_right (by omega) (by omega)
    unfold thresholdN at hn; omega
  have hr_div : Fintype.card V = k * (Fintype.card V / k) + Fintype.card V % k :=
    (Nat.div_add_mod _ _).symm
  let r_nat := Fintype.card V / k
  let s_nat := Fintype.card V % k
  have hs_lt : s_nat < k := Nat.mod_lt _ (by omega)
  have hn_eq : n = (k : ℝ) * (r_nat : ℝ) + (s_nat : ℝ) := by
    dsimp [n, r_nat, s_nat]; exact_mod_cast hr_div
  have hr_r : (r_nat : ℝ) + (s_nat : ℝ) / (k : ℝ) = R := by
    dsimp [R]; rw [hn_eq]; field_simp
  have hm_r : (r_nat : ℝ) ^ 2 + ((k : ℝ) - 2) * (r_nat : ℝ) + 2 * (s_nat : ℝ) ≤ (G.edgeCount : ℝ) := by
    have hcast : ((targetSize (Fintype.card V) k : ℕ) : ℝ) ≤ (G.edgeCount : ℝ) := Nat.cast_le.mpr hm
    unfold targetSize at hcast
    have hk2 : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by rw [Nat.cast_sub hk, Nat.cast_ofNat]
    push_cast [hk2] at hcast
    exact hcast
  have hV0 : (highOutSet G).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hm_le : (G.edgeCount : ℝ) ≤ n * Real.sqrt n := by
      have hsum : (G.edgeCount : ℝ) = ∑ u : V, (G.outDeg u : ℝ) := by
        exact_mod_cast edgeCount_eq_sum_outDeg G
      rw [hsum]
      calc ∑ u : V, (G.outDeg u : ℝ)
          ≤ ∑ _u : V, Real.sqrt n := by
            refine Finset.sum_le_sum fun u _ => ?_
            have hnot : u ∉ highOutSet G := by rw [hemp]; exact Finset.notMem_empty u
            simp only [highOutSet, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
            exact le_of_lt hnot
        _ = n * Real.sqrt n := by simp [n]
    have h4k4 : 4 * (k : ℝ) ^ 4 < n := by
      have : (k : ℝ) ^ 4 ≤ (k : ℝ) ^ 23 := pow_le_pow_right₀ (by linarith) (by omega)
      linarith
    have hsqrt_lt : Real.sqrt n < n / (2 * (k : ℝ) ^ 2) := by
      have hsq : n < (n / (2 * (k : ℝ) ^ 2)) ^ 2 := by
        rw [div_pow, lt_div_iff₀ (by positivity)]
        have : (2 * (k : ℝ) ^ 2) ^ 2 = 4 * (k : ℝ) ^ 4 := by ring
        rw [this]; nlinarith [h4k4, hn_pos]
      calc Real.sqrt n < Real.sqrt ((n / (2 * (k : ℝ) ^ 2)) ^ 2) := Real.sqrt_lt_sqrt (le_of_lt hn_pos) hsq
        _ = n / (2 * (k : ℝ) ^ 2) := Real.sqrt_sq (by positivity)
    have hm_lt : (G.edgeCount : ℝ) < R ^ 2 / 2 := by
      have hprod_eq : n * (n / (2 * (k : ℝ) ^ 2)) = R ^ 2 / 2 := by dsimp [R]; field_simp
      nlinarith [hm_le, hsqrt_lt, hn_pos, hprod_eq]
    have hR_ge : 10 ≤ R := by
      dsimp [R]; rw [le_div_iff₀ hk_pos]
      have : (k : ℝ) ≤ (k : ℝ) ^ 23 := le_self_pow₀ (by linarith) (by omega)
      linarith
    have hr_ge : R - 1 < (r_nat : ℝ) := by
      have hs1 : (s_nat : ℝ) / (k : ℝ) < 1 := (div_lt_one hk_pos).mpr (by exact_mod_cast hs_lt)
      linarith [hr_r]
    have hr2_ge : R ^ 2 / 2 ≤ (r_nat : ℝ) ^ 2 := by nlinarith [hR_ge, hr_ge]
    have hnn : 0 ≤ ((k : ℝ) - 2) * (r_nat : ℝ) + 2 * (s_nat : ℝ) := by positivity
    linarith [hm_r, hm_lt, hr2_ge, hnn]
  obtain ⟨hE_nonneg, hmaster⟩ := edgeCount_master_ineq hk hn4 hgeo hdeg hV0
  have hR2_sub_f : R ^ 2 - (G.edgeCount : ℝ) ≤ n / 2 := by
    have hs_nonneg : (0 : ℝ) ≤ (s_nat : ℝ) := Nat.cast_nonneg _
    have hs_lt_k : (s_nat : ℝ) < (k : ℝ) := by exact_mod_cast hs_lt
    have hr_nonneg : (0 : ℝ) ≤ (r_nat : ℝ) := Nat.cast_nonneg _
    have hdiff : R ^ 2 - ((r_nat : ℝ) ^ 2 + ((k : ℝ) - 2) * (r_nat : ℝ) + 2 * (s_nat : ℝ)) =
        (2 * (s_nat : ℝ) / (k : ℝ) - ((k : ℝ) - 2)) * (r_nat : ℝ) +
        ((s_nat : ℝ) / (k : ℝ)) ^ 2 - 2 * (s_nat : ℝ) := by
      rw [← hr_r]; ring
    have hsk_le : (s_nat : ℝ) / (k : ℝ) ≤ 1 := le_of_lt ((div_lt_one hk_pos).mpr hs_lt_k)
    have hsk_nn : 0 ≤ (s_nat : ℝ) / (k : ℝ) := div_nonneg hs_nonneg (le_of_lt hk_pos)
    have hcoeff : 2 * (s_nat : ℝ) / (k : ℝ) - ((k : ℝ) - 2) ≤ (k : ℝ) / 2 := by
      by_cases hk2 : k = 2
      · have hs1 : s_nat ≤ 1 := by omega
        have hs1_r : (s_nat : ℝ) ≤ 1 := by exact_mod_cast hs1
        have hk2_r : (k : ℝ) = 2 := by exact_mod_cast hk2
        rw [hk2_r]; linarith
      · have hk3_r : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 3 ≤ k)
        have h2 : 2 * (s_nat : ℝ) / (k : ℝ) ≤ 2 := by rw [div_le_iff₀ hk_pos]; linarith
        linarith
    have htail : ((s_nat : ℝ) / (k : ℝ)) ^ 2 - 2 * (s_nat : ℝ) ≤ (s_nat : ℝ) / 2 := by
      by_cases hs0 : s_nat = 0
      · simp [hs0]
      · have hs1 : (1 : ℝ) ≤ (s_nat : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hs0)
        have hsq1 : ((s_nat : ℝ) / (k : ℝ)) ^ 2 ≤ 1 := by nlinarith [hsk_le, hsk_nn]
        linarith
    have h1 : (2 * (s_nat : ℝ) / (k : ℝ) - ((k : ℝ) - 2)) * (r_nat : ℝ) ≤ (k : ℝ) / 2 * (r_nat : ℝ) :=
      mul_le_mul_of_nonneg_right hcoeff hr_nonneg
    linarith [hdiff, h1, htail, hm_r, hn_eq]
  -- Solve `E / 2 ≤ 5 n / 2 + K √(n E)` -> `√E ≤ (2 K + 1) √n < (2 k² + 3 k) √n`.
  let C : ℝ := Real.sqrt ((k : ℝ) * ((k : ℝ) - 1))
  let K : ℝ := ((k : ℝ) - 1) + ((k : ℝ) + 1) * C
  have hC_lt : C < (k : ℝ) - 1 / 2 := by
    have hC_sq : C ^ 2 = (k : ℝ) * ((k : ℝ) - 1) := Real.sq_sqrt (by nlinarith [hk_r])
    have hsq : C ^ 2 < ((k : ℝ) - 1 / 2) ^ 2 := by rw [hC_sq]; nlinarith [hk_r]
    have := Real.sqrt_lt_sqrt (sq_nonneg C) hsq
    rwa [Real.sqrt_sq (Real.sqrt_nonneg _), Real.sqrt_sq (by linarith)] at this
  have hK_lt : 2 * K + 1 < 2 * (k : ℝ) ^ 2 + 3 * (k : ℝ) := by
    have h1 : ((k : ℝ) + 1) * C < ((k : ℝ) + 1) * ((k : ℝ) - 1 / 2) :=
      mul_lt_mul_of_pos_left hC_lt (by linarith)
    dsimp [K]; nlinarith [h1, hk_r]
  have hquad : E ≤ 5 * n + 2 * K * Real.sqrt (n * E) := by
    have hm1 : (G.edgeCount : ℝ) ≤ R ^ 2 - E / 2 + 2 * n + K * Real.sqrt (n * E) := hmaster
    linarith [hm1, hR2_sub_f]
  have hK_ge3 : (3 : ℝ) ≤ K := by
    have hC_ge1 : (1 : ℝ) ≤ C := by
      have : (1 : ℝ) ≤ (k : ℝ) * ((k : ℝ) - 1) := by nlinarith [hk_r]
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ C := Real.sqrt_le_sqrt this
    dsimp [K]; nlinarith [hC_ge1, hk_r]
  have hsqrt_E : Real.sqrt E ≤ (2 * K + 1) * Real.sqrt n := by
    have hsqn : Real.sqrt n ^ 2 = n := Real.sq_sqrt (le_of_lt hn_pos)
    have hsqE : Real.sqrt E ^ 2 = E := Real.sq_sqrt hE_nonneg
    have hprod : Real.sqrt (n * E) = Real.sqrt n * Real.sqrt E :=
      Real.sqrt_mul (le_of_lt hn_pos) E
    have hquad' : Real.sqrt E ^ 2 ≤ 5 * Real.sqrt n ^ 2 + 2 * K * (Real.sqrt n * Real.sqrt E) := by
      rw [hsqE, hsqn, ← hprod]; exact hquad
    exact sqrt_quad_bound (Real.sqrt E) (Real.sqrt n) K (Real.sqrt_nonneg _) hK_ge3 hquad'
  have hE_le : E ≤ (constA0 k : ℝ) * n := by
    have hA0_r : (constA0 k : ℝ) = (2 * (k : ℝ) ^ 2 + 3 * (k : ℝ)) ^ 2 := by
      unfold constA0; push_cast; ring
    rw [hA0_r]
    have h1 : Real.sqrt E ≤ (2 * (k : ℝ) ^ 2 + 3 * (k : ℝ)) * Real.sqrt n := by
      have h2 : (2 * K + 1) * Real.sqrt n ≤ (2 * (k : ℝ) ^ 2 + 3 * (k : ℝ)) * Real.sqrt n :=
        mul_le_mul_of_nonneg_right (le_of_lt hK_lt) (Real.sqrt_nonneg _)
      linarith [hsqrt_E, h2]
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rw [Real.sq_sqrt hE_nonneg, mul_pow, Real.sq_sqrt (le_of_lt hn_pos)] at hsq
    exact hsq
  exact ⟨hV0, hE_nonneg, hE_le⟩

/-- Helper for `colorClass_stability`: two heavy-arc walks of length `≤ k` with the same endpoints
    must share lengths and heavy arcs. -/
private lemma heavyWalk_inj [Fintype V] {G : Digraph V} {k : ℕ} (hgeo : G.IsKGeodetic k)
    (S : Finset V) {u₁ v₁ u₂ v₂ x₁ y₁ x₂ y₂ : V} (i₁ j₁ i₂ j₂ : ℕ)
    (he1 : (u₁, v₁) ∈ heavyArcs G k S) (he2 : (u₂, v₂) ∈ heavyArcs G k S)
    (p₁ : G.Walk x₁ u₁) (q₁ : G.Walk v₁ y₁) (p₂ : G.Walk x₂ u₂) (q₂ : G.Walk v₂ y₂)
    (hp1 : p₁.length = i₁) (hq1 : q₁.length = j₁) (hp2 : p₂.length = i₂) (hq2 : q₂.length = j₂)
    (hl1 : i₁ + 1 + j₁ ≤ k) (hl2 : i₂ + 1 + j₂ ≤ k)
    (hx : x₁ = x₂) (hy : y₁ = y₂) :
    i₁ = i₂ ∧ j₁ = j₂ ∧ u₁ = u₂ ∧ v₁ = v₂ := by
  classical
  subst hx; subst hy
  have ha1 : G.adj u₁ v₁ := (Finset.mem_filter.mp he1).2.1
  have ha2 : G.adj u₂ v₂ := (Finset.mem_filter.mp he2).2.1
  have hweq := hgeo x₁ y₁ (p₁.append (.cons ha1 q₁)) (p₂.append (.cons ha2 q₂))
    (by rw [Walk.length_append, Walk.length, hp1, hq1]; omega)
    (by rw [Walk.length_append, Walk.length, hp2, hq2]; omega)
  obtain ⟨hpi, hqj, hu, hv⟩ := unique_heavyArc_split G k S p₁ ha1 q₁ p₂ ha2 q₂ he1 he2 hweq
    (by rw [hp1, hq1]; omega)
  exact ⟨by omega, by omega, hu, hv⟩

/-- Step 3.2: Constant-error stability of every color class:
    `R - M₁ ≤ n_d ≤ R + (k - 1) M₁` for every `0 ≤ d < k`. -/
lemma colorClass_stability [Fintype V] {G : Digraph V} {k : ℕ}
    (hk : 2 ≤ k) (hn : thresholdN k ≤ Fintype.card V)
    (hgeo : G.IsKGeodetic k) (hdeg : G.NoSourceNoSink)
    (hm : targetSize (Fintype.card V) k ≤ G.edgeCount) :
    let n : ℝ := (Fintype.card V : ℝ)
    let R : ℝ := n / (k : ℝ)
    ∀ d < k, R - (constM1 k : ℝ) ≤ ((colorClass G k (highOutSet G) d).card : ℝ) ∧
      ((colorClass G k (highOutSet G) d).card : ℝ) ≤ R + ((k : ℝ) - 1) * (constM1 k : ℝ) := by
  classical
  intro n R
  let V0 := highOutSet G
  obtain ⟨_, hE_nonneg, hE_le⟩ := deficit_linear_bound hk hn hgeo hdeg hm
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hR_pos : 0 < R := by
    have hnpos : 0 < Fintype.card V := by
      unfold thresholdN at hn; have := Nat.one_le_pow 23 k (by omega); omega
    dsimp [R, n]; exact div_pos (by exact_mod_cast hnpos) hk_pos
  obtain ⟨hsum_nat, hpart_nat⟩ := colorClass_sum_and_pairs G hk V0
  have hlower : ∀ c < k, R - (constM1 k : ℝ) ≤ ((colorClass G k V0 c).card : ℝ) := by
    intro c hc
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
    let targetSet : Finset (V × V) :=
      (Finset.univ.filter fun p : V × V => distColor G k V0 p.1 < distColor G k V0 p.2) ∪
      (colorClass G k V0 c ×ˢ colorClass G k V0 c)
    let F : ((ℕ × ℕ) × (V × V)) ⊕ (V × V) → V × V
      | Sum.inl (ij, e) => (bStart e.1 ij.1, fEnd e.2 ij.2)
      | Sum.inr e => (bStart e.1 c, fEnd e.2 (k - 1 - c))
    let dom : Finset (((ℕ × ℕ) × (V × V)) ⊕ (V × V)) :=
      (idxSet ×ˢ heavyArcs G k V0).disjSum (heavyArcs G k V0)
    have hF_maps : ∀ z ∈ dom, F z ∈ targetSet := by
      intro z hz
      cases z with
      | inl a =>
          rcases a with ⟨⟨i, j⟩, ⟨u, v⟩⟩
          have hz' := Finset.inl_mem_disjSum.mp hz
          obtain ⟨hij, hev⟩ := Finset.mem_product.mp hz'
          have hij_le : i + j ≤ k - 2 := (Finset.mem_filter.mp hij).2
          have hev' := (Finset.mem_filter.mp hev).2
          simp only [targetSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, F]
          left
          have hcu : distColor G k V0 (bStart u i) ≤ i := by
            have := distColor_walk_le G k V0 (bWalk u i); rw [hev'.2.1, bLen] at this; omega
          have hcv : k - 1 ≤ distColor G k V0 (fEnd v j) + j := by
            have := distColor_walk_le G k V0 (fWalk v j); rw [hev'.2.2, fLen] at this; exact this
          omega
      | inr e =>
          rcases e with ⟨u, v⟩
          have hev := Finset.inr_mem_disjSum.mp hz
          have hev' := (Finset.mem_filter.mp hev).2
          simp only [targetSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_product, colorClass, F]
          have hcu : distColor G k V0 (bStart u c) ≤ c := by
            have := distColor_walk_le G k V0 (bWalk u c); rw [hev'.2.1, bLen] at this; omega
          have hcv : c ≤ distColor G k V0 (fEnd v (k - 1 - c)) := by
            have := distColor_walk_le G k V0 (fWalk v (k - 1 - c)); rw [hev'.2.2, fLen] at this; omega
          by_cases hlt : distColor G k V0 (bStart u c) < distColor G k V0 (fEnd v (k - 1 - c))
          · exact Or.inl hlt
          · exact Or.inr ⟨by omega, by omega⟩
    have hF_inj : Set.InjOn F dom := by
      intro z₁ hz₁ z₂ hz₂ heq
      cases z₁ with
      | inl a₁ =>
          rcases a₁ with ⟨⟨i₁, j₁⟩, ⟨u₁, v₁⟩⟩
          obtain ⟨hij₁, he₁⟩ := Finset.mem_product.mp (Finset.inl_mem_disjSum.mp hz₁)
          have hl₁ : i₁ + j₁ ≤ k - 2 := (Finset.mem_filter.mp hij₁).2
          cases z₂ with
          | inl a₂ =>
              rcases a₂ with ⟨⟨i₂, j₂⟩, ⟨u₂, v₂⟩⟩
              obtain ⟨hij₂, he₂⟩ := Finset.mem_product.mp (Finset.inl_mem_disjSum.mp hz₂)
              have hl₂ : i₂ + j₂ ≤ k - 2 := (Finset.mem_filter.mp hij₂).2
              rcases Prod.mk.inj heq with ⟨hx, hy⟩
              obtain ⟨rfl, rfl, rfl, rfl⟩ := heavyWalk_inj hgeo V0 i₁ j₁ i₂ j₂ he₁ he₂
                (bWalk u₁ i₁) (fWalk v₁ j₁) (bWalk u₂ i₂) (fWalk v₂ j₂)
                (bLen u₁ i₁) (fLen v₁ j₁) (bLen u₂ i₂) (fLen v₂ j₂) (by omega) (by omega) hx hy
              rfl
          | inr e₂ =>
              rcases e₂ with ⟨u₂, v₂⟩
              have he₂ := Finset.inr_mem_disjSum.mp hz₂
              rcases Prod.mk.inj heq with ⟨hx, hy⟩
              obtain ⟨hi, hj, _, _⟩ := heavyWalk_inj hgeo V0 i₁ j₁ c (k - 1 - c) he₁ he₂
                (bWalk u₁ i₁) (fWalk v₁ j₁) (bWalk u₂ c) (fWalk v₂ (k - 1 - c))
                (bLen u₁ i₁) (fLen v₁ j₁) (bLen u₂ c) (fLen v₂ (k - 1 - c)) (by omega) (by omega) hx hy
              omega
      | inr e₁ =>
          rcases e₁ with ⟨u₁, v₁⟩
          have he₁ := Finset.inr_mem_disjSum.mp hz₁
          cases z₂ with
          | inl a₂ =>
              rcases a₂ with ⟨⟨i₂, j₂⟩, ⟨u₂, v₂⟩⟩
              obtain ⟨hij₂, he₂⟩ := Finset.mem_product.mp (Finset.inl_mem_disjSum.mp hz₂)
              have hl₂ : i₂ + j₂ ≤ k - 2 := (Finset.mem_filter.mp hij₂).2
              rcases Prod.mk.inj heq with ⟨hx, hy⟩
              obtain ⟨hi, hj, _, _⟩ := heavyWalk_inj hgeo V0 c (k - 1 - c) i₂ j₂ he₁ he₂
                (bWalk u₁ c) (fWalk v₁ (k - 1 - c)) (bWalk u₂ i₂) (fWalk v₂ j₂)
                (bLen u₁ c) (fLen v₁ (k - 1 - c)) (bLen u₂ i₂) (fLen v₂ j₂) (by omega) (by omega) hx hy
              omega
          | inr e₂ =>
              rcases e₂ with ⟨u₂, v₂⟩
              have he₂ := Finset.inr_mem_disjSum.mp hz₂
              rcases Prod.mk.inj heq with ⟨hx, hy⟩
              obtain ⟨_, _, rfl, rfl⟩ := heavyWalk_inj hgeo V0 c (k - 1 - c) c (k - 1 - c) he₁ he₂
                (bWalk u₁ c) (fWalk v₁ (k - 1 - c)) (bWalk u₂ c) (fWalk v₂ (k - 1 - c))
                (bLen u₁ c) (fLen v₁ (k - 1 - c)) (bLen u₂ c) (fLen v₂ (k - 1 - c)) (by omega) (by omega) hx hy
              rfl
    have hcard_le := Finset.card_le_card_of_injOn F hF_maps hF_inj
    have hidx_card : idxSet.card = k * (k - 1) / 2 := pair_sum_le_card k hk
    have hdom_card : dom.card = (k * (k - 1) / 2 + 1) * (heavyArcs G k V0).card := by
      simp [dom, Finset.card_disjSum, Finset.card_product, hidx_card]; ring
    have htgt_card : targetSet.card ≤
        (Finset.univ.filter fun p : V × V => distColor G k V0 p.1 < distColor G k V0 p.2).card +
        (colorClass G k V0 c).card ^ 2 := by
      calc targetSet.card
          ≤ (Finset.univ.filter fun p : V × V => distColor G k V0 p.1 < distColor G k V0 p.2).card +
            (colorClass G k V0 c ×ˢ colorClass G k V0 c).card := Finset.card_union_le _ _
        _ = _ := by rw [Finset.card_product, sq]
    have hinc_le : 2 * ((Finset.univ.filter fun p : V × V =>
        distColor G k V0 p.1 < distColor G k V0 p.2).card : ℝ) ≤ (k : ℝ) * ((k : ℝ) - 1) * R ^ 2 := by
      have hsum_nc : (∑ d ∈ Finset.range k, ((colorClass G k V0 d).card : ℝ)) = n := by
        dsimp [n]; exact_mod_cast hsum_nat
      have hvar_nn : 0 ≤ ∑ d ∈ Finset.range k, (((colorClass G k V0 d).card : ℝ) - R) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hsq_ge : n ^ 2 / (k : ℝ) ≤ ∑ d ∈ Finset.range k, ((colorClass G k V0 d).card : ℝ) ^ 2 := by
        have hexp : ∑ d ∈ Finset.range k, (((colorClass G k V0 d).card : ℝ) - R) ^ 2 =
            (∑ d ∈ Finset.range k, ((colorClass G k V0 d).card : ℝ) ^ 2) - n ^ 2 / (k : ℝ) := by
          have : ∀ d : ℕ, (((colorClass G k V0 d).card : ℝ) - R) ^ 2 =
              ((colorClass G k V0 d).card : ℝ) ^ 2 + (-2 * R * ((colorClass G k V0 d).card : ℝ) + R ^ 2) :=
            fun _ => by ring
          simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            Finset.card_range, nsmul_eq_mul]
          rw [hsum_nc]; dsimp [R]; field_simp; ring
        linarith
      have hpart_r : 2 * ((Finset.univ.filter fun p : V × V => distColor G k V0 p.1 < distColor G k V0 p.2).card : ℝ) +
          ∑ d ∈ Finset.range k, ((colorClass G k V0 d).card : ℝ) ^ 2 = n ^ 2 := by
        dsimp [n]; exact_mod_cast hpart_nat
      have hR2 : (k : ℝ) * ((k : ℝ) - 1) * R ^ 2 = n ^ 2 - n ^ 2 / (k : ℝ) := by
        dsimp [R]; field_simp
      linarith
    have h2div : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have : (m + m) * (m + m - 1) = 2 * (m * (m + m - 1)) := by ring
        rw [this, Nat.mul_div_right _ (by decide)]
      · have : (2 * m + 1) * (2 * m + 1 - 1) = 2 * ((2 * m + 1) * m) := by
          have h1 : 2 * m + 1 - 1 = 2 * m := by omega
          rw [h1]; ring
        rw [this, Nat.mul_div_right _ (by decide)]
    have hbin_r : ((k * (k - 1) / 2 : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
      have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hcast : ((2 * (k * (k - 1) / 2) : ℕ) : ℝ) = ((k * (k - 1) : ℕ) : ℝ) := by rw [h2div]
      push_cast [hk1] at hcast; linarith
    have hcard_r : (((k * (k - 1) / 2 : ℕ) : ℝ) + 1) * ((heavyArcs G k V0).card : ℝ) ≤
        ((Finset.univ.filter fun p : V × V => distColor G k V0 p.1 < distColor G k V0 p.2).card : ℝ) +
        ((colorClass G k V0 c).card : ℝ) ^ 2 := by
      have hnat : (k * (k - 1) / 2 + 1) * (heavyArcs G k V0).card ≤
          (Finset.univ.filter fun p : V × V => distColor G k V0 p.1 < distColor G k V0 p.2).card +
          (colorClass G k V0 c).card ^ 2 := le_trans (hdom_card ▸ hcard_le) htgt_card
      exact_mod_cast hnat
    have hnc_sq : R ^ 2 - (constM1 k : ℝ) * R ≤ ((colorClass G k V0 c).card : ℝ) ^ 2 := by
      let E : ℝ := R ^ 2 - ((heavyArcs G k V0).card : ℝ)
      have hh : ((heavyArcs G k V0).card : ℝ) = R ^ 2 - E := by dsimp [E]; ring
      have hM1_r : (constM1 k : ℝ) * R = (1 + ((k * (k - 1) / 2 : ℕ) : ℝ)) * ((constA0 k : ℝ) * n) := by
        unfold constM1
        have hkn : (k : ℝ) * R = n := by dsimp [R]; field_simp
        push_cast; rw [← hkn]; ring
      have h1 : (1 + ((k * (k - 1) / 2 : ℕ) : ℝ)) * E ≤ (constM1 k : ℝ) * R := by
        rw [hM1_r]
        exact mul_le_mul_of_nonneg_left hE_le (by positivity)
      rw [hh] at hcard_r
      rw [hbin_r] at hcard_r h1
      linarith
    by_cases hle : ((colorClass G k V0 c).card : ℝ) ≤ R
    · have hprod : (R - ((colorClass G k V0 c).card : ℝ)) * R ≤ (constM1 k : ℝ) * R := by
        have hnn : 0 ≤ ((colorClass G k V0 c).card : ℝ) := Nat.cast_nonneg _
        nlinarith [hnc_sq, hle, hnn]
      have := le_of_mul_le_mul_right hprod hR_pos
      linarith
    · have : (0 : ℝ) ≤ (constM1 k : ℝ) := Nat.cast_nonneg _
      linarith
  intro d hd
  refine ⟨hlower d hd, ?_⟩
  have hsum_nc : (∑ c ∈ Finset.range k, ((colorClass G k V0 c).card : ℝ)) = (k : ℝ) * R := by
    have hr : (∑ c ∈ Finset.range k, ((colorClass G k V0 c).card : ℝ)) = n := by
      dsimp [n]; exact_mod_cast hsum_nat
    rw [hr]; dsimp [R]; field_simp
  have hsplit := Finset.add_sum_erase (Finset.range k) (fun c => ((colorClass G k V0 c).card : ℝ))
    (Finset.mem_range.mpr hd)
  have hrest : ∑ c ∈ (Finset.range k).erase d, (R - (constM1 k : ℝ)) ≤
      ∑ c ∈ (Finset.range k).erase d, ((colorClass G k V0 c).card : ℝ) :=
    Finset.sum_le_sum fun c hc => hlower c (Finset.mem_range.mp (Finset.mem_of_mem_erase hc))
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_range.mpr hd), Finset.card_range,
    nsmul_eq_mul] at hrest
  have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hk1] at hrest
  linarith

/-! ### Step 3.3: Extracting `p ≥ R - D₀` pairwise vertex-disjoint clean chains -/

private structure CleanChainFamily [Fintype V] (G : Digraph V) (k : ℕ) where
  p : ℕ
  Q : Fin p → Fin k → V
  hQ_clean : ∀ i : Fin p, IsCleanChain G k (Q i)
  hQ_disj : ∀ i j : Fin p, i ≠ j → ∀ a b : Fin k, Q i a ≠ Q j b
  hpr : p ≤ Fintype.card V / k
  hp_ge_D0 : (Fintype.card V : ℝ) / (k : ℝ) - (constD0 k : ℝ) ≤ (p : ℝ)

private lemma extract_clean_chain_family [Fintype V] {G : Digraph V} {k : ℕ}
    (hk : 2 ≤ k) (hn : thresholdN k ≤ Fintype.card V)
    (hgeo : G.IsKGeodetic k) (hdeg : G.NoSourceNoSink)
    (hm : targetSize (Fintype.card V) k ≤ G.edgeCount) :
    Nonempty (CleanChainFamily G k) := by
  classical
  let V0 := highOutSet G
  let Vk := colorClass G k V0 (k - 1)
  let n : ℝ := (Fintype.card V : ℝ)
  let R : ℝ := n / (k : ℝ)
  have hk_pos_nat : 0 < k := by omega
  have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hdom := threshold_dominance hk
  have hn_div : 100000 * k ^ 22 ≤ Fintype.card V / k := by
    unfold thresholdN at hn
    have hmul : k * (100000 * k ^ 22) ≤ Fintype.card V := by
      calc k * (100000 * k ^ 22) = 100000 * k ^ 23 := by ring
        _ ≤ Fintype.card V := hn
    exact (Nat.le_div_iff_mul_le hk_pos_nat).mpr (by rw [mul_comm]; exact hmul)
  have hR_ge_r : ((Fintype.card V / k : ℕ) : ℝ) ≤ R := by
    dsimp [R, n]; rw [le_div_iff₀ hk_pos]
    exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le (Fintype.card V) k)
  have hR_ge_N : (100000 * k ^ 22 : ℝ) ≤ R := by
    have : ((100000 * k ^ 22 : ℕ) : ℝ) ≤ ((Fintype.card V / k : ℕ) : ℝ) := Nat.cast_le.mpr hn_div
    push_cast at this; linarith
  have hR_pos : 0 < R := by
    have h1 : (1 : ℝ) ≤ (k : ℝ) ^ 22 := one_le_pow₀ (by linarith)
    linarith [hR_ge_N, h1]
  have hstab := colorClass_stability hk hn hgeo hdeg hm
  obtain ⟨_, _, hE_le⟩ := deficit_linear_bound hk hn hgeo hdeg hm
  have hV0_eq_c0 : V0 = colorClass G k V0 0 := by
    ext v; simp [colorClass, distColor_eq_zero_iff G hk V0 v]
  have hn0_bounds := hstab 0 (by omega)
  rw [← hV0_eq_c0] at hn0_bounds
  have hnk_bounds := hstab (k - 1) (by omega)
  have hM1_le_D0 : constM1 k ≤ constD0 k := by
    unfold constD0 constJ1
    have h1 : 1 ≤ 12 * k - 7 := by omega
    have h2 : 1 ≤ (2 * k + 1) * (k + 1) := by nlinarith
    calc constM1 k = 1 * (1 * constM1 k) := by ring
      _ ≤ (2 * k + 1) * (k + 1) * ((12 * k - 7) * constM1 k) :=
          Nat.mul_le_mul h2 (Nat.mul_le_mul_right _ h1)
  have hD0_lt_N : 2 * constD0 k ≤ 100000 * k ^ 22 := by
    have hsq1 : constD0 k ≤ (constD0 k) ^ 2 := by
      rw [sq]; exact Nat.le_mul_self (constD0 k)
    have hsq2 : (constD0 k) ^ 2 ≤ k ^ 2 * (constD0 k) ^ 2 :=
      Nat.le_mul_of_pos_left _ (by nlinarith [hk])
    have h5 : 5 * constD0 k ≤ 5 * k ^ 2 * (constD0 k) ^ 2 := by
      have : constD0 k ≤ k ^ 2 * (constD0 k) ^ 2 := le_trans hsq1 hsq2
      calc 5 * constD0 k ≤ 5 * (k ^ 2 * (constD0 k) ^ 2) := Nat.mul_le_mul_left 5 this
        _ = 5 * k ^ 2 * (constD0 k) ^ 2 := by ring
    omega
  have hR_ge_kM1 : ((k : ℝ) - 1) * (constM1 k : ℝ) ≤ R := by
    have hnat : (k - 1) * constM1 k ≤ 100000 * k ^ 22 := by
      have h1 : (k - 1) * constM1 k ≤ constD0 k := by
        unfold constD0 constJ1
        have h12 : 1 ≤ 12 * k - 7 := by omega
        have hfac : k - 1 ≤ (2 * k + 1) * (k + 1) * (12 * k - 7) := by
          have hk_le : k ≤ (2 * k + 1) * (k + 1) := by nlinarith [hk]
          exact le_trans (by omega : k - 1 ≤ (2 * k + 1) * (k + 1)) (Nat.le_mul_of_pos_right _ h12)
        calc (k - 1) * constM1 k ≤ (2 * k + 1) * (k + 1) * (12 * k - 7) * constM1 k :=
              Nat.mul_le_mul_right _ hfac
          _ = (2 * k + 1) * (k + 1) * ((12 * k - 7) * constM1 k) := by ring
      omega
    have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hcast : (((k - 1) * constM1 k : ℕ) : ℝ) ≤ ((100000 * k ^ 22 : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    push_cast [hk1] at hcast; linarith
  have hR_ge_2M1 : 2 * (constM1 k : ℝ) ≤ R := by
    have hnat : 2 * constM1 k ≤ 100000 * k ^ 22 := by omega
    have hcast : ((2 * constM1 k : ℕ) : ℝ) ≤ ((100000 * k ^ 22 : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    push_cast at hcast; linarith
  have hkA0_le_M1 : (k : ℝ) * (constA0 k : ℝ) ≤ (constM1 k : ℝ) := by
    have hnat : k * constA0 k ≤ constM1 k := by
      unfold constM1
      have h1 : 1 ≤ 1 + k * (k - 1) / 2 := by omega
      calc k * constA0 k = k * 1 * constA0 k := by ring
        _ ≤ k * (1 + k * (k - 1) / 2) * constA0 k :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left k h1)
    exact_mod_cast hnat
  have hnonarcs_le : (V0.card : ℝ) * (Vk.card : ℝ) - ((heavyArcs G k V0).card : ℝ) ≤
      (3 * (k : ℝ) - 2) * (constM1 k : ℝ) * R := by
    let E : ℝ := R ^ 2 - ((heavyArcs G k V0).card : ℝ)
    have hh : ((heavyArcs G k V0).card : ℝ) = R ^ 2 - E := by dsimp [E]; ring
    have hE_M1 : E ≤ (constM1 k : ℝ) * R := by
      have hkn : (Fintype.card V : ℝ) = (k : ℝ) * R := by dsimp [R, n]; field_simp
      have hE_le' : E ≤ (constA0 k : ℝ) * ((k : ℝ) * R) := by
        dsimp [E, R, n]; rw [← hkn]; exact hE_le
      calc E ≤ (constA0 k : ℝ) * ((k : ℝ) * R) := hE_le'
        _ = (k : ℝ) * (constA0 k : ℝ) * R := by ring
        _ ≤ (constM1 k : ℝ) * R := mul_le_mul_of_nonneg_right hkA0_le_M1 (le_of_lt hR_pos)
    have hprod : (V0.card : ℝ) * (Vk.card : ℝ) ≤ (R + ((k : ℝ) - 1) * (constM1 k : ℝ)) ^ 2 := by
      have h1 : (V0.card : ℝ) ≤ R + ((k : ℝ) - 1) * (constM1 k : ℝ) := hn0_bounds.2
      have h2 : (Vk.card : ℝ) ≤ R + ((k : ℝ) - 1) * (constM1 k : ℝ) := hnk_bounds.2
      have hnn1 : 0 ≤ (V0.card : ℝ) := Nat.cast_nonneg _
      have hnn2 : 0 ≤ (Vk.card : ℝ) := Nat.cast_nonneg _
      nlinarith [h1, h2, hnn1, hnn2]
    have hsq_term : (((k : ℝ) - 1) * (constM1 k : ℝ)) ^ 2 ≤
        ((k : ℝ) - 1) * (constM1 k : ℝ) * R := by
      have hnn : 0 ≤ ((k : ℝ) - 1) * (constM1 k : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
      rw [sq]
      exact mul_le_mul_of_nonneg_left hR_ge_kM1 hnn
    rw [hh]; nlinarith [hprod, hsq_term, hE_M1]
  let V0_good : Finset V := V0.filter fun u => 2 * (Vk \ G.outN u).card < Vk.card
  let Vk_good : Finset V := Vk.filter fun v => 2 * (V0 \ G.inN v).card < V0.card
  have hnonarcs_eq_out : ∑ u ∈ V0, (Vk \ G.outN u).card =
      V0.card * Vk.card - (heavyArcs G k V0).card := by
    have hsum_in : ∑ u ∈ V0, (Vk ∩ G.outN u).card = (heavyArcs G k V0).card := by
      have hbi : heavyArcs G k V0 = V0.biUnion (fun u => (Vk ∩ G.outN u).image fun v => (u, v)) := by
        ext ⟨u, v⟩
        simp only [heavyArcs, Vk, colorClass, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_biUnion, Finset.mem_image, Finset.mem_inter, Prod.mk.injEq, mem_outN]
        constructor
        · rintro ⟨hadj, hu0, hvk⟩
          exact ⟨u, (distColor_eq_zero_iff G hk V0 u).mp hu0, v, ⟨hvk, hadj⟩, rfl, rfl⟩
        · rintro ⟨u', hu', v', ⟨hvk, hadj⟩, rfl, rfl⟩
          exact ⟨hadj, (distColor_eq_zero_iff G hk V0 u').mpr hu', hvk⟩
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun u _ =>
          (Finset.card_image_of_injective _ fun _ _ h => congrArg Prod.snd h).symm
      · intro u₁ _ u₂ _ hne
        refine Finset.disjoint_left.mpr fun ⟨x, y⟩ h1 h2 => ?_
        obtain ⟨_, _, h1'⟩ := Finset.mem_image.mp h1
        obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2
        exact hne ((congrArg Prod.fst h1').trans (congrArg Prod.fst h2').symm)
    have hsum_add : (∑ u ∈ V0, (Vk \ G.outN u).card) + (∑ u ∈ V0, (Vk ∩ G.outN u).card) =
        V0.card * Vk.card := by
      rw [← Finset.sum_add_distrib]
      calc ∑ u ∈ V0, ((Vk \ G.outN u).card + (Vk ∩ G.outN u).card)
          = ∑ _u ∈ V0, Vk.card := Finset.sum_congr rfl fun u _ => Finset.card_sdiff_add_card_inter Vk (G.outN u)
        _ = V0.card * Vk.card := by simp
    rw [hsum_in] at hsum_add; omega
  have hnonarcs_eq_in : ∑ v ∈ Vk, (V0 \ G.inN v).card =
      V0.card * Vk.card - (heavyArcs G k V0).card := by
    have hsum_in : ∑ v ∈ Vk, (V0 ∩ G.inN v).card = (heavyArcs G k V0).card := by
      have hbi : heavyArcs G k V0 = Vk.biUnion (fun v => (V0 ∩ G.inN v).image fun u => (u, v)) := by
        ext ⟨u, v⟩
        simp only [heavyArcs, Vk, colorClass, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_biUnion, Finset.mem_image, Finset.mem_inter, Prod.mk.injEq, mem_inN]
        constructor
        · rintro ⟨hadj, hu0, hvk⟩
          exact ⟨v, hvk, u, ⟨(distColor_eq_zero_iff G hk V0 u).mp hu0, hadj⟩, rfl, rfl⟩
        · rintro ⟨v', hv', u', ⟨hu', hadj⟩, rfl, rfl⟩
          exact ⟨hadj, (distColor_eq_zero_iff G hk V0 u').mpr hu', hv'⟩
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun v _ =>
          (Finset.card_image_of_injective _ fun _ _ h => congrArg Prod.fst h).symm
      · intro v₁ _ v₂ _ hne
        refine Finset.disjoint_left.mpr fun ⟨x, y⟩ h1 h2 => ?_
        obtain ⟨_, _, h1'⟩ := Finset.mem_image.mp h1
        obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2
        exact hne ((congrArg Prod.snd h1').trans (congrArg Prod.snd h2').symm)
    have hsum_add : (∑ v ∈ Vk, (V0 \ G.inN v).card) + (∑ v ∈ Vk, (V0 ∩ G.inN v).card) =
        Vk.card * V0.card := by
      rw [← Finset.sum_add_distrib]
      calc ∑ v ∈ Vk, ((V0 \ G.inN v).card + (V0 ∩ G.inN v).card)
          = ∑ _v ∈ Vk, V0.card := Finset.sum_congr rfl fun v _ => Finset.card_sdiff_add_card_inter V0 (G.inN v)
        _ = Vk.card * V0.card := by simp
    rw [hsum_in, mul_comm] at hsum_add; omega
  have hheavy_le : (heavyArcs G k V0).card ≤ V0.card * Vk.card := by
    have hsub : heavyArcs G k V0 ⊆ V0 ×ˢ Vk := by
      intro ⟨u, v⟩ hp
      simp only [heavyArcs, Vk, colorClass, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_product] at hp ⊢
      exact ⟨(distColor_eq_zero_iff G hk V0 u).mp hp.2.1, hp.2.2⟩
    simpa [Finset.card_product] using Finset.card_le_card hsub
  have hV0_ge_half : R / 2 ≤ (V0.card : ℝ) := by linarith [hn0_bounds.1, hR_ge_2M1]
  have hVk_ge_half : R / 2 ≤ (Vk.card : ℝ) := by linarith [hnk_bounds.1, hR_ge_2M1]
  have hbad0 : ((V0 \ V0_good).card : ℝ) ≤ 4 * (3 * (k : ℝ) - 2) * (constM1 k : ℝ) := by
    have hsum_bad : (V0 \ V0_good).card * Vk.card ≤ 2 * (V0.card * Vk.card - (heavyArcs G k V0).card) := by
      rw [← hnonarcs_eq_out, Finset.mul_sum]
      calc (V0 \ V0_good).card * Vk.card
          = ∑ _u ∈ V0 \ V0_good, Vk.card := by simp
        _ ≤ ∑ u ∈ V0 \ V0_good, 2 * (Vk \ G.outN u).card := by
            refine Finset.sum_le_sum fun u hu => ?_
            simp only [V0_good, Finset.mem_sdiff, Finset.mem_filter, not_and, not_lt] at hu
            exact hu.2 hu.1
        _ ≤ ∑ u ∈ V0, 2 * (Vk \ G.outN u).card := Finset.sum_le_sum_of_subset Finset.sdiff_subset
    have hbad_r : ((V0 \ V0_good).card : ℝ) * (Vk.card : ℝ) ≤
        2 * ((V0.card : ℝ) * (Vk.card : ℝ) - ((heavyArcs G k V0).card : ℝ)) := by
      have hcast := Nat.cast_le (α := ℝ).mpr hsum_bad
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hheavy_le, Nat.cast_mul] at hcast
      simpa using hcast
    have hnn : 0 ≤ ((V0 \ V0_good).card : ℝ) := Nat.cast_nonneg _
    have h1 : ((V0 \ V0_good).card : ℝ) * (R / 2) ≤ (4 * (3 * (k : ℝ) - 2) * (constM1 k : ℝ)) * (R / 2) := by
      have hmul : ((V0 \ V0_good).card : ℝ) * (R / 2) ≤ ((V0 \ V0_good).card : ℝ) * (Vk.card : ℝ) :=
        mul_le_mul_of_nonneg_left hVk_ge_half hnn
      linarith [hmul, hbad_r, hnonarcs_le]
    exact le_of_mul_le_mul_right h1 (by linarith [hR_pos])
  have hbadk : ((Vk \ Vk_good).card : ℝ) ≤ 4 * (3 * (k : ℝ) - 2) * (constM1 k : ℝ) := by
    have hsum_bad : (Vk \ Vk_good).card * V0.card ≤ 2 * (V0.card * Vk.card - (heavyArcs G k V0).card) := by
      rw [← hnonarcs_eq_in, Finset.mul_sum]
      calc (Vk \ Vk_good).card * V0.card
          = ∑ _v ∈ Vk \ Vk_good, V0.card := by simp
        _ ≤ ∑ v ∈ Vk \ Vk_good, 2 * (V0 \ G.inN v).card := by
            refine Finset.sum_le_sum fun v hv => ?_
            simp only [Vk_good, Finset.mem_sdiff, Finset.mem_filter, not_and, not_lt] at hv
            exact hv.2 hv.1
        _ ≤ ∑ v ∈ Vk, 2 * (V0 \ G.inN v).card := Finset.sum_le_sum_of_subset Finset.sdiff_subset
    have hbad_r : ((Vk \ Vk_good).card : ℝ) * (V0.card : ℝ) ≤
        2 * ((V0.card : ℝ) * (Vk.card : ℝ) - ((heavyArcs G k V0).card : ℝ)) := by
      have hcast := Nat.cast_le (α := ℝ).mpr hsum_bad
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hheavy_le, Nat.cast_mul] at hcast
      simpa using hcast
    have hnn : 0 ≤ ((Vk \ Vk_good).card : ℝ) := Nat.cast_nonneg _
    have h1 : ((Vk \ Vk_good).card : ℝ) * (R / 2) ≤ (4 * (3 * (k : ℝ) - 2) * (constM1 k : ℝ)) * (R / 2) := by
      have hmul : ((Vk \ Vk_good).card : ℝ) * (R / 2) ≤ ((Vk \ Vk_good).card : ℝ) * (V0.card : ℝ) :=
        mul_le_mul_of_nonneg_left hV0_ge_half hnn
      linarith [hmul, hbad_r, hnonarcs_le]
    exact le_of_mul_le_mul_right h1 (by linarith [hR_pos])
  have hJ1_r : (constJ1 k : ℝ) = (constM1 k : ℝ) + 4 * (3 * (k : ℝ) - 2) * (constM1 k : ℝ) := by
    unfold constJ1
    have h12 : ((12 * k - 7 : ℕ) : ℝ) = 12 * (k : ℝ) - 7 := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat]
    push_cast [h12]; ring
  have hV0_good_ge : R - (constJ1 k : ℝ) ≤ (V0_good.card : ℝ) := by
    have hadd : (V0 \ V0_good).card + V0_good.card = V0.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    have hadd_r : ((V0 \ V0_good).card : ℝ) + (V0_good.card : ℝ) = (V0.card : ℝ) := by exact_mod_cast hadd
    linarith [hn0_bounds.1, hbad0, hJ1_r]
  have hVk_good_ge : R - (constJ1 k : ℝ) ≤ (Vk_good.card : ℝ) := by
    have hadd : (Vk \ Vk_good).card + Vk_good.card = Vk.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    have hadd_r : ((Vk \ Vk_good).card : ℝ) + (Vk_good.card : ℝ) = (Vk.card : ℝ) := by exact_mod_cast hadd
    linarith [hnk_bounds.1, hbadk, hJ1_r]
  have hcommon_in : ∀ v₁ ∈ Vk_good, ∀ v₂ ∈ Vk_good, ∃ u ∈ V0, G.adj u v₁ ∧ G.adj u v₂ := by
    intro v₁ hv₁ v₂ hv₂
    have h1 : 2 * (V0 \ G.inN v₁).card < V0.card := (Finset.mem_filter.mp hv₁).2
    have h2 : 2 * (V0 \ G.inN v₂).card < V0.card := (Finset.mem_filter.mp hv₂).2
    have hbad : ((V0 \ G.inN v₁) ∪ (V0 \ G.inN v₂)).card < V0.card :=
      lt_of_le_of_lt (Finset.card_union_le _ _) (by omega)
    have hne : (V0 \ ((V0 \ G.inN v₁) ∪ (V0 \ G.inN v₂))).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp); omega
    obtain ⟨u, hu⟩ := hne
    simp only [Finset.mem_sdiff, Finset.mem_union, not_or, not_and, not_not] at hu
    exact ⟨u, hu.1, (mem_inN G u v₁).mp (hu.2.1 hu.1), (mem_inN G u v₂).mp (hu.2.2 hu.1)⟩
  have hcommon_out : ∀ u₁ ∈ V0_good, ∀ u₂ ∈ V0_good, ∃ v ∈ Vk, G.adj u₁ v ∧ G.adj u₂ v := by
    intro u₁ hu₁ u₂ hu₂
    have h1 : 2 * (Vk \ G.outN u₁).card < Vk.card := (Finset.mem_filter.mp hu₁).2
    have h2 : 2 * (Vk \ G.outN u₂).card < Vk.card := (Finset.mem_filter.mp hu₂).2
    have hbad : ((Vk \ G.outN u₁) ∪ (Vk \ G.outN u₂)).card < Vk.card :=
      lt_of_le_of_lt (Finset.card_union_le _ _) (by omega)
    have hne : (Vk \ ((Vk \ G.outN u₁) ∪ (Vk \ G.outN u₂))).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp); omega
    obtain ⟨v, hv⟩ := hne
    simp only [Finset.mem_sdiff, Finset.mem_union, not_or, not_and, not_not] at hv
    exact ⟨v, hv.1, (mem_outN G u₁ v).mp (hv.2.1 hv.1), (mem_outN G u₂ v).mp (hv.2.2 hv.1)⟩
  choose nextVert hnextVert using hdeg.1
  let Qof : V → Fin k → V := fun v i => (nextVert^[i.val]) v
  have hQof_chain : ∀ v : V, IsChain G k (Qof v) := fun v i hi => by
    change G.adj (nextVert^[i.val] v) (nextVert^[i.val + 1] v)
    rw [Function.iterate_succ_apply']
    exact hnextVert _
  have hQof_zero : ∀ v : V, Qof v ⟨0, hk_pos_nat⟩ = v := fun _ => rfl
  have hcons_inj : ∀ {u v₁ v₂ w : V} (h₁ : G.adj u v₁) (h₂ : G.adj u v₂)
      (p₁ : G.Walk v₁ w) (p₂ : G.Walk v₂ w), Walk.cons h₁ p₁ = Walk.cons h₂ p₂ → v₁ = v₂ := by
    intro u v₁ v₂ w h₁ h₂ p₁ p₂ heq
    have hs := congrArg Walk.support heq
    simp only [Walk.support, List.cons.injEq] at hs
    exact Option.some.inj (by rw [← p₁.head_support, hs.2, p₂.head_support])
  have hQof_disj : ∀ v₁ ∈ Vk_good, ∀ v₂ ∈ Vk_good, v₁ ≠ v₂ →
      ∀ a b : Fin k, Qof v₁ a ≠ Qof v₂ b := by
    intro v₁ hv₁ v₂ hv₂ hne a b heq
    obtain ⟨u, _, hu1, hu2⟩ := hcommon_in v₁ hv₁ v₂ hv₂
    let p₁ : G.Walk v₁ (Qof v₁ a) :=
      Walk.castStart (hQof_zero v₁) ((hQof_chain v₁).walk ⟨0, hk_pos_nat⟩ a (Nat.zero_le _))
    let p₂ : G.Walk v₂ (Qof v₁ a) :=
      Walk.castEnd heq.symm (Walk.castStart (hQof_zero v₂) ((hQof_chain v₂).walk ⟨0, hk_pos_nat⟩ b (Nat.zero_le _)))
    have hl1 : p₁.length + 1 ≤ k := by
      dsimp [p₁]; rw [Walk.length_castStart, IsChain.walk_length]; have := a.isLt; dsimp; omega
    have hl2 : p₂.length + 1 ≤ k := by
      dsimp [p₂]; rw [Walk.length_castEnd, Walk.length_castStart, IsChain.walk_length]; have := b.isLt; dsimp; omega
    exact hne (hcons_inj hu1 hu2 p₁ p₂ (hgeo u (Qof v₁ a) (.cons hu1 p₁) (.cons hu2 p₂) hl1 hl2))
  have hQof_not_V0 : ∀ v ∈ Vk_good, ∀ i : Fin k, i.val + 1 < k → Qof v i ∉ V0 := by
    intro v hv i hi hmem
    have hcv : distColor G k V0 v = k - 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
    have hci : distColor G k V0 (Qof v i) = 0 := (distColor_eq_zero_iff G hk V0 _).mpr hmem
    have hdist := distColor_walk_le G k V0 ((hQof_chain v).walk ⟨0, hk_pos_nat⟩ i (Nat.zero_le _))
    rw [IsChain.walk_length] at hdist
    rw [hQof_zero, hcv, hci] at hdist
    dsimp at hdist; omega
  let Qverts : V → Finset V := fun v => Finset.univ.image (Qof v)
  have hQverts_card : ∀ v : V, (Qverts v).card = k := fun v => by
    rw [Finset.card_image_of_injective _ ((hQof_chain v).injective hgeo (by omega)),
      Finset.card_univ, Fintype.card_fin]
  let Qunion : Finset V := Vk_good.biUnion Qverts
  have hQunion_card : Qunion.card = k * Vk_good.card := by
    rw [Finset.card_biUnion]
    · simp only [hQverts_card, Finset.sum_const, smul_eq_mul]; exact mul_comm _ _
    · intro v₁ hv₁ v₂ hv₂ hne
      refine Finset.disjoint_left.mpr fun z h1 h2 => ?_
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨b, _, heq⟩ := Finset.mem_image.mp h2
      exact hQof_disj v₁ hv₁ v₂ hv₂ hne a b heq.symm
  let endVert : V → V := fun v => Qof v ⟨k - 1, by omega⟩
  let F0 : Finset V := Vk_good.filter fun v => endVert v ∈ V0_good
  have hF0_card_ge : R - ((k : ℝ) + 1) * (constJ1 k : ℝ) ≤ (F0.card : ℝ) := by
    have hsub : V0_good ∩ Qunion ⊆ F0.image endVert := by
      intro z hz
      obtain ⟨hz0, hzQ⟩ := Finset.mem_inter.mp hz
      obtain ⟨v, hv, hzQv⟩ := Finset.mem_biUnion.mp hzQ
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hzQv
      have hilast : i.val + 1 = k := by
        by_contra hlt; exact hQof_not_V0 v hv i (by omega) (Finset.mem_filter.mp hz0).1
      have hi_eq : i = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hi_eq] at hz0 ⊢
      exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, hz0⟩, rfl⟩
    have hF0_ge_inter : (V0_good ∩ Qunion).card ≤ F0.card :=
      le_trans (Finset.card_le_card hsub) Finset.card_image_le
    have hinter_ge : V0_good.card + Qunion.card ≤ (V0_good ∩ Qunion).card + Fintype.card V := by
      have h1 := Finset.card_union_add_card_inter V0_good Qunion
      have h2 : (V0_good ∪ Qunion).card ≤ Fintype.card V := Finset.card_le_univ _
      omega
    have h1r : (V0_good.card : ℝ) + (k : ℝ) * (Vk_good.card : ℝ) ≤ (F0.card : ℝ) + n := by
      rw [hQunion_card] at hinter_ge
      have : V0_good.card + k * Vk_good.card ≤ F0.card + Fintype.card V := by omega
      dsimp [n]; exact_mod_cast this
    have hkn : n = (k : ℝ) * R := by dsimp [R]; field_simp
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
    have hmul : (k : ℝ) * (R - (constJ1 k : ℝ)) ≤ (k : ℝ) * (Vk_good.card : ℝ) :=
      mul_le_mul_of_nonneg_left hVk_good_ge hk_nn
    linarith [hV0_good_ge, hmul, h1r, hkn]
  let U0 : Finset V := F0.biUnion Qverts
  have hU0_card : U0.card = k * F0.card := by
    rw [Finset.card_biUnion]
    · simp only [hQverts_card, Finset.sum_const, smul_eq_mul]; exact mul_comm _ _
    · intro v₁ hv₁ v₂ hv₂ hne
      refine Finset.disjoint_left.mpr fun z h1 h2 => ?_
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨b, _, heq⟩ := Finset.mem_image.mp h2
      exact hQof_disj v₁ (Finset.mem_filter.mp hv₁).1 v₂ (Finset.mem_filter.mp hv₂).1 hne a b heq.symm
  let Fclean : Finset V := F0.filter fun v => IsCleanChain G k (Qof v)
  let badOut : Finset V := F0.filter fun v => ∃ i : Fin k, i.val + 1 < k ∧ 2 ≤ G.outDeg (Qof v i)
  let badIn : Finset V := F0.filter fun v => ∃ i : Fin k, 0 < i.val ∧ 2 ≤ G.inDeg (Qof v i)
  have hbadOut_le : badOut.card ≤ (Finset.univ \ U0).card := by
    have hex_y : ∀ v ∈ badOut, ∃ y ∈ Finset.univ \ U0,
        ∃ i : Fin k, i.val + 1 < k ∧ G.adj (Qof v i) y := by
      intro v hv
      obtain ⟨hvF0, i, hi, hdeg2⟩ := Finset.mem_filter.mp hv
      have hv_good : v ∈ Vk_good := (Finset.mem_filter.mp hvF0).1
      have hsucc_mem : Qof v ⟨i.val + 1, hi⟩ ∈ G.outN (Qof v i) :=
        (mem_outN G _ _).mpr (hQof_chain v i hi)
      have hne_empty : ((G.outN (Qof v i)).erase (Qof v ⟨i.val + 1, hi⟩)).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hsucc_mem]; unfold outDeg at hdeg2; omega
      obtain ⟨y, hy⟩ := hne_empty
      obtain ⟨hy_ne, hy_mem⟩ := Finset.mem_erase.mp hy
      have hadj : G.adj (Qof v i) y := (mem_outN G _ _).mp hy_mem
      have hy_not_U0 : y ∉ U0 := by
        intro hyU0
        obtain ⟨v', hv'F0, hyQ'⟩ := Finset.mem_biUnion.mp hyU0
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hyQ'
        have hv'_good : v' ∈ Vk_good := (Finset.mem_filter.mp hv'F0).1
        obtain ⟨u, _, huv, huv'⟩ := hcommon_in v hv_good v' hv'_good
        let p₁ : G.Walk v (Qof v' j) :=
          (Walk.castStart (hQof_zero v) ((hQof_chain v).walk ⟨0, hk_pos_nat⟩ i (Nat.zero_le _))).append (.single hadj)
        let p₂ : G.Walk v' (Qof v' j) :=
          Walk.castStart (hQof_zero v') ((hQof_chain v').walk ⟨0, hk_pos_nat⟩ j (Nat.zero_le _))
        have hl1 : p₁.length + 1 ≤ k := by
          dsimp [p₁]; rw [Walk.length_append, Walk.length_single, Walk.length_castStart, IsChain.walk_length]; dsimp; omega
        have hl2 : p₂.length + 1 ≤ k := by
          dsimp [p₂]; rw [Walk.length_castStart, IsChain.walk_length]; have := j.isLt; dsimp; omega
        have hweq := hgeo u (Qof v' j) (.cons huv p₁) (.cons huv' p₂) hl1 hl2
        have hv_eq : v = v' := hcons_inj huv huv' p₁ p₂ hweq
        subst hv_eq
        have hj_eq : j.val = i.val + 1 := by
          have hl := congrArg Walk.length hweq
          simp only [Walk.length, p₁, p₂, Walk.length_append, Walk.length_single,
            Walk.length_castStart, IsChain.walk_length] at hl
          dsimp at hl; omega
        exact hy_ne (congrArg (Qof v) (Fin.ext (by dsimp; omega)))
      exact ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy_not_U0⟩, i, hi, hadj⟩
    have hfn : ∀ v : V, ∃ y : V, v ∈ badOut →
        y ∈ Finset.univ \ U0 ∧ ∃ i : Fin k, i.val + 1 < k ∧ G.adj (Qof v i) y := fun v =>
      if hv : v ∈ badOut then let ⟨y, hy, i, hi, hadj⟩ := hex_y v hv; ⟨y, fun _ => ⟨hy, i, hi, hadj⟩⟩
      else ⟨v, fun h => absurd h hv⟩
    choose yOf hyOf using hfn
    refine Finset.card_le_card_of_injOn yOf (fun v hv => (hyOf v hv).1) ?_
    intro v₁ hv₁ v₂ hv₂ heq
    by_contra hne
    obtain ⟨_, i₁, hi₁, hadj₁⟩ := hyOf v₁ hv₁
    obtain ⟨_, i₂, hi₂, hadj₂⟩ := hyOf v₂ hv₂
    have hg1 : v₁ ∈ Vk_good := (Finset.mem_filter.mp (Finset.mem_filter.mp hv₁).1).1
    have hg2 : v₂ ∈ Vk_good := (Finset.mem_filter.mp (Finset.mem_filter.mp hv₂).1).1
    obtain ⟨u, _, hu1, hu2⟩ := hcommon_in v₁ hg1 v₂ hg2
    let p₁ : G.Walk v₁ (yOf v₁) :=
      (Walk.castStart (hQof_zero v₁) ((hQof_chain v₁).walk ⟨0, hk_pos_nat⟩ i₁ (Nat.zero_le _))).append (.single hadj₁)
    let p₂ : G.Walk v₂ (yOf v₁) :=
      Walk.castEnd heq.symm ((Walk.castStart (hQof_zero v₂) ((hQof_chain v₂).walk ⟨0, hk_pos_nat⟩ i₂ (Nat.zero_le _))).append (.single hadj₂))
    have hl1 : p₁.length + 1 ≤ k := by
      dsimp [p₁]; rw [Walk.length_append, Walk.length_single, Walk.length_castStart, IsChain.walk_length]; dsimp; omega
    have hl2 : p₂.length + 1 ≤ k := by
      dsimp [p₂]; rw [Walk.length_castEnd, Walk.length_append, Walk.length_single, Walk.length_castStart, IsChain.walk_length]; dsimp; omega
    exact hne (hcons_inj hu1 hu2 p₁ p₂ (hgeo u (yOf v₁) (.cons hu1 p₁) (.cons hu2 p₂) hl1 hl2))
  have hbadIn_le : badIn.card ≤ (Finset.univ \ U0).card := by
    have hex_x : ∀ v ∈ badIn, ∃ x ∈ Finset.univ \ U0,
        ∃ i : Fin k, 0 < i.val ∧ G.adj x (Qof v i) := by
      intro v hv
      obtain ⟨hvF0, i, hi, hdeg2⟩ := Finset.mem_filter.mp hv
      have hpred_mem : Qof v ⟨i.val - 1, by omega⟩ ∈ G.inN (Qof v i) := by
        rw [mem_inN]
        have hstep := hQof_chain v ⟨i.val - 1, by omega⟩ (by dsimp; have := i.isLt; omega)
        have hfin : (⟨(⟨i.val - 1, by omega⟩ : Fin k).val + 1, by dsimp; have := i.isLt; omega⟩ : Fin k) = i :=
          Fin.ext (by dsimp; omega)
        rwa [hfin] at hstep
      have hne_empty : ((G.inN (Qof v i)).erase (Qof v ⟨i.val - 1, by omega⟩)).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hpred_mem]; unfold inDeg at hdeg2; omega
      obtain ⟨x, hx⟩ := hne_empty
      obtain ⟨hx_ne, hx_mem⟩ := Finset.mem_erase.mp hx
      have hadj : G.adj x (Qof v i) := (mem_inN G _ _).mp hx_mem
      have hx_not_U0 : x ∉ U0 := by
        intro hxU0
        obtain ⟨v', hv'F0, hxQ'⟩ := Finset.mem_biUnion.mp hxU0
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxQ'
        have hend1 : endVert v ∈ V0_good := (Finset.mem_filter.mp hvF0).2
        have hend2 : endVert v' ∈ V0_good := (Finset.mem_filter.mp hv'F0).2
        obtain ⟨z, _, hzv, hzv'⟩ := hcommon_out (endVert v) hend1 (endVert v') hend2
        let q₁ : G.Walk (Qof v' j) (endVert v) :=
          .cons hadj ((hQof_chain v).walk i ⟨k - 1, by omega⟩ (by dsimp; have := i.isLt; omega))
        let q₂ : G.Walk (Qof v' j) (endVert v') :=
          (hQof_chain v').walk j ⟨k - 1, by omega⟩ (by dsimp; have := j.isLt; omega)
        have hweq := hgeo (Qof v' j) z (q₁.append (.single hzv)) (q₂.append (.single hzv'))
          (by dsimp [q₁]; rw [Walk.length_append, Walk.length_single, Walk.length, IsChain.walk_length]; dsimp; omega)
          (by dsimp [q₂]; rw [Walk.length_append, Walk.length_single, IsChain.walk_length]; dsimp; omega)
        have hend_eq : endVert v = endVert v' := Walk.append_single_inj q₁ hzv q₂ hzv' hweq
        have hv_eq : v = v' := by
          by_contra hne
          exact hQof_disj v (Finset.mem_filter.mp hvF0).1 v' (Finset.mem_filter.mp hv'F0).1
            hne ⟨k - 1, by omega⟩ ⟨k - 1, by omega⟩ hend_eq
        subst hv_eq
        have hj_eq : j.val = i.val - 1 := by
          have hl := congrArg Walk.length hweq
          simp only [q₁, q₂, Walk.length_append, Walk.length_single, Walk.length, IsChain.walk_length] at hl
          omega
        exact hx_ne (congrArg (Qof v) (Fin.ext (by dsimp; omega)))
      exact ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx_not_U0⟩, i, hi, hadj⟩
    have hfn : ∀ v : V, ∃ x : V, v ∈ badIn →
        x ∈ Finset.univ \ U0 ∧ ∃ i : Fin k, 0 < i.val ∧ G.adj x (Qof v i) := fun v =>
      if hv : v ∈ badIn then let ⟨x, hx, i, hi, hadj⟩ := hex_x v hv; ⟨x, fun _ => ⟨hx, i, hi, hadj⟩⟩
      else ⟨v, fun h => absurd h hv⟩
    choose xOf hxOf using hfn
    refine Finset.card_le_card_of_injOn xOf (fun v hv => (hxOf v hv).1) ?_
    intro v₁ hv₁ v₂ hv₂ heq
    by_contra hne
    obtain ⟨_, i₁, hi₁, hadj₁⟩ := hxOf v₁ hv₁
    obtain ⟨_, i₂, hi₂, hadj₂⟩ := hxOf v₂ hv₂
    have he1 : endVert v₁ ∈ V0_good := (Finset.mem_filter.mp (Finset.mem_filter.mp hv₁).1).2
    have he2 : endVert v₂ ∈ V0_good := (Finset.mem_filter.mp (Finset.mem_filter.mp hv₂).1).2
    obtain ⟨z, _, hz1, hz2⟩ := hcommon_out (endVert v₁) he1 (endVert v₂) he2
    have hhend : endVert v₁ = endVert v₂ := by
      have haux : ∀ {x₁ x₂ : V} (hx : x₁ = x₂) (ha₁ : G.adj x₁ (Qof v₁ i₁)) (ha₂ : G.adj x₂ (Qof v₂ i₂)),
          endVert v₁ = endVert v₂ := by
        intro x₁ x₂ hx ha₁ ha₂
        subst hx
        let q₁ := Walk.cons ha₁ ((hQof_chain v₁).walk i₁ ⟨k - 1, by omega⟩ (by dsimp; have := i₁.isLt; omega))
        let q₂ := Walk.cons ha₂ ((hQof_chain v₂).walk i₂ ⟨k - 1, by omega⟩ (by dsimp; have := i₂.isLt; omega))
        have hweq := hgeo x₁ z (q₁.append (.single hz1)) (q₂.append (.single hz2))
          (by dsimp [q₁]; rw [Walk.length_append, Walk.length_single, Walk.length, IsChain.walk_length]; dsimp; omega)
          (by dsimp [q₂]; rw [Walk.length_append, Walk.length_single, Walk.length, IsChain.walk_length]; dsimp; omega)
        exact Walk.append_single_inj q₁ hz1 q₂ hz2 hweq
      exact haux heq hadj₁ hadj₂
    exact hQof_disj v₁ (Finset.mem_filter.mp (Finset.mem_filter.mp hv₁).1).1
      v₂ (Finset.mem_filter.mp (Finset.mem_filter.mp hv₂).1).1
      hne ⟨k - 1, by omega⟩ ⟨k - 1, by omega⟩ hhend
  have hclean_sub : F0 \ (badOut ∪ badIn) ⊆ Fclean := by
    intro v hv
    simp only [Finset.mem_sdiff, Finset.mem_union, badOut, badIn, Finset.mem_filter, not_or,
      not_and, not_exists] at hv
    refine Finset.mem_filter.mpr ⟨hv.1, hQof_chain v, ?_, ?_⟩
    · intro i hi
      have hge1 : 1 ≤ G.outDeg (Qof v i) := by
        obtain ⟨z, hz⟩ := hdeg.1 (Qof v i); exact Finset.card_pos.mpr ⟨z, (mem_outN G _ z).mpr hz⟩
      have hlt2 : ¬ (2 ≤ G.outDeg (Qof v i)) := fun h2 => hv.2.1 hv.1 i hi h2
      omega
    · intro i hi
      have hge1 : 1 ≤ G.inDeg (Qof v i) := by
        obtain ⟨z, hz⟩ := hdeg.2 (Qof v i); exact Finset.card_pos.mpr ⟨z, (mem_inN G z _).mpr hz⟩
      have hlt2 : ¬ (2 ≤ G.inDeg (Qof v i)) := fun h2 => hv.2.2 hv.1 i hi h2
      omega
  have hp_ge_D0 : R - (constD0 k : ℝ) ≤ (Fclean.card : ℝ) := by
    have hcard_clean : F0.card ≤ Fclean.card + badOut.card + badIn.card := by
      have h1 : (F0 \ (badOut ∪ badIn)).card ≤ Fclean.card := Finset.card_le_card hclean_sub
      have h2 : F0.card ≤ (F0 \ (badOut ∪ badIn)).card + (badOut ∪ badIn).card := by
        have := Finset.card_sdiff_add_card_inter F0 (badOut ∪ badIn)
        have hle := Finset.card_le_card (Finset.inter_subset_right (s₁ := F0) (s₂ := badOut ∪ badIn))
        omega
      have h3 := Finset.card_union_le badOut badIn
      omega
    have hsdiff_card : (Finset.univ \ U0).card + k * F0.card = Fintype.card V := by
      rw [← hU0_card, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U0), Finset.card_univ]
    have hrem_r : ((Finset.univ \ U0).card : ℝ) ≤ (k : ℝ) * ((k : ℝ) + 1) * (constJ1 k : ℝ) := by
      have h1 : ((Finset.univ \ U0).card : ℝ) + (k : ℝ) * (F0.card : ℝ) = n := by
        dsimp [n]; exact_mod_cast hsdiff_card
      have hkn : n = (k : ℝ) * R := by dsimp [R]; field_simp
      have hmul : (k : ℝ) * (R - ((k : ℝ) + 1) * (constJ1 k : ℝ)) ≤ (k : ℝ) * (F0.card : ℝ) :=
        mul_le_mul_of_nonneg_left hF0_card_ge (Nat.cast_nonneg _)
      linarith [h1, hkn, hmul]
    have hD0_r : (constD0 k : ℝ) = (2 * (k : ℝ) + 1) * ((k : ℝ) + 1) * (constJ1 k : ℝ) := by
      unfold constD0; push_cast; ring
    have h1r : (F0.card : ℝ) ≤ (Fclean.card : ℝ) + (badOut.card : ℝ) + (badIn.card : ℝ) := by
      exact_mod_cast hcard_clean
    have hbo_r : (badOut.card : ℝ) ≤ ((Finset.univ \ U0).card : ℝ) := by exact_mod_cast hbadOut_le
    have hbi_r : (badIn.card : ℝ) ≤ ((Finset.univ \ U0).card : ℝ) := by exact_mod_cast hbadIn_le
    linarith [hF0_card_ge, hrem_r, hD0_r, h1r, hbo_r, hbi_r]
  let p := Fclean.card
  let eF : Fin p ≃ {v : V // v ∈ Fclean} := (Fintype.equivFinOfCardEq (Fintype.card_coe Fclean)).symm
  let Q : Fin p → Fin k → V := fun i => Qof (eF i).1
  have hQ_clean : ∀ i : Fin p, IsCleanChain G k (Q i) := fun i => (Finset.mem_filter.mp (eF i).2).2
  have hQ_disj : ∀ i j : Fin p, i ≠ j → ∀ a b : Fin k, Q i a ≠ Q j b := by
    intro i j hne a b
    have h1 : (eF i).1 ∈ Vk_good := (Finset.mem_filter.mp (Finset.mem_filter.mp (eF i).2).1).1
    have h2 : (eF j).1 ∈ Vk_good := (Finset.mem_filter.mp (Finset.mem_filter.mp (eF j).2).1).1
    have hne' : (eF i).1 ≠ (eF j).1 := fun h => hne (eF.injective (Subtype.ext h))
    exact hQof_disj _ h1 _ h2 hne' a b
  let Uclean : Finset V := Fclean.biUnion Qverts
  have hUclean_card : Uclean.card = k * p := by
    rw [Finset.card_biUnion]
    · simp only [hQverts_card, Finset.sum_const, smul_eq_mul]; exact mul_comm _ _
    · intro v₁ hv₁ v₂ hv₂ hne
      refine Finset.disjoint_left.mpr fun z h1 h2 => ?_
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨b, _, heq⟩ := Finset.mem_image.mp h2
      exact hQof_disj v₁ (Finset.mem_filter.mp (Finset.mem_filter.mp hv₁).1).1
        v₂ (Finset.mem_filter.mp (Finset.mem_filter.mp hv₂).1).1 hne a b heq.symm
  have hpr : p ≤ Fintype.card V / k := by
    have hkp : k * p ≤ Fintype.card V := by rw [← hUclean_card]; exact Finset.card_le_univ _
    exact (Nat.le_div_iff_mul_le hk_pos_nat).mpr (by rw [mul_comm]; exact hkp)
  exact ⟨⟨p, Q, hQ_clean, hQ_disj, hpr, hp_ge_D0⟩⟩

/-! ### Step 3.4 & Lemma 3.2: Safe arcs and endpoint sets `A, B` -/

/-- Steps 3.3 & 3.4 + Lemma 3.2: For a source- and sink-free `k`-geodetic digraph with `k ≥ 2`, `n ≥ N(k)` and
    `m ≥ f(n, k)`, extract `p ≥ 2` pairwise vertex-disjoint clean chains and `r`-sets `A, B` satisfying `(P1)–(P3)`. -/
theorem extract_clean_chains_and_endpoints [Fintype V] {G : Digraph V} {k : ℕ}
    (hk : 2 ≤ k) (hn : thresholdN k ≤ Fintype.card V)
    (hgeo : G.IsKGeodetic k) (hdeg : G.NoSourceNoSink)
    (hm : targetSize (Fintype.card V) k ≤ G.edgeCount) :
    Nonempty (CleanEndpointData G k) := by
  classical
  obtain ⟨fam⟩ := extract_clean_chain_family hk hn hgeo hdeg hm
  let p := fam.p
  let Q := fam.Q
  have hQ_clean := fam.hQ_clean
  have hQ_disj := fam.hQ_disj
  have hpr := fam.hpr
  have hp_ge_D0 := fam.hp_ge_D0
  have hk_pos_nat : 0 < k := by omega
  have hdom := threshold_dominance hk
  have hn_div : 100000 * k ^ 22 ≤ Fintype.card V / k := by
    unfold thresholdN at hn
    have hmul : k * (100000 * k ^ 22) ≤ Fintype.card V := by
      calc k * (100000 * k ^ 22) = 100000 * k ^ 23 := by ring
        _ ≤ Fintype.card V := hn
    exact (Nat.le_div_iff_mul_le hk_pos_nat).mpr (by rw [mul_comm]; exact hmul)
  have hR_ge_N : (100000 * k ^ 22 : ℝ) ≤ (Fintype.card V : ℝ) / (k : ℝ) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have h1 : ((100000 * k ^ 22 : ℕ) : ℝ) ≤ ((Fintype.card V / k : ℕ) : ℝ) := Nat.cast_le.mpr hn_div
    have h2 : ((Fintype.card V / k : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) / (k : ℝ) := by
      rw [le_div_iff₀ hk_pos]
      exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le (Fintype.card V) k)
    push_cast at h1; linarith
  let r_nat := Fintype.card V / k
  let s_nat := Fintype.card V % k
  let q_nat := r_nat - p
  let Uclean : Finset V := Finset.univ.biUnion fun i : Fin p => Finset.univ.image (Q i)
  have hUclean_card : Uclean.card = k * p := by
    rw [Finset.card_biUnion]
    · have hc : ∀ i : Fin p, (Finset.univ.image (Q i)).card = k := fun i => by
        rw [Finset.card_image_of_injective _ ((hQ_clean i).1.injective hgeo (by omega)),
          Finset.card_univ, Fintype.card_fin]
      simp only [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      exact mul_comm _ _
    · intro i _ j _ hne
      refine Finset.disjoint_left.mpr fun z h1 h2 => ?_
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨b, _, heq⟩ := Finset.mem_image.mp h2
      exact hQ_disj i j hne a b heq.symm
  let X : Finset V := Finset.univ \ Uclean
  have hX_card : X.card = Fintype.card V - k * p := by
    have hadd : X.card + Uclean.card = Fintype.card V := by
      rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ]
    omega
  have hX_eq : X.card = k * q_nat + s_nat := by
    have hdiv : k * r_nat + s_nat = Fintype.card V := Nat.div_add_mod (Fintype.card V) k
    have : k * p ≤ k * r_nat := Nat.mul_le_mul_left k hpr
    have hkq : k * q_nat = k * r_nat - k * p := Nat.mul_sub_left_distrib k r_nat p
    omega
  have hX_le_kD0 : X.card ≤ k * constD0 k := by
    have hX_r : (X.card : ℝ) ≤ (k : ℝ) * (constD0 k : ℝ) := by
      have hadd : X.card + k * p = Fintype.card V := by
        rw [hX_card]; exact Nat.sub_add_cancel (by rw [← hUclean_card]; exact Finset.card_le_univ _)
      have hadd_r : (X.card : ℝ) + (k : ℝ) * (p : ℝ) = (Fintype.card V : ℝ) := by exact_mod_cast hadd
      have hkn : (Fintype.card V : ℝ) = (k : ℝ) * ((Fintype.card V : ℝ) / (k : ℝ)) := by
        have : (k : ℝ) ≠ 0 := by positivity
        field_simp
      have hmul := mul_le_mul_of_nonneg_left hp_ge_D0 (Nat.cast_nonneg k : (0 : ℝ) ≤ (k : ℝ))
      linarith [hadd_r, hkn, hmul]
    exact_mod_cast hX_r
  let aOf : Fin p → V := fun i => Q i ⟨0, hk_pos_nat⟩
  let eOf : Fin p → V := fun i => Q i ⟨k - 1, by omega⟩
  have hclean_out : ∀ (i : Fin p) (j : Fin k) (v : V), G.adj (Q i j) v →
      (∃ hj : j.val + 1 < k, v = Q i ⟨j.val + 1, hj⟩) ∨ j.val + 1 = k := by
    intro i j v hadj
    by_cases hlt : j.val + 1 < k
    · left
      have hdeg1 : G.outDeg (Q i j) = 1 := (hQ_clean i).2.1 j hlt
      exact ⟨hlt, Finset.card_le_one.mp (le_of_eq hdeg1) v ((mem_outN G _ _).mpr hadj)
        (Q i ⟨j.val + 1, hlt⟩) ((mem_outN G _ _).mpr ((hQ_clean i).1 j hlt))⟩
    · right; have := j.isLt; omega
  have hclean_in : ∀ (i : Fin p) (j : Fin k) (u : V), G.adj u (Q i j) →
      (∃ hj : 0 < j.val, u = Q i ⟨j.val - 1, by omega⟩) ∨ j.val = 0 := by
    intro i j u hadj
    by_cases hpos : 0 < j.val
    · left
      have hdeg1 : G.inDeg (Q i j) = 1 := (hQ_clean i).2.2 j hpos
      have h2 : Q i ⟨j.val - 1, by omega⟩ ∈ G.inN (Q i j) := by
        rw [mem_inN]
        have hstep := (hQ_clean i).1 ⟨j.val - 1, by omega⟩ (by dsimp; have := j.isLt; omega)
        have hfin : (⟨(⟨j.val - 1, by omega⟩ : Fin k).val + 1, by dsimp; have := j.isLt; omega⟩ : Fin k) = j :=
          Fin.ext (by dsimp; omega)
        rwa [hfin] at hstep
      exact ⟨hpos, Finset.card_le_one.mp (le_of_eq hdeg1) u ((mem_inN G _ _).mpr hadj) _ h2⟩
    · right; omega
  let startsSet : Finset V := Finset.univ.image aOf
  let endsSet : Finset V := Finset.univ.image eOf
  let isSafeOut : V → Prop := fun x =>
    x ∈ X ∧ ∀ j : Fin p, ∀ w : G.Walk x (aOf j), k ≤ w.length
  let isSafeIn : V → Prop := fun y =>
    y ∈ X ∧ ∀ i : Fin p, ∀ w : G.Walk (eOf i) y, k ≤ w.length
  let Splus : Fin p → Finset V := fun i => X.filter fun x => G.adj (eOf i) x ∧ isSafeOut x
  let Sminus : Fin p → Finset V := fun j => X.filter fun y => G.adj y (aOf j) ∧ isSafeIn y
  have hsafeOut_in_X : ∀ {x z : V} (hx : isSafeOut x) (w : G.Walk x z), w.length ≤ k - 1 → z ∈ X := by
    suffices h : ∀ (m : ℕ) {x z : V}, isSafeOut x → ∀ (w : G.Walk x z), w.length = m → m ≤ k - 1 → z ∈ X from
      fun {x z} hx w hlen => h w.length hx w rfl hlen
    intro m
    induction m with
    | zero =>
        intro x z hx w hlen _
        cases w with
        | nil => exact hx.1
        | cons _ _ => simp [Walk.length] at hlen
    | succ m ih =>
        intro x z hx w hlen hle
        obtain ⟨u, w', hadj, _, hw'len⟩ := Walk.split_last w (by omega)
        have huX : u ∈ X := ih hx w' (by omega) (by omega)
        by_contra hzNotX
        have hzU : z ∈ Uclean := by
          simp only [X, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hzNotX; exact hzNotX
        obtain ⟨idx, _, hzQ⟩ := Finset.mem_biUnion.mp hzU
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hzQ
        rcases hclean_in idx j u hadj with ⟨hjpos, hu_eq⟩ | hj0
        · have huU : u ∈ Uclean := by
            rw [hu_eq]; exact Finset.mem_biUnion.mpr ⟨idx, Finset.mem_univ _,
              Finset.mem_image.mpr ⟨⟨j.val - 1, by omega⟩, Finset.mem_univ _, rfl⟩⟩
          exact (Finset.mem_sdiff.mp huX).2 huU
        · have hj_eq : j = ⟨0, hk_pos_nat⟩ := Fin.ext hj0
          have hwalk := hx.2 idx (Walk.castEnd (congrArg (Q idx) hj_eq) w)
          rw [Walk.length_castEnd] at hwalk; omega
  have hsafeIn_in_X : ∀ {y z : V} (hy : isSafeIn y) (w : G.Walk z y), w.length ≤ k - 1 → z ∈ X := by
    intro y z hy w hlen
    induction w with
    | nil => exact hy.1
    | cons hadj w' ih =>
        rename_i u₁ u₂ u₃
        have hu2X : u₂ ∈ X := ih hy (by simp only [Walk.length] at hlen; omega)
        by_contra hu1NotX
        have hu1U : u₁ ∈ Uclean := by
          simp only [X, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hu1NotX; exact hu1NotX
        obtain ⟨idx, _, hu1Q⟩ := Finset.mem_biUnion.mp hu1U
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu1Q
        rcases hclean_out idx j u₂ hadj with ⟨hjlt, hu2_eq⟩ | hjend
        · have hu2U : u₂ ∈ Uclean := by
            rw [hu2_eq]; exact Finset.mem_biUnion.mpr ⟨idx, Finset.mem_univ _,
              Finset.mem_image.mpr ⟨⟨j.val + 1, hjlt⟩, Finset.mem_univ _, rfl⟩⟩
          exact (Finset.mem_sdiff.mp hu2X).2 hu2U
        · have hj_eq : j = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          have hwalk := hy.2 idx (Walk.castStart (congrArg (Q idx) hj_eq) (.cons hadj w'))
          rw [Walk.length_castStart] at hwalk; omega
  have hcons_inj : ∀ {u v₁ v₂ w : V} (h₁ : G.adj u v₁) (h₂ : G.adj u v₂)
      (p₁ : G.Walk v₁ w) (p₂ : G.Walk v₂ w), Walk.cons h₁ p₁ = Walk.cons h₂ p₂ → v₁ = v₂ := by
    intro u v₁ v₂ w h₁ h₂ p₁ p₂ heq
    have hs := congrArg Walk.support heq
    simp only [Walk.support, List.cons.injEq] at hs
    exact Option.some.inj (by rw [← p₁.head_support, hs.2, p₂.head_support])
  have hSplus_le : ∀ i : Fin p, (Splus i).card ≤ q_nat := by
    intro i
    choose wEnd wWalk wLen using fun x t => exists_walk_of_length hdeg.1 x t
    let F : {x : V // x ∈ Splus i} × Fin k → V := fun p_ => wEnd p_.1.1 p_.2.val
    have hF_mem : ∀ z : {x : V // x ∈ Splus i} × Fin k, F z ∈ X := by
      rintro ⟨⟨x, hx⟩, t⟩
      exact hsafeOut_in_X (Finset.mem_filter.mp hx).2.2 (wWalk x t.val) (by rw [wLen]; have := t.isLt; omega)
    have hF_inj : Function.Injective F := by
      rintro ⟨⟨x₁, hx₁⟩, t₁⟩ ⟨⟨x₂, hx₂⟩, t₂⟩ heq
      have ha₁ : G.adj (eOf i) x₁ := (Finset.mem_filter.mp hx₁).2.1
      have ha₂ : G.adj (eOf i) x₂ := (Finset.mem_filter.mp hx₂).2.1
      let p₂ : G.Walk x₂ (wEnd x₁ t₁.val) := Walk.castEnd heq.symm (wWalk x₂ t₂.val)
      have hqeq := hgeo (eOf i) (wEnd x₁ t₁.val) (.cons ha₁ (wWalk x₁ t₁.val)) (.cons ha₂ p₂)
        (by simp only [Walk.length, wLen]; have := t₁.isLt; omega)
        (by simp only [Walk.length, p₂, Walk.length_castEnd, wLen]; have := t₂.isLt; omega)
      have hx_eq : x₁ = x₂ := hcons_inj ha₁ ha₂ (wWalk x₁ t₁.val) p₂ hqeq
      have ht_eq : t₁.val = t₂.val := by
        have hl := congrArg Walk.length hqeq
        simp only [Walk.length, p₂, Walk.length_castEnd, wLen] at hl; omega
      exact Prod.ext (Subtype.ext hx_eq) (Fin.ext ht_eq)
    have hcard : k * (Splus i).card ≤ X.card := by
      have h1 : Fintype.card ({x : V // x ∈ Splus i} × Fin k) ≤ X.card := by
        let Gfn : {x : V // x ∈ Splus i} × Fin k → {z : V // z ∈ X} := fun z => ⟨F z, hF_mem z⟩
        simpa [Fintype.card_coe] using Fintype.card_le_of_injective Gfn fun a b h => hF_inj (congrArg Subtype.val h)
      simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] at h1
      linarith
    have hs_lt : s_nat < k := Nat.mod_lt _ hk_pos_nat
    rw [hX_eq] at hcard; nlinarith
  have hSminus_le : ∀ j : Fin p, (Sminus j).card ≤ q_nat := by
    intro j
    have hbwd : ∀ (y : V) (t : ℕ), ∃ z : V, ∃ w : G.Walk z y, w.length = t := by
      intro y t
      obtain ⟨z, w, hw⟩ := exists_walk_of_length (G := G.rev) hdeg.2 y t
      exact ⟨z, w.reverse, (Walk.length_reverse (G := G.rev) w).trans hw⟩
    choose wStart wWalk wLen using hbwd
    let F : {y : V // y ∈ Sminus j} × Fin k → V := fun p_ => wStart p_.1.1 p_.2.val
    have hF_mem : ∀ z : {y : V // y ∈ Sminus j} × Fin k, F z ∈ X := by
      rintro ⟨⟨y, hy⟩, t⟩
      exact hsafeIn_in_X (Finset.mem_filter.mp hy).2.2 (wWalk y t.val) (by rw [wLen]; omega)
    have hF_inj : Function.Injective F := by
      rintro ⟨⟨y₁, hy₁⟩, t₁⟩ ⟨⟨y₂, hy₂⟩, t₂⟩ heq
      have ha₁ : G.adj y₁ (aOf j) := (Finset.mem_filter.mp hy₁).2.1
      have ha₂ : G.adj y₂ (aOf j) := (Finset.mem_filter.mp hy₂).2.1
      have haux : ∀ {z₁ z₂ : V} (hz : z₁ = z₂) (p₁ : G.Walk z₁ y₁) (p₂ : G.Walk z₂ y₂),
          p₁.length = t₁.val → p₂.length = t₂.val → y₁ = y₂ ∧ t₁.val = t₂.val := by
        intro z₁ z₂ hz p₁ p₂ hp1 hp2
        subst hz
        have hqeq := hgeo z₁ (aOf j) (p₁.append (.single ha₁)) (p₂.append (.single ha₂))
          (by rw [Walk.length_append, Walk.length_single, hp1]; omega)
          (by rw [Walk.length_append, Walk.length_single, hp2]; omega)
        have hy_eq := Walk.append_single_inj p₁ ha₁ p₂ ha₂ hqeq
        have hl := congrArg Walk.length hqeq
        rw [Walk.length_append, Walk.length_append, Walk.length_single, Walk.length_single, hp1, hp2] at hl
        exact ⟨hy_eq, by omega⟩
      obtain ⟨hy_eq, ht_eq⟩ := haux heq (wWalk y₁ t₁.val) (wWalk y₂ t₂.val) (wLen y₁ t₁.val) (wLen y₂ t₂.val)
      exact Prod.ext (Subtype.ext hy_eq) (Fin.ext ht_eq)
    have hcard : k * (Sminus j).card ≤ X.card := by
      have h1 : Fintype.card ({y : V // y ∈ Sminus j} × Fin k) ≤ X.card := by
        let Gfn : {y : V // y ∈ Sminus j} × Fin k → {z : V // z ∈ X} := fun z => ⟨F z, hF_mem z⟩
        simpa [Fintype.card_coe] using Fintype.card_le_of_injective Gfn fun a b h => hF_inj (congrArg Subtype.val h)
      simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] at h1
      linarith
    have hs_lt : s_nat < k := Nat.mod_lt _ hk_pos_nat
    rw [hX_eq] at hcard; nlinarith
  let Lsafe : ℕ := (∑ i : Fin p, (q_nat - (Splus i).card)) + (∑ j : Fin p, (q_nat - (Sminus j).card))
  let DmissSet : Finset (Fin p × Fin p) :=
    Finset.univ.filter fun ij => ij.1 ≠ ij.2 ∧ ¬ G.adj (eOf ij.1) (aOf ij.2)
  let unsafeOut : Finset (Fin p × V) :=
    Finset.univ.filter fun ix => ix.2 ∈ X ∧ G.adj (eOf ix.1) ix.2 ∧ ¬ isSafeOut ix.2
  let unsafeIn : Finset (V × Fin p) :=
    Finset.univ.filter fun yj => yj.1 ∈ X ∧ G.adj yj.1 (aOf yj.2) ∧ ¬ isSafeIn yj.1
  let hasXWalk : V → V → Prop := fun x y =>
    ∃ w : G.Walk x y, w.length ≤ k - 2 ∧ ∀ z ∈ w.support, z ∈ X
  let Pset : V → Finset (Fin p) := fun x => Finset.univ.filter fun i => G.adj (eOf i) x
  let Qset : V → Finset (Fin p) := fun y => Finset.univ.filter fun j => G.adj y (aOf j)
  let Wset : Finset (V × V) :=
    (X ×ˢ X).filter fun xy => hasXWalk xy.1 xy.2 ∧ (Pset xy.1).Nonempty ∧ (Qset xy.2).Nonempty
  have hunsafe_le : unsafeOut.card + unsafeIn.card ≤ DmissSet.card + 2 * Wset.card := by
    have hout_cov : unsafeOut.card ≤ ∑ xy ∈ Wset, (Pset xy.1).card := by
      have hex_y : ∀ x ∈ X, ¬ isSafeOut x → ∃ y ∈ X, hasXWalk x y ∧ (Qset y).Nonempty := by
        intro x hx hns
        have hex : ∃ d ≤ k - 1, ∃ j : Fin p, ∃ w : G.Walk x (aOf j), w.length = d := by
          unfold isSafeOut at hns; push Not at hns
          obtain ⟨j, w, hw⟩ := hns hx
          exact ⟨w.length, by omega, j, w, rfl⟩
        let dmin := Nat.find hex
        obtain ⟨hdle, j, w, hlen⟩ := Nat.find_spec hex
        have hdpos : 1 ≤ dmin := by
          by_contra h0
          have hw0 : w.length = 0 := by omega
          cases w with
          | nil =>
              have haU : aOf j ∈ Uclean := Finset.mem_biUnion.mpr
                ⟨j, Finset.mem_univ _, Finset.mem_image.mpr ⟨⟨0, hk_pos_nat⟩, Finset.mem_univ _, rfl⟩⟩
              exact (Finset.mem_sdiff.mp hx).2 haU
          | cons _ _ => simp [Walk.length] at hw0
        obtain ⟨y, q, hadj, rfl, hqlen⟩ := w.split_last (by omega)
        have hq_in_X : ∀ {a b : V} (r : G.Walk a b), a ∈ X →
            (∀ c ∈ r.support, ∀ j' : Fin p, c ≠ aOf j') → ∀ z ∈ r.support, z ∈ X := by
          intro a b r haX hno
          induction r with
          | nil => intro z hz; simp [Walk.support] at hz; subst hz; exact haX
          | cons hab r' ih =>
              rename_i u₁ u₂ u₃
              have hu2X : u₂ ∈ X := by
                by_contra hnot
                have hu2U : u₂ ∈ Uclean := by
                  simp only [X, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hnot; exact hnot
                obtain ⟨idx, _, hu2Q⟩ := Finset.mem_biUnion.mp hu2U
                obtain ⟨idxJ, _, rfl⟩ := Finset.mem_image.mp hu2Q
                rcases hclean_in idx idxJ u₁ hab with ⟨hjpos, hu1_eq⟩ | hj0
                · have hu1U : u₁ ∈ Uclean := by
                    rw [hu1_eq]; exact Finset.mem_biUnion.mpr ⟨idx, Finset.mem_univ _,
                      Finset.mem_image.mpr ⟨⟨idxJ.val - 1, by omega⟩, Finset.mem_univ _, rfl⟩⟩
                  exact (Finset.mem_sdiff.mp haX).2 hu1U
                · have hfin : idxJ = ⟨0, hk_pos_nat⟩ := Fin.ext hj0
                  have heq_a : Q idx idxJ = aOf idx := by rw [hfin]
                  exact hno (Q idx idxJ) (List.mem_cons_of_mem _ r'.head_mem_support) idx heq_a
              intro z hz
              rcases List.mem_cons.mp hz with rfl | hz'
              · exact haX
              · exact ih hu2X (fun c hc => hno c (List.mem_cons_of_mem _ hc)) z hz'
        have hq_no_start : ∀ c ∈ q.support, ∀ j' : Fin p, c ≠ aOf j' := by
          intro c hc j' hca
          subst hca
          have hpref : ∀ {u₁ u₂ : V} (r : G.Walk u₁ u₂) (z : V), z ∈ r.support →
              ∃ r₁ : G.Walk u₁ z, r₁.length ≤ r.length := by
            intro u₁ u₂ r z hz
            induction r with
            | nil => simp [Walk.support] at hz; subst hz; exact ⟨.nil, le_rfl⟩
            | cons h r' ih =>
                rcases List.mem_cons.mp hz with rfl | hz'
                · exact ⟨.nil, Nat.zero_le _⟩
                · obtain ⟨r₁, hr₁⟩ := ih hz'
                  exact ⟨.cons h r₁, by simp [Walk.length]; omega⟩
          obtain ⟨r₁, hr₁⟩ := hpref q (aOf j') hc
          exact Nat.find_min hex (by omega : r₁.length < dmin) ⟨by omega, j', r₁, rfl⟩
        have hqX := hq_in_X q hx hq_no_start
        exact ⟨y, hqX y q.end_mem_support, ⟨q, by omega, hqX⟩,
          ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hadj⟩⟩⟩
      have hsub : unsafeOut ⊆ Wset.biUnion (fun xy => (Pset xy.1).image fun i => (i, xy.1)) := by
        intro ⟨i, x⟩ hix
        obtain ⟨hxX, hadj, hns⟩ := (Finset.mem_filter.mp hix).2
        obtain ⟨y, hyX, hxw, hQy⟩ := hex_y x hxX hns
        refine Finset.mem_biUnion.mpr ⟨(x, y), ?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxX, hyX⟩, hxw,
            ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hadj⟩⟩, hQy⟩
        · exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hadj⟩, rfl⟩
      calc unsafeOut.card
          ≤ (Wset.biUnion fun xy => (Pset xy.1).image fun i => (i, xy.1)).card := Finset.card_le_card hsub
        _ ≤ ∑ xy ∈ Wset, ((Pset xy.1).image fun i => (i, xy.1)).card := Finset.card_biUnion_le
        _ ≤ ∑ xy ∈ Wset, (Pset xy.1).card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
    have hin_cov : unsafeIn.card ≤ ∑ xy ∈ Wset, (Qset xy.2).card := by
      have hex_x : ∀ y ∈ X, ¬ isSafeIn y → ∃ x ∈ X, hasXWalk x y ∧ (Pset x).Nonempty := by
        intro y hy hns
        have hex : ∃ d ≤ k - 1, ∃ i : Fin p, ∃ w : G.Walk (eOf i) y, w.length = d := by
          unfold isSafeIn at hns; push Not at hns
          obtain ⟨i, w, hw⟩ := hns hy
          exact ⟨w.length, by omega, i, w, rfl⟩
        let dmin := Nat.find hex
        obtain ⟨hdle, i, w, hlen⟩ := Nat.find_spec hex
        have hdpos : 1 ≤ dmin := by
          by_contra h0
          have hw0 : w.length = 0 := by omega
          cases w with
          | nil =>
              have heU : eOf i ∈ Uclean := Finset.mem_biUnion.mpr
                ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, rfl⟩⟩
              exact (Finset.mem_sdiff.mp hy).2 heU
          | cons _ _ => simp [Walk.length] at hw0
        cases w with
        | nil => simp [Walk.length] at hlen; omega
        | cons hadj q =>
            rename_i x
            have hq_no_end : ∀ c ∈ q.support, ∀ i' : Fin p, c ≠ eOf i' := by
              intro c hc i' hce
              subst hce
              have hsuf : ∀ {u₁ u₂ : V} (r : G.Walk u₁ u₂) (z : V), z ∈ r.support →
                  ∃ r₂ : G.Walk z u₂, r₂.length ≤ r.length := by
                intro u₁ u₂ r z hz
                induction r with
                | nil => simp [Walk.support] at hz; subst hz; exact ⟨.nil, le_rfl⟩
                | cons h r' ih =>
                    rcases List.mem_cons.mp hz with rfl | hz'
                    · exact ⟨.cons h r', le_rfl⟩
                    · obtain ⟨r₂, hr₂⟩ := ih hz'
                      exact ⟨r₂, by simp [Walk.length]; omega⟩
              obtain ⟨r₂, hr₂⟩ := hsuf q (eOf i') hc
              simp only [Walk.length] at hlen
              exact Nat.find_min hex (by omega) ⟨by omega, i', r₂, rfl⟩
            have hq_in_X : ∀ {a b : V} (r : G.Walk a b), b ∈ X →
                (∀ c ∈ r.support, ∀ i' : Fin p, c ≠ eOf i') → ∀ z ∈ r.support, z ∈ X := by
              intro a b r hbX hno
              induction r with
              | nil => intro z hz; simp [Walk.support] at hz; subst hz; exact hbX
              | cons hab r' ih =>
                  rename_i u₁ u₂ u₃
                  have hr'X := ih hbX (fun c hc => hno c (List.mem_cons_of_mem _ hc))
                  have hu2X : u₂ ∈ X := hr'X u₂ r'.head_mem_support
                  have hu1X : u₁ ∈ X := by
                    by_contra hnot
                    have hu1U : u₁ ∈ Uclean := by
                      simp only [X, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hnot; exact hnot
                    obtain ⟨idx, _, hu1Q⟩ := Finset.mem_biUnion.mp hu1U
                    obtain ⟨idxJ, _, rfl⟩ := Finset.mem_image.mp hu1Q
                    rcases hclean_out idx idxJ u₂ hab with ⟨hjlt, hu2_eq⟩ | hjend
                    · have hu2U : u₂ ∈ Uclean := by
                        rw [hu2_eq]; exact Finset.mem_biUnion.mpr ⟨idx, Finset.mem_univ _,
                          Finset.mem_image.mpr ⟨⟨idxJ.val + 1, hjlt⟩, Finset.mem_univ _, rfl⟩⟩
                      exact (Finset.mem_sdiff.mp hu2X).2 hu2U
                    · have hfin : idxJ = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
                      have heq_e : Q idx idxJ = eOf idx := by rw [hfin]
                      exact hno (Q idx idxJ) (List.mem_cons_self ..) idx heq_e
                  intro z hz
                  rcases List.mem_cons.mp hz with rfl | hz'
                  · exact hu1X
                  · exact hr'X z hz'
            have hqX := hq_in_X q hy hq_no_end
            exact ⟨x, hqX x q.head_mem_support, ⟨q, by simp only [Walk.length] at hlen; omega, hqX⟩,
              ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hadj⟩⟩⟩
      have hsub : unsafeIn ⊆ Wset.biUnion (fun xy => (Qset xy.2).image fun j => (xy.2, j)) := by
        intro ⟨y, j⟩ hyj
        obtain ⟨hyX, hadj, hns⟩ := (Finset.mem_filter.mp hyj).2
        obtain ⟨x, hxX, hxw, hPx⟩ := hex_x y hyX hns
        refine Finset.mem_biUnion.mpr ⟨(x, y), ?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxX, hyX⟩, hxw, hPx,
            ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hadj⟩⟩⟩
        · exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hadj⟩, rfl⟩
      calc unsafeIn.card
          ≤ (Wset.biUnion fun xy => (Qset xy.2).image fun j => (xy.2, j)).card := Finset.card_le_card hsub
        _ ≤ ∑ xy ∈ Wset, ((Qset xy.2).image fun j => (xy.2, j)).card := Finset.card_biUnion_le
        _ ≤ ∑ xy ∈ Wset, (Qset xy.2).card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
    let forb : V × V → Finset (Fin p × Fin p) := fun xy =>
      (Pset xy.1 ×ˢ Qset xy.2).filter fun ij => ij.1 ≠ ij.2
    have hDmiss_ge : ∑ xy ∈ Wset, (forb xy).card ≤ DmissSet.card := by
      rw [← Finset.card_biUnion]
      · refine Finset.card_le_card ?_
        intro ⟨i, j⟩ hij
        obtain ⟨⟨x, y⟩, hxyW, hijf⟩ := Finset.mem_biUnion.mp hij
        obtain ⟨⟨w, hwl, _⟩, _, _⟩ := (Finset.mem_filter.mp hxyW).2
        obtain ⟨hPQ, hne⟩ := Finset.mem_filter.mp hijf
        obtain ⟨hiP, hjQ⟩ := Finset.mem_product.mp hPQ
        have hi_adj : G.adj (eOf i) x := (Finset.mem_filter.mp hiP).2
        have hj_adj : G.adj y (aOf j) := (Finset.mem_filter.mp hjQ).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, fun hdir => ?_⟩
        have heq := hgeo (eOf i) (aOf j) (.cons hi_adj (w.append (.single hj_adj))) (.single hdir)
          (by simp only [Walk.length, Walk.length_append, Walk.length_single]; omega)
          (by rw [Walk.length_single]; omega)
        have hl := congrArg Walk.length heq
        simp only [Walk.length, Walk.length_append, Walk.length_single] at hl
        omega
      · intro xy₁ h1 xy₂ h2 hne
        refine Finset.disjoint_left.mpr fun ⟨i, j⟩ hf1 hf2 => ?_
        obtain ⟨⟨w₁, hw1l, _⟩, _, _⟩ := (Finset.mem_filter.mp h1).2
        obtain ⟨⟨w₂, hw2l, _⟩, _, _⟩ := (Finset.mem_filter.mp h2).2
        obtain ⟨hPQ1, _⟩ := Finset.mem_filter.mp hf1
        obtain ⟨hPQ2, _⟩ := Finset.mem_filter.mp hf2
        have ha1 : G.adj (eOf i) xy₁.1 := (Finset.mem_filter.mp (Finset.mem_product.mp hPQ1).1).2
        have hb1 : G.adj xy₁.2 (aOf j) := (Finset.mem_filter.mp (Finset.mem_product.mp hPQ1).2).2
        have ha2 : G.adj (eOf i) xy₂.1 := (Finset.mem_filter.mp (Finset.mem_product.mp hPQ2).1).2
        have hb2 : G.adj xy₂.2 (aOf j) := (Finset.mem_filter.mp (Finset.mem_product.mp hPQ2).2).2
        have heq := hgeo (eOf i) (aOf j)
          ((Walk.cons ha1 w₁).append (.single hb1)) ((Walk.cons ha2 w₂).append (.single hb2))
          (by rw [Walk.length_append, Walk.length_single, Walk.length]; omega)
          (by rw [Walk.length_append, Walk.length_single, Walk.length]; omega)
        have hx_eq : xy₁.1 = xy₂.1 := hcons_inj ha1 ha2 (w₁.append (.single hb1)) (w₂.append (.single hb2)) heq
        have hy_eq : xy₁.2 = xy₂.2 :=
          Walk.append_single_inj (.cons ha1 w₁) hb1 (.cons ha2 w₂) hb2 heq
        exact hne (Prod.ext hx_eq hy_eq)
    have hcard_split : ∀ {α : Type} [DecidableEq α] (s : Finset α) (P : α → Prop) [DecidablePred P],
        (s.filter P).card + (s.filter fun x => ¬ P x).card = s.card := by
      intro α _ s P _
      have hunion : s.filter P ∪ s.filter (fun x => ¬ P x) = s := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      have hdisj : Disjoint (s.filter P) (s.filter fun x => ¬ P x) :=
        Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hset_ineq : ∀ xy ∈ Wset, (Pset xy.1).card + (Qset xy.2).card ≤ (forb xy).card + 2 := by
      intro xy hxy
      obtain ⟨_, hPne, hQne⟩ := (Finset.mem_filter.mp hxy).2
      have hforb : (forb xy).card + (Pset xy.1 ∩ Qset xy.2).card = (Pset xy.1).card * (Qset xy.2).card := by
        have hdiag : ((Pset xy.1 ×ˢ Qset xy.2).filter fun ij => ij.1 = ij.2).card =
            (Pset xy.1 ∩ Qset xy.2).card := by
          refine Finset.card_bij (fun ij _ => ij.1) ?_ ?_ ?_
          · intro ⟨i, j⟩ h
            simp only [Finset.mem_filter, Finset.mem_product] at h
            exact Finset.mem_inter.mpr ⟨h.1.1, h.2 ▸ h.1.2⟩
          · intro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ heq
            simp only [Finset.mem_filter] at h₁ h₂
            dsimp at heq; subst heq; exact Prod.ext rfl (h₁.2.symm.trans h₂.2)
          · intro i hi
            obtain ⟨hiP, hiQ⟩ := Finset.mem_inter.mp hi
            exact ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hiP, hiQ⟩, rfl⟩, rfl⟩
        have hsum := hcard_split (Pset xy.1 ×ˢ Qset xy.2) (fun ij : Fin p × Fin p => ij.1 = ij.2)
        rw [Finset.card_product, hdiag] at hsum
        have hf_eq : (Pset xy.1 ×ˢ Qset xy.2).filter (fun ij => ¬ ij.1 = ij.2) = forb xy := rfl
        rw [hf_eq] at hsum; omega
      exact nat_pair_cover_ineq _ _ _ _ hforb (Finset.card_pos.mpr hPne) (Finset.card_pos.mpr hQne)
        (Finset.card_le_card Finset.inter_subset_left) (Finset.card_le_card Finset.inter_subset_right)
    have hsum_ineq := Finset.sum_le_sum hset_ineq
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hsum_ineq
    omega
  have hLsafe_le : 2 * Lsafe ≤ 5 * X.card ^ 2 := by
    let E_UU := Finset.univ.filter fun uv : V × V => G.adj uv.1 uv.2 ∧ uv.1 ∈ Uclean ∧ uv.2 ∈ Uclean
    let E_UX := Finset.univ.filter fun uv : V × V => G.adj uv.1 uv.2 ∧ uv.1 ∈ Uclean ∧ uv.2 ∈ X
    let E_XU := Finset.univ.filter fun uv : V × V => G.adj uv.1 uv.2 ∧ uv.1 ∈ X ∧ uv.2 ∈ Uclean
    let E_XX := Finset.univ.filter fun uv : V × V => G.adj uv.1 uv.2 ∧ uv.1 ∈ X ∧ uv.2 ∈ X
    have hE_part : G.edgeCount = E_UU.card + E_UX.card + E_XU.card + E_XX.card :=
      edgeCount_quad_partition G Uclean
    have hEUU_le : E_UU.card + DmissSet.card ≤ p * (k - 1) + p * (p - 1) := by
      let jumpArcs : Finset (Fin p × Fin p) :=
        Finset.univ.filter fun ij => ij.1 ≠ ij.2 ∧ G.adj (eOf ij.1) (aOf ij.2)
      have hjump_add : jumpArcs.card + DmissSet.card = p * (p - 1) := by
        have hcard_split : ∀ {α : Type} [DecidableEq α] (s : Finset α) (P : α → Prop) [DecidablePred P],
            (s.filter P).card + (s.filter fun x => ¬ P x).card = s.card := by
          intro α _ s P _
          have hunion : s.filter P ∪ s.filter (fun x => ¬ P x) = s := by
            ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto
          have hdisj : Disjoint (s.filter P) (s.filter fun x => ¬ P x) :=
            Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
          rw [← Finset.card_union_of_disjoint hdisj, hunion]
        have htot := hcard_split
          ((Finset.univ : Finset (Fin p × Fin p)).filter fun ij => ij.1 ≠ ij.2)
          (fun ij => G.adj (eOf ij.1) (aOf ij.2))
        have h1 : ((Finset.univ : Finset (Fin p × Fin p)).filter fun ij => ij.1 ≠ ij.2).filter
            (fun ij => G.adj (eOf ij.1) (aOf ij.2)) = jumpArcs := by
          ext ij; simp [jumpArcs]
        have h2 : ((Finset.univ : Finset (Fin p × Fin p)).filter fun ij => ij.1 ≠ ij.2).filter
            (fun ij => ¬ G.adj (eOf ij.1) (aOf ij.2)) = DmissSet := by
          ext ij; simp [DmissSet]
        rw [h1, h2] at htot
        have hoff : ((Finset.univ : Finset (Fin p × Fin p)).filter fun ij => ij.1 ≠ ij.2).card = p * (p - 1) := by
          have hdiag : ((Finset.univ : Finset (Fin p × Fin p)).filter fun ij => ij.1 = ij.2).card = p := by
            conv_rhs => rw [← Fintype.card_fin p, ← Finset.card_univ]
            refine Finset.card_bij (fun ij _ => ij.1) (fun _ _ => Finset.mem_univ _)
              (fun a ha b hb h => by simp at ha hb; exact Prod.ext h (ha.symm.trans (h.trans hb)))
              (fun i _ => ⟨(i, i), by simp, rfl⟩)
          have hsum := hcard_split
            (Finset.univ : Finset (Fin p × Fin p)) (fun ij => ij.1 = ij.2)
          rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, hdiag] at hsum
          have hne_eq : ((Finset.univ : Finset (Fin p × Fin p)).filter fun ij => ¬ ij.1 = ij.2) =
              (Finset.univ : Finset (Fin p × Fin p)).filter fun ij => ij.1 ≠ ij.2 := rfl
          rw [hne_eq] at hsum
          have : p * (p - 1) + p = p * p := by
            by_cases hp0 : p = 0
            · simp [hp0]
            · have hp1 : 1 ≤ p := Nat.pos_of_ne_zero hp0
              zify [hp1]; ring
          omega
        omega
      let chainSet : Finset (V × V) :=
        ((Finset.univ : Finset (Fin p)) ×ˢ (Finset.univ : Finset (Fin (k - 1)))).image fun ij =>
          (Q ij.1 ⟨ij.2.val, by omega⟩, Q ij.1 ⟨ij.2.val + 1, by omega⟩)
      have hchain_le : chainSet.card ≤ p * (k - 1) := by
        calc chainSet.card ≤ ((Finset.univ : Finset (Fin p)) ×ˢ (Finset.univ : Finset (Fin (k - 1)))).card :=
              Finset.card_image_le
          _ = p * (k - 1) := by simp
      have hEUU_sub : E_UU ⊆ chainSet ∪ jumpArcs.image (fun ij => (eOf ij.1, aOf ij.2)) := by
        intro ⟨u, v⟩ huv
        obtain ⟨hadj, huU, hvU⟩ := (Finset.mem_filter.mp huv).2
        obtain ⟨i₁, _, huQ⟩ := Finset.mem_biUnion.mp huU
        obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp huQ
        obtain ⟨i₂, _, hvQ⟩ := Finset.mem_biUnion.mp hvU
        obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp hvQ
        rcases hclean_out i₁ j₁ (Q i₂ j₂) hadj with ⟨hlt, hstep⟩ | hend
        · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(i₁, ⟨j₁.val, by omega⟩), Finset.mem_univ _, ?_⟩)
          exact Prod.ext rfl hstep.symm
        · rcases hclean_in i₂ j₂ (Q i₁ j₁) hadj with ⟨hpos, hprev⟩ | hzero
          · exfalso
            have hi_eq : i₁ = i₂ := by
              by_contra hne; exact hQ_disj i₁ i₂ hne j₁ ⟨j₂.val - 1, by omega⟩ hprev
            subst hi_eq
            have hj_eq : j₁.val = j₂.val - 1 := congrArg Fin.val ((hQ_clean i₁).1.injective hgeo (by omega) hprev)
            omega
          · have hi12 : i₁ ≠ i₂ := by
              intro rfl
              have hj1_eq : j₁ = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
              have hj2_eq : j₂ = ⟨0, hk_pos_nat⟩ := Fin.ext hzero
              rw [hj1_eq, hj2_eq] at hadj
              let cyc : G.Walk (Q i₁ ⟨0, hk_pos_nat⟩) (Q i₁ ⟨0, hk_pos_nat⟩) :=
                ((hQ_clean i₁).1.walk ⟨0, hk_pos_nat⟩ ⟨k - 1, by omega⟩ (Nat.zero_le _)).append (.single hadj)
              exact hgeo.no_closed_walk cyc
                (by dsimp [cyc]; rw [Walk.length_append, Walk.length_single, IsChain.walk_length]; dsimp; omega)
                (by dsimp [cyc]; rw [Walk.length_append, Walk.length_single, IsChain.walk_length]; dsimp; omega)
            have hj1_eq : j₁ = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
            have hj2_eq : j₂ = ⟨0, hk_pos_nat⟩ := Fin.ext hzero
            rw [hj1_eq, hj2_eq] at hadj ⊢
            exact Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨(i₁, i₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi12, hadj⟩, rfl⟩)
      have hEUU_card_le : E_UU.card ≤ chainSet.card + jumpArcs.card :=
        le_trans (Finset.card_le_card hEUU_sub)
          (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left Finset.card_image_le _))
      omega
    have hEUX_le : E_UX.card ≤ (∑ i : Fin p, (Splus i).card) + unsafeOut.card := by
      have hsub : E_UX ⊆ (Finset.univ.biUnion fun i : Fin p =>
          (Splus i).image fun x => (eOf i, x)) ∪ unsafeOut.image (fun ix => (eOf ix.1, ix.2)) := by
        intro ⟨u, x⟩ hux
        obtain ⟨hadj, huU, hxX⟩ := (Finset.mem_filter.mp hux).2
        obtain ⟨i, _, huQ⟩ := Finset.mem_biUnion.mp huU
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp huQ
        rcases hclean_out i j x hadj with ⟨hlt, hx_eq⟩ | hend
        · exfalso
          have hxU : x ∈ Uclean := by
            rw [hx_eq]; exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
              Finset.mem_image.mpr ⟨⟨j.val + 1, hlt⟩, Finset.mem_univ _, rfl⟩⟩
          exact (Finset.mem_sdiff.mp hxX).2 hxU
        · have hj_eq : j = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hj_eq] at hadj ⊢
          by_cases hsafe : isSafeOut x
          · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
              Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxX, hadj, hsafe⟩, rfl⟩⟩)
          · exact Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨(i, x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxX, hadj, hsafe⟩, rfl⟩)
      calc E_UX.card
          ≤ ((Finset.univ.biUnion fun i : Fin p => (Splus i).image fun x => (eOf i, x)) ∪
              unsafeOut.image (fun ix => (eOf ix.1, ix.2))).card := Finset.card_le_card hsub
        _ ≤ (Finset.univ.biUnion fun i : Fin p => (Splus i).image fun x => (eOf i, x)).card +
            (unsafeOut.image (fun ix => (eOf ix.1, ix.2))).card := Finset.card_union_le _ _
        _ ≤ (∑ i : Fin p, ((Splus i).image fun x => (eOf i, x)).card) + unsafeOut.card :=
            Nat.add_le_add Finset.card_biUnion_le Finset.card_image_le
        _ ≤ (∑ i : Fin p, (Splus i).card) + unsafeOut.card :=
            Nat.add_le_add_right (Finset.sum_le_sum fun _ _ => Finset.card_image_le) _
    have hEXU_le : E_XU.card ≤ (∑ j : Fin p, (Sminus j).card) + unsafeIn.card := by
      have hsub : E_XU ⊆ (Finset.univ.biUnion fun j : Fin p =>
          (Sminus j).image fun y => (y, aOf j)) ∪ unsafeIn.image (fun yj => (yj.1, aOf yj.2)) := by
        intro ⟨y, v⟩ hyv
        obtain ⟨hadj, hyX, hvU⟩ := (Finset.mem_filter.mp hyv).2
        obtain ⟨j, _, hvQ⟩ := Finset.mem_biUnion.mp hvU
        obtain ⟨idxJ, _, rfl⟩ := Finset.mem_image.mp hvQ
        rcases hclean_in j idxJ y hadj with ⟨hpos, hy_eq⟩ | hzero
        · exfalso
          have hyU : y ∈ Uclean := by
            rw [hy_eq]; exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
              Finset.mem_image.mpr ⟨⟨idxJ.val - 1, by omega⟩, Finset.mem_univ _, rfl⟩⟩
          exact (Finset.mem_sdiff.mp hyX).2 hyU
        · have hj_eq : idxJ = ⟨0, hk_pos_nat⟩ := Fin.ext hzero
          rw [hj_eq] at hadj ⊢
          by_cases hsafe : isSafeIn y
          · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
              Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hyX, hadj, hsafe⟩, rfl⟩⟩)
          · exact Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨(y, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyX, hadj, hsafe⟩, rfl⟩)
      calc E_XU.card
          ≤ ((Finset.univ.biUnion fun j : Fin p => (Sminus j).image fun y => (y, aOf j)) ∪
              unsafeIn.image (fun yj => (yj.1, aOf yj.2))).card := Finset.card_le_card hsub
        _ ≤ (Finset.univ.biUnion fun j : Fin p => (Sminus j).image fun y => (y, aOf j)).card +
            (unsafeIn.image (fun yj => (yj.1, aOf yj.2))).card := Finset.card_union_le _ _
        _ ≤ (∑ j : Fin p, ((Sminus j).image fun y => (y, aOf j)).card) + unsafeIn.card :=
            Nat.add_le_add Finset.card_biUnion_le Finset.card_image_le
        _ ≤ (∑ j : Fin p, (Sminus j).card) + unsafeIn.card :=
            Nat.add_le_add_right (Finset.sum_le_sum fun _ _ => Finset.card_image_le) _
    have hEXX_le : 2 * E_XX.card ≤ X.card ^ 2 := by
      let E_XX_rev := E_XX.image fun uv : V × V => (uv.2, uv.1)
      have hdisj : Disjoint E_XX E_XX_rev := by
        refine Finset.disjoint_left.mpr fun ⟨u, v⟩ h1 h2 => ?_
        obtain ⟨hadj1, _, _⟩ := (Finset.mem_filter.mp h1).2
        obtain ⟨⟨a, b⟩, hab, heq⟩ := Finset.mem_image.mp h2
        obtain ⟨hadj2, _, _⟩ := (Finset.mem_filter.mp hab).2
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact hgeo.no_two_cycle hk hadj1 hadj2
      have hsub : E_XX ∪ E_XX_rev ⊆ X ×ˢ X := by
        intro ⟨u, v⟩ h
        rcases Finset.mem_union.mp h with h1 | h2
        · obtain ⟨_, hu, hv⟩ := (Finset.mem_filter.mp h1).2; exact Finset.mem_product.mpr ⟨hu, hv⟩
        · obtain ⟨⟨a, b⟩, hab, heq⟩ := Finset.mem_image.mp h2
          obtain ⟨_, ha, hb⟩ := (Finset.mem_filter.mp hab).2
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact Finset.mem_product.mpr ⟨hb, ha⟩
      have hrev_card : E_XX_rev.card = E_XX.card :=
        Finset.card_image_of_injective _ fun _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      have hle := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, hrev_card, Finset.card_product, ← sq] at hle
      omega
    have hW_le : Wset.card ≤ X.card ^ 2 := by
      calc Wset.card ≤ (X ×ˢ X).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = X.card ^ 2 := by rw [Finset.card_product, sq]
    have hsafe_sum : (∑ i : Fin p, (Splus i).card) + (∑ j : Fin p, (Sminus j).card) + Lsafe = 2 * p * q_nat := by
      have h1 : (∑ i : Fin p, (Splus i).card) + ∑ i : Fin p, (q_nat - (Splus i).card) = p * q_nat := by
        rw [← Finset.sum_add_distrib]
        calc ∑ i : Fin p, ((Splus i).card + (q_nat - (Splus i).card))
            = ∑ _i : Fin p, q_nat := Finset.sum_congr rfl fun i _ => Nat.add_sub_of_le (hSplus_le i)
          _ = p * q_nat := by simp
      have h2 : (∑ j : Fin p, (Sminus j).card) + ∑ j : Fin p, (q_nat - (Sminus j).card) = p * q_nat := by
        rw [← Finset.sum_add_distrib]
        calc ∑ j : Fin p, ((Sminus j).card + (q_nat - (Sminus j).card))
            = ∑ _j : Fin p, q_nat := Finset.sum_congr rfl fun j _ => Nat.add_sub_of_le (hSminus_le j)
          _ = p * q_nat := by simp
      dsimp [Lsafe]; rw [mul_assoc]; omega
    have hp_pos : 1 ≤ p := by
      have hD0_lt : (constD0 k : ℝ) + 2 < (Fintype.card V : ℝ) / (k : ℝ) := by
        have h1 : constD0 k + 2 < 100000 * k ^ 22 := by omega
        have h2 : ((constD0 k + 2 : ℕ) : ℝ) < ((100000 * k ^ 22 : ℕ) : ℝ) := Nat.cast_lt.mpr h1
        push_cast at h2; linarith [h2, hR_ge_N]
      have h2p : (2 : ℝ) ≤ (p : ℝ) := by linarith [hp_ge_D0, hD0_lt]
      exact_mod_cast (by linarith : (1 : ℝ) ≤ (p : ℝ))
    have htarget : targetSize (Fintype.card V) k = r_nat ^ 2 + (k - 2) * r_nat + 2 * s_nat := rfl
    have hk1 : 1 ≤ k := by omega
    have halg : p * (k - 1) + p * (p - 1) + 2 * p * q_nat + q_nat ^ 2 + (k - 2) * q_nat =
        r_nat ^ 2 + (k - 2) * r_nat := by
      have hr_eq : r_nat = p + q_nat := by omega
      rw [hr_eq]; zify [hk, hk1, hp_pos]; ring
    omega
  have hp_gt : Lsafe < p ∧ 2 ≤ p := by
    have h2Lsafe : 2 * Lsafe ≤ 5 * k ^ 2 * (constD0 k) ^ 2 := by
      have hsq : X.card ^ 2 ≤ k ^ 2 * (constD0 k) ^ 2 := by
        calc X.card ^ 2 ≤ (k * constD0 k) ^ 2 := Nat.pow_le_pow_left hX_le_kD0 2
          _ = k ^ 2 * (constD0 k) ^ 2 := by ring
      nlinarith [hLsafe_le, hsq]
    have h2p_ge : 2 * (100000 * k ^ 22) - 2 * constD0 k ≤ 2 * p := by
      have h1 : (100000 * k ^ 22 : ℝ) - (constD0 k : ℝ) ≤ (p : ℝ) := by linarith [hp_ge_D0, hR_ge_N]
      have hlt_D0 : 2 * constD0 k ≤ 2 * (100000 * k ^ 22) := by omega
      have hcast : ((2 * (100000 * k ^ 22) - 2 * constD0 k : ℕ) : ℝ) ≤ ((2 * p : ℕ) : ℝ) := by
        rw [Nat.cast_sub hlt_D0]; push_cast; linarith
      exact Nat.cast_le.mp hcast
    omega
  have hex_iStar : ∃ iStar : Fin p, (Splus iStar).card = q_nat := by
    by_contra hall; push Not at hall
    have hsum : p ≤ ∑ i : Fin p, (q_nat - (Splus i).card) := by
      calc p = ∑ _i : Fin p, 1 := by simp
        _ ≤ ∑ i : Fin p, (q_nat - (Splus i).card) :=
            Finset.sum_le_sum fun i _ => by have := hSplus_le i; have := hall i; omega
    dsimp [Lsafe] at hp_gt; omega
  have hex_jStar : ∃ jStar : Fin p, (Sminus jStar).card = q_nat := by
    by_contra hall; push Not at hall
    have hsum : p ≤ ∑ j : Fin p, (q_nat - (Sminus j).card) := by
      calc p = ∑ _j : Fin p, 1 := by simp
        _ ≤ ∑ j : Fin p, (q_nat - (Sminus j).card) :=
            Finset.sum_le_sum fun j _ => by have := hSminus_le j; have := hall j; omega
    dsimp [Lsafe] at hp_gt; omega
  obtain ⟨iStar, hiStar⟩ := hex_iStar
  obtain ⟨jStar, hjStar⟩ := hex_jStar
  exact build_clean_endpoint_data hk hgeo hp_gt.2 hpr Q hQ_clean hQ_disj iStar jStar
    (Splus iStar) (Sminus jStar) hiStar hjStar
    (fun x hx => let ⟨hxX, hadj, hsf⟩ := Finset.mem_filter.mp hx; ⟨(Finset.mem_sdiff.mp hxX).2, hadj, hsf.2⟩)
    (fun y hy => let ⟨hyX, hadj, hsf⟩ := Finset.mem_filter.mp hy; ⟨(Finset.mem_sdiff.mp hyX).2, hadj, hsf.2⟩)

end KGeodeticTuran
