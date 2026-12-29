/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import KGeodeticTuran.CleanChains

set_option autoImplicit false

@[expose] public section

namespace KGeodeticTuran

open Digraph

variable {V : Type}

/-! ### Pure-kernel Directed Vertex Menger's Theorem (Göring's induction on `edgeCount`) -/

/-- A simple directed path represented as a `Walk` with `Nodup` support,
    or equivalently an injective chain `Fin m → V`. Here we package an `A`-to-`B`
    packing of `r` pairwise vertex-disjoint simple directed paths. -/
structure PathPacking (G : Digraph V) (A B : Finset V) (r : ℕ) where
  len : Fin r → ℕ
  pos : ∀ i : Fin r, 1 ≤ len i
  vert : ∀ i : Fin r, Fin (len i) → V
  isChain : ∀ i : Fin r, IsChain G (len i) (vert i)
  start_mem : ∀ i : Fin r, vert i ⟨0, pos i⟩ ∈ A
  end_mem : ∀ i : Fin r, vert i ⟨len i - 1, Nat.sub_lt (pos i) Nat.one_pos⟩ ∈ B
  nodup_intra : ∀ i : Fin r, Function.Injective (vert i)
  disjoint_inter : ∀ i j : Fin r, i ≠ j → ∀ a : Fin (len i), ∀ b : Fin (len j), vert i a ≠ vert j b

/-- Delete a single arc `(x, y)` from a digraph `G`. -/
private def deleteArc (G : Digraph V) (x y : V) : Digraph V where
  adj u v := G.adj u v ∧ ¬ (u = x ∧ v = y)

/-- Split a walk at its FIRST vertex belonging to a set `Z`. -/
private lemma walk_first_hit [DecidableEq V] {G : Digraph V} {u v : V} (Z : Finset V)
    (p : G.Walk u v) (hhit : ∃ z ∈ p.support, z ∈ Z) :
    ∃ (z : V) (p₁ : G.Walk u z) (p₂ : G.Walk z v),
      z ∈ Z ∧ p₁.append p₂ = p ∧
      (∀ w ∈ p₁.support, w ∈ Z → w = z) ∧
      (∀ {a b : V} (r₁ : G.Walk u a) (h : G.adj a b) (r₂ : G.Walk b z),
        r₁.append (.cons h r₂) = p₁ → a ∉ Z) := by
  induction p with
  | nil =>
      rcases hhit with ⟨z, hz, hzZ⟩
      simp [Walk.support] at hz; subst hz
      exact ⟨z, .nil, .nil, hzZ, rfl, fun w hw _ => by simpa [Walk.support] using hw,
        fun r₁ h r₂ heq => by have := congrArg Walk.length heq; simp [Walk.length_append, Walk.length] at this⟩
  | cons hadj p' ih =>
      rename_i a b c
      by_cases haZ : a ∈ Z
      · exact ⟨a, .nil, .cons hadj p', haZ, rfl, fun w hw _ => by simpa [Walk.support] using hw,
          fun r₁ h r₂ heq => by have := congrArg Walk.length heq; simp [Walk.length_append, Walk.length] at this⟩
      · have hhit' : ∃ z ∈ p'.support, z ∈ Z := by
          rcases hhit with ⟨z, hz, hzZ⟩
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact absurd hzZ haZ
          · exact ⟨z, hz', hzZ⟩
        obtain ⟨z, p₁, p₂, hzZ, happ, honly, hnoa⟩ := ih hhit'
        refine ⟨z, .cons hadj p₁, p₂, hzZ, by simp [Walk.append, happ], ?_, ?_⟩
        · intro w hw hwZ
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact absurd hwZ haZ
          · exact honly w hw' hwZ
        · intro x₁ x₂ r₁ h r₂ heq
          cases r₁ with
          | nil =>
              simp only [Walk.append] at heq; cases heq; exact haZ
          | cons _ r₁' =>
              simp only [Walk.append] at heq; cases heq
              exact hnoa r₁' h r₂ rfl

/-- Split a walk at its LAST vertex belonging to a set `Z` (by reversing!). -/
private lemma walk_last_hit [DecidableEq V] {G : Digraph V} {u v : V} (Z : Finset V)
    (p : G.Walk u v) (hhit : ∃ z ∈ p.support, z ∈ Z) :
    ∃ (z : V) (p₁ : G.Walk u z) (p₂ : G.Walk z v),
      z ∈ Z ∧ p₁.append p₂ = p ∧
      (∀ w ∈ p₂.support, w ∈ Z → w = z) ∧
      (∀ {a b : V} (r₁ : G.Walk z a) (h : G.adj a b) (r₂ : G.Walk b v),
        r₁.append (.cons h r₂) = p₂ → b ∉ Z) := by
  have hmem_rev : ∀ {a b : V} (q : G.Walk a b) (w : V), w ∈ q.reverse.support ↔ w ∈ q.support := by
    intro a b q
    induction q with
    | nil => intro w; simp [Walk.reverse, Walk.support]
    | cons h q' ih =>
        intro w
        have hsupp_app : ∀ {x y z : V} (r₁ : G.rev.Walk x y) (r₂ : G.rev.Walk y z),
            w ∈ (r₁.append r₂).support ↔ w ∈ r₁.support ∨ w ∈ r₂.support := by
          intro x y z r₁ r₂
          induction r₁ with
          | nil => simp [Walk.append, Walk.support]; intro h; subst h; exact r₂.head_mem_support
          | cons _ _ ihr => simp [Walk.append, Walk.support, ihr, or_assoc]
        simp only [Walk.reverse, hsupp_app, ih, Walk.single, Walk.support, List.mem_cons,
          List.not_mem_nil, or_false]
        constructor
        · rintro (h1 | rfl | rfl)
          · exact Or.inr h1
          · exact Or.inr q'.head_mem_support
          · exact Or.inl rfl
        · rintro (rfl | h1)
          · exact Or.inr (Or.inr rfl)
          · exact Or.inl h1
  have hhit_rev : ∃ z ∈ p.reverse.support, z ∈ Z := by
    rcases hhit with ⟨z, hz, hzZ⟩; exact ⟨z, (hmem_rev p z).mpr hz, hzZ⟩
  obtain ⟨z, q₁, q₂, hzZ, happ, honly, hnoa⟩ := walk_first_hit Z p.reverse hhit_rev
  refine ⟨z, q₂.reverse, q₁.reverse, hzZ, ?_, ?_, ?_⟩
  · have h := Walk.reverse_append (G := G.rev) q₁ q₂
    rw [happ, Walk.reverse_reverse] at h
    exact h.symm
  · intro w hw hwZ
    have hw' : w ∈ q₁.reverse.reverse.support := (hmem_rev q₁.reverse w).mpr hw
    have hrr : q₁.reverse.reverse = q₁ := Walk.reverse_reverse (G := G.rev) q₁
    rw [hrr] at hw'
    exact honly w hw' hwZ
  · intro a b r₁ h r₂ heq
    have hrev_eq : r₂.reverse.append (.cons h r₁.reverse) = q₁ := by
      have h1 := congrArg Walk.reverse heq
      have hrr : q₁.reverse.reverse = q₁ := Walk.reverse_reverse (G := G.rev) q₁
      have h1' : (r₁.append (.cons h r₂)).reverse = q₁ := h1.trans hrr
      rw [← h1', Walk.reverse_append]
      simp only [Walk.reverse, Walk.append_assoc]
      rfl
    exact hnoa r₂.reverse h r₁.reverse hrev_eq

/-- Truncate each path in a packing to its first hit of `B` (so it meets `B` only at its end). -/
private lemma packing_minimal_B [DecidableEq V] {G : Digraph V} {A B : Finset V} {r : ℕ}
    (P : PathPacking G A B r) :
    ∃ P' : PathPacking G A B r,
      (∀ i : Fin r, ∀ a : Fin (P'.len i), P'.vert i a ∈ B → a.val + 1 = P'.len i) ∧
      (∀ i : Fin r, ∀ a : Fin (P'.len i), ∃ b : Fin (P.len i), P'.vert i a = P.vert i b) := by
  classical
  have hmin : ∀ i : Fin r, ∃ (m : ℕ) (hm : m < P.len i), P.vert i ⟨m, hm⟩ ∈ B ∧
      ∀ (j : ℕ) (hj : j < m), P.vert i ⟨j, lt_trans hj hm⟩ ∉ B := by
    intro i
    have hex : ∃ m : ℕ, ∃ hm : m < P.len i, P.vert i ⟨m, hm⟩ ∈ B :=
      ⟨P.len i - 1, Nat.sub_lt (P.pos i) Nat.one_pos, P.end_mem i⟩
    let m0 := Nat.find hex
    obtain ⟨hm0, hmB⟩ := Nat.find_spec hex
    exact ⟨m0, hm0, hmB, fun j hj hB => Nat.find_min hex hj ⟨lt_trans hj hm0, hB⟩⟩
  choose m hm_lt hm_B hm_min using hmin
  refine ⟨⟨fun i => m i + 1, fun _ => Nat.succ_pos _,
    fun i a => P.vert i ⟨a.val, lt_of_lt_of_le a.isLt (hm_lt i)⟩,
    fun i a ha => P.isChain i ⟨a.val, by have := hm_lt i; omega⟩ (by dsimp; have := hm_lt i; omega),
    fun i => P.start_mem i,
    fun i => by simpa using hm_B i,
    fun i a b hab => by have := congrArg Fin.val (P.nodup_intra i hab); dsimp at this; exact Fin.ext this,
    fun i j hne a b => P.disjoint_inter i j hne _ _⟩,
    fun i a haB => ?_, fun i a => ⟨⟨a.val, lt_of_lt_of_le a.isLt (hm_lt i)⟩, rfl⟩⟩
  by_contra hne
  have ha_lt : a.val < m i + 1 := a.isLt
  have hne' : a.val + 1 ≠ m i + 1 := hne
  have hlt : a.val < m i := by omega
  exact hm_min i a.val hlt haB

/-- Truncate each path in a packing to its last hit of `A` (so it meets `A` only at its start). -/
private lemma packing_minimal_A [DecidableEq V] {G : Digraph V} {A B : Finset V} {r : ℕ}
    (P : PathPacking G A B r) :
    ∃ P' : PathPacking G A B r,
      (∀ i : Fin r, ∀ a : Fin (P'.len i), P'.vert i a ∈ A → a.val = 0) ∧
      (∀ i : Fin r, ∀ a : Fin (P'.len i), ∃ b : Fin (P.len i), P'.vert i a = P.vert i b) := by
  have hmax : ∀ i : Fin r, ∃ (m : ℕ) (hm : m < P.len i), P.vert i ⟨m, hm⟩ ∈ A ∧
      ∀ j : Fin (P.len i), m < j.val → P.vert i j ∉ A := by
    intro i
    let S : Finset (Fin (P.len i)) := Finset.univ.filter fun j => P.vert i j ∈ A
    have hSne : S.Nonempty := ⟨⟨0, P.pos i⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, P.start_mem i⟩⟩
    obtain ⟨m0, hm0S, hm0max⟩ := Finset.exists_max_image S Fin.val hSne
    exact ⟨m0.val, m0.isLt, (Finset.mem_filter.mp hm0S).2, fun j hj hjA => by
      have := hm0max j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjA⟩); omega⟩
  choose m hm_lt hm_A hm_max using hmax
  refine ⟨⟨fun i => P.len i - m i, fun i => by have := hm_lt i; omega,
    fun i a => P.vert i ⟨m i + a.val, by have := a.isLt; have := hm_lt i; omega⟩,
    fun i a ha => by
      have hstep := P.isChain i ⟨m i + a.val, by have := hm_lt i; omega⟩ (by dsimp; have := hm_lt i; omega)
      have hfin : (⟨m i + a.val + 1, by have := hm_lt i; omega⟩ : Fin (P.len i)) =
          ⟨m i + (a.val + 1), by have := hm_lt i; omega⟩ := Fin.ext (by dsimp; omega)
      rwa [hfin] at hstep,
    fun i => by simpa using hm_A i,
    fun i => by
      have hfin : (⟨m i + (P.len i - m i - 1), by have := hm_lt i; omega⟩ : Fin (P.len i)) =
          ⟨P.len i - 1, Nat.sub_lt (P.pos i) Nat.one_pos⟩ := Fin.ext (by dsimp; have := hm_lt i; omega)
      rw [hfin]; exact P.end_mem i,
    fun i a b hab => by
      have := congrArg Fin.val (P.nodup_intra i hab); dsimp at this; exact Fin.ext (by omega),
    fun i j hne a b => P.disjoint_inter i j hne _ _⟩,
    fun i a haA => ?_, fun i a => ⟨⟨m i + a.val, by have := a.isLt; dsimp at this; have := hm_lt i; omega⟩, rfl⟩⟩
  by_contra hne
  exact hm_max i ⟨m i + a.val, by have := a.isLt; dsimp at this; have := hm_lt i; omega⟩ (by dsimp; omega) haA

/-- Directed vertex Menger's theorem: if every vertex cut meeting all `A`-to-`B` walks has size `≥ r`,
    then there exist `r` pairwise vertex-disjoint simple directed paths from `A` to `B`. -/
theorem directed_vertex_menger [Fintype V] [DecidableEq V] (G : Digraph V) (A B : Finset V) (r : ℕ)
    (hcut : ∀ Z : Finset V, (∀ a ∈ A, ∀ b ∈ B, ∀ w : G.Walk a b, ∃ z ∈ w.support, z ∈ Z) → r ≤ Z.card) :
    Nonempty (PathPacking G A B r) := by
  classical
  -- Strong induction on `G.edgeCount`!
  suffices hmain : ∀ (m : ℕ) (G : Digraph V) (A B : Finset V), G.edgeCount = m →
      (∀ Z : Finset V, (∀ a ∈ A, ∀ b ∈ B, ∀ w : G.Walk a b, ∃ z ∈ w.support, z ∈ Z) → r ≤ Z.card) →
      Nonempty (PathPacking G A B r) from hmain G.edgeCount G A B rfl hcut
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
      intro G A B hm hcut
      by_cases hm0 : m = 0
      · -- Base case `|E(G)| = 0`: `A ∩ B` is a cut, so `r ≤ (A ∩ B).card`!
        have hno_adj : ∀ u v : V, ¬ G.adj u v := by
          intro u v hadj
          have hpos : 0 < G.edgeCount := by
            unfold edgeCount
            exact Finset.card_pos.mpr ⟨(u, v), by simp [hadj]⟩
          omega
        have hAB_cut : ∀ a ∈ A, ∀ b ∈ B, ∀ w : G.Walk a b, ∃ z ∈ w.support, z ∈ A ∩ B := by
          intro a ha b hb w
          cases w with
          | nil => exact ⟨a, List.mem_cons_self .., Finset.mem_inter.mpr ⟨ha, hb⟩⟩
          | cons hadj _ => exact absurd hadj (hno_adj _ _)
        have hr_le : r ≤ (A ∩ B).card := hcut (A ∩ B) hAB_cut
        obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hr_le
        let eS : Fin r ≃ {v : V // v ∈ S} := (Fintype.equivFinOfCardEq (by simp [hScard])).symm
        refine ⟨⟨fun _ => 1, fun _ => le_rfl, fun i _ => (eS i).1,
          fun _ a ha => by have := a.isLt; omega,
          fun i => (Finset.mem_inter.mp (hSsub (eS i).2)).1,
          fun i => (Finset.mem_inter.mp (hSsub (eS i).2)).2,
          fun _ a b _ => Fin.ext (by have := a.isLt; have := b.isLt; omega),
          fun i j hne _ _ h => hne (eS.injective (Subtype.ext h))⟩⟩
      · -- Pick an arc `(x, y)` of `G`.
        have hpos : 0 < G.edgeCount := by omega
        obtain ⟨⟨x, y⟩, hxy⟩ := Finset.card_pos.mp hpos
        have hadj_xy : G.adj x y := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxy; exact hxy
        let G' := deleteArc G x y
        have hG'_lt : G'.edgeCount < m := by
          rw [← hm]
          unfold edgeCount
          refine Finset.card_lt_card ⟨fun p hp => ?_, fun hsub => ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, G', deleteArc] at hp ⊢
            exact hp.1
          · have hmem := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ (x, y), hadj_xy⟩)
            exact (Finset.mem_filter.mp hmem).2.2 ⟨rfl, rfl⟩
        have hlift : ∀ u v : V, G'.adj u v → G.adj u v := fun _ _ h => h.1
        by_cases hG'_cut : ∀ Z : Finset V,
            (∀ a ∈ A, ∀ b ∈ B, ∀ w : G'.Walk a b, ∃ z ∈ w.support, z ∈ Z) → r ≤ Z.card
        · obtain ⟨P'⟩ := ih G'.edgeCount hG'_lt G' A B rfl hG'_cut
          exact ⟨⟨P'.len, P'.pos, P'.vert, fun i a ha => hlift _ _ (P'.isChain i a ha),
            P'.start_mem, P'.end_mem, P'.nodup_intra, P'.disjoint_inter⟩⟩
        · -- There exists a cut `Z₀` of `G'` with `Z₀.card < r`!
          push Not at hG'_cut
          obtain ⟨Z0, hZ0_cut, hZ0_lt⟩ := hG'_cut
          -- `Z₁ = insert x Z0` and `Z₂ = insert y Z0` are `A`-to-`B` cuts in `G`.
          let Z1 := insert x Z0
          let Z2 := insert y Z0
          have hZ1_cut : ∀ a ∈ A, ∀ b ∈ B, ∀ w : G.Walk a b, ∃ z ∈ w.support, z ∈ Z1 := by
            intro a ha b hb w
            by_cases huses : ∃ (p₁ : G.Walk a x) (h : G.adj x y) (p₂ : G.Walk y b),
                p₁.append (.cons h p₂) = w
            · rcases huses with ⟨p₁, h, p₂, rfl⟩
              have hx_mem : x ∈ (p₁.append (.cons h p₂)).support := by
                have hsupp : ∀ {u₁ u₂ u₃ : V} (r₁ : G.Walk u₁ u₂) (r₂ : G.Walk u₂ u₃),
                    u₂ ∈ (r₁.append r₂).support := by
                  intro u₁ u₂ u₃ r₁ r₂
                  induction r₁ with
                  | nil => exact r₂.head_mem_support
                  | cons _ _ ihr => exact List.mem_cons_of_mem _ (ihr r₂)
                exact hsupp p₁ (.cons h p₂)
              exact ⟨x, hx_mem, Finset.mem_insert_self x Z0⟩
            · have hsupp_eq : ∀ {u₁ u₂ : V} (q : G.Walk u₁ u₂),
                  (∀ {c d : V} (r₁ : G.Walk u₁ c) (h : G.adj c d) (r₂ : G.Walk d u₂),
                    r₁.append (.cons h r₂) = q → ¬ (c = x ∧ d = y)) →
                  ∃ q' : G'.Walk u₁ u₂, q'.support = q.support := by
                intro u₁ u₂ q
                induction q with
                | nil => intro _; exact ⟨.nil, rfl⟩
                | cons hadj r ihr =>
                    intro hav
                    have hne := hav .nil hadj r rfl
                    obtain ⟨r', hr'⟩ := ihr fun r₁ h r₂ heq => hav (.cons hadj r₁) h r₂ (by simp [Walk.append, heq])
                    exact ⟨.cons ⟨hadj, hne⟩ r', by simp [Walk.support, hr']⟩
              obtain ⟨q', hq'⟩ := hsupp_eq w fun p₁ h p₂ heq ⟨hax, hby⟩ => by
                subst hax; subst hby; exact huses ⟨p₁, h, p₂, heq⟩
              obtain ⟨z, hz, hzZ0⟩ := hZ0_cut a ha b hb q'
              exact ⟨z, by rw [← hq']; exact hz, Finset.mem_insert_of_mem hzZ0⟩
          have hZ2_cut : ∀ a ∈ A, ∀ b ∈ B, ∀ w : G.Walk a b, ∃ z ∈ w.support, z ∈ Z2 := by
            intro a ha b hb w
            by_cases huses : ∃ (p₁ : G.Walk a x) (h : G.adj x y) (p₂ : G.Walk y b),
                p₁.append (.cons h p₂) = w
            · rcases huses with ⟨p₁, h, p₂, rfl⟩
              have hy_mem : y ∈ (p₁.append (.cons h p₂)).support := by
                have hsupp : ∀ {u₁ u₂ u₃ : V} (r₁ : G.Walk u₁ u₂) (r₂ : G.Walk u₂ u₃) (t : V),
                    t ∈ r₂.support → t ∈ (r₁.append r₂).support := by
                  intro u₁ u₂ u₃ r₁ r₂ t ht
                  induction r₁ with
                  | nil => exact ht
                  | cons _ _ ihr => exact List.mem_cons_of_mem _ (ihr r₂ ht)
                exact hsupp p₁ (.cons h p₂) y (List.mem_cons_of_mem _ p₂.head_mem_support)
              exact ⟨y, hy_mem, Finset.mem_insert_self y Z0⟩
            · have hsupp_eq : ∀ {u₁ u₂ : V} (q : G.Walk u₁ u₂),
                  (∀ {c d : V} (r₁ : G.Walk u₁ c) (h : G.adj c d) (r₂ : G.Walk d u₂),
                    r₁.append (.cons h r₂) = q → ¬ (c = x ∧ d = y)) →
                  ∃ q' : G'.Walk u₁ u₂, q'.support = q.support := by
                intro u₁ u₂ q
                induction q with
                | nil => intro _; exact ⟨.nil, rfl⟩
                | cons hadj r ihr =>
                    intro hav
                    have hne := hav .nil hadj r rfl
                    obtain ⟨r', hr'⟩ := ihr fun r₁ h r₂ heq => hav (.cons hadj r₁) h r₂ (by simp [Walk.append, heq])
                    exact ⟨.cons ⟨hadj, hne⟩ r', by simp [Walk.support, hr']⟩
              obtain ⟨q', hq'⟩ := hsupp_eq w fun p₁ h p₂ heq ⟨hax, hby⟩ => by
                subst hax; subst hby; exact huses ⟨p₁, h, p₂, heq⟩
              obtain ⟨z, hz, hzZ0⟩ := hZ0_cut a ha b hb q'
              exact ⟨z, by rw [← hq']; exact hz, Finset.mem_insert_of_mem hzZ0⟩
          have hZ1_ge : r ≤ Z1.card := hcut Z1 hZ1_cut
          have hZ2_ge : r ≤ Z2.card := hcut Z2 hZ2_cut
          have hx_not_Z0 : x ∉ Z0 := by
            intro hx; have : Z1 = Z0 := Finset.insert_eq_of_mem hx; rw [this] at hZ1_ge; omega
          have hy_not_Z0 : y ∉ Z0 := by
            intro hy; have : Z2 = Z0 := Finset.insert_eq_of_mem hy; rw [this] at hZ2_ge; omega
          have hZ1_card : Z1.card = r := by
            have := Finset.card_insert_of_notMem hx_not_Z0; dsimp [Z1] at hZ1_ge ⊢; omega
          have hZ2_card : Z2.card = r := by
            have := Finset.card_insert_of_notMem hy_not_Z0; dsimp [Z2] at hZ2_ge ⊢; omega
          -- Every `(A, Z₁)` cut in `G'` has size `≥ r`, and every `(Z₂, B)` cut in `G'` has size `≥ r`!
          have hAZ1_cut : ∀ W : Finset V,
              (∀ a ∈ A, ∀ z ∈ Z1, ∀ w : G'.Walk a z, ∃ t ∈ w.support, t ∈ W) → r ≤ W.card := by
            intro W hW
            refine hcut W fun a ha b hb w => ?_
            obtain ⟨z, p₁, p₂, hzZ1, happ, _, hnoa⟩ := walk_first_hit Z1 w (hZ1_cut a ha b hb w)
            have hsupp_eq : ∀ {u₁ u₂ : V} (q : G.Walk u₁ u₂),
                (∀ {c d : V} (r₁ : G.Walk u₁ c) (h : G.adj c d) (r₂ : G.Walk d u₂),
                  r₁.append (.cons h r₂) = q → c ∉ Z1) →
                ∃ q' : G'.Walk u₁ u₂, q'.support = q.support := by
              intro u₁ u₂ q
              induction q with
              | nil => intro _; exact ⟨.nil, rfl⟩
              | cons hadj r ihr =>
                  rename_i a₁ a₂ _
                  intro hav
                  have hne : ¬ (a₁ = x ∧ a₂ = y) := fun ⟨h1, _⟩ =>
                    hav .nil hadj r rfl (by rw [h1]; exact Finset.mem_insert_self x Z0)
                  obtain ⟨r', hr'⟩ := ihr fun r₁ h r₂ heq => hav (.cons hadj r₁) h r₂ (by simp [Walk.append, heq])
                  exact ⟨.cons ⟨hadj, hne⟩ r', by simp [Walk.support, hr']⟩
            obtain ⟨q', hq'⟩ := hsupp_eq p₁ hnoa
            obtain ⟨t, ht, htW⟩ := hW a ha z hzZ1 q'
            have ht_p1 : t ∈ p₁.support := by rw [← hq']; exact ht
            have ht_w : t ∈ w.support := by
              rw [← happ]
              have hsub : ∀ {u₁ u₂ u₃ : V} (r₁ : G.Walk u₁ u₂) (r₂ : G.Walk u₂ u₃),
                  t ∈ r₁.support → t ∈ (r₁.append r₂).support := by
                intro u₁ u₂ u₃ r₁ r₂ ht1
                induction r₁ with
                | nil => simp [Walk.support] at ht1; subst ht1; exact r₂.head_mem_support
                | cons _ _ ihr =>
                    rcases List.mem_cons.mp ht1 with rfl | ht'
                    · exact List.mem_cons_self ..
                    · exact List.mem_cons_of_mem _ (ihr r₂ ht')
              exact hsub p₁ p₂ ht_p1
            exact ⟨t, ht_w, htW⟩
          have hZ2B_cut : ∀ W : Finset V,
              (∀ z ∈ Z2, ∀ b ∈ B, ∀ w : G'.Walk z b, ∃ t ∈ w.support, t ∈ W) → r ≤ W.card := by
            intro W hW
            refine hcut W fun a ha b hb w => ?_
            obtain ⟨z, p₁, p₂, hzZ2, happ, _, hnob⟩ := walk_last_hit Z2 w (hZ2_cut a ha b hb w)
            have hsupp_eq : ∀ {u₁ u₂ : V} (q : G.Walk u₁ u₂),
                (∀ {c d : V} (r₁ : G.Walk u₁ c) (h : G.adj c d) (r₂ : G.Walk d u₂),
                  r₁.append (.cons h r₂) = q → d ∉ Z2) →
                ∃ q' : G'.Walk u₁ u₂, q'.support = q.support := by
              intro u₁ u₂ q
              induction q with
              | nil => intro _; exact ⟨.nil, rfl⟩
              | cons hadj r ihr =>
                  rename_i a₁ a₂ _
                  intro hav
                  have hne : ¬ (a₁ = x ∧ a₂ = y) := fun ⟨_, h2⟩ =>
                    hav .nil hadj r rfl (by rw [h2]; exact Finset.mem_insert_self y Z0)
                  obtain ⟨r', hr'⟩ := ihr fun r₁ h r₂ heq => hav (.cons hadj r₁) h r₂ (by simp [Walk.append, heq])
                  exact ⟨.cons ⟨hadj, hne⟩ r', by simp [Walk.support, hr']⟩
            obtain ⟨q', hq'⟩ := hsupp_eq p₂ hnob
            obtain ⟨t, ht, htW⟩ := hW z hzZ2 b hb q'
            have ht_p2 : t ∈ p₂.support := by rw [← hq']; exact ht
            have ht_w : t ∈ w.support := by
              rw [← happ]
              have hsub : ∀ {u₁ u₂ u₃ : V} (r₁ : G.Walk u₁ u₂) (r₂ : G.Walk u₂ u₃),
                  t ∈ r₂.support → t ∈ (r₁.append r₂).support := by
                intro u₁ u₂ u₃ r₁ r₂ ht2
                induction r₁ with
                | nil => exact ht2
                | cons _ _ ihr => exact List.mem_cons_of_mem _ (ihr r₂ ht2)
              exact hsub p₁ p₂ ht_p2
            exact ⟨t, ht_w, htW⟩
          -- Apply IH twice on `G'` and minimize ends on `Z₁` / starts on `Z₂`!
          obtain ⟨Praw⟩ := ih G'.edgeCount hG'_lt G' A Z1 rfl hAZ1_cut
          obtain ⟨Qraw⟩ := ih G'.edgeCount hG'_lt G' Z2 B rfl hZ2B_cut
          obtain ⟨P, hP_min, _⟩ := packing_minimal_B Praw
          obtain ⟨Q, hQ_min, _⟩ := packing_minimal_A Qraw
          -- End vertices of `P` form a bijection `Fin r ≃ Z₁`; start vertices of `Q` form a bijection `Fin r ≃ Z₂`.
          let endP : Fin r → {z : V // z ∈ Z1} := fun i => ⟨P.vert i ⟨P.len i - 1, Nat.sub_lt (P.pos i) Nat.one_pos⟩, P.end_mem i⟩
          let startQ : Fin r → {z : V // z ∈ Z2} := fun j => ⟨Q.vert j ⟨0, Q.pos j⟩, Q.start_mem j⟩
          have hendP_inj : Function.Injective endP := fun i j h => by
            by_contra hne; exact P.disjoint_inter i j hne _ _ (congrArg Subtype.val h)
          have hstartQ_inj : Function.Injective startQ := fun i j h => by
            by_contra hne; exact Q.disjoint_inter i j hne _ _ (congrArg Subtype.val h)
          have hendP_bij : Function.Bijective endP :=
            (Fintype.bijective_iff_injective_and_card endP).mpr ⟨hendP_inj, by simp [hZ1_card]⟩
          have hstartQ_bij : Function.Bijective startQ :=
            (Fintype.bijective_iff_injective_and_card startQ).mpr ⟨hstartQ_inj, by simp [hZ2_card]⟩
          -- Match each `i : Fin r` of `P` to its partner `matchQ i : Fin r` of `Q`:
          -- if `endP i = x`, partner has `startQ = y`; if `endP i = z ∈ Z₀`, partner has `startQ = z`!
          let partnerVert : {z : V // z ∈ Z1} → {z : V // z ∈ Z2} := fun z =>
            if hz : z.1 = x then ⟨y, Finset.mem_insert_self y Z0⟩
            else ⟨z.1, Finset.mem_insert_of_mem (by
              rcases Finset.mem_insert.mp z.2 with h | h
              · exact absurd h hz
              · exact h)⟩
          have hpartner_inj : Function.Injective partnerVert := by
            intro a b hab
            dsimp [partnerVert] at hab
            split_ifs at hab with ha hb
            · exact Subtype.ext (ha.trans hb.symm)
            · have hy_eq : y = b.1 := congrArg Subtype.val hab
              have hbZ0 : b.1 ∈ Z0 := (Finset.mem_insert.mp b.2).resolve_left hb
              exact absurd (by rw [hy_eq]; exact hbZ0) hy_not_Z0
            · have ha_eq : a.1 = y := congrArg Subtype.val hab
              have haZ0 : a.1 ∈ Z0 := (Finset.mem_insert.mp a.2).resolve_left ha
              exact absurd (by rw [← ha_eq]; exact haZ0) hy_not_Z0
            · exact Subtype.ext (by simpa using congrArg Subtype.val hab)
          let eQ := Equiv.ofBijective startQ hstartQ_bij
          let matchQ : Fin r → Fin r := fun i => eQ.symm (partnerVert (endP i))
          have hmatchQ_inj : Function.Injective matchQ :=
            eQ.symm.injective.comp (hpartner_inj.comp hendP_inj)
          have hmatchQ_start : ∀ i : Fin r,
              ((endP i).1 = x ∧ Q.vert (matchQ i) ⟨0, Q.pos _⟩ = y) ∨
              ((endP i).1 ∈ Z0 ∧ Q.vert (matchQ i) ⟨0, Q.pos _⟩ = (endP i).1) := by
            intro i
            have hst : startQ (matchQ i) = partnerVert (endP i) := eQ.apply_symm_apply _
            have hval := congrArg Subtype.val hst
            dsimp [startQ, partnerVert] at hval
            split_ifs at hval with hx
            · exact Or.inl ⟨hx, hval⟩
            · exact Or.inr ⟨(Finset.mem_insert.mp (endP i).2).resolve_left hx, hval⟩
          -- CRITICAL DISJOINTNESS: if `P.vert i a = Q.vert j b`, then that vertex MUST lie in `Z0`
          -- (and hence `a` is the last index of `P_i`, `b = 0`, and `j = matchQ i`!).
          have hPQ_meet : ∀ (i j : Fin r) (a : Fin (P.len i)) (b : Fin (Q.len j)),
              P.vert i a = Q.vert j b →
              P.vert i a ∈ Z0 ∧ a.val + 1 = P.len i ∧ b.val = 0 ∧ j = matchQ i := by
            intro i j a b heq
            have hmemZ0 : P.vert i a ∈ Z0 := by
              by_contra hnotZ0
              -- Build a walk in `G'` from `A` to `B` via `P_i[0..a]` and `Q_j[b..end]` avoiding `Z0`!
              let w1 : G'.Walk (P.vert i ⟨0, P.pos i⟩) (P.vert i a) :=
                (P.isChain i).walk ⟨0, P.pos i⟩ a (Nat.zero_le _)
              let w2 : G'.Walk (P.vert i a) (Q.vert j ⟨Q.len j - 1, Nat.sub_lt (Q.pos j) Nat.one_pos⟩) :=
                Walk.castStart heq.symm ((Q.isChain j).walk b ⟨Q.len j - 1, Nat.sub_lt (Q.pos j) Nat.one_pos⟩ (by dsimp; have := b.isLt; omega))
              let w : G'.Walk _ _ := w1.append w2
              obtain ⟨z, hz, hzZ0⟩ := hZ0_cut _ (P.start_mem i) _ (Q.end_mem j) w
              have happ_mem : ∀ {u₁ u₂ u₃ : V} (r₁ : G'.Walk u₁ u₂) (r₂ : G'.Walk u₂ u₃),
                  z ∈ (r₁.append r₂).support → z ∈ r₁.support ∨ z ∈ r₂.support := by
                intro u₁ u₂ u₃ r₁ r₂ hzr
                induction r₁ with
                | nil => exact Or.inr hzr
                | cons _ _ ihr =>
                    rcases List.mem_cons.mp hzr with rfl | hzr'
                    · exact Or.inl (List.mem_cons_self ..)
                    · rcases ihr r₂ hzr' with h1 | h2
                      · exact Or.inl (List.mem_cons_of_mem _ h1)
                      · exact Or.inr h2
              rcases happ_mem w1 w2 hz with hz1 | hz2
              · obtain ⟨c, _, hca, rfl⟩ := (P.isChain i).mem_support_walk ⟨0, P.pos i⟩ a (Nat.zero_le _) z hz1
                have hc_last := hP_min i c (Finset.mem_insert_of_mem hzZ0)
                have hca_eq : c = a := Fin.ext (by have := a.isLt; omega)
                subst hca_eq; exact hnotZ0 hzZ0
              · have hz2' : z ∈ ((Q.isChain j).walk b ⟨Q.len j - 1, Nat.sub_lt (Q.pos j) Nat.one_pos⟩ (by dsimp; have := b.isLt; omega)).support := by
                  dsimp [w2] at hz2; rwa [Walk.support_castStart] at hz2
                obtain ⟨c, hbc, _, rfl⟩ := (Q.isChain j).mem_support_walk b ⟨Q.len j - 1, Nat.sub_lt (Q.pos j) Nat.one_pos⟩ (by dsimp; have := b.isLt; omega) z hz2'
                have hc0 := hQ_min j c (Finset.mem_insert_of_mem hzZ0)
                have hcb_eq : c = b := Fin.ext (by omega)
                subst hcb_eq; exact hnotZ0 (by rw [heq]; exact hzZ0)
            have ha_last := hP_min i a (Finset.mem_insert_of_mem hmemZ0)
            have hb_zero := hQ_min j b (by rw [← heq]; exact Finset.mem_insert_of_mem hmemZ0)
            have ha_eq : a = ⟨P.len i - 1, Nat.sub_lt (P.pos i) Nat.one_pos⟩ := Fin.ext (by dsimp; omega)
            have hb_eq : b = ⟨0, Q.pos j⟩ := Fin.ext hb_zero
            subst ha_eq; subst hb_eq
            have hj_eq : j = matchQ i := by
              rcases hmatchQ_start i with ⟨hx, _⟩ | ⟨_, hst⟩
              · exact absurd (by rw [← hx]; exact hmemZ0) hx_not_Z0
              · exact hstartQ_inj (Subtype.ext (heq.symm.trans hst.symm))
            exact ⟨hmemZ0, ha_last, rfl, hj_eq⟩
          -- Assemble the `r` glued paths in `G`!
          -- If `(endP i).1 = x`: the glued path has `P.len i + Q.len (matchQ i)` vertices, joining `P_i` to `Q_{matchQ i}` via arc `(x, y)`.
          -- If `(endP i).1 ∈ Z0`: it has `P.len i + Q.len (matchQ i) - 1` vertices, overlapping at the shared vertex `z ∈ Z0`.
          let gluedLen : Fin r → ℕ := fun i =>
            if (endP i).1 = x then P.len i + Q.len (matchQ i)
            else P.len i + Q.len (matchQ i) - 1
          have hglued_pos : ∀ i : Fin r, 1 ≤ gluedLen i := fun i => by
            dsimp [gluedLen]; have := P.pos i; have := Q.pos (matchQ i); split_ifs <;> omega
          let gluedVert : ∀ i : Fin r, Fin (gluedLen i) → V := fun i a =>
            if h : a.val < P.len i then P.vert i ⟨a.val, h⟩
            else if hx : (endP i).1 = x then
              Q.vert (matchQ i) ⟨a.val - P.len i, by
                have ha := a.isLt; dsimp [gluedLen] at ha; simp only [hx, ↓reduceIte] at ha; omega⟩
            else
              Q.vert (matchQ i) ⟨a.val - (P.len i - 1), by
                have ha := a.isLt; dsimp [gluedLen] at ha; simp only [hx, ↓reduceIte] at ha; have := P.pos i; omega⟩
          refine ⟨⟨gluedLen, hglued_pos, gluedVert, ?_, ?_, ?_, ?_, ?_⟩⟩
          · -- `isChain` in `G`
            intro i a ha
            dsimp only [gluedVert]
            by_cases h1 : a.val + 1 < P.len i
            · have h0 : a.val < P.len i := by omega
              simp only [h0, h1, ↓reduceDIte]
              exact hlift _ _ (P.isChain i ⟨a.val, h0⟩ h1)
            · by_cases h0 : a.val < P.len i
              · -- Transition step from `P_i`'s end (`a.val = P.len i - 1`) into `Q_{matchQ i}`!
                have ha_last : a.val = P.len i - 1 := by omega
                simp only [h0, h1, ↓reduceDIte]
                rcases hmatchQ_start i with ⟨hx, hQy⟩ | ⟨hzZ0, hQz⟩
                · simp only [hx, ↓reduceDIte]
                  have hP_end : P.vert i ⟨a.val, h0⟩ = x := by
                    have hfin : (⟨a.val, h0⟩ : Fin (P.len i)) = ⟨P.len i - 1, Nat.sub_lt (P.pos i) Nat.one_pos⟩ :=
                      Fin.ext ha_last
                    rw [hfin]; exact hx
                  have hQ_0 : Q.vert (matchQ i) ⟨a.val + 1 - P.len i, by
                      have ha' := ha; dsimp [gluedLen] at ha'; simp only [hx, ↓reduceIte] at ha'; omega⟩ = y := by
                    have hfin : (⟨a.val + 1 - P.len i, by
                        have ha' := ha; dsimp [gluedLen] at ha'; simp only [hx, ↓reduceIte] at ha'; omega⟩ : Fin (Q.len (matchQ i))) =
                        ⟨0, Q.pos _⟩ := Fin.ext (by dsimp; omega)
                    rw [hfin]; exact hQy
                  rw [hP_end, hQ_0]; exact hadj_xy
                · have hne_x : (endP i).1 ≠ x := fun h => hx_not_Z0 (by rw [← h]; exact hzZ0)
                  simp only [hne_x, ↓reduceDIte]
                  have hP_eq : P.vert i ⟨a.val, h0⟩ = Q.vert (matchQ i) ⟨0, Q.pos _⟩ := by
                    have hfin : (⟨a.val, h0⟩ : Fin (P.len i)) = ⟨P.len i - 1, Nat.sub_lt (P.pos i) Nat.one_pos⟩ :=
                      Fin.ext ha_last
                    rw [hfin]; exact hQz.symm
                  rw [hP_eq]
                  have hstep := Q.isChain (matchQ i) ⟨0, Q.pos _⟩ (by
                    dsimp; have ha' := ha; dsimp [gluedLen] at ha'; simp only [hne_x, ↓reduceIte] at ha'; have := P.pos i; omega)
                  have hfin : (⟨0 + 1, by
                      have ha' := ha; dsimp [gluedLen] at ha'; simp only [hne_x, ↓reduceIte] at ha'; have := P.pos i; omega⟩ : Fin (Q.len (matchQ i))) =
                      ⟨a.val + 1 - (P.len i - 1), by
                        have ha' := ha; dsimp [gluedLen] at ha'; simp only [hne_x, ↓reduceIte] at ha'; have := P.pos i; omega⟩ :=
                    Fin.ext (by dsimp; omega)
                  rw [← hfin]; exact hlift _ _ hstep
              · -- Inside `Q_{matchQ i}`!
                simp only [h0, h1, ↓reduceDIte]
                by_cases hx : (endP i).1 = x
                · simp only [hx, ↓reduceDIte]
                  have ha_lt := a.isLt; dsimp [gluedLen] at ha_lt; simp only [hx, ↓reduceIte] at ha_lt
                  have ha1_lt := ha; dsimp [gluedLen] at ha1_lt; simp only [hx, ↓reduceIte] at ha1_lt
                  have hstep := Q.isChain (matchQ i) ⟨a.val - P.len i, by omega⟩ (by dsimp; omega)
                  have hfin : (⟨a.val - P.len i + 1, by omega⟩ : Fin (Q.len (matchQ i))) =
                      ⟨a.val + 1 - P.len i, by omega⟩ := Fin.ext (by dsimp; omega)
                  rw [← hfin]; exact hlift _ _ hstep
                · simp only [hx, ↓reduceDIte]
                  have ha_lt := a.isLt; dsimp [gluedLen] at ha_lt; simp only [hx, ↓reduceIte] at ha_lt
                  have ha1_lt := ha; dsimp [gluedLen] at ha1_lt; simp only [hx, ↓reduceIte] at ha1_lt
                  have hstep := Q.isChain (matchQ i) ⟨a.val - (P.len i - 1), by have := P.pos i; omega⟩ (by dsimp; have := P.pos i; omega)
                  have hfin : (⟨a.val - (P.len i - 1) + 1, by have := P.pos i; omega⟩ : Fin (Q.len (matchQ i))) =
                      ⟨a.val + 1 - (P.len i - 1), by have := P.pos i; omega⟩ := Fin.ext (by dsimp; omega)
                  rw [← hfin]; exact hlift _ _ hstep
          · -- `start_mem`
            intro i; dsimp only [gluedVert]
            have h0 : 0 < P.len i := P.pos i
            simp only [h0, ↓reduceDIte]
            exact P.start_mem i
          · -- `end_mem`
            intro i; dsimp only [gluedVert]
            by_cases hlt : gluedLen i - 1 < P.len i
            · simp only [hlt, ↓reduceDIte]
              -- Only possible when `(endP i).1 ≠ x` and `Q.len (matchQ i) = 1`!
              have hne_x : (endP i).1 ≠ x := by
                intro hx; dsimp [gluedLen] at hlt; simp only [hx, ↓reduceIte] at hlt; have := Q.pos (matchQ i); omega
              have hQ1 : Q.len (matchQ i) = 1 := by
                dsimp [gluedLen] at hlt; simp only [hne_x, ↓reduceIte] at hlt; have := Q.pos (matchQ i); omega
              have hlast : gluedLen i - 1 = P.len i - 1 := by
                dsimp [gluedLen]; simp only [hne_x, ↓reduceIte]; omega
              have hP_end : P.vert i ⟨gluedLen i - 1, hlt⟩ = Q.vert (matchQ i) ⟨0, Q.pos _⟩ := by
                have hfin : (⟨gluedLen i - 1, hlt⟩ : Fin (P.len i)) = ⟨P.len i - 1, Nat.sub_lt (P.pos i) Nat.one_pos⟩ :=
                  Fin.ext hlast
                rw [hfin]
                rcases hmatchQ_start i with ⟨hx, _⟩ | ⟨_, hQz⟩
                · exact absurd hx hne_x
                · exact hQz.symm
              rw [hP_end]
              have hfinQ : (⟨0, Q.pos (matchQ i)⟩ : Fin (Q.len (matchQ i))) =
                  ⟨Q.len (matchQ i) - 1, Nat.sub_lt (Q.pos _) Nat.one_pos⟩ := Fin.ext (by dsimp; omega)
              rw [hfinQ]; exact Q.end_mem (matchQ i)
            · simp only [hlt, ↓reduceDIte]
              by_cases hx : (endP i).1 = x
              · simp only [hx, ↓reduceDIte]
                have hfin : (⟨gluedLen i - 1 - P.len i, by
                    have hgl : gluedLen i = P.len i + Q.len (matchQ i) := by dsimp [gluedLen]; simp only [hx, ↓reduceIte]
                    have := Q.pos (matchQ i); omega⟩ : Fin (Q.len (matchQ i))) =
                    ⟨Q.len (matchQ i) - 1, Nat.sub_lt (Q.pos _) Nat.one_pos⟩ :=
                  Fin.ext (by dsimp [gluedLen]; simp only [hx, ↓reduceIte]; omega)
                rw [hfin]; exact Q.end_mem (matchQ i)
              · simp only [hx, ↓reduceDIte]
                have hfin : (⟨gluedLen i - 1 - (P.len i - 1), by
                    have hgl : gluedLen i = P.len i + Q.len (matchQ i) - 1 := by dsimp [gluedLen]; simp only [hx, ↓reduceIte]
                    have := P.pos i; have := Q.pos (matchQ i); omega⟩ : Fin (Q.len (matchQ i))) =
                    ⟨Q.len (matchQ i) - 1, Nat.sub_lt (Q.pos _) Nat.one_pos⟩ :=
                  Fin.ext (by dsimp [gluedLen]; simp only [hx, ↓reduceIte]; have := P.pos i; have := Q.pos (matchQ i); omega)
                rw [hfin]; exact Q.end_mem (matchQ i)
          · -- `nodup_intra`
            intro i a b hab
            dsimp only [gluedVert] at hab
            by_cases ha : a.val < P.len i <;> by_cases hb : b.val < P.len i
            · simp only [ha, hb, ↓reduceDIte] at hab
              have := congrArg Fin.val (P.nodup_intra i hab); dsimp at this; exact Fin.ext this
            · simp only [ha, hb, ↓reduceDIte] at hab
              exfalso
              by_cases hx : (endP i).1 = x
              · simp only [hx, ↓reduceDIte] at hab
                obtain ⟨hZ0, _, _, _⟩ := hPQ_meet i (matchQ i) ⟨a.val, ha⟩ _ hab
                have hfin : (⟨a.val, ha⟩ : Fin (P.len i)) = ⟨P.len i - 1, Nat.sub_lt (P.pos i) Nat.one_pos⟩ := by
                  have hlast := hP_min i ⟨a.val, ha⟩ (Finset.mem_insert_of_mem hZ0); dsimp at hlast; exact Fin.ext (by dsimp; omega)
                rw [hfin] at hZ0; exact hx_not_Z0 (by rw [← hx]; exact hZ0)
              · simp only [hx, ↓reduceDIte] at hab
                obtain ⟨_, _, hb0, _⟩ := hPQ_meet i (matchQ i) ⟨a.val, ha⟩ _ hab
                dsimp at hb0; have := P.pos i; omega
            · simp only [ha, hb, ↓reduceDIte] at hab
              exfalso
              by_cases hx : (endP i).1 = x
              · simp only [hx, ↓reduceDIte] at hab
                obtain ⟨hZ0, _, _, _⟩ := hPQ_meet i (matchQ i) ⟨b.val, hb⟩ _ hab.symm
                have hfin : (⟨b.val, hb⟩ : Fin (P.len i)) = ⟨P.len i - 1, Nat.sub_lt (P.pos i) Nat.one_pos⟩ := by
                  have hlast := hP_min i ⟨b.val, hb⟩ (Finset.mem_insert_of_mem hZ0); dsimp at hlast; exact Fin.ext (by dsimp; omega)
                rw [hfin] at hZ0; exact hx_not_Z0 (by rw [← hx]; exact hZ0)
              · simp only [hx, ↓reduceDIte] at hab
                obtain ⟨_, _, hb0, _⟩ := hPQ_meet i (matchQ i) ⟨b.val, hb⟩ _ hab.symm
                dsimp at hb0; have := P.pos i; omega
            · simp only [ha, hb, ↓reduceDIte] at hab
              by_cases hx : (endP i).1 = x
              · simp only [hx, ↓reduceDIte] at hab
                have := congrArg Fin.val (Q.nodup_intra (matchQ i) hab); dsimp at this; exact Fin.ext (by omega)
              · simp only [hx, ↓reduceDIte] at hab
                have := congrArg Fin.val (Q.nodup_intra (matchQ i) hab); dsimp at this; exact Fin.ext (by omega)
          · -- `disjoint_inter`
            intro i j hne a b hab
            dsimp only [gluedVert] at hab
            by_cases ha : a.val < P.len i <;> by_cases hb : b.val < P.len j
            · simp only [ha, hb, ↓reduceDIte] at hab
              exact P.disjoint_inter i j hne _ _ hab
            · simp only [ha, hb, ↓reduceDIte] at hab
              by_cases hxj : (endP j).1 = x
              · simp only [hxj, ↓reduceDIte] at hab
                obtain ⟨_, _, _, hj⟩ := hPQ_meet i (matchQ j) ⟨a.val, ha⟩ _ hab
                exact hne (hmatchQ_inj hj.symm)
              · simp only [hxj, ↓reduceDIte] at hab
                obtain ⟨_, _, _, hj⟩ := hPQ_meet i (matchQ j) ⟨a.val, ha⟩ _ hab
                exact hne (hmatchQ_inj hj.symm)
            · simp only [ha, hb, ↓reduceDIte] at hab
              by_cases hxi : (endP i).1 = x
              · simp only [hxi, ↓reduceDIte] at hab
                obtain ⟨_, _, _, hi⟩ := hPQ_meet j (matchQ i) ⟨b.val, hb⟩ _ hab.symm
                exact hne (hmatchQ_inj hi)
              · simp only [hxi, ↓reduceDIte] at hab
                obtain ⟨_, _, _, hi⟩ := hPQ_meet j (matchQ i) ⟨b.val, hb⟩ _ hab.symm
                exact hne (hmatchQ_inj hi)
            · simp only [ha, hb, ↓reduceDIte] at hab
              by_cases hxi : (endP i).1 = x <;> by_cases hxj : (endP j).1 = x
              · simp only [hxi, hxj, ↓reduceDIte] at hab
                exact Q.disjoint_inter (matchQ i) (matchQ j) (fun h => hne (hmatchQ_inj h)) _ _ hab
              · simp only [hxi, hxj, ↓reduceDIte] at hab
                exact Q.disjoint_inter (matchQ i) (matchQ j) (fun h => hne (hmatchQ_inj h)) _ _ hab
              · simp only [hxi, hxj, ↓reduceDIte] at hab
                exact Q.disjoint_inter (matchQ i) (matchQ j) (fun h => hne (hmatchQ_inj h)) _ _ hab
              · simp only [hxi, hxj, ↓reduceDIte] at hab
                exact Q.disjoint_inter (matchQ i) (matchQ j) (fun h => hne (hmatchQ_inj h)) _ _ hab

/-! ### Step 4.1: Minimum-Total-Length Packing `P₁, ..., P_r` Absorbing All Clean Chains -/

/-- Packed minimum-total-length `A`-to-`B` paths `P₁, ..., P_r` together with all properties
    used in Section 4 and Section 5. -/
structure MinPathPacking [Fintype V] (G : Digraph V) (k : ℕ) (D : CleanEndpointData G k) where
  packing : PathPacking G D.A D.B (Fintype.card V / k)
  min_total : ∀ P' : PathPacking G D.A D.B (Fintype.card V / k),
    (∑ i : Fin (Fintype.card V / k), packing.len i) ≤ ∑ i : Fin (Fintype.card V / k), P'.len i
  len_ge_k : ∀ i : Fin (Fintype.card V / k), k ≤ packing.len i
  clean_absorbed : ∀ idx : Fin D.p, ∃ i : Fin (Fintype.card V / k),
    ∃ hlen : packing.len i = k, ∀ j : Fin k, packing.vert i ⟨j.val, by omega⟩ = D.Q idx j

/-- Step 4.1 + Observation 4.1: For `k ≥ 2` and a source- and sink-free `k`-geodetic `G` with `CleanEndpointData G k`,
    prove every `A`-to-`B` vertex cut has size `≥ r`, invoke Menger's theorem, pick a minimum-total-length packing,
    and verify that every clean chain `Q_idx` is one of the paths `P_1, ..., P_r`. -/
theorem exists_min_path_packing [Fintype V] [DecidableEq V] {G : Digraph V} {k : ℕ}
    (hk : 2 ≤ k) (hgeo : G.IsKGeodetic k) (hdeg : G.NoSourceNoSink)
    (D : CleanEndpointData G k) :
    Nonempty (MinPathPacking G k D) := by
  classical
  let r := Fintype.card V / k
  -- Step 4.1: Every `A`-to-`B` vertex cut `Z` satisfies `r ≤ Z.card`!
  have hcut : ∀ Z : Finset V, (∀ a ∈ D.A, ∀ b ∈ D.B, ∀ w : G.Walk a b, ∃ z ∈ w.support, z ∈ Z) →
      r ≤ Z.card := by
    intro Z hZ
    -- Build one forward chain `F_a` of order `k` from each `a ∈ A` and one backward chain `B_b`
    -- of order `k` ending at each `b ∈ B`.
    choose nextV hnextV using hdeg.1
    choose prevV hprevV using hdeg.2
    let fChain : V → Fin k → V := fun a j => (nextV^[j.val]) a
    let bChain : V → Fin k → V := fun b j => (prevV^[k - 1 - j.val]) b
    have hf_chain : ∀ a : V, IsChain G k (fChain a) := fun a j hj => by
      change G.adj ((nextV^[j.val]) a) ((nextV^[j.val + 1]) a)
      rw [Function.iterate_succ_apply']; exact hnextV _
    have hb_chain : ∀ b : V, IsChain G k (bChain b) := fun b j hj => by
      dsimp [bChain]
      have hsub : k - 1 - j.val = (k - 1 - (j.val + 1)) + 1 := by omega
      rw [hsub, Function.iterate_succ_apply']
      exact hprevV _
    have hf_zero : ∀ a : V, fChain a ⟨0, by omega⟩ = a := fun _ => rfl
    have hb_end : ∀ b : V, bChain b ⟨k - 1, by omega⟩ = b := fun b => by simp [bChain]
    -- By (P1) and `IsKGeodetic`, all `(a, j) ∈ A × Fin k` map injectively under `fChain`!
    have hf_inj : ∀ a₁ ∈ D.A, ∀ a₂ ∈ D.A, ∀ j₁ j₂ : Fin k, fChain a₁ j₁ = fChain a₂ j₂ →
        a₁ = a₂ ∧ j₁ = j₂ := by
      intro a₁ ha₁ a₂ ha₂ j₁ j₂ heq
      have h1 : ∃ w : G.Walk a₁ (fChain a₁ j₁), w.length ≤ k - 1 :=
        ⟨Walk.castStart (hf_zero a₁) ((hf_chain a₁).walk ⟨0, by omega⟩ j₁ (Nat.zero_le _)),
          by rw [Walk.length_castStart, IsChain.walk_length]; have := j₁.isLt; dsimp; omega⟩
      have h2 : ∃ w : G.Walk a₂ (fChain a₁ j₁), w.length ≤ k - 1 :=
        ⟨Walk.castStart (hf_zero a₂) (Walk.castEnd heq.symm ((hf_chain a₂).walk ⟨0, by omega⟩ j₂ (Nat.zero_le _))),
          by rw [Walk.length_castStart, Walk.length_castEnd, IsChain.walk_length]; have := j₂.isLt; dsimp; omega⟩
      have ha_eq := D.hP1 a₁ ha₁ a₂ ha₂ _ h1 h2
      subst ha_eq
      exact ⟨rfl, (hf_chain a₁).injective hgeo (by omega) heq⟩
    have hb_inj : ∀ b₁ ∈ D.B, ∀ b₂ ∈ D.B, ∀ j₁ j₂ : Fin k, bChain b₁ j₁ = bChain b₂ j₂ →
        b₁ = b₂ ∧ j₁ = j₂ := by
      intro b₁ hb₁ b₂ hb₂ j₁ j₂ heq
      have h1 : ∃ w : G.Walk (bChain b₁ j₁) b₁, w.length ≤ k - 1 :=
        ⟨Walk.castEnd (hb_end b₁) ((hb_chain b₁).walk j₁ ⟨k - 1, by omega⟩ (by have := j₁.isLt; dsimp; omega)),
          by rw [Walk.length_castEnd, IsChain.walk_length]; dsimp; omega⟩
      have h2 : ∃ w : G.Walk (bChain b₁ j₁) b₂, w.length ≤ k - 1 :=
        ⟨Walk.castStart heq.symm (Walk.castEnd (hb_end b₂)
            ((hb_chain b₂).walk j₂ ⟨k - 1, by omega⟩ (by have := j₂.isLt; dsimp; omega))),
          by rw [Walk.length_castStart, Walk.length_castEnd, IsChain.walk_length]; dsimp; omega⟩
      have hb_eq := D.hP2 b₁ hb₁ b₂ hb₂ _ h1 h2
      subst hb_eq
      exact ⟨rfl, (hb_chain b₁).injective hgeo (by omega) heq⟩
    -- Define retained forward vertices `Rf` (strictly before first hit of `Z` on `fChain a`)
    -- and retained backward vertices `Rb` (strictly after last hit of `Z` on `bChain b`).
    let fHit : V → Prop := fun a => ∃ j : Fin k, fChain a j ∈ Z
    let bHit : V → Prop := fun b => ∃ j : Fin k, bChain b j ∈ Z
    let fCutPos : V → ℕ := fun a =>
      if h : ∃ j : ℕ, ∃ hj : j < k, fChain a ⟨j, hj⟩ ∈ Z then Nat.find h else k
    let bCutPos : V → ℕ := fun b =>
      if h : ∃ j : Fin k, bChain b j ∈ Z then
        ((Finset.univ.filter fun j : Fin k => bChain b j ∈ Z).max'
          (by rcases h with ⟨j, hj⟩; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩)).val + 1
      else 0
    have hbCutPos_le : ∀ b : V, bCutPos b ≤ k := fun b => by
      dsimp [bCutPos]; split_ifs with h
      · rcases h with ⟨j0, hj0⟩
        have hne : (Finset.univ.filter fun j : Fin k => bChain b j ∈ Z).Nonempty :=
          ⟨j0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0⟩⟩
        have := ((Finset.univ.filter fun j : Fin k => bChain b j ∈ Z).max' hne).isLt
        omega
      · exact Nat.zero_le k
    let Rf : Finset V := D.A.biUnion fun a =>
      ((Finset.univ : Finset (Fin k)).filter fun j => j.val < fCutPos a).image (fChain a)
    let Rb : Finset V := D.B.biUnion fun b =>
      ((Finset.univ : Finset (Fin k)).filter fun j => bCutPos b ≤ j.val).image (bChain b)
    -- `Rf`, `Rb`, and `Z` are pairwise disjoint!
    have hRf_disj_Z : Disjoint Rf Z := by
      rw [Finset.disjoint_left]; intro v hvRf hvZ
      obtain ⟨a, _, hvF⟩ := Finset.mem_biUnion.mp hvRf
      obtain ⟨j, hjf, rfl⟩ := Finset.mem_image.mp hvF
      have hjlt : j.val < fCutPos a := (Finset.mem_filter.mp hjf).2
      have hex : ∃ m : ℕ, ∃ hm : m < k, fChain a ⟨m, hm⟩ ∈ Z := ⟨j.val, j.isLt, hvZ⟩
      have hpos : fCutPos a = Nat.find hex := by dsimp [fCutPos]; simp only [hex, ↓reduceDIte]
      rw [hpos] at hjlt
      exact Nat.find_min hex hjlt ⟨j.isLt, hvZ⟩
    have hRb_disj_Z : Disjoint Rb Z := by
      rw [Finset.disjoint_left]; intro v hvRb hvZ
      obtain ⟨b, _, hvB⟩ := Finset.mem_biUnion.mp hvRb
      obtain ⟨j, hjb, rfl⟩ := Finset.mem_image.mp hvB
      have hjge : bCutPos b ≤ j.val := (Finset.mem_filter.mp hjb).2
      have hex : ∃ m : Fin k, bChain b m ∈ Z := ⟨j, hvZ⟩
      have hne : (Finset.univ.filter fun m : Fin k => bChain b m ∈ Z).Nonempty :=
        ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvZ⟩⟩
      have hpos : bCutPos b = ((Finset.univ.filter fun m : Fin k => bChain b m ∈ Z).max' hne).val + 1 := by
        dsimp [bCutPos]; simp only [hex, ↓reduceDIte]
      rw [hpos] at hjge
      have hle := Finset.le_max' (Finset.univ.filter fun m : Fin k => bChain b m ∈ Z) j
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvZ⟩)
      have hle_v : j.val ≤ ((Finset.univ.filter fun m : Fin k => bChain b m ∈ Z).max' hne).val := hle
      omega
    have hRf_disj_Rb : Disjoint Rf Rb := by
      rw [Finset.disjoint_left]; intro v hvRf hvRb
      obtain ⟨a, haA, hvF⟩ := Finset.mem_biUnion.mp hvRf
      obtain ⟨i, hif, rfl⟩ := Finset.mem_image.mp hvF
      obtain ⟨b, hbB, hvB⟩ := Finset.mem_biUnion.mp hvRb
      obtain ⟨j, hjb, heq⟩ := Finset.mem_image.mp hvB
      -- Build an `A`-to-`B` walk `fChain a[0..i] ++ bChain b[j..k-1]` completely avoiding `Z`!
      let w1 : G.Walk a (fChain a i) := Walk.castStart (hf_zero a) ((hf_chain a).walk ⟨0, by omega⟩ i (Nat.zero_le _))
      let w2 : G.Walk (fChain a i) b :=
        Walk.castStart heq (Walk.castEnd (hb_end b) ((hb_chain b).walk j ⟨k - 1, by omega⟩ (by have := j.isLt; dsimp; omega)))
      obtain ⟨z, hz, hzZ⟩ := hZ a haA b hbB (w1.append w2)
      -- Helper: any vertex on `fChain a[0..i]` is `< fCutPos a`, hence `∉ Z`; any on `bChain b[j..k-1]` is `≥ bCutPos b`, hence `∉ Z`.
      have hmem_app : ∀ {u₁ u₂ u₃ : V} (r₁ : G.Walk u₁ u₂) (r₂ : G.Walk u₂ u₃),
          z ∈ (r₁.append r₂).support → z ∈ r₁.support ∨ z ∈ r₂.support := by
        intro u₁ u₂ u₃ r₁ r₂ hzr
        induction r₁ with
        | nil => exact Or.inr hzr
        | cons _ _ ihr =>
            rcases List.mem_cons.mp hzr with rfl | hzr'
            · exact Or.inl (List.mem_cons_self ..)
            · rcases ihr r₂ hzr' with h1 | h2
              · exact Or.inl (List.mem_cons_of_mem _ h1)
              · exact Or.inr h2
      have hchain_mem : ∀ {m : ℕ} {f : Fin m → V} (hf : IsChain G m f)
          (s t : Fin m) (hst : s.val ≤ t.val),
          z ∈ (hf.walk s t hst).support → ∃ c : Fin m, s.val ≤ c.val ∧ c.val ≤ t.val ∧ z = f c :=
        fun hf s t hst hzs => hf.mem_support_walk s t hst z hzs
      rcases hmem_app w1 w2 hz with hz1 | hz2
      · have hz1' : z ∈ ((hf_chain a).walk ⟨0, by omega⟩ i (Nat.zero_le _)).support := by
          dsimp [w1] at hz1; rwa [Walk.support_castStart] at hz1
        obtain ⟨c, _, hci, rfl⟩ := hchain_mem (hf_chain a) ⟨0, by omega⟩ i (Nat.zero_le _) hz1'
        have hlt : c.val < fCutPos a := lt_of_le_of_lt hci (Finset.mem_filter.mp hif).2
        have hmemRf : fChain a c ∈ Rf := Finset.mem_biUnion.mpr ⟨a, haA,
          Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩⟩
        exact Finset.disjoint_left.mp hRf_disj_Z hmemRf hzZ
      · have hz2' : z ∈ ((hb_chain b).walk j ⟨k - 1, by omega⟩ (by have := j.isLt; dsimp; omega)).support := by
          dsimp [w2] at hz2; rw [Walk.support_castStart, Walk.support_castEnd] at hz2; exact hz2
        obtain ⟨c, hjc, _, rfl⟩ := hchain_mem (hb_chain b) j ⟨k - 1, by omega⟩ (by have := j.isLt; dsimp; omega) hz2'
        have hge : bCutPos b ≤ c.val := le_trans (Finset.mem_filter.mp hjb).2 hjc
        have hmemRb : bChain b c ∈ Rb := Finset.mem_biUnion.mpr ⟨b, hbB,
          Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩, rfl⟩⟩
        exact Finset.disjoint_left.mp hRb_disj_Z hmemRb hzZ
    -- Count discarded vertices charged to each `z ∈ Z`:
    -- At most `k + 1` discarded per `z ∈ Z`, so `Rf.card + Rb.card + (k + 1) * Z.card ≥ 2 * k * r`!
    have hRf_card : Rf.card = ∑ a ∈ D.A, fCutPos a := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.card_image_of_injective _ ((hf_chain a).injective hgeo (by omega))]
        have hle : fCutPos a ≤ k := by
          dsimp [fCutPos]; split_ifs with h
          · exact le_of_lt (Nat.find_spec h).1
          · exact le_rfl
        have hfilt : ((Finset.univ : Finset (Fin k)).filter fun j => j.val < fCutPos a).card = fCutPos a := by
          conv_rhs => rw [← Fintype.card_fin (fCutPos a), ← Finset.card_univ]
          refine Finset.card_bij (fun j hj => (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin (fCutPos a)))
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val (n := fCutPos a)) h))
            (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt hle⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩)
        exact hfilt
      · intro a₁ ha₁ a₂ ha₂ hne
        refine Finset.disjoint_left.mpr fun v h1 h2 => ?_
        obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨j₂, _, heq⟩ := Finset.mem_image.mp h2
        exact hne (hf_inj a₁ ha₁ a₂ ha₂ j₁ j₂ heq.symm).1
    have hRb_card : Rb.card = ∑ b ∈ D.B, (k - bCutPos b) := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.card_image_of_injective _ ((hb_chain b).injective hgeo (by omega))]
        have hle : bCutPos b ≤ k := hbCutPos_le b
        have hfilt : ((Finset.univ : Finset (Fin k)).filter fun j => bCutPos b ≤ j.val).card = k - bCutPos b := by
          conv_rhs => rw [← Fintype.card_fin (k - bCutPos b), ← Finset.card_univ]
          refine Finset.card_bij (fun j hj => (⟨j.val - bCutPos b, by
              have := j.isLt; have := (Finset.mem_filter.mp hj).2; omega⟩ : Fin (k - bCutPos b)))
            (fun _ _ => Finset.mem_univ _)
            (fun x hx y hy h => by
              have hx' := (Finset.mem_filter.mp hx).2; have hy' := (Finset.mem_filter.mp hy).2
              have hv := congrArg (Fin.val (n := k - bCutPos b)) h; dsimp at hv; exact Fin.ext (by omega))
            (fun j _ => ⟨⟨bCutPos b + j.val, by have := j.isLt; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by simp)⟩)
        exact hfilt
      · intro b₁ hb₁ b₂ hb₂ hne
        refine Finset.disjoint_left.mpr fun v h1 h2 => ?_
        obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨j₂, _, heq⟩ := Finset.mem_image.mp h2
        exact hne (hb_inj b₁ hb₁ b₂ hb₂ j₁ j₂ heq.symm).1
    -- Charge `k - fCutPos a` (when `fCutPos a < k`) to `z = fChain a ⟨fCutPos a, _⟩ ∈ Z`
    -- and `bCutPos b` (when `0 < bCutPos b`) to `z = bChain b ⟨bCutPos b - 1, _⟩ ∈ Z`!
    let fDisc : V → ℕ := fun z =>
      if h : ∃ a ∈ D.A, ∃ hlt : fCutPos a < k, fChain a ⟨fCutPos a, hlt⟩ = z then
        k - fCutPos h.choose
      else 0
    let bDisc : V → ℕ := fun z =>
      if h : ∃ b ∈ D.B, ∃ hpos : 0 < bCutPos b, bChain b ⟨bCutPos b - 1, by
          have := hbCutPos_le b; omega⟩ = z then
        bCutPos h.choose
      else 0
    have hcharge : ∀ z ∈ Z, fDisc z + bDisc z ≤ k + 1 := by
      intro z _
      dsimp only [fDisc, bDisc]
      by_cases hf : ∃ a ∈ D.A, ∃ hlt : fCutPos a < k, fChain a ⟨fCutPos a, hlt⟩ = z <;>
        by_cases hb : ∃ b ∈ D.B, ∃ hpos : 0 < bCutPos b, bChain b ⟨bCutPos b - 1, by
            have := hbCutPos_le b; omega⟩ = z
      · simp only [hf, hb, ↓reduceDIte]
        obtain ⟨haA, hlt, hfz⟩ := hf.choose_spec
        obtain ⟨hbB, hpos, hbz⟩ := hb.choose_spec
        let a := hf.choose
        let b := hb.choose
        let i : Fin k := ⟨fCutPos a, hlt⟩
        let j : Fin k := ⟨bCutPos b - 1, by have := hbCutPos_le b; omega⟩
        -- Concatenate `fChain a[0..i]` to `z` with `bChain b[j..k-1]` from `z`: length = `i + (k - 1 - j) ≥ k - 1` by (P3)!
        let w1 : G.Walk a z := Walk.castStart (hf_zero a) (Walk.castEnd hfz ((hf_chain a).walk ⟨0, by omega⟩ i (Nat.zero_le _)))
        let w2 : G.Walk z b := Walk.castStart hbz (Walk.castEnd (hb_end b)
          ((hb_chain b).walk j ⟨k - 1, by omega⟩ (by have := j.isLt; dsimp; omega)))
        have hp3 := D.hP3 a haA b hbB (w1.append w2)
        have hlen : (w1.append w2).length = i.val + (k - 1 - j.val) := by
          rw [Walk.length_append]
          have h1 : w1.length = i.val := by
            dsimp [w1]; rw [Walk.length_castStart, Walk.length_castEnd, IsChain.walk_length]; simp
          have h2 : w2.length = k - 1 - j.val := by
            dsimp [w2]; rw [Walk.length_castStart, Walk.length_castEnd, IsChain.walk_length]
          omega
        rw [hlen] at hp3
        have hi : i.val = fCutPos hf.choose := rfl
        have hj : j.val = bCutPos hb.choose - 1 := rfl
        rw [hi, hj] at hp3
        have hle_b := hbCutPos_le hb.choose
        omega
      · simp only [hf, hb, ↓reduceDIte]; omega
      · simp only [hf, hb, ↓reduceDIte]
        obtain ⟨_, hpos, _⟩ := hb.choose_spec
        have hle : bCutPos hb.choose ≤ k := hbCutPos_le hb.choose
        omega
      · simp only [hf, hb, ↓reduceDIte]; omega
    have hsum_f : ∑ a ∈ D.A, (k - fCutPos a) ≤ ∑ z ∈ Z, fDisc z := by
      let A_hit := D.A.filter fun a => fCutPos a < k
      have h1 : ∑ a ∈ D.A, (k - fCutPos a) = ∑ a ∈ A_hit, (k - fCutPos a) := by
        symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun a ha hnot => ?_
        simp only [A_hit, Finset.mem_filter, not_and, not_lt] at hnot
        have := hnot ha; omega
      rw [h1]
      have hmap : ∀ a ∈ A_hit, ∃ z ∈ Z, ∃ hlt : fCutPos a < k, fChain a ⟨fCutPos a, hlt⟩ = z := by
        intro a ha
        have hlt : fCutPos a < k := (Finset.mem_filter.mp ha).2
        have hex : ∃ m : ℕ, ∃ hm : m < k, fChain a ⟨m, hm⟩ ∈ Z := by
          by_contra hnot; have : fCutPos a = k := by dsimp [fCutPos]; simp only [hnot, ↓reduceDIte]
          omega
        have hpos : fCutPos a = Nat.find hex := by dsimp [fCutPos]; simp only [hex, ↓reduceDIte]
        have hzZ : fChain a ⟨fCutPos a, hlt⟩ ∈ Z := by
          have := (Nat.find_spec hex).2
          have hfin : (⟨fCutPos a, hlt⟩ : Fin k) = ⟨Nat.find hex, (Nat.find_spec hex).1⟩ := Fin.ext hpos
          rw [hfin]; exact this
        exact ⟨fChain a ⟨fCutPos a, hlt⟩, hzZ, hlt, rfl⟩
      let phi : V → V := fun a => if h : fCutPos a < k then fChain a ⟨fCutPos a, h⟩ else a
      have hphi_mem : ∀ a ∈ A_hit, phi a ∈ Z := fun a ha => by
        obtain ⟨z, hz, hlt, heq⟩ := hmap a ha; simp [phi, hlt, heq, hz]
      have hphi_inj : Set.InjOn phi A_hit := by
        intro a₁ ha₁ a₂ ha₂ heq
        have hlt1 : fCutPos a₁ < k := (Finset.mem_filter.mp ha₁).2
        have hlt2 : fCutPos a₂ < k := (Finset.mem_filter.mp ha₂).2
        simp only [phi, hlt1, hlt2, ↓reduceDIte] at heq
        exact (hf_inj a₁ (Finset.mem_filter.mp ha₁).1 a₂ (Finset.mem_filter.mp ha₂).1 _ _ heq).1
      calc ∑ a ∈ A_hit, (k - fCutPos a)
          = ∑ a ∈ A_hit, fDisc (phi a) := by
            refine Finset.sum_congr rfl fun a ha => ?_
            have haA : a ∈ D.A := (Finset.mem_filter.mp ha).1
            have hlt : fCutPos a < k := (Finset.mem_filter.mp ha).2
            have hex : ∃ a' ∈ D.A, ∃ hlt' : fCutPos a' < k, fChain a' ⟨fCutPos a', hlt'⟩ = phi a :=
              ⟨a, haA, hlt, by simp [phi, hlt]⟩
            simp only [fDisc, hex, ↓reduceDIte]
            obtain ⟨ha'A, hlt', heq'⟩ := hex.choose_spec
            have heq_a : hex.choose = a := by
              have hphi_a : phi a = fChain a ⟨fCutPos a, hlt⟩ := by simp [phi, hlt]
              exact (hf_inj hex.choose ha'A a haA ⟨fCutPos hex.choose, hlt'⟩ ⟨fCutPos a, hlt⟩ (heq'.trans hphi_a)).1
            rw [heq_a]
        _ = ∑ z ∈ A_hit.image phi, fDisc z := (Finset.sum_image hphi_inj).symm
        _ ≤ ∑ z ∈ Z, fDisc z := Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr hphi_mem)
    have hsum_b : ∑ b ∈ D.B, bCutPos b ≤ ∑ z ∈ Z, bDisc z := by
      let B_hit := D.B.filter fun b => 0 < bCutPos b
      have h1 : ∑ b ∈ D.B, bCutPos b = ∑ b ∈ B_hit, bCutPos b := by
        symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun b hb hnot => ?_
        simp only [B_hit, Finset.mem_filter, not_and, not_lt] at hnot
        have := hnot hb; omega
      rw [h1]
      have hble : ∀ b : V, bCutPos b ≤ k := hbCutPos_le
      let psi : V → V := fun b => if h : 0 < bCutPos b then bChain b ⟨bCutPos b - 1, by have := hble b; omega⟩ else b
      have hpsi_mem : ∀ b ∈ B_hit, psi b ∈ Z := fun b hb => by
        have hpos : 0 < bCutPos b := (Finset.mem_filter.mp hb).2
        simp only [psi, hpos, ↓reduceDIte]
        have hex : ∃ m : Fin k, bChain b m ∈ Z := by
          by_contra hnot; have : bCutPos b = 0 := by dsimp [bCutPos]; simp only [hnot, ↓reduceDIte]
          omega
        have hne : (Finset.univ.filter fun m : Fin k => bChain b m ∈ Z).Nonempty := by
          rcases hex with ⟨m, hm⟩; exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩⟩
        have hval : bCutPos b = ((Finset.univ.filter fun m : Fin k => bChain b m ∈ Z).max' hne).val + 1 := by
          dsimp [bCutPos]; simp only [hex, ↓reduceDIte]
        have hfin : (⟨bCutPos b - 1, by have := hble b; omega⟩ : Fin k) =
            (Finset.univ.filter fun m : Fin k => bChain b m ∈ Z).max' hne :=
          Fin.ext (by dsimp; omega)
        rw [hfin]
        exact (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
      have hpsi_inj : Set.InjOn psi B_hit := by
        intro b₁ hb₁ b₂ hb₂ heq
        have h1 : 0 < bCutPos b₁ := (Finset.mem_filter.mp hb₁).2
        have h2 : 0 < bCutPos b₂ := (Finset.mem_filter.mp hb₂).2
        simp only [psi, h1, h2, ↓reduceDIte] at heq
        exact (hb_inj b₁ (Finset.mem_filter.mp hb₁).1 b₂ (Finset.mem_filter.mp hb₂).1 _ _ heq).1
      calc ∑ b ∈ B_hit, bCutPos b
          = ∑ b ∈ B_hit, bDisc (psi b) := by
            refine Finset.sum_congr rfl fun b hb => ?_
            have hbB : b ∈ D.B := (Finset.mem_filter.mp hb).1
            have hpos : 0 < bCutPos b := (Finset.mem_filter.mp hb).2
            have hex : ∃ b' ∈ D.B, ∃ hpos' : 0 < bCutPos b',
                bChain b' ⟨bCutPos b' - 1, by have := hbCutPos_le b'; omega⟩ = psi b :=
              ⟨b, hbB, hpos, by simp [psi, hpos]⟩
            simp only [bDisc, hex, ↓reduceDIte]
            obtain ⟨hb'B, hpos', heq'⟩ := hex.choose_spec
            have heq_b : hex.choose = b := by
              have hpsi_b : psi b = bChain b ⟨bCutPos b - 1, by have := hbCutPos_le b; omega⟩ := by simp [psi, hpos]
              exact (hb_inj hex.choose hb'B b hbB _ _ (heq'.trans hpsi_b)).1
            rw [heq_b]
        _ = ∑ z ∈ B_hit.image psi, bDisc z := (Finset.sum_image hpsi_inj).symm
        _ ≤ ∑ z ∈ Z, bDisc z := Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr hpsi_mem)
    -- Put the arithmetic together: `n ≥ Rf.card + Rb.card + Z.card ≥ 2 k r - k |Z|`.
    have htot_card : Rf.card + Rb.card + Z.card ≤ Fintype.card V := by
      have h1 : (Rf ∪ Rb ∪ Z).card ≤ Fintype.card V := Finset.card_le_univ _
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hRf_disj_Z, hRb_disj_Z⟩),
        Finset.card_union_of_disjoint hRf_disj_Rb] at h1
      exact h1
    have hRf_add : Rf.card + ∑ a ∈ D.A, (k - fCutPos a) = k * r := by
      rw [hRf_card, ← Finset.sum_add_distrib]
      have hle : ∀ a ∈ D.A, fCutPos a ≤ k := fun a _ => by
        dsimp [fCutPos]; split_ifs with h
        · exact le_of_lt (Nat.find_spec h).1
        · exact le_rfl
      calc ∑ a ∈ D.A, (fCutPos a + (k - fCutPos a))
          = ∑ _a ∈ D.A, k := Finset.sum_congr rfl fun a ha => Nat.add_sub_of_le (hle a ha)
        _ = D.A.card * k := by simp
        _ = k * r := by rw [D.hA_card, mul_comm]
    have hRb_add : Rb.card + ∑ b ∈ D.B, bCutPos b = k * r := by
      rw [hRb_card, ← Finset.sum_add_distrib]
      have hle : ∀ b ∈ D.B, bCutPos b ≤ k := fun b _ => hbCutPos_le b
      calc ∑ b ∈ D.B, ((k - bCutPos b) + bCutPos b)
          = ∑ _b ∈ D.B, k := Finset.sum_congr rfl fun b hb => Nat.sub_add_cancel (hle b hb)
        _ = D.B.card * k := by simp
        _ = k * r := by rw [D.hB_card, mul_comm]
    have hsum_disc : (∑ z ∈ Z, fDisc z) + (∑ z ∈ Z, bDisc z) ≤ (k + 1) * Z.card := by
      rw [← Finset.sum_add_distrib]
      calc ∑ z ∈ Z, (fDisc z + bDisc z)
          ≤ ∑ _z ∈ Z, (k + 1) := Finset.sum_le_sum hcharge
        _ = Z.card * (k + 1) := by simp
        _ = (k + 1) * Z.card := mul_comm _ _
    have hn_lt : Fintype.card V < k * (r + 1) := by
      have hdiv := Nat.div_add_mod (Fintype.card V) k
      have hmod := Nat.mod_lt (Fintype.card V) (by omega : 0 < k)
      dsimp [r]; nlinarith
    have hfinal : 2 * k * r ≤ Fintype.card V + k * Z.card := by nlinarith
    nlinarith
  -- Invoke Menger's theorem to get at least one packing, then take one of minimum total length!
  obtain ⟨P0⟩ := directed_vertex_menger G D.A D.B r hcut
  have hex_len : ∃ L : ℕ, ∃ P : PathPacking G D.A D.B r, (∑ i : Fin r, P.len i) = L :=
    ⟨_, P0, rfl⟩
  let Lmin := Nat.find hex_len
  obtain ⟨P, hP_len⟩ := Nat.find_spec hex_len
  have hmin : ∀ P' : PathPacking G D.A D.B r, (∑ i : Fin r, P.len i) ≤ ∑ i : Fin r, P'.len i := by
    intro P'
    rw [hP_len]
    exact Nat.find_min' hex_len ⟨P', rfl⟩
  -- By (P3), every packed path has at least `k - 1` arcs and thus at least `k` vertices.
  have hlen_ge_k : ∀ i : Fin r, k ≤ P.len i := by
    intro i
    let w := (P.isChain i).walk ⟨0, P.pos i⟩ ⟨P.len i - 1, Nat.sub_lt (P.pos i) Nat.one_pos⟩ (Nat.zero_le _)
    have hp3 := D.hP3 _ (P.start_mem i) _ (P.end_mem i) w
    rw [IsChain.walk_length] at hp3
    have := P.pos i; omega
  -- Observation 4.1: Every clean chain `D.Q idx` is one of the paths `P_i`!
  have habsorb : ∀ idx : Fin D.p, ∃ i : Fin r, ∃ hlen : P.len i = k,
      ∀ j : Fin k, P.vert i ⟨j.val, by omega⟩ = D.Q idx j := by
    intro idx
    -- `D.A` has cardinality `r`, and `{P.vert i 0 | i : Fin r}` is an `r`-element subset of `D.A`,
    -- hence EVERY element of `D.A` — in particular `D.Q idx 0` — is the start of some `P_i`!
    let startMap : Fin r → {v : V // v ∈ D.A} := fun i => ⟨P.vert i ⟨0, P.pos i⟩, P.start_mem i⟩
    have hstart_inj : Function.Injective startMap := fun i j h => by
      by_contra hne; exact P.disjoint_inter i j hne _ _ (congrArg Subtype.val h)
    have hstart_surj : Function.Surjective startMap :=
      ((Fintype.bijective_iff_injective_and_card startMap).mpr ⟨hstart_inj, by simp [r, D.hA_card]⟩).2
    obtain ⟨i, hi⟩ := hstart_surj ⟨D.Q idx ⟨0, by omega⟩, D.hQ_start_A idx (by omega)⟩
    have hi0 : P.vert i ⟨0, P.pos i⟩ = D.Q idx ⟨0, by omega⟩ := congrArg Subtype.val hi
    -- By cleanliness of `D.Q idx`, every non-last vertex has `outDeg = 1`, so `P_i` MUST follow `D.Q idx`
    -- for its first `k` vertices `0, 1, ..., k - 1`!
    have hfollow : ∀ (j : ℕ) (hj : j < k), P.vert i ⟨j, lt_of_lt_of_le hj (hlen_ge_k i)⟩ = D.Q idx ⟨j, hj⟩ := by
      intro j
      induction j with
      | zero => intro _; exact hi0
      | succ j ih =>
          intro hj
          have hj' : j < k := by omega
          have hprev := ih hj'
          have hadj1 : G.adj (D.Q idx ⟨j, hj'⟩) (P.vert i ⟨j + 1, lt_of_lt_of_le hj (hlen_ge_k i)⟩) := by
            rw [← hprev]; exact P.isChain i ⟨j, lt_of_lt_of_le hj' (hlen_ge_k i)⟩ (lt_of_lt_of_le hj (hlen_ge_k i))
          have hadj2 : G.adj (D.Q idx ⟨j, hj'⟩) (D.Q idx ⟨j + 1, hj⟩) := (D.hQ_clean idx).1 ⟨j, hj'⟩ hj
          have hdeg1 : G.outDeg (D.Q idx ⟨j, hj'⟩) = 1 := (D.hQ_clean idx).2.1 ⟨j, hj'⟩ hj
          exact Finset.card_le_one.mp (le_of_eq hdeg1) _ ((mem_outN G _ _).mpr hadj1) _ ((mem_outN G _ _).mpr hadj2)
    -- Now `D.Q idx (k - 1) ∈ D.B` is also the end of some `P_j` (since endMap is surjective onto `D.B`).
    -- Since `P.vert i (k - 1) = D.Q idx (k - 1)`, disjointness forces `j = i`, and `nodup_intra` forces `P.len i = k`!
    let endMap : Fin r → {v : V // v ∈ D.B} := fun i' =>
      ⟨P.vert i' ⟨P.len i' - 1, Nat.sub_lt (P.pos i') Nat.one_pos⟩, P.end_mem i'⟩
    have hend_inj : Function.Injective endMap := fun i₁ i₂ h => by
      by_contra hne; exact P.disjoint_inter i₁ i₂ hne _ _ (congrArg Subtype.val h)
    have hend_surj : Function.Surjective endMap :=
      ((Fintype.bijective_iff_injective_and_card endMap).mpr ⟨hend_inj, by simp [r, D.hB_card]⟩).2
    obtain ⟨i', hi'⟩ := hend_surj ⟨D.Q idx ⟨k - 1, by omega⟩, D.hQ_end_B idx (by omega)⟩
    have hi'end : P.vert i' ⟨P.len i' - 1, Nat.sub_lt (P.pos i') Nat.one_pos⟩ = D.Q idx ⟨k - 1, by omega⟩ :=
      congrArg Subtype.val hi'
    have hsame_v : P.vert i ⟨k - 1, lt_of_lt_of_le (by omega) (hlen_ge_k i)⟩ =
        P.vert i' ⟨P.len i' - 1, Nat.sub_lt (P.pos i') Nat.one_pos⟩ :=
      (hfollow (k - 1) (by omega)).trans hi'end.symm
    have hii' : i = i' := by
      by_contra hne; exact P.disjoint_inter i i' hne _ _ hsame_v
    subst hii'
    have hidx_eq := P.nodup_intra i hsame_v
    have hlen_eq : P.len i = k := by
      have hv := congrArg Fin.val hidx_eq; dsimp at hv; have := hlen_ge_k i; omega
    exact ⟨i, hlen_eq, fun j => hfollow j.val j.isLt⟩
  exact ⟨⟨P, hmin, hlen_ge_k, habsorb⟩⟩

end KGeodeticTuran
