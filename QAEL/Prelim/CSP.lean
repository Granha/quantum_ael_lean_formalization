import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import QAEL.Prelim.Expander

/-!
# Constraint Satisfaction Problems

2-CSP definitions and the value function.

## Main definitions
- `TwoCSP`: A 2-CSP instance (V, D, Ψ)
- `TwoCSP.val`: Number of satisfied constraints
- `TwoCSP.valRect`: val_{S,T} — constraints satisfied in a rectangle E(S,T)
- `constraintIndicator`: The indicator g_α(u,v) for label pair α

## References
- Section 1 and Section 2 of the paper (v52: §2→§1, §3→§2)
-/

open Finset BigOperators

noncomputable section

namespace QAEL

variable {n d : ℕ}

-- ============================================================================
-- 2-CSP on a bipartite graph
-- ============================================================================

/-- A 2-CSP instance on a bipartite graph G = (L, R, E)
    with domain [ℓ] and one constraint per edge. -/
structure TwoCSP (n d : ℕ) (ell : ℕ) where
  /-- The underlying bipartite graph -/
  graph : BipartiteGraph n d
  /-- Constraint relation on edge (u, v): which label pairs satisfy it -/
  constraint : Fin n → Fin n → Fin ell → Fin ell → Prop
  /-- Decidability of constraints -/
  constraint_dec : ∀ u v a b, Decidable (constraint u v a b)

attribute [instance] TwoCSP.constraint_dec

/-- An assignment: labels for both left and right vertices. -/
structure Assignment (n ell : ℕ) where
  /-- Left vertex labels -/
  left : Fin n → Fin ell
  /-- Right vertex labels -/
  right : Fin n → Fin ell

-- ============================================================================
-- Value functions
-- ============================================================================

/-- Total number of satisfied constraints by assignment b.
    val(I, b) = |{ (u,v) ∈ E : (b_L(u), b_R(v)) ∈ ψ_{(u,v)} }| -/
def TwoCSP.val {n d ell : ℕ} (I : TwoCSP n d ell) (b : Assignment n ell) : ℕ :=
  (I.graph.edgesBetween Finset.univ Finset.univ).filter
    (fun ⟨u, v⟩ => I.constraint u v (b.left u) (b.right v)) |>.card

/-- Number of satisfied constraints in the rectangle E(S, T).
    val_{S,T}(I, b) = |{ (u,v) ∈ E(S,T) : (b_L(u), b_R(v)) ∈ ψ_{(u,v)} }| -/
def TwoCSP.valRect {n d ell : ℕ} (I : TwoCSP n d ell)
    (b : Assignment n ell) (S T : Finset (Fin n)) : ℕ :=
  (I.graph.edgesBetween S T).filter
    (fun ⟨u, v⟩ => I.constraint u v (b.left u) (b.right v)) |>.card

/-- val = valRect with S = L and T = R -/
theorem TwoCSP.val_eq_valRect_univ {n d ell : ℕ} (I : TwoCSP n d ell)
    (b : Assignment n ell) :
    I.val b = I.valRect b Finset.univ Finset.univ := by
  rfl

/-- valRect is monotone in S -/
theorem TwoCSP.valRect_mono_left {n d ell : ℕ} (I : TwoCSP n d ell)
    (b : Assignment n ell) {S₁ S₂ : Finset (Fin n)} (hS : S₁ ⊆ S₂)
    (T : Finset (Fin n)) :
    I.valRect b S₁ T ≤ I.valRect b S₂ T := by
  apply Finset.card_le_card
  intro ⟨u, v⟩ huv
  simp only [valRect, Finset.mem_filter] at huv ⊢
  exact ⟨I.graph.edgesBetween_mono_left hS T huv.1, huv.2⟩

/-- valRect is monotone in T -/
theorem TwoCSP.valRect_mono_right {n d ell : ℕ} (I : TwoCSP n d ell)
    (b : Assignment n ell) (S : Finset (Fin n)) {T₁ T₂ : Finset (Fin n)}
    (hT : T₁ ⊆ T₂) :
    I.valRect b S T₁ ≤ I.valRect b S T₂ := by
  apply Finset.card_le_card
  intro ⟨u, v⟩ huv
  simp only [valRect, Finset.mem_filter] at huv ⊢
  exact ⟨I.graph.edgesBetween_mono_right S hT huv.1, huv.2⟩

/-- valRect is bounded by the number of edges in the rectangle -/
theorem TwoCSP.valRect_le {n d ell : ℕ} (I : TwoCSP n d ell)
    (b : Assignment n ell) (S T : Finset (Fin n)) :
    I.valRect b S T ≤ (I.graph.edgesBetween S T).card := by
  apply Finset.card_filter_le

/-- Full satisfaction of a rectangle means valRect = |E(S,T)| -/
def TwoCSP.fullySatisfies {n d ell : ℕ} (I : TwoCSP n d ell)
    (b : Assignment n ell) (S T : Finset (Fin n)) : Prop :=
  I.valRect b S T = (I.graph.edgesBetween S T).card

/-- If a rectangle is fully satisfied, every edge in it is satisfied -/
theorem TwoCSP.fullySatisfies_iff {n d ell : ℕ} (I : TwoCSP n d ell)
    (b : Assignment n ell) (S T : Finset (Fin n)) :
    I.fullySatisfies b S T ↔
      ∀ u v, u ∈ S → v ∈ T → I.graph.edge u v →
        I.constraint u v (b.left u) (b.right v) := by
  constructor
  · -- Forward: fullySatisfies → all edges satisfied
    intro h u v huS hvT hedge
    rw [fullySatisfies, valRect] at h
    have hmem : (u, v) ∈ I.graph.edgesBetween S T := by
      simp only [BipartiteGraph.edgesBetween, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨huS, hvT⟩, hedge⟩
    have h_eq := Finset.eq_of_subset_of_card_le
      (Finset.filter_subset
        (fun (p : Fin n × Fin n) => I.constraint p.1 p.2 (b.left p.1) (b.right p.2))
        (I.graph.edgesBetween S T))
      (le_of_eq h.symm)
    rw [← h_eq] at hmem
    exact (Finset.mem_filter.mp hmem).2
  · -- Backward: all edges satisfied → fullySatisfies
    intro h
    rw [fullySatisfies, valRect]
    congr 1
    apply Finset.filter_true_of_mem
    intro ⟨u, v⟩ huv
    simp only [BipartiteGraph.edgesBetween, Finset.mem_filter, Finset.mem_product] at huv
    exact h u v huv.1.1 huv.1.2 huv.2

/-- Full satisfaction is monotone: if (S, T) is fully satisfied, then any
    (S', T') with S' ⊆ S and T' ⊆ T is also fully satisfied. -/
theorem TwoCSP.fullySatisfies_mono {n d ell : ℕ} (I : TwoCSP n d ell)
    (b : Assignment n ell) {S T S' T' : Finset (Fin n)}
    (hS : S' ⊆ S) (hT : T' ⊆ T)
    (h : I.fullySatisfies b S T) :
    I.fullySatisfies b S' T' := by
  rw [fullySatisfies_iff] at h ⊢
  intro u v huS' hvT' hedge
  exact h u v (hS huS') (hT hvT') hedge

-- ============================================================================
-- Constraint indicators
-- ============================================================================

/-- The constraint indicator g_α(u,v) for label pair α = (a, b):
    g_α(u,v) = 1 iff (u,v) ∈ E and (a,b) satisfies the constraint on (u,v).
    These are the functions we decompose via weak regularity. -/
def constraintIndicator {n d ell : ℕ} (I : TwoCSP n d ell)
    (a b_label : Fin ell) (u v : Fin n) : ℕ :=
  if I.graph.edge u v ∧ I.constraint u v a b_label then 1 else 0

/-- **Value decomposition** (Eq. 3.1 in the paper):
    val(I, b) = Σ_{(a,b) ∈ [ℓ]²} Σ_{u ∈ L, v ∈ R}
                  g_{(a,b)}(u,v) · 1[b_L(u)=a] · 1[b_R(v)=b]

    This decomposes the CSP value into a sum of inner products
    of constraint indicators with assignment indicators. -/
theorem TwoCSP.val_decomposition {n d ell : ℕ} (I : TwoCSP n d ell)
    (b : Assignment n ell) :
    I.val b = ∑ a : Fin ell, ∑ b_label : Fin ell,
      ∑ u : Fin n, ∑ v : Fin n,
        constraintIndicator I a b_label u v *
        (if b.left u = a then 1 else 0) *
        (if b.right v = b_label then 1 else 0) := by
  simp only [val, constraintIndicator]
  -- Step 1: Reorder the RHS sums to bring u,v outermost
  conv_rhs => arg 2; ext a; rw [Finset.sum_comm]  -- ∑ bl, ∑ u → ∑ u, ∑ bl
  conv_rhs => rw [Finset.sum_comm]                -- ∑ a, ∑ u → ∑ u, ∑ a
  conv_rhs => arg 2; ext u; arg 2; ext a; rw [Finset.sum_comm]  -- ∑ bl, ∑ v → ∑ v, ∑ bl
  conv_rhs => arg 2; ext u; rw [Finset.sum_comm]  -- ∑ a, ∑ v → ∑ v, ∑ a
  -- Now RHS = ∑ u, ∑ v, ∑ a, ∑ bl, indicator_product
  -- Step 2: Collapse the inner label sums for each (u,v)
  have h_collapse : ∀ u v : Fin n,
    ∑ a : Fin ell, ∑ bl : Fin ell,
      (if I.graph.edge u v ∧ I.constraint u v a bl then (1 : ℕ) else 0) *
      (if b.left u = a then 1 else 0) *
      (if b.right v = bl then 1 else 0) =
    if I.graph.edge u v ∧ I.constraint u v (b.left u) (b.right v) then 1 else 0 := by
    intro u v
    -- Merge the three indicators into one
    have h_merge : ∀ a bl : Fin ell,
      (if I.graph.edge u v ∧ I.constraint u v a bl then (1 : ℕ) else 0) *
      (if b.left u = a then 1 else 0) * (if b.right v = bl then 1 else 0) =
      if a = b.left u ∧ bl = b.right v ∧ I.graph.edge u v ∧ I.constraint u v a bl
      then 1 else 0 := by
        intro a bl
        simp only [show (b.left u = a) = (a = b.left u) from propext eq_comm,
                    show (b.right v = bl) = (bl = b.right v) from propext eq_comm]
        by_cases hP : I.graph.edge u v ∧ I.constraint u v a bl <;>
        by_cases hQ : a = b.left u <;>
        by_cases hR : bl = b.right v <;>
        simp_all
    simp_rw [h_merge]
    rw [Finset.sum_eq_single (b.left u)]
    · rw [Finset.sum_eq_single (b.right v)]
      · simp
      · intro bl _ hbl; simp [hbl]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ ha
      apply Finset.sum_eq_zero; intro bl _
      have : ¬(a = b.left u ∧ bl = b.right v ∧ I.graph.edge u v ∧ I.constraint u v a bl) :=
        fun ⟨heq, _⟩ => ha heq
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [h_collapse]
  -- Step 3: LHS card = ∑ u, ∑ v, if edge ∧ constraint then 1 else 0
  simp only [BipartiteGraph.edgesBetween, Finset.filter_filter,
             Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]

/-- Rectangle value decomposition:
    val_{S,T}(I, b) = Σ_{(a,b)} ⟨g_{(a,b)}, 1_{b,a}·1_S ⊗ 1_{b,b}·1_T⟩ -/
theorem TwoCSP.valRect_decomposition {n d ell : ℕ} (I : TwoCSP n d ell)
    (b : Assignment n ell) (S T : Finset (Fin n)) :
    I.valRect b S T = ∑ a : Fin ell, ∑ b_label : Fin ell,
      ∑ u : Fin n, ∑ v : Fin n,
        constraintIndicator I a b_label u v *
        (if u ∈ S ∧ b.left u = a then 1 else 0) *
        (if v ∈ T ∧ b.right v = b_label then 1 else 0) := by
  simp only [valRect, constraintIndicator]
  -- Same strategy as val_decomposition: reorder sums, collapse labels
  -- Step 1: Reorder sums
  conv_rhs => arg 2; ext a; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  conv_rhs => arg 2; ext u; arg 2; ext a; rw [Finset.sum_comm]
  conv_rhs => arg 2; ext u; rw [Finset.sum_comm]
  -- Step 2: Collapse inner label sums
  have h_collapse : ∀ u v : Fin n,
    ∑ a : Fin ell, ∑ bl : Fin ell,
      (if I.graph.edge u v ∧ I.constraint u v a bl then (1 : ℕ) else 0) *
      (if u ∈ S ∧ b.left u = a then 1 else 0) *
      (if v ∈ T ∧ b.right v = bl then 1 else 0) =
    if u ∈ S ∧ v ∈ T ∧ I.graph.edge u v ∧ I.constraint u v (b.left u) (b.right v)
    then 1 else 0 := by
    intro u v
    have h_merge : ∀ a bl : Fin ell,
      (if I.graph.edge u v ∧ I.constraint u v a bl then (1 : ℕ) else 0) *
      (if u ∈ S ∧ b.left u = a then 1 else 0) *
      (if v ∈ T ∧ b.right v = bl then 1 else 0) =
      if a = b.left u ∧ bl = b.right v ∧ u ∈ S ∧ v ∈ T ∧
         I.graph.edge u v ∧ I.constraint u v a bl
      then 1 else 0 := by
        intro a bl
        simp only [show (b.left u = a) = (a = b.left u) from propext eq_comm,
                    show (b.right v = bl) = (bl = b.right v) from propext eq_comm]
        by_cases hP : I.graph.edge u v ∧ I.constraint u v a bl <;>
        by_cases hS : u ∈ S <;> by_cases hQ : a = b.left u <;>
        by_cases hT : v ∈ T <;> by_cases hR : bl = b.right v <;>
        simp_all
    simp_rw [h_merge]
    rw [Finset.sum_eq_single (b.left u)]
    · rw [Finset.sum_eq_single (b.right v)]
      · by_cases hS : u ∈ S <;> by_cases hT : v ∈ T <;> simp [hS, hT]
      · intro bl _ hbl; simp [hbl]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ ha
      apply Finset.sum_eq_zero; intro bl _
      have : ¬(a = b.left u ∧ bl = b.right v ∧ u ∈ S ∧ v ∈ T ∧
               I.graph.edge u v ∧ I.constraint u v a bl) :=
        fun ⟨heq, _⟩ => ha heq
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [h_collapse]
  -- Step 3: LHS card = ∑ u, ∑ v, if u ∈ S ∧ v ∈ T ∧ edge ∧ constraint then 1 else 0
  -- First convert (S ×ˢ T).filter P to (univ ×ˢ univ).filter (membership ∧ P)
  rw [BipartiteGraph.edgesBetween, Finset.filter_filter]
  have h_equiv : (S ×ˢ T).filter (fun p : Fin n × Fin n =>
      I.graph.edge p.1 p.2 ∧ I.constraint p.1 p.2 (b.left p.1) (b.right p.2)) =
    (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n =>
      p.1 ∈ S ∧ p.2 ∈ T ∧ I.graph.edge p.1 p.2 ∧
        I.constraint p.1 p.2 (b.left p.1) (b.right p.2)) := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    tauto
  rw [h_equiv, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]

-- ============================================================================
-- Agreement CSPs
-- ============================================================================

/-- An agreement CSP: a 2-CSP where constraints encode consistency of
    local list-decoding choices along shared edges.

    In the decoding context:
    - Variables are vertices of G
    - Domain [ℓ] indexes the ≤ ℓ local candidate codewords at each vertex
    - Constraint on edge (u,v): the choices at u and v must agree on
      the shared edge coordinate

    The three structural agreement properties capture the match-based
    constraint structure used in the concrete `innerListCSP` construction:
    - `constraint_left_none`: missing left hypothesis → constraint fails
    - `constraint_right_none`: missing right hypothesis → constraint holds (lenient)
    - `constraint_determined_by_lists`: constraint depends only on the codewords,
      not on the label indices themselves -/
structure AgreementCSP (n d q : ℕ) (ell : ℕ) extends TwoCSP n d ell where
  /-- Local candidate lists at left vertices -/
  leftLists : Fin n → Fin ell → Option (Fin d → Fin q)
  /-- Local candidate lists at right vertices -/
  rightLists : Fin n → Fin ell → Option (Fin d → Fin q)
  /-- Missing left hypothesis ⟹ constraint fails (strict on left) -/
  constraint_left_none : ∀ u v a b,
    leftLists u a = none → ¬constraint u v a b
  /-- Present left, missing right ⟹ constraint holds (lenient on right) -/
  constraint_right_none : ∀ u v a b,
    (leftLists u a).isSome → rightLists v b = none → constraint u v a b
  /-- Constraint depends only on the codewords, not on label indices:
      if two label pairs select the same codewords, they satisfy the same
      constraints. -/
  constraint_determined_by_lists : ∀ u v a a' b b',
    leftLists u a = leftLists u a' → rightLists v b = rightLists v b' →
    (constraint u v a b ↔ constraint u v a' b')

/-- The number of edges violated when changing x(u) from its current label to a'. -/
def TwoCSP.violationsOnChange {n d ell : ℕ} (I : TwoCSP n d ell)
    (b : Assignment n ell) (S T : Finset (Fin n))
    (u : Fin n) (a' : Fin ell) : ℕ :=
  let b' := { b with left := Function.update b.left u a' }
  I.valRect b S T - I.valRect b' S T

/-- Changing a single left label can only affect edges incident to that vertex -/
theorem TwoCSP.violationsOnChange_local {n d ell : ℕ} (I : TwoCSP n d ell)
    (b : Assignment n ell) (S T : Finset (Fin n))
    (u : Fin n) (a' : Fin ell) :
    I.violationsOnChange b S T u a' ≤ d := by
  -- At most d edges are incident to u, so at most d constraints can change
  unfold violationsOnChange
  set b' : Assignment n ell := { b with left := Function.update b.left u a' }
  set sat_b := (I.graph.edgesBetween S T).filter
    (fun p : Fin n × Fin n => I.constraint p.1 p.2 (b.left p.1) (b.right p.2))
  set sat_b' := (I.graph.edgesBetween S T).filter
    (fun p : Fin n × Fin n => I.constraint p.1 p.2 (b'.left p.1) (b'.right p.2))
  -- The only edges that can change satisfaction are those incident to u
  -- sat_b ⊆ sat_b' ∪ (edges incident to u in E(S,T))
  set incident_u := (I.graph.edgesBetween S T).filter (fun p : Fin n × Fin n => p.1 = u)
  suffices h_sub : sat_b ⊆ sat_b' ∪ incident_u by
    have h_card : sat_b.card ≤ (sat_b' ∪ incident_u).card :=
      Finset.card_le_card h_sub
    have h_union : (sat_b' ∪ incident_u).card ≤ sat_b'.card + incident_u.card :=
      Finset.card_union_le _ _
    have h_incident_le : incident_u.card ≤ d := by
      calc incident_u.card
          ≤ ((I.graph.leftNeighbors u).image (Prod.mk u)).card := by
            apply Finset.card_le_card
            intro ⟨u', v⟩ hmem
            have h_eq : u' = u := (Finset.mem_filter.mp hmem).2
            have h_edge_mem : (u', v) ∈ I.graph.edgesBetween S T :=
              Finset.mem_of_mem_filter _ hmem
            subst h_eq
            apply Finset.mem_image.mpr
            refine ⟨v, ?_, rfl⟩
            simp only [BipartiteGraph.leftNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
            simp only [BipartiteGraph.edgesBetween, Finset.mem_filter] at h_edge_mem
            exact h_edge_mem.2
        _ ≤ (I.graph.leftNeighbors u).card :=
            Finset.card_image_le
        _ = d := I.graph.left_reg u
    show sat_b.card - sat_b'.card ≤ d
    omega
  -- Prove the subset inclusion
  intro ⟨u', v⟩ hmem
  have h_in_edge : (u', v) ∈ I.graph.edgesBetween S T :=
    Finset.mem_of_mem_filter _ hmem
  have h_constraint : I.constraint u' v (b.left u') (b.right v) :=
    (Finset.mem_filter.mp hmem).2
  by_cases h_eq : u' = u
  · -- Edge is incident to u: it goes to the incident set
    apply Finset.mem_union_right
    exact Finset.mem_filter.mpr ⟨h_in_edge, h_eq⟩
  · -- Edge not incident to u: b and b' agree, so still satisfied
    apply Finset.mem_union_left
    apply Finset.mem_filter.mpr
    exact ⟨h_in_edge, by
      show I.constraint u' v (b'.left u') (b'.right v)
      simp only [b']
      rw [Function.update_of_ne h_eq]
      exact h_constraint⟩

end QAEL
