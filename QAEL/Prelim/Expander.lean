import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Expander Graphs

Bipartite expander graphs and the expander mixing lemma.

## Main definitions
- `BipartiteGraph`: A bipartite graph G = (L, R, E)
- `IsExpander`: The property that G is an (n, d, λ)-expander
- `expanderMixingLemma`: The expander mixing lemma
- `productLikeExpansion`: Most vertices have near-expected neighborhood density

## References
- Section 1.2 of the paper (v52: §2→§1)
-/

open Finset BigOperators

noncomputable section

namespace QAEL

-- ============================================================================
-- Core data structure
-- ============================================================================

/-- A d-regular bipartite graph G = (L, R, E) with |L| = |R| = n.
    We model this as finite types L and R with an edge relation
    and a regularity condition. -/
structure BipartiteGraph (n d : ℕ) where
  /-- Edge relation: true iff (u, v) is an edge -/
  edge : Fin n → Fin n → Prop
  /-- Decidability of the edge relation -/
  edge_dec : DecidableRel edge
  /-- Every left vertex has exactly d neighbors -/
  left_reg : ∀ u : Fin n, (Finset.univ.filter (edge u)).card = d
  /-- Every right vertex has exactly d neighbors -/
  right_reg : ∀ v : Fin n, (Finset.univ.filter (fun u => edge u v)).card = d

attribute [instance] BipartiteGraph.edge_dec

variable {n d : ℕ}

-- ============================================================================
-- Neighborhoods and edge sets
-- ============================================================================

/-- Neighborhood of a left vertex u -/
def BipartiteGraph.leftNeighbors (G : BipartiteGraph n d) (u : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (G.edge u)

/-- Neighborhood of a right vertex v -/
def BipartiteGraph.rightNeighbors (G : BipartiteGraph n d) (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun u => G.edge u v)

/-- Edge set between subsets S ⊆ L and T ⊆ R -/
def BipartiteGraph.edgesBetween (G : BipartiteGraph n d)
    (S : Finset (Fin n)) (T : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (S ×ˢ T).filter (fun ⟨u, v⟩ => G.edge u v)

/-- Total number of edges: |E| = nd -/
theorem BipartiteGraph.total_edges (G : BipartiteGraph n d) :
    (G.edgesBetween Finset.univ Finset.univ).card = n * d := by
  simp only [edgesBetween]
  -- Express the edge set as a disjoint union over left vertices
  have h_eq : (Finset.univ ×ˢ Finset.univ).filter
      (fun (p : Fin n × Fin n) => G.edge p.1 p.2) =
    Finset.univ.biUnion
      (fun u => (Finset.univ.filter (G.edge u)).image (Prod.mk u)) := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
               Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
    constructor
    · intro h; exact ⟨u, v, h, rfl, rfl⟩
    · rintro ⟨u', v', hv', rfl, rfl⟩; exact hv'
  rw [h_eq]
  -- The images are pairwise disjoint (different first coordinates)
  have h_disj : ∀ u₁ ∈ Finset.univ, ∀ u₂ ∈ Finset.univ, u₁ ≠ u₂ →
      Disjoint ((Finset.univ.filter (G.edge u₁)).image (Prod.mk u₁))
               ((Finset.univ.filter (G.edge u₂)).image (Prod.mk u₂)) := by
    intro u₁ _ u₂ _ h12
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
               Prod.mk.injEq]
    rintro ⟨_, _, rfl, rfl⟩ ⟨_, _, h_eq, _⟩
    exact h12 h_eq.symm
  rw [Finset.card_biUnion h_disj]
  -- Each image has card d (injective embedding of d-element neighbor set)
  have h_card : ∀ u : Fin n,
      ((Finset.univ.filter (G.edge u)).image (Prod.mk u)).card = d := by
    intro u
    rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2), G.left_reg]
  simp only [h_card, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Left neighborhood has exactly d elements -/
theorem BipartiteGraph.leftNeighbors_card (G : BipartiteGraph n d) (u : Fin n) :
    (G.leftNeighbors u).card = d :=
  G.left_reg u

/-- Right neighborhood has exactly d elements -/
theorem BipartiteGraph.rightNeighbors_card (G : BipartiteGraph n d) (v : Fin n) :
    (G.rightNeighbors v).card = d :=
  G.right_reg v

/-- edgesBetween is monotone in S -/
theorem BipartiteGraph.edgesBetween_mono_left (G : BipartiteGraph n d)
    {S₁ S₂ : Finset (Fin n)} (hS : S₁ ⊆ S₂) (T : Finset (Fin n)) :
    G.edgesBetween S₁ T ⊆ G.edgesBetween S₂ T := by
  intro ⟨u, v⟩ huv
  simp only [edgesBetween, Finset.mem_filter, Finset.mem_product] at huv ⊢
  exact ⟨⟨hS huv.1.1, huv.1.2⟩, huv.2⟩

/-- edgesBetween is monotone in T -/
theorem BipartiteGraph.edgesBetween_mono_right (G : BipartiteGraph n d)
    (S : Finset (Fin n)) {T₁ T₂ : Finset (Fin n)} (hT : T₁ ⊆ T₂) :
    G.edgesBetween S T₁ ⊆ G.edgesBetween S T₂ := by
  intro ⟨u, v⟩ huv
  simp only [edgesBetween, Finset.mem_filter, Finset.mem_product] at huv ⊢
  exact ⟨⟨huv.1.1, hT huv.1.2⟩, huv.2⟩

-- ============================================================================
-- Expander definition and mixing lemma
-- ============================================================================

/-- An (n, d, λ)-expander: second singular value of the biadjacency matrix is ≤ λ.
    We state this axiomatically via the expander mixing lemma bound. -/
structure IsExpander (G : BipartiteGraph n d) (lambda : ℝ) : Prop where
  lambda_nonneg : 0 ≤ lambda
  lambda_le_d : lambda ≤ (d : ℝ)
  /-- The expander mixing lemma as the defining property -/
  mixing : ∀ (S T : Finset (Fin n)),
    |(G.edgesBetween S T).card - (d : ℝ) / n * S.card * T.card| ≤
      lambda * Real.sqrt (S.card * T.card)

/-- **Expander Mixing Lemma** (Theorem 2.1 in the paper).
    For an (n, d, λ)-expander and any S ⊆ L, T ⊆ R:
    |E(S,T) - (d/n)|S||T|| ≤ λ√(|S||T|) -/
theorem expanderMixingLemma {G : BipartiteGraph n d} {lambda : ℝ}
    (hG : IsExpander G lambda) (S T : Finset (Fin n)) :
    |(G.edgesBetween S T).card - (d : ℝ) / n * S.card * T.card| ≤
      lambda * Real.sqrt (S.card * T.card) :=
  hG.mixing S T

/-- Lower bound from EML: E(S,T) ≥ (d/n)|S||T| - λ√(|S||T|) -/
theorem expanderMixingLemma_lower {G : BipartiteGraph n d} {lambda : ℝ}
    (hG : IsExpander G lambda) (S T : Finset (Fin n)) :
    (G.edgesBetween S T).card ≥
      (d : ℝ) / n * S.card * T.card - lambda * Real.sqrt (S.card * T.card) := by
  have h := hG.mixing S T
  rw [abs_le] at h
  linarith [h.1]

/-- Upper bound from EML: E(S,T) ≤ (d/n)|S||T| + λ√(|S||T|) -/
theorem expanderMixingLemma_upper {G : BipartiteGraph n d} {lambda : ℝ}
    (hG : IsExpander G lambda) (S T : Finset (Fin n)) :
    (G.edgesBetween S T).card ≤
      (d : ℝ) / n * S.card * T.card + lambda * Real.sqrt (S.card * T.card) := by
  have h := hG.mixing S T
  rw [abs_le] at h
  linarith [h.2]

-- ============================================================================
-- The transpose expander
-- ============================================================================

/-- The transpose of a bipartite graph: swap L and R. -/
def BipartiteGraph.transpose (G : BipartiteGraph n d) : BipartiteGraph n d where
  edge := fun v u => G.edge u v
  edge_dec := fun v u => G.edge_dec u v
  left_reg := G.right_reg
  right_reg := G.left_reg

/-- If G is an (n,d,λ)-expander, so is G^T (same singular values). -/
theorem IsExpander.transpose {G : BipartiteGraph n d} {lambda : ℝ}
    (hG : IsExpander G lambda) : IsExpander G.transpose lambda where
  lambda_nonneg := hG.lambda_nonneg
  lambda_le_d := hG.lambda_le_d
  mixing := by
    intro S T
    -- E_{G^T}(S,T) = E_G(T,S) via the swap bijection (u,v) ↦ (v,u)
    have h_card : (G.transpose.edgesBetween S T).card = (G.edgesBetween T S).card := by
      apply Finset.card_bij (fun p _ => (p.2, p.1))
      · intro ⟨u, v⟩ huv
        simp only [BipartiteGraph.edgesBetween, BipartiteGraph.transpose,
                    Finset.mem_filter, Finset.mem_product] at huv ⊢
        exact ⟨⟨huv.1.2, huv.1.1⟩, huv.2⟩
      · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.2 h.1
      · intro ⟨v, u⟩ hvs
        exact ⟨(u, v), by
          simp only [BipartiteGraph.edgesBetween, BipartiteGraph.transpose,
                      Finset.mem_filter, Finset.mem_product] at hvs ⊢
          exact ⟨⟨hvs.1.2, hvs.1.1⟩, hvs.2⟩, rfl⟩
    -- Rewrite using the cardinality equality and commutativity
    rw [show ((G.transpose.edgesBetween S T).card : ℝ) =
        ((G.edgesBetween T S).card : ℝ) from by exact_mod_cast h_card]
    rw [show (d : ℝ) / ↑n * ↑(S.card) * ↑(T.card) =
        (d : ℝ) / ↑n * ↑(T.card) * ↑(S.card) from by ring]
    rw [show Real.sqrt (↑(S.card) * ↑(T.card)) =
        Real.sqrt (↑(T.card) * ↑(S.card)) from by congr 1; ring]
    exact hG.mixing T S

-- ============================================================================
-- Product-like expansion (Claim 2.2)
-- ============================================================================

/-- The "bad" set: left vertices with < (α-ε)d neighbors in T -/
def BipartiteGraph.badVertices (G : BipartiteGraph n d)
    (T : Finset (Fin n)) (alpha eps : ℝ) : Finset (Fin n) :=
  Finset.univ.filter (fun u => ((G.leftNeighbors u) ∩ T).card < (alpha - eps) * d)

/-- Edge count between S and T equals the sum of per-vertex neighbor counts. -/
theorem BipartiteGraph.edgesBetween_eq_sum (G : BipartiteGraph n d)
    (S T : Finset (Fin n)) :
    (G.edgesBetween S T).card = ∑ u ∈ S, (G.leftNeighbors u ∩ T).card := by
  simp only [edgesBetween, leftNeighbors]
  -- Decompose the edge set as a disjoint union over u ∈ S
  have h_eq : (S ×ˢ T).filter (fun p : Fin n × Fin n => G.edge p.1 p.2) =
      S.biUnion (fun u => (T.filter (G.edge u)).image (Prod.mk u)) := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
               Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hu, hv⟩, he⟩; exact ⟨u, hu, v, ⟨hv, he⟩, rfl, rfl⟩
    · rintro ⟨u', hu', v', ⟨hv', he⟩, rfl, rfl⟩; exact ⟨⟨hu', hv'⟩, he⟩
  rw [h_eq]
  have h_disj : ∀ u₁ ∈ S, ∀ u₂ ∈ S, u₁ ≠ u₂ →
      Disjoint ((T.filter (G.edge u₁)).image (Prod.mk u₁))
               ((T.filter (G.edge u₂)).image (Prod.mk u₂)) := by
    intro u₁ _ u₂ _ h12
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩
    simp only [Finset.mem_image, Finset.mem_filter, Prod.mk.injEq]
    rintro ⟨_, _, rfl, rfl⟩ ⟨_, _, h_eq, _⟩
    exact h12 h_eq.symm
  rw [Finset.card_biUnion h_disj]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)]
  congr 1; ext v
  simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨hv, he⟩ => ⟨he, hv⟩, fun ⟨he, hv⟩ => ⟨hv, he⟩⟩

/-- **Product-like Expansion** (Claim 2.2 in the paper).
    If T ⊆ R with |T| ≥ αn, then the set of left vertices
    with ≥ (α-ε)d neighbors in T has size > (1 - (λ/d)²/ε²)n.

    Proof sketch (following the paper):
    Let S̄ = L \ S be the "bad" set. Vertices in S̄ have > (1-(α-ε))d neighbors
    in T̄ = R \ T. Apply EML to (S̄, T̄):
      (1-(α-ε))d |S̄| < |E(S̄,T̄)| ≤ (d/n)|S̄||T̄| + λ√(|S̄||T̄|)
                                    ≤ (1-α)d|S̄| + λ√(|S̄|n)
    Rearranging: εd|S̄| < λ√(|S̄|n), hence |S̄| < (λ/d)²(1/ε²)n. -/
theorem productLikeExpansion {G : BipartiteGraph n d} {lambda : ℝ}
    (hG : IsExpander G lambda) (hn : 0 < n) (hd : 0 < d)
    {alpha eps : ℝ} (_hα : 0 < alpha) (hε : 0 < eps)
    (T : Finset (Fin n)) (hT : alpha * n ≤ T.card) :
    ∃ S : Finset (Fin n),
      (∀ u ∈ S, ((G.leftNeighbors u) ∩ T).card ≥ (alpha - eps) * d) ∧
      (S.card : ℝ) ≥ (1 - (lambda / d) ^ 2 / eps ^ 2) * n := by
  -- Define S = "good" vertices (complement of badVertices)
  use Finset.univ.filter (fun u => ¬ (u ∈ G.badVertices T alpha eps))
  constructor
  · -- Every u ∈ S has ≥ (α-ε)d neighbors in T (by definition of complement of bad set)
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    simp only [BipartiteGraph.badVertices, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hu
    exact_mod_cast hu
  · -- |S| > (1 - (λ/d)²/ε²)n, equivalently |S̄| < (λ/d)²/ε² · n
    -- Strategy: apply EML to (S̄, T̄) where T̄ = univ \ T, derive the bound.
    --
    -- Key steps of the argument:
    -- 1. Each u ∈ S̄ has < (α-ε)d neighbors in T
    -- 2. So each u ∈ S̄ has > (1-(α-ε))d neighbors in T̄ = univ \ T
    -- 3. Summing: |E(S̄, T̄)| ≥ (1-(α-ε))d · |S̄|    [lower bound on edges]
    -- 4. EML:     |E(S̄, T̄)| ≤ (d/n)|S̄||T̄| + λ√(|S̄|·|T̄|)
    -- 5. |T̄| ≤ (1-α)n (since |T| ≥ αn)
    -- 6. Combining 3,4,5: εd·|S̄| ≤ λ√(|S̄|·n)
    -- 7. Squaring and dividing: |S̄| ≤ (λ/(εd))²·n
    -- 8. |S| = n - |S̄| ≥ (1 - (λ/d)²/ε²)·n
    --
    -- Formal proof via EML on (S̄, T̄)
    set S_bar := G.badVertices T alpha eps with hS_bar_def
    set T_bar := Finset.univ \ T with hT_bar_def
    -- |S̄| ≤ n
    have hS_bar_le_n : S_bar.card ≤ n := by
      calc S_bar.card ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
        _ = Fintype.card (Fin n) := Finset.card_univ
        _ = n := Fintype.card_fin n
    -- |S| = n - |S̄|
    have hS_bar_filter : Finset.univ.filter (fun u => u ∈ S_bar) = S_bar := by
      ext x; simp
    have hS_card : (Finset.univ.filter (fun u => ¬ (u ∈ S_bar))).card = n - S_bar.card := by
      rw [Finset.filter_not, hS_bar_filter,
          Finset.card_sdiff (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin]
    rw [hS_card, Nat.cast_sub hS_bar_le_n]
    -- Goal: ↑n - ↑(#S_bar) ≥ (1 - (λ/d)²/ε²) * ↑n, i.e., ↑#S_bar ≤ (λ/d)²/ε² * ↑n
    suffices h_sbar : (S_bar.card : ℝ) ≤ (lambda / d) ^ 2 / eps ^ 2 * n by linarith
    -- Handle |S̄| = 0: trivially 0 ≤ (λ/d)²/ε² * n
    by_cases hS_bar_zero : S_bar.card = 0
    · simp only [hS_bar_zero, Nat.cast_zero]
      apply mul_nonneg
      · apply div_nonneg (sq_nonneg _) (sq_nonneg _)
      · exact Nat.cast_nonneg' n
    -- S̄ is nonempty: |S̄| > 0
    have hS_bar_pos : (0 : ℝ) < S_bar.card :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS_bar_zero)
    -- The key inequality εd|S̄| < λ√(|S̄|n), obtained by:
    -- (1) edge lower bound from bad vertices: |E(S̄,T̄)| > (1-(α-ε))d|S̄|
    -- (2) EML upper bound: |E(S̄,T̄)| ≤ (d/n)|S̄||T̄| + λ√(|S̄||T̄|)
    -- (3) |T̄| ≤ (1-α)n, √(|S̄||T̄|) ≤ √(|S̄|n)
    -- (4) subtracting: εd|S̄| < λ√(|S̄|n)
    have h_key : eps * ↑d * ↑S_bar.card ≤ lambda * Real.sqrt (↑S_bar.card * ↑n) := by
      -- Step 1: Upper bound on E(S_bar, T) from bad vertex definition.
      have h_bound : ∀ u ∈ S_bar, ((G.leftNeighbors u ∩ T).card : ℝ) ≤ (alpha - eps) * ↑d := by
        intro u hu
        have hu' := hu
        rw [hS_bar_def] at hu'
        simp only [BipartiteGraph.badVertices, Finset.mem_filter, Finset.mem_univ,
                    true_and] at hu'
        exact le_of_lt hu'
      have h_edge_T_sum : (∑ u ∈ S_bar, ((G.leftNeighbors u ∩ T).card : ℝ)) ≤
          (alpha - eps) * ↑d * ↑S_bar.card := by
        calc ∑ u ∈ S_bar, ((G.leftNeighbors u ∩ T).card : ℝ)
            ≤ ∑ _u ∈ S_bar, ((alpha - eps) * ↑d) := Finset.sum_le_sum h_bound
          _ = (alpha - eps) * ↑d * ↑S_bar.card := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
      -- Step 2: Edge count E(S_bar, T) via decomposition lemma.
      have h_E_T : ((G.edgesBetween S_bar T).card : ℝ) ≤
          (alpha - eps) * ↑d * ↑S_bar.card := by
        rw [G.edgesBetween_eq_sum S_bar T]; push_cast; exact h_edge_T_sum
      -- Step 3: Total edges from S_bar = d * |S_bar|.
      have h_E_univ : (G.edgesBetween S_bar Finset.univ).card = d * S_bar.card := by
        rw [G.edgesBetween_eq_sum]
        simp only [Finset.inter_comm, Finset.univ_inter]
        simp only [BipartiteGraph.leftNeighbors]
        rw [Finset.sum_congr rfl (fun u _ => G.left_reg u)]
        rw [Finset.sum_const, smul_eq_mul]; ring
      -- Step 4: Edge partition: E(S_bar, T) + E(S_bar, T_bar) = E(S_bar, univ).
      have h_partition : (G.edgesBetween S_bar T).card + (G.edgesBetween S_bar T_bar).card =
          (G.edgesBetween S_bar Finset.univ).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext ⟨u, v⟩
          simp only [BipartiteGraph.edgesBetween, Finset.mem_filter, Finset.mem_product,
                      Finset.mem_union, Finset.mem_univ, true_and, and_true, hT_bar_def,
                      Finset.mem_sdiff]
          constructor
          · rintro (⟨⟨hu, hv⟩, he⟩ | ⟨⟨hu, hnv⟩, he⟩)
            · exact ⟨hu, he⟩
            · exact ⟨hu, he⟩
          · rintro ⟨hu, he⟩
            by_cases hv : v ∈ T
            · exact Or.inl ⟨⟨hu, hv⟩, he⟩
            · exact Or.inr ⟨⟨hu, hv⟩, he⟩
        · rw [Finset.disjoint_left]; intro ⟨u, v⟩
          simp only [BipartiteGraph.edgesBetween, Finset.mem_filter, Finset.mem_product,
                      hT_bar_def, Finset.mem_sdiff, Finset.mem_univ, true_and]
          intro ⟨⟨_, hv⟩, _⟩ ⟨⟨_, hnv⟩, _⟩; exact hnv hv
      -- Step 5: Lower bound on E(S_bar, T_bar).
      have hp : ((G.edgesBetween S_bar T).card : ℝ) +
          ↑(G.edgesBetween S_bar T_bar).card = ↑d * ↑S_bar.card := by
        exact_mod_cast h_partition.trans h_E_univ
      -- Step 6: EML upper bound on E(S_bar, T_bar).
      have h_eml := expanderMixingLemma_upper hG S_bar T_bar
      -- Step 7: Bound |T_bar| ≤ (1-α)n and ≤ n.
      have hn_pos : (0 : ℝ) < ↑n := Nat.cast_pos.mpr hn
      have hT_bar_le_n : (T_bar.card : ℝ) ≤ ↑n := by
        exact_mod_cast Finset.card_le_card (Finset.subset_univ T_bar)
            |>.trans_eq (Finset.card_univ.trans (Fintype.card_fin n))
      have hT_bar_le : (T_bar.card : ℝ) ≤ (1 - alpha) * ↑n := by
        have hT_le : T.card ≤ n := Finset.card_le_card (Finset.subset_univ _)
            |>.trans_eq (Finset.card_univ.trans (Fintype.card_fin n))
        rw [hT_bar_def, Finset.card_sdiff (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_fin]
        rw [Nat.cast_sub hT_le]; linarith
      -- Step 8: (d/n)|S_bar||T_bar| ≤ (1-α)d|S_bar|.
      have h_main_bound : (↑d / ↑n) * ↑S_bar.card * ↑T_bar.card ≤
          (1 - alpha) * ↑d * ↑S_bar.card := by
        calc (↑d / ↑n) * ↑S_bar.card * ↑T_bar.card
            ≤ ↑d / ↑n * ↑S_bar.card * ((1 - alpha) * ↑n) :=
              mul_le_mul_of_nonneg_left hT_bar_le (by positivity)
          _ = (1 - alpha) * ↑d * ↑S_bar.card := by field_simp; ring
      -- √(|S_bar|·|T_bar|) ≤ √(|S_bar|·n)
      have h_sqrt_le : Real.sqrt (↑S_bar.card * ↑T_bar.card) ≤
          Real.sqrt (↑S_bar.card * ↑n) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hT_bar_le_n (Nat.cast_nonneg' S_bar.card))
      -- Final: (1-α+ε)d|S̄| ≤ E ≤ (1-α)d|S̄| + λ√(|S̄|n)  ⟹  εd|S̄| ≤ λ√(|S̄|n)
      have h_lambda_nn := hG.lambda_nonneg
      linarith [le_trans h_eml (add_le_add h_main_bound
                  (mul_le_mul_of_nonneg_left h_sqrt_le h_lambda_nn))]
    -- Square both sides and simplify: from εd|S̄| ≤ λ√(|S̄|n), derive ε²d²|S̄| ≤ λ²n
    have h_lhs_nn : (0 : ℝ) ≤ eps * ↑d * ↑S_bar.card := by positivity
    have h_rhs_nn : (0 : ℝ) ≤ ↑S_bar.card * ↑n := by positivity
    have h_div : eps ^ 2 * ↑d ^ 2 * ↑S_bar.card ≤ lambda ^ 2 * ↑n := by
      have h1 := mul_self_le_mul_self h_lhs_nn h_key
      have h2 : Real.sqrt (↑S_bar.card * ↑n) * Real.sqrt (↑S_bar.card * ↑n) =
          ↑S_bar.card * ↑n := Real.mul_self_sqrt h_rhs_nn
      nlinarith [hS_bar_pos, h1, h2]
    -- Rearrange to |S̄| ≤ (λ/d)²/ε² · n
    have goal_eq : (lambda / ↑d) ^ 2 / eps ^ 2 * ↑n =
        lambda ^ 2 * ↑n / (↑d ^ 2 * eps ^ 2) := by ring
    rw [goal_eq, le_div_iff₀ (by positivity : (0 : ℝ) < ↑d ^ 2 * eps ^ 2)]
    nlinarith

/-- Symmetric version: if S ⊆ L with |S| ≥ αn, then most right vertices
    have ≥ (α-ε)d neighbors in S. Follows by applying the first part to G^T. -/
theorem productLikeExpansion_right {G : BipartiteGraph n d} {lambda : ℝ}
    (hG : IsExpander G lambda) (hn : 0 < n) (hd : 0 < d)
    {alpha eps : ℝ} (hα : 0 < alpha) (hε : 0 < eps)
    (S : Finset (Fin n)) (hS : alpha * n ≤ S.card) :
    ∃ T : Finset (Fin n),
      (∀ v ∈ T, ((G.rightNeighbors v) ∩ S).card ≥ (alpha - eps) * d) ∧
      (T.card : ℝ) ≥ (1 - (lambda / d) ^ 2 / eps ^ 2) * n := by
  -- Apply productLikeExpansion to G^T with S playing the role of the right subset.
  -- G^T is also an (n,d,λ)-expander by IsExpander.transpose.
  have hGT := hG.transpose
  obtain ⟨T, hT_good, hT_size⟩ := productLikeExpansion hGT hn hd hα hε S hS
  use T
  constructor
  · intro v hv
    have h_good := hT_good v hv
    have h_eq : G.transpose.leftNeighbors v = G.rightNeighbors v := by
      ext u
      simp only [BipartiteGraph.leftNeighbors, BipartiteGraph.rightNeighbors,
                  BipartiteGraph.transpose, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [h_eq] at h_good
    exact h_good
  · exact hT_size

end QAEL
