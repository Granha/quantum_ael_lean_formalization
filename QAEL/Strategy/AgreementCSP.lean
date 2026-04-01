import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import QAEL.Prelim.Expander
import QAEL.Prelim.CSP
import QAEL.Prelim.WeakRegularity
import QAEL.Prelim.Factor

/-!
# Agreement CSPs on Expanders

Formalization of agreement CSPs arising from local list decoding,
the value decomposition via weak regularity, and the factor-controlled
approximation of CSP values.

## Main definitions
- `AgreementCSPOnExpander`: Agreement CSP with factors from weak regularity
- `valRect_factor_approx`: The rectangle value depends only on per-atom distributions
- `ProjectionConsistentCSP`: π-consistent CSP (Definition 3.3)

## References
- Section 2 (Agreement CSPs and Abstract Candidate-Generation) (v52: §3→§2)
-/

open Finset BigOperators

noncomputable section

namespace QAEL

variable {n d : ℕ}

-- ============================================================================
-- Agreement CSP with weak regularity data
-- ============================================================================

/-- An agreement CSP on an expander, equipped with factors from weak regularity.
    This packages the CSP together with the decomposition data from Theorem 2.6. -/
structure AgreementCSPOnExpander (n d ell : ℕ) where
  /-- The underlying bipartite expander -/
  graph : BipartiteGraph n d
  /-- Spectral parameter -/
  lambda : ℝ
  /-- Expansion property -/
  isExpander : IsExpander graph lambda
  /-- The CSP instance -/
  csp : TwoCSP n d ell
  /-- The CSP is defined on the same graph -/
  csp_graph : csp.graph = graph
  /-- Weak regularity parameter -/
  gamma : ℝ
  /-- Positivity of gamma -/
  gamma_pos : 0 < gamma
  /-- Weak regularity decompositions: one per label pair α ∈ [ℓ]² -/
  decomps : Fin ell → Fin ell → WeakRegDecomp n
  /-- Each decomposition has O(1/γ²) terms -/
  decomps_bound : ∀ a b, ((decomps a b).p : ℝ) ≤ 4 / gamma ^ 2
  /-- Each decomposition approximates its indicator within γ·nd -/
  decomps_approx : ∀ a b (f : CutFunction n),
    |innerProd (fun u v => constraintIndicator csp a b u v - (decomps a b).eval u v)
      (fun u v => f.eval u v)| ≤ gamma * (n * d)
  /-- Left factor from the cut functions of all decompositions -/
  factorL : Factor (Fin n)
  /-- Right factor from the cut functions of all decompositions -/
  factorR : Factor (Fin n)
  /-- Factor has bounded number of atoms -/
  factorL_bound : factorL.numAtoms ≤ 2 ^ Nat.ceil (4 * ell ^ 2 / gamma ^ 2)
  /-- Left factor is built from the decomposition left cut sets:
      elements in the same atom have identical membership in every left cut set.
      This ensures that each cut set S_t is a union of factorL atoms. -/
  factorL_from_decomps : ∀ (a b : Fin ell) (t : Fin (decomps a b).p) (u v : Fin n),
    factorL.atomIndex u = factorL.atomIndex v →
    (u ∈ ((decomps a b).cuts t).S ↔ v ∈ ((decomps a b).cuts t).S)
  /-- Right factor is built from the decomposition right cut sets:
      elements in the same atom have identical membership in every right cut set. -/
  factorR_from_decomps : ∀ (a b : Fin ell) (t : Fin (decomps a b).p) (u v : Fin n),
    factorR.atomIndex u = factorR.atomIndex v →
    (u ∈ ((decomps a b).cuts t).T ↔ v ∈ ((decomps a b).cuts t).T)

-- ============================================================================
-- Cut function for an assignment restricted to a rectangle
-- ============================================================================

/-- The cut function for assignment x, label pair (a, b_label), rectangle (S, T):
    1_{S ∩ x⁻¹_L(a)} ⊗ 1_{T ∩ x⁻¹_R(b_label)} -/
def assignmentCut {n ell : ℕ} (x : Assignment n ell)
    (a b_label : Fin ell) (S T : Finset (Fin n)) : CutFunction n where
  S := S.filter (fun u => x.left u = a)
  T := T.filter (fun v => x.right v = b_label)

-- ============================================================================
-- Bridge: valRect as a real-valued sum of inner products
-- ============================================================================

/-- The valRect decomposition cast to ℝ: val_{S,T}(I,x) expressed as a sum of
    ℝ-valued products of constraint indicators and assignment-cut evaluations. -/
theorem valRect_decomposition_real {n d ell : ℕ} (I : TwoCSP n d ell)
    (x : Assignment n ell) (S T : Finset (Fin n)) :
    (I.valRect x S T : ℝ) = ∑ a : Fin ell, ∑ b_label : Fin ell,
      innerProd (fun u v => ↑(constraintIndicator I a b_label u v))
               (fun u v => (assignmentCut x a b_label S T).eval u v) := by
  -- Use the ℕ decomposition theorem and cast to ℝ
  have h_nat := I.valRect_decomposition x S T
  -- Cast to ℝ, pushing Nat.cast through sums, products, and if-then-else
  have h_cast : (I.valRect x S T : ℝ) = ∑ a : Fin ell, ∑ b_label : Fin ell,
    (∑ u : Fin n, ∑ v : Fin n,
      (↑(constraintIndicator I a b_label u v) : ℝ) *
      (if u ∈ S ∧ x.left u = a then (1:ℝ) else 0) *
      (if v ∈ T ∧ x.right v = b_label then (1:ℝ) else 0)) := by
    exact_mod_cast h_nat
  rw [h_cast]
  -- Now match the summands with the innerProd form
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b_label _
  simp only [innerProd, assignmentCut, CutFunction.eval, Finset.mem_filter]
  apply Finset.sum_congr rfl; intro u _
  apply Finset.sum_congr rfl; intro v _
  -- Product of two indicators = single indicator of conjunction
  by_cases h1 : u ∈ S ∧ x.left u = a <;>
    by_cases h2 : v ∈ T ∧ x.right v = b_label <;> simp [h1, h2]

-- ============================================================================
-- Key lemma: WR inner product depends only on per-atom label counts
-- ============================================================================

/-- When S_t is a union of B-atoms, |S_t ∩ S.filter(f·=a)| depends only on per-atom counts. -/
private lemma inter_filter_card_eq_of_atom_union {n ell : ℕ}
    (B : Factor (Fin n)) (S_t S : Finset (Fin n))
    (f g : Fin n → Fin ell) (a : Fin ell)
    (h_atoms : ∀ u v : Fin n, B.atomIndex u = B.atomIndex v → (u ∈ S_t ↔ v ∈ S_t))
    (h_counts : ∀ (i : Fin B.numAtoms),
      (S.filter fun u => B.atomIndex u = i ∧ f u = a).card =
      (S.filter fun u => B.atomIndex u = i ∧ g u = a).card) :
    (S_t ∩ (S.filter fun u => f u = a)).card =
    (S_t ∩ (S.filter fun u => g u = a)).card := by
  -- Both sides can be rewritten as S.filter (fun u => u ∈ S_t ∧ f/g u = a)
  have h_eq_f : S_t ∩ (S.filter fun u => f u = a) = S.filter fun u => u ∈ S_t ∧ f u = a := by
    ext u; simp [Finset.mem_inter, Finset.mem_filter]; tauto
  have h_eq_g : S_t ∩ (S.filter fun u => g u = a) = S.filter fun u => u ∈ S_t ∧ g u = a := by
    ext u; simp [Finset.mem_inter, Finset.mem_filter]; tauto
  rw [h_eq_f, h_eq_g]
  -- Decompose by atoms: both cardinalities = ∑ i, |S.filter (atomIndex=i ∧ u∈S_t ∧ label=a)|
  have h_decomp : ∀ (pred : Fin n → Prop) [DecidablePred pred],
    (S.filter pred).card = ∑ i : Fin B.numAtoms,
      (S.filter fun u => B.atomIndex u = i ∧ pred u).card := by
    intro pred _
    -- Partition S by atoms via biUnion
    have h_partition : S = Finset.univ.biUnion fun i : Fin B.numAtoms =>
        S.filter fun u => B.atomIndex u = i := by
      ext u
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and]
      constructor
      · intro huS; exact ⟨B.atomIndex u, huS, rfl⟩
      · intro ⟨_, huS, _⟩; exact huS
    -- Filtered sets are disjoint
    have h_disj : ∀ i j : Fin B.numAtoms, i ≠ j →
        Disjoint (S.filter fun u => B.atomIndex u = i)
                 (S.filter fun u => B.atomIndex u = j) := by
      intro i j hij
      rw [Finset.disjoint_filter]
      intro u _ hi hj
      exact hij (hi.symm.trans hj)
    -- Use biUnion decomposition
    have h_filtered : (S.filter pred) = Finset.univ.biUnion fun i : Fin B.numAtoms =>
        S.filter fun u => B.atomIndex u = i ∧ pred u := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · intro ⟨huS, hpred⟩; exact ⟨B.atomIndex u, huS, rfl, hpred⟩
      · intro ⟨_, huS, _, hpred⟩; exact ⟨huS, hpred⟩
    rw [h_filtered]
    -- Apply Finset.card_biUnion with a pairwise disjointness proof
    have h_disj' : ∀ i ∈ (Finset.univ : Finset (Fin B.numAtoms)),
        ∀ j ∈ Finset.univ, i ≠ j →
        Disjoint (S.filter fun u => B.atomIndex u = i ∧ pred u)
                 (S.filter fun u => B.atomIndex u = j ∧ pred u) := by
      intro i _ j _ hij
      rw [Finset.disjoint_filter]
      intro u _ ⟨hi, _⟩ ⟨hj, _⟩
      exact hij (hi.symm.trans hj)
    rw [Finset.card_biUnion h_disj']
  rw [h_decomp]
  rw [h_decomp]
  -- Now both are ∑_i with the same cardinality by h_counts
  apply Finset.sum_congr rfl
  intro i _
  -- For each i, if S_t intersects atom i then it contains all of atom i (by h_atoms)
  -- so the filter simplifies to the counts, which are equal by h_counts
  by_cases h_exists : ∃ u : Fin n, B.atomIndex u = i ∧ u ∈ S_t
  · -- All elements of atom i are in S_t by h_atoms
    obtain ⟨u₀, hu₀i, hu₀St⟩ := h_exists
    have h_atom_in_St : ∀ u : Fin n, B.atomIndex u = i → u ∈ S_t := by
      intro u hui
      exact (h_atoms u u₀ (hui.trans hu₀i.symm)).mpr hu₀St
    -- So the filter (u ∈ S_t ∧ ...) simplifies to just the label condition
    have h_eq_f' : S.filter fun u => B.atomIndex u = i ∧ u ∈ S_t ∧ f u = a =
                   S.filter fun u => B.atomIndex u = i ∧ f u = a := by
      apply Finset.filter_congr
      intro u _
      constructor
      · intro ⟨hui, huSt, hfu⟩; exact ⟨hui, hfu⟩
      · intro ⟨hui, hfu⟩; exact ⟨hui, h_atom_in_St u hui, hfu⟩
    have h_eq_g' : S.filter fun u => B.atomIndex u = i ∧ u ∈ S_t ∧ g u = a =
                   S.filter fun u => B.atomIndex u = i ∧ g u = a := by
      apply Finset.filter_congr
      intro u _
      constructor
      · intro ⟨hui, huSt, hgu⟩; exact ⟨hui, hgu⟩
      · intro ⟨hui, hgu⟩; exact ⟨hui, h_atom_in_St u hui, hgu⟩
    rw [h_eq_f', h_eq_g']
    exact h_counts i
  · -- No element of atom i is in S_t, so both filters are empty
    push_neg at h_exists
    have h_empty_f : S.filter (fun u => B.atomIndex u = i ∧ u ∈ S_t ∧ f u = a) = ∅ := by
      ext u; constructor
      · intro hu
        rw [Finset.mem_filter] at hu
        exact absurd hu.2.2.1 (h_exists u hu.2.1)
      · intro hu; exact absurd hu (Finset.not_mem_empty u)
    have h_empty_g : S.filter (fun u => B.atomIndex u = i ∧ u ∈ S_t ∧ g u = a) = ∅ := by
      ext u; constructor
      · intro hu
        rw [Finset.mem_filter] at hu
        exact absurd hu.2.2.1 (h_exists u hu.2.1)
      · intro hu; exact absurd hu (Finset.not_mem_empty u)
    rw [h_empty_f, h_empty_g]

/-- For a single WR decomposition term k_t · (1_{S_t} ⊗ 1_{T_t}), the inner
    product with a cut function 1_{S'} ⊗ 1_{T'} is |S_t ∩ S'| · |T_t ∩ T'|.
    If S_t is a union of factorL atoms, then |S_t ∩ S'| depends only on per-atom
    counts of S'. -/
private theorem cut_inner_product_eq {n : ℕ}
    (S_t T_t S' T' : Finset (Fin n)) :
    innerProd (fun u v => (CutFunction.mk S_t T_t).eval u v)
              (fun u v => (CutFunction.mk S' T').eval u v)
    = ↑(S_t ∩ S').card * ↑(T_t ∩ T').card := by
  -- Unfold definitions
  simp only [innerProd, CutFunction.eval]
  dsimp only
  -- Factor the product of indicators:
  -- (if u∈S_t∧v∈T_t then 1 else 0) * (if u∈S'∧v∈T' then 1 else 0)
  -- = (if u∈S_t∩S' then 1 else 0) * (if v∈T_t∩T' then 1 else 0)
  have h_prod : ∀ u v : Fin n,
      (if u ∈ S_t ∧ v ∈ T_t then (1:ℝ) else 0) * (if u ∈ S' ∧ v ∈ T' then 1 else 0) =
      (if u ∈ S_t ∩ S' then (1:ℝ) else 0) * (if v ∈ T_t ∩ T' then 1 else 0) := by
    intro u v; simp only [Finset.mem_inter]
    by_cases h1 : u ∈ S_t <;> by_cases h2 : u ∈ S' <;>
      by_cases h3 : v ∈ T_t <;> by_cases h4 : v ∈ T' <;> simp [*]
  simp_rw [h_prod, ← Finset.mul_sum, ← Finset.sum_mul]
  -- Each indicator sum equals the cardinality
  have h_card : ∀ (A : Finset (Fin n)),
      (∑ u : Fin n, if u ∈ A then (1:ℝ) else 0) = ↑A.card := by
    intro A
    rw [← Finset.sum_filter]
    have : Finset.univ.filter (· ∈ A) = A := by ext x; simp
    rw [this, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [h_card, h_card]

/-- The WR-approximated value for a single label pair depends only on the
    per-atom label distributions on factorL (for left) and factorR (for right).
    This is the core invariance lemma. -/
theorem wr_inner_product_invariant {n d ell : ℕ}
    (A : AgreementCSPOnExpander n d ell)
    (x x' : Assignment n ell)
    (S T : Finset (Fin n))
    (a b_label : Fin ell)
    (h_same_distL : ∀ (i : Fin A.factorL.numAtoms) (a : Fin ell),
      (S.filter fun u => A.factorL.atomIndex u = i ∧ x.left u = a).card =
      (S.filter fun u => A.factorL.atomIndex u = i ∧ x'.left u = a).card)
    (h_same_distR : ∀ (i : Fin A.factorR.numAtoms) (b : Fin ell),
      (T.filter fun v => A.factorR.atomIndex v = i ∧ x.right v = b).card =
      (T.filter fun v => A.factorR.atomIndex v = i ∧ x'.right v = b).card) :
    innerProd (fun u v => (A.decomps a b_label).eval u v)
              (fun u v => (assignmentCut x a b_label S T).eval u v)
  = innerProd (fun u v => (A.decomps a b_label).eval u v)
              (fun u v => (assignmentCut x' a b_label S T).eval u v) := by
  -- h.eval u v = Σ_t k_t · cutEval(S_t, T_t, u, v)
  -- ⟨h, cut_x⟩ = Σ_t k_t · |S_t ∩ S ∩ x⁻¹(a)| · |T_t ∩ T ∩ x⁻¹(b)|
  --
  -- By factorL_from_decomps: S_t is a union of factorL atoms, so
  --   |S_t ∩ S ∩ x⁻¹(a)| = Σ_{atoms i ⊆ S_t} |{u ∈ S : atomIndex u = i, x.left u = a}|
  -- By h_same_distL: these per-atom counts are the same for x and x'.
  -- Similarly for T_t and factorR via h_same_distR.

  let h := A.decomps a b_label

  -- Step 1: Unfold both innerProds into sum form
  show ∑ u : Fin n, ∑ v : Fin n,
    (∑ t : Fin h.p, h.coeffs t * (h.cuts t).eval u v) *
    ((assignmentCut x a b_label S T).eval u v) =
    ∑ u : Fin n, ∑ v : Fin n,
    (∑ t : Fin h.p, h.coeffs t * (h.cuts t).eval u v) *
    ((assignmentCut x' a b_label S T).eval u v)

  -- Step 2: Distribute the product into the sum
  simp_rw [Finset.sum_mul]

  -- Step 3: Reorder sums: ∑_u ∑_v ∑_t → ∑_t ∑_u ∑_v (on both sides)
  -- First swap inner two sums (v ↔ t), then outer two (u ↔ t)
  conv_lhs => arg 2; ext u; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => arg 2; ext u; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]

  -- Step 4: Apply cut_inner_product_eq to each term
  apply Finset.sum_congr rfl
  intro t _

  -- For term t: ∑_{u,v} (k_t * cut_t(u,v)) * cut_assign(u,v)
  -- = k_t · ∑_{u,v} cut_t(u,v) * cut_assign(u,v)
  simp_rw [mul_assoc, ← Finset.mul_sum]
  -- Now goal: h.coeffs t * (∑∑ eval * eval_x) = h.coeffs t * (∑∑ eval * eval_x')
  congr 1

  -- Now use cut_inner_product_eq
  have h_cut_eq : ∑ u : Fin n, ∑ v : Fin n,
      (h.cuts t).eval u v * ((assignmentCut x a b_label S T).eval u v) =
      ↑(((h.cuts t).S) ∩ (S.filter fun u => x.left u = a)).card *
      ↑(((h.cuts t).T) ∩ (T.filter fun v => x.right v = b_label)).card := by
    have := cut_inner_product_eq ((h.cuts t).S) ((h.cuts t).T)
                                  (S.filter fun u => x.left u = a)
                                  (T.filter fun v => x.right v = b_label)
    simp only [innerProd] at this
    simp only [CutFunction.eval, assignmentCut] at this
    exact this

  have h_cut_eq' : ∑ u : Fin n, ∑ v : Fin n,
      (h.cuts t).eval u v * ((assignmentCut x' a b_label S T).eval u v) =
      ↑(((h.cuts t).S) ∩ (S.filter fun u => x'.left u = a)).card *
      ↑(((h.cuts t).T) ∩ (T.filter fun v => x'.right v = b_label)).card := by
    have := cut_inner_product_eq ((h.cuts t).S) ((h.cuts t).T)
                                  (S.filter fun u => x'.left u = a)
                                  (T.filter fun v => x'.right v = b_label)
    simp only [innerProd] at this
    simp only [CutFunction.eval, assignmentCut] at this
    exact this

  rw [h_cut_eq, h_cut_eq']

  -- Step 5: Show cardinalities are equal using inter_filter_card_eq_of_atom_union
  have h_eq_L := inter_filter_card_eq_of_atom_union A.factorL ((h.cuts t).S) S
                   x.left x'.left a
                   (fun u v => A.factorL_from_decomps a b_label t u v)
                   (fun i => h_same_distL i a)
  have h_eq_R := inter_filter_card_eq_of_atom_union A.factorR ((h.cuts t).T) T
                   x.right x'.right b_label
                   (fun u v => A.factorR_from_decomps a b_label t u v)
                   (fun i => h_same_distR i b_label)
  simp only [h_eq_L, h_eq_R]

-- ============================================================================
-- Value approximation via factors
-- ============================================================================

/-- The existence of an intermediate WR-approximated value m such that both
    val(x) and val(x') are within ℓ²γnd of m. -/
theorem valRect_intermediate_value_exists {n d ell : ℕ}
    (A : AgreementCSPOnExpander n d ell)
    (x : Assignment n ell) (x' : Assignment n ell)
    (S T : Finset (Fin n))
    (h_same_distL : ∀ (i : Fin A.factorL.numAtoms) (a : Fin ell),
      (S.filter fun u => A.factorL.atomIndex u = i ∧ x.left u = a).card =
      (S.filter fun u => A.factorL.atomIndex u = i ∧ x'.left u = a).card)
    (h_same_distR : ∀ (i : Fin A.factorR.numAtoms) (b : Fin ell),
      (T.filter fun v => A.factorR.atomIndex v = i ∧ x.right v = b).card =
      (T.filter fun v => A.factorR.atomIndex v = i ∧ x'.right v = b).card) :
    ∃ m : ℝ,
      |↑(A.csp.valRect x S T) - m| ≤ ↑ell ^ 2 * A.gamma * (↑n * ↑d) ∧
      |↑(A.csp.valRect x' S T) - m| ≤ ↑ell ^ 2 * A.gamma * (↑n * ↑d) := by
  -- Define the intermediate value m as the WR-approximated CSP value:
  --   m := Σ_{(a,b)} ⟨h_{(a,b)}, cut_{x,a,b}⟩
  -- Since m(x) = m(x') by wr_inner_product_invariant, we can use either x.
  set m : ℝ := ∑ a : Fin ell, ∑ b_label : Fin ell,
    innerProd (fun u v => (A.decomps a b_label).eval u v)
             (fun u v => (assignmentCut x a b_label S T).eval u v)
  -- m is the same for x and x':
  have hm_eq : m = ∑ a : Fin ell, ∑ b_label : Fin ell,
      innerProd (fun u v => (A.decomps a b_label).eval u v)
               (fun u v => (assignmentCut x' a b_label S T).eval u v) := by
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b_label _
    exact wr_inner_product_invariant A x x' S T a b_label h_same_distL h_same_distR
  refine ⟨m, ?_, ?_⟩
  · -- Bound 1: |↑(valRect x S T) - m| ≤ ℓ²γnd
    -- By valRect_decomposition_real:
    --   ↑(valRect x S T) = Σ_{a,b} ⟨↑g_{a,b}, cut_{x,a,b}⟩
    -- So val - m = Σ_{a,b} ⟨↑g_{a,b} - h_{a,b}, cut_{x,a,b}⟩
    -- Each |⟨↑g - h, cut⟩| = |⟨g - h, cut⟩| ≤ γnd by decomps_approx
    --   (since cut_{x,a,b} is a CutFunction: assignmentCut x a b S T)
    -- Triangle: |Σ| ≤ Σ|·| ≤ ℓ² · γnd
    -- The ℓ² comes from |Fin ell × Fin ell| = ell².
    rw [valRect_decomposition_real]
    -- val - m = Σ_{a,b} [⟨↑g, cut⟩ - ⟨h, cut⟩]
    have h_diff : (∑ a : Fin ell, ∑ b_label : Fin ell,
        innerProd (fun u v => ↑(constraintIndicator A.csp a b_label u v))
                 (fun u v => (assignmentCut x a b_label S T).eval u v)) - m =
      ∑ a : Fin ell, ∑ b_label : Fin ell,
        innerProd (fun u v =>
          ↑(constraintIndicator A.csp a b_label u v) -
          (A.decomps a b_label).eval u v)
        (fun u v => (assignmentCut x a b_label S T).eval u v) := by
      simp only [m, ← Finset.sum_sub_distrib]
      congr 1; ext a; congr 1; ext b_label
      simp only [innerProd]
      rw [← Finset.sum_sub_distrib]
      congr 1; ext u
      rw [← Finset.sum_sub_distrib]
      congr 1; ext v
      ring
    rw [h_diff]
    -- Now bound |Σ_{a,b} ⟨g-h, cut⟩| ≤ Σ_{a,b} |⟨g-h, cut⟩| ≤ ℓ² · γnd
    calc |∑ a : Fin ell, ∑ b_label : Fin ell,
          innerProd (fun u v =>
            ↑(constraintIndicator A.csp a b_label u v) -
            (A.decomps a b_label).eval u v)
          (fun u v => (assignmentCut x a b_label S T).eval u v)|
        ≤ ∑ a : Fin ell, |∑ b_label : Fin ell,
          innerProd (fun u v =>
            ↑(constraintIndicator A.csp a b_label u v) -
            (A.decomps a b_label).eval u v)
          (fun u v => (assignmentCut x a b_label S T).eval u v)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : Fin ell, ∑ b_label : Fin ell,
          |innerProd (fun u v =>
            ↑(constraintIndicator A.csp a b_label u v) -
            (A.decomps a b_label).eval u v)
          (fun u v => (assignmentCut x a b_label S T).eval u v)| := by
        apply Finset.sum_le_sum; intro a _
        exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a : Fin ell, ∑ _b_label : Fin ell, A.gamma * (↑n * ↑d) := by
        apply Finset.sum_le_sum; intro a _
        apply Finset.sum_le_sum; intro b_label _
        -- Each error term ≤ γnd by decomps_approx applied to assignmentCut
        exact A.decomps_approx a b_label (assignmentCut x a b_label S T)
      _ = ↑ell ^ 2 * A.gamma * (↑n * ↑d) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                    nsmul_eq_mul, Nat.cast_pow]
        ring
  · -- Bound 2: |↑(valRect x' S T) - m| ≤ ℓ²γnd
    -- Identical to bound 1, using m = m(x') from hm_eq.
    rw [hm_eq, valRect_decomposition_real]
    have h_diff : (∑ a : Fin ell, ∑ b_label : Fin ell,
        innerProd (fun u v => ↑(constraintIndicator A.csp a b_label u v))
                 (fun u v => (assignmentCut x' a b_label S T).eval u v)) -
      (∑ a : Fin ell, ∑ b_label : Fin ell,
        innerProd (fun u v => (A.decomps a b_label).eval u v)
                 (fun u v => (assignmentCut x' a b_label S T).eval u v)) =
      ∑ a : Fin ell, ∑ b_label : Fin ell,
        innerProd (fun u v =>
          ↑(constraintIndicator A.csp a b_label u v) -
          (A.decomps a b_label).eval u v)
        (fun u v => (assignmentCut x' a b_label S T).eval u v) := by
      simp only [← Finset.sum_sub_distrib]
      congr 1; ext a; congr 1; ext b_label
      simp only [innerProd]
      rw [← Finset.sum_sub_distrib]
      congr 1; ext u
      rw [← Finset.sum_sub_distrib]
      congr 1; ext v
      ring
    rw [h_diff]
    calc |∑ a : Fin ell, ∑ b_label : Fin ell,
          innerProd (fun u v =>
            ↑(constraintIndicator A.csp a b_label u v) -
            (A.decomps a b_label).eval u v)
          (fun u v => (assignmentCut x' a b_label S T).eval u v)|
        ≤ ∑ a : Fin ell, |∑ b_label : Fin ell,
          innerProd (fun u v =>
            ↑(constraintIndicator A.csp a b_label u v) -
            (A.decomps a b_label).eval u v)
          (fun u v => (assignmentCut x' a b_label S T).eval u v)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : Fin ell, ∑ b_label : Fin ell,
          |innerProd (fun u v =>
            ↑(constraintIndicator A.csp a b_label u v) -
            (A.decomps a b_label).eval u v)
          (fun u v => (assignmentCut x' a b_label S T).eval u v)| := by
        apply Finset.sum_le_sum; intro a _
        exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a : Fin ell, ∑ _b_label : Fin ell, A.gamma * (↑n * ↑d) := by
        apply Finset.sum_le_sum; intro a _
        apply Finset.sum_le_sum; intro b_label _
        exact A.decomps_approx a b_label (assignmentCut x' a b_label S T)
      _ = ↑ell ^ 2 * A.gamma * (↑n * ↑d) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                    nsmul_eq_mul, Nat.cast_pow]
        ring

/-- **Value decomposition via factors** (Eq. 3.4 in the paper):
    Up to ℓ²γnd additive slack, val_{S,T}(I, x) depends only on
    the per-atom label distributions of x on B_{L|S} and B_{R|T}. -/
theorem valRect_factor_approx {n d ell : ℕ}
    (A : AgreementCSPOnExpander n d ell)
    (x : Assignment n ell) (x' : Assignment n ell)
    (S T : Finset (Fin n))
    (h_same_distL : ∀ (i : Fin A.factorL.numAtoms) (a : Fin ell),
      (S.filter fun u => A.factorL.atomIndex u = i ∧ x.left u = a).card =
      (S.filter fun u => A.factorL.atomIndex u = i ∧ x'.left u = a).card)
    (h_same_distR : ∀ (i : Fin A.factorR.numAtoms) (b : Fin ell),
      (T.filter fun v => A.factorR.atomIndex v = i ∧ x.right v = b).card =
      (T.filter fun v => A.factorR.atomIndex v = i ∧ x'.right v = b).card) :
    |(A.csp.valRect x S T : ℝ) - A.csp.valRect x' S T| ≤
      2 * ell ^ 2 * A.gamma * (n * d) := by
  suffices h : ∃ m : ℝ,
      |↑(A.csp.valRect x S T) - m| ≤ ↑ell ^ 2 * A.gamma * (↑n * ↑d) ∧
      |↑(A.csp.valRect x' S T) - m| ≤ ↑ell ^ 2 * A.gamma * (↑n * ↑d) by
    obtain ⟨m, hx, hx'⟩ := h
    have h_split : (↑(A.csp.valRect x S T) : ℝ) - ↑(A.csp.valRect x' S T) =
        (↑(A.csp.valRect x S T) - m) + (m - ↑(A.csp.valRect x' S T)) := by ring
    calc |(↑(A.csp.valRect x S T) : ℝ) - ↑(A.csp.valRect x' S T)|
        = |(↑(A.csp.valRect x S T) - m) + (m - ↑(A.csp.valRect x' S T))| :=
          congr_arg abs h_split
      _ ≤ |↑(A.csp.valRect x S T) - m| + |m - ↑(A.csp.valRect x' S T)| :=
          abs_add _ _
      _ ≤ ↑ell ^ 2 * A.gamma * (↑n * ↑d) + ↑ell ^ 2 * A.gamma * (↑n * ↑d) := by
          linarith [abs_sub_comm m ↑(A.csp.valRect x' S T)]
      _ = 2 * ↑ell ^ 2 * A.gamma * (↑n * ↑d) := by ring
  exact valRect_intermediate_value_exists A x x' S T h_same_distL h_same_distR

-- ============================================================================
-- Projection-consistent CSPs
-- ============================================================================

/-- Projection-consistent agreement CSP (Definition 3.3):
    A CSP is π-consistent if constraint satisfaction depends only on
    the projected labels π(a), π(b). -/
structure ProjectionConsistentCSP (n d ell : ℕ) (sigma_size : ℕ) extends
    AgreementCSPOnExpander n d ell where
  /-- The projection map π : D → Σ (surjective) -/
  proj : Fin ell → Fin sigma_size
  /-- π is surjective -/
  proj_surj : Function.Surjective proj
  /-- π-consistency: satisfaction depends only on projected labels. -/
  proj_consistent : ∀ u v : Fin n, ∀ a b a' b' : Fin ell,
    proj a = proj a' → proj b = proj b' →
    (csp.constraint u v a b ↔ csp.constraint u v a' b')

/-- The projected instance B̄: same graph, same constraint structure,
    but over the coarser alphabet Σ. -/
def ProjectionConsistentCSP.projectedCSP {n d ell sigma_size : ℕ}
    (P : ProjectionConsistentCSP n d ell sigma_size) :
    TwoCSP n d sigma_size where
  graph := P.graph
  constraint := fun u v σ τ =>
    ∃ a b : Fin ell, P.proj a = σ ∧ P.proj b = τ ∧ P.csp.constraint u v a b
  constraint_dec := fun u v σ τ => by
    apply Fintype.decidableExistsFintype

/-- For a π-consistent CSP, val(I, x) = val(Ī, π∘x). -/
theorem ProjectionConsistentCSP.val_eq_projected {n d ell sigma_size : ℕ}
    (P : ProjectionConsistentCSP n d ell sigma_size)
    (x : Assignment n ell) :
    P.csp.val x = P.projectedCSP.val
      ⟨fun u => P.proj (x.left u), fun v => P.proj (x.right v)⟩ := by
  simp only [TwoCSP.val]
  have h_edges : P.csp.graph.edgesBetween Finset.univ Finset.univ =
      P.projectedCSP.graph.edgesBetween Finset.univ Finset.univ := by
    congr 1; exact P.csp_graph
  apply congr_arg Finset.card
  rw [h_edges]
  apply Finset.filter_congr
  intro ⟨u, v⟩ _
  constructor
  · intro hsat
    show ∃ a b : Fin ell,
      P.proj a = P.proj (x.left u) ∧ P.proj b = P.proj (x.right v) ∧
        P.csp.constraint u v a b
    exact ⟨x.left u, x.right v, rfl, rfl, hsat⟩
  · intro hsat
    obtain ⟨a, b, hpa, hpb, hc⟩ := hsat
    exact (P.proj_consistent u v a b (x.left u) (x.right v) hpa hpb).mp hc

/-- Full satisfaction carries over to the projected instance -/
theorem ProjectionConsistentCSP.fullySatisfies_projected {n d ell sigma_size : ℕ}
    (P : ProjectionConsistentCSP n d ell sigma_size)
    (x : Assignment n ell) (S T : Finset (Fin n))
    (h : P.csp.fullySatisfies x S T) :
    P.projectedCSP.fullySatisfies
      ⟨fun u => P.proj (x.left u), fun v => P.proj (x.right v)⟩ S T := by
  rw [TwoCSP.fullySatisfies_iff] at h ⊢
  intro u v huS hvT hedge
  have h_edge_csp : P.csp.graph.edge u v := by rw [P.csp_graph]; exact hedge
  have h_sat := h u v huS hvT h_edge_csp
  show ∃ a b : Fin ell,
    P.proj a = P.proj (x.left u) ∧ P.proj b = P.proj (x.right v) ∧
      P.csp.constraint u v a b
  exact ⟨x.left u, x.right v, rfl, rfl, h_sat⟩

end QAEL
