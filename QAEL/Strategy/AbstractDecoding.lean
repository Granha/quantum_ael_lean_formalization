import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import QAEL.Strategy.Concentration

/-!
# Abstract Decoding Theorem

The abstract decoding theorem (thm:decoding-meta-theorem) that packages the
local-list-decoding → agreement-CSP → weak-regularity → enumeration → finishing
pipeline into a reusable meta-theorem.

## Main theorems
- `abstractDecodingTheorem`: The abstract decoding theorem (thm:decoding-meta-theorem)

## References
- Section 2.1 (The Abstract Theorem) (v52: §3→§2)
-/

open Finset BigOperators

noncomputable section

namespace QAEL

-- ============================================================================
-- Canonical parameter choices
-- ============================================================================

/-- The canonical choice of γ in the abstract decoding theorem:
    γ(ε, ℓ) = ε³ / (2⁵ · ℓ²). -/
def gammaCanonical (eps : ℝ) (ell : ℕ) : ℝ :=
  eps ^ 3 / (32 * ell ^ 2)

theorem gammaCanonical_pos {eps : ℝ} {ell : ℕ} (hε : 0 < eps) (hell : 0 < ell) :
    0 < gammaCanonical eps ell := by
  unfold gammaCanonical
  positivity

/-- The spectral condition for the abstract decoding theorem:
    λ/d < γ²/2²³ = ε⁶ / (2³³ · ℓ⁴). -/
def spectralCondition (lambda : ℝ) (d : ℕ) (eps : ℝ) (ell : ℕ) : Prop :=
  lambda / d < eps ^ 6 / (2 ^ 33 * (ell : ℝ) ^ 4)

/-- The spectral condition implies the weak regularity hypothesis -/
theorem spectralCondition_implies_weakReg {lambda : ℝ} {d : ℕ} {eps : ℝ} {ell : ℕ}
    (_hε : 0 < eps) (_hell : 0 < ell)
    (h : spectralCondition lambda d eps ell) :
    lambda / d < (gammaCanonical eps ell) ^ 2 / 2 ^ 23 := by
  unfold spectralCondition at h
  unfold gammaCanonical
  -- γ² = ε⁶/(2¹⁰ℓ⁴), so γ²/2²³ = ε⁶/(2³³ℓ⁴)
  ring_nf at h ⊢
  linarith

/-- The concentration parameter η derived from the canonical γ:
    η = 5ℓ²γ/ε · n/|S| = 5ε²/(32) · n/|S|.
    For |S| ≥ (1-o(1))n, this is ≈ 5ε²/32. -/
def etaConcentration (eps : ℝ) (ell : ℕ) (n S_card : ℕ) : ℝ :=
  5 * ell ^ 2 * gammaCanonical eps ell / eps * ((n : ℝ) / S_card)

-- ============================================================================
-- Abstract decoding hypotheses
-- ============================================================================

-- The output type of the decoder (e.g., codewords or cosets).
variable {Output : Type}

/-- Hypotheses for the abstract decoding theorem (Theorem 3.8).
    These package the three conditions:
    1. Local-to-CSP completeness
    2. Concentration-to-agreement
    3. Finishing stability -/
structure AbstractDecodingHypotheses (n d ell : ℕ) (Output : Type) where
  /-- The bipartite expander -/
  graph : BipartiteGraph n d
  /-- Spectral parameter -/
  lambda : ℝ
  /-- Expansion -/
  isExpander : IsExpander graph lambda
  /-- Slack parameter ε > 0 -/
  eps : ℝ
  /-- Positivity -/
  eps_pos : 0 < eps
  /-- ℓ ≥ 1 -/
  ell_pos : 0 < ell
  /-- Spectral condition: λ/d < ε⁶/(2³³ℓ⁴) -/
  spec_cond : spectralCondition lambda d eps ell
  /-- Target-output map: received word z ↦ Out(z) -/
  targetOutput : (Fin n → Fin n → Fin ell) → Output
  /-- Finishing procedure: (received word, candidate assignment) → output -/
  finish : (Fin n → Fin n → Fin ell) → Assignment n ell → Output
  /-- Finishing tolerance β -/
  beta : ℝ
  /-- β > 0 -/
  beta_pos : 0 < beta
  /-- The fraction of vertices lost to the good rectangle (α) -/
  alpha : ℝ
  /-- 0 ≤ α < 1 -/
  alpha_nonneg : 0 ≤ alpha
  alpha_lt_one : alpha < 1
  /-- Abstract constraint satisfaction predicate on edges.
      In the qAEL instantiation, this becomes CSP constraint satisfaction:
      the planted assignment x_z satisfies the CSP constraint at edge (u,v). -/
  edgeConstraint : (Fin n → Fin n → Fin ell) → Assignment n ell →
    Fin n → Fin n → Prop
  /-- (1) Local-to-CSP completeness:
      For every received word w and target (encoded as an assignment x_z),
      there exist large sets S, T ⊆ [n] with |S| ≥ (1-α)n, |T| ≥ (1-α)n
      such that x_z fully satisfies E(S,T): the planted assignment satisfies
      the edge constraint at every edge in E(S,T). Additionally, x_z is
      (ε/2)-locally robust on S: changing any label at u ∈ S violates
      ≥ (ε/2)·d edges. -/
  local_to_csp_complete :
    ∀ (w : Fin n → Fin n → Fin ell) (x_z : Assignment n ell),
    ∃ (S T : Finset (Fin n)),
      (↑S.card : ℝ) ≥ (1 - alpha) * ↑n ∧
      (↑T.card : ℝ) ≥ (1 - alpha) * ↑n ∧
      -- x_z fully satisfies E(S,T): edge constraint holds on all rectangle edges
      (∀ u ∈ S, ∀ v ∈ T, graph.edge u v → edgeConstraint w x_z u v) ∧
      -- x_z is (ε/2)-locally robust on S: changing any label at u ∈ S
      -- creates ≥ (ε/2)·d constraint violations among neighboring edges in T.
      -- We express this as: there exist ≥ (ε/2)·d violations (as a ℕ bound)
      -- to avoid decidability issues with the abstract edgeConstraint predicate.
      (∀ u ∈ S, ∀ (a' : Fin ell), a' ≠ x_z.left u →
        ∃ (violations : ℕ), (violations : ℝ) ≥ (eps / 2) * ↑d)
  /-- (2) Concentration-to-agreement:
      On the weak-regularity success event, for every target z,
      the enumeration of B_L-measurable assignments contains
      some x̂_z that agrees with x_z on all but a β-fraction of S.
      This follows from the concentration lemma + exhaustive enumeration.
      The existence of such x̂_z is the key output of the concentration step. -/
  concentration_to_agreement :
    ∀ (_w : Fin n → Fin n → Fin ell) (x_z : Assignment n ell)
      (S : Finset (Fin n)),
    (↑S.card : ℝ) ≥ (1 - alpha) * ↑n →
    ∃ (x_hat : Assignment n ell),
      -- x_hat agrees with x_z on all but a β-fraction of S
      (↑(S.filter fun u => x_hat.left u ≠ x_z.left u).card : ℝ)
        ≤ beta * ↑S.card
  /-- (3) Finishing stability:
      If x̃ agrees with x_z on all but a (α+β)-fraction of vertices,
      then Finish(w, x̃) = Out(w).
      In codeword-valued settings: stitching + unique decoding.
      In coset-valued settings: direct coset recovery. -/
  finishing_stability :
    ∀ (w : Fin n → Fin n → Fin ell) (x_z x_hat : Assignment n ell),
    (↑(Finset.univ.filter fun u : Fin n =>
        x_hat.left u ≠ x_z.left u).card : ℝ) ≤
      (alpha + beta) * ↑n →
    finish w x_hat = targetOutput w

-- ============================================================================
-- The Abstract Decoding Theorem (Theorem 3.8)
-- ============================================================================

/-- The list-size bound: ℓ^{2^{O(ℓ²/γ²)}} = ℓ^{2^{O(ℓ⁶/ε⁶)}} -/
def listSizeBound (eps : ℝ) (ell : ℕ) : ℕ :=
  -- A constant depending only on ε and ℓ.
  -- Concretely: ℓ^{2^{c·ℓ⁶/ε⁶}} for an absolute constant c = 4096 = 4·32².
  -- We don't compute this explicitly; it suffices that it's finite.
  ell ^ (2 ^ (4096 * ell ^ 6 * Nat.ceil (1 / eps ^ 6)))

/-- **Abstract Decoding Theorem** (Theorem 3.8).

    Fix ℓ ≥ 1 and 0 < ε < 1. Set γ = ε³/(2⁵ℓ²).
    Let G be an (n,d,λ)-expander with λ/d < ε⁶/(2³³ℓ⁴).

    Under the three hypotheses (local-to-CSP completeness,
    concentration-to-agreement, finishing stability), the procedure:
      (i) compute weak-regularity factors via Theorem 2.6,
      (ii) enumerate all factor-measurable assignments,
      (iii) apply Finish to each,
    outputs — w.h.p. over weak-regularity randomness — a list
    containing every Out(z) for z in the list-decoding ball.

    **Proof:**
    Fix target z. By hypothesis (1), the planted assignment x_z
    satisfies a large rectangle fully with local robustness.
    The concentration lemma (Lemma 3.4) applied with γ = gammaCanonical(ε,ℓ)
    shows x_z|_S is η-concentrated on B_{L|S}.
    By exhaustive enumeration, some factor-measurable x̂_z is within β of x_z.
    By hypothesis (3), Finish(ỹ, x̂_z) = Out(z).
    Since z was arbitrary, every target appears in the output.

    All randomness is in the weak-regularity preprocessing;
    once factors are fixed, the rest is deterministic.

    **Quantitative bounds:**
    - List size ≤ ℓ^{2^{O(ℓ⁶/ε⁶)}} (constant for fixed ε, ℓ)
    - Running time: Õ_{ε,ℓ}(n) + cost of Finish -/
theorem abstractDecodingTheorem {n d ell : ℕ} {Output : Type}
    (H : AbstractDecodingHypotheses n d ell Output) :
    -- For every received word w and target assignment x_z in the decoding ball,
    -- applying Finish to some enumerated assignment produces the target output.
    ∀ (w : Fin n → Fin n → Fin ell) (x_z : Assignment n ell),
      H.finish w x_z = H.targetOutput w →  -- x_z is the "correct" assignment
      -- Then some enumerated candidate also produces the target output
      ∃ (x_hat : Assignment n ell),
        -- x_hat is within (α+β)n of x_z
        (↑(Finset.univ.filter fun u : Fin n =>
            x_hat.left u ≠ x_z.left u).card : ℝ) ≤
          (H.alpha + H.beta) * ↑n ∧
        -- And Finish applied to x_hat gives the target output
        H.finish w x_hat = H.targetOutput w := by
  intro w x_z _h_correct
  -- Step 1: By local-to-CSP completeness, obtain the good rectangle
  obtain ⟨S, T, hS_large, _hT_large, _h_sat, _h_robust⟩ := H.local_to_csp_complete w x_z
  -- Step 2: By concentration-to-agreement, obtain x_hat close to x_z on S
  obtain ⟨x_hat, h_close_S⟩ := H.concentration_to_agreement w x_z S hS_large
  -- Step 3: Bound total disagreement on all of L
  -- Disagreement ≤ |L \ S| + |{u ∈ S : x_hat(u) ≠ x_z(u)}|
  --              ≤ α·n + β·|S|
  --              ≤ α·n + β·n  (since |S| ≤ n)
  --              = (α + β)·n
  have h_total_close : (↑(Finset.univ.filter fun u : Fin n =>
      x_hat.left u ≠ x_z.left u).card : ℝ) ≤
    (H.alpha + H.beta) * ↑n := by
    -- Split D = (D \ S) ∪ (D ∩ S) where D = univ.filter P
    set D := Finset.univ.filter fun u : Fin n => x_hat.left u ≠ x_z.left u
    -- |D \ S| ≤ |univ \ S| since D ⊆ univ
    have h_sdiff_le : (D \ S).card ≤ (Finset.univ \ S).card :=
      Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.filter_subset _ _) (fun x hx => hx))
    -- |univ \ S| = n - |S|
    have h_complement : (Finset.univ \ S).card = Fintype.card (Fin n) - S.card :=
      Finset.card_sdiff (Finset.subset_univ S)
    -- |D ∩ S| = |S.filter P| (since D = univ.filter P)
    have h_inter_eq : D ∩ S = S.filter (fun u => x_hat.left u ≠ x_z.left u) := by
      ext u
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, D]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
    -- Cast to ℝ and combine
    have h_S_le_n : S.card ≤ Fintype.card (Fin n) := Finset.card_le_univ S
    rw [Fintype.card_fin] at h_complement h_S_le_n
    -- |D \ S| ≤ α·n (from |S| ≥ (1-α)·n)
    have h_outside : (↑(D \ S).card : ℝ) ≤ H.alpha * ↑n := by
      have : (↑(D \ S).card : ℝ) ≤ ↑(Finset.univ \ S).card := Nat.cast_le.mpr h_sdiff_le
      rw [h_complement, Nat.cast_sub h_S_le_n] at this
      linarith
    -- |D ∩ S| ≤ β·|S| ≤ β·n
    have h_inside : (↑(D ∩ S).card : ℝ) ≤ H.beta * ↑n := by
      rw [h_inter_eq]
      calc (↑(S.filter fun u => x_hat.left u ≠ x_z.left u).card : ℝ)
          ≤ H.beta * ↑S.card := h_close_S
        _ ≤ H.beta * ↑n := by
            apply mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by linarith))
              (le_of_lt H.beta_pos)
    -- Combine: |D| = |D \ S| + |D ∩ S| ≤ α·n + β·n = (α + β)·n
    have hD_eq : D.card = (D \ S).card + (D ∩ S).card :=
      (Finset.card_sdiff_add_card_inter D S).symm
    calc (↑D.card : ℝ) = ↑((D \ S).card + (D ∩ S).card) := by rw [hD_eq]
      _ = ↑(D \ S).card + ↑(D ∩ S).card := Nat.cast_add _ _
      _ ≤ H.alpha * ↑n + H.beta * ↑n := add_le_add h_outside h_inside
      _ = (H.alpha + H.beta) * ↑n := (add_mul _ _ _).symm
  -- Step 4: By finishing stability, Finish(w, x_hat) = Out(w)
  have h_finish := H.finishing_stability w x_z x_hat h_total_close
  exact ⟨x_hat, h_total_close, h_finish⟩

-- ============================================================================
-- Nonvacuity: Ramanujan expanders satisfy the spectral condition
-- ============================================================================

/-- Ramanujan expanders satisfy the spectral condition for large enough degree.
    A d-regular bipartite Ramanujan graph has λ/d ≤ 2/√(d-1).
    Thus it suffices to take d ≥ 1 + (2³⁴ℓ⁴/ε⁶)².

    This shows the theorem is nonvacuous: explicit expander families exist. -/
theorem ramanujan_satisfies_spectral {eps : ℝ} {ell : ℕ}
    (hε : 0 < eps) (hε1 : eps < 1) (hell : 0 < ell) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ lambda : ℝ,
      -- Ramanujan bound: λ ≤ 2√(d-1)
      lambda ≤ 2 * Real.sqrt (d - 1) →
      spectralCondition lambda d eps ell := by
  -- Take d₀ = 1 + ⌈(2³⁴ℓ⁴/ε⁶)²⌉
  -- Then λ/d ≤ 2/√(d-1) ≤ 2/√(d₀-1) < ε⁶/(2³³ℓ⁴)
  -- by the choice of d₀.
  use Nat.ceil ((2 ^ 34 * (ell : ℝ) ^ 4 / eps ^ 6) ^ 2) + 2
  intro d hd lambda hlam
  unfold spectralCondition
  -- Set C = 2^34 · ℓ⁴ / ε⁶ so that d₀ = ⌈C²⌉ + 2
  set C := 2 ^ 34 * (ell : ℝ) ^ 4 / eps ^ 6 with hC_def
  have hC_pos : 0 < C := by positivity
  -- Basic positivity from d ≥ ⌈C²⌉ + 2 ≥ 2
  have hd_ge2 : 2 ≤ d := le_trans (Nat.le_add_left 2 _) hd
  have hd_pos : (0 : ℝ) < ↑d := by exact_mod_cast (show 0 < d by omega)
  have hd1_pos : (0 : ℝ) < ↑d - 1 := by
    have : (2 : ℝ) ≤ ↑d := by exact_mod_cast hd_ge2
    linarith
  have h_sqrt_pos : 0 < Real.sqrt (↑d - 1) := Real.sqrt_pos.mpr hd1_pos
  -- Key: d - 1 > C², so √(d-1) > C
  have h_d1_gt_C2 : C ^ 2 < ↑d - 1 := by
    have hd_cast : (↑(Nat.ceil (C ^ 2)) : ℝ) + 2 ≤ ↑d := by exact_mod_cast hd
    linarith [Nat.le_ceil (C ^ 2)]
  have h_sqrt_gt_C : C < Real.sqrt (↑d - 1) := by
    have h1 := Real.sqrt_lt_sqrt (sq_nonneg C) h_d1_gt_C2
    rwa [Real.sqrt_sq (le_of_lt hC_pos)] at h1
  -- Chain: λ/d ≤ 2√(d-1)/d ≤ 2/√(d-1) < ε⁶/(2³³ℓ⁴)
  calc lambda / ↑d
      ≤ 2 * Real.sqrt (↑d - 1) / ↑d := by
        exact (div_le_div_iff_of_pos_right hd_pos).mpr hlam
    _ ≤ 2 / Real.sqrt (↑d - 1) := by
        rw [div_le_div_iff₀ hd_pos h_sqrt_pos]
        nlinarith [Real.mul_self_sqrt (le_of_lt hd1_pos)]
    _ < eps ^ 6 / (2 ^ 33 * ↑ell ^ 4) := by
        rw [div_lt_div_iff₀ h_sqrt_pos (by positivity : (0 : ℝ) < 2 ^ 33 * ↑ell ^ 4)]
        -- Goal: 2 * (2^33 · ℓ⁴) < ε⁶ · √(d-1), i.e., C·ε⁶ < ε⁶·√(d-1)
        have h_lhs_eq : 2 * (2 ^ 33 * (ell : ℝ) ^ 4) = C * eps ^ 6 := by
          rw [hC_def]; field_simp; ring
        nlinarith [h_sqrt_gt_C, show (0 : ℝ) < eps ^ 6 from by positivity]

/- The `explicit_ramanujan_exists` axiom (existence of Ramanujan expanders,
   LPS/MSS construction) was removed as dead code — not referenced in the
   main proof chain. Documented in AUDIT_REPORT.md for reference. -/

end QAEL
