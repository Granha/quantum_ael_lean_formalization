import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Group.Units.Equiv
import QAEL.Strategy.AgreementCSP

/-!
# Concentration Lemmas

The core concentration lemmas that force near-optimal CSP assignments
to be concentrated on the weak-regularity factors.

## Main theorems
- `concentration_from_full_satisfaction`: Lemma 3.4
- `projected_concentration`: Lemma 3.5 (projected variant)
- `onesided_projected_concentration`: Lemma 3.6 (one-sided with frozen right)
- `bucketed_concentration`: Lemma 3.7 (bucketed right alphabet)

## References
- Section 2, concentration lemmas (v52: §3→§2)
-/

open Finset BigOperators

noncomputable section

namespace QAEL

variable {n d : ℕ}

-- ============================================================================
-- Local robustness definitions
-- ============================================================================

/-- **Local robustness**: for every u ∈ S and every alternative label a' ≠ x(u),
    changing x(u) to a' violates at least (ε/2)d constraints in E(S,T). -/
def IsLocallyRobust {n d ell : ℕ} (I : TwoCSP n d ell)
    (x : Assignment n ell) (S T : Finset (Fin n)) (eps : ℝ) : Prop :=
  ∀ u ∈ S, ∀ a' : Fin ell, a' ≠ x.left u →
    I.violationsOnChange x S T u a' ≥ eps / 2 * d

/-- **Projected local robustness**: only require the violation bound when
    the alternative label has a different projected image. -/
def IsProjectedLocallyRobust {n d ell sigma_size : ℕ}
    (P : ProjectionConsistentCSP n d ell sigma_size)
    (x : Assignment n ell) (S T : Finset (Fin n)) (eps : ℝ) : Prop :=
  ∀ u ∈ S, ∀ a' : Fin ell, P.proj a' ≠ P.proj (x.left u) →
    P.csp.violationsOnChange x S T u a' ≥ eps / 2 * d

/-- Projected robustness is weaker than full robustness -/
theorem isProjectedLocallyRobust_of_locallyRobust {n d ell sigma_size : ℕ}
    (P : ProjectionConsistentCSP n d ell sigma_size)
    (x : Assignment n ell) (S T : Finset (Fin n)) (eps : ℝ)
    (h : IsLocallyRobust P.csp x S T eps) :
    IsProjectedLocallyRobust P x S T eps := by
  intro u hu a' ha'
  apply h u hu a'
  intro heq; rw [heq] at ha'; exact ha' rfl

-- ============================================================================
-- The count-preserving relabeling construction
-- ============================================================================

/-- The count-preserving relabeling used in all concentration proofs.
    On each atom of the factor within S, apply a permutation that preserves
    the multiset of labels while changing non-majority vertices.

    Key properties:
    1. For every atom restricted to S, each label count is preserved
    2. Vertices outside S are unchanged
    3. The number of changed vertices in S is at least the non-concentration gap -/
structure CountPreservingRelabeling {n ell : ℕ}
    (B : Factor (Fin n)) (x : Fin n → Fin ell) (S : Finset (Fin n)) where
  /-- The new labeling -/
  relabeled : Fin n → Fin ell
  /-- Count preservation restricted to S: on each atom intersected with S,
      each label appears the same number of times under relabeled and x. -/
  count_preserved_on_S : ∀ (i : Fin B.numAtoms) (a : Fin ell),
    (S.filter fun u => B.atomIndex u = i ∧ relabeled u = a).card =
    (S.filter fun u => B.atomIndex u = i ∧ x u = a).card
  /-- Vertices outside S are unchanged -/
  unchanged_outside_S : ∀ u : Fin n, u ∉ S → relabeled u = x u
  /-- Changed vertex lower bound parameter -/
  changed_lower_bound : ℝ
  /-- The number of vertices in S where relabeled ≠ x meets the lower bound. -/
  changed_count_ge : ((S.filter fun u => relabeled u ≠ x u).card : ℝ) ≥ changed_lower_bound

-- ============================================================================
-- Combinatorial helper: count-preserving relabeling via cyclic shifts
-- ============================================================================

/-- **Cyclic shift averaging lemma**: For any finset A with labeling f : α → Fin ell,
    there exists a relabeling g that:
    (1) agrees with f outside A,
    (2) preserves per-label frequencies on A, and
    (3) for any frequency upper bound m, satisfies changes + m ≥ |A|.

    In particular, taking m = max_frequency gives changes ≥ |A| - max_frequency.

    **Proof sketch** (cyclic shift averaging):
    Enumerate A = {a₁, …, aₖ}. For each shift s ∈ {0, …, k−1}, define
    gₛ(aⱼ) = f(a_{(j+s) mod k}). Each gₛ is a cyclic permutation of labels,
    so it preserves the multiset. The total fixed points (positions where
    gₛ(aⱼ) = f(aⱼ)) summed over ALL s satisfies:

      Σₛ fixed(s) = Σⱼ freq(f(aⱼ)) ≤ m · k

    because for each j, the map s ↦ (j+s) mod k bijects Fin k, so the number
    of shifts fixing j equals the frequency of f(aⱼ), which is ≤ m.

    The identity shift (s = 0) has k fixed points. If every non-identity shift
    had ≥ m + 1 fixed points, the total would be ≥ k + (k−1)(m+1). For k ≥ 2:
      k + (k−1)(m+1) = k + km + k − m − 1 = 2k + km − m − 1 > mk
    (since 2k − m − 1 > 0 when k ≥ 2 and m ≤ k). Contradiction with the upper
    bound mk. Hence some non-identity shift has ≤ m fixed points, giving
    ≥ k − m changes. -/
private lemma exists_count_preserving_relabeling_helper
    {α : Type} [DecidableEq α] {ell : ℕ}
    (A : Finset α) (f : α → Fin ell) :
    ∃ g : α → Fin ell,
      (∀ x, x ∉ A → g x = f x) ∧
      (∀ a : Fin ell, (A.filter (fun x => g x = a)).card =
                       (A.filter (fun x => f x = a)).card) ∧
      ∀ m : ℕ, (∀ a : Fin ell, (A.filter (fun x => f x = a)).card ≤ m) →
        (A.filter (fun x => g x ≠ f x)).card + m ≥ A.card := by
  -- For A.card ≤ 1: g = f works (changes = 0, and any valid m has m ≥ A.card)
  by_cases hA : A.card ≤ 1
  · refine ⟨f, fun _ _ => rfl, fun _ => rfl, fun m hm => ?_⟩
    -- changes = 0 since g = f
    have h_changes : (A.filter (fun x => f x ≠ f x)).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.filter_false_of_mem (fun _ _ => not_not.mpr rfl))
    rw [h_changes, zero_add]
    -- Need m ≥ A.card
    rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simp
    · -- |A| = 1, and freq(f(a)) ≥ 1 (since a ∈ A has label f(a)), so m ≥ 1 = |A|
      have hcard1 : A.card = 1 := le_antisymm hA (Finset.card_pos.mpr ⟨a, ha⟩)
      rw [hcard1]
      have : a ∈ A.filter (fun x => f x = f a) := Finset.mem_filter.mpr ⟨ha, rfl⟩
      have : 1 ≤ (A.filter (fun x => f x = f a)).card := Finset.card_pos.mpr ⟨a, this⟩
      linarith [hm (f a)]
  -- For A.card ≥ 2: cyclic shift averaging argument
  push_neg at hA
  -- hA : 1 < A.card

  -- ── Setup ──
  have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a₀, ha₀⟩ := hA_ne

  -- Obtain AddCommGroup on Fin A.card (using Fin.addCommGroup, which is
  -- compatible with Fin.instAdd — avoids the instance diamond from rw-transport)
  haveI : NeZero A.card := ⟨by omega⟩
  haveI : AddCommGroup (Fin A.card) := Fin.addCommGroup A.card

  -- The label sequence: enumerate A via equivFin, then apply f
  let e := A.equivFin  -- e : ↥A ≃ Fin A.card
  let lab : Fin A.card → Fin ell := fun j => f ↑(e.symm j)

  -- Per-label frequency on A
  let freq : Fin ell → ℕ := fun a => (A.filter (fun x => f x = a)).card

  -- ── Total fixed points identity ──
  -- For shift s, fixed(s) = #{j : lab j = lab(j + s)}
  -- Claim: ∑ s, fixed(s) = ∑ j, #{t : lab t = lab j}
  -- The RHS equals ∑ j, freq(lab j) via the bijection e

  -- Step: ∑ j, #{t : lab t = lab j} ≤ ∑ j, max_freq
  -- But first, we need max_freq. Use the majority label.
  haveI : Nonempty (Fin ell) := ⟨f a₀⟩
  obtain ⟨a_max, _, h_a_max⟩ := Finset.exists_max_image Finset.univ freq
    (Finset.univ_nonempty)
  set max_freq := freq a_max with hmax_def
  have h_freq_bound : ∀ a : Fin ell, freq a ≤ max_freq :=
    fun a => h_a_max a (Finset.mem_univ a)
  have h_mf_le_k : max_freq ≤ A.card :=
    (Finset.card_filter_le A _)

  -- ── Frequency count via Fin k ──
  -- #{t ∈ Fin k : lab t = lab j} = #{a ∈ A : f a = lab j} = freq(lab j)
  -- ── Frequency count via Fin k ──
  have h_freq_fin : ∀ j : Fin A.card,
      (Finset.univ.filter (fun t : Fin A.card => lab t = lab j)).card = freq (lab j) := by
    intro j
    -- Bijection between {t ∈ univ | lab t = lab j} and {a ∈ A | f a = lab j}
    -- via t ↦ ↑(e.symm t)
    apply Finset.card_bij (fun t _ => (↑(e.symm t) : α))
    · -- Maps into target
      intro t ht
      exact Finset.mem_filter.mpr ⟨(e.symm t).property, (Finset.mem_filter.mp ht).2⟩
    · -- Injective
      intro t₁ _ t₂ _ h
      exact e.symm.injective (Subtype.val_injective h)
    · -- Surjective
      intro a ha
      obtain ⟨haA, hfa⟩ := Finset.mem_filter.mp ha
      refine ⟨e ⟨a, haA⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · -- lab (e ⟨a, haA⟩) = lab j, i.e., f ↑(e.symm (e ⟨a, haA⟩)) = lab j
        show f ↑(e.symm (e ⟨a, haA⟩)) = f ↑(e.symm j)
        rw [e.symm_apply_apply]; exact hfa
      · -- ↑(e.symm (e ⟨a, haA⟩)) = a
        simp [e.symm_apply_apply]

  -- ── Total identity ──
  -- ∑ s, #{j : lab j = lab(j+s)} = ∑ j, freq(lab j)
  have h_total : ∑ s : Fin A.card,
      (Finset.univ.filter (fun j : Fin A.card => lab j = lab (j + s))).card =
      ∑ j : Fin A.card, freq (lab j) := by
    suffices h_swap : ∑ s : Fin A.card,
        (Finset.univ.filter (fun j : Fin A.card => lab j = lab (j + s))).card =
        ∑ j : Fin A.card,
        (Finset.univ.filter (fun t : Fin A.card => lab t = lab j)).card by
      rw [h_swap]; congr 1; ext j; exact h_freq_fin j
    -- Convert filter.card to sums of indicators using card_eq_sum_ones + sum_filter
    simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    -- Now both sides are double sums of indicators; swap the outer two
    rw [Finset.sum_comm]
    -- For each j, use the bijection s ↦ j + s (Equiv.addLeft j)
    congr 1; ext j
    simp_rw [eq_comm (a := lab j)]
    exact Equiv.sum_comp (Equiv.addLeft j) (fun t => if lab t = lab j then 1 else 0)

  -- ── Upper bound on total ──
  have h_ub : ∑ s : Fin A.card,
      (Finset.univ.filter (fun j : Fin A.card => lab j = lab (j + s))).card ≤
      max_freq * A.card := by
    rw [h_total]
    calc ∑ j : Fin A.card, freq (lab j)
        ≤ ∑ j : Fin A.card, max_freq :=
          Finset.sum_le_sum (fun j _ => h_freq_bound (lab j))
      _ = max_freq * A.card := by
          rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_comm]

  -- ── Identity shift has A.card fixed points ──
  have h_fixed_zero : (Finset.univ.filter
      (fun j : Fin A.card => lab j = lab (j + 0))).card = A.card := by
    have : ∀ j : Fin A.card, lab j = lab (j + 0) := fun j =>
      congr_arg (fun i => f ↑(e.symm i)) (add_zero j).symm
    rw [Finset.filter_true_of_mem (fun j _ => this j), Finset.card_univ, Fintype.card_fin]

  -- ── Pigeonhole: some non-identity shift has ≤ max_freq fixed points ──
  have h_good_shift : ∃ s₀ : Fin A.card, s₀ ≠ 0 ∧
      (Finset.univ.filter (fun j : Fin A.card => lab j = lab (j + s₀))).card ≤ max_freq := by
    by_contra h_all
    push_neg at h_all
    have h_lb : A.card + (A.card - 1) * (max_freq + 1) ≤
        ∑ s : Fin A.card,
          (Finset.univ.filter (fun j => lab j = lab (j + s))).card := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin A.card))]
      rw [h_fixed_zero]
      apply Nat.add_le_add_left
      have h_erase_card : (Finset.univ.erase (0 : Fin A.card)).card = A.card - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
      rw [← h_erase_card, ← smul_eq_mul]
      exact Finset.card_nsmul_le_sum _ _ _ (fun s hs =>
        h_all s (Finset.ne_of_mem_erase hs))
    have h_combined : A.card + (A.card - 1) * (max_freq + 1) ≤ max_freq * A.card :=
      le_trans h_lb h_ub
    have hAge1 : 1 ≤ A.card := by omega
    zify [hAge1] at h_combined h_mf_le_k hA
    have : ((A.card : ℤ) - 1) * ((max_freq : ℤ) + 1) =
        (A.card : ℤ) * max_freq + A.card - max_freq - 1 := by ring
    linarith

  -- ── Extract the good shift ──
  obtain ⟨s₀, hs₀_ne, hs₀_bound⟩ := h_good_shift

  -- ── Shared helpers for Properties 2 and 3 ──
  -- Key step: e ⟨↑(e.symm j), _⟩ = j for any membership proof
  have h_e_cancel : ∀ (j : Fin A.card) (hmem : (↑(e.symm j) : α) ∈ A),
      e ⟨↑(e.symm j), hmem⟩ = j := by
    intro j hmem
    have : (⟨↑(e.symm j), hmem⟩ : ↥A) = e.symm j := Subtype.ext rfl
    rw [this, e.apply_symm_apply]

  -- ── Construct g using shift s₀ ──
  refine ⟨fun a => if h : a ∈ A then f ↑(e.symm (e ⟨a, h⟩ + s₀)) else f a,
    ?_, ?_, ?_⟩

  -- ── Property 1: g agrees with f outside A ──
  · intro a ha
    simp [ha]

  -- ── Property 2: g preserves per-label frequencies on A ──
  · intro b
    -- Use card_bij: the shift σ(a) = ↑(e.symm(e⟨a,ha⟩ + s₀)) bijects
    -- A.filter (g · = b) → A.filter (f · = b)
    apply Finset.card_bij
      (fun a ha => (↑(e.symm (e ⟨a, (Finset.mem_filter.mp ha).1⟩ + s₀)) : α))
    · -- Maps into target: σ(a) ∈ A and f(σ(a)) = b
      intro a ha
      obtain ⟨haA, hga⟩ := Finset.mem_filter.mp ha
      refine Finset.mem_filter.mpr ⟨(e.symm _).property, ?_⟩
      simp only [dif_pos haA] at hga
      exact hga
    · -- Injective
      intro a₁ ha₁ a₂ ha₂ h
      have h₁ := (Finset.mem_filter.mp ha₁).1
      have h₂ := (Finset.mem_filter.mp ha₂).1
      have := Subtype.val_injective h
      have := e.symm.injective this
      have h_eq := add_right_cancel this
      have := congr_arg e.symm h_eq
      simp only [Equiv.symm_apply_apply] at this
      exact congr_arg Subtype.val this
    · -- Surjective: for b_elem ∈ A.filter (f · = b), find preimage
      intro b_elem hb
      obtain ⟨hbA, hfb⟩ := Finset.mem_filter.mp hb
      -- Preimage: a = ↑(e.symm(e⟨b_elem, hbA⟩ - s₀))
      refine ⟨↑(e.symm (e ⟨b_elem, hbA⟩ - s₀)),
        Finset.mem_filter.mpr ⟨(e.symm _).property, ?_⟩, ?_⟩
      · -- g(a) = b
        have hmem : (↑(e.symm (e ⟨b_elem, hbA⟩ - s₀)) : α) ∈ A := (e.symm _).property
        simp only [dif_pos hmem, h_e_cancel (e ⟨b_elem, hbA⟩ - s₀) hmem, sub_add_cancel,
          Equiv.symm_apply_apply]
        exact hfb
      · -- σ(a) = b_elem
        have hmem := (e.symm (e ⟨b_elem, hbA⟩ - s₀)).property
        simp only [h_e_cancel (e ⟨b_elem, hbA⟩ - s₀) hmem, sub_add_cancel,
          Equiv.symm_apply_apply]

  -- ── Property 3: changes + m ≥ A.card for all valid m ──
  · intro bound h_bound
    -- First, relate changes to fixed(s₀)
    have h_changes : (A.filter (fun a =>
        (if h : a ∈ A then f ↑(e.symm (e ⟨a, h⟩ + s₀)) else f a) ≠ f a)).card +
        (Finset.univ.filter (fun j : Fin A.card => lab j = lab (j + s₀))).card ≥ A.card := by
      -- changes over A corresponds to non-fixed on Fin A.card
      -- Use card_bij to show changes = #{j : lab(j+s₀) ≠ lab j}
      have h_changes_fin : (A.filter (fun a =>
          (if h : a ∈ A then f ↑(e.symm (e ⟨a, h⟩ + s₀)) else f a) ≠ f a)).card =
          (Finset.univ.filter (fun j : Fin A.card => lab (j + s₀) ≠ lab j)).card := by
        apply Finset.card_bij (fun a ha => e ⟨a, (Finset.mem_filter.mp ha).1⟩)
        · intro a ha
          obtain ⟨haA, hne⟩ := Finset.mem_filter.mp ha
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          simp only [dif_pos haA] at hne
          -- hne : f ↑(e.symm(e⟨a,haA⟩ + s₀)) ≠ f a
          -- Goal: lab(e⟨a,haA⟩ + s₀) ≠ lab(e⟨a,haA⟩)
          show f ↑(e.symm (e ⟨a, haA⟩ + s₀)) ≠ f ↑(e.symm (e ⟨a, haA⟩))
          rwa [e.symm_apply_apply]
        · intro a₁ ha₁ a₂ ha₂ h
          have := congr_arg e.symm h
          simp only [Equiv.symm_apply_apply] at this
          exact congr_arg Subtype.val this
        · intro j hj
          have hne := (Finset.mem_filter.mp hj).2  -- lab(j+s₀) ≠ lab j
          refine ⟨↑(e.symm j), Finset.mem_filter.mpr ⟨(e.symm j).property, ?_⟩, ?_⟩
          · have hmem := (e.symm j).property
            simp only [dif_pos hmem, h_e_cancel j hmem]
            exact hne
          · exact h_e_cancel j (e.symm j).property
      -- Complement: #{j : lab(j+s₀) ≠ lab j} + #{j : lab j = lab(j+s₀)} = A.card
      have h_compl := Finset.filter_card_add_filter_neg_card_eq_card
        (s := Finset.univ) (p := fun j : Fin A.card => lab (j + s₀) = lab j)
      rw [Finset.card_univ, Fintype.card_fin] at h_compl
      -- Align filter predicates: lab(j+s₀) ≠ lab j = ¬(lab(j+s₀) = lab j)
      -- and lab j = lab(j+s₀) ↔ lab(j+s₀) = lab j
      have h_fixed_eq : (Finset.univ.filter (fun j : Fin A.card => lab j = lab (j + s₀))).card =
          (Finset.univ.filter (fun j : Fin A.card => lab (j + s₀) = lab j)).card := by
        congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, eq_comm]
      rw [h_changes_fin, h_fixed_eq]; simp only [ne_eq]; omega
    have h_bound_ge : max_freq ≤ bound := h_bound a_max
    linarith [hs₀_bound, h_changes, h_bound_ge]

-- ============================================================================
-- Partition-by-atoms decomposition helper
-- ============================================================================

/-- S.filter P can be decomposed as a sum over atoms. -/
private lemma filter_card_sum_atoms {n : ℕ}
    (B : Factor (Fin n)) (S : Finset (Fin n)) (P : Fin n → Prop) [DecidablePred P] :
    (S.filter P).card =
    ∑ i : Fin B.numAtoms,
      ((S.filter (fun u => B.atomIndex u = i)).filter P).card := by
  have h_eq : S.filter P =
      (Finset.univ : Finset (Fin B.numAtoms)).biUnion
        (fun i => (S.filter (fun u => B.atomIndex u = i)).filter P) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · intro ⟨huS, hP⟩
      exact ⟨B.atomIndex u, ⟨huS, rfl⟩, hP⟩
    · intro ⟨_, ⟨huS, _⟩, hP⟩
      exact ⟨huS, hP⟩
  have h_disj : ∀ i ∈ (Finset.univ : Finset (Fin B.numAtoms)),
      ∀ j ∈ Finset.univ, i ≠ j →
      Disjoint ((S.filter (fun u => B.atomIndex u = i)).filter P)
               ((S.filter (fun u => B.atomIndex u = j)).filter P) := by
    intro i _ j _ hij
    rw [Finset.disjoint_left]
    intro u hu_i hu_j
    have h1 : B.atomIndex u = i :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hu_i).1).2
    have h2 : B.atomIndex u = j :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hu_j).1).2
    exact hij (h1.symm.trans h2)
  rw [h_eq]
  exact Finset.card_biUnion h_disj

-- ============================================================================
-- Main cyclic shift relabeling lemma
-- ============================================================================

/-- Helper lemma: the core combinatorial fact about cyclic shift relabelings.

    When x is not η-concentrated on S with respect to B (i.e., every B-measurable
    function disagrees with x on > η·|S| vertices of S), there exists a relabeling
    that preserves per-atom label counts on S (via cyclic shifts within each
    S ∩ atom) and changes at least η·|S| vertices in S.

    This matches the paper's proof structure (strategy.tex lines 175-221):
    "x_{|S} is not η-concentrated on B_{L|S}" ⟹ relabeling changes ≥ η|S| vertices.

    The proof combines two ingredients:
    (1) The cyclic shift averaging lemma (exists_count_preserving_relabeling_helper)
        provides per-atom relabelings that change ≥ |S_i| − max_freq_i elements.
    (2) The non-concentration hypothesis, applied to the per-atom majority labeling
        (which is B-measurable), yields Σ_i (|S_i| − max_freq_i) > η·|S|.
    Combining gives total changes > η·|S|, hence ≥ η·|S|. -/
lemma cyclic_shift_relabeling_exists {n ell : ℕ}
    (B : Factor (Fin n)) (x : Fin n → Fin ell) (S : Finset (Fin n))
    (eta : ℝ) (h_not_conc : ¬IsConcentratedOn x B S eta) :
    ∃ (relabeled : Fin n → Fin ell),
      (∀ u ∉ S, relabeled u = x u) ∧
      (∀ (i : Fin B.numAtoms) (a : Fin ell),
        (S.filter fun u => B.atomIndex u = i ∧ relabeled u = a).card =
        (S.filter fun u => B.atomIndex u = i ∧ x u = a).card) ∧
      ((S.filter fun u => relabeled u ≠ x u).card : ℝ) ≥ eta * S.card := by
  -- ── Step 0: Unfold ¬IsConcentratedOn ──────────────────────────────────────
  simp only [IsConcentratedOn, not_exists, not_and, not_le] at h_not_conc
  -- h_not_conc : ∀ f̃, B.IsMeasurable f̃ → eta * ↑S.card < ↑(S.filter (x · ≠ f̃ ·)).card

  -- ── Step 1: Handle edge case ell = 0 ──────────────────────────────────────
  by_cases hell : ell = 0
  · subst hell
    -- Fin 0 is empty; if n > 0, x : Fin n → Fin 0 gives contradiction
    by_cases hn : n = 0
    · subst hn
      exact ⟨x, fun u _ => rfl, fun _ a => Fin.elim0 a, by
        have : S.card = 0 := Finset.card_eq_zero.mpr (by ext u; exact Fin.elim0 u)
        simp [this]⟩
    · exact Fin.elim0 (x ⟨0, Nat.pos_of_ne_zero hn⟩)

  -- Now ell > 0
  have hell_pos : 0 < ell := Nat.pos_of_ne_zero hell

  -- ── Step 2: Define S_i = S ∩ atom_i ───────────────────────────────────────
  set S_atom : Fin B.numAtoms → Finset (Fin n) :=
    fun i => S.filter (fun u => B.atomIndex u = i) with hS_atom_def

  -- ── Step 3: Per-atom relabeling via the helper ─────────────────────────────
  have h_per_atom : ∀ i : Fin B.numAtoms,
      ∃ g_i : Fin n → Fin ell,
        (∀ u, u ∉ S_atom i → g_i u = x u) ∧
        (∀ a : Fin ell, ((S_atom i).filter (fun u => g_i u = a)).card =
                         ((S_atom i).filter (fun u => x u = a)).card) ∧
        ∀ m : ℕ, (∀ a : Fin ell, ((S_atom i).filter (fun u => x u = a)).card ≤ m) →
          ((S_atom i).filter (fun u => g_i u ≠ x u)).card + m ≥ (S_atom i).card := by
    intro i; exact exists_count_preserving_relabeling_helper (S_atom i) x
  choose g_atom hg_outside hg_freq hg_changes using h_per_atom

  -- ── Step 4: Combined relabeling ────────────────────────────────────────────
  -- For each u, use the relabeling of u's own atom
  set relabeled : Fin n → Fin ell := fun u => g_atom (B.atomIndex u) u with hrelabeled_def

  use relabeled
  refine ⟨?outside, ?counts, ?bound⟩

  -- ── Property 1: relabeled agrees with x outside S ─────────────────────────
  case outside =>
    intro u hu
    show g_atom (B.atomIndex u) u = x u
    exact hg_outside (B.atomIndex u) u (fun h => hu (Finset.filter_subset _ S h))

  -- ── Property 2: per-atom count preservation on S ──────────────────────────
  case counts =>
    intro i a
    -- Both sides equal ((S_atom i).filter (... = a)).card via the helper
    -- Left side: S.filter (atomIndex = i ∧ relabeled = a)
    -- For u with atomIndex u = i: relabeled u = g_atom i u
    -- For u with atomIndex u ≠ i: u ∉ S.filter (atomIndex = i ∧ ...) anyway
    have h_left : S.filter (fun u => B.atomIndex u = i ∧ relabeled u = a) =
        (S_atom i).filter (fun u => g_atom i u = a) := by
      ext u; simp only [Finset.mem_filter, hS_atom_def, hrelabeled_def]
      constructor
      · rintro ⟨huS, hi, ha⟩; exact ⟨⟨huS, hi⟩, hi ▸ ha⟩
      · rintro ⟨⟨huS, hi⟩, ha⟩; exact ⟨huS, hi, hi ▸ ha⟩
    have h_right : S.filter (fun u => B.atomIndex u = i ∧ x u = a) =
        (S_atom i).filter (fun u => x u = a) := by
      ext u; simp only [Finset.mem_filter, hS_atom_def]
      exact ⟨fun ⟨huS, hi, ha⟩ => ⟨⟨huS, hi⟩, ha⟩,
             fun ⟨⟨huS, hi⟩, ha⟩ => ⟨huS, hi, ha⟩⟩
    rw [h_left, h_right]
    exact hg_freq i a

  -- ── Property 3: total changes ≥ eta * |S| ─────────────────────────────────
  case bound =>
    -- Strategy: construct a B-measurable majority labeling f̃, apply h_not_conc,
    -- then show changes ≥ disagreement(f̃) > eta * |S|.

    -- 3a. For each atom i, pick the most frequent label in S_i
    have h_max_label : ∀ i : Fin B.numAtoms, ∃ a_star : Fin ell,
        ∀ b : Fin ell, ((S_atom i).filter (fun u => x u = b)).card ≤
                        ((S_atom i).filter (fun u => x u = a_star)).card := by
      intro i
      haveI : Nonempty (Fin ell) := ⟨⟨0, hell_pos⟩⟩
      obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ
        (fun b => ((S_atom i).filter (fun u => x u = b)).card)
        (Finset.univ_nonempty)
      exact ⟨a, fun b => ha b (Finset.mem_univ b)⟩
    choose majorLabel h_majorLabel using h_max_label

    -- 3b. Define the majority function and show it's B-measurable
    set f_tilde : Fin n → Fin ell := fun u => majorLabel (B.atomIndex u) with hf_tilde_def
    have hf_meas : B.IsMeasurable f_tilde := by
      intro u v huv; simp only [hf_tilde_def, huv]

    -- 3c. Apply h_not_conc: disagreement > eta * |S|
    have h_disagree_gt : eta * ↑S.card <
        ↑(S.filter fun u => x u ≠ f_tilde u).card := h_not_conc f_tilde hf_meas

    -- 3d. Decompose changes and disagreement by atoms
    have h_change_by_atom : (S.filter fun u => relabeled u ≠ x u).card =
        ∑ i : Fin B.numAtoms,
          ((S_atom i).filter fun u => relabeled u ≠ x u).card := by
      rw [show S.filter (fun u => relabeled u ≠ x u) =
          S.filter (fun u => (fun v => relabeled v ≠ x v) u) from rfl]
      exact filter_card_sum_atoms B S (fun u => relabeled u ≠ x u)

    have h_disagree_by_atom : (S.filter fun u => x u ≠ f_tilde u).card =
        ∑ i : Fin B.numAtoms,
          ((S_atom i).filter fun u => x u ≠ f_tilde u).card := by
      exact filter_card_sum_atoms B S (fun u => x u ≠ f_tilde u)

    -- 3e. Per-atom: relabeled u = g_atom i u when u ∈ S_atom i
    have h_changes_eq : ∀ i : Fin B.numAtoms,
        ((S_atom i).filter fun u => relabeled u ≠ x u).card =
        ((S_atom i).filter fun u => g_atom i u ≠ x u).card := by
      intro i; congr 1; ext u
      simp only [Finset.mem_filter, hS_atom_def, hrelabeled_def]
      constructor
      · rintro ⟨⟨huS, hi⟩, hne⟩; exact ⟨⟨huS, hi⟩, hi ▸ hne⟩
      · rintro ⟨⟨huS, hi⟩, hne⟩; exact ⟨⟨huS, hi⟩, hi ▸ hne⟩

    -- 3f. Per-atom: f_tilde u = majorLabel i when u ∈ S_atom i
    have h_disagree_eq : ∀ i : Fin B.numAtoms,
        ((S_atom i).filter fun u => x u ≠ f_tilde u).card =
        (S_atom i).card - ((S_atom i).filter fun u => x u = majorLabel i).card := by
      intro i
      -- On S_atom i, f_tilde u = majorLabel i
      have hf_on_atom : ∀ u ∈ S_atom i, f_tilde u = majorLabel i := by
        intro u hu
        simp only [hf_tilde_def, (Finset.mem_filter.mp hu).2]
      -- Rewrite the filter to use majorLabel i directly
      have h_eq : (S_atom i).filter (fun u => x u ≠ f_tilde u) =
          (S_atom i).filter (fun u => x u ≠ majorLabel i) := by
        ext u; simp only [Finset.mem_filter]
        constructor
        · intro ⟨hu, hne⟩; exact ⟨hu, hf_on_atom u hu ▸ hne⟩
        · intro ⟨hu, hne⟩; exact ⟨hu, hf_on_atom u hu ▸ hne⟩
      rw [h_eq]
      -- |A.filter (≠ c)| = |A| - |A.filter (= c)|
      have h_compl : ((S_atom i).filter (fun u => x u = majorLabel i)).card +
          ((S_atom i).filter (fun u => x u ≠ majorLabel i)).card =
          (S_atom i).card :=
        Finset.filter_card_add_filter_neg_card_eq_card (p := fun u => x u = majorLabel i)
      omega

    -- 3g. Per-atom bound: changes_i ≥ disagree_i
    -- From the helper: changes_i + m_i ≥ |S_i| where m_i = freq(majorLabel_i)
    -- And disagree_i = |S_i| - m_i, so changes_i ≥ disagree_i
    have h_per_atom_ge : ∀ i : Fin B.numAtoms,
        ((S_atom i).filter fun u => g_atom i u ≠ x u).card ≥
        ((S_atom i).filter fun u => x u ≠ f_tilde u).card := by
      intro i
      rw [h_disagree_eq i]
      have h_bound := hg_changes i
        ((S_atom i).filter fun u => x u = majorLabel i).card
        (h_majorLabel i)
      omega

    -- 3h. Sum over atoms: total changes ≥ total disagreement
    have h_total_ge : (S.filter fun u => relabeled u ≠ x u).card ≥
        (S.filter fun u => x u ≠ f_tilde u).card := by
      rw [h_change_by_atom, h_disagree_by_atom]
      apply Finset.sum_le_sum
      intro i _
      rw [h_changes_eq i]
      exact h_per_atom_ge i

    -- 3i. Final: cast to ℝ and combine inequalities
    have h_cast : (↑(S.filter fun u => relabeled u ≠ x u).card : ℝ) ≥
        ↑(S.filter fun u => x u ≠ f_tilde u).card := by
      exact_mod_cast h_total_ge
    linarith

/-- Existence of the count-preserving relabeling for x not concentrated on S. -/
theorem exists_count_preserving_relabeling {n ell : ℕ}
    (B : Factor (Fin n)) (x : Fin n → Fin ell) (S : Finset (Fin n))
    (eta : ℝ) (h_not_conc : ¬IsConcentratedOn x B S eta) :
    ∃ r : CountPreservingRelabeling B x S,
      r.changed_lower_bound = eta * S.card := by
  obtain ⟨relabeled, h_unchanged, h_count_preserved, h_actual_changes⟩ :=
    cyclic_shift_relabeling_exists B x S eta h_not_conc
  use ⟨relabeled, h_count_preserved, h_unchanged, eta * S.card, h_actual_changes⟩

-- ============================================================================
-- Bipartite edge decomposition
-- ============================================================================

/-- The valRect drop under left-label changes decomposes as a sum over left vertices.

    In a bipartite graph, edges from different left vertices are disjoint: edge (u,v)
    depends only on u's left label and v's right label. Therefore, changing all left
    labels simultaneously produces the same drop as summing individual per-vertex drops.

    Under full satisfaction, every edge is satisfied by x, so each violationsOnChange
    term equals the number of edges from u that lose satisfaction — a genuine ℕ count.
    The ℕ→ℝ cast is then exact. -/
theorem valRect_drop_eq_sum_violations {n d ell : ℕ}
    (I : TwoCSP n d ell)
    (x : Assignment n ell) (S T : Finset (Fin n))
    (x'_left : Fin n → Fin ell)
    (h_full_sat : I.fullySatisfies x S T) :
    let x' : Assignment n ell := ⟨x'_left, x.right⟩
    (I.valRect x S T : ℝ) - I.valRect x' S T =
    ∑ u ∈ S, (I.violationsOnChange x S T u (x'_left u) : ℝ) := by
  -- Express both sides as cardinalities of unsatisfied edge sets, then partition by fst.
  set E := I.graph.edgesBetween S T with hE_def
  have h_fs := h_full_sat; rw [TwoCSP.fullySatisfies] at h_fs
  have h_all_sat := (TwoCSP.fullySatisfies_iff I x S T).mp
    (show I.fullySatisfies x S T from h_full_sat)
  have h_E_info : ∀ u v : Fin n, (u, v) ∈ E → u ∈ S ∧ v ∈ T ∧ I.graph.edge u v := by
    intro u v he
    simp only [hE_def, BipartiteGraph.edgesBetween, Finset.mem_filter, Finset.mem_product] at he
    exact ⟨he.1.1, he.1.2, he.2⟩
  -- Total unsatisfied edges under x'
  set total_unsat := E.filter (fun p : Fin n × Fin n =>
    ¬I.constraint p.1 p.2 (x'_left p.1) (x.right p.2)) with h_total_def
  -- LHS = total_unsat.card (in ℕ, since valRect x = E.card under full sat)
  have h_lhs_nat : I.valRect x S T - I.valRect ⟨x'_left, x.right⟩ S T =
      total_unsat.card := by
    have h_E_card : I.valRect x S T = E.card := by rw [h_fs]
    have h_valRect_eq : I.valRect ⟨x'_left, x.right⟩ S T =
        (E.filter (fun p : Fin n × Fin n =>
          I.constraint p.1 p.2 (x'_left p.1) (x.right p.2))).card := rfl
    have h_comp : (E.filter (fun p : Fin n × Fin n =>
        I.constraint p.1 p.2 (x'_left p.1) (x.right p.2))).card + total_unsat.card = E.card :=
      Finset.filter_card_add_filter_neg_card_eq_card (s := E)
        (fun p : Fin n × Fin n => I.constraint p.1 p.2 (x'_left p.1) (x.right p.2))
    rw [h_E_card, h_valRect_eq]; omega
  -- For each u: violations(u) = |per-vertex unsatisfied edges|
  -- Under full sat, the only unsatisfied edges under (update at u) are from vertex u,
  -- and these match the unsatisfied edges from u under x'.
  have h_viol_nat : ∀ u ∈ S,
      I.violationsOnChange x S T u (x'_left u) =
      (total_unsat.filter fun p => p.1 = u).card := by
    intro u _
    show I.valRect x S T -
      I.valRect { x with left := Function.update x.left u (x'_left u) } S T =
      (total_unsat.filter fun p => p.1 = u).card
    rw [h_fs]
    -- The unsatisfied edges under update_at_u = total_unsat restricted to fst = u
    have h_neg_eq : E.filter (fun p : Fin n × Fin n =>
        ¬I.constraint p.1 p.2 ((Function.update x.left u (x'_left u)) p.1) (x.right p.2)) =
        total_unsat.filter (fun p => p.1 = u) := by
      ext ⟨u', v⟩
      constructor
      · intro hmem
        have he := (Finset.mem_filter.mp hmem).1
        have h_unsat := (Finset.mem_filter.mp hmem).2
        have h_eq : u' = u := by
          by_contra h_ne; apply h_unsat
          rw [Function.update_of_ne h_ne]
          obtain ⟨huS, hvT, hedge⟩ := h_E_info u' v he
          exact h_all_sat u' v huS hvT hedge
        subst h_eq
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_filter.mpr ⟨he, by rwa [Function.update_self] at h_unsat⟩, rfl⟩
      · intro hmem
        have ⟨h_total, h_fst⟩ := Finset.mem_filter.mp hmem
        have he := (Finset.mem_filter.mp h_total).1
        have h_unsat := (Finset.mem_filter.mp h_total).2
        subst h_fst
        exact Finset.mem_filter.mpr ⟨he, by rw [Function.update_self]; exact h_unsat⟩
    have h_valRect_upd : I.valRect { x with left := Function.update x.left u (x'_left u) } S T =
        (E.filter (fun p : Fin n × Fin n =>
          I.constraint p.1 p.2 ((Function.update x.left u (x'_left u)) p.1) (x.right p.2))).card := rfl
    have h_comp_u := Finset.filter_card_add_filter_neg_card_eq_card (s := E)
      (fun p : Fin n × Fin n =>
        I.constraint p.1 p.2 ((Function.update x.left u (x'_left u)) p.1) (x.right p.2))
    have h_card_neg := congr_arg Finset.card h_neg_eq
    rw [← hE_def, h_valRect_upd, ← h_card_neg]; omega
  -- Partition: total_unsat.card = Σ_{u ∈ S} |(total_unsat ∩ {fst = u})|
  have h_partition : total_unsat.card =
      ∑ u ∈ S, (total_unsat.filter fun p => p.1 = u).card := by
    have h_fst_in_S : ∀ e ∈ total_unsat, e.1 ∈ S := by
      intro ⟨u, v⟩ he; exact (h_E_info u v (Finset.mem_filter.mp he).1).1
    have h_eq : total_unsat = S.biUnion (fun u => total_unsat.filter fun p => p.1 = u) := by
      ext ⟨u', v⟩; simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun he => ⟨u', h_fst_in_S ⟨u', v⟩ he, he, rfl⟩,
             fun ⟨_, _, he, rfl⟩ => he⟩
    have h_disj : ∀ u₁ ∈ S, ∀ u₂ ∈ S, u₁ ≠ u₂ →
        Disjoint (total_unsat.filter fun p => p.1 = u₁)
                 (total_unsat.filter fun p => p.1 = u₂) := by
      intro u₁ _ u₂ _ hne; rw [Finset.disjoint_filter]
      intro ⟨u, _⟩ _ h1 h2; exact hne (h1.symm.trans h2)
    conv_lhs => rw [h_eq]
    exact Finset.card_biUnion h_disj
  -- Combine: introduce the let binding, then work with the concrete type
  intro x'
  show (I.valRect x S T : ℝ) - ↑(I.valRect ⟨x'_left, x.right⟩ S T) =
    ∑ u ∈ S, (I.violationsOnChange x S T u (x'_left u) : ℝ)
  have h_lhs_ge : I.valRect ⟨x'_left, x.right⟩ S T ≤ I.valRect x S T := by
    rw [h_fs]; exact I.valRect_le ⟨x'_left, x.right⟩ S T
  rw [show (I.valRect x S T : ℝ) - ↑(I.valRect ⟨x'_left, x.right⟩ S T) =
      ↑(I.valRect x S T - I.valRect ⟨x'_left, x.right⟩ S T) from by
    push_cast [Nat.cast_sub h_lhs_ge]; ring]
  rw [h_lhs_nat, h_partition]; push_cast
  exact Finset.sum_congr rfl (fun u hu => congr_arg _ (h_viol_nat u hu).symm)

-- ============================================================================
-- Robustness-based value drop
-- ============================================================================

/-- When x fully satisfies E(S,T) and only left labels change, the total
    decrease in satisfaction equals the sum of per-vertex violations.
    Since edges from different left vertices are disjoint, violations add up. -/
theorem valRect_drop_from_left_changes {n d ell : ℕ}
    (I : TwoCSP n d ell)
    (x : Assignment n ell) (S T : Finset (Fin n))
    (x'_left : Fin n → Fin ell)
    {eps : ℝ} (_hε : 0 < eps)
    (h_full_sat : I.fullySatisfies x S T)
    (h_robust : IsLocallyRobust I x S T eps) :
    let x' : Assignment n ell := ⟨x'_left, x.right⟩
    let changed_S := S.filter (fun u => x'_left u ≠ x.left u)
    (I.valRect x S T : ℝ) - I.valRect x' S T ≥ eps / 2 * d * changed_S.card := by
  set x' : Assignment n ell := ⟨x'_left, x.right⟩
  set changed_S := S.filter (fun u => x'_left u ≠ x.left u)

  -- For each changed u ∈ S: the violation count is ≥ (ε/2)d
  have h_drop_per_vertex : ∀ u ∈ changed_S,
      I.violationsOnChange x S T u (x'_left u) ≥ eps / 2 * d := by
    intro u hu_changed
    have hu_in_S : u ∈ S := (Finset.mem_filter.mp hu_changed).1
    have hu_diff : x'_left u ≠ x.left u := (Finset.mem_filter.mp hu_changed).2
    exact h_robust u hu_in_S (x'_left u) hu_diff

  -- For unchanged u: relabeling u doesn't change the value
  have _h_unchanged_per_vertex : ∀ u ∈ S, u ∉ changed_S →
      I.violationsOnChange x S T u (x'_left u) = 0 := by
    intro u hu_in_S hu_not_changed
    have h_eq : x'_left u = x.left u := by
      by_contra h_ne
      exact hu_not_changed (Finset.mem_filter.mpr ⟨hu_in_S, h_ne⟩)
    unfold TwoCSP.violationsOnChange
    rw [h_eq, Function.update_eq_self]
    cases x; simp

  -- The value drop decomposes as a sum over vertices in S
  have h_sum_decomposition :
      (I.valRect x S T : ℝ) - I.valRect x' S T =
      ∑ u ∈ S, (I.violationsOnChange x S T u (x'_left u) : ℝ) :=
    valRect_drop_eq_sum_violations I x S T x'_left h_full_sat

  -- Combine: sum over S, then bound non-changed vertices by 0
  calc (I.valRect x S T : ℝ) - I.valRect x' S T
      = ∑ u ∈ S, (I.violationsOnChange x S T u (x'_left u) : ℝ) := h_sum_decomposition
    _ ≥ ∑ u ∈ changed_S, (I.violationsOnChange x S T u (x'_left u) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S)
          (fun _ _ _ => Nat.cast_nonneg _)
    _ ≥ ∑ _ ∈ changed_S, (eps / 2 * ↑d : ℝ) :=
        Finset.sum_le_sum (fun u hu => h_drop_per_vertex u hu)
    _ = eps / 2 * ↑d * ↑changed_S.card := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

-- ============================================================================
-- Projected stability and drop helper lemmas
-- ============================================================================

/-- Projected stability: when per-atom projected-label distributions match on S and T,
    the valRect difference is bounded by 2σ²γnd.

    The proof adapts `valRect_factor_approx` (which uses ℓ² for full-label distributions)
    to the projected setting. Since `proj_consistent` ensures constraints depend only on
    projected labels, the inner product decomposition has σ² terms instead of ℓ². -/
theorem valRect_proj_factor_approx {n d ell sigma_size : ℕ}
    (P : ProjectionConsistentCSP n d ell sigma_size)
    (x x' : Assignment n ell)
    (S T : Finset (Fin n))
    (h_proj_distL : ∀ (i : Fin P.factorL.numAtoms) (σ : Fin sigma_size),
      (S.filter fun u => P.factorL.atomIndex u = i ∧ P.proj (x.left u) = σ).card =
      (S.filter fun u => P.factorL.atomIndex u = i ∧ P.proj (x'.left u) = σ).card)
    (h_same_distR : ∀ (i : Fin P.factorR.numAtoms) (b : Fin ell),
      (T.filter fun v => P.factorR.atomIndex v = i ∧ x.right v = b).card =
      (T.filter fun v => P.factorR.atomIndex v = i ∧ x'.right v = b).card) :
    |(P.csp.valRect x S T : ℝ) - P.csp.valRect x' S T| ≤
      2 * sigma_size ^ 2 * P.gamma * (n * d) := by
  -- Proof strategy: canonical lift reduction + σ²-term counting.
  --
  -- Step 1: Define a canonical section lift : Fin sigma_size → Fin ell of proj.
  -- Step 2: Define x_c, x'_c that use only σ distinct labels (both sides).
  -- Step 3: Show valRect x = valRect x_c via proj_consistent on each edge.
  -- Step 4: Show per-atom full-label distributions match for x_c, x'_c.
  -- Step 5: Apply the intermediate WR value argument (as in valRect_factor_approx),
  --         but observe that only σ² label pairs give non-zero assignment cuts,
  --         yielding 2σ²γnd instead of 2ℓ²γnd.

  -- Define canonical section of proj
  let lift : Fin sigma_size → Fin ell := fun σ => (P.proj_surj σ).choose
  have h_lift_spec : ∀ σ, P.proj (lift σ) = σ :=
    fun σ => (P.proj_surj σ).choose_spec
  have h_lift_inj : Function.Injective lift := by
    intro σ₁ σ₂ h_eq
    have := congr_arg P.proj h_eq
    rwa [h_lift_spec, h_lift_spec] at this

  -- Define image of lift in Fin ell
  let lift_image : Finset (Fin ell) := Finset.image lift Finset.univ
  have h_image_card : lift_image.card = sigma_size :=
    Finset.card_image_of_injective _ h_lift_inj |>.trans (by simp [Fintype.card_fin])

  -- Define canonical assignments: project then lift back on BOTH sides
  let x_c : Assignment n ell :=
    ⟨fun u => lift (P.proj (x.left u)), fun v => lift (P.proj (x.right v))⟩
  let x'_c : Assignment n ell :=
    ⟨fun u => lift (P.proj (x'.left u)), fun v => lift (P.proj (x'.right v))⟩

  -- Step 3: valRect preserved by canonical lift (proj_consistent on each edge)
  have h_valRect_eq_c : P.csp.valRect x S T = P.csp.valRect x_c S T := by
    unfold TwoCSP.valRect; congr 1; ext ⟨u, v⟩; simp only [Finset.mem_filter]
    constructor
    · intro ⟨he, hc⟩
      exact ⟨he, (P.proj_consistent u v (x.left u) (x.right v)
        (lift (P.proj (x.left u))) (lift (P.proj (x.right v)))
        (h_lift_spec _).symm (h_lift_spec _).symm).mp hc⟩
    · intro ⟨he, hc⟩
      exact ⟨he, (P.proj_consistent u v
        (lift (P.proj (x.left u))) (lift (P.proj (x.right v)))
        (x.left u) (x.right v)
        (h_lift_spec _) (h_lift_spec _)).mp hc⟩

  have h_valRect_eq_c' : P.csp.valRect x' S T = P.csp.valRect x'_c S T := by
    unfold TwoCSP.valRect; congr 1; ext ⟨u, v⟩; simp only [Finset.mem_filter]
    constructor
    · intro ⟨he, hc⟩
      exact ⟨he, (P.proj_consistent u v (x'.left u) (x'.right v)
        (lift (P.proj (x'.left u))) (lift (P.proj (x'.right v)))
        (h_lift_spec _).symm (h_lift_spec _).symm).mp hc⟩
    · intro ⟨he, hc⟩
      exact ⟨he, (P.proj_consistent u v
        (lift (P.proj (x'.left u))) (lift (P.proj (x'.right v)))
        (x'.left u) (x'.right v)
        (h_lift_spec _) (h_lift_spec _)).mp hc⟩

  rw [h_valRect_eq_c, h_valRect_eq_c']

  -- Step 4: Per-atom full-label distributions match for canonical assignments
  -- Left: lift(proj(x.left u)) = a ↔ proj(x.left u) = lift⁻¹(a) (by injectivity)
  have h_distL_c : ∀ (i : Fin P.factorL.numAtoms) (a : Fin ell),
      (S.filter fun u => P.factorL.atomIndex u = i ∧ x_c.left u = a).card =
      (S.filter fun u => P.factorL.atomIndex u = i ∧ x'_c.left u = a).card := by
    intro i a
    by_cases ha : ∃ σ : Fin sigma_size, lift σ = a
    · -- a = lift σ: filter condition reduces to the projected condition
      obtain ⟨σ, rfl⟩ := ha
      -- x_c.left u = lift σ iff lift(proj(x.left u)) = lift σ iff proj(x.left u) = σ
      have h_eq1 : (S.filter fun u => P.factorL.atomIndex u = i ∧ x_c.left u = lift σ) =
                   (S.filter fun u => P.factorL.atomIndex u = i ∧ P.proj (x.left u) = σ) := by
        apply Finset.filter_congr; intro u _
        show (_ ∧ lift (P.proj (x.left u)) = lift σ) ↔ (_ ∧ P.proj (x.left u) = σ)
        exact and_congr_right' h_lift_inj.eq_iff
      have h_eq2 : (S.filter fun u => P.factorL.atomIndex u = i ∧ x'_c.left u = lift σ) =
                   (S.filter fun u => P.factorL.atomIndex u = i ∧ P.proj (x'.left u) = σ) := by
        apply Finset.filter_congr; intro u _
        show (_ ∧ lift (P.proj (x'.left u)) = lift σ) ↔ (_ ∧ P.proj (x'.left u) = σ)
        exact and_congr_right' h_lift_inj.eq_iff
      rw [h_eq1, h_eq2]; exact h_proj_distL i σ
    · -- a ∉ range(lift): both filters are empty since x_c, x'_c only use lifted labels
      push_neg at ha
      have h_empty1 : (S.filter fun u => P.factorL.atomIndex u = i ∧ x_c.left u = a) = ∅ := by
        apply Finset.filter_false_of_mem; intro u _
        show ¬(P.factorL.atomIndex u = i ∧ lift (P.proj (x.left u)) = a)
        exact fun ⟨_, h_eq⟩ => ha (P.proj (x.left u)) h_eq
      have h_empty2 : (S.filter fun u => P.factorL.atomIndex u = i ∧ x'_c.left u = a) = ∅ := by
        apply Finset.filter_false_of_mem; intro u _
        show ¬(P.factorL.atomIndex u = i ∧ lift (P.proj (x'.left u)) = a)
        exact fun ⟨_, h_eq⟩ => ha (P.proj (x'.left u)) h_eq
      rw [h_empty1, h_empty2]

  -- Right: project-then-lift; h_same_distR gives full label matching which implies this
  have h_distR_c : ∀ (i : Fin P.factorR.numAtoms) (b : Fin ell),
      (T.filter fun v => P.factorR.atomIndex v = i ∧ x_c.right v = b).card =
      (T.filter fun v => P.factorR.atomIndex v = i ∧ x'_c.right v = b).card := by
    intro i b
    by_cases hb : ∃ τ : Fin sigma_size, lift τ = b
    · -- b = lift τ: decompose by proj preimage, use h_same_distR on each fiber
      obtain ⟨τ, rfl⟩ := hb
      have h_eq1 : (T.filter fun v => P.factorR.atomIndex v = i ∧ x_c.right v = lift τ) =
                   (T.filter fun v => P.factorR.atomIndex v = i ∧ P.proj (x.right v) = τ) := by
        apply Finset.filter_congr; intro v _
        show (_ ∧ lift (P.proj (x.right v)) = lift τ) ↔ (_ ∧ P.proj (x.right v) = τ)
        exact and_congr_right' h_lift_inj.eq_iff
      have h_eq2 : (T.filter fun v => P.factorR.atomIndex v = i ∧ x'_c.right v = lift τ) =
                   (T.filter fun v => P.factorR.atomIndex v = i ∧ P.proj (x'.right v) = τ) := by
        apply Finset.filter_congr; intro v _
        show (_ ∧ lift (P.proj (x'.right v)) = lift τ) ↔ (_ ∧ P.proj (x'.right v) = τ)
        exact and_congr_right' h_lift_inj.eq_iff
      rw [h_eq1, h_eq2]
      -- Projected right distributions match: decompose proj⁻¹(τ) into fibers
      -- {v : atomIdx=i ∧ proj(right v)=τ} = ⊔_{b : proj b = τ} {v : atomIdx=i ∧ right v = b}
      -- Each fiber card matches by h_same_distR, so the union cards match.
      let fiber := Finset.univ.filter (fun b : Fin ell => P.proj b = τ)
      -- Decompose the projected filter into a biUnion over fibers
      have h_decomp_x : (T.filter fun v => P.factorR.atomIndex v = i ∧ P.proj (x.right v) = τ) =
          fiber.biUnion (fun b => T.filter fun v => P.factorR.atomIndex v = i ∧ x.right v = b) := by
        ext v; simp only [Finset.mem_filter, Finset.mem_biUnion]; constructor
        · intro ⟨hv, hi, hproj⟩
          exact ⟨x.right v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hproj⟩, hv, hi, rfl⟩
        · intro ⟨b, hb_mem, hv, hi, hb_eq⟩
          have hproj_b := (Finset.mem_filter.mp hb_mem).2
          exact ⟨hv, hi, hb_eq ▸ hproj_b⟩
      have h_decomp_x' : (T.filter fun v => P.factorR.atomIndex v = i ∧ P.proj (x'.right v) = τ) =
          fiber.biUnion (fun b => T.filter fun v => P.factorR.atomIndex v = i ∧ x'.right v = b) := by
        ext v; simp only [Finset.mem_filter, Finset.mem_biUnion]; constructor
        · intro ⟨hv, hi, hproj⟩
          exact ⟨x'.right v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hproj⟩, hv, hi, rfl⟩
        · intro ⟨b, hb_mem, hv, hi, hb_eq⟩
          have hproj_b := (Finset.mem_filter.mp hb_mem).2
          exact ⟨hv, hi, hb_eq ▸ hproj_b⟩
      -- Disjointness: filters for different b values are disjoint
      have h_disj_x : ∀ b₁ ∈ fiber, ∀ b₂ ∈ fiber, b₁ ≠ b₂ →
          Disjoint (T.filter fun v => P.factorR.atomIndex v = i ∧ x.right v = b₁)
                   (T.filter fun v => P.factorR.atomIndex v = i ∧ x.right v = b₂) := by
        intro b₁ _ b₂ _ hne; rw [Finset.disjoint_filter]
        intro v _ ⟨_, h1⟩ ⟨_, h2⟩; exact hne (h1.symm.trans h2)
      have h_disj_x' : ∀ b₁ ∈ fiber, ∀ b₂ ∈ fiber, b₁ ≠ b₂ →
          Disjoint (T.filter fun v => P.factorR.atomIndex v = i ∧ x'.right v = b₁)
                   (T.filter fun v => P.factorR.atomIndex v = i ∧ x'.right v = b₂) := by
        intro b₁ _ b₂ _ hne; rw [Finset.disjoint_filter]
        intro v _ ⟨_, h1⟩ ⟨_, h2⟩; exact hne (h1.symm.trans h2)
      rw [h_decomp_x, h_decomp_x', Finset.card_biUnion h_disj_x, Finset.card_biUnion h_disj_x']
      exact Finset.sum_congr rfl (fun b _ => h_same_distR i b)
    · -- b ∉ range(lift): both filters are empty
      push_neg at hb
      have h_empty1 : (T.filter fun v => P.factorR.atomIndex v = i ∧ x_c.right v = b) = ∅ := by
        apply Finset.filter_false_of_mem; intro v _
        show ¬(P.factorR.atomIndex v = i ∧ lift (P.proj (x.right v)) = b)
        exact fun ⟨_, h_eq⟩ => hb (P.proj (x.right v)) h_eq
      have h_empty2 : (T.filter fun v => P.factorR.atomIndex v = i ∧ x'_c.right v = b) = ∅ := by
        apply Finset.filter_false_of_mem; intro v _
        show ¬(P.factorR.atomIndex v = i ∧ lift (P.proj (x'.right v)) = b)
        exact fun ⟨_, h_eq⟩ => hb (P.proj (x'.right v)) h_eq
      rw [h_empty1, h_empty2]

  -- Step 5: Triangle inequality via intermediate WR value m
  -- Key: only σ² label pairs have non-zero assignment cuts for x_c, x'_c
  suffices h : ∃ m : ℝ,
      |↑(P.csp.valRect x_c S T) - m| ≤ ↑sigma_size ^ 2 * P.gamma * (↑n * ↑d) ∧
      |↑(P.csp.valRect x'_c S T) - m| ≤ ↑sigma_size ^ 2 * P.gamma * (↑n * ↑d) by
    obtain ⟨m, hx_c, hx'_c⟩ := h
    have h_split : (↑(P.csp.valRect x_c S T) : ℝ) - ↑(P.csp.valRect x'_c S T) =
        (↑(P.csp.valRect x_c S T) - m) + (m - ↑(P.csp.valRect x'_c S T)) := by ring
    calc |(↑(P.csp.valRect x_c S T) : ℝ) - ↑(P.csp.valRect x'_c S T)|
        = |(↑(P.csp.valRect x_c S T) - m) + (m - ↑(P.csp.valRect x'_c S T))| :=
          congr_arg abs h_split
      _ ≤ |↑(P.csp.valRect x_c S T) - m| + |m - ↑(P.csp.valRect x'_c S T)| :=
          abs_add _ _
      _ ≤ ↑sigma_size ^ 2 * P.gamma * (↑n * ↑d) + ↑sigma_size ^ 2 * P.gamma * (↑n * ↑d) := by
          linarith [abs_sub_comm m ↑(P.csp.valRect x'_c S T)]
      _ = 2 * ↑sigma_size ^ 2 * P.gamma * (↑n * ↑d) := by ring

  -- Define WR-approximated intermediate value m (same as in valRect_factor_approx)
  let A := P.toAgreementCSPOnExpander
  set m : ℝ := ∑ a : Fin ell, ∑ b_label : Fin ell,
    innerProd (fun u v => (A.decomps a b_label).eval u v)
             (fun u v => (assignmentCut x_c a b_label S T).eval u v)
  -- m(x_c) = m(x'_c) by wr_inner_product_invariant
  have hm_eq : m = ∑ a : Fin ell, ∑ b_label : Fin ell,
      innerProd (fun u v => (A.decomps a b_label).eval u v)
               (fun u v => (assignmentCut x'_c a b_label S T).eval u v) := by
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b_label _
    exact wr_inner_product_invariant A x_c x'_c S T a b_label h_distL_c h_distR_c
  -- Key observation: for labels outside range(lift), assignment cuts have empty S or T,
  -- so the inner product with any function is 0.
  -- This means the error sum Σ_{a,b} |⟨g-h, cut⟩| has only σ² non-zero terms.
  -- Key observation: for labels outside range(lift), assignment cuts have empty S or T,
  -- so the inner product with any function is 0. This means the error sum has only
  -- σ² non-zero terms, enabling the tighter bound.
  -- (Used in the bound proofs below.)

  -- Helper: when a ∉ lift_image, assignmentCut has empty S-part (no vertex gets label a)
  have h_cut_zero_a : ∀ (y : Assignment n ell),
      (∀ u, y.left u = lift (P.proj (x.left u)) ∨ y.left u = lift (P.proj (x'.left u))) →
      (∀ v, y.right v = lift (P.proj (x.right v)) ∨ y.right v = lift (P.proj (x'.right v))) →
      ∀ a : Fin ell, a ∉ lift_image → ∀ b_label : Fin ell,
      innerProd (fun u v =>
        ↑(constraintIndicator A.csp a b_label u v) - (A.decomps a b_label).eval u v)
        (fun u v => (assignmentCut y a b_label S T).eval u v) = 0 := by
    intro y hy_left _ a ha b_label
    have h_empty_S : (assignmentCut y a b_label S T).S = ∅ := by
      show S.filter (fun u => y.left u = a) = ∅
      apply Finset.filter_false_of_mem; intro u _ h_eq
      rcases hy_left u with h | h <;>
        exact ha (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, h ▸ h_eq⟩)
    simp only [innerProd]
    apply Finset.sum_eq_zero; intro u _; apply Finset.sum_eq_zero; intro v _
    have : (assignmentCut y a b_label S T).eval u v = 0 := by
      simp only [CutFunction.eval, h_empty_S, Finset.not_mem_empty, false_and, ite_false]
    rw [this, mul_zero]
  -- Helper: when b ∉ lift_image, assignmentCut has empty T-part
  have h_cut_zero_b : ∀ (y : Assignment n ell),
      (∀ u, y.left u = lift (P.proj (x.left u)) ∨ y.left u = lift (P.proj (x'.left u))) →
      (∀ v, y.right v = lift (P.proj (x.right v)) ∨ y.right v = lift (P.proj (x'.right v))) →
      ∀ a : Fin ell, ∀ b_label : Fin ell, b_label ∉ lift_image →
      innerProd (fun u v =>
        ↑(constraintIndicator A.csp a b_label u v) - (A.decomps a b_label).eval u v)
        (fun u v => (assignmentCut y a b_label S T).eval u v) = 0 := by
    intro y _ hy_right a b_label hb
    have h_empty_T : (assignmentCut y a b_label S T).T = ∅ := by
      show T.filter (fun v => y.right v = b_label) = ∅
      apply Finset.filter_false_of_mem; intro v _ h_eq
      rcases hy_right v with h | h <;>
        exact hb (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, h ▸ h_eq⟩)
    simp only [innerProd]
    apply Finset.sum_eq_zero; intro u _; apply Finset.sum_eq_zero; intro v _
    have : (assignmentCut y a b_label S T).eval u v = 0 := by
      simp only [CutFunction.eval, h_empty_T, Finset.not_mem_empty, and_false, ite_false]
    rw [this, mul_zero]
  -- x_c and x'_c only use labels in lift_image
  have h_xc_left : ∀ u, x_c.left u = lift (P.proj (x.left u)) ∨
      x_c.left u = lift (P.proj (x'.left u)) := fun u => Or.inl rfl
  have h_xc_right : ∀ v, x_c.right v = lift (P.proj (x.right v)) ∨
      x_c.right v = lift (P.proj (x'.right v)) := fun v => Or.inl rfl
  have h_xc'_left : ∀ u, x'_c.left u = lift (P.proj (x.left u)) ∨
      x'_c.left u = lift (P.proj (x'.left u)) := fun u => Or.inr rfl
  have h_xc'_right : ∀ v, x'_c.right v = lift (P.proj (x.right v)) ∨
      x'_c.right v = lift (P.proj (x'.right v)) := fun v => Or.inr rfl
  -- Common bound proof: for any y using only lift_image labels,
  -- |val(y) - m_y| ≤ σ²γnd where m_y uses the same decomps
  -- We factor out the common proof structure into a suffices
  have h_bound_template : ∀ (y : Assignment n ell),
      (∀ u, y.left u = lift (P.proj (x.left u)) ∨ y.left u = lift (P.proj (x'.left u))) →
      (∀ v, y.right v = lift (P.proj (x.right v)) ∨ y.right v = lift (P.proj (x'.right v))) →
      |↑(A.csp.valRect y S T) - ∑ a : Fin ell, ∑ b_label : Fin ell,
        innerProd (fun u v => (A.decomps a b_label).eval u v)
                 (fun u v => (assignmentCut y a b_label S T).eval u v)| ≤
      ↑sigma_size ^ 2 * A.gamma * (↑n * ↑d) := by
    intro y hy_left hy_right
    rw [valRect_decomposition_real A.csp y S T]
    -- val(y) - m_y = Σ_{a,b} ⟨error, cut_y⟩
    have h_diff : (∑ a : Fin ell, ∑ b_label : Fin ell,
        innerProd (fun u v => ↑(constraintIndicator A.csp a b_label u v))
                 (fun u v => (assignmentCut y a b_label S T).eval u v)) -
      (∑ a : Fin ell, ∑ b_label : Fin ell,
        innerProd (fun u v => (A.decomps a b_label).eval u v)
                 (fun u v => (assignmentCut y a b_label S T).eval u v)) =
      ∑ a : Fin ell, ∑ b_label : Fin ell,
        innerProd (fun u v =>
          ↑(constraintIndicator A.csp a b_label u v) -
          (A.decomps a b_label).eval u v)
        (fun u v => (assignmentCut y a b_label S T).eval u v) := by
      simp only [← Finset.sum_sub_distrib]
      congr 1; ext a; congr 1; ext b_label
      simp only [innerProd]
      rw [← Finset.sum_sub_distrib]
      congr 1; ext u
      rw [← Finset.sum_sub_distrib]
      congr 1; ext v; ring
    rw [h_diff]
    -- Double triangle inequality
    calc |∑ a : Fin ell, ∑ b_label : Fin ell,
          innerProd (fun u v =>
            ↑(constraintIndicator A.csp a b_label u v) -
            (A.decomps a b_label).eval u v)
          (fun u v => (assignmentCut y a b_label S T).eval u v)|
        ≤ ∑ a : Fin ell, ∑ b_label : Fin ell,
          |innerProd (fun u v =>
            ↑(constraintIndicator A.csp a b_label u v) -
            (A.decomps a b_label).eval u v)
          (fun u v => (assignmentCut y a b_label S T).eval u v)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum (fun a _ => Finset.abs_sum_le_sum_abs _ _))
      -- Restrict to lift_image × lift_image (non-lift terms are 0)
      _ = ∑ a ∈ lift_image, ∑ b_label ∈ lift_image,
          |innerProd (fun u v =>
            ↑(constraintIndicator A.csp a b_label u v) -
            (A.decomps a b_label).eval u v)
          (fun u v => (assignmentCut y a b_label S T).eval u v)| := by
        -- Restrict double sum from Fin ell to lift_image using sum_subset
        symm
        -- Step 1: outer sum restriction (lift_image ⊆ univ, non-lift a terms are 0)
        have h_outer : ∑ a ∈ lift_image, ∑ b_label : Fin ell,
            |innerProd (fun u v =>
              ↑(constraintIndicator A.csp a b_label u v) -
              (A.decomps a b_label).eval u v)
            (fun u v => (assignmentCut y a b_label S T).eval u v)| =
          ∑ a : Fin ell, ∑ b_label : Fin ell,
            |innerProd (fun u v =>
              ↑(constraintIndicator A.csp a b_label u v) -
              (A.decomps a b_label).eval u v)
            (fun u v => (assignmentCut y a b_label S T).eval u v)| :=
          Finset.sum_subset (Finset.subset_univ _) (fun a _ ha =>
            Finset.sum_eq_zero (fun b _ => by
              rw [h_cut_zero_a y hy_left hy_right a ha b, abs_zero]))
        rw [← h_outer]
        -- Step 2: inner sum restriction for each a
        apply Finset.sum_congr rfl; intro a _
        exact Finset.sum_subset (Finset.subset_univ _) (fun b _ hb => by
          rw [h_cut_zero_b y hy_left hy_right a b hb, abs_zero])
      -- Each remaining term ≤ γnd
      _ ≤ ∑ _a ∈ lift_image, ∑ _b_label ∈ lift_image, A.gamma * (↑n * ↑d) := by
        apply Finset.sum_le_sum; intro a _
        apply Finset.sum_le_sum; intro b_label _
        exact A.decomps_approx a b_label (assignmentCut y a b_label S T)
      -- Count: σ² terms
      _ = ↑sigma_size ^ 2 * A.gamma * (↑n * ↑d) := by
        simp only [Finset.sum_const, h_image_card, nsmul_eq_mul, Nat.cast_pow]; ring
  refine ⟨m, ?_, ?_⟩
  · -- Bound: |val(x_c) - m| ≤ σ²γnd
    exact h_bound_template x_c h_xc_left h_xc_right
  · -- Bound: |val(x'_c) - m| ≤ σ²γnd
    rw [hm_eq]
    exact h_bound_template x'_c h_xc'_left h_xc'_right

/-- Linear stability: when per-atom projected distributions match and left projected
    labels use only σ_L values, the bound improves to 2σ_L·σ·γnd.

    The key is that when left projected labels range over σ_L < σ values, the inner
    product sum has at most σ_L · σ terms. With the right-side unchanged (σ_R = σ),
    this gives σ_L · σ instead of σ². -/
theorem valRect_linear_factor_approx {n d ell sigma_size : ℕ}
    (P : ProjectionConsistentCSP n d ell sigma_size)
    (sigmaL_size : ℕ)
    (x x' : Assignment n ell)
    (S T : Finset (Fin n))
    (h_left_range : ∀ u : Fin n, (P.proj (x.left u)).val < sigmaL_size)
    (h_left_range' : ∀ u : Fin n, (P.proj (x'.left u)).val < sigmaL_size)
    (h_proj_distL : ∀ (i : Fin P.factorL.numAtoms) (σ : Fin sigma_size),
      (S.filter fun u => P.factorL.atomIndex u = i ∧ P.proj (x.left u) = σ).card =
      (S.filter fun u => P.factorL.atomIndex u = i ∧ P.proj (x'.left u) = σ).card)
    (h_same_distR : ∀ (i : Fin P.factorR.numAtoms) (b : Fin ell),
      (T.filter fun v => P.factorR.atomIndex v = i ∧ x.right v = b).card =
      (T.filter fun v => P.factorR.atomIndex v = i ∧ x'.right v = b).card) :
    |(P.csp.valRect x S T : ℝ) - P.csp.valRect x' S T| ≤
      2 * ↑sigmaL_size * ↑sigma_size * P.gamma * (↑n * ↑d) := by
  -- Proof strategy: canonical lift reduction + σ_L·σ-term counting.
  -- Similar to valRect_proj_factor_approx, but restrict left labels to sigmaL_size values.
  --
  -- Step 1: Define a canonical section lift : Fin sigma_size → Fin ell of proj.
  -- Step 2: Define x_c, x'_c that use only σ distinct labels (both sides).
  -- Step 3: Show valRect x = valRect x_c via proj_consistent on each edge.
  -- Step 4: Show per-atom full-label distributions match for x_c, x'_c.
  -- Step 5: Apply the intermediate WR value argument, but restrict left sum to left_active
  --         (projected labels in {0,...,sigmaL_size-1}), yielding σ_L·σ terms instead of σ².

  -- Define canonical section of proj
  let lift : Fin sigma_size → Fin ell := fun σ => (P.proj_surj σ).choose
  have h_lift_spec : ∀ σ, P.proj (lift σ) = σ :=
    fun σ => (P.proj_surj σ).choose_spec
  have h_lift_inj : Function.Injective lift := by
    intro σ₁ σ₂ h_eq
    have := congr_arg P.proj h_eq
    rwa [h_lift_spec, h_lift_spec] at this

  -- Define image of lift in Fin ell
  let lift_image : Finset (Fin ell) := Finset.image lift Finset.univ
  have h_image_card : lift_image.card = sigma_size :=
    Finset.card_image_of_injective _ h_lift_inj |>.trans (by simp [Fintype.card_fin])

  -- Define restricted projected labels: those σ with σ.val < sigmaL_size
  let restricted_projs : Finset (Fin sigma_size) :=
    Finset.univ.filter (fun σ : Fin sigma_size => σ.val < sigmaL_size)
  let left_active : Finset (Fin ell) := restricted_projs.image lift
  have h_left_active_card_le : left_active.card ≤ sigmaL_size := by
    calc left_active.card
        ≤ restricted_projs.card := Finset.card_image_le
      _ = (restricted_projs.image Fin.val).card :=
          (Finset.card_image_of_injective _ Fin.val_injective).symm
      _ ≤ (Finset.range sigmaL_size).card := by
          apply Finset.card_le_card; intro x hx
          obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hx
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hσ).2
      _ = sigmaL_size := Finset.card_range _

  -- Define canonical assignments: project then lift back on BOTH sides
  let x_c : Assignment n ell :=
    ⟨fun u => lift (P.proj (x.left u)), fun v => lift (P.proj (x.right v))⟩
  let x'_c : Assignment n ell :=
    ⟨fun u => lift (P.proj (x'.left u)), fun v => lift (P.proj (x'.right v))⟩

  -- Step 3: valRect preserved by canonical lift (proj_consistent on each edge)
  have h_valRect_eq_c : P.csp.valRect x S T = P.csp.valRect x_c S T := by
    unfold TwoCSP.valRect; congr 1; ext ⟨u, v⟩; simp only [Finset.mem_filter]
    constructor
    · intro ⟨he, hc⟩
      exact ⟨he, (P.proj_consistent u v (x.left u) (x.right v)
        (lift (P.proj (x.left u))) (lift (P.proj (x.right v)))
        (h_lift_spec _).symm (h_lift_spec _).symm).mp hc⟩
    · intro ⟨he, hc⟩
      exact ⟨he, (P.proj_consistent u v
        (lift (P.proj (x.left u))) (lift (P.proj (x.right v)))
        (x.left u) (x.right v)
        (h_lift_spec _) (h_lift_spec _)).mp hc⟩

  have h_valRect_eq_c' : P.csp.valRect x' S T = P.csp.valRect x'_c S T := by
    unfold TwoCSP.valRect; congr 1; ext ⟨u, v⟩; simp only [Finset.mem_filter]
    constructor
    · intro ⟨he, hc⟩
      exact ⟨he, (P.proj_consistent u v (x'.left u) (x'.right v)
        (lift (P.proj (x'.left u))) (lift (P.proj (x'.right v)))
        (h_lift_spec _).symm (h_lift_spec _).symm).mp hc⟩
    · intro ⟨he, hc⟩
      exact ⟨he, (P.proj_consistent u v
        (lift (P.proj (x'.left u))) (lift (P.proj (x'.right v)))
        (x'.left u) (x'.right v)
        (h_lift_spec _) (h_lift_spec _)).mp hc⟩

  rw [h_valRect_eq_c, h_valRect_eq_c']

  -- Step 4: Per-atom full-label distributions match for canonical assignments
  -- Left: lift(proj(x.left u)) = a ↔ proj(x.left u) = lift⁻¹(a) (by injectivity)
  have h_distL_c : ∀ (i : Fin P.factorL.numAtoms) (a : Fin ell),
      (S.filter fun u => P.factorL.atomIndex u = i ∧ x_c.left u = a).card =
      (S.filter fun u => P.factorL.atomIndex u = i ∧ x'_c.left u = a).card := by
    intro i a
    by_cases ha : ∃ σ : Fin sigma_size, lift σ = a
    · -- a = lift σ: filter condition reduces to the projected condition
      obtain ⟨σ, rfl⟩ := ha
      -- x_c.left u = lift σ iff lift(proj(x.left u)) = lift σ iff proj(x.left u) = σ
      have h_eq1 : (S.filter fun u => P.factorL.atomIndex u = i ∧ x_c.left u = lift σ) =
                   (S.filter fun u => P.factorL.atomIndex u = i ∧ P.proj (x.left u) = σ) := by
        apply Finset.filter_congr; intro u _
        show (_ ∧ lift (P.proj (x.left u)) = lift σ) ↔ (_ ∧ P.proj (x.left u) = σ)
        exact and_congr_right' h_lift_inj.eq_iff
      have h_eq2 : (S.filter fun u => P.factorL.atomIndex u = i ∧ x'_c.left u = lift σ) =
                   (S.filter fun u => P.factorL.atomIndex u = i ∧ P.proj (x'.left u) = σ) := by
        apply Finset.filter_congr; intro u _
        show (_ ∧ lift (P.proj (x'.left u)) = lift σ) ↔ (_ ∧ P.proj (x'.left u) = σ)
        exact and_congr_right' h_lift_inj.eq_iff
      rw [h_eq1, h_eq2]; exact h_proj_distL i σ
    · -- a ∉ range(lift): both filters are empty since x_c, x'_c only use lifted labels
      push_neg at ha
      have h_empty1 : (S.filter fun u => P.factorL.atomIndex u = i ∧ x_c.left u = a) = ∅ := by
        apply Finset.filter_false_of_mem; intro u _
        show ¬(P.factorL.atomIndex u = i ∧ lift (P.proj (x.left u)) = a)
        exact fun ⟨_, h_eq⟩ => ha (P.proj (x.left u)) h_eq
      have h_empty2 : (S.filter fun u => P.factorL.atomIndex u = i ∧ x'_c.left u = a) = ∅ := by
        apply Finset.filter_false_of_mem; intro u _
        show ¬(P.factorL.atomIndex u = i ∧ lift (P.proj (x'.left u)) = a)
        exact fun ⟨_, h_eq⟩ => ha (P.proj (x'.left u)) h_eq
      rw [h_empty1, h_empty2]

  -- Right: project-then-lift; h_same_distR gives full label matching which implies this
  have h_distR_c : ∀ (i : Fin P.factorR.numAtoms) (b : Fin ell),
      (T.filter fun v => P.factorR.atomIndex v = i ∧ x_c.right v = b).card =
      (T.filter fun v => P.factorR.atomIndex v = i ∧ x'_c.right v = b).card := by
    intro i b
    by_cases hb : ∃ τ : Fin sigma_size, lift τ = b
    · -- b = lift τ: decompose by proj preimage, use h_same_distR on each fiber
      obtain ⟨τ, rfl⟩ := hb
      have h_eq1 : (T.filter fun v => P.factorR.atomIndex v = i ∧ x_c.right v = lift τ) =
                   (T.filter fun v => P.factorR.atomIndex v = i ∧ P.proj (x.right v) = τ) := by
        apply Finset.filter_congr; intro v _
        show (_ ∧ lift (P.proj (x.right v)) = lift τ) ↔ (_ ∧ P.proj (x.right v) = τ)
        exact and_congr_right' h_lift_inj.eq_iff
      have h_eq2 : (T.filter fun v => P.factorR.atomIndex v = i ∧ x'_c.right v = lift τ) =
                   (T.filter fun v => P.factorR.atomIndex v = i ∧ P.proj (x'.right v) = τ) := by
        apply Finset.filter_congr; intro v _
        show (_ ∧ lift (P.proj (x'.right v)) = lift τ) ↔ (_ ∧ P.proj (x'.right v) = τ)
        exact and_congr_right' h_lift_inj.eq_iff
      rw [h_eq1, h_eq2]
      -- Projected right distributions match: decompose proj⁻¹(τ) into fibers
      -- {v : atomIdx=i ∧ proj(right v)=τ} = ⊔_{b : proj b = τ} {v : atomIdx=i ∧ right v = b}
      -- Each fiber card matches by h_same_distR, so the union cards match.
      let fiber := Finset.univ.filter (fun b : Fin ell => P.proj b = τ)
      -- Decompose the projected filter into a biUnion over fibers
      have h_decomp_x : (T.filter fun v => P.factorR.atomIndex v = i ∧ P.proj (x.right v) = τ) =
          fiber.biUnion (fun b => T.filter fun v => P.factorR.atomIndex v = i ∧ x.right v = b) := by
        ext v; simp only [Finset.mem_filter, Finset.mem_biUnion]; constructor
        · intro ⟨hv, hi, hproj⟩
          exact ⟨x.right v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hproj⟩, hv, hi, rfl⟩
        · intro ⟨b, hb_mem, hv, hi, hb_eq⟩
          have hproj_b := (Finset.mem_filter.mp hb_mem).2
          exact ⟨hv, hi, hb_eq ▸ hproj_b⟩
      have h_decomp_x' : (T.filter fun v => P.factorR.atomIndex v = i ∧ P.proj (x'.right v) = τ) =
          fiber.biUnion (fun b => T.filter fun v => P.factorR.atomIndex v = i ∧ x'.right v = b) := by
        ext v; simp only [Finset.mem_filter, Finset.mem_biUnion]; constructor
        · intro ⟨hv, hi, hproj⟩
          exact ⟨x'.right v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hproj⟩, hv, hi, rfl⟩
        · intro ⟨b, hb_mem, hv, hi, hb_eq⟩
          have hproj_b := (Finset.mem_filter.mp hb_mem).2
          exact ⟨hv, hi, hb_eq ▸ hproj_b⟩
      -- Disjointness: filters for different b values are disjoint
      have h_disj_x : ∀ b₁ ∈ fiber, ∀ b₂ ∈ fiber, b₁ ≠ b₂ →
          Disjoint (T.filter fun v => P.factorR.atomIndex v = i ∧ x.right v = b₁)
                   (T.filter fun v => P.factorR.atomIndex v = i ∧ x.right v = b₂) := by
        intro b₁ _ b₂ _ hne; rw [Finset.disjoint_filter]
        intro v _ ⟨_, h1⟩ ⟨_, h2⟩; exact hne (h1.symm.trans h2)
      have h_disj_x' : ∀ b₁ ∈ fiber, ∀ b₂ ∈ fiber, b₁ ≠ b₂ →
          Disjoint (T.filter fun v => P.factorR.atomIndex v = i ∧ x'.right v = b₁)
                   (T.filter fun v => P.factorR.atomIndex v = i ∧ x'.right v = b₂) := by
        intro b₁ _ b₂ _ hne; rw [Finset.disjoint_filter]
        intro v _ ⟨_, h1⟩ ⟨_, h2⟩; exact hne (h1.symm.trans h2)
      rw [h_decomp_x, h_decomp_x', Finset.card_biUnion h_disj_x, Finset.card_biUnion h_disj_x']
      exact Finset.sum_congr rfl (fun b _ => h_same_distR i b)
    · -- b ∉ range(lift): both filters are empty
      push_neg at hb
      have h_empty1 : (T.filter fun v => P.factorR.atomIndex v = i ∧ x_c.right v = b) = ∅ := by
        apply Finset.filter_false_of_mem; intro v _
        show ¬(P.factorR.atomIndex v = i ∧ lift (P.proj (x.right v)) = b)
        exact fun ⟨_, h_eq⟩ => hb (P.proj (x.right v)) h_eq
      have h_empty2 : (T.filter fun v => P.factorR.atomIndex v = i ∧ x'_c.right v = b) = ∅ := by
        apply Finset.filter_false_of_mem; intro v _
        show ¬(P.factorR.atomIndex v = i ∧ lift (P.proj (x'.right v)) = b)
        exact fun ⟨_, h_eq⟩ => hb (P.proj (x'.right v)) h_eq
      rw [h_empty1, h_empty2]

  -- Step 5: Triangle inequality via intermediate WR value m
  -- Key: only σ_L·σ label pairs have non-zero assignment cuts for x_c, x'_c
  -- (left labels restricted to left_active)
  suffices h : ∃ m : ℝ,
      |↑(P.csp.valRect x_c S T) - m| ≤ ↑sigmaL_size * ↑sigma_size * P.gamma * (↑n * ↑d) ∧
      |↑(P.csp.valRect x'_c S T) - m| ≤ ↑sigmaL_size * ↑sigma_size * P.gamma * (↑n * ↑d) by
    obtain ⟨m, hx_c, hx'_c⟩ := h
    have h_split : (↑(P.csp.valRect x_c S T) : ℝ) - ↑(P.csp.valRect x'_c S T) =
        (↑(P.csp.valRect x_c S T) - m) + (m - ↑(P.csp.valRect x'_c S T)) := by ring
    calc |(↑(P.csp.valRect x_c S T) : ℝ) - ↑(P.csp.valRect x'_c S T)|
        = |(↑(P.csp.valRect x_c S T) - m) + (m - ↑(P.csp.valRect x'_c S T))| :=
          congr_arg abs h_split
      _ ≤ |↑(P.csp.valRect x_c S T) - m| + |m - ↑(P.csp.valRect x'_c S T)| :=
          abs_add _ _
      _ ≤ ↑sigmaL_size * ↑sigma_size * P.gamma * (↑n * ↑d) + ↑sigmaL_size * ↑sigma_size * P.gamma * (↑n * ↑d) := by
          linarith [abs_sub_comm m ↑(P.csp.valRect x'_c S T)]
      _ = 2 * ↑sigmaL_size * ↑sigma_size * P.gamma * (↑n * ↑d) := by ring

  -- Define WR-approximated intermediate value m (same as in valRect_proj_factor_approx)
  let A := P.toAgreementCSPOnExpander
  set m : ℝ := ∑ a : Fin ell, ∑ b_label : Fin ell,
    innerProd (fun u v => (A.decomps a b_label).eval u v)
             (fun u v => (assignmentCut x_c a b_label S T).eval u v)
  -- m(x_c) = m(x'_c) by wr_inner_product_invariant
  have hm_eq : m = ∑ a : Fin ell, ∑ b_label : Fin ell,
      innerProd (fun u v => (A.decomps a b_label).eval u v)
               (fun u v => (assignmentCut x'_c a b_label S T).eval u v) := by
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b_label _
    exact wr_inner_product_invariant A x_c x'_c S T a b_label h_distL_c h_distR_c
  -- Key observation: for labels outside range(lift), assignment cuts have empty S or T,
  -- so the inner product with any function is 0.
  -- This means the error sum Σ_{a,b} |⟨g-h, cut⟩| has only σ_L·σ non-zero terms.

  -- Helper: when a ∉ lift_image, assignmentCut has empty S-part (no vertex gets label a)
  have h_cut_zero_a : ∀ (y : Assignment n ell),
      (∀ u, y.left u = lift (P.proj (x.left u)) ∨ y.left u = lift (P.proj (x'.left u))) →
      (∀ v, y.right v = lift (P.proj (x.right v)) ∨ y.right v = lift (P.proj (x'.right v))) →
      ∀ a : Fin ell, a ∉ lift_image → ∀ b_label : Fin ell,
      innerProd (fun u v =>
        ↑(constraintIndicator A.csp a b_label u v) - (A.decomps a b_label).eval u v)
        (fun u v => (assignmentCut y a b_label S T).eval u v) = 0 := by
    intro y hy_left _ a ha b_label
    have h_empty_S : (assignmentCut y a b_label S T).S = ∅ := by
      show S.filter (fun u => y.left u = a) = ∅
      apply Finset.filter_false_of_mem; intro u _ h_eq
      rcases hy_left u with h | h <;>
        exact ha (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, h ▸ h_eq⟩)
    simp only [innerProd]
    apply Finset.sum_eq_zero; intro u _; apply Finset.sum_eq_zero; intro v _
    have : (assignmentCut y a b_label S T).eval u v = 0 := by
      simp only [CutFunction.eval, h_empty_S, Finset.not_mem_empty, false_and, ite_false]
    rw [this, mul_zero]
  -- Helper: when b ∉ lift_image, assignmentCut has empty T-part
  have h_cut_zero_b : ∀ (y : Assignment n ell),
      (∀ u, y.left u = lift (P.proj (x.left u)) ∨ y.left u = lift (P.proj (x'.left u))) →
      (∀ v, y.right v = lift (P.proj (x.right v)) ∨ y.right v = lift (P.proj (x'.right v))) →
      ∀ a : Fin ell, ∀ b_label : Fin ell, b_label ∉ lift_image →
      innerProd (fun u v =>
        ↑(constraintIndicator A.csp a b_label u v) - (A.decomps a b_label).eval u v)
        (fun u v => (assignmentCut y a b_label S T).eval u v) = 0 := by
    intro y _ hy_right a b_label hb
    have h_empty_T : (assignmentCut y a b_label S T).T = ∅ := by
      show T.filter (fun v => y.right v = b_label) = ∅
      apply Finset.filter_false_of_mem; intro v _ h_eq
      rcases hy_right v with h | h <;>
        exact hb (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, h ▸ h_eq⟩)
    simp only [innerProd]
    apply Finset.sum_eq_zero; intro u _; apply Finset.sum_eq_zero; intro v _
    have : (assignmentCut y a b_label S T).eval u v = 0 := by
      simp only [CutFunction.eval, h_empty_T, Finset.not_mem_empty, and_false, ite_false]
    rw [this, mul_zero]
  -- x_c and x'_c only use labels in lift_image
  have h_xc_left : ∀ u, x_c.left u = lift (P.proj (x.left u)) ∨
      x_c.left u = lift (P.proj (x'.left u)) := fun u => Or.inl rfl
  have h_xc_right : ∀ v, x_c.right v = lift (P.proj (x.right v)) ∨
      x_c.right v = lift (P.proj (x'.right v)) := fun v => Or.inl rfl
  have h_xc'_left : ∀ u, x'_c.left u = lift (P.proj (x.left u)) ∨
      x'_c.left u = lift (P.proj (x'.left u)) := fun u => Or.inr rfl
  have h_xc'_right : ∀ v, x'_c.right v = lift (P.proj (x.right v)) ∨
      x'_c.right v = lift (P.proj (x'.right v)) := fun v => Or.inr rfl

  -- h_left_range implies all left labels used by canonical assignments are in left_active
  have h_left_active_bound : ∀ u : Fin n,
      lift (P.proj (x.left u)) ∈ left_active ∧ lift (P.proj (x'.left u)) ∈ left_active := by
    intro u; constructor
    · exact Finset.mem_image.mpr ⟨P.proj (x.left u),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h_left_range u⟩, rfl⟩
    · exact Finset.mem_image.mpr ⟨P.proj (x'.left u),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h_left_range' u⟩, rfl⟩
  have h_left_active_sub : left_active ⊆ lift_image := by
    intro a ha; obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, rfl⟩
  -- Tighter helper: when a ∉ left_active, assignmentCut has empty S-part
  -- (since h_left_range/h_left_range' force all y.left values into left_active)
  have h_cut_zero_a_tight : ∀ (y : Assignment n ell),
      (∀ u, y.left u = lift (P.proj (x.left u)) ∨ y.left u = lift (P.proj (x'.left u))) →
      (∀ v, y.right v = lift (P.proj (x.right v)) ∨ y.right v = lift (P.proj (x'.right v))) →
      ∀ a : Fin ell, a ∉ left_active → ∀ b_label : Fin ell,
      innerProd (fun u v =>
        ↑(constraintIndicator A.csp a b_label u v) - (A.decomps a b_label).eval u v)
        (fun u v => (assignmentCut y a b_label S T).eval u v) = 0 := by
    intro y hy_left _ a ha b_label
    have h_empty_S : (assignmentCut y a b_label S T).S = ∅ := by
      show S.filter (fun u => y.left u = a) = ∅
      apply Finset.filter_false_of_mem; intro u _ h_eq
      apply ha
      rcases hy_left u with h | h
      · rw [← h_eq, h]; exact (h_left_active_bound u).1
      · rw [← h_eq, h]; exact (h_left_active_bound u).2
    simp only [innerProd]
    apply Finset.sum_eq_zero; intro u _; apply Finset.sum_eq_zero; intro v _
    have : (assignmentCut y a b_label S T).eval u v = 0 := by
      simp only [CutFunction.eval, h_empty_S, Finset.not_mem_empty, false_and, ite_false]
    rw [this, mul_zero]
  -- Common bound proof: for any y using only canonical labels,
  -- |val(y) - m_y| ≤ σ_L·σ·γnd
  have h_bound_template : ∀ (y : Assignment n ell),
      (∀ u, y.left u = lift (P.proj (x.left u)) ∨ y.left u = lift (P.proj (x'.left u))) →
      (∀ v, y.right v = lift (P.proj (x.right v)) ∨ y.right v = lift (P.proj (x'.right v))) →
      |↑(A.csp.valRect y S T) - ∑ a : Fin ell, ∑ b_label : Fin ell,
        innerProd (fun u v => (A.decomps a b_label).eval u v)
                 (fun u v => (assignmentCut y a b_label S T).eval u v)| ≤
      ↑sigmaL_size * ↑sigma_size * A.gamma * (↑n * ↑d) := by
    intro y hy_left hy_right
    rw [valRect_decomposition_real A.csp y S T]
    have h_diff : (∑ a : Fin ell, ∑ b_label : Fin ell,
        innerProd (fun u v => ↑(constraintIndicator A.csp a b_label u v))
                 (fun u v => (assignmentCut y a b_label S T).eval u v)) -
      (∑ a : Fin ell, ∑ b_label : Fin ell,
        innerProd (fun u v => (A.decomps a b_label).eval u v)
                 (fun u v => (assignmentCut y a b_label S T).eval u v)) =
      ∑ a : Fin ell, ∑ b_label : Fin ell,
        innerProd (fun u v =>
          ↑(constraintIndicator A.csp a b_label u v) -
          (A.decomps a b_label).eval u v)
        (fun u v => (assignmentCut y a b_label S T).eval u v) := by
      simp only [← Finset.sum_sub_distrib]
      congr 1; ext a; congr 1; ext b_label
      simp only [innerProd]
      rw [← Finset.sum_sub_distrib]
      congr 1; ext u
      rw [← Finset.sum_sub_distrib]
      congr 1; ext v; ring
    rw [h_diff]
    -- Triangle inequality then restrict to left_active × lift_image (tighter than lift_image²)
    calc |∑ a : Fin ell, ∑ b_label : Fin ell,
          innerProd (fun u v =>
            ↑(constraintIndicator A.csp a b_label u v) -
            (A.decomps a b_label).eval u v)
          (fun u v => (assignmentCut y a b_label S T).eval u v)|
        ≤ ∑ a : Fin ell, ∑ b_label : Fin ell,
          |innerProd (fun u v =>
            ↑(constraintIndicator A.csp a b_label u v) -
            (A.decomps a b_label).eval u v)
          (fun u v => (assignmentCut y a b_label S T).eval u v)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum (fun a _ => Finset.abs_sum_le_sum_abs _ _))
      -- Restrict to left_active × lift_image (non-active terms are 0)
      _ = ∑ a ∈ left_active, ∑ b_label ∈ lift_image,
          |innerProd (fun u v =>
            ↑(constraintIndicator A.csp a b_label u v) -
            (A.decomps a b_label).eval u v)
          (fun u v => (assignmentCut y a b_label S T).eval u v)| := by
        symm
        -- Outer: left_active → univ (a ∉ left_active gives 0)
        have h_outer : ∑ a ∈ left_active, ∑ b_label : Fin ell,
            |innerProd (fun u v =>
              ↑(constraintIndicator A.csp a b_label u v) -
              (A.decomps a b_label).eval u v)
            (fun u v => (assignmentCut y a b_label S T).eval u v)| =
          ∑ a : Fin ell, ∑ b_label : Fin ell,
            |innerProd (fun u v =>
              ↑(constraintIndicator A.csp a b_label u v) -
              (A.decomps a b_label).eval u v)
            (fun u v => (assignmentCut y a b_label S T).eval u v)| :=
          Finset.sum_subset (Finset.subset_univ _) (fun a _ ha =>
            Finset.sum_eq_zero (fun b _ => by
              rw [h_cut_zero_a_tight y hy_left hy_right a ha b, abs_zero]))
        rw [← h_outer]
        -- Inner: lift_image → univ (b ∉ lift_image gives 0)
        apply Finset.sum_congr rfl; intro a _
        exact Finset.sum_subset (Finset.subset_univ _) (fun b _ hb => by
          rw [h_cut_zero_b y hy_left hy_right a b hb, abs_zero])
      -- Each remaining term ≤ γnd
      _ ≤ ∑ _a ∈ left_active, ∑ _b_label ∈ lift_image, A.gamma * (↑n * ↑d) := by
        apply Finset.sum_le_sum; intro a _
        apply Finset.sum_le_sum; intro b_label _
        exact A.decomps_approx a b_label (assignmentCut y a b_label S T)
      -- Count: left_active.card × sigma_size terms ≤ sigmaL_size × sigma_size
      _ = ↑left_active.card * ↑sigma_size * A.gamma * (↑n * ↑d) := by
        simp only [Finset.sum_const, h_image_card, nsmul_eq_mul, Nat.cast_pow]; ring
      _ ≤ ↑sigmaL_size * ↑sigma_size * A.gamma * (↑n * ↑d) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ (le_of_lt A.gamma_pos)
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h_left_active_card_le)
          (Nat.cast_nonneg _)
  refine ⟨m, ?_, ?_⟩
  · -- Bound: |val(x_c) - m| ≤ σ_L·σ·γnd
    exact h_bound_template x_c h_xc_left h_xc_right
  · -- Bound: |val(x'_c) - m| ≤ σ_L·σ·γnd
    rw [hm_eq]
    exact h_bound_template x'_c h_xc'_left h_xc'_right

-- ============================================================================
-- Bucket partition structure and auxiliary definitions
-- ============================================================================

/-- A partition of `Fin sigma_size` into `B_param` buckets with chosen representatives.
    Captures the combinatorial data from Lemma 3.7's hypothesis:
    "a partition Σ_R = ⊔_{j=1}^B C_j with representatives τ_j ∈ C_j". -/
structure BucketPartition (sigma_size B_param : ℕ) where
  /-- Assignment of each projected label to a bucket index -/
  bucket : Fin sigma_size → Fin B_param
  /-- Chosen representative for each bucket -/
  rep : Fin B_param → Fin sigma_size
  /-- Each representative belongs to its own bucket -/
  rep_in_bucket : ∀ j, bucket (rep j) = j

/-- The bucket-aggregated assignment cut function for label `a` on the left and
    bucket `j` on the right:
      1_{S ∩ {u : y.left u = a}} ⊗ 1_{T ∩ {v : bucket(proj(y.right v)) = j}}
    This is a valid CutFunction and equals Σ_{τ∈C_j} assignmentCut(y, a, lift(τ), S, T)
    for canonical assignments. -/
def bucketAggCut {n ell sigma_size B_param : ℕ}
    (y : Assignment n ell) (a : Fin ell) (S T : Finset (Fin n))
    (proj : Fin ell → Fin sigma_size)
    (bp : BucketPartition sigma_size B_param) (j : Fin B_param) : CutFunction n where
  S := S.filter (fun u => y.left u = a)
  T := T.filter (fun v => bp.bucket (proj (y.right v)) = j)

/-- Per-atom bucket distributions match when full per-atom label distributions match.
    If for every atom i and label b, the per-atom count for x equals that for x',
    then the bucket-level aggregation also matches. -/
private lemma bucket_dist_of_full_dist {n ell sigma_size B_param : ℕ}
    (factorR : Factor (Fin n))
    (proj : Fin ell → Fin sigma_size)
    (bp : BucketPartition sigma_size B_param)
    (x x' : Assignment n ell) (T : Finset (Fin n))
    (h_same_distR : ∀ (i : Fin factorR.numAtoms) (b : Fin ell),
      (T.filter fun v => factorR.atomIndex v = i ∧ x.right v = b).card =
      (T.filter fun v => factorR.atomIndex v = i ∧ x'.right v = b).card) :
    ∀ (i : Fin factorR.numAtoms) (j : Fin B_param),
      (T.filter fun v => factorR.atomIndex v = i ∧ bp.bucket (proj (x.right v)) = j).card =
      (T.filter fun v => factorR.atomIndex v = i ∧ bp.bucket (proj (x'.right v)) = j).card := by
  intro i j
  have h_decomp : ∀ (y : Assignment n ell),
      (T.filter fun v => factorR.atomIndex v = i ∧ bp.bucket (proj (y.right v)) = j).card =
      ∑ b ∈ Finset.univ.filter (fun b : Fin ell => bp.bucket (proj b) = j),
        (T.filter fun v => factorR.atomIndex v = i ∧ y.right v = b).card := by
    intro y
    have h_eq : T.filter (fun v => factorR.atomIndex v = i ∧ bp.bucket (proj (y.right v)) = j) =
        (Finset.univ.filter (fun b : Fin ell => bp.bucket (proj b) = j)).biUnion
          (fun b => T.filter (fun v => factorR.atomIndex v = i ∧ y.right v = b)) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hvT, hi, hj⟩; exact ⟨y.right v, hj, hvT, hi, rfl⟩
      · rintro ⟨b, hbj, hvT, hi, hb⟩; exact ⟨hvT, hi, hb ▸ hbj⟩
    rw [h_eq]
    apply Finset.card_biUnion
    intro b₁ _ b₂ _ hne
    rw [Finset.disjoint_filter]
    intro v _ ⟨_, hb₁⟩ ⟨_, hb₂⟩; exact hne (hb₁.symm.trans hb₂)
  rw [h_decomp, h_decomp]
  exact Finset.sum_congr rfl (fun b _ => h_same_distR i b)

/-- Product of CutFunction evaluations factors into cardinality product. -/
private lemma cut_inner_product_factored {n : ℕ} (f g : CutFunction n) :
    (∑ u : Fin n, ∑ v : Fin n, f.eval u v * g.eval u v) =
    ↑(f.S ∩ g.S).card * ↑(f.T ∩ g.T).card := by
  simp only [CutFunction.eval]
  have h_prod : ∀ u v : Fin n,
      (if u ∈ f.S ∧ v ∈ f.T then (1:ℝ) else 0) *
      (if u ∈ g.S ∧ v ∈ g.T then 1 else 0) =
      (if u ∈ f.S ∩ g.S then (1:ℝ) else 0) *
      (if v ∈ f.T ∩ g.T then 1 else 0) := by
    intro u v; simp only [Finset.mem_inter]
    by_cases h1 : u ∈ f.S <;> by_cases h2 : u ∈ g.S <;>
      by_cases h3 : v ∈ f.T <;> by_cases h4 : v ∈ g.T <;> simp [*]
  simp_rw [h_prod, ← Finset.mul_sum, ← Finset.sum_mul]
  have h_card : ∀ (A : Finset (Fin n)),
      (∑ u : Fin n, if u ∈ A then (1:ℝ) else 0) = ↑A.card := by
    intro A; rw [← Finset.sum_filter]
    have : Finset.univ.filter (· ∈ A) = A := by ext x; simp
    rw [this, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [h_card, h_card]

/-- Generalized atom-union intersection cardinality equality. If S_t is a union of
    atoms of factor B, and per-atom counts of P match those of Q, then
    |S_t ∩ S.filter(P)| = |S_t ∩ S.filter(Q)|. -/
private lemma inter_filter_card_eq_of_atom_pred {n : ℕ}
    (B : Factor (Fin n)) (S_t S : Finset (Fin n))
    (P Q : Fin n → Prop) [DecidablePred P] [DecidablePred Q]
    (h_atoms : ∀ u v : Fin n, B.atomIndex u = B.atomIndex v → (u ∈ S_t ↔ v ∈ S_t))
    (h_counts : ∀ (i : Fin B.numAtoms),
      (S.filter fun u => B.atomIndex u = i ∧ P u).card =
      (S.filter fun u => B.atomIndex u = i ∧ Q u).card) :
    (S_t ∩ (S.filter P)).card = (S_t ∩ (S.filter Q)).card := by
  have h_eq_P : S_t ∩ (S.filter P) = S.filter fun u => u ∈ S_t ∧ P u := by
    ext u; simp [Finset.mem_inter, Finset.mem_filter]; tauto
  have h_eq_Q : S_t ∩ (S.filter Q) = S.filter fun u => u ∈ S_t ∧ Q u := by
    ext u; simp [Finset.mem_inter, Finset.mem_filter]; tauto
  rw [h_eq_P, h_eq_Q]
  have h_decomp : ∀ (R : Fin n → Prop) [DecidablePred R],
      (S.filter R).card = ∑ i : Fin B.numAtoms,
        (S.filter fun u => B.atomIndex u = i ∧ R u).card := by
    intro R _
    have h_filtered : (S.filter R) = Finset.univ.biUnion fun i : Fin B.numAtoms =>
        S.filter fun u => B.atomIndex u = i ∧ R u := by
      ext u; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨fun ⟨huS, hR⟩ => ⟨B.atomIndex u, huS, rfl, hR⟩,
             fun ⟨_, huS, _, hR⟩ => ⟨huS, hR⟩⟩
    rw [h_filtered, Finset.card_biUnion]
    intro i _ j _ hij; rw [Finset.disjoint_filter]
    intro u _ ⟨hi, _⟩ ⟨hj, _⟩; exact hij (hi.symm.trans hj)
  rw [h_decomp, h_decomp]
  apply Finset.sum_congr rfl; intro i _
  by_cases h_exists : ∃ u : Fin n, B.atomIndex u = i ∧ u ∈ S_t
  · obtain ⟨u₀, hu₀i, hu₀St⟩ := h_exists
    have h_atom_in_St : ∀ u, B.atomIndex u = i → u ∈ S_t :=
      fun u hui => (h_atoms u u₀ (hui.trans hu₀i.symm)).mpr hu₀St
    have h_simp_P : S.filter (fun u => B.atomIndex u = i ∧ u ∈ S_t ∧ P u) =
        S.filter (fun u => B.atomIndex u = i ∧ P u) :=
      Finset.filter_congr (fun u _ => ⟨fun ⟨hi, _, hp⟩ => ⟨hi, hp⟩,
        fun ⟨hi, hp⟩ => ⟨hi, h_atom_in_St u hi, hp⟩⟩)
    have h_simp_Q : S.filter (fun u => B.atomIndex u = i ∧ u ∈ S_t ∧ Q u) =
        S.filter (fun u => B.atomIndex u = i ∧ Q u) :=
      Finset.filter_congr (fun u _ => ⟨fun ⟨hi, _, hq⟩ => ⟨hi, hq⟩,
        fun ⟨hi, hq⟩ => ⟨hi, h_atom_in_St u hi, hq⟩⟩)
    rw [h_simp_P, h_simp_Q]; exact h_counts i
  · push_neg at h_exists
    have h_empty : ∀ (R : Fin n → Prop) [DecidablePred R],
        S.filter (fun u => B.atomIndex u = i ∧ u ∈ S_t ∧ R u) = ∅ := by
      intro R _; apply Finset.filter_false_of_mem
      intro u _ ⟨hi, hst, _⟩; exact h_exists u hi hst
    rw [h_empty P, h_empty Q]

/-- The WR inner product with a bucket-aggregated cut function is invariant under
    per-atom count-preserving relabeling. Same logic as `wr_inner_product_invariant`
    from AgreementCSP.lean, applied to bucket-aggregated cuts. -/
private lemma wr_bucket_inner_product_invariant {n d ell sigma_size B_param : ℕ}
    (A : AgreementCSPOnExpander n d ell)
    (proj : Fin ell → Fin sigma_size)
    (bp : BucketPartition sigma_size B_param)
    (y y' : Assignment n ell) (S T : Finset (Fin n))
    (a b_rep : Fin ell) (j : Fin B_param)
    (h_same_distL : ∀ (i : Fin A.factorL.numAtoms) (a : Fin ell),
      (S.filter fun u => A.factorL.atomIndex u = i ∧ y.left u = a).card =
      (S.filter fun u => A.factorL.atomIndex u = i ∧ y'.left u = a).card)
    (h_same_distR_bucket : ∀ (i : Fin A.factorR.numAtoms) (j : Fin B_param),
      (T.filter fun v => A.factorR.atomIndex v = i ∧ bp.bucket (proj (y.right v)) = j).card =
      (T.filter fun v => A.factorR.atomIndex v = i ∧ bp.bucket (proj (y'.right v)) = j).card) :
    innerProd (fun u v => (A.decomps a b_rep).eval u v)
              (fun u v => (bucketAggCut y a S T proj bp j).eval u v)
  = innerProd (fun u v => (A.decomps a b_rep).eval u v)
              (fun u v => (bucketAggCut y' a S T proj bp j).eval u v) := by
  let h := A.decomps a b_rep
  -- Step 1: Unfold both innerProds into sum form
  show ∑ u : Fin n, ∑ v : Fin n,
    (∑ t : Fin h.p, h.coeffs t * (h.cuts t).eval u v) *
    ((bucketAggCut y a S T proj bp j).eval u v) =
    ∑ u : Fin n, ∑ v : Fin n,
    (∑ t : Fin h.p, h.coeffs t * (h.cuts t).eval u v) *
    ((bucketAggCut y' a S T proj bp j).eval u v)
  -- Step 2: Distribute the product into the sum
  simp_rw [Finset.sum_mul]
  -- Step 3: Reorder sums: ∑_u ∑_v ∑_t → ∑_t ∑_u ∑_v
  conv_lhs => arg 2; ext u; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => arg 2; ext u; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  -- Step 4: Per-term equality
  apply Finset.sum_congr rfl; intro t _
  simp_rw [mul_assoc, ← Finset.mul_sum]; congr 1
  -- Step 5: Factor into cardinality products
  rw [cut_inner_product_factored (h.cuts t) (bucketAggCut y a S T proj bp j),
      cut_inner_product_factored (h.cuts t) (bucketAggCut y' a S T proj bp j)]
  -- Step 6: Show S-side and T-side cardinalities are equal
  have h_L := inter_filter_card_eq_of_atom_pred A.factorL ((h.cuts t).S) S
    (fun u => y.left u = a) (fun u => y'.left u = a)
    (fun u v huv => A.factorL_from_decomps a b_rep t u v huv)
    (fun i => h_same_distL i a)
  have h_R := inter_filter_card_eq_of_atom_pred A.factorR ((h.cuts t).T) T
    (fun v => bp.bucket (proj (y.right v)) = j)
    (fun v => bp.bucket (proj (y'.right v)) = j)
    (fun u v huv => A.factorR_from_decomps a b_rep t u v huv)
    (fun i => h_same_distR_bucket i j)
  simp only [bucketAggCut, h_L, h_R]

-- ============================================================================
-- Bucketed factor approximation (corrected version of Lemma 3.7 stability)
-- ============================================================================

/-- **Bucketed factor approximation** (stability component of Lemma 3.7).

    When the right projected alphabet is partitioned into B buckets with
    intra-bucket cut-norm closeness ≤ δ·nd, the value stability bound is
    2σ_L·(Bγ + σδ)·nd, where γ = P.gamma from the WR decomposition.

    The proof has two layers (following strategy.tex, lines 434–486):
    1. **Bucket replacement** (eq:meta-bucket-val-approx): Replace each g_{σ,τ} by
       its bucket representative g_{σ,rep(j)}, cost ≤ δ·nd per summand.
    2. **WR aggregation**: After replacement, only σ_L·B representative WR decompositions
       contribute, each with error ≤ γ·nd against the bucket-aggregated cut function. -/
theorem valRect_bucketed_factor_approx {n d ell sigma_size : ℕ}
    (P : ProjectionConsistentCSP n d ell sigma_size)
    (sigmaL_size B_param : ℕ)
    (bp : BucketPartition sigma_size B_param)
    (delta : ℝ)
    (x x' : Assignment n ell)
    (S T : Finset (Fin n))
    -- Left projected labels use at most sigmaL_size distinct values
    (h_left_range : ∀ u : Fin n, (P.proj (x.left u)).val < sigmaL_size)
    (h_left_range' : ∀ u : Fin n, (P.proj (x'.left u)).val < sigmaL_size)
    -- Cut-norm closeness within buckets (eq:meta-bucket-cut-close)
    (h_cut_close : ∀ (lift : Fin sigma_size → Fin ell),
      (∀ σ, P.proj (lift σ) = σ) →
      ∀ (σ τ : Fin sigma_size) (f : CutFunction n),
        |innerProd (fun u v =>
          (↑(constraintIndicator P.csp (lift σ) (lift τ) u v) : ℝ) -
          ↑(constraintIndicator P.csp (lift σ) (lift (bp.rep (bp.bucket τ))) u v))
         (fun u v => f.eval u v)| ≤ delta * (↑n * ↑d))
    -- Per-atom projected distributions match on left
    (h_proj_distL : ∀ (i : Fin P.factorL.numAtoms) (σ : Fin sigma_size),
      (S.filter fun u => P.factorL.atomIndex u = i ∧ P.proj (x.left u) = σ).card =
      (S.filter fun u => P.factorL.atomIndex u = i ∧ P.proj (x'.left u) = σ).card)
    -- Per-atom full distributions match on right
    (h_same_distR : ∀ (i : Fin P.factorR.numAtoms) (b : Fin ell),
      (T.filter fun v => P.factorR.atomIndex v = i ∧ x.right v = b).card =
      (T.filter fun v => P.factorR.atomIndex v = i ∧ x'.right v = b).card)
    -- Delta is nonneg (needed for monotonicity in the final bound)
    (h_delta_nonneg : 0 ≤ delta) :
    |(P.csp.valRect x S T : ℝ) - P.csp.valRect x' S T| ≤
      2 * ↑sigmaL_size * (↑B_param * P.gamma + ↑sigma_size * delta) * (↑n * ↑d) := by
  -- ========================================================================
  -- Step 1: Canonical lift reduction (same as valRect_linear_factor_approx)
  -- ========================================================================
  let lift : Fin sigma_size → Fin ell := fun σ => (P.proj_surj σ).choose
  have h_lift_spec : ∀ σ, P.proj (lift σ) = σ :=
    fun σ => (P.proj_surj σ).choose_spec
  have h_lift_inj : Function.Injective lift := by
    intro σ₁ σ₂ h_eq
    have := congr_arg P.proj h_eq
    rwa [h_lift_spec, h_lift_spec] at this
  -- Instantiate cut-norm closeness for this specific lift
  have h_cut_close' : ∀ (σ τ : Fin sigma_size) (f : CutFunction n),
      |innerProd (fun u v =>
        (↑(constraintIndicator P.csp (lift σ) (lift τ) u v) : ℝ) -
        ↑(constraintIndicator P.csp (lift σ) (lift (bp.rep (bp.bucket τ))) u v))
       (fun u v => f.eval u v)| ≤ delta * (↑n * ↑d) :=
    h_cut_close lift h_lift_spec
  -- Define image sets
  let lift_image : Finset (Fin ell) := Finset.image lift Finset.univ
  have h_image_card : lift_image.card = sigma_size :=
    Finset.card_image_of_injective _ h_lift_inj |>.trans (by simp [Fintype.card_fin])
  let left_active : Finset (Fin ell) :=
    (Finset.univ.filter (fun σ : Fin sigma_size => σ.val < sigmaL_size)).image lift
  have h_left_active_card_le : left_active.card ≤ sigmaL_size := by
    calc left_active.card
        ≤ (Finset.univ.filter (fun σ : Fin sigma_size => σ.val < sigmaL_size)).card :=
          Finset.card_image_le
      _ ≤ sigmaL_size := by
          calc (Finset.univ.filter (fun σ : Fin sigma_size => σ.val < sigmaL_size)).card
              ≤ (Finset.range sigmaL_size).card := by
                apply Finset.card_le_card_of_injOn (fun σ => σ.val)
                  (fun σ hσ => Finset.mem_range.mpr ((Finset.mem_filter.mp hσ).2))
                  (fun σ₁ _ σ₂ _ h_eq => Fin.val_injective h_eq)
            _ = sigmaL_size := Finset.card_range _
  -- Define canonical assignments
  let x_c : Assignment n ell :=
    ⟨fun u => lift (P.proj (x.left u)), fun v => lift (P.proj (x.right v))⟩
  let x'_c : Assignment n ell :=
    ⟨fun u => lift (P.proj (x'.left u)), fun v => lift (P.proj (x'.right v))⟩
  -- valRect preserved by canonical lift
  have h_valRect_eq_c : P.csp.valRect x S T = P.csp.valRect x_c S T := by
    unfold TwoCSP.valRect; congr 1; ext ⟨u, v⟩; simp only [Finset.mem_filter]
    constructor
    · intro ⟨he, hc⟩
      exact ⟨he, (P.proj_consistent u v (x.left u) (x.right v)
        (lift (P.proj (x.left u))) (lift (P.proj (x.right v)))
        (h_lift_spec _).symm (h_lift_spec _).symm).mp hc⟩
    · intro ⟨he, hc⟩
      exact ⟨he, (P.proj_consistent u v
        (lift (P.proj (x.left u))) (lift (P.proj (x.right v)))
        (x.left u) (x.right v)
        (h_lift_spec _) (h_lift_spec _)).mp hc⟩
  have h_valRect_eq_c' : P.csp.valRect x' S T = P.csp.valRect x'_c S T := by
    unfold TwoCSP.valRect; congr 1; ext ⟨u, v⟩; simp only [Finset.mem_filter]
    constructor
    · intro ⟨he, hc⟩
      exact ⟨he, (P.proj_consistent u v (x'.left u) (x'.right v)
        (lift (P.proj (x'.left u))) (lift (P.proj (x'.right v)))
        (h_lift_spec _).symm (h_lift_spec _).symm).mp hc⟩
    · intro ⟨he, hc⟩
      exact ⟨he, (P.proj_consistent u v
        (lift (P.proj (x'.left u))) (lift (P.proj (x'.right v)))
        (x'.left u) (x'.right v)
        (h_lift_spec _) (h_lift_spec _)).mp hc⟩
  rw [h_valRect_eq_c, h_valRect_eq_c']
  -- ========================================================================
  -- Step 2: Per-atom label distributions for canonical assignments
  -- ========================================================================
  have h_distL_c : ∀ (i : Fin P.factorL.numAtoms) (a : Fin ell),
      (S.filter fun u => P.factorL.atomIndex u = i ∧ x_c.left u = a).card =
      (S.filter fun u => P.factorL.atomIndex u = i ∧ x'_c.left u = a).card := by
    intro i a
    by_cases ha : a ∈ lift_image
    · obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp ha
      have h_eq_lhs : S.filter (fun u => P.factorL.atomIndex u = i ∧ x_c.left u = lift σ) =
          S.filter (fun u => P.factorL.atomIndex u = i ∧ P.proj (x.left u) = σ) :=
        Finset.filter_congr (fun u _ => and_congr_right'
          ⟨fun h => h_lift_inj h, fun h => congr_arg lift h⟩)
      have h_eq_rhs : S.filter (fun u => P.factorL.atomIndex u = i ∧ x'_c.left u = lift σ) =
          S.filter (fun u => P.factorL.atomIndex u = i ∧ P.proj (x'.left u) = σ) :=
        Finset.filter_congr (fun u _ => and_congr_right'
          ⟨fun h => h_lift_inj h, fun h => congr_arg lift h⟩)
      rw [h_eq_lhs, h_eq_rhs]
      exact h_proj_distL i σ
    · have h_empty : ∀ (y : Assignment n ell),
          (∀ u, y.left u = lift (P.proj (x.left u)) ∨ y.left u = lift (P.proj (x'.left u))) →
          S.filter (fun u => P.factorL.atomIndex u = i ∧ y.left u = a) = ∅ := by
        intro y hy; apply Finset.filter_false_of_mem
        intro u _ ⟨_, hya⟩; apply ha
        rcases hy u with h | h <;>
          exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, h ▸ hya⟩
      rw [h_empty x_c (fun u => Or.inl rfl), h_empty x'_c (fun u => Or.inr rfl)]
  have h_distR_c : ∀ (i : Fin P.factorR.numAtoms) (b : Fin ell),
      (T.filter fun v => P.factorR.atomIndex v = i ∧ x_c.right v = b).card =
      (T.filter fun v => P.factorR.atomIndex v = i ∧ x'_c.right v = b).card := by
    intro i b
    by_cases hb : b ∈ lift_image
    · obtain ⟨τ, _, rfl⟩ := Finset.mem_image.mp hb
      -- x_c.right v = lift τ ↔ proj(x.right v) = τ
      have h_eq_lhs : T.filter (fun v => P.factorR.atomIndex v = i ∧ x_c.right v = lift τ) =
          T.filter (fun v => P.factorR.atomIndex v = i ∧ P.proj (x.right v) = τ) :=
        Finset.filter_congr (fun v _ => and_congr_right'
          ⟨fun h => h_lift_inj h, fun h => congr_arg lift h⟩)
      have h_eq_rhs : T.filter (fun v => P.factorR.atomIndex v = i ∧ x'_c.right v = lift τ) =
          T.filter (fun v => P.factorR.atomIndex v = i ∧ P.proj (x'.right v) = τ) :=
        Finset.filter_congr (fun v _ => and_congr_right'
          ⟨fun h => h_lift_inj h, fun h => congr_arg lift h⟩)
      rw [h_eq_lhs, h_eq_rhs]
      -- Decompose {v : proj(x.right v) = τ} as ⊔_{b : proj(b)=τ} {v : x.right v = b}
      let fiber := Finset.univ.filter (fun b : Fin ell => P.proj b = τ)
      have h_decomp : ∀ (y : Assignment n ell),
          (T.filter fun v => P.factorR.atomIndex v = i ∧ P.proj (y.right v) = τ).card =
          ∑ b ∈ fiber,
            (T.filter fun v => P.factorR.atomIndex v = i ∧ y.right v = b).card := by
        intro y
        have h_eq : T.filter (fun v => P.factorR.atomIndex v = i ∧ P.proj (y.right v) = τ) =
            fiber.biUnion
              (fun b => T.filter (fun v => P.factorR.atomIndex v = i ∧ y.right v = b)) := by
          ext v; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, fiber]
          constructor
          · rintro ⟨hvT, hi, hproj⟩; exact ⟨y.right v, hproj, hvT, hi, rfl⟩
          · rintro ⟨b, hbproj, hvT, hi, hb⟩; exact ⟨hvT, hi, hb ▸ hbproj⟩
        rw [h_eq]
        apply Finset.card_biUnion
        intro b₁ _ b₂ _ hne
        rw [Finset.disjoint_filter]
        intro v _ ⟨_, hb₁⟩ ⟨_, hb₂⟩; exact hne (hb₁.symm.trans hb₂)
      rw [h_decomp, h_decomp]
      exact Finset.sum_congr rfl (fun b _ => h_same_distR i b)
    · have h_empty : ∀ (y : Fin n → Fin ell),
          (∀ v, ∃ τ, y v = lift τ) →
          T.filter (fun v => P.factorR.atomIndex v = i ∧ y v = b) = ∅ := by
        intro y hy; apply Finset.filter_false_of_mem
        intro v _ ⟨_, hyb⟩; apply hb
        obtain ⟨τ, hτ⟩ := hy v
        exact Finset.mem_image.mpr ⟨τ, Finset.mem_univ _, hτ ▸ hyb⟩
      rw [h_empty x_c.right (fun v => ⟨P.proj (x.right v), rfl⟩),
          h_empty x'_c.right (fun v => ⟨P.proj (x'.right v), rfl⟩)]
  -- Bucket-level distributions match
  have h_distR_bucket_c : ∀ (i : Fin P.factorR.numAtoms) (j : Fin B_param),
      (T.filter fun v => P.factorR.atomIndex v = i ∧
        bp.bucket (P.proj (x_c.right v)) = j).card =
      (T.filter fun v => P.factorR.atomIndex v = i ∧
        bp.bucket (P.proj (x'_c.right v)) = j).card := by
    have h_proj_xc : ∀ v, P.proj (x_c.right v) = P.proj (x.right v) := by
      intro v; show P.proj (lift (P.proj (x.right v))) = P.proj (x.right v)
      exact h_lift_spec _
    have h_proj_xc' : ∀ v, P.proj (x'_c.right v) = P.proj (x'.right v) := by
      intro v; show P.proj (lift (P.proj (x'.right v))) = P.proj (x'.right v)
      exact h_lift_spec _
    intro i j; simp_rw [h_proj_xc, h_proj_xc']
    exact bucket_dist_of_full_dist P.factorR P.proj bp x x' T h_same_distR i j
  -- ========================================================================
  -- Step 3: Define bucket-aggregated WR intermediate value m_buck
  -- ========================================================================
  let A := P.toAgreementCSPOnExpander
  set m_buck : ℝ := ∑ a ∈ left_active, ∑ j : Fin B_param,
    innerProd (fun u v => (A.decomps a (lift (bp.rep j))).eval u v)
             (fun u v => (bucketAggCut x_c a S T P.proj bp j).eval u v)
  -- ========================================================================
  -- Step 4: m_buck is invariant (same for x_c and x'_c)
  -- ========================================================================
  have hm_eq : m_buck = ∑ a ∈ left_active, ∑ j : Fin B_param,
      innerProd (fun u v => (A.decomps a (lift (bp.rep j))).eval u v)
               (fun u v => (bucketAggCut x'_c a S T P.proj bp j).eval u v) := by
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro j _
    exact wr_bucket_inner_product_invariant A P.proj bp x_c x'_c S T a (lift (bp.rep j)) j
      h_distL_c h_distR_bucket_c
  -- ========================================================================
  -- Step 5: Bound |val(y_c) - m_buck| for any canonical assignment
  -- ========================================================================
  -- The bound follows the LaTeX proof (strategy.tex, lines 434–486):
  -- 1. Expand valRect via valRect_decomposition_real
  -- 2. Restrict to left_active × lift_image (outside terms vanish)
  -- 3. Regroup right sum by bucket
  -- 4. For each (a, j): replacement error ≤ |C_j|·δ·nd, WR error ≤ γ·nd
  -- 5. Sum: σ_L·B·γ·nd + σ_L·σ·δ·nd = σ_L·(Bγ + σδ)·nd
  have h_bound_template : ∀ (y : Assignment n ell),
      (∀ u, y.left u = lift (P.proj (x.left u)) ∨ y.left u = lift (P.proj (x'.left u))) →
      (∀ v, y.right v = lift (P.proj (x.right v)) ∨ y.right v = lift (P.proj (x'.right v))) →
      |↑(P.csp.valRect y S T) - ∑ a ∈ left_active, ∑ j : Fin B_param,
        innerProd (fun u v => (A.decomps a (lift (bp.rep j))).eval u v)
                 (fun u v => (bucketAggCut y a S T P.proj bp j).eval u v)| ≤
      ↑sigmaL_size * (↑B_param * P.gamma + ↑sigma_size * delta) * (↑n * ↑d) := by
    intro y hy_left hy_right
    rw [valRect_decomposition_real P.csp y S T]
    -- ================================================================
    -- Helper: y.right v is always of the form lift τ
    -- ================================================================
    have h_proj_yr : ∀ v : Fin n, ∃ τ : Fin sigma_size,
        y.right v = lift τ ∧ P.proj (y.right v) = τ := by
      intro v; rcases hy_right v with h | h
      · exact ⟨P.proj (x.right v), h, by rw [h]; exact h_lift_spec _⟩
      · exact ⟨P.proj (x'.right v), h, by rw [h]; exact h_lift_spec _⟩
    -- ================================================================
    -- Helper: all left labels of y are in left_active
    -- ================================================================
    have h_y_left_in_la : ∀ u : Fin n, ∀ a : Fin ell,
        y.left u = a → a ∈ left_active := by
      intro u a ha; rcases hy_left u with h | h
      · rw [← ha, h]; exact Finset.mem_image.mpr ⟨P.proj (x.left u),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h_left_range u⟩, rfl⟩
      · rw [← ha, h]; exact Finset.mem_image.mpr ⟨P.proj (x'.left u),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h_left_range' u⟩, rfl⟩
    -- ================================================================
    -- Helper: terms vanish for a ∉ left_active (S-part empty)
    -- ================================================================
    have h_vanish_a : ∀ a : Fin ell, a ∉ left_active → ∀ b : Fin ell,
        innerProd (fun u v => ↑(constraintIndicator P.csp a b u v))
                 (fun u v => (assignmentCut y a b S T).eval u v) = 0 := by
      intro a ha b; simp only [innerProd]
      apply Finset.sum_eq_zero; intro u _; apply Finset.sum_eq_zero; intro v _
      suffices (assignmentCut y a b S T).eval u v = 0 by rw [this, mul_zero]
      simp only [CutFunction.eval, assignmentCut, Finset.mem_filter]
      split_ifs with h
      · exact absurd (h_y_left_in_la u a h.1.2) ha
      · rfl
    -- ================================================================
    -- Helper: terms vanish for b ∉ lift_image (T-part empty)
    -- ================================================================
    have h_vanish_b : ∀ (a b : Fin ell), b ∉ lift_image →
        innerProd (fun u v => ↑(constraintIndicator P.csp a b u v))
                 (fun u v => (assignmentCut y a b S T).eval u v) = 0 := by
      intro a b hb; simp only [innerProd]
      apply Finset.sum_eq_zero; intro u _; apply Finset.sum_eq_zero; intro v _
      suffices (assignmentCut y a b S T).eval u v = 0 by rw [this, mul_zero]
      simp only [CutFunction.eval, assignmentCut, Finset.mem_filter]
      split_ifs with h
      · exfalso; apply hb; rcases hy_right v with hr | hr
        · exact Finset.mem_image.mpr ⟨P.proj (x.right v), Finset.mem_univ _,
            hr.symm.trans h.2.2⟩
        · exact Finset.mem_image.mpr ⟨P.proj (x'.right v), Finset.mem_univ _,
            hr.symm.trans h.2.2⟩
      · rfl
    -- ================================================================
    -- Restrict LHS: Fin ell × Fin ell → left_active × Fin sigma_size
    -- ================================================================
    have h_val_eq :
        ∑ a : Fin ell, ∑ b_label : Fin ell,
          innerProd (fun u v => ↑(constraintIndicator P.csp a b_label u v))
                   (fun u v => (assignmentCut y a b_label S T).eval u v) =
        ∑ a ∈ left_active, ∑ σ : Fin sigma_size,
          innerProd (fun u v => ↑(constraintIndicator P.csp a (lift σ) u v))
                   (fun u v => (assignmentCut y a (lift σ) S T).eval u v) := by
      rw [← Finset.sum_subset (Finset.subset_univ left_active)
        (fun a _ ha => Finset.sum_eq_zero (fun b _ => h_vanish_a a ha b))]
      apply Finset.sum_congr rfl; intro a _
      rw [← Finset.sum_subset (Finset.subset_univ lift_image)
        (fun b _ hb => h_vanish_b a b hb)]
      exact Finset.sum_image (fun σ₁ _ σ₂ _ h => h_lift_inj h)
    rw [h_val_eq]
    -- ================================================================
    -- Pointwise: assignmentCuts sum to bucketAggCut within a bucket
    -- ================================================================
    have h_eval_agg : ∀ (a : Fin ell) (j : Fin B_param) (u v : Fin n),
        ∑ σ ∈ Finset.univ.filter (fun σ => bp.bucket σ = j),
          (assignmentCut y a (lift σ) S T).eval u v =
        (bucketAggCut y a S T P.proj bp j).eval u v := by
      intro a j u v
      obtain ⟨τ, hτ_eq, hτ_proj⟩ := h_proj_yr v
      simp only [CutFunction.eval, assignmentCut, bucketAggCut, Finset.mem_filter]
      -- Rewrite y.right v = lift σ ↔ τ = σ
      have h_yr_eq : ∀ σ : Fin sigma_size, (y.right v = lift σ) = (τ = σ) :=
        fun σ => propext ⟨fun h => h_lift_inj (hτ_eq ▸ h), fun h => by rw [hτ_eq, h]⟩
      simp_rw [h_yr_eq, show bp.bucket (P.proj (y.right v)) = bp.bucket τ from
        by rw [hτ_eq, h_lift_spec]]
      -- Case analysis on u and v conditions
      by_cases hu : u ∈ S ∧ y.left u = a <;> by_cases hv : v ∈ T
      · -- Main case: u ∈ S_a, v ∈ T
        have h1 : ∀ σ : Fin sigma_size,
            (if (u ∈ S ∧ y.left u = a) ∧ (v ∈ T ∧ τ = σ) then (1:ℝ) else 0) =
            if σ = τ then 1 else 0 := by
          intro σ; by_cases hτσ : σ = τ
          · subst hτσ; simp [hu, hv]
          · have hne : τ ≠ σ := fun h => hτσ h.symm
            simp [hτσ, hne]
        simp_rw [h1]; rw [Finset.sum_ite_eq']
        simp [Finset.mem_filter, hu, hv]
      · -- v ∉ T: all terms zero
        have h1 : ∀ σ : Fin sigma_size,
            (if (u ∈ S ∧ y.left u = a) ∧ (v ∈ T ∧ τ = σ) then (1:ℝ) else 0) = 0 := by
          intro σ; simp [hv]
        simp_rw [h1, Finset.sum_const_zero]; simp [hu, hv]
      · -- u ∉ S_a: all terms zero
        have h1 : ∀ σ : Fin sigma_size,
            (if (u ∈ S ∧ y.left u = a) ∧ (v ∈ T ∧ τ = σ) then (1:ℝ) else 0) = 0 := by
          intro σ; simp [hu]
        simp_rw [h1, Finset.sum_const_zero]; simp [hu]
      · -- Both false
        have h1 : ∀ σ : Fin sigma_size,
            (if (u ∈ S ∧ y.left u = a) ∧ (v ∈ T ∧ τ = σ) then (1:ℝ) else 0) = 0 := by
          intro σ; simp [hu]
        simp_rw [h1, Finset.sum_const_zero]; simp [hu]
    -- ================================================================
    -- InnerProd level: sum of IPs = IP with bucketAggCut
    -- ================================================================
    have h_ip_agg : ∀ (a : Fin ell) (j : Fin B_param) (g : Fin n → Fin n → ℝ),
        ∑ σ ∈ Finset.univ.filter (fun σ => bp.bucket σ = j),
          innerProd g (fun u v => (assignmentCut y a (lift σ) S T).eval u v) =
        innerProd g (fun u v => (bucketAggCut y a S T P.proj bp j).eval u v) := by
      intro a j g; simp only [innerProd]
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro u _
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro v _
      rw [← Finset.mul_sum]; congr 1; exact h_eval_agg a j u v
    -- ================================================================
    -- InnerProd distributes over subtraction in the first argument
    -- ================================================================
    have h_ip_sub : ∀ (f g h : Fin n → Fin n → ℝ),
        innerProd (fun u v => f u v - g u v) h =
        innerProd f h - innerProd g h := by
      intro f g h; simp only [innerProd, sub_mul, Finset.sum_sub_distrib]
    -- ================================================================
    -- Partition Fin sigma_size by bucket
    -- ================================================================
    have h_partition : (Finset.univ : Finset (Fin sigma_size)) =
        (Finset.univ : Finset (Fin B_param)).biUnion
          (fun j => Finset.univ.filter (fun σ => bp.bucket σ = j)) := by
      ext σ; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter,
        true_and, true_iff]
      exact ⟨bp.bucket σ, rfl⟩
    have h_disjoint : ∀ j₁ ∈ (Finset.univ : Finset (Fin B_param)),
        ∀ j₂ ∈ Finset.univ, j₁ ≠ j₂ →
        Disjoint (Finset.univ.filter (fun σ : Fin sigma_size => bp.bucket σ = j₁))
                 (Finset.univ.filter (fun σ => bp.bucket σ = j₂)) := by
      intro j₁ _ j₂ _ hne; rw [Finset.disjoint_filter]
      intro σ _ h₁ h₂; exact hne (h₁.symm.trans h₂)
    -- ================================================================
    -- Regrouping identity:
    -- ∑_σ IP(CI(a,L(rep(bk σ))), AC(σ)) = ∑_j IP(CI(a,L(rj)), BAC(j))
    -- ================================================================
    have h_regroup_eq : ∀ a ∈ left_active,
        ∑ σ : Fin sigma_size,
          innerProd (fun u v =>
            ↑(constraintIndicator P.csp a (lift (bp.rep (bp.bucket σ))) u v))
           (fun u v => (assignmentCut y a (lift σ) S T).eval u v) =
        ∑ j : Fin B_param,
          innerProd (fun u v =>
            ↑(constraintIndicator P.csp a (lift (bp.rep j)) u v))
           (fun u v => (bucketAggCut y a S T P.proj bp j).eval u v) := by
      intro a _
      show Finset.sum Finset.univ _ = _
      rw [h_partition, Finset.sum_biUnion h_disjoint]
      apply Finset.sum_congr rfl; intro j _
      -- Within bucket j: rep(bucket σ) = rep j
      have h_rep_eq : ∀ σ ∈ Finset.univ.filter (fun σ => bp.bucket σ = j),
          innerProd (fun u v =>
            ↑(constraintIndicator P.csp a (lift (bp.rep (bp.bucket σ))) u v))
           (fun u v => (assignmentCut y a (lift σ) S T).eval u v) =
          innerProd (fun u v =>
            ↑(constraintIndicator P.csp a (lift (bp.rep j)) u v))
           (fun u v => (assignmentCut y a (lift σ) S T).eval u v) := by
        intro σ hσ; rw [(Finset.mem_filter.mp hσ).2]
      rw [Finset.sum_congr rfl h_rep_eq]
      exact h_ip_agg a j _
    -- ================================================================
    -- Replacement error bound: |val - M_rep| ≤ σ_L × σ × δ × nd
    -- ================================================================
    -- Define M_rep (intermediate with CI at bucket representatives)
    have h_repl_diff :
        (∑ a ∈ left_active, ∑ σ : Fin sigma_size,
          innerProd (fun u v => ↑(constraintIndicator P.csp a (lift σ) u v))
                   (fun u v => (assignmentCut y a (lift σ) S T).eval u v)) -
        (∑ a ∈ left_active, ∑ j : Fin B_param,
          innerProd (fun u v =>
            ↑(constraintIndicator P.csp a (lift (bp.rep j)) u v))
           (fun u v => (bucketAggCut y a S T P.proj bp j).eval u v)) =
        ∑ a ∈ left_active, ∑ σ : Fin sigma_size,
          innerProd (fun u v =>
            ↑(constraintIndicator P.csp a (lift σ) u v) -
            ↑(constraintIndicator P.csp a (lift (bp.rep (bp.bucket σ))) u v))
           (fun u v => (assignmentCut y a (lift σ) S T).eval u v) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro a ha
      -- Rewrite target sum via regrouping
      rw [← h_regroup_eq a ha, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro σ _
      exact (h_ip_sub _ _ _).symm
    have h_repl_bound :
        |((∑ a ∈ left_active, ∑ σ : Fin sigma_size,
            innerProd (fun u v => ↑(constraintIndicator P.csp a (lift σ) u v))
                     (fun u v => (assignmentCut y a (lift σ) S T).eval u v)) -
          (∑ a ∈ left_active, ∑ j : Fin B_param,
            innerProd (fun u v =>
              ↑(constraintIndicator P.csp a (lift (bp.rep j)) u v))
             (fun u v => (bucketAggCut y a S T P.proj bp j).eval u v)))| ≤
        ↑left_active.card * ↑sigma_size * delta * (↑n * ↑d) := by
      rw [h_repl_diff]
      calc |∑ a ∈ left_active, ∑ σ : Fin sigma_size,
              innerProd (fun u v =>
                ↑(constraintIndicator P.csp a (lift σ) u v) -
                ↑(constraintIndicator P.csp a (lift (bp.rep (bp.bucket σ))) u v))
               (fun u v => (assignmentCut y a (lift σ) S T).eval u v)|
          ≤ ∑ a ∈ left_active, ∑ σ : Fin sigma_size,
              |innerProd (fun u v =>
                ↑(constraintIndicator P.csp a (lift σ) u v) -
                ↑(constraintIndicator P.csp a (lift (bp.rep (bp.bucket σ))) u v))
               (fun u v => (assignmentCut y a (lift σ) S T).eval u v)| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum (fun a _ => Finset.abs_sum_le_sum_abs _ _))
        _ ≤ ∑ _a ∈ left_active, ∑ _σ : Fin sigma_size,
              delta * (↑n * ↑d) := by
            apply Finset.sum_le_sum; intro a ha
            apply Finset.sum_le_sum; intro σ _
            -- a ∈ left_active, so a = lift σ_a for some σ_a
            obtain ⟨σ_a, _, rfl⟩ := Finset.mem_image.mp ha
            exact h_cut_close' σ_a σ (assignmentCut y (lift σ_a) (lift σ) S T)
        _ = ↑left_active.card * ↑sigma_size * delta * (↑n * ↑d) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    -- ================================================================
    -- WR error bound: |M_rep - target| ≤ σ_L × B × γ × nd
    -- ================================================================
    have h_wr_diff :
        (∑ a ∈ left_active, ∑ j : Fin B_param,
          innerProd (fun u v =>
            ↑(constraintIndicator P.csp a (lift (bp.rep j)) u v))
           (fun u v => (bucketAggCut y a S T P.proj bp j).eval u v)) -
        (∑ a ∈ left_active, ∑ j : Fin B_param,
          innerProd (fun u v => (A.decomps a (lift (bp.rep j))).eval u v)
                   (fun u v => (bucketAggCut y a S T P.proj bp j).eval u v)) =
        ∑ a ∈ left_active, ∑ j : Fin B_param,
          innerProd (fun u v =>
            ↑(constraintIndicator P.csp a (lift (bp.rep j)) u v) -
            (A.decomps a (lift (bp.rep j))).eval u v)
           (fun u v => (bucketAggCut y a S T P.proj bp j).eval u v) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro a _
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro j _
      exact (h_ip_sub _ _ _).symm
    have h_wr_bound :
        |(∑ a ∈ left_active, ∑ j : Fin B_param,
            innerProd (fun u v =>
              ↑(constraintIndicator P.csp a (lift (bp.rep j)) u v))
             (fun u v => (bucketAggCut y a S T P.proj bp j).eval u v)) -
          (∑ a ∈ left_active, ∑ j : Fin B_param,
            innerProd (fun u v => (A.decomps a (lift (bp.rep j))).eval u v)
                     (fun u v => (bucketAggCut y a S T P.proj bp j).eval u v))| ≤
        ↑left_active.card * ↑B_param * P.gamma * (↑n * ↑d) := by
      rw [h_wr_diff]
      calc |∑ a ∈ left_active, ∑ j : Fin B_param,
              innerProd (fun u v =>
                ↑(constraintIndicator P.csp a (lift (bp.rep j)) u v) -
                (A.decomps a (lift (bp.rep j))).eval u v)
               (fun u v => (bucketAggCut y a S T P.proj bp j).eval u v)|
          ≤ ∑ a ∈ left_active, ∑ j : Fin B_param,
              |innerProd (fun u v =>
                ↑(constraintIndicator P.csp a (lift (bp.rep j)) u v) -
                (A.decomps a (lift (bp.rep j))).eval u v)
               (fun u v => (bucketAggCut y a S T P.proj bp j).eval u v)| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum (fun a _ => Finset.abs_sum_le_sum_abs _ _))
        _ ≤ ∑ _a ∈ left_active, ∑ _j : Fin B_param,
              P.gamma * (↑n * ↑d) := by
            apply Finset.sum_le_sum; intro a _
            apply Finset.sum_le_sum; intro j _
            exact A.decomps_approx a (lift (bp.rep j))
              (bucketAggCut y a S T P.proj bp j)
        _ = ↑left_active.card * ↑B_param * P.gamma * (↑n * ↑d) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    -- ================================================================
    -- Triangle inequality to combine both bounds
    -- ================================================================
    set val_sum := ∑ a ∈ left_active, ∑ σ : Fin sigma_size,
      innerProd (fun u v => ↑(constraintIndicator P.csp a (lift σ) u v))
               (fun u v => (assignmentCut y a (lift σ) S T).eval u v) with val_sum_def
    set M_rep := ∑ a ∈ left_active, ∑ j : Fin B_param,
      innerProd (fun u v =>
        ↑(constraintIndicator P.csp a (lift (bp.rep j)) u v))
       (fun u v => (bucketAggCut y a S T P.proj bp j).eval u v) with M_rep_def
    set target_sum := ∑ a ∈ left_active, ∑ j : Fin B_param,
      innerProd (fun u v => (A.decomps a (lift (bp.rep j))).eval u v)
               (fun u v => (bucketAggCut y a S T P.proj bp j).eval u v) with target_sum_def
    calc |val_sum - target_sum|
        = |(val_sum - M_rep) + (M_rep - target_sum)| := by congr 1; ring
      _ ≤ |val_sum - M_rep| + |M_rep - target_sum| := abs_add _ _
      _ ≤ (↑left_active.card * ↑sigma_size * delta * (↑n * ↑d)) +
          (↑left_active.card * ↑B_param * P.gamma * (↑n * ↑d)) := by
          exact add_le_add h_repl_bound h_wr_bound
      _ = ↑left_active.card * (↑B_param * P.gamma + ↑sigma_size * delta) * (↑n * ↑d) := by
          ring
      _ ≤ ↑sigmaL_size * (↑B_param * P.gamma + ↑sigma_size * delta) * (↑n * ↑d) := by
          have hgamma_pos := P.gamma_pos
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr h_left_active_card_le)
            (by nlinarith [Nat.cast_nonneg (α := ℝ) B_param,
                           Nat.cast_nonneg (α := ℝ) sigma_size])
  -- ========================================================================
  -- Step 6: Triangle inequality
  -- ========================================================================
  have h_bound_xc := h_bound_template x_c (fun u => Or.inl rfl) (fun v => Or.inl rfl)
  have h_bound_xc' : |↑(P.csp.valRect x'_c S T) - m_buck| ≤
      ↑sigmaL_size * (↑B_param * P.gamma + ↑sigma_size * delta) * (↑n * ↑d) := by
    rw [hm_eq]
    exact h_bound_template x'_c (fun u => Or.inr rfl) (fun v => Or.inr rfl)
  have h_split : (↑(P.csp.valRect x_c S T) : ℝ) - ↑(P.csp.valRect x'_c S T) =
    (↑(P.csp.valRect x_c S T) - m_buck) + (m_buck - ↑(P.csp.valRect x'_c S T)) := by ring
  calc |(↑(P.csp.valRect x_c S T) : ℝ) - ↑(P.csp.valRect x'_c S T)|
      = |(↑(P.csp.valRect x_c S T) - m_buck) + (m_buck - ↑(P.csp.valRect x'_c S T))| :=
        congr_arg abs h_split
    _ ≤ |↑(P.csp.valRect x_c S T) - m_buck| + |m_buck - ↑(P.csp.valRect x'_c S T)| :=
        abs_add _ _
    _ ≤ ↑sigmaL_size * (↑B_param * P.gamma + ↑sigma_size * delta) * (↑n * ↑d) +
        ↑sigmaL_size * (↑B_param * P.gamma + ↑sigma_size * delta) * (↑n * ↑d) := by
        apply add_le_add h_bound_xc
        rw [abs_sub_comm]; exact h_bound_xc'
    _ = 2 * ↑sigmaL_size * (↑B_param * P.gamma + ↑sigma_size * delta) * (↑n * ↑d) := by ring

/-- Projected version of the value drop theorem.

    When only left labels change, and every changed vertex has a different projected
    label under P.proj, the projected robustness bound applies to each changed vertex.
    Combined with the bipartite decomposition, the total drop is at least (ε/2)d times
    the number of changed vertices. -/
theorem valRect_projected_drop_from_left_changes {n d ell sigma_size : ℕ}
    (P : ProjectionConsistentCSP n d ell sigma_size)
    (x : Assignment n ell) (S T : Finset (Fin n))
    (x'_left : Fin n → Fin ell)
    {eps : ℝ} (_hε : 0 < eps)
    (h_full_sat : P.csp.fullySatisfies x S T)
    (h_robust : IsProjectedLocallyRobust P x S T eps)
    (h_proj_change : ∀ u, x'_left u ≠ x.left u →
      P.proj (x'_left u) ≠ P.proj (x.left u)) :
    let x' : Assignment n ell := ⟨x'_left, x.right⟩
    let changed_S := S.filter (fun u => x'_left u ≠ x.left u)
    (P.csp.valRect x S T : ℝ) - P.csp.valRect x' S T ≥
      eps / 2 * d * changed_S.card := by
  set x' : Assignment n ell := ⟨x'_left, x.right⟩
  set changed_S := S.filter (fun u => x'_left u ≠ x.left u)
  -- For each changed vertex, projected robustness gives the per-vertex bound
  have h_drop_per_vertex : ∀ u ∈ changed_S,
      (P.csp.violationsOnChange x S T u (x'_left u) : ℝ) ≥ eps / 2 * ↑d := by
    intro u hu_changed
    have hu_in_S : u ∈ S := (Finset.mem_filter.mp hu_changed).1
    have hu_diff : x'_left u ≠ x.left u := (Finset.mem_filter.mp hu_changed).2
    exact h_robust u hu_in_S (x'_left u) (h_proj_change u hu_diff)
  -- Use the bipartite decomposition
  have h_decomp := valRect_drop_eq_sum_violations P.csp x S T x'_left h_full_sat
  calc (P.csp.valRect x S T : ℝ) - P.csp.valRect x' S T
      = ∑ u ∈ S, (P.csp.violationsOnChange x S T u (x'_left u) : ℝ) := h_decomp
    _ ≥ ∑ u ∈ changed_S, (P.csp.violationsOnChange x S T u (x'_left u) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S)
          (fun _ _ _ => Nat.cast_nonneg _)
    _ ≥ ∑ _ ∈ changed_S, (eps / 2 * ↑d : ℝ) :=
        Finset.sum_le_sum (fun u hu => h_drop_per_vertex u hu)
    _ = eps / 2 * ↑d * ↑changed_S.card := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

-- ============================================================================
-- Core arithmetic consequences of the relabeling + stability + robustness chain
-- ============================================================================

/-- Arithmetic consequence of Lemma 3.4's relabeling argument.

    Proof chain:
    1. ¬concentrated → count-preserving relabeling x' with ≥ η·n changes.
    2. Same per-atom counts on S → valRect_factor_approx: |val(x)-val(x')| ≤ 2ℓ²γnd.
    3. Full satisfaction + robustness → val(x)-val(x') ≥ (ε/2)d · η·n.
    4. Combining: (ε/2)d · η·n ≤ 2ℓ²γnd.
    5. With η = 5ℓ²γ/ε · n/|S|: 5n ≤ 4|S|. -/
theorem concentration_core_claim_34 {n d ell : ℕ}
    (A : AgreementCSPOnExpander n d ell)
    (x : Assignment n ell) (S T : Finset (Fin n))
    {eps : ℝ} (hε : 0 < eps) (hd : 0 < d)
    (h_full_sat : A.csp.fullySatisfies x S T)
    (h_robust : IsLocallyRobust A.csp x S T eps)
    (hS : 0 < S.card)
    (h_not_conc : ¬IsConcentratedOn x.left A.factorL S
      (5 * ell ^ 2 * A.gamma / eps * ((n : ℝ) / S.card))) :
    False := by
  set eta : ℝ := 5 * ell ^ 2 * A.gamma / eps * ((n : ℝ) / S.card)
  obtain ⟨r, hr_bound⟩ := exists_count_preserving_relabeling A.factorL x.left S eta h_not_conc
  set x' : Assignment n ell := ⟨r.relabeled, x.right⟩
  have h_same_distL : ∀ (i : Fin A.factorL.numAtoms) (a : Fin ell),
      (S.filter fun u => A.factorL.atomIndex u = i ∧ x.left u = a).card =
      (S.filter fun u => A.factorL.atomIndex u = i ∧ x'.left u = a).card := by
    intro i a
    exact (r.count_preserved_on_S i a).symm
  have h_same_distR : ∀ (i : Fin A.factorR.numAtoms) (b : Fin ell),
      (T.filter fun v => A.factorR.atomIndex v = i ∧ x.right v = b).card =
      (T.filter fun v => A.factorR.atomIndex v = i ∧ x'.right v = b).card := by
    intro i b; rfl
  have h_stability : |(A.csp.valRect x S T : ℝ) - A.csp.valRect x' S T| ≤
      2 * ell ^ 2 * A.gamma * (n * d) :=
    valRect_factor_approx A x x' S T h_same_distL h_same_distR
  have h_drop : (A.csp.valRect x S T : ℝ) - A.csp.valRect x' S T ≥
      eps / 2 * d * (S.filter fun u => r.relabeled u ≠ x.left u).card :=
    valRect_drop_from_left_changes A.csp x S T r.relabeled hε h_full_sat h_robust
  have h_many_changes : ((S.filter fun u => r.relabeled u ≠ x.left u).card : ℝ) ≥
      eta * ↑S.card := by
    rw [← hr_bound]; exact r.changed_count_ge
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le hS
    ((Finset.card_le_card (Finset.subset_univ S)).trans_eq
      (Finset.card_univ.trans (Fintype.card_fin n)))
  by_cases hell : ell = 0
  · subst hell; exact Fin.elim0 (x.left ⟨0, hn_pos⟩)
  have hell_pos : (0:ℝ) < ↑ell := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hell)
  have hS_pos : (0:ℝ) < ↑S.card := Nat.cast_pos.mpr hS
  have hn_real : (0:ℝ) < ↑n := Nat.cast_pos.mpr hn_pos
  have hd_pos : (0:ℝ) < ↑d := Nat.cast_pos.mpr hd
  have h_key : eps / 2 * ↑d * (eta * ↑S.card) ≤ 2 * ↑ell ^ 2 * A.gamma * (↑n * ↑d) := by
    calc eps / 2 * ↑d * (eta * ↑S.card)
        ≤ eps / 2 * ↑d * ↑(S.filter fun u => r.relabeled u ≠ x.left u).card := by
          apply mul_le_mul_of_nonneg_left h_many_changes; positivity
      _ ≤ (A.csp.valRect x S T : ℝ) - ↑(A.csp.valRect x' S T) := h_drop
      _ ≤ |↑(A.csp.valRect x S T) - ↑(A.csp.valRect x' S T)| := le_abs_self _
      _ ≤ _ := h_stability
  have h_eta_sc : eta * ↑S.card = 5 * ↑ell ^ 2 * A.gamma * ↑n / eps := by
    simp only [eta]; field_simp; ring
  have hgamma_pos := A.gamma_pos
  have h_pos : (0:ℝ) < ↑ell ^ 2 * A.gamma * ↑n * ↑d := by positivity
  nlinarith [show eps / 2 * ↑d * (eta * ↑S.card) = 5 / 2 * ↑ell ^ 2 * A.gamma * ↑n * ↑d from by
    rw [h_eta_sc]; field_simp; ring,
    show 2 * ↑ell ^ 2 * A.gamma * (↑n * ↑d) = 2 * (↑ell ^ 2 * A.gamma * ↑n * ↑d) from by ring]

/-- Arithmetic consequence of Lemma 3.5's projected relabeling argument. -/
theorem concentration_core_claim_35 {n d ell sigma_size : ℕ}
    (P : ProjectionConsistentCSP n d ell sigma_size)
    (x : Assignment n ell) (S T : Finset (Fin n))
    {eps : ℝ} (hε : 0 < eps) (hd : 0 < d)
    (h_full_sat : P.csp.fullySatisfies x S T)
    (h_robust : IsProjectedLocallyRobust P x S T eps)
    (hS : 0 < S.card)
    (h_not_conc : ¬IsConcentratedOn (fun u => P.proj (x.left u)) P.factorL S
      (5 * sigma_size ^ 2 * P.gamma / eps * ((n : ℝ) / S.card))) :
    False := by
  set eta : ℝ := 5 * sigma_size ^ 2 * P.gamma / eps * ((n : ℝ) / S.card)
  obtain ⟨r, hr_bound⟩ := exists_count_preserving_relabeling
    P.factorL (fun u => P.proj (x.left u)) S eta h_not_conc
  let lift : Fin sigma_size → Fin ell := fun σ => (P.proj_surj σ).choose
  have h_lift_spec : ∀ σ, P.proj (lift σ) = σ := fun σ => (P.proj_surj σ).choose_spec
  set x'_left : Fin n → Fin ell := fun u =>
    if r.relabeled u = P.proj (x.left u) then x.left u
    else lift (r.relabeled u)
  set x' : Assignment n ell := ⟨x'_left, x.right⟩
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le hS
    ((Finset.card_le_card (Finset.subset_univ S)).trans_eq
      (Finset.card_univ.trans (Fintype.card_fin n)))
  by_cases hsigma : sigma_size = 0
  · subst hsigma; exact Fin.elim0 ((fun u => P.proj (x.left u)) ⟨0, hn_pos⟩)
  have hsigma_pos : (0:ℝ) < ↑sigma_size := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hsigma)
  have hS_pos : (0:ℝ) < ↑S.card := Nat.cast_pos.mpr hS
  have hn_real : (0:ℝ) < ↑n := Nat.cast_pos.mpr hn_pos
  have hd_pos : (0:ℝ) < ↑d := Nat.cast_pos.mpr hd
  have h_many_changes : ((S.filter fun u => r.relabeled u ≠ (fun u => P.proj (x.left u)) u).card : ℝ) ≥
      eta * ↑S.card := by
    rw [← hr_bound]; exact r.changed_count_ge
  -- Key fact: the projection of x'_left matches the relabeling
  have h_proj_x' : ∀ u, P.proj (x'_left u) = r.relabeled u := by
    intro u
    show P.proj (if r.relabeled u = P.proj (x.left u) then x.left u
      else lift (r.relabeled u)) = r.relabeled u
    split_ifs with h
    · exact h.symm
    · exact h_lift_spec _
  -- Stability with σ² factor via projected factor approximation
  have h_stability : |(P.csp.valRect x S T : ℝ) - P.csp.valRect x' S T| ≤
      2 * sigma_size ^ 2 * P.gamma * (n * d) := by
    apply valRect_proj_factor_approx P x x' S T
    · intro i σ
      -- Per-atom projected distributions match via count preservation
      trans (S.filter fun u => P.factorL.atomIndex u = i ∧ r.relabeled u = σ).card
      · exact (r.count_preserved_on_S i σ).symm
      · congr 1; ext u; simp only [Finset.mem_filter]
        exact ⟨fun ⟨hu, hi, hσ⟩ => ⟨hu, hi, by rwa [← h_proj_x'] at hσ⟩,
               fun ⟨hu, hi, hσ⟩ => ⟨hu, hi, by rwa [h_proj_x'] at hσ⟩⟩
    · intro i b; rfl
  -- Value drop from projected robustness
  have h_drop : (P.csp.valRect x S T : ℝ) - P.csp.valRect x' S T ≥
      eps / 2 * d * (S.filter fun u => r.relabeled u ≠ (fun u => P.proj (x.left u)) u).card := by
    -- The changed sets are equal: r ≠ proj(x.left) ↔ x'_left ≠ x.left
    have h_proj_change : ∀ u, x'_left u ≠ x.left u →
        P.proj (x'_left u) ≠ P.proj (x.left u) := by
      intro u hne; rw [h_proj_x' u]
      intro h_eq; apply hne
      show (if r.relabeled u = P.proj (x.left u) then x.left u
        else lift (r.relabeled u)) = x.left u
      exact if_pos h_eq
    have h_card_eq : (S.filter fun u => r.relabeled u ≠ (fun u => P.proj (x.left u)) u).card =
        (S.filter fun u => x'_left u ≠ x.left u).card := by
      congr 1; ext u; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hu, hne⟩; refine ⟨hu, fun h_eq => hne ?_⟩
        exact (h_proj_x' u).symm.trans (congrArg P.proj h_eq)
      · rintro ⟨hu, hne⟩; refine ⟨hu, fun h_eq => hne ?_⟩
        show (if r.relabeled u = P.proj (x.left u) then x.left u
          else lift (r.relabeled u)) = x.left u
        exact if_pos h_eq
    rw [h_card_eq]
    exact valRect_projected_drop_from_left_changes P x S T x'_left hε
      h_full_sat h_robust h_proj_change
  have h_key : eps / 2 * ↑d * (eta * ↑S.card) ≤ 2 * ↑sigma_size ^ 2 * P.gamma * (↑n * ↑d) := by
    calc eps / 2 * ↑d * (eta * ↑S.card)
        ≤ eps / 2 * ↑d * ↑(S.filter fun u => r.relabeled u ≠ (fun u => P.proj (x.left u)) u).card := by
          apply mul_le_mul_of_nonneg_left h_many_changes; positivity
      _ ≤ (P.csp.valRect x S T : ℝ) - ↑(P.csp.valRect x' S T) := h_drop
      _ ≤ |↑(P.csp.valRect x S T) - ↑(P.csp.valRect x' S T)| := le_abs_self _
      _ ≤ _ := h_stability
  have h_eta_sc : eta * ↑S.card = 5 * ↑sigma_size ^ 2 * P.gamma * ↑n / eps := by
    simp only [eta]; field_simp; ring
  have hgamma_pos := P.gamma_pos
  have h_pos : (0:ℝ) < ↑sigma_size ^ 2 * P.gamma * ↑n * ↑d := by positivity
  nlinarith [show eps / 2 * ↑d * (eta * ↑S.card) = 5 / 2 * ↑sigma_size ^ 2 * P.gamma * ↑n * ↑d from by
    rw [h_eta_sc]; field_simp; ring,
    show 2 * ↑sigma_size ^ 2 * P.gamma * (↑n * ↑d) = 2 * (↑sigma_size ^ 2 * P.gamma * ↑n * ↑d) from by ring]

/-- Arithmetic consequence of Lemma 3.6's one-sided relabeling argument. -/
theorem concentration_core_claim_36 {n d ell sigma_size : ℕ}
    (P : ProjectionConsistentCSP n d ell sigma_size)
    (sigmaL_size : ℕ)
    (x : Assignment n ell) (S T : Finset (Fin n))
    {eps : ℝ} (hε : 0 < eps) (hd : 0 < d)
    (h_full_sat : P.csp.fullySatisfies x S T)
    (h_robust : IsProjectedLocallyRobust P x S T eps)
    (hS : 0 < S.card)
    (h_left_range : ∀ u : Fin n, (P.proj (x.left u)).val < sigmaL_size)
    (h_not_conc : ¬IsConcentratedOn (fun u => P.proj (x.left u)) P.factorL S
      (5 * ↑sigmaL_size * ↑sigma_size * P.gamma / eps * ((n : ℝ) / S.card))) :
    False := by
  set eta : ℝ := 5 * ↑sigmaL_size * ↑sigma_size * P.gamma / eps * ((n : ℝ) / S.card)
  obtain ⟨r, hr_bound⟩ := exists_count_preserving_relabeling
    P.factorL (fun u => P.proj (x.left u)) S eta h_not_conc
  let lift : Fin sigma_size → Fin ell := fun σ => (P.proj_surj σ).choose
  have h_lift_spec : ∀ σ, P.proj (lift σ) = σ := fun σ => (P.proj_surj σ).choose_spec
  set x'_left : Fin n → Fin ell := fun u =>
    if r.relabeled u = P.proj (x.left u) then x.left u
    else lift (r.relabeled u)
  set x' : Assignment n ell := ⟨x'_left, x.right⟩
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le hS
    ((Finset.card_le_card (Finset.subset_univ S)).trans_eq
      (Finset.card_univ.trans (Fintype.card_fin n)))
  by_cases hsigmaL : sigmaL_size = 0
  · subst hsigmaL
    have : (P.proj (x.left ⟨0, hn_pos⟩)).val < 0 := h_left_range ⟨0, hn_pos⟩
    omega
  by_cases hsigma : sigma_size = 0
  · subst hsigma; exact Fin.elim0 (P.proj (x.left ⟨0, hn_pos⟩))
  have hsigmaL_pos : (0:ℝ) < ↑sigmaL_size := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hsigmaL)
  have hsigma_pos : (0:ℝ) < ↑sigma_size := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hsigma)
  have hS_pos : (0:ℝ) < ↑S.card := Nat.cast_pos.mpr hS
  have hn_real : (0:ℝ) < ↑n := Nat.cast_pos.mpr hn_pos
  have hd_pos : (0:ℝ) < ↑d := Nat.cast_pos.mpr hd
  have h_many_changes : ((S.filter fun u => r.relabeled u ≠ (fun u => P.proj (x.left u)) u).card : ℝ) ≥
      eta * ↑S.card := by
    rw [← hr_bound]; exact r.changed_count_ge
  -- Key fact: the projection of x'_left matches the relabeling
  have h_proj_x' : ∀ u, P.proj (x'_left u) = r.relabeled u := by
    intro u
    show P.proj (if r.relabeled u = P.proj (x.left u) then x.left u
      else lift (r.relabeled u)) = r.relabeled u
    split_ifs with h
    · exact h.symm
    · exact h_lift_spec _
  -- The relabeled values stay within the σ_L range
  have h_left_range' : ∀ u : Fin n, (P.proj (x'_left u)).val < sigmaL_size := by
    intro u; rw [h_proj_x']
    by_cases hu : u ∈ S
    · -- For u ∈ S: count preservation ensures relabeled values come from original range
      by_contra h_ge; push_neg at h_ge
      have h_zero : (S.filter fun v => P.factorL.atomIndex v = P.factorL.atomIndex u ∧
          (fun v => P.proj (x.left v)) v = r.relabeled u).card = 0 := by
        apply Finset.card_eq_zero.mpr
        rw [Finset.eq_empty_iff_forall_not_mem]
        intro v hv
        have := (Finset.mem_filter.mp hv).2.2
        simp only [] at this
        have := h_left_range v
        omega
      rw [← r.count_preserved_on_S] at h_zero
      have hu_mem : u ∈ S.filter (fun v => P.factorL.atomIndex v = P.factorL.atomIndex u ∧
          r.relabeled v = r.relabeled u) := Finset.mem_filter.mpr ⟨hu, rfl, rfl⟩
      exact absurd (Finset.card_eq_zero.mp h_zero ▸ hu_mem) (Finset.not_mem_empty _)
    · -- For u ∉ S: relabeled u = P.proj(x.left u), so within range
      have := r.unchanged_outside_S u hu
      simp only [] at this
      rw [this]; exact h_left_range u
  -- Stability with σ_L·σ factor via linear factor approximation
  have h_stability : |(P.csp.valRect x S T : ℝ) - P.csp.valRect x' S T| ≤
      2 * ↑sigmaL_size * ↑sigma_size * P.gamma * (↑n * ↑d) := by
    apply valRect_linear_factor_approx P sigmaL_size x x' S T h_left_range h_left_range'
    · intro i σ
      trans (S.filter fun u => P.factorL.atomIndex u = i ∧ r.relabeled u = σ).card
      · exact (r.count_preserved_on_S i σ).symm
      · congr 1; ext u; simp only [Finset.mem_filter]
        exact ⟨fun ⟨hu, hi, hσ⟩ => ⟨hu, hi, by rwa [← h_proj_x'] at hσ⟩,
               fun ⟨hu, hi, hσ⟩ => ⟨hu, hi, by rwa [h_proj_x'] at hσ⟩⟩
    · intro i b; rfl
  -- Value drop from projected robustness (same structure as claim_35)
  have h_drop : (P.csp.valRect x S T : ℝ) - P.csp.valRect x' S T ≥
      eps / 2 * d * (S.filter fun u => r.relabeled u ≠ (fun u => P.proj (x.left u)) u).card := by
    have h_proj_change : ∀ u, x'_left u ≠ x.left u →
        P.proj (x'_left u) ≠ P.proj (x.left u) := by
      intro u hne; rw [h_proj_x' u]
      intro h_eq; apply hne
      show (if r.relabeled u = P.proj (x.left u) then x.left u
        else lift (r.relabeled u)) = x.left u
      exact if_pos h_eq
    have h_card_eq : (S.filter fun u => r.relabeled u ≠ (fun u => P.proj (x.left u)) u).card =
        (S.filter fun u => x'_left u ≠ x.left u).card := by
      congr 1; ext u; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hu, hne⟩; refine ⟨hu, fun h_eq => hne ?_⟩
        exact (h_proj_x' u).symm.trans (congrArg P.proj h_eq)
      · rintro ⟨hu, hne⟩; refine ⟨hu, fun h_eq => hne ?_⟩
        show (if r.relabeled u = P.proj (x.left u) then x.left u
          else lift (r.relabeled u)) = x.left u
        exact if_pos h_eq
    rw [h_card_eq]
    exact valRect_projected_drop_from_left_changes P x S T x'_left hε
      h_full_sat h_robust h_proj_change
  have h_key : eps / 2 * ↑d * (eta * ↑S.card) ≤ 2 * ↑sigmaL_size * ↑sigma_size * P.gamma * (↑n * ↑d) := by
    calc eps / 2 * ↑d * (eta * ↑S.card)
        ≤ eps / 2 * ↑d * ↑(S.filter fun u => r.relabeled u ≠ (fun u => P.proj (x.left u)) u).card := by
          apply mul_le_mul_of_nonneg_left h_many_changes; positivity
      _ ≤ (P.csp.valRect x S T : ℝ) - ↑(P.csp.valRect x' S T) := h_drop
      _ ≤ |↑(P.csp.valRect x S T) - ↑(P.csp.valRect x' S T)| := le_abs_self _
      _ ≤ _ := h_stability
  have h_eta_sc : eta * ↑S.card = 5 * ↑sigmaL_size * ↑sigma_size * P.gamma * ↑n / eps := by
    simp only [eta]; field_simp; ring
  have hgamma_pos := P.gamma_pos
  have h_pos : (0:ℝ) < ↑sigmaL_size * ↑sigma_size * P.gamma * ↑n * ↑d := by positivity
  nlinarith [show eps / 2 * ↑d * (eta * ↑S.card) = 5 / 2 * ↑sigmaL_size * ↑sigma_size * P.gamma * ↑n * ↑d from by
    rw [h_eta_sc]; field_simp; ring,
    show 2 * ↑sigmaL_size * ↑sigma_size * P.gamma * (↑n * ↑d) = 2 * (↑sigmaL_size * ↑sigma_size * P.gamma * ↑n * ↑d) from by ring]

/-- Arithmetic consequence of Lemma 3.7's bucketed relabeling argument.

    Updated to thread bucket structure hypotheses from `valRect_bucketed_factor_approx`.
    The caller must supply a BucketPartition and cut-norm closeness condition. -/
theorem concentration_core_claim_37 {n d ell sigma_size : ℕ}
    (P : ProjectionConsistentCSP n d ell sigma_size)
    (sigmaL_size sigmaR_size B : ℕ) (gamma delta : ℝ)
    (bp : BucketPartition sigma_size B)
    (x : Assignment n ell) (S T : Finset (Fin n))
    {eps : ℝ} (hε : 0 < eps) (hd : 0 < d)
    (h_full_sat : P.csp.fullySatisfies x S T)
    (h_robust : IsProjectedLocallyRobust P x S T eps)
    (hS : 0 < S.card)
    (h_left_range : ∀ u : Fin n, (P.proj (x.left u)).val < sigmaL_size)
    (h_cut_close : ∀ (lift : Fin sigma_size → Fin ell),
      (∀ σ, P.proj (lift σ) = σ) →
      ∀ (σ τ : Fin sigma_size) (f : CutFunction n),
        |innerProd (fun u v =>
          (↑(constraintIndicator P.csp (lift σ) (lift τ) u v) : ℝ) -
          ↑(constraintIndicator P.csp (lift σ) (lift (bp.rep (bp.bucket τ))) u v))
         (fun u v => f.eval u v)| ≤ delta * (↑n * ↑d))
    (h_gamma_le : P.gamma ≤ gamma)
    (h_sigmaR_le : sigma_size ≤ sigmaR_size)
    (hsigmaL_ne : sigmaL_size ≠ 0)
    (h_C_pos_hyp : 0 < B * gamma + ↑sigmaR_size * delta)
    (h_delta_nonneg : 0 ≤ delta)
    (_h_gamma_nonneg : 0 ≤ gamma)
    (h_not_conc : ¬IsConcentratedOn (fun u => P.proj (x.left u)) P.factorL S
      (5 * sigmaL_size / eps * (B * gamma + sigmaR_size * delta) *
        ((n : ℝ) / S.card))) :
    False := by
  set C : ℝ := B * gamma + sigmaR_size * delta
  set eta : ℝ := 5 * sigmaL_size / eps * C * ((n : ℝ) / S.card)
  obtain ⟨r, hr_bound⟩ := exists_count_preserving_relabeling
    P.factorL (fun u => P.proj (x.left u)) S eta h_not_conc
  let lift : Fin sigma_size → Fin ell := fun σ => (P.proj_surj σ).choose
  have h_lift_spec : ∀ σ, P.proj (lift σ) = σ := fun σ => (P.proj_surj σ).choose_spec
  set x'_left : Fin n → Fin ell := fun u =>
    if r.relabeled u = P.proj (x.left u) then x.left u
    else lift (r.relabeled u)
  set x' : Assignment n ell := ⟨x'_left, x.right⟩
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le hS
    ((Finset.card_le_card (Finset.subset_univ S)).trans_eq
      (Finset.card_univ.trans (Fintype.card_fin n)))
  have hsigmaL_pos : (0:ℝ) < ↑sigmaL_size := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hsigmaL_ne)
  have hS_pos : (0:ℝ) < ↑S.card := Nat.cast_pos.mpr hS
  have hn_real : (0:ℝ) < ↑n := Nat.cast_pos.mpr hn_pos
  have hd_pos : (0:ℝ) < ↑d := Nat.cast_pos.mpr hd
  have h_many_changes : ((S.filter fun u => r.relabeled u ≠ (fun u => P.proj (x.left u)) u).card : ℝ) ≥
      eta * ↑S.card := by
    rw [← hr_bound]; exact r.changed_count_ge
  -- Key fact: the projection of x'_left matches the relabeling
  have h_proj_x' : ∀ u, P.proj (x'_left u) = r.relabeled u := by
    intro u
    show P.proj (if r.relabeled u = P.proj (x.left u) then x.left u
      else lift (r.relabeled u)) = r.relabeled u
    split_ifs with h
    · exact h.symm
    · exact h_lift_spec _
  -- Left range for x': either unchanged (same as x) or lifted from relabeling
  have h_left_range' : ∀ u : Fin n, (P.proj (x'_left u)).val < sigmaL_size := by
    intro u; rw [h_proj_x' u]
    -- Case split: u ∈ S or u ∉ S
    by_cases hu : u ∈ S
    · -- u ∈ S: count-preservation ensures relabeled values stay in range.
      -- If r.relabeled u = a with a.val ≥ sigmaL_size, then the original count for
      -- label a in atom(u) ∩ S is 0 (since all original values < sigmaL_size),
      -- but count-preservation says it equals the relabeled count which is ≥ 1.
      by_contra h_not_lt
      push_neg at h_not_lt
      have h_count_new : 0 < (S.filter fun v =>
          P.factorL.atomIndex v = P.factorL.atomIndex u ∧
          r.relabeled v = r.relabeled u).card :=
        Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, rfl, rfl⟩⟩
      have h_count_orig : (S.filter fun v =>
          P.factorL.atomIndex v = P.factorL.atomIndex u ∧
          (fun w => P.proj (x.left w)) v = r.relabeled u).card = 0 := by
        apply Finset.card_eq_zero.mpr
        apply Finset.filter_false_of_mem
        intro v _ ⟨_, hv_eq⟩
        have : (r.relabeled u).val < sigmaL_size := hv_eq ▸ h_left_range v
        exact Nat.not_le.mpr this h_not_lt
      linarith [r.count_preserved_on_S (P.factorL.atomIndex u) (r.relabeled u)]
    · -- u ∉ S: relabeled u = original value, which is in range
      rw [r.unchanged_outside_S u hu]
      exact h_left_range u
  -- Stability via the corrected bucketed factor approximation, then relax
  have h_stability_core := valRect_bucketed_factor_approx P sigmaL_size B bp delta x x' S T
    h_left_range h_left_range' h_cut_close
    (by intro i σ
        trans (S.filter fun u => P.factorL.atomIndex u = i ∧ r.relabeled u = σ).card
        · exact (r.count_preserved_on_S i σ).symm
        · congr 1; ext u; simp only [Finset.mem_filter]
          exact ⟨fun ⟨hu, hi, hσ⟩ => ⟨hu, hi, by rwa [← h_proj_x'] at hσ⟩,
                 fun ⟨hu, hi, hσ⟩ => ⟨hu, hi, by rwa [h_proj_x'] at hσ⟩⟩)
    (by intro i b; rfl)
    h_delta_nonneg
  -- Relax P.gamma → gamma and sigma_size → sigmaR_size
  have h_stability : |(P.csp.valRect x S T : ℝ) - P.csp.valRect x' S T| ≤
      2 * sigmaL_size * (B * gamma + sigmaR_size * delta) * (n * d) := by
    calc |(P.csp.valRect x S T : ℝ) - P.csp.valRect x' S T|
        ≤ 2 * ↑sigmaL_size * (↑B * P.gamma + ↑sigma_size * delta) * (↑n * ↑d) :=
          h_stability_core
      _ ≤ 2 * ↑sigmaL_size * (↑B * gamma + ↑sigmaR_size * delta) * (↑n * ↑d) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left h_gamma_le (by positivity)
          · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h_sigmaR_le) h_delta_nonneg
  -- Value drop from projected robustness (same structure as claims 35, 36)
  have h_drop : (P.csp.valRect x S T : ℝ) - P.csp.valRect x' S T ≥
      eps / 2 * d * (S.filter fun u => r.relabeled u ≠ (fun u => P.proj (x.left u)) u).card := by
    have h_proj_change : ∀ u, x'_left u ≠ x.left u →
        P.proj (x'_left u) ≠ P.proj (x.left u) := by
      intro u hne; rw [h_proj_x' u]
      intro h_eq; apply hne
      show (if r.relabeled u = P.proj (x.left u) then x.left u
        else lift (r.relabeled u)) = x.left u
      exact if_pos h_eq
    have h_card_eq : (S.filter fun u => r.relabeled u ≠ (fun u => P.proj (x.left u)) u).card =
        (S.filter fun u => x'_left u ≠ x.left u).card := by
      congr 1; ext u; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hu, hne⟩; refine ⟨hu, fun h_eq => hne ?_⟩
        exact (h_proj_x' u).symm.trans (congrArg P.proj h_eq)
      · rintro ⟨hu, hne⟩; refine ⟨hu, fun h_eq => hne ?_⟩
        show (if r.relabeled u = P.proj (x.left u) then x.left u
          else lift (r.relabeled u)) = x.left u
        exact if_pos h_eq
    rw [h_card_eq]
    exact valRect_projected_drop_from_left_changes P x S T x'_left hε
      h_full_sat h_robust h_proj_change
  have h_key : eps / 2 * ↑d * (eta * ↑S.card) ≤ 2 * ↑sigmaL_size * (B * gamma + sigmaR_size * delta) * (↑n * ↑d) := by
    calc eps / 2 * ↑d * (eta * ↑S.card)
        ≤ eps / 2 * ↑d * ↑(S.filter fun u => r.relabeled u ≠ (fun u => P.proj (x.left u)) u).card := by
          apply mul_le_mul_of_nonneg_left h_many_changes; positivity
      _ ≤ (P.csp.valRect x S T : ℝ) - ↑(P.csp.valRect x' S T) := h_drop
      _ ≤ |↑(P.csp.valRect x S T) - ↑(P.csp.valRect x' S T)| := le_abs_self _
      _ ≤ _ := h_stability
  have h_eta_sc : eta * ↑S.card = 5 * ↑sigmaL_size * C * ↑n / eps := by
    simp only [eta]; field_simp; ring
  have h_C_pos : (0:ℝ) < C := h_C_pos_hyp
  have h_pos : (0:ℝ) < ↑sigmaL_size * C * ↑n * ↑d := by positivity
  nlinarith [show eps / 2 * ↑d * (eta * ↑S.card) = 5 / 2 * ↑sigmaL_size * C * ↑n * ↑d from by
    rw [h_eta_sc]; field_simp; ring,
    show 2 * ↑sigmaL_size * (B * gamma + sigmaR_size * delta) * (↑n * ↑d) = 2 * (↑sigmaL_size * C * ↑n * ↑d) from by
      simp only [C]; ring]

-- ============================================================================
-- Core concentration lemmas (Lemmas 3.4–3.7)
-- ============================================================================

/-- **Concentration from a fully satisfied rectangle** (Lemma 3.4). -/
theorem concentration_from_full_satisfaction {n d ell : ℕ}
    (A : AgreementCSPOnExpander n d ell)
    (x : Assignment n ell)
    (S T : Finset (Fin n))
    {eps : ℝ} (hε : 0 < eps) (hd : 0 < d)
    (h_full_sat : A.csp.fullySatisfies x S T)
    (h_robust : IsLocallyRobust A.csp x S T eps)
    (hS : 0 < S.card) :
    IsConcentratedOn x.left A.factorL S
      (5 * ell ^ 2 * A.gamma / eps * ((n : ℝ) / S.card)) := by
  by_contra h_not_conc
  exact concentration_core_claim_34 A x S T hε hd h_full_sat h_robust hS h_not_conc

/-- **Projected concentration** (Lemma 3.5). -/
theorem projected_concentration {n d ell sigma_size : ℕ}
    (P : ProjectionConsistentCSP n d ell sigma_size)
    (x : Assignment n ell)
    (S T : Finset (Fin n))
    {eps : ℝ} (hε : 0 < eps) (hd : 0 < d)
    (h_full_sat : P.csp.fullySatisfies x S T)
    (h_robust : IsProjectedLocallyRobust P x S T eps)
    (hS : 0 < S.card) :
    IsConcentratedOn (fun u => P.proj (x.left u)) P.factorL S
      (5 * sigma_size ^ 2 * P.gamma / eps * ((n : ℝ) / S.card)) := by
  by_contra h_not_conc
  exact concentration_core_claim_35 P x S T hε hd h_full_sat h_robust hS h_not_conc

/-- **One-sided concentration with frozen right** (Lemma 3.6). -/
theorem onesided_projected_concentration {n d ell sigma_size : ℕ}
    (P : ProjectionConsistentCSP n d ell sigma_size)
    (sigmaL_size : ℕ)
    (x : Assignment n ell)
    (S T : Finset (Fin n))
    {eps : ℝ} (hε : 0 < eps) (hd : 0 < d)
    (h_full_sat : P.csp.fullySatisfies x S T)
    (h_robust : IsProjectedLocallyRobust P x S T eps)
    (hS : 0 < S.card)
    (h_left_range : ∀ u : Fin n, (P.proj (x.left u)).val < sigmaL_size) :
    IsConcentratedOn (fun u => P.proj (x.left u)) P.factorL S
      (5 * ↑sigmaL_size * ↑sigma_size * P.gamma / eps * ((n : ℝ) / S.card)) := by
  by_contra h_not_conc
  exact concentration_core_claim_36 P sigmaL_size x S T hε hd h_full_sat h_robust hS h_left_range h_not_conc

/-- **Bucketed concentration** (Lemma 3.7). -/
theorem bucketed_concentration {n d ell sigma_size : ℕ}
    (P : ProjectionConsistentCSP n d ell sigma_size)
    (sigmaL_size sigmaR_size B : ℕ)
    (gamma delta : ℝ)
    (bp : BucketPartition sigma_size B)
    (x : Assignment n ell)
    (S T : Finset (Fin n))
    {eps : ℝ} (hε : 0 < eps) (hd : 0 < d)
    (h_full_sat : P.csp.fullySatisfies x S T)
    (h_robust : IsProjectedLocallyRobust P x S T eps)
    (hS : 0 < S.card)
    (h_left_range : ∀ u : Fin n, (P.proj (x.left u)).val < sigmaL_size)
    (h_cut_close : ∀ (lift : Fin sigma_size → Fin ell),
      (∀ σ, P.proj (lift σ) = σ) →
      ∀ (σ τ : Fin sigma_size) (f : CutFunction n),
        |innerProd (fun u v =>
          (↑(constraintIndicator P.csp (lift σ) (lift τ) u v) : ℝ) -
          ↑(constraintIndicator P.csp (lift σ) (lift (bp.rep (bp.bucket τ))) u v))
         (fun u v => f.eval u v)| ≤ delta * (↑n * ↑d))
    (h_gamma_le : P.gamma ≤ gamma)
    (h_sigmaR_le : sigma_size ≤ sigmaR_size)
    (hsigmaL_ne : sigmaL_size ≠ 0)
    (h_C_pos_hyp : 0 < B * gamma + ↑sigmaR_size * delta)
    (h_delta_nonneg : 0 ≤ delta)
    (h_gamma_nonneg : 0 ≤ gamma)
    :
    IsConcentratedOn (fun u => P.proj (x.left u)) P.factorL S
      (5 * sigmaL_size / eps * (B * gamma + sigmaR_size * delta) *
        ((n : ℝ) / S.card)) := by
  by_contra h_not_conc
  exact concentration_core_claim_37 P sigmaL_size sigmaR_size B gamma delta bp x S T hε hd
      h_full_sat h_robust hS h_left_range h_cut_close h_gamma_le h_sigmaR_le
      hsigmaL_ne h_C_pos_hyp h_delta_nonneg h_gamma_nonneg h_not_conc

end QAEL
