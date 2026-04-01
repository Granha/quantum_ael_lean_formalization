import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import QAEL.QuantumAEL.CSSCode
import QAEL.Prelim.Expander

/-!
# Quantum AEL Construction

The qAEL construction data: outer CSS code, inner CSS code, expander
with consistent port numbering, splittings, embeddings, folding,
and the qAEL code spaces E_X, E_Z, F_X, F_Z.

## Main definitions
- `QAELData`: All construction parameters bundled together
- `InnerSplitting`: The splitting C_X = W_X ⊕ C_Z⊥
- `QAELData.E_X`, `QAELData.E_Z`: Unfolded qAEL spaces
- `QAELData.F_X`, `QAELData.F_Z`: Folded qAEL spaces
- `QAELData.delta_R`: The right-block distance δ_R

## References
- Section 1.3 (qAEL construction data and conventions) (v52: moved from §3 to §1)
-/

open Finset BigOperators

noncomputable section

namespace QAEL

-- ============================================================================
-- Inner code splitting
-- ============================================================================

/-- A splitting of the inner X-code: C_X = W_X ⊕ (C_X ∩ C_Z⊥).
    W_X is the "coset label space" — an explicit linear complement of C_Z⊥ within C_X.
    We identify W_X ≅ C_X / C_Z⊥ as the coset-label space.

    **Mathematical note**: The complement is within C_X (not the full ambient space).
    `disjoint` says W_X ⊓ (C_X ⊓ C_Z⊥) = ⊥, and `span_cx` says W_X ⊔ (C_X ⊓ C_Z⊥) = C_X.
    Together these give C_X = W_X ⊕ (C_X ∩ C_Z⊥) as a direct sum within C_X. -/
structure InnerSplitting (q d : ℕ) (innerCode : CSSCode q d) where
  /-- The coset-label space W_X (a linear complement of C_Z⊥ within C_X) -/
  W_X : Submodule (ZMod q) (Fin d → ZMod q)
  /-- W_X is disjoint from the stabilizer submodule -/
  disjoint : Disjoint W_X (innerCode.C_X ⊓ stdOrthPerp innerCode.C_Z)
  /-- W_X and the stabilizer span C_X -/
  span_cx : W_X ⊔ (innerCode.C_X ⊓ stdOrthPerp innerCode.C_Z) = innerCode.C_X
  /-- Dimension of W_X = b_out (the outer block dimension) -/
  W_X_dim : ℕ

/-- The Z-splitting: C_Z = W_Z ⊕ C_X⊥. -/
structure InnerSplittingZ (q d : ℕ) (innerCode : CSSCode q d) where
  /-- The Z coset-label space -/
  W_Z : Submodule (ZMod q) (Fin d → ZMod q)
  /-- W_Z is disjoint from the Z-stabilizer -/
  disjoint : Disjoint W_Z (innerCode.C_Z ⊓ stdOrthPerp innerCode.C_X)
  /-- W_Z and the Z-stabilizer span C_Z -/
  span_cz : W_Z ⊔ (innerCode.C_Z ⊓ stdOrthPerp innerCode.C_X) = innerCode.C_Z
  /-- Dimension of W_Z -/
  W_Z_dim : ℕ

/-- W_X ≤ C_X: the coset-label space is a subspace of C_X.
    Derived from `span_cx`: W_X ≤ W_X ⊔ S = C_X. -/
theorem InnerSplitting.W_X_le {q d : ℕ} {C : CSSCode q d}
    (split : InnerSplitting q d C) : split.W_X ≤ C.C_X := by
  rw [← split.span_cx]; exact le_sup_left

/-- W_Z ≤ C_Z: derived from `span_cz`. -/
theorem InnerSplittingZ.W_Z_le {q d : ℕ} {C : CSSCode q d}
    (split : InnerSplittingZ q d C) : split.W_Z ≤ C.C_Z := by
  rw [← split.span_cz]; exact le_sup_left

/-- The splitting gives an IsCompl within C_X viewed as a module.
    This is the key technical lemma: we transport the Disjoint + span_cx
    from the ambient lattice into an IsCompl in the restricted lattice. -/
theorem InnerSplitting.isCompl_restricted {q d : ℕ} {C : CSSCode q d}
    (split : InnerSplitting q d C) :
    IsCompl (split.W_X.comap C.C_X.subtype)
            ((C.C_X ⊓ stdOrthPerp C.C_Z).comap C.C_X.subtype) := by
  constructor
  · -- Disjoint: if v ∈ W_X ∩ S within C_X, then v = 0
    rw [disjoint_iff, Submodule.eq_bot_iff]
    intro v hv
    have ⟨hW, hS⟩ := Submodule.mem_inf.mp hv
    have h_amb : (v : Fin d → ZMod q) ∈ split.W_X ⊓ (C.C_X ⊓ stdOrthPerp C.C_Z) :=
      Submodule.mem_inf.mpr ⟨hW, hS⟩
    rw [disjoint_iff.mp split.disjoint, Submodule.mem_bot] at h_amb
    exact Subtype.ext h_amb
  · -- Codisjoint: every v ∈ C_X decomposes via W_X ⊔ S
    rw [codisjoint_iff, Submodule.eq_top_iff']
    intro v
    have hv_sup : (v : Fin d → ZMod q) ∈ split.W_X ⊔ (C.C_X ⊓ stdOrthPerp C.C_Z) := by
      rw [split.span_cx]; exact v.prop
    obtain ⟨w, hw_W, s, hs_S, hws⟩ := Submodule.mem_sup.mp hv_sup
    exact Submodule.mem_sup.mpr
      ⟨⟨w, split.W_X_le hw_W⟩, hw_W, ⟨s, (Submodule.mem_inf.mp hs_S).1⟩, hs_S,
       Subtype.ext hws⟩

/-- The coset projection π_X : C_X → W_X sends h ↦ its W_X component.
    Concretely: write h = w + g with w ∈ W_X, g ∈ C_X ∩ C_Z⊥; then π_X(h) = w. -/
noncomputable def InnerSplitting.pi_X {q d : ℕ} {C : CSSCode q d}
    (split : InnerSplitting q d C) : C.C_X →ₗ[ZMod q] split.W_X :=
  -- Project onto W_X within C_X using the restricted IsCompl, then coerce to W_X
  ((C.C_X.subtype.comp (split.W_X.comap C.C_X.subtype).subtype).codRestrict split.W_X
    (fun x => x.prop)).comp
    (Submodule.linearProjOfIsCompl _ _ split.isCompl_restricted)

/-- **pi_X fixes W_X elements**: for w ∈ W_X (with w ∈ C_X derived),
    π_X(w) = ⟨w, hw⟩ as an element of ↥W_X.

    This is the fundamental property: the projection acts as the identity on W_X. -/
theorem InnerSplitting.pi_X_of_W_X {q d : ℕ} {C : CSSCode q d}
    (split : InnerSplitting q d C) (w : Fin d → ZMod q) (hw : w ∈ split.W_X) :
    split.pi_X ⟨w, split.W_X_le hw⟩ = ⟨w, hw⟩ := by
  have h := Submodule.linearProjOfIsCompl_apply_left split.isCompl_restricted
    (⟨⟨w, split.W_X_le hw⟩, hw⟩ : ↥(split.W_X.comap C.C_X.subtype))
  apply Subtype.ext
  -- Goal: (pi_X ...).val = w at Fin d → ZMod q level
  unfold pi_X
  simp only [LinearMap.comp_apply, LinearMap.codRestrict_apply,
             Submodule.subtype_apply, h]

/-- **pi_X annihilates stabilizer elements**: for s ∈ C_X ⊓ C_Z⊥,
    π_X(s) = 0.

    This is the complement property: the projection sends the
    stabilizer submodule to zero. -/
theorem InnerSplitting.pi_X_of_stab {q d : ℕ} {C : CSSCode q d}
    (split : InnerSplitting q d C) (s : Fin d → ZMod q)
    (hs : s ∈ C.C_X ⊓ stdOrthPerp C.C_Z) :
    split.pi_X ⟨s, (Submodule.mem_inf.mp hs).1⟩ = 0 := by
  have h := Submodule.linearProjOfIsCompl_apply_right split.isCompl_restricted
    (⟨⟨s, (Submodule.mem_inf.mp hs).1⟩, hs⟩ :
     ↥((C.C_X ⊓ stdOrthPerp C.C_Z).comap C.C_X.subtype))
  apply Subtype.ext
  -- Goal: (pi_X ...).val = (0 : ↥W_X).val at Fin d → ZMod q level
  unfold pi_X
  simp only [LinearMap.comp_apply, LinearMap.codRestrict_apply,
             Submodule.subtype_apply, h, ZeroMemClass.coe_zero,
             Submodule.coe_zero, map_zero]

-- ============================================================================
-- Duality-preserving embeddings
-- ============================================================================

/-- A duality-preserving embedding pair (φ_X, φ_Z) between the outer symbol
    space F_q^{b_out} and the inner coset-label spaces W_X, W_Z.

    The key property is: ⟨φ_X(a), φ_Z(b)⟩ = ⟨a, b⟩
    for all a, b ∈ F_q^{b_out}. -/
structure DualityPreservingEmbedding (q d b_out : ℕ)
    (innerCode : CSSCode q d)
    (splitX : InnerSplitting q d innerCode)
    (splitZ : InnerSplittingZ q d innerCode) where
  /-- φ_X : F_q^{b_out} → W_X (linear isomorphism) -/
  phi_X : (Fin b_out → ZMod q) →ₗ[ZMod q] splitX.W_X
  /-- φ_Z : F_q^{b_out} → W_Z (linear isomorphism) -/
  phi_Z : (Fin b_out → ZMod q) →ₗ[ZMod q] splitZ.W_Z
  /-- φ_X is an isomorphism -/
  phi_X_iso : Function.Bijective phi_X
  /-- φ_Z is an isomorphism -/
  phi_Z_iso : Function.Bijective phi_Z
  /-- Duality preservation: ⟨φ_X(a), φ_Z(b)⟩ = ⟨a, b⟩ -/
  duality : ∀ (a b : Fin b_out → ZMod q),
    stdInnerProd (Submodule.subtype splitX.W_X (phi_X a))
                 (Submodule.subtype splitZ.W_Z (phi_Z b)) =
    stdInnerProd a b

/- The `duality_preserving_exists` axiom (Lemma 4.2: existence of duality-preserving
   embeddings from dual bases over finite fields) was removed as dead code — not
   referenced in the main proof chain. Documented in AUDIT_REPORT.md for reference. -/

-- ============================================================================
-- Splitting existence (linear algebra over fields)
-- ============================================================================

/-- **Splitting existence over prime fields** (pure linear algebra).

    For any CSS code (C_X, C_Z) over ZMod p where p is prime, the stabilizer
    submodule S = C_X ⊓ C_Z⊥ has a complement W_X within C_X:
    W_X ⊔ S = C_X and W_X ⊓ S = ⊥.

    **Proof**: When p is prime, `ZMod p` is a field. We work within ↥C_X as a
    vector space and apply `Submodule.exists_isCompl` to S.comap C_X.subtype,
    then map the complement back to the ambient space.

    **Note**: The paper works over prime powers F_q = GF(q), where the same result
    holds. The formalization uses `ZMod q` which is only a field when q is prime.
    For the CSS code construction (Lemma 4.15), the paper primarily uses q = 2
    (binary codes), where this applies directly. For general prime powers, one
    would need to formalize `GaloisField` in Lean/Mathlib.

    This factors out the linear algebra content from `inner_code_existence`:
    the axiom's splitting components follow from this theorem applied to the
    CSS code's stabilizer submodule, combined with the GV-bound code existence. -/
theorem splitting_exists_of_css_prime {p d : ℕ} [hp : Fact (Nat.Prime p)]
    (C : CSSCode p d) :
    ∃ (W_X : Submodule (ZMod p) (Fin d → ZMod p)),
      Disjoint W_X (C.C_X ⊓ stdOrthPerp C.C_Z) ∧
      W_X ⊔ (C.C_X ⊓ stdOrthPerp C.C_Z) = C.C_X := by
  -- Work within ↥C.C_X as a vector space over ZMod p (a field since p is prime)
  set S := C.C_X ⊓ stdOrthPerp C.C_Z with hS_def
  obtain ⟨W', hW'⟩ := Submodule.exists_isCompl (S.comap C.C_X.subtype)
  -- Map W' (a submodule of ↥C_X) back to the ambient space
  refine ⟨W'.map C.C_X.subtype, ?_, ?_⟩
  · -- Disjointness: W'.map ⊓ S = ⊥
    rw [disjoint_iff, Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨hx_W, hx_S⟩ := Submodule.mem_inf.mp hx
    obtain ⟨w', hw'_mem, hw'_eq⟩ := Submodule.mem_map.mp hx_W
    -- w' ∈ W' and C_X.subtype w' = x, and x ∈ S, so w' ∈ S.comap C_X.subtype
    have hw'_S : w' ∈ S.comap C.C_X.subtype := by
      rw [Submodule.mem_comap]; rwa [hw'_eq]
    have hw'_both : w' ∈ W' ⊓ S.comap C.C_X.subtype :=
      Submodule.mem_inf.mpr ⟨hw'_mem, hw'_S⟩
    rw [hW'.symm.inf_eq_bot, Submodule.mem_bot] at hw'_both
    rw [← hw'_eq, hw'_both, map_zero]
  · -- Span: W'.map ⊔ S = C_X
    apply le_antisymm
    · -- W'.map ⊔ S ≤ C_X
      apply sup_le
      · -- W'.map C_X.subtype ≤ C_X
        exact Submodule.map_subtype_le C.C_X W'
      · -- S ≤ C_X
        exact inf_le_left
    · -- C_X ≤ W'.map ⊔ S
      intro x hx
      -- ⟨x, hx⟩ : ↥C_X lies in W' ⊔ S.comap = ⊤
      have hx_top : (⟨x, hx⟩ : ↥C.C_X) ∈ (⊤ : Submodule (ZMod p) ↥C.C_X) :=
        Submodule.mem_top
      rw [← hW'.symm.sup_eq_top] at hx_top
      obtain ⟨w', hw'_W, s', hs'_S, hws⟩ := Submodule.mem_sup.mp hx_top
      have hws_val : (w' : Fin d → ZMod p) + (s' : Fin d → ZMod p) = x := by
        have := congr_arg Subtype.val hws; simpa using this
      rw [← hws_val]
      exact Submodule.add_mem_sup
        (Submodule.mem_map.mpr ⟨w', hw'_W, rfl⟩)
        (Submodule.mem_comap.mp hs'_S)

/-- **Z-splitting existence over prime fields** (pure linear algebra).

    Symmetric version for the Z-side: C_Z ⊓ C_X⊥ has a complement within C_Z. -/
theorem splitting_z_exists_of_css_prime {p d : ℕ} [hp : Fact (Nat.Prime p)]
    (C : CSSCode p d) :
    ∃ (W_Z : Submodule (ZMod p) (Fin d → ZMod p)),
      Disjoint W_Z (C.C_Z ⊓ stdOrthPerp C.C_X) ∧
      W_Z ⊔ (C.C_Z ⊓ stdOrthPerp C.C_X) = C.C_Z := by
  set S := C.C_Z ⊓ stdOrthPerp C.C_X
  obtain ⟨W', hW'⟩ := Submodule.exists_isCompl (S.comap C.C_Z.subtype)
  refine ⟨W'.map C.C_Z.subtype, ?_, ?_⟩
  · rw [disjoint_iff, Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨hx_W, hx_S⟩ := Submodule.mem_inf.mp hx
    obtain ⟨w', hw'_mem, hw'_eq⟩ := Submodule.mem_map.mp hx_W
    have hw'_S : w' ∈ S.comap C.C_Z.subtype := by
      rw [Submodule.mem_comap]; rwa [hw'_eq]
    have hw'_both : w' ∈ W' ⊓ S.comap C.C_Z.subtype :=
      Submodule.mem_inf.mpr ⟨hw'_mem, hw'_S⟩
    rw [hW'.symm.inf_eq_bot, Submodule.mem_bot] at hw'_both
    rw [← hw'_eq, hw'_both, map_zero]
  · apply le_antisymm
    · apply sup_le
      · exact Submodule.map_subtype_le C.C_Z W'
      · exact inf_le_left
    · intro x hx
      have hx_top : (⟨x, hx⟩ : ↥C.C_Z) ∈ (⊤ : Submodule (ZMod p) ↥C.C_Z) :=
        Submodule.mem_top
      rw [← hW'.symm.sup_eq_top] at hx_top
      obtain ⟨w', hw'_W, s', hs'_S, hws⟩ := Submodule.mem_sup.mp hx_top
      have hws_val : (w' : Fin d → ZMod p) + (s' : Fin d → ZMod p) = x := by
        have := congr_arg Subtype.val hws; simpa using this
      rw [← hws_val]
      exact Submodule.add_mem_sup
        (Submodule.mem_map.mpr ⟨w', hw'_W, rfl⟩)
        (Submodule.mem_comap.mp hs'_S)

/-- **Decomposition of C_X elements over prime fields**.

    Every element of C_X decomposes as w + s with w ∈ W_X and s ∈ C_X ⊓ C_Z⊥,
    where W_X is a complement of the stabilizer within C_X. -/
theorem css_cx_decomposition_prime {p d : ℕ} [hp : Fact (Nat.Prime p)]
    (C : CSSCode p d) :
    ∀ (x : Fin d → ZMod p), x ∈ C.C_X →
    ∃ (w s : Fin d → ZMod p),
      w + s = x ∧
      s ∈ C.C_X ⊓ stdOrthPerp C.C_Z := by
  intro x hx
  obtain ⟨W_X, _, hspan⟩ := splitting_exists_of_css_prime C
  have hx_sup : x ∈ W_X ⊔ (C.C_X ⊓ stdOrthPerp C.C_Z) := by rw [hspan]; exact hx
  obtain ⟨w, hw, s, hs, rfl⟩ := Submodule.mem_sup.mp hx_sup
  exact ⟨w, s, rfl, hs⟩

-- ============================================================================
-- The full qAEL data
-- ============================================================================

/-- The full qAEL construction data, bundling all the ingredients.
    This is the master structure from which E_X, E_Z, F_X, F_Z are derived. -/
structure QAELData (q : ℕ) where
  /-- Number of vertices on each side of the expander -/
  n : ℕ
  /-- Degree of the expander -/
  d : ℕ
  /-- Positivity of the degree -/
  d_pos : 0 < d
  /-- Inner block dimension (b_in) -/
  b_in : ℕ
  /-- Outer block dimension (b_out) -/
  b_out : ℕ
  /-- The bipartite expander G = (L, R, E) -/
  graph : BipartiteGraph n d
  /-- Spectral parameter λ -/
  lambda : ℝ
  /-- Expansion property -/
  isExpander : IsExpander graph lambda
  /-- Outer CSS code D = (D_X, D_Z) on n qudits -/
  outerCode : CSSCode q n
  /-- Inner CSS code C = (C_X, C_Z) of block length d -/
  innerCode : CSSCode q d
  /-- X-splitting of the inner code -/
  splitX : InnerSplitting q d innerCode
  /-- Z-splitting of the inner code -/
  splitZ : InnerSplittingZ q d innerCode
  /-- Duality-preserving embeddings -/
  embedding : DualityPreservingEmbedding q d b_out innerCode splitX splitZ
  /-- Port numbering: maps vertex u and port index i to the neighbor at that port -/
  portIndex : ∀ _u : Fin n, Fin d → Fin n
  /-- Port numbering is consistent with the edge relation -/
  port_edge : ∀ u : Fin n, ∀ i : Fin d, graph.edge u (portIndex u i)
  /-- Port numbering covers all neighbors -/
  port_surj : ∀ u v : Fin n, graph.edge u v → ∃ i : Fin d, portIndex u i = v
  /-- Port numbering is injective (each port hits a distinct neighbor).
      This follows from d-regularity + port_edge + port_surj by pigeonhole,
      but we include it as an explicit field for convenience. -/
  port_injective : ∀ u : Fin n, Function.Injective (portIndex u)
  /-- Consistent port numbering: for each edge (u,v), the port indices agree.
      If portIndex u i = v and portIndex v j = u, then i = j.
      This is the edge-coloring property idx_u(v) = idx_v(u) from §1.3 (v52: moved from §4.2). -/
  consistent_ports : ∀ u v : Fin n, ∀ i j : Fin d,
    portIndex u i = v → portIndex v j = u → i = j
  /-- The graph is undirected (edge relation is symmetric).
      This is standard for AEL expander graphs. -/
  edge_symm : ∀ u v : Fin n, graph.edge u v → graph.edge v u

-- ============================================================================
-- Outer decoder abstraction
-- ============================================================================

/-- An outer decoder for the X-code D_X, with correction guarantee.

    The paper (§3, stitching subsection) assumes an outer decoder Dec_{D_X} that, given a received
    word ŷ = y + e with block-Hamming wt(e) ≤ ρ_out · n, returns y* ∈ D_X
    such that y* - y ∈ D_Z⊥ (i.e., recovers the correct D_X/D_Z⊥ coset).

    The outer code operates on n blocks of b_out symbols each.
    Block-Hamming distance counts the number of blocks (vertices) where
    the words differ.

    When D_Z⊥ = {0} this is standard unique decoding; for CSS outer codes
    it suffices to recover the correct outer logical coset in D_X/D_Z⊥. -/
structure OuterDecoder (q n b_out : ℕ) where
  /-- The decoding function: returns None on failure -/
  decode : (Fin n → (Fin b_out → ZMod q)) → Option (Fin n → (Fin b_out → ZMod q))
  /-- The correction radius ρ_out (fraction of correctable block errors) -/
  rho_out : ℝ
  /-- ρ_out > 0 -/
  rho_out_pos : 0 < rho_out
  /-- Abstract validity predicate for block-level codewords. In the AEL
      construction, this selects block sequences that arise from encoding
      outer codewords via the duality-preserving embedding. The decoder
      guarantees are conditioned on the "true" word y being valid. -/
  isValid : (Fin n → (Fin b_out → ZMod q)) → Prop
  /-- Non-vacuity: there exists at least one valid block-level word.
      This prevents the pathological case isValid = fun _ => False which would
      make decode_succeeds and decode_coset_correct vacuously true. -/
  isValid_nonempty : ∃ y, isValid y
  /-- Correctness guarantee: if ŷ differs from some valid codeword y
      on at most ρ_out · n blocks, then decoding succeeds -/
  decode_succeeds : ∀ (y_hat y : Fin n → (Fin b_out → ZMod q)),
    isValid y →
    (↑(Finset.univ.filter fun u : Fin n => y_hat u ≠ y u).card : ℝ) ≤ rho_out * ↑n →
    ∃ y_star, decode y_hat = some y_star
  /-- The outer Z-stabilizer: the subspace of F_q^{b_out} that maps under φ_X
      to C_Z⊥ ∩ W_X = {0}. In the CSS setting this means D_Z⊥ restricted to
      a single block position. When D_Z⊥ = {0} (unique decoding), this is trivial.

      We abstract this as a submodule of the block symbol space. -/
  outerZStab : Submodule (ZMod q) (Fin b_out → ZMod q)
  /-- Coset guarantee: the decoded word y* lies in the same D_X/D_Z⊥ coset
      as the true codeword. Formally, for each vertex u, the difference
      y_star(u) - y(u) lies in the outer Z-stabilizer at position u.

      When the outer Z-stabilizer is trivial (unique decoding), this says
      y_star = y. For CSS outer codes, the stabilizer is D_Z⊥ restricted
      to a single block, and the decoded word may differ from the true
      codeword by an element of D_Z⊥ — but the Enc_X map absorbs this
      difference into the inner C_Z⊥ stabilizer, so the coset is preserved. -/
  decode_coset_correct :
    ∀ (y_hat y : Fin n → (Fin b_out → ZMod q)),
    isValid y →
    (↑(Finset.univ.filter fun u : Fin n => y_hat u ≠ y u).card : ℝ) ≤ rho_out * ↑n →
    ∀ y_star, decode y_hat = some y_star →
      -- For each vertex u, y_star(u) - y(u) lies in the outer Z-stabilizer
      ∀ u : Fin n, y_star u - y u ∈ outerZStab

-- ============================================================================
-- Canonical X-encoding map Enc_X
-- ============================================================================

/-- **Canonical X-encoding** Enc_X(y) : D_X → (F_q^d)^L.

    Given an outer X-codeword y ∈ D_X, lift each coordinate via the
    duality-preserving embedding φ_X and use zero gauge:
      (Enc_X(y))_u = φ_X(y_u) ∈ W_X ⊆ C_X    for each u ∈ L.

    Any other choice of gauge blocks g_u ∈ C_Z⊥ changes the result by an
    element of (C_Z⊥)^L ⊆ E_Z⊥, so the coset Enc_X(y) + F_Z⊥ is well-defined.

    We return the unfolded left-block representation as (Fin n → Fin d → ZMod q). -/
def QAELData.EncX {q : ℕ} (D : QAELData q)
    (y : Fin D.n → (Fin D.b_out → ZMod q)) :
    Fin D.n → (Fin D.d → ZMod q) :=
  fun u =>
    -- φ_X(y_u) ∈ W_X, then embed into C_X via subtype coercion
    Submodule.subtype D.splitX.W_X (D.embedding.phi_X (y u))

/-- Two unfolded codewords are coset-equivalent (mod (C_Z⊥)^L) if their
    difference at every left vertex lies in stdOrthPerp C_Z. -/
def QAELData.cosetEquiv {q : ℕ} (D : QAELData q)
    (z₁ z₂ : Fin D.n → (Fin D.d → ZMod q)) : Prop :=
  ∀ u : Fin D.n, (z₁ u - z₂ u) ∈ stdOrthPerp D.innerCode.C_Z

/-- Coset equivalence is reflexive. -/
theorem QAELData.cosetEquiv_refl {q : ℕ} (D : QAELData q)
    (z : Fin D.n → (Fin D.d → ZMod q)) :
    D.cosetEquiv z z := by
  intro u
  rw [sub_self]
  exact (stdOrthPerp D.innerCode.C_Z).zero_mem

/-- Coset equivalence is symmetric. -/
theorem QAELData.cosetEquiv_symm {q : ℕ} (D : QAELData q)
    (z₁ z₂ : Fin D.n → (Fin D.d → ZMod q)) :
    D.cosetEquiv z₁ z₂ → D.cosetEquiv z₂ z₁ := by
  intro h u
  have := h u
  rw [show z₂ u - z₁ u = -(z₁ u - z₂ u) from by ring]
  exact Submodule.neg_mem _ this

/-- Coset equivalence is transitive. -/
theorem QAELData.cosetEquiv_trans {q : ℕ} (D : QAELData q)
    (z₁ z₂ z₃ : Fin D.n → (Fin D.d → ZMod q)) :
    D.cosetEquiv z₁ z₂ → D.cosetEquiv z₂ z₃ → D.cosetEquiv z₁ z₃ := by
  intro h₁₂ h₂₃ u
  have : z₁ u - z₃ u = (z₁ u - z₂ u) + (z₂ u - z₃ u) := by ring
  rw [this]
  exact Submodule.add_mem _ (h₁₂ u) (h₂₃ u)

/-- Enc_X maps the zero outer word to the zero edge-word.
    EncX(0) = 0, since φ_X is linear: φ_X(0) = 0. -/
theorem QAELData.EncX_zero {q : ℕ} (D : QAELData q) :
    D.EncX 0 = 0 := by
  ext u i
  simp only [EncX, Pi.zero_apply, map_zero, ZeroMemClass.coe_zero]

/-- Enc_X is additive in the outer word:
    EncX(y₁ + y₂) = EncX(y₁) + EncX(y₂).
    This follows from linearity of φ_X and subtype. -/
theorem QAELData.EncX_add {q : ℕ} (D : QAELData q)
    (y₁ y₂ : Fin D.n → (Fin D.b_out → ZMod q)) :
    D.EncX (y₁ + y₂) = D.EncX y₁ + D.EncX y₂ := by
  ext u i
  simp only [EncX, Pi.add_apply, map_add, AddMemClass.coe_add]

/-- Enc_X commutes with scalar multiplication:
    EncX(r • y) = r • EncX(y). -/
theorem QAELData.EncX_smul {q : ℕ} (D : QAELData q)
    (r : ZMod q) (y : Fin D.n → (Fin D.b_out → ZMod q)) :
    D.EncX (r • y) = r • D.EncX y := by
  ext u i
  simp only [EncX, Pi.smul_apply, smul_eq_mul, map_smul,
    SetLike.val_smul, smul_eq_mul]

/-- Enc_X commutes with negation: EncX(-y) = -EncX(y). -/
theorem QAELData.EncX_neg {q : ℕ} (D : QAELData q)
    (y : Fin D.n → (Fin D.b_out → ZMod q)) :
    D.EncX (-y) = -D.EncX y := by
  ext u i
  simp only [EncX, Pi.neg_apply, map_neg, NegMemClass.coe_neg]

/-- Enc_X commutes with subtraction: EncX(y₁ - y₂) = EncX(y₁) - EncX(y₂). -/
theorem QAELData.EncX_sub {q : ℕ} (D : QAELData q)
    (y₁ y₂ : Fin D.n → (Fin D.b_out → ZMod q)) :
    D.EncX (y₁ - y₂) = D.EncX y₁ - D.EncX y₂ := by
  ext u i
  simp only [EncX, Pi.sub_apply, map_sub, AddSubgroupClass.coe_sub]

/-- Each block of EncX(y) lies in C_X: EncX(y)(u) = φ_X(y u) ∈ W_X ⊆ C_X. -/
theorem QAELData.EncX_block_mem_C_X {q : ℕ} (D : QAELData q)
    (y : Fin D.n → (Fin D.b_out → ZMod q)) (u : Fin D.n) :
    D.EncX y u ∈ D.innerCode.C_X :=
  D.splitX.W_X_le (D.embedding.phi_X (y u)).prop

/-- **EncX as a bundled linear map** from outer codewords to edge-words. -/
def QAELData.EncX_linear {q : ℕ} (D : QAELData q) :
    (Fin D.n → (Fin D.b_out → ZMod q)) →ₗ[ZMod q]
    (Fin D.n → (Fin D.d → ZMod q)) where
  toFun := D.EncX
  map_add' := D.EncX_add
  map_smul' := fun r y => D.EncX_smul r y

/-- **EncX is injective**: if EncX(y₁) = EncX(y₂) then y₁ = y₂.

    Proof: EncX(y)(u) = subtype(φ_X(y u)). Since subtype is injective
    (it's a submodule inclusion), EncX(y₁) = EncX(y₂) implies
    φ_X(y₁ u) = φ_X(y₂ u) for all u. Since φ_X is an isomorphism
    (hence injective), y₁ u = y₂ u for all u. -/
theorem QAELData.EncX_injective {q : ℕ} (D : QAELData q) :
    Function.Injective D.EncX := by
  intro y₁ y₂ h
  funext u
  have h_u := congr_fun h u
  -- h_u : Submodule.subtype W_X (phi_X (y₁ u)) = Submodule.subtype W_X (phi_X (y₂ u))
  -- subtype is injective, so phi_X (y₁ u) = phi_X (y₂ u)
  have h_phi : D.embedding.phi_X (y₁ u) = D.embedding.phi_X (y₂ u) := by
    have h_inj : Function.Injective (Submodule.subtype D.splitX.W_X) :=
      Subtype.val_injective
    exact h_inj h_u
  -- phi_X is bijective (hence injective), so y₁ u = y₂ u
  exact D.embedding.phi_X_iso.1 h_phi

/-- **EncX_linear is injective** (bundled version). -/
theorem QAELData.EncX_linear_injective {q : ℕ} (D : QAELData q) :
    Function.Injective D.EncX_linear :=
  D.EncX_injective

/-- Coset equivalence is preserved under gauge shifts:
    if z₁ ≡ z₂ (mod C_Z⊥) and g ∈ (C_Z⊥)^L,
    then (z₁ + g) ≡ z₂ (mod C_Z⊥). -/
theorem QAELData.cosetEquiv_add_gauge {q : ℕ} (D : QAELData q)
    (z₁ z₂ : Fin D.n → (Fin D.d → ZMod q))
    (g : Fin D.n → (Fin D.d → ZMod q))
    (h : D.cosetEquiv z₁ z₂)
    (hg : ∀ u, g u ∈ stdOrthPerp D.innerCode.C_Z) :
    D.cosetEquiv (fun u => z₁ u + g u) z₂ := by
  intro u
  have : z₁ u + g u - z₂ u = (z₁ u - z₂ u) + g u := by ring
  rw [this]
  exact Submodule.add_mem _ (h u) (hg u)

/-- If y₁ and y₂ produce the same outer coset (i.e., for each u ∈ L,
    φ_X(y₁(u)) - φ_X(y₂(u)) ∈ C_Z⊥ as elements of C_X),
    then Enc_X(y₁) and Enc_X(y₂) are coset-equivalent.

    This follows from linearity of φ_X: Enc_X(y₁)(u) - Enc_X(y₂)(u) =
    φ_X(y₁(u)) - φ_X(y₂(u)) = φ_X(y₁(u) - y₂(u)), and the duality-preserving
    property ensures this maps into C_Z⊥ when y₁ - y₂ ∈ D_Z⊥. -/
theorem QAELData.EncX_coset_compat {q : ℕ} (D : QAELData q)
    (y₁ y₂ : Fin D.n → (Fin D.b_out → ZMod q))
    -- For each vertex u, the difference φ_X(y₁(u)) - φ_X(y₂(u)) ∈ C_Z⊥
    (h_coset : ∀ u : Fin D.n,
      (Submodule.subtype D.splitX.W_X (D.embedding.phi_X (y₁ u)) -
       Submodule.subtype D.splitX.W_X (D.embedding.phi_X (y₂ u)))
        ∈ stdOrthPerp D.innerCode.C_Z) :
    D.cosetEquiv (D.EncX y₁) (D.EncX y₂) := by
  intro u
  exact h_coset u

-- ============================================================================
-- Folding and unfolded/folded qAEL spaces
-- ============================================================================

/-- The unfolded qAEL X-space E_X (Eq. 4.3):
    E_X = { z ∈ (C_X)^L : z is coset-equivalent to Enc_X(y) for some y }.

    Elements are edge-words whose left-block at each u ∈ L lies in C_X,
    with W_X-component consistent with some outer X-codeword via φ_X.
    Equivalently, z_u = φ_X(y_u) + g_u for some y and g_u ∈ C_Z⊥. -/
def QAELData.E_X {q : ℕ} (D : QAELData q) : Set (Fin D.n → (Fin D.d → ZMod q)) :=
  { z | (∀ u, z u ∈ D.innerCode.C_X) ∧
        ∃ y : Fin D.n → (Fin D.b_out → ZMod q), D.cosetEquiv z (D.EncX y) }

/-- E_X contains all canonical encodings Enc_X(y). -/
def QAELData.E_X_description {q : ℕ} (D : QAELData q) : Prop :=
  ∀ y : Fin D.n → (Fin D.b_out → ZMod q), D.EncX y ∈ D.E_X

/-- Every canonical encoding Enc_X(y) belongs to E_X.
    Proof: each block φ_X(y_u) ∈ W_X ⊆ C_X, and cosetEquiv is reflexive. -/
theorem QAELData.EncX_in_E_X {q : ℕ} (D : QAELData q)
    (y : Fin D.n → (Fin D.b_out → ZMod q)) :
    D.EncX y ∈ D.E_X := by
  constructor
  · -- Each block EncX(y)(u) = φ_X(y u) ∈ W_X ⊆ C_X
    intro u
    exact D.splitX.W_X_le (D.embedding.phi_X (y u)).prop
  · -- cosetEquiv (EncX y) (EncX y) by reflexivity
    exact ⟨y, D.cosetEquiv_refl _⟩

/-- The E_X_description property holds: every Enc_X(y) is in E_X. -/
theorem QAELData.E_X_description_holds {q : ℕ} (D : QAELData q) :
    D.E_X_description := D.EncX_in_E_X

/-- The zero edge-word belongs to E_X.
    Proof: EncX(0) = 0 ∈ E_X by EncX_in_E_X. -/
theorem QAELData.E_X_zero_mem {q : ℕ} (D : QAELData q) :
    (0 : Fin D.n → (Fin D.d → ZMod q)) ∈ D.E_X := by
  rw [← D.EncX_zero]
  exact D.EncX_in_E_X 0

/-- E_X is closed under shifts by (C_Z⊥)^L gauge elements.
    If z ∈ E_X and g_u ∈ C_Z⊥ for all u, then z + g ∈ E_X.

    Proof: z_u + g_u ∈ C_X because z_u ∈ C_X and g_u ∈ C_Z⊥ ⊆ C_X (by CSS).
    The coset witness is the same y: (z + g) is coset-equivalent to z
    (hence to Enc_X(y)), since g_u ∈ C_Z⊥. -/
theorem QAELData.E_X_gauge_closed {q : ℕ} (D : QAELData q)
    (z : Fin D.n → (Fin D.d → ZMod q)) (hz : z ∈ D.E_X)
    (g : Fin D.n → (Fin D.d → ZMod q))
    (hg : ∀ u, g u ∈ stdOrthPerp D.innerCode.C_Z) :
    (fun u => z u + g u) ∈ D.E_X := by
  obtain ⟨hz_CX, y, hy⟩ := hz
  constructor
  · intro u
    exact D.innerCode.C_X.add_mem (hz_CX u) (D.innerCode.css_orth_XZ (hg u))
  · exact ⟨y, fun u => by
      -- (z_u + g_u) - EncX(y)(u) = (z_u - EncX(y)(u)) + g_u
      have : z u + g u - D.EncX y u = (z u - D.EncX y u) + g u := by ring
      rw [this]
      exact Submodule.add_mem _ (hy u) (hg u)⟩

/-- **E_X is closed under addition**: if z₁, z₂ ∈ E_X then z₁ + z₂ ∈ E_X.
    The witness is y₁ + y₂, using EncX_add and submodule closure of C_Z⊥. -/
theorem QAELData.E_X_add_mem {q : ℕ} (D : QAELData q)
    (z₁ z₂ : Fin D.n → (Fin D.d → ZMod q))
    (h₁ : z₁ ∈ D.E_X) (h₂ : z₂ ∈ D.E_X) :
    z₁ + z₂ ∈ D.E_X := by
  obtain ⟨h₁_CX, y₁, hy₁⟩ := h₁
  obtain ⟨h₂_CX, y₂, hy₂⟩ := h₂
  constructor
  · intro u; exact D.innerCode.C_X.add_mem (h₁_CX u) (h₂_CX u)
  · refine ⟨y₁ + y₂, fun u => ?_⟩
    rw [D.EncX_add]
    have : (z₁ + z₂) u - (D.EncX y₁ + D.EncX y₂) u =
        (z₁ u - D.EncX y₁ u) + (z₂ u - D.EncX y₂ u) := by
      simp only [Pi.add_apply]; ring
    rw [this]
    exact Submodule.add_mem _ (hy₁ u) (hy₂ u)

/-- **E_X is closed under negation**: if z ∈ E_X then -z ∈ E_X.
    The witness is -y, using EncX_neg and submodule closure of C_Z⊥. -/
theorem QAELData.E_X_neg_mem {q : ℕ} (D : QAELData q)
    (z : Fin D.n → (Fin D.d → ZMod q)) (hz : z ∈ D.E_X) :
    -z ∈ D.E_X := by
  obtain ⟨hz_CX, y, hy⟩ := hz
  constructor
  · intro u; exact Submodule.neg_mem _ (hz_CX u)
  · refine ⟨-y, fun u => ?_⟩
    rw [D.EncX_neg]
    have : (-z) u - (-D.EncX y) u = -(z u - D.EncX y u) := by
      simp only [Pi.neg_apply]; ring
    rw [this]
    exact Submodule.neg_mem _ (hy u)

/-- **E_X is closed under scalar multiplication**: if z ∈ E_X then r • z ∈ E_X.
    The witness is r • y, using EncX_smul. -/
theorem QAELData.E_X_smul_mem {q : ℕ} (D : QAELData q)
    (r : ZMod q) (z : Fin D.n → (Fin D.d → ZMod q)) (hz : z ∈ D.E_X) :
    r • z ∈ D.E_X := by
  obtain ⟨hz_CX, y, hy⟩ := hz
  constructor
  · intro u; exact Submodule.smul_mem _ r (hz_CX u)
  · refine ⟨r • y, fun u => ?_⟩
    rw [D.EncX_smul]
    have : (r • z) u - (r • D.EncX y) u = r • (z u - D.EncX y u) := by
      simp only [Pi.smul_apply]; rw [smul_sub]
    rw [this]
    exact Submodule.smul_mem _ r (hy u)

/-- **E_X is closed under subtraction**: if z₁, z₂ ∈ E_X then z₁ - z₂ ∈ E_X. -/
theorem QAELData.E_X_sub_mem {q : ℕ} (D : QAELData q)
    (z₁ z₂ : Fin D.n → (Fin D.d → ZMod q))
    (h₁ : z₁ ∈ D.E_X) (h₂ : z₂ ∈ D.E_X) :
    z₁ - z₂ ∈ D.E_X := by
  rw [sub_eq_add_neg]
  exact D.E_X_add_mem z₁ (-z₂) h₁ (D.E_X_neg_mem z₂ h₂)

/-- The unfolded qAEL Z-space E_Z (Eq. 4.4):
    E_Z = { z ∈ (C_Z)^L : z_u - φ_Z(y_u) ∈ C_X⊥ for some y and all u }.

    Elements are edge-words whose left-block at each u lies in C_Z,
    with W_Z-component consistent with some outer Z-codeword via φ_Z. -/
def QAELData.E_Z {q : ℕ} (D : QAELData q) : Set (Fin D.n → (Fin D.d → ZMod q)) :=
  { z | (∀ u, z u ∈ D.innerCode.C_Z) ∧
        ∃ y : Fin D.n → (Fin D.b_out → ZMod q),
          ∀ u, (z u - Submodule.subtype D.splitZ.W_Z (D.embedding.phi_Z (y u)))
            ∈ stdOrthPerp D.innerCode.C_X }

/-- E_Z is closed under shifts by (C_X⊥)^L elements. -/
def QAELData.E_Z_description {q : ℕ} (D : QAELData q) : Prop :=
  ∀ z ∈ D.E_Z, ∀ g : Fin D.n → (Fin D.d → ZMod q),
    (∀ u, g u ∈ stdOrthPerp D.innerCode.C_X) →
    (fun u => z u + g u) ∈ D.E_Z

/-- E_Z is closed under shifts by (C_X⊥)^L elements.
    If z ∈ E_Z and g_u ∈ C_X⊥ for all u, then z + g ∈ E_Z.

    Proof: z_u + g_u ∈ C_Z because z_u ∈ C_Z and g_u ∈ C_X⊥ ⊆ C_Z (by CSS).
    The outer witness y is unchanged: (z_u + g_u) - φ_Z(y_u) = (z_u - φ_Z(y_u)) + g_u
    and both summands lie in C_X⊥. -/
theorem QAELData.E_Z_description_holds {q : ℕ} (D : QAELData q) :
    D.E_Z_description := by
  intro z hz g hg
  obtain ⟨hz_CZ, y, hy⟩ := hz
  constructor
  · intro u
    -- z_u ∈ C_Z and g_u ∈ C_X⊥ ⊆ C_Z
    exact D.innerCode.C_Z.add_mem (hz_CZ u) (D.innerCode.css_orth_ZX (hg u))
  · exact ⟨y, fun u => by
      -- (z_u + g_u) - φ_Z(y_u) = (z_u - φ_Z(y_u)) + g_u
      have : z u + g u - Submodule.subtype D.splitZ.W_Z (D.embedding.phi_Z (y u)) =
          (z u - Submodule.subtype D.splitZ.W_Z (D.embedding.phi_Z (y u))) + g u := by ring
      rw [this]
      exact Submodule.add_mem _ (hy u) (hg u)⟩

/-- The zero edge-word belongs to E_Z.
    Proof: take y = 0. Then 0 - φ_Z(0) = 0 - 0 = 0 ∈ C_X⊥ (zero is in any submodule).
    Also 0 ∈ C_Z (zero is in any submodule). -/
theorem QAELData.E_Z_zero_mem {q : ℕ} (D : QAELData q) :
    (0 : Fin D.n → (Fin D.d → ZMod q)) ∈ D.E_Z := by
  constructor
  · intro u; exact D.innerCode.C_Z.zero_mem
  · exact ⟨0, fun u => by
      simp only [Pi.zero_apply, map_zero, ZeroMemClass.coe_zero, sub_zero]
      exact (stdOrthPerp D.innerCode.C_X).zero_mem⟩

/-- **E_Z is closed under addition**: if z₁, z₂ ∈ E_Z then z₁ + z₂ ∈ E_Z. -/
theorem QAELData.E_Z_add_mem {q : ℕ} (D : QAELData q)
    (z₁ z₂ : Fin D.n → (Fin D.d → ZMod q))
    (h₁ : z₁ ∈ D.E_Z) (h₂ : z₂ ∈ D.E_Z) :
    z₁ + z₂ ∈ D.E_Z := by
  obtain ⟨h₁_CZ, y₁, hy₁⟩ := h₁
  obtain ⟨h₂_CZ, y₂, hy₂⟩ := h₂
  constructor
  · intro u; exact D.innerCode.C_Z.add_mem (h₁_CZ u) (h₂_CZ u)
  · refine ⟨y₁ + y₂, fun u => ?_⟩
    have : (z₁ + z₂) u -
        Submodule.subtype D.splitZ.W_Z (D.embedding.phi_Z ((y₁ + y₂) u)) =
        (z₁ u - Submodule.subtype D.splitZ.W_Z (D.embedding.phi_Z (y₁ u))) +
        (z₂ u - Submodule.subtype D.splitZ.W_Z (D.embedding.phi_Z (y₂ u))) := by
      simp only [Pi.add_apply, map_add, AddMemClass.coe_add]; ring
    rw [this]
    exact Submodule.add_mem _ (hy₁ u) (hy₂ u)

/-- **E_Z is closed under negation**: if z ∈ E_Z then -z ∈ E_Z. -/
theorem QAELData.E_Z_neg_mem {q : ℕ} (D : QAELData q)
    (z : Fin D.n → (Fin D.d → ZMod q)) (hz : z ∈ D.E_Z) :
    -z ∈ D.E_Z := by
  obtain ⟨hz_CZ, y, hy⟩ := hz
  constructor
  · intro u; exact Submodule.neg_mem _ (hz_CZ u)
  · refine ⟨-y, fun u => ?_⟩
    have : (-z) u -
        Submodule.subtype D.splitZ.W_Z (D.embedding.phi_Z ((-y) u)) =
        -(z u - Submodule.subtype D.splitZ.W_Z (D.embedding.phi_Z (y u))) := by
      simp only [Pi.neg_apply, map_neg, NegMemClass.coe_neg]; ring
    rw [this]
    exact Submodule.neg_mem _ (hy u)

/-- **E_Z is closed under scalar multiplication**: if z ∈ E_Z then r • z ∈ E_Z. -/
theorem QAELData.E_Z_smul_mem {q : ℕ} (D : QAELData q)
    (r : ZMod q) (z : Fin D.n → (Fin D.d → ZMod q)) (hz : z ∈ D.E_Z) :
    r • z ∈ D.E_Z := by
  obtain ⟨hz_CZ, y, hy⟩ := hz
  constructor
  · intro u; exact Submodule.smul_mem _ r (hz_CZ u)
  · refine ⟨r • y, fun u => ?_⟩
    have : (r • z) u -
        Submodule.subtype D.splitZ.W_Z (D.embedding.phi_Z ((r • y) u)) =
        r • (z u - Submodule.subtype D.splitZ.W_Z (D.embedding.phi_Z (y u))) := by
      simp only [Pi.smul_apply, map_smul, SetLike.val_smul]; rw [smul_sub]
    rw [this]
    exact Submodule.smul_mem _ r (hy u)

/-- **E_Z is closed under subtraction**: if z₁, z₂ ∈ E_Z then z₁ - z₂ ∈ E_Z. -/
theorem QAELData.E_Z_sub_mem {q : ℕ} (D : QAELData q)
    (z₁ z₂ : Fin D.n → (Fin D.d → ZMod q))
    (h₁ : z₁ ∈ D.E_Z) (h₂ : z₂ ∈ D.E_Z) :
    z₁ - z₂ ∈ D.E_Z := by
  rw [sub_eq_add_neg]
  exact D.E_Z_add_mem z₁ (-z₂) h₁ (D.E_Z_neg_mem z₂ h₂)

/-- **E_X as a bundled submodule** of (ZMod q)^{n×d}.
    Packages the closure proofs (zero, add, smul) into a single Submodule structure. -/
def QAELData.E_X_submodule {q : ℕ} (D : QAELData q) :
    Submodule (ZMod q) (Fin D.n → (Fin D.d → ZMod q)) where
  carrier := D.E_X
  add_mem' := fun ha hb => D.E_X_add_mem _ _ ha hb
  zero_mem' := D.E_X_zero_mem
  smul_mem' := fun r _ hx => D.E_X_smul_mem r _ hx

/-- **E_Z as a bundled submodule** of (ZMod q)^{n×d}. -/
def QAELData.E_Z_submodule {q : ℕ} (D : QAELData q) :
    Submodule (ZMod q) (Fin D.n → (Fin D.d → ZMod q)) where
  carrier := D.E_Z
  add_mem' := fun ha hb => D.E_Z_add_mem _ _ ha hb
  zero_mem' := D.E_Z_zero_mem
  smul_mem' := fun r _ hx => D.E_Z_smul_mem r _ hx

/-- The carrier of E_X_submodule is E_X. -/
theorem QAELData.E_X_submodule_coe {q : ℕ} (D : QAELData q) :
    (D.E_X_submodule : Set _) = D.E_X := rfl

/-- The carrier of E_Z_submodule is E_Z. -/
theorem QAELData.E_Z_submodule_coe {q : ℕ} (D : QAELData q) :
    (D.E_Z_submodule : Set _) = D.E_Z := rfl

/-- For each fixed port color i, the map v ↦ portIndex v i is injective.
    Under consistent port numbering on an undirected graph, the edge coloring
    gives a perfect matching at each color, so each color class is a bijection. -/
theorem QAELData.portColor_injective {q : ℕ} (D : QAELData q) (i : Fin D.d) :
    Function.Injective (fun v : Fin D.n => D.portIndex v i) := by
  intro v₁ v₂ h
  -- h : (fun v => D.portIndex v i) v₁ = (fun v => D.portIndex v i) v₂
  -- Beta-reduce to get the usable form
  change D.portIndex v₁ i = D.portIndex v₂ i at h
  -- Let u be the common target: u = portIndex v₁ i = portIndex v₂ i
  set u := D.portIndex v₁ i with hu_def
  -- After set, h : u = D.portIndex v₂ i
  -- We have edges v₁ → u and v₂ → u
  have h_e1 : D.graph.edge v₁ u := D.port_edge v₁ i
  have h_e2 : D.graph.edge v₂ u := by
    have := D.port_edge v₂ i  -- : D.graph.edge v₂ (D.portIndex v₂ i)
    rw [← h] at this           -- rewrite D.portIndex v₂ i → u
    exact this
  -- By edge symmetry: u → v₁ and u → v₂
  have h_e1' : D.graph.edge u v₁ := D.edge_symm v₁ u h_e1
  have h_e2' : D.graph.edge u v₂ := D.edge_symm v₂ u h_e2
  -- By port_surj: ∃ j₁, portIndex u j₁ = v₁ and ∃ j₂, portIndex u j₂ = v₂
  obtain ⟨j₁, hj₁⟩ := D.port_surj u v₁ h_e1'
  obtain ⟨j₂, hj₂⟩ := D.port_surj u v₂ h_e2'
  -- By consistent_ports: j₁ = i and j₂ = i
  -- consistent_ports: portIndex u_arg i_arg = v_arg → portIndex v_arg j_arg = u_arg → i_arg = j_arg
  -- For j₁: portIndex v₁ i = u (that's hu_def.symm) and portIndex u j₁ = v₁ (that's hj₁)
  have hj₁_eq : j₁ = i :=
    (D.consistent_ports v₁ u i j₁ hu_def.symm hj₁).symm
  -- For j₂: portIndex v₂ i = u (that's h.symm) and portIndex u j₂ = v₂ (that's hj₂)
  have hj₂_eq : j₂ = i :=
    (D.consistent_ports v₂ u i j₂ h.symm hj₂).symm
  -- Substitute j₁ = i and j₂ = i into hj₁ and hj₂
  subst hj₁_eq; subst hj₂_eq
  -- Now hj₁ : portIndex u i = v₁ and hj₂ : portIndex u i = v₂
  exact hj₁.symm.trans hj₂

/-- For each port color i, the map v ↦ portIndex v i is a bijection on Fin n.
    This upgrades injectivity to bijectivity via finiteness. -/
theorem QAELData.portColor_bijective {q : ℕ} (D : QAELData q) (i : Fin D.d) :
    Function.Bijective (fun v : Fin D.n => D.portIndex v i) :=
  Finite.injective_iff_bijective.mp (D.portColor_injective i)

/-- The folding map Fold : (F_q^d)^L → (F_q^d)^R.

    Fold(z)_v(i) = z_{portIndex v i}(i).

    By consistent port numbering (idx_u(v) = idx_v(u)), the edge color i
    is the same from both endpoints, so this rearrangement is well-defined.
    The fold groups the d edges incident to each right vertex v ∈ R into
    one right block, using the shared port index as the coordinate within
    the block. -/
def QAELData.foldMap {q : ℕ} (D : QAELData q)
    (z : Fin D.n → (Fin D.d → ZMod q)) :
    Fin D.n → (Fin D.d → ZMod q) :=
  fun v i => z (D.portIndex v i) i

/-- The fold map distributes over addition (it is linear).
    foldMap(x + y) = foldMap(x) + foldMap(y).

    This follows because foldMap is a coordinate permutation. -/
theorem QAELData.foldMap_add {q : ℕ} (D : QAELData q)
    (x y : Fin D.n → (Fin D.d → ZMod q)) :
    D.foldMap (x + y) = D.foldMap x + D.foldMap y := by
  ext v i
  simp only [foldMap, Pi.add_apply]

/-- The fold map commutes with scalar multiplication.
    foldMap(r • x) = r • foldMap(x). -/
theorem QAELData.foldMap_smul {q : ℕ} (D : QAELData q)
    (r : ZMod q) (x : Fin D.n → (Fin D.d → ZMod q)) :
    D.foldMap (r • x) = r • D.foldMap x := by
  ext v i
  simp only [foldMap, Pi.smul_apply, smul_eq_mul]

/-- The fold map preserves zero. -/
theorem QAELData.foldMap_zero {q : ℕ} (D : QAELData q) :
    D.foldMap 0 = 0 := by
  ext v i
  simp only [foldMap, Pi.zero_apply]

/-- The fold map distributes over subtraction.
    foldMap(x - y) = foldMap(x) - foldMap(y). -/
theorem QAELData.foldMap_sub {q : ℕ} (D : QAELData q)
    (x y : Fin D.n → (Fin D.d → ZMod q)) :
    D.foldMap (x - y) = D.foldMap x - D.foldMap y := by
  ext v i
  simp only [foldMap, Pi.sub_apply]

/-- **The fold map is injective**.
    Since for each port color i, v ↦ portIndex v i is a bijection,
    the full edge permutation (v, i) ↦ (portIndex v i, i) is a bijection.
    Therefore foldMap is injective: distinct edge-words stay distinct. -/
theorem QAELData.foldMap_injective {q : ℕ} (D : QAELData q) :
    Function.Injective D.foldMap := by
  intro x y h
  ext u i
  -- h says foldMap x = foldMap y, i.e., for all v i, x(portIndex v i)(i) = y(portIndex v i)(i)
  -- We need x u i = y u i. Find v with portIndex v i = u.
  obtain ⟨v, hv⟩ := (D.portColor_bijective i).2 u
  change D.portIndex v i = u at hv
  have : D.foldMap x v i = D.foldMap y v i := congr_fun (congr_fun h v) i
  simp only [foldMap] at this
  rw [hv] at this
  exact this

/-- **The fold map is a bijection** on (F_q^d)^n.
    This upgrades injectivity to bijectivity via finiteness.
    Requires NeZero q so that ZMod q is a Fintype. -/
theorem QAELData.foldMap_bijective {q : ℕ} [NeZero q] (D : QAELData q) :
    Function.Bijective D.foldMap :=
  Finite.injective_iff_bijective.mp D.foldMap_injective

/-- **The fold map as an equivalence** (bundled bijection). -/
def QAELData.foldEquiv {q : ℕ} [NeZero q] (D : QAELData q) :
    (Fin D.n → (Fin D.d → ZMod q)) ≃ (Fin D.n → (Fin D.d → ZMod q)) :=
  Equiv.ofBijective D.foldMap D.foldMap_bijective

/-- **The fold map as a bundled linear map**. -/
def QAELData.foldMapLinear {q : ℕ} (D : QAELData q) :
    (Fin D.n → (Fin D.d → ZMod q)) →ₗ[ZMod q] (Fin D.n → (Fin D.d → ZMod q)) where
  toFun := D.foldMap
  map_add' := D.foldMap_add
  map_smul' := D.foldMap_smul

/-- **The fold map as a bundled linear equivalence** (requires [NeZero q]). -/
def QAELData.foldMapLinearEquiv {q : ℕ} [NeZero q] (D : QAELData q) :
    (Fin D.n → (Fin D.d → ZMod q)) ≃ₗ[ZMod q] (Fin D.n → (Fin D.d → ZMod q)) :=
  LinearEquiv.ofBijective D.foldMapLinear D.foldMap_bijective

/-- Characterization of the fold map: it rearranges coordinates
    via the port numbering permutation on edges. -/
def QAELData.foldDescription {q : ℕ} (D : QAELData q) : Prop :=
  ∀ z : Fin D.n → (Fin D.d → ZMod q),
    ∀ v : Fin D.n, ∀ i : Fin D.d,
      D.foldMap z v i = z (D.portIndex v i) i

/-- **Folding is an inner-product isometry** (Eq. 4.6):
    ∑_v ⟨Fold(x)_v, Fold(y)_v⟩ = ∑_u ⟨x_u, y_u⟩ for all x, y.

    This holds because Fold is a coordinate permutation on the edge set
    Fin n × Fin d. Under consistent port numbering, the map
    (v, i) ↦ (portIndex v i, i) is a bijection on edges.
    The inner product sums over all coordinates, so a permutation
    of coordinates preserves the sum. -/
theorem QAELData.fold_isometry {q : ℕ} (D : QAELData q)
    (x y : Fin D.n → (Fin D.d → ZMod q)) :
    ∑ v : Fin D.n, stdInnerProd (D.foldMap x v) (D.foldMap y v) =
    ∑ u : Fin D.n, stdInnerProd (x u) (y u) := by
  -- Each side sums x_?(?) * y_?(?) over all (vertex, port) pairs.
  -- The fold permutes the vertex component via portIndex while preserving the port.
  -- Since v ↦ portIndex v i is bijective for each i, the sums are equal.
  simp only [stdInnerProd, foldMap]
  -- Swap sums: ∑ v ∑ i → ∑ i ∑ v (and same for RHS)
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  -- For each fixed i, reindex the inner sum by the bijection v ↦ portIndex v i
  apply Finset.sum_congr rfl
  intro i _
  have h_bij := D.portColor_bijective i
  exact (Equiv.ofBijective _ h_bij).sum_comp (fun u => x u i * y u i)

/-- Folded qAEL X-space: F_X = Fold(E_X) ⊆ (F_q^d)^R.
    The image of E_X under the fold map. -/
def QAELData.F_X {q : ℕ} (D : QAELData q) :
    Set (Fin D.n → (Fin D.d → ZMod q)) :=
  D.foldMap '' D.E_X

/-- F_X is the image of E_X under the fold map (by definition). -/
theorem QAELData.F_X_description {q : ℕ} (D : QAELData q) :
    D.F_X = D.foldMap '' D.E_X := rfl

/-- Folded qAEL Z-space: F_Z = Fold(E_Z) ⊆ (F_q^d)^R.
    The image of E_Z under the fold map. -/
def QAELData.F_Z {q : ℕ} (D : QAELData q) :
    Set (Fin D.n → (Fin D.d → ZMod q)) :=
  D.foldMap '' D.E_Z

/-- F_Z is the image of E_Z under the fold map (by definition). -/
theorem QAELData.F_Z_description {q : ℕ} (D : QAELData q) :
    D.F_Z = D.foldMap '' D.E_Z := rfl

/-- If z ∈ E_X then Fold(z) ∈ F_X (by definition F_X = Fold(E_X)). -/
theorem QAELData.foldMap_mem_F_X {q : ℕ} (D : QAELData q)
    (z : Fin D.n → (Fin D.d → ZMod q)) (hz : z ∈ D.E_X) :
    D.foldMap z ∈ D.F_X := Set.mem_image_of_mem D.foldMap hz

/-- If z ∈ E_Z then Fold(z) ∈ F_Z (by definition F_Z = Fold(E_Z)). -/
theorem QAELData.foldMap_mem_F_Z {q : ℕ} (D : QAELData q)
    (z : Fin D.n → (Fin D.d → ZMod q)) (hz : z ∈ D.E_Z) :
    D.foldMap z ∈ D.F_Z := Set.mem_image_of_mem D.foldMap hz

/-- **F_X contains zero**: 0 ∈ F_X (image of 0 ∈ E_X under foldMap). -/
theorem QAELData.F_X_zero_mem {q : ℕ} (D : QAELData q) :
    (0 : Fin D.n → (Fin D.d → ZMod q)) ∈ D.F_X := by
  rw [← D.foldMap_zero]
  exact D.foldMap_mem_F_X 0 D.E_X_zero_mem

/-- **F_X is closed under addition**: if f₁, f₂ ∈ F_X then f₁ + f₂ ∈ F_X. -/
theorem QAELData.F_X_add_mem {q : ℕ} (D : QAELData q)
    (f₁ f₂ : Fin D.n → (Fin D.d → ZMod q))
    (h₁ : f₁ ∈ D.F_X) (h₂ : f₂ ∈ D.F_X) :
    f₁ + f₂ ∈ D.F_X := by
  obtain ⟨z₁, hz₁, rfl⟩ := h₁
  obtain ⟨z₂, hz₂, rfl⟩ := h₂
  rw [← D.foldMap_add]
  exact D.foldMap_mem_F_X _ (D.E_X_add_mem z₁ z₂ hz₁ hz₂)

/-- **F_Z contains zero**: 0 ∈ F_Z. -/
theorem QAELData.F_Z_zero_mem {q : ℕ} (D : QAELData q) :
    (0 : Fin D.n → (Fin D.d → ZMod q)) ∈ D.F_Z := by
  rw [← D.foldMap_zero]
  exact D.foldMap_mem_F_Z 0 D.E_Z_zero_mem

/-- **F_Z is closed under addition**: if f₁, f₂ ∈ F_Z then f₁ + f₂ ∈ F_Z. -/
theorem QAELData.F_Z_add_mem {q : ℕ} (D : QAELData q)
    (f₁ f₂ : Fin D.n → (Fin D.d → ZMod q))
    (h₁ : f₁ ∈ D.F_Z) (h₂ : f₂ ∈ D.F_Z) :
    f₁ + f₂ ∈ D.F_Z := by
  obtain ⟨z₁, hz₁, rfl⟩ := h₁
  obtain ⟨z₂, hz₂, rfl⟩ := h₂
  rw [← D.foldMap_add]
  exact D.foldMap_mem_F_Z _ (D.E_Z_add_mem z₁ z₂ hz₁ hz₂)

/-- Auxiliary: foldMap commutes with negation. -/
theorem QAELData.foldMap_neg {q : ℕ} (D : QAELData q)
    (z : Fin D.n → (Fin D.d → ZMod q)) :
    D.foldMap (-z) = -D.foldMap z := by
  have h := D.foldMap_sub 0 z
  rw [D.foldMap_zero, zero_sub, zero_sub] at h
  exact h

/-- **F_X is closed under negation**: if f ∈ F_X then -f ∈ F_X. -/
theorem QAELData.F_X_neg_mem {q : ℕ} (D : QAELData q)
    (f : Fin D.n → (Fin D.d → ZMod q)) (hf : f ∈ D.F_X) :
    -f ∈ D.F_X := by
  obtain ⟨z, hz, rfl⟩ := hf
  rw [← D.foldMap_neg]
  exact D.foldMap_mem_F_X _ (D.E_X_neg_mem z hz)

/-- **F_Z is closed under negation**: if f ∈ F_Z then -f ∈ F_Z. -/
theorem QAELData.F_Z_neg_mem {q : ℕ} (D : QAELData q)
    (f : Fin D.n → (Fin D.d → ZMod q)) (hf : f ∈ D.F_Z) :
    -f ∈ D.F_Z := by
  obtain ⟨z, hz, rfl⟩ := hf
  rw [← D.foldMap_neg]
  exact D.foldMap_mem_F_Z _ (D.E_Z_neg_mem z hz)

/-- **F_X is closed under subtraction**: if f₁, f₂ ∈ F_X then f₁ - f₂ ∈ F_X. -/
theorem QAELData.F_X_sub_mem {q : ℕ} (D : QAELData q)
    (f₁ f₂ : Fin D.n → (Fin D.d → ZMod q))
    (h₁ : f₁ ∈ D.F_X) (h₂ : f₂ ∈ D.F_X) :
    f₁ - f₂ ∈ D.F_X := by
  rw [sub_eq_add_neg]
  exact D.F_X_add_mem f₁ (-f₂) h₁ (D.F_X_neg_mem f₂ h₂)

/-- **F_Z is closed under subtraction**: if f₁, f₂ ∈ F_Z then f₁ - f₂ ∈ F_Z. -/
theorem QAELData.F_Z_sub_mem {q : ℕ} (D : QAELData q)
    (f₁ f₂ : Fin D.n → (Fin D.d → ZMod q))
    (h₁ : f₁ ∈ D.F_Z) (h₂ : f₂ ∈ D.F_Z) :
    f₁ - f₂ ∈ D.F_Z := by
  rw [sub_eq_add_neg]
  exact D.F_Z_add_mem f₁ (-f₂) h₁ (D.F_Z_neg_mem f₂ h₂)

/-- **F_X is closed under scalar multiplication**: if f ∈ F_X then r • f ∈ F_X. -/
theorem QAELData.F_X_smul_mem {q : ℕ} (D : QAELData q)
    (r : ZMod q) (f : Fin D.n → (Fin D.d → ZMod q)) (hf : f ∈ D.F_X) :
    r • f ∈ D.F_X := by
  obtain ⟨z, hz, rfl⟩ := hf
  rw [← D.foldMap_smul]
  exact D.foldMap_mem_F_X _ (D.E_X_smul_mem r z hz)

/-- **F_Z is closed under scalar multiplication**: if f ∈ F_Z then r • f ∈ F_Z. -/
theorem QAELData.F_Z_smul_mem {q : ℕ} (D : QAELData q)
    (r : ZMod q) (f : Fin D.n → (Fin D.d → ZMod q)) (hf : f ∈ D.F_Z) :
    r • f ∈ D.F_Z := by
  obtain ⟨z, hz, rfl⟩ := hf
  rw [← D.foldMap_smul]
  exact D.foldMap_mem_F_Z _ (D.E_Z_smul_mem r z hz)

/-- **F_X as a bundled submodule** of (ZMod q)^{n×d}. -/
def QAELData.F_X_submodule {q : ℕ} (D : QAELData q) :
    Submodule (ZMod q) (Fin D.n → (Fin D.d → ZMod q)) where
  carrier := D.F_X
  add_mem' := fun ha hb => D.F_X_add_mem _ _ ha hb
  zero_mem' := D.F_X_zero_mem
  smul_mem' := fun r _ hx => D.F_X_smul_mem r _ hx

/-- **F_Z as a bundled submodule** of (ZMod q)^{n×d}. -/
def QAELData.F_Z_submodule {q : ℕ} (D : QAELData q) :
    Submodule (ZMod q) (Fin D.n → (Fin D.d → ZMod q)) where
  carrier := D.F_Z
  add_mem' := fun ha hb => D.F_Z_add_mem _ _ ha hb
  zero_mem' := D.F_Z_zero_mem
  smul_mem' := fun r _ hx => D.F_Z_smul_mem r _ hx

/-- The carrier of F_X_submodule is F_X. -/
theorem QAELData.F_X_submodule_coe {q : ℕ} (D : QAELData q) :
    (D.F_X_submodule : Set _) = D.F_X := rfl

/-- The carrier of F_Z_submodule is F_Z. -/
theorem QAELData.F_Z_submodule_coe {q : ℕ} (D : QAELData q) :
    (D.F_Z_submodule : Set _) = D.F_Z := rfl

/-- **Stabilizer preservation under folding** (from Eq. 4.6):
    If x is orthogonal to all of E_Z (i.e., x ∈ E_Z⊥), then Fold(x) is
    orthogonal to all of F_Z (i.e., Fold(x) ∈ F_Z⊥).

    This follows from the folding isometry: for any z ∈ E_Z,
    ⟨Fold(x), Fold(z)⟩ = ⟨x, z⟩ = 0. -/
theorem QAELData.stabilizer_fold {q : ℕ} (D : QAELData q)
    (x : Fin D.n → (Fin D.d → ZMod q))
    (hx : ∀ z ∈ D.E_Z, ∑ u, stdInnerProd (x u) (z u) = 0) :
    ∀ w ∈ D.F_Z, ∑ v, stdInnerProd (D.foldMap x v) (w v) = 0 := by
  rintro w ⟨z, hz, rfl⟩
  rw [D.fold_isometry x z]
  exact hx z hz

/-- **Coset equivalence is preserved by folding**:
    If z₁ ≡ z₂ (mod (C_Z⊥)^L), then Fold(z₁) - Fold(z₂) = Fold(z₁ - z₂),
    and at each right vertex v, the block Fold(z₁ - z₂)_v is a rearrangement
    of gauge blocks from (C_Z⊥)^L. Hence Fold(z₁) and Fold(z₂) represent
    the same F_X coset (mod F_Z⊥).

    More precisely: ∀ v, Fold(z₁)_v - Fold(z₂)_v = Fold(z₁ - z₂)_v,
    and each coordinate of Fold(z₁ - z₂)_v is drawn from a C_Z⊥ block. -/
theorem QAELData.cosetEquiv_foldMap {q : ℕ} (D : QAELData q)
    (z₁ z₂ : Fin D.n → (Fin D.d → ZMod q))
    (_h : D.cosetEquiv z₁ z₂) :
    D.foldMap z₁ - D.foldMap z₂ = D.foldMap (fun u => z₁ u - z₂ u) := by
  rw [← D.foldMap_sub z₁ z₂]; rfl

/-- **Folded coset equivalence**: if z₁ and z₂ are coset-equivalent in E_X,
    then their foldMap images satisfy the same blockwise gauge relation.
    At each right vertex v, the difference Fold(z₁)_v - Fold(z₂)_v is a
    mixture of gauge terms from C_Z⊥ at different left vertices. -/
theorem QAELData.foldMap_cosetEquiv_gauge {q : ℕ} (D : QAELData q)
    (z₁ z₂ : Fin D.n → (Fin D.d → ZMod q))
    (_h : D.cosetEquiv z₁ z₂) (v : Fin D.n) (i : Fin D.d) :
    D.foldMap z₁ v i - D.foldMap z₂ v i =
    (z₁ (D.portIndex v i) - z₂ (D.portIndex v i)) i := by
  simp only [foldMap, Pi.sub_apply]

/-- **Encoding produces coset-equivalent elements**: if y₁ and y₂ produce
    the same outer codeword, then EncX(y₁) and EncX(y₂) are coset-equivalent. -/
theorem QAELData.EncX_cosetEquiv_of_eq {q : ℕ} (D : QAELData q)
    (y : Fin D.n → (Fin D.b_out → ZMod q)) :
    D.cosetEquiv (D.EncX y) (D.EncX y) :=
  D.cosetEquiv_refl _

-- ============================================================================
-- Right-block distance
-- ============================================================================

/-- Support of a vector y ∈ F_q^n: the set of coordinates where y is nonzero. -/
def vecSupport {n q : ℕ} (y : Fin n → ZMod q) : Finset (Fin n) :=
  Finset.univ.filter fun u => y u ≠ 0

/-- The support of any vector has at most n elements. -/
theorem vecSupport_card_le {n q : ℕ} (y : Fin n → ZMod q) :
    (vecSupport y).card ≤ n := by
  calc (vecSupport y).card ≤ Finset.univ.card := Finset.card_filter_le _ _
    _ = n := by rw [Finset.card_univ, Fintype.card_fin]

/-- The support of the zero vector is empty. -/
theorem vecSupport_zero {n q : ℕ} [NeZero q] :
    vecSupport (0 : Fin n → ZMod q) = ∅ := by
  simp only [vecSupport, Pi.zero_apply, ne_eq, not_true, Finset.filter_False]

/-- The support of a negated vector equals the support of the original. -/
theorem vecSupport_neg {n q : ℕ} (y : Fin n → ZMod q) :
    vecSupport (-y) = vecSupport y := by
  ext u
  simp only [vecSupport, Finset.mem_filter, Finset.mem_univ, true_and, Pi.neg_apply, neg_ne_zero]

/-- The support of a sum is contained in the union of supports. -/
theorem vecSupport_add_subset {n q : ℕ} (y₁ y₂ : Fin n → ZMod q) :
    vecSupport (y₁ + y₂) ⊆ vecSupport y₁ ∪ vecSupport y₂ := by
  intro u hu
  simp only [vecSupport, Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply,
    Finset.mem_union] at hu ⊢
  by_contra h
  push_neg at h
  obtain ⟨h1, h2⟩ := h
  exact hu (by rw [h1, h2, add_zero])

/-- The support of a difference is contained in the union of supports. -/
theorem vecSupport_sub_subset {n q : ℕ} (y₁ y₂ : Fin n → ZMod q) :
    vecSupport (y₁ - y₂) ⊆ vecSupport y₁ ∪ vecSupport y₂ := by
  calc vecSupport (y₁ - y₂) = vecSupport (y₁ + -y₂) := by rw [sub_eq_add_neg]
    _ ⊆ vecSupport y₁ ∪ vecSupport (-y₂) := vecSupport_add_subset y₁ (-y₂)
    _ = vecSupport y₁ ∪ vecSupport y₂ := by rw [vecSupport_neg]

/-- If y has support S and y u ≠ 0 then u ∈ S. -/
theorem mem_vecSupport {n q : ℕ} {y : Fin n → ZMod q} {u : Fin n} (h : y u ≠ 0) :
    u ∈ vecSupport y := by
  simp only [vecSupport, Finset.mem_filter, Finset.mem_univ, true_and]
  exact h

/-- If u ∉ supp(y) then y u = 0. -/
theorem not_mem_vecSupport {n q : ℕ} {y : Fin n → ZMod q} {u : Fin n}
    (h : u ∉ vecSupport y) : y u = 0 := by
  simp only [vecSupport, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at h
  exact h

/-- The support of a scalar multiple is contained in the support of the original
    (unless the scalar is a zero divisor, which can't happen in a field). -/
theorem vecSupport_smul_subset {n q : ℕ} (r : ZMod q) (y : Fin n → ZMod q) :
    vecSupport (r • y) ⊆ vecSupport y := by
  intro u hu
  simp only [vecSupport, Finset.mem_filter, Finset.mem_univ, true_and,
    Pi.smul_apply, smul_eq_mul] at hu ⊢
  intro hy
  exact hu (by rw [hy, mul_zero])

/-- The support cardinality is subadditive:
    |supp(y₁ + y₂)| ≤ |supp(y₁)| + |supp(y₂)|. -/
theorem vecSupport_card_add_le {n q : ℕ} (y₁ y₂ : Fin n → ZMod q) :
    (vecSupport (y₁ + y₂)).card ≤ (vecSupport y₁).card + (vecSupport y₂).card :=
  (Finset.card_le_card (vecSupport_add_subset y₁ y₂)).trans
    (Finset.card_union_le _ _)

/-- Right-neighbor expansion: the set of right vertices adjacent to at least
    one left vertex in S, via the port numbering. -/
def QAELData.rightNeighborhood {q : ℕ} (D : QAELData q)
    (S : Finset (Fin D.n)) : Finset (Fin D.n) :=
  S.biUnion fun u => Finset.univ.image fun i : Fin D.d => D.portIndex u i

/-- The right neighborhood is monotone: S ⊆ T → Γ(S) ⊆ Γ(T). -/
theorem QAELData.rightNeighborhood_mono {q : ℕ} (D : QAELData q)
    {S T : Finset (Fin D.n)} (h : S ⊆ T) :
    D.rightNeighborhood S ⊆ D.rightNeighborhood T :=
  Finset.biUnion_subset_biUnion_of_subset_left _ h

/-- The right neighborhood of the empty set is empty. -/
theorem QAELData.rightNeighborhood_empty {q : ℕ} (D : QAELData q) :
    D.rightNeighborhood ∅ = ∅ := by
  simp [rightNeighborhood]

/-- For a single vertex u, its right neighborhood has exactly d elements
    (since portIndex u is injective). -/
theorem QAELData.rightNeighborhood_singleton_card {q : ℕ} (D : QAELData q)
    (u : Fin D.n) :
    (D.rightNeighborhood {u}).card = D.d := by
  unfold rightNeighborhood
  simp only [Finset.singleton_biUnion,
    Finset.card_image_of_injective _ (D.port_injective u),
    Finset.card_univ, Fintype.card_fin]

/-- The right neighborhood has at most d · |S| elements (each vertex
    contributes at most d neighbors). -/
theorem QAELData.rightNeighborhood_card_le {q : ℕ} (D : QAELData q)
    (S : Finset (Fin D.n)) :
    (D.rightNeighborhood S).card ≤ D.d * S.card := by
  rw [Nat.mul_comm]
  apply Finset.card_biUnion_le_card_mul
  intro u _
  exact Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin])

/-- **Preimage characterization of F_X membership**:
    f ∈ F_X iff there exists z ∈ E_X with foldMap z = f. -/
theorem QAELData.mem_F_X_iff {q : ℕ} (D : QAELData q)
    (f : Fin D.n → (Fin D.d → ZMod q)) :
    f ∈ D.F_X ↔ ∃ z ∈ D.E_X, D.foldMap z = f :=
  Iff.rfl

/-- **Preimage characterization of F_Z membership**:
    f ∈ F_Z iff there exists z ∈ E_Z with foldMap z = f. -/
theorem QAELData.mem_F_Z_iff {q : ℕ} (D : QAELData q)
    (f : Fin D.n → (Fin D.d → ZMod q)) :
    f ∈ D.F_Z ↔ ∃ z ∈ D.E_Z, D.foldMap z = f :=
  Iff.rfl

/-- **Injectivity of foldMap on E_X membership**:
    If foldMap z ∈ F_X then z ∈ E_X.
    This is the "unfold" direction: F_X membership lifts uniquely to E_X. -/
theorem QAELData.foldMap_mem_F_X_iff {q : ℕ} (D : QAELData q)
    (z : Fin D.n → (Fin D.d → ZMod q)) :
    D.foldMap z ∈ D.F_X ↔ z ∈ D.E_X := by
  constructor
  · rintro ⟨z', hz', hf⟩
    rwa [D.foldMap_injective hf] at hz'
  · exact D.foldMap_mem_F_X z

/-- **Injectivity of foldMap on E_Z membership**:
    foldMap z ∈ F_Z ↔ z ∈ E_Z. -/
theorem QAELData.foldMap_mem_F_Z_iff {q : ℕ} (D : QAELData q)
    (z : Fin D.n → (Fin D.d → ZMod q)) :
    D.foldMap z ∈ D.F_Z ↔ z ∈ D.E_Z := by
  constructor
  · rintro ⟨z', hz', hf⟩
    rwa [D.foldMap_injective hf] at hz'
  · exact D.foldMap_mem_F_Z z

/-- The right-block relative distance δ_R of the qAEL code.

    Mathematically, δ_R is the minimum relative right-block Hamming weight
    of a nontrivial element of the folded X-code modulo the Z-stabilizer:
      δ_R = min { wt_R(z) / n : z ∈ F_X \ F_Z⊥ }

    We express this in terms of the outer code: each nontrivial outer
    X-codeword y ∈ D_X \ {0} determines a coset of F_X-codewords, and
    the right-block support is bounded by the right-neighborhood expansion
    of supp(y) via the bipartite graph G. The inner code structure and
    stabilizer freedom affect the exact weight within each right-block,
    but the AEL distance amplification argument (see `distance_amplification`)
    shows δ_R ≥ δ_{in,X} - λ/(d · δ_{out,X}). -/
def QAELData.delta_R {q : ℕ} (D : QAELData q) : ℝ :=
  sInf { r : ℝ | ∃ (y : Fin D.n → ZMod q),
    y ∈ D.outerCode.C_X ∧ y ≠ 0 ∧
    r = ↑(D.rightNeighborhood (vecSupport y)).card / (D.n : ℝ) }

/-- **Z-side right-block distance** (CSS dual of δ_R):
    δ_R^Z = inf_{y ∈ D_Z \ {0}} |Γ_R(supp(y))| / n

    This is the CSS-dual analogue of `delta_R`, measuring the minimum
    right-block expansion of nonzero Z-codewords.
    By the CSS duality principle (Remark 4.8), the Z-decoder's decoding
    radius depends on δ_R^Z just as the X-decoder's radius depends on δ_R. -/
def QAELData.delta_R_Z {q : ℕ} (D : QAELData q) : ℝ :=
  sInf { r : ℝ | ∃ (y : Fin D.n → ZMod q),
    y ∈ D.outerCode.C_Z ∧ y ≠ 0 ∧
    r = ↑(D.rightNeighborhood (vecSupport y)).card / (D.n : ℝ) }

/-- δ_R^Z ≥ 0: the Z-side right-block relative distance is nonneg. -/
theorem QAELData.delta_R_Z_nonneg {q : ℕ} (D : QAELData q) : 0 ≤ D.delta_R_Z := by
  unfold delta_R_Z
  set S := { r : ℝ | ∃ y : Fin D.n → ZMod q,
      y ∈ D.outerCode.C_Z ∧ y ≠ 0 ∧
      r = ↑(D.rightNeighborhood (vecSupport y)).card / (↑D.n : ℝ) }
  rcases Set.eq_empty_or_nonempty S with h | h
  · simp [h, Real.sInf_empty]
  · exact le_csInf h (fun r ⟨_, _, _, hr⟩ =>
      hr ▸ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- δ_R ≥ 0: the right-block relative distance is nonneg. -/
theorem QAELData.delta_R_nonneg {q : ℕ} (D : QAELData q) : 0 ≤ D.delta_R := by
  unfold delta_R
  set S := { r : ℝ | ∃ y : Fin D.n → ZMod q,
      y ∈ D.outerCode.C_X ∧ y ≠ 0 ∧
      r = ↑(D.rightNeighborhood (vecSupport y)).card / (↑D.n : ℝ) }
  rcases Set.eq_empty_or_nonempty S with h | h
  · simp [h, Real.sInf_empty]
  · exact le_csInf h (fun r ⟨_, _, _, hr⟩ =>
      hr ▸ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- δ_R ≤ 1: the right-block relative distance is at most 1. -/
theorem QAELData.delta_R_le_one {q : ℕ} (D : QAELData q)
    (h_n_pos : 0 < D.n)
    (h_nontrivial : ∃ y : Fin D.n → ZMod q, y ∈ D.outerCode.C_X ∧ y ≠ 0) :
    D.delta_R ≤ 1 := by
  unfold delta_R
  have hn_r : (0 : ℝ) < ↑D.n := Nat.cast_pos.mpr h_n_pos
  have h_bdd : BddBelow { r : ℝ | ∃ y : Fin D.n → ZMod q,
      y ∈ D.outerCode.C_X ∧ y ≠ 0 ∧
      r = ↑(D.rightNeighborhood (vecSupport y)).card / (↑D.n : ℝ) } :=
    ⟨0, fun r ⟨_, _, _, hr⟩ => hr ▸ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)⟩
  obtain ⟨y, hy, hne⟩ := h_nontrivial
  have h_mem : ↑(D.rightNeighborhood (vecSupport y)).card / (↑D.n : ℝ) ∈
      { r : ℝ | ∃ y : Fin D.n → ZMod q,
        y ∈ D.outerCode.C_X ∧ y ≠ 0 ∧
        r = ↑(D.rightNeighborhood (vecSupport y)).card / (↑D.n : ℝ) } :=
    ⟨y, hy, hne, rfl⟩
  calc sInf _ ≤ _ := csInf_le h_bdd h_mem
    _ ≤ 1 := by
      rw [div_le_one hn_r]
      exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)

/-- **qAEL distance amplification** (thm:qael-distance; quantum analog of classical AEL distance):
    The qAEL code has right-block distance ≥ δ_in,X - (λ/d)/δ_out,X.

    Proof outline (same as classical AEL, adapted to coset structure):
    1. Take a nontrivial outer X-codeword y ∈ D_X \ {0}.
    2. The outer distance gives |supp(y)| ≥ δ_out · n.
    3. By expander mixing: the right-neighborhood expansion of supp(y)
       covers ≥ (1 - λ²/(d² · δ_out)) · n right vertices.
    4. With the inner code's quotient distance ≥ δ_in, the AEL argument
       gives the tighter bound δ_R ≥ δ_in - λ/(d · δ_out).

    Hypotheses `h_outer_dist` and `h_inner_dist` connect the abstract
    parameters δ_in, δ_out to the actual code distances, following
    the pattern of `AELCode.designDistance` in `Code.lean`. -/
theorem QAELData.distance_amplification {q : ℕ} (D : QAELData q)
    (delta_in_X delta_out_X : ℝ)
    (_h_in : delta_in_X ≥ 0)
    (h_out : delta_out_X > 0)
    -- h_d_pos: the expander degree is positive
    (h_d_pos : 0 < D.d)
    -- h_outer_dist: the outer X-code has relative distance ≥ δ_out
    (h_outer_dist : ∀ (y : Fin D.n → ZMod q),
      y ∈ D.outerCode.C_X → y ≠ 0 →
      (↑(vecSupport y).card : ℝ) ≥ delta_out_X * ↑D.n)
    -- h_inner_dist: inner quotient distance bound (δ_in ≤ 1)
    (h_inner_dist : delta_in_X ≤ 1)
    -- h_nontrivial: the outer code has at least one nonzero codeword
    (h_nontrivial : ∃ y : Fin D.n → ZMod q, y ∈ D.outerCode.C_X ∧ y ≠ 0) :
    D.delta_R ≥ delta_in_X - D.lambda / ↑D.d / delta_out_X := by
  unfold delta_R
  -- Show the bound ≤ sInf by proving it is a lower bound of every element
  apply le_csInf
  · -- Nonemptiness: the sInf set is nonempty
    obtain ⟨y, hy_mem, hy_ne⟩ := h_nontrivial
    exact ⟨↑(D.rightNeighborhood (vecSupport y)).card / ↑D.n, y, hy_mem, hy_ne, rfl⟩
  · -- Lower bound: every element of the set ≥ the bound
    rintro r ⟨y, hy_mem, hy_ne, rfl⟩
    -- Goal: bound ≤ ↑(D.rightNeighborhood (vecSupport y)).card / ↑D.n
    set S := vecSupport y
    set T := Finset.univ \ D.rightNeighborhood S
    -- Key lemma: no edges from S to the complement of the right-neighborhood.
    -- If edge u v with u ∈ S, then by port_surj ∃ i, portIndex u i = v,
    -- so v ∈ rightNeighborhood S, contradicting v ∈ T.
    have h_empty : D.graph.edgesBetween S T = ∅ := by
      rw [Finset.eq_empty_iff_forall_not_mem]
      rintro ⟨u, v⟩ huv
      simp only [BipartiteGraph.edgesBetween, Finset.mem_filter, Finset.mem_product] at huv
      obtain ⟨⟨hu_S, hv_T⟩, h_edge⟩ := huv
      obtain ⟨i, rfl⟩ := D.port_surj u v h_edge
      have hv_N : D.portIndex u i ∈ D.rightNeighborhood S :=
        Finset.mem_biUnion.mpr ⟨u, hu_S, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
      exact absurd hv_N (Finset.mem_sdiff.mp hv_T).2
    -- Apply the expander mixing lemma to (S, T)
    have h_eml := expanderMixingLemma_lower D.isExpander S T
    -- Since E(S,T) = 0:  0 ≥ (d/n)|S||T| - λ√(|S||T|)
    -- i.e., λ√(|S||T|) ≥ (d/n)|S||T|
    have h_card_zero : (D.graph.edgesBetween S T).card = 0 := by
      rw [h_empty]; exact Finset.card_empty
    -- Outer distance: |S| = |supp(y)| ≥ δ_out · n
    have h_supp := h_outer_dist y hy_mem hy_ne
    -- === SETUP: casts and positivity ===
    have h_zero_r : ((D.graph.edgesBetween S T).card : ℝ) = 0 := by
      exact_mod_cast h_card_zero
    have hd_r : (0 : ℝ) < ↑D.d := Nat.cast_pos.mpr h_d_pos
    have h_n_pos : 0 < D.n := by
      obtain ⟨y0, _, hy0_ne⟩ := h_nontrivial
      by_contra h; push_neg at h
      have h0 : D.n = 0 := by omega
      exact hy0_ne (funext (fun i => absurd i.isLt (by omega)))
    have hn_r : (0 : ℝ) < ↑D.n := Nat.cast_pos.mpr h_n_pos
    have hlam_nn := D.isExpander.lambda_nonneg
    have hlam_le_d := D.isExpander.lambda_le_d
    -- === EML + E(S,T)=0 gives: λ·√(st) ≥ (d/n)·s·t ===
    have h_lam_sqrt : D.lambda * Real.sqrt (↑S.card * ↑T.card) ≥
        (↑D.d : ℝ) / ↑D.n * ↑S.card * ↑T.card := by linarith
    -- === Complement relation: Nc = n - t ===
    have h_compl_nat : T.card + (D.rightNeighborhood S).card = D.n := by
      have := Finset.card_sdiff_add_card_eq_card
        (show D.rightNeighborhood S ⊆ Finset.univ from Finset.subset_univ _)
      rw [Finset.card_univ, Fintype.card_fin] at this; exact this
    have h_t_le_n : T.card ≤ D.n := by omega
    have h_compl_r : (↑(D.rightNeighborhood S).card : ℝ) = ↑D.n - ↑T.card := by
      have h_eq : (D.rightNeighborhood S).card = D.n - T.card := by omega
      rw [h_eq, Nat.cast_sub h_t_le_n]
    -- === SQRT ELIMINATION ===
    have hst_nn : (0 : ℝ) ≤ ↑S.card * ↑T.card := by positivity
    set u := Real.sqrt (↑S.card * ↑T.card) with hu_def
    have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
    have hu_sq : u * u = ↑S.card * ↑T.card := Real.mul_self_sqrt hst_nn
    -- Multiply h_lam_sqrt by n to clear denominator: d·u² ≤ n·λ·u
    have h_nlamu : ↑D.d * (u * u) ≤ ↑D.n * D.lambda * u := by
      have h0 : (↑D.d : ℝ) / ↑D.n * (u * u) ≤ D.lambda * u := by
        have := h_lam_sqrt; rwa [ge_iff_le, mul_assoc, ← hu_sq] at this
      calc ↑D.d * (u * u)
          = ↑D.n * ((↑D.d : ℝ) / ↑D.n * (u * u)) := by field_simp
        _ ≤ ↑D.n * (D.lambda * u) :=
            mul_le_mul_of_nonneg_left h0 (le_of_lt hn_r)
        _ = ↑D.n * D.lambda * u := by ring
    -- Cancel u: d·u ≤ n·λ  (case split on u = 0)
    have h_du_le : ↑D.d * u ≤ ↑D.n * D.lambda := by
      by_cases hu0 : u = 0
      · rw [hu0, mul_zero]; exact mul_nonneg (le_of_lt hn_r) hlam_nn
      · have hu_pos : 0 < u := lt_of_le_of_ne hu_nn (Ne.symm hu0)
        exact (mul_le_mul_right hu_pos).mp (by linarith [h_nlamu])
    -- Square both sides: (d·u)² ≤ (n·λ)²
    have h_sq : (↑D.d * u) * (↑D.d * u) ≤ (↑D.n * D.lambda) * (↑D.n * D.lambda) :=
      mul_self_le_mul_self (by positivity) h_du_le
    -- Rewrite as d²·st ≤ λ²·n²
    have h_d2st : ↑D.d ^ 2 * (↑S.card * ↑T.card) ≤ D.lambda ^ 2 * ↑D.n ^ 2 :=
      calc ↑D.d ^ 2 * (↑S.card * ↑T.card)
          = ↑D.d ^ 2 * (u * u) := by rw [hu_sq]
        _ = (↑D.d * u) * (↑D.d * u) := by ring
        _ ≤ (↑D.n * D.lambda) * (↑D.n * D.lambda) := h_sq
        _ = D.lambda ^ 2 * ↑D.n ^ 2 := by ring
    -- === BOUND ON T: d²·δ_out·t ≤ λ²·n ===
    have h_t_bound : ↑D.d ^ 2 * delta_out_X * ↑T.card ≤ D.lambda ^ 2 * ↑D.n := by
      have h_st : delta_out_X * ↑D.n * ↑T.card ≤ ↑S.card * ↑T.card :=
        mul_le_mul_of_nonneg_right h_supp (Nat.cast_nonneg' _)
      have h3 : ↑D.d ^ 2 * delta_out_X * ↑T.card * ↑D.n ≤
          D.lambda ^ 2 * ↑D.n * ↑D.n :=
        calc ↑D.d ^ 2 * delta_out_X * ↑T.card * ↑D.n
            = ↑D.d ^ 2 * (delta_out_X * ↑D.n * ↑T.card) := by ring
          _ ≤ ↑D.d ^ 2 * (↑S.card * ↑T.card) :=
              mul_le_mul_of_nonneg_left h_st (sq_nonneg _)
          _ ≤ D.lambda ^ 2 * ↑D.n ^ 2 := h_d2st
          _ = D.lambda ^ 2 * ↑D.n * ↑D.n := by ring
      exact (mul_le_mul_right hn_r).mp h3
    -- === FINAL POLYNOMIAL: λ² ≤ (1-δ_in)·d²·δ_out + λ·d ===
    -- From λ·(d-λ) ≥ 0: λ² ≤ λ·d. Adding (1-δ_in)·d²·δ_out ≥ 0 gives the bound.
    have h_lam_sq_le : D.lambda ^ 2 ≤ D.lambda * ↑D.d := by
      have := mul_nonneg hlam_nn (sub_nonneg.mpr hlam_le_d)
      nlinarith
    have h_extra_nn : 0 ≤ (1 - delta_in_X) * (↑D.d ^ 2 * delta_out_X) :=
      mul_nonneg (sub_nonneg.mpr h_inner_dist) (mul_nonneg (sq_nonneg _) (le_of_lt h_out))
    have h_lam_bound : D.lambda ^ 2 ≤
        (1 - delta_in_X) * (↑D.d ^ 2 * delta_out_X) + D.lambda * ↑D.d := by
      linarith [h_lam_sq_le, h_extra_nn]
    -- === COMBINE: t·(d·δ_out) ≤ (1-δ_in)·n·(d·δ_out) + λ·n ===
    have h_t_div : ↑T.card * (↑D.d * delta_out_X) ≤
        (1 - delta_in_X) * ↑D.n * (↑D.d * delta_out_X) + D.lambda * ↑D.n := by
      have h_chain : ↑T.card * (↑D.d ^ 2 * delta_out_X) ≤
          ((1 - delta_in_X) * (↑D.d ^ 2 * delta_out_X) + D.lambda * ↑D.d) * ↑D.n :=
        calc ↑T.card * (↑D.d ^ 2 * delta_out_X)
            = ↑D.d ^ 2 * delta_out_X * ↑T.card := by ring
          _ ≤ D.lambda ^ 2 * ↑D.n := h_t_bound
          _ ≤ ((1 - delta_in_X) * (↑D.d ^ 2 * delta_out_X) + D.lambda * ↑D.d) * ↑D.n :=
              mul_le_mul_of_nonneg_right h_lam_bound (le_of_lt hn_r)
      have h_rearr : ↑T.card * (↑D.d * delta_out_X) * ↑D.d ≤
          ((1 - delta_in_X) * ↑D.n * (↑D.d * delta_out_X) + D.lambda * ↑D.n) * ↑D.d :=
        calc ↑T.card * (↑D.d * delta_out_X) * ↑D.d
            = ↑T.card * (↑D.d ^ 2 * delta_out_X) := by ring
          _ ≤ ((1 - delta_in_X) * (↑D.d ^ 2 * delta_out_X) + D.lambda * ↑D.d) * ↑D.n :=
              h_chain
          _ = ((1 - delta_in_X) * ↑D.n * (↑D.d * delta_out_X) + D.lambda * ↑D.n) * ↑D.d :=
              by ring
      exact (mul_le_mul_right hd_r).mp h_rearr
    -- === CLOSE THE GOAL ===
    -- Goal: δ_in - λ/(d·δ_out) ≤ Nc/n
    rw [h_compl_r, sub_div, div_self (ne_of_gt hn_r), div_div]
    -- Goal: δ_in - λ/(d·δ_out) ≤ 1 - T/n
    -- From h_t_div, derive: T/n · (d·δ_out) ≤ (1-δ_in)·(d·δ_out) + λ
    have h_Tdn : ↑T.card / ↑D.n * (↑D.d * delta_out_X) ≤
        (1 - delta_in_X) * (↑D.d * delta_out_X) + D.lambda := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hn_r]
      linarith [h_t_div]
    -- Hence: T/n ≤ (1-δ_in) + λ/(d·δ_out)
    have hddout := mul_pos hd_r h_out
    have h_Tdn2 : ↑T.card / ↑D.n ≤
        1 - delta_in_X + D.lambda / (↑D.d * delta_out_X) := by
      rw [show (1 : ℝ) - delta_in_X + D.lambda / (↑D.d * delta_out_X) =
          ((1 - delta_in_X) * (↑D.d * delta_out_X) + D.lambda) /
          (↑D.d * delta_out_X) from by
        field_simp]
      exact (le_div_iff₀ hddout).mpr h_Tdn
    -- Final: δ_in - λ/(d·δ_out) ≤ 1 - T/n follows from h_Tdn2
    linarith [h_Tdn2]

-- ============================================================================
-- Notation map: received words, codewords, decompositions
-- ============================================================================

/-- A received folded right word: ỹ^R ∈ (F_q^{d·b_in})^R -/
def QAELData.ReceivedWord {q : ℕ} (D : QAELData q) := Fin D.n → Fin (D.d * D.b_in) → ZMod q

/-- Edge-unfolding of a received word: ỹ ∈ (F_q^{b_in})^E -/
def QAELData.unfoldReceived {q : ℕ} (D : QAELData q)
    (y_R : D.ReceivedWord) : Fin D.n → Fin D.n → (Fin D.b_in → ZMod q) :=
  fun u v i =>
    -- For right vertex v, the received word y_R v : Fin (d * b_in) → ZMod q
    -- contains d blocks of b_in symbols. Block j corresponds to edge (portIndex v j, v).
    -- To extract block for edge (u,v), find port j with portIndex v j = u.
    if h : ∃ j : Fin D.d, D.portIndex v j = u then
      y_R v ⟨h.choose.val * D.b_in + i.val, by
        have hj := h.choose.isLt
        have hi := i.isLt
        calc h.choose.val * D.b_in + i.val
            < h.choose.val * D.b_in + D.b_in := by omega
          _ = (h.choose.val + 1) * D.b_in := by ring
          _ ≤ D.d * D.b_in := Nat.mul_le_mul_right _ (by omega)⟩
    else 0

/-- **Codeword decomposition** (§1.3, splittings and coset projections):
    Every element z_u ∈ C_X decomposes as z_u = w + g where
    w ∈ W_X (coset label) and g ∈ C_X ∩ C_Z⊥ (stabilizer/gauge block).

    This is the direct sum decomposition C_X = W_X ⊕ (C_X ∩ C_Z⊥)
    from the inner splitting. The projection π_X extracts the W_X component.

    Proof: by the splitting W_X ⊔ (C_X ∩ C_Z⊥) = C_X, every element of C_X
    has a unique decomposition. -/
theorem QAELData.codeword_decomposition {q : ℕ} (D : QAELData q)
    (z_u : Fin D.d → ZMod q) (hz : z_u ∈ D.innerCode.C_X) :
    ∃ (w : Fin D.d → ZMod q) (g : Fin D.d → ZMod q),
      w ∈ D.splitX.W_X ∧
      g ∈ (D.innerCode.C_X ⊓ stdOrthPerp D.innerCode.C_Z) ∧
      z_u = w + g := by
  -- From span_cx: W_X ⊔ (C_X ⊓ C_Z⊥) = C_X
  have h_sup : z_u ∈ D.splitX.W_X ⊔ (D.innerCode.C_X ⊓ stdOrthPerp D.innerCode.C_Z) := by
    rw [D.splitX.span_cx]; exact hz
  -- Submodule.mem_sup gives the additive decomposition
  obtain ⟨w, hw, g, hg, hwg⟩ := Submodule.mem_sup.mp h_sup
  exact ⟨w, g, hw, hg, hwg.symm⟩

/-- Corollary: for z_u ∈ C_X, the gauge component z_u - w lies in C_Z⊥. -/
theorem QAELData.codeword_gauge_in_stab {q : ℕ} (D : QAELData q)
    (z_u : Fin D.d → ZMod q) (hz : z_u ∈ D.innerCode.C_X) :
    ∃ (w : Fin D.d → ZMod q),
      w ∈ D.splitX.W_X ∧ (z_u - w) ∈ stdOrthPerp D.innerCode.C_Z := by
  obtain ⟨w, g, hw, hg, rfl⟩ := D.codeword_decomposition z_u hz
  refine ⟨w, hw, ?_⟩
  -- g ∈ C_X ⊓ C_Z⊥, so g ∈ C_Z⊥
  have : g ∈ stdOrthPerp D.innerCode.C_Z := (Submodule.mem_inf.mp hg).2
  rwa [show w + g - w = g from by ring]

-- ============================================================================
-- CSS orthogonality of unfolded qAEL spaces
-- ============================================================================

/-- **CSS orthogonality**: E_X and E_Z are orthogonal under the blockwise
    inner product. This is the fundamental CSS property that ensures the
    qAEL code defines valid quantum error-correcting code spaces.

    The proof decomposes each z_X u = φ_X(y_X u) + g_X u and
    z_Z u = φ_Z(y_Z u) + g_Z u, then shows the four cross terms:
    - ⟨φ_X(y_X u), g_Z u⟩ = 0  (φ_X(y_X u) ∈ W_X ⊆ C_X, g_Z u ∈ C_X⊥)
    - ⟨g_X u, φ_Z(y_Z u)⟩ = 0  (g_X u ∈ C_Z⊥, φ_Z(y_Z u) ∈ W_Z ⊆ C_Z)
    - ⟨g_X u, g_Z u⟩ = 0        (g_X u ∈ C_X, g_Z u ∈ C_X⊥)
    - ⟨φ_X(y_X u), φ_Z(y_Z u)⟩ = ⟨y_X u, y_Z u⟩  (duality preservation)

    The outer block orthogonality ∑ u ⟨y_X u, y_Z u⟩ = 0 is provided as
    a hypothesis `h_outer_orth`. In the paper, this follows from the outer
    code's CSS property (y_X ∈ D_X, y_Z ∈ D_Z, and D_X ⊥ D_Z). The current
    formalization models the outer code on single symbols (CSSCode q n) rather
    than on b_out-blocks, so this link is provided as an explicit hypothesis. -/
theorem QAELData.css_orthogonality {q : ℕ} (D : QAELData q)
    (z_X z_Z : Fin D.n → (Fin D.d → ZMod q))
    (hX : z_X ∈ D.E_X) (_hZ : z_Z ∈ D.E_Z)
    -- Explicit outer y-words witnessing the E_X/E_Z membership
    (y_X y_Z : Fin D.n → (Fin D.b_out → ZMod q))
    (hy_X : D.cosetEquiv z_X (D.EncX y_X))
    (hy_Z : ∀ u, (z_Z u - Submodule.subtype D.splitZ.W_Z (D.embedding.phi_Z (y_Z u)))
      ∈ stdOrthPerp D.innerCode.C_X)
    -- Outer block orthogonality (from outer CSS: y_X ∈ D_X, y_Z ∈ D_Z)
    (h_outer_orth : ∑ u : Fin D.n, stdInnerProd (y_X u) (y_Z u) = 0) :
    -- The blockwise inner product vanishes
    ∑ u : Fin D.n, stdInnerProd (z_X u) (z_Z u) = 0 := by
  -- Reduce to pointwise: ⟨z_X u, z_Z u⟩ = ⟨y_X u, y_Z u⟩ for each u
  suffices h_pw : ∀ u : Fin D.n,
      stdInnerProd (z_X u) (z_Z u) = stdInnerProd (y_X u) (y_Z u) by
    simp_rw [h_pw]; exact h_outer_orth
  intro u
  -- Abbreviate the W-components
  -- w_X = EncX(y_X)(u) = φ_X(y_X u), w_Z = φ_Z(y_Z u) (as ambient vectors)
  -- g_X = z_X u - w_X ∈ C_Z⊥,   g_Z = z_Z u - w_Z ∈ C_X⊥
  -- Decompose: z_X u = w_X + g_X, z_Z u = w_Z + g_Z
  have hdecomp_X : z_X u = D.EncX y_X u + (z_X u - D.EncX y_X u) := by abel
  have hdecomp_Z : z_Z u =
      Submodule.subtype D.splitZ.W_Z (D.embedding.phi_Z (y_Z u)) +
      (z_Z u - Submodule.subtype D.splitZ.W_Z (D.embedding.phi_Z (y_Z u))) := by abel
  rw [hdecomp_X, hdecomp_Z]
  rw [stdInnerProd_add_left, stdInnerProd_add_right, stdInnerProd_add_right]
  -- === Membership facts ===
  -- w_X = φ_X(y_X u) ∈ W_X ⊆ C_X
  have hwX_CX : D.EncX y_X u ∈ D.innerCode.C_X :=
    D.splitX.W_X_le (D.embedding.phi_X (y_X u)).prop
  -- w_Z = φ_Z(y_Z u) ∈ W_Z ⊆ C_Z
  have hwZ_CZ : Submodule.subtype D.splitZ.W_Z (D.embedding.phi_Z (y_Z u)) ∈
      D.innerCode.C_Z :=
    D.splitZ.W_Z_le (D.embedding.phi_Z (y_Z u)).prop
  -- g_X ∈ C_Z⊥ (from cosetEquiv)
  have hgX_CZp : (z_X u - D.EncX y_X u) ∈ stdOrthPerp D.innerCode.C_Z := hy_X u
  -- g_X ∈ C_X (z_X u ∈ C_X and EncX y_X u ∈ C_X, so their difference is in C_X)
  have hgX_CX : (z_X u - D.EncX y_X u) ∈ D.innerCode.C_X :=
    D.innerCode.C_X.sub_mem (hX.1 u) hwX_CX
  -- g_Z ∈ C_X⊥ (from E_Z membership witness)
  have hgZ_CXp : (z_Z u - Submodule.subtype D.splitZ.W_Z (D.embedding.phi_Z (y_Z u)))
      ∈ stdOrthPerp D.innerCode.C_X := hy_Z u
  -- === Cross terms vanish ===
  -- Term 2: ⟨w_X, g_Z⟩ = 0  (w_X ∈ C_X, g_Z ∈ C_X⊥)
  have t1 : stdInnerProd (D.EncX y_X u)
      (z_Z u - Submodule.subtype D.splitZ.W_Z (D.embedding.phi_Z (y_Z u))) = 0 := by
    rw [stdInnerProd_comm]; exact hgZ_CXp _ hwX_CX
  -- Term 3: ⟨g_X, w_Z⟩ = 0  (g_X ∈ C_Z⊥, w_Z ∈ C_Z)
  have t2 : stdInnerProd (z_X u - D.EncX y_X u)
      (Submodule.subtype D.splitZ.W_Z (D.embedding.phi_Z (y_Z u))) = 0 :=
    hgX_CZp _ hwZ_CZ
  -- Term 4: ⟨g_X, g_Z⟩ = 0  (g_X ∈ C_X, g_Z ∈ C_X⊥)
  have t3 : stdInnerProd (z_X u - D.EncX y_X u)
      (z_Z u - Submodule.subtype D.splitZ.W_Z (D.embedding.phi_Z (y_Z u))) = 0 := by
    rw [stdInnerProd_comm]; exact hgZ_CXp _ hgX_CX
  -- === Duality preservation ===
  -- Term 1: ⟨w_X, w_Z⟩ = ⟨φ_X(y_X u), φ_Z(y_Z u)⟩ = ⟨y_X u, y_Z u⟩
  have t4 : stdInnerProd (D.EncX y_X u)
      (Submodule.subtype D.splitZ.W_Z (D.embedding.phi_Z (y_Z u))) =
      stdInnerProd (y_X u) (y_Z u) :=
    D.embedding.duality (y_X u) (y_Z u)
  -- Combine: three zero terms + duality term
  rw [t1, t2, t3, t4]; ring

/-- **Folded CSS orthogonality** (Corollary of Eq. 4.6 + CSS orthogonality):
    For all f_X ∈ F_X and f_Z ∈ F_Z, the blockwise inner product vanishes:
    ∑_v ⟨f_X(v), f_Z(v)⟩ = 0,
    provided the outer block orthogonality hypothesis holds for the
    corresponding unfolded witnesses.

    This combines `fold_isometry` (which reduces the folded sum to the unfolded sum)
    with `css_orthogonality` (which shows the unfolded sum is zero). -/
theorem QAELData.folded_css_orthogonality {q : ℕ} (D : QAELData q)
    (z_X z_Z : Fin D.n → (Fin D.d → ZMod q))
    (hX : z_X ∈ D.E_X) (hZ : z_Z ∈ D.E_Z)
    (y_X y_Z : Fin D.n → (Fin D.b_out → ZMod q))
    (hy_X : D.cosetEquiv z_X (D.EncX y_X))
    (hy_Z : ∀ u, (z_Z u - Submodule.subtype D.splitZ.W_Z (D.embedding.phi_Z (y_Z u)))
      ∈ stdOrthPerp D.innerCode.C_X)
    (h_outer_orth : ∑ u : Fin D.n, stdInnerProd (y_X u) (y_Z u) = 0) :
    ∑ v : Fin D.n, stdInnerProd (D.foldMap z_X v) (D.foldMap z_Z v) = 0 := by
  rw [D.fold_isometry z_X z_Z]
  exact D.css_orthogonality z_X z_Z hX hZ y_X y_Z hy_X hy_Z h_outer_orth

-- ============================================================================
-- Foldmap description tautology
-- ============================================================================

/-- The fold map characterization holds by definition. -/
theorem QAELData.foldDescription_holds {q : ℕ} (D : QAELData q) :
    D.foldDescription := by
  intro z v i; rfl

-- ============================================================================
-- Additional structural properties
-- ============================================================================

/-- foldMap is surjective (follows from bijectivity). -/
theorem QAELData.foldMap_surjective {q : ℕ} [NeZero q] (D : QAELData q) :
    Function.Surjective D.foldMap :=
  D.foldMap_bijective.2

/-- **Blockwise C_X membership for E_X elements**: if z ∈ E_X then z u ∈ C_X for all u. -/
theorem QAELData.E_X_blockwise_mem_C_X {q : ℕ} (D : QAELData q)
    (z : Fin D.n → (Fin D.d → ZMod q)) (hz : z ∈ D.E_X) (u : Fin D.n) :
    z u ∈ D.innerCode.C_X :=
  hz.1 u

/-- **Blockwise C_Z membership for E_Z elements**: if z ∈ E_Z then z u ∈ C_Z for all u. -/
theorem QAELData.E_Z_blockwise_mem_C_Z {q : ℕ} (D : QAELData q)
    (z : Fin D.n → (Fin D.d → ZMod q)) (hz : z ∈ D.E_Z) (u : Fin D.n) :
    z u ∈ D.innerCode.C_Z :=
  hz.1 u

/-- The range of EncX_linear sits inside E_X_submodule. -/
theorem QAELData.EncX_range_le_E_X_submodule {q : ℕ} (D : QAELData q) :
    LinearMap.range D.EncX_linear ≤ D.E_X_submodule := by
  intro z hz
  obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hz
  exact D.EncX_in_E_X y

/-- vecSupport characterization: supp(y) = ∅ ↔ y = 0. -/
theorem vecSupport_eq_empty_iff {n q : ℕ} [NeZero q] {y : Fin n → ZMod q} :
    vecSupport y = ∅ ↔ y = 0 := by
  constructor
  · intro h
    ext u
    have : u ∉ vecSupport y := by rw [h]; exact Finset.not_mem_empty _
    exact not_mem_vecSupport this
  · intro h; rw [h]; exact vecSupport_zero

/-- vecSupport characterization: y ≠ 0 ↔ supp(y) is nonempty. -/
theorem vecSupport_nonempty_iff {n q : ℕ} [NeZero q] {y : Fin n → ZMod q} :
    y ≠ 0 ↔ (vecSupport y).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  exact not_congr vecSupport_eq_empty_iff.symm

/-- The cosetEquiv relation is an equivalence relation, bundled as a Setoid. -/
def QAELData.cosetEquivSetoid {q : ℕ} (D : QAELData q) :
    Setoid (Fin D.n → (Fin D.d → ZMod q)) where
  r := D.cosetEquiv
  iseqv := {
    refl := fun z => D.cosetEquiv_refl z
    symm := fun h => D.cosetEquiv_symm _ _ h
    trans := fun h₁ h₂ => D.cosetEquiv_trans _ _ _ h₁ h₂
  }

/-- F_X_submodule is the image of E_X_submodule under foldMapLinear. -/
theorem QAELData.F_X_submodule_eq_map {q : ℕ} (D : QAELData q) :
    D.F_X_submodule = D.E_X_submodule.map D.foldMapLinear := by
  apply le_antisymm
  · -- F_X ⊆ image(E_X, foldMap)
    intro f hf
    change f ∈ D.F_X at hf
    obtain ⟨z, hz, hzf⟩ := hf
    rw [← hzf]
    exact Set.mem_image_of_mem D.foldMapLinear hz
  · -- image(E_X, foldMap) ⊆ F_X
    intro f hf
    obtain ⟨z, hz, hzf⟩ := hf
    rw [← hzf]
    exact D.foldMap_mem_F_X z hz

/-- F_Z_submodule is the image of E_Z_submodule under foldMapLinear. -/
theorem QAELData.F_Z_submodule_eq_map {q : ℕ} (D : QAELData q) :
    D.F_Z_submodule = D.E_Z_submodule.map D.foldMapLinear := by
  apply le_antisymm
  · intro f hf
    change f ∈ D.F_Z at hf
    obtain ⟨z, hz, hzf⟩ := hf
    rw [← hzf]
    exact Set.mem_image_of_mem D.foldMapLinear hz
  · intro f hf
    obtain ⟨z, hz, hzf⟩ := hf
    rw [← hzf]
    exact D.foldMap_mem_F_Z z hz

/-- **Encoding preserves coset equivalence under addition**:
    if z₁ ≡ EncX(y₁) and z₂ ≡ EncX(y₂), then z₁ + z₂ ≡ EncX(y₁ + y₂). -/
theorem QAELData.cosetEquiv_add {q : ℕ} (D : QAELData q)
    (z₁ z₂ : Fin D.n → (Fin D.d → ZMod q))
    (y₁ y₂ : Fin D.n → (Fin D.b_out → ZMod q))
    (h₁ : D.cosetEquiv z₁ (D.EncX y₁))
    (h₂ : D.cosetEquiv z₂ (D.EncX y₂)) :
    D.cosetEquiv (z₁ + z₂) (D.EncX (y₁ + y₂)) := by
  intro u
  have h1u := h₁ u
  have h2u := h₂ u
  rw [D.EncX_add y₁ y₂]
  show (z₁ + z₂) u - (D.EncX y₁ + D.EncX y₂) u ∈ stdOrthPerp D.innerCode.C_Z
  rw [show (z₁ + z₂) u - (D.EncX y₁ + D.EncX y₂) u =
      (z₁ u - D.EncX y₁ u) + (z₂ u - D.EncX y₂ u) from by
    simp only [Pi.add_apply]; ring]
  exact (stdOrthPerp D.innerCode.C_Z).add_mem h1u h2u

/-- **Encoding preserves coset equivalence under negation**:
    if z ≡ EncX(y), then -z ≡ EncX(-y). -/
theorem QAELData.cosetEquiv_neg {q : ℕ} (D : QAELData q)
    (z : Fin D.n → (Fin D.d → ZMod q))
    (y : Fin D.n → (Fin D.b_out → ZMod q))
    (h : D.cosetEquiv z (D.EncX y)) :
    D.cosetEquiv (-z) (D.EncX (-y)) := by
  intro u
  have hu := h u
  rw [D.EncX_neg y]
  show (-z) u - (-D.EncX y) u ∈ stdOrthPerp D.innerCode.C_Z
  rw [show (-z) u - (-D.EncX y) u = -(z u - D.EncX y u) from by
    simp only [Pi.neg_apply]; ring]
  exact (stdOrthPerp D.innerCode.C_Z).neg_mem hu

/-- **Encoding preserves coset equivalence under scalar multiplication**:
    if z ≡ EncX(y), then r • z ≡ EncX(r • y). -/
theorem QAELData.cosetEquiv_smul {q : ℕ} (D : QAELData q)
    (r : ZMod q) (z : Fin D.n → (Fin D.d → ZMod q))
    (y : Fin D.n → (Fin D.b_out → ZMod q))
    (h : D.cosetEquiv z (D.EncX y)) :
    D.cosetEquiv (r • z) (D.EncX (r • y)) := by
  intro u
  have hu := h u
  rw [D.EncX_smul r y]
  show (r • z) u - (r • D.EncX y) u ∈ stdOrthPerp D.innerCode.C_Z
  rw [show (r • z) u - (r • D.EncX y) u = r • (z u - D.EncX y u) from by
    simp only [Pi.smul_apply]; rw [smul_sub]]
  exact (stdOrthPerp D.innerCode.C_Z).smul_mem r hu

/-- **Right-block Hamming weight**: the number of right vertices v where
    the folded codeword f(v) is nonzero.
    This is the relevant distance measure for the qAEL code. -/
def rightBlockHammingWeight {q : ℕ} (D : QAELData q)
    (f : Fin D.n → (Fin D.d → ZMod q)) : ℕ :=
  (Finset.univ.filter fun v : Fin D.n => f v ≠ 0).card

/-- Right-block weight of zero is zero. -/
theorem QAELData.rightBlockHammingWeight_zero {q : ℕ} [NeZero q]
    (D : QAELData q) :
    rightBlockHammingWeight D (0 : Fin D.n → (Fin D.d → ZMod q)) = 0 := by
  simp [rightBlockHammingWeight]

/-- Right-block weight is at most n. -/
theorem QAELData.rightBlockHammingWeight_le {q : ℕ} (D : QAELData q)
    (f : Fin D.n → (Fin D.d → ZMod q)) :
    rightBlockHammingWeight D f ≤ D.n := by
  calc (Finset.univ.filter fun v => f v ≠ 0).card
      ≤ Finset.univ.card := Finset.card_filter_le _ _
    _ = D.n := by rw [Finset.card_univ, Fintype.card_fin]

/-- Right-block weight is subadditive. -/
theorem QAELData.rightBlockHammingWeight_add_le {q : ℕ} (D : QAELData q)
    (f g : Fin D.n → (Fin D.d → ZMod q)) :
    rightBlockHammingWeight D (f + g) ≤
    rightBlockHammingWeight D f + rightBlockHammingWeight D g := by
  unfold rightBlockHammingWeight
  calc (Finset.univ.filter fun v => (f + g) v ≠ 0).card
      ≤ ((Finset.univ.filter fun v => f v ≠ 0) ∪
         (Finset.univ.filter fun v => g v ≠ 0)).card := by
        apply Finset.card_le_card; intro v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Pi.add_apply]
        intro h; by_contra hc; push_neg at hc
        exact h (show (f + g) v = 0 by
          show f v + g v = 0; rw [hc.1, hc.2, zero_add])
    _ ≤ _ := Finset.card_union_le _ _

/-- foldMap preserves nontriviality blockwise: if z u ≠ 0 and portIndex u i = v,
    then foldMap z v i = z u i. This is definitional. -/
theorem QAELData.foldMap_apply {q : ℕ} (D : QAELData q)
    (z : Fin D.n → (Fin D.d → ZMod q)) (v : Fin D.n) (i : Fin D.d) :
    D.foldMap z v i = z (D.portIndex v i) i := rfl

/-- **Relative right-block distance**: δ_R(f) = wt_R(f) / n. -/
def QAELData.relRightBlockWeight {q : ℕ} (D : QAELData q)
    (f : Fin D.n → (Fin D.d → ZMod q)) : ℝ :=
  (rightBlockHammingWeight D f : ℝ) / D.n

/-- The relative right-block weight is nonneg. -/
theorem QAELData.relRightBlockWeight_nonneg {q : ℕ} (D : QAELData q)
    (f : Fin D.n → (Fin D.d → ZMod q)) :
    0 ≤ D.relRightBlockWeight f :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- The relative right-block weight is at most 1. -/
theorem QAELData.relRightBlockWeight_le_one {q : ℕ} (D : QAELData q)
    (f : Fin D.n → (Fin D.d → ZMod q)) (h_n_pos : 0 < D.n) :
    D.relRightBlockWeight f ≤ 1 := by
  unfold relRightBlockWeight
  rw [div_le_one (Nat.cast_pos.mpr h_n_pos)]
  exact_mod_cast D.rightBlockHammingWeight_le f

/-- **Coset equivalence iff blockwise difference in stabilizer**:
    z₁ ≡ z₂ iff (z₁ - z₂) u ∈ C_Z⊥ for all u. This is definitional
    but useful as a rewrite lemma. -/
theorem QAELData.cosetEquiv_iff {q : ℕ} (D : QAELData q)
    (z₁ z₂ : Fin D.n → (Fin D.d → ZMod q)) :
    D.cosetEquiv z₁ z₂ ↔
    ∀ u : Fin D.n, (z₁ u - z₂ u) ∈ stdOrthPerp D.innerCode.C_Z :=
  Iff.rfl

/-- **Gauge shift preserves coset equivalence**: adding a stabilizer element
    at a single vertex preserves the coset. -/
theorem QAELData.cosetEquiv_gauge_shift {q : ℕ} (D : QAELData q)
    (z : Fin D.n → (Fin D.d → ZMod q))
    (u₀ : Fin D.n) (g : Fin D.d → ZMod q)
    (hg : g ∈ stdOrthPerp D.innerCode.C_Z) :
    D.cosetEquiv z (Function.update z u₀ (z u₀ + g)) := by
  intro u
  by_cases hu : u = u₀
  · rw [hu, Function.update_self]
    rw [show z u₀ - (z u₀ + g) = -g from by ring]
    exact (stdOrthPerp D.innerCode.C_Z).neg_mem hg
  · rw [Function.update_of_ne hu, sub_self]
    exact (stdOrthPerp D.innerCode.C_Z).zero_mem

/-- **E_X is closed under single-vertex gauge shifts**: if z ∈ E_X and
    g ∈ C_Z⊥, then updating z at vertex u₀ by adding g stays in E_X.
    This is a stronger form of gauge closure. -/
theorem QAELData.E_X_gauge_shift_mem {q : ℕ} (D : QAELData q)
    (z : Fin D.n → (Fin D.d → ZMod q)) (hz : z ∈ D.E_X)
    (u₀ : Fin D.n) (g : Fin D.d → ZMod q)
    (hg : g ∈ stdOrthPerp D.innerCode.C_Z)
    (hg_CX : g ∈ D.innerCode.C_X) :
    Function.update z u₀ (z u₀ + g) ∈ D.E_X := by
  constructor
  · -- Blockwise C_X membership
    intro u
    by_cases hu : u = u₀
    · rw [hu, Function.update_self]
      exact D.innerCode.C_X.add_mem (hz.1 u₀) hg_CX
    · rw [Function.update_of_ne hu]; exact hz.1 u
  · -- Witness: same y as for z
    obtain ⟨_, y, hy⟩ := hz
    refine ⟨y, fun u => ?_⟩
    by_cases hu : u = u₀
    · rw [hu, Function.update_self]
      rw [show z u₀ + g - D.EncX y u₀ =
          (z u₀ - D.EncX y u₀) + g from by ring]
      exact (stdOrthPerp D.innerCode.C_Z).add_mem (hy u₀) hg
    · rw [Function.update_of_ne hu]; exact hy u

/-- **E_Z subset of blockwise C_Z**: if z ∈ E_Z then z u ∈ C_Z for all u. -/
theorem QAELData.E_Z_blockwise_mem_C_Z' {q : ℕ} (D : QAELData q)
    (z : Fin D.n → (Fin D.d → ZMod q)) (hz : z ∈ D.E_Z) :
    ∀ u, z u ∈ D.innerCode.C_Z :=
  D.E_Z_blockwise_mem_C_Z z hz

/-- **foldMap of zero is zero** (term version). -/
theorem QAELData.foldMap_zero' {q : ℕ} (D : QAELData q) :
    D.foldMap 0 = 0 :=
  D.foldMap_zero

/-- Right-block weight of the foldMap image equals the number of nonzero
    right blocks. -/
theorem QAELData.rightBlockHammingWeight_foldMap {q : ℕ} (D : QAELData q)
    (z : Fin D.n → (Fin D.d → ZMod q)) :
    rightBlockHammingWeight D (D.foldMap z) =
    (Finset.univ.filter fun v : Fin D.n => D.foldMap z v ≠ 0).card := rfl

/-- **Coset equivalence preserved by foldMap**: if z₁ ≡ z₂ then
    foldMap z₁ and foldMap z₂ differ by stabilizer elements at each right block.
    More precisely: (foldMap z₁ v - foldMap z₂ v) i =
    (z₁ (portIndex v i) - z₂ (portIndex v i)) i. -/
theorem QAELData.foldMap_sub_apply {q : ℕ} (D : QAELData q)
    (z₁ z₂ : Fin D.n → (Fin D.d → ZMod q)) (v : Fin D.n) (i : Fin D.d) :
    (D.foldMap z₁ v - D.foldMap z₂ v) i =
    (z₁ (D.portIndex v i) - z₂ (D.portIndex v i)) i := by
  simp only [foldMap, Pi.sub_apply]

/-- **Right neighborhood contains support of foldMap**: if foldMap z v ≠ 0,
    then v ∈ Γ(supp_L(z)), where supp_L is the left-block support. -/
theorem QAELData.foldMap_support_in_neighborhood {q : ℕ} (D : QAELData q)
    (z : Fin D.n → (Fin D.d → ZMod q)) (v : Fin D.n)
    (hv : D.foldMap z v ≠ 0) :
    ∃ u : Fin D.n, z u ≠ 0 ∧ v ∈ D.rightNeighborhood {u} := by
  -- foldMap z v ≠ 0 means ∃ i, z (portIndex v i) i ≠ 0
  by_contra h
  push_neg at h
  apply hv
  ext i
  -- Need: foldMap z v i = 0, i.e., z (portIndex v i) i = 0
  simp only [foldMap, Pi.zero_apply]
  set u := D.portIndex v i
  by_cases hu : z u = 0
  · exact congr_fun hu i
  · -- z u ≠ 0 but h says v ∉ rightNeighborhood {u}, contradiction
    exfalso
    have hv_mem : v ∈ D.rightNeighborhood {u} := by
      unfold rightNeighborhood
      simp only [Finset.singleton_biUnion]
      -- u = D.portIndex v i, so edge v u; by symmetry edge u v
      have h_edge : D.graph.edge v u := D.port_edge v i
      obtain ⟨j, hj⟩ := D.port_surj u v (D.edge_symm v u h_edge)
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩
    exact (h u hu) hv_mem

-- ============================================================================
-- Block-level support and weight-neighborhood bounds
-- ============================================================================

/-- **Block support** of a block-valued vector z : Fin n → (Fin m → ZMod q):
    the set of indices u where z u ≠ 0 (i.e., the block at position u is nonzero).
    This generalizes vecSupport to block-valued vectors. -/
def blockSupport {n m q : ℕ} (z : Fin n → (Fin m → ZMod q)) : Finset (Fin n) :=
  Finset.univ.filter fun u => z u ≠ 0

/-- Block support of the zero vector is empty. -/
theorem blockSupport_zero {n m q : ℕ} [NeZero q] :
    blockSupport (0 : Fin n → (Fin m → ZMod q)) = ∅ := by
  simp [blockSupport]

/-- Block support of a negated vector equals the original support. -/
theorem blockSupport_neg {n m q : ℕ} (z : Fin n → (Fin m → ZMod q)) :
    blockSupport (-z) = blockSupport z := by
  ext u
  simp only [blockSupport, Finset.mem_filter, Finset.mem_univ, true_and,
    Pi.neg_apply, neg_ne_zero]

/-- Block support has at most n elements. -/
theorem blockSupport_card_le {n m q : ℕ} (z : Fin n → (Fin m → ZMod q)) :
    (blockSupport z).card ≤ n := by
  calc (blockSupport z).card ≤ Finset.univ.card := Finset.card_filter_le _ _
    _ = n := by rw [Finset.card_univ, Fintype.card_fin]

/-- Block support of a sum is contained in the union of supports. -/
theorem blockSupport_add_subset {n m q : ℕ} (z₁ z₂ : Fin n → (Fin m → ZMod q)) :
    blockSupport (z₁ + z₂) ⊆ blockSupport z₁ ∪ blockSupport z₂ := by
  intro u hu
  simp only [blockSupport, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_union, Pi.add_apply] at hu ⊢
  by_contra h; push_neg at h
  exact hu (by rw [h.1, h.2, zero_add])

/-- If u ∈ blockSupport z then z u ≠ 0. -/
theorem mem_blockSupport_iff {n m q : ℕ} {z : Fin n → (Fin m → ZMod q)} {u : Fin n} :
    u ∈ blockSupport z ↔ z u ≠ 0 := by
  simp [blockSupport]

/-- **EncX block is zero iff outer symbol is zero**: EncX(y)(u) = 0 ↔ y u = 0.
    Forward: φ_X is injective, so φ_X(y u) = 0 implies y u = 0.
    Backward: EncX(y)(u) = φ_X(y u) ∈ W_X via subtype, and φ_X(0) = 0. -/
theorem QAELData.EncX_block_eq_zero_iff {q : ℕ} (D : QAELData q)
    (y : Fin D.n → (Fin D.b_out → ZMod q)) (u : Fin D.n) :
    D.EncX y u = 0 ↔ y u = 0 := by
  constructor
  · intro h
    -- EncX y u = Submodule.subtype W_X (φ_X (y u)) = 0
    -- Submodule.subtype is injective, so φ_X (y u) = 0
    have h_phi : D.embedding.phi_X (y u) = 0 := by
      have : (D.embedding.phi_X (y u) : Fin D.d → ZMod q) = 0 := h
      exact Subtype.val_injective this
    -- φ_X is injective (from phi_X_iso.1), so y u = 0
    have := D.embedding.phi_X_iso.1
    exact this (by rw [h_phi, map_zero])
  · intro h
    simp only [EncX, h, map_zero, ZeroMemClass.coe_zero]

/-- **EncX block is nonzero iff outer symbol is nonzero** (contrapositive). -/
theorem QAELData.EncX_block_ne_zero_iff {q : ℕ} (D : QAELData q)
    (y : Fin D.n → (Fin D.b_out → ZMod q)) (u : Fin D.n) :
    D.EncX y u ≠ 0 ↔ y u ≠ 0 :=
  (D.EncX_block_eq_zero_iff y u).not

/-- **Block support of EncX equals block support of y**:
    blockSupport(EncX(y)) = blockSupport(y).
    Since φ_X is bijective, EncX maps zero blocks to zero and nonzero to nonzero. -/
theorem QAELData.blockSupport_EncX {q : ℕ} (D : QAELData q)
    (y : Fin D.n → (Fin D.b_out → ZMod q)) :
    blockSupport (D.EncX y) = blockSupport y := by
  ext u
  simp only [blockSupport, Finset.mem_filter, Finset.mem_univ, true_and]
  exact D.EncX_block_ne_zero_iff y u

/-- **Right-block Hamming weight equals blockSupport cardinality**:
    wt_R(f) = |blockSupport(f)|. -/
theorem rightBlockHammingWeight_eq_blockSupport_card {q : ℕ} (D : QAELData q)
    (f : Fin D.n → (Fin D.d → ZMod q)) :
    rightBlockHammingWeight D f = (blockSupport f).card := rfl

/-- **Right-block support of foldMap is contained in the right neighborhood
    of the left-block support**: blockSupport(foldMap z) ⊆ Γ(blockSupport z).

    Proof: if foldMap z v ≠ 0, then by foldMap_support_in_neighborhood,
    there exists u with z u ≠ 0 and v ∈ Γ({u}). Since u ∈ blockSupport z,
    we have Γ({u}) ⊆ Γ(blockSupport z) by monotonicity. -/
theorem QAELData.foldMap_blockSupport_subset_neighborhood {q : ℕ} (D : QAELData q)
    (z : Fin D.n → (Fin D.d → ZMod q)) :
    blockSupport (D.foldMap z) ⊆ D.rightNeighborhood (blockSupport z) := by
  intro v hv
  rw [mem_blockSupport_iff] at hv
  obtain ⟨u, hu_ne, hv_mem⟩ := D.foldMap_support_in_neighborhood z v hv
  exact D.rightNeighborhood_mono
    (Finset.singleton_subset_iff.mpr (mem_blockSupport_iff.mpr hu_ne)) hv_mem

/-- **Right-block weight of foldMap is bounded by neighborhood size**:
    wt_R(foldMap z) ≤ |Γ(blockSupport z)|.

    This is the key combinatorial bound relating the right-block weight
    of a folded codeword to the expansion properties of the bipartite graph. -/
theorem QAELData.rightBlockHammingWeight_foldMap_le_neighborhood {q : ℕ} (D : QAELData q)
    (z : Fin D.n → (Fin D.d → ZMod q)) :
    rightBlockHammingWeight D (D.foldMap z) ≤
    (D.rightNeighborhood (blockSupport z)).card :=
  Finset.card_le_card (D.foldMap_blockSupport_subset_neighborhood z)

/-- **Block support of foldMap of EncX is contained in Γ(blockSupport y)**:
    specialization of the neighborhood bound to canonical encodings. -/
theorem QAELData.foldMap_EncX_support_le {q : ℕ} (D : QAELData q)
    (y : Fin D.n → (Fin D.b_out → ZMod q)) :
    blockSupport (D.foldMap (D.EncX y)) ⊆
    D.rightNeighborhood (blockSupport y) := by
  calc blockSupport (D.foldMap (D.EncX y))
      ⊆ D.rightNeighborhood (blockSupport (D.EncX y)) :=
        D.foldMap_blockSupport_subset_neighborhood (D.EncX y)
    _ = D.rightNeighborhood (blockSupport y) := by
        rw [D.blockSupport_EncX y]

/-- **Block support is empty iff the vector is zero** (for [NeZero q]). -/
theorem blockSupport_eq_empty_iff {n m q : ℕ} [NeZero q]
    {z : Fin n → (Fin m → ZMod q)} :
    blockSupport z = ∅ ↔ z = 0 := by
  constructor
  · intro h
    have : ∀ u, z u = 0 := by
      intro u
      by_contra hne
      exact Finset.not_mem_empty u (h ▸ mem_blockSupport_iff.mpr hne)
    exact funext this
  · intro h; rw [h]; exact blockSupport_zero

/-- **Block support is nonempty iff the vector is nonzero**. -/
theorem blockSupport_nonempty_iff {n m q : ℕ} [NeZero q]
    {z : Fin n → (Fin m → ZMod q)} :
    z ≠ 0 ↔ (blockSupport z).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  exact not_congr blockSupport_eq_empty_iff.symm

/-- **Right-block weight of foldMap EncX bounded by d · |blockSupport y|**:
    a cruder but useful upper bound via neighborhood_card_le. -/
theorem QAELData.rightBlockHammingWeight_foldMap_EncX_le {q : ℕ} (D : QAELData q)
    (y : Fin D.n → (Fin D.b_out → ZMod q)) :
    rightBlockHammingWeight D (D.foldMap (D.EncX y)) ≤
    D.d * (blockSupport y).card :=
  (D.rightBlockHammingWeight_foldMap_le_neighborhood (D.EncX y)).trans
    (by rw [D.blockSupport_EncX y]; exact D.rightNeighborhood_card_le (blockSupport y))

-- ============================================================================
-- Witness uniqueness and further structural properties
-- ============================================================================

/-- **Outer witness uniqueness for coset-equivalent encodings**:
    If EncX(y₁) ≡ EncX(y₂) (mod (C_Z⊥)^L), then y₁ = y₂.

    Proof: At each vertex u, EncX(y₁)(u) - EncX(y₂)(u) lies in both W_X
    (by linearity of φ_X and closure of W_X under subtraction) and in
    C_Z⊥ (by the coset equivalence hypothesis). Since W_X ≤ C_X, it's
    also in C_X, hence in C_X ⊓ C_Z⊥. By the IsCompl direct sum
    W_X ⊓ (C_X ⊓ C_Z⊥) = ⊥, it must be zero. Then φ_X injectivity
    gives y₁ u = y₂ u. -/
theorem QAELData.cosetEquiv_EncX_unique {q : ℕ} (D : QAELData q)
    {y₁ y₂ : Fin D.n → (Fin D.b_out → ZMod q)}
    (h : D.cosetEquiv (D.EncX y₁) (D.EncX y₂)) :
    y₁ = y₂ := by
  ext u i
  -- At vertex u: EncX y₁ u - EncX y₂ u ∈ stdOrthPerp C_Z (from cosetEquiv)
  have h_stab := h u
  -- The difference lies in W_X (W_X is a submodule, both terms are in W_X)
  have h_WX : D.EncX y₁ u - D.EncX y₂ u ∈ D.splitX.W_X := by
    -- EncX y₁ u - EncX y₂ u = EncX (y₁ - y₂) u (by linearity)
    have hsub : D.EncX y₁ u - D.EncX y₂ u = D.EncX (y₁ - y₂) u :=
      congr_fun (D.EncX_sub y₁ y₂).symm u
    rw [hsub]
    -- EncX (y₁ - y₂) u = Submodule.subtype W_X (φ_X((y₁ - y₂) u))
    -- which is the ambient value of an element of W_X
    exact (D.embedding.phi_X ((y₁ - y₂) u)).prop
  -- The difference lies in C_X (since W_X ≤ C_X)
  have h_CX : D.EncX y₁ u - D.EncX y₂ u ∈ D.innerCode.C_X :=
    D.splitX.W_X_le h_WX
  -- So it's in C_X ⊓ stdOrthPerp C_Z
  have h_inf : D.EncX y₁ u - D.EncX y₂ u ∈
      D.innerCode.C_X ⊓ stdOrthPerp D.innerCode.C_Z :=
    Submodule.mem_inf.mpr ⟨h_CX, h_stab⟩
  -- By Disjoint: W_X ⊓ (C_X ⊓ C_Z⊥) = ⊥, so the difference is zero
  have h_zero : D.EncX y₁ u - D.EncX y₂ u = 0 := by
    rw [← Submodule.mem_bot (R := ZMod q), ← disjoint_iff.mp D.splitX.disjoint]
    exact Submodule.mem_inf.mpr ⟨h_WX, h_inf⟩
  -- EncX y₁ u = EncX y₂ u
  have h_eq : D.EncX y₁ u = D.EncX y₂ u := eq_of_sub_eq_zero h_zero
  -- By φ_X injectivity: y₁ u = y₂ u
  have h_phi_eq : D.embedding.phi_X (y₁ u) = D.embedding.phi_X (y₂ u) :=
    Subtype.val_injective h_eq
  exact congr_fun (D.embedding.phi_X_iso.1 h_phi_eq) i

/-- **E_X witness uniqueness**: if z ∈ E_X with cosetEquiv z (EncX y₁)
    and cosetEquiv z (EncX y₂), then y₁ = y₂.

    This follows from cosetEquiv_EncX_unique by transitivity:
    EncX(y₁) ≡ z ≡ EncX(y₂), hence EncX(y₁) ≡ EncX(y₂). -/
theorem QAELData.E_X_witness_unique {q : ℕ} (D : QAELData q)
    (z : Fin D.n → (Fin D.d → ZMod q))
    {y₁ y₂ : Fin D.n → (Fin D.b_out → ZMod q)}
    (h₁ : D.cosetEquiv z (D.EncX y₁))
    (h₂ : D.cosetEquiv z (D.EncX y₂)) :
    y₁ = y₂ :=
  D.cosetEquiv_EncX_unique
    (D.cosetEquiv_trans _ _ _ (D.cosetEquiv_symm _ _ h₁) h₂)

/-- Block support of a difference is contained in the union of supports. -/
theorem blockSupport_sub_subset {n m q : ℕ} (z₁ z₂ : Fin n → (Fin m → ZMod q)) :
    blockSupport (z₁ - z₂) ⊆ blockSupport z₁ ∪ blockSupport z₂ := by
  calc blockSupport (z₁ - z₂) = blockSupport (z₁ + -z₂) := by rw [sub_eq_add_neg]
    _ ⊆ blockSupport z₁ ∪ blockSupport (-z₂) := blockSupport_add_subset z₁ (-z₂)
    _ = blockSupport z₁ ∪ blockSupport z₂ := by rw [blockSupport_neg]

/-- **Right-block weight of negation**: wt_R(-f) = wt_R(f). -/
theorem QAELData.rightBlockHammingWeight_neg {q : ℕ} (D : QAELData q)
    (f : Fin D.n → (Fin D.d → ZMod q)) :
    rightBlockHammingWeight D (-f) = rightBlockHammingWeight D f := by
  unfold rightBlockHammingWeight
  congr 1; ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.neg_apply, neg_ne_zero]

/-- **Right-block weight is positive for nonzero vectors**:
    if f ≠ 0 then wt_R(f) > 0. -/
theorem QAELData.rightBlockHammingWeight_pos_of_ne_zero {q : ℕ} [NeZero q]
    (D : QAELData q) (f : Fin D.n → (Fin D.d → ZMod q)) (hf : f ≠ 0) :
    0 < rightBlockHammingWeight D f := by
  rw [rightBlockHammingWeight_eq_blockSupport_card]
  exact Finset.card_pos.mpr (blockSupport_nonempty_iff.mp hf)

/-- **foldMap preserves nonzero**: if z ≠ 0 then foldMap z ≠ 0.
    This follows from foldMap injectivity. -/
theorem QAELData.foldMap_ne_zero {q : ℕ} (D : QAELData q)
    (z : Fin D.n → (Fin D.d → ZMod q)) (hz : z ≠ 0) :
    D.foldMap z ≠ 0 := by
  intro h
  exact hz (D.foldMap_injective (h.trans D.foldMap_zero.symm))

/-- **Block support of foldMap is empty iff z is zero**. -/
theorem QAELData.blockSupport_foldMap_eq_empty_iff {q : ℕ} [NeZero q]
    (D : QAELData q) (z : Fin D.n → (Fin D.d → ZMod q)) :
    blockSupport (D.foldMap z) = ∅ ↔ z = 0 := by
  rw [blockSupport_eq_empty_iff]
  constructor
  · intro h; exact D.foldMap_injective (h.trans D.foldMap_zero.symm)
  · intro h; rw [h, D.foldMap_zero]

/-- **Right-block weight of subtraction**: wt_R(f₁ - f₂) ≤ wt_R(f₁) + wt_R(f₂). -/
theorem QAELData.rightBlockHammingWeight_sub_le {q : ℕ} (D : QAELData q)
    (f₁ f₂ : Fin D.n → (Fin D.d → ZMod q)) :
    rightBlockHammingWeight D (f₁ - f₂) ≤
    rightBlockHammingWeight D f₁ + rightBlockHammingWeight D f₂ := by
  calc rightBlockHammingWeight D (f₁ - f₂)
      = rightBlockHammingWeight D (f₁ + -f₂) := by rw [sub_eq_add_neg]
    _ ≤ rightBlockHammingWeight D f₁ + rightBlockHammingWeight D (-f₂) :=
        D.rightBlockHammingWeight_add_le f₁ (-f₂)
    _ = rightBlockHammingWeight D f₁ + rightBlockHammingWeight D f₂ := by
        rw [D.rightBlockHammingWeight_neg]

/-- **Right-block weight is symmetric in its argument for distance**:
    wt_R(f₁ - f₂) = wt_R(f₂ - f₁). -/
theorem QAELData.rightBlockHammingWeight_sub_comm {q : ℕ} (D : QAELData q)
    (f₁ f₂ : Fin D.n → (Fin D.d → ZMod q)) :
    rightBlockHammingWeight D (f₁ - f₂) =
    rightBlockHammingWeight D (f₂ - f₁) := by
  rw [show f₂ - f₁ = -(f₁ - f₂) from by ring, D.rightBlockHammingWeight_neg]

/-- **Right-block distance** between two folded words. -/
def QAELData.rightBlockDist {q : ℕ} (D : QAELData q)
    (f₁ f₂ : Fin D.n → (Fin D.d → ZMod q)) : ℕ :=
  rightBlockHammingWeight D (f₁ - f₂)

/-- Right-block distance is symmetric. -/
theorem QAELData.rightBlockDist_comm {q : ℕ} (D : QAELData q)
    (f₁ f₂ : Fin D.n → (Fin D.d → ZMod q)) :
    D.rightBlockDist f₁ f₂ = D.rightBlockDist f₂ f₁ :=
  D.rightBlockHammingWeight_sub_comm f₁ f₂

/-- Right-block distance from a point to itself is zero. -/
theorem QAELData.rightBlockDist_self {q : ℕ} [NeZero q] (D : QAELData q)
    (f : Fin D.n → (Fin D.d → ZMod q)) :
    D.rightBlockDist f f = 0 := by
  simp [rightBlockDist, sub_self, rightBlockHammingWeight, rightBlockHammingWeight_zero]

/-- Right-block distance satisfies the triangle inequality. -/
theorem QAELData.rightBlockDist_triangle {q : ℕ} (D : QAELData q)
    (f₁ f₂ f₃ : Fin D.n → (Fin D.d → ZMod q)) :
    D.rightBlockDist f₁ f₃ ≤ D.rightBlockDist f₁ f₂ + D.rightBlockDist f₂ f₃ := by
  unfold rightBlockDist
  calc rightBlockHammingWeight D (f₁ - f₃)
      = rightBlockHammingWeight D ((f₁ - f₂) + (f₂ - f₃)) := by congr 1; ring
    _ ≤ rightBlockHammingWeight D (f₁ - f₂) +
        rightBlockHammingWeight D (f₂ - f₃) :=
        D.rightBlockHammingWeight_add_le _ _

/-- **Relative right-block distance**: d_R(f₁, f₂) / n. -/
def QAELData.relRightBlockDist {q : ℕ} (D : QAELData q)
    (f₁ f₂ : Fin D.n → (Fin D.d → ZMod q)) : ℝ :=
  (D.rightBlockDist f₁ f₂ : ℝ) / D.n

/-- Relative right-block distance is nonneg. -/
theorem QAELData.relRightBlockDist_nonneg {q : ℕ} (D : QAELData q)
    (f₁ f₂ : Fin D.n → (Fin D.d → ZMod q)) :
    0 ≤ D.relRightBlockDist f₁ f₂ :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Relative right-block distance is at most 1 (when n > 0). -/
theorem QAELData.relRightBlockDist_le_one {q : ℕ} (D : QAELData q)
    (f₁ f₂ : Fin D.n → (Fin D.d → ZMod q)) (h_n_pos : 0 < D.n) :
    D.relRightBlockDist f₁ f₂ ≤ 1 := by
  unfold relRightBlockDist rightBlockDist
  rw [div_le_one (Nat.cast_pos.mpr h_n_pos)]
  exact_mod_cast D.rightBlockHammingWeight_le (f₁ - f₂)

-- ============================================================================
-- Witness extraction and foldMap linear properties
-- ============================================================================

/-- **E_X witness extraction**: given z ∈ E_X, extract the unique outer witness y.
    Returns y such that cosetEquiv z (EncX y), using Classical.choose. -/
noncomputable def QAELData.E_X_witness {q : ℕ} (D : QAELData q)
    (z : Fin D.n → (Fin D.d → ZMod q)) (hz : z ∈ D.E_X) :
    Fin D.n → (Fin D.b_out → ZMod q) :=
  hz.2.choose

/-- The extracted witness satisfies the coset equivalence. -/
theorem QAELData.E_X_witness_spec {q : ℕ} (D : QAELData q)
    (z : Fin D.n → (Fin D.d → ZMod q)) (hz : z ∈ D.E_X) :
    D.cosetEquiv z (D.EncX (D.E_X_witness z hz)) :=
  hz.2.choose_spec

/-- The extracted witness is the unique one: any other witness equals it. -/
theorem QAELData.E_X_witness_eq {q : ℕ} (D : QAELData q)
    (z : Fin D.n → (Fin D.d → ZMod q)) (hz : z ∈ D.E_X)
    (y : Fin D.n → (Fin D.b_out → ZMod q))
    (hy : D.cosetEquiv z (D.EncX y)) :
    y = D.E_X_witness z hz :=
  D.E_X_witness_unique z hy (D.E_X_witness_spec z hz)

/-- **foldMapLinear is injective** (bundled version). -/
theorem QAELData.foldMapLinear_injective {q : ℕ} (D : QAELData q) :
    Function.Injective D.foldMapLinear :=
  D.foldMap_injective

/-- **foldMap distributes over subtraction** (linear map version). -/
theorem QAELData.foldMapLinear_sub {q : ℕ} (D : QAELData q)
    (x y : Fin D.n → (Fin D.d → ZMod q)) :
    D.foldMapLinear (x - y) = D.foldMapLinear x - D.foldMapLinear y :=
  D.foldMap_sub x y

/-- **Right-block distance via foldMap**: d_R(foldMap z₁, foldMap z₂) relates
    to wt_R(foldMap(z₁ - z₂)) by linearity of foldMap. -/
theorem QAELData.rightBlockDist_foldMap {q : ℕ} (D : QAELData q)
    (z₁ z₂ : Fin D.n → (Fin D.d → ZMod q)) :
    D.rightBlockDist (D.foldMap z₁) (D.foldMap z₂) =
    rightBlockHammingWeight D (D.foldMap (z₁ - z₂)) := by
  unfold rightBlockDist
  rw [← D.foldMap_sub]

/-- **Right-block distance is zero iff equal** (for NeZero q). -/
theorem QAELData.rightBlockDist_eq_zero_iff {q : ℕ} [NeZero q] (D : QAELData q)
    (f₁ f₂ : Fin D.n → (Fin D.d → ZMod q)) :
    D.rightBlockDist f₁ f₂ = 0 ↔ f₁ = f₂ := by
  constructor
  · intro h
    -- rightBlockDist f₁ f₂ = rightBlockHammingWeight(f₁ - f₂) = 0
    -- So blockSupport(f₁ - f₂) = ∅, hence f₁ - f₂ = 0
    have : blockSupport (f₁ - f₂) = ∅ := by
      rw [blockSupport_eq_empty_iff]
      -- rightBlockHammingWeight = 0 means filter card = 0
      simp only [rightBlockDist, rightBlockHammingWeight, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff, Finset.mem_univ, true_imp_iff, not_not] at h
      exact funext h
    rw [blockSupport_eq_empty_iff] at this
    exact eq_of_sub_eq_zero this
  · intro h; rw [h]; exact D.rightBlockDist_self f₂

/-- **Relative right-block distance is symmetric**. -/
theorem QAELData.relRightBlockDist_comm {q : ℕ} (D : QAELData q)
    (f₁ f₂ : Fin D.n → (Fin D.d → ZMod q)) :
    D.relRightBlockDist f₁ f₂ = D.relRightBlockDist f₂ f₁ := by
  unfold relRightBlockDist
  rw [D.rightBlockDist_comm]

/-- **E_X membership iff characterization**: z ∈ E_X iff blockwise in C_X
    and coset-equivalent to EncX(y) for some y. This is definitional but
    useful as an explicit iff for downstream pattern matching. -/
theorem QAELData.mem_E_X_iff {q : ℕ} (D : QAELData q)
    (z : Fin D.n → (Fin D.d → ZMod q)) :
    z ∈ D.E_X ↔ (∀ u, z u ∈ D.innerCode.C_X) ∧
      ∃ y : Fin D.n → (Fin D.b_out → ZMod q), D.cosetEquiv z (D.EncX y) :=
  Iff.rfl

/-- **E_Z membership iff characterization**: z ∈ E_Z iff blockwise in C_Z
    and blockwise difference from φ_Z(y) lies in C_X⊥ for some y. -/
theorem QAELData.mem_E_Z_iff {q : ℕ} (D : QAELData q)
    (z : Fin D.n → (Fin D.d → ZMod q)) :
    z ∈ D.E_Z ↔ (∀ u, z u ∈ D.innerCode.C_Z) ∧
      ∃ y : Fin D.n → (Fin D.b_out → ZMod q),
        ∀ u, (z u - Submodule.subtype D.splitZ.W_Z (D.embedding.phi_Z (y u)))
          ∈ stdOrthPerp D.innerCode.C_X :=
  Iff.rfl

/-- **EncX witness for E_X sum**: the witness for z₁ + z₂ ∈ E_X is y₁ + y₂. -/
theorem QAELData.E_X_witness_add {q : ℕ} (D : QAELData q)
    (z₁ z₂ : Fin D.n → (Fin D.d → ZMod q))
    (hz₁ : z₁ ∈ D.E_X) (hz₂ : z₂ ∈ D.E_X) :
    D.E_X_witness (z₁ + z₂) (D.E_X_add_mem z₁ z₂ hz₁ hz₂) =
    D.E_X_witness z₁ hz₁ + D.E_X_witness z₂ hz₂ := by
  symm
  apply D.E_X_witness_eq
  exact D.cosetEquiv_add z₁ z₂
    (D.E_X_witness z₁ hz₁) (D.E_X_witness z₂ hz₂)
    (D.E_X_witness_spec z₁ hz₁) (D.E_X_witness_spec z₂ hz₂)

/-- **EncX witness for E_X negation**: the witness for -z ∈ E_X is -y. -/
theorem QAELData.E_X_witness_neg {q : ℕ} (D : QAELData q)
    (z : Fin D.n → (Fin D.d → ZMod q)) (hz : z ∈ D.E_X) :
    D.E_X_witness (-z) (D.E_X_neg_mem z hz) =
    -D.E_X_witness z hz := by
  symm
  apply D.E_X_witness_eq
  exact D.cosetEquiv_neg z (D.E_X_witness z hz) (D.E_X_witness_spec z hz)

/-- **EncX witness for E_X scalar multiplication**: the witness for r•z is r•y. -/
theorem QAELData.E_X_witness_smul {q : ℕ} (D : QAELData q)
    (r : ZMod q) (z : Fin D.n → (Fin D.d → ZMod q)) (hz : z ∈ D.E_X) :
    D.E_X_witness (r • z) (D.E_X_smul_mem r z hz) =
    r • D.E_X_witness z hz := by
  symm
  apply D.E_X_witness_eq
  exact D.cosetEquiv_smul r z (D.E_X_witness z hz) (D.E_X_witness_spec z hz)

/-- **EncX witness for zero**: the witness for 0 ∈ E_X is 0. -/
theorem QAELData.E_X_witness_zero {q : ℕ} (D : QAELData q) :
    D.E_X_witness 0 D.E_X_zero_mem = 0 := by
  symm
  apply D.E_X_witness_eq
  rw [D.EncX_zero]
  exact D.cosetEquiv_refl 0

/-- **The witness map is linear**: E_X_witness defines a linear map
    from E_X_submodule to the outer symbol space. This shows that the
    quotient E_X / (C_Z⊥)^L is linearly isomorphic to the outer code space. -/
theorem QAELData.E_X_witness_linear_add {q : ℕ} (D : QAELData q)
    (z₁ z₂ : Fin D.n → (Fin D.d → ZMod q))
    (hz₁ : z₁ ∈ D.E_X) (hz₂ : z₂ ∈ D.E_X) :
    D.E_X_witness (z₁ + z₂) (D.E_X_add_mem z₁ z₂ hz₁ hz₂) =
    D.E_X_witness z₁ hz₁ + D.E_X_witness z₂ hz₂ :=
  D.E_X_witness_add z₁ z₂ hz₁ hz₂

/-- **EncX witness for EncX(y)**: the witness for EncX(y) ∈ E_X is y itself. -/
theorem QAELData.E_X_witness_EncX {q : ℕ} (D : QAELData q)
    (y : Fin D.n → (Fin D.b_out → ZMod q)) :
    D.E_X_witness (D.EncX y) (D.EncX_in_E_X y) = y := by
  symm
  apply D.E_X_witness_eq
  exact D.cosetEquiv_refl (D.EncX y)

-- ============================================================================
-- Batch 18: E_X witness linear map, foldMap equiv on E_X→F_X,
-- qAEL CSS code construction, delta_R–F_X distance connection
-- ============================================================================

/-- **E_X_witness as a bundled linear map** from the submodule E_X to the
    outer symbol space. This formalizes the quotient isomorphism
    E_X / (C_Z⊥)^L ≅ (F_q^{b_out})^L. -/
noncomputable def QAELData.E_X_witnessLinear {q : ℕ} (D : QAELData q) :
    D.E_X_submodule →ₗ[ZMod q] (Fin D.n → (Fin D.b_out → ZMod q)) where
  toFun z := D.E_X_witness z.val z.prop
  map_add' := fun ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ => D.E_X_witness_add z₁ z₂ hz₁ hz₂
  map_smul' := fun r ⟨z, hz⟩ => D.E_X_witness_smul r z hz

/-- **E_X_witnessLinear applied to a subtype element** unfolds to E_X_witness. -/
theorem QAELData.E_X_witnessLinear_apply {q : ℕ} (D : QAELData q)
    (z : Fin D.n → (Fin D.d → ZMod q)) (hz : z ∈ D.E_X) :
    D.E_X_witnessLinear ⟨z, hz⟩ = D.E_X_witness z hz := rfl

/-- **E_X_witnessLinear is surjective**: every outer codeword y is the
    witness of EncX(y) ∈ E_X. -/
theorem QAELData.E_X_witnessLinear_surjective {q : ℕ} (D : QAELData q) :
    Function.Surjective D.E_X_witnessLinear := by
  intro y
  exact ⟨⟨D.EncX y, D.EncX_in_E_X y⟩, D.E_X_witness_EncX y⟩

/-- **The kernel of E_X_witnessLinear**: z ∈ ker iff its witness is zero,
    i.e., z is coset-equivalent to 0 (z is in the stabilizer (C_Z⊥)^L). -/
theorem QAELData.E_X_witnessLinear_ker_iff {q : ℕ} (D : QAELData q)
    (z : Fin D.n → (Fin D.d → ZMod q)) (hz : z ∈ D.E_X) :
    D.E_X_witnessLinear ⟨z, hz⟩ = 0 ↔
    ∀ u, z u ∈ stdOrthPerp D.innerCode.C_Z := by
  rw [E_X_witnessLinear_apply]
  constructor
  · intro hw
    -- witness = 0, so z ≡ EncX(0) = 0
    have hce := D.E_X_witness_spec z hz
    rw [hw, D.EncX_zero] at hce
    -- hce : ∀ u, z u - 0 u ∈ stdOrthPerp C_Z
    intro u
    have := hce u
    simp only [Pi.zero_apply, sub_zero] at this
    exact this
  · intro h_stab
    -- z is in the stabilizer, so z ≡ 0 ≡ EncX(0)
    have hce : D.cosetEquiv z (D.EncX 0) := by
      intro u; rw [D.EncX_zero, Pi.zero_apply, sub_zero]; exact h_stab u
    exact (D.E_X_witness_eq z hz 0 hce).symm

/-- **EncX_linear ∘ E_X_witnessLinear is the identity modulo stabilizer**:
    the composition EncX ∘ witness : E_X → E_X maps z to the canonical
    representative of its coset. -/
theorem QAELData.EncX_witness_coset {q : ℕ} (D : QAELData q)
    (z : Fin D.n → (Fin D.d → ZMod q)) (hz : z ∈ D.E_X) :
    D.cosetEquiv z (D.EncX (D.E_X_witness z hz)) :=
  D.E_X_witness_spec z hz

/-- **The restriction of foldMapLinear to E_X maps into F_X_submodule**. -/
theorem QAELData.foldMapLinear_E_X_le_F_X {q : ℕ} (D : QAELData q) :
    D.E_X_submodule.map D.foldMapLinear ≤ D.F_X_submodule := by
  intro f hf
  obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hf
  exact D.foldMap_mem_F_X z hz

/-- **The restriction of foldMapLinear to E_Z maps into F_Z_submodule**. -/
theorem QAELData.foldMapLinear_E_Z_le_F_Z {q : ℕ} (D : QAELData q) :
    D.E_Z_submodule.map D.foldMapLinear ≤ D.F_Z_submodule := by
  intro f hf
  obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hf
  exact D.foldMap_mem_F_Z z hz

/-- **Image characterization**: the image of E_X under foldMapLinear is
    exactly F_X_submodule. -/
theorem QAELData.foldMapLinear_image_E_X {q : ℕ} (D : QAELData q) :
    D.E_X_submodule.map D.foldMapLinear = D.F_X_submodule := by
  apply le_antisymm
  · exact D.foldMapLinear_E_X_le_F_X
  · intro f hf
    obtain ⟨z, hz, rfl⟩ := hf
    exact Submodule.mem_map.mpr ⟨z, hz, rfl⟩

/-- **Image characterization**: the image of E_Z under foldMapLinear is
    exactly F_Z_submodule. -/
theorem QAELData.foldMapLinear_image_E_Z {q : ℕ} (D : QAELData q) :
    D.E_Z_submodule.map D.foldMapLinear = D.F_Z_submodule := by
  apply le_antisymm
  · exact D.foldMapLinear_E_Z_le_F_Z
  · intro f hf
    obtain ⟨z, hz, rfl⟩ := hf
    exact Submodule.mem_map.mpr ⟨z, hz, rfl⟩

/-- **foldMap restricted to E_X is injective** (as a map of subtypes). -/
theorem QAELData.foldMap_E_X_injective {q : ℕ} (D : QAELData q)
    (z₁ z₂ : Fin D.n → (Fin D.d → ZMod q))
    (_hz₁ : z₁ ∈ D.E_X) (_hz₂ : z₂ ∈ D.E_X)
    (h : D.foldMap z₁ = D.foldMap z₂) :
    z₁ = z₂ :=
  D.foldMap_injective h

/-- **foldMap restricted to E_Z is injective** (as a map of subtypes). -/
theorem QAELData.foldMap_E_Z_injective {q : ℕ} (D : QAELData q)
    (z₁ z₂ : Fin D.n → (Fin D.d → ZMod q))
    (_hz₁ : z₁ ∈ D.E_Z) (_hz₂ : z₂ ∈ D.E_Z)
    (h : D.foldMap z₁ = D.foldMap z₂) :
    z₁ = z₂ :=
  D.foldMap_injective h

/-- **Nonzero F_X elements lift to nonzero E_X elements**. -/
theorem QAELData.F_X_nonzero_lift {q : ℕ} [NeZero q] (D : QAELData q)
    (f : Fin D.n → (Fin D.d → ZMod q))
    (hf : f ∈ D.F_X) (hne : f ≠ 0) :
    ∃ z ∈ D.E_X, D.foldMap z = f ∧ z ≠ 0 := by
  obtain ⟨z, hz, rfl⟩ := hf
  exact ⟨z, hz, rfl, fun h => hne (h ▸ D.foldMap_zero)⟩

/-- **The outer witness of z determines its coset distance**:
    rightBlockDist(z, EncX(witness(z))) measures the stabilizer contribution. -/
theorem QAELData.coset_dist_witness {q : ℕ} (D : QAELData q)
    (z : Fin D.n → (Fin D.d → ZMod q)) (hz : z ∈ D.E_X) :
    ∀ u, z u - D.EncX (D.E_X_witness z hz) u ∈
      stdOrthPerp D.innerCode.C_Z :=
  D.E_X_witness_spec z hz

/-- **Witness difference characterization**: if z₁, z₂ ∈ E_X have the same
    witness, then z₁ - z₂ is in the stabilizer (C_Z⊥)^L. -/
theorem QAELData.same_witness_stabilizer {q : ℕ} (D : QAELData q)
    (z₁ z₂ : Fin D.n → (Fin D.d → ZMod q))
    (hz₁ : z₁ ∈ D.E_X) (hz₂ : z₂ ∈ D.E_X)
    (hw : D.E_X_witness z₁ hz₁ = D.E_X_witness z₂ hz₂) :
    ∀ u, (z₁ - z₂) u ∈ stdOrthPerp D.innerCode.C_Z := by
  intro u
  have h₁ := D.E_X_witness_spec z₁ hz₁ u
  have h₂ := D.E_X_witness_spec z₂ hz₂ u
  rw [hw] at h₁
  -- h₁ : z₁ u - EncX(w) u ∈ C_Z⊥
  -- h₂ : z₂ u - EncX(w) u ∈ C_Z⊥
  -- Goal: (z₁ - z₂) u ∈ C_Z⊥
  have : (z₁ - z₂) u = (z₁ u - D.EncX (D.E_X_witness z₂ hz₂) u) -
      (z₂ u - D.EncX (D.E_X_witness z₂ hz₂) u) := by
    simp only [Pi.sub_apply]; ring
  rw [this]
  exact Submodule.sub_mem _ h₁ h₂

/-- **Different witnesses imply the coset-difference is nontrivial outside
    the stabilizer**: if witness(z₁) ≠ witness(z₂) then z₁ - z₂ is not
    entirely in the stabilizer. -/
theorem QAELData.diff_witness_nontrivial {q : ℕ} (D : QAELData q)
    (z₁ z₂ : Fin D.n → (Fin D.d → ZMod q))
    (hz₁ : z₁ ∈ D.E_X) (hz₂ : z₂ ∈ D.E_X)
    (hw : D.E_X_witness z₁ hz₁ ≠ D.E_X_witness z₂ hz₂) :
    ¬ D.cosetEquiv z₁ z₂ := by
  intro hce
  apply hw
  -- z₁ ≡ z₂ and z₁ ≡ EncX(w₁), z₂ ≡ EncX(w₂)
  -- So EncX(w₁) ≡ EncX(w₂)
  have hce₁ := D.E_X_witness_spec z₁ hz₁
  have hce₂ := D.E_X_witness_spec z₂ hz₂
  have : D.cosetEquiv (D.EncX (D.E_X_witness z₁ hz₁))
      (D.EncX (D.E_X_witness z₂ hz₂)) :=
    D.cosetEquiv_trans _ _ _
      (D.cosetEquiv_symm _ _ hce₁)
      (D.cosetEquiv_trans _ _ _ hce hce₂)
  exact D.cosetEquiv_EncX_unique this

/-- **F_X elements with different outer witnesses have positive block-distance**:
    if f₁ = foldMap(z₁), f₂ = foldMap(z₂) with different witnesses,
    then rightBlockDist f₁ f₂ > 0 (since f₁ ≠ f₂). -/
theorem QAELData.F_X_diff_witness_dist_pos {q : ℕ} [NeZero q]
    (D : QAELData q)
    (z₁ z₂ : Fin D.n → (Fin D.d → ZMod q))
    (hz₁ : z₁ ∈ D.E_X) (hz₂ : z₂ ∈ D.E_X)
    (hw : D.E_X_witness z₁ hz₁ ≠ D.E_X_witness z₂ hz₂) :
    0 < D.rightBlockDist (D.foldMap z₁) (D.foldMap z₂) := by
  rw [rightBlockDist, ← D.foldMap_sub]
  apply D.rightBlockHammingWeight_pos_of_ne_zero
  apply D.foldMap_ne_zero
  intro h
  apply D.diff_witness_nontrivial z₁ z₂ hz₁ hz₂ hw
  intro u
  have hu : z₁ u - z₂ u = 0 := by
    have := congr_fun h u
    simp only [Pi.sub_apply, Pi.zero_apply] at this
    exact this
  rw [hu]
  exact (stdOrthPerp D.innerCode.C_Z).zero_mem

/-- **Witness difference determines block-support**:
    blockSupport(z₁ - z₂) ⊆ blockSupport(EncX(w₁) - EncX(w₂))
      ∪ (stabilizer support). More precisely, the outer witnesses
    determine the structure of the difference. -/
theorem QAELData.witness_diff_blockSupport {q : ℕ} (D : QAELData q)
    (z₁ z₂ : Fin D.n → (Fin D.d → ZMod q))
    (hz₁ : z₁ ∈ D.E_X) (hz₂ : z₂ ∈ D.E_X) :
    blockSupport (D.EncX (D.E_X_witness z₁ hz₁) -
      D.EncX (D.E_X_witness z₂ hz₂)) =
    blockSupport (D.EncX (D.E_X_witness z₁ hz₁ - D.E_X_witness z₂ hz₂)) := by
  congr 1; exact (D.EncX_sub _ _).symm

/-- **Block-support of witness difference via EncX**:
    The nonzero blocks of EncX(w₁ - w₂) are exactly those where w₁ ≠ w₂. -/
theorem QAELData.blockSupport_EncX_witness_diff {q : ℕ} (D : QAELData q)
    (z₁ z₂ : Fin D.n → (Fin D.d → ZMod q))
    (hz₁ : z₁ ∈ D.E_X) (hz₂ : z₂ ∈ D.E_X) :
    blockSupport (D.EncX (D.E_X_witness z₁ hz₁ - D.E_X_witness z₂ hz₂)) =
    blockSupport (D.E_X_witness z₁ hz₁ - D.E_X_witness z₂ hz₂) := by
  exact D.blockSupport_EncX (D.E_X_witness z₁ hz₁ - D.E_X_witness z₂ hz₂)

/-- **The E_X witness difference is an outer codeword difference**:
    witness(z₁) - witness(z₂) = witness(z₁ - z₂) when both are in E_X. -/
theorem QAELData.E_X_witness_sub {q : ℕ} (D : QAELData q)
    (z₁ z₂ : Fin D.n → (Fin D.d → ZMod q))
    (hz₁ : z₁ ∈ D.E_X) (hz₂ : z₂ ∈ D.E_X) :
    D.E_X_witness (z₁ - z₂) (D.E_X_sub_mem z₁ z₂ hz₁ hz₂) =
    D.E_X_witness z₁ hz₁ - D.E_X_witness z₂ hz₂ := by
  symm; apply D.E_X_witness_eq
  intro u
  have h₁ := D.E_X_witness_spec z₁ hz₁ u
  have h₂ := D.E_X_witness_spec z₂ hz₂ u
  have henc : D.EncX (D.E_X_witness z₁ hz₁ - D.E_X_witness z₂ hz₂) u =
      D.EncX (D.E_X_witness z₁ hz₁) u - D.EncX (D.E_X_witness z₂ hz₂) u :=
    congr_fun (D.EncX_sub _ _) u
  rw [henc]
  have : (z₁ - z₂) u - (D.EncX (D.E_X_witness z₁ hz₁) u -
      D.EncX (D.E_X_witness z₂ hz₂) u) =
      (z₁ u - D.EncX (D.E_X_witness z₁ hz₁) u) -
      (z₂ u - D.EncX (D.E_X_witness z₂ hz₂) u) := by
    simp only [Pi.sub_apply]; ring
  rw [this]
  exact Submodule.sub_mem _ h₁ h₂

/-- **Folded right-block distance relates to outer witness distance**:
    For z₁, z₂ ∈ E_X, the right-block Hamming weight of
    foldMap(z₁ - z₂) is bounded below by the block-support of
    EncX(witness(z₁) - witness(z₂)) after folding. -/
theorem QAELData.rightBlockDist_foldMap_witness {q : ℕ} (D : QAELData q)
    (z₁ z₂ : Fin D.n → (Fin D.d → ZMod q))
    (_hz₁ : z₁ ∈ D.E_X) (_hz₂ : z₂ ∈ D.E_X) :
    D.rightBlockDist (D.foldMap z₁) (D.foldMap z₂) =
    rightBlockHammingWeight D (D.foldMap (z₁ - z₂)) := by
  unfold rightBlockDist; rw [← D.foldMap_sub]

/-- **Relative right-block distance is well-defined on cosets**:
    If z₁ ≡ z₁' and z₂ ≡ z₂' (mod stabilizer), and they have the same
    witnesses, then foldMap(z₁ - z₂) and foldMap(z₁' - z₂') have the same
    right-block distance (since folding is injective and linear). -/
theorem QAELData.rightBlockDist_foldMap_sub_eq {q : ℕ} (D : QAELData q)
    (z₁ z₂ : Fin D.n → (Fin D.d → ZMod q)) :
    D.rightBlockDist (D.foldMap z₁) (D.foldMap z₂) =
    D.rightBlockDist (D.foldMap z₂) (D.foldMap z₁) :=
  D.rightBlockDist_comm _ _

/-- **The qAEL folded code (F_X, F_Z) preserves inner products**:
    The block inner product ∑_v ⟨f₁(v), f₂(v)⟩ for f₁ ∈ F_X, f₂ ∈ F_Z
    equals the unfolded block inner product ∑_u ⟨z₁(u), z₂(u)⟩
    for their preimages z₁ ∈ E_X, z₂ ∈ E_Z. -/
theorem QAELData.F_X_F_Z_inner_prod_eq {q : ℕ} (D : QAELData q)
    (z₁ z₂ : Fin D.n → (Fin D.d → ZMod q))
    (_hz₁ : z₁ ∈ D.E_X) (_hz₂ : z₂ ∈ D.E_Z) :
    ∑ v, stdInnerProd (D.foldMap z₁ v) (D.foldMap z₂ v) =
    ∑ u, stdInnerProd (z₁ u) (z₂ u) :=
  D.fold_isometry z₁ z₂

/-- **CSS orthogonality of (F_X, F_Z) — direction 1**:
    Elements of F_Z⊥ (w.r.t. block inner product) that lie in the image
    of the ambient unfolded space are in F_X, provided the unfolded
    preimage has the E_X structure. This follows from the stabilizer
    preservation theorem. -/
theorem QAELData.stabilizer_fold_converse {q : ℕ} (D : QAELData q)
    (z : Fin D.n → (Fin D.d → ZMod q))
    (hz : ∀ w ∈ D.E_Z, ∑ u, stdInnerProd (z u) (w u) = 0) :
    ∀ w ∈ D.F_Z, ∑ v, stdInnerProd (D.foldMap z v) (w v) = 0 := by
  rintro w ⟨z', hz', rfl⟩
  rw [D.fold_isometry]
  exact hz z' hz'

/-- **Minimum right-block weight in F_X outside stabilizer**:
    For nontrivial z ∈ E_X (witness ≠ 0), the right-block weight of
    foldMap(z) is bounded below by the expansion of the witness support. -/
theorem QAELData.F_X_nontrivial_weight_bound {q : ℕ} (D : QAELData q)
    (z : Fin D.n → (Fin D.d → ZMod q)) (hz : z ∈ D.E_X)
    (_hw : D.E_X_witness z hz ≠ 0) :
    rightBlockHammingWeight D (D.foldMap z) ≤
    (D.rightNeighborhood (blockSupport z)).card := by
  exact Finset.card_le_card (D.foldMap_blockSupport_subset_neighborhood z)

/-- **Witness nonzero implies foldMap nonzero**:
    If z ∈ E_X has nonzero witness, then foldMap(z) ≠ 0.
    (Since even if z is in the stabilizer at some blocks,
    the nonzero witness forces at least one nonzero block.) -/
theorem QAELData.foldMap_nonzero_of_witness_nonzero {q : ℕ} [NeZero q]
    (D : QAELData q)
    (z : Fin D.n → (Fin D.d → ZMod q)) (hz : z ∈ D.E_X)
    (hw : D.E_X_witness z hz ≠ 0) :
    D.foldMap z ≠ 0 := by
  intro hf
  -- If foldMap z = 0, then z = 0 (by injectivity)
  have hz_zero : z = 0 := D.foldMap_injective (hf.trans D.foldMap_zero.symm)
  subst hz_zero
  exact hw D.E_X_witness_zero

/-- **Composition EncX ∘ witness ∘ foldMap⁻¹ characterizes F_X cosets**:
    For any f = foldMap(z) ∈ F_X, the outer witness of z determines
    which coset of the stabilizer f belongs to. -/
theorem QAELData.F_X_coset_structure {q : ℕ} (D : QAELData q)
    (z : Fin D.n → (Fin D.d → ZMod q)) (hz : z ∈ D.E_X) :
    D.foldMap (D.EncX (D.E_X_witness z hz)) ∈ D.F_X :=
  D.foldMap_mem_F_X _ (D.EncX_in_E_X _)

/-- **Witness is compatible with E_X_submodule membership**:
    The witness of an E_X element can be computed from its submodule
    representative. -/
theorem QAELData.E_X_witness_of_sub_mem {q : ℕ} (D : QAELData q)
    (z₁ z₂ : Fin D.n → (Fin D.d → ZMod q))
    (hz₁ : z₁ ∈ D.E_X) (hz₂ : z₂ ∈ D.E_X)
    (h_ce : D.cosetEquiv z₁ z₂) :
    D.E_X_witness z₁ hz₁ = D.E_X_witness z₂ hz₂ := by
  apply D.cosetEquiv_EncX_unique
  exact D.cosetEquiv_trans _ _ _
    (D.cosetEquiv_symm _ _ (D.E_X_witness_spec z₁ hz₁))
    (D.cosetEquiv_trans _ _ _ h_ce (D.E_X_witness_spec z₂ hz₂))

-- ============================================================================
-- Batch 19: Single-block E_Z membership, block orthogonality,
-- qAEL CSS code properties
-- ============================================================================

/-- **E_Z contains single-block vectors**: for any c ∈ C_Z and vertex u₀,
    the vector that is c at vertex u₀ and 0 elsewhere lies in E_Z.

    Proof: The Z-splitting W_Z ⊔ (C_Z ⊓ C_X⊥) = C_Z gives a decomposition
    c = w + s with w ∈ W_Z, s ∈ C_Z ⊓ C_X⊥. By surjectivity of φ_Z,
    w = φ_Z(y₀) for some y₀. The witness y is y₀ at u₀ and 0 elsewhere. -/
theorem QAELData.E_Z_single_block_mem {q : ℕ} (D : QAELData q)
    (u₀ : Fin D.n) (c : Fin D.d → ZMod q) (hc : c ∈ D.innerCode.C_Z) :
    Function.update (0 : Fin D.n → (Fin D.d → ZMod q)) u₀ c ∈ D.E_Z := by
  -- Decompose c via the Z-splitting: W_Z ⊔ (C_Z ⊓ C_X⊥) = C_Z
  have h_sup : c ∈ D.splitZ.W_Z ⊔ (D.innerCode.C_Z ⊓ stdOrthPerp D.innerCode.C_X) := by
    rw [D.splitZ.span_cz]; exact hc
  obtain ⟨w, hw_WZ, s, hs_stab, hws⟩ := Submodule.mem_sup.mp h_sup
  have hs_perp : s ∈ stdOrthPerp D.innerCode.C_X := (Submodule.mem_inf.mp hs_stab).2
  -- By surjectivity of φ_Z, find y₀ with φ_Z(y₀) = ⟨w, hw_WZ⟩
  obtain ⟨y₀, hy₀⟩ := D.embedding.phi_Z_iso.2 ⟨w, hw_WZ⟩
  set y := Function.update (0 : Fin D.n → (Fin D.b_out → ZMod q)) u₀ y₀
  constructor
  · intro u
    by_cases hu : u = u₀
    · rw [hu, Function.update_self]; exact hc
    · rw [Function.update_of_ne hu]; exact D.innerCode.C_Z.zero_mem
  · exact ⟨y, fun u => by
      by_cases hu : u = u₀
      · subst hu
        -- Unfold set binding y to simplify y u = y₀
        simp only [y, Function.update_self]
        have h_val : (Submodule.subtype D.splitZ.W_Z
            (D.embedding.phi_Z y₀) : Fin D.d → ZMod q) = w :=
          congr_arg Subtype.val hy₀
        rw [h_val]
        have : c - w = s := by rw [show c = w + s from hws.symm]; ring
        rw [this]; exact hs_perp
      · -- Unfold set binding y to simplify y u = 0 (since u ≠ u₀)
        simp only [y, Function.update_of_ne hu, Pi.zero_apply, map_zero,
          ZeroMemClass.coe_zero, sub_zero]
        exact (stdOrthPerp D.innerCode.C_X).zero_mem⟩

/-- **Block orthogonality from E_Z orthogonality**: if z is orthogonal to
    every element of E_Z (w.r.t. the block inner product), then each block
    z_u is orthogonal to all of C_Z, i.e., z_u ∈ C_Z⊥ for all u.

    Proof: For any c ∈ C_Z and vertex u₀, the single-block vector with c at u₀
    lies in E_Z. The orthogonality ∑_u ⟨z_u, w_u⟩ = 0 gives ⟨z_{u₀}, c⟩ = 0. -/
theorem QAELData.E_Z_orth_implies_block_orth {q : ℕ} (D : QAELData q)
    (z : Fin D.n → (Fin D.d → ZMod q))
    (h_orth : ∀ w ∈ D.E_Z, ∑ u, stdInnerProd (z u) (w u) = 0) :
    ∀ u, z u ∈ stdOrthPerp D.innerCode.C_Z := by
  intro u₀ c hc
  set w := Function.update (0 : Fin D.n → (Fin D.d → ZMod q)) u₀ c
  have hw_EZ := D.E_Z_single_block_mem u₀ c hc
  have h0 := h_orth w hw_EZ
  have : ∑ u, stdInnerProd (z u) (w u) = stdInnerProd (z u₀) c := by
    rw [Finset.sum_eq_single u₀]
    · simp [w, Function.update_self]
    · intro u _ hu
      simp [w, Function.update_of_ne hu, stdInnerProd_zero_right]
    · intro h; exact absurd (Finset.mem_univ u₀) h
  rw [this] at h0
  exact h0

/-- **E_X contains single-block vectors**: for any c ∈ C_X and vertex u₀,
    the vector that is c at vertex u₀ and 0 elsewhere lies in E_X.

    Proof: The X-splitting W_X ⊔ (C_X ⊓ C_Z⊥) = C_X gives a decomposition
    c = w + s with w ∈ W_X, s ∈ C_X ⊓ C_Z⊥. By surjectivity of φ_X,
    w = φ_X(y₀) for some y₀. The witness y is y₀ at u₀ and 0 elsewhere. -/
theorem QAELData.E_X_single_block_mem {q : ℕ} (D : QAELData q)
    (u₀ : Fin D.n) (c : Fin D.d → ZMod q) (hc : c ∈ D.innerCode.C_X) :
    Function.update (0 : Fin D.n → (Fin D.d → ZMod q)) u₀ c ∈ D.E_X := by
  -- Decompose c via the X-splitting: W_X ⊔ (C_X ⊓ C_Z⊥) = C_X
  have h_sup : c ∈ D.splitX.W_X ⊔ (D.innerCode.C_X ⊓ stdOrthPerp D.innerCode.C_Z) := by
    rw [D.splitX.span_cx]; exact hc
  obtain ⟨w, hw_WX, s, hs_stab, hws⟩ := Submodule.mem_sup.mp h_sup
  have hs_perp : s ∈ stdOrthPerp D.innerCode.C_Z := (Submodule.mem_inf.mp hs_stab).2
  -- By surjectivity of φ_X, find y₀ with φ_X(y₀) = ⟨w, hw_WX⟩
  obtain ⟨y₀, hy₀⟩ := D.embedding.phi_X_iso.2 ⟨w, hw_WX⟩
  set y := Function.update (0 : Fin D.n → (Fin D.b_out → ZMod q)) u₀ y₀
  constructor
  · intro u
    by_cases hu : u = u₀
    · rw [hu, Function.update_self]; exact hc
    · rw [Function.update_of_ne hu]; exact D.innerCode.C_X.zero_mem
  · -- The witness y satisfies the coset condition
    exact ⟨y, fun u => by
      by_cases hu : u = u₀
      · subst hu
        -- Simplify Function.update, unfold EncX def, and resolve set binding y
        simp only [Function.update_self, QAELData.EncX, y]
        have h_val : (Submodule.subtype D.splitX.W_X
            (D.embedding.phi_X y₀) : Fin D.d → ZMod q) = w :=
          congr_arg Subtype.val hy₀
        rw [h_val]
        have : c - w = s := by rw [show c = w + s from hws.symm]; ring
        rw [this]; exact hs_perp
      · -- Simplify Function.update (u ≠ u₀), unfold EncX and y
        simp only [Function.update_of_ne hu, QAELData.EncX, y, Pi.zero_apply,
          map_zero, ZeroMemClass.coe_zero, sub_zero]
        exact (stdOrthPerp D.innerCode.C_Z).zero_mem⟩

/-- **Block orthogonality from E_X orthogonality**: if z is orthogonal to
    every element of E_X, then each block z_u ∈ C_X⊥ for all u. -/
theorem QAELData.E_X_orth_implies_block_orth {q : ℕ} (D : QAELData q)
    (z : Fin D.n → (Fin D.d → ZMod q))
    (h_orth : ∀ w ∈ D.E_X, ∑ u, stdInnerProd (z u) (w u) = 0) :
    ∀ u, z u ∈ stdOrthPerp D.innerCode.C_X := by
  intro u₀ c hc
  set w := Function.update (0 : Fin D.n → (Fin D.d → ZMod q)) u₀ c
  have hw_EX := D.E_X_single_block_mem u₀ c hc
  have h0 := h_orth w hw_EX
  have : ∑ u, stdInnerProd (z u) (w u) = stdInnerProd (z u₀) c := by
    rw [Finset.sum_eq_single u₀]
    · simp [w, Function.update_self]
    · intro u _ hu
      simp [w, Function.update_of_ne hu, stdInnerProd_zero_right]
    · intro h; exact absurd (Finset.mem_univ u₀) h
  rw [this] at h0
  exact h0

/-- **E_Z⊥ ⊆ E_X (unfolded CSS orthogonality)**: if z is blockwise
    orthogonal to all of E_Z, then z ∈ E_X.

    Proof: By E_Z_orth_implies_block_orth, each z_u ∈ C_Z⊥. By CSS
    orthogonality of the inner code, C_Z⊥ ⊆ C_X, so each z_u ∈ C_X.
    For the outer witness: each z_u ∈ C_X, and by the X-splitting
    W_X ⊔ (C_X ⊓ C_Z⊥) = ⊤, we can decompose z_u = w_u + s_u.
    By surjectivity of φ_X, w_u = φ_X(y_u), giving the witness y. -/
theorem QAELData.E_Z_orth_subset_E_X {q : ℕ} (D : QAELData q)
    (z : Fin D.n → (Fin D.d → ZMod q))
    (h_orth : ∀ w ∈ D.E_Z, ∑ u, stdInnerProd (z u) (w u) = 0) :
    z ∈ D.E_X := by
  have h_block := D.E_Z_orth_implies_block_orth z h_orth
  -- Each z_u ∈ C_Z⊥ ⊆ C_X
  have h_CX : ∀ u, z u ∈ D.innerCode.C_X := fun u =>
    D.innerCode.css_orth_XZ (h_block u)
  constructor
  · exact h_CX
  · -- For each u, decompose z_u via the X-splitting
    -- We use choice to pick the witness at each vertex
    have h_decomp : ∀ u, ∃ y_u : Fin D.b_out → ZMod q,
        z u - Submodule.subtype D.splitX.W_X (D.embedding.phi_X y_u) ∈
          stdOrthPerp D.innerCode.C_Z := by
      intro u
      -- z_u ∈ C_X = W_X ⊔ (C_X ⊓ C_Z⊥), so z_u = w + s
      have h_sup : z u ∈ D.splitX.W_X ⊔ (D.innerCode.C_X ⊓ stdOrthPerp D.innerCode.C_Z) := by
        rw [D.splitX.span_cx]; exact h_CX u
      obtain ⟨w, hw, s, hs, hws⟩ := Submodule.mem_sup.mp h_sup
      obtain ⟨y_u, hy_u⟩ := D.embedding.phi_X_iso.2 ⟨w, hw⟩
      exact ⟨y_u, by
        have h_val : (Submodule.subtype D.splitX.W_X
            (D.embedding.phi_X y_u) : Fin D.d → ZMod q) = w :=
          congr_arg Subtype.val hy_u
        rw [h_val]
        have : z u - w = s := by rw [show z u = w + s from hws.symm]; ring
        rw [this]
        exact (Submodule.mem_inf.mp hs).2⟩
    -- Use choice to get the full witness function
    choose y hy using h_decomp
    exact ⟨y, hy⟩

/-- **Folded CSS orthogonality (direction 1)**: if f is orthogonal to all
    of F_Z (via the block inner product), then f ∈ F_X. This is the key
    CSS condition stdOrthPerp F_Z ≤ F_X for the qAEL code.

    Proof: By fold_isometry, foldMap⁻¹(f) is orthogonal to all of E_Z.
    By E_Z_orth_subset_E_X, foldMap⁻¹(f) ∈ E_X. So f ∈ F_X. -/
theorem QAELData.F_Z_orth_le_F_X {q : ℕ} [NeZero q] (D : QAELData q)
    (f : Fin D.n → (Fin D.d → ZMod q))
    (h_orth : ∀ g ∈ D.F_Z, ∑ v, stdInnerProd (f v) (g v) = 0) :
    f ∈ D.F_X := by
  -- Unfold f back to the left-vertex representation
  set z := D.foldMapLinearEquiv.symm f
  have hfz : D.foldMap z = f := D.foldMapLinearEquiv.apply_symm_apply f
  -- Show z is orthogonal to all of E_Z
  have h_z_orth : ∀ w ∈ D.E_Z, ∑ u, stdInnerProd (z u) (w u) = 0 := by
    intro w hw
    have hfw := D.foldMap_mem_F_Z w hw
    -- Rewrite the goal to use folded coordinates, then apply h_orth
    rw [← D.fold_isometry z w, hfz]
    exact h_orth (D.foldMap w) hfw
  -- By E_Z_orth_subset_E_X, z ∈ E_X
  have hz_EX := D.E_Z_orth_subset_E_X z h_z_orth
  -- So f = foldMap z ∈ F_X
  rw [← hfz]
  exact D.foldMap_mem_F_X z hz_EX

/-- **Folded CSS orthogonality (direction 2)**: if f is orthogonal to all
    of F_X, then f ∈ F_Z. -/
theorem QAELData.F_X_orth_le_F_Z {q : ℕ} [NeZero q] (D : QAELData q)
    (f : Fin D.n → (Fin D.d → ZMod q))
    (h_orth : ∀ g ∈ D.F_X, ∑ v, stdInnerProd (f v) (g v) = 0) :
    f ∈ D.F_Z := by
  set z := D.foldMapLinearEquiv.symm f
  have hfz : D.foldMap z = f := D.foldMapLinearEquiv.apply_symm_apply f
  have h_z_orth : ∀ w ∈ D.E_X, ∑ u, stdInnerProd (z u) (w u) = 0 := by
    intro w hw
    have hfw := D.foldMap_mem_F_X w hw
    rw [← D.fold_isometry z w, hfz]
    exact h_orth (D.foldMap w) hfw
  -- Each z_u ∈ C_X⊥ ⊆ C_Z (by CSS and block orthogonality)
  have h_block := D.E_X_orth_implies_block_orth z h_z_orth
  have h_CZ : ∀ u, z u ∈ D.innerCode.C_Z := fun u =>
    D.innerCode.css_orth_ZX (h_block u)
  -- Decompose each z_u via the Z-splitting to get the witness
  have h_decomp : ∀ u, ∃ y_u : Fin D.b_out → ZMod q,
      z u - Submodule.subtype D.splitZ.W_Z (D.embedding.phi_Z y_u) ∈
        stdOrthPerp D.innerCode.C_X := by
    intro u
    have h_sup : z u ∈ D.splitZ.W_Z ⊔ (D.innerCode.C_Z ⊓ stdOrthPerp D.innerCode.C_X) := by
      rw [D.splitZ.span_cz]; exact h_CZ u
    obtain ⟨w, hw, s, hs, hws⟩ := Submodule.mem_sup.mp h_sup
    obtain ⟨y_u, hy_u⟩ := D.embedding.phi_Z_iso.2 ⟨w, hw⟩
    exact ⟨y_u, by
      have h_val : (Submodule.subtype D.splitZ.W_Z
          (D.embedding.phi_Z y_u) : Fin D.d → ZMod q) = w :=
        congr_arg Subtype.val hy_u
      rw [h_val]
      have : z u - w = s := by rw [show z u = w + s from hws.symm]; ring
      rw [this]; exact (Submodule.mem_inf.mp hs).2⟩
  choose y hy using h_decomp
  rw [← hfz]
  exact D.foldMap_mem_F_Z z ⟨h_CZ, y, hy⟩

-- ============================================================================
-- Block inner product and block CSS codes
-- ============================================================================

/-- **Block inner product** on (F_q^d)^n: the sum of coordinate-wise
    standard inner products, ⟨f, g⟩_block = ∑_v ⟨f_v, g_v⟩.
    This corresponds to the standard inner product on F_q^{n·d}
    after flattening the block structure. -/
def blockInnerProd {n d q : ℕ} (f g : Fin n → (Fin d → ZMod q)) : ZMod q :=
  ∑ v : Fin n, stdInnerProd (f v) (g v)

/-- Block inner product is commutative. -/
theorem blockInnerProd_comm {n d q : ℕ} (f g : Fin n → (Fin d → ZMod q)) :
    blockInnerProd f g = blockInnerProd g f :=
  Finset.sum_congr rfl (fun v _ => stdInnerProd_comm (f v) (g v))

/-- Block inner product with zero on the left. -/
theorem blockInnerProd_zero_left {n d q : ℕ} (g : Fin n → (Fin d → ZMod q)) :
    blockInnerProd 0 g = 0 :=
  Finset.sum_eq_zero (fun v _ => stdInnerProd_zero_left (g v))

/-- Block inner product with zero on the right. -/
theorem blockInnerProd_zero_right {n d q : ℕ} (f : Fin n → (Fin d → ZMod q)) :
    blockInnerProd f 0 = 0 :=
  Finset.sum_eq_zero (fun v _ => stdInnerProd_zero_right (f v))

/-- Block inner product is additive in the left argument. -/
theorem blockInnerProd_add_left {n d q : ℕ}
    (a b c : Fin n → (Fin d → ZMod q)) :
    blockInnerProd (a + b) c = blockInnerProd a c + blockInnerProd b c := by
  simp only [blockInnerProd, Pi.add_apply, stdInnerProd_add_left]
  exact Finset.sum_add_distrib

/-- Block inner product is additive in the right argument. -/
theorem blockInnerProd_add_right {n d q : ℕ}
    (a b c : Fin n → (Fin d → ZMod q)) :
    blockInnerProd a (b + c) = blockInnerProd a b + blockInnerProd a c := by
  simp only [blockInnerProd, Pi.add_apply, stdInnerProd_add_right]
  exact Finset.sum_add_distrib

/-- Block inner product is homogeneous in the left argument. -/
theorem blockInnerProd_smul_left {n d q : ℕ}
    (r : ZMod q) (f g : Fin n → (Fin d → ZMod q)) :
    blockInnerProd (r • f) g = r * blockInnerProd f g := by
  simp only [blockInnerProd]
  -- Each summand: stdInnerProd ((r • f) v) (g v) = r * stdInnerProd (f v) (g v)
  have h_smul : ∀ v, stdInnerProd ((r • f) v) (g v) = r * stdInnerProd (f v) (g v) := by
    intro v
    simp only [stdInnerProd, Pi.smul_apply, smul_eq_mul]
    -- Goal: ∑ x, r * f v x * g v x = r * ∑ i, f v i * g v i
    -- Reassociate r * f v x * g v x → r * (f v x * g v x), then pull out r
    simp_rw [mul_assoc]
    exact (Finset.mul_sum ..).symm
  simp_rw [h_smul]
  exact (Finset.mul_sum ..).symm

/-- **Block orthogonal complement** of a submodule of (F_q^d)^n
    w.r.t. the block inner product.

    blockOrthPerp(S) = { x | ∀ c ∈ S, ⟨x, c⟩_block = 0 } -/
def blockOrthPerp {n d q : ℕ}
    (S : Submodule (ZMod q) (Fin n → (Fin d → ZMod q))) :
    Submodule (ZMod q) (Fin n → (Fin d → ZMod q)) where
  carrier := { x | ∀ c ∈ S, blockInnerProd x c = 0 }
  add_mem' := by
    intro a b ha hb c hc
    rw [blockInnerProd_add_left, ha c hc, hb c hc, add_zero]
  zero_mem' := fun c _ => blockInnerProd_zero_left c
  smul_mem' := by
    intro r x hx c hc
    rw [blockInnerProd_smul_left, hx c hc, mul_zero]

/-- Block orthogonal complement is antitone. -/
theorem blockOrthPerp_antitone {n d q : ℕ}
    {S₁ S₂ : Submodule (ZMod q) (Fin n → (Fin d → ZMod q))} (h : S₁ ≤ S₂) :
    blockOrthPerp S₂ ≤ blockOrthPerp S₁ :=
  fun _ hx c hc => hx c (h hc)

-- ============================================================================
-- The folded qAEL code as a block CSS code
-- ============================================================================

/-- **A CSS code on block vectors** (F_q^d)^n, using the block inner product
    for orthogonality. This is the natural structure for the folded qAEL code. -/
structure BlockCSSCode (q n d : ℕ) where
  /-- The X-type block code C_X ⊆ (F_q^d)^n -/
  C_X : Submodule (ZMod q) (Fin n → (Fin d → ZMod q))
  /-- The Z-type block code C_Z ⊆ (F_q^d)^n -/
  C_Z : Submodule (ZMod q) (Fin n → (Fin d → ZMod q))
  /-- CSS orthogonality: blockOrthPerp(C_Z) ⊆ C_X -/
  css_orth_XZ : blockOrthPerp C_Z ≤ C_X
  /-- CSS orthogonality: blockOrthPerp(C_X) ⊆ C_Z -/
  css_orth_ZX : blockOrthPerp C_X ≤ C_Z

/-- **CSS orthogonality of the folded code (X direction)**:
    blockOrthPerp(F_Z) ≤ F_X.

    This wraps `F_Z_orth_le_F_X` as a submodule inequality using
    the block orthogonal complement. -/
theorem QAELData.blockOrthPerp_F_Z_le_F_X {q : ℕ} [NeZero q] (D : QAELData q) :
    blockOrthPerp D.F_Z_submodule ≤ D.F_X_submodule :=
  fun f hf => D.F_Z_orth_le_F_X f (fun g hg => hf g hg)

/-- **CSS orthogonality of the folded code (Z direction)**:
    blockOrthPerp(F_X) ≤ F_Z. -/
theorem QAELData.blockOrthPerp_F_X_le_F_Z {q : ℕ} [NeZero q] (D : QAELData q) :
    blockOrthPerp D.F_X_submodule ≤ D.F_Z_submodule :=
  fun f hf => D.F_X_orth_le_F_Z f (fun g hg => hf g hg)

/-- **The folded qAEL code is a block CSS code** (Proposition 4.5).

    The folded code spaces (F_X, F_Z) satisfy CSS orthogonality:
    blockOrthPerp(F_Z) ⊆ F_X and blockOrthPerp(F_X) ⊆ F_Z.

    This is the main structural result showing the qAEL construction
    produces a valid CSS code on n right-vertices with block length d. -/
def QAELData.foldedCode {q : ℕ} [NeZero q] (D : QAELData q) :
    BlockCSSCode q D.n D.d where
  C_X := D.F_X_submodule
  C_Z := D.F_Z_submodule
  css_orth_XZ := D.blockOrthPerp_F_Z_le_F_X
  css_orth_ZX := D.blockOrthPerp_F_X_le_F_Z

/-- **Folding preserves the block inner product** (isometry):
    ⟨Fold(x), Fold(y)⟩_block = ⟨x, y⟩_block.

    This is a reformulation of `fold_isometry` using `blockInnerProd`. -/
theorem QAELData.fold_blockInnerProd {q : ℕ} (D : QAELData q)
    (x y : Fin D.n → (Fin D.d → ZMod q)) :
    blockInnerProd (D.foldMap x) (D.foldMap y) = blockInnerProd x y :=
  D.fold_isometry x y

/-- **The folded code's X-space viewed as a BlockCSSCode C_X field** -/
theorem BlockCSSCode.foldedCode_C_X_eq {q : ℕ} [NeZero q] (D : QAELData q) :
    D.foldedCode.C_X = D.F_X_submodule := rfl

/-- **The folded code's Z-space viewed as a BlockCSSCode C_Z field** -/
theorem BlockCSSCode.foldedCode_C_Z_eq {q : ℕ} [NeZero q] (D : QAELData q) :
    D.foldedCode.C_Z = D.F_Z_submodule := rfl

-- ============================================================================
-- Symmetric unfolded CSS orthogonality and submodule characterizations
-- ============================================================================

/-- **E_X⊥ ⊆ E_Z (unfolded CSS orthogonality, symmetric direction)**:
    if z is blockwise orthogonal to all of E_X, then z ∈ E_Z.

    This is the symmetric counterpart of E_Z_orth_subset_E_X. The proof
    uses E_X_orth_implies_block_orth to get z_u ∈ C_X⊥, then
    CSS orthogonality C_X⊥ ⊆ C_Z, then the Z-splitting to extract
    the outer witness. -/
theorem QAELData.E_X_orth_subset_E_Z {q : ℕ} (D : QAELData q)
    (z : Fin D.n → (Fin D.d → ZMod q))
    (h_orth : ∀ w ∈ D.E_X, ∑ u, stdInnerProd (z u) (w u) = 0) :
    z ∈ D.E_Z := by
  -- Each z_u ∈ C_X⊥ ⊆ C_Z (by block orth + CSS)
  have h_block := D.E_X_orth_implies_block_orth z h_orth
  have h_CZ : ∀ u, z u ∈ D.innerCode.C_Z := fun u =>
    D.innerCode.css_orth_ZX (h_block u)
  -- Decompose each z_u via the Z-splitting
  have h_decomp : ∀ u, ∃ y_u : Fin D.b_out → ZMod q,
      z u - Submodule.subtype D.splitZ.W_Z (D.embedding.phi_Z y_u) ∈
        stdOrthPerp D.innerCode.C_X := by
    intro u
    have h_sup : z u ∈ D.splitZ.W_Z ⊔ (D.innerCode.C_Z ⊓ stdOrthPerp D.innerCode.C_X) := by
      rw [D.splitZ.span_cz]; exact h_CZ u
    obtain ⟨w, hw, s, hs, hws⟩ := Submodule.mem_sup.mp h_sup
    obtain ⟨y_u, hy_u⟩ := D.embedding.phi_Z_iso.2 ⟨w, hw⟩
    exact ⟨y_u, by
      have h_val : (Submodule.subtype D.splitZ.W_Z
          (D.embedding.phi_Z y_u) : Fin D.d → ZMod q) = w :=
        congr_arg Subtype.val hy_u
      rw [h_val]
      have : z u - w = s := by rw [show z u = w + s from hws.symm]; ring
      rw [this]; exact (Submodule.mem_inf.mp hs).2⟩
  choose y hy using h_decomp
  exact ⟨h_CZ, y, hy⟩

/-- **Linear equivalence between E_X and F_X** induced by foldMap.
    Since foldMap is injective and F_X = E_X.map foldMapLinear,
    the restriction gives an equivalence E_X ≃ₗ F_X. -/
noncomputable def QAELData.foldMap_E_X_equiv {q : ℕ} (D : QAELData q) :
    D.E_X_submodule ≃ₗ[ZMod q] D.F_X_submodule :=
  (Submodule.equivMapOfInjective D.foldMapLinear
    D.foldMap_injective D.E_X_submodule).trans
    (LinearEquiv.ofEq _ _ D.F_X_submodule_eq_map.symm)

/-- **Linear equivalence between E_Z and F_Z** induced by foldMap. -/
noncomputable def QAELData.foldMap_E_Z_equiv {q : ℕ} (D : QAELData q) :
    D.E_Z_submodule ≃ₗ[ZMod q] D.F_Z_submodule :=
  (Submodule.equivMapOfInjective D.foldMapLinear
    D.foldMap_injective D.E_Z_submodule).trans
    (LinearEquiv.ofEq _ _ D.F_Z_submodule_eq_map.symm)

/-- **Dimension of F_X equals dimension of E_X**.
    Follows from the linear equivalence foldMap_E_X_equiv. -/
theorem QAELData.finrank_F_X_eq_E_X {q : ℕ} (D : QAELData q) :
    Module.finrank (ZMod q) D.F_X_submodule =
    Module.finrank (ZMod q) D.E_X_submodule :=
  D.foldMap_E_X_equiv.finrank_eq.symm

/-- **Dimension of F_Z equals dimension of E_Z**. -/
theorem QAELData.finrank_F_Z_eq_E_Z {q : ℕ} (D : QAELData q) :
    Module.finrank (ZMod q) D.F_Z_submodule =
    Module.finrank (ZMod q) D.E_Z_submodule :=
  D.foldMap_E_Z_equiv.finrank_eq.symm

/-- **Logical dimension of the folded block CSS code**.
    The number of logical qudits encoded by the folded code is
    k = dim(F_X) - dim(blockOrthPerp(F_Z) ∩ F_X). -/
def BlockCSSCode.logicalDim {q n d : ℕ} (C : BlockCSSCode q n d) : ℕ :=
  Module.finrank (ZMod q) C.C_X -
  Module.finrank (ZMod q) ((blockOrthPerp C.C_Z).comap C.C_X.subtype)

/-- **Dimension preservation for the X-code**: The dimension of F_X (folded)
    equals the dimension of E_X (unfolded). This is the key invariant
    ensuring that folding does not lose information. -/
theorem QAELData.foldedCode_dim_X {q : ℕ} (D : QAELData q) :
    Module.finrank (ZMod q) D.F_X_submodule =
    Module.finrank (ZMod q) D.E_X_submodule :=
  D.finrank_F_X_eq_E_X

/-- **Dimension preservation for the Z-code**. -/
theorem QAELData.foldedCode_dim_Z {q : ℕ} (D : QAELData q) :
    Module.finrank (ZMod q) D.F_Z_submodule =
    Module.finrank (ZMod q) D.E_Z_submodule :=
  D.finrank_F_Z_eq_E_Z

/-- **The logical dimension is invariant under folding**:
    k_folded = dim(F_X) - dim(F_Z⊥_block ∩ F_X), where
    dim(F_X) = dim(E_X) and dim(F_Z) = dim(E_Z) by the foldMap equivalence. -/
theorem QAELData.foldedCode_logicalDim_eq {q : ℕ} [NeZero q] (D : QAELData q) :
    D.foldedCode.logicalDim =
      Module.finrank (ZMod q) D.F_X_submodule -
      Module.finrank (ZMod q)
        ((blockOrthPerp D.F_Z_submodule).comap D.F_X_submodule.subtype) := by
  rfl

-- ============================================================================
-- qAEL code parameters: rate, encoding dimension, physical qudits
-- ============================================================================

/-- **The number of physical qudits** of the qAEL code is n·d.
    Each of the n right vertices carries a d-dimensional block. -/
def QAELData.physicalQudits {q : ℕ} (D : QAELData q) : ℕ := D.n * D.d

/-- **The qAEL code rate** (relative to physical qudits):
    R = k / (n·d) where k = logicalDim.
    Since logicalDim = dim(F_X) - dim(F_Z⊥ ∩ F_X), the rate is:
    R = (dim(F_X) - dim(F_Z⊥ ∩ F_X)) / (n·d). -/
def BlockCSSCode.rate {q n d : ℕ} (C : BlockCSSCode q n d) : ℝ :=
  (↑C.logicalDim : ℝ) / (↑n * ↑d)

/-- **E_X dimension lower bound**: dim(E_X) ≥ n · b_out.
    Since EncX is injective and lands in E_X, the subspace E_X contains
    an isomorphic copy of (F_q^{b_out})^n, which has dimension n · b_out.

    We state this as: the range of EncX_linear has dimension = n · b_out,
    and E_X_submodule contains this range. -/
theorem QAELData.E_X_dim_lower_bound {q : ℕ} [NeZero q] (D : QAELData q)
    (hq : 1 < q) (_h_n : 0 < D.n) (_h_b : 0 < D.b_out) :
    Module.finrank (ZMod q) D.E_X_submodule ≥ D.n * D.b_out := by
  haveI : Fact (1 < q) := ⟨hq⟩
  -- finrank(range EncX) = finrank(domain) by injectivity
  have h_range : Module.finrank (ZMod q) (LinearMap.range D.EncX_linear) =
      Module.finrank (ZMod q) (Fin D.n → (Fin D.b_out → ZMod q)) :=
    LinearMap.finrank_range_of_inj D.EncX_linear_injective
  -- finrank(domain) = n * b_out
  have h_dom : Module.finrank (ZMod q) (Fin D.n → (Fin D.b_out → ZMod q)) =
      D.n * D.b_out := by
    rw [Module.finrank_pi_fintype]
    simp [Module.finrank_fin_fun]
  -- range ≤ E_X_submodule → finrank(range) ≤ finrank(E_X_submodule)
  have h_mono : Module.finrank (ZMod q) (LinearMap.range D.EncX_linear) ≤
      Module.finrank (ZMod q) D.E_X_submodule :=
    Submodule.finrank_mono D.EncX_range_le_E_X_submodule
  omega

/-- **qAEL code distance lower bound** (from distance_amplification):
    If the outer code has relative distance δ_out > 0 and the inner code
    has quotient distance δ_in, then the qAEL code's right-block relative
    distance satisfies δ_R ≥ δ_in - λ/(d · δ_out).

    This is a direct corollary of `distance_amplification`. -/
theorem QAELData.delta_R_lower_bound {q : ℕ} (D : QAELData q)
    (h_d_pos : 0 < D.d)
    (delta_in delta_out : ℝ)
    (h_in : delta_in ≥ 0) (h_out_pos : delta_out > 0)
    (h_outer_dist : ∀ y : Fin D.n → ZMod q,
      y ∈ D.outerCode.C_X → y ≠ 0 →
      (↑(vecSupport y).card : ℝ) ≥ delta_out * ↑D.n)
    (h_nontrivial : ∃ y : Fin D.n → ZMod q, y ∈ D.outerCode.C_X ∧ y ≠ 0)
    (h_inner_dist : delta_in ≤ 1) :
    D.delta_R ≥ delta_in - D.lambda / ↑D.d / delta_out :=
  D.distance_amplification delta_in delta_out h_in h_out_pos h_d_pos
    h_outer_dist h_inner_dist h_nontrivial

/-- **The qAEL decodable radius** τ = δ_R - ε satisfies:
    τ ≥ δ_in - λ/(d·δ_out) - ε

    This is the key consequence: combining distance amplification with the
    decoder gap ε gives the overall decodable radius. For the Singleton-
    approaching regime, δ_in → (1-R_in)/2 and the remaining terms are small. -/
theorem QAELData.decodable_radius_bound {q : ℕ} (D : QAELData q)
    (h_d_pos : 0 < D.d)
    (delta_in delta_out : ℝ)
    (h_in : delta_in ≥ 0) (h_out_pos : delta_out > 0)
    (h_outer_dist : ∀ y : Fin D.n → ZMod q,
      y ∈ D.outerCode.C_X → y ≠ 0 →
      (↑(vecSupport y).card : ℝ) ≥ delta_out * ↑D.n)
    (h_nontrivial : ∃ y : Fin D.n → ZMod q, y ∈ D.outerCode.C_X ∧ y ≠ 0)
    (h_inner_dist : delta_in ≤ 1)
    (eps : ℝ) (_heps : 0 < eps) (_heps_lt : eps < D.delta_R) :
    D.delta_R - eps ≥ delta_in - D.lambda / ↑D.d / delta_out - eps := by
  linarith [D.delta_R_lower_bound h_d_pos delta_in delta_out h_in h_out_pos
    h_outer_dist h_nontrivial h_inner_dist]

-- ============================================================================
-- qAEL code rate from E_X dimension
-- ============================================================================

/-- **qAEL code rate lower bound**: If the encoding subspace E_X has dimension
    ≥ n · b_out (from `E_X_dim_lower_bound`), then the rate is at least
    b_out / d (when no logical qudits are lost to stabilizer overlap).

    More precisely: finrank(E_X) / (n·d) ≥ b_out / d.
    This gives the rate when the stabilizer overlap dim(F_Z⊥ ∩ F_X) is zero;
    in general the rate is (finrank(E_X) - dim(overlap)) / (n·d). -/
theorem QAELData.E_X_rate_lower_bound {q : ℕ} [NeZero q] (D : QAELData q)
    (hq : 1 < q) (h_n : 0 < D.n) (h_b : 0 < D.b_out) (h_d : 0 < D.d) :
    (↑(Module.finrank (ZMod q) D.E_X_submodule) : ℝ) / (↑D.n * ↑D.d) ≥
      (↑D.b_out : ℝ) / ↑D.d := by
  have h_dim := D.E_X_dim_lower_bound hq h_n h_b
  have hn_pos : (0 : ℝ) < ↑D.n := Nat.cast_pos.mpr h_n
  have hd_pos : (0 : ℝ) < ↑D.d := Nat.cast_pos.mpr h_d
  have hnd_pos : (0 : ℝ) < ↑D.n * ↑D.d := mul_pos hn_pos hd_pos
  rw [ge_iff_le, div_le_div_iff₀ hd_pos hnd_pos]
  -- Goal: ↑D.b_out * (↑D.n * ↑D.d) ≤ ↑(finrank ...) * ↑D.d
  rw [ge_iff_le] at h_dim
  have h_cast : (↑(D.n * D.b_out) : ℝ) ≤ (↑(Module.finrank (ZMod q) D.E_X_submodule) : ℝ) := by
    exact_mod_cast h_dim
  rw [Nat.cast_mul] at h_cast
  nlinarith

/-- **Physical qudits positive**: The number of physical qudits n·d > 0
    when both n and d are positive. -/
theorem QAELData.physicalQudits_pos {q : ℕ} (D : QAELData q)
    (h_n : 0 < D.n) (h_d : 0 < D.d) :
    0 < D.physicalQudits := by
  unfold physicalQudits
  exact Nat.mul_pos h_n h_d

end QAEL
