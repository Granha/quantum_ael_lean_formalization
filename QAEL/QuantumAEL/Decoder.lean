import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import QAEL.QuantumAEL.QAELConstruction
import QAEL.QuantumAEL.CSPVariants
import QAEL.Strategy.AbstractDecoding

/-!
# QAEL-Decode-X: The qAEL List Decoder

The three-stage qAEL decoding pipeline:
1. Local inner list decoding
2. Weak-regularity preprocessing + exhaustive factor search
3. Outer stitching to recover global X-cosets

## Main definitions
- `QAELDecoderConfig`: Configuration for the decoder
- `innerListCSP`: The AEL-style inner-list CSP instance
- `localListDecode`: Stage 1
- `weakRegPreprocess`: Stage 2
- `outerStitch`: Stage 3
- `QAELDecodeX`: The full QAEL-Decode-X algorithm (Algorithm 1)

## References
- Section 3.1 (Decoder architecture) and Algorithm 1 (v52: §4→§3)
-/

open Finset BigOperators Classical

noncomputable section

namespace QAEL

-- ============================================================================
-- Decoder configuration
-- ============================================================================

/-- Configuration for the qAEL decoder. -/
structure QAELDecoderConfig (q : ℕ) where
  /-- The qAEL construction data -/
  data : QAELData q
  /-- Slack parameter ε > 0 -/
  eps : ℝ
  /-- Positivity of ε -/
  eps_pos : 0 < eps
  /-- ε < δ_R (needed for structural lemmas about the outer code) -/
  eps_lt_deltaR : eps < data.delta_R
  /-- The inner code distance parameter δ_dec: controls the local decoding radius
      and robustness. This is the relative minimum distance of C_X. -/
  delta_dec : ℝ
  /-- δ_dec > 0 -/
  delta_dec_pos : 0 < delta_dec
  /-- δ_dec ≤ 1 (Hamming distance is at most d) -/
  delta_dec_le_one : delta_dec ≤ 1
  /-- ε < δ_dec -/
  eps_lt_delta_dec : eps < delta_dec
  /-- Target decoding radius τ = δ_dec - ε -/
  tau : ℝ
  /-- τ = δ_dec - ε -/
  tau_eq : tau = delta_dec - eps
  /-- Inner list size bound ℓ_in(ε): the maximum number of inner X-codeword
      hypotheses at each left vertex, depending only on ε and the inner code. -/
  ell_in : ℕ
  /-- ℓ_in ≥ 1 -/
  ell_in_pos : 0 < ell_in
  /-- The outer decoder for D_X with correction radius ρ_out -/
  outerDecoder : OuterDecoder q data.n data.b_out
  /-- **Algebraic compatibility**: The outer Z-stabilizer, when embedded through
      φ_X into the inner code block space, lands in C_Z⊥.

      **Verification**: This property is verified at every config construction
      site in `MainTheorems.lean` via the `hcompat` hypothesis propagated
      from `qael_data_and_decoder`.  The `outer_decoder_of_code` axiom
      provides decoders with `outerZStab = ⊥`, so compatibility is
      trivially satisfied (the only element is 0, which maps to 0 ∈ C_Z⊥).
      For real decoders (e.g., LZ/QTC), the outer Z-stabilizer is the
      restriction of D_Z⊥ to a single block, and the duality-preserving
      embedding maps D_Z⊥ into C_Z⊥ via CSS orthogonality. -/
  outerZStab_compat : ∀ s ∈ outerDecoder.outerZStab,
    (Submodule.subtype data.splitX.W_X (data.embedding.phi_X s)) ∈
      stdOrthPerp data.innerCode.C_Z
  /-- **Inner code distance bound**: any two distinct C_X codewords have Hamming
      distance ≥ δ_dec · d. This is the minimum distance of C_X as a linear code,
      ensuring local robustness of the decoder. -/
  inner_code_dist : ∀ (c1 c2 : Fin data.d → ZMod q),
      c1 ∈ data.innerCode.C_X → c2 ∈ data.innerCode.C_X → c1 ≠ c2 →
      (blockHammingDist c1 c2 : ℝ) ≥ delta_dec * ↑data.d
  /-- **Outer decoder non-triviality**: The zero word (all-zero outer
      codeword) is accepted by the decoder's validity predicate.

      This is a minimal sanity check that rules out decoders whose `isValid`
      is inconsistent with basic code structure: since 0 ∈ C_X for any
      submodule C_X, and EncX(0)(u) = 0 ∈ C_X, the zero word is always a
      legitimate outer codeword.  Requiring `isValid 0` ensures the decoder
      at least recognizes this trivial case.

      Full soundness — every C_X encoding is valid — is captured by the
      separate `IsSoundForOuterCode` property, used in the concrete
      pipeline theorems (`qael_decode_interface_concrete`,
      `qael_pipeline_summary_concrete`). -/
  outerDecoder_valid_zero : outerDecoder.isValid 0

/-- The spectral condition required for the decoder:
    λ/d < ε⁶/(2³³ · ℓ_in⁴). -/
def QAELDecoderConfig.spectralHypothesis {q : ℕ} (cfg : QAELDecoderConfig q) : Prop :=
  spectralCondition cfg.data.lambda cfg.data.d cfg.eps cfg.ell_in

/-- A decoder configuration is **sound for the outer code** if the outer
    decoder's validity predicate accepts all block-level words whose
    canonical encoding (via EncX) produces valid inner codewords at
    every vertex.

    This is stronger than `outerDecoder_nontrivial_valid` (which only
    requires one such word).  Full soundness is required for the concrete
    pipeline theorems (`qael_decode_interface_concrete`,
    `qael_pipeline_summary_concrete`) where `h_valid_yz` is derived from
    code structure rather than assumed as a hypothesis.

    **Formalization note**: The `outer_decoder_of_code` axiom provides
    decoders with `outerZStab = ⊥` and `isValid 0`, but does not
    guarantee `IsSoundForOuterCode`. The LZ/QTC decoder (from
    `lz_qtc_family_exists`) provides full coherence: every C_X codeword
    is accepted as valid. See `lz_qtc_outer_decoder_exists`.
    The `outerDecoder_nontrivial_valid` field on `QAELDecoderConfig` provides
    a weaker but universally satisfiable guarantee. -/
def QAELDecoderConfig.IsSoundForOuterCode {q : ℕ} (cfg : QAELDecoderConfig q) : Prop :=
  ∀ (y : Fin cfg.data.n → (Fin cfg.data.b_out → ZMod q)),
    (∀ u : Fin cfg.data.n, cfg.data.EncX y u ∈ cfg.data.innerCode.C_X) →
    cfg.outerDecoder.isValid y

-- ============================================================================
-- Stage 1: Local inner list decoding
-- ============================================================================

/-- **Stage 1**: Local inner list decoding.

    For each left vertex u ∈ L, examine the local view ỹ_u ∈ (F_q^{b_in})^d
    and compute the list of at most ℓ_in inner X-codewords within the
    local list-decoding radius (δ_R − ε/2)·d. Since the inner block length d is constant,
    this is done by brute-force in O(|C_X| · d) = O(1) time per vertex.

    The output is a padded list L_u : [ℓ_in] → C_X ∪ {⊥}. -/
def QAELDecoderConfig.localListDecode {q : ℕ} [NeZero q] (cfg : QAELDecoderConfig q)
    (received : cfg.data.ReceivedWord) :
    -- For each left vertex, a padded list of inner X-codeword hypotheses
    -- L_u : [ℓ_in] → C_X ∪ {⊥}
    Fin cfg.data.n → Fin cfg.ell_in → Option (Fin cfg.data.d → ZMod q) :=
  fun u j =>
    -- Step 1: Extract local view at vertex u from the received word.
    -- For each port i ∈ [d], the edge (u, portIndex u i) carries b_in symbols.
    -- We project to a single representative ZMod q symbol per port.
    let localView : Fin cfg.data.d → ZMod q := fun i =>
      let v := cfg.data.portIndex u i
      if h : i.val < cfg.data.d * cfg.data.b_in then
        received v ⟨i.val, h⟩
      else 0
    -- Step 2: Brute-force enumerate all inner X-codewords within the local
    -- list-decoding radius (δ_R − ε/2)·d of the local view.
    -- Since d is constant, |F_q^d| = q^d is constant, so this is O(1).
    let candidates := (Finset.univ.filter (fun c : Fin cfg.data.d → ZMod q =>
      c ∈ cfg.data.innerCode.C_X ∧
      (blockHammingDist c localView : ℝ) ≤ (cfg.delta_dec - cfg.eps / 2) * ↑cfg.data.d)).toList
    -- Step 3: Return the j-th candidate (padded with ⊥ = none beyond list end)
    candidates.get? j.val

-- ============================================================================
-- Local list decode injectivity (from Finset.toList uniqueness)
-- ============================================================================

/-- On a duplicate-free list, if `get?` returns the same value at two positions,
    those positions must be equal. -/
private theorem list_get?_injective_of_nodup {α : Type*} {l : List α} (hnd : l.Nodup)
    {i j : ℕ} {x : α} (hi : l.get? i = some x) (hj : l.get? j = some x) : i = j := by
  rw [List.get?_eq_some_iff] at hi hj
  obtain ⟨hi_lt, hi_eq⟩ := hi
  obtain ⟨hj_lt, hj_eq⟩ := hj
  exact congr_arg Fin.val (hnd.get_inj_iff.mp (hi_eq.trans hj_eq.symm))

/-- The local list decode gives distinct codewords at distinct indices.
    Since localListDecode returns elements from a Finset.toList (which is nodup),
    if get? returns the same element at two indices, the indices must be equal. -/
theorem localListDecode_injective {q : ℕ} [NeZero q] (cfg : QAELDecoderConfig q)
    (received : cfg.data.ReceivedWord)
    (u : Fin cfg.data.n) (a1 a2 : Fin cfg.ell_in)
    (c : Fin cfg.data.d → ZMod q)
    (h1 : cfg.localListDecode received u a1 = some c)
    (h2 : cfg.localListDecode received u a2 = some c) :
    a1 = a2 := by
  unfold QAELDecoderConfig.localListDecode at h1 h2
  dsimp only at h1 h2
  exact Fin.ext (list_get?_injective_of_nodup (Finset.nodup_toList _) h1 h2)

-- ============================================================================
-- Connecting brute-force list decode to the abstract interface
-- ============================================================================

/-- The local view at vertex u extracted from the received word.
    This is the function that localListDecode computes distance against. -/
def QAELDecoderConfig.localView {q : ℕ} [NeZero q] (cfg : QAELDecoderConfig q)
    (received : cfg.data.ReceivedWord) (u : Fin cfg.data.n) :
    Fin cfg.data.d → ZMod q :=
  fun i =>
    let v := cfg.data.portIndex u i
    if h : i.val < cfg.data.d * cfg.data.b_in then
      received v ⟨i.val, h⟩
    else 0

/-- The candidate finset at vertex u: inner X-codewords within the local
    list-decoding radius (δ_dec − ε/2)·d of the local view. -/
def QAELDecoderConfig.localCandidates {q : ℕ} [NeZero q] (cfg : QAELDecoderConfig q)
    (received : cfg.data.ReceivedWord) (u : Fin cfg.data.n) :
    Finset (Fin cfg.data.d → ZMod q) :=
  Finset.univ.filter fun c : Fin cfg.data.d → ZMod q =>
    c ∈ cfg.data.innerCode.C_X ∧
    (blockHammingDist c (cfg.localView received u) : ℝ) ≤
      (cfg.delta_dec - cfg.eps / 2) * ↑cfg.data.d

/-- localListDecode indexes into the localCandidates list. -/
theorem localListDecode_eq_candidates {q : ℕ} [NeZero q] (cfg : QAELDecoderConfig q)
    (received : cfg.data.ReceivedWord) (u : Fin cfg.data.n) (j : Fin cfg.ell_in) :
    cfg.localListDecode received u j =
      (cfg.localCandidates received u).toList.get? j.val := by
  unfold QAELDecoderConfig.localListDecode QAELDecoderConfig.localCandidates
    QAELDecoderConfig.localView
  rfl

/-- **Completeness of brute-force local list decode** (Proposition 2.3 bridge):
    any inner X-codeword within the local radius appears in the output
    of localListDecode at some index, provided the total candidate count
    does not exceed ℓ_in.

    This bridges the concrete brute-force decoder (implemented by
    localListDecode) to the abstract hypothesis h_z_listable used
    in the main interface theorem qael_decode_interface.

    The candidate-count bound is always achievable: by trivial list
    decoding (Proposition 2.3), the number of codewords within any
    radius is ≤ |C_X|, which is constant for constant-size inner codes.
    Choosing ℓ_in ≥ |C_X| therefore always suffices. -/
theorem localListDecode_complete {q : ℕ} [NeZero q] (cfg : QAELDecoderConfig q)
    (received : cfg.data.ReceivedWord)
    (u : Fin cfg.data.n) (c : Fin cfg.data.d → ZMod q)
    (h_mem : c ∈ cfg.data.innerCode.C_X)
    (h_close : (blockHammingDist c (cfg.localView received u) : ℝ) ≤
      (cfg.delta_dec - cfg.eps / 2) * ↑cfg.data.d)
    (h_list_size : (cfg.localCandidates received u).card ≤ cfg.ell_in) :
    ∃ j : Fin cfg.ell_in, cfg.localListDecode received u j = some c := by
  -- Step 1: c is in the candidate finset
  have h_in_cand : c ∈ cfg.localCandidates received u := by
    unfold QAELDecoderConfig.localCandidates
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨h_mem, h_close⟩
  -- Step 2: c is in the candidate list (Finset.toList preserves membership)
  have h_in_list := Finset.mem_toList.mpr h_in_cand
  -- Step 3: Get the index of c in the list
  obtain ⟨idx, h_get⟩ := List.mem_iff_get.mp h_in_list
  -- Step 4: idx.val < ell_in
  have h_bound : idx.val < cfg.ell_in := by
    calc idx.val < (cfg.localCandidates received u).toList.length := idx.isLt
      _ = (cfg.localCandidates received u).card := by
          rw [Finset.length_toList]
      _ ≤ cfg.ell_in := h_list_size
  -- Step 5: Assemble the witness
  refine ⟨⟨idx.val, h_bound⟩, ?_⟩
  rw [localListDecode_eq_candidates, List.get?_eq_get idx.isLt]
  exact congr_arg some h_get

-- ============================================================================
-- Stage 2: Agreement CSP and weak regularity
-- ============================================================================

/-- The AEL-style inner-list CSP instance I^{X,inLD}_{ỹ}.

    Variables: left vertices L, with domain [ℓ_in].
    Right labels are dummy witnesses (not enumerated).

    For each edge (u,v) ∈ E, the constraint ψ_{(u,v)} checks:
    - The inner X-codeword hypotheses L_u(a) and L_v(b) agree on
      the shared coordinate corresponding to edge (u,v).

    Because right labels are dummies, the weak-regularity step
    is genuinely one-sided: we only build and enumerate B_L. -/
def QAELDecoderConfig.innerListCSP {q : ℕ} [NeZero q] (cfg : QAELDecoderConfig q)
    (received : cfg.data.ReceivedWord) :
    TwoCSP cfg.data.n cfg.data.d cfg.ell_in :=
  let localLists := cfg.localListDecode received
  { graph := cfg.data.graph
    constraint := fun u v a b =>
      -- Check if inner codeword hypotheses L_u(a) and L_v(b) agree
      -- on the shared coordinate corresponding to edge (u,v).
      -- Port i at u hits v, port j at v hits u; the constraint checks
      -- that L_u(a)(i) = L_v(b)(j) (coordinate agreement, §3 CSP formulation).
      match localLists u a, localLists v b with
      | some cu, some cv =>
        ∀ i : Fin cfg.data.d, cfg.data.portIndex u i = v →
        ∀ j : Fin cfg.data.d, cfg.data.portIndex v j = u →
          cu i = cv j
      | none, _ => False  -- Missing left hypothesis: strict (enables robustness)
      | some _, none => True  -- Missing right hypothesis: lenient (enables fullySatisfies)
    constraint_dec := fun _ _ _ _ => Classical.dec _ }

/-- **Agreement property: missing left hypothesis ⟹ constraint fails**.
    If the local list has no candidate at index `a` for left vertex `u`,
    the `innerListCSP` constraint at `u` with label `a` is always `False`. -/
theorem innerListCSP_left_none {q : ℕ} [NeZero q] (cfg : QAELDecoderConfig q)
    (received : cfg.data.ReceivedWord)
    (u v : Fin cfg.data.n) (a b : Fin cfg.ell_in)
    (h : cfg.localListDecode received u a = none) :
    ¬(cfg.innerListCSP received).constraint u v a b := by
  unfold QAELDecoderConfig.innerListCSP
  dsimp only
  rw [h]
  exact id

/-- **Agreement property: missing right hypothesis ⟹ constraint holds**.
    If the local list has a candidate at `a` for left vertex `u` but no
    candidate at `b` for right vertex `v`, the constraint is vacuously
    satisfied. This leniency is essential for proving the planted assignment
    fully satisfies the good rectangle. -/
theorem innerListCSP_right_none {q : ℕ} [NeZero q] (cfg : QAELDecoderConfig q)
    (received : cfg.data.ReceivedWord)
    (u v : Fin cfg.data.n) (a b : Fin cfg.ell_in)
    (cu : Fin cfg.data.d → ZMod q)
    (hL : cfg.localListDecode received u a = some cu)
    (hR : cfg.localListDecode received v b = none) :
    (cfg.innerListCSP received).constraint u v a b := by
  unfold QAELDecoderConfig.innerListCSP
  dsimp only
  rw [hL, hR]
  trivial

/-- **Agreement property: constraint determined by local list entries**.
    If two label pairs `(a, b)` and `(a', b')` select the same local
    list entries, they satisfy exactly the same constraints. -/
theorem innerListCSP_determined_by_lists {q : ℕ} [NeZero q]
    (cfg : QAELDecoderConfig q)
    (received : cfg.data.ReceivedWord)
    (u v : Fin cfg.data.n) (a a' b b' : Fin cfg.ell_in)
    (hL : cfg.localListDecode received u a = cfg.localListDecode received u a')
    (hR : cfg.localListDecode received v b = cfg.localListDecode received v b') :
    (cfg.innerListCSP received).constraint u v a b ↔
    (cfg.innerListCSP received).constraint u v a' b' := by
  unfold QAELDecoderConfig.innerListCSP
  dsimp only
  rw [hL, hR]

/-- **Agreement property: planted satisfaction**.
    If two codewords `cu` and `cv` agree on shared coordinates
    (via `portIndex`), and both appear in the local lists at the
    respective label indices, then the `innerListCSP` constraint
    is satisfied. This is the core lemma used to prove full
    satisfaction of the planted assignment on the good rectangle. -/
theorem innerListCSP_planted_sat {q : ℕ} [NeZero q]
    (cfg : QAELDecoderConfig q)
    (received : cfg.data.ReceivedWord)
    (u v : Fin cfg.data.n) (a b : Fin cfg.ell_in)
    (cu cv : Fin cfg.data.d → ZMod q)
    (hL : cfg.localListDecode received u a = some cu)
    (hR : cfg.localListDecode received v b = some cv)
    (h_agree : ∀ i : Fin cfg.data.d, cfg.data.portIndex u i = v →
               ∀ j : Fin cfg.data.d, cfg.data.portIndex v j = u →
               cu i = cv j) :
    (cfg.innerListCSP received).constraint u v a b := by
  unfold QAELDecoderConfig.innerListCSP
  dsimp only
  rw [hL, hR]
  exact h_agree

/-- The graph underlying the `innerListCSP` is the QAEL data graph. -/
theorem innerListCSP_graph {q : ℕ} [NeZero q] (cfg : QAELDecoderConfig q)
    (received : cfg.data.ReceivedWord) :
    (cfg.innerListCSP received).graph = cfg.data.graph := by
  unfold QAELDecoderConfig.innerListCSP; rfl

/-
**Note on the `AgreementCSP` interface:**
The `innerListCSP` satisfies all three structural properties of `AgreementCSP`
(strict-on-left, lenient-on-right, determined-by-lists), as proved individually
by `innerListCSP_left_none`, `innerListCSP_right_none`,
`innerListCSP_determined_by_lists`, and `innerListCSP_planted_sat` above.

A direct bundling into `AgreementCSP` is not done because:
(a) `AgreementCSP` uses `Fin q` for codeword components while
    `localListDecode` returns `ZMod q` values, requiring a coercion layer.
(b) The proof chain uses `TwoCSP` and `AgreementCSPOnExpander` directly,
    so an `AgreementCSP` instance would be unused infrastructure.
The individual lemmas above provide the same formal guarantees without
the type-coercion overhead.
-/

/-- **The inner-list projection** π : per-vertex coset labeling.

    For each left vertex u and list index j, applies the coset projection
    π_X : C_X → W_X to the local hypothesis L_u(j), yielding the W_X
    coset label. Two hypotheses with the same W_X label are indistinguishable
    to the CSP (they differ only by a C_Z⊥ gauge block).

    The effective alphabet after projection is |W_X| = q^{b_out}. -/
def QAELDecoderConfig.innerListProjection {q : ℕ} [NeZero q]
    (cfg : QAELDecoderConfig q)
    (received : cfg.data.ReceivedWord) :
    Fin cfg.data.n → Fin cfg.ell_in → Option (↥cfg.data.splitX.W_X) :=
  fun u j =>
    match cfg.localListDecode received u j with
    | some c =>
      -- If c ∈ C_X, project to the W_X component via π_X
      if hc : c ∈ cfg.data.innerCode.C_X then
        some (cfg.data.splitX.pi_X ⟨c, hc⟩)
      else
        none  -- Should not happen if localListDecode is correct
    | none => none

-- **Stage 2**: Weak-regularity preprocessing and factor enumeration.
--
--   1. Build the inner-list CSP instance I^{X,inLD}_{ỹ}
--   2. Apply weak regularity (Theorem 2.6) with γ = gammaCanonical(ε, ℓ_in)
--      to the constraint indicators of the (one-sided projected) CSP
--   3. Extract the left factor B_L
--   4. Enumerate all B_L-measurable left index labelings a : L → [ℓ_in]
--
--   Output: a list A of factor-measurable labelings.
--   Size of A: ℓ_in^{2^{O(ℓ_in²/γ²)}} = ℓ_in^{2^{O(ℓ_in⁶/ε⁶)}} (constant).
--
--   The implementation uses Szemerédi's weak regularity lemma (Theorem 2.6)
--   and one-sided concentration (Lemma 3.4 / Corollary 3.7). The list must
--   be non-trivial: for every planted codeword within the decoding radius,
--   the list contains a labeling that is close to the planted left labeling.
--
--   The WR preprocessing axiom (`weakReg_preprocessing_valid`) is placed
--   after the Stage 3 definitions it references (alphaParam, etaConcParam,
--   outerSymbolLabeling, leftCosetLabeling).

-- ============================================================================
-- Stage 3: Outer stitching
-- ============================================================================

/-- The left-rectangle loss parameter α = (λ/d)² · 4/ε².
    This bounds the fraction of left vertices outside the good rectangle S_z. -/
def QAELDecoderConfig.alphaParam {q : ℕ} (cfg : QAELDecoderConfig q) : ℝ :=
  (cfg.data.lambda / ↑cfg.data.d) ^ 2 * (4 / cfg.eps ^ 2)

/-- The worst-case concentration error η_conc = (5ε²/32) · 1/(1-α).
    Under the spectral hypothesis, α < 1 so this is well-defined. -/
def QAELDecoderConfig.etaConcParam {q : ℕ} (cfg : QAELDecoderConfig q) : ℝ :=
  (5 * cfg.eps ^ 2 / 32) * (1 / (1 - cfg.alphaParam))

/-- **The stitching inequality** (Eq. 4.stitch-radius in the paper):
    The outer decoder's correction radius ρ_out must satisfy
      ρ_out ≥ α + η_conc
    where α is the left-rectangle loss and η_conc is the concentration error.

    This ensures that after concentration produces a left labeling
    differing from the planted labeling on ≤ (α + η_conc)n vertices,
    the outer decoder can still recover the correct outer coset. -/
def QAELDecoderConfig.stitchingInequality {q : ℕ}
    (cfg : QAELDecoderConfig q) : Prop :=
  cfg.alphaParam < 1 ∧
  cfg.outerDecoder.rho_out ≥ cfg.alphaParam + cfg.etaConcParam

/-- Convert a labeling of inner codeword indices to a left coset labeling.

    For each u ∈ L:
      ŵ(u) = π_X(L_u(a(u))) if L_u(a(u)) ≠ ⊥, else 0 ∈ W_X -/
def QAELDecoderConfig.leftCosetLabeling {q : ℕ} (cfg : QAELDecoderConfig q)
    (localLists : Fin cfg.data.n → Fin cfg.ell_in → Option (Fin cfg.data.d → ZMod q))
    (labeling : Fin cfg.data.n → Fin cfg.ell_in) :
    Fin cfg.data.n → (Fin cfg.data.d → ZMod q) :=
  fun u =>
    match localLists u (labeling u) with
    | some h =>
      -- Project h ∈ C_X onto W_X via π_X, then embed back into F_q^d
      -- In the full version, this would require h ∈ C_X; we take π_X of the
      -- W_X component. Since we work abstractly, we return h as-is and note
      -- that the coset label is extracted by the embedding inverse below.
      h
    | none => 0  -- Default: zero vector

/-- Convert a left labeling in (F_q^d)^L to outer symbols in (F_q^{b_out})^L.

    For each u ∈ L:
      ŷ_u = φ_X⁻¹(π_X(ŵ_u)) ∈ F_q^{b_out}

    Since φ_X is a bijection W_X → F_q^{b_out}, we use its inverse. -/
def QAELDecoderConfig.outerSymbolLabeling {q : ℕ} (cfg : QAELDecoderConfig q)
    (leftLabeling : Fin cfg.data.n → (Fin cfg.data.d → ZMod q)) :
    Fin cfg.data.n → (Fin cfg.data.b_out → ZMod q) :=
  fun u =>
    -- Apply φ_X⁻¹ ∘ π_X to the left label:
    -- 1. If h ∈ C_X, project onto W_X via π_X to strip the C_Z⊥ component
    -- 2. Apply φ_X⁻¹ to get the outer symbol in F_q^{b_out}
    -- The π_X projection is essential: z_u = φ_X(y_z_u) + g_u with g_u ∈ C_Z⊥,
    -- and π_X strips g_u so that φ_X⁻¹(π_X(z_u)) = y_z_u.
    if h : leftLabeling u ∈ cfg.data.innerCode.C_X then
      Function.invFun cfg.data.embedding.phi_X
        (cfg.data.splitX.pi_X ⟨leftLabeling u, h⟩)
    else
      -- Fallback for non-C_X inputs (shouldn't arise in the pipeline)
      Function.invFun (fun a => Submodule.subtype cfg.data.splitX.W_X
        (cfg.data.embedding.phi_X a)) (leftLabeling u)

-- ============================================================================
-- Stage 2 (cont.): Pointwise helper lemmas
-- ============================================================================

/-- `leftCosetLabeling` is pointwise: the value at u depends only on `labeling u`. -/
theorem leftCosetLabeling_pointwise {q : ℕ} (cfg : QAELDecoderConfig q)
    (localLists : Fin cfg.data.n → Fin cfg.ell_in → Option (Fin cfg.data.d → ZMod q))
    (a b : Fin cfg.data.n → Fin cfg.ell_in)
    (u : Fin cfg.data.n) (h : a u = b u) :
    cfg.leftCosetLabeling localLists a u = cfg.leftCosetLabeling localLists b u := by
  simp only [QAELDecoderConfig.leftCosetLabeling, h]

/-- `outerSymbolLabeling` is pointwise: the value at u depends only on `leftLabeling u`. -/
theorem outerSymbolLabeling_pointwise {q : ℕ} (cfg : QAELDecoderConfig q)
    (f g : Fin cfg.data.n → (Fin cfg.data.d → ZMod q))
    (u : Fin cfg.data.n) (h : f u = g u) :
    cfg.outerSymbolLabeling f u = cfg.outerSymbolLabeling g u := by
  unfold QAELDecoderConfig.outerSymbolLabeling
  rw [h]

/-- Composing the two pointwise lemmas: if two labelings agree at u, then
    the full pipeline (leftCosetLabeling → outerSymbolLabeling) agrees at u. -/
theorem outerSymbol_pipeline_pointwise {q : ℕ} (cfg : QAELDecoderConfig q)
    (localLists : Fin cfg.data.n → Fin cfg.ell_in → Option (Fin cfg.data.d → ZMod q))
    (a b : Fin cfg.data.n → Fin cfg.ell_in)
    (u : Fin cfg.data.n) (h : a u = b u) :
    cfg.outerSymbolLabeling (cfg.leftCosetLabeling localLists a) u =
    cfg.outerSymbolLabeling (cfg.leftCosetLabeling localLists b) u := by
  exact outerSymbolLabeling_pointwise cfg _ _ u (leftCosetLabeling_pointwise cfg localLists a b u h)

-- ============================================================================
-- Stage 2 (cont.): WR preprocessing — derived properties and axiom
-- ============================================================================

/-- **Spectral hypothesis implies α < 1** when ε⁴ ≤ 2³¹·ℓ_in⁴.
    This is the key quantitative consequence: the spectral condition ensures
    the good rectangle covers most left vertices.

    The bound ε⁴ ≤ 2³¹·ℓ_in⁴ holds for all practical parameter choices
    (it's equivalent to ε ≤ 2^(31/4)·ℓ_in ≈ 181·ℓ_in).

    Note: placed here (before helpers) so `alpha_lt_one_of_spectral` can call it. -/
theorem QAELDecoderConfig.spectral_implies_alpha_lt_one' {q : ℕ}
    (cfg : QAELDecoderConfig q)
    (h_d_pos : 0 < cfg.data.d)
    (h_spectral : cfg.spectralHypothesis)
    (h_eps_bound : cfg.eps ^ 4 ≤ 2 ^ 31 * (↑cfg.ell_in : ℝ) ^ 4) :
    cfg.alphaParam < 1 := by
  unfold alphaParam
  unfold spectralHypothesis spectralCondition at h_spectral
  have hd_r : (0 : ℝ) < ↑cfg.data.d := Nat.cast_pos.mpr h_d_pos
  have heps := cfg.eps_pos
  have hell_r : (0 : ℝ) < ↑cfg.ell_in := Nat.cast_pos.mpr cfg.ell_in_pos
  have h_ratio_le : cfg.data.lambda / ↑cfg.data.d ≤ 1 :=
    div_le_one_of_le₀ cfg.data.isExpander.lambda_le_d (le_of_lt hd_r)
  have h_ratio_nn : 0 ≤ cfg.data.lambda / ↑cfg.data.d :=
    div_nonneg cfg.data.isExpander.lambda_nonneg (le_of_lt hd_r)
  have h_sq_le : (cfg.data.lambda / ↑cfg.data.d) ^ 2 ≤
      cfg.data.lambda / ↑cfg.data.d := by
    rw [sq]; exact mul_le_of_le_one_left h_ratio_nn h_ratio_le
  suffices hsuff : cfg.data.lambda / ↑cfg.data.d * (4 / cfg.eps ^ 2) < 1 by
    calc (cfg.data.lambda / ↑cfg.data.d) ^ 2 * (4 / cfg.eps ^ 2)
        ≤ cfg.data.lambda / ↑cfg.data.d * (4 / cfg.eps ^ 2) :=
          mul_le_mul_of_nonneg_right h_sq_le
            (div_nonneg (by norm_num) (sq_nonneg _))
      _ < 1 := hsuff
  have heps2_pos : (0 : ℝ) < cfg.eps ^ 2 := sq_pos_of_pos heps
  have h_rhs_pos : (0 : ℝ) < 4 / cfg.eps ^ 2 := div_pos (by norm_num) heps2_pos
  have step1 : cfg.data.lambda / ↑cfg.data.d * (4 / cfg.eps ^ 2) <
      cfg.eps ^ 6 / (2 ^ 33 * (↑cfg.ell_in : ℝ) ^ 4) * (4 / cfg.eps ^ 2) :=
    mul_lt_mul_of_pos_right h_spectral h_rhs_pos
  have step2 : cfg.eps ^ 6 / (2 ^ 33 * (↑cfg.ell_in : ℝ) ^ 4) *
      (4 / cfg.eps ^ 2) =
      4 * cfg.eps ^ 4 / (2 ^ 33 * (↑cfg.ell_in : ℝ) ^ 4) := by
    field_simp
    ring
  have h_denom_pos : (0 : ℝ) < 2 ^ 33 * (↑cfg.ell_in : ℝ) ^ 4 := by positivity
  have step3 : 4 * cfg.eps ^ 4 / (2 ^ 33 * (↑cfg.ell_in : ℝ) ^ 4) ≤ 1 := by
    rw [div_le_one h_denom_pos]
    have h4 : (4 : ℝ) * 2 ^ 31 = 2 ^ 33 := by norm_num
    nlinarith
  linarith

/-- A `QAELDecoderConfig` implies the outer code has a nonzero codeword.
    Proof: if no nonzero codeword existed, `delta_R = sInf ∅ = 0`, contradicting
    `eps_lt_deltaR` (since `eps > 0`). -/
theorem QAELDecoderConfig.has_nonzero_outer_codeword {q : ℕ} [NeZero q]
    (cfg : QAELDecoderConfig q) :
    ∃ y : Fin cfg.data.n → ZMod q, y ∈ cfg.data.outerCode.C_X ∧ y ≠ 0 := by
  by_contra h_none
  push_neg at h_none
  have h_deltaR : cfg.data.delta_R = 0 := by
    unfold QAELData.delta_R
    have h_empty : { r : ℝ | ∃ y : Fin cfg.data.n → ZMod q,
        y ∈ cfg.data.outerCode.C_X ∧ y ≠ 0 ∧
        r = ↑(cfg.data.rightNeighborhood (vecSupport y)).card / (↑cfg.data.n : ℝ) } = ∅ := by
      rw [Set.eq_empty_iff_forall_not_mem]
      rintro r ⟨y, hy, hy_ne, _⟩
      exact hy_ne (h_none y hy)
    rw [h_empty, Real.sInf_empty]
  linarith [cfg.eps_pos, cfg.eps_lt_deltaR]

/-- A `QAELDecoderConfig` implies `n > 0`.
    Proof: if `n = 0`, all functions `Fin 0 → ZMod q` are equal (vacuously),
    so no nonzero codeword can exist, contradicting `has_nonzero_outer_codeword`. -/
theorem QAELDecoderConfig.n_pos {q : ℕ} [NeZero q]
    (cfg : QAELDecoderConfig q) : 0 < cfg.data.n := by
  by_contra h
  push_neg at h
  have hn : cfg.data.n = 0 := Nat.eq_zero_of_le_zero h
  obtain ⟨y, _, hy_ne⟩ := cfg.has_nonzero_outer_codeword
  exact hy_ne (funext (fun i => absurd i.isLt (by omega)))

/-- A `QAELDecoderConfig` implies `ε < 1`.
    Proof: `ε < δ_R ≤ 1` (the latter from `delta_R_le_one` with `n > 0` and nontriviality). -/
theorem QAELDecoderConfig.eps_lt_one {q : ℕ} [NeZero q]
    (cfg : QAELDecoderConfig q) : cfg.eps < 1 :=
  lt_of_lt_of_le cfg.eps_lt_deltaR
    (cfg.data.delta_R_le_one cfg.n_pos cfg.has_nonzero_outer_codeword)

/-- The spectral hypothesis (with `d > 0`) implies `α < 1`, using only
    decoder config properties. The required bound `ε⁴ ≤ 2³¹·ℓ_in⁴` follows
    from `ε < 1` and `ℓ_in ≥ 1`. -/
theorem QAELDecoderConfig.alpha_lt_one_of_spectral {q : ℕ} [NeZero q]
    (cfg : QAELDecoderConfig q) (h_d_pos : 0 < cfg.data.d)
    (h_spectral : cfg.spectralHypothesis) :
    cfg.alphaParam < 1 := by
  apply cfg.spectral_implies_alpha_lt_one' h_d_pos h_spectral
  -- Need: eps ^ 4 ≤ 2 ^ 31 * (↑cfg.ell_in : ℝ) ^ 4
  -- From eps < 1 and ell_in ≥ 1:
  have h_eps_lt := cfg.eps_lt_one
  have h_ell_r : (1 : ℝ) ≤ (↑cfg.ell_in : ℝ) := by exact_mod_cast cfg.ell_in_pos
  calc cfg.eps ^ 4
      ≤ 1 ^ 4 := pow_le_pow_left₀ (le_of_lt cfg.eps_pos) (le_of_lt h_eps_lt) 4
    _ = 1 := one_pow 4
    _ ≤ (↑cfg.ell_in : ℝ) ^ 4 :=
        one_le_pow₀ h_ell_r
    _ ≤ 2 ^ 31 * (↑cfg.ell_in : ℝ) ^ 4 :=
        le_mul_of_one_le_left (by positivity) (by norm_num)

/-- `0 < S.card` follows from `|S| ≥ (1 - α) · n` when `α < 1` and `n > 0`. -/
theorem card_pos_of_large_subset {n : ℕ} {S : Finset (Fin n)}
    (alpha : ℝ) (h_alpha_lt : alpha < 1) (h_n_pos : 0 < n)
    (h_large : (↑S.card : ℝ) ≥ (1 - alpha) * ↑n) : 0 < S.card := by
  by_contra h
  push_neg at h
  have hS0 : S.card = 0 := Nat.eq_zero_of_le_zero h
  rw [hS0] at h_large; simp at h_large
  have : (0 : ℝ) < (1 - alpha) * ↑n :=
    mul_pos (by linarith) (Nat.cast_pos.mpr h_n_pos)
  linarith

/-- **Weak regularity factor construction** (Theorem, from FK regularity).

    Given a decoder configuration with spectral hypothesis, the Frieze-Kannan
    weak regularity lemma (`frieze_kannan_regularity` in WeakRegularity.lean)
    applied to the inner-list CSP constraint indicators produces an
    `AgreementCSPOnExpander` instance with:
    · Bounded-atom left factor (at most 2^{4096·ℓ⁶·⌈1/ε⁶⌉} atoms)
    · Canonical weak regularity parameter γ = ε³/(32·ℓ²)
    · Positive expander degree (needed for concentration arithmetic)

    **Proved from**: `frieze_kannan_regularity` (the only external axiom used).

    **Construction**:
    1. Build `TwoCSP` from `cfg.innerListCSP received` (already defined)
    2. Set γ = gammaCanonical(ε, ℓ) = ε³/(32·ℓ²)
    3. For each (a,b) ∈ [ℓ]², apply `frieze_kannan_regularity` to the
       constraint indicator g_{a,b} with scale B = n·d, obtaining
       `WeakRegDecomp` with p ≤ 4/γ² terms and cut norm ≤ γ·nd
    4. Collect left (resp. right) cut sets from all ℓ² decompositions;
       total ≤ 4ℓ²/γ² by `total_cuts_bound`
    5. Build `factorL = factorFromCuts(all left cuts)` with
       numAtoms ≤ 2^(4ℓ²/γ²) ≤ 2^(4096·ℓ⁶·⌈1/ε⁶⌉)
    6. The `factorL_from_decomps` condition holds by `factorFromCuts_same_atom`:
       elements in the same atom have identical membership in all cut sets. -/
theorem wr_factor_construction {q : ℕ} [NeZero q]
    (cfg : QAELDecoderConfig q)
    (received : cfg.data.ReceivedWord)
    (_h_spectral : cfg.spectralHypothesis) :
    ∃ (A : AgreementCSPOnExpander cfg.data.n cfg.data.d cfg.ell_in),
      -- (i) Factor atom bound matching the WR preprocessing bound
      A.factorL.numAtoms ≤ 2 ^ (4096 * cfg.ell_in ^ 6 * Nat.ceil (1 / cfg.eps ^ 6)) ∧
      -- (ii) gamma is the canonical choice
      A.gamma = gammaCanonical cfg.eps cfg.ell_in ∧
      -- (iii) The expander degree is positive
      (0 : ℕ) < cfg.data.d ∧
      -- (iv) The CSP is the inner-list CSP
      A.csp = cfg.innerListCSP received := by
  -- ── Step 1: basic parameters ──────────────────────────────────────────────
  let csp := cfg.innerListCSP received
  let γ := gammaCanonical cfg.eps cfg.ell_in
  have hγ : 0 < γ := gammaCanonical_pos cfg.eps_pos cfg.ell_in_pos
  have h_d_pos : 0 < cfg.data.d := cfg.data.d_pos
  have h_n_pos : 0 < cfg.data.n := cfg.n_pos
  have h_nd_pos : (0 : ℝ) < ↑cfg.data.n * ↑cfg.data.d :=
    mul_pos (Nat.cast_pos.mpr h_n_pos) (Nat.cast_pos.mpr h_d_pos)
  -- Constraint indicators are {0,1}-valued, so bounded by 1
  have h_bounded : ∀ a b, ∀ u v : Fin cfg.data.n,
      |(↑(constraintIndicator csp a b u v) : ℝ)| ≤ 1 := by
    intro a b u v; simp only [constraintIndicator]; split <;> simp
  -- ── Step 2: apply FK regularity ℓ² times ─────────────────────────────────
  -- For each (a,b) ∈ [ℓ]², decompose the constraint indicator
  let decomps : Fin cfg.ell_in → Fin cfg.ell_in → WeakRegDecomp cfg.data.n :=
    fun a b => (frieze_kannan_regularity cfg.data.n cfg.data.d
      (fun u v => ↑(constraintIndicator csp a b u v))
      cfg.data.graph cfg.data.lambda cfg.data.isExpander
      γ hγ h_n_pos h_d_pos (h_bounded a b)).choose
  -- Extract the FK guarantees for each (a,b)
  have h_fk : ∀ a b,
      ((decomps a b).p : ℝ) ≤ 4 / γ ^ 2 ∧
      ∀ (f : CutFunction cfg.data.n),
        |innerProd (fun u v => ↑(constraintIndicator csp a b u v) -
            (decomps a b).eval u v)
          (fun u v => f.eval u v)| ≤ γ * (↑cfg.data.n * ↑cfg.data.d) :=
    fun a b => (frieze_kannan_regularity cfg.data.n cfg.data.d
      (fun u v => ↑(constraintIndicator csp a b u v))
      cfg.data.graph cfg.data.lambda cfg.data.isExpander
      γ hγ h_n_pos h_d_pos (h_bounded a b)).choose_spec
  -- ── Step 3: build factors from collected cut sets ─────────────────────────
  -- Collect all left cut membership predicates into a single list
  let allLeftCuts : List (Fin cfg.data.n → Bool) :=
    (List.finRange cfg.ell_in).flatMap fun a =>
      (List.finRange cfg.ell_in).flatMap fun b =>
        (List.finRange (decomps a b).p).map fun t =>
          fun u => decide (u ∈ ((decomps a b).cuts t).S)
  -- Similarly for right cuts
  let allRightCuts : List (Fin cfg.data.n → Bool) :=
    (List.finRange cfg.ell_in).flatMap fun a =>
      (List.finRange cfg.ell_in).flatMap fun b =>
        (List.finRange (decomps a b).p).map fun t =>
          fun u => decide (u ∈ ((decomps a b).cuts t).T)
  let factorL := factorFromCuts allLeftCuts
  let factorR := factorFromCuts allRightCuts
  -- ── Step 4: assemble the AgreementCSPOnExpander record ────────────────────
  refine ⟨{
    graph := cfg.data.graph
    lambda := cfg.data.lambda
    isExpander := cfg.data.isExpander
    csp := csp
    csp_graph := rfl
    gamma := γ
    gamma_pos := hγ
    decomps := decomps
    decomps_bound := fun a b => (h_fk a b).1
    decomps_approx := fun a b f => (h_fk a b).2 f
    factorL := factorL
    factorR := factorR
    factorL_bound := ?factorL_bound
    factorL_from_decomps := ?factorL_from_decomps
    factorR_from_decomps := ?factorR_from_decomps
  }, ?h_atoms, rfl, h_d_pos, rfl⟩
  -- ── Subgoal: factorL_bound ────────────────────────────────────────────────
  case factorL_bound =>
    -- factorL.numAtoms = 2^(allLeftCuts.length)
    -- allLeftCuts.length ≤ ∑_a ∑_b (decomps a b).p (as ℕ)
    -- The sum as ℝ ≤ ell² * 4/γ² = 4*ell²/γ²
    -- Since the sum is ℕ, sum ≤ ⌈4*ell²/γ²⌉
    show factorL.numAtoms ≤ 2 ^ Nat.ceil (4 * ↑cfg.ell_in ^ 2 / γ ^ 2)
    simp only [factorL, factorFromCuts_numAtoms]
    apply Nat.pow_le_pow_right (by omega)
    -- Need: allLeftCuts.length ≤ ⌈4 * ell² / γ²⌉
    -- allLeftCuts.length = total number of left cuts across all decompositions
    -- Each (a,b) contributes (decomps a b).p cuts
    -- Total as ℝ ≤ ∑_a ∑_b 4/γ² = ell² * 4/γ² = 4*ell²/γ²
    -- As ℕ ≤ ⌈4*ell²/γ²⌉
    have h_len : (allLeftCuts.length : ℝ) ≤ 4 * ↑cfg.ell_in ^ 2 / γ ^ 2 := by
      -- allLeftCuts.length = Σ_a Σ_b (decomps a b).p
      -- Each (decomps a b).p ≤ 4/γ² as reals
      -- Total ≤ ell_in² * 4/γ²
      have h_bound : ∀ a b, ((decomps a b).p : ℝ) ≤ 4 / γ ^ 2 :=
        fun a b => (h_fk a b).1
      -- allLeftCuts is a nested flatMap of finRange, so its length
      -- is bounded by ∑_a ∑_b (decomps a b).p ≤ ell² * (4/γ²)
      -- We avoid simp on the nested flatMap and instead bound directly.
      have h_le_sum : allLeftCuts.length =
          ∑ a : Fin cfg.ell_in, ∑ b : Fin cfg.ell_in, (decomps a b).p := by
        simp only [allLeftCuts, List.length_flatMap, Function.comp_apply,
                    List.length_map, List.length_finRange]
        simp only [Fin.sum_univ_def]
        congr 1; congr 1; ext a
        simp only [Function.comp_apply, List.length_flatMap,
                    List.length_map, List.length_finRange]
        congr 1; congr 1; ext b
        simp only [Function.comp_apply, List.length_map, List.length_finRange]
      calc (allLeftCuts.length : ℝ)
          = ∑ a : Fin cfg.ell_in, ∑ b : Fin cfg.ell_in,
              ((decomps a b).p : ℝ) := by exact_mod_cast h_le_sum
        _ ≤ ∑ _a : Fin cfg.ell_in, ∑ _b : Fin cfg.ell_in,
              (4 / γ ^ 2) := by
            apply Finset.sum_le_sum; intro a _
            apply Finset.sum_le_sum; intro b _
            exact h_bound a b
        _ = ↑cfg.ell_in * (↑cfg.ell_in * (4 / γ ^ 2)) := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        _ = 4 * ↑cfg.ell_in ^ 2 / γ ^ 2 := by ring
    exact_mod_cast h_len.trans (Nat.le_ceil _)
  -- ── Subgoal: factorL_from_decomps ─────────────────────────────────────────
  case factorL_from_decomps =>
    -- For same-atom elements u, v in factorL, they agree on all cut memberships
    intro a b t u v h_same
    have h_agree := factorFromCuts_same_atom allLeftCuts u v h_same
    -- The predicate `fun x => decide (x ∈ ((decomps a b).cuts t).S)` is in allLeftCuts
    have h_mem : (fun x => decide (x ∈ ((decomps a b).cuts t).S)) ∈ allLeftCuts := by
      simp only [allLeftCuts, List.mem_flatMap, List.mem_map, List.mem_finRange]
      exact ⟨a, trivial, b, trivial, ⟨t, trivial, rfl⟩⟩
    -- Apply same-atom agreement to this specific predicate
    have h_eq := h_agree _ h_mem
    -- Convert: decide (u ∈ S) = decide (v ∈ S) → (u ∈ S ↔ v ∈ S)
    constructor
    · intro hu; by_contra hv
      simp [decide_eq_true_eq, hu, hv] at h_eq
    · intro hv; by_contra hu
      simp [decide_eq_true_eq, hv, hu] at h_eq
  -- ── Subgoal: factorR_from_decomps ─────────────────────────────────────────
  case factorR_from_decomps =>
    intro a b t u v h_same
    have h_agree := factorFromCuts_same_atom allRightCuts u v h_same
    have h_mem : (fun x => decide (x ∈ ((decomps a b).cuts t).T)) ∈ allRightCuts := by
      simp only [allRightCuts, List.mem_flatMap, List.mem_map, List.mem_finRange]
      exact ⟨a, trivial, b, trivial, ⟨t, trivial, rfl⟩⟩
    have h_eq := h_agree _ h_mem
    constructor
    · intro hu; by_contra hv
      simp [decide_eq_true_eq, hu, hv] at h_eq
    · intro hv; by_contra hu
      simp [decide_eq_true_eq, hv, hu] at h_eq
  -- ── Subgoal: h_atoms (outer bound on factorL.numAtoms) ────────────────────
  case h_atoms =>
    -- From factorL_bound: factorL.numAtoms ≤ 2^⌈4*ell²/γ²⌉
    -- Need: ≤ 2^(4096 * ell⁶ * ⌈1/ε⁶⌉)
    -- Since γ = ε³/(32ℓ²), 4ell²/γ² = 4096·ℓ⁶/ε⁶
    -- ⌈4096·ℓ⁶/ε⁶⌉ ≤ 4096·ℓ⁶·⌈1/ε⁶⌉ (since ℓ⁶ is natural)
    show factorL.numAtoms ≤ 2 ^ (4096 * cfg.ell_in ^ 6 * Nat.ceil (1 / cfg.eps ^ 6))
    simp only [factorL, factorFromCuts_numAtoms]
    apply Nat.pow_le_pow_right (by omega)
    -- Need: allLeftCuts.length ≤ 4096 * ell_in^6 * ⌈1/eps^6⌉
    have h_len : (allLeftCuts.length : ℝ) ≤ 4 * ↑cfg.ell_in ^ 2 / γ ^ 2 := by
      have h_bound : ∀ a b, ((decomps a b).p : ℝ) ≤ 4 / γ ^ 2 :=
        fun a b => (h_fk a b).1
      have h_le_sum : allLeftCuts.length =
          ∑ a : Fin cfg.ell_in, ∑ b : Fin cfg.ell_in, (decomps a b).p := by
        simp only [allLeftCuts, List.length_flatMap, Function.comp_apply,
                    List.length_map, List.length_finRange]
        simp only [Fin.sum_univ_def]
        congr 1; congr 1; ext a
        simp only [Function.comp_apply, List.length_flatMap,
                    List.length_map, List.length_finRange]
        congr 1; congr 1; ext b
        simp only [Function.comp_apply, List.length_map, List.length_finRange]
      calc (allLeftCuts.length : ℝ)
          = ∑ a : Fin cfg.ell_in, ∑ b : Fin cfg.ell_in,
              ((decomps a b).p : ℝ) := by exact_mod_cast h_le_sum
        _ ≤ ∑ _a : Fin cfg.ell_in, ∑ _b : Fin cfg.ell_in,
              (4 / γ ^ 2) := by
            apply Finset.sum_le_sum; intro a _
            apply Finset.sum_le_sum; intro b _
            exact h_bound a b
        _ = 4 * ↑cfg.ell_in ^ 2 / γ ^ 2 := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
    -- 4*ell²/γ² = 4096*ell⁶/eps⁶ (substitute γ = eps³/(32ℓ²))
    have h_gamma_subst : 4 * ↑cfg.ell_in ^ 2 / γ ^ 2 =
        4096 * ↑cfg.ell_in ^ 6 / cfg.eps ^ 6 := by
      simp only [γ, gammaCanonical]
      have heps_ne : cfg.eps ≠ 0 := ne_of_gt cfg.eps_pos
      have hell_ne : (cfg.ell_in : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp cfg.ell_in_pos)
      field_simp; ring
    rw [h_gamma_subst] at h_len
    -- ⌈4096*ell⁶/eps⁶⌉ ≤ 4096*ell⁶*⌈1/eps⁶⌉
    have h_ceil_mul : Nat.ceil (4096 * ↑cfg.ell_in ^ 6 / cfg.eps ^ 6) ≤
        4096 * cfg.ell_in ^ 6 * Nat.ceil (1 / cfg.eps ^ 6) := by
      have h_eq : 4096 * ↑cfg.ell_in ^ 6 / cfg.eps ^ 6 =
          (4096 * cfg.ell_in ^ 6 : ℕ) * (1 / cfg.eps ^ 6) := by
        push_cast; ring
      rw [h_eq]
      exact Nat.ceil_le.mpr (by
        push_cast [Nat.cast_mul]
        exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity))
    exact le_trans (by exact_mod_cast h_len.trans (Nat.le_ceil _)) h_ceil_mul

/-- **π_X projection recovers the W_X component under coset equivalence**.
    If z ∈ C_X and z is coset-equivalent to EncX(y) (i.e., z - subtype W_X (φ_X y) ∈ C_Z⊥),
    then π_X(z) = φ_X(y).

    The proof uses the direct sum decomposition C_X = W_X ⊕ (C_X ∩ C_Z⊥):
    z = subtype W_X (φ_X y) + (z - subtype W_X (φ_X y)), where the second
    term lies in C_X ∩ C_Z⊥. Since π_X is the projection onto the first summand,
    π_X(z) = φ_X(y). -/
theorem pi_X_of_cosetEquiv_vertex {q : ℕ} (D : QAELData q)
    (z_val : Fin D.d → ZMod q) (y_val : Fin D.b_out → ZMod q)
    (hz : z_val ∈ D.innerCode.C_X)
    (h_coset : z_val - Submodule.subtype D.splitX.W_X (D.embedding.phi_X y_val) ∈
      stdOrthPerp D.innerCode.C_Z) :
    D.splitX.pi_X ⟨z_val, hz⟩ = D.embedding.phi_X y_val := by
  -- The key insight: z_val = w + g where w = subtype W_X (phi_X y_val) ∈ W_X
  -- and g = z_val - w ∈ C_X ∩ C_Z⊥.
  -- pi_X extracts the W_X component via the restricted projection.
  set w := D.embedding.phi_X y_val with hw_def
  set w_val := Submodule.subtype D.splitX.W_X w with hw_val_def
  set g_val := z_val - w_val with hg_val_def
  -- g_val ∈ C_X (since z_val ∈ C_X and w_val ∈ W_X ⊆ C_X)
  have hw_in_CX : w_val ∈ D.innerCode.C_X :=
    D.splitX.W_X_le (Submodule.coe_mem w)
  have hg_in_CX : g_val ∈ D.innerCode.C_X := by
    rw [hg_val_def]; exact D.innerCode.C_X.sub_mem hz hw_in_CX
  -- g_val ∈ C_X ∩ C_Z⊥
  have hg_in_inter : g_val ∈ D.innerCode.C_X ⊓ stdOrthPerp D.innerCode.C_Z :=
    Submodule.mem_inf.mpr ⟨hg_in_CX, h_coset⟩
  -- z_val = w_val + g_val
  have hz_decomp : (⟨z_val, hz⟩ : ↥D.innerCode.C_X) =
      ⟨w_val, hw_in_CX⟩ + ⟨g_val, hg_in_CX⟩ :=
    Subtype.ext (by simp [hg_val_def])
  -- Use linearity: pi_X(z) = pi_X(w) + pi_X(g)
  rw [hz_decomp, map_add]
  -- W_X component projects to itself
  have hw_mem : w_val ∈ D.splitX.W_X := Submodule.coe_mem w
  have h_proj_w : D.splitX.pi_X ⟨w_val, hw_in_CX⟩ = w := by
    have := D.splitX.pi_X_of_W_X w_val hw_mem
    convert this using 1
  -- Stabilizer component projects to 0
  have h_proj_g : D.splitX.pi_X ⟨g_val, hg_in_CX⟩ = 0 := by
    have := D.splitX.pi_X_of_stab g_val hg_in_inter
    convert this using 1
  rw [h_proj_w, h_proj_g, add_zero]

/-- **Planted certificate from agreement CSP** (Theorem, QAEL-specific).

    Given an `AgreementCSPOnExpander` A (from weak regularity) with canonical
    gamma, for every planted codeword (z, y_z) within decoding radius, there
    exists a planted `Assignment` x and a good rectangle (S, T) with:
    · Full CSP satisfaction on (S, T)
    · Local robustness with parameter ε
    · |S| ≥ (1 − α)·n left vertices
    · QAEL connection: planted labeling → correct outer symbols on S -/
theorem planted_certificate_from_csp {q : ℕ} [NeZero q]
    (cfg : QAELDecoderConfig q)
    (received : cfg.data.ReceivedWord)
    (_h_spectral : cfg.spectralHypothesis)
    (A : AgreementCSPOnExpander cfg.data.n cfg.data.d cfg.ell_in)
    (_h_gamma : A.gamma = gammaCanonical cfg.eps cfg.ell_in)
    -- The CSP in A is the inner-list CSP constructed from received
    (h_csp : A.csp = cfg.innerListCSP received) :
    ∀ (z : Fin cfg.data.n → (Fin cfg.data.d → ZMod q))
      (y_z : Fin cfg.data.n → (Fin cfg.data.b_out → ZMod q)),
      cfg.data.cosetEquiv z (cfg.data.EncX y_z) →
      -- z is a valid inner codeword at each vertex
      (∀ u, z u ∈ cfg.data.innerCode.C_X) →
      -- z is edge-consistent (Tanner code property)
      (∀ u v : Fin cfg.data.n, ∀ i j : Fin cfg.data.d,
        cfg.data.portIndex u i = v → cfg.data.portIndex v j = u →
        z u i = z v j) →
      -- z appears in the local list at every vertex
      (∀ u : Fin cfg.data.n,
        ∃ j : Fin cfg.ell_in, cfg.localListDecode received u j = some (z u)) →
      ∀ (badRightVertices : Finset (Fin cfg.data.n)),
        (↑badRightVertices.card : ℝ) ≤ cfg.tau * ↑cfg.data.n →
        ∃ (x : Assignment cfg.data.n cfg.ell_in)
          (S T : Finset (Fin cfg.data.n)),
          -- Full CSP satisfaction on the good rectangle
          A.csp.fullySatisfies x S T ∧
          -- Local robustness with parameter ε
          IsLocallyRobust A.csp x S T cfg.eps ∧
          -- S covers at least (1 − α)·n left vertices
          (↑S.card : ℝ) ≥ (1 - cfg.alphaParam) * ↑cfg.data.n ∧
          -- QAEL connection: planted labeling gives correct outer symbols on S
          (∀ u ∈ S,
            cfg.outerSymbolLabeling
              (cfg.leftCosetLabeling (cfg.localListDecode received) x.left) u =
            y_z u) := by
  intro z y_z h_coset h_z_codeword h_edge_consist h_z_listable badRV h_bad
  -- ── Step 1: Good rectangle via EML ──
  have h_bad' : (↑badRV.card : ℝ) ≤ (cfg.delta_dec - cfg.eps) * ↑cfg.data.n := by
    rw [← cfg.tau_eq]; exact h_bad
  obtain ⟨rect, h_z_eq, h_rec_eq, h_eps_eq, h_delta_eq⟩ :=
    goodRectangle_exists cfg.data z received cfg.eps cfg.eps_pos
      cfg.delta_dec cfg.eps_lt_delta_dec cfg.delta_dec_le_one
      badRV h_bad'
  -- ── Step 2: Build planted assignment using h_z_listable ──
  -- For each vertex u, choose the list index j_u with localListDecode = some (z u).
  let planted_fn : Fin cfg.data.n → Fin cfg.ell_in := fun u =>
    (h_z_listable u).choose
  have h_planted_spec : ∀ u,
      cfg.localListDecode received u (planted_fn u) = some (z u) :=
    fun u => (h_z_listable u).choose_spec
  -- Build the full assignment (both left and right use the same planted labeling)
  let x : Assignment cfg.data.n cfg.ell_in := ⟨planted_fn, planted_fn⟩
  -- Use S = rect.S_z, T = rect.T_z
  -- But we need rect.z = z, rect.eps = eps for proper substitution
  -- h_z_eq : rect.z = z, h_rec_eq : rect.received = received, h_eps_eq : rect.eps = cfg.eps
  -- We do NOT subst these: subst h_eps_eq fails (field projection), and partial subst
  -- causes cascading failures. Instead rewrite rect fields locally where needed.
  refine ⟨x, rect.S_z, rect.T_z, ?full_sat, ?robust, ?S_large, ?qael_conn⟩
  -- ── Step 3: Full CSP satisfaction on E(S_z, T_z) ──
  case full_sat =>
    rw [h_csp, TwoCSP.fullySatisfies_iff]
    intro u v hu hv h_edge
    -- Unfold innerListCSP constraint
    show (cfg.innerListCSP received).constraint u v (planted_fn u) (planted_fn v)
    unfold QAELDecoderConfig.innerListCSP
    dsimp only
    rw [h_planted_spec u, h_planted_spec v]
    -- Goal: ∀ i, portIndex u i = v → ∀ j, portIndex v j = u → z u i = z v j
    exact fun i hi j hj => h_edge_consist u v i j hi hj
  -- ── Step 4: Local robustness ──
  case robust =>
    rw [h_csp]
    intro u hu a' ha'
    -- Goal: (↑(violationsOnChange x S_z T_z u a') : ℝ) ≥ eps/2 * ↑d
    -- where x = ⟨planted_fn, planted_fn⟩, the CSP is innerListCSP received.
    --
    -- ── Step 4a: Reconstruct fullySatisfies for the planted assignment ──
    -- (We proved this in the full_sat case but need it here as a hypothesis.)
    set I := cfg.innerListCSP received
    have h_full : I.fullySatisfies ⟨planted_fn, planted_fn⟩ rect.S_z rect.T_z := by
      rw [TwoCSP.fullySatisfies_iff]
      intro u' v hu' hv h_edge
      show (cfg.innerListCSP received).constraint u' v (planted_fn u') (planted_fn v)
      unfold QAELDecoderConfig.innerListCSP
      dsimp only
      rw [h_planted_spec u', h_planted_spec v]
      exact fun i hi j hj => h_edge_consist u' v i j hi hj
    -- ── Step 4b: violationsOnChange as a Finset count ──
    -- violationsOnChange = valRect(x) - valRect(x')
    --   = |E(S,T)| - |{(v,w) ∈ E(S,T) : constraint v w (x'.left v) (x.right w)}|
    -- Under fullySatisfies, the edges NOT at u are all still satisfied by x'.
    -- So violationsOnChange = |{(u,w) ∈ E(S,T) : ¬constraint u w a' (planted_fn w)}|
    -- ── Step 4c: Lower bound via edge counting at u ──
    -- We need to show this count is ≥ eps/2 * d.
    -- Use: edges at u into T_z = d - bad_ports,
    --       bad_ports ≤ (delta_R - eps/2)*d (from S_z_few_bad).
    --
    -- For case localListDecode u a' = none:
    --   constraint u w a' _ = False for all w → all edges at u fail
    --   violations = |E({u}, T_z)| ≥ d - (delta_R - eps/2)*d ≥ eps/2*d.
    --
    -- For case localListDecode u a' = some cu' where cu' ≠ z u
    --   (by localListDecode_injective since a' ≠ planted_fn u):
    --   constraint fails at edges where cu'(port) ≠ z u(port)
    --   violations ≥ blockHammingDist(cu', z u) - bad_ports
    --   Both cu' and z u are C_X codewords within the decoding ball.
    --   By inner code distance, blockHammingDist ≥ min_dist(C_X) ≥ delta_R*d.
    --   [This last step requires the inner code distance bound.]
    --   So violations ≥ delta_R*d - (delta_R - eps/2)*d = eps/2*d.
    --
    -- ── Step 4d: Case split on localListDecode u a' ──
    have h_planted_u := h_planted_spec u  -- localListDecode u (planted_fn u) = some (z u)
    have h_bad := rect.S_z_few_bad u hu   -- bad ports ≤ (delta - eps/2)*d
    rw [h_eps_eq, h_delta_eq] at h_bad   -- replace rect.eps with cfg.eps, rect.delta with cfg.delta_dec
    rcases h_case : cfg.localListDecode received u a' with _ | cu'
    · -- ── Case none: all edges at u fail (constraint = False) ──
      -- localListDecode u a' = none ⟹ match none, some (z v) => False
      -- So every edge from u in E(S_z, T_z) is a violation.
      -- Bound: violations ≥ |E({u}, T_z)| ≥ d - bad_ports ≥ eps/2 * d.
      --
      -- Step 1: Prove all constraints at u fail with label a'
      have h_all_fail : ∀ v ∈ rect.T_z, I.graph.edge u v →
          ¬I.constraint u v a' (planted_fn v) := by
        intro v _ _
        -- Unfold I = innerListCSP received, then substitute match cases
        show ¬(cfg.innerListCSP received).constraint u v a' (planted_fn v)
        unfold QAELDecoderConfig.innerListCSP; dsimp only
        rw [h_case]  -- localListDecode u a' = none
        -- match none, localListDecode v (planted_fn v) => False (second match arm)
        dsimp only
        exact id  -- ¬False
      -- Step 2: Chain of inequalities
      -- violations ≥ |edges from u to T_z| ≥ d - bad_ports ≥ eps/2 * d
      have hd_nonneg : (0 : ℝ) ≤ ↑cfg.data.d := Nat.cast_nonneg _
      calc (↑(I.violationsOnChange ⟨planted_fn, planted_fn⟩
              rect.S_z rect.T_z u a') : ℝ)
          ≥ ((I.graph.leftNeighbors u ∩ rect.T_z).card : ℝ) := by
            -- Under fullySatisfies, only u's edges can lose satisfaction.
            -- Since h_all_fail, ALL edges from u to T_z fail.
            -- So violationsOnChange ≥ |leftNeighbors u ∩ T_z|.
            -- Work in ℕ via Nat.cast_le
            suffices h_nat : (I.graph.leftNeighbors u ∩ rect.T_z).card ≤
                I.violationsOnChange ⟨planted_fn, planted_fn⟩ rect.S_z rect.T_z u a' by
              exact_mod_cast h_nat
            -- violations = valRect(b) - valRect(b'); suffices sum ≤ valRect(b)
            suffices h_key :
                I.valRect ⟨Function.update planted_fn u a', planted_fn⟩
                  rect.S_z rect.T_z +
                (I.graph.leftNeighbors u ∩ rect.T_z).card ≤
                I.valRect ⟨planted_fn, planted_fn⟩ rect.S_z rect.T_z by
              unfold TwoCSP.violationsOnChange; dsimp only; omega
            -- valRect(b) = |E(S,T)| from fullySatisfies
            rw [show I.valRect ⟨planted_fn, planted_fn⟩ rect.S_z rect.T_z =
                (I.graph.edgesBetween rect.S_z rect.T_z).card from h_full]
            -- Express valRect(b') as filter cardinality (definitional)
            have h_val_rfl : I.valRect ⟨Function.update planted_fn u a', planted_fn⟩
                rect.S_z rect.T_z =
                ((I.graph.edgesBetween rect.S_z rect.T_z).filter
                  (fun p : Fin _ × Fin _ => I.constraint p.1 p.2
                    (Function.update planted_fn u a' p.1) (planted_fn p.2))).card := by
              unfold TwoCSP.valRect; rfl
            rw [h_val_rfl]
            -- Inject leftNeighbors u ∩ T_z into edgesBetween via v ↦ (u, v),
            -- disjoint from sat_b'. Their union ⊆ E_ST gives the bound.
            set E_ST := I.graph.edgesBetween rect.S_z rect.T_z
            set sat_b' := E_ST.filter (fun p : Fin _ × Fin _ => I.constraint p.1 p.2
                (Function.update planted_fn u a' p.1) (planted_fn p.2))
            set img := (I.graph.leftNeighbors u ∩ rect.T_z).image (Prod.mk u)
            -- |img| = |leftNeighbors u ∩ T_z| (Prod.mk u is injective)
            have h_img_card : img.card = (I.graph.leftNeighbors u ∩ rect.T_z).card :=
              Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
            -- img ⊆ E_ST (each (u, v) is an edge from u ∈ S_z to v ∈ T_z)
            have h_img_sub : img ⊆ E_ST := by
              intro p hp
              obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
              simp only [Finset.mem_inter, BipartiteGraph.leftNeighbors, Finset.mem_filter,
                Finset.mem_univ, true_and] at hv
              exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv.2⟩, hv.1⟩
            -- img and sat_b' are disjoint (edges at u all fail under a')
            have h_disj : Disjoint img sat_b' := by
              rw [Finset.disjoint_left]
              intro p hp hs
              obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
              rw [Finset.mem_filter] at hs
              have h_constraint := hs.2
              dsimp only at h_constraint
              rw [Function.update_self] at h_constraint
              simp only [Finset.mem_inter, BipartiteGraph.leftNeighbors, Finset.mem_filter,
                Finset.mem_univ, true_and] at hv
              exact h_all_fail v hv.2 hv.1 h_constraint
            -- img ∪ sat_b' ⊆ E_ST, disjoint → |sat_b'| + |img| ≤ |E_ST|
            have h_union := Finset.card_union_of_disjoint h_disj.symm
            have h_sat_sub : sat_b' ⊆ E_ST :=
              fun x hx => (Finset.mem_filter.mp hx).1
            have h_le := Finset.card_le_card
              (Finset.union_subset h_sat_sub h_img_sub)
            rw [← h_img_card, ← h_union]; exact h_le
        _ ≥ ↑cfg.data.d - (cfg.delta_dec - cfg.eps / 2) * ↑cfg.data.d := by
            -- Port counting argument: leftNeighbors u ∩ T_z contains at least
            -- d - |bad ports| elements, where bad ports are bounded by S_z_few_bad.
            -- I.graph = cfg.data.graph (by innerListCSP definition)
            have h_graph_eq : I.graph = cfg.data.graph := by
              show (cfg.innerListCSP received).graph = cfg.data.graph
              unfold QAELDecoderConfig.innerListCSP; rfl
            -- Good ports: {i : Fin d | portIndex u i ∈ T_z}
            set good_ports := Finset.univ.filter fun i : Fin cfg.data.d =>
              cfg.data.portIndex u i ∈ rect.T_z with h_gp_def
            set bad_ports := Finset.univ.filter fun i : Fin cfg.data.d =>
              cfg.data.portIndex u i ∉ rect.T_z with h_bp_def
            -- Partition: good + bad = d
            have h_part : good_ports.card + bad_ports.card = cfg.data.d := by
              have h_total := Finset.filter_card_add_filter_neg_card_eq_card
                (s := (Finset.univ : Finset (Fin cfg.data.d)))
                (p := fun i : Fin cfg.data.d => cfg.data.portIndex u i ∈ rect.T_z)
              simp only [Finset.card_univ, Fintype.card_fin] at h_total
              rw [h_gp_def, h_bp_def]; exact h_total
            -- Image of good ports under portIndex u ⊆ leftNeighbors u ∩ T_z
            have h_img_sub : good_ports.image (cfg.data.portIndex u) ⊆
                cfg.data.graph.leftNeighbors u ∩ rect.T_z := by
              intro v hv
              rw [Finset.mem_image] at hv
              obtain ⟨i, hi, rfl⟩ := hv
              rw [Finset.mem_inter, BipartiteGraph.leftNeighbors, Finset.mem_filter]
              exact ⟨⟨Finset.mem_univ _, cfg.data.port_edge u i⟩,
                (Finset.mem_filter.mp hi).2⟩
            -- good_ports.card ≤ (leftNeighbors u ∩ T_z).card (via injective image)
            have h_good_le : good_ports.card ≤ (I.graph.leftNeighbors u ∩ rect.T_z).card := by
              rw [h_graph_eq]
              calc good_ports.card
                  = (good_ports.image (cfg.data.portIndex u)).card :=
                    (Finset.card_image_of_injOn
                      (fun _ _ _ _ h => cfg.data.port_injective u h)).symm
                _ ≤ _ := Finset.card_le_card h_img_sub
            -- Combine via linarith in ℝ
            have := Nat.cast_le (α := ℝ).mpr h_good_le
            have : (good_ports.card : ℝ) + (bad_ports.card : ℝ) = (cfg.data.d : ℝ) := by
              exact_mod_cast h_part
            linarith [h_bad]
        _ ≥ cfg.eps / 2 * ↑cfg.data.d := by
            -- Arithmetic: d - (δ_dec - ε/2)·d = d·(1 - δ_dec) + (ε/2)·d ≥ (ε/2)·d
            -- since δ_dec ≤ 1.
            nlinarith [cfg.delta_dec_le_one, cfg.delta_dec_pos]
    · -- ── Case some cu': cu' ≠ z u by Finset.toList injectivity ──
      -- Since a' ≠ planted_fn u and both give `some _` at the same vertex u,
      -- the underlying codewords must differ (localListDecode uses Finset.toList).
      have h_ne : cu' ≠ z u := by
        intro heq; subst heq
        exact ha' (localListDecode_injective cfg received u a' (planted_fn u) (z u)
          h_case h_planted_u)
      -- cu' is a C_X codeword (from localListDecode filtering to C_X members)
      have h_cu'_in_CX : cu' ∈ cfg.data.innerCode.C_X := by
        -- localListDecode returns candidates from Finset.univ.filter(c ∈ C_X ∧ ...),
        -- so cu' satisfies the filter predicate which includes c ∈ C_X.
        have h_case' := h_case  -- preserve h_case for later
        unfold QAELDecoderConfig.localListDecode at h_case'
        dsimp only at h_case'
        have h_mem := List.mem_of_get? h_case'
        rw [Finset.mem_toList, Finset.mem_filter] at h_mem
        exact h_mem.2.1
      -- Constraint at (u,v): match some cu', some (z v) => ∀ i, ... → cu'(i) = z_v(j)
      -- Using z's edge consistency z_v(j) = z_u(i), this fails when cu'(i) ≠ z_u(i).
      --
      -- Violations ≥ |{i : Fin d | cu'(i) ≠ (z u)(i) ∧ portIndex u i ∈ T_z}|
      --           ≥ blockHammingDist(cu', z u) - bad_ports
      --
      -- Key insight: By inner_code_dist, cu' ≠ z(u) implies
      -- blockHammingDist(cu', z u) ≥ delta_R · d.
      --
      -- The chain: violations ≥ dist(cu', z_u) - bad_ports
      --                       ≥ delta_R·d - (delta_R - eps/2)·d = (eps/2)·d
      calc (↑(I.violationsOnChange ⟨planted_fn, planted_fn⟩
              rect.S_z rect.T_z u a') : ℝ)
          ≥ (blockHammingDist cu' (z u) : ℝ) -
            (cfg.delta_dec - cfg.eps / 2) * ↑cfg.data.d := by
            -- Violations ≥ |{ports where cu' ≠ z_u}| - |{bad ports}|
            -- = hamming_dist(cu', z_u) - |bad ports|
            -- using h_full for non-u edges + h_bad for bad port bound
            -- ── Proof: violations ≥ blockHammingDist - bad_ports ──
            -- Helper: constraint fails at edges where cu'(port) ≠ z_u(port)
            have h_diff_fail : ∀ (i : Fin cfg.data.d),
                cu' i ≠ (z u) i →
                ¬I.constraint u (cfg.data.portIndex u i) a'
                  (planted_fn (cfg.data.portIndex u i)) := by
              intro i hi_ne
              show ¬(cfg.innerListCSP received).constraint u
                (cfg.data.portIndex u i) a' (planted_fn (cfg.data.portIndex u i))
              unfold QAELDecoderConfig.innerListCSP
              dsimp only
              rw [h_case, h_planted_spec (cfg.data.portIndex u i)]
              dsimp only
              -- Goal: ¬(∀ i', portIndex u i' = portIndex u i →
              --         ∀ j, portIndex (portIndex u i) j = u → cu' i' = z (portIndex u i) j)
              intro h_sat
              have h_uv := cfg.data.port_edge u i
              obtain ⟨j, hj⟩ := cfg.data.port_surj _ u (cfg.data.edge_symm _ _ h_uv)
              exact hi_ne ((h_sat i rfl j hj).trans
                (h_edge_consist u _ i j rfl hj).symm)
            -- Define key Finsets
            set diff_ports := Finset.univ.filter fun i : Fin cfg.data.d =>
              cu' i ≠ (z u) i with h_dp_def
            have h_dp_card : diff_ports.card = blockHammingDist cu' (z u) := by
              unfold blockHammingDist; rfl
            set bad_ports := Finset.univ.filter fun i : Fin cfg.data.d =>
              cfg.data.portIndex u i ∉ rect.T_z with h_bp_def
            set good_diff := diff_ports.filter fun i =>
              cfg.data.portIndex u i ∈ rect.T_z with h_gd_def
            -- |diff_ports| ≤ |good_diff| + |bad_ports|
            -- (every port with cu'(i) ≠ z_u(i) is either good or its target is outside T_z)
            have h_gd_bound : diff_ports.card ≤ good_diff.card + bad_ports.card := by
              calc diff_ports.card
                  ≤ (good_diff ∪ bad_ports).card :=
                    Finset.card_le_card (fun i hi => by
                      rw [Finset.mem_union]
                      by_cases h : cfg.data.portIndex u i ∈ rect.T_z
                      · left; exact Finset.mem_filter.mpr ⟨hi, h⟩
                      · right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
                _ ≤ good_diff.card + bad_ports.card := Finset.card_union_le _ _
            -- violations ≥ good_diff.card (injection + disjointness, as in none case)
            suffices h_viol : good_diff.card ≤
                I.violationsOnChange ⟨planted_fn, planted_fn⟩ rect.S_z rect.T_z u a' by
              -- Cast to ℝ and combine with bad_ports bound
              have h1 := Nat.cast_le (α := ℝ).mpr h_viol
              have h2 : (diff_ports.card : ℝ) ≤
                  (good_diff.card : ℝ) + (bad_ports.card : ℝ) := by
                exact_mod_cast h_gd_bound
              rw [h_dp_card] at h2
              linarith [h_bad]
            -- Reduce to: valRect(b') + good_diff.card ≤ valRect(b)
            suffices h_key :
                I.valRect ⟨Function.update planted_fn u a', planted_fn⟩
                  rect.S_z rect.T_z + good_diff.card ≤
                I.valRect ⟨planted_fn, planted_fn⟩ rect.S_z rect.T_z by
              unfold TwoCSP.violationsOnChange; dsimp only; omega
            rw [show I.valRect ⟨planted_fn, planted_fn⟩ rect.S_z rect.T_z =
                (I.graph.edgesBetween rect.S_z rect.T_z).card from h_full]
            have h_val_rfl : I.valRect ⟨Function.update planted_fn u a', planted_fn⟩
                rect.S_z rect.T_z =
                ((I.graph.edgesBetween rect.S_z rect.T_z).filter
                  (fun p : Fin _ × Fin _ => I.constraint p.1 p.2
                    (Function.update planted_fn u a' p.1)
                    (planted_fn p.2))).card := by
              unfold TwoCSP.valRect; rfl
            rw [h_val_rfl]
            set E_ST := I.graph.edgesBetween rect.S_z rect.T_z
            set sat_b' := E_ST.filter (fun p : Fin _ × Fin _ => I.constraint p.1 p.2
                (Function.update planted_fn u a' p.1) (planted_fn p.2))
            -- Inject good_diff into E_ST via i ↦ (u, portIndex u i)
            have h_graph_eq : I.graph = cfg.data.graph := by
              show (cfg.innerListCSP received).graph = cfg.data.graph
              unfold QAELDecoderConfig.innerListCSP; rfl
            set img := good_diff.image (fun i => (u, cfg.data.portIndex u i))
            -- |img| = |good_diff| (portIndex u is injective)
            have h_img_card : img.card = good_diff.card :=
              Finset.card_image_of_injective _ (fun a b h =>
                cfg.data.port_injective u (Prod.mk.inj h).2)
            -- img ⊆ E_ST (each (u, portIndex u i) is an edge with u ∈ S_z, target ∈ T_z)
            have h_img_sub : img ⊆ E_ST := by
              intro p hp
              obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
              rw [h_gd_def, Finset.mem_filter, h_dp_def, Finset.mem_filter] at hi
              show (u, cfg.data.portIndex u i) ∈ cfg.data.graph.edgesBetween rect.S_z rect.T_z
              exact Finset.mem_filter.mpr
                ⟨Finset.mem_product.mpr ⟨hu, hi.2⟩, cfg.data.port_edge u i⟩
            -- img and sat_b' are disjoint (edges at u where cu'(i) ≠ z_u(i) all fail)
            have h_disj : Disjoint img sat_b' := by
              rw [Finset.disjoint_left]
              intro p hp hs
              obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
              rw [Finset.mem_filter] at hs
              have h_constraint := hs.2
              dsimp only at h_constraint
              rw [Function.update_self] at h_constraint
              rw [h_gd_def, Finset.mem_filter, h_dp_def, Finset.mem_filter] at hi
              exact h_diff_fail i hi.1.2 h_constraint
            -- img ∪ sat_b' ⊆ E_ST, disjoint → |sat_b'| + |img| ≤ |E_ST|
            have h_union := Finset.card_union_of_disjoint h_disj.symm
            have h_sat_sub : sat_b' ⊆ E_ST :=
              fun x hx => (Finset.mem_filter.mp hx).1
            have h_le := Finset.card_le_card
              (Finset.union_subset h_sat_sub h_img_sub)
            rw [← h_img_card, ← h_union]; exact h_le
        _ ≥ cfg.delta_dec * ↑cfg.data.d -
            (cfg.delta_dec - cfg.eps / 2) * ↑cfg.data.d := by
            -- blockHammingDist(cu', z u) ≥ delta_dec * d from inner_code_dist
            have h_dist := cfg.inner_code_dist cu' (z u) h_cu'_in_CX (h_z_codeword u) h_ne
            linarith
        _ ≥ cfg.eps / 2 * ↑cfg.data.d := by
            -- Arithmetic: delta_dec·d - (delta_dec - eps/2)·d = (eps/2)·d
            ring_nf; linarith
  -- ── Step 5: S_z is large ──
  case S_large =>
    have h := rect.S_z_large; rw [h_eps_eq] at h; exact h
  -- ── Step 6: QAEL connection ──
  case qael_conn =>
    intro u hu
    -- leftCosetLabeling(localListDecode, planted_fn) u = z u (the inner codeword)
    -- outerSymbolLabeling(z u) = y_z u (by encoding invertibility)
    have h_lld : cfg.localListDecode received u (planted_fn u) = some (z u) :=
      h_planted_spec u
    show cfg.outerSymbolLabeling
      (cfg.leftCosetLabeling (cfg.localListDecode received) planted_fn) u = y_z u
    -- Step 6a: leftCosetLabeling gives z u
    unfold QAELDecoderConfig.leftCosetLabeling QAELDecoderConfig.outerSymbolLabeling
    dsimp only
    rw [h_lld]
    dsimp only
    -- Now goal involves dif on z u ∈ C_X
    have h_cw_u := h_z_codeword u
    rw [dif_pos h_cw_u]
    -- Goal: Function.invFun phi_X (pi_X ⟨z u, h_cw_u⟩) = y_z u
    -- Step 6c: pi_X ⟨z u, _⟩ = phi_X (y_z u) by coset equivalence
    have h_coset_u : z u - Submodule.subtype cfg.data.splitX.W_X
        (cfg.data.embedding.phi_X (y_z u)) ∈ stdOrthPerp cfg.data.innerCode.C_Z :=
      h_coset u
    have h_pi := pi_X_of_cosetEquiv_vertex cfg.data (z u) (y_z u) h_cw_u h_coset_u
    rw [h_pi]
    -- Goal: Function.invFun phi_X (phi_X (y_z u)) = y_z u
    -- Step 6d: phi_X is injective, so invFun ∘ phi_X = id
    exact Function.leftInverse_invFun cfg.data.embedding.phi_X_iso.1 (y_z u)

/-- **Agreement CSP setup from weak regularity** (Theorem, proved from sub-axioms).

    Combines `wr_factor_construction` (Szemerédi WR decomposition) with
    `planted_certificate_from_csp` (QAEL planted codeword analysis).

    This separation clarifies the proof structure:
    · Sub-axiom A is purely combinatorial (generic WR)
    · Sub-axiom B is QAEL-specific (code structure + decoder correctness) -/
theorem wr_agreement_csp_core {q : ℕ} [NeZero q]
    (cfg : QAELDecoderConfig q)
    (received : cfg.data.ReceivedWord)
    (h_spectral : cfg.spectralHypothesis) :
    ∃ (A : AgreementCSPOnExpander cfg.data.n cfg.data.d cfg.ell_in),
      A.factorL.numAtoms ≤ 2 ^ (4096 * cfg.ell_in ^ 6 * Nat.ceil (1 / cfg.eps ^ 6)) ∧
      A.gamma = gammaCanonical cfg.eps cfg.ell_in ∧
      (0 : ℕ) < cfg.data.d ∧
      (∀ (z : Fin cfg.data.n → (Fin cfg.data.d → ZMod q))
        (y_z : Fin cfg.data.n → (Fin cfg.data.b_out → ZMod q)),
        cfg.data.cosetEquiv z (cfg.data.EncX y_z) →
        (∀ u, z u ∈ cfg.data.innerCode.C_X) →
        (∀ u v : Fin cfg.data.n, ∀ i j : Fin cfg.data.d,
          cfg.data.portIndex u i = v → cfg.data.portIndex v j = u →
          z u i = z v j) →
        (∀ u : Fin cfg.data.n,
          ∃ j : Fin cfg.ell_in, cfg.localListDecode received u j = some (z u)) →
        ∀ (badRightVertices : Finset (Fin cfg.data.n)),
          (↑badRightVertices.card : ℝ) ≤ cfg.tau * ↑cfg.data.n →
          ∃ (x : Assignment cfg.data.n cfg.ell_in)
            (S T : Finset (Fin cfg.data.n)),
            A.csp.fullySatisfies x S T ∧
            IsLocallyRobust A.csp x S T cfg.eps ∧
            (↑S.card : ℝ) ≥ (1 - cfg.alphaParam) * ↑cfg.data.n ∧
            (∀ u ∈ S,
              cfg.outerSymbolLabeling
                (cfg.leftCosetLabeling (cfg.localListDecode received) x.left) u =
              y_z u)) := by
  obtain ⟨A, h_atoms, h_gamma, h_d_pos, h_csp⟩ :=
    wr_factor_construction cfg received h_spectral
  exact ⟨A, h_atoms, h_gamma, h_d_pos,
    planted_certificate_from_csp cfg received h_spectral A h_gamma h_csp⟩

/-- **Agreement CSP setup from weak regularity** (Theorem).

    Derives the full statement including `alphaParam < 1` and `0 < S.card`
    from the core axiom `wr_agreement_csp_core` plus the helper lemmas
    `alpha_lt_one_of_spectral` and `card_pos_of_large_subset`.

    **What is proved here** (not in the core axiom):
    · `cfg.alphaParam < 1`: follows from the spectral hypothesis, `d > 0`,
      `ε < 1` (from `eps_lt_one`), and `ℓ_in ≥ 1`
    · `0 < S.card`: follows from `|S| ≥ (1 - α)·n`, `α < 1`, and `n > 0`

    **What is proved from this theorem** (in `wr_concentration_spectral` below):
    · Application of `concentration_from_full_satisfaction` (Lemma 3.4) to get
      a B_L-measurable labeling close to x.left on S
    · Error counting: outer symbol errors ⊆ {u ∈ S : a ≠ x.left} ∪ (L \ S)
    · Arithmetic: ≤ η·|S| + α·n ≤ (α + η_conc)·n -/
theorem wr_agreement_csp_and_planted {q : ℕ} [NeZero q]
    (cfg : QAELDecoderConfig q)
    (received : cfg.data.ReceivedWord)
    (h_spectral : cfg.spectralHypothesis) :
    ∃ (A : AgreementCSPOnExpander cfg.data.n cfg.data.d cfg.ell_in),
      -- (i) Factor atom bound matching the WR preprocessing bound
      A.factorL.numAtoms ≤ 2 ^ (4096 * cfg.ell_in ^ 6 * Nat.ceil (1 / cfg.eps ^ 6)) ∧
      -- (ii) gamma is the canonical choice
      A.gamma = gammaCanonical cfg.eps cfg.ell_in ∧
      -- (iii) The expander degree is positive
      (0 : ℕ) < cfg.data.d ∧
      -- (iv) α < 1 (consequence of spectral hypothesis; needed for concentration arithmetic)
      cfg.alphaParam < 1 ∧
      -- (v) For every planted codeword within decoding radius:
      (∀ (z : Fin cfg.data.n → (Fin cfg.data.d → ZMod q))
        (y_z : Fin cfg.data.n → (Fin cfg.data.b_out → ZMod q)),
        cfg.data.cosetEquiv z (cfg.data.EncX y_z) →
        (∀ u, z u ∈ cfg.data.innerCode.C_X) →
        (∀ u v : Fin cfg.data.n, ∀ i j : Fin cfg.data.d,
          cfg.data.portIndex u i = v → cfg.data.portIndex v j = u →
          z u i = z v j) →
        (∀ u : Fin cfg.data.n,
          ∃ j : Fin cfg.ell_in, cfg.localListDecode received u j = some (z u)) →
        ∀ (badRightVertices : Finset (Fin cfg.data.n)),
          (↑badRightVertices.card : ℝ) ≤ cfg.tau * ↑cfg.data.n →
          ∃ (x : Assignment cfg.data.n cfg.ell_in)
            (S T : Finset (Fin cfg.data.n)),
            -- Full CSP satisfaction on the good rectangle
            A.csp.fullySatisfies x S T ∧
            -- Local robustness with parameter ε
            IsLocallyRobust A.csp x S T cfg.eps ∧
            -- S covers at least (1 − α)·n left vertices
            (↑S.card : ℝ) ≥ (1 - cfg.alphaParam) * ↑cfg.data.n ∧
            -- S is nonempty (needed for concentration)
            0 < S.card ∧
            -- QAEL connection: planted labeling gives correct outer symbols on S
            (∀ u ∈ S,
              cfg.outerSymbolLabeling
                (cfg.leftCosetLabeling (cfg.localListDecode received) x.left) u =
              y_z u)) := by
  -- Step 1: Get core axiom output
  obtain ⟨A, h_atoms, h_gamma, h_d_pos, h_planted⟩ :=
    wr_agreement_csp_core cfg received h_spectral
  -- Step 2: Derive alphaParam < 1
  have h_alpha_lt : cfg.alphaParam < 1 :=
    cfg.alpha_lt_one_of_spectral h_d_pos h_spectral
  -- Step 3: Package with S.card > 0
  refine ⟨A, h_atoms, h_gamma, h_d_pos, h_alpha_lt, ?_⟩
  intro z y_z h_coset h_z_codeword h_edge_consist h_z_listable badRV h_bad
  obtain ⟨x, S, T, h_full, h_robust, h_S_large, h_qael⟩ :=
    h_planted z y_z h_coset h_z_codeword h_edge_consist h_z_listable badRV h_bad
  exact ⟨x, S, T, h_full, h_robust, h_S_large,
    card_pos_of_large_subset cfg.alphaParam h_alpha_lt cfg.n_pos h_S_large, h_qael⟩

/-- **Weak regularity concentration under spectral hypothesis** (Theorem 2.6 + Lemma 3.4).

    When the spectral condition holds, there exists a factor B_L with bounded atoms
    such that for every planted codeword within decoding radius, some B_L-measurable
    labeling achieves outer symbol error at most (α + η_conc)·n.

    **Proof**: From `wr_agreement_csp_and_planted`, obtain an `AgreementCSPOnExpander`
    A with planted assignment x and good rectangle (S, T). Apply
    `concentration_from_full_satisfaction` (Lemma 3.4) to get a B_L-measurable
    labeling f_tilde with |{u ∈ S : x.left u ≠ f_tilde u}| ≤ η·|S|. Then:
    · On S where f_tilde = x.left: outer symbols match y_z (QAEL connection + pointwise)
    · On S where f_tilde ≠ x.left: at most η·|S| vertices
    · On L \ S: at most α·n vertices (since |S| ≥ (1-α)·n)
    · Total error ≤ η·|S| + α·n = 5ε²/32·n + α·n ≤ (α + η_conc)·n  ∎ -/
theorem wr_concentration_spectral {q : ℕ} [NeZero q]
    (cfg : QAELDecoderConfig q)
    (received : cfg.data.ReceivedWord)
    (h_spectral : cfg.spectralHypothesis) :
    ∃ (B_L : Factor (Fin cfg.data.n)),
      B_L.numAtoms ≤ 2 ^ (4096 * cfg.ell_in ^ 6 * Nat.ceil (1 / cfg.eps ^ 6)) ∧
      ∀ (z : Fin cfg.data.n → (Fin cfg.data.d → ZMod q))
        (y_z : Fin cfg.data.n → (Fin cfg.data.b_out → ZMod q)),
        cfg.data.cosetEquiv z (cfg.data.EncX y_z) →
        (∀ u, z u ∈ cfg.data.innerCode.C_X) →
        (∀ u v : Fin cfg.data.n, ∀ i j : Fin cfg.data.d,
          cfg.data.portIndex u i = v → cfg.data.portIndex v j = u →
          z u i = z v j) →
        (∀ u : Fin cfg.data.n,
          ∃ j : Fin cfg.ell_in, cfg.localListDecode received u j = some (z u)) →
        ∀ (badRightVertices : Finset (Fin cfg.data.n)),
          (↑badRightVertices.card : ℝ) ≤ cfg.tau * ↑cfg.data.n →
          ∃ (a : Fin cfg.data.n → Fin cfg.ell_in),
            B_L.IsMeasurable a ∧
            (↑(Finset.univ.filter fun u : Fin cfg.data.n =>
              cfg.outerSymbolLabeling
                (cfg.leftCosetLabeling (cfg.localListDecode received) a) u ≠
              y_z u).card : ℝ) ≤
            (cfg.alphaParam + cfg.etaConcParam) * ↑cfg.data.n := by
  -- Step 1: Obtain the agreement CSP with planted data
  obtain ⟨A, h_atoms, h_gamma, h_d_pos, h_alpha_lt, h_planted⟩ :=
    wr_agreement_csp_and_planted cfg received h_spectral
  -- Use A.factorL as B_L
  refine ⟨A.factorL, h_atoms, ?_⟩
  -- Step 2: Fix a planted codeword
  intro z y_z h_coset h_z_codeword h_edge_consist h_z_listable badRV h_bad
  obtain ⟨x, S, T, h_full, h_robust, h_S_large, h_S_pos, h_qael⟩ :=
    h_planted z y_z h_coset h_z_codeword h_edge_consist h_z_listable badRV h_bad
  -- Step 3: Apply concentration_from_full_satisfaction (Lemma 3.4)
  --   Conclusion: IsConcentratedOn x.left A.factorL S η
  --   where η = 5 · ℓ² · γ / ε · (n / |S|)
  have h_conc : IsConcentratedOn x.left A.factorL S
      (5 * ↑cfg.ell_in ^ 2 * A.gamma / cfg.eps * (↑cfg.data.n / ↑S.card)) :=
    concentration_from_full_satisfaction A x S T cfg.eps_pos h_d_pos h_full h_robust h_S_pos
  -- Unpack: ∃ f_tilde, measurable ∧ |{u ∈ S : x.left u ≠ f_tilde u}| ≤ η · |S|
  obtain ⟨f_tilde, hf_meas, hf_close⟩ := h_conc
  -- Step 4: f_tilde is our witness labeling
  refine ⟨f_tilde, hf_meas, ?_⟩
  -- Step 5: Error counting
  -- The error set: {u : outerSymbol(f_tilde, u) ≠ y_z u}
  -- Decompose into S-part and complement-part
  set errorSet := Finset.univ.filter fun u : Fin cfg.data.n =>
    cfg.outerSymbolLabeling
      (cfg.leftCosetLabeling (cfg.localListDecode received) f_tilde) u ≠ y_z u
  set mismatchOnS := S.filter fun u : Fin cfg.data.n => f_tilde u ≠ x.left u
  set complement := Finset.univ \ S
  -- Key: errors can only occur where f_tilde ≠ x.left (on S) or outside S
  have h_subset : errorSet ⊆ mismatchOnS ∪ complement := by
    intro u hu
    simp only [errorSet, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    by_cases huS : u ∈ S
    · -- u ∈ S: if f_tilde u = x.left u, then outer symbols match (contradiction)
      by_cases h_eq : f_tilde u = x.left u
      · -- f_tilde u = x.left u → pipeline agrees → outer symbol = y_z u
        exfalso; apply hu
        calc cfg.outerSymbolLabeling
              (cfg.leftCosetLabeling (cfg.localListDecode received) f_tilde) u
            = cfg.outerSymbolLabeling
              (cfg.leftCosetLabeling (cfg.localListDecode received) x.left) u :=
              outerSymbol_pipeline_pointwise cfg _ f_tilde x.left u h_eq
          _ = y_z u := h_qael u huS
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨huS, h_eq⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huS⟩)
  -- Bound the error count
  have h_error_le : (↑errorSet.card : ℝ) ≤ ↑mismatchOnS.card + ↑complement.card := by
    have h1 := Finset.card_le_card h_subset
    have h2 := Finset.card_union_le mismatchOnS complement
    have h3 : errorSet.card ≤ mismatchOnS.card + complement.card := le_trans h1 h2
    exact_mod_cast h3
  -- Bound mismatchOnS via concentration: |mismatchOnS| ≤ η · |S|
  -- Note: mismatchOnS = S.filter (fun u => f_tilde u ≠ x.left u)
  --      = S.filter (fun u => x.left u ≠ f_tilde u)  (by commutativity of ≠)
  have h_mismatch_eq : (mismatchOnS : Finset (Fin cfg.data.n)) =
      S.filter fun u => x.left u ≠ f_tilde u := by
    ext u; simp [mismatchOnS, ne_comm]
  have h_mismatch_le : (↑mismatchOnS.card : ℝ) ≤
      5 * ↑cfg.ell_in ^ 2 * A.gamma / cfg.eps * (↑cfg.data.n / ↑S.card) * ↑S.card := by
    rw [h_mismatch_eq]; exact hf_close
  -- Simplify η · |S|: (5 · ℓ² · γ / ε · (n / |S|)) · |S| = 5 · ℓ² · γ / ε · n
  have h_S_card_pos : (0 : ℝ) < ↑S.card := Nat.cast_pos.mpr h_S_pos
  have hS_ne : (↑S.card : ℝ) ≠ 0 := ne_of_gt h_S_card_pos
  have heps_ne : cfg.eps ≠ 0 := ne_of_gt cfg.eps_pos
  have h_eta_simp : 5 * ↑cfg.ell_in ^ 2 * A.gamma / cfg.eps *
      (↑cfg.data.n / ↑S.card) * ↑S.card =
      5 * ↑cfg.ell_in ^ 2 * A.gamma / cfg.eps * ↑cfg.data.n := by
    field_simp [hS_ne, heps_ne]
    ring
  -- Substitute gamma = gammaCanonical ε ℓ_in = ε³/(32·ℓ²)
  have hell_ne : (cfg.ell_in : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp cfg.ell_in_pos)
  have h_gamma_val : 5 * ↑cfg.ell_in ^ 2 * A.gamma / cfg.eps * ↑cfg.data.n =
      5 * cfg.eps ^ 2 / 32 * ↑cfg.data.n := by
    rw [h_gamma]
    unfold gammaCanonical
    field_simp [heps_ne, hell_ne]
    ring
  -- Bound complement: |Finset.univ \ S| ≤ α · n
  have h_compl_le : (↑complement.card : ℝ) ≤ cfg.alphaParam * ↑cfg.data.n := by
    -- complement = Finset.univ \ S, so complement.card + S.card = n
    have h_add : complement.card + S.card = Fintype.card (Fin cfg.data.n) := by
      simp only [complement, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S),
        Finset.card_univ]
    rw [Fintype.card_fin] at h_add
    have h_Sle : S.card ≤ cfg.data.n := Nat.le_of_lt_succ (by omega)
    have h1 : (↑complement.card : ℝ) = ↑cfg.data.n - ↑S.card := by
      have : complement.card = cfg.data.n - S.card := by omega
      rw [this, Nat.cast_sub h_Sle]
    rw [h1]
    -- Need: n - |S| ≤ α · n, i.e., (1 - α) · n ≤ |S|
    linarith
  -- Combine: error ≤ 5ε²/32 · n + α · n
  have h_sum : (↑errorSet.card : ℝ) ≤
      5 * cfg.eps ^ 2 / 32 * ↑cfg.data.n + cfg.alphaParam * ↑cfg.data.n := by
    calc (↑errorSet.card : ℝ)
        ≤ ↑mismatchOnS.card + ↑complement.card := h_error_le
      _ ≤ (5 * ↑cfg.ell_in ^ 2 * A.gamma / cfg.eps * (↑cfg.data.n / ↑S.card) * ↑S.card) +
          cfg.alphaParam * ↑cfg.data.n := by linarith [h_mismatch_le, h_compl_le]
      _ = 5 * ↑cfg.ell_in ^ 2 * A.gamma / cfg.eps * ↑cfg.data.n +
          cfg.alphaParam * ↑cfg.data.n := by rw [h_eta_simp]
      _ = 5 * cfg.eps ^ 2 / 32 * ↑cfg.data.n + cfg.alphaParam * ↑cfg.data.n := by
          rw [h_gamma_val]
  -- Final step: 5ε²/32 · n + α · n ≤ (α + η_conc) · n
  -- where η_conc = (5ε²/32) · 1/(1-α)
  -- This holds because 5ε²/32 ≤ (5ε²/32)/(1-α) when 0 ≤ α < 1
  suffices h : 5 * cfg.eps ^ 2 / 32 * ↑cfg.data.n + cfg.alphaParam * ↑cfg.data.n ≤
      (cfg.alphaParam + cfg.etaConcParam) * ↑cfg.data.n by linarith
  -- Factor out n and reorder: need 5ε²/32 + α ≤ α + η_conc, i.e. 5ε²/32 ≤ η_conc
  have hn : (0 : ℝ) ≤ ↑cfg.data.n := Nat.cast_nonneg _
  rw [add_mul]
  -- Goal: 5ε²/32 * n + α * n ≤ α * n + η_conc * n
  -- Swap LHS to: α * n + 5ε²/32 * n ≤ α * n + η_conc * n
  rw [show 5 * cfg.eps ^ 2 / 32 * ↑cfg.data.n + cfg.alphaParam * ↑cfg.data.n =
      cfg.alphaParam * ↑cfg.data.n + 5 * cfg.eps ^ 2 / 32 * ↑cfg.data.n from by ring]
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_right _ hn
  -- Need: 5ε²/32 ≤ η_conc = (5ε²/32) · 1/(1-α)
  -- Since 0 ≤ α < 1, we have 0 < 1-α ≤ 1, so 1/(1-α) ≥ 1
  unfold QAELDecoderConfig.etaConcParam
  have h_one_sub_pos : (0 : ℝ) < 1 - cfg.alphaParam := by linarith
  have h_eps2_nn : (0 : ℝ) ≤ 5 * cfg.eps ^ 2 / 32 := by positivity
  -- 5ε²/32 ≤ 5ε²/32 * (1/(1-α)) because 1 ≤ 1/(1-α)
  have h_alpha_nn : (0 : ℝ) ≤ cfg.alphaParam := by
    unfold QAELDecoderConfig.alphaParam; positivity
  have h_inv_ge : (1 : ℝ) ≤ 1 / (1 - cfg.alphaParam) := by
    rw [le_div_iff₀ h_one_sub_pos, one_mul]; linarith
  calc 5 * cfg.eps ^ 2 / 32
      = 5 * cfg.eps ^ 2 / 32 * 1 := by ring
    _ ≤ 5 * cfg.eps ^ 2 / 32 * (1 / (1 - cfg.alphaParam)) :=
        mul_le_mul_of_nonneg_left h_inv_ge h_eps2_nn
    _ = _ := by ring

/-- **Weak regularity factor and capture** (Theorem 2.6 + Lemma 3.4/3.7).

    For any decoder configuration and received word, there exists a factor
    decomposition B_L of the left vertices such that:
    (1) **Bounded atoms**: B_L has at most 2^{O(ℓ⁶/ε⁶)} atoms.
    (2) **Captures planted labelings**: under the spectral hypothesis, for every
        target codeword within the decoding radius, some B_L-measurable labeling
        induces an outer symbol labeling differing from the planted outer codeword
        on at most (α + η_conc)·n left vertices.

    **Proof strategy** (by cases on spectral hypothesis):
    - *Non-spectral case*: A trivial 1-atom factor satisfies the atom bound
      (1 ≤ 2^k for any k), and the capture clause is vacuously true since
      the spectral hypothesis fails.
    - *Spectral case*: Delegated to `wr_concentration_spectral`, which
      encapsulates:
      · Szemerédi's weak regularity lemma (Theorem 2.6): produces B_L from the
        inner-list CSP constraint indicators, with at most 4ℓ²/γ² cut functions
      · One-sided concentration (Lemma 3.4 / Corollary 3.7): the planted left
        assignment is η-concentrated on B_L
      · The concentration witness is B_L-measurable by construction

    The enumeration step (exhaustive search over B_L-measurable labelings)
    and the list size bound are then derived as `weakReg_preprocessing_valid`
    using `enumeration_cost_bound` from the Factor infrastructure. -/
theorem qael_wr_factor_and_capture {q : ℕ} [NeZero q]
    (cfg : QAELDecoderConfig q)
    (received : cfg.data.ReceivedWord) :
    ∃ (B_L : Factor (Fin cfg.data.n)),
      -- (1) Bounded atoms: at most 2^{64 · ℓ⁶ · ⌈1/ε⁶⌉} atoms
      B_L.numAtoms ≤ 2 ^ (4096 * cfg.ell_in ^ 6 * Nat.ceil (1 / cfg.eps ^ 6)) ∧
      -- (2) Under spectral hypothesis, captures planted labelings
      (cfg.spectralHypothesis →
       ∀ (z : Fin cfg.data.n → (Fin cfg.data.d → ZMod q))
         (y_z : Fin cfg.data.n → (Fin cfg.data.b_out → ZMod q)),
         cfg.data.cosetEquiv z (cfg.data.EncX y_z) →
         (∀ u, z u ∈ cfg.data.innerCode.C_X) →
         (∀ u v : Fin cfg.data.n, ∀ i j : Fin cfg.data.d,
           cfg.data.portIndex u i = v → cfg.data.portIndex v j = u →
           z u i = z v j) →
         (∀ u : Fin cfg.data.n,
           ∃ j : Fin cfg.ell_in, cfg.localListDecode received u j = some (z u)) →
         ∀ (badRightVertices : Finset (Fin cfg.data.n)),
           (↑badRightVertices.card : ℝ) ≤ cfg.tau * ↑cfg.data.n →
           ∃ (a : Fin cfg.data.n → Fin cfg.ell_in),
             B_L.IsMeasurable a ∧
             (↑(Finset.univ.filter fun u : Fin cfg.data.n =>
               cfg.outerSymbolLabeling
                 (cfg.leftCosetLabeling (cfg.localListDecode received) a) u ≠
               y_z u).card : ℝ) ≤
             (cfg.alphaParam + cfg.etaConcParam) * ↑cfg.data.n) := by
  by_cases h_spec : cfg.spectralHypothesis
  · -- Spectral case: delegate to the dedicated axiom
    obtain ⟨B_L, h_atoms, h_capture⟩ := wr_concentration_spectral cfg received h_spec
    exact ⟨B_L, h_atoms, fun _ => h_capture⟩
  · -- Non-spectral case: trivial 1-atom factor, vacuous capture
    refine ⟨⟨1, fun _ => ⟨0, Nat.zero_lt_one⟩⟩, ?_, fun h => absurd h h_spec⟩
    -- 1 ≤ 2^k for any k : ℕ
    exact Nat.one_le_pow _ 2 (by omega)

/-- **Weak regularity preprocessing validity** (derived from factor capture + enumeration).

    For any decoder configuration and received word, there exists a list of
    labelings satisfying: (1) bounded size ≤ listSizeBound(ε, ℓ_in), and
    (2) under the spectral hypothesis, captures every planted outer codeword.

    **Proof**: From `qael_wr_factor_and_capture`, obtain factor B_L with
    bounded atoms. Enumerate all B_L-measurable labelings Fin n → Fin ℓ_in
    (at most ℓ_in^{2^{atom bound}} = listSizeBound by `enumeration_cost_bound`).
    The capture property follows since the concentrated labeling is B_L-measurable
    and hence appears in the enumeration. -/
theorem weakReg_preprocessing_valid {q : ℕ} [NeZero q]
    (cfg : QAELDecoderConfig q)
    (received : cfg.data.ReceivedWord) :
    ∃ (labelings : List (Fin cfg.data.n → Fin cfg.ell_in)),
      labelings.length ≤ listSizeBound cfg.eps cfg.ell_in ∧
      (cfg.spectralHypothesis →
       ∀ (z : Fin cfg.data.n → (Fin cfg.data.d → ZMod q))
         (y_z : Fin cfg.data.n → (Fin cfg.data.b_out → ZMod q)),
         cfg.data.cosetEquiv z (cfg.data.EncX y_z) →
         (∀ u, z u ∈ cfg.data.innerCode.C_X) →
         (∀ u v : Fin cfg.data.n, ∀ i j : Fin cfg.data.d,
           cfg.data.portIndex u i = v → cfg.data.portIndex v j = u →
           z u i = z v j) →
         (∀ u : Fin cfg.data.n,
           ∃ j : Fin cfg.ell_in, cfg.localListDecode received u j = some (z u)) →
         ∀ (badRightVertices : Finset (Fin cfg.data.n)),
           (↑badRightVertices.card : ℝ) ≤ cfg.tau * ↑cfg.data.n →
           ∃ a ∈ labelings,
             (↑(Finset.univ.filter fun u : Fin cfg.data.n =>
               cfg.outerSymbolLabeling
                 (cfg.leftCosetLabeling (cfg.localListDecode received) a) u ≠
               y_z u).card : ℝ) ≤
             (cfg.alphaParam + cfg.etaConcParam) * ↑cfg.data.n) := by
  -- Step 1: Obtain the factor B_L from the WR construction axiom
  obtain ⟨B_L, h_atoms, h_capture⟩ := qael_wr_factor_and_capture cfg received
  -- Step 2: Enumerate all B_L-measurable labelings as a List
  haveI : NeZero cfg.ell_in := ⟨Nat.pos_iff_ne_zero.mp cfg.ell_in_pos⟩
  let measurable_set := {f : Fin cfg.data.n → Fin cfg.ell_in // B_L.IsMeasurable f}
  let labelings : List (Fin cfg.data.n → Fin cfg.ell_in) :=
    ((Finset.univ : Finset measurable_set).toList).map (fun f => f.val)
  refine ⟨labelings, ?_, ?_⟩
  · -- Size bound: |labelings| ≤ listSizeBound cfg.eps cfg.ell_in
    have h_len : labelings.length = Fintype.card measurable_set := by
      simp only [labelings, List.length_map, Finset.length_toList, Finset.card_univ]
    rw [h_len]
    exact le_trans (enumeration_cost_bound B_L cfg.ell_in _ h_atoms) (le_refl _)
  · -- Capture property
    intro h_spectral z y_z h_encoding h_z_codeword h_edge_consist h_z_listable
      badRightVertices h_close
    obtain ⟨a, ha_meas, ha_close⟩ := h_capture h_spectral z y_z h_encoding
      h_z_codeword h_edge_consist h_z_listable badRightVertices h_close
    refine ⟨a, ?_, ha_close⟩
    -- a ∈ labelings because a is B_L-measurable
    show a ∈ ((Finset.univ : Finset measurable_set).toList).map (fun f => f.val)
    rw [List.mem_map]
    exact ⟨⟨a, ha_meas⟩, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩

/-- The weak-regularity preprocessing, defined via the axiomatized existence. -/
def QAELDecoderConfig.weakRegPreprocess {q : ℕ} [NeZero q]
    (cfg : QAELDecoderConfig q)
    (received : cfg.data.ReceivedWord) :
    -- List of B_L-measurable left index labelings
    List (Fin cfg.data.n → Fin cfg.ell_in) :=
  (weakReg_preprocessing_valid cfg received).choose

/-- The number of enumerated labelings is bounded independently of n. -/
theorem QAELDecoderConfig.weakRegPreprocess_size {q : ℕ} [NeZero q]
    (cfg : QAELDecoderConfig q) (received : cfg.data.ReceivedWord) :
    (cfg.weakRegPreprocess received).length ≤ listSizeBound cfg.eps cfg.ell_in :=
  (weakReg_preprocessing_valid cfg received).choose_spec.1

-- ============================================================================
-- Stage 3 (cont.): Outer stitching pipeline
-- ============================================================================

/-- **Stage 3**: Outer stitching (QAEL-Stitch_X, Eq. 4.stitch-def).

    For each enumerated labeling a ∈ A:
    1. Convert to left coset labeling:
       ŵ(u) = π_X(L_u(a(u))) if L_u(a(u)) ≠ ⊥, else 0
    2. Form outer input:
       ŷ_u = φ_X⁻¹(ŵ(u)) ∈ F_q^{b_out}
    3. Decode with outer decoder:
       y* = Dec_{D_X}(ŷ)
       If decoding fails, skip this labeling.
    4. Return Enc_X(y*) (representing the coset Enc_X(y*) + F_Z⊥). -/
def QAELDecoderConfig.outerStitch {q : ℕ} (cfg : QAELDecoderConfig q)
    (_received : cfg.data.ReceivedWord)
    (localLists : Fin cfg.data.n → Fin cfg.ell_in → Option (Fin cfg.data.d → ZMod q))
    (labeling : Fin cfg.data.n → Fin cfg.ell_in) :
    -- Output: an optional candidate coset representative (None if outer decoding fails)
    Option (Fin cfg.data.n → (Fin cfg.data.d → ZMod q)) := do
  -- Step 1: Convert enumerated labeling to left coset labeling
  let leftLabeling := cfg.leftCosetLabeling localLists labeling
  -- Step 2: Invert embedding to form outer symbols
  let outerInput := cfg.outerSymbolLabeling leftLabeling
  -- Step 3: Decode with outer decoder
  let outerResult ← cfg.outerDecoder.decode outerInput
  -- Step 4: Encode the decoded outer word to get a coset representative
  -- outerResult : Fin n → (Fin b_out → ZMod q) is the decoded outer codeword
  -- EncX lifts it through φ_X to get (Fin n → (Fin d → ZMod q))
  pure (cfg.data.EncX outerResult)

/-- **Stitching stability** (Lemma 4.X in the paper):
    If the enumerated left labeling ŵ agrees with the planted left labeling
    w_z(u) = π_X(z_u) on all but ρ_out·n left vertices, then the outer
    decoder succeeds and returns a codeword that produces the same coset.

    More precisely: let z be a target codeword and y its outer X-word
    (so π_X(z_u) = φ_X(y_u) for all u). If the left labeling ŵ differs from
    u ↦ π_X(z_u) on at most ρ_out·n left vertices, then:
    1. The induced outer input ŷ = φ_X⁻¹(ŵ) differs from y on ≤ ρ_out·n blocks
    2. The outer decoder succeeds: Dec_{D_X}(ŷ) = some y*
    3. Enc_X(y*) is coset-equivalent to z (mod (C_Z⊥)^L)

    This is the formal version of Lemma qael-stitch-stability. -/
theorem QAELDecoderConfig.stitching_stability {q : ℕ}
    (cfg : QAELDecoderConfig q)
    -- The planted outer codeword
    (y_planted : Fin cfg.data.n → (Fin cfg.data.b_out → ZMod q))
    -- The enumerated outer input (from the candidate labeling)
    (y_hat : Fin cfg.data.n → (Fin cfg.data.b_out → ZMod q))
    -- The planted codeword is valid
    (h_valid : cfg.outerDecoder.isValid y_planted)
    -- The enumerated labeling differs from the planted on ≤ ρ_out·n blocks
    (h_close : (↑(Finset.univ.filter fun u : Fin cfg.data.n =>
        y_hat u ≠ y_planted u).card : ℝ) ≤
      cfg.outerDecoder.rho_out * ↑cfg.data.n) :
    -- Conclusion: outer decoding succeeds
    ∃ y_star, cfg.outerDecoder.decode y_hat = some y_star := by
  exact cfg.outerDecoder.decode_succeeds y_hat y_planted h_valid h_close

/-- **Full stitching stability with coset guarantee** (Lemma qael-stitch-stability):
    Under the same hypotheses as `stitching_stability`, the outer decoder succeeds
    AND the decoded word y* differs from y_planted by an element of the outer
    Z-stabilizer at each vertex. Combined with the EncX coset compatibility,
    this means Enc_X(y*) is coset-equivalent to Enc_X(y_planted). -/
theorem QAELDecoderConfig.stitching_stability_coset {q : ℕ}
    (cfg : QAELDecoderConfig q)
    (y_planted : Fin cfg.data.n → (Fin cfg.data.b_out → ZMod q))
    (y_hat : Fin cfg.data.n → (Fin cfg.data.b_out → ZMod q))
    (h_valid : cfg.outerDecoder.isValid y_planted)
    (h_close : (↑(Finset.univ.filter fun u : Fin cfg.data.n =>
        y_hat u ≠ y_planted u).card : ℝ) ≤
      cfg.outerDecoder.rho_out * ↑cfg.data.n) :
    ∃ y_star, cfg.outerDecoder.decode y_hat = some y_star ∧
      ∀ u : Fin cfg.data.n, y_star u - y_planted u ∈ cfg.outerDecoder.outerZStab := by
  obtain ⟨y_star, h_decode⟩ := cfg.outerDecoder.decode_succeeds y_hat y_planted h_valid h_close
  exact ⟨y_star, h_decode, cfg.outerDecoder.decode_coset_correct y_hat y_planted h_valid h_close y_star h_decode⟩

/-- **Corollary of stitching stability**: Under the stitching inequality,
    if the enumerated left labeling differs from the planted labeling on
    at most (α + η_conc)n vertices, then outer decoding succeeds.

    This combines the concentration bound with the outer decoder guarantee. -/
theorem QAELDecoderConfig.stitching_from_concentration {q : ℕ}
    (cfg : QAELDecoderConfig q)
    (h_stitch : cfg.stitchingInequality)
    -- The planted outer codeword
    (y_planted : Fin cfg.data.n → (Fin cfg.data.b_out → ZMod q))
    -- The enumerated outer input
    (y_hat : Fin cfg.data.n → (Fin cfg.data.b_out → ZMod q))
    -- The planted codeword is valid
    (h_valid : cfg.outerDecoder.isValid y_planted)
    -- The difference is bounded by (α + η_conc)·n
    (h_diff : (↑(Finset.univ.filter fun u : Fin cfg.data.n =>
        y_hat u ≠ y_planted u).card : ℝ) ≤
      (cfg.alphaParam + cfg.etaConcParam) * ↑cfg.data.n) :
    -- Conclusion: outer decoding succeeds
    ∃ y_star, cfg.outerDecoder.decode y_hat = some y_star := by
  apply cfg.stitching_stability y_planted y_hat h_valid
  -- Need: (α + η_conc)·n ≤ ρ_out·n
  calc (↑(Finset.univ.filter fun u : Fin cfg.data.n =>
        y_hat u ≠ y_planted u).card : ℝ)
      ≤ (cfg.alphaParam + cfg.etaConcParam) * ↑cfg.data.n := h_diff
    _ ≤ cfg.outerDecoder.rho_out * ↑cfg.data.n := by
        apply mul_le_mul_of_nonneg_right h_stitch.2 (Nat.cast_nonneg _)

-- ============================================================================
-- Stitching error budget analysis (Item 5: strengthened)
-- ============================================================================

/-- **Stitching error budget decomposition** (Lemma 10, strengthened):
    The total error budget for stitching is decomposed into three explicit
    components, each with a clear source:

    1. **Rectangle loss** α = (λ/d)² · 4/ε²:
       Fraction of left vertices u where the good rectangle S_z is thin.
       Source: spectral expansion of the bipartite graph.

    2. **Concentration error** η_conc = (5ε²/32) · 1/(1-α):
       Slack needed for the expander mixing lemma to guarantee that the
       enumerated labeling matches the planted labeling on most vertices.
       Source: weak regularity + the bounded-atom-count argument.

    3. **Correction margin** ρ_out − (α + η_conc):
       Remaining budget after subtracting loss and concentration.
       Must be ≥ 0 for stitching to succeed.

    Under the spectral hypothesis with ε < 1/4, all three are O(ε²):
      α = O(ε⁶/(ε² · ℓ⁴)) = O(ε⁴/ℓ⁴) ≪ ε²
      η_conc = O(ε²)
      ρ_out ≥ ε² (from outer decoder)

    So the stitching inequality ρ_out ≥ α + η_conc holds with margin. -/
theorem QAELDecoderConfig.stitching_error_budget {q : ℕ}
    (cfg : QAELDecoderConfig q)
    (h_stitch : cfg.stitchingInequality) :
    -- Component 1: Rectangle loss is well-defined and nonneg
    0 ≤ cfg.alphaParam ∧
    -- Component 2: Concentration error is well-defined
    cfg.alphaParam < 1 ∧
    -- Component 3: Total budget is within correction radius
    cfg.alphaParam + cfg.etaConcParam ≤ cfg.outerDecoder.rho_out ∧
    -- Combined: outer decoder has enough margin
    cfg.outerDecoder.rho_out > 0 := by
  refine ⟨?_, h_stitch.1, h_stitch.2, cfg.outerDecoder.rho_out_pos⟩
  -- α = (λ/d)² · 4/ε² ≥ 0
  unfold alphaParam
  apply mul_nonneg (sq_nonneg _) (div_nonneg (by norm_num) (sq_nonneg _))

/-- **Stitching margin**: Under the spectral hypothesis with ε < 1/4,
    the stitching inequality is satisfied with strict margin:
      ρ_out > α + η_conc

    This means the outer decoder has room to spare — the actual number of
    mismatched vertices is strictly less than the correction radius. The
    strict inequality ensures robustness against small perturbations in
    the concentration bounds. -/
theorem QAELDecoderConfig.stitching_strict_margin {q : ℕ}
    (cfg : QAELDecoderConfig q)
    (_h_stitch : cfg.stitchingInequality)
    (h_alpha_small : cfg.alphaParam + cfg.etaConcParam < cfg.outerDecoder.rho_out) :
    -- With strict margin, there exists a slack parameter δ > 0
    ∃ (slack : ℝ), 0 < slack ∧
      cfg.alphaParam + cfg.etaConcParam + slack ≤ cfg.outerDecoder.rho_out := by
  exact ⟨cfg.outerDecoder.rho_out - (cfg.alphaParam + cfg.etaConcParam),
    by linarith, by linarith⟩

-- ============================================================================
-- QAEL-Decode-X (Algorithm 1)
-- ============================================================================

/-- **QAEL-Decode-X** (Algorithm 1): The full decoder pipeline.

    Input: received folded word ỹ^R, target radius τ, slack ε > 0,
           outer decoder Dec_{D_X}
    Output: list L^coset_cand(ỹ^R, τ) ⊆ F_X/F_Z⊥ of candidate X-cosets

    Algorithm:
    1. Build the AEL-style inner-list CSP from ỹ and local lists
    2. Run weak-regularity preprocessing → factor B_L
    3. Enumerate all B_L-measurable labelings → list A
    4. For each a ∈ A:
       a. Convert to left coset labeling
       b. Run outer decoder
       c. If success, add coset to output
    5. Return the accumulated coset list

    Each element of the output list is an unfolded coset representative
    z : Fin n → (Fin d → ZMod q), representing the coset z + (C_Z⊥)^L. -/
def QAELDecodeX {q : ℕ} [NeZero q] (cfg : QAELDecoderConfig q)
    (received : cfg.data.ReceivedWord) :
    -- Output: list of candidate X-coset representatives (unfolded)
    List (Fin cfg.data.n → (Fin cfg.data.d → ZMod q)) := by
  -- Step 1: Local list decoding
  let localLists := cfg.localListDecode received
  -- Step 2: Weak regularity preprocessing
  let labelings := cfg.weakRegPreprocess received
  -- Step 3: For each labeling, attempt outer stitching
  exact labelings.filterMap (cfg.outerStitch received localLists)

-- ============================================================================
-- Stitching inequality feasibility (Paper Lemma 2129)
-- ============================================================================

/-- **Stitching inequality feasibility** (Lemma 2129 in the paper):
    If α ≤ 1/2, then η_conc ≤ (5/16)ε².
    This simplifies the stitching condition to ρ_out ≥ α + (5/16)ε².

    The condition α ≤ 1/2 is equivalent to (λ/d)² ≤ ε²/8.
    Under the spectral hypothesis λ/d < ε⁶/(2³³ · ℓ_in⁴),
    this holds for all reasonable parameter choices. -/
theorem QAELDecoderConfig.stitching_feasibility {q : ℕ}
    (cfg : QAELDecoderConfig q)
    (h_alpha : cfg.alphaParam ≤ 1 / 2) :
    cfg.etaConcParam ≤ 5 / 16 * cfg.eps ^ 2 := by
  unfold etaConcParam
  -- η_conc = (5ε²/32) · 1/(1-α)
  -- When α ≤ 1/2, 1/(1-α) ≤ 1/(1-1/2) = 2
  -- So η_conc ≤ (5ε²/32) · 2 = 5ε²/16
  have h_denom_pos : (0 : ℝ) < 1 - cfg.alphaParam := by
    unfold alphaParam at h_alpha ⊢
    linarith
  have h_inv_bound : 1 / (1 - cfg.alphaParam) ≤ 2 := by
    rw [div_le_iff₀ h_denom_pos]
    linarith
  calc 5 * cfg.eps ^ 2 / 32 * (1 / (1 - cfg.alphaParam))
      ≤ 5 * cfg.eps ^ 2 / 32 * 2 := by
        apply mul_le_mul_of_nonneg_left h_inv_bound
        apply div_nonneg
        · apply mul_nonneg (by norm_num : (0 : ℝ) ≤ 5) (sq_nonneg _)
        · norm_num
    _ = 5 / 16 * cfg.eps ^ 2 := by ring

-- ============================================================================
-- Derived decoder parameter properties
-- ============================================================================

/-- **Decoding radius is positive**: τ = δ_dec - ε > 0 since ε < δ_dec. -/
theorem QAELDecoderConfig.tau_pos {q : ℕ} (cfg : QAELDecoderConfig q) :
    0 < cfg.tau := by
  rw [cfg.tau_eq]; linarith [cfg.eps_pos, cfg.eps_lt_delta_dec]

/-- **Left-rectangle loss is nonneg**: α = (λ/d)² · 4/ε² ≥ 0. -/
theorem QAELDecoderConfig.alphaParam_nonneg {q : ℕ} (cfg : QAELDecoderConfig q) :
    0 ≤ cfg.alphaParam := by
  unfold alphaParam
  apply mul_nonneg (sq_nonneg _)
  apply div_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg _)

/-- **Spectral hypothesis implies α < 1** when ε⁴ ≤ 2³¹·ℓ_in⁴.
    This is the key quantitative consequence: the spectral condition ensures
    the good rectangle covers most left vertices.

    The bound ε⁴ ≤ 2³¹·ℓ_in⁴ holds for all practical parameter choices
    (it's equivalent to ε ≤ 2^(31/4)·ℓ_in ≈ 181·ℓ_in). -/
theorem QAELDecoderConfig.spectral_implies_alpha_lt_one {q : ℕ}
    (cfg : QAELDecoderConfig q)
    (h_d_pos : 0 < cfg.data.d)
    (h_spectral : cfg.spectralHypothesis)
    (h_eps_bound : cfg.eps ^ 4 ≤ 2 ^ 31 * (↑cfg.ell_in : ℝ) ^ 4) :
    cfg.alphaParam < 1 :=
  cfg.spectral_implies_alpha_lt_one' h_d_pos h_spectral h_eps_bound

/-- **Concentration error is nonneg** when α < 1:
    η_conc = (5ε²/32) · 1/(1-α) ≥ 0 since ε² ≥ 0 and 1 - α > 0. -/
theorem QAELDecoderConfig.etaConcParam_nonneg {q : ℕ} (cfg : QAELDecoderConfig q)
    (h_alpha : cfg.alphaParam < 1) :
    0 ≤ cfg.etaConcParam := by
  unfold etaConcParam
  apply mul_nonneg
  · apply div_nonneg
    · exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 5) (sq_nonneg _)
    · norm_num
  · apply div_nonneg (by norm_num : (0 : ℝ) ≤ 1)
    linarith

/-- **Spectral hypothesis implies α ≤ 1/2** when ε⁴ ≤ 2³⁰·ℓ_in⁴.
    This is a tighter version of spectral_implies_alpha_lt_one that
    gives the bound needed by stitching_feasibility.

    The condition ε⁴ ≤ 2³⁰·ℓ_in⁴ is equivalent to ε ≤ 2^(15/2)·ℓ_in ≈ 181·ℓ_in,
    which holds for all practical parameter choices. -/
theorem QAELDecoderConfig.spectral_implies_alpha_le_half {q : ℕ}
    (cfg : QAELDecoderConfig q)
    (h_d_pos : 0 < cfg.data.d)
    (h_spectral : cfg.spectralHypothesis)
    (h_eps_bound : cfg.eps ^ 4 ≤ 2 ^ 30 * (↑cfg.ell_in : ℝ) ^ 4) :
    cfg.alphaParam ≤ 1 / 2 := by
  unfold alphaParam
  unfold spectralHypothesis spectralCondition at h_spectral
  have hd_r : (0 : ℝ) < ↑cfg.data.d := Nat.cast_pos.mpr h_d_pos
  have heps := cfg.eps_pos
  have hell_r : (0 : ℝ) < ↑cfg.ell_in := Nat.cast_pos.mpr cfg.ell_in_pos
  have h_ratio_le : cfg.data.lambda / ↑cfg.data.d ≤ 1 :=
    div_le_one_of_le₀ cfg.data.isExpander.lambda_le_d (le_of_lt hd_r)
  have h_ratio_nn : 0 ≤ cfg.data.lambda / ↑cfg.data.d :=
    div_nonneg cfg.data.isExpander.lambda_nonneg (le_of_lt hd_r)
  have h_sq_le : (cfg.data.lambda / ↑cfg.data.d) ^ 2 ≤
      cfg.data.lambda / ↑cfg.data.d := by
    rw [sq]; exact mul_le_of_le_one_left h_ratio_nn h_ratio_le
  -- Sufficient: (λ/d) · 4/ε² ≤ 1/2
  suffices hsuff : cfg.data.lambda / ↑cfg.data.d * (4 / cfg.eps ^ 2) ≤ 1 / 2 by
    calc (cfg.data.lambda / ↑cfg.data.d) ^ 2 * (4 / cfg.eps ^ 2)
        ≤ cfg.data.lambda / ↑cfg.data.d * (4 / cfg.eps ^ 2) :=
          mul_le_mul_of_nonneg_right h_sq_le
            (div_nonneg (by norm_num) (sq_nonneg _))
      _ ≤ 1 / 2 := hsuff
  -- From spectral: λ/d < ε⁶/(2³³·ℓ⁴), multiply by 4/ε²
  have heps2_pos : (0 : ℝ) < cfg.eps ^ 2 := sq_pos_of_pos heps
  have h_rhs_pos : (0 : ℝ) < 4 / cfg.eps ^ 2 := div_pos (by norm_num) heps2_pos
  have step1 : cfg.data.lambda / ↑cfg.data.d * (4 / cfg.eps ^ 2) <
      cfg.eps ^ 6 / (2 ^ 33 * (↑cfg.ell_in : ℝ) ^ 4) * (4 / cfg.eps ^ 2) :=
    mul_lt_mul_of_pos_right h_spectral h_rhs_pos
  have step2 : cfg.eps ^ 6 / (2 ^ 33 * (↑cfg.ell_in : ℝ) ^ 4) *
      (4 / cfg.eps ^ 2) =
      4 * cfg.eps ^ 4 / (2 ^ 33 * (↑cfg.ell_in : ℝ) ^ 4) := by
    field_simp; ring
  have h_denom_pos : (0 : ℝ) < 2 ^ 33 * (↑cfg.ell_in : ℝ) ^ 4 := by positivity
  have step3 : 4 * cfg.eps ^ 4 / (2 ^ 33 * (↑cfg.ell_in : ℝ) ^ 4) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ h_denom_pos (by norm_num : (0 : ℝ) < 2)]
    have h8 : (8 : ℝ) * 2 ^ 30 = 2 ^ 33 := by norm_num
    nlinarith
  linarith

/-- **Spectral hypothesis implies total error bound**: Under the spectral
    hypothesis and ε⁴ ≤ 2³⁰·ℓ_in⁴, the total stitching error satisfies
      α + η_conc ≤ α + (5/16)ε².

    This gives a concrete bound on the correction capacity needed from
    the outer decoder: ρ_out ≥ α + (5/16)ε² suffices.

    Combined with spectral_implies_alpha_lt_one, this shows the stitching
    pipeline is feasible whenever the outer decoder has sufficient radius. -/
theorem QAELDecoderConfig.spectral_implies_total_error_bound {q : ℕ}
    (cfg : QAELDecoderConfig q)
    (h_d_pos : 0 < cfg.data.d)
    (h_spectral : cfg.spectralHypothesis)
    (h_eps_bound : cfg.eps ^ 4 ≤ 2 ^ 30 * (↑cfg.ell_in : ℝ) ^ 4) :
    cfg.alphaParam + cfg.etaConcParam ≤ cfg.alphaParam + 5 / 16 * cfg.eps ^ 2 := by
  have h_alpha_half := cfg.spectral_implies_alpha_le_half h_d_pos h_spectral h_eps_bound
  have h_eta := cfg.stitching_feasibility h_alpha_half
  linarith

-- ============================================================================
-- Tight alpha bound and practical stitching criterion
-- ============================================================================

/-- **Tight intermediate alpha bound**: Under the spectral hypothesis,
    α < ε⁴ / 2³¹.

    This does not require ε ≤ 1. The proof uses (λ/d)² ≤ λ/d (since
    λ/d ∈ [0,1]) and the spectral condition λ/d < ε⁶/(2³³·ℓ⁴). -/
theorem QAELDecoderConfig.spectral_implies_alpha_lt_eps_fourth {q : ℕ}
    (cfg : QAELDecoderConfig q)
    (h_d_pos : 0 < cfg.data.d)
    (h_spectral : cfg.spectralHypothesis) :
    cfg.alphaParam < cfg.eps ^ 4 / 2 ^ 31 := by
  unfold alphaParam
  unfold spectralHypothesis spectralCondition at h_spectral
  have hd : (0 : ℝ) < ↑cfg.data.d := Nat.cast_pos.mpr h_d_pos
  have heps := cfg.eps_pos
  have hell : (0 : ℝ) < ↑cfg.ell_in := Nat.cast_pos.mpr cfg.ell_in_pos
  set r := cfg.data.lambda / ↑cfg.data.d with hr_def
  have hr_nn : 0 ≤ r := div_nonneg cfg.data.isExpander.lambda_nonneg (le_of_lt hd)
  have hr_le1 : r ≤ 1 := div_le_one_of_le₀ cfg.data.isExpander.lambda_le_d (le_of_lt hd)
  have hr_sq : r ^ 2 ≤ r := by rw [sq]; exact mul_le_of_le_one_left hr_nn hr_le1
  have heps2 : (0 : ℝ) < cfg.eps ^ 2 := sq_pos_of_pos heps
  have h4eps2 : (0 : ℝ) < 4 / cfg.eps ^ 2 := div_pos (by norm_num) heps2
  have hell4_ge : (1 : ℝ) ≤ ↑cfg.ell_in ^ 4 := by
    calc (1 : ℝ) = 1 ^ 4 := (one_pow 4).symm
      _ ≤ ↑cfg.ell_in ^ 4 :=
        pow_le_pow_left₀ (by linarith) (by exact_mod_cast cfg.ell_in_pos) 4
  -- α = r² · 4/ε² ≤ r · 4/ε² < (ε⁶/(2³³·ℓ⁴)) · 4/ε²
  --   = 4ε⁴/(2³³·ℓ⁴) ≤ 4ε⁴/2³³ = ε⁴/2³¹
  calc r ^ 2 * (4 / cfg.eps ^ 2)
      ≤ r * (4 / cfg.eps ^ 2) :=
        mul_le_mul_of_nonneg_right hr_sq (le_of_lt h4eps2)
    _ < cfg.eps ^ 6 / (2 ^ 33 * (↑cfg.ell_in : ℝ) ^ 4) * (4 / cfg.eps ^ 2) :=
        mul_lt_mul_of_pos_right h_spectral h4eps2
    _ = 4 * cfg.eps ^ 4 / (2 ^ 33 * (↑cfg.ell_in : ℝ) ^ 4) := by field_simp; ring
    _ ≤ 4 * cfg.eps ^ 4 / 2 ^ 33 := by
        have h233ell : (0:ℝ) < 2 ^ 33 * ↑cfg.ell_in ^ 4 := by positivity
        rw [div_le_div_iff₀ h233ell (by norm_num : (0:ℝ) < 2 ^ 33)]
        exact mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_right (by norm_num : (0:ℝ) ≤ 2 ^ 33) hell4_ge)
          (by positivity : (0:ℝ) ≤ 4 * cfg.eps ^ 4)
    _ = cfg.eps ^ 4 / 2 ^ 31 := by ring

/-- **Tight alpha bound**: Under the spectral hypothesis with ε ≤ 1, α < ε².

    Corollary of `spectral_implies_alpha_lt_eps_fourth`: since ε⁴/2³¹ < ε²
    when ε² < 2³¹ (which holds for all ε ≤ 1). -/
theorem QAELDecoderConfig.spectral_implies_alpha_lt_eps_sq {q : ℕ}
    (cfg : QAELDecoderConfig q)
    (h_d_pos : 0 < cfg.data.d)
    (h_spectral : cfg.spectralHypothesis)
    (h_eps1 : cfg.eps ≤ 1) :
    cfg.alphaParam < cfg.eps ^ 2 := by
  have h4 := cfg.spectral_implies_alpha_lt_eps_fourth h_d_pos h_spectral
  have heps2_pos : (0 : ℝ) < cfg.eps ^ 2 := sq_pos_of_pos cfg.eps_pos
  have heps2_le : cfg.eps ^ 2 ≤ 1 :=
    le_trans (pow_le_pow_left₀ (le_of_lt cfg.eps_pos) h_eps1 2) (by norm_num : (1:ℝ) ^ 2 ≤ 1)
  -- ε⁴/2³¹ = ε² · (ε²/2³¹) ≤ ε² · (1/2³¹) < ε² · 1 = ε²
  calc cfg.alphaParam
      < cfg.eps ^ 4 / 2 ^ 31 := h4
    _ = cfg.eps ^ 2 * (cfg.eps ^ 2 / 2 ^ 31) := by ring
    _ ≤ cfg.eps ^ 2 * (1 / 2 ^ 31) := by
        apply mul_le_mul_of_nonneg_left _ (le_of_lt heps2_pos)
        have h231 : (0:ℝ) < 2 ^ 31 := by norm_num
        rw [div_le_div_iff₀ h231 h231]
        nlinarith
    _ < cfg.eps ^ 2 := by
        have : cfg.eps ^ 2 * (1 / 2 ^ 31) < cfg.eps ^ 2 * 1 :=
          mul_lt_mul_of_pos_left (by norm_num : (1:ℝ) / 2 ^ 31 < 1) heps2_pos
        linarith

/-- **Stitching error below ε²**: Under the spectral hypothesis with ε ≤ 1,
    the total stitching error satisfies α + η_conc < ε².

    This is the key quantitative result: α < ε⁴/2³¹ (negligible) and
    η_conc ≤ 5/16·ε², so α + η_conc < ε²·(1/2³¹ + 5/16) < ε². -/
theorem QAELDecoderConfig.spectral_implies_stitching_lt_eps_sq {q : ℕ}
    (cfg : QAELDecoderConfig q)
    (h_d_pos : 0 < cfg.data.d)
    (h_spectral : cfg.spectralHypothesis)
    (h_eps1 : cfg.eps ≤ 1) :
    cfg.alphaParam + cfg.etaConcParam < cfg.eps ^ 2 := by
  have heps := cfg.eps_pos
  have heps2_pos : (0 : ℝ) < cfg.eps ^ 2 := sq_pos_of_pos heps
  have heps2_le : cfg.eps ^ 2 ≤ 1 :=
    le_trans (pow_le_pow_left₀ (le_of_lt heps) h_eps1 2) (by norm_num : (1:ℝ) ^ 2 ≤ 1)
  -- Step 1: α < ε⁴/2³¹ (tight bound)
  have h_alpha4 := cfg.spectral_implies_alpha_lt_eps_fourth h_d_pos h_spectral
  -- Step 2: α ≤ 1/2 (for stitching_feasibility)
  -- From α < ε⁴/2³¹ ≤ 1/2³¹ < 1/2
  have heps4_le : cfg.eps ^ 4 ≤ 1 := by nlinarith [sq_nonneg (cfg.eps ^ 2 - 1)]
  have h_half : cfg.alphaParam ≤ 1 / 2 := by
    have : cfg.eps ^ 4 / 2 ^ 31 ≤ 1 / 2 ^ 31 :=
      by rw [div_le_div_iff₀ (by norm_num : (0:ℝ) < 2 ^ 31) (by norm_num : (0:ℝ) < 2 ^ 31)]; nlinarith
    linarith [show (1:ℝ) / 2 ^ 31 ≤ 1 / 2 from by norm_num]
  -- Step 3: η ≤ 5/16 · ε²
  have h_eta := cfg.stitching_feasibility h_half
  -- Step 4: α + η < ε⁴/2³¹ + 5/16·ε² = ε²·(ε²/2³¹ + 5/16) < ε²
  -- since ε²/2³¹ + 5/16 ≤ 1/2³¹ + 5/16 < 1
  suffices h : cfg.eps ^ 4 / 2 ^ 31 + 5 / 16 * cfg.eps ^ 2 < cfg.eps ^ 2 by linarith
  have h_factor : cfg.eps ^ 4 / 2 ^ 31 + 5 / 16 * cfg.eps ^ 2 =
      cfg.eps ^ 2 * (cfg.eps ^ 2 / 2 ^ 31 + 5 / 16) := by ring
  rw [h_factor]
  have h_coeff_lt : cfg.eps ^ 2 / 2 ^ 31 + 5 / 16 < 1 := by
    have : cfg.eps ^ 2 / 2 ^ 31 ≤ 1 / 2 ^ 31 :=
      by rw [div_le_div_iff₀ (by norm_num : (0:ℝ) < 2 ^ 31) (by norm_num : (0:ℝ) < 2 ^ 31)]; nlinarith
    linarith [show (1:ℝ) / 2 ^ 31 + 5 / 16 < 1 from by norm_num]
  calc cfg.eps ^ 2 * (cfg.eps ^ 2 / 2 ^ 31 + 5 / 16)
      < cfg.eps ^ 2 * 1 :=
        mul_lt_mul_of_pos_left h_coeff_lt heps2_pos
    _ = cfg.eps ^ 2 := mul_one _

/-- **Practical stitching criterion**: Under the spectral hypothesis with ε ≤ 1,
    any outer decoder with ρ_out ≥ ε² satisfies the stitching inequality.

    This is the key result enabling the factoring of `stitching_feasibility_parametric`:
    the stitching inequality is a CONSEQUENCE of the spectral hypothesis, not an
    independent condition. All that's needed is infrastructure with spectral gap
    and outer decoder with sufficient (but easily achievable) correction radius. -/
theorem QAELDecoderConfig.spectral_rho_eps_sq_implies_stitching {q : ℕ}
    (cfg : QAELDecoderConfig q)
    (h_d_pos : 0 < cfg.data.d)
    (h_spectral : cfg.spectralHypothesis)
    (h_eps1 : cfg.eps ≤ 1)
    (h_rho : cfg.outerDecoder.rho_out ≥ cfg.eps ^ 2) :
    cfg.stitchingInequality := by
  have h_lt := cfg.spectral_implies_stitching_lt_eps_sq h_d_pos h_spectral h_eps1
  have heps2_le : cfg.eps ^ 2 ≤ 1 :=
    le_trans (pow_le_pow_left₀ (le_of_lt cfg.eps_pos) h_eps1 2) (by norm_num : (1:ℝ) ^ 2 ≤ 1)
  -- Get α < 1 directly from spectral, avoiding circularity with etaConcParam_nonneg
  have h_alpha_lt : cfg.alphaParam < 1 :=
    lt_of_lt_of_le (cfg.spectral_implies_alpha_lt_eps_sq h_d_pos h_spectral h_eps1) heps2_le
  constructor
  · exact h_alpha_lt
  · -- ρ_out ≥ α + η_conc: since α + η_conc < ε² ≤ ρ_out
    linarith

-- ============================================================================
-- Weak regularity: completeness theorem (deterministic assembly)
-- ============================================================================

/-- **Weak regularity captures planted labeling** (Steps 1–4 of Theorem 4.3).

    Among the B_L-measurable labelings enumerated by the weak-regularity
    preprocessing, there exists one whose induced outer symbol labeling ŷ
    differs from the planted outer codeword y_z on at most (α + η_conc)·n
    left vertices.

    This is the capture property extracted from `weakReg_preprocessing_valid`. -/
theorem weakReg_labeling_close_to_planted {q : ℕ} [NeZero q]
    (cfg : QAELDecoderConfig q)
    (h_spectral : cfg.spectralHypothesis)
    (received : cfg.data.ReceivedWord)
    (z : Fin cfg.data.n → (Fin cfg.data.d → ZMod q))
    (y_z : Fin cfg.data.n → (Fin cfg.data.b_out → ZMod q))
    (h_encoding : cfg.data.cosetEquiv z (cfg.data.EncX y_z))
    (h_z_codeword : ∀ u, z u ∈ cfg.data.innerCode.C_X)
    (h_edge_consist : ∀ u v : Fin cfg.data.n, ∀ i j : Fin cfg.data.d,
      cfg.data.portIndex u i = v → cfg.data.portIndex v j = u →
      z u i = z v j)
    (h_z_listable : ∀ u : Fin cfg.data.n,
      ∃ j : Fin cfg.ell_in, cfg.localListDecode received u j = some (z u))
    (badRightVertices : Finset (Fin cfg.data.n))
    (h_close : (↑badRightVertices.card : ℝ) ≤ cfg.tau * ↑cfg.data.n) :
    ∃ a ∈ cfg.weakRegPreprocess received,
      (↑(Finset.univ.filter fun u : Fin cfg.data.n =>
        cfg.outerSymbolLabeling
          (cfg.leftCosetLabeling (cfg.localListDecode received) a) u ≠
        y_z u).card : ℝ) ≤
      (cfg.alphaParam + cfg.etaConcParam) * ↑cfg.data.n :=
  (weakReg_preprocessing_valid cfg received).choose_spec.2
    h_spectral z y_z h_encoding h_z_codeword h_edge_consist h_z_listable
    badRightVertices h_close

/-- Helper: when the outer decoder succeeds on outerSymbolLabeling, outerStitch
    returns the corresponding EncX-encoded result. -/
private theorem outerStitch_of_decode {q : ℕ} [NeZero q]
    (cfg : QAELDecoderConfig q)
    (received : cfg.data.ReceivedWord)
    (localLists : Fin cfg.data.n → Fin cfg.ell_in →
      Option (Fin cfg.data.d → ZMod q))
    (a : Fin cfg.data.n → Fin cfg.ell_in)
    (y_star : Fin cfg.data.n → (Fin cfg.data.b_out → ZMod q))
    (h : cfg.outerDecoder.decode
      (cfg.outerSymbolLabeling (cfg.leftCosetLabeling localLists a)) =
      some y_star) :
    cfg.outerStitch received localLists a =
      some (cfg.data.EncX y_star) := by
  unfold QAELDecoderConfig.outerStitch
  simp only [h]
  rfl

/-- **Completeness of QAEL-Decode-X** (Theorem 4.3, deterministic assembly).

    Every X-coset within the decoding radius τn of the received word appears
    in the output of QAELDecodeX. This is the full completeness guarantee.

    The proof assembles:
    - `weakReg_labeling_close_to_planted`: WR preprocessing produces a labeling
      whose outer symbols are close to the planted codeword (probabilistic axiom)
    - `stitchingInequality` + `decode_succeeds`: the outer decoder corrects the
      remaining errors (deterministic, formalized above)
    - `decode_coset_correct` + `outerZStab_compat`: the decoded word
      is coset-equivalent to the target (structural field + formalized stitching)
    - `cosetEquiv_trans`: transitivity of coset equivalence (formalized) -/
theorem QAELDecodeX_weakReg_complete {q : ℕ} [NeZero q]
    (cfg : QAELDecoderConfig q)
    (h_spectral : cfg.spectralHypothesis)
    (h_stitch : cfg.stitchingInequality)
    (received : cfg.data.ReceivedWord)
    (z : Fin cfg.data.n → (Fin cfg.data.d → ZMod q))
    (y_z : Fin cfg.data.n → (Fin cfg.data.b_out → ZMod q))
    (h_valid_yz : cfg.outerDecoder.isValid y_z)
    (h_encoding : cfg.data.cosetEquiv z (cfg.data.EncX y_z))
    (h_z_codeword : ∀ u, z u ∈ cfg.data.innerCode.C_X)
    (h_edge_consist : ∀ u v : Fin cfg.data.n, ∀ i j : Fin cfg.data.d,
      cfg.data.portIndex u i = v → cfg.data.portIndex v j = u →
      z u i = z v j)
    (h_z_listable : ∀ u : Fin cfg.data.n,
      ∃ j : Fin cfg.ell_in, cfg.localListDecode received u j = some (z u))
    (badRightVertices : Finset (Fin cfg.data.n))
    (h_close : (↑badRightVertices.card : ℝ) ≤ cfg.tau * ↑cfg.data.n) :
    ∃ z' ∈ QAELDecodeX cfg received, cfg.data.cosetEquiv z z' := by
  -- Step 1: Get the good labeling from WR preprocessing (probabilistic axiom)
  obtain ⟨a, ha_mem, ha_close⟩ := weakReg_labeling_close_to_planted cfg
    h_spectral received z y_z h_encoding h_z_codeword h_edge_consist h_z_listable
    badRightVertices h_close
  -- Step 2: Abbreviate the outer symbol labeling induced by labeling a
  set y_hat := cfg.outerSymbolLabeling
    (cfg.leftCosetLabeling (cfg.localListDecode received) a) with y_hat_def
  -- Step 3: The error is within the outer decoder's correction radius ρ_out
  -- since ρ_out ≥ α + η_conc by the stitching inequality
  have h_within_radius : (↑(Finset.univ.filter fun u : Fin cfg.data.n =>
      y_hat u ≠ y_z u).card : ℝ) ≤
      cfg.outerDecoder.rho_out * ↑cfg.data.n :=
    le_trans ha_close (mul_le_mul_of_nonneg_right h_stitch.2 (Nat.cast_nonneg _))
  -- Step 4: Outer decoding succeeds
  obtain ⟨y_star, h_decode⟩ :=
    cfg.outerDecoder.decode_succeeds y_hat y_z h_valid_yz h_within_radius
  -- Step 5: Coset correctness at the outer level
  have h_outer_coset :=
    cfg.outerDecoder.decode_coset_correct y_hat y_z h_valid_yz h_within_radius y_star h_decode
  -- Step 6: Bridge to inner coset equivalence via EncX
  -- Each block: EncX(y_star)(u) - EncX(y_z)(u) = φ_X(y_star(u) - y_z(u)) ∈ C_Z⊥
  have h_enc_coset :
      cfg.data.cosetEquiv (cfg.data.EncX y_star) (cfg.data.EncX y_z) := by
    apply cfg.data.EncX_coset_compat
    intro u
    rw [show Submodule.subtype cfg.data.splitX.W_X
            (cfg.data.embedding.phi_X (y_star u)) -
          Submodule.subtype cfg.data.splitX.W_X
            (cfg.data.embedding.phi_X (y_z u)) =
          Submodule.subtype cfg.data.splitX.W_X
            (cfg.data.embedding.phi_X (y_star u - y_z u))
      from by rw [map_sub, map_sub]]
    exact cfg.outerZStab_compat _ (h_outer_coset u)
  -- Step 7: Transitivity chain: cosetEquiv z (EncX y_z) → cosetEquiv (EncX y_z)
  -- (EncX y_star) → cosetEquiv z (EncX y_star)
  have h_final : cfg.data.cosetEquiv z (cfg.data.EncX y_star) :=
    cfg.data.cosetEquiv_trans z (cfg.data.EncX y_z) (cfg.data.EncX y_star)
      h_encoding (cfg.data.cosetEquiv_symm _ _ h_enc_coset)
  -- Step 8: Show EncX y_star is in the QAELDecodeX output list
  refine ⟨cfg.data.EncX y_star, ?_, h_final⟩
  -- QAELDecodeX = (weakRegPreprocess received).filterMap (outerStitch ...)
  change cfg.data.EncX y_star ∈
    (cfg.weakRegPreprocess received).filterMap
      (cfg.outerStitch received (cfg.localListDecode received))
  rw [List.mem_filterMap]
  exact ⟨a, ha_mem,
    outerStitch_of_decode cfg received (cfg.localListDecode received) a
      y_star h_decode⟩

-- ============================================================================
-- Output size bound
-- ============================================================================

-- **Output size bound**: The output of QAEL-Decode-X has at most
-- listSizeBound(ε, ℓ_in) elements, independent of the block length n.
-- This follows because the output is a subset of the enumerated labelings
-- (filtered through outer stitching, which may discard some).

/-- Helper: filterMap cannot increase list length. -/
private theorem filterMap_length_le {α β : Type*} (f : α → Option β) :
    ∀ (l : List α), (l.filterMap f).length ≤ l.length := by
  intro l
  induction l with
  | nil => simp [List.filterMap]
  | cons a t ih =>
    simp only [List.filterMap_cons]
    cases f a with
    | none => exact Nat.le_step ih
    | some _ => exact Nat.succ_le_succ ih

theorem QAELDecodeX_size {q : ℕ} [NeZero q] (cfg : QAELDecoderConfig q)
    (received : cfg.data.ReceivedWord) :
    (QAELDecodeX cfg received).length ≤ listSizeBound cfg.eps cfg.ell_in := by
  -- QAELDecodeX is defined as labelings.filterMap (outerStitch ...)
  -- filterMap can only shrink or maintain the list, so
  -- |output| ≤ |labelings| ≤ listSizeBound
  change ((cfg.weakRegPreprocess received).filterMap
      (cfg.outerStitch received (cfg.localListDecode received))).length
      ≤ listSizeBound cfg.eps cfg.ell_in
  exact le_trans (filterMap_length_le _ _) (cfg.weakRegPreprocess_size received)

end QAEL
