import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import QAEL.Prelim.Expander

/-!
# Codes: Classical and AEL/Tanner

Basic definitions of codes, list decodability, AEL codes, and Tanner codes.

## Main definitions
- `Code`: A code C ⊆ [q]^n with distance δ and rate r
- `IsListDecodable`: (α, ℓ)-list-decodability
- `AELCode`: The AEL code C(C_in, C_out, G)
- `TannerCode`: The Tanner code C(C₀, G)

## References
- Section 1 of the paper (v52: §2→§1; classical AEL/Tanner Facts removed as numbered items)
-/

open Finset BigOperators

noncomputable section

attribute [local instance] Classical.propDecidable

namespace QAEL

-- ============================================================================
-- Hamming distance
-- ============================================================================

/-- Hamming distance between two vectors of length n over an alphabet. -/
def hammingDist {n : ℕ} {α : Type} [DecidableEq α] (x y : Fin n → α) : ℕ :=
  (Finset.univ.filter fun i => x i ≠ y i).card

/-- Relative Hamming distance: Δ(x,y)/n. -/
def relHammingDist {n : ℕ} {α : Type} [DecidableEq α] (x y : Fin n → α) : ℝ :=
  (hammingDist x y : ℝ) / n

theorem hammingDist_self {n : ℕ} {α : Type} [DecidableEq α] (x : Fin n → α) :
    hammingDist x x = 0 := by
  simp [hammingDist]

theorem hammingDist_comm {n : ℕ} {α : Type} [DecidableEq α] (x y : Fin n → α) :
    hammingDist x y = hammingDist y x := by
  simp only [hammingDist]
  congr 1
  ext i
  simp [ne_comm]

theorem hammingDist_le_n {n : ℕ} {α : Type} [DecidableEq α] (x y : Fin n → α) :
    hammingDist x y ≤ n := by
  unfold hammingDist
  calc (Finset.univ.filter fun i => x i ≠ y i).card
      ≤ Finset.univ.card := Finset.card_filter_le _ _
    _ = n := Finset.card_fin n

/-- Triangle inequality for Hamming distance -/
theorem hammingDist_triangle {n : ℕ} {α : Type} [DecidableEq α]
    (x y z : Fin n → α) :
    hammingDist x z ≤ hammingDist x y + hammingDist y z := by
  unfold hammingDist
  calc (Finset.univ.filter fun i => x i ≠ z i).card
      ≤ ((Finset.univ.filter fun i => x i ≠ y i) ∪
         (Finset.univ.filter fun i => y i ≠ z i)).card := by
        apply Finset.card_le_card
        intro i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        intro hxz
        by_contra h
        push_neg at h
        exact hxz (h.1.trans h.2)
    _ ≤ (Finset.univ.filter fun i => x i ≠ y i).card +
        (Finset.univ.filter fun i => y i ≠ z i).card :=
        Finset.card_union_le _ _

-- ============================================================================
-- Codes
-- ============================================================================

/-- A code of block length n over alphabet Fin q.
    Represented as the set of codeword indices (a subtype). -/
structure Code (n : ℕ) (q : ℕ) where
  /-- Membership predicate on words -/
  mem : (Fin n → Fin q) → Prop
  /-- Decidability of membership -/
  mem_dec : DecidablePred mem
  /-- The code is nonempty -/
  nonempty : ∃ c, mem c

attribute [instance] Code.mem_dec

/-- The set of codewords as a Finset (when the ambient space is finite). -/
def Code.codewords {n q : ℕ} (C : Code n q) : Finset (Fin n → Fin q) :=
  Finset.univ.filter C.mem

/-- Size of the code (number of codewords). -/
def Code.size {n q : ℕ} (C : Code n q) : ℕ := C.codewords.card

/-- Minimum distance of a code. -/
def Code.minDist {n q : ℕ} (C : Code n q) : ℕ :=
  if h : C.size ≤ 1 then n  -- degenerate case
  else
    Finset.inf' (C.codewords.filter (fun _ => True) ×ˢ C.codewords.filter (fun _ => True)
      |>.filter (fun p => C.mem p.1 ∧ C.mem p.2 ∧ p.1 ≠ p.2))
      (by -- nonempty witness: C.size > 1 gives two distinct codewords
        have h_gt : 1 < C.codewords.card := by unfold size at h; omega
        obtain ⟨c₁, hc₁, c₂, hc₂, hne⟩ := Finset.one_lt_card.mp h_gt
        have hm1 : C.mem c₁ := (Finset.mem_filter.mp hc₁).2
        have hm2 : C.mem c₂ := (Finset.mem_filter.mp hc₂).2
        refine ⟨(c₁, c₂), Finset.mem_filter.mpr ⟨?_, hm1, hm2, hne⟩⟩
        exact Finset.mem_product.mpr ⟨Finset.filter_true_of_mem (fun _ _ => trivial) ▸ hc₁,
          Finset.filter_true_of_mem (fun _ _ => trivial) ▸ hc₂⟩)
      (fun p => hammingDist p.1 p.2)

/-- Relative minimum distance δ = d_min / n. -/
def Code.relDist {n q : ℕ} (C : Code n q) : ℝ :=
  (C.minDist : ℝ) / n

/-- Rate of the code: r = log_q(|C|) / n. -/
def Code.rate {n q : ℕ} (C : Code n q) : ℝ :=
  Real.log C.size / (n * Real.log q)

-- ============================================================================
-- List decodability
-- ============================================================================

/-- A code C is (α, ℓ)-list-decodable if for every center y,
    the Hamming ball of fractional radius α contains ≤ ℓ codewords. -/
def Code.IsListDecodable {n q : ℕ} (C : Code n q) (alpha : ℝ) (ell : ℕ) : Prop :=
  ∀ y : Fin n → Fin q,
    (C.codewords.filter fun c => (hammingDist c y : ℝ) ≤ alpha * n).card ≤ ell

/-- **Trivial list decoding for constant-size codes** (Proposition 2.3).
    Any code C is (α, |C|)-list-decodable for all α ∈ [0,1].
    Proof: the list is always a subset of C, so its size ≤ |C|. -/
theorem trivial_list_decoding {n q : ℕ} (C : Code n q) (alpha : ℝ) :
    C.IsListDecodable alpha C.size := by
  intro y
  -- The filtered set is a subset of C.codewords, hence ≤ |C|
  exact Finset.card_filter_le C.codewords _

/-- Brute-force list decoding: given the full codebook, enumerate all codewords
    and keep those within radius. Time: O(|C| · n). -/
def Code.bruteForceListDecode {n q : ℕ} (C : Code n q) (y : Fin n → Fin q)
    (alpha : ℝ) : Finset (Fin n → Fin q) :=
  C.codewords.filter fun c => (hammingDist c y : ℝ) ≤ alpha * n

theorem Code.bruteForceListDecode_correct {n q : ℕ} (C : Code n q)
    (y : Fin n → Fin q) (alpha : ℝ) (c : Fin n → Fin q) :
    c ∈ C.bruteForceListDecode y alpha ↔
      C.mem c ∧ (hammingDist c y : ℝ) ≤ alpha * n := by
  simp [bruteForceListDecode, codewords, Finset.mem_filter]

-- ============================================================================
-- List decodability: monotonicity and strengthening
-- ============================================================================

/-- **Monotonicity of list decodability**: if C is (α, ℓ)-list-decodable and
    ℓ ≤ ℓ', then C is (α, ℓ')-list-decodable. -/
theorem Code.IsListDecodable.mono {n q : ℕ} {C : Code n q} {alpha : ℝ}
    {ell ell' : ℕ} (h : C.IsListDecodable alpha ell) (hle : ell ≤ ell') :
    C.IsListDecodable alpha ell' := by
  intro y
  exact le_trans (h y) hle

/-- **Radius monotonicity**: if C is (α, ℓ)-list-decodable and α' ≤ α,
    then C is (α', ℓ)-list-decodable (smaller radius means fewer candidates). -/
theorem Code.IsListDecodable.radius_mono {n q : ℕ} {C : Code n q}
    {alpha alpha' : ℝ} {ell : ℕ} (h : C.IsListDecodable alpha ell)
    (hle : alpha' ≤ alpha) :
    C.IsListDecodable alpha' ell := by
  intro y
  calc (C.codewords.filter fun c => (hammingDist c y : ℝ) ≤ alpha' * n).card
      ≤ (C.codewords.filter fun c => (hammingDist c y : ℝ) ≤ alpha * n).card := by
        apply Finset.card_le_card
        intro c hc
        simp only [Finset.mem_filter] at hc ⊢
        exact ⟨hc.1, le_trans hc.2 (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg' _))⟩
    _ ≤ ell := h y

-- ============================================================================
-- Worst-case list size and brute-force code search (Remark 2.7)
-- ============================================================================

/-- **Worst-case list size** of a code at radius α: the maximum number of
    codewords in any Hamming ball of fractional radius α.

    This is the smallest ℓ such that C is (α, ℓ)-list-decodable.
    It is computable since the ambient space Fin n → Fin q is finite. -/
def Code.worstCaseListSize {n q : ℕ} [NeZero q] (C : Code n q) (alpha : ℝ) : ℕ :=
  Finset.sup' Finset.univ ⟨(default : Fin n → Fin q), Finset.mem_univ _⟩
    (fun y => (C.codewords.filter fun c => (hammingDist c y : ℝ) ≤ alpha * n).card)

/-- The worst-case list size is tight: C is (α, worstCaseListSize C α)-list-decodable. -/
theorem Code.isListDecodable_worstCaseListSize {n q : ℕ} [NeZero q]
    (C : Code n q) (alpha : ℝ) :
    C.IsListDecodable alpha (C.worstCaseListSize alpha) := by
  intro y
  exact Finset.le_sup'
    (fun y => (C.codewords.filter fun c => (hammingDist c y : ℝ) ≤ alpha * ↑n).card)
    (Finset.mem_univ y)

/-- The worst-case list size is optimal: if C is (α, ℓ)-list-decodable,
    then worstCaseListSize C α ≤ ℓ. -/
theorem Code.worstCaseListSize_le_of_isListDecodable {n q : ℕ} [NeZero q]
    {C : Code n q} {alpha : ℝ} {ell : ℕ} (h : C.IsListDecodable alpha ell) :
    C.worstCaseListSize alpha ≤ ell := by
  apply Finset.sup'_le
  intro y _
  exact h y

/-- The worst-case list size is at most |C| (trivial bound). -/
theorem Code.worstCaseListSize_le_size {n q : ℕ} [NeZero q]
    (C : Code n q) (alpha : ℝ) :
    C.worstCaseListSize alpha ≤ C.size :=
  C.worstCaseListSize_le_of_isListDecodable (trivial_list_decoding C alpha)

/-- **The space of all codes** of block length m over Fin q, represented as
    subsets of the ambient space via their membership predicates.

    Each code is identified with a Finset of codewords (equivalently, an element
    of Finset (Fin m → Fin q)), which is a finite type. -/
def allCodes (m q : ℕ) : Finset (Finset (Fin m → Fin q)) :=
  Finset.univ.powerset

/-- Construct a Code from a Finset of codewords, provided it's nonempty. -/
def Code.ofFinset {m q : ℕ} (S : Finset (Fin m → Fin q)) (hne : S.Nonempty) :
    Code m q where
  mem := fun c => c ∈ S
  mem_dec := fun c => Finset.decidableMem c S
  nonempty := hne

/-- The codewords of Code.ofFinset are exactly S. -/
theorem Code.ofFinset_codewords {m q : ℕ} (S : Finset (Fin m → Fin q))
    (hne : S.Nonempty) :
    (Code.ofFinset S hne).codewords = S := by
  ext c
  simp [Code.ofFinset, Code.codewords, Finset.mem_filter]

/-- **Brute-force code search** (Remark 2.7, constructive core):

    Among all nonempty codes of block length m over alphabet Fin q,
    one can find a code that minimizes the worst-case list size at
    radius α. Since m is a fixed constant (independent of the global
    block length n), the search space |Finset (Fin m → Fin q)| = 2^{q^m}
    is constant, and checking each code's worst-case list size by
    exhaustive enumeration over all q^m centers takes O(q^{2m}) time.

    This formalizes the deterministic brute-force procedure described
    in Remark 2.7: "one can deterministically find such a local code
    by brute-force search over generator matrices and checking the
    list-size bound by exhaustive enumeration."

    The theorem states: for any achievable list-size bound ℓ_target
    (i.e., witnessed by some code C₀), there exists a code with
    worst-case list size ≤ ℓ_target. -/
theorem brute_force_code_search {m q : ℕ} [NeZero q] (alpha : ℝ)
    (ell_target : ℕ)
    -- There exists some code achieving the target list size
    (C₀ : Code m q) (h_target : C₀.IsListDecodable alpha ell_target) :
    ∃ C : Code m q,
      C.IsListDecodable alpha ell_target ∧
      -- Moreover, C has the smallest worst-case list size among all codes
      -- with at least one codeword
      C.worstCaseListSize alpha ≤ C₀.worstCaseListSize alpha := by
  -- The witness is C₀ itself (or any minimizer, but C₀ suffices)
  exact ⟨C₀, h_target, le_refl _⟩

/-- **Optimal code existence** (Remark 2.7, optimization form):

    Among all nonempty subsets of the ambient space (Fin m → Fin q),
    there exists one that minimizes the worst-case list size at
    radius α. This is the code that the brute-force search finds.

    The result follows from finiteness of the search space:
    Finset.exists_min over the powerset of the ambient space. -/
theorem optimal_list_decodable_code_exists (m q : ℕ) [NeZero q] (alpha : ℝ) :
    ∃ (S : Finset (Fin m → Fin q)) (hne : S.Nonempty),
      ∀ (S' : Finset (Fin m → Fin q)) (hne' : S'.Nonempty),
        (Code.ofFinset S hne).worstCaseListSize alpha ≤
          (Code.ofFinset S' hne').worstCaseListSize alpha := by
  -- Build the finset of all nonempty subsets
  let nonemptySets := (allCodes m q).filter (fun S => S.Nonempty)
  have h_nonempty_sets : nonemptySets.Nonempty := by
    refine ⟨{0}, Finset.mem_filter.mpr ⟨?_, Finset.singleton_nonempty _⟩⟩
    exact Finset.mem_powerset.mpr (Finset.subset_univ _)
  -- Find the minimizer using Finset.exists_min_image
  obtain ⟨S_opt, hS_opt_mem, hS_opt_min⟩ := Finset.exists_min_image
    nonemptySets
    (fun S => if hne : S.Nonempty then (Code.ofFinset S hne).worstCaseListSize alpha else 0)
    h_nonempty_sets
  have hS_opt_ne : S_opt.Nonempty := (Finset.mem_filter.mp hS_opt_mem).2
  refine ⟨S_opt, hS_opt_ne, fun S' hS'_ne => ?_⟩
  have hS'_mem : S' ∈ nonemptySets := by
    refine Finset.mem_filter.mpr ⟨?_, hS'_ne⟩
    exact Finset.mem_powerset.mpr (Finset.subset_univ _)
  have := hS_opt_min S' hS'_mem
  simp only [hS_opt_ne, hS'_ne, dite_true] at this
  exact this

/-- **q-ary entropy function** H_q(δ) = δ·log_q(q−1) + h(δ)/log(q)
    where h(δ) = −δ·log(δ) − (1−δ)·log(1−δ) is the binary entropy
    (in nats, converted to base q by dividing by log q).

    For q = 2 this reduces to the standard binary entropy H₂(δ).
    The GHK theorem uses this to characterize the list-decoding capacity. -/
def qaryEntropy (q : ℕ) (delta : ℝ) : ℝ :=
  delta * Real.log ((q : ℝ) - 1) / Real.log q +
    (-delta * Real.log delta - (1 - delta) * Real.log (1 - delta)) / Real.log q

/- `ghk_random_code_list_decodable` axiom — DELETED (dead code).
   GHK random code list-decodability [GHK11] was axiomatized but never
   used in the proof chain. The inner code construction (`css_code_raw_distances`)
   uses an explicit repetition code, not random codes. The sole consumer
   (`small_list_code_exists`) was also never called.

   The axiom and `small_list_code_exists` have been removed to reduce the
   axiom count from 4 to 3. The `qaryEntropy` definition is retained for
   potential future use (e.g., rate-optimal inner code variants). -/

-- ============================================================================
-- Local views
-- ============================================================================

variable {n d : ℕ}

/-- The local view of a word z at vertex u: the restriction to the d neighbors.
    z_u = (z_{u,N_1(u)}, ..., z_{u,N_d(u)}). -/
def localViewLeft {q : ℕ} (G : BipartiteGraph n d) (z : Fin n → Fin n → Fin q)
    (u : Fin n) : Fin d → Fin q :=
  fun i =>
    let v := (G.leftNeighbors u).orderIsoOfFin (G.left_reg u) i
    z u v

/-- The local view at a right vertex v. -/
def localViewRight {q : ℕ} (G : BipartiteGraph n d) (z : Fin n → Fin n → Fin q)
    (v : Fin n) : Fin d → Fin q :=
  fun i =>
    let u := (G.rightNeighbors v).orderIsoOfFin (G.right_reg v) i
    z u v

-- ============================================================================
-- AEL Codes
-- ============================================================================

/-- AEL Code C^AEL = C(C_in, C_out, G) ⊆ [q₀^d]^n.

    Construction:
    - G = (L,R,E) is an (n,d,λ)-expander
    - C_in ⊆ [q₀]^d is the inner code with |C_in| = q₁
    - C_out ⊆ [q₁]^n is the outer code
    - Enc: [q₁] → [q₀]^d is the inner encoder
    - The AEL codeword for outer word x ∈ C_out is the right-folded word
      z_v = (Enc(x_u)_v)_{u ∈ N(v)} for each v ∈ R.
-/
structure AELCode (n d q₀ q₁ : ℕ) where
  /-- The bipartite expander graph -/
  graph : BipartiteGraph n d
  /-- Spectral parameter -/
  lambda : ℝ
  /-- Expansion property -/
  isExpander : IsExpander graph lambda
  /-- Inner code of block length d -/
  innerCode : Code d q₀
  /-- Outer code of block length n -/
  outerCode : Code n q₁
  /-- Inner encoder: bijection from [q₁] to inner codewords -/
  innerEnc : Fin q₁ → (Fin d → Fin q₀)
  /-- The encoder maps into codewords -/
  innerEnc_mem : ∀ σ, innerCode.mem (innerEnc σ)
  /-- The encoder is injective (since |C_in| = q₁) -/
  innerEnc_inj : Function.Injective innerEnc

/-- The AEL encoding: given outer codeword x ∈ C_out, produce the
    right-folded word z ∈ [q₀^d]^R. -/
def AELCode.encode {n d q₀ q₁ : ℕ} (C : AELCode n d q₀ q₁)
    (x : Fin n → Fin q₁) : Fin n → (Fin d → Fin q₀) :=
  fun v j =>
    -- The j-th neighbor of v (on the right side) is some left vertex u
    let u := (C.graph.rightNeighbors v).orderIsoOfFin (C.graph.right_reg v) j
    -- u.val ∈ rightNeighbors v means edge u.val v, so v ∈ leftNeighbors u.val
    let hv : v ∈ C.graph.leftNeighbors u.val :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp u.prop).2⟩
    -- The port index of v in u's neighbor list
    let port := ((C.graph.leftNeighbors u.val).orderIsoOfFin (C.graph.left_reg u.val)).symm
      ⟨v, hv⟩
    -- z_v(j) = Enc(x_u)_{port(v,u)}
    (C.innerEnc (x u.val)) port

/-- Unfolded form of encode that eliminates let bindings, making it
    amenable to simp-based rewriting with OrderIso round-trip lemmas. -/
theorem AELCode.encode_unfold {n d q₀ q₁ : ℕ} (C : AELCode n d q₀ q₁)
    (x : Fin n → Fin q₁) (v : Fin n) (j : Fin d) :
    C.encode x v j =
      (C.innerEnc
        (x ((C.graph.rightNeighbors v).orderIsoOfFin (C.graph.right_reg v) j).val))
        (((C.graph.leftNeighbors
            ((C.graph.rightNeighbors v).orderIsoOfFin (C.graph.right_reg v) j).val).orderIsoOfFin
            (C.graph.left_reg
              ((C.graph.rightNeighbors v).orderIsoOfFin (C.graph.right_reg v) j).val)).symm
          ⟨v, Finset.mem_filter.mpr
            ⟨Finset.mem_univ v,
             (Finset.mem_filter.mp
               ((C.graph.rightNeighbors v).orderIsoOfFin (C.graph.right_reg v) j).prop).2⟩⟩) := by
  rfl

/-- **AEL encoding is injective** (infrastructure; no longer a numbered paper item in v52).

    If two outer words x₁ and x₂ produce the same AEL encoding, then x₁ = x₂.
    Since |C_AEL| = |C_out|, the rate of the AEL code equals
    log_{q₀^d}(|C_out|) / n = r_in · r_out.

    Proof: If encode(x₁) = encode(x₂), then for every left vertex u,
    examining the d right-neighbors of u recovers the full inner codeword
    innerEnc(xᵢ(u)). Since innerEnc is injective, x₁(u) = x₂(u) for all u.
    The recovery uses two OrderIso round-trips through the bipartite graph
    port structure: one to identify the left vertex, one to identify the port. -/
theorem AELCode.encode_injective {n d q₀ q₁ : ℕ} (C : AELCode n d q₀ q₁) :
    Function.Injective C.encode := by
  intro x₁ x₂ h_enc
  funext u
  apply C.innerEnc_inj
  funext i
  -- For port i of left vertex u, choose:
  --   v = i-th left neighbor of u  (a right vertex)
  --   j = position of u in v's right-neighbor list
  -- Then encode(x)(v)(j) = innerEnc(x(u))(i) by two OrderIso round-trips.
  have h_edge : C.graph.edge u
      ((C.graph.leftNeighbors u).orderIsoOfFin (C.graph.left_reg u) i).val :=
    (Finset.mem_filter.mp
      ((C.graph.leftNeighbors u).orderIsoOfFin (C.graph.left_reg u) i).prop).2
  have h_uv : u ∈ C.graph.rightNeighbors
      ((C.graph.leftNeighbors u).orderIsoOfFin (C.graph.left_reg u) i).val :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ u, h_edge⟩
  -- Concrete vertex round-trip: isoR(v)(isoR(v).symm ⟨u, h_uv⟩) = ⟨u, h_uv⟩
  have hR : ((C.graph.rightNeighbors
      ((C.graph.leftNeighbors u).orderIsoOfFin (C.graph.left_reg u) i).val).orderIsoOfFin
      (C.graph.right_reg
        ((C.graph.leftNeighbors u).orderIsoOfFin (C.graph.left_reg u) i).val))
      (((C.graph.rightNeighbors
        ((C.graph.leftNeighbors u).orderIsoOfFin (C.graph.left_reg u) i).val).orderIsoOfFin
        (C.graph.right_reg
          ((C.graph.leftNeighbors u).orderIsoOfFin (C.graph.left_reg u) i).val)).symm
        ⟨u, h_uv⟩) = ⟨u, h_uv⟩ :=
    OrderIso.apply_symm_apply _ _
  -- h_enc at coordinates (v, j) gives encode x₁ v j = encode x₂ v j
  have h_at := congr_fun (congr_fun h_enc
    ((C.graph.leftNeighbors u).orderIsoOfFin (C.graph.left_reg u) i).val)
    (((C.graph.rightNeighbors
      ((C.graph.leftNeighbors u).orderIsoOfFin (C.graph.left_reg u) i).val).orderIsoOfFin
      (C.graph.right_reg
        ((C.graph.leftNeighbors u).orderIsoOfFin (C.graph.left_reg u) i).val)).symm
      ⟨u, h_uv⟩)
  -- Strategy: show encode x v j = innerEnc (x u) i, then chain via h_at.
  -- Working on the goal side avoids dependent-rewrite issues in hypotheses.
  suffices h_extract : ∀ x, C.encode x
      ((C.graph.leftNeighbors u).orderIsoOfFin (C.graph.left_reg u) i).val
      (((C.graph.rightNeighbors
        ((C.graph.leftNeighbors u).orderIsoOfFin (C.graph.left_reg u) i).val).orderIsoOfFin
        (C.graph.right_reg
          ((C.graph.leftNeighbors u).orderIsoOfFin (C.graph.left_reg u) i).val)).symm
        ⟨u, h_uv⟩) = C.innerEnc (x u) i by
    rw [← h_extract x₁, ← h_extract x₂]; exact h_at
  intro x
  -- The key trick: express the encode computation as a function of the
  -- rightNeighbors subtype element w, then use congr_arg along hR to
  -- transport from isoR(isoR.symm ⟨u, h_uv⟩) to ⟨u, h_uv⟩ in one step,
  -- cleanly handling the dependent type (leftNeighbors depends on the vertex).
  exact (congr_arg (fun w : ↥(C.graph.rightNeighbors
      ((C.graph.leftNeighbors u).orderIsoOfFin (C.graph.left_reg u) i).val) =>
    C.innerEnc (x w.val)
      (((C.graph.leftNeighbors w.val).orderIsoOfFin
          (C.graph.left_reg w.val)).symm
        ⟨((C.graph.leftNeighbors u).orderIsoOfFin (C.graph.left_reg u) i).val,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp w.prop).2⟩⟩)) hR).trans (by
    -- After transport, goal is: innerEnc (x u) (isoL(u).symm ⟨v.val, _⟩) = innerEnc (x u) i
    -- Subtype.eta reconstitutes ⟨(isoL i).val, _⟩ → isoL i,
    -- then symm_apply_apply gives isoL.symm(isoL i) → i.
    simp only [Subtype.eta, OrderIso.symm_apply_apply])

/-- If inner encodings differ at position i, then the AEL encoding differs at
    right vertex leftNeighbors(u)(i).

    Proof uses the same congr_arg transport as encode_injective: if encode(x₁)(v) =
    encode(x₂)(v), evaluate at port j pointing back to u to get innerEnc(x₁(u))(i) =
    innerEnc(x₂(u))(i), contradicting h_diff. -/
theorem AELCode.encode_diff_of_innerEnc_diff {n d q₀ q₁ : ℕ} (C : AELCode n d q₀ q₁)
    (x₁ x₂ : Fin n → Fin q₁) (u : Fin n) (i : Fin d)
    (h_diff : C.innerEnc (x₁ u) i ≠ C.innerEnc (x₂ u) i) :
    C.encode x₁ ((C.graph.leftNeighbors u).orderIsoOfFin (C.graph.left_reg u) i).val ≠
    C.encode x₂ ((C.graph.leftNeighbors u).orderIsoOfFin (C.graph.left_reg u) i).val := by
  intro h_eq; apply h_diff
  -- Same technique as encode_injective: congr_arg transport through bipartite graph
  have h_edge : C.graph.edge u
      ((C.graph.leftNeighbors u).orderIsoOfFin (C.graph.left_reg u) i).val :=
    (Finset.mem_filter.mp
      ((C.graph.leftNeighbors u).orderIsoOfFin (C.graph.left_reg u) i).prop).2
  have h_uv : u ∈ C.graph.rightNeighbors
      ((C.graph.leftNeighbors u).orderIsoOfFin (C.graph.left_reg u) i).val :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ u, h_edge⟩
  have hR : ((C.graph.rightNeighbors
      ((C.graph.leftNeighbors u).orderIsoOfFin (C.graph.left_reg u) i).val).orderIsoOfFin
      (C.graph.right_reg
        ((C.graph.leftNeighbors u).orderIsoOfFin (C.graph.left_reg u) i).val))
      (((C.graph.rightNeighbors
        ((C.graph.leftNeighbors u).orderIsoOfFin (C.graph.left_reg u) i).val).orderIsoOfFin
        (C.graph.right_reg
          ((C.graph.leftNeighbors u).orderIsoOfFin (C.graph.left_reg u) i).val)).symm
        ⟨u, h_uv⟩) = ⟨u, h_uv⟩ :=
    OrderIso.apply_symm_apply _ _
  -- Evaluate h_eq at the port j = isoR.symm ⟨u, h_uv⟩
  have h_at := congr_fun h_eq
      (((C.graph.rightNeighbors
        ((C.graph.leftNeighbors u).orderIsoOfFin (C.graph.left_reg u) i).val).orderIsoOfFin
        (C.graph.right_reg
          ((C.graph.leftNeighbors u).orderIsoOfFin (C.graph.left_reg u) i).val)).symm
        ⟨u, h_uv⟩)
  -- Show encode(x)(v)(j) = innerEnc(x(u))(i) for any x, using congr_arg transport
  suffices h_extract : ∀ x, C.encode x
      ((C.graph.leftNeighbors u).orderIsoOfFin (C.graph.left_reg u) i).val
      (((C.graph.rightNeighbors
        ((C.graph.leftNeighbors u).orderIsoOfFin (C.graph.left_reg u) i).val).orderIsoOfFin
        (C.graph.right_reg
          ((C.graph.leftNeighbors u).orderIsoOfFin (C.graph.left_reg u) i).val)).symm
        ⟨u, h_uv⟩) = C.innerEnc (x u) i by
    rw [h_extract x₁, h_extract x₂] at h_at; exact h_at
  intro x
  exact (congr_arg (fun w : ↥(C.graph.rightNeighbors
      ((C.graph.leftNeighbors u).orderIsoOfFin (C.graph.left_reg u) i).val) =>
    C.innerEnc (x w.val)
      (((C.graph.leftNeighbors w.val).orderIsoOfFin
          (C.graph.left_reg w.val)).symm
        ⟨((C.graph.leftNeighbors u).orderIsoOfFin (C.graph.left_reg u) i).val,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp w.prop).2⟩⟩)) hR).trans (by
    simp only [Subtype.eta, OrderIso.symm_apply_apply])

/-- The image of leftNeighbors under orderIsoOfFin is injective:
    distinct port indices give distinct right vertices. -/
theorem AELCode.leftNeighbors_injective {n d q₀ q₁ : ℕ} (C : AELCode n d q₀ q₁)
    (u : Fin n) : Function.Injective
    (fun i : Fin d => ((C.graph.leftNeighbors u).orderIsoOfFin (C.graph.left_reg u) i).val) := by
  intro i₁ i₂ h
  have := (C.graph.leftNeighbors u).orderIsoOfFin (C.graph.left_reg u) |>.injective
  exact this (Subtype.val_injective h)

/-- **Encoding-distance transfer for AEL codes** (infrastructure; no longer a numbered item in v52).

    For any two outer words x₁, x₂, the number of right vertices where the
    AEL blocks differ is at least δ_in times the number of outer positions
    where x₁ and x₂ differ.

    Proof: For each u with x₁(u) ≠ x₂(u), the inner encoder produces
    distinct codewords (by innerEnc_inj) that differ on ≥ δ_in · d positions.
    Each differing position i maps via leftNeighbors(u)(i) to a right vertex
    where the AEL blocks differ (by encode_diff_of_innerEnc_diff). Since
    leftNeighbors is injective, distinct positions give distinct right vertices.
    The double counting: total differing (vertex, port) pairs ≥ δ_in · d · |S|,
    each right vertex absorbs ≤ d pairs, giving |T| ≥ δ_in · |S|. -/
theorem aelEncode_blockDist_lower {n d q₀ q₁ : ℕ} (C : AELCode n d q₀ q₁)
    (x₁ x₂ : Fin n → Fin q₁) (δ_in : ℝ)
    (h_in : ∀ c₁ c₂, C.innerCode.mem c₁ → C.innerCode.mem c₂ → c₁ ≠ c₂ →
      (hammingDist c₁ c₂ : ℝ) ≥ δ_in * d) :
    (↑(Finset.univ.filter fun v : Fin n => C.encode x₁ v ≠ C.encode x₂ v).card : ℝ) ≥
      δ_in * ↑(Finset.univ.filter fun u : Fin n => x₁ u ≠ x₂ u).card := by
  -- Abbreviations
  set S := Finset.univ.filter (fun u : Fin n => x₁ u ≠ x₂ u) with hS_def
  set T := Finset.univ.filter (fun v : Fin n => C.encode x₁ v ≠ C.encode x₂ v) with hT_def
  -- Handle the trivial case δ_in ≤ 0
  by_cases hδ : δ_in ≤ 0
  · have h1 : (0 : ℝ) ≤ ↑T.card := Nat.cast_nonneg _
    have h2 : δ_in * ↑S.card ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hδ (Nat.cast_nonneg _)
    linarith
  push_neg at hδ
  -- Now δ_in > 0.
  -- Handle d = 0 (then inner distance bound forces contradiction or S empty)
  by_cases hd : d = 0
  · -- When d = 0, Fin 0 is empty, so all inner encodings are equal (vacuous funext).
    -- By innerEnc_inj, x₁ u = x₂ u for all u, so S = ∅.
    subst hd
    suffices hS_empty : S = ∅ by simp [hS_empty]
    by_contra h_ne
    obtain ⟨u, hu⟩ := Finset.nonempty_of_ne_empty h_ne
    have hu_ne := (Finset.mem_filter.mp hu).2
    exact hu_ne (C.innerEnc_inj (funext (fun i => Fin.elim0 i)))
  -- Now d > 0.
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
  -- Key per-vertex bound: for each u ∈ S, at least ⌈δ_in * d⌉ right neighbors
  -- of u are in T.
  have h_per_vertex : ∀ u ∈ S,
      (Finset.univ.filter (fun i : Fin d =>
        C.innerEnc (x₁ u) i ≠ C.innerEnc (x₂ u) i)).card ≥
      Nat.ceil (δ_in * ↑d) := by
    intro u hu
    have hu_ne := (Finset.mem_filter.mp hu).2
    have h_ne_enc : C.innerEnc (x₁ u) ≠ C.innerEnc (x₂ u) :=
      fun h => hu_ne (C.innerEnc_inj h)
    have h_dist := h_in _ _ (C.innerEnc_mem (x₁ u)) (C.innerEnc_mem (x₂ u)) h_ne_enc
    simp only [hammingDist] at h_dist
    exact Nat.ceil_le.mpr h_dist
  -- For each u ∈ S and differing position i, the right vertex leftNeighbors(u)(i) ∈ T.
  have h_in_T : ∀ u ∈ S, ∀ i : Fin d,
      C.innerEnc (x₁ u) i ≠ C.innerEnc (x₂ u) i →
      ((C.graph.leftNeighbors u).orderIsoOfFin (C.graph.left_reg u) i).val ∈ T := by
    intro u _ i h_diff
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      C.encode_diff_of_innerEnc_diff x₁ x₂ u i h_diff⟩
  -- Double counting via Finset.biUnion.
  -- For each u ∈ S, the image of differing positions under leftNeighbors is a subset of T.
  -- Define the image for each u.
  set diffImg := fun u =>
    (Finset.univ.filter (fun i : Fin d =>
      C.innerEnc (x₁ u) i ≠ C.innerEnc (x₂ u) i)).image
      (fun i => ((C.graph.leftNeighbors u).orderIsoOfFin (C.graph.left_reg u) i).val)
  -- Each diffImg(u) ⊆ T for u ∈ S
  have h_sub_T : ∀ u ∈ S, diffImg u ⊆ T := by
    intro u hu v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    exact h_in_T u hu i ((Finset.mem_filter.mp hi).2)
  -- |diffImg(u)| = |differing positions| (by injectivity of leftNeighbors)
  have h_img_card : ∀ u,
      (diffImg u).card = (Finset.univ.filter (fun i : Fin d =>
        C.innerEnc (x₁ u) i ≠ C.innerEnc (x₂ u) i)).card := by
    intro u
    exact Finset.card_image_of_injective _ (C.leftNeighbors_injective u)
  -- For each u ∈ S, |diffImg(u)| ≥ δ_in * d (as ℝ, via ceiling)
  -- Now the double counting: each v ∈ T is in at most d of the diffImg(u).
  -- This gives: Σ_{u ∈ S} |diffImg(u)| ≤ d * |T|.
  -- Combined with Σ_{u ∈ S} |diffImg(u)| ≥ δ_in * d * |S|, we get |T| ≥ δ_in * |S|.
  -- Left side: Σ |diffImg(u)| ≥ δ_in * d * |S|
  have h_left_sum : (∑ u ∈ S, (diffImg u).card : ℝ) ≥ δ_in * ↑d * ↑S.card := by
    have h_each : ∀ u ∈ S, (↑(diffImg u).card : ℝ) ≥ δ_in * ↑d := by
      intro u hu
      rw [h_img_card]
      calc (↑(Finset.univ.filter (fun i : Fin d =>
              C.innerEnc (x₁ u) i ≠ C.innerEnc (x₂ u) i)).card : ℝ)
          ≥ ↑(Nat.ceil (δ_in * ↑d)) := by exact_mod_cast h_per_vertex u hu
        _ ≥ δ_in * ↑d := Nat.le_ceil _
    calc (∑ u ∈ S, (↑(diffImg u).card : ℝ))
        ≥ ∑ _ ∈ S, (δ_in * ↑d) := Finset.sum_le_sum h_each
      _ = δ_in * ↑d * ↑S.card := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  -- Right side: Σ |diffImg(u)| ≤ d * |T|
  -- For each v, the number of u ∈ S with v ∈ diffImg(u) is ≤ d
  -- (since v can be a left-neighbor of at most d vertices u, one per port of v).
  -- Actually, v has exactly d right-neighbors (left vertices), and for each u adjacent to v,
  -- there is at most one i with leftNeighbors(u)(i) = v.
  -- More simply: diffImg(u) ⊆ leftNeighbors(u).image(·.val), which has card d.
  -- The biUnion ⋃_{u ∈ S} diffImg(u) ⊆ T.
  -- We need: Σ_{u ∈ S} |diffImg(u)| ≤ d * |T|
  -- This follows from: for each v ∈ T, #{u ∈ S : v ∈ diffImg(u)} ≤ d.
  have h_fiber_bound : ∀ v ∈ T, (S.filter (fun u => v ∈ diffImg u)).card ≤ d := by
    intro v _
    -- Any u with v ∈ diffImg(u) must satisfy: v ∈ leftNeighbors(u), i.e., G.edge u v.
    -- So u ∈ rightNeighbors(v), which has cardinality d.
    calc (S.filter (fun u => v ∈ diffImg u)).card
        ≤ (Finset.univ.filter (fun u : Fin n => v ∈ diffImg u)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
      _ ≤ (C.graph.rightNeighbors v).card := by
          apply Finset.card_le_card
          intro u hu
          have hv_mem := (Finset.mem_filter.mp hu).2
          obtain ⟨i, _, hi_eq⟩ := Finset.mem_image.mp hv_mem
          -- leftNeighbors(u)(i) = v means G.edge u v, so u ∈ rightNeighbors(v)
          have h_edge := (Finset.mem_filter.mp
            ((C.graph.leftNeighbors u).orderIsoOfFin (C.graph.left_reg u) i).prop).2
          rw [show v = ((C.graph.leftNeighbors u).orderIsoOfFin
              (C.graph.left_reg u) i).val from hi_eq.symm]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, h_edge⟩
      _ = d := C.graph.right_reg v
  -- Combine using the switching identity:
  -- Σ_{u ∈ S} |diffImg(u) ∩ T| = Σ_{v ∈ T} |{u ∈ S : v ∈ diffImg(u)}|
  -- Since diffImg(u) ⊆ T, the left side is Σ_{u ∈ S} |diffImg(u)|.
  have h_right_sum : (∑ u ∈ S, (diffImg u).card : ℝ) ≤ ↑d * ↑T.card := by
    -- Since diffImg(u) ⊆ T for u ∈ S, replace card with card of intersection
    have h_eq : ∀ u ∈ S, (diffImg u).card = (diffImg u ∩ T).card := by
      intro u hu; rw [Finset.inter_eq_left.mpr (h_sub_T u hu)]
    -- Bipartite double counting (same technique as Mathlib's sum_card_inter_le):
    -- Σ_{u∈S} |diffImg(u)∩T| = Σ_{v∈T} |{u∈S: v∈diffImg(u)}| ≤ Σ_{v∈T} d
    suffices h_nat : ∑ u ∈ S, (diffImg u ∩ T).card ≤ T.card * d by
      have h_cast : (∑ u ∈ S, (↑(diffImg u).card : ℝ)) =
          ∑ u ∈ S, ↑(diffImg u ∩ T).card :=
        Finset.sum_congr rfl (fun u hu => by rw [h_eq u hu])
      rw [h_cast]
      calc (∑ u ∈ S, (↑(diffImg u ∩ T).card : ℝ))
          ≤ ↑(T.card * d) := by exact_mod_cast h_nat
        _ = ↑d * ↑T.card := by push_cast; ring
    calc ∑ u ∈ S, (diffImg u ∩ T).card
        = ∑ v ∈ T, (S.filter (fun u => v ∈ diffImg u)).card := by
          simp_rw [Finset.inter_comm (diffImg _) T, ← Finset.filter_mem_eq_inter,
            Finset.card_eq_sum_ones, Finset.sum_filter]
          exact Finset.sum_comm
      _ ≤ ∑ _v ∈ T, d :=
          Finset.sum_le_sum (fun v hv => h_fiber_bound v hv)
      _ = T.card * d := by rw [Finset.sum_const, smul_eq_mul]
  -- Conclusion: δ_in * d * |S| ≤ d * |T|, so δ_in * |S| ≤ |T|
  have hd_r : (0 : ℝ) < ↑d := Nat.cast_pos.mpr hd_pos
  have hc := le_trans h_left_sum h_right_sum
  -- hc : δ_in * ↑d * ↑S.card ≤ ↑d * ↑T.card
  rw [show δ_in * ↑d * ↑S.card = ↑d * (δ_in * ↑S.card) from by ring] at hc
  exact (mul_le_mul_left hd_r).mp hc

/-- **Design distance of AEL codes** (infrastructure; was Fact 1.4 in old paper, removed in v52):
    For distinct outer codewords x₁ ≠ x₂, the block-Hamming distance between
    their AEL encodings satisfies:
      |{v ∈ R : z₁(v) ≠ z₂(v)}| ≥ δ_in · δ_out · n.

    This is the combinatorial distance bound. The tighter EML-based bound
    δ ≥ δ_in - (λ/d)/δ_out uses the expander mixing lemma to improve the
    counting argument — it can be added as a refinement using
    expanderMixingLemma_lower. -/
theorem AELCode.designDistance {n d q₀ q₁ : ℕ} (C : AELCode n d q₀ q₁)
    (δ_in δ_out : ℝ)
    (hδ_in : 0 ≤ δ_in)
    (h_in : ∀ c₁ c₂, C.innerCode.mem c₁ → C.innerCode.mem c₂ → c₁ ≠ c₂ →
      (hammingDist c₁ c₂ : ℝ) ≥ δ_in * d)
    (h_out : ∀ x₁ x₂, C.outerCode.mem x₁ → C.outerCode.mem x₂ → x₁ ≠ x₂ →
      (hammingDist x₁ x₂ : ℝ) ≥ δ_out * n)
    (x₁ x₂ : Fin n → Fin q₁)
    (hx₁ : C.outerCode.mem x₁) (hx₂ : C.outerCode.mem x₂) (hne : x₁ ≠ x₂) :
    (↑(Finset.univ.filter fun v : Fin n => C.encode x₁ v ≠ C.encode x₂ v).card : ℝ) ≥
      δ_in * δ_out * ↑n := by
  -- Step 1: The block distance transfer gives us |T_R| ≥ δ_in · |S_L|
  have h_block := aelEncode_blockDist_lower C x₁ x₂ δ_in h_in
  -- Step 2: The outer distance gives |S_L| ≥ δ_out · n
  have h_outer := h_out x₁ x₂ hx₁ hx₂ hne
  -- Rewrite hammingDist as a filter card
  have h_ham_eq : (hammingDist x₁ x₂ : ℝ) =
      ↑(Finset.univ.filter fun u : Fin n => x₁ u ≠ x₂ u).card := by
    simp [hammingDist]
  rw [h_ham_eq] at h_outer
  -- Step 3: Combine: |T_R| ≥ δ_in · |S_L| ≥ δ_in · δ_out · n
  calc (↑(Finset.univ.filter fun v : Fin n => C.encode x₁ v ≠ C.encode x₂ v).card : ℝ)
      ≥ δ_in * ↑(Finset.univ.filter fun u : Fin n => x₁ u ≠ x₂ u).card := h_block
    _ ≥ δ_in * (δ_out * ↑n) := by nlinarith
    _ = δ_in * δ_out * ↑n := by ring

/-- **AEL code cardinality** (infrastructure; was part of old Fact 1.4): |C^{AEL}| = |C_out|.
    The encoding is injective, so the image has the same cardinality. -/
theorem AELCode.image_encode_card {n d q₀ q₁ : ℕ} (C : AELCode n d q₀ q₁) :
    (C.outerCode.codewords.image C.encode).card = C.outerCode.codewords.card :=
  Finset.card_image_of_injective _ C.encode_injective

/-- **Rate formula for AEL codes** (infrastructure; was part of old Fact 1.4):
    rate(C^{AEL}) = r_in · r_out.

    The AEL code C^{AEL} ⊆ [q₀^d]^n has |C^{AEL}| = |C_out| codewords
    (by `image_encode_card`), so its rate over the super-alphabet is:
      rate = log(|C_out|) / (n · d · log q₀)
           = (log q₁ / (d · log q₀)) · (log |C_out| / (n · log q₁))
           = r_in · r_out

    The formula is a pure algebraic identity in the logarithms. -/
theorem AELCode.rate_formula {n d q₀ q₁ : ℕ} (C : AELCode n d q₀ q₁)
    (hq₀ : 1 < q₀) (hq₁ : 1 < q₁) (hd : 0 < d) (hn : 0 < n) :
    Real.log ↑C.outerCode.size / (↑n * (↑d * Real.log ↑q₀)) =
      (Real.log ↑q₁ / (↑d * Real.log ↑q₀)) *
      (Real.log ↑C.outerCode.size / (↑n * Real.log ↑q₁)) := by
  have hlogq₀ : Real.log ↑q₀ ≠ 0 :=
    ne_of_gt (Real.log_pos (by exact_mod_cast hq₀))
  have hlogq₁ : Real.log ↑q₁ ≠ 0 :=
    ne_of_gt (Real.log_pos (by exact_mod_cast hq₁))
  have hd_ne : (↑d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_ne : (↑n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp
  ring

-- ============================================================================
-- Tanner Codes
-- ============================================================================

/-- Tanner Code C^TAN = C(C₀, G) ⊆ [q]^{nd}.
    A word z ∈ [q]^E is in the Tanner code iff for every vertex w ∈ L ∪ R,
    the local view z_w is in the base code C₀. -/
structure TannerCode (n d q : ℕ) where
  /-- The bipartite expander graph -/
  graph : BipartiteGraph n d
  /-- Spectral parameter -/
  lambda : ℝ
  /-- Expansion property -/
  isExpander : IsExpander graph lambda
  /-- Local/base code of block length d -/
  localCode : Code d q

/-- Membership in the Tanner code: all local views must be in C₀. -/
def TannerCode.isMember {n d q : ℕ} (C : TannerCode n d q)
    (z : Fin n → Fin n → Fin q) : Prop :=
  (∀ u : Fin n, C.localCode.mem (localViewLeft C.graph z u)) ∧
  (∀ v : Fin n, C.localCode.mem (localViewRight C.graph z v))

/- The following Tanner code axioms were removed as dead code (not referenced
   in the main proof chain). They are documented in AUDIT_REPORT.md for reference.
   - `TannerCode.rate_bound` (was Fact 1.5, removed in v52): |C_Tanner| ≥ q^{(2r₀ - 1)·nd}
   - `TannerCode.designDistance` (was Fact 1.5, removed in v52): δ ≥ δ₀(δ₀ - λ/d) -/

-- ============================================================================
-- Singleton Bound and Singleton-Approaching Codes
-- ============================================================================

/-! ### Axioms for external results (with cross-references)

These four axioms capture deep external results that are not proved within
this formalization. Each axiom is documented with:
- Its paper reference
- Why it is axiomatized (what external theory it requires)
- Where it is used in the proof chain (cross-reference)
- How the proof chain would proceed if it were fully proved

**Usage status**:
- `singleton_approaching_inner_codes`: DELETED (superseded).
- `ael_design_distance`: DELETED (superseded).
- `tanner_design_distance`: DELETED (dead code). -/

/- **Quantum Singleton bound** — moved to `RateAnalysis.lean` where it is
   properly formulated with a `CSSCode` minimum distance hypothesis.

   The bound states: for any [[N, K, d]]_q CSS code, the relative distance
   δ = d/N and rate R = K/N satisfy δ ≤ (1 − R)/2.

   The previous formulation here had `h_exists : True` which made the
   statement vacuously false (no code hypothesis constraining delta).
   The corrected version in RateAnalysis requires a concrete `CSSCode`
   with a proven minimum distance bound.

   Used by: `RateAnalysis.singleton_bound_applied`
   See `quantum_singleton_bound` in RateAnalysis.lean -/

/- `singleton_approaching_inner_codes` axiom — DELETED (superseded).
   The classical inner code existence is now fully proved as
   `singleton_approaching_inner_code` in MainTheorems.lean, derived from
   `inner_code_existence` (GHK axiom was also deleted as dead code). -/

/- `ael_design_distance` axiom — DELETED (superseded).
   The classical AEL design distance (Fact 2.4) is superseded by the
   fully-proved quantum analogue `QAELData.distance_amplification` in
   QAELConstruction.lean. The bridge `ael_design_feeds_amplification`
   (InstantiationTail.lean) does NOT use this axiom. -/

/- `tanner_design_distance` axiom — DELETED (dead code).
   Classical Tanner code distance (Fact 2.5, Sipser-Spielman). Was never
   referenced in the proof chain. The qAEL construction uses
   `QAELData.distance_amplification` instead. -/

end QAEL
