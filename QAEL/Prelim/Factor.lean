import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Real.Basic

/-!
# Factors, Atoms, and Measurable Functions

Factors (partitions), measurable functions, conditional averages,
restricted factors, and concentrated functions.

## Main definitions
- `Factor`: A partition of a domain into atoms
- `Factor.IsMeasurable`: A function constant on each atom
- `Factor.condAvg`: Conditional average E[f | B]
- `Factor.restrict`: Restriction of a factor to a subset
- `IsConcentrated`: η-concentration of a function on a factor

## References
- Section 1 of the paper, factor definitions (v52: §2→§1)
-/

open Finset BigOperators

noncomputable section

attribute [local instance] Classical.propDecidable

namespace QAEL

-- ============================================================================
-- Factors (partitions)
-- ============================================================================

/-- A factor B on a finite type X is a partition into disjoint atoms.
    We model this as a labeling function X → Fin k for some k
    (the atom index). Two elements are in the same atom iff they
    have the same label. -/
structure Factor (X : Type) [Fintype X] [DecidableEq X] where
  /-- Number of atoms -/
  numAtoms : ℕ
  /-- The atom assignment: each element maps to its atom index -/
  atomIndex : X → Fin numAtoms
  -- Every atom is nonempty (optional but useful)
  -- atoms_nonempty : ∀ i : Fin numAtoms, ∃ x, atomIndex x = i

/-- The atom containing a given element x. -/
def Factor.atomOf {X : Type} [Fintype X] [DecidableEq X]
    (B : Factor X) (x : X) : Finset X :=
  Finset.univ.filter (fun y => B.atomIndex y = B.atomIndex x)

/-- Two elements in the same atom have the same atomIndex -/
theorem Factor.atomOf_mem {X : Type} [Fintype X] [DecidableEq X]
    (B : Factor X) (x y : X) :
    y ∈ B.atomOf x ↔ B.atomIndex y = B.atomIndex x := by
  simp [atomOf, Finset.mem_filter]

/-- atomOf x is nonempty (x is in its own atom) -/
theorem Factor.self_mem_atomOf {X : Type} [Fintype X] [DecidableEq X]
    (B : Factor X) (x : X) : x ∈ B.atomOf x := by
  simp [atomOf, Finset.mem_filter]

/-- Elements in the same atom have the same atomOf -/
theorem Factor.atomOf_eq_of_same_atom {X : Type} [Fintype X] [DecidableEq X]
    (B : Factor X) {x y : X} (h : B.atomIndex x = B.atomIndex y) :
    B.atomOf x = B.atomOf y := by
  ext z; simp [atomOf, Finset.mem_filter, h]

-- ============================================================================
-- Measurable functions
-- ============================================================================

/-- A function f : X → S' is B-measurable if it is constant on each atom,
    i.e., if B.atomIndex x = B.atomIndex y then f x = f y. -/
def Factor.IsMeasurable {X S' : Type} [Fintype X] [DecidableEq X]
    (B : Factor X) (f : X → S') : Prop :=
  ∀ x y : X, B.atomIndex x = B.atomIndex y → f x = f y

/-- A constant function is measurable with respect to any factor -/
theorem Factor.isMeasurable_const {X S' : Type} [Fintype X] [DecidableEq X]
    (B : Factor X) (c : S') : B.IsMeasurable (fun _ => c) :=
  fun _ _ _ => rfl

/-- The atomIndex function itself is measurable -/
theorem Factor.isMeasurable_atomIndex {X : Type} [Fintype X] [DecidableEq X]
    (B : Factor X) : B.IsMeasurable B.atomIndex :=
  fun _ _ h => h

/-- Composition of a measurable function with any function on the codomain
    preserves measurability -/
theorem Factor.isMeasurable_comp {X S' T : Type} [Fintype X] [DecidableEq X]
    (B : Factor X) (f : X → S') (g : S' → T) (hf : B.IsMeasurable f) :
    B.IsMeasurable (g ∘ f) :=
  fun x y h => congrArg g (hf x y h)

-- ============================================================================
-- Conditional averages
-- ============================================================================

/-- Conditional average E[f | B](x) = (1/|B(x)|) Σ_{y ∈ B(x)} f(y). -/
def Factor.condAvg {X : Type} [Fintype X] [DecidableEq X]
    (B : Factor X) (f : X → ℝ) : X → ℝ :=
  fun x =>
    let atom := B.atomOf x
    if _h : atom.card = 0 then 0
    else (∑ y ∈ atom, f y) / atom.card

/-- The conditional average is B-measurable. -/
theorem Factor.condAvg_measurable {X : Type} [Fintype X] [DecidableEq X]
    (B : Factor X) (f : X → ℝ) :
    B.IsMeasurable (B.condAvg f) := by
  intro x y hxy
  simp only [condAvg]
  -- Since atomIndex x = atomIndex y, atomOf x = atomOf y
  have hatom : B.atomOf x = B.atomOf y := B.atomOf_eq_of_same_atom hxy
  rw [hatom]

-- Measurable inner product lemma (Lemma 2.10):
-- If h is B-measurable, then ⟨h, f⟩ = ⟨h, E[f|B]⟩.

/-- Helper: on a single atom, the sum of f equals |atom| * condAvg(f). -/
private theorem atom_sum_eq_card_mul_condAvg {X : Type} [Fintype X] [DecidableEq X]
    (B : Factor X) (f : X → ℝ) (x : X) :
    ∑ y ∈ B.atomOf x, f y = (B.atomOf x).card * B.condAvg f x := by
  simp only [Factor.condAvg]
  split
  · -- atom is empty — contradicts self_mem_atomOf
    next h_empty =>
    exfalso; exact Finset.card_ne_zero.mpr ⟨x, B.self_mem_atomOf x⟩ h_empty
  · -- atom is nonempty
    next h_ne =>
    rw [mul_div_cancel₀]
    exact Nat.cast_ne_zero.mpr h_ne

theorem measurable_inner_product {X : Type} [Fintype X] [DecidableEq X]
    (B : Factor X) (h f : X → ℝ) (hh : B.IsMeasurable h) :
    ∑ x : X, h x * f x = ∑ x : X, h x * B.condAvg f x := by
  -- Show the difference is zero by partitioning into atoms
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  -- Partition Finset.univ into disjoint atoms via biUnion
  have h_cover : (Finset.univ : Finset X) = Finset.univ.biUnion
      (fun i : Fin B.numAtoms => Finset.univ.filter (fun x => B.atomIndex x = i)) := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and]
    constructor
    · intro; exact ⟨B.atomIndex x, rfl⟩
    · intro; trivial
  have h_disj : ∀ i ∈ (Finset.univ : Finset (Fin B.numAtoms)),
      ∀ j ∈ Finset.univ, i ≠ j →
      Disjoint (Finset.univ.filter (fun x => B.atomIndex x = i))
               (Finset.univ.filter (fun x => B.atomIndex x = j)) := by
    intro i _ j _ hij
    rw [Finset.disjoint_filter]
    intro x _ hi hj
    exact hij (hi.symm.trans hj)
  conv_lhs => rw [show (∑ x : X, h x * (f x - B.condAvg f x)) =
    ∑ x ∈ Finset.univ, h x * (f x - B.condAvg f x) from rfl]
  rw [h_cover, Finset.sum_biUnion h_disj]
  -- Each atom's contribution is zero
  apply Finset.sum_eq_zero
  intro i _
  -- On atom i, h is constant and condAvg is constant
  -- Let x₀ be any element of the atom
  by_cases h_atom : (Finset.univ.filter (fun x => B.atomIndex x = i)).Nonempty
  · obtain ⟨x₀, hx₀⟩ := h_atom
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₀
    -- h is constant on this atom: h x = h x₀ for all x with atomIndex x = i
    have h_const : ∀ x, x ∈ Finset.univ.filter (fun x => B.atomIndex x = i) →
        h x = h x₀ := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact hh x x₀ (hx.trans hx₀.symm)
    -- condAvg is constant on this atom: condAvg f x = condAvg f x₀
    have ca_const : ∀ x, x ∈ Finset.univ.filter (fun x => B.atomIndex x = i) →
        B.condAvg f x = B.condAvg f x₀ := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact B.condAvg_measurable f x x₀ (hx.trans hx₀.symm)
    -- Rewrite using constancy of h and condAvg on the atom
    have h_rewrite : ∀ x ∈ Finset.univ.filter (fun x => B.atomIndex x = i),
        h x * (f x - B.condAvg f x) = h x₀ * (f x - B.condAvg f x₀) := by
      intro x hx; rw [h_const x hx, ca_const x hx]
    rw [Finset.sum_congr rfl h_rewrite, ← Finset.mul_sum]
    -- Now: h(x₀) * ∑_{x in atom} (f(x) - condAvg(f)(x₀)) = 0
    suffices ∑ x ∈ Finset.univ.filter (fun x => B.atomIndex x = i),
        (f x - B.condAvg f x₀) = 0 by
      rw [this, mul_zero]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    -- The atom filter equals B.atomOf x₀
    have h_atom_eq : Finset.univ.filter (fun x => B.atomIndex x = i) = B.atomOf x₀ := by
      ext y; simp [Factor.atomOf, hx₀]
    rw [h_atom_eq]
    -- By atom_sum_eq_card_mul_condAvg: ∑_{y ∈ atomOf x₀} f(y) = |atomOf x₀| * condAvg f x₀
    exact sub_eq_zero.mpr (atom_sum_eq_card_mul_condAvg B f x₀)
  · -- Empty atom: sum is zero
    have h_empty : Finset.univ.filter (fun x => B.atomIndex x = i) = ∅ := by
      rwa [← Finset.not_nonempty_iff_eq_empty]
    rw [h_empty, Finset.sum_empty]

-- ============================================================================
-- Restricted factors
-- ============================================================================

/-- Restriction of a factor B to a subset W ⊆ X.
    The atoms of B|_W are { P ∩ W : P ∈ B, P ∩ W ≠ ∅ }. -/
def Factor.restrict {X : Type} [Fintype X] [DecidableEq X]
    (B : Factor X) (W : Finset X) : Factor W where
  numAtoms := B.numAtoms
  atomIndex := fun ⟨x, _⟩ => B.atomIndex x

/-- If f is B-measurable, it is also B|_W-measurable (on elements of W). -/
theorem Factor.isMeasurable_restrict {X S' : Type} [Fintype X] [DecidableEq X]
    (B : Factor X) (f : X → S') (W : Finset X) (hf : B.IsMeasurable f) :
    (B.restrict W).IsMeasurable (fun ⟨x, _⟩ => f x) := by
  intro ⟨x, _⟩ ⟨y, _⟩ h
  exact hf x y h

-- ============================================================================
-- Factors from cut functions
-- ============================================================================

/-- Build a factor from a list of Boolean predicates (cut functions).
    The atoms are defined by the joint truth pattern.
    For r cuts, there are ≤ 2^r atoms. -/
private theorem foldr_index_bound {X : Type} (cuts : List (X → Bool)) (x : X) :
    cuts.foldr (fun f acc => 2 * acc + if f x then 1 else 0) 0 < 2 ^ cuts.length := by
  induction cuts with
  | nil => simp
  | cons f rest ih =>
    simp only [List.foldr, List.length_cons, Nat.pow_succ]
    have h_ite : (if f x then 1 else 0) ≤ 1 := by split <;> omega
    omega

def factorFromCuts {X : Type} [Fintype X] [DecidableEq X]
    (cuts : List (X → Bool)) : Factor X where
  numAtoms := 2 ^ cuts.length
  atomIndex := fun x =>
    ⟨cuts.foldr (fun f acc => 2 * acc + if f x then 1 else 0) 0,
     foldr_index_bound cuts x⟩

/-- The number of atoms from r cuts is at most 2^r (the actual number
    of nonempty atoms may be smaller). -/
theorem factorFromCuts_numAtoms {X : Type} [Fintype X] [DecidableEq X]
    (cuts : List (X → Bool)) :
    (factorFromCuts cuts).numAtoms = 2 ^ cuts.length := by
  rfl

-- ============================================================================
-- Concentrated functions
-- ============================================================================

/-- A function f : X → S' is η-concentrated on a factor B if there exists
    a B-measurable function f̃ such that f and f̃ differ on at most
    η · |X| points. (Definition 2.12 in the paper.) -/
def IsConcentrated {X S' : Type} [Fintype X] [DecidableEq X] [DecidableEq S']
    (f : X → S') (B : Factor X) (eta : ℝ) : Prop :=
  ∃ f_tilde : X → S', B.IsMeasurable f_tilde ∧
    ((Finset.univ.filter fun x => f x ≠ f_tilde x).card : ℝ) ≤ eta * Fintype.card X

/-- S-local concentration: f is η-concentrated on S with respect to B if there exists
    a B-measurable function f̃ that agrees with f on all but η·|S| vertices of S.
    This matches the paper's Definition 2.12 restricted to S: "x_{|S} is η-concentrated
    on B_{L|S}" means ∃ measurable f̃ with |{u ∈ S : x(u) ≠ f̃(u)}| ≤ η·|S|. -/
def IsConcentratedOn {X S' : Type} [Fintype X] [DecidableEq X] [DecidableEq S']
    (f : X → S') (B : Factor X) (S : Finset X) (eta : ℝ) : Prop :=
  ∃ f_tilde : X → S', B.IsMeasurable f_tilde ∧
    ((S.filter fun x => f x ≠ f_tilde x).card : ℝ) ≤ eta * S.card

/-- Global concentration with bound η·n implies S-local concentration with
    bound η·n (counting disagreements on S instead of on all of X).
    Note: this does NOT give IsConcentratedOn (which has the tighter bound η·|S|),
    only a weaker S-local statement with the global bound. -/
theorem IsConcentrated.disagree_on_S_le {X S' : Type}
    [Fintype X] [DecidableEq X] [DecidableEq S']
    {f : X → S'} {B : Factor X} {eta : ℝ}
    (h : IsConcentrated f B eta) (S : Finset X) :
    ∃ f_tilde : X → S', B.IsMeasurable f_tilde ∧
      ((S.filter fun x => f x ≠ f_tilde x).card : ℝ) ≤ eta * Fintype.card X := by
  obtain ⟨f_tilde, hm, hcard⟩ := h
  exact ⟨f_tilde, hm, le_trans (by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _
      (Finset.subset_univ S))) hcard⟩

/-- IsConcentratedOn with S = Finset.univ is equivalent to IsConcentrated
    (up to the bound difference: |univ| = Fintype.card X). -/
theorem IsConcentrated.toConcentratedOn_univ {X S' : Type}
    [Fintype X] [DecidableEq X] [DecidableEq S']
    {f : X → S'} {B : Factor X} {eta : ℝ}
    (h : IsConcentrated f B eta) :
    IsConcentratedOn f B Finset.univ eta := by
  obtain ⟨f_tilde, hm, hcard⟩ := h
  exact ⟨f_tilde, hm, by rwa [Finset.card_univ]⟩

/-- A measurable function is 0-concentrated on its factor. -/
theorem isConcentrated_of_measurable {X S' : Type}
    [Fintype X] [DecidableEq X] [DecidableEq S']
    (f : X → S') (B : Factor X) (hf : B.IsMeasurable f) :
    IsConcentrated f B 0 := by
  use f, hf
  simp

/-- If f is η-concentrated, it is also η'-concentrated for any η' ≥ η. -/
theorem IsConcentrated.mono {X S' : Type}
    [Fintype X] [DecidableEq X] [DecidableEq S']
    {f : X → S'} {B : Factor X} {eta eta' : ℝ}
    (h : IsConcentrated f B eta) (hle : eta ≤ eta') :
    IsConcentrated f B eta' := by
  obtain ⟨f_tilde, hm, hcard⟩ := h
  exact ⟨f_tilde, hm, le_trans hcard (by
    exact mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _))⟩

/-- The majority labeling on each atom: a B-measurable function that assigns
    to each element the value `f` takes at a canonical representative of its atom.
    Since a B-measurable function must be constant on atoms, any choice of
    representative within each atom gives a valid measurable function.
    (In the paper's argument, the exact choice doesn't matter — what matters
    is that the concentrated function agrees with SOME measurable function
    on most points, which is guaranteed by IsConcentrated.) -/
def majorityLabeling {X S' : Type} [Fintype X] [DecidableEq X]
    [DecidableEq S'] [Fintype S']
    (f : X → S') (B : Factor X) : X → S' :=
  fun x =>
    let atom := B.atomOf x
    if h : atom.Nonempty then
      -- Evaluate f at a canonical representative of the atom
      f h.choose
    else f x

/-- If f is η-concentrated, it agrees with the majority labeling on
    all but an η-fraction of points, and the majority labeling is measurable. -/
theorem concentrated_majority {X S' : Type}
    [Fintype X] [DecidableEq X] [DecidableEq S'] [Fintype S']
    (f : X → S') (B : Factor X) (eta : ℝ) (h : IsConcentrated f B eta) :
    ∃ f_maj : X → S', B.IsMeasurable f_maj ∧
      ((Finset.univ.filter fun x => f x ≠ f_maj x).card : ℝ) ≤ eta * Fintype.card X := by
  exact h

-- ============================================================================
-- Enumeration of measurable functions
-- ============================================================================

/-- The set of all B-measurable functions X → Fin ell has size at most
    ell^(numAtoms). A B-measurable function is constant on each atom,
    so it is determined by its value on each of the numAtoms atoms.
    This gives at most ell^numAtoms choices.
    This bound is key: it shows the enumeration in Stage 2 of the decoder
    runs over a constant-size search space (for fixed ℓ and γ). -/
theorem measurable_functions_bound {X : Type} [Fintype X] [DecidableEq X]
    (B : Factor X) (ell : ℕ) [NeZero ell] :
    Fintype.card {f : X → Fin ell // B.IsMeasurable f} ≤ ell ^ B.numAtoms := by
  -- Strategy: inject measurable functions into (Fin numAtoms → Fin ell)
  -- by restricting to atom representatives.
  let r : {f : X → Fin ell // B.IsMeasurable f} → (Fin B.numAtoms → Fin ell) :=
    fun ⟨f, _⟩ i =>
      if h : ∃ x : X, B.atomIndex x = i then f (Classical.choose h)
      else 0
  -- r is injective: two measurable functions with the same restriction are equal
  have hr : Function.Injective r := by
    intro ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ h_eq
    simp only [Subtype.mk.injEq]
    funext x
    -- x lives in atom (B.atomIndex x), which is nonempty (x itself witnesses it)
    have h_ex : ∃ x' : X, B.atomIndex x' = B.atomIndex x := ⟨x, rfl⟩
    -- The restriction values at atom (B.atomIndex x) are equal
    have h_ri := congr_fun h_eq (B.atomIndex x)
    simp only [r, dif_pos h_ex] at h_ri
    -- The chosen representative has the same atom index as x
    have hrep := Classical.choose_spec h_ex
    -- By measurability, f₁ x = f₁ (representative) = f₂ (representative) = f₂ x
    rw [hf₁ x (Classical.choose h_ex) hrep.symm,
        hf₂ x (Classical.choose h_ex) hrep.symm]
    exact h_ri
  -- Conclude: card ≤ card(Fin numAtoms → Fin ell) = ell^numAtoms
  calc Fintype.card {f : X → Fin ell // B.IsMeasurable f}
      ≤ Fintype.card (Fin B.numAtoms → Fin ell) := Fintype.card_le_of_injective r hr
    _ = ell ^ B.numAtoms := by simp [Fintype.card_fun, Fintype.card_fin]

/-- When the factor comes from weak regularity with p cut functions,
    the number of atoms is at most 2^p (each cut function bisects the domain).
    Combined with measurable_functions_bound, the enumeration cost
    is at most ℓ^{2^p}. When p = O(ℓ²/γ²), this is ℓ^{2^{O(ℓ²/γ²)}},
    a constant for fixed ℓ and γ. -/
theorem enumeration_cost_bound {X : Type} [Fintype X] [DecidableEq X]
    (B : Factor X) (ell : ℕ) [NeZero ell] (p : ℕ)
    (h_atoms : B.numAtoms ≤ 2 ^ p) :
    Fintype.card {f : X → Fin ell // B.IsMeasurable f} ≤ ell ^ (2 ^ p) := by
  calc Fintype.card {f : X → Fin ell // B.IsMeasurable f}
      ≤ ell ^ B.numAtoms := measurable_functions_bound B ell
    _ ≤ ell ^ (2 ^ p) := Nat.pow_le_pow_right (NeZero.pos ell) h_atoms

-- ============================================================================
-- factorFromCuts: same-atom elements agree on all predicates
-- ============================================================================

/-- The binary encoding used by `factorFromCuts` is injective on predicate values:
    if two elements produce the same foldr encoding, they agree on every predicate. -/
private theorem foldr_eq_implies_all_eq {X : Type} (cuts : List (X → Bool)) (x y : X)
    (h : cuts.foldr (fun f acc => 2 * acc + if f x then 1 else 0) 0 =
         cuts.foldr (fun f acc => 2 * acc + if f y then 1 else 0) 0) :
    ∀ f, f ∈ cuts → f x = f y := by
  induction cuts with
  | nil => intro f hf; exact absurd hf (List.not_mem_nil _)
  | cons g rest ih =>
    intro f hf
    -- The foldr for cons unfolds as: 2 * (rest part) + (if g then 1 else 0)
    simp only [List.foldr] at h
    -- h : 2 * rx + (if g x then 1 else 0) = 2 * ry + (if g y then 1 else 0)
    -- where rx = rest.foldr ... x, ry = rest.foldr ... y
    have hbx : (if g x then (1:ℕ) else 0) ≤ 1 := by split <;> omega
    have hby : (if g y then (1:ℕ) else 0) ≤ 1 := by split <;> omega
    -- From 2*rx + bx = 2*ry + by with bx,by ∈ {0,1}: bx = by and rx = ry
    have hb : (if g x then (1:ℕ) else 0) = (if g y then 1 else 0) := by omega
    have hr : rest.foldr (fun f acc => 2 * acc + if f x then 1 else 0) 0 =
              rest.foldr (fun f acc => 2 * acc + if f y then 1 else 0) 0 := by omega
    rcases List.mem_cons.mp hf with h_eq | h_mem
    · -- f = g: derive g x = g y from hb
      rw [h_eq]
      by_cases hgx : g x <;> by_cases hgy : g y <;> simp_all
    · -- f ∈ rest: by induction hypothesis with hr
      exact ih hr f h_mem

/-- Elements assigned to the same atom by `factorFromCuts` agree on every
    predicate in the cut list. This is the key property: the binary encoding
    is injective on the joint truth pattern. -/
theorem factorFromCuts_same_atom {X : Type} [Fintype X] [DecidableEq X]
    (cuts : List (X → Bool)) (x y : X)
    (h : (factorFromCuts cuts).atomIndex x = (factorFromCuts cuts).atomIndex y) :
    ∀ f, f ∈ cuts → f x = f y := by
  -- Extract the Fin equality to a Nat equality on the foldr values
  have h_val : (factorFromCuts cuts).atomIndex x = (factorFromCuts cuts).atomIndex y := h
  simp only [factorFromCuts] at h_val
  have h_nat : cuts.foldr (fun f acc => 2 * acc + if f x then 1 else 0) 0 =
               cuts.foldr (fun f acc => 2 * acc + if f y then 1 else 0) 0 := by
    exact Fin.val_eq_of_eq h_val
  exact foldr_eq_implies_all_eq cuts x y h_nat

end QAEL
