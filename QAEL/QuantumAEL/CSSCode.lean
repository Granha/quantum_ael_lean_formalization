import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Equiv.Fin

/-!
# Vector-Space CSS Codes and Coset Lists

Definitions of CSS codes, coset lists, and the coset-output model
used throughout the qAEL decoder.

## Main definitions
- `CSSCode`: A CSS code (C_X, C_Z) with C_Z⊥ ⊆ C_X
- `CSSCode.xCosetSpace`: The quotient C_X / C_Z⊥
- `CSSCode.cosetListX`: The X-coset list L_X(g_X, τ)

## References
- Section 1.1 (Vector-space CSS codes, coset lists, and folding), Definition 1.1 (v52)
-/

open Finset BigOperators Classical

noncomputable section

namespace QAEL

-- ============================================================================
-- CSS codes over F_q
-- ============================================================================

/-- The standard inner product on F_q^N. -/
def stdInnerProd {N q : ℕ} (x y : Fin N → ZMod q) : ZMod q :=
  ∑ i : Fin N, x i * y i

/-- Standard inner product is commutative (ZMod q is commutative). -/
theorem stdInnerProd_comm {N q : ℕ} (x y : Fin N → ZMod q) :
    stdInnerProd x y = stdInnerProd y x := by
  simp only [stdInnerProd]
  exact Finset.sum_congr rfl (fun i _ => mul_comm (x i) (y i))

/-- Standard inner product is additive in the left argument. -/
theorem stdInnerProd_add_left {N q : ℕ} (a b c : Fin N → ZMod q) :
    stdInnerProd (a + b) c = stdInnerProd a c + stdInnerProd b c := by
  simp only [stdInnerProd, Pi.add_apply, add_mul]
  exact Finset.sum_add_distrib

/-- Standard inner product is additive in the right argument. -/
theorem stdInnerProd_add_right {N q : ℕ} (a b c : Fin N → ZMod q) :
    stdInnerProd a (b + c) = stdInnerProd a b + stdInnerProd a c := by
  simp only [stdInnerProd, Pi.add_apply, mul_add]
  exact Finset.sum_add_distrib

/-- Standard inner product is subtractive in the left argument. -/
theorem stdInnerProd_sub_left {N q : ℕ} (a b c : Fin N → ZMod q) :
    stdInnerProd (a - b) c = stdInnerProd a c - stdInnerProd b c := by
  simp only [stdInnerProd, Pi.sub_apply, sub_mul]
  exact Finset.sum_sub_distrib

/-- Standard inner product is subtractive in the right argument. -/
theorem stdInnerProd_sub_right {N q : ℕ} (a b c : Fin N → ZMod q) :
    stdInnerProd a (b - c) = stdInnerProd a b - stdInnerProd a c := by
  simp only [stdInnerProd, Pi.sub_apply, mul_sub]
  exact Finset.sum_sub_distrib

/-- Standard inner product with zero on the left is zero. -/
theorem stdInnerProd_zero_left {N q : ℕ} (c : Fin N → ZMod q) :
    stdInnerProd 0 c = 0 := by
  simp [stdInnerProd]

/-- Standard inner product with zero on the right is zero. -/
theorem stdInnerProd_zero_right {N q : ℕ} (c : Fin N → ZMod q) :
    stdInnerProd c 0 = 0 := by
  simp [stdInnerProd]

/-- Scalar multiplication on the left distributes through the standard inner product. -/
theorem stdInnerProd_smul_left {N q : ℕ} (r : ZMod q) (x y : Fin N → ZMod q) :
    stdInnerProd (r • x) y = r * stdInnerProd x y := by
  simp only [stdInnerProd, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact (Finset.mul_sum _ _ _).symm

/-- Scalar multiplication on the right distributes through the standard inner product. -/
theorem stdInnerProd_smul_right {N q : ℕ} (r : ZMod q) (x y : Fin N → ZMod q) :
    stdInnerProd x (r • y) = r * stdInnerProd x y := by
  rw [stdInnerProd_comm, stdInnerProd_smul_left, stdInnerProd_comm]

/-- A finite sum on the left distributes through the standard inner product. -/
theorem stdInnerProd_finset_sum_left {N q : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → (Fin N → ZMod q)) (y : Fin N → ZMod q) :
    stdInnerProd (∑ i ∈ s, f i) y = ∑ i ∈ s, stdInnerProd (f i) y := by
  induction s using Finset.induction_on with
  | empty => simp [stdInnerProd_zero_left]
  | insert ha ih =>
    rw [Finset.sum_insert ha, stdInnerProd_add_left, ih, Finset.sum_insert ha]

/-- A finite sum on the right distributes through the standard inner product. -/
theorem stdInnerProd_finset_sum_right {N q : ℕ} {ι : Type*}
    (s : Finset ι) (x : Fin N → ZMod q) (f : ι → (Fin N → ZMod q)) :
    stdInnerProd x (∑ i ∈ s, f i) = ∑ i ∈ s, stdInnerProd x (f i) := by
  rw [stdInnerProd_comm, stdInnerProd_finset_sum_left]
  congr 1; ext i; exact stdInnerProd_comm _ _

/-- The orthogonal complement of a subspace w.r.t. the standard inner product. -/
def stdOrthPerp {N q : ℕ} (C : Submodule (ZMod q) (Fin N → ZMod q)) :
    Submodule (ZMod q) (Fin N → ZMod q) where
  carrier := { x | ∀ c ∈ C, stdInnerProd x c = 0 }
  add_mem' := by
    intro a b ha hb c hc
    simp only [Set.mem_setOf_eq, stdInnerProd, Pi.add_apply] at *
    rw [Finset.sum_congr rfl (fun i _ => show (a i + b i) * c i = a i * c i + b i * c i from add_mul _ _ _)]
    rw [Finset.sum_add_distrib]
    rw [ha c hc, hb c hc, add_zero]
  zero_mem' := by
    intro c _
    simp [stdInnerProd]
  smul_mem' := by
    intro r x hx c hc
    simp only [Set.mem_setOf_eq, stdInnerProd, Pi.smul_apply, smul_eq_mul] at *
    rw [Finset.sum_congr rfl (fun i _ => show r * x i * c i = r * (x i * c i) from mul_assoc _ _ _)]
    rw [← Finset.mul_sum, hx c hc, mul_zero]

/-- The orthogonal complement is antitone: if C₁ ≤ C₂ then C₂⊥ ≤ C₁⊥. -/
theorem stdOrthPerp_antitone {N q : ℕ}
    {C₁ C₂ : Submodule (ZMod q) (Fin N → ZMod q)} (h : C₁ ≤ C₂) :
    stdOrthPerp C₂ ≤ stdOrthPerp C₁ := by
  intro x hx c hc
  exact hx c (h hc)

/-- Everything is orthogonal to the zero subspace. -/
theorem stdOrthPerp_bot {N q : ℕ} :
    stdOrthPerp (⊥ : Submodule (ZMod q) (Fin N → ZMod q)) = ⊤ := by
  ext x
  simp only [stdOrthPerp, Submodule.mem_mk, Set.mem_setOf_eq,
    Submodule.mem_top, iff_true]
  intro c hc
  rw [Submodule.mem_bot] at hc
  rw [hc]
  exact stdInnerProd_zero_right x

/-- The zero subspace is orthogonal to everything. -/
theorem stdOrthPerp_top_eq {N q : ℕ} [NeZero q] :
    stdOrthPerp (⊤ : Submodule (ZMod q) (Fin N → ZMod q)) = ⊥ := by
  ext x
  simp only [stdOrthPerp, Submodule.mem_mk, Set.mem_setOf_eq, Submodule.mem_bot]
  constructor
  · intro hx
    ext i
    -- Consider the standard basis vector e_i
    have : stdInnerProd x (fun j => if j = i then 1 else 0) = 0 :=
      hx _ Submodule.mem_top
    simp only [stdInnerProd, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
    exact this
  · intro hx c _
    rw [hx]
    exact stdInnerProd_zero_left c

/-- **Double-perp containment**: C ≤ (C⊥)⊥.
    Every element of C is orthogonal to everything in C⊥. -/
theorem stdOrthPerp_double_le {N q : ℕ}
    (C : Submodule (ZMod q) (Fin N → ZMod q)) :
    C ≤ stdOrthPerp (stdOrthPerp C) := by
  intro x hx y hy
  rw [stdInnerProd_comm]
  exact hy x hx

/-- **Commutativity of inner product in orthogonality**: x ∈ C⊥ iff
    every c ∈ C has ⟨c, x⟩ = 0. -/
theorem mem_stdOrthPerp_comm {N q : ℕ}
    (C : Submodule (ZMod q) (Fin N → ZMod q))
    (x : Fin N → ZMod q) :
    x ∈ stdOrthPerp C ↔ ∀ c ∈ C, stdInnerProd c x = 0 := by
  constructor
  · intro hx c hc
    rw [stdInnerProd_comm]
    exact hx c hc
  · intro hx c hc
    rw [stdInnerProd_comm]
    exact hx c hc

/-- A CSS code on N qudits over F_q.
    Specified by two F_q-linear subspaces C_X, C_Z ⊆ F_q^N
    satisfying C_Z⊥ ⊆ C_X (CSS orthogonality). -/
structure CSSCode (q : ℕ) (N : ℕ) where
  /-- The X-type code space C_X ⊆ F_q^N -/
  C_X : Submodule (ZMod q) (Fin N → ZMod q)
  /-- The Z-type code space C_Z ⊆ F_q^N -/
  C_Z : Submodule (ZMod q) (Fin N → ZMod q)
  /-- CSS orthogonality: C_Z⊥ ⊆ C_X -/
  css_orth_XZ : stdOrthPerp C_Z ≤ C_X
  /-- Equivalent condition: C_X⊥ ⊆ C_Z -/
  css_orth_ZX : stdOrthPerp C_X ≤ C_Z

/-- The **trivial CSS code**: C_X = C_Z = F_q^N (the whole space).
    This encodes zero logical qudits. -/
def CSSCode.trivial (q N : ℕ) [NeZero q] : CSSCode q N where
  C_X := ⊤
  C_Z := ⊤
  css_orth_XZ := fun _ _ => Submodule.mem_top
  css_orth_ZX := fun _ _ => Submodule.mem_top

/-- **CSS dual**: swapping C_X and C_Z yields a valid CSS code.
    This reflects the X/Z symmetry of the stabilizer formalism. -/
def CSSCode.dual {q N : ℕ} (C : CSSCode q N) : CSSCode q N where
  C_X := C.C_Z
  C_Z := C.C_X
  css_orth_XZ := C.css_orth_ZX
  css_orth_ZX := C.css_orth_XZ

/-- Dualizing twice returns the original code. -/
@[simp]
theorem CSSCode.dual_dual {q N : ℕ} (C : CSSCode q N) : C.dual.dual = C := by
  cases C; rfl

/-- The X-code of the dual is the Z-code of the original. -/
@[simp]
theorem CSSCode.dual_C_X {q N : ℕ} (C : CSSCode q N) : C.dual.C_X = C.C_Z := rfl

/-- The Z-code of the dual is the X-code of the original. -/
@[simp]
theorem CSSCode.dual_C_Z {q N : ℕ} (C : CSSCode q N) : C.dual.C_Z = C.C_X := rfl

/-- The trivial code is self-dual. -/
@[simp]
theorem CSSCode.trivial_dual (q N : ℕ) [NeZero q] :
    (CSSCode.trivial q N).dual = CSSCode.trivial q N := rfl

/-- The X-logical quotient: C_X / C_Z⊥. -/
def CSSCode.xCosetSpace {q N : ℕ} (C : CSSCode q N) :=
  C.C_X ⧸ (stdOrthPerp C.C_Z).comap C.C_X.subtype

/-- The Z-logical quotient: C_Z / C_X⊥. -/
def CSSCode.zCosetSpace {q N : ℕ} (C : CSSCode q N) :=
  C.C_Z ⧸ (stdOrthPerp C.C_X).comap C.C_Z.subtype

/-- The dimension of the X-coset space equals k (the number of logical qudits). -/
def CSSCode.logicalDim {q N : ℕ} (C : CSSCode q N) : ℕ :=
  -- dim(C_X) - dim(C_Z⊥ ∩ C_X) = dim(C_X / C_Z⊥)
  Module.finrank (ZMod q) C.C_X - Module.finrank (ZMod q) ((stdOrthPerp C.C_Z).comap C.C_X.subtype)

/-- The **rate** of a CSS code: R = k / N where k = logicalDim.
    This is the fraction of logical qudits to physical qudits. -/
noncomputable def CSSCode.rate {q N : ℕ} (C : CSSCode q N) : ℝ :=
  (C.logicalDim : ℝ) / (N : ℝ)

/-- Rate is non-negative. -/
theorem CSSCode.rate_nonneg {q N : ℕ} (C : CSSCode q N) : C.rate ≥ 0 := by
  unfold rate
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Rate of a code on 0 qudits is 0. -/
theorem CSSCode.rate_zero_length {q : ℕ} (C : CSSCode q 0) : C.rate = 0 := by
  unfold rate; simp [Nat.cast_zero, div_zero]


/-- C_X ≤ (C_X⊥)⊥ (automatic from double-perp). -/
theorem CSSCode.C_X_le_double_perp {q N : ℕ} (C : CSSCode q N) :
    C.C_X ≤ stdOrthPerp (stdOrthPerp C.C_X) :=
  stdOrthPerp_double_le C.C_X

/-- C_Z ≤ (C_Z⊥)⊥ (automatic from double-perp). -/
theorem CSSCode.C_Z_le_double_perp {q N : ℕ} (C : CSSCode q N) :
    C.C_Z ≤ stdOrthPerp (stdOrthPerp C.C_Z) :=
  stdOrthPerp_double_le C.C_Z

/-- For a CSS code, C_Z⊥ ⊆ C_X (exposing the CSS axiom). -/
theorem CSSCode.perp_chain {q N : ℕ} (C : CSSCode q N) :
    stdOrthPerp C.C_Z ≤ C.C_X :=
  C.css_orth_XZ

-- ============================================================================
-- Direct sum of CSS codes
-- ============================================================================

/-- The left projection from F_q^{N₁+N₂} to F_q^{N₁}. -/
def CSSCode.projLeft (q N₁ N₂ : ℕ) : (Fin (N₁ + N₂) → ZMod q) →ₗ[ZMod q] (Fin N₁ → ZMod q) where
  toFun := fun v i => v (Fin.castAdd N₂ i)
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

/-- The right projection from F_q^{N₁+N₂} to F_q^{N₂}. -/
def CSSCode.projRight (q N₁ N₂ : ℕ) : (Fin (N₁ + N₂) → ZMod q) →ₗ[ZMod q] (Fin N₂ → ZMod q) where
  toFun := fun v i => v (Fin.natAdd N₁ i)
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

/-- **Direct sum of CSS codes**: Given CSS codes C₁ on N₁ qudits and C₂ on N₂ qudits,
    their direct sum C₁ ⊕ C₂ is a CSS code on N₁ + N₂ qudits with:
    - C_X = {v | projL(v) ∈ C₁.C_X ∧ projR(v) ∈ C₂.C_X}
    - C_Z = {v | projL(v) ∈ C₁.C_Z ∧ projR(v) ∈ C₂.C_Z}

    CSS orthogonality follows from the blockwise inner product decomposition:
    ⟨v, w⟩ = ⟨projL(v), projL(w)⟩ + ⟨projR(v), projR(w)⟩. -/
def CSSCode.directSum {q N₁ N₂ : ℕ} (C₁ : CSSCode q N₁) (C₂ : CSSCode q N₂) :
    CSSCode q (N₁ + N₂) where
  C_X := Submodule.comap (projLeft q N₁ N₂) C₁.C_X ⊓ Submodule.comap (projRight q N₁ N₂) C₂.C_X
  C_Z := Submodule.comap (projLeft q N₁ N₂) C₁.C_Z ⊓ Submodule.comap (projRight q N₁ N₂) C₂.C_Z
  css_orth_XZ := by
    intro v hv
    rw [Submodule.mem_inf, Submodule.mem_comap, Submodule.mem_comap]
    constructor
    · apply C₁.css_orth_XZ; intro c hc
      have hw : Fin.append c (0 : Fin N₂ → ZMod q) ∈
          Submodule.comap (projLeft q N₁ N₂) C₁.C_Z ⊓
          Submodule.comap (projRight q N₁ N₂) C₂.C_Z := by
        rw [Submodule.mem_inf, Submodule.mem_comap, Submodule.mem_comap]
        constructor
        · show (fun i => Fin.append c 0 (Fin.castAdd N₂ i)) ∈ C₁.C_Z
          have : (fun i => Fin.append c 0 (Fin.castAdd N₂ i)) = c := by
            ext i; exact Fin.append_left c 0 i
          rw [this]; exact hc
        · show (fun i => Fin.append c 0 (Fin.natAdd N₁ i)) ∈ C₂.C_Z
          have : (fun i => Fin.append c 0 (Fin.natAdd N₁ i)) = (0 : Fin N₂ → ZMod q) := by
            ext i; exact Fin.append_right c 0 i
          rw [this]; exact C₂.C_Z.zero_mem
      have h0 := hv _ hw
      simp only [stdInnerProd] at h0 ⊢
      rw [← Equiv.sum_comp finSumFinEquiv (fun i => v i * Fin.append c 0 i)] at h0
      simp only [Fintype.sum_sum_type, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right] at h0
      have : ∀ i : Fin N₂, v (Fin.natAdd N₁ i) * Fin.append c (0 : Fin N₂ → ZMod q) (Fin.natAdd N₁ i) = 0 := by
        intro i; rw [Fin.append_right]; simp
      simp only [Finset.sum_eq_zero (fun i _ => this i), add_zero] at h0
      convert h0 using 1
      apply Finset.sum_congr rfl; intro i _
      congr 1; exact (Fin.append_left c 0 i).symm
    · apply C₂.css_orth_XZ; intro c hc
      have hw : Fin.append (0 : Fin N₁ → ZMod q) c ∈
          Submodule.comap (projLeft q N₁ N₂) C₁.C_Z ⊓
          Submodule.comap (projRight q N₁ N₂) C₂.C_Z := by
        rw [Submodule.mem_inf, Submodule.mem_comap, Submodule.mem_comap]
        constructor
        · show (fun i => Fin.append (0 : Fin N₁ → ZMod q) c (Fin.castAdd N₂ i)) ∈ C₁.C_Z
          have : (fun i => Fin.append (0 : Fin N₁ → ZMod q) c (Fin.castAdd N₂ i)) = (0 : Fin N₁ → ZMod q) := by
            ext i; exact Fin.append_left (0 : Fin N₁ → ZMod q) c i
          rw [this]; exact C₁.C_Z.zero_mem
        · show (fun i => Fin.append (0 : Fin N₁ → ZMod q) c (Fin.natAdd N₁ i)) ∈ C₂.C_Z
          have : (fun i => Fin.append (0 : Fin N₁ → ZMod q) c (Fin.natAdd N₁ i)) = c := by
            ext i; exact Fin.append_right (0 : Fin N₁ → ZMod q) c i
          rw [this]; exact hc
      have h0 := hv _ hw
      simp only [stdInnerProd] at h0 ⊢
      rw [← Equiv.sum_comp finSumFinEquiv (fun i => v i * Fin.append (0 : Fin N₁ → ZMod q) c i)] at h0
      simp only [Fintype.sum_sum_type, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right] at h0
      have : ∀ i : Fin N₁, v (Fin.castAdd N₂ i) * Fin.append (0 : Fin N₁ → ZMod q) c (Fin.castAdd N₂ i) = 0 := by
        intro i; rw [Fin.append_left]; simp
      simp only [Finset.sum_eq_zero (fun i _ => this i), zero_add] at h0
      convert h0 using 1
      apply Finset.sum_congr rfl; intro i _
      congr 1; exact (Fin.append_right (0 : Fin N₁ → ZMod q) c i).symm
  css_orth_ZX := by
    intro v hv
    rw [Submodule.mem_inf, Submodule.mem_comap, Submodule.mem_comap]
    constructor
    · apply C₁.css_orth_ZX; intro c hc
      have hw : Fin.append c (0 : Fin N₂ → ZMod q) ∈
          Submodule.comap (projLeft q N₁ N₂) C₁.C_X ⊓
          Submodule.comap (projRight q N₁ N₂) C₂.C_X := by
        rw [Submodule.mem_inf, Submodule.mem_comap, Submodule.mem_comap]
        constructor
        · show (fun i => Fin.append c (0 : Fin N₂ → ZMod q) (Fin.castAdd N₂ i)) ∈ C₁.C_X
          have : (fun i => Fin.append c (0 : Fin N₂ → ZMod q) (Fin.castAdd N₂ i)) = c := by
            ext i; exact Fin.append_left c (0 : Fin N₂ → ZMod q) i
          rw [this]; exact hc
        · show (fun i => Fin.append c (0 : Fin N₂ → ZMod q) (Fin.natAdd N₁ i)) ∈ C₂.C_X
          have : (fun i => Fin.append c (0 : Fin N₂ → ZMod q) (Fin.natAdd N₁ i)) = (0 : Fin N₂ → ZMod q) := by
            ext i; exact Fin.append_right c (0 : Fin N₂ → ZMod q) i
          rw [this]; exact C₂.C_X.zero_mem
      have h0 := hv _ hw
      simp only [stdInnerProd] at h0 ⊢
      rw [← Equiv.sum_comp finSumFinEquiv (fun i => v i * Fin.append c (0 : Fin N₂ → ZMod q) i)] at h0
      simp only [Fintype.sum_sum_type, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right] at h0
      have : ∀ i : Fin N₂, v (Fin.natAdd N₁ i) * Fin.append c (0 : Fin N₂ → ZMod q) (Fin.natAdd N₁ i) = 0 := by
        intro i; rw [Fin.append_right]; simp
      simp only [Finset.sum_eq_zero (fun i _ => this i), add_zero] at h0
      convert h0 using 1
      apply Finset.sum_congr rfl; intro i _
      congr 1; exact (Fin.append_left c (0 : Fin N₂ → ZMod q) i).symm
    · apply C₂.css_orth_ZX; intro c hc
      have hw : Fin.append (0 : Fin N₁ → ZMod q) c ∈
          Submodule.comap (projLeft q N₁ N₂) C₁.C_X ⊓
          Submodule.comap (projRight q N₁ N₂) C₂.C_X := by
        rw [Submodule.mem_inf, Submodule.mem_comap, Submodule.mem_comap]
        constructor
        · show (fun i => Fin.append (0 : Fin N₁ → ZMod q) c (Fin.castAdd N₂ i)) ∈ C₁.C_X
          have : (fun i => Fin.append (0 : Fin N₁ → ZMod q) c (Fin.castAdd N₂ i)) = (0 : Fin N₁ → ZMod q) := by
            ext i; exact Fin.append_left (0 : Fin N₁ → ZMod q) c i
          rw [this]; exact C₁.C_X.zero_mem
        · show (fun i => Fin.append (0 : Fin N₁ → ZMod q) c (Fin.natAdd N₁ i)) ∈ C₂.C_X
          have : (fun i => Fin.append (0 : Fin N₁ → ZMod q) c (Fin.natAdd N₁ i)) = c := by
            ext i; exact Fin.append_right (0 : Fin N₁ → ZMod q) c i
          rw [this]; exact hc
      have h0 := hv _ hw
      simp only [stdInnerProd] at h0 ⊢
      rw [← Equiv.sum_comp finSumFinEquiv (fun i => v i * Fin.append (0 : Fin N₁ → ZMod q) c i)] at h0
      simp only [Fintype.sum_sum_type, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right] at h0
      have : ∀ i : Fin N₁, v (Fin.castAdd N₂ i) * Fin.append (0 : Fin N₁ → ZMod q) c (Fin.castAdd N₂ i) = 0 := by
        intro i; rw [Fin.append_left]; simp
      simp only [Finset.sum_eq_zero (fun i _ => this i), zero_add] at h0
      convert h0 using 1
      apply Finset.sum_congr rfl; intro i _
      congr 1; exact (Fin.append_right (0 : Fin N₁ → ZMod q) c i).symm

/-- The X-code of a direct sum is the intersection of pullbacks. -/
@[simp]
theorem CSSCode.directSum_C_X {q N₁ N₂ : ℕ} (C₁ : CSSCode q N₁) (C₂ : CSSCode q N₂) :
    (C₁.directSum C₂).C_X =
      Submodule.comap (projLeft q N₁ N₂) C₁.C_X ⊓
      Submodule.comap (projRight q N₁ N₂) C₂.C_X := rfl

/-- The Z-code of a direct sum is the intersection of pullbacks. -/
@[simp]
theorem CSSCode.directSum_C_Z {q N₁ N₂ : ℕ} (C₁ : CSSCode q N₁) (C₂ : CSSCode q N₂) :
    (C₁.directSum C₂).C_Z =
      Submodule.comap (projLeft q N₁ N₂) C₁.C_Z ⊓
      Submodule.comap (projRight q N₁ N₂) C₂.C_Z := rfl

/-- Direct sum is compatible with duality: (C₁ ⊕ C₂).dual = C₁.dual ⊕ C₂.dual. -/
theorem CSSCode.directSum_dual {q N₁ N₂ : ℕ} (C₁ : CSSCode q N₁) (C₂ : CSSCode q N₂) :
    (C₁.directSum C₂).dual = C₁.dual.directSum C₂.dual := by
  rcases C₁ with ⟨_, _, _, _⟩; rcases C₂ with ⟨_, _, _, _⟩; rfl

/-- A vector is in the X-code of C₁ ⊕ C₂ iff its left projection is in C₁.C_X and
    its right projection is in C₂.C_X. -/
theorem CSSCode.mem_directSum_C_X {q N₁ N₂ : ℕ} (C₁ : CSSCode q N₁) (C₂ : CSSCode q N₂)
    (v : Fin (N₁ + N₂) → ZMod q) :
    v ∈ (C₁.directSum C₂).C_X ↔
      (projLeft q N₁ N₂) v ∈ C₁.C_X ∧ (projRight q N₁ N₂) v ∈ C₂.C_X := by
  simp [directSum_C_X, Submodule.mem_inf, Submodule.mem_comap]

/-- A vector is in the Z-code of C₁ ⊕ C₂ iff its left projection is in C₁.C_Z and
    its right projection is in C₂.C_Z. -/
theorem CSSCode.mem_directSum_C_Z {q N₁ N₂ : ℕ} (C₁ : CSSCode q N₁) (C₂ : CSSCode q N₂)
    (v : Fin (N₁ + N₂) → ZMod q) :
    v ∈ (C₁.directSum C₂).C_Z ↔
      (projLeft q N₁ N₂) v ∈ C₁.C_Z ∧ (projRight q N₁ N₂) v ∈ C₂.C_Z := by
  simp [directSum_C_Z, Submodule.mem_inf, Submodule.mem_comap]

/-- Appending a vector from C₁.C_X with a vector from C₂.C_X gives
    a vector in (C₁ ⊕ C₂).C_X. -/
theorem CSSCode.append_mem_directSum_C_X {q N₁ N₂ : ℕ}
    (C₁ : CSSCode q N₁) (C₂ : CSSCode q N₂)
    {v₁ : Fin N₁ → ZMod q} {v₂ : Fin N₂ → ZMod q}
    (h₁ : v₁ ∈ C₁.C_X) (h₂ : v₂ ∈ C₂.C_X) :
    Fin.append v₁ v₂ ∈ (C₁.directSum C₂).C_X := by
  rw [mem_directSum_C_X]
  constructor
  · show (fun i => Fin.append v₁ v₂ (Fin.castAdd N₂ i)) ∈ C₁.C_X
    have : (fun i => Fin.append v₁ v₂ (Fin.castAdd N₂ i)) = v₁ := by
      ext i; exact Fin.append_left v₁ v₂ i
    rw [this]; exact h₁
  · show (fun i => Fin.append v₁ v₂ (Fin.natAdd N₁ i)) ∈ C₂.C_X
    have : (fun i => Fin.append v₁ v₂ (Fin.natAdd N₁ i)) = v₂ := by
      ext i; exact Fin.append_right v₁ v₂ i
    rw [this]; exact h₂

/-- Appending a vector from C₁.C_Z with a vector from C₂.C_Z gives
    a vector in (C₁ ⊕ C₂).C_Z. -/
theorem CSSCode.append_mem_directSum_C_Z {q N₁ N₂ : ℕ}
    (C₁ : CSSCode q N₁) (C₂ : CSSCode q N₂)
    {v₁ : Fin N₁ → ZMod q} {v₂ : Fin N₂ → ZMod q}
    (h₁ : v₁ ∈ C₁.C_Z) (h₂ : v₂ ∈ C₂.C_Z) :
    Fin.append v₁ v₂ ∈ (C₁.directSum C₂).C_Z := by
  rw [mem_directSum_C_Z]
  constructor
  · show (fun i => Fin.append v₁ v₂ (Fin.castAdd N₂ i)) ∈ C₁.C_Z
    have : (fun i => Fin.append v₁ v₂ (Fin.castAdd N₂ i)) = v₁ := by
      ext i; exact Fin.append_left v₁ v₂ i
    rw [this]; exact h₁
  · show (fun i => Fin.append v₁ v₂ (Fin.natAdd N₁ i)) ∈ C₂.C_Z
    have : (fun i => Fin.append v₁ v₂ (Fin.natAdd N₁ i)) = v₂ := by
      ext i; exact Fin.append_right v₁ v₂ i
    rw [this]; exact h₂

/-- Direct sum rate in terms of component logical dimensions. -/
theorem CSSCode.directSum_rate {q N₁ N₂ : ℕ} (C₁ : CSSCode q N₁) (C₂ : CSSCode q N₂) :
    (C₁.directSum C₂).rate =
      ((C₁.directSum C₂).logicalDim : ℝ) / (↑N₁ + ↑N₂) := by
  unfold rate
  congr 1
  push_cast
  ring

-- ============================================================================
-- Stabilizer decomposition for direct sums
-- ============================================================================

/-- **Stabilizer of a direct sum**: C_Z⊥ of C₁ ⊕ C₂ equals the direct sum of
    individual stabilizers. That is, v ∈ stdOrthPerp (C₁⊕C₂).C_Z iff
    projL(v) ∈ stdOrthPerp C₁.C_Z and projR(v) ∈ stdOrthPerp C₂.C_Z.

    This follows from the inner product decomposition and the definition of
    the direct sum C_Z. -/
theorem CSSCode.stdOrthPerp_directSum_C_Z {q N₁ N₂ : ℕ}
    (C₁ : CSSCode q N₁) (C₂ : CSSCode q N₂) :
    stdOrthPerp (C₁.directSum C₂).C_Z =
      Submodule.comap (projLeft q N₁ N₂) (stdOrthPerp C₁.C_Z) ⊓
      Submodule.comap (projRight q N₁ N₂) (stdOrthPerp C₂.C_Z) := by
  ext v
  simp only [stdOrthPerp, Submodule.mem_mk, Set.mem_setOf_eq,
    Submodule.mem_inf, Submodule.mem_comap]
  constructor
  · intro hv
    constructor
    · intro c hc
      -- Construct test vector (c, 0) ∈ (C₁⊕C₂).C_Z
      have hmem : Fin.append c (0 : Fin N₂ → ZMod q) ∈ (C₁.directSum C₂).C_Z :=
        append_mem_directSum_C_Z C₁ C₂ hc C₂.C_Z.zero_mem
      have := hv _ hmem
      -- stdInnerProd v (c, 0) = stdInnerProd (projL v) c + stdInnerProd (projR v) 0
      -- = stdInnerProd (projL v) c
      rw [show stdInnerProd v (Fin.append c 0) =
          stdInnerProd ((projLeft q N₁ N₂) v) c +
          stdInnerProd ((projRight q N₁ N₂) v) 0 from by
        simp only [stdInnerProd, projLeft, projRight, LinearMap.coe_mk, AddHom.coe_mk]
        rw [← Equiv.sum_comp finSumFinEquiv (fun i => v i * Fin.append c 0 i)]
        simp only [Fintype.sum_sum_type, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
          Fin.append_left, Fin.append_right]] at this
      rwa [stdInnerProd_zero_right, add_zero] at this
    · intro c hc
      -- Construct test vector (0, c) ∈ (C₁⊕C₂).C_Z
      have hmem : Fin.append (0 : Fin N₁ → ZMod q) c ∈ (C₁.directSum C₂).C_Z :=
        append_mem_directSum_C_Z C₁ C₂ C₁.C_Z.zero_mem hc
      have := hv _ hmem
      rw [show stdInnerProd v (Fin.append (0 : Fin N₁ → ZMod q) c) =
          stdInnerProd ((projLeft q N₁ N₂) v) (0 : Fin N₁ → ZMod q) +
          stdInnerProd ((projRight q N₁ N₂) v) c from by
        simp only [stdInnerProd, projLeft, projRight, LinearMap.coe_mk, AddHom.coe_mk]
        rw [← Equiv.sum_comp finSumFinEquiv
          (fun i => v i * Fin.append (0 : Fin N₁ → ZMod q) c i)]
        simp only [Fintype.sum_sum_type, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
          Fin.append_left, Fin.append_right]] at this
      rwa [stdInnerProd_zero_right, zero_add] at this
  · intro ⟨hL, hR⟩ w hw
    rw [directSum_C_Z] at hw
    rw [Submodule.mem_inf, Submodule.mem_comap, Submodule.mem_comap] at hw
    -- Inner product decomposition
    have inner_decomp : stdInnerProd v w =
        stdInnerProd ((projLeft q N₁ N₂) v) ((projLeft q N₁ N₂) w) +
        stdInnerProd ((projRight q N₁ N₂) v) ((projRight q N₁ N₂) w) := by
      simp only [stdInnerProd, projLeft, projRight, LinearMap.coe_mk, AddHom.coe_mk]
      rw [← Equiv.sum_comp finSumFinEquiv (fun i => v i * w i)]
      simp only [Fintype.sum_sum_type, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
    rw [inner_decomp, hL _ hw.1, hR _ hw.2, add_zero]

/-- Stabilizer decomposition for C_X⊥ of a direct sum.
    Follows from the C_Z version by duality. -/
theorem CSSCode.stdOrthPerp_directSum_C_X {q N₁ N₂ : ℕ}
    (C₁ : CSSCode q N₁) (C₂ : CSSCode q N₂) :
    stdOrthPerp (C₁.directSum C₂).C_X =
      Submodule.comap (projLeft q N₁ N₂) (stdOrthPerp C₁.C_X) ⊓
      Submodule.comap (projRight q N₁ N₂) (stdOrthPerp C₂.C_X) := by
  -- (C₁⊕C₂).C_X = (C₁.dual⊕C₂.dual).C_Z definitionally
  change stdOrthPerp (C₁.dual.directSum C₂.dual).C_Z = _
  rw [stdOrthPerp_directSum_C_Z]
  -- C₁.dual.C_Z = C₁.C_X and C₂.dual.C_Z = C₂.C_X definitionally
  rfl

-- ============================================================================
-- Block-Hamming distance
-- ============================================================================

/-- Block-Hamming distance: number of coordinates where two vectors differ. -/
def blockHammingDist {N : ℕ} {q : ℕ} (x y : Fin N → ZMod q) : ℕ :=
  (Finset.univ.filter fun i => x i ≠ y i).card

/-- Block-Hamming distance is symmetric. -/
theorem blockHammingDist_comm {N q : ℕ} (x y : Fin N → ZMod q) :
    blockHammingDist x y = blockHammingDist y x := by
  unfold blockHammingDist
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ne_comm

/-- Block-Hamming distance to self is zero. -/
theorem blockHammingDist_self {N q : ℕ} (x : Fin N → ZMod q) :
    blockHammingDist x x = 0 := by
  simp [blockHammingDist]

/-- Block-Hamming distance satisfies triangle inequality -/
theorem blockHammingDist_triangle {N q : ℕ} (x y z : Fin N → ZMod q) :
    blockHammingDist x z ≤ blockHammingDist x y + blockHammingDist y z := by
  unfold blockHammingDist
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

/-- Minimum block-Hamming distance from g to the coset h + stab,
    where stab is a submodule (stabilizer subspace).
    cosetDistWrt stab g h = min_{c ∈ stab} Δ(g, h + c).
    The minimum exists because stab always contains 0 (so the set is nonempty)
    and F_q^N is finite. -/
def cosetDistWrt {q N : ℕ} [NeZero q]
    (stab : Submodule (ZMod q) (Fin N → ZMod q))
    (g h : Fin N → ZMod q) : ℕ :=
  let translates := Finset.univ.filter (fun c : Fin N → ZMod q => c ∈ stab)
  translates.inf'
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, stab.zero_mem⟩⟩
    (fun c => blockHammingDist g (h + c))

/-- The coset distance is at most the block-Hamming distance
    (take the zero stabilizer shift). -/
theorem cosetDistWrt_le_blockHammingDist {q N : ℕ} [NeZero q]
    (stab : Submodule (ZMod q) (Fin N → ZMod q))
    (g h : Fin N → ZMod q) :
    cosetDistWrt stab g h ≤ blockHammingDist g h := by
  unfold cosetDistWrt
  have h0 : (0 : Fin N → ZMod q) ∈ Finset.univ.filter (fun c => c ∈ stab) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, stab.zero_mem⟩
  calc _ ≤ blockHammingDist g (h + 0) := Finset.inf'_le _ h0
    _ = blockHammingDist g h := by rw [add_zero]

/-- Block-Hamming distance is translation-invariant:
    Δ(x + z, y + z) = Δ(x, y). -/
theorem blockHammingDist_add_right {N q : ℕ} (x y z : Fin N → ZMod q) :
    blockHammingDist (x + z) (y + z) = blockHammingDist x y := by
  unfold blockHammingDist
  congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply]
  constructor
  · intro h; exact fun heq => h (by rw [heq])
  · intro h; exact fun heq => h (add_right_cancel heq)

/-- Block-Hamming distance equals the Hamming weight of the difference:
    Δ(x, y) = wt(x - y). -/
theorem blockHammingDist_eq_weight {N q : ℕ} (x y : Fin N → ZMod q) :
    blockHammingDist x y = (Finset.univ.filter fun i => (x - y) i ≠ 0).card := by
  unfold blockHammingDist
  congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.sub_apply, sub_ne_zero]

/-- Block-Hamming distance is at most N (the dimension). -/
theorem blockHammingDist_le_card {N q : ℕ} (x y : Fin N → ZMod q) :
    blockHammingDist x y ≤ N := by
  calc blockHammingDist x y ≤ Finset.univ.card := Finset.card_filter_le _ _
    _ = N := by rw [Finset.card_univ, Fintype.card_fin]

/-- Block-Hamming distance is zero iff vectors are equal. -/
theorem blockHammingDist_eq_zero_iff {N q : ℕ} (x y : Fin N → ZMod q) :
    blockHammingDist x y = 0 ↔ x = y := by
  constructor
  · intro h
    ext i
    by_contra hne
    have : 0 < blockHammingDist x y := by
      apply Finset.card_pos.mpr
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
    omega
  · intro h; rw [h]; exact blockHammingDist_self y

/-- Block-Hamming weight: number of nonzero coordinates. -/
def blockHammingWeight {N q : ℕ} (x : Fin N → ZMod q) : ℕ :=
  (Finset.univ.filter fun i => x i ≠ 0).card

/-- Weight equals distance to zero. -/
theorem blockHammingWeight_eq_dist_zero {N q : ℕ} (x : Fin N → ZMod q) :
    blockHammingWeight x = blockHammingDist x 0 := by
  unfold blockHammingWeight blockHammingDist
  congr 1

/-- Weight of zero is zero. -/
theorem blockHammingWeight_zero {N q : ℕ} [NeZero q] :
    blockHammingWeight (0 : Fin N → ZMod q) = 0 := by
  simp [blockHammingWeight]

/-- Weight is at most N. -/
theorem blockHammingWeight_le_card {N q : ℕ} (x : Fin N → ZMod q) :
    blockHammingWeight x ≤ N := by
  rw [blockHammingWeight_eq_dist_zero]; exact blockHammingDist_le_card x 0

/-- Weight is zero iff vector is zero. -/
theorem blockHammingWeight_eq_zero_iff {N q : ℕ} [NeZero q] (x : Fin N → ZMod q) :
    blockHammingWeight x = 0 ↔ x = 0 := by
  rw [blockHammingWeight_eq_dist_zero, blockHammingDist_eq_zero_iff]

/-- Weight of negation equals weight of original. -/
theorem blockHammingWeight_neg {N q : ℕ} (x : Fin N → ZMod q) :
    blockHammingWeight (-x) = blockHammingWeight x := by
  unfold blockHammingWeight; congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.neg_apply, neg_ne_zero]

/-- Weight is subadditive: wt(x + y) ≤ wt(x) + wt(y). -/
theorem blockHammingWeight_add_le {N q : ℕ} (x y : Fin N → ZMod q) :
    blockHammingWeight (x + y) ≤ blockHammingWeight x + blockHammingWeight y := by
  unfold blockHammingWeight
  calc (Finset.univ.filter fun i => (x + y) i ≠ 0).card
      ≤ ((Finset.univ.filter fun i => x i ≠ 0) ∪
         (Finset.univ.filter fun i => y i ≠ 0)).card := by
        apply Finset.card_le_card; intro i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Pi.add_apply]
        intro h; by_contra hc; push_neg at hc; exact h (by rw [hc.1, hc.2, add_zero])
    _ ≤ _ := Finset.card_union_le _ _

/-- Minimum block-Hamming distance from g to the C_Z⊥-coset of h.
    cosetDist C g h = min_{c ∈ C_Z⊥} Δ(g, h + c). -/
def cosetDist {q N : ℕ} [NeZero q] (C : CSSCode q N)
    (g h : Fin N → ZMod q) : ℕ :=
  cosetDistWrt (stdOrthPerp C.C_Z) g h

/-- The coset distance to an element of the same coset is 0.
    If h - g ∈ C_Z⊥ (i.e., g and h represent the same coset), then cosetDist = 0. -/
theorem cosetDist_eq_zero_of_coset {q N : ℕ} [NeZero q] (C : CSSCode q N)
    (g h : Fin N → ZMod q) (hgh : h - g ∈ stdOrthPerp C.C_Z) :
    cosetDist C g h = 0 := by
  unfold cosetDist cosetDistWrt
  apply Nat.eq_zero_of_le_zero
  -- Take stabilizer element c = g - h = -(h - g) ∈ C_Z⊥
  have hc_mem : g - h ∈ stdOrthPerp C.C_Z := by
    have : g - h = -(h - g) := by abel
    rw [this]; exact (stdOrthPerp C.C_Z).neg_mem hgh
  have hc_filt : g - h ∈ Finset.univ.filter (fun c => c ∈ stdOrthPerp C.C_Z) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_mem⟩
  -- h + (g - h) = g, so Δ(g, h + (g - h)) = Δ(g, g) = 0
  calc _ ≤ blockHammingDist g (h + (g - h)) := Finset.inf'_le _ hc_filt
    _ = blockHammingDist g g := by congr 1; abel
    _ = 0 := blockHammingDist_self g

/-- The coset distance to self is 0. -/
theorem cosetDist_self {q N : ℕ} [NeZero q] (C : CSSCode q N)
    (g : Fin N → ZMod q) :
    cosetDist C g g = 0 := by
  unfold cosetDist cosetDistWrt
  apply Nat.eq_zero_of_le_zero
  have h0 : (0 : Fin N → ZMod q) ∈ Finset.univ.filter (fun c => c ∈ stdOrthPerp C.C_Z) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (stdOrthPerp C.C_Z).zero_mem⟩
  calc _ ≤ blockHammingDist g (g + 0) := Finset.inf'_le _ h0
    _ = blockHammingDist g g := by rw [add_zero]
    _ = 0 := blockHammingDist_self g

-- ============================================================================
-- Coset lists (Definition 4.1)
-- ============================================================================

/-- The X-coset list L_X(g_X, τ): all C_Z⊥-cosets in C_X within coset distance τN of g_X.
    L_X(g_X, τ) = {c ∈ C_X : min_{s ∈ C_Z⊥} Δ(g_X, c+s) ≤ τN}. -/
def CSSCode.cosetListX {q N : ℕ} [NeZero q] (C : CSSCode q N)
    (g_X : Fin N → ZMod q) (tau : ℝ) : Set (Fin N → ZMod q) :=
  { c | c ∈ C.C_X ∧ (cosetDist C g_X c : ℝ) ≤ tau * ↑N }

/-- The Z-coset list L_Z(g_Z, τ): all C_X⊥-cosets in C_Z within coset distance τN of g_Z.
    L_Z(g_Z, τ) = {c ∈ C_Z : min_{s ∈ C_X⊥} Δ(g_Z, c+s) ≤ τN}. -/
def CSSCode.cosetListZ {q N : ℕ} [NeZero q] (C : CSSCode q N)
    (g_Z : Fin N → ZMod q) (tau : ℝ) : Set (Fin N → ZMod q) :=
  { c | c ∈ C.C_Z ∧ (cosetDistWrt (stdOrthPerp C.C_X) g_Z c : ℝ) ≤ tau * ↑N }

/-- The X-coset list contains all codewords in C_X (monotonicity in τ):
    if τ₁ ≤ τ₂ then L_X(g, τ₁) ⊆ L_X(g, τ₂). -/
theorem CSSCode.cosetListX_mono {q N : ℕ} [NeZero q] (C : CSSCode q N)
    (g_X : Fin N → ZMod q) {τ₁ τ₂ : ℝ} (h : τ₁ ≤ τ₂) :
    C.cosetListX g_X τ₁ ⊆ C.cosetListX g_X τ₂ := by
  intro c ⟨hc_CX, hc_dist⟩
  exact ⟨hc_CX, le_trans hc_dist (by exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg' N))⟩

/-- The Z-coset list is monotone in τ. -/
theorem CSSCode.cosetListZ_mono {q N : ℕ} [NeZero q] (C : CSSCode q N)
    (g_Z : Fin N → ZMod q) {τ₁ τ₂ : ℝ} (h : τ₁ ≤ τ₂) :
    C.cosetListZ g_Z τ₁ ⊆ C.cosetListZ g_Z τ₂ := by
  intro c ⟨hc_CZ, hc_dist⟩
  exact ⟨hc_CZ, le_trans hc_dist (by exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg' N))⟩

/-- Every element of L_X(g, τ) lies in C_X. -/
theorem CSSCode.cosetListX_subset_C_X {q N : ℕ} [NeZero q] (C : CSSCode q N)
    (g_X : Fin N → ZMod q) (tau : ℝ) :
    C.cosetListX g_X tau ⊆ ↑C.C_X := by
  intro c ⟨hc, _⟩; exact hc

/-- Every element of L_Z(g, τ) lies in C_Z. -/
theorem CSSCode.cosetListZ_subset_C_Z {q N : ℕ} [NeZero q] (C : CSSCode q N)
    (g_Z : Fin N → ZMod q) (tau : ℝ) :
    C.cosetListZ g_Z tau ⊆ ↑C.C_Z := by
  intro c ⟨hc, _⟩; exact hc

-- ============================================================================
-- CSS code parameters
-- ============================================================================

/-- A codeword c ∈ C_X is in its own coset list at any nonneg radius. -/
theorem CSSCode.self_mem_cosetListX {q N : ℕ} [NeZero q] (C : CSSCode q N)
    (c : Fin N → ZMod q) (hc : c ∈ C.C_X) {tau : ℝ} (htau : 0 ≤ tau) :
    c ∈ C.cosetListX c tau :=
  ⟨hc, by rw [show (cosetDist C c c : ℝ) = 0 from by
    exact_mod_cast cosetDist_self C c]; exact mul_nonneg htau (Nat.cast_nonneg _)⟩

/-- Block-Hamming distance equals weight of difference:
    Δ(x, y) = wt(x - y). -/
theorem blockHammingDist_eq_blockHammingWeight {N q : ℕ} (x y : Fin N → ZMod q) :
    blockHammingDist x y = blockHammingWeight (x - y) := by
  rw [blockHammingWeight_eq_dist_zero, blockHammingDist_eq_weight]
  unfold blockHammingDist; congr 1

/-- Standard CSS code parameters: [[N, k, δN]]_q. -/
structure CSSParams where
  N : ℕ
  k : ℕ
  delta : ℝ
  q : ℕ

/-- Folded CSS code parameters: [[n, k, δn]]_{q,b}. -/
structure FoldedCSSParams extends CSSParams where
  b : ℕ
  n_folded : ℕ
  fold_consistent : N = n_folded * b

/-- Rate of a CSS code: R = k/N. -/
def CSSParams.rate (p : CSSParams) : ℝ :=
  (p.k : ℝ) / p.N

-- ============================================================================
-- Coset distance: symmetry and triangle inequality
-- ============================================================================

/-- Block-Hamming distance with left-shift equals right-shift:
    Δ(g + c, h) = Δ(g, h + (-c)) = Δ(g, h - c).
    More precisely: Δ(g, h + c) = Δ(g + (-c), h). -/
theorem blockHammingDist_add_left {N q : ℕ} (g h c : Fin N → ZMod q) :
    blockHammingDist (g + c) h = blockHammingDist g (h + (-c)) := by
  rw [blockHammingDist_eq_blockHammingWeight, blockHammingDist_eq_blockHammingWeight]
  congr 1; ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply]; ring

/-- **Coset distance symmetry**: d(g, h) = d(h, g) when the stabilizer is
    closed under negation (which holds for any submodule).

    Proof: cosetDistWrt stab g h = inf_{c ∈ stab} Δ(g, h+c).
    By translation invariance, Δ(g, h+c) = Δ(g-h-c, 0) = Δ(h-h+g, h+c-h) = Δ(h+(-c), g).
    Wait, more directly: Δ(g, h+c) = Δ(g-(h+c), 0) and Δ(h, g+(-c)) = Δ(h-(g-c), 0) = Δ(h-g+c, 0).
    Since wt(x) = wt(-x): Δ(g, h+c) = wt(g-h-c) = wt(-(g-h-c)) = wt(h-g+c) = Δ(h, g+(-c)).
    Since stab is a submodule, c ↦ -c is a bijection on stab.
    So inf_{c ∈ stab} Δ(g, h+c) = inf_{c ∈ stab} Δ(h, g+c). -/
theorem cosetDistWrt_symm {q N : ℕ} [NeZero q]
    (stab : Submodule (ZMod q) (Fin N → ZMod q))
    (g h : Fin N → ZMod q) :
    cosetDistWrt stab g h = cosetDistWrt stab h g := by
  unfold cosetDistWrt
  set S := Finset.univ.filter (fun c : Fin N → ZMod q => c ∈ stab)
  have hne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, stab.zero_mem⟩⟩
  apply le_antisymm
  · -- Show inf Δ(g, h+c) ≤ inf Δ(h, g+c)
    -- For each c: inf Δ(g, h+c') ≤ Δ(g, h+(-c)) = Δ(h, g+c)
    apply Finset.le_inf' hne
    intro c hc
    have hc_mem := (Finset.mem_filter.mp hc).2
    have hnc_in : -c ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Submodule.neg_mem _ hc_mem⟩
    calc S.inf' hne (fun c => blockHammingDist g (h + c))
        ≤ blockHammingDist g (h + (-c)) := Finset.inf'_le _ hnc_in
      _ = blockHammingDist h (g + c) := by
          rw [blockHammingDist_eq_blockHammingWeight, blockHammingDist_eq_blockHammingWeight]
          have : h - (g + c) = -(g - (h + -c)) := by
            ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply]; ring
          rw [this, blockHammingWeight_neg]
  · -- Symmetric direction
    apply Finset.le_inf' hne
    intro c hc
    have hc_mem := (Finset.mem_filter.mp hc).2
    have hnc_in : -c ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Submodule.neg_mem _ hc_mem⟩
    calc S.inf' hne (fun c => blockHammingDist h (g + c))
        ≤ blockHammingDist h (g + (-c)) := Finset.inf'_le _ hnc_in
      _ = blockHammingDist g (h + c) := by
          rw [blockHammingDist_eq_blockHammingWeight, blockHammingDist_eq_blockHammingWeight]
          have : g - (h + c) = -(h - (g + -c)) := by
            ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply]; ring
          rw [this, blockHammingWeight_neg]

/-- **Coset distance symmetry** for CSSCode. -/
theorem cosetDist_symm {q N : ℕ} [NeZero q] (C : CSSCode q N)
    (g h : Fin N → ZMod q) :
    cosetDist C g h = cosetDist C h g :=
  cosetDistWrt_symm (stdOrthPerp C.C_Z) g h

/-- **Coset distance triangle inequality**:
    d(g₁, g₃) ≤ d(g₁, g₂) + d(g₂, g₃).

    Proof: Get minimizers c₁*, c₂* for the (g₁,g₂) and (g₂,g₃) distances.
    Then c₁*+c₂* ∈ stab gives a witness for the (g₁,g₃) distance, and
    the block-Hamming triangle inequality + translation invariance give the bound. -/
theorem cosetDistWrt_triangle {q N : ℕ} [NeZero q]
    (stab : Submodule (ZMod q) (Fin N → ZMod q))
    (g₁ g₂ g₃ : Fin N → ZMod q) :
    cosetDistWrt stab g₁ g₃ ≤ cosetDistWrt stab g₁ g₂ + cosetDistWrt stab g₂ g₃ := by
  unfold cosetDistWrt
  set S := Finset.univ.filter (fun c : Fin N → ZMod q => c ∈ stab) with hS_def
  have hne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, stab.zero_mem⟩⟩
  -- Get minimizers for each distance via Finset.exists_min_image
  obtain ⟨c₁, hc₁, hc₁_min⟩ := Finset.exists_min_image S
    (fun c => blockHammingDist g₁ (g₂ + c)) hne
  obtain ⟨c₂, hc₂, hc₂_min⟩ := Finset.exists_min_image S
    (fun c => blockHammingDist g₂ (g₃ + c)) hne
  -- The inf' equals the value at the minimizer
  have h_eq₁₂ : S.inf' hne (fun c => blockHammingDist g₁ (g₂ + c)) =
      blockHammingDist g₁ (g₂ + c₁) :=
    le_antisymm (Finset.inf'_le _ hc₁) (Finset.le_inf' _ _ (fun b hb => hc₁_min b hb))
  have h_eq₂₃ : S.inf' hne (fun c => blockHammingDist g₂ (g₃ + c)) =
      blockHammingDist g₂ (g₃ + c₂) :=
    le_antisymm (Finset.inf'_le _ hc₂) (Finset.le_inf' _ _ (fun b hb => hc₂_min b hb))
  rw [h_eq₁₂, h_eq₂₃]
  -- c₁ + c₂ ∈ S (since stab is a submodule)
  have hc₁₂ : c₁ + c₂ ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Submodule.add_mem _ (Finset.mem_filter.mp hc₁).2 (Finset.mem_filter.mp hc₂).2⟩
  -- Main inequality chain
  calc S.inf' hne (fun c => blockHammingDist g₁ (g₃ + c))
      ≤ blockHammingDist g₁ (g₃ + (c₁ + c₂)) := Finset.inf'_le _ hc₁₂
    _ ≤ blockHammingDist g₁ (g₂ + c₁) + blockHammingDist (g₂ + c₁) (g₃ + (c₁ + c₂)) :=
        blockHammingDist_triangle g₁ (g₂ + c₁) (g₃ + (c₁ + c₂))
    _ = blockHammingDist g₁ (g₂ + c₁) + blockHammingDist g₂ (g₃ + c₂) := by
        congr 1
        rw [show g₃ + (c₁ + c₂) = (g₃ + c₂) + c₁ from by abel]
        exact blockHammingDist_add_right g₂ (g₃ + c₂) c₁

/-- **Coset distance triangle inequality** for CSSCode. -/
theorem cosetDist_triangle {q N : ℕ} [NeZero q] (C : CSSCode q N)
    (g₁ g₂ g₃ : Fin N → ZMod q) :
    cosetDist C g₁ g₃ ≤ cosetDist C g₁ g₂ + cosetDist C g₂ g₃ :=
  cosetDistWrt_triangle (stdOrthPerp C.C_Z) g₁ g₂ g₃

-- ============================================================================
-- CSS structural theorems
-- ============================================================================

-- The minimum X-distance: d_X = min {wt(x) : x ∈ C_X \ C_Z⊥}.
-- We define this as a natural number using Finset.inf' over the finite type.
-- Convention: returns 0 if C_X ⊆ C_Z⊥ (degenerate case).

/-- Whether C_X has a nontrivial element outside C_Z⊥. -/
def CSSCode.hasNontrivialX {q N : ℕ} (C : CSSCode q N) : Prop :=
  ∃ x ∈ C.C_X, x ∉ stdOrthPerp C.C_Z

/-- The minimum X-distance as a natural number.
    Uses Finset.inf' over witnesses when they exist, 0 otherwise. -/
noncomputable def CSSCode.minDistX {q N : ℕ} [NeZero q] (C : CSSCode q N) : ℕ :=
  let wit := Finset.univ.filter (fun x => x ∈ C.C_X ∧ x ∉ stdOrthPerp C.C_Z)
  if h : wit.Nonempty
  then wit.inf' h (fun x => blockHammingWeight x)
  else 0

/-- The relative minimum X-distance: δ_X = d_X / N. -/
noncomputable def CSSCode.relMinDistX {q N : ℕ} [NeZero q] (C : CSSCode q N) : ℝ :=
  (C.minDistX : ℝ) / ↑N

/-- Coset distance is bounded by block-Hamming distance. -/
theorem cosetDist_le_hamming {q N : ℕ} [NeZero q] (C : CSSCode q N)
    (g h : Fin N → ZMod q) :
    cosetDist C g h ≤ blockHammingDist g h :=
  cosetDistWrt_le_blockHammingDist (stdOrthPerp C.C_Z) g h

/-- Two codewords in the same C_Z⊥-coset have coset distance zero. -/
theorem cosetDist_eq_zero_of_same_coset {q N : ℕ} [NeZero q] (C : CSSCode q N)
    (g h : Fin N → ZMod q) (hgh : g - h ∈ stdOrthPerp C.C_Z) :
    cosetDist C g h = 0 := by
  unfold cosetDist cosetDistWrt
  -- Use the stabilizer element (g - h) ∈ C_Z⊥: h + (g - h) = g, so Δ(g, g) = 0.
  have hmem : (g - h) ∈ Finset.univ.filter (fun c => c ∈ stdOrthPerp C.C_Z) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgh⟩
  have hle := Finset.inf'_le (fun c => blockHammingDist g (h + c)) hmem
  simp only at hle
  have heq : h + (g - h) = g := by abel
  rw [heq, blockHammingDist_self] at hle
  exact Nat.eq_zero_of_le_zero hle

/-- Coset distance reflexivity via the general cosetDistWrt. -/
theorem cosetDistWrt_refl {q N : ℕ} [NeZero q]
    (stab : Submodule (ZMod q) (Fin N → ZMod q))
    (x : Fin N → ZMod q) :
    cosetDistWrt stab x x = 0 := by
  unfold cosetDistWrt
  have h0 : (0 : Fin N → ZMod q) ∈ Finset.univ.filter (fun c => c ∈ stab) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, stab.zero_mem⟩
  have hle := Finset.inf'_le (fun c => blockHammingDist x (x + c)) h0
  simp only at hle
  rw [add_zero, blockHammingDist_self] at hle
  exact Nat.eq_zero_of_le_zero hle

-- ============================================================================
-- Trivial code and degenerate case properties
-- ============================================================================

/-- The trivial code has no nontrivial X-cosets: every element of C_X = ⊤
    is already in C_Z⊥ = ⊤⊥ = ⊥ ⊆ C_X.
    Actually for trivial code, C_Z = ⊤ so C_Z⊥ = ⊥, but C_X = ⊤ ⊇ ⊥.
    However ⊤⊥ = ⊥ (by stdOrthPerp_top_eq), so elements in ⊥ are just {0}.
    Most elements of C_X = ⊤ are NOT in C_Z⊥ = ⊥.
    So trivial code has nontrivial X-cosets when N > 0.
    The stabilizer is trivial: stdOrthPerp ⊤ = ⊥. -/
theorem CSSCode.trivial_stab {q N : ℕ} [NeZero q] :
    stdOrthPerp (CSSCode.trivial q N).C_Z = ⊥ :=
  stdOrthPerp_top_eq

/-- The trivial code on length 0 has no nontrivial X-cosets. -/
theorem CSSCode.trivial_not_hasNontrivialX_zero {q : ℕ} [NeZero q] :
    ¬(CSSCode.trivial q 0).hasNontrivialX := by
  intro ⟨x, _, hx⟩
  apply hx; rw [trivial_stab, Submodule.mem_bot]
  ext i; exact Fin.elim0 i

-- ============================================================================
-- Projection lemmas for direct sum membership
-- ============================================================================

/-- Left projection of a direct sum X-codeword is in C₁.C_X. -/
theorem CSSCode.projLeft_mem_of_directSum_C_X {q N₁ N₂ : ℕ}
    (C₁ : CSSCode q N₁) (C₂ : CSSCode q N₂)
    {v : Fin (N₁ + N₂) → ZMod q} (hv : v ∈ (C₁.directSum C₂).C_X) :
    (projLeft q N₁ N₂) v ∈ C₁.C_X := by
  rw [mem_directSum_C_X] at hv; exact hv.1

/-- Right projection of a direct sum X-codeword is in C₂.C_X. -/
theorem CSSCode.projRight_mem_of_directSum_C_X {q N₁ N₂ : ℕ}
    (C₁ : CSSCode q N₁) (C₂ : CSSCode q N₂)
    {v : Fin (N₁ + N₂) → ZMod q} (hv : v ∈ (C₁.directSum C₂).C_X) :
    (projRight q N₁ N₂) v ∈ C₂.C_X := by
  rw [mem_directSum_C_X] at hv; exact hv.2

/-- Left projection of a direct sum Z-codeword is in C₁.C_Z. -/
theorem CSSCode.projLeft_mem_of_directSum_C_Z {q N₁ N₂ : ℕ}
    (C₁ : CSSCode q N₁) (C₂ : CSSCode q N₂)
    {v : Fin (N₁ + N₂) → ZMod q} (hv : v ∈ (C₁.directSum C₂).C_Z) :
    (projLeft q N₁ N₂) v ∈ C₁.C_Z := by
  rw [mem_directSum_C_Z] at hv; exact hv.1

/-- Right projection of a direct sum Z-codeword is in C₂.C_Z. -/
theorem CSSCode.projRight_mem_of_directSum_C_Z {q N₁ N₂ : ℕ}
    (C₁ : CSSCode q N₁) (C₂ : CSSCode q N₂)
    {v : Fin (N₁ + N₂) → ZMod q} (hv : v ∈ (C₁.directSum C₂).C_Z) :
    (projRight q N₁ N₂) v ∈ C₂.C_Z := by
  rw [mem_directSum_C_Z] at hv; exact hv.2

-- ============================================================================
-- Hamming weight and projection
-- ============================================================================

/-- Hamming weight of a vector is at least the weight of its left projection. -/
theorem blockHammingWeight_projLeft_le {q N₁ N₂ : ℕ}
    (v : Fin (N₁ + N₂) → ZMod q) :
    blockHammingWeight ((CSSCode.projLeft q N₁ N₂) v) ≤ blockHammingWeight v := by
  unfold blockHammingWeight CSSCode.projLeft
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  exact Finset.card_le_card_of_injOn (fun i => Fin.castAdd N₂ i)
    (fun i hi => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi)
    (fun i _ j _ hij => Fin.castAdd_injective N₁ N₂ hij)

/-- Hamming weight of a vector is at least the weight of its right projection. -/
theorem blockHammingWeight_projRight_le {q N₁ N₂ : ℕ}
    (v : Fin (N₁ + N₂) → ZMod q) :
    blockHammingWeight ((CSSCode.projRight q N₁ N₂) v) ≤ blockHammingWeight v := by
  unfold blockHammingWeight CSSCode.projRight
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  exact Finset.card_le_card_of_injOn (fun i => Fin.natAdd N₁ i)
    (fun i hi => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi)
    (fun i _ j _ hij => by ext; have := congr_arg Fin.val hij; simp at this; omega)

end QAEL
