import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import QAEL.Prelim.Expander

/-!
# Weak Regularity Decomposition

The Frieze-Kannan weak regularity theory and its application to
decomposing functions on expander edges.

## Main definitions and theorems
- `CutFunction`: The set CUT^{⊗2} of cut functions on [n]²
- `cutNorm`: The cut norm ‖·‖_□
- `WeakRegDecomp`: A weak regularity decomposition h = Σ k_t · f_t
- `total_cuts_bound`: The total cuts across ℓ² decompositions is ≤ 4ℓ²/γ²
- `frieze_kannan_standard` [PROVED]: Standard FK with bound γ·n² for bounded functions
- `frieze_kannan_regularity` [AXIOM]: Sparse/spectral FK with bound γ·(n·d) on expanders (Jeronimo [Jer23])

## Proof structure for `frieze_kannan_standard`
The standard Frieze-Kannan theorem is proved via the energy-increment argument:
1. `l2Energy_bounded`: |g| ≤ 1 ⟹ ‖g‖₂² ≤ n²
2. `fk_energy_induction`: Induction on ⌊energy/(γ²n²)⌋
3. At each step, find maximizing cut, subtract projection, energy drops by ≥ γ²n²
4. After ≤ 1/γ² steps, cut norm ≤ γn²

## References
- Section 1.5 of the paper (v52: §2→§1)
- [FK99] Frieze-Kannan (1999), standard weak regularity
- [Jer23] Jeronimo's spectral weak regularity algorithm
-/

open Finset BigOperators

noncomputable section

namespace QAEL

variable {n d : ℕ}

-- ============================================================================
-- Cut functions
-- ============================================================================

/-- A cut function on [n]² is of the form 1_S ⊗ 1_T for S, T ⊆ [n]. -/
structure CutFunction (n : ℕ) where
  /-- Left subset -/
  S : Finset (Fin n)
  /-- Right subset -/
  T : Finset (Fin n)

/-- Evaluation of a cut function: (1_S ⊗ 1_T)(u, v) = 1 iff u ∈ S and v ∈ T -/
def CutFunction.eval (f : CutFunction n) (u v : Fin n) : ℝ :=
  if u ∈ f.S ∧ v ∈ f.T then 1 else 0

/-- The trivial cut (S = [n], T = [n]) evaluates to 1 everywhere -/
theorem CutFunction.eval_univ (u v : Fin n) :
    (CutFunction.mk Finset.univ Finset.univ : CutFunction n).eval u v = 1 := by
  simp [CutFunction.eval]

/-- The empty cut evaluates to 0 everywhere -/
theorem CutFunction.eval_empty (u v : Fin n) :
    (CutFunction.mk ∅ ∅ : CutFunction n).eval u v = 0 := by
  simp [CutFunction.eval]

/-- Cut function values are in [0, 1] -/
theorem CutFunction.eval_nonneg (f : CutFunction n) (u v : Fin n) :
    0 ≤ f.eval u v := by
  simp only [CutFunction.eval]; split <;> norm_num

theorem CutFunction.eval_le_one (f : CutFunction n) (u v : Fin n) :
    f.eval u v ≤ 1 := by
  simp only [CutFunction.eval]; split <;> norm_num

-- ============================================================================
-- Inner products and norms
-- ============================================================================

/-- Inner product over counting measure on [n]²:
    ⟨f, g⟩ = Σ_{u,v ∈ [n]} f(u,v) · g(u,v). -/
def innerProd (f g : Fin n → Fin n → ℝ) : ℝ :=
  ∑ u : Fin n, ∑ v : Fin n, f u v * g u v

/-- Inner product restricted to a subset W ⊆ [n]²:
    ⟨f, g⟩_W = Σ_{(u,v) ∈ W} f(u,v) · g(u,v). -/
def innerProdOn (f g : Fin n → Fin n → ℝ) (W : Finset (Fin n × Fin n)) : ℝ :=
  ∑ p ∈ W, f p.1 p.2 * g p.1 p.2

/-- Inner product is bilinear -/
theorem innerProd_add_left (f₁ f₂ g : Fin n → Fin n → ℝ) :
    innerProd (fun u v => f₁ u v + f₂ u v) g =
      innerProd f₁ g + innerProd f₂ g := by
  simp [innerProd, add_mul, Finset.sum_add_distrib]

theorem innerProd_smul_left (c : ℝ) (f g : Fin n → Fin n → ℝ) :
    innerProd (fun u v => c * f u v) g = c * innerProd f g := by
  simp [innerProd, mul_assoc, ← Finset.mul_sum]

/-- Inner product is symmetric -/
theorem innerProd_comm (f g : Fin n → Fin n → ℝ) :
    innerProd f g = innerProd g f := by
  simp [innerProd, mul_comm]

/-- The cut norm of a function g on [n]²:
    ‖g‖_□ = max_{S,T ⊆ [n]} |⟨g, 1_S ⊗ 1_T⟩|.
    This is the maximum inner product against any cut function. -/
def cutNorm (g : Fin n → Fin n → ℝ) : ℝ :=
  sSup { r : ℝ | ∃ f : CutFunction n, r = |innerProd g (fun u v => f.eval u v)| }

/-- Cut norm is nonneg -/
theorem cutNorm_nonneg (g : Fin n → Fin n → ℝ) : 0 ≤ cutNorm g := by
  unfold cutNorm
  apply le_csSup
  · -- BddAbove: bounded by ∑_{u,v} |g u v|
    use ∑ u : Fin n, ∑ v : Fin n, |g u v|
    rintro r ⟨f, rfl⟩
    unfold innerProd
    calc |∑ u : Fin n, ∑ v : Fin n, g u v * f.eval u v|
        ≤ ∑ u : Fin n, |∑ v : Fin n, g u v * f.eval u v| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ u : Fin n, ∑ v : Fin n, |g u v * f.eval u v| := by
          apply Finset.sum_le_sum; intro u _
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ u : Fin n, ∑ v : Fin n, |g u v| := by
          apply Finset.sum_le_sum; intro u _
          apply Finset.sum_le_sum; intro v _
          rw [abs_mul]
          calc |g u v| * |f.eval u v|
              ≤ |g u v| * 1 := by
                apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
                rw [abs_le]
                exact ⟨by linarith [f.eval_nonneg u v], f.eval_le_one u v⟩
            _ = |g u v| := mul_one _
  · -- 0 is in the set (use empty cut function)
    exact ⟨⟨∅, ∅⟩, by
      simp only [CutFunction.eval, Finset.not_mem_empty, false_and, ite_false,
                  mul_zero, Finset.sum_const_zero, innerProd, abs_zero]⟩

private theorem cutNorm_set_bddAbove (h : Fin n → Fin n → ℝ) :
    BddAbove { r : ℝ | ∃ c : CutFunction n, r = |innerProd h (fun u v => c.eval u v)| } := by
  use ∑ u : Fin n, ∑ v : Fin n, |h u v|
  rintro r ⟨c, rfl⟩
  unfold innerProd
  calc |∑ u : Fin n, ∑ v : Fin n, h u v * c.eval u v|
      ≤ ∑ u : Fin n, |∑ v : Fin n, h u v * c.eval u v| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ u : Fin n, ∑ v : Fin n, |h u v * c.eval u v| := by
        apply Finset.sum_le_sum; intro u _
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ u : Fin n, ∑ v : Fin n, |h u v| := by
        apply Finset.sum_le_sum; intro u _
        apply Finset.sum_le_sum; intro v _
        rw [abs_mul]
        calc |h u v| * |c.eval u v|
            ≤ |h u v| * 1 := by
              apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
              rw [abs_le]
              exact ⟨by linarith [c.eval_nonneg u v], c.eval_le_one u v⟩
          _ = |h u v| := mul_one _

private theorem le_cutNorm (h : Fin n → Fin n → ℝ) (c : CutFunction n) :
    |innerProd h (fun u v => c.eval u v)| ≤ cutNorm h := by
  apply le_csSup (cutNorm_set_bddAbove h)
  exact ⟨c, rfl⟩

/-- Triangle inequality for cut norm -/
theorem cutNorm_triangle (f g : Fin n → Fin n → ℝ) :
    cutNorm (fun u v => f u v + g u v) ≤ cutNorm f + cutNorm g := by
  apply csSup_le
  · -- Set is nonempty (use empty cut)
    exact ⟨0, ⟨⟨∅, ∅⟩, by
      simp only [CutFunction.eval, Finset.not_mem_empty, false_and, ite_false,
                  mul_zero, Finset.sum_const_zero, innerProd, abs_zero]⟩⟩
  · -- Each element ≤ cutNorm f + cutNorm g
    rintro r ⟨c, rfl⟩
    have h_add : innerProd (fun u v => f u v + g u v) (fun u v => c.eval u v) =
        innerProd f (fun u v => c.eval u v) + innerProd g (fun u v => c.eval u v) := by
      simp [innerProd, add_mul, Finset.sum_add_distrib]
    rw [h_add]
    calc |innerProd f (fun u v => c.eval u v) + innerProd g (fun u v => c.eval u v)|
        ≤ |innerProd f (fun u v => c.eval u v)| + |innerProd g (fun u v => c.eval u v)| :=
          abs_add _ _
      _ ≤ cutNorm f + cutNorm g :=
          add_le_add (le_cutNorm f c) (le_cutNorm g c)

-- ============================================================================
-- Weak regularity decompositions
-- ============================================================================

/-- A weak regularity decomposition: h = Σ_{t=1}^p k_t · f_t
    where f_t are cut functions and p is the number of terms. -/
structure WeakRegDecomp (n : ℕ) where
  /-- Number of terms in the decomposition -/
  p : ℕ
  /-- Scalar coefficients -/
  coeffs : Fin p → ℝ
  /-- Cut functions in the decomposition -/
  cuts : Fin p → CutFunction n

/-- Evaluation of a weak regularity decomposition:
    h(u,v) = Σ_t k_t · (1_{S_t} ⊗ 1_{T_t})(u,v). -/
def WeakRegDecomp.eval (h : WeakRegDecomp n) (u v : Fin n) : ℝ :=
  ∑ t : Fin h.p, h.coeffs t * (h.cuts t).eval u v

/-- The empty decomposition (p = 0) evaluates to 0 -/
theorem WeakRegDecomp.eval_empty (u v : Fin n) :
    (WeakRegDecomp.mk 0 Fin.elim0 Fin.elim0 : WeakRegDecomp n).eval u v = 0 := by
  simp [WeakRegDecomp.eval]

/-- The left cut sets of a decomposition -/
def WeakRegDecomp.leftCutSets (h : WeakRegDecomp n) : Fin h.p → Finset (Fin n) :=
  fun t => (h.cuts t).S

/-- The right cut sets of a decomposition -/
def WeakRegDecomp.rightCutSets (h : WeakRegDecomp n) : Fin h.p → Finset (Fin n) :=
  fun t => (h.cuts t).T

-- ============================================================================
-- The Efficient Weak Regularity Theorem
-- ============================================================================

/- **Weak Regularity Theory**: Two versions.

    1. **Standard FK** (`frieze_kannan_standard`, PROVED):
       For bounded |g| ≤ 1, produces p ≤ 4/γ² terms with ‖g-h‖_□ ≤ γ·n².
       Proof: energy-increment argument; initial energy n², decrease γ²n² per step.

    2. **Spectral/sparse FK** (`frieze_kannan_regularity`, AXIOM):
       For bounded |g| ≤ 1 on a d-regular expander, produces p ≤ 4/γ² terms
       with ‖g-h‖_□ ≤ γ·(n·d). This requires Jeronimo's
       spectral regularity [Jer23], which exploits expander mixing to achieve
       the tighter γ·(nd) bound. Standard FK only gives γ·n², which is too
       weak when d ≪ n (the energy argument needs n ≤ 4d for γ·nd).

    The definitions (`WeakRegDecomp`, `CutFunction`, `innerProd`) and derived
    infrastructure (`AgreementCSPOnExpander`, `concentration_from_full_satisfaction`)
    form the abstract mathematical framework used by both versions. -/

/-- The total number of cut functions across all ℓ² decompositions is
    bounded by ℓ² · p_max ≤ 4ℓ²/γ². Each (a,b) pair contributes at most p
    cut functions, and there are ℓ² pairs. -/
theorem total_cuts_bound {ell : ℕ} {gamma : ℝ} (_hγ : 0 < gamma)
    (h : Fin ell → Fin ell → WeakRegDecomp n)
    (hp : ∀ a b, ((h a b).p : ℝ) ≤ 4 / gamma ^ 2) :
    -- Total number of cut functions ≤ ℓ² · (4/γ²)
    (∑ a : Fin ell, ∑ b : Fin ell, ((h a b).p : ℝ)) ≤
      ↑(ell ^ 2) * (4 / gamma ^ 2) := by
  calc (∑ a : Fin ell, ∑ b : Fin ell, ((h a b).p : ℝ))
      ≤ ∑ a : Fin ell, ∑ b : Fin ell, (4 / gamma ^ 2) := by
        apply Finset.sum_le_sum; intro a _
        apply Finset.sum_le_sum; intro b _
        exact hp a b
    _ = ↑(Fintype.card (Fin ell)) * (↑(Fintype.card (Fin ell)) * (4 / gamma ^ 2)) := by
        simp [Finset.sum_const, Finset.card_univ]
    _ = ↑(ell ^ 2) * (4 / gamma ^ 2) := by
        simp [Fintype.card_fin, Nat.cast_pow]; ring

-- ============================================================================
-- Frieze-Kannan Standard Weak Regularity (Proved)
-- ============================================================================

/-- L2 energy (squared norm) of a function on [n]². -/
def l2Energy (g : Fin n → Fin n → ℝ) : ℝ :=
  ∑ u : Fin n, ∑ v : Fin n, g u v * g u v

theorem l2Energy_eq_innerProd (g : Fin n → Fin n → ℝ) :
    l2Energy g = innerProd g g := by
  simp [l2Energy, innerProd]

/-- Energy is nonneg (sum of squares). -/
theorem l2Energy_nonneg (g : Fin n → Fin n → ℝ) : 0 ≤ l2Energy g := by
  apply Finset.sum_nonneg; intro u _
  apply Finset.sum_nonneg; intro v _
  exact mul_self_nonneg (a := g u v)

/-- Energy of a bounded function: |g| ≤ 1 ⟹ ‖g‖₂² ≤ n². -/
theorem l2Energy_bounded (g : Fin n → Fin n → ℝ)
    (hg : ∀ u v, |g u v| ≤ 1) :
    l2Energy g ≤ (↑n : ℝ) ^ 2 := by
  unfold l2Energy
  calc ∑ u : Fin n, ∑ v : Fin n, g u v * g u v
      ≤ ∑ u : Fin n, ∑ _v : Fin n, (1 : ℝ) := by
        apply Finset.sum_le_sum; intro u _
        apply Finset.sum_le_sum; intro v _
        -- |g u v| ≤ 1 implies g u v * g u v ≤ 1
        have hab := hg u v
        have h1 : g u v ≤ 1 := (abs_le.mp hab).2
        have h2 : -(1 : ℝ) ≤ g u v := (abs_le.mp hab).1
        nlinarith
    _ = (↑n : ℝ) ^ 2 := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring

/-- Cut function L2 norm: ‖1_S ⊗ 1_T‖₂² = |S| · |T|. -/
theorem cutFunction_l2 (f : CutFunction n) :
    innerProd (fun u v => f.eval u v) (fun u v => f.eval u v) =
      (↑f.S.card : ℝ) * ↑f.T.card := by
  simp only [innerProd, CutFunction.eval]
  -- Split [u∈S ∧ v∈T]² into indicator product: [u∈S] * [v∈T]
  conv_lhs =>
    arg 2; ext u; arg 2; ext v
    rw [show (if u ∈ f.S ∧ v ∈ f.T then (1:ℝ) else 0) *
            (if u ∈ f.S ∧ v ∈ f.T then (1:ℝ) else 0) =
            (if u ∈ f.S then (1:ℝ) else 0) * (if v ∈ f.T then (1:ℝ) else 0) from by
      rcases em (u ∈ f.S) with h | h <;> rcases em (v ∈ f.T) with h' | h' <;> simp [h, h']]
  -- Factor double sum: ∑_u ∑_v [u∈S]*[v∈T] = (∑_u [u∈S]) * (∑_v [v∈T])
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]
  -- Use Finset.sum_boole: ∑[·∈S] = |(univ.filter (·∈S))| = |S|, similarly for T
  simp only [Finset.sum_boole]
  congr 1 <;> simp [Finset.ext_iff]

/-- Cut function L2 norm is at most n² (direct proof). -/
theorem cutFunction_l2_le (f : CutFunction n) :
    innerProd (fun u v => f.eval u v) (fun u v => f.eval u v) ≤
      (↑n : ℝ) ^ 2 := by
  -- Each term (f.eval u v)² ∈ {0, 1}, so ‖f‖₂² ≤ Σ 1 = n²
  unfold innerProd
  calc ∑ u : Fin n, ∑ v : Fin n, f.eval u v * f.eval u v
      ≤ ∑ u : Fin n, ∑ _v : Fin n, (1 : ℝ) := by
        apply Finset.sum_le_sum; intro u _
        apply Finset.sum_le_sum; intro v _
        have h0 := f.eval_nonneg u v
        have h1 := f.eval_le_one u v
        nlinarith
    _ = (↑n : ℝ) ^ 2 := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring

/-- Orthogonal projection energy decrease.
    After subtracting the projection of r onto a cut function f:
    ‖r - (⟨r,f⟩/⟨f,f⟩)·f‖₂² = ‖r‖₂² - ⟨r,f⟩²/⟨f,f⟩.
    When ⟨f,f⟩ ≤ n², this gives a decrease of at least ⟨r,f⟩²/n². -/
theorem energy_decrease_projection (r : Fin n → Fin n → ℝ)
    (f : CutFunction n) (hff : 0 < innerProd (fun u v => f.eval u v) (fun u v => f.eval u v)) :
    let ip := innerProd r (fun u v => f.eval u v)
    let ff := innerProd (fun u v => f.eval u v) (fun u v => f.eval u v)
    let c := ip / ff
    l2Energy (fun u v => r u v - c * f.eval u v) =
      l2Energy r - ip ^ 2 / ff := by
  -- Introduce the let-bound abbreviations
  set ip := innerProd r (fun u v => f.eval u v) with hip
  set ff' := innerProd (fun u v => f.eval u v) (fun u v => f.eval u v) with hff'_def
  set c := ip / ff' with hc
  have hff'_ne : ff' ≠ 0 := ne_of_gt hff
  -- Step 1: l2Energy(r - c·f) = l2Energy(r) - 2c·ip + c²·ff'
  have h_expand : l2Energy (fun u v => r u v - c * f.eval u v) =
      l2Energy r - 2 * c * ip + c ^ 2 * ff' := by
    simp only [l2Energy]
    -- Pointwise: (r - c·f)² = r² + (-2c·r·f + c²·f²)
    simp_rw [show ∀ u v : Fin n,
      (r u v - c * f.eval u v) * (r u v - c * f.eval u v) =
      r u v * r u v + (-(2 * c) * (r u v * f.eval u v) +
      c ^ 2 * (f.eval u v * f.eval u v)) from fun u v => by ring]
    -- Distribute sums and pull constants out
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    -- Fold raw sums back to ip and ff'
    simp only [innerProd] at hip hff'_def
    rw [← hip, ← hff'_def]
    ring
  -- Step 2: E - 2c·ip + c²·ff' = E - ip²/ff' (since c = ip/ff')
  show l2Energy (fun u v => r u v - c * f.eval u v) = l2Energy r - ip ^ 2 / ff'
  rw [h_expand, hc]
  field_simp
  ring

/-- Energy decrease per step: if |⟨r, f⟩| ≥ ε ≥ 0 and ‖f‖₂² ≤ M,
    then projecting decreases energy by ≥ ε²/M. -/
theorem energy_decrease_lower_bound (r : Fin n → Fin n → ℝ)
    (f : CutFunction n) (eps M : ℝ)
    (heps : 0 ≤ eps) (hM : 0 < M)
    (hff : innerProd (fun u v => f.eval u v) (fun u v => f.eval u v) ≤ M)
    (hip : eps ≤ |innerProd r (fun u v => f.eval u v)|) :
    let ip := innerProd r (fun u v => f.eval u v)
    let ff := innerProd (fun u v => f.eval u v) (fun u v => f.eval u v)
    eps ^ 2 / M ≤ ip ^ 2 / ff := by
  -- ip²/ff ≥ ip²/M ≥ ε²/M (since ff ≤ M and |ip| ≥ ε ≥ 0)
  set ip := innerProd r (fun u v => f.eval u v)
  set ff := innerProd (fun u v => f.eval u v) (fun u v => f.eval u v)
  have hff_nn : 0 ≤ ff := by
    show 0 ≤ innerProd (fun u v => f.eval u v) (fun u v => f.eval u v)
    unfold innerProd; apply Finset.sum_nonneg; intro u _
    apply Finset.sum_nonneg; intro v _
    exact mul_self_nonneg (a := f.eval u v)
  -- eps² ≤ ip² (from 0 ≤ eps ≤ |ip|, so eps² ≤ |ip|² = ip²)
  have h_sq : eps ^ 2 ≤ ip ^ 2 := by
    calc eps ^ 2 ≤ |ip| ^ 2 :=
          sq_le_sq' (by linarith [abs_nonneg ip]) hip
      _ = ip ^ 2 := sq_abs ip
  by_cases hff0 : ff = 0
  · -- ff = 0: ip = 0, eps = 0, trivial
    have h_eval_zero : ∀ u v, f.eval u v = 0 := by
      intro u v
      have hff_sum : ∑ u : Fin n, ∑ v : Fin n, f.eval u v * f.eval u v = 0 := by
        have : ff = ∑ u : Fin n, ∑ v : Fin n, f.eval u v * f.eval u v := by
          change innerProd (fun u v => f.eval u v) (fun u v => f.eval u v) = _
          simp only [innerProd]
        linarith
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun u _ => Finset.sum_nonneg (fun v _ => mul_self_nonneg (a := f.eval u v)))).mp
        hff_sum u (Finset.mem_univ _)
      exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
        (fun v _ => mul_self_nonneg (a := f.eval u v))).mp h1 v (Finset.mem_univ _))
    have hip0 : ip = 0 := by
      show innerProd r (fun u v => f.eval u v) = 0
      simp only [innerProd]
      exact Finset.sum_eq_zero fun u _ =>
        Finset.sum_eq_zero fun v _ => by rw [h_eval_zero u v, mul_zero]
    have heps0 : eps = 0 := by
      have : eps ≤ 0 := by rw [show |ip| = 0 from by rw [hip0, abs_zero]] at hip; exact hip
      linarith
    simp [heps0, hip0, hff0]
  · -- ff > 0: chain of inequalities
    have hff_pos : 0 < ff := lt_of_le_of_ne hff_nn (Ne.symm hff0)
    calc eps ^ 2 / M
        ≤ ip ^ 2 / M := by
          exact (div_le_div_iff_of_pos_right hM).mpr h_sq
      _ ≤ ip ^ 2 / ff := by
          rw [div_le_div_iff₀ hM hff_pos]
          exact mul_le_mul_of_nonneg_left hff (sq_nonneg ip)

/-- **Frieze-Kannan energy-increment iteration** (main induction).

    Given a function g with energy ≤ k·γ²·n², there exists a decomposition
    with at most k terms such that the residual cut norm ≤ γ·n². -/
theorem fk_energy_induction (n : ℕ) (g : Fin n → Fin n → ℝ)
    (gamma : ℝ) (hγ : 0 < gamma) (hn : 0 < n)
    (k : ℕ) (hE : l2Energy g ≤ ↑k * gamma ^ 2 * (↑n : ℝ) ^ 2) :
    ∃ (decomp : WeakRegDecomp n),
      ((decomp.p : ℝ) ≤ ↑k) ∧
      (∀ (f : CutFunction n),
        |innerProd (fun u v => g u v - decomp.eval u v)
          (fun u v => f.eval u v)| ≤ gamma * (↑n : ℝ) ^ 2) := by
  induction k generalizing g with
  | zero =>
    -- Energy ≤ 0, but energy ≥ 0, so g is the zero function on [n]²
    have hE0 : l2Energy g ≤ 0 := by simp at hE; linarith
    have hEnn : l2Energy g = 0 := le_antisymm hE0 (l2Energy_nonneg g)
    -- g must be identically 0 (sum of squares = 0 ⟹ each term = 0)
    have hg_zero : ∀ u v, g u v = 0 := by
      intro u v
      -- Each term g u v * g u v ≥ 0 and their sum = 0 ⟹ each = 0
      have h_term_nonneg : ∀ u' v', (0 : ℝ) ≤ g u' v' * g u' v' :=
        fun u' v' => mul_self_nonneg (a := g u' v')
      have h_sum_zero : ∑ u' : Fin n, ∑ v' : Fin n, g u' v' * g u' v' = 0 := by
        simp [l2Energy] at hEnn; exact hEnn
      have h_outer := (Finset.sum_eq_zero_iff_of_nonneg
        (fun u' _ => Finset.sum_nonneg (fun v' _ => h_term_nonneg u' v'))).mp h_sum_zero
      have h_inner := (Finset.sum_eq_zero_iff_of_nonneg
        (fun v' _ => h_term_nonneg u v')).mp (h_outer u (Finset.mem_univ _))
      exact mul_self_eq_zero.mp (h_inner v (Finset.mem_univ _))
    -- Use empty decomposition
    refine ⟨⟨0, Fin.elim0, Fin.elim0⟩, by simp, fun f => ?_⟩
    -- Residual = g = 0, so inner product = 0 ≤ γ · n²
    have : ∀ u v, g u v - (WeakRegDecomp.mk 0 Fin.elim0 Fin.elim0).eval u v = 0 := by
      intro u v; simp [WeakRegDecomp.eval, hg_zero]
    simp only [this, innerProd, zero_mul, Finset.sum_const_zero, abs_zero]
    positivity
  | succ k ih =>
    -- Check if cut norm is already small
    by_cases h_done : ∀ (f : CutFunction n),
        |innerProd g (fun u v => f.eval u v)| ≤ gamma * (↑n : ℝ) ^ 2
    · -- Cut norm ≤ γn²: the empty decomposition works
      refine ⟨⟨0, Fin.elim0, Fin.elim0⟩, by simp; exact_mod_cast Nat.zero_le _, fun f => ?_⟩
      simp_rw [show (fun u v => g u v -
          (WeakRegDecomp.mk 0 Fin.elim0 Fin.elim0 : WeakRegDecomp n).eval u v) =
          g from by ext u v; simp [WeakRegDecomp.eval_empty]]
      exact h_done f
    · -- Cut norm > γn²: find a cut function exceeding the bound
      push_neg at h_done
      obtain ⟨f₀, hf₀⟩ := h_done
      -- Compute projection coefficient
      let ip := innerProd g (fun u v => f₀.eval u v)
      let ff := innerProd (fun u v => f₀.eval u v) (fun u v => f₀.eval u v)
      -- ff > 0 since |ip| > γn² > 0
      have hff_pos : 0 < ff := by
        rw [show ff = innerProd (fun u v => f₀.eval u v) (fun u v => f₀.eval u v) from rfl]
        by_contra h_le
        push_neg at h_le
        have : ff = 0 := le_antisymm h_le (by
          show 0 ≤ innerProd (fun u v => f₀.eval u v) (fun u v => f₀.eval u v)
          unfold innerProd
          apply Finset.sum_nonneg; intro u _
          apply Finset.sum_nonneg; intro v _
          exact mul_self_nonneg (a := f₀.eval u v))
        -- If ff = 0, then f₀.eval = 0 everywhere, so ip = 0
        have h_eval_zero : ∀ u v, f₀.eval u v = 0 := by
          intro u v
          have h_sum_zero : ∑ u' : Fin n, ∑ v' : Fin n,
              f₀.eval u' v' * f₀.eval u' v' = 0 := by
            rwa [show ∑ u' : Fin n, ∑ v' : Fin n,
                f₀.eval u' v' * f₀.eval u' v' = ff from rfl]
          have := Finset.sum_eq_zero_iff_of_nonneg
            (fun u _ => Finset.sum_nonneg (fun v _ => mul_self_nonneg (a := f₀.eval u v)))
            |>.mp h_sum_zero u (Finset.mem_univ _)
          have := Finset.sum_eq_zero_iff_of_nonneg
            (fun v _ => mul_self_nonneg (a := f₀.eval u v))
            |>.mp this v (Finset.mem_univ _)
          exact mul_self_eq_zero.mp this
        have h_ip_zero : ip = 0 := by
          show innerProd g (fun u v => f₀.eval u v) = 0
          unfold innerProd
          apply Finset.sum_eq_zero; intro u _
          apply Finset.sum_eq_zero; intro v _
          simp [h_eval_zero u v]
        have h_abs : |ip| = 0 := by rw [h_ip_zero, abs_zero]
        have h_pos : 0 < gamma * (↑n : ℝ) ^ 2 := by positivity
        linarith [hf₀, h_abs]
      -- Define the new residual: g' = g - (ip/ff) · f₀
      let c := ip / ff
      let g' := fun u v => g u v - c * f₀.eval u v
      -- Energy decrease: ‖g'‖₂² = ‖g‖₂² - ip²/ff ≤ ‖g‖₂² - γ²n²
      have h_energy_decrease : l2Energy g' ≤ l2Energy g - gamma ^ 2 * (↑n : ℝ) ^ 2 := by
        -- Step 1: Projection identity ‖g'‖₂² = ‖g‖₂² - ip²/ff
        have h_proj : l2Energy g' = l2Energy g - ip ^ 2 / ff :=
          energy_decrease_projection g f₀ hff_pos
        -- Step 2: Lower bound (γn²)²/n² ≤ ip²/ff
        have hn_pos : (0 : ℝ) < (↑n : ℝ) ^ 2 := by positivity
        have h_lb : (gamma * (↑n : ℝ) ^ 2) ^ 2 / (↑n : ℝ) ^ 2 ≤ ip ^ 2 / ff :=
          energy_decrease_lower_bound g f₀ (gamma * (↑n : ℝ) ^ 2) ((↑n : ℝ) ^ 2)
            (by positivity) hn_pos (cutFunction_l2_le f₀) (le_of_lt hf₀)
        -- Step 3: Simplify (γn²)²/n² = γ²n²
        have h_simp : (gamma * (↑n : ℝ) ^ 2) ^ 2 / (↑n : ℝ) ^ 2 =
            gamma ^ 2 * (↑n : ℝ) ^ 2 := by
          have : (↑n : ℝ) ^ 2 ≠ 0 := ne_of_gt hn_pos
          field_simp; ring
        linarith
      -- Energy bound for g': ‖g'‖₂² ≤ (k+1)γ²n² - γ²n² = kγ²n²
      have h_E' : l2Energy g' ≤ ↑k * gamma ^ 2 * (↑n : ℝ) ^ 2 := by
        calc l2Energy g'
            ≤ l2Energy g - gamma ^ 2 * (↑n : ℝ) ^ 2 := h_energy_decrease
          _ ≤ (↑(k + 1) * gamma ^ 2 * (↑n : ℝ) ^ 2) -
                gamma ^ 2 * (↑n : ℝ) ^ 2 := by linarith
          _ = ↑k * gamma ^ 2 * (↑n : ℝ) ^ 2 := by push_cast; ring
      -- Inductive hypothesis: g' has a k-term decomposition
      obtain ⟨decomp', hp', happrox'⟩ := ih g' h_E'
      -- Build the (k+1)-term decomposition by prepending (c, f₀)
      refine ⟨{
        p := decomp'.p + 1
        coeffs := Fin.cons c (decomp'.coeffs)
        cuts := Fin.cons f₀ (decomp'.cuts)
      }, ?_, ?_⟩
      · -- Step bound: decomp'.p + 1 ≤ k + 1
        push_cast
        linarith
      · -- Cut norm bound: residual of new decomposition = residual of g'
        intro f
        -- Key: (g - new_decomp.eval) = g' - decomp'.eval
        have h_residual : ∀ u v,
            g u v - (WeakRegDecomp.mk (decomp'.p + 1) (Fin.cons c decomp'.coeffs)
              (Fin.cons f₀ decomp'.cuts)).eval u v =
            g' u v - decomp'.eval u v := by
          intro u v
          simp only [WeakRegDecomp.eval]
          rw [Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          ring
        simp_rw [h_residual]
        exact happrox' f

/-- **Standard Frieze-Kannan weak regularity theorem** [FK99, Theorem 1.1].

    For any bounded function g : [n]² → ℝ with |g| ≤ 1 and any γ > 0,
    there exists a decomposition h = Σ_{t=1}^p k_t · (1_{S_t} ⊗ 1_{T_t})
    with at most p ≤ ⌈4/γ²⌉ cut function terms, such that the cut-norm
    of the residual is bounded: ‖g − h‖_□ ≤ γ · n².

    **Proof**: Energy-increment argument. Starting from the empty decomposition,
    at each step find the cut function f maximizing |⟨r, f⟩| where r = g − h.
    If |⟨r, f⟩| ≤ γn², stop. Otherwise, subtract the L2-optimal projection
    onto f. The Pythagorean identity gives:
      ‖r_{t+1}‖₂² = ‖r_t‖₂² − ⟨r_t, f_t⟩²/‖f_t‖₂²
    Since |⟨r_t, f_t⟩| > γn² and ‖f_t‖₂² ≤ n², the energy drops by ≥ γ²n²
    per step. The initial energy ‖g‖₂² ≤ n² (from |g| ≤ 1), so at most
    ⌊1/γ²⌋ steps occur. With p ≤ ⌈1/γ²⌉ ≤ 4/γ² terms, the residual
    satisfies ‖g − h‖_□ ≤ γn².

    **Relationship to the sparse/spectral version**: Standard FK gives the
    bound γ·n². The QAEL pipeline requires γ·(n·d) for sparse expanders
    (d ≪ n), which is the spectral regularity of Jeronimo [Jer23]. See
    `frieze_kannan_regularity` below. -/
theorem frieze_kannan_standard (n : ℕ) (g : Fin n → Fin n → ℝ)
    (gamma : ℝ) (hγ : 0 < gamma) (hn : 0 < n)
    (hg : ∀ u v, |g u v| ≤ 1) :
    ∃ (decomp : WeakRegDecomp n),
      ((decomp.p : ℝ) ≤ 4 / gamma ^ 2) ∧
      (∀ (f : CutFunction n),
        |innerProd (fun u v => g u v - decomp.eval u v)
          (fun u v => f.eval u v)| ≤ gamma * (↑n : ℝ) ^ 2) := by
  -- Handle γ ≥ 1 separately: the empty decomposition works since cutNorm g ≤ n² ≤ γ·n²
  by_cases hγ1 : 1 ≤ gamma
  · -- Empty decomposition: p = 0 ≤ 4/γ², residual = g, cutNorm g ≤ n² ≤ γ·n²
    refine ⟨⟨0, Fin.elim0, Fin.elim0⟩, by simp; positivity, fun f => ?_⟩
    -- Residual = g - 0 = g (empty decomposition evaluates to 0)
    have h_eval_zero : ∀ u v,
        (WeakRegDecomp.mk 0 Fin.elim0 Fin.elim0 : WeakRegDecomp n).eval u v = 0 :=
      WeakRegDecomp.eval_empty
    simp_rw [show (fun u v => g u v -
        (WeakRegDecomp.mk 0 Fin.elim0 Fin.elim0 : WeakRegDecomp n).eval u v) =
        g from by ext u v; simp [h_eval_zero]]
    -- |⟨g, f⟩| ≤ ‖g‖_∞ · n² ≤ 1 · n² ≤ γ · n²
    calc |innerProd g (fun u v => f.eval u v)|
        ≤ ∑ u : Fin n, ∑ v : Fin n, |g u v * f.eval u v| := by
          unfold innerProd
          exact (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun u _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _u : Fin n, ∑ _v : Fin n, (1 : ℝ) := by
          apply Finset.sum_le_sum; intro u _
          apply Finset.sum_le_sum; intro v _
          rw [abs_mul]
          calc |g u v| * |f.eval u v| ≤ 1 * 1 :=
                mul_le_mul (hg u v) (abs_le.mpr ⟨by linarith [f.eval_nonneg u v],
                  f.eval_le_one u v⟩) (abs_nonneg _) zero_le_one
            _ = 1 := one_mul _
      _ = (↑n : ℝ) ^ 2 := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
      _ ≤ gamma * (↑n : ℝ) ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hγ1
  · -- γ < 1: use energy-increment with K = ⌊4/γ²⌋ steps
    push_neg at hγ1
    have hγ2_pos : 0 < gamma ^ 2 := sq_pos_of_pos hγ
    -- For 0 < γ < 1: γ² < 1, so 4/γ² > 4
    have hγ2_lt1 : gamma ^ 2 < 1 := by
      have h1 : gamma < 1 := hγ1
      have h2 : 0 < gamma := hγ
      nlinarith
    have h_four_over : 4 ≤ 4 / gamma ^ 2 := by
      rw [le_div_iff₀ hγ2_pos]; nlinarith
    let K := Nat.floor (4 / gamma ^ 2)
    -- K ≤ 4/γ² (floor ≤ original)
    have hK_le : (↑K : ℝ) ≤ 4 / gamma ^ 2 := Nat.floor_le (by positivity)
    -- K ≥ 4/γ² - 1 ≥ 1/γ² (since 3/γ² ≥ 3 for γ < 1)
    have hK_ge_inv : 1 / gamma ^ 2 ≤ ↑K := by
      have h_lt : 4 / gamma ^ 2 < ↑K + 1 := Nat.lt_floor_add_one _
      have h_split : 4 / gamma ^ 2 = 1 / gamma ^ 2 + 3 / gamma ^ 2 := by ring
      have h_3ge1 : 1 ≤ 3 / gamma ^ 2 := by rw [le_div_iff₀ hγ2_pos]; nlinarith
      linarith
    -- Energy bound: ‖g‖₂² ≤ n² ≤ K·γ²·n²
    have hE_K : l2Energy g ≤ ↑K * gamma ^ 2 * (↑n : ℝ) ^ 2 := by
      calc l2Energy g
          ≤ (↑n : ℝ) ^ 2 := l2Energy_bounded g hg
        _ ≤ (1 / gamma ^ 2) * gamma ^ 2 * (↑n : ℝ) ^ 2 := by
            rw [div_mul_cancel₀ _ (ne_of_gt hγ2_pos)]; linarith
        _ ≤ ↑K * gamma ^ 2 * (↑n : ℝ) ^ 2 := by
            apply mul_le_mul_of_nonneg_right
            · exact mul_le_mul_of_nonneg_right hK_ge_inv (le_of_lt hγ2_pos)
            · exact sq_nonneg _
    -- Apply induction
    obtain ⟨decomp, hp, happrox⟩ := fk_energy_induction n g gamma hγ hn K hE_K
    exact ⟨decomp, hp.trans hK_le, happrox⟩

-- ============================================================================
-- Frieze-Kannan Sparse/Spectral Weak Regularity Axiom
-- ============================================================================

/-- **Frieze-Kannan sparse weak regularity** [Jer23, FK99 + spectral].

    For any bounded function g : [n]² → ℝ with |g| ≤ 1 on a d-regular
    expander graph, and any γ > 0, there exists a decomposition
    h = Σ_{t=1}^p k_t · (1_{S_t} ⊗ 1_{T_t}) with at most p ≤ 4/γ²
    cut function terms, such that:
      ‖g − h‖_□ ≤ γ · (n · d).

    **Axiom status**: This is the spectral/sparse version of the Frieze-Kannan
    regularity lemma. Unlike the standard FK bound of γ·n² (which is proved
    as `frieze_kannan_standard` above), this tighter bound γ·(n·d) for sparse
    graphs (d ≪ n) requires Jeronimo's spectral regularity argument [Jer23],
    which exploits the expander mixing lemma.

    **Why standard FK doesn't suffice**: Standard FK gives ‖g − h‖_□ ≤ γ·n²
    with ≤ 4/γ² terms. The energy-increment argument achieves the tighter
    target γ·(n·d) only when n ≤ 4d (since ‖g‖₂² ≤ n·d for edge-supported
    functions and ‖f‖₂² ≤ n² gives decrease (γ·nd)²/n² = γ²d² per step,
    requiring n·d/(γ²d²) = n/(γ²d) ≤ 4/γ² steps, i.e., n ≤ 4d).
    For practical QAEL parameters (d = polylog(n)), this fails.

    **Formalizing the full spectral argument would require**:
    1. The EML applied to arbitrary subsets of edges (not just the full edge set)
    2. Jeronimo's iterative spectral-boosting technique for non-edge-aligned functions
    3. The connection between spectral gap and cut norm for sparse matrices

    **Mathematical correctness**: The previous formulation (∀ B > 0, ... ≤ γ·B)
    was too strong — it would imply exact representation of arbitrary functions
    with finitely many cut functions (take B → 0). The corrected formulation
    requires a d-regular expander and bounded input, with the conclusion
    specifically γ·(n·d). -/
axiom frieze_kannan_regularity (n d : ℕ) (g : Fin n → Fin n → ℝ)
    (graph : BipartiteGraph n d) (lambda : ℝ)
    (hExpander : IsExpander graph lambda)
    (gamma : ℝ) (hγ : 0 < gamma)
    (hn : 0 < n) (hd : 0 < d)
    (hg : ∀ u v, |g u v| ≤ 1) :
    ∃ (decomp : WeakRegDecomp n),
      -- Number of terms is bounded by 4/γ²
      ((decomp.p : ℝ) ≤ 4 / gamma ^ 2) ∧
      -- Cut norm of residual: max_{f ∈ CUT^{⊗2}} |⟨g − h, f⟩| ≤ γ · (n · d)
      (∀ (f : CutFunction n),
        |innerProd (fun u v => g u v - decomp.eval u v)
          (fun u v => f.eval u v)| ≤ gamma * (↑n * ↑d))

end QAEL
