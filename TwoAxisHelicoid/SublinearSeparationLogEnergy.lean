import TwoAxisHelicoid.MinimalGraphDivergenceDifference
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The logarithmic energy estimate for positive solutions (CM I, (II.2.18))

Colding–Minicozzi I, proof of Proposition II.2.12: for a positive solution `w`
of the separation equation, Stokes' theorem applied to `φ² ∇ log w` and the
absorbing inequality give `∫ φ² |∇ log w|² ≤ C E(φ)` (II.2.18).

Here the equation is the planar divergence-form equation `div (B ∇w) = 0`
without lower-order terms (the form `minimal_graph_difference_weak` proves for
the difference of two minimal graphs). Testing the weak equation with
`ψ = φ² / w` gives, pointwise,

`(B ∇w) · ∇ψ = 2 φ (B ∇w) · ∇φ / w - φ² (B ∇w) · ∇w / w²`,

and with `λ |ξ|² ≤ (B ξ) · ξ`, `|Bᵢⱼ| ≤ Λ` the absorbing inequality yields

`∫ φ² |∇w|² / w² ≤ (16 Λ² / λ²) ∫ |∇φ|²` (`sublinear_sep_log_energy`).

`sublinear_sep_gradSq_log` identifies `|∇w|² / w²` with `|∇ log w|²`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Filter MeasureTheory Metric Topology
open scoped ContDiff Topology Matrix

/-- The squared Euclidean norm `(∂ₓf)² + (∂ᵧf)²` of the planar gradient. -/
def sublinearSepGradSq (f : ℂ → ℝ) (z : ℂ) : ℝ :=
  fderiv ℝ f z 1 ^ 2 + fderiv ℝ f z Complex.I ^ 2

theorem sublinear_sep_gradSq_nonneg (f : ℂ → ℝ) (z : ℂ) : 0 ≤ sublinearSepGradSq f z := by
  unfold sublinearSepGradSq
  positivity

/-- `|∇ log w|² = |∇w|² / w²` where `w > 0`. -/
theorem sublinear_sep_gradSq_log {w : ℂ → ℝ} {z : ℂ} (hw : DifferentiableAt ℝ w z)
    (positive : 0 < w z) :
    sublinearSepGradSq (fun y => Real.log (w y)) z = sublinearSepGradSq w z / w z ^ 2 := by
  have h := (hw.hasFDerivAt.log positive.ne').fderiv
  unfold sublinearSepGradSq
  rw [h]
  simp only [_root_.smul_apply, smul_eq_mul]
  field_simp

/-- `((B a) · b)² ≤ 4 Λ² |a|² |b|²` for a `2 × 2` matrix with entries bounded
by `Λ`. -/
theorem sublinear_sep_dot_bound {B : Matrix (Fin 2) (Fin 2) ℝ} {Λ a₀ a₁ b₀ b₁ : ℝ}
    (bounded : ∀ i j, |B i j| ≤ Λ) :
    ((B *ᵥ ![a₀, a₁]) ⬝ᵥ ![b₀, b₁]) ^ 2 ≤
      4 * Λ ^ 2 * (a₀ ^ 2 + a₁ ^ 2) * (b₀ ^ 2 + b₁ ^ 2) := by
  have e : (B *ᵥ ![a₀, a₁]) ⬝ᵥ ![b₀, b₁] =
      B 0 0 * (a₀ * b₀) + B 0 1 * (a₁ * b₀) + B 1 0 * (a₀ * b₁) + B 1 1 * (a₁ * b₁) := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  have h4 := planarLift_abs_four_terms_le (bounded 0 0) (bounded 0 1) (bounded 1 0) (bounded 1 1)
    (p := a₀ * b₀) (q := a₁ * b₀) (r := a₀ * b₁) (s := a₁ * b₁)
  rw [← e, abs_mul, abs_mul, abs_mul, abs_mul] at h4
  have h1 : ((B *ᵥ ![a₀, a₁]) ⬝ᵥ ![b₀, b₁]) ^ 2 ≤
      (Λ * (|a₀| * |b₀| + |a₁| * |b₀| + |a₀| * |b₁| + |a₁| * |b₁|)) ^ 2 :=
    sq_le_sq.mpr (h4.trans (le_abs_self _))
  have ha : (|a₀| + |a₁|) ^ 2 ≤ 2 * (a₀ ^ 2 + a₁ ^ 2) := by
    nlinarith [sq_nonneg (|a₀| - |a₁|), sq_abs a₀, sq_abs a₁]
  have hb : (|b₀| + |b₁|) ^ 2 ≤ 2 * (b₀ ^ 2 + b₁ ^ 2) := by
    nlinarith [sq_nonneg (|b₀| - |b₁|), sq_abs b₀, sq_abs b₁]
  have hprod : (|a₀| + |a₁|) ^ 2 * (|b₀| + |b₁|) ^ 2 ≤
      (2 * (a₀ ^ 2 + a₁ ^ 2)) * (2 * (b₀ ^ 2 + b₁ ^ 2)) :=
    mul_le_mul ha hb (sq_nonneg _) (by positivity)
  calc ((B *ᵥ ![a₀, a₁]) ⬝ᵥ ![b₀, b₁]) ^ 2
      ≤ (Λ * (|a₀| * |b₀| + |a₁| * |b₀| + |a₀| * |b₁| + |a₁| * |b₁|)) ^ 2 := h1
    _ = Λ ^ 2 * ((|a₀| + |a₁|) ^ 2 * (|b₀| + |b₁|) ^ 2) := by ring
    _ ≤ Λ ^ 2 * ((2 * (a₀ ^ 2 + a₁ ^ 2)) * (2 * (b₀ ^ 2 + b₁ ^ 2))) :=
        mul_le_mul_of_nonneg_left hprod (sq_nonneg Λ)
    _ = 4 * Λ ^ 2 * (a₀ ^ 2 + a₁ ^ 2) * (b₀ ^ 2 + b₁ ^ 2) := by ring

/-- `Z ≤ X + Y` from `Z² ≤ 4 X Y` with `X, Y ≥ 0`. -/
theorem sublinear_sep_le_add_of_sq_le {X Y Z : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (h : Z ^ 2 ≤ 4 * X * Y) : Z ≤ X + Y := by
  have h1 : Z ^ 2 ≤ (X + Y) ^ 2 := by nlinarith [sq_nonneg (X - Y)]
  exact (le_abs_self Z).trans (abs_le_of_sq_le_sq h1 (add_nonneg hX hY))

/-- **The absorbing inequality, pointwise.** With `ψ = φ² / w`,
`f = φ`, `W = w`, `a = ∇w`, `b = ∇φ` at a point:
`φ² |∇w|² / w² ≤ (16 Λ²/λ²) |∇φ|² - (2/λ) (B ∇w) · ∇ψ`. -/
theorem sublinear_sep_log_energy_pointwise {B : Matrix (Fin 2) (Fin 2) ℝ}
    {lam Λ f W a₀ a₁ b₀ b₁ : ℝ} (hW : 0 < W) (hlam : 0 < lam)
    (coercive : lam * (a₀ ^ 2 + a₁ ^ 2) ≤ (B *ᵥ ![a₀, a₁]) ⬝ᵥ ![a₀, a₁])
    (bounded : ∀ i j, |B i j| ≤ Λ) :
    f ^ 2 * (a₀ ^ 2 + a₁ ^ 2) / W ^ 2 ≤ 16 * Λ ^ 2 / lam ^ 2 * (b₀ ^ 2 + b₁ ^ 2) -
      2 / lam * ((B *ᵥ ![a₀, a₁]) ⬝ᵥ
        ![(2 * f * b₀ * W - f ^ 2 * a₀) / W ^ 2, (2 * f * b₁ * W - f ^ 2 * a₁) / W ^ 2]) := by
  have hW0 : W ≠ 0 := hW.ne'
  have hlam0 : lam ≠ 0 := hlam.ne'
  have expand : (B *ᵥ ![a₀, a₁]) ⬝ᵥ
      ![(2 * f * b₀ * W - f ^ 2 * a₀) / W ^ 2, (2 * f * b₁ * W - f ^ 2 * a₁) / W ^ 2] =
        (2 * f * W * ((B *ᵥ ![a₀, a₁]) ⬝ᵥ ![b₀, b₁]) -
          f ^ 2 * ((B *ᵥ ![a₀, a₁]) ⬝ᵥ ![a₀, a₁])) / W ^ 2 := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    field_simp
    ring
  have hP2 := sublinear_sep_dot_bound (a₀ := a₀) (a₁ := a₁) (b₀ := b₀) (b₁ := b₁) bounded
  rw [expand]
  generalize (B *ᵥ ![a₀, a₁]) ⬝ᵥ ![b₀, b₁] = P at hP2 ⊢
  generalize (B *ᵥ ![a₀, a₁]) ⬝ᵥ ![a₀, a₁] = Q at coercive ⊢
  have hX : 0 ≤ f ^ 2 * (a₀ ^ 2 + a₁ ^ 2) := by positivity
  have hY : 0 ≤ 16 * Λ ^ 2 / lam ^ 2 * (b₀ ^ 2 + b₁ ^ 2) * W ^ 2 := by positivity
  have hZsq : (4 / lam * f * W * P) ^ 2 ≤
      4 * (f ^ 2 * (a₀ ^ 2 + a₁ ^ 2)) * (16 * Λ ^ 2 / lam ^ 2 * (b₀ ^ 2 + b₁ ^ 2) * W ^ 2) := by
    have e1 : (4 / lam * f * W * P) ^ 2 = 16 / lam ^ 2 * (f ^ 2 * W ^ 2) * P ^ 2 := by ring
    have e2 : 4 * (f ^ 2 * (a₀ ^ 2 + a₁ ^ 2)) *
        (16 * Λ ^ 2 / lam ^ 2 * (b₀ ^ 2 + b₁ ^ 2) * W ^ 2) =
          16 / lam ^ 2 * (f ^ 2 * W ^ 2) *
            (4 * Λ ^ 2 * (a₀ ^ 2 + a₁ ^ 2) * (b₀ ^ 2 + b₁ ^ 2)) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left hP2 (by positivity)
  have hZ := sublinear_sep_le_add_of_sq_le hX hY hZsq
  have hQ2 : 2 * (f ^ 2 * (a₀ ^ 2 + a₁ ^ 2)) ≤ 2 / lam * (f ^ 2 * Q) := by
    have h := mul_le_mul_of_nonneg_left coercive (sq_nonneg f)
    have e : 2 / lam * (f ^ 2 * (lam * (a₀ ^ 2 + a₁ ^ 2))) = 2 * (f ^ 2 * (a₀ ^ 2 + a₁ ^ 2)) := by
      field_simp
    rw [← e]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  rw [div_le_iff₀ (by positivity)]
  have e3 : (16 * Λ ^ 2 / lam ^ 2 * (b₀ ^ 2 + b₁ ^ 2) -
      2 / lam * ((2 * f * W * P - f ^ 2 * Q) / W ^ 2)) * W ^ 2 =
        16 * Λ ^ 2 / lam ^ 2 * (b₀ ^ 2 + b₁ ^ 2) * W ^ 2 - 4 / lam * f * W * P +
          2 / lam * (f ^ 2 * Q) := by
    field_simp
    ring
  rw [e3]
  linarith

/-- The gradient of the test function `φ² / w`. -/
theorem sublinear_sep_quotient_fderiv {w φ : ℂ → ℝ} {z : ℂ} (hφ : DifferentiableAt ℝ φ z)
    (hw : DifferentiableAt ℝ w z) (positive : w z ≠ 0)
    (hψ : DifferentiableAt ℝ (fun y => φ y ^ 2 / w y) z) (d : ℂ) :
    fderiv ℝ (fun y => φ y ^ 2 / w y) z d =
      (2 * φ z * fderiv ℝ φ z d * w z - φ z ^ 2 * fderiv ℝ w z d) / w z ^ 2 := by
  have e0 : z + (0 : ℝ) • d = z := by rw [zero_smul, add_zero]
  have hw0 : w (z + (0 : ℝ) • d) ≠ 0 := by rw [e0]; exact positive
  have l3 := ((graph_line_deriv hφ d).fun_pow 2).fun_div (graph_line_deriv hw d) hw0
  have l4 := graph_line_deriv hψ d
  rw [l4.unique l3, e0]
  push_cast
  ring

/-- **CM I (II.2.18), the logarithmic energy estimate.** A positive smooth weak
solution `w` of `div (B ∇w) = 0` on `U` (continuous coefficients with
`λ |ξ|² ≤ (B ξ) · ξ` and `|Bᵢⱼ| ≤ Λ`) satisfies, for every smooth compactly
supported `φ` with support in `U`,
`∫ φ² |∇w|² / w² ≤ (16 Λ² / λ²) ∫ |∇φ|²`. -/
theorem sublinear_sep_log_energy {B : ℂ → Matrix (Fin 2) (Fin 2) ℝ} {w φ : ℂ → ℝ} {U : Set ℂ}
    {lam Λ : ℝ} (openU : IsOpen U) (positiveLam : 0 < lam)
    (continuousB : ∀ i j, ContinuousOn (fun z => B z i j) U)
    (coercive : ∀ z ∈ U, ∀ ξ : Fin 2 → ℝ, lam * (ξ 0 ^ 2 + ξ 1 ^ 2) ≤ (B z *ᵥ ξ) ⬝ᵥ ξ)
    (bounded : ∀ z ∈ U, ∀ i j, |B z i j| ≤ Λ)
    (smooth : ∀ z ∈ U, ContDiffAt ℝ ∞ w z) (positive : ∀ z ∈ U, 0 < w z)
    (weak : IsPlanarDivergenceWeakSolution B w U)
    (hφ : ContDiff ℝ ∞ φ) (compact : HasCompactSupport φ) (support : tsupport φ ⊆ U) :
    ∫ z, φ z ^ 2 * sublinearSepGradSq w z / w z ^ 2 ≤
      16 * Λ ^ 2 / lam ^ 2 * ∫ z, sublinearSepGradSq φ z := by
  set ψ : ℂ → ℝ := fun z => φ z ^ 2 / w z with hψdef
  have zeroNear : ∀ z ∉ tsupport φ, ∀ᶠ y in 𝓝 z, φ y = 0 := fun z hz => by
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hz] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  have ψsmooth : ContDiff ℝ ∞ ψ := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ U
    · exact (hφ.contDiffAt.pow 2).div (smooth z hz) (positive z hz).ne'
    · have germ : ψ =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
        filter_upwards [zeroNear z (fun h => hz (support h))] with y hy
        simp [ψ, hy]
      exact contDiffAt_const.congr_of_eventuallyEq germ
  have supp : Function.support ψ ⊆ Function.support φ := by
    intro z hz h0
    apply hz
    simp [ψ, show φ z = 0 from h0]
  have ψcompact : HasCompactSupport ψ := compact.mono supp
  have ψtsupport : tsupport ψ ⊆ tsupport φ := closure_mono supp
  have identity := weak ψ ψsmooth ψcompact (ψtsupport.trans support)
  have gradψ : ∀ z ∈ U, ∀ d : ℂ, fderiv ℝ ψ z d =
      (2 * φ z * fderiv ℝ φ z d * w z - φ z ^ 2 * fderiv ℝ w z d) / w z ^ 2 := fun z hz d =>
    sublinear_sep_quotient_fderiv (hφ.differentiable (by simp) z)
      ((smooth z hz).differentiableAt (by simp)) (positive z hz).ne'
      (ψsmooth.differentiable (by simp) z) d
  have outside : ∀ z ∉ tsupport φ, φ z = 0 ∧ fderiv ℝ ψ z = 0 ∧ fderiv ℝ φ z = 0 :=
    fun z hz => ⟨image_eq_zero_of_notMem_tsupport hz,
      fderiv_of_notMem_tsupport ℝ (fun h => hz (ψtsupport h)), fderiv_of_notMem_tsupport ℝ hz⟩
  set K : ℝ := 16 * Λ ^ 2 / lam ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  -- the pointwise absorbing inequality
  have pointwise : ∀ z, φ z ^ 2 * sublinearSepGradSq w z / w z ^ 2 ≤
      K * sublinearSepGradSq φ z -
        2 / lam * ((B z *ᵥ planarLiftGradient w z) ⬝ᵥ planarLiftGradient ψ z) := by
    intro z
    by_cases hz : z ∈ U
    · have hc := coercive z hz (planarLiftGradient w z)
      simp only [planarLiftGradient, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
      have key := sublinear_sep_log_energy_pointwise (f := φ z) (b₀ := fderiv ℝ φ z 1)
        (b₁ := fderiv ℝ φ z Complex.I) (positive z hz) positiveLam hc (bounded z hz)
      simp only [planarLiftGradient, sublinearSepGradSq, gradψ z hz]
      exact key
    · have hz' : z ∉ tsupport φ := fun h => hz (support h)
      obtain ⟨h0, hψ0, -⟩ := outside z hz'
      have hdot : (B z *ᵥ planarLiftGradient w z) ⬝ᵥ planarLiftGradient ψ z = 0 := by
        simp [planarLiftGradient, hψ0]
      rw [hdot, h0]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_div,
        mul_zero, sub_zero]
      exact mul_nonneg hK0 (sublinear_sep_gradSq_nonneg φ z)
  -- integrability
  have cpt : IsCompact (tsupport φ) := compact
  have dw : ∀ z ∈ U, ∀ d : ℂ, ContinuousAt (fun y => fderiv ℝ w y d) z := fun z hz d =>
    ((smooth z hz).fderiv_right (m := 1) (by simp)).continuousAt.clm_apply continuousAt_const
  have dφ : ∀ d : ℂ, Continuous (fun y => fderiv ℝ φ y d) := fun d =>
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have dψ : ∀ d : ℂ, Continuous (fun y => fderiv ℝ ψ y d) := fun d =>
    (ψsmooth.continuous_fderiv (by simp)).clm_apply continuous_const
  have wcont : ContinuousOn w U := fun z hz =>
    (smooth z hz).continuousAt.continuousWithinAt
  have intG : Integrable (fun z => φ z ^ 2 * sublinearSepGradSq w z / w z ^ 2) := by
    refine planarDivergence_integrable_of_continuousOn openU cpt support ?_ ?_
    · refine ((hφ.continuous.continuousOn.pow 2).mul ?_).div (wcont.pow 2)
        (fun z hz => pow_ne_zero 2 (positive z hz).ne')
      exact fun z hz => (((dw z hz 1).pow 2).add ((dw z hz Complex.I).pow 2)).continuousWithinAt
    · intro z hz
      rw [(outside z hz).1]
      simp
  have intH : Integrable (fun z => sublinearSepGradSq φ z) := by
    refine planarDivergence_integrable_of_continuousOn openU cpt support ?_ ?_
    · exact (((dφ 1).pow 2).add ((dφ Complex.I).pow 2)).continuousOn
    · intro z hz
      simp [sublinearSepGradSq, (outside z hz).2.2]
  have intK : Integrable
      (fun z => (B z *ᵥ planarLiftGradient w z) ⬝ᵥ planarLiftGradient ψ z) := by
    have eqK : (fun z => (B z *ᵥ planarLiftGradient w z) ⬝ᵥ planarLiftGradient ψ z) =
        fun z => (B z 0 0 * fderiv ℝ w z 1 + B z 0 1 * fderiv ℝ w z Complex.I) *
            fderiv ℝ ψ z 1 +
          (B z 1 0 * fderiv ℝ w z 1 + B z 1 1 * fderiv ℝ w z Complex.I) *
            fderiv ℝ ψ z Complex.I := by
      funext z
      simp only [planarLiftGradient, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [eqK]
    refine planarDivergence_integrable_of_continuousOn openU cpt support ?_ ?_
    · have c1 : ContinuousOn (fun z => fderiv ℝ w z 1) U :=
        fun z hz => (dw z hz 1).continuousWithinAt
      have cI : ContinuousOn (fun z => fderiv ℝ w z Complex.I) U :=
        fun z hz => (dw z hz Complex.I).continuousWithinAt
      exact ((((continuousB 0 0).mul c1).add ((continuousB 0 1).mul cI)).mul
          (dψ 1).continuousOn).add
        ((((continuousB 1 0).mul c1).add ((continuousB 1 1).mul cI)).mul
          (dψ Complex.I).continuousOn)
    · intro z hz
      simp [(outside z hz).2.1]
  calc ∫ z, φ z ^ 2 * sublinearSepGradSq w z / w z ^ 2
      ≤ ∫ z, (K * sublinearSepGradSq φ z -
          2 / lam * ((B z *ᵥ planarLiftGradient w z) ⬝ᵥ planarLiftGradient ψ z)) :=
        integral_mono intG ((intH.const_mul K).sub (intK.const_mul (2 / lam))) pointwise
    _ = K * ∫ z, sublinearSepGradSq φ z := by
        rw [integral_sub (intH.const_mul K) (intK.const_mul (2 / lam)), integral_const_mul,
          integral_const_mul, identity, mul_zero, sub_zero]

/-- On a measurable set where `φ = 1` the estimate bounds the logarithmic
energy of `w` itself. -/
theorem sublinear_sep_log_energy_on {B : ℂ → Matrix (Fin 2) (Fin 2) ℝ} {w φ : ℂ → ℝ}
    {U S : Set ℂ} {lam Λ : ℝ} (openU : IsOpen U) (positiveLam : 0 < lam)
    (continuousB : ∀ i j, ContinuousOn (fun z => B z i j) U)
    (coercive : ∀ z ∈ U, ∀ ξ : Fin 2 → ℝ, lam * (ξ 0 ^ 2 + ξ 1 ^ 2) ≤ (B z *ᵥ ξ) ⬝ᵥ ξ)
    (bounded : ∀ z ∈ U, ∀ i j, |B z i j| ≤ Λ)
    (smooth : ∀ z ∈ U, ContDiffAt ℝ ∞ w z) (positive : ∀ z ∈ U, 0 < w z)
    (weak : IsPlanarDivergenceWeakSolution B w U)
    (hφ : ContDiff ℝ ∞ φ) (compact : HasCompactSupport φ) (support : tsupport φ ⊆ U)
    (measurableS : MeasurableSet S) (one : ∀ z ∈ S, φ z = 1) :
    ∫ z in S, sublinearSepGradSq w z / w z ^ 2 ≤
      16 * Λ ^ 2 / lam ^ 2 * ∫ z, sublinearSepGradSq φ z := by
  have total := sublinear_sep_log_energy openU positiveLam continuousB coercive bounded smooth
    positive weak hφ compact support
  have cpt : IsCompact (tsupport φ) := compact
  have wcont : ContinuousOn w U := fun z hz => (smooth z hz).continuousAt.continuousWithinAt
  have dw : ∀ z ∈ U, ∀ d : ℂ, ContinuousAt (fun y => fderiv ℝ w y d) z := fun z hz d =>
    ((smooth z hz).fderiv_right (m := 1) (by simp)).continuousAt.clm_apply continuousAt_const
  have intG : Integrable (fun z => φ z ^ 2 * sublinearSepGradSq w z / w z ^ 2) := by
    refine planarDivergence_integrable_of_continuousOn openU cpt support ?_ ?_
    · refine ((hφ.continuous.continuousOn.pow 2).mul ?_).div (wcont.pow 2)
        (fun z hz => pow_ne_zero 2 (positive z hz).ne')
      exact fun z hz => (((dw z hz 1).pow 2).add ((dw z hz Complex.I).pow 2)).continuousWithinAt
    · intro z hz
      rw [image_eq_zero_of_notMem_tsupport hz]
      simp
  have nonneg : ∀ z, 0 ≤ φ z ^ 2 * sublinearSepGradSq w z / w z ^ 2 := fun z =>
    div_nonneg (mul_nonneg (sq_nonneg _) (sublinear_sep_gradSq_nonneg w z)) (sq_nonneg _)
  calc ∫ z in S, sublinearSepGradSq w z / w z ^ 2
      = ∫ z in S, φ z ^ 2 * sublinearSepGradSq w z / w z ^ 2 := by
        refine setIntegral_congr_fun measurableS fun z hz => ?_
        simp only [one z hz, one_pow, one_mul]
    _ ≤ ∫ z, φ z ^ 2 * sublinearSepGradSq w z / w z ^ 2 :=
        setIntegral_le_integral intG (Eventually.of_forall nonneg)
    _ ≤ 16 * Λ ^ 2 / lam ^ 2 * ∫ z, sublinearSepGradSq φ z := total

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.sublinear_sep_gradSq_log
#print axioms TwoAxisHelicoid.sublinear_sep_log_energy_pointwise
#print axioms TwoAxisHelicoid.sublinear_sep_log_energy
#print axioms TwoAxisHelicoid.sublinear_sep_log_energy_on
