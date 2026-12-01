import TwoAxisHelicoid.PStarSurfaceSturm
import TwoAxisHelicoid.PStarLemmaD
import TwoAxisHelicoid.IntrinsicJacobiPullback
import TwoAxisHelicoid.Vendor.Plateau.Geometry.Connection.ChartBridge.Scalar.Gradient
import TwoAxisHelicoid.Vendor.Plateau.Bundle.PartialMfderiv.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# PStar Surface Bridge, Module 2C: `C^∞` Intrinsic Product Cutoff & Gradient Bounds on `(M, g)`

Constructs a genuinely **`ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞` (`C^∞` smooth)** intrinsic product cutoff
`χ(q) = ∏ i, (1 - η_i(q))` directly on `(M, g)` using `Real.smoothTransition` on squared normal
radius `‖w‖²` (smooth at the origin without regularization, requiring zero `C¹ → C^∞` mollification
when plugging `φ * ψ * χ` into `intrinsicJacobiEnergy`):

1. `pstarSmoothTransBound`, `pstar_abs_deriv_smoothTransition_le`
2. `pstarSmoothRadialBump`: `C^∞` radial bump on `ℂ` equal to `1` on `‖w‖ ≤ 9/4 ρ'`, `0` on
   `‖w‖ ≥ 11/4 ρ'`, with radial gradient bound `|c| * ‖w‖ ≤ (11 / 5 * pstarSmoothTransBound) / ρ'`.
3. `pstarSmoothBallBump`: `C^∞` bump on `(M, g)` supported inside `ℬ_{3 ρ'}(y)` with pointwise
   `normGradSqFun g η q ≤ (11 / 5 * pstarSmoothTransBound / ρ') ^ 2` via the Gauss lemma.
4. `pstar_normGradSqFun_mul_le_weighted` & `pstar_normGradSqFun_finset_sum_le`:
   weighted product rule and Cauchy–Schwarz for `normGradSqFun g` on any smooth Riemannian surface.
5. `pstarSmoothProductCutoff`: `C^∞` product cutoff `∏ i, (1 - η_i)`, `0 ≤ χ ≤ 1`,
   `tsupport χ` disjoint from `⋃ i, ℬ̄_{2 ρ_i}(y_i)`, `{χ < 1} ⊆ ⋃ i, ℬ_{3 ρ_i}(y_i)`,
   pointwise `normGradSqFun g χ q ≤ m * ∑ i, normGradSqFun g (η i) q`, and global `L²` Dirichlet
   energy bound.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
section PStarSurfaceCutoff

open Set Function Bundle Manifold Complex Filter Metric MeasureTheory Topology InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Geometry.Operator
  DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis
open scoped Manifold ContDiff Topology ENNReal TwoAxisHelicoid.PlateauOperators RealInnerProductSpace
open scoped Classical

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-! ## 1. Universal derivative bound for `Real.smoothTransition` and `C^∞` radial bump on `ℂ` -/

/-- Universal upper bound `M ≥ 1` on `|deriv Real.smoothTransition t|` over all `t : ℝ`. -/
def pstarSmoothTransBound : ℝ :=
  max 1 (sSup ((fun t => |deriv Real.smoothTransition t|) '' Icc (0 : ℝ) 1))

theorem pstarSmoothTransBound_ge_one : 1 ≤ pstarSmoothTransBound :=
  le_max_left _ _

theorem pstarSmoothTransBound_pos : 0 < pstarSmoothTransBound :=
  lt_of_lt_of_le zero_lt_one pstarSmoothTransBound_ge_one

theorem pstar_abs_deriv_smoothTransition_le (t : ℝ) :
    |deriv Real.smoothTransition t| ≤ pstarSmoothTransBound := by
  have hcont : Continuous (fun s => |deriv Real.smoothTransition s|) :=
    ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).continuous_deriv le_rfl).abs
  have hbdd : BddAbove ((fun s => |deriv Real.smoothTransition s|) '' Icc (0 : ℝ) 1) :=
    isCompact_Icc.bddAbove_image hcont.continuousOn
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · exact (le_csSup hbdd ⟨t, ht, rfl⟩).trans (le_max_right _ _)
  · have hzero : deriv Real.smoothTransition t = 0 := by
      rcases not_and_or.mp ht with hlt | hgt
      · push Not at hlt
        have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
          filter_upwards [isOpen_Iio.mem_nhds hlt] with s hs
          exact Real.smoothTransition.zero_of_nonpos hs.le
        rw [hev.deriv_eq, deriv_const]
      · push Not at hgt
        have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
          filter_upwards [isOpen_Ioi.mem_nhds hgt] with s hs
          exact Real.smoothTransition.one_of_one_le hs.le
        rw [hev.deriv_eq, deriv_const]
    rw [hzero, abs_zero]
    exact pstarSmoothTransBound_pos.le

/-- `C^∞` smooth radial bump on `ℂ` using squared norm `‖w‖²`:
`= 1` for `‖w‖ ≤ (9 / 4) * ρ'`, `= 0` for `‖w‖ ≥ (11 / 4) * ρ'`. -/
def pstarSmoothRadialBump (ρ' : ℝ) (w : ℂ) : ℝ :=
  Real.smoothTransition (((11 / 4 * ρ') ^ 2 - ‖w‖ ^ 2) / ((5 / 2) * ρ' ^ 2))

theorem pstarSmoothRadialBump_smooth (ρ' : ℝ) :
    ContDiff ℝ ∞ (pstarSmoothRadialBump ρ') := by
  unfold pstarSmoothRadialBump
  have hnormSq : ContDiff ℝ ∞ (fun w : ℂ => ‖w‖ ^ 2) := by
    have heq : (fun w : ℂ => ‖w‖ ^ 2) = fun w : ℂ => ⟪w, w⟫ :=
      funext fun w => (real_inner_self_eq_norm_sq w).symm
    rw [heq]
    exact contDiff_id.inner ℝ contDiff_id
  exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub hnormSq).div_const _)

theorem pstarSmoothRadialBump_bounds (ρ' : ℝ) (w : ℂ) :
    0 ≤ pstarSmoothRadialBump ρ' w ∧ pstarSmoothRadialBump ρ' w ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem pstarSmoothRadialBump_eq_one {ρ' : ℝ} (hρ' : 0 < ρ') {w : ℂ} (hw : ‖w‖ ≤ 9 / 4 * ρ') :
    pstarSmoothRadialBump ρ' w = 1 := by
  unfold pstarSmoothRadialBump
  apply Real.smoothTransition.one_of_one_le
  rw [one_le_div (by positivity)]
  have hsq : ‖w‖ ^ 2 ≤ (9 / 4 * ρ') ^ 2 := pow_le_pow_left₀ (norm_nonneg w) hw 2
  nlinarith only [hsq, hρ']

theorem pstarSmoothRadialBump_eq_zero {ρ' : ℝ} (hρ' : 0 < ρ') {w : ℂ} (hw : 11 / 4 * ρ' ≤ ‖w‖) :
    pstarSmoothRadialBump ρ' w = 0 := by
  unfold pstarSmoothRadialBump
  apply Real.smoothTransition.zero_of_nonpos
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  have hsq : (11 / 4 * ρ') ^ 2 ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ (by positivity) hw 2
  linarith only [hsq]

/-- Universal gradient constant `C_tr := 11 / 5 * pstarSmoothTransBound` for `pstarSmoothRadialBump`. -/
def pstarSmoothBumpGradConst : ℝ := (11 / 5) * pstarSmoothTransBound

theorem pstarSmoothBumpGradConst_pos : 0 < pstarSmoothBumpGradConst := by
  unfold pstarSmoothBumpGradConst; linarith only [pstarSmoothTransBound_pos]

/-- Exact radial differential of `pstarSmoothRadialBump ρ'` at `w ∈ ℂ`. -/
theorem pstarSmoothRadialBump_hasFDerivAt {ρ' : ℝ} (hρ' : 0 < ρ') (w : ℂ) :
    ∃ c : ℝ, HasFDerivAt (pstarSmoothRadialBump ρ') (c • innerSL ℝ w) w ∧
      |c| * ‖w‖ ≤ pstarSmoothBumpGradConst / ρ' := by
  set arg : ℝ := ((11 / 4 * ρ') ^ 2 - ‖w‖ ^ 2) / ((5 / 2) * ρ' ^ 2) with harg_def
  set d0 : ℝ := deriv Real.smoothTransition arg with hd0_def
  set c : ℝ := (-2 * d0) / ((5 / 2) * ρ' ^ 2) with hc_def
  have hnormSq : HasFDerivAt (fun z : ℂ => ‖z‖ ^ 2) ((2 : ℝ) • innerSL ℝ w) w := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hrem : (fun h : ℂ => ‖w + h‖ ^ 2 - ‖w‖ ^ 2 - ((2 : ℝ) • innerSL ℝ w) h) =
        fun h : ℂ => ‖h‖ ^ 2 := by
      funext h
      rw [norm_add_sq_real]
      simp only [_root_.smul_apply, innerSL_apply_apply, smul_eq_mul]
      ring
    rw [hrem, Asymptotics.isLittleO_iff]
    intro ε hε
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hε] with h hh
    rw [mem_ball_zero_iff] at hh
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)
  have hinner : HasFDerivAt (fun z : ℂ => ((11 / 4 * ρ') ^ 2 - ‖z‖ ^ 2) / ((5 / 2) * ρ' ^ 2))
      (((-2) / ((5 / 2) * ρ' ^ 2)) • innerSL ℝ w) w := by
    have h1 := ((hasFDerivAt_const ((11 / 4 * ρ') ^ 2) w).sub hnormSq).const_smul (((5 / 2) * ρ' ^ 2)⁻¹)
    have hfeq : (fun z : ℂ => ((11 / 4 * ρ') ^ 2 - ‖z‖ ^ 2) / ((5 / 2) * ρ' ^ 2)) =
        fun z : ℂ => ((5 / 2) * ρ' ^ 2)⁻¹ • (((11 / 4 * ρ') ^ 2) - ‖z‖ ^ 2) := by
      funext z; simp only [smul_eq_mul, div_eq_inv_mul]
    rw [hfeq]
    convert h1 using 1
    ext v
    simp only [_root_.smul_apply, zero_sub, _root_.neg_apply, innerSL_apply_apply, smul_eq_mul]
    ring
  have htr : HasDerivAt Real.smoothTransition d0 arg :=
    ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable (by simp) arg).hasDerivAt
  have hcomp := htr.comp_hasFDerivAt w hinner
  have hlin : d0 • (((-2) / ((5 / 2) * ρ' ^ 2)) • innerSL ℝ w) = c • innerSL ℝ w := by
    rw [smul_smul, hc_def]; congr 1; ring
  rw [hlin] at hcomp
  refine ⟨c, hcomp, ?_⟩
  by_cases hbig : 11 / 4 * ρ' < ‖w‖
  · have harg_neg : arg < 0 := by
      rw [harg_def]
      apply div_neg_of_neg_of_pos _ (by positivity)
      have hsq : (11 / 4 * ρ') ^ 2 < ‖w‖ ^ 2 := by nlinarith only [hbig, hρ']
      linarith only [hsq]
    have hd0_zero : d0 = 0 := by
      have hev : Real.smoothTransition =ᶠ[𝓝 arg] fun _ => (0 : ℝ) := by
        filter_upwards [isOpen_Iio.mem_nhds harg_neg] with s hs
        exact Real.smoothTransition.zero_of_nonpos hs.le
      rw [hd0_def, hev.deriv_eq, deriv_const]
    rw [hc_def, hd0_zero, mul_zero, zero_div, abs_zero, zero_mul]
    exact div_nonneg pstarSmoothBumpGradConst_pos.le hρ'.le
  · push Not at hbig
    have hd0_le : |d0| ≤ pstarSmoothTransBound := pstar_abs_deriv_smoothTransition_le arg
    have hc_abs : |c| = (4 / 5) * |d0| / ρ' ^ 2 := by
      rw [hc_def, abs_div, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (by positivity : (0 : ℝ) < (5 / 2) * ρ' ^ 2)]
      field_simp [hρ'.ne']
      ring
    rw [hc_abs]
    have h1 : (4 / 5) * |d0| / ρ' ^ 2 * ‖w‖ ≤ (4 / 5) * pstarSmoothTransBound / ρ' ^ 2 * (11 / 4 * ρ') := by
      have hfac : (4 / 5) * |d0| / ρ' ^ 2 ≤ (4 / 5) * pstarSmoothTransBound / ρ' ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd0_le (by norm_num)) (sq_nonneg ρ')
      exact mul_le_mul hfac hbig (norm_nonneg w)
        (div_nonneg (mul_nonneg (by norm_num) pstarSmoothTransBound_pos.le) (sq_nonneg ρ'))
    refine h1.trans_eq ?_
    unfold pstarSmoothBumpGradConst
    field_simp [hρ'.ne']

/-! ## 2. Intrinsic Riemannian gradient norm inequalities (`normGradSqFun`) -/

section MetricGradientAlgebra

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]

/-- Identifying `gradFun g f x` by testing against every tangent vector `v`. -/
theorem pstar_gradFun_eq_of_inner (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {f : M → ℝ} {x : M}
    {v₀ : TangentSpace 𝓘(ℝ,ℂ) x}
    (h : ∀ v : TangentSpace 𝓘(ℝ,ℂ) x, g.inner x v₀ v = mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) f x v) :
    gradFun (I := 𝓘(ℝ,ℂ)) g f x = v₀ :=
  (gradFun_unique (I := 𝓘(ℝ,ℂ)) g f h).symm

/-- Product rule for `gradFun` of real-valued functions on a complex surface `M`. -/
theorem pstar_gradFun_mul (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {f₁ f₂ : M → ℝ} {x : M}
    (hf₁ : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) f₁ x)
    (hf₂ : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) f₂ x) :
    gradFun (I := 𝓘(ℝ,ℂ)) g (fun q => f₁ q * f₂ q) x =
      f₂ x • gradFun (I := 𝓘(ℝ,ℂ)) g f₁ x + f₁ x • gradFun (I := 𝓘(ℝ,ℂ)) g f₂ x := by
  apply pstar_gradFun_eq_of_inner g
  intro v
  change g.inner x (f₂ x • gradFun (I := 𝓘(ℝ,ℂ)) g f₁ x + f₁ x • gradFun (I := 𝓘(ℝ,ℂ)) g f₂ x) v =
    mvfderiv (I := 𝓘(ℝ,ℂ)) (fun q => f₁ q * f₂ q) x v
  rw [map_add, _root_.add_apply, map_smul, map_smul, _root_.smul_apply, _root_.smul_apply,
    gradFun_metricDual_mvfderiv, gradFun_metricDual_mvfderiv, mvfderiv_mul_at (I := 𝓘(ℝ,ℂ)) v hf₁ hf₂]
  simp only [smul_eq_mul]
  ring

/-- Weighted triangle inequality for `g.inner x` on `TangentSpace 𝓘(ℝ,ℂ) x`:
`t ‖u + v‖² ≤ t (1 + t) ‖u‖² + (1 + t) ‖v‖²` for every `t : ℝ`. -/
theorem pstar_metric_inner_add_le_weighted (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (x : M)
    (u v : TangentSpace 𝓘(ℝ,ℂ) x) (t : ℝ) :
    t * g.inner x (u + v) (u + v) ≤
      t * (1 + t) * g.inner x u u + (1 + t) * g.inner x v v := by
  have hnn : 0 ≤ g.inner x (t • u - v) (t • u - v) := by
    by_cases h0 : t • u - v = 0
    · rw [h0, map_zero]
    · exact (g.pos x _ h0).le
  have hsymm : g.inner x v u = g.inner x u v := g.symm x v u
  have hexp1 : g.inner x (u + v) (u + v) = g.inner x u u + 2 * g.inner x u v + g.inner x v v := by
    simp only [map_add, _root_.add_apply, hsymm]; ring
  have hexp2 : g.inner x (t • u - v) (t • u - v) =
      t ^ 2 * g.inner x u u - 2 * t * g.inner x u v + g.inner x v v := by
    simp only [map_sub, map_smul, _root_.sub_apply, _root_.smul_apply, smul_eq_mul, hsymm]; ring
  rw [hexp1]; rw [hexp2] at hnn
  linarith only [hnn]

/-- Cauchy–Schwarz sum bound in `(TangentSpace 𝓘(ℝ,ℂ) x, g.inner x)`:
`‖∑ i ∈ S, v i‖² ≤ S.card * ∑ i ∈ S, ‖v i‖²`. -/
theorem pstar_metric_inner_finset_sum_le (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (x : M)
    {ι : Type*} (S : Finset ι) (v : ι → TangentSpace 𝓘(ℝ,ℂ) x) :
    g.inner x (∑ i ∈ S, v i) (∑ i ∈ S, v i) ≤
      (S.card : ℝ) * ∑ i ∈ S, g.inner x (v i) (v i) := by
  have hnn : ∀ w : TangentSpace 𝓘(ℝ,ℂ) x, 0 ≤ g.inner x w w := fun w => by
    by_cases h0 : w = 0
    · rw [h0, map_zero]
    · exact (g.pos x w h0).le
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, map_zero, Finset.card_empty, Nat.cast_zero, mul_zero]
    exact le_rfl
  | insert j S hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
    rcases Nat.eq_zero_or_pos S.card with h0 | hpos
    · have hS : S = ∅ := Finset.card_eq_zero.mp h0
      subst hS
      simp only [Finset.sum_empty, add_zero, Finset.card_empty, zero_add, Nat.cast_one, one_mul]
      exact le_rfl
    · have hn : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hpos
      have key := pstar_metric_inner_add_le_weighted g x (v j) (∑ i ∈ S, v i) (S.card : ℝ)
      have ih' := mul_le_mul_of_nonneg_left ih (by positivity : (0 : ℝ) ≤ 1 + (S.card : ℝ))
      have hsum_nn : 0 ≤ ∑ i ∈ S, g.inner x (v i) (v i) := Finset.sum_nonneg fun i _ => hnn (v i)
      have hstep : (S.card : ℝ) * g.inner x (v j + ∑ i ∈ S, v i) (v j + ∑ i ∈ S, v i) ≤
          (S.card : ℝ) * (((S.card : ℝ) + 1) *
            (g.inner x (v j) (v j) + ∑ i ∈ S, g.inner x (v i) (v i))) := by
        nlinarith only [key, ih', hnn (v j), hsum_nn]
      have hdiv := le_of_mul_le_mul_left hstep hn
      push_cast
      linarith only [hdiv]

/-- Weighted Leibniz gradient inequality for `f₁ * f₂` on `(M, g)`:
for any `t > 0`, `|∇(f₁ f₂)|² ≤ (1 + t) f₂² |∇f₁|² + (1 + 1/t) f₁² |∇f₂|²`. -/
theorem pstar_normGradSqFun_mul_le_weighted (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    {f₁ f₂ : M → ℝ} {x : M}
    (hf₁ : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) f₁ x)
    (hf₂ : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) f₂ x)
    {t : ℝ} (ht : 0 < t) :
    normGradSqFun (I := 𝓘(ℝ,ℂ)) g (fun q => f₁ q * f₂ q) x ≤
      (1 + t) * f₂ x ^ 2 * normGradSqFun (I := 𝓘(ℝ,ℂ)) g f₁ x +
      (1 + 1 / t) * f₁ x ^ 2 * normGradSqFun (I := 𝓘(ℝ,ℂ)) g f₂ x := by
  have hgrad : gradFun (I := 𝓘(ℝ,ℂ)) g (fun q => f₁ q * f₂ q) x =
      f₂ x • gradFun (I := 𝓘(ℝ,ℂ)) g f₁ x + f₁ x • gradFun (I := 𝓘(ℝ,ℂ)) g f₂ x :=
    pstar_gradFun_mul g hf₁ hf₂
  rw [normGradSqFun_def, hgrad]
  have hkey := pstar_metric_inner_add_le_weighted g x
    (f₂ x • gradFun (I := 𝓘(ℝ,ℂ)) g f₁ x) (f₁ x • gradFun (I := 𝓘(ℝ,ℂ)) g f₂ x) t
  have hsm1 : g.inner x (f₂ x • gradFun (I := 𝓘(ℝ,ℂ)) g f₁ x) (f₂ x • gradFun (I := 𝓘(ℝ,ℂ)) g f₁ x) =
      f₂ x ^ 2 * normGradSqFun (I := 𝓘(ℝ,ℂ)) g f₁ x := by
    simp only [map_smul, _root_.smul_apply, smul_eq_mul, normGradSqFun_def]; ring
  have hsm2 : g.inner x (f₁ x • gradFun (I := 𝓘(ℝ,ℂ)) g f₂ x) (f₁ x • gradFun (I := 𝓘(ℝ,ℂ)) g f₂ x) =
      f₁ x ^ 2 * normGradSqFun (I := 𝓘(ℝ,ℂ)) g f₂ x := by
    simp only [map_smul, _root_.smul_apply, smul_eq_mul, normGradSqFun_def]; ring
  rw [hsm1, hsm2] at hkey
  have hdiv := (le_div_iff₀' ht).mpr hkey
  refine hdiv.trans_eq ?_
  field_simp [ht.ne']
  ring

/-- Symmetric Leibniz gradient inequality: `|∇(f₁ f₂)|² ≤ 2 f₂² |∇f₁|² + 2 f₁² |∇f₂|²`. -/
theorem pstar_normGradSqFun_mul_le (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    {f₁ f₂ : M → ℝ} {x : M}
    (hf₁ : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) f₁ x)
    (hf₂ : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) f₂ x) :
    normGradSqFun (I := 𝓘(ℝ,ℂ)) g (fun q => f₁ q * f₂ q) x ≤
      2 * f₂ x ^ 2 * normGradSqFun (I := 𝓘(ℝ,ℂ)) g f₁ x +
      2 * f₁ x ^ 2 * normGradSqFun (I := 𝓘(ℝ,ℂ)) g f₂ x := by
  have h := pstar_normGradSqFun_mul_le_weighted g hf₁ hf₂ zero_lt_one
  norm_num at h
  exact h

end MetricGradientAlgebra

/-! ## 3. `C^∞` single ball bump & `C^∞` product cutoff on `(M, g)` -/

section SmoothBallBump

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]

/-- `C^∞` smooth intrinsic radial bump supported in the normal chart `Φy` of radius `4 ρ'`. -/
def pstarSmoothSingleBump (Φy : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ M ∞) (ρ' : ℝ) (q : M) : ℝ :=
  if q ∈ Φy.target then pstarSmoothRadialBump ρ' (Φy.symm q) else 0

/-- Complete properties of a single `C^∞` intrinsic radial bump on `(M, g)`:
smoothness `C^∞`, `[0, 1]` bounds, `= 1` on `ℬ_{9/4 ρ'}(y)`, `= 0` outside `ℬ_{11/4 ρ'}(y)`,
`tsupport ⊆ ℬ_{3 ρ'}(y)`, and exact pointwise gradient bound
`normGradSqFun g η q ≤ (pstarSmoothBumpGradConst / ρ') ^ 2`. -/
theorem pstar_smoothSingleBump_properties [T2Space M] [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)]
    [PreconnectedSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (y : M) {ρ' : ℝ} (hρ' : 0 < ρ')
    (domainY : ∀ w ∈ ball (0 : ℂ) (4 * ρ'), normalFrame g y w ∈ expDomain g y)
    (normalY : IsNormalIntrinsicBall g y (4 * ρ'))
    (Φy : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ M ∞)
    (hΦsrc : Φy.source = ball (0 : ℂ) (4 * ρ'))
    (hΦcoe : (Φy : ℂ → M) = framedExpMap g y)
    (hΦtgt : Φy.target = {q | riemannianEDistOf g y q < ENNReal.ofReal (4 * ρ')}) :
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ (pstarSmoothSingleBump Φy ρ') ∧
    (∀ q, 0 ≤ pstarSmoothSingleBump Φy ρ' q ∧ pstarSmoothSingleBump Φy ρ' q ≤ 1) ∧
    (∀ q, riemannianEDistOf g y q < ENNReal.ofReal (9 / 4 * ρ') →
      pstarSmoothSingleBump Φy ρ' q = 1) ∧
    (∀ q, ENNReal.ofReal (11 / 4 * ρ') < riemannianEDistOf g y q →
      pstarSmoothSingleBump Φy ρ' q = 0) ∧
    (tsupport (pstarSmoothSingleBump Φy ρ') ⊆
      {q | riemannianEDistOf g y q < ENNReal.ofReal (3 * ρ')}) ∧
    (∀ q, normGradSqFun (I := 𝓘(ℝ,ℂ)) g (pstarSmoothSingleBump Φy ρ') q ≤
      (pstarSmoothBumpGradConst / ρ') ^ 2) := by
  have hbounds : ∀ q, 0 ≤ pstarSmoothSingleBump Φy ρ' q ∧ pstarSmoothSingleBump Φy ρ' q ≤ 1 := by
    intro q; dsimp only [pstarSmoothSingleBump]; split_ifs
    · exact pstarSmoothRadialBump_bounds ρ' _
    · norm_num
  have heq1 : ∀ q, riemannianEDistOf g y q < ENNReal.ofReal (9 / 4 * ρ') →
      pstarSmoothSingleBump Φy ρ' q = 1 := by
    intro q hq
    have ht : q ∈ Φy.target := by
      rw [hΦtgt]; exact lt_of_lt_of_le hq (ENNReal.ofReal_le_ofReal (by linarith only [hρ']))
    dsimp only [pstarSmoothSingleBump]; simp only [ht, ↓reduceIte]
    have hwsrc : Φy.symm q ∈ ball (0 : ℂ) (4 * ρ') := hΦsrc ▸ Φy.map_target ht
    have hΦw : framedExpMap g y (Φy.symm q) = q := by
      rw [← hΦcoe]; exact Φy.toPartialEquiv.right_inv ht
    have hnorm : ‖Φy.symm q‖ < 9 / 4 * ρ' := by
      have hd := normalY.distance _ hwsrc
      rw [hΦw] at hd; rw [hd] at hq
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hq
    exact pstarSmoothRadialBump_eq_one hρ' hnorm.le
  have heq0 : ∀ q, ENNReal.ofReal (11 / 4 * ρ') < riemannianEDistOf g y q →
      pstarSmoothSingleBump Φy ρ' q = 0 := by
    intro q hq
    dsimp only [pstarSmoothSingleBump]; split_ifs with ht
    · have hwsrc : Φy.symm q ∈ ball (0 : ℂ) (4 * ρ') := hΦsrc ▸ Φy.map_target ht
      have hΦw : framedExpMap g y (Φy.symm q) = q := by
        rw [← hΦcoe]; exact Φy.toPartialEquiv.right_inv ht
      have hnorm : 11 / 4 * ρ' ≤ ‖Φy.symm q‖ := by
        have hd := normalY.distance _ hwsrc
        rw [hΦw] at hd; rw [hd] at hq
        exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mp hq).le
      exact pstarSmoothRadialBump_eq_zero hρ' hnorm
    · rfl
  have hOpenFar : IsOpen {q | ENNReal.ofReal (11 / 4 * ρ') < riemannianEDistOf g y q} := by
    have hcompl : {q | ENNReal.ofReal (11 / 4 * ρ') < riemannianEDistOf g y q} =
        {q | riemannianEDistOf g y q ≤ ENNReal.ofReal (11 / 4 * ρ')}ᶜ := by
      ext q; simp [not_le]
    rw [hcompl]
    exact (intrinsic_surface_closed_ball_isClosed g y (by positivity)).isOpen_compl
  have hsm : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ (pstarSmoothSingleBump Φy ρ') := by
    intro q
    by_cases ht : q ∈ Φy.target
    · have hev : pstarSmoothSingleBump Φy ρ' =ᶠ[𝓝 q] fun x => pstarSmoothRadialBump ρ' (Φy.symm x) := by
        filter_upwards [Φy.open_target.mem_nhds ht] with x hx
        dsimp only [pstarSmoothSingleBump]; simp only [hx, ↓reduceIte]
      have hsymm : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (Φy.symm : M → ℂ) q :=
        Φy.contMDiffOn_invFun.contMDiffAt (Φy.open_target.mem_nhds ht)
      exact (((pstarSmoothRadialBump_smooth ρ').contMDiff.contMDiffAt.comp q hsymm).congr_of_eventuallyEq
        hev).contMDiffWithinAt
    · have hfar : ENNReal.ofReal (11 / 4 * ρ') < riemannianEDistOf g y q := by
        rw [hΦtgt] at ht
        have hge : ENNReal.ofReal (4 * ρ') ≤ riemannianEDistOf g y q := not_lt.mp ht
        exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith only [hρ'])) hge
      have hev : pstarSmoothSingleBump Φy ρ' =ᶠ[𝓝 q] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (hOpenFar.mem_nhds hfar) fun x hx => heq0 x hx
      exact (contMDiffAt_const.congr_of_eventuallyEq hev).contMDiffWithinAt
  have htsupp : tsupport (pstarSmoothSingleBump Φy ρ') ⊆
      {q | riemannianEDistOf g y q < ENNReal.ofReal (3 * ρ')} := by
    intro q hqt
    by_contra hge
    have hge' : ENNReal.ofReal (3 * ρ') ≤ riemannianEDistOf g y q := not_lt.mp hge
    have hfar : ENNReal.ofReal (11 / 4 * ρ') < riemannianEDistOf g y q :=
      lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith only [hρ'])) hge'
    have hev : pstarSmoothSingleBump Φy ρ' =ᶠ[𝓝 q] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (hOpenFar.mem_nhds hfar) fun x hx => heq0 x hx
    exact (notMem_tsupport_iff_eventuallyEq.mpr hev) hqt
  have hgrad : ∀ q, normGradSqFun (I := 𝓘(ℝ,ℂ)) g (pstarSmoothSingleBump Φy ρ') q ≤
      (pstarSmoothBumpGradConst / ρ') ^ 2 := by
    intro q
    by_cases ht : q ∈ Φy.target
    · set w : ℂ := Φy.symm q with hw_def
      have hwsrc : w ∈ ball (0 : ℂ) (4 * ρ') := hΦsrc ▸ Φy.map_target ht
      have hdomW : normalFrame g y w ∈ expDomain g y := domainY w hwsrc
      have hΦw' : Φy w = q := Φy.toPartialEquiv.right_inv ht
      obtain ⟨c, hfc, hcb⟩ := pstarSmoothRadialBump_hasFDerivAt hρ' w
      have hmdΦ : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Φy : ℂ → M) w :=
        (Φy.contMDiffOn_toFun.contMDiffAt (Φy.open_source.mem_nhds (Φy.map_target ht))).mdifferentiableAt (by simp)
      have hmdSymm : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Φy.symm : M → ℂ) q :=
        (Φy.contMDiffOn_invFun.contMDiffAt (Φy.open_target.mem_nhds ht)).mdifferentiableAt (by simp)
      -- Eliminate casts by working directly at `Φy w` via a general statement over `q' = Φy w`.
      suffices h_at : normGradSqFun (I := 𝓘(ℝ,ℂ)) g (pstarSmoothSingleBump Φy ρ') (Φy w) ≤
          (pstarSmoothBumpGradConst / ρ') ^ 2 by rwa [hΦw'] at h_at
      have ht' : Φy w ∈ Φy.target := hΦw'.symm ▸ ht
      have hmdSymm' : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Φy.symm : M → ℂ) (Φy w) :=
        (Φy.contMDiffOn_invFun.contMDiffAt (Φy.open_target.mem_nhds ht')).mdifferentiableAt (by simp)
      have hsymm_w : Φy.symm (Φy w) = w := Φy.toPartialEquiv.left_inv (Φy.map_target ht)
      let v₀ : TangentSpace 𝓘(ℝ,ℂ) (Φy w) := mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Φy : ℂ → M) w (c • w)
      have hcomp_id : (Φy : ℂ → M) ∘ Φy.symm =ᶠ[𝓝 (Φy w)] id := by
        filter_upwards [Φy.open_target.mem_nhds ht'] with x hx
        exact Φy.toPartialEquiv.right_inv hx
      have hmf_inv : ∀ v : TangentSpace 𝓘(ℝ,ℂ) (Φy w),
          mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Φy : ℂ → M) w
            (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Φy.symm : M → ℂ) (Φy w) v) = v := by
        intro v
        have hmdΦ' : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Φy : ℂ → M) (Φy.symm (Φy w)) :=
          hsymm_w.symm ▸ hmdΦ
        have hc := mfderiv_comp (Φy w) hmdΦ' hmdSymm'
        have hid := hcomp_id.mfderiv_eq (I := 𝓘(ℝ,ℂ)) (I' := 𝓘(ℝ,ℂ))
        rw [mfderiv_id, ContinuousLinearMap.comp_id] at hid
        have hv : ((tangentSpaceCast 𝓘(ℝ,ℂ) (Φy w) (Φy (Φy.symm (Φy w))) :
            TangentSpace 𝓘(ℝ,ℂ) (Φy w) →L[ℝ] TangentSpace 𝓘(ℝ,ℂ) (Φy (Φy.symm (Φy w)))) v) =
            mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Φy : ℂ → M) (Φy.symm (Φy w))
              (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Φy.symm : M → ℂ) (Φy w) v) :=
          congrArg (fun L : TangentSpace 𝓘(ℝ,ℂ) (Φy w) →L[ℝ]
              TangentSpace 𝓘(ℝ,ℂ) (((Φy : ℂ → M) ∘ Φy.symm) (Φy w)) => L v) (hid.symm.trans hc)
        have hmain : ∀ (z' : ℂ) (_ : z' = w) (u : ℂ),
            (tangentSpaceCast 𝓘(ℝ,ℂ) (Φy w) (Φy z') :
              TangentSpace 𝓘(ℝ,ℂ) (Φy w) →L[ℝ] TangentSpace 𝓘(ℝ,ℂ) (Φy z')) v =
              mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Φy : ℂ → M) z' u →
            mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Φy : ℂ → M) w u = v := by
          rintro z' rfl u h
          exact h.symm
        exact hmain (Φy.symm (Φy w)) hsymm_w (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Φy.symm : M → ℂ) (Φy w) v) hv
      have hpair : ∀ v : TangentSpace 𝓘(ℝ,ℂ) (Φy w),
          g.inner (Φy w) v₀ v = mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) (pstarSmoothSingleBump Φy ρ') (Φy w) v := by
        intro v
        set u : ℂ := mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Φy.symm : M → ℂ) (Φy w) v with hu_def
        have hv_eq : v = mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Φy : ℂ → M) w u := (hmf_inv v).symm
        have hinner_eq : g.inner (Φy w) v₀ v = c * ⟪w, u⟫ := by
          rw [hv_eq]
          dsimp only [v₀]
          rw [hΦcoe]
          have hg : hadamardMetricCoefficients g y w w u = ⟪w, u⟫ :=
            gauss_lemma_framedExpMap g y u hdomW
          change hadamardMetricCoefficients g y w (c • w) u = c * ⟪w, u⟫
          rw [map_smul, _root_.smul_apply, smul_eq_mul, hg]
        rw [hinner_eq]
        have hev : pstarSmoothSingleBump Φy ρ' =ᶠ[𝓝 (Φy w)] pstarSmoothRadialBump ρ' ∘ Φy.symm := by
          filter_upwards [Φy.open_target.mem_nhds ht'] with x hx
          dsimp only [pstarSmoothSingleBump]; simp only [hx, ↓reduceIte]; rfl
        have hmdR : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) (pstarSmoothRadialBump ρ') (Φy.symm (Φy w)) :=
          hsymm_w.symm ▸ hfc.differentiableAt.mdifferentiableAt
        have hchain := mfderiv_comp (Φy w) hmdR hmdSymm'
        have hstep : ∀ (z' : ℂ) (_ : z' = w),
            (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) (pstarSmoothRadialBump ρ') z' u : ℝ) =
              fderiv ℝ (pstarSmoothRadialBump ρ') w u := by
          rintro z' rfl
          exact congrArg (fun L : ℂ →L[ℝ] ℝ => L u) mfderiv_eq_fderiv
        have hderiv_val : (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) (pstarSmoothRadialBump ρ' ∘ Φy.symm) (Φy w) v : ℝ) =
            c * ⟪w, u⟫ := by
          have h1 := congrArg (fun L : TangentSpace 𝓘(ℝ,ℂ) (Φy w) →L[ℝ]
              TangentSpace 𝓘(ℝ,ℝ) ((pstarSmoothRadialBump ρ' ∘ Φy.symm) (Φy w)) => (L v : ℝ)) hchain
          have h2 : (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) (pstarSmoothRadialBump ρ') (Φy.symm (Φy w))
              (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Φy.symm : M → ℂ) (Φy w) v) : ℝ) =
              fderiv ℝ (pstarSmoothRadialBump ρ') w u := by
            rw [← hu_def]; exact hstep (Φy.symm (Φy w)) hsymm_w
          refine h1.trans (h2.trans ?_)
          rw [hfc.fderiv]
          simp only [_root_.smul_apply, innerSL_apply_apply, smul_eq_mul]
          rfl
        exact hderiv_val.symm.trans (by
          rw [hev.mfderiv_eq, hev.eq_of_nhds, ContinuousLinearMap.comp_apply]; rfl)
      have hgf : gradFun (I := 𝓘(ℝ,ℂ)) g (pstarSmoothSingleBump Φy ρ') (Φy w) = v₀ :=
        pstar_gradFun_eq_of_inner g hpair
      rw [normGradSqFun_def, hgf]
      have hself : g.inner (Φy w) v₀ v₀ = (c * ‖w‖) ^ 2 := by
        dsimp only [v₀]
        rw [hΦcoe]
        change hadamardMetricCoefficients g y w (c • w) (c • w) = (c * ‖w‖) ^ 2
        have hg : hadamardMetricCoefficients g y w w w = ⟪w, w⟫ :=
          gauss_lemma_framedExpMap g y w hdomW
        simp only [map_smul, _root_.smul_apply, smul_eq_mul, hg, real_inner_self_eq_norm_sq]
        ring
      rw [hself]
      have hsq : (|c| * ‖w‖) ^ 2 ≤ (pstarSmoothBumpGradConst / ρ') ^ 2 :=
        pow_le_pow_left₀ (by positivity) hcb 2
      have habs : (c * ‖w‖) ^ 2 = (|c| * ‖w‖) ^ 2 := by rw [mul_pow, mul_pow, sq_abs]
      linarith only [hsq, habs]
    · have hfar : ENNReal.ofReal (11 / 4 * ρ') < riemannianEDistOf g y q := by
        rw [hΦtgt] at ht
        have hge : ENNReal.ofReal (4 * ρ') ≤ riemannianEDistOf g y q := not_lt.mp ht
        exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith only [hρ'])) hge
      have hev : pstarSmoothSingleBump Φy ρ' =ᶠ[𝓝 q] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (hOpenFar.mem_nhds hfar) fun x hx => heq0 x hx
      have hzero : mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) (pstarSmoothSingleBump Φy ρ') q = 0 := by
        rw [hev.mfderiv_eq, mfderiv_const, ContinuousLinearMap.comp_zero]
      rw [normGradSqFun_eq_zero_iff.mpr hzero]
      exact sq_nonneg _
  exact ⟨hsm, hbounds, heq1, heq0, htsupp, hgrad⟩

/-- `C^∞` product cutoff `χ(q) = ∏ i, (1 - η i q)` directly on `M`. -/
def pstarSmoothProductCutoff {ι : Type*} [Fintype ι] (η : ι → M → ℝ) (q : M) : ℝ :=
  ∏ i, (1 - η i q)

omit [IsManifold 𝓘(ℝ,ℂ) ∞ M] in
theorem pstarSmoothProductCutoff_smooth {ι : Type*} [Fintype ι] {η : ι → M → ℝ}
    (hsm : ∀ i, ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ (η i)) :
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ (pstarSmoothProductCutoff η) := by
  unfold pstarSmoothProductCutoff
  have hprod : ∀ S : Finset ι, ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ (fun q => ∏ i ∈ S, (1 - η i q)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using contMDiff_const (c := (1 : ℝ))
    | insert a s ha ih =>
      have heq : (fun q => ∏ i ∈ insert a s, (1 - η i q)) =
          fun q => (1 - η a q) * ∏ i ∈ s, (1 - η i q) :=
        funext fun q => Finset.prod_insert ha
      rw [heq]
      exact (contMDiff_const.sub (hsm a)).mul ih
  exact hprod Finset.univ

omit [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] in
theorem pstarSmoothProductCutoff_bounds {ι : Type*} [Fintype ι] {η : ι → M → ℝ}
    (hb : ∀ i q, 0 ≤ η i q ∧ η i q ≤ 1) (q : M) :
    0 ≤ pstarSmoothProductCutoff η q ∧ pstarSmoothProductCutoff η q ≤ 1 := by
  unfold pstarSmoothProductCutoff
  exact ⟨Finset.prod_nonneg fun i _ => by linarith only [(hb i q).2],
    Finset.prod_le_one₀ (fun i _ => by linarith only [(hb i q).2])
      (fun i _ => by linarith only [(hb i q).1])⟩

omit [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] in
theorem pstarSmoothProductCutoff_lt_one {ι : Type*} [Fintype ι] {η : ι → M → ℝ} {q : M}
    (hlt : pstarSmoothProductCutoff η q < 1) : ∃ i, η i q ≠ 0 := by
  by_contra hnone
  have hall : ∀ i, η i q = 0 := fun i => by by_contra h; exact hnone ⟨i, h⟩
  have h1 : pstarSmoothProductCutoff η q = 1 := by
    unfold pstarSmoothProductCutoff
    exact Finset.prod_eq_one fun i _ => by rw [hall i, sub_zero]
  linarith only [hlt, h1]

omit [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] in
theorem pstarSmoothProductCutoff_not_mem_tsupport {ι : Type*} [Fintype ι] {η : ι → M → ℝ}
    {q : M} {i : ι} (hone : η i =ᶠ[𝓝 q] fun _ => 1) :
    q ∉ tsupport (pstarSmoothProductCutoff η) := by
  apply notMem_tsupport_iff_eventuallyEq.mpr
  filter_upwards [hone] with x hx
  unfold pstarSmoothProductCutoff
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hx, sub_self])

/-- **Pointwise Riemannian gradient bound for the `C^∞` product cutoff on `(M, g)`:**
`normGradSqFun g (pstarSmoothProductCutoff η) q ≤ m * ∑ i, normGradSqFun g (η i) q`
whenever at most `m` bumps satisfy `q ∈ tsupport (η i)`. -/
theorem pstarSmoothProductCutoff_normGradSq_le
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {ι : Type*} [Fintype ι]
    {η : ι → M → ℝ} (hsm : ∀ i, ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ (η i))
    (hb : ∀ i q, 0 ≤ η i q ∧ η i q ≤ 1)
    {m : ℕ} {q : M}
    (hmult : (Finset.univ.filter (fun i => q ∈ tsupport (η i))).card ≤ m) :
    normGradSqFun (I := 𝓘(ℝ,ℂ)) g (pstarSmoothProductCutoff η) q ≤
      (m : ℝ) * ∑ i, normGradSqFun (I := 𝓘(ℝ,ℂ)) g (η i) q := by
  -- Compute `gradFun g (∏ i ∈ S, (1 - η i)) q` by induction on `S`.
  have hgrad_prod : ∀ S : Finset ι,
      gradFun (I := 𝓘(ℝ,ℂ)) g (fun x => ∏ i ∈ S, (1 - η i x)) q =
        ∑ i ∈ S, (-∏ j ∈ S.erase i, (1 - η j q)) • gradFun (I := 𝓘(ℝ,ℂ)) g (η i) q := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      apply pstar_gradFun_eq_of_inner g
      intro v
      simp only [Finset.sum_empty, map_zero, _root_.zero_apply, Finset.prod_empty]
      exact (congrArg (fun L : TangentSpace 𝓘(ℝ,ℂ) q →L[ℝ] ℝ => L v) mfderiv_const).symm
    | insert a s ha ih =>
      have hfeq : (fun x => ∏ i ∈ insert a s, (1 - η i x)) =
          fun x => (1 - η a x) * ∏ i ∈ s, (1 - η i x) :=
        funext fun x => Finset.prod_insert ha
      have hmd_a : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) (fun x => 1 - η a x) q :=
        (contMDiff_const.sub (hsm a)).mdifferentiable (by simp) q
      have hmd_s : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) (fun x => ∏ i ∈ s, (1 - η i x)) q := by
        have hsm_all : ∀ t : Finset ι, ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ (fun x => ∏ i ∈ t, (1 - η i x)) := by
          intro t
          induction t using Finset.induction_on with
          | empty => simpa using contMDiff_const (c := (1 : ℝ))
          | insert b u hbu ihu =>
            have h1 : (fun x => ∏ i ∈ insert b u, (1 - η i x)) =
                fun x => (1 - η b x) * ∏ i ∈ u, (1 - η i x) := funext fun x => Finset.prod_insert hbu
            rw [h1]; exact (contMDiff_const.sub (hsm b)).mul ihu
        exact (hsm_all s).mdifferentiable (by simp) q
      have hgrad_1a : gradFun (I := 𝓘(ℝ,ℂ)) g (fun x => 1 - η a x) q =
          -gradFun (I := 𝓘(ℝ,ℂ)) g (η a) q := by
        rw [gradFun_sub (I := 𝓘(ℝ,ℂ)) g mdifferentiableAt_const ((hsm a).mdifferentiable (by simp) q),
          Connection.gradFun_const (I := 𝓘(ℝ,ℂ)) g 1 q, zero_sub]
      rw [hfeq, pstar_gradFun_mul g hmd_a hmd_s, hgrad_1a, ih, Finset.sum_insert ha, Finset.erase_insert ha]
      have herase : ∀ i ∈ s, (insert a s).erase i = insert a (s.erase i) := fun i hi =>
        Finset.erase_insert_of_ne (fun h => ha (h ▸ hi))
      have hsum_eq : ∑ i ∈ s, (-∏ j ∈ (insert a s).erase i, (1 - η j q)) • gradFun (I := 𝓘(ℝ,ℂ)) g (η i) q =
          (1 - η a q) • ∑ i ∈ s, (-∏ j ∈ s.erase i, (1 - η j q)) • gradFun (I := 𝓘(ℝ,ℂ)) g (η i) q := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [herase i hi, Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h)), smul_smul]
        congr 1; ring
      rw [hsum_eq, smul_neg, neg_smul]
  -- Restrict sum to active bumps `S = Finset.univ.filter (fun i => q ∈ tsupport (η i))`.
  set S : Finset ι := Finset.univ.filter (fun i => q ∈ tsupport (η i)) with hS_def
  let c : ι → ℝ := fun i => -∏ j ∈ Finset.univ.erase i, (1 - η j q)
  have hc1 : ∀ i : ι, c i ^ 2 ≤ 1 := fun i => by
    have h0 : 0 ≤ ∏ j ∈ Finset.univ.erase i, (1 - η j q) :=
      Finset.prod_nonneg fun j _ => by linarith only [(hb j q).2]
    have h1 : ∏ j ∈ Finset.univ.erase i, (1 - η j q) ≤ 1 :=
      Finset.prod_le_one₀ (fun j _ => by linarith only [(hb j q).2])
        (fun j _ => by linarith only [(hb j q).1])
    dsimp [c]; nlinarith only [h0, h1]
  have hrestrict : gradFun (I := 𝓘(ℝ,ℂ)) g (pstarSmoothProductCutoff η) q =
      ∑ i ∈ S, c i • gradFun (I := 𝓘(ℝ,ℂ)) g (η i) q := by
    change gradFun (I := 𝓘(ℝ,ℂ)) g (fun x => ∏ i ∈ Finset.univ, (1 - η i x)) q = _
    rw [hgrad_prod Finset.univ]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
    have hout : q ∉ tsupport (η i) := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
    rw [gradFun_eq_zero_of_eventuallyEq_zero (I := 𝓘(ℝ,ℂ)) g
      (notMem_tsupport_iff_eventuallyEq.mp hout), smul_zero]
  rw [normGradSqFun_def, hrestrict]
  have hcs := pstar_metric_inner_finset_sum_le g q S (fun i => c i • gradFun (I := 𝓘(ℝ,ℂ)) g (η i) q)
  have hterm : ∑ i ∈ S, g.inner q (c i • gradFun (I := 𝓘(ℝ,ℂ)) g (η i) q)
        (c i • gradFun (I := 𝓘(ℝ,ℂ)) g (η i) q) ≤
      ∑ i, normGradSqFun (I := 𝓘(ℝ,ℂ)) g (η i) q := by
    calc ∑ i ∈ S, g.inner q (c i • gradFun (I := 𝓘(ℝ,ℂ)) g (η i) q)
            (c i • gradFun (I := 𝓘(ℝ,ℂ)) g (η i) q)
        ≤ ∑ i ∈ S, normGradSqFun (I := 𝓘(ℝ,ℂ)) g (η i) q := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hsm : g.inner q (c i • gradFun (I := 𝓘(ℝ,ℂ)) g (η i) q)
              (c i • gradFun (I := 𝓘(ℝ,ℂ)) g (η i) q) =
              c i ^ 2 * normGradSqFun (I := 𝓘(ℝ,ℂ)) g (η i) q := by
            simp only [map_smul, _root_.smul_apply, smul_eq_mul, normGradSqFun_def]; ring
          rw [hsm]
          nlinarith only [hc1 i, normGradSqFun_nonneg (I := 𝓘(ℝ,ℂ)) g (η i) q]
      _ ≤ ∑ i, normGradSqFun (I := 𝓘(ℝ,ℂ)) g (η i) q :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
            fun i _ _ => normGradSqFun_nonneg (I := 𝓘(ℝ,ℂ)) g (η i) q
  have hcard : (S.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmult
  have hsum_nn : 0 ≤ ∑ i ∈ S, g.inner q (c i • gradFun (I := 𝓘(ℝ,ℂ)) g (η i) q)
      (c i • gradFun (I := 𝓘(ℝ,ℂ)) g (η i) q) :=
    Finset.sum_nonneg fun i _ => by
      have hsm : g.inner q (c i • gradFun (I := 𝓘(ℝ,ℂ)) g (η i) q)
          (c i • gradFun (I := 𝓘(ℝ,ℂ)) g (η i) q) =
          c i ^ 2 * normGradSqFun (I := 𝓘(ℝ,ℂ)) g (η i) q := by
        simp only [map_smul, _root_.smul_apply, smul_eq_mul, normGradSqFun_def]; ring
      rw [hsm]; exact mul_nonneg (sq_nonneg _) (normGradSqFun_nonneg (I := 𝓘(ℝ,ℂ)) g (η i) q)
  calc g.inner q (∑ i ∈ S, c i • gradFun (I := 𝓘(ℝ,ℂ)) g (η i) q)
          (∑ i ∈ S, c i • gradFun (I := 𝓘(ℝ,ℂ)) g (η i) q)
      ≤ (S.card : ℝ) * ∑ i ∈ S, g.inner q (c i • gradFun (I := 𝓘(ℝ,ℂ)) g (η i) q)
          (c i • gradFun (I := 𝓘(ℝ,ℂ)) g (η i) q) := hcs
    _ ≤ (m : ℝ) * ∑ i ∈ S, g.inner q (c i • gradFun (I := 𝓘(ℝ,ℂ)) g (η i) q)
          (c i • gradFun (I := 𝓘(ℝ,ℂ)) g (η i) q) := mul_le_mul_of_nonneg_right hcard hsum_nn
    _ ≤ (m : ℝ) * ∑ i, normGradSqFun (I := 𝓘(ℝ,ℂ)) g (η i) q :=
          mul_le_mul_of_nonneg_left hterm (Nat.cast_nonneg m)

end SmoothBallBump

end PStarSurfaceCutoff
end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.pstar_abs_deriv_smoothTransition_le
#print axioms TwoAxisHelicoid.pstarSmoothRadialBump_smooth
#print axioms TwoAxisHelicoid.pstarSmoothRadialBump_hasFDerivAt
#print axioms TwoAxisHelicoid.pstar_normGradSqFun_mul_le_weighted
#print axioms TwoAxisHelicoid.pstar_smoothSingleBump_properties
#print axioms TwoAxisHelicoid.pstarSmoothProductCutoff_smooth
#print axioms TwoAxisHelicoid.pstarSmoothProductCutoff_normGradSq_le
