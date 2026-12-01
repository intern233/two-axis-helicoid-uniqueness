import TwoAxisHelicoid.Vendor.Plateau.Analysis.Integration.Convolution.Approximation
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Filter MeasureTheory Metric
open scoped ContDiff Topology Convolution Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [HasContDiffBump E]

/-- A prescribed shrinking family of genuine normalized smooth bumps. -/
def approximationBump (n : ℕ) : ContDiffBump (0:E) :=
  ⟨1/((n:ℝ)+2)/2,1/((n:ℝ)+2),by positivity,half_lt_self (by positivity)⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [HasContDiffBump E] in
theorem approximationBump_radius_tendsto :
    Tendsto (fun n : ℕ => (approximationBump (E := E) n).rOut) atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => 1/((n:ℝ)+2)) atTop (𝓝 0)
  have infinity : Tendsto (fun n : ℕ => (n:ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
  simpa only [Function.comp_def,one_div] using tendsto_inv_atTop_zero.comp infinity

def smoothCompactApprox (f : E → ℝ) (n : ℕ) : E → ℝ :=
  (approximationBump n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] f

variable [MeasureTheory.Measure.IsAddHaarMeasure (volume : Measure E)]

theorem smoothCompactApprox_smooth {f : E → ℝ} (continuousF : Continuous f) (n : ℕ) :
    ContDiff ℝ ∞ (smoothCompactApprox f n) :=
  (approximationBump n).hasCompactSupport_normed.contDiff_convolution_left _
    (approximationBump n).contDiff_normed continuousF.locallyIntegrable

theorem smoothCompactApprox_uniform {f : E → ℝ} (uniform : UniformContinuous f) :
    TendstoUniformly (smoothCompactApprox f) f atTop :=
  ContDiffBump.tendstoUniformly_normed_convolution approximationBump_radius_tendsto uniform

/-- The derivatives of the actual convolutions converge uniformly,
using the derivative-under-convolution theorem. -/
theorem smoothCompactApprox_directional_uniform
    {f : E → ℝ} (smooth : ContDiff ℝ 1 f) (compact : HasCompactSupport f) (v : E) :
    TendstoUniformly (fun n x => fderiv ℝ (smoothCompactApprox f n) x v)
      (fun x => fderiv ℝ f x v) atTop := by
  have continuousDerivative : Continuous (fun x => fderiv ℝ f x v) :=
    (smooth.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have uniformDerivative : UniformContinuous (fun x => fderiv ℝ f x v) :=
    (compact.fderiv_apply ℝ v).uniformContinuous_of_continuous continuousDerivative
  have converges := ContDiffBump.tendstoUniformly_normed_convolution
    (μ := (volume : Measure E)) approximationBump_radius_tendsto uniformDerivative
  convert converges using 1
  funext n x
  exact fderiv_convolution_right_apply (ContinuousLinearMap.lsmul ℝ ℝ)
    (approximationBump n).continuous_normed.locallyIntegrable compact smooth x v

/-- All smoothing approximants have support in one explicitly given
compact enlargement of the original support. -/
theorem smoothCompactApprox_common_support
    {f : E → ℝ} (compact : HasCompactSupport f) :
    ∃ K : Set E, IsCompact K ∧ ∀ n,tsupport (smoothCompactApprox f n)⊆K := by
  let K := tsupport f+closedBall (0:E) 1
  have compactK : IsCompact K := compact.isCompact.add (isCompact_closedBall (0:E) 1)
  refine ⟨K,compactK,?_⟩
  intro n
  have radius : (approximationBump (E := E) n).rOut≤1 := by
    change (1:ℝ)/((n:ℝ)+2)≤1
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have bumpSupport : Function.support ((approximationBump (E := E) n).normed volume)⊆
      closedBall (0:E) 1 := by
    rw [ContDiffBump.support_normed_eq]
    exact ball_subset_closedBall.trans (closedBall_subset_closedBall radius)
  apply closure_minimal _ compactK.isClosed
  exact (support_convolution_subset_swap (ContinuousLinearMap.lsmul ℝ ℝ)).trans
    (Set.add_subset_add (subset_tsupport f) bumpSupport)

theorem smoothCompactApprox_compact
    {f : E → ℝ} (compact : HasCompactSupport f) (n : ℕ) :
    HasCompactSupport (smoothCompactApprox f n) :=
  HasCompactSupport.convolution (ContinuousLinearMap.lsmul ℝ ℝ)
    (approximationBump n).hasCompactSupport_normed compact

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.smoothCompactApprox_directional_uniform
