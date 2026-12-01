import TwoAxisHelicoid.FiniteGaussIntrinsicMetric
import TwoAxisHelicoid.PlanarCoefficientMetric
import TwoAxisHelicoid.RadialMetricExtension
import TwoAxisHelicoid.PlanarRiemannianVolume

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Bundle Manifold Metric InnerProductSpace
open scoped ContDiff Manifold Topology TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

local instance : NormedAddCommGroup (ℂ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (ℂ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace

theorem actualFiniteGaussMetric_inner
    (N : TopologicalSpace.Opens ℂ) {g : ℂ → ℂ} {X : ℂ → Fin 3 → ℝ}
    (analytic : AnalyticOnNhd ℂ g N)
    (derivative : ∀ z∈N,HasFDerivAt X (nullRealDerivative (finiteGaussTriple (g z) 1)) z)
    (q : N) (v w : ℂ) :
    (actualFiniteGaussMetric N analytic derivative).inner q v w=
      ((1+normSq (g q))/2)^2*inner ℝ v w := by
  let h := actualFiniteGaussMetric N analytic derivative
  let b : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := h.inner q
  have diagonal (u : ℂ) : b u u=((1+normSq (g q))/2)^2*‖u‖^2 :=
    actualFiniteGaussMetric_normSq N analytic derivative q u
  have sum := diagonal (v+w)
  have symmetric : b w v=b v w := h.symm q w v
  simp only [map_add,_root_.add_apply,symmetric,diagonal,norm_add_sq_real] at sum
  change b v w=_
  nlinarith only [sum]

def finiteGaussMetricCoefficients (g : ℂ → ℂ) (z : ℂ) : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  ((1+normSq (g z))/2)^2 • innerSL ℝ

theorem finiteGaussMetricCoefficients_apply (g : ℂ → ℂ) (z v w : ℂ) :
    finiteGaussMetricCoefficients g z v w=((1+normSq (g z))/2)^2*inner ℝ v w := rfl

theorem finiteGaussMetricCoefficients_area (g : ℂ → ℂ) (z : ℂ) :
    metricCartesianAreaDensity (finiteGaussMetricCoefficients g) z=((1+normSq (g z))/2)^2 := by
  simp only [metricCartesianAreaDensity,finiteGaussMetricCoefficients_apply]
  have oneOne : inner ℝ (1:ℂ) 1=1 := by simp
  have iI : inner ℝ I I=1 := by simp
  have oneI : inner ℝ (1:ℂ) I=0 := by simp [real_inner_eq_re_inner]
  rw [oneOne,iI,oneI,mul_one,mul_zero,zero_pow (by decide : 2≠0),sub_zero,
    ←pow_two,Real.sqrt_sq (sq_nonneg _)]

/-- A smooth global extension of the actual Gauss-chart metric on an
inner coordinate ball. The extension is constructed from the analytic
data and is used only to identify the canonical volume on that ball. -/
theorem exists_finite_gauss_metric_extension
    {g : ℂ → ℂ} {R : ℝ} (positiveR : 0<R)
    (analytic : AnalyticOnNhd ℂ g (ball (0:ℂ) (3*R))) :
    ∃ h : SmoothRiemannianMetric 𝓘(ℝ,ℂ) ℂ,∀ z∈ball (0:ℂ) R,∀ v w : ℂ,
      h.inner z v w=finiteGaussMetricCoefficients g z v w := by
  let b := finiteGaussMetricCoefficients g
  have smoothB : ContDiffOn ℝ ∞ b (ball (0:ℂ) (3*R)) := by
    intro z hz
    have smoothG : ContDiffAt ℝ ∞ g z := (analytic z hz).contDiffAt.restrict_scalars ℝ
    have normSquare : ContDiffAt ℝ ∞ (fun z => normSq (g z)) z := by
      change ContDiffAt ℝ ∞ (fun z => (g z).re*(g z).re+(g z).im*(g z).im) z
      have realPart : ContDiffAt ℝ ∞ (fun z => (g z).re) z :=
        Complex.reCLM.contDiff.contDiffAt.comp z smoothG
      have imaginaryPart : ContDiffAt ℝ ∞ (fun z => (g z).im) z :=
        Complex.imCLM.contDiff.contDiffAt.comp z smoothG
      exact (realPart.mul realPart).add (imaginaryPart.mul imaginaryPart)
    exact (((contDiffAt_const.add normSquare).div_const 2).pow 2 |>.smul contDiffAt_const).contDiffWithinAt
  have symmetric (z : ℂ) (_ : z∈ball (0:ℂ) (3*R)) (v w : ℂ) : b z v w=b z w v := by
    simp only [b,finiteGaussMetricCoefficients_apply,real_inner_comm v w]
  have positive (z : ℂ) (_ : z∈ball (0:ℂ) (3*R)) (v : ℂ) (nonzero : v≠0) : 0<b z v v := by
    change 0<((1+normSq (g z))/2)^2*inner ℝ v v
    exact mul_pos (sq_pos_of_pos (by linarith [normSq_nonneg (g z)])) (real_inner_self_pos.mpr nonzero)
  obtain ⟨h,coefficients⟩ := exists_planar_metric_of_coefficients (radialMetricExtension b R)
    (radialMetricExtension_smooth positiveR smoothB)
    (radialMetricExtension_symmetric positiveR symmetric)
    (radialMetricExtension_positive positiveR positive)
  refine ⟨h,?_⟩
  intro z hz v w
  exact (coefficients z v w).trans (congrArg (fun B => B v w)
    (radialMetricExtension_eq_on_inner b positiveR (mem_ball_zero_iff.mp hz).le))

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.exists_finite_gauss_metric_extension
