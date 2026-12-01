import TwoAxisHelicoid.RadialMetricExtension
import TwoAxisHelicoid.PlanarMetricEnergy

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Metric MeasureTheory
open scoped Topology ContDiff TwoAxisHelicoid.PlateauOperators

/-- The actual Jacobi energy sees metric and potential coefficients
only on the support of the test function. -/
theorem planarMetricJacobiEnergy_congr_on_support
    {b c : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} {V W f : ℂ → ℝ}
    (sameMetric : ∀ z∈tsupport f,b z=c z)
    (samePotential : ∀ z∈tsupport f,V z=W z) :
    planarMetricJacobiEnergy b V f=planarMetricJacobiEnergy c W f := by
  unfold planarMetricJacobiEnergy coordinateQuadraticEnergy
  apply integral_congr_ae
  filter_upwards with z
  by_cases member : z∈tsupport f
  · simp only [planarMetricEnergyCoefficients,planarMetricDeterminant,
      metricCartesianAreaDensity,sameMetric z member,samePotential z member]
  · have zero : f z=0 := (notMem_tsupport_iff_eventuallyEq.mp member).self_of_nhds
    simp only [zero,fderiv_of_notMem_tsupport ℝ member,_root_.zero_apply,mul_zero,
      Finset.sum_const_zero,sub_zero]

def radialPotentialExtension (V : ℂ → ℝ) (R : ℝ) (z : ℂ) : ℝ :=
  smoothRadialBump R z*V z

theorem radialPotentialExtension_eq_on_inner (V : ℂ → ℝ) {R : ℝ}
    (positiveR : 0<R) {z : ℂ} (inside : ‖z‖≤R) :
    radialPotentialExtension V R z=V z := by
  rw [radialPotentialExtension,smoothRadialBump_one positiveR inside,one_mul]

theorem radialPotentialExtension_continuous {V : ℂ → ℝ} {R : ℝ}
    (positiveR : 0<R) (continuousV : ContinuousOn V (ball (0:ℂ) (3*R))) :
    Continuous (radialPotentialExtension V R) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases member : z∈tsupport (smoothRadialBump R)
  · have inside : z∈ball (0:ℂ) (3*R) :=
      closedBall_subset_ball (by linarith : 2*R<3*R)
        (smoothRadialBump_support positiveR member)
    exact (smoothRadialBump_smooth R).continuous.continuousAt.mul
      (continuousV.continuousAt (isOpen_ball.mem_nhds inside))
  · apply (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp member] with w hw
    simp only [radialPotentialExtension,hw,Pi.zero_apply,zero_mul]

theorem radialPotentialExtension_nonnegative {V : ℂ → ℝ} {R : ℝ}
    (positiveR : 0<R) (nonnegative : ∀ z∈ball (0:ℂ) (3*R),0≤V z) (z : ℂ) :
    0≤radialPotentialExtension V R z := by
  by_cases zero : smoothRadialBump R z=0
  · simp only [radialPotentialExtension,zero,zero_mul,le_refl]
  · have inside : z∈ball (0:ℂ) (3*R) :=
      closedBall_subset_ball (by linarith : 2*R<3*R)
        (smoothRadialBump_support positiveR (subset_closure zero))
    exact mul_nonneg (smoothRadialBump_bounds R z).1 (nonnegative z inside)

/-- Extending a local metric and potential introduces no extra stability
hypothesis: the supported test has exactly the same Jacobi energy. -/
theorem radial_extensions_preserve_jacobi_energy
    (b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (V : ℂ → ℝ) {R : ℝ}
    (positiveR : 0<R) {f : ℂ → ℝ}
    (support : tsupport f⊆closedBall (0:ℂ) R) :
    planarMetricJacobiEnergy (radialMetricExtension b R) (radialPotentialExtension V R) f=
      planarMetricJacobiEnergy b V f := by
  apply planarMetricJacobiEnergy_congr_on_support
  · intro z hz
    exact radialMetricExtension_eq_on_inner b positiveR
      (by simpa only [mem_closedBall,dist_zero_right] using support hz)
  · intro z hz
    exact radialPotentialExtension_eq_on_inner V positiveR
      (by simpa only [mem_closedBall,dist_zero_right] using support hz)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.radial_extensions_preserve_jacobi_energy
