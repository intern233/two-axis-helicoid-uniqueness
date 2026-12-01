import TwoAxisHelicoid.SmoothRadialBump

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Metric Filter
open scoped ContDiff Topology TwoAxisHelicoid.PlateauOperators

local instance : NormedAddCommGroup (ℂ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (ℂ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace

private def standardPlanarMetric : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := innerSL ℝ

private theorem standardPlanarMetric_apply (u v : ℂ) : standardPlanarMetric u v=inner ℝ u v := rfl

/-- An actual coefficient extension, equal to the given metric on the
inner disk and Euclidean outside a larger compact disk. -/
def radialMetricExtension (b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (R : ℝ) (z : ℂ) :
    ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  smoothRadialBump R z • b z+(1-smoothRadialBump R z) • (standardPlanarMetric : ℂ →L[ℝ] ℂ →L[ℝ] ℝ)

theorem radialMetricExtension_eq_on_inner
    (b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ) {R : ℝ} (positiveR : 0<R)
    {z : ℂ} (inside : ‖z‖≤R) : radialMetricExtension b R z=b z := by
  simp only [radialMetricExtension,smoothRadialBump_one positiveR inside,one_smul,
    sub_self,zero_smul,add_zero]

theorem radialMetricExtension_eq_outside
    (b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ) {R : ℝ} (positiveR : 0<R)
    {z : ℂ} (outside : 2*R<‖z‖) : radialMetricExtension b R z=standardPlanarMetric := by
  have zero : smoothRadialBump R z=0 := by
    by_contra nonzero
    have member := smoothRadialBump_support positiveR (subset_closure nonzero)
    exact (not_le_of_gt outside) (by simpa only [mem_closedBall,dist_zero_right] using member)
  simp only [radialMetricExtension,zero,zero_smul,sub_zero,one_smul,zero_add]

theorem radialMetricExtension_smooth
    {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} {R : ℝ} (positiveR : 0<R)
    (smooth : ContDiffOn ℝ ∞ b (ball (0:ℂ) (3*R))) :
    ContDiff ℝ ∞ (radialMetricExtension b R) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases member : z∈tsupport (smoothRadialBump R)
  · have small := smoothRadialBump_support positiveR member
    have inside : z∈ball (0:ℂ) (3*R) :=
      closedBall_subset_ball (by linarith : 2*R<3*R) small
    exact ((smoothRadialBump_smooth R).contDiffAt.smul
      (smooth.contDiffAt (isOpen_ball.mem_nhds inside))).add
        ((contDiffAt_const.sub (smoothRadialBump_smooth R).contDiffAt).smul contDiffAt_const)
  · have zero := notMem_tsupport_iff_eventuallyEq.mp member
    apply (contDiffAt_const (c := (standardPlanarMetric : ℂ →L[ℝ] ℂ →L[ℝ] ℝ))).congr_of_eventuallyEq
    filter_upwards [zero] with w hw
    simp only [radialMetricExtension,hw,zero_smul,sub_zero,one_smul,zero_add,Pi.zero_apply]

theorem radialMetricExtension_symmetric
    {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} {R : ℝ} (positiveR : 0<R)
    (symmetric : ∀ z∈ball (0:ℂ) (3*R),∀ u v,b z u v=b z v u)
    (z u v : ℂ) : radialMetricExtension b R z u v=radialMetricExtension b R z v u := by
  by_cases inside : ‖z‖<3*R
  · simp only [radialMetricExtension,_root_.add_apply,_root_.smul_apply,smul_eq_mul,
      standardPlanarMetric_apply,symmetric z (mem_ball_zero_iff.mpr inside),real_inner_comm u v]
  · rw [radialMetricExtension_eq_outside b positiveR (by linarith),
      standardPlanarMetric_apply,standardPlanarMetric_apply,real_inner_comm u v]

theorem radialMetricExtension_positive
    {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} {R : ℝ} (positiveR : 0<R)
    (positive : ∀ z∈ball (0:ℂ) (3*R),∀ v,v≠0 → 0<b z v v)
    (z v : ℂ) (nonzero : v≠0) : 0<radialMetricExtension b R z v v := by
  have bounds := smoothRadialBump_bounds R z
  by_cases zero : smoothRadialBump R z=0
  · simp only [radialMetricExtension,zero,zero_smul,sub_zero,one_smul,zero_add,standardPlanarMetric_apply]
    exact real_inner_self_pos.mpr nonzero
  · have member := smoothRadialBump_support positiveR (subset_closure zero)
    have inside : z∈ball (0:ℂ) (3*R) :=
      closedBall_subset_ball (by linarith : 2*R<3*R) member
    have first := mul_pos (lt_of_le_of_ne bounds.1 (Ne.symm zero)) (positive z inside v nonzero)
    have second : 0≤(1-smoothRadialBump R z)*inner ℝ v v :=
      mul_nonneg (sub_nonneg.mpr bounds.2) real_inner_self_nonneg
    change 0<smoothRadialBump R z*b z v v+(1-smoothRadialBump R z)*inner ℝ v v
    exact add_pos_of_pos_of_nonneg first second

/-- Gauss' radial identity survives this concrete extension. -/
theorem radialMetricExtension_gauss
    {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} {R : ℝ} (positiveR : 0<R)
    (gauss : ∀ z∈ball (0:ℂ) (3*R),∀ v,b z z v=inner ℝ z v)
    (z v : ℂ) : radialMetricExtension b R z z v=inner ℝ z v := by
  by_cases inside : ‖z‖<3*R
  · simp only [radialMetricExtension,_root_.add_apply,_root_.smul_apply,smul_eq_mul,
      standardPlanarMetric_apply,gauss z (mem_ball_zero_iff.mpr inside)]
    ring
  · rw [radialMetricExtension_eq_outside b positiveR (by linarith)]
    rfl

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.radialMetricExtension_smooth
#print axioms TwoAxisHelicoid.radialMetricExtension_positive
#print axioms TwoAxisHelicoid.radialMetricExtension_gauss
