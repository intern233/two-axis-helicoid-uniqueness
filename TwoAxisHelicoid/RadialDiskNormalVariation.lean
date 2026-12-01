import TwoAxisHelicoid.EuclideanUnitChartNormal
import Mathlib.Analysis.Calculus.MeanValue

set_option autoImplicit false
namespace TwoAxisHelicoid
open Complex Set Metric
open scoped ContDiff

theorem smul_mem_centered_ball_of_mem_unit_interval {R t : ℝ} {z : ℂ}
    (inside : z∈ball (0:ℂ) R) (unit : t∈Icc (0:ℝ) 1) : t • z∈ball (0:ℂ) R := by
  rw [mem_ball_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_nonneg unit.1]
  exact (mul_le_of_le_one_left (norm_nonneg z) unit.2).trans_lt (mem_ball_zero_iff.mp inside)

/-- Physical radial speed and an actual normal differential bound
control the normal on the whole parameter disk. -/
theorem radial_disk_normal_variation {X : ℂ → Fin 3 → ℝ} {R B : ℝ}
    (data : ∀ z∈ball (0:ℂ) R,ContDiffAt ℝ 2 X z ∧ Function.Injective (fderiv ℝ X z))
    (normalBound : ∀ z∈ball (0:ℂ) R,∀ v,
      ‖fderiv ℝ (euclideanUnitChartNormal X) z v‖≤B*‖coordinateToEuclidean (fderiv ℝ X z v)‖)
    (nonnegativeB : 0≤B)
    (radialSpeed : ∀ z∈ball (0:ℂ) R,∀ t∈Icc (0:ℝ) 1,
      ‖coordinateToEuclidean (fderiv ℝ X (t • z) z)‖≤‖z‖)
    {z : ℂ} (inside : z∈ball (0:ℂ) R) :
    ‖euclideanUnitChartNormal X z-euclideanUnitChartNormal X 0‖≤B*‖z‖ := by
  let ν := euclideanUnitChartNormal X
  have derivative (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      HasDerivAt (fun s : ℝ => ν (s • z)) (fderiv ℝ ν (t • z) z) t := by
    have localData := data (t • z) (smul_mem_centered_ball_of_mem_unit_interval inside ht)
    have smooth := euclideanUnitChartNormal_contDiffAt localData.1 localData.2
    simpa only [one_smul,Function.comp_def,id_eq] using
      smooth.differentiableAt_one.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).smul_const z)
  have speed (t : ℝ) (ht : t∈Ico (0:ℝ) 1) :
      ‖fderiv ℝ ν (t • z) z‖≤B*‖z‖ :=
    (normalBound _ (smul_mem_centered_ball_of_mem_unit_interval inside (Ico_subset_Icc_self ht)) z).trans
      (mul_le_mul_of_nonneg_left (radialSpeed z inside t (Ico_subset_Icc_self ht)) nonnegativeB)
  simpa only [one_smul,zero_smul,sub_zero,mul_one] using
    norm_image_sub_le_of_norm_deriv_le_segment' (fun t ht => (derivative t ht).hasDerivWithinAt)
      speed 1 (right_mem_Icc.mpr zero_le_one)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.radial_disk_normal_variation
