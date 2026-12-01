import TwoAxisHelicoid.PaperTubeEuclideanCoordinates
import TwoAxisHelicoid.HelicoidFullTubeHessian

/-! Definition-Lemma 4.1(2), in the Euclidean operator norm on the
actual derivative of the actual signed-distance gradient. -/

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Filter InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace

theorem paperTubeNormal_fderiv {x v : E3} (hx : x∈paperDistanceTube) :
    fderiv ℝ paperTubeNormal x v=coordinateToEuclidean
      (fderiv ℝ helicoidNormalField (paperTubeCoordinates x) (paperTubeCoordinates v)) := by
  have hy := (paperTubeCoordinates_mem_target x).mpr hx
  have hd := coordinateToEuclidean.hasFDerivAt.comp x
    (((helicoidNormalField_contDiffAt hy).differentiableAt (by simp)).hasFDerivAt.comp x
      paperTubeCoordinates.hasFDerivAt)
  rw [show fderiv ℝ paperTubeNormal x=coordinateToEuclidean.comp
      ((fderiv ℝ helicoidNormalField (paperTubeCoordinates x)).comp
        paperTubeCoordinates.toContinuousLinearMap) from hd.fderiv]
  rfl

theorem paperTubeNormal_fderiv_norm {x v : E3} (hx : x∈paperDistanceTube) :
    ‖fderiv ℝ paperTubeNormal x v‖≤(1/(1-|paperSignedDistance x|))*‖v‖ := by
  have hs : 0<1-|paperSignedDistance x| := sub_pos.mpr (paperSignedDistance_lt_one hx)
  have h := helicoidSignedDistance_full_hessian_bound
    (v := paperTubeCoordinates v) ((paperTubeCoordinates_mem_target x).mpr hx)
  have sq : (1-|paperSignedDistance x|)^2*‖fderiv ℝ paperTubeNormal x v‖^2≤‖v‖^2 := by
    rw [paperTubeNormal_fderiv hx,EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
    simpa only [coordinateToEuclidean_apply,paperTubeCoordinates_cartesian,paperSignedDistance] using h
  have hm : (1-|paperSignedDistance x|)*‖fderiv ℝ paperTubeNormal x v‖≤‖v‖ :=
    (sq_le_sq₀ (mul_nonneg hs.le (norm_nonneg _)) (norm_nonneg _)).mp (by simpa only [mul_pow] using sq)
  have hd : ‖fderiv ℝ paperTubeNormal x v‖≤‖v‖/(1-|paperSignedDistance x|) :=
    (le_div_iff₀ hs).mpr (by simpa only [mul_comm] using hm)
  simpa only [one_div,div_eq_mul_inv,mul_comm,one_mul] using hd

theorem paperTubeNormal_fderiv_opNorm {x : E3} (hx : x∈paperDistanceTube) :
    ‖fderiv ℝ paperTubeNormal x‖≤1/(1-|paperSignedDistance x|) := by
  apply ContinuousLinearMap.opNorm_le_bound
  · exact div_nonneg zero_le_one (sub_nonneg.mpr (paperSignedDistance_lt_one hx).le)
  · intro v
    exact paperTubeNormal_fderiv_norm hx

/-- The derivative is that of mathlib's genuine Euclidean gradient,
not a newly named formula for a putative Hessian. -/
theorem paperSignedDistance_gradient_opNorm {x : E3} (hx : x∈paperDistanceTube) :
    ‖fderiv ℝ (gradient paperSignedDistance) x‖≤1/(1-|paperSignedDistance x|) := by
  have he : gradient paperSignedDistance =ᶠ[𝓝 x] paperTubeNormal := by
    filter_upwards [paperDistanceTube_isOpen.mem_nhds hx] with y hy
    exact paperSignedDistance_gradient hy
  rw [he.fderiv_eq]
  exact paperTubeNormal_fderiv_opNorm hx

end TwoAxisHelicoid.Paper

#print axioms TwoAxisHelicoid.Paper.paperTubeNormal_fderiv_opNorm
#print axioms TwoAxisHelicoid.Paper.paperSignedDistance_gradient_opNorm
