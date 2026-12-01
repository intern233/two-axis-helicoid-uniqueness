import TwoAxisHelicoid.PaperHelicoidNormal
import TwoAxisHelicoid.HelicoidTubeCurve

/-! The exact operator norm in Definition-Lemma 4.1(2), on the genuine
Euclidean tangent plane, using the inverse of the actual immersion derivative. -/

noncomputable section
namespace TwoAxisHelicoid.Paper
open Real
open scoped ContDiff RealInnerProductSpace
set_option maxHeartbeats 1000000

theorem standardNormal_eq_paper (r θ : ℝ) :
    coordinateToEuclidean (standardHelicoidNormal r θ)=helicoidNormal 1 (r,θ) := by
  apply PiLp.ext
  intro j
  fin_cases j <;> simp [standardHelicoidNormal,helicoidNormal,helicoidQ,add_comm,div_eq_mul_inv,mul_comm]

theorem helicoidNormal_one_fderiv (b v : ℝ × ℝ) :
    fderiv ℝ (helicoidNormal 1) b v=coordinateToEuclidean
      (fun i => v.1/(helicoidQ b.1)^3*standardHelicoidTheta b.1 b.2 i+
        v.2/helicoidQ b.1*standardHelicoidR b.2 i) := by
  have hr : HasDerivAt (fun t : ℝ => b.1+t*v.1) v.1 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const v.1).const_add b.1
  have hθ : HasDerivAt (fun t : ℝ => b.2+t*v.2) v.2 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const v.2).const_add b.2
  have hn := coordinateToEuclidean.hasFDerivAt.comp_hasDerivAt 0
    (standardHelicoidNormal_curve_hasDerivAt hr hθ)
  simp only [Function.comp_def,standardNormal_eq_paper,zero_mul,add_zero] at hn
  have hd := ((helicoidNormal_contDiff (p:=1) one_ne_zero).differentiable (by simp) (b.1+0*v.1,b.2+0*v.2)).hasFDerivAt.comp_hasDerivAt 0 (hr.prodMk hθ)
  simpa only [zero_mul,add_zero] using hd.unique hn

theorem helicoidNormal_one_norm (b v : ℝ × ℝ) :
    ‖fderiv ℝ (helicoidNormal 1) b v‖=
      (1/(helicoidQ b.1)^2)*‖fderiv ℝ (helicoidMap 1) b v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg _))).mp
  rw [helicoidNormal_one_fderiv,EuclideanSpace.real_norm_sq_eq,mul_pow]
  simp only [coordinateToEuclidean_apply]
  rw [standardHelicoid_normal_differential_metric]
  have hm : ‖fderiv ℝ (helicoidMap 1) b v‖^2=v.1^2+(helicoidQ b.1)^2*v.2^2 := by
    rw [← real_inner_self_eq_norm_sq,helicoidMap_fderiv_inner,helicoidQ_sq]
    ring
  rw [hm]
  field_simp

/-- The tangent plane is the range of the genuine Fréchet derivative. -/
def helicoidActualTangentPlane (b : ℝ × ℝ) : Submodule ℝ E3 :=
  LinearMap.range (fderiv ℝ (helicoidMap 1) b).toLinearMap

def helicoidTangentCoordinateEquiv (b : ℝ × ℝ) :
    (ℝ × ℝ) ≃L[ℝ] helicoidActualTangentPlane b :=
  (LinearEquiv.ofInjective (fderiv ℝ (helicoidMap 1) b).toLinearMap
    (helicoidMap_fderiv_injective one_ne_zero b)).toContinuousLinearEquiv

/-- This is literally dN ∘ (dH)⁻¹, with the induced Euclidean tangent norm. -/
def helicoidActualShapeOperator (b : ℝ × ℝ) : helicoidActualTangentPlane b →L[ℝ] E3 :=
  (fderiv ℝ (helicoidNormal 1) b).comp (helicoidTangentCoordinateEquiv b).symm.toContinuousLinearMap

theorem helicoidActualShapeOperator_norm (b : ℝ × ℝ) (v : helicoidActualTangentPlane b) :
    ‖helicoidActualShapeOperator b v‖=(1/(helicoidQ b.1)^2)*‖v‖ := by
  change ‖fderiv ℝ (helicoidNormal 1) b ((helicoidTangentCoordinateEquiv b).symm v)‖=_
  rw [helicoidNormal_one_norm]
  have he : fderiv ℝ (helicoidMap 1) b ((helicoidTangentCoordinateEquiv b).symm v)=v.1 :=
    congrArg Subtype.val ((helicoidTangentCoordinateEquiv b).apply_symm_apply v)
  rw [he]
  rfl

theorem helicoidActualShapeOperator_opNorm (b : ℝ × ℝ) :
    ‖helicoidActualShapeOperator b‖=1/(helicoidQ b.1)^2 := by
  apply le_antisymm
  · apply (helicoidActualShapeOperator b).opNorm_le_bound (by positivity)
    intro v
    exact (helicoidActualShapeOperator_norm b v).le
  · let v := helicoidTangentCoordinateEquiv b (1,0)
    have hv : ‖v‖=1 := by
      change ‖fderiv ℝ (helicoidMap 1) b (1,0)‖=1
      rw [helicoidMap_fderiv_radial]
      apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [helicoidRadialVector,Fin.sum_univ_three,cos_sq_add_sin_sq]
    have h := (helicoidActualShapeOperator b).le_opNorm v
    rw [helicoidActualShapeOperator_norm,hv,mul_one,mul_one] at h
    exact h

theorem helicoidActualShapeOperator_bound (b : ℝ × ℝ) :
    ‖helicoidActualShapeOperator b‖≤1 := by
  rw [helicoidActualShapeOperator_opNorm]
  exact (standardHelicoid_shape_bound b.1).2

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.helicoidActualShapeOperator_opNorm
#print axioms TwoAxisHelicoid.Paper.helicoidActualShapeOperator_bound
