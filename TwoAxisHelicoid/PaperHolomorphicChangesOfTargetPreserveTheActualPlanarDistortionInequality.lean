import TwoAxisHelicoid.ConformalPlaneDistortion
import Mathlib.Analysis.Complex.RealDeriv
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Metric Topology
open scoped Topology
/-- Postcomposition by a holomorphic function preserves the same planar
distortion inequality, including either orientation of the source map. -/
theorem a_holomorphic_target_coordinate_preserves_the_full_planar_distortion_bound
    {f g:ℂ→ℂ}{p:ℂ}{K:ℝ}(hf:DifferentiableAt ℝ f p)(hg:DifferentiableAt ℂ g (f p))
    (bound:∀v:ℂ,‖fderiv ℝ f p v‖^2≤K*|(fderiv ℝ f p).det| *‖v‖^2):
    ∀v:ℂ,‖fderiv ℝ (g ∘ f) p v‖^2≤K*|(fderiv ℝ (g ∘ f) p).det| *‖v‖^2:=by
  let a:=deriv g (f p)
  let A:=fderiv ℝ f p
  have eq:fderiv ℝ (g ∘ f) p=a • A:=by
    rw [((hg.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp p hf.hasFDerivAt).fderiv]
    ext v
    change (A v) * a=a * (A v)
    exact mul_comm _ _
  have det:(a • A).det=‖a‖^2*A.det:=by
    rw [complex_real_det_eq,complex_real_det_eq,Complex.sq_norm]
    simp only [planeRealJacobian,smul_apply,smul_eq_mul,mul_re,mul_im,normSq_apply]
    ring
  intro v
  rw [eq,det,abs_mul,abs_of_nonneg (sq_nonneg _),smul_apply,norm_smul,mul_pow]
  exact (mul_le_mul_of_nonneg_left (bound v) (sq_nonneg ‖a‖)).trans_eq (by dsimp only [A];ring)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_holomorphic_target_coordinate_preserves_the_full_planar_distortion_bound
