import TwoAxisHelicoid.PaperGaussTransformations
import Mathlib.Analysis.Meromorphic.LogDeriv

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter
open scoped Topology

/-- Actual finite-coordinate Gauss representative under a vertical
rotation. The sphere statement separately preserves its north pole. -/
theorem stereoGauss_verticalRotation (q:ℂ) (n:E3) :
    stereoGauss (gaussVerticalRotation q n)=q*stereoGauss n := by
  unfold stereoGauss gaussVerticalRotation
  change (((q.re*n 0-q.im*n 1:ℝ):ℂ)+I*((q.im*n 0+q.re*n 1:ℝ):ℂ))/(1-(n 2:ℂ))=
    q*(((n 0:ℂ)+I*(n 1:ℂ))/(1-(n 2:ℂ)))
  rw [← mul_div_assoc]
  congr 1
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  ring

/-- In the standard totalized complex representative, both the north
pole and the south-pole zero are assigned 0. The reciprocal law is
therefore exact for every actual unit normal; sphere inversion records
the geometric distinction separately. -/
theorem stereoGauss_horizontalRotation {n:E3} (unit:‖n‖=1) :
    stereoGauss (gaussHorizontalRotation n)=(stereoGauss n)⁻¹ := by
  by_cases north:n=e3
  · subst n
    simp [gaussHorizontalRotation,stereoGauss,e3]
  have same:=inverseStereoGauss_stereoGauss unit north
  by_cases zero:stereoGauss n=0
  · rw [← same,zero]
    simp [inverseStereoGauss,gaussHorizontalRotation,stereoGauss]
  calc
    stereoGauss (gaussHorizontalRotation n)=
      stereoGauss (inverseStereoGauss ((stereoGauss n)⁻¹)) := by
        congr 1
        rw [inverseStereoGauss_inverse zero,same]
    _ = _ := stereoGauss_inverseStereoGauss _

/-- The logarithmic derivative of the reciprocal has the negative
meromorphic germ, including points where the original function has a
zero or a pole. -/
theorem meromorphic_logDeriv_reciprocal {g:ℂ → ℂ} {z:ℂ} (mer:MeromorphicAt g z) :
    logDeriv (fun w=>(g w)⁻¹) =ᶠ[𝓝[≠] z] fun w=> -logDeriv g w := by
  filter_upwards [mer.eventually_analyticAt] with w hw
  simpa only [zpow_neg_one,Int.cast_neg,Int.cast_one,neg_one_mul] using
    logDeriv_fun_zpow hw.differentiableAt (-1:ℤ)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.stereoGauss_verticalRotation
#print axioms TwoAxisHelicoid.Paper.stereoGauss_horizontalRotation
#print axioms TwoAxisHelicoid.Paper.meromorphic_logDeriv_reciprocal
