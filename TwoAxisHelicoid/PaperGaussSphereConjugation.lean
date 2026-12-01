import TwoAxisHelicoid.PaperGaussSphereTransformations
import TwoAxisHelicoid.PaperFiniteGaussRotations

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter
open scoped OnePoint ComplexConjugate Topology

/-- Complex conjugation on the genuine Riemann sphere, fixing infinity. -/
def sphereGaussConjugate : OnePoint ℂ → OnePoint ℂ :=
  OnePoint.rec ∞ (fun g => (conj g:ℂ))

def gaussConjugateNormal (n:E3) : E3 := coordinateToEuclidean ![n 0,-n 1,n 2]

theorem sphereGaussConjugate_normal (s:OnePoint ℂ) :
    (gaussSphereHomeomorph (sphereGaussConjugate s):E3)=
      gaussConjugateNormal (gaussSphereHomeomorph s) := by
  induction s using OnePoint.rec with
  | infty =>
    ext j
    fin_cases j <;> simp [sphereGaussConjugate,OnePoint.rec,gaussSphereHomeomorph_infty,
      gaussConjugateNormal,gaussNorthPole,e3]
  | coe g =>
    ext j
    fin_cases j <;> simp [sphereGaussConjugate,OnePoint.rec,gaussSphereHomeomorph_finite,
      gaussConjugateNormal,inverseStereoSphere,inverseStereoGauss]

theorem sphereGauss_of_horizontal_reflection (n n':GaussUnitSphere)
    (h:(n':E3)= -gaussHorizontalRotation n) :
    sphereGauss n'=sphereGaussUnitMul (-1) (sphereGaussConjugate (sphereGauss n)) := by
  apply gaussSphereHomeomorph.injective
  apply Subtype.ext
  rw [sphereGauss,Homeomorph.apply_symm_apply,
    sphereGaussUnitMul_normal (-1) (by norm_num),sphereGaussConjugate_normal]
  change (n':E3)=gaussVerticalRotation (-1)
    (gaussConjugateNormal (gaussSphereHomeomorph (gaussSphereHomeomorph.symm n)))
  rw [Homeomorph.apply_symm_apply,h]
  ext j
  fin_cases j <;> simp [gaussVerticalRotation,gaussConjugateNormal,gaussHorizontalRotation]

theorem sphereGauss_of_vertical_reflection (n n':GaussUnitSphere)
    (h:(n':E3)= -gaussVerticalRotation (-1) n) :
    sphereGauss n'=sphereGaussInverse (sphereGaussConjugate (sphereGauss n)) := by
  apply gaussSphereHomeomorph.injective
  apply Subtype.ext
  rw [sphereGauss,Homeomorph.apply_symm_apply,sphereGaussInverse_normal,
    sphereGaussConjugate_normal]
  change (n':E3)=gaussHorizontalRotation
    (gaussConjugateNormal (gaussSphereHomeomorph (gaussSphereHomeomorph.symm n)))
  rw [Homeomorph.apply_symm_apply,h]
  ext j
  fin_cases j <;> simp [gaussVerticalRotation,gaussConjugateNormal,gaussHorizontalRotation]

theorem sphereGauss_of_product_reflection (n n':GaussUnitSphere)
    (h:(n':E3)=gaussVerticalRotation (-1) (gaussHorizontalRotation n)) :
    sphereGauss n'=sphereGaussUnitMul (-1) (sphereGaussInverse (sphereGauss n)) := by
  apply gaussSphereHomeomorph.injective
  apply Subtype.ext
  rw [sphereGauss,Homeomorph.apply_symm_apply,
    sphereGaussUnitMul_normal (-1) (by norm_num),sphereGaussInverse_normal]
  change (n':E3)=gaussVerticalRotation (-1)
    (gaussHorizontalRotation (gaussSphereHomeomorph (gaussSphereHomeomorph.symm n)))
  rw [Homeomorph.apply_symm_apply]
  exact h

/-- The totalized logarithmic derivative obeys inversion even at a
zero, a pole representative, or a nondifferentiable point. This identity
therefore also gives equality of the true meromorphic germs whenever
the logarithmic derivatives represent meromorphic forms. -/
theorem logDeriv_reciprocal_total (g:ℂ → ℂ) (z:ℂ) :
    logDeriv (fun w=>(g w)⁻¹) z= -logDeriv g z := by
  by_cases zero:g z=0
  · simp [logDeriv_apply,zero]
  by_cases diff:DifferentiableAt ℂ g z
  · simpa only [zpow_neg_one,Int.cast_neg,Int.cast_one,neg_one_mul] using
      logDeriv_fun_zpow diff (-1:ℤ)
  have noinv:¬DifferentiableAt ℂ (fun w=>(g w)⁻¹) z := by
    intro h
    have d:=h.inv (inv_ne_zero zero)
    change DifferentiableAt ℂ (fun w=>((g w)⁻¹)⁻¹) z at d
    exact diff (by simpa only [inv_inv] using d)
  rw [logDeriv_eq_zero_of_not_differentiableAt _ _ noinv,
    logDeriv_eq_zero_of_not_differentiableAt _ _ diff,neg_zero]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.sphereGauss_of_horizontal_reflection
#print axioms TwoAxisHelicoid.Paper.sphereGauss_of_vertical_reflection
#print axioms TwoAxisHelicoid.Paper.sphereGauss_of_product_reflection
#print axioms TwoAxisHelicoid.Paper.logDeriv_reciprocal_total
