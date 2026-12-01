import TwoAxisHelicoid.PaperGaussSphere

/-! The literal stereographic transformations in Lemma 2.5. The
finite-coordinate inverse formulas below are used only when nonzero;
the sphere-valued formulas account separately for the two poles. -/

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set
open scoped ComplexConjugate OnePoint

def gaussHorizontalRotation (n : E3) : E3 :=
  coordinateToEuclidean ![n 0,-n 1,-n 2]

def gaussVerticalRotation (q : ℂ) (n : E3) : E3 :=
  coordinateToEuclidean ![q.re*n 0-q.im*n 1,q.im*n 0+q.re*n 1,n 2]

theorem inverseStereoGauss_inverse {g : ℂ} (hg : g≠0) :
    inverseStereoGauss g⁻¹=gaussHorizontalRotation (inverseStereoGauss g) := by
  have hn : ‖g‖≠0 := norm_ne_zero_iff.mpr hg
  have hq : ‖g‖^2+1≠0 := by positivity
  apply PiLp.ext
  intro j
  fin_cases j <;>
    simp [inverseStereoGauss,gaussHorizontalRotation,Complex.inv_re,Complex.inv_im,
      ← Complex.sq_norm] <;> field_simp <;> ring

theorem inverseStereoGauss_neg_conj_inverse {g : ℂ} (hg : g≠0) :
    inverseStereoGauss (-(conj g)⁻¹)= -inverseStereoGauss g := by
  have hn : ‖g‖≠0 := norm_ne_zero_iff.mpr hg
  have hq : ‖g‖^2+1≠0 := by positivity
  apply PiLp.ext
  intro j
  fin_cases j <;>
    simp [inverseStereoGauss,Complex.inv_re,Complex.inv_im,← Complex.sq_norm] <;>
    field_simp <;> ring

theorem inverseStereoGauss_unit_mul (q g : ℂ) (hq : ‖q‖=1) :
    inverseStereoGauss (q*g)=gaussVerticalRotation q (inverseStereoGauss g) := by
  apply PiLp.ext
  intro j
  fin_cases j <;>
    simp [inverseStereoGauss,gaussVerticalRotation,hq,Complex.mul_re,Complex.mul_im] <;> ring

end TwoAxisHelicoid.Paper

#print axioms TwoAxisHelicoid.Paper.inverseStereoGauss_inverse
#print axioms TwoAxisHelicoid.Paper.inverseStereoGauss_neg_conj_inverse
#print axioms TwoAxisHelicoid.Paper.inverseStereoGauss_unit_mul
