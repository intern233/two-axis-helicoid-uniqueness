import TwoAxisHelicoid.FiniteGaussQuantitativeHeightCurvature
import TwoAxisHelicoid.PaperStatements
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Function Metric Filter Topology InnerProductSpace Matrix
open scoped RealInnerProductSpace

def affineGaussLeading (n:E3):ℂ:=(-(n 0:ℂ)+I*(n 1:ℂ))/2
def affineGaussConstant (n:E3):ℂ:=((n 0:ℂ)+I*(n 1:ℂ))/2
def affineGaussPolynomial (n:E3)(z:ℂ):ℂ:=affineGaussLeading n*z^2+(n 2:ℂ)*z+affineGaussConstant n
def affineGaussSlope (n:E3)(z:ℂ):ℂ:=2*affineGaussLeading n*z+(n 2:ℂ)

/-- A unit real height gives a complex quadratic with discriminant one. -/
theorem the_derivative_of_the_unit_affine_height_polynomial_in_a_finite_gauss_coordinate_has_norm_at_least_one_half_near_every_small_value (n:E3)(unit:‖n‖=1)(z:ℂ)
    (small:‖affineGaussPolynomial n z‖≤1/16):1/2≤‖affineGaussSlope n z‖:=by
  have sq:(n 0)^2+(n 1)^2+(n 2)^2=1:=by
    have id:=real_inner_self_eq_norm_sq n
    rw [unit,one_pow,EuclideanSpace.inner_eq_star_dotProduct] at id
    simpa only [dotProduct,Fin.sum_univ_three,Pi.star_apply,star_trivial,pow_two,add_assoc] using id
  have csq:((n 0:ℂ))^2+((n 1:ℂ))^2+((n 2:ℂ))^2=1:=by simpa only [Complex.ofReal_add,Complex.ofReal_pow,Complex.ofReal_one] using congrArg Complex.ofReal sq
  have disc:((n 2:ℂ))^2-4*affineGaussLeading n*affineGaussConstant n=1:=by
    unfold affineGaussLeading affineGaussConstant
    linear_combination csq-((n 1:ℂ)^2)*Complex.I_sq
  have eq:(affineGaussSlope n z)^2-4*affineGaussLeading n*affineGaussPolynomial n z=1:=by
    unfold affineGaussSlope affineGaussPolynomial
    linear_combination disc
  have na:‖affineGaussLeading n‖≤1:=by
    have u0:|n 0|≤1:=abs_le.mpr ⟨by nlinarith [sq_nonneg (n 1),sq_nonneg (n 2)],by nlinarith [sq_nonneg (n 1),sq_nonneg (n 2)]⟩
    have u1:|n 1|≤1:=abs_le.mpr ⟨by nlinarith [sq_nonneg (n 0),sq_nonneg (n 2)],by nlinarith [sq_nonneg (n 0),sq_nonneg (n 2)]⟩
    unfold affineGaussLeading
    rw [norm_div,Complex.norm_ofNat]
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    have tri:=norm_add_le (-(n 0:ℂ)) (I*(n 1:ℂ))
    rw [norm_neg,norm_mul,norm_I,one_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs] at tri
    linarith only [tri,u0,u1]
  have bound:=norm_sub_le ((affineGaussSlope n z)^2) (4*affineGaussLeading n*affineGaussPolynomial n z)
  rw [eq,norm_one,norm_pow,norm_mul,norm_mul,Complex.norm_ofNat] at bound
  have err:=mul_le_mul (show 4*‖affineGaussLeading n‖≤4 by linarith only [na]) small (norm_nonneg _) (by norm_num : (0:ℝ)≤4)
  nlinarith only [bound,err,norm_nonneg (affineGaussSlope n z)]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_derivative_of_the_unit_affine_height_polynomial_in_a_finite_gauss_coordinate_has_norm_at_least_one_half_near_every_small_value
