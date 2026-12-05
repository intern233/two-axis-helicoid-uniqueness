import TwoAxisHelicoid.PaperStereographicGauss
import TwoAxisHelicoid.WeierstrassLogGauss
import TwoAxisHelicoid.PaperTwoLinesGeometry
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Matrix InnerProductSpace
open scoped RealInnerProductSpace ComplexConjugate

theorem the_inverse_stereographic_gauss_value_is_orthogonal_to_each_physical_weierstrass_tangent_with_arbitrary_complex_height
    {g:ℂ}(nz:g≠0)(b v:ℂ):
    inner ℝ (coordinateToEuclidean (nullRealDerivative (weierstrassTriple g b) v)) (inverseStereoGauss g)=0:=by
  rw [inverseStereoGauss,real_inner_smul_right]
  apply mul_eq_zero_of_right
  rw [inner_eq_dot,dotProduct,Fin.sum_univ_three]
  change (v*((g⁻¹-g)/2*b)).re*(2*g.re)+(v*(I*(g⁻¹+g)/2*b)).re*(2*g.im)+(v*b).re*(‖g‖^2-1)=0
  have z:((g.re:ℂ)+I*(g.im:ℂ))=g:=by rw [mul_comm,Complex.re_add_im]
  have zb:((g.re:ℂ)-I*(g.im:ℂ))=conj g:=by apply Complex.ext <;> simp
  have square:(‖g‖^2:ℝ)=normSq g:=Complex.sq_norm g
  have iden:(2*(g.re:ℂ))*((g⁻¹-g)/2)+(2*(g.im:ℂ))*(I*(g⁻¹+g)/2)+((‖g‖^2:ℝ):ℂ)-1=0:=calc
    _=((g.re:ℂ)+I*(g.im:ℂ))*g⁻¹-((g.re:ℂ)-I*(g.im:ℂ))*g+((‖g‖^2:ℝ):ℂ)-1:=by ring
    _=0:=by rw [z,zb,mul_inv_cancel₀ nz,square,Complex.normSq_eq_conj_mul_self];ring
  have pair:=congrArg Complex.re (show (v*((g⁻¹-g)/2*b))*(2*(g.re:ℂ))+(v*(I*(g⁻¹+g)/2*b))*(2*(g.im:ℂ))+(v*b)*(((‖g‖^2:ℝ):ℂ)-1)=0 by linear_combination v*b*iden)
  have realmul(x:ℂ)(r:ℝ):(x*(r:ℂ)).re=x.re*r:=by rw [mul_re,ofReal_im,ofReal_re,mul_zero,sub_zero]
  simpa only [←ofReal_ofNat,←ofReal_mul,←ofReal_one,←ofReal_sub,add_re,realmul,zero_re] using pair
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_inverse_stereographic_gauss_value_is_orthogonal_to_each_physical_weierstrass_tangent_with_arbitrary_complex_height
