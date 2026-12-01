import TwoAxisHelicoid.Vendor.Plateau.Geometry.Curvature.Algebraic.Form
import Mathlib.Analysis.Complex.Basic

set_option autoImplicit false
namespace TwoAxisHelicoid
open Complex
open DifferentialGeometry.Geometry.Curvature

theorem algebraicCurvature_smul_two
    {B : ℂ → ℂ → ℂ → ℂ → ℝ} (algebraic : IsAlgCurvForm B)
    (a : ℝ) (x y z w : ℂ) : B x (a • y) z w=a*B x y z w := by
  rw [algebraic.anti_first x (a • y),algebraic.smul_left,algebraic.anti_first y x]
  ring

theorem planar_curvature_first_pair
    {B : ℂ → ℂ → ℂ → ℂ → ℝ} (algebraic : IsAlgCurvForm B) (u v w t : ℂ) :
    B u v w t=(u.re*v.im-u.im*v.re)*B 1 I w t := by
  have expansion (z : ℂ) : z=z.re • (1:ℂ)+z.im • I := by
    apply Complex.ext <;> simp
  have diagonalOne : B 1 1 w t=0 := by linarith [algebraic.anti_first 1 1 w t]
  have diagonalI : B I I w t=0 := by linarith [algebraic.anti_first I I w t]
  conv_lhs => rw [expansion u,expansion v]
  simp only [algebraic.add_left,algebraic.add_two,algebraic.smul_left,
    algebraicCurvature_smul_two algebraic,diagonalOne,diagonalI,
    algebraic.anti_first I 1 w t,mul_zero,add_zero,zero_add]
  ring

/-- In dimension two the curvature numerator transforms by the square
of the real determinant. This follows from the proved curvature
symmetries and multilinearity. -/
theorem planar_curvature_numerator_determinant
    {B : ℂ → ℂ → ℂ → ℂ → ℝ} (algebraic : IsAlgCurvForm B) (u v : ℂ) :
    B u v v u=(u.re*v.im-u.im*v.re)^2*B 1 I I 1 := by
  rw [planar_curvature_first_pair algebraic u v v u,
    algebraic.pair_swap 1 I v u,planar_curvature_first_pair algebraic v u 1 I,
    algebraic.anti_last 1 I 1 I]
  ring

theorem planar_curvature_rotated_radial
    {B : ℂ → ℂ → ℂ → ℂ → ℝ} (algebraic : IsAlgCurvForm B)
    {u : ℂ} (unit : ‖u‖=1) (r : ℝ) :
    B u (r • (I*u)) (r • (I*u)) u=r^2*B 1 I I 1 := by
  rw [planar_curvature_numerator_determinant algebraic]
  have normSquared := congrArg (fun t : ℝ => t^2) unit
  rw [Complex.sq_norm,Complex.normSq_apply] at normSquared
  have determinant : u.re*(r • (I*u)).im-u.im*(r • (I*u)).re=r := by
    simp only [Complex.smul_re,Complex.smul_im,smul_eq_mul,
      Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
      zero_mul,one_mul,zero_sub,zero_add]
    calc
      _ = r*(u.re*u.re+u.im*u.im) := by ring
      _ = r := by rw [normSquared]; ring
  rw [determinant]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.planar_curvature_numerator_determinant
