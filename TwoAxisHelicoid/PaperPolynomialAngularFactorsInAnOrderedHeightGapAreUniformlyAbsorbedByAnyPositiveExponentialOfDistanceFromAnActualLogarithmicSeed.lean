import TwoAxisHelicoid.PaperEveryPositiveTrueFullTurnGapOnAnEntireExteriorLogarithmicHalfPlaneHasAQuantitativeInverseQuadraticAngularLowerBoundFromItsOwnReferenceGap
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Complex Metric Topology
open scoped Topology
theorem the_square_polynomial_size_of_any_logarithmic_coordinate_is_bounded_by_its_reference_size_times_an_arbitrarily_small_exponential_of_the_distance {θ:ℝ}(tp:0<θ):
    ∃C>0,∀w z:ℂ,(1+‖z‖)^2 ≤ C*(1+‖w‖)^2*Real.exp (θ*dist z w):=by
  let a:=θ/2
  have ap:0<a:=half_pos tp
  let B:=1+1/a
  have bp:0<B:=by dsimp [B];positivity
  refine ⟨B^2,sq_pos_of_pos bp,?_⟩
  intro w z
  let d:=dist z w
  have dn:0≤d:=dist_nonneg
  have normz:‖z‖≤‖w‖+d:=by simpa only [dist_zero_right,d,add_comm] using (dist_triangle z w 0)
  have h:1+d≤B*Real.exp (a*d):=by
    have m:1≤Real.exp (a*d):=Real.one_le_exp_iff.mpr (mul_nonneg ap.le dn)
    have v:a*d≤Real.exp (a*d):=by linarith only [Real.add_one_le_exp (a*d)]
    have v':d ≤ (1/a)*Real.exp (a*d):=by
      calc d≤Real.exp (a*d)/a:=(le_div_iff₀ ap).mpr (by simpa only [mul_comm] using v)
           _=_:=by ring
    dsimp only [B];nlinarith only [m,v']
  have big:1+‖z‖≤(1+‖w‖)*(B*Real.exp (a*d)):=by
    apply le_trans (b:=(1+‖w‖)*(1+d))
    · nlinarith only [normz,mul_nonneg (norm_nonneg w) dn]
    · exact mul_le_mul_of_nonneg_left h (by positivity)
  have sq:=pow_le_pow_left₀ (show 0≤1+‖z‖ by positivity) big 2
  apply sq.trans_eq
  rw [mul_pow,mul_pow,←Real.exp_nat_mul]
  dsimp only [a,d]
  push_cast
  rw [show (2:ℝ)*(θ/2*dist z w)=θ*dist z w by ring]
  ring
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_square_polynomial_size_of_any_logarithmic_coordinate_is_bounded_by_its_reference_size_times_an_arbitrarily_small_exponential_of_the_distance
