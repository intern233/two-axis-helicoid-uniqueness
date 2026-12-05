import TwoAxisHelicoid.PaperAHolomorphicFunctionOnThePuncturedLogarithmicProjectionPlaneWithStrictlySublinearGrowthAtBothEndsIsConstant
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Complex Metric InnerProductSpace Topology
open scoped Topology
/-- The angular and radial derivatives of an actual real height are controlled by the oscillation of that determined height alone. The imaginary primitive can be arbitrarily large. -/
theorem the_complex_derivative_of_a_holomorphic_height_companion_on_a_disk_is_bounded_by_the_boundary_height_oscillation_over_the_actual_radius
    (F:ℂ→ℂ){z:ℂ}{r B:ℝ}(rp:0<r)(bp:0<B)(an:AnalyticOnNhd ℂ F (closedBall z r))
    (bound:∀w∈sphere z r,(F w).re-(F z).re ≤ B):
    ‖deriv F z‖ ≤ Real.exp 1*B/r:=by
  let Q(w:ℂ):=Complex.exp ((F w-F z)/(B:ℂ))
  have reg(w:ℂ)(hw:w∈closedBall z r):DifferentiableAt ℂ Q w:=(((an w hw).differentiableAt.sub_const (F z)).div_const (B:ℂ)).cexp
  have dQ:DifferentiableOn ℂ Q (closedBall z r):=fun w hw=>(reg w hw).differentiableWithinAt
  have hd:DiffContOnCl ℂ Q (ball z r):=dQ.diffContOnCl_ball Subset.rfl
  have top(w:ℂ)(hw:w∈sphere z r):‖Q w‖ ≤ Real.exp 1:=by
    rw [show ‖Q w‖=Real.exp (((F w-F z)/(B:ℂ)).re) from Complex.norm_exp _]
    apply Real.exp_le_exp.mpr
    rw [Complex.div_ofReal_re,Complex.sub_re,div_le_one bp]
    exact bound w hw
  have hz:z∈closedBall z r:=mem_closedBall_self rp.le
  have dc:=(((an z hz).differentiableAt.hasDerivAt.sub_const (F z)).div_const (B:ℂ)).cexp
  have eq:deriv Q z=(deriv F z)/(B:ℂ):=by simpa [Q] using dc.deriv
  have m:=Complex.norm_deriv_le_of_forall_mem_sphere_norm_le rp hd top
  rw [eq,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos bp] at m
  have h:‖deriv F z‖ ≤ Real.exp 1/r*B:=(div_le_iff₀ bp).mp m
  calc ‖deriv F z‖ ≤ Real.exp 1/r*B:=h
       _=Real.exp 1*B/r:=by ring
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_complex_derivative_of_a_holomorphic_height_companion_on_a_disk_is_bounded_by_the_boundary_height_oscillation_over_the_actual_radius
