import TwoAxisHelicoid.PaperAnyOriginalProjectedOneTurnWithinOneEighthOfARoundCircleClosesByItsEndpointChordAndHasAnExplicitHomotopyOfClosedLoopsThroughTheSamePuncturedAnnulus
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped Topology unitInterval
theorem any_trace_remaining_within_one_eighth_of_a_positive_radius_about_a_moving_circle_point_has_a_continuous_argument_given_by_the_true_phase_plus_the_principal_argument_of_its_rotated_position
    (γ:C(unitInterval,ℂ))(θ:C(unitInterval,ℝ)){r:ℝ}(rp:0<r)
    (near:∀t:unitInterval,dist (γ t) ((r:ℂ)*Complex.exp ((θ t:ℂ)*Complex.I))≤r/8):
    ∃A:C(unitInterval,ℝ),∀t:unitInterval,A t=θ t+Complex.arg (γ t/Complex.exp ((θ t:ℂ)*Complex.I)) ∧
      γ t=(‖γ t‖:ℂ)*Complex.exp ((A t:ℂ)*Complex.I):=by
  let D:=fun t:unitInterval=>Complex.exp ((θ t:ℂ)*Complex.I)
  have dn(t:unitInterval):‖D t‖=1:=Complex.norm_exp_ofReal_mul_I _
  have nz(t:unitInterval):D t≠0:=Complex.exp_ne_zero _
  let Y:=fun t:unitInterval=>γ t/D t
  have cd:Continuous D:=by dsimp [D];fun_prop
  have cy:Continuous Y:=γ.continuous.div cd nz
  have delta(t:unitInterval):‖Y t-(r:ℂ)‖≤r/8:=by
    have eq:Y t-(r:ℂ)=(γ t-(r:ℂ)*D t)/D t:=by dsimp [Y];field_simp [nz t]
    rw [eq,norm_div,dn,div_one,←dist_eq_norm]
    exact near t
  have slit(t:unitInterval):Y t∈Complex.slitPlane:=by
    apply Complex.mem_slitPlane_iff.mpr
    left
    have h:=Complex.abs_re_le_norm (Y t-(r:ℂ))
    rw [Complex.sub_re,Complex.ofReal_re] at h
    have z:-(r/8)≤(Y t).re-r:=(abs_le.mp (h.trans (delta t))).1
    linarith
  have ca:Continuous (fun t=>Complex.arg (Y t)):=continuous_iff_continuousAt.mpr fun t=>(Complex.continuousAt_arg (slit t)).comp cy.continuousAt
  let A:C(unitInterval,ℝ):=⟨fun t=>θ t+Complex.arg (Y t),θ.continuous.add ca⟩
  refine ⟨A,?_⟩
  intro t
  refine ⟨rfl,?_⟩
  have restore:Y t*D t=γ t:=div_mul_cancel₀ _ (nz t)
  have norm:‖Y t‖=‖γ t‖:=by dsimp [Y];rw [norm_div,dn,div_one]
  change γ t=(‖γ t‖:ℂ)*Complex.exp (((θ t+Complex.arg (Y t):ℝ):ℂ)*Complex.I)
  rw [Complex.ofReal_add,add_mul,Complex.exp_add,←norm]
  calc
    γ t=Y t*D t:=restore.symm
    _=((‖Y t‖:ℂ)*Complex.exp ((Complex.arg (Y t):ℂ)*Complex.I))*D t:=by rw [Complex.norm_mul_exp_arg_mul_I]
    _=_:=by dsimp only [D];ring
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.any_trace_remaining_within_one_eighth_of_a_positive_radius_about_a_moving_circle_point_has_a_continuous_argument_given_by_the_true_phase_plus_the_principal_argument_of_its_rotated_position
