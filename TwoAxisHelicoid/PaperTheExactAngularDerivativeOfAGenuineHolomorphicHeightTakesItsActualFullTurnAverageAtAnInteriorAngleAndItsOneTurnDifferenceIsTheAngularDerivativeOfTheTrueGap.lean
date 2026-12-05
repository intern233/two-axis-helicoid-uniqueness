import TwoAxisHelicoid.PaperThePositiveActualFullTurnComplexDifferenceHasAQuantitativeInteriorOscillationAndDerivativeBoundOnEveryEmbeddedLogarithmicDisk
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Shift
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Complex Metric Topology
open scoped Topology
def actualComplexFullTurnGap (F:ℂ→ℂ)(z:ℂ):ℂ:=F (z+2*Real.pi*I)-F z
def actualAngularHeightDerivative (F:ℂ→ℂ)(z:ℂ):ℝ:=(deriv F z*I).re
def actualSignedAngularHeightDeficit (F:ℂ→ℂ)(z:ℂ):ℝ:=actualAngularHeightDerivative F z-(actualComplexFullTurnGap F z).re/(2*Real.pi)
theorem at_each_actual_full_turn_of_a_holomorphic_height_an_interior_angular_derivative_equals_its_true_mean_and_the_angular_derivative_changes_by_the_real_full_turn_gap_differential
    (F:ℂ→ℂ)(z:ℂ)
    (hol:∀t∈Icc (0:ℝ) (2*Real.pi),DifferentiableAt ℂ F (z+(t:ℂ)*I)):
    (∃t∈Ioo (0:ℝ) (2*Real.pi),actualAngularHeightDerivative F (z+(t:ℂ)*I)=(actualComplexFullTurnGap F z).re/(2*Real.pi)) ∧
      actualAngularHeightDerivative F (z+2*Real.pi*I)-actualAngularHeightDerivative F z=actualAngularHeightDerivative (actualComplexFullTurnGap F) z:=by
  have p:0<2*Real.pi:=by positivity
  let H(t:ℝ):=(F (z+(t:ℂ)*I)).re
  let A(t:ℝ):=actualAngularHeightDerivative F (z+(t:ℂ)*I)
  have df(t:ℝ)(ht:t∈Icc (0:ℝ) (2*Real.pi)):HasDerivAt H (A t) t:=by
    have u:HasDerivAt (fun v:ℂ=>z+v*I) I (t:ℂ):=by simpa using ((hasDerivAt_id' (t:ℂ)).mul_const I).const_add z
    exact (((hol t ht).hasDerivAt.comp (t:ℂ) u).real_of_complex)
  obtain ⟨t,ht,eq⟩:=exists_hasDerivAt_eq_slope H A p (fun s hs=>(df s hs).continuousAt.continuousWithinAt) (fun s hs=>df s (Ioo_subset_Icc_self hs))
  constructor
  · refine ⟨t,ht,?_⟩
    simpa [H,A,actualComplexFullTurnGap] using eq
  · have dl:DifferentiableAt ℂ F (z+2*Real.pi*I):=by simpa using hol _ (right_mem_Icc.mpr p.le)
    have dr:DifferentiableAt ℂ F z:=by simpa using hol 0 (left_mem_Icc.mpr p.le)
    have ed:deriv (actualComplexFullTurnGap F) z=deriv F (z+2*Real.pi*I)-deriv F z:=by
      unfold actualComplexFullTurnGap
      rw [deriv_fun_sub ((differentiableAt_comp_add_right _).mpr dl) dr,deriv_comp_add_const]
    simp only [actualAngularHeightDerivative,ed,sub_mul,Complex.sub_re]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.at_each_actual_full_turn_of_a_holomorphic_height_an_interior_angular_derivative_equals_its_true_mean_and_the_angular_derivative_changes_by_the_real_full_turn_gap_differential
