import TwoAxisHelicoid.PaperTheComplexDifferentialOfARealHarmonicHeightOnAnyConformalDiskIsControlledByTheActualHeightOscillationOnItsBoundaryCircle
import Mathlib.Analysis.Calculus.Deriv.Shift
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Complex Metric InnerProductSpace Topology
open scoped Topology
theorem if_the_real_height_has_a_constant_increment_under_one_genuine_translation_then_the_entire_holomorphic_differential_is_periodic_under_the_same_translation
    (F:ℂ→ℂ)(af:Differentiable ℂ F){p:ℂ}{a:ℝ}(inc:∀z:ℂ,(F (z+p)).re-(F z).re=a):
    Periodic (deriv F) p:=by
  let H(z:ℂ):=F (z+p)-F z
  have d(z:ℂ):HasDerivAt H (deriv F (z+p)-deriv F z) z:=by
    apply HasDerivAt.sub _ (af z).hasDerivAt
    simpa [Function.comp_def] using! ((af (z+p)).hasDerivAt.comp z ((hasDerivAt_id' z).add_const p))
  have dh:Differentiable ℂ H:=fun z=>(d z).differentiableAt
  have ah:AnalyticOnNhd ℂ H univ:=dh.differentiableOn.analyticOnNhd isOpen_univ
  intro z
  by_contra no
  have h:0<‖deriv F (z+p)-deriv F z‖:=norm_pos_iff.mpr (sub_ne_zero.mpr no)
  let B:=‖deriv F (z+p)-deriv F z‖/(2*Real.exp 1)
  have bp:0<B:=div_pos h (by positivity)
  have lim:=the_complex_derivative_of_a_holomorphic_height_companion_on_a_disk_is_bounded_by_the_boundary_height_oscillation_over_the_actual_radius H (z:=z) (r:=1) zero_lt_one bp (ah.mono (subset_univ _)) (fun w _=>by change (F (w+p)).re-(F w).re-((F (z+p)).re-(F z).re)≤B;rw [inc,inc,sub_self];exact bp.le)
  rw [(d z).deriv,div_one] at lim
  have eq:Real.exp 1*B=‖deriv F (z+p)-deriv F z‖/2:=by dsimp only [B];field_simp
  rw [eq] at lim
  linarith
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.if_the_real_height_has_a_constant_increment_under_one_genuine_translation_then_the_entire_holomorphic_differential_is_periodic_under_the_same_translation
