import TwoAxisHelicoid.PaperAHolomorphicFunctionOnThePuncturedLogarithmicProjectionPlaneWithStrictlySublinearGrowthAtBothEndsIsConstant
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Complex Topology
open scoped Topology
/-- Descent through the physical full turn uses local logarithms even at the conventional logarithm cut. A Fourier mode at either radial end is excluded by the corresponding strict subunit growth. -/
theorem an_entire_full_turn_periodic_holomorphic_function_with_strictly_subunit_radial_growth_in_both_directions_is_constant
    (F:ℂ→ℂ)(af:Differentiable ℂ F)(per:Periodic F (2*Real.pi*I))
    (left:Tendsto (fun z:ℂ=>‖F z‖*Real.exp z.re) (comap Complex.re atBot) (𝓝 0))
    (right:Tendsto (fun z:ℂ=>‖F z‖/Real.exp z.re) (comap Complex.re atTop) (𝓝 0)):
    ∃a:ℂ,∀z,F z=a:=by
  let g(q:ℂ):=F (Complex.log q)
  have pin(z:ℂ):g (Complex.exp z)=F z:=by
    obtain ⟨m,hm⟩:=Complex.exp_eq_exp_iff_exists_int.mp (Complex.exp_log (Complex.exp_ne_zero z))
    exact (congrArg F hm).trans (per.int_mul m z)
  have dg(q:ℂ)(qn:q≠0):DifferentiableAt ℂ g q:=by
    let l(t:ℂ):=Complex.log q+Complex.log (t/q)
    have near:DifferentiableAt ℂ Complex.log (q/q):=by simpa [qn] using Complex.differentiableAt_log Complex.one_mem_slitPlane
    have ratio:DifferentiableAt ℂ (fun t:ℂ=>t/q) q:=differentiableAt_id.div_const q
    have dl:DifferentiableAt ℂ l q:=((near.comp (f:=fun t:ℂ=>t/q) q ratio).const_add _)
    apply ((af (l q)).comp q dl).congr_of_eventuallyEq
    filter_upwards [isOpen_ne.mem_nhds qn] with t tn
    have et:Complex.exp (l t)=t:=by rw [show l t=Complex.log q+Complex.log (t/q) from rfl,Complex.exp_add,Complex.exp_log qn,Complex.exp_log (div_ne_zero tn qn)];field_simp
    exact (congrArg g et).symm.trans (pin _)
  have lbot:Tendsto Complex.log (𝓝[≠](0:ℂ)) (comap Complex.re atBot):=by
    rw [tendsto_comap_iff];simpa [Function.comp_def,Complex.log_re] using Real.tendsto_log_nhdsGT_zero.comp (tendsto_norm_nhdsNE_zero (E:=ℂ))
  have ltop:Tendsto Complex.log (cocompact ℂ) (comap Complex.re atTop):=by
    rw [tendsto_comap_iff];simpa [Function.comp_def,Complex.log_re] using Real.tendsto_log_atTop.comp (tendsto_norm_cocompact_atTop (E:=ℂ))
  have nn:∀ᶠ q:ℂ in 𝓝[≠](0:ℂ),q≠0:=self_mem_nhdsWithin
  have nf:∀ᶠ q:ℂ in cocompact ℂ,q≠0:=isCompact_singleton.compl_mem_cocompact
  have inside:Tendsto (fun q:ℂ=>q*g q) (𝓝[≠](0:ℂ)) (𝓝 0):=by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply (left.comp lbot).congr'
    filter_upwards [nn] with q qn
    simp [Complex.log_re,Real.exp_log (norm_pos_iff.mpr qn),g,mul_comm]
  have outside:Tendsto (fun q:ℂ=>g q/q) (cocompact ℂ) (𝓝 0):=by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply (right.comp ltop).congr'
    filter_upwards [nf] with q qn
    simp [Complex.log_re,Real.exp_log (norm_pos_iff.mpr qn),g]
  obtain ⟨a,ha⟩:=a_holomorphic_function_on_the_punctured_horizontal_plane_with_sublinear_growth_at_both_opposite_ends_is_constant g dg inside outside
  exact ⟨a,fun z=>(pin z).symm.trans (ha _ (Complex.exp_ne_zero z))⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_entire_full_turn_periodic_holomorphic_function_with_strictly_subunit_radial_growth_in_both_directions_is_constant
