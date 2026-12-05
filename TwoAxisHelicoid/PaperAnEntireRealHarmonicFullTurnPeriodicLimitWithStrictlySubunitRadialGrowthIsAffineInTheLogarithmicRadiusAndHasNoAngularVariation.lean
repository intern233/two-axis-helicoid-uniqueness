import TwoAxisHelicoid.PaperEveryFullTurnPeriodicEntireHolomorphicFunctionWithGrowthBelowTheFirstExponentialAngularModeIsConstant
import TwoAxisHelicoid.PaperIfTheActualRealHeightHasConstantFullTurnIncrementThenTheEntireHolomorphicDifferentialOnTheUnwrappedPlaneIsGenuinelyFullTurnPeriodic
import Mathlib.Analysis.Complex.Harmonic.Analytic
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Complex Metric InnerProductSpace Topology
open scoped Topology
/-- Compactness limits of the angular deficit can be real harmonic with no given complex companion or control on its imaginary part. -/
theorem an_entire_real_harmonic_full_turn_periodic_function_with_strictly_subunit_radial_growth_is_affine_in_the_logarithmic_radius
    (u:ℂ→ℝ)(hu:HarmonicOnNhd u univ)(per:Periodic u (2*Real.pi*I))
    {B k:ℝ}(bp:0<B)(k0:0≤k)(sk:k<1)(bound:∀z:ℂ,|u z| ≤ B*Real.exp (k*|z.re|)):
    ∃a b:ℝ,∀z:ℂ,u z=a*z.re+b:=by
  obtain ⟨F,af,real⟩:=hu.exists_analyticOnNhd_univ_re_eq
  have af':Differentiable ℂ F:=fun z=>(af z (mem_univ _)).differentiableAt
  have val(z:ℂ):(F z).re=u z:=congrFun real z
  have dfper:=if_the_real_height_has_a_constant_increment_under_one_genuine_translation_then_the_entire_holomorphic_differential_is_periodic_under_the_same_translation F af' (p:=2*Real.pi*I) (a:=0) (fun z=>by rw [val,val,per z,sub_self])
  have db(z:ℂ):‖deriv F z‖ ≤ (2*Real.exp 1*B*Real.exp k)*Real.exp (k*|z.re|):=by
    let V:=B*Real.exp (k*(|z.re|+1))
    have vp:0<V:=mul_pos bp (Real.exp_pos _)
    have t:∀w:ℂ,|w.re|≤|z.re|+1 → |u w|≤V:=fun w hw=>(bound w).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hw k0)) bp.le)
    have rz:|u z| ≤ V:=t z (by linarith)
    have osc(w:ℂ)(hw:w∈sphere z 1):(F w).re-(F z).re ≤ 2*V:=by
      have dist:‖w-z‖=1:=by simpa only [mem_sphere,dist_eq_norm] using hw
      have wr:|w.re-z.re| ≤ 1:=by simpa [←Complex.sub_re,dist] using (Complex.abs_re_le_norm (w-z))
      have wb:|w.re| ≤ |z.re|+1:=by
        calc |w.re|=|(w.re-z.re)+z.re|:=by ring_nf
             _ ≤ |w.re-z.re|+|z.re|:=abs_add_le _ _
             _ ≤ _:=by linarith
      rw [val,val]
      linarith [(le_abs_self (u w)).trans (t w wb),(neg_le_abs (u z)).trans rz]
    have h:=the_complex_derivative_of_a_holomorphic_height_companion_on_a_disk_is_bounded_by_the_boundary_height_oscillation_over_the_actual_radius F (z:=z) (r:=1) zero_lt_one (show 0<2*V by positivity) (af.mono (subset_univ _)) osc
    calc ‖deriv F z‖ ≤ Real.exp 1*(2*V)/1:=h
         _=_:=by dsimp only [V];rw [mul_add,mul_one,Real.exp_add];ring
  obtain ⟨C,constant⟩:=an_entire_full_turn_periodic_function_controlled_by_a_strictly_subunit_exponential_of_absolute_log_radius_is_constant (deriv F) af'.deriv dfper sk db
  let G(z:ℂ):=F z-C*z
  have dG(z:ℂ):HasDerivAt G 0 z:=by
    simpa only [G,Pi.sub_apply,constant,mul_one,sub_self] using! (af' z).hasDerivAt.sub ((hasDerivAt_id' z).const_mul C)
  have eq(z:ℂ):F z=C*z+F 0:=by
    have v:=is_const_of_deriv_eq_zero (f:=G) (fun z=>(dG z).differentiableAt) (fun z=>(dG z).deriv) z 0
    dsimp only [G] at v
    rw [mul_zero,sub_zero] at v
    exact (sub_eq_iff_eq_add.mp v).trans (add_comm _ _)
  have zero:C.im=0:=by
    have eqp:=congrArg Complex.re (eq (2*Real.pi*I))
    have per0:u (2*Real.pi*I)=u 0:=by simpa using per 0
    rw [val,per0,←val 0,Complex.add_re,Complex.mul_re] at eqp
    simp at eqp
    nlinarith [Real.pi_pos]
  exact ⟨C.re,(F 0).re,fun z=>by rw [←val,eq,Complex.add_re,Complex.mul_re,zero,zero_mul,sub_zero]⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_entire_real_harmonic_full_turn_periodic_function_with_strictly_subunit_radial_growth_is_affine_in_the_logarithmic_radius
