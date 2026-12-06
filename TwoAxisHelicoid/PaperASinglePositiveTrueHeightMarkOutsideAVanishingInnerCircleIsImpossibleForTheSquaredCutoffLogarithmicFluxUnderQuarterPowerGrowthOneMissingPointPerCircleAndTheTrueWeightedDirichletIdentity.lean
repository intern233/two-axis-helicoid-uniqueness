import TwoAxisHelicoid.PaperOnAnyTruePeriodicCircleWithAPrescribedCutAndAPositiveHeightMarkTheFullWeightedPolarDirichletEnergyIsStrictlyPositiveRegardlessOfTheLocationOfEitherMark
import TwoAxisHelicoid.PaperTheDerivativeOfTheCompleteRadialFluxAroundTheTrueLogarithmicCylinderEqualsTheFullAngularIntegralOfItsDivergenceWithTheSeamCancellingExactly
import TwoAxisHelicoid.SublinearSeparationLogEnergy
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Metric Topology MeasureTheory
open scoped Topology ContDiff Interval

/-- For a true squared phase cutoff the energy is the actual integrated
radial flux times four thirds. A positive mark past an entirely missing
inner circle forces a positive energy and contradicts quarter-power
growth. This includes an arbitrary angular position of the mark. -/
theorem a_squared_true_height_phase_with_a_zero_inner_circle_a_missing_point_on_each_circle_and_only_linear_physical_radial_flux_growth_cannot_have_any_positive_outer_mark
    (v F G w:ℂ→ℝ){A x₀ C:ℝ}(start:A<x₀)
    (jet:∀z:ℂ,A<z.re → ContDiffAt ℝ 1 v z ∧ ContDiffAt ℝ 1 F z ∧ ContDiffAt ℝ 1 G z ∧ ContinuousAt w z)
    (area:∀z:ℂ,A<z.re → (5/6:ℝ)≤w z ∧ w z≤1)
    (flux:∀z:ℂ,A<z.re → 2*F z=w z*v z*fderiv ℝ v z 1)
    (div:∀z:ℂ,A<z.re → fderiv ℝ F z 1+fderiv ℝ G z I=(3/4)*w z*sublinearSepGradSq v z)
    (seam:∀x:ℝ,A<x → G ⟨x,2*Real.pi⟩=G ⟨x,0⟩)
    (per:∀x≥x₀,Periodic (fun t:ℝ=>v ⟨x,t⟩) (2*Real.pi))
    (cut:∀x≥x₀,∃t:ℝ,v ⟨x,t⟩=0)(initial:∀t:ℝ,v ⟨x₀,t⟩=0)
    (upper:∀x≥x₀,∀t∈Icc (0:ℝ) (2*Real.pi),F ⟨x,t⟩≤C*Real.exp x):
    ∀x>x₀,∀t:ℝ,v ⟨x,t⟩≤0:=by
  let k:=2*Real.pi
  have kp:0<k:=mul_pos (by norm_num) Real.pi_pos
  let vθ:=fun x t:ℝ=>fderiv ℝ v ⟨x,t⟩ I
  let vx:=fun x t:ℝ=>fderiv ℝ v ⟨x,t⟩ 1
  let D:=fun x t:ℝ=>w ⟨x,t⟩*((vθ x t)^2+(vx x t)^2)
  let d:=fun x:ℝ=>∫t in 0..k,D x t
  let E:=fun x:ℝ=>(4/3)*(∫t in 0..k,F ⟨x,t⟩)
  have dl(x θ:ℝ):HasDerivAt (fun t:ℝ=>(⟨x,t⟩:ℂ)) I θ:=by
    have dd:HasDerivAt (fun t:ℝ=>(x:ℂ)+(t:ℂ)*I) (1*I) θ:=((ofRealCLM.hasFDerivAt.hasDerivAt.mul_const I).const_add (x:ℂ))
    simpa only [one_mul,Complex.mk_eq_add_mul_I] using dd
  have val(x:ℝ)(ax:A<x)(t:ℝ):HasDerivAt (fun y:ℝ=>v ⟨x,y⟩) (vθ x t) t:=((jet _ ax).1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (dl x t)
  have dc(x:ℝ)(ax:A<x)(a:ℂ):Continuous (fun t:ℝ=>fderiv ℝ v ⟨x,t⟩ a):=continuous_iff_continuousAt.mpr fun t=>(((jet _ ax).1.continuousAt_fderiv (by simp)).clm_apply continuousAt_const).comp (dl x t).continuousAt
  have wc(x:ℝ)(ax:A<x):Continuous (fun t:ℝ=>w ⟨x,t⟩):=continuous_iff_continuousAt.mpr fun t=>(jet _ ax).2.2.2.comp (dl x t).continuousAt
  have fc(x:ℝ)(ax:A<x):Continuous (fun t:ℝ=>F ⟨x,t⟩):=continuous_iff_continuousAt.mpr fun t=>(jet _ ax).2.1.continuousAt.comp (dl x t).continuousAt
  have de(x:ℝ)(hx:x₀≤x):HasDerivAt E (d x) x:=by
    have ax:=start.trans_le hx
    have hd:=the_radial_derivative_of_the_flux_of_a_continuously_differentiable_physical_field_on_a_logarithmic_cylinder_is_its_full_angular_divergence_integral F G A k kp.le (fun z a=>(jet z a).2.1) (fun z a=>(jet z a).2.2.1) seam x ax
    have ee:(4/3)*(∫t in 0..k,(fderiv ℝ F ⟨x,t⟩ 1+fderiv ℝ G ⟨x,t⟩ I))=d x:=by
      rw [←intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t _
      change (4/3)*(fderiv ℝ F ⟨x,t⟩ 1+fderiv ℝ G ⟨x,t⟩ I)=D x t
      rw [div (⟨x,t⟩:ℂ) ax]
      dsimp only [D,vθ,vx,sublinearSepGradSq];ring
    exact ee ▸ hd.const_mul (4/3)
  have ub(x:ℝ)(hx:x₀≤x):E x≤((4/3)*k*C)*Real.exp x:=by
    have le:=intervalIntegral.integral_mono_on kp.le ((fc x (start.trans_le hx)).intervalIntegrable (μ:=volume) 0 k) (intervalIntegrable_const (c:=C*Real.exp x)) (upper x hx)
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at le
    exact (mul_le_mul_of_nonneg_left le (by norm_num : (0:ℝ)≤4/3)).trans_eq (by ring)
  have eqFlux(x:ℝ)(hx:x₀≤x):3*E x=2*(∫t in 0..k,w ⟨x,t⟩*v ⟨x,t⟩*vx x t):=by
    have eq:(∫t in 0..k,w ⟨x,t⟩*v ⟨x,t⟩*vx x t)=2*(∫t in 0..k,F ⟨x,t⟩):=by
      rw [←intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t _
      exact (flux _ (start.trans_le hx)).symm
    rw [eq];dsimp only [E];ring
  have dp(x:ℝ)(hx:x₀≤x):0≤d x:=by
    apply intervalIntegral.integral_nonneg kp.le
    intro t _
    exact mul_nonneg ((by norm_num : (0:ℝ)≤5/6).trans (area _ (start.trans_le hx)).1) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have mon:MonotoneOn E (Ici x₀):=monotoneOn_of_hasDerivWithinAt_nonneg (f':=d) (convex_Ici _) (fun x hx=>(de x hx).continuousAt.continuousWithinAt) (fun x hx=>(de x (interior_subset hx)).hasDerivWithinAt) (fun x hx=>dp x (interior_subset hx))
  have init:E x₀=0:=by
    have z (t:ℝ):F ⟨x₀,t⟩=0:=by have q:=flux (⟨x₀,t⟩:ℂ) start;rw [initial t,mul_zero,zero_mul] at q;linarith
    simp [E,z]
  intro x xx t
  by_contra! hot
  have dx:0<d x:=a_nonconstant_periodic_circle_trace_having_a_true_zero_and_a_positive_mark_has_strictly_positive_full_weighted_polar_energy (fun y=>v ⟨x,y⟩) (vθ x) (vx x) (fun y=>w ⟨x,y⟩) kp (per x xx.le) (val x (start.trans xx)) (dc x (start.trans xx) I) (dc x (start.trans xx) 1).continuousOn (wc x (start.trans xx)).continuousOn (fun y _=>(by norm_num : (0:ℝ)<5/6).trans_le (area _ (start.trans xx)).1) (cut x xx.le) ⟨t,hot⟩
  have some:∃y≥x₀,0<E y:=by
    by_contra! absent
    have eq:E=ᶠ[𝓝 x] (fun _=>0):=by
      filter_upwards [lt_mem_nhds xx] with y hy
      exact le_antisymm (absent y hy.le) (init ▸ mon (show x₀∈Ici x₀ from mem_Ici.mpr le_rfl) (show y∈Ici x₀ from mem_Ici.mpr hy.le) hy.le)
    have ze:HasDerivAt E 0 x:=(hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq eq
    exact dx.ne' ((de x xx.le).unique ze)
  obtain ⟨y,yfar,positive⟩:=some
  exact a_positive_energy_for_the_squared_height_cutoff_with_exact_radial_flux_and_a_zero_on_each_physical_circle_cannot_grow_at_most_like_the_physical_radius E d (fun x t=>v ⟨x,t⟩) vθ vx (fun x t=>w ⟨x,t⟩) positive (fun x hx=>de x (yfar.trans hx)) (fun x hx=>ub x (yfar.trans hx)) (fun x hx=>per x (yfar.trans hx)) (fun x hx=>val x (start.trans_le (yfar.trans hx))) (fun x hx=>dc x (start.trans_le (yfar.trans hx)) I) (fun x hx=>cut x (yfar.trans hx)) (fun x hx=>⟨(dc x (start.trans_le (yfar.trans hx)) 1).continuousOn,(wc x (start.trans_le (yfar.trans hx))).continuousOn⟩) (fun x hx _ _=>area _ (start.trans_le (yfar.trans hx))) (fun x hx=>(eqFlux x (yfar.trans hx)).le) (fun _ _=>le_rfl)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_squared_true_height_phase_with_a_zero_inner_circle_a_missing_point_on_each_circle_and_only_linear_physical_radial_flux_growth_cannot_have_any_positive_outer_mark
