import TwoAxisHelicoid.PaperEveryTrueAngularDirichletArcHasTheSharpIntervalPoincareBoundIncludingTheExactlyHalfFrequencyOnOneWholePhysicalTurn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function MeasureTheory Filter
open scoped Topology Interval

theorem on_a_full_angular_circle_any_periodic_real_field_with_one_actual_zero_has_the_exact_one_quarter_poincare_energy_bound
    (v d:ℝ→ℝ)(pv:Periodic v (2*Real.pi))(dv:∀t,HasDerivAt v (d t) t)(cd:Continuous d)(zero:∃t,v t=0):
    (1/4:ℝ)*(∫t in 0..2*Real.pi,(v t)^2)≤∫t in 0..2*Real.pi,(d t)^2:=by
  obtain ⟨s,hs⟩:=zero
  let k:=2*Real.pi
  have kp:0<k:=by dsimp [k];positivity
  have pd:Periodic d k:=by
    intro t
    have eq:(fun x=>v (x+k))=v:=funext pv
    have add:=((dv (t+k)).comp t ((hasDerivAt_id' t).add_const k))
    have a:HasDerivAt (fun x=>v (x+k)) (d (t+k)) t:=by simpa only [Function.comp_def,id_eq,mul_one] using add
    rw [eq] at a
    exact a.unique (dv t)
  have ps:Periodic (fun t=>(v t)^2) k:=fun t=>congrArg (fun a:ℝ=>a^2) (pv t)
  have ds:Periodic (fun t=>(d t)^2) k:=fun t=>congrArg (fun a:ℝ=>a^2) (pd t)
  have core:=sharp_angular_dirichlet_energy_on_an_actual_interval_for_every_frequency_times_width_at_most_pi v d (a:=s) (b:=s+k) (κ:=1/2) (by linarith) (by norm_num) (by dsimp [k];linarith) hs ((pv s).trans hs) (fun x _=>dv x) cd.continuousOn
  rw [ps.intervalIntegral_add_eq s 0,ds.intervalIntegral_add_eq s 0,zero_add] at core
  norm_num at core ⊢
  exact core

theorem on_a_complete_circle_with_one_zero_the_weighted_radial_flux_is_at_most_the_full_weighted_dirichlet_energy_divided_by_the_minimum_conductivity
    (v d u w:ℝ→ℝ){m:ℝ}(mp:0≤m)(pv:Periodic v (2*Real.pi))(dv:∀t,HasDerivAt v (d t) t)(cd:Continuous d)(zero:∃t,v t=0)
    (uc:ContinuousOn u (Icc 0 (2*Real.pi)))(wc:ContinuousOn w (Icc 0 (2*Real.pi)))
    (bounds:∀t∈Icc 0 (2*Real.pi),m≤w t ∧ w t≤1):
    m*(∫t in 0..2*Real.pi,w t*v t*u t)≤∫t in 0..2*Real.pi,w t*((d t)^2+(u t)^2):=by
  let k:=2*Real.pi
  have kp:0≤k:=by dsimp [k];positivity
  have vc:Continuous v:=continuous_iff_continuousAt.mpr fun t=>(dv t).continuousAt
  have poin:=on_a_full_angular_circle_any_periodic_real_field_with_one_actual_zero_has_the_exact_one_quarter_poincare_energy_bound v d pv dv cd zero
  have vi:IntervalIntegrable (fun t=>(v t)^2) volume 0 k:=(vc.pow 2).intervalIntegrable ..
  have di:IntervalIntegrable (fun t=>(d t)^2) volume 0 k:=(cd.pow 2).intervalIntegrable ..
  have ui:IntervalIntegrable (fun t=>(u t)^2) volume 0 k:=(uc.pow 2).intervalIntegrable_of_Icc kp
  have fi:IntervalIntegrable (fun t=>w t*v t*u t) volume 0 k:=((wc.mul vc.continuousOn).mul uc).intervalIntegrable_of_Icc kp
  have ei:IntervalIntegrable (fun t=>w t*((d t)^2+(u t)^2)) volume 0 k:=(wc.mul ((cd.pow 2).continuousOn.add (uc.pow 2))).intervalIntegrable_of_Icc kp
  have cross:=intervalIntegral.integral_mono_on kp fi ((vi.const_mul (1/4:ℝ)).add ui) (fun t ht=>show w t*v t*u t≤(1/4)*(v t)^2+(u t)^2 by
    have w0:=mp.trans (bounds t ht).1
    have y:0≤(1/4:ℝ)*(v t)^2+(u t)^2:=by positivity
    have small:=mul_le_mul_of_nonneg_left (show v t*u t≤(1/4)*(v t)^2+(u t)^2 by nlinarith only [sq_nonneg (v t/2-u t)]) w0
    nlinarith only [small,mul_le_mul_of_nonneg_right (bounds t ht).2 y])
  rw [intervalIntegral.integral_add (vi.const_mul _) ui,intervalIntegral.integral_const_mul] at cross
  have low:=intervalIntegral.integral_mono_on kp ((di.add ui).const_mul m) ei (fun t ht=>show m*((d t)^2+(u t)^2)≤_ from mul_le_mul_of_nonneg_right (bounds t ht).1 (by positivity))
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add di ui] at low
  apply le_trans _ low
  apply mul_le_mul_of_nonneg_left _ mp
  exact cross.trans (add_le_add poin le_rfl)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.on_a_complete_circle_with_one_zero_the_weighted_radial_flux_is_at_most_the_full_weighted_dirichlet_energy_divided_by_the_minimum_conductivity
