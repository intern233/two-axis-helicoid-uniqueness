import TwoAxisHelicoid.CompactIntegralDerivative
import TwoAxisHelicoid.SublinearSeparationLogEquation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Metric Topology MeasureTheory
open scoped Topology ContDiff Interval
/-- Divergence theorem on each entire logarithmic circle, with only C¹
data on the physical half-cylinder. The two endpoints in angle cancel. -/
theorem the_radial_derivative_of_the_flux_of_a_continuously_differentiable_physical_field_on_a_logarithmic_cylinder_is_its_full_angular_divergence_integral
    (fx fy:ℂ→ℝ)(A k:ℝ)(kp:0≤k)
    (sx:∀z:ℂ,A<z.re → ContDiffAt ℝ 1 fx z)(sy:∀z:ℂ,A<z.re → ContDiffAt ℝ 1 fy z)
    (seam:∀s:ℝ,A<s → fy ⟨s,k⟩=fy ⟨s,0⟩)
    (x:ℝ)(ax:A<x):
    HasDerivAt (fun s:ℝ=>∫ θ in (0:ℝ)..k,fx ⟨s,θ⟩)
      (∫ θ in (0:ℝ)..k,(fderiv ℝ fx ⟨x,θ⟩ 1+fderiv ℝ fy ⟨x,θ⟩ I)) x:=by
  let p:=fun w:ℝ×ℝ=>(⟨w.1,w.2⟩:ℂ)
  have pc:Continuous p:=by dsimp [p];simp_rw [Complex.mk_eq_add_mul_I];fun_prop
  have sxline(s y:ℝ):HasDerivAt (fun t:ℝ=>(⟨t,y⟩:ℂ)) 1 s:=by
    simpa only [Complex.mk_eq_add_mul_I] using! (ofRealCLM.hasFDerivAt.hasDerivAt.add_const ((y:ℂ)*I) : HasDerivAt (fun t:ℝ=>(t:ℂ)+(y:ℂ)*I) 1 s)
  have syline(s y:ℝ):HasDerivAt (fun t:ℝ=>(⟨s,t⟩:ℂ)) I y:=by
    have d:HasDerivAt (fun t:ℝ=>(s:ℂ)+(t:ℂ)*I) (1*I) y:=((ofRealCLM.hasFDerivAt.hasDerivAt.mul_const I).const_add (s:ℂ))
    simpa only [one_mul,Complex.mk_eq_add_mul_I] using d
  let l:=(A+x)/2
  let u:=x+1
  have al:A<l:=by dsimp [l];linarith
  have lx:x∈Ioo l u:=by dsimp [l,u];constructor <;> linarith
  let K:=Icc l u ×ˢ Icc 0 k
  have inside(w:ℝ×ℝ)(hw:w∈K):A<(p w).re:=al.trans_le hw.1.1
  have f0:ContinuousOn (fun w:ℝ×ℝ=>(fx (p w):ℂ)) K:=fun w hw=>((ofRealCLM.continuous.continuousAt.comp (sx _ (inside w hw)).continuousAt).comp pc.continuousAt).continuousWithinAt
  have f1:ContinuousOn (fun w:ℝ×ℝ=>((fderiv ℝ fx (p w) 1:ℝ):ℂ)) K:=fun w hw=>(ofRealCLM.continuous.continuousAt.comp (((sx _ (inside w hw)).continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const |>.comp pc.continuousAt)).continuousWithinAt
  have dd:=hasDerivAt_intervalIntegral_compact (F:=fun t θ:ℝ=>(fx ⟨t,θ⟩:ℂ)) (F':=fun t θ:ℝ=>((fderiv ℝ fx ⟨t,θ⟩ 1:ℝ):ℂ)) lx kp f0 f1 (fun s hs y _=>ofRealCLM.hasFDerivAt.comp_hasDerivAt s (((sx _ (al.trans hs.1)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s (sxline s y)))
  have xd:HasDerivAt (fun s:ℝ=>∫ θ in (0:ℝ)..k,fx ⟨s,θ⟩) (∫ θ in (0:ℝ)..k,fderiv ℝ fx ⟨x,θ⟩ 1) x:=by
    simpa only [intervalIntegral.integral_ofReal,Function.comp_def,Complex.reCLM_apply,ofReal_re] using! reCLM.hasFDerivAt.comp_hasDerivAt x dd
  have cx:Continuous (fun θ:ℝ=>fderiv ℝ fx ⟨x,θ⟩ 1):=continuous_iff_continuousAt.mpr fun θ=>(((sx _ ax).continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const).comp (syline x θ).continuousAt
  have cy:Continuous (fun θ:ℝ=>fderiv ℝ fy ⟨x,θ⟩ I):=continuous_iff_continuousAt.mpr fun θ=>(((sy _ ax).continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const).comp (syline x θ).continuousAt
  have dθ(θ:ℝ):HasDerivAt (fun t:ℝ=>fy ⟨x,t⟩) (fderiv ℝ fy ⟨x,θ⟩ I) θ:=((sy _ ax).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt θ (syline x θ)
  have zero:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _=>dθ θ) (cy.intervalIntegrable (μ:=volume) 0 k)
  rw [seam x ax,sub_self] at zero
  rwa [intervalIntegral.integral_add (cx.intervalIntegrable ..) (cy.intervalIntegrable ..),zero,add_zero]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_radial_derivative_of_the_flux_of_a_continuously_differentiable_physical_field_on_a_logarithmic_cylinder_is_its_full_angular_divergence_integral
