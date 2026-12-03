module

public import TwoAxisHelicoid.EssentialAnnularBoundary
public import TwoAxisHelicoid.FourEdgeLogExtension
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic.LinearCombination

public section
namespace TwoAxisHelicoid
open Complex Filter Topology

/-- A local holomorphic logarithm of a unit at zero, including the value
of the unit itself. Normalizing the unit at zero allows any argument. -/
theorem analytic_unit_log_near_zero {B : ℂ → ℂ} (an : AnalyticAt ℂ B 0) (nz : B 0≠0) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F 0 ∧ ∀ᶠ z in 𝓝 (0:ℂ), exp (F z)=B z := by
  let V (z : ℂ) := B z/B 0
  have v0 : V 0=1 := div_self nz
  have ca : AnalyticAt ℂ V 0 := an.div analyticAt_const nz
  have at0 : V 0∈slitPlane := v0 ▸ one_mem_slitPlane
  have slit : ∀ᶠ z in 𝓝 (0:ℂ), V z∈slitPlane := ca.continuousAt (isOpen_slitPlane.mem_nhds at0)
  refine ⟨fun z => log (B 0)+log (V z),analyticAt_const.add ((analyticAt_clog at0).comp ca),?_⟩
  filter_upwards [slit] with z hz
  rw [exp_add,exp_log nz,exp_log (slitPlane_ne_zero hz),mul_comm]
  exact div_mul_cancel₀ _ nz

/-- A closed logarithm of p^m times a factor with a closed logarithm
forces m=0 on any coordinate loop p with a nonzero logarithmic
increment. No sign or particular parametrization of the turn is needed. -/
theorem essential_loop_integer_factor (p : C(unitInterval,ℂ)) (non : ∀ s, p s≠0)
    (essential : ¬∃ v : C(unitInterval,ℂ), (∀ s, exp (v s)=p s) ∧ v 1=v 0)
    (m : ℤ) (F L : C(unitInterval,ℂ)) (loopF : F 1=F 0) (loopL : L 1=L 0)
    (factor : ∀ s, exp (L s)=(p s)^m*exp (F s)) : m=0 := by
  obtain ⟨k,lift⟩ := interval_chord_log p non
  have dk : k 1≠k 0 := fun eq => essential ⟨k,lift,eq⟩
  let Q : C(unitInterval,ℂ) := ⟨fun s => (m:ℂ)*k s+F s,(continuous_const.mul k.continuous).add F.continuous⟩
  have same (s : unitInterval) : exp (L s)=exp (Q s) := by
    change exp (L s)=exp ((m:ℂ)*k s+F s)
    rw [exp_add,exp_int_mul,lift,factor]
  have inc := interval_exp_lift_increment L Q same
  change L 1-L 0=(m:ℂ)*k 1+F 1-((m:ℂ)*k 0+F 0) at inc
  rw [loopL,loopF,sub_self] at inc
  have product : (m:ℂ)*(k 1-k 0)=0 := by linear_combination -inc
  have cast := (mul_eq_zero.mp product).resolve_right (sub_ne_zero.mpr dk)
  exact_mod_cast cast

end TwoAxisHelicoid
