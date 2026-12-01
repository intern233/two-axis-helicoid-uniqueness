import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Interval
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Actual interval integration as a bounded complex-linear functional -/
noncomputable section
namespace TwoAxisHelicoid
open Set MeasureTheory

/-- Integration of a continuous function on a compact interval. The clamped
extension affects no point of the actual integration interval. -/
def compactIntervalIntegralCLM (l u : ℝ) (hlu : l≤u) : C(Icc l u,ℂ) →L[ℂ] ℂ := by
  let J : C(Icc l u,ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∫ x : ℝ in l..u, f (projIcc l u hlu x)
      map_add' := by
        intro f g
        exact intervalIntegral.integral_add
          ((f.continuous.comp continuous_projIcc).intervalIntegrable l u)
          ((g.continuous.comp continuous_projIcc).intervalIntegrable l u)
      map_smul' := by
        intro c f
        exact intervalIntegral.integral_smul c _ }
  apply J.mkContinuous (u-l)
  intro f
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=l) (b:=u) (fun x _ => f.norm_coe_le_norm (projIcc l u hlu x))
  simpa only [J,LinearMap.coe_mk,AddHom.coe_mk,abs_of_nonneg (sub_nonneg.mpr hlu),mul_comm] using h

/-- Literal agreement with any ambient integrand having the prescribed values
on the compact interval. -/
theorem compactIntervalIntegralCLM_eq (l u : ℝ) (hlu : l≤u) (f : C(Icc l u,ℂ))
    (g : ℝ → ℂ) (h : ∀ x (hx : x∈Icc l u),f ⟨x,hx⟩=g x) :
    compactIntervalIntegralCLM l u hlu f=∫ x : ℝ in l..u,g x := by
  apply intervalIntegral.integral_congr
  intro x hx
  have hm : x∈Icc l u := by simpa only [uIcc_of_le hlu] using hx
  change f (projIcc l u hlu x)=g x
  rw [show projIcc l u hlu x=⟨x,hm⟩ from projIcc_of_mem hlu hm]
  exact h x hm

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.compactIntervalIntegralCLM_eq
