import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic

noncomputable section
namespace TwoAxisHelicoid.Paper
open MeasureTheory Filter Set Topology Metric
open scoped Topology ENNReal unitInterval Interval

/-- Continuous accumulated length for an arbitrary finite nonnegative
speed on the unit interval. No global regularity of a coordinate
derivative at the two endpoints is needed. -/
theorem finite_interval_speed_has_continuous_clock (w:ℝ→ℝ≥0∞)
    (finite:(∫⁻ t in Icc (0:ℝ) 1,w t)≠⊤) :
    ∃ τ:C(unitInterval,ℝ),τ 0=0 ∧ ∀ s t:unitInterval,s≤t →
      τ t-τ s=(∫⁻ x in Icc (s:ℝ) (t:ℝ),w x).toReal := by
  let ν:Measure ℝ:=(volume.withDensity w).restrict (Icc 0 1)
  let _ : IsFiniteMeasure ν:=⟨by
    change ((volume.withDensity w).restrict (Icc 0 1)) univ<⊤
    rw [Measure.restrict_apply_univ,withDensity_apply _ measurableSet_Icc]
    exact finite.lt_top⟩
  let _ : NullSingletonClass ν:=by dsimp [ν];infer_instance
  let f:=fun x:ℝ=>∫ t in (0:ℝ)..x,(1:ℝ) ∂ν
  have integrable (a b:ℝ):IntervalIntegrable (fun _:ℝ=>(1:ℝ)) ν a b:=intervalIntegrable_const
  have cf:Continuous f:=intervalIntegral.continuous_primitive integrable 0
  let τ:C(unitInterval,ℝ):=⟨fun s=>f s,cf.comp continuous_subtype_val⟩
  refine ⟨τ,?_,?_⟩
  · change (∫ t in (0:ℝ)..0,(1:ℝ) ∂ν)=0
    simp
  · intro s t st
    change f t-f s=_
    have add:=intervalIntegral.integral_add_adjacent_intervals (integrable 0 s) (integrable s t)
    have eq:f t-f s=∫ x in (s:ℝ)..(t:ℝ),(1:ℝ) ∂ν:=by dsimp [f];linarith only [add]
    rw [eq,intervalIntegral.integral_of_le st,setIntegral_const,smul_eq_mul,mul_one,Measure.real]
    congr 1
    rw [Measure.restrict_apply measurableSet_Ioc,inter_eq_left.mpr
      (show Ioc (s:ℝ) (t:ℝ)⊆Icc (0:ℝ) 1 from fun y hy=>⟨s.2.1.trans hy.1.le,hy.2.trans t.2.2⟩),
      withDensity_apply _ measurableSet_Ioc,restrict_Ioc_eq_restrict_Icc]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.finite_interval_speed_has_continuous_clock
