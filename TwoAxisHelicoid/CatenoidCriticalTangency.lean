import TwoAxisHelicoid.CatenoidMinimalMaximum
import TwoAxisHelicoid.NoncriticalLevelTangency

namespace TwoAxisHelicoid
open Complex Set Filter Topology InnerProductSpace
open scoped Topology ContDiff

/-- The fixed catenoid scale is constant on a genuine neighborhood of
the actual comparison leaf parameter. -/
theorem catenoid_leaf_scale_germ {a : ℝ} {b : ℂ}
    (positive : 0<a) (band : |b.re|<1/2) (inside : a • standardCatenoid b∈CatenoidThinCone) :
    (fun v => catenoidLeafScale (a • standardCatenoid v)) =ᶠ[𝓝 b] fun _ => a := by
  have continuous : ContinuousAt (fun v => a • standardCatenoid v) b :=
    (standardCatenoid_regular_minimal.1 b (mem_univ _)).continuousAt.const_smul a
  have bands : ∀ᶠ v in 𝓝 b, |v.re|<1/2 :=
    Complex.continuous_re.continuousAt.abs.eventually_lt continuousAt_const band
  filter_upwards [bands,continuous (catenoidThinCone_open.mem_nhds inside)] with v hv hi
  exact catenoidLeafScale_on_leaf positive hv hi

/-- A critical point of the catenoid parameter on the given surface
is a genuine tangent contact with its explicitly selected minimal
catenoid leaf. -/
theorem catenoid_parameter_critical_tangent {X : ℂ → Fin 3 → ℝ} {z : ℂ}
    (dx : DifferentiableAt ℝ X z) (regular : Function.Injective (fderiv ℝ X z))
    (inside : X z∈CatenoidThinCone) (critical : fderiv ℝ (catenoidLeafScale ∘ X) z=0) :
    ∃ b : ℂ, |b.re|<1/2 ∧ X z=catenoidLeafScale (X z) • standardCatenoid b ∧
      (fderiv ℝ X z).range=
        (fderiv ℝ (fun v => catenoidLeafScale (X z) • standardCatenoid v) b).range := by
  obtain ⟨positive,b,band,meet⟩ := catenoidThinCone_actual_leaf inside
  let a := catenoidLeafScale (X z)
  let Y := fun v => a • standardCatenoid v
  have data := scaled_catenoid_minimal_data positive.ne' b
  have dy : DifferentiableAt ℝ Y b :=
    ((standardCatenoid_regular_minimal.1 b (mem_univ _)).differentiableAt.const_smul a)
  have germ := catenoid_leaf_scale_germ positive band (meet ▸ inside)
  have level : fderiv ℝ (catenoidLeafScale ∘ Y) b=0 := by
    exact germ.fderiv_eq.trans (by simp)
  exact ⟨b,band,meet,noncritical_level_surface_tangency
    (catenoidLeafScale_analytic inside).differentiableAt dx dy regular data.2.2 meet
    (catenoidLeafScale_radial_derivative inside).2 critical level⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.catenoid_parameter_critical_tangent
