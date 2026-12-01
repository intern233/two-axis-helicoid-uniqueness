import TwoAxisHelicoid.HolomorphicImmersionCoordinateChange
import TwoAxisHelicoid.ExteriorHeightGaussPoles

/-! The actual coordinate and Gauss-log one-forms under an arbitrary
regular holomorphic change of end coordinate, including the Jacobian. -/
namespace TwoAxisHelicoid
open Complex Set Filter
open scoped Topology

theorem actual_end_coefficient_pullback {X Y : ℂ → Fin 3 → ℝ} {u : ℂ → ℂ}
    (au : AnalyticAt ℂ u 0) (uz : u 0=0) (un : deriv u 0≠0)
    (eq : Y =ᶠ[𝓝[≠] (0:ℂ)] X ∘ u)
    (reg : ∀ᶠ z in 𝓝[≠] (0:ℂ),DifferentiableAt ℝ X z ∧ DifferentiableAt ℂ (immersionGaussMap X) z) :
    ∀ᶠ z in 𝓝[≠] (0:ℂ),
      (∀ j,immersionComplexCoefficient Y z j=deriv u z*immersionComplexCoefficient X (u z) j) ∧
      immersionGaussLogDerivative Y z=deriv u z*immersionGaussLogDerivative X (u z) := by
  have tu : Tendsto u (𝓝[≠] (0:ℂ)) (𝓝[≠] 0) := by
    simpa only [uz] using au.differentiableAt.hasDerivAt.tendsto_nhdsNE un
  have near := au.eventually_analyticAt.filter_mono (nhdsWithin_le_nhds (s:=({0}:Set ℂ)ᶜ))
  have non := (au.deriv.continuousAt.eventually_ne un).filter_mono (nhdsWithin_le_nhds (s:=({0}:Set ℂ)ᶜ))
  have coeff := (spatial_equal_germ_end_coefficients eq).1
  have gg : immersionGaussMap Y =ᶠ[𝓝[≠] (0:ℂ)] (immersionGaussMap X) ∘ u := by
    filter_upwards [coeff,tu.eventually reg,near,non] with z hz hr ha hn
    change nullGauss (immersionComplexCoefficient Y z)=_
    rw [hz]
    exact immersionGaussMap_comp_holomorphic hr.1 ha.differentiableAt.hasDerivAt hn
  filter_upwards [coeff,tu.eventually reg,near,punctured_germ_eventually_local gg] with z hz hr ha he
  refine ⟨fun j=>(congrFun hz j).trans (immersionComplexCoefficient_comp_holomorphic hr.1 ha.differentiableAt.hasDerivAt j),?_⟩
  unfold immersionGaussLogDerivative
  rw [he.deriv_eq,he.self_of_nhds,deriv_comp z hr.2 ha.differentiableAt]
  change _/immersionGaussMap X (u z)=_
  ring

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.actual_end_coefficient_pullback
