import TwoAxisHelicoid.PaperRawEssentialGauss
import TwoAxisHelicoid.PaperRawNormalCapAlternative

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Function Metric
open scoped Topology Manifold ContDiff

/-- For the actual unmarked surface, curvature control on just two polar caps of its
specified normal is sufficient once the physical height has a double pole. -/
theorem raw_height_and_normal_cap_curvature_force_log_gauss_double_pole {M : Set E3}
    (hM : IsEmbeddedMinimalPuncturedTorus M) {N : E3 → E3} (normal : IsGeometricUnitNormalField M N)
    {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S) :
    letI := S
    ∀ (E : PuncturedComplexEnd M), E.coord ∈ IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M →
    let Y := (fun x : M => WithLp.ofLp (x : E3)) ∘ E.coord.symm
    MeromorphicAt (fun z => immersionComplexCoefficient Y z 2) 0 →
    meromorphicOrderAt (fun z => immersionComplexCoefficient Y z 2) 0 = ((-2:ℤ):WithTop ℤ) →
    (∃ ν C : ℝ, ν<1 ∧ 0≤C ∧ ∀ᶠ z in 𝓝[≠] (0:ℂ),
      ν≤|(N (E.coord.symm z : E3)) 2| → |chartGaussianCurvature Y z|≤C) →
    MeromorphicAt (immersionGaussLogDerivative Y) 0 ∧
      meromorphicOrderAt (immersionGaussLogDerivative Y) 0 = ((-2:ℤ):WithTop ℤ) := by
  let _ := S
  intro E hE Y hh ho cap
  exact (raw_height_and_normal_cap_curvature_gauss_alternative hM normal hS E hE hh ho cap).resolve_left
    (raw_height_pole_forces_essential_gauss hM normal hS E hE hh ho)

end TwoAxisHelicoid.Paper
