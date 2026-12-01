import TwoAxisHelicoid.UniformTangentGraphComplex
import TwoAxisHelicoid.EmbeddedMinimalParametrization

namespace TwoAxisHelicoid
open Set Metric Filter Topology
open scoped Topology ContDiff

namespace UniformTangentGraph
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  {Y : M → Fin 3 → ℝ} {N : M → SurfaceEuclideanSpace} {p : M} {B r : ℝ}
  (g : UniformTangentGraph Y N p B r) (unit : ‖N p‖ = 1)

theorem complexCartesian_smooth {z : ℂ} (hz : z ∈ ball 0 r) :
    ContDiffAt ℝ ∞ (Y ∘ g.complexParameter unit) z := by
  simpa only [complexPosition, Function.comp_def, surfaceCartesian_toEuclidean] using
    surfaceCartesianEquiv.contDiff.contDiffAt.comp z (g.complexPosition_smooth unit hz)

theorem complexCartesian_differential (z : ℂ) :
    fderiv ℝ (g.complexPosition unit) z = coordinateToEuclidean.comp
      (fderiv ℝ (Y ∘ g.complexParameter unit) z) := by
  exact surfaceCartesianEquiv.symm.comp_fderiv (f := Y ∘ g.complexParameter unit) (x := z)

theorem complexCartesian_immersion {z : ℂ} (hz : z ∈ ball 0 r) :
    Function.Injective (fderiv ℝ (Y ∘ g.complexParameter unit) z) := by
  intro v w equal
  have h := g.complexPosition_speed_lower unit hz (v-w)
  rw [g.complexCartesian_differential] at h
  simp only [ContinuousLinearMap.comp_apply, map_sub, equal, sub_self, norm_zero] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

/-- Every constructed patch retains the actual minimal surface equation. -/
theorem complexCartesian_minimal (embedded : IsEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {z : ℂ} (hz : z ∈ ball 0 r) :
    coordinateMeanCurvature (Y ∘ g.complexParameter unit) z = 0 :=
  embedded_minimal_surface_parameter embedded regular minimal (g.complexCartesian_smooth unit hz)

end UniformTangentGraph
end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.UniformTangentGraph.complexCartesian_immersion
#print axioms TwoAxisHelicoid.UniformTangentGraph.complexCartesian_minimal
