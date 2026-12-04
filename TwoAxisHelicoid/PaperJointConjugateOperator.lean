import TwoAxisHelicoid.PaperRescaledEndConjugateDerivative
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
noncomputable section
namespace TwoAxisHelicoid.Paper
open Matrix Set Filter Function Metric Topology
open scoped ContDiff Topology

abbrev RawSpatialCoordinates := Fin 3 → ℝ

def rawCrossContinuous : RawSpatialCoordinates →L[ℝ] RawSpatialCoordinates →L[ℝ] RawSpatialCoordinates :=
  LinearMap.toContinuousLinearMap
    ((show (RawSpatialCoordinates →ₗ[ℝ] RawSpatialCoordinates) ≃ₗ[ℝ] (RawSpatialCoordinates →L[ℝ] RawSpatialCoordinates) from LinearMap.toContinuousLinearMap).toLinearMap.comp crossProduct)

theorem rawCrossContinuous_apply (n v : RawSpatialCoordinates) : rawCrossContinuous n v = n ⨯₃ v := rfl

theorem hasFDerivAt_of_joint_parameter_limit {ι : Type*} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {l : Filter ι} [NeBot l] {z : E} {Y : ι → E → F} {G : E → F}
    {D : ι → E → E →L[ℝ] F} {D₀ : E →L[ℝ] F}
    (derivs : ∀ᶠ k : ι × E in l ×ˢ 𝓝 z, HasFDerivAt (Y k.1) (D k.1 k.2) k.2)
    (joint : Tendsto (fun k : ι × E => D k.1 k.2) (l ×ˢ 𝓝 z) (𝓝 D₀))
    (values : ∀ᶠ w in 𝓝 z, Tendsto (fun j => Y j w) l (𝓝 (G w))) : HasFDerivAt G D₀ z := by
  apply hasFDerivAt_of_tendstoUniformlyOnFilter (g' := fun _ => D₀) _ derivs values
  apply Metric.tendstoUniformlyOnFilter_iff.mpr
  intro ε ep
  filter_upwards [joint (ball_mem_nhds D₀ ep)] with k hk using (dist_comm _ _).trans_lt (mem_ball.mp hk)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.hasFDerivAt_of_joint_parameter_limit

