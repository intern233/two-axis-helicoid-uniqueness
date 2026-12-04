import TwoAxisHelicoid.PaperRegularTruncationOfActualLeaf
import TwoAxisHelicoid.PaperPuncturedSpatialComponents
import TwoAxisHelicoid.PaperSpatialParameterGerm
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Complex Manifold Bundle Metric
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry

theorem actual_harmonic_immersion_charts_on_open_part
    {M:Type*} [TopologicalSpace M] [ChartedSpace ℂ M] (Y:M→Fin 3→ℝ)
    (charts:∀ p:M,HarmonicImmersionChart Y (chartAt ℂ p))
    (U:TopologicalSpace.Opens M) (p:U) : HarmonicImmersionChart (Y ∘ Subtype.val) (chartAt ℂ p) := by
  let e:=chartAt ℂ p.val
  let d:=chartAt ℂ p
  intro z hz
  have h:=charts p.val z (e.subtypeRestr_target_subset ⟨p⟩ hz)
  have germ:((Y ∘ Subtype.val) ∘ d.symm)=ᶠ[𝓝 z](Y ∘ e.symm):=by
    filter_upwards [d.open_target.mem_nhds hz] with w hw
    exact congrArg Y (e.subtypeRestr_symm_apply ⟨p⟩ hw)
  exact parameter_harmonic_geometry_of_germ germ h

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.actual_harmonic_immersion_charts_on_open_part
