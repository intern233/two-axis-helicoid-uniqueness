import TwoAxisHelicoid.PaperTwistingConeMeasuredChart
import TwoAxisHelicoid.PaperTwistingPairMeasuredHeight
import TwoAxisHelicoid.PaperRawHalfHeightNormalCone

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Complex
open scoped Topology Manifold ContDiff

/-- An actual vertical line and two physical twisting graphs outside a cone
give both double poles on the measured original surface, for any compatible
normal and complex atlas. -/
theorem raw_vertical_axis_twisting_cone_compact_double_poles
    {M : Set E3} (hM : IsEmbeddedMinimalPuncturedTorus M)
    {N : E3 → E3} (normal : IsGeometricUnitNormalField M N)
    {S : ChartedSpace ℂ M} (hS : IsComplexStructureOf M N S)
    (vertical : x3Axis ⊆ M) (d : PhysicalTwistingConeData M) :
    letI := S
    ∃ E : PuncturedComplexEnd M, E.coord ∈ IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M ∧
      let F := fun x : M => WithLp.ofLp (x:E3)
      let Y := F ∘ E.coord.symm
      (MeromorphicAt (fun z => immersionComplexCoefficient Y z 2) 0 ∧
        meromorphicOrderAt (fun z => immersionComplexCoefficient Y z 2) 0 = ((-2:ℤ):WithTop ℤ)) ∧
      (MeromorphicAt (immersionGaussLogDerivative Y) 0 ∧
        meromorphicOrderAt (immersionGaussLogDerivative Y) 0 = ((-2:ℤ):WithTop ℤ)) ∧
      Nonempty (CompactDoublePoleModel F) := by
  let _ := S
  let _ := hS.1
  obtain ⟨E,hE,W,m,o,real,h01,h02⟩ := raw_graph_pair_measured_height_chart hM normal hS (d.slab_pair hM)
  obtain ⟨b,axis,finish⟩ := paper_original_end_gauss_pole_of_half_height_normal_cone
    hM normal hS vertical E hE W 0 m o (by simpa using real)
  obtain ⟨direct,upper,A,B,ap,bp,cone⟩ := d.measured_cone_in_original_chart normal E m b axis
  obtain ⟨gm,go,model⟩ := finish direct upper A B ap bp cone
  exact ⟨E,hE,⟨h01,h02⟩,⟨gm,go⟩,model⟩

end TwoAxisHelicoid.Paper
