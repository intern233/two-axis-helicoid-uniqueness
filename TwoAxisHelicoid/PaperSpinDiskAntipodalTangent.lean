import TwoAxisHelicoid.PaperSpinDiskTangentCharacter
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Bundle Manifold Metric SmoothPlanarSpin CategoryTheory
open scoped Topology ContDiff Manifold SmoothPlanarSpin
local notation "Rplane" => 𝓘(ℝ,ℂ)
variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable (E : Y→Type*) [∀b,TopologicalSpace (E b)] [∀b,AddCommGroup (E b)] [∀b,Module ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [ContMDiffVectorBundle ∞ ℂ E Rplane]
    (μ:Bundle.TotalSpace ℂ E→SurfaceCotangentTotal (Y:=Y)) (sq:IsSurfaceSpinSquare E μ)

theorem spin_disk_antipodal_tangent_loop (c:PartialDiffeomorph Rplane Rplane Y ℂ ∞)
    {R:ℝ} (rp:0<R) (disk:c.target=ball 0 R) {a b:c.target × PuncturedComplexSpinFiber}
    (p:Path a b) (q:Path b a) (anti:∀t:unitInterval,(q t).2.val= -(p t).2.val) :
    surfaceTangentSpinCharacter E μ sq (geometricLoopHomologyClass ((p.trans q).map (spinCoordinateTangentInsertion c).continuous))=1 := by
  rw [←geometricLoopHomologyClass_map,spin_disk_real_frame_character E μ sq c rp disk,geometricLoopHomologyClass_map,Path.map_trans]
  exact spin_antipodal_nonzero_halves (p.map continuous_snd) (q.map continuous_snd) anti
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_disk_antipodal_tangent_loop
