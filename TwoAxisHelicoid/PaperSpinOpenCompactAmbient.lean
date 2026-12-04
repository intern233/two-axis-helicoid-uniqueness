import TwoAxisHelicoid.PaperSpinHomologicalDifference
import TwoAxisHelicoid.PaperLocalToGlobalNullSpin
import TwoAxisHelicoid.PaperSpinMulticurveAllComponents
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology TopologicalSpace Bundle CategoryTheory
open scoped Topology Manifold ContDiff BigOperators
variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

variable (E : Y → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y)) (sq : IsSurfaceSpinSquare E μ)
    (U:Opens Y)

omit [T2Space Y] in
theorem spin_null_vanishes_restricts_to_open (van:nullEmbeddedSpinVanishes E μ sq):
    nullEmbeddedSpinVanishes (OpenSubsetSpinFiber U E) (openSubsetSpinSquare U E μ) (openSubsetSpinSquare_isSurfaceSpinSquare U E μ sq) :=by
  intro J inst u apart null
  rw [←spinEmbeddedTotalValue_includeOpen E μ sq U u]
  apply van J _ (apart.includeOpen U u)
  have eq:=congrArg (geometricSingularH1Map (openSubsetContinuousInclusion U)) null
  simp only [spinEmbeddedTotalH1,map_sum,map_zero,SpinEmbeddedCircle.homology,geometricCircleHomologyClass_map] at eq
  exact eq

theorem spin_refinement_restriction_all_classes
    (P:geometricSingularH1 U→ZMod 2) (Q:geometricSingularH1 Y→ZMod 2)
    (p:representsActualEmbeddedSpin _ _ (openSubsetSpinSquare_isSurfaceSpinSquare U E μ sq) P)
    (q:representsActualEmbeddedSpin E μ sq Q) (x:geometricSingularH1 U):
    P x=Q (geometricSingularH1Map (openSubsetContinuousInclusion U) x) :=by
  obtain ⟨J,inst,u,apart,eq⟩:=every_class_is_disjoint_embedded_sum_all_components _ _ (openSubsetSpinSquare_isSurfaceSpinSquare U E μ sq) x
  have push:geometricSingularH1Map (openSubsetContinuousInclusion U) (spinEmbeddedTotalH1 u)=spinEmbeddedTotalH1 (fun j=>(u j).includeOpen U):=by
    simp only [spinEmbeddedTotalH1,SpinEmbeddedCircle.homology,map_sum,geometricCircleHomologyClass_map]
    rfl
  rw [←eq,p J u apart,push,q J _ (apart.includeOpen U u),spinEmbeddedTotalValue_includeOpen]

variable (F : U → Type*) [∀ b,TopologicalSpace (F b)] [∀ b,AddCommGroup (F b)] [∀ b,Module ℂ (F b)]
    [∀ b,Module ℝ (F b)] [∀ b,IsScalarTower ℝ ℂ (F b)] [TopologicalSpace (Bundle.TotalSpace ℂ F)]
    [FiberBundle ℂ F] [VectorBundle ℂ ℂ F] [VectorBundle ℝ ℂ F] [ContMDiffVectorBundle ∞ ℂ F 𝓘(ℝ,ℂ)] (ν : Bundle.TotalSpace ℂ F → SurfaceCotangentTotal (Y:=U)) (tq:IsSurfaceSpinSquare F ν)

include sq in
theorem spin_null_arbitrary_structure_on_open_of_compact_surface [CompactSpace Y] [ConnectedSpace Y]:
    nullEmbeddedSpinVanishes F ν tq :=
  spin_null_vanishes_change_structure _ F _ ν (openSubsetSpinSquare_isSurfaceSpinSquare U E μ sq) tq
    (spin_null_vanishes_restricts_to_open E μ sq U (spin_null_embedded_vanishes_on_compact_surface E μ sq))

include sq in
theorem spin_quadratic_arbitrary_structure_on_connected_open_of_compact_surface [CompactSpace Y] [ConnectedSpace Y] [ConnectedSpace U]:
    let gen:=by let : LocallyPathConnectedSpace U:=ChartedSpace.locallyPathConnectedSpace ℂ U
                let : PathConnectedSpace U:=PathConnectedSpace.of_locallyPathConnectedSpace
                exact connected_spin_surface_generated_by_embedded_circles F ν tq
    ∃!Q:geometricSingularH1 U→ZMod 2,representsActualEmbeddedSpin F ν tq Q ∧
      ∀x y,Q (x+y)=Q x+Q y+spinSurfaceIntersection gen x y :=by
  intro gen
  exact (geometric_spin_descent_iff_null_embedded_spin F ν tq gen).mpr (spin_null_arbitrary_structure_on_open_of_compact_surface E μ sq U F ν tq)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_null_arbitrary_structure_on_open_of_compact_surface
#print axioms TwoAxisHelicoid.Paper.spin_quadratic_arbitrary_structure_on_connected_open_of_compact_surface
#print axioms TwoAxisHelicoid.Paper.spin_refinement_restriction_all_classes
