import TwoAxisHelicoid.PaperSpinCompactSurfaceQuadratic
import TwoAxisHelicoid.PaperGeneralSurfaceSpinTorsor
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology TopologicalSpace Bundle CategoryTheory
open scoped Topology Manifold ContDiff BigOperators
variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]

variable (E : Y → Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)] (F : Y → Type*) [∀ b,TopologicalSpace (F b)] [∀ b,AddCommGroup (F b)] [∀ b,Module ℂ (F b)]
    [∀ b,Module ℝ (F b)] [∀ b,IsScalarTower ℝ ℂ (F b)] [TopologicalSpace (Bundle.TotalSpace ℂ F)]
    [FiberBundle ℂ F] [VectorBundle ℂ ℂ F] [VectorBundle ℝ ℂ F] [ContMDiffVectorBundle ∞ ℂ F 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y)) (ν : Bundle.TotalSpace ℂ F → SurfaceCotangentTotal (Y:=Y))
    (sq : IsSurfaceSpinSquare E μ) (tq : IsSurfaceSpinSquare F ν)


omit [T2Space Y] in
theorem spin_embedded_total_add_difference {J:Type} [Fintype J] (u:J→SpinEmbeddedCircle Y):
    spinEmbeddedTotalValue F ν tq u=spinEmbeddedTotalValue E μ sq u+surfaceSpinDifferenceH1 E F μ ν sq tq (spinEmbeddedTotalH1 u) := by
  unfold spinEmbeddedTotalValue spinEmbeddedTotalH1
  rw [map_sum,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun j _=>surfaceCurveSpinValue_add_difference E F μ ν sq tq (u j).curve.map (u j).curve.smooth (u j).curve.regular)

omit [T2Space Y] in
theorem spin_null_vanishes_change_structure (van:nullEmbeddedSpinVanishes E μ sq):nullEmbeddedSpinVanishes F ν tq :=by
  intro J fj u apart eq
  rw [spin_embedded_total_add_difference E F μ ν sq tq,eq,map_zero,van J u apart eq,add_zero]

theorem spin_refinement_difference_all_classes [ConnectedSpace Y] (P Q:geometricSingularH1 Y→ZMod 2)
    (p:representsActualEmbeddedSpin E μ sq P) (q:representsActualEmbeddedSpin F ν tq Q)
    (x:geometricSingularH1 Y):
    Q x=P x+surfaceSpinDifferenceH1 E F μ ν sq tq x :=by
  obtain ⟨J,inst,u,apart,eq⟩:=every_class_is_disjoint_embedded_sum E μ sq x
  rw [←eq,p J u apart,q J u apart,spin_embedded_total_add_difference E F μ ν sq tq]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_null_vanishes_change_structure
#print axioms TwoAxisHelicoid.Paper.spin_refinement_difference_all_classes
