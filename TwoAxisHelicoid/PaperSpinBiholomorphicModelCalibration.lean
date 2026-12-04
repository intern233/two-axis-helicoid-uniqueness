import TwoAxisHelicoid.PaperRealHyperellipticAllSpinParity
import TwoAxisHelicoid.PaperSpinMarkedGeometricArf
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Bundle Module
open scoped Manifold ContDiff Bundle Topology

variable {Y Z:Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
   [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
   [TopologicalSpace Z] [T2Space Z] [CompactSpace Z] [ConnectedSpace Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) ω Z]
variable (E:Y→Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ:Bundle.TotalSpace ℂ E→SurfaceCotangentTotal (Y:=Y)) (sq:IsSurfaceSpinSquare E μ)

theorem compactSpinArf_biholomorphic_pullback (f:Z ≃ₘ^ω⟮𝓘(ℂ),𝓘(ℂ)⟯ Y) :
    compactSurfaceSpinArf _ _ (paper_definition_8_1_part_2 f E μ sq)=compactSurfaceSpinArf E μ sq := by
  rw [compactSurfaceSpinArf,paper_lemma_8_2_part_5_all_surfaces E μ sq f,compactSurfaceSpinArf]
  exact homeomorph_normalized_gauss_sum_eq f.toHomeomorph _

/-- The model calibration also applies to every actual spin structure on a
compact curve biholomorphic to the real branch model. -/
theorem SpinOddBranchModel.actual_parity_of_biholomorphic (B:SpinOddBranchModel) (realS:∀ e∈B.S,e.im=0)
    (f:Y ≃ₘ^ω⟮𝓘(ℂ),𝓘(ℂ)⟯ B.Curve) :
    (-1:ℝ)^finrank ℂ (surfaceOriginalSpinH0 E μ sq)=compactSurfaceSpinArf E μ sq := by
  have hs:=paper_definition_8_1_part_2 f.symm E μ sq
  have parity:=B.actual_Atiyah_parity_all_spin_structures realS _ _ hs
  rw [biholomorphic_pullback_H0_finrank_eq f.symm E μ sq,compactSpinArf_biholomorphic_pullback E μ sq f.symm] at parity
  exact parity

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.compactSpinArf_biholomorphic_pullback
#print axioms TwoAxisHelicoid.Paper.SpinOddBranchModel.actual_parity_of_biholomorphic
