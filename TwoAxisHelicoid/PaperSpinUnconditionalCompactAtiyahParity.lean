import TwoAxisHelicoid.PaperSpinMatchedHandlePresentations
import TwoAxisHelicoid.PaperSpinSmoothMarkingByHandles
import TwoAxisHelicoid.PaperSpinLiteralSmoothMarkedParity

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Bundle Topology Module
open scoped Manifold ContDiff Bundle SmoothPlanarSpin
local notation "Cp" => 𝓘(ℂ,ℂ)
local notation "Rp" => 𝓘(ℝ,ℂ)
variable {X:Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    [ChartedSpace ℂ X] [IsManifold Cp ω X]
variable (E:X→Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [∀ b,Module ℝ (E b)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E Rp]
    (μ:Bundle.TotalSpace ℂ E→SurfaceCotangentTotal (Y:=X)) (sq:IsSurfaceSpinSquare E μ)

include E μ sq in
theorem original_compact_spin_surface_smoothly_marked :
    ∃g:ℕ, Nonempty (X≃ₘ^∞⟮Rp,Rp⟯ (SpinOddBranchModel.standardReal g).Curve) := by
  let _:=complexLineBundle_scalar_compatible E
  obtain ⟨g,⟨A⟩,⟨B⟩⟩:=spin_original_and_model_matching_handle_presentations E μ sq
  exact ⟨g,A.smooth_marking B⟩

/-- Lemma 8.2(6). For every original holomorphic atlas of the compact spin
surface, the geometric normalized Arf sign equals the sign of the complex
dimension of its holomorphic sections. -/
theorem paper_lemma_8_2_part_6_original_compact :
    letI:=complexLineBundle_scalar_compatible E
    ∀ A:SpinHolomorphicAtlas E μ, compactSurfaceSpinArf E μ sq=
      (letI:=A.fb; letI:=A.vb; letI:=A.ha; (-1:ℝ)^finrank ℂ (ContMDiffSection Cp ℂ ω E)) := by
  obtain ⟨g,⟨M⟩⟩:=original_compact_spin_surface_smoothly_marked E μ sq
  exact SpinOddBranchModel.literal_8_2_6_of_real_diffeomorphism E μ sq g M
/-- The same equality for the original spin section space, with its holomorphic
atlas constructed from the spin square. -/
theorem paper_lemma_8_2_part_6_original_h0 :
    letI:=complexLineBundle_scalar_compatible E
    compactSurfaceSpinArf E μ sq=(-1:ℝ)^finrank ℂ (surfaceOriginalSpinH0 E μ sq) := by
  let _:=complexLineBundle_scalar_compatible E
  obtain ⟨A⟩:=spinHolomorphicAtlas_exists E μ sq
  exact (paper_lemma_8_2_part_6_original_compact E μ sq A).trans
    (congrArg (fun n:ℕ=>(-1:ℝ)^n) (spin_actual_H0_dimension_in_holomorphic_atlas E μ sq A)).symm

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.original_compact_spin_surface_smoothly_marked
#print axioms TwoAxisHelicoid.Paper.paper_lemma_8_2_part_6_original_compact
#print axioms TwoAxisHelicoid.Paper.paper_lemma_8_2_part_6_original_h0
