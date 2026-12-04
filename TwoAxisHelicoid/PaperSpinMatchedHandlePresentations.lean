import TwoAxisHelicoid.PaperSpinCountSurfaceHandles
import TwoAxisHelicoid.PaperSpinHandleIndices
import TwoAxisHelicoid.PaperSpinMorseSphericalCutCover

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Topology Manifold
open scoped Manifold ContDiff
local notation "Rp" => 𝓘(ℝ,ℂ)

theorem spin_standard_model_handle_presentation (g:ℕ):
    Nonempty (SpinSphereHandlePresentation (SpinOddBranchModel.standardReal g).Curve (Fin g)):=by
  let A:=spinModelBlockCover g
  obtain ⟨U,tr⟩:=A.exists_physical_spanning_seams
  obtain ⟨M⟩:=A.surface_handle_presentation tr
  exact ⟨M.relabel (spinHandleEquivFin (spin_model_handle_count g tr))⟩

variable {Y:Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y] [IsManifold 𝓘(ℂ) ω Y]
variable (E:Y→Type*) [∀b,TopologicalSpace (E b)] [∀b,AddCommGroup (E b)] [∀b,Module ℂ (E b)] [∀b,Module ℝ (E b)]
  [∀b,IsScalarTower ℝ ℂ (E b)] [TopologicalSpace (TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E Rp] (μ:TotalSpace ℂ E→SurfaceCotangentTotal (Y:=Y)) (sq:IsSurfaceSpinSquare E μ)

include E μ sq in
theorem spin_original_and_model_matching_handle_presentations:
    ∃g:ℕ, Nonempty (SpinSphereHandlePresentation Y (Fin g)) ∧
      Nonempty (SpinSphereHandlePresentation (SpinOddBranchModel.standardReal g).Curve (Fin g)):=by
  obtain ⟨V,J,fv,fj,⟨A⟩⟩:=spin_original_surface_has_spherical_cut_cover E μ sq
  let _:=fv
  let _ (v:V):Finite (J v):=fj v
  obtain ⟨U,tr⟩:=A.exists_physical_spanning_seams
  obtain ⟨M⟩:=A.surface_handle_presentation tr
  let g:=Nat.card (SpinFreeSeam A.pairing U)
  exact ⟨g,⟨M.relabel (spinHandleEquivFin rfl)⟩,spin_standard_model_handle_presentation g⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spin_original_and_model_matching_handle_presentations
