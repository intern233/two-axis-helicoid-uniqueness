import TwoAxisHelicoid.PaperSpinCompactRegularSublevel

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Bundle
open scoped Manifold ContDiff SmoothPlanarSpin BigOperators
local notation "Rp" => 𝓘(ℝ,ℂ)
variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable (E : Y→Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E]
  [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E Rp]
  (μ : Bundle.TotalSpace ℂ E→SurfaceCotangentTotal (Y:=Y)) (sq : IsSurfaceSpinSquare E μ)

include E μ sq in
theorem spinCompactRegularLevel_smoothCircles {f : Y→ℝ} (sf : ContMDiff Rp 𝓘(ℝ) ∞ f) {h : ℝ}
    (reg : ∀ y,f y=h → spinSurfaceRegularAt f y) :
    ∃ (J : Type) (_ : Fintype J) (u : J→SpinEmbeddedCircle Y), spinEmbeddedFamilyApart u ∧ (⋃j,range (u j).curve.map)=f ⁻¹' {h} := by
  let g := fun y=>f y+(-h)
  have sg : ContMDiff Rp 𝓘(ℝ) ∞ g := sf.add contMDiff_const
  have hreg (y : Y) (hy : g y=0) : spinSurfaceRegularAt g y := by
    apply (spin_height_constant_germ_regular (f:=f) (g:=g) (y:=y) (d:= -h) Filter.EventuallyEq.rfl).mpr
    exact reg y (by dsimp [g] at hy;linarith)
  obtain ⟨J,i,u,sep,cover,_⟩ := spin_boundary_of_compact_regular_sublevel E μ sq sg
    ((isClosed_Iic.preimage sg.continuous).isCompact) hreg
  exact ⟨J,i,u,sep,cover.trans (Set.ext (fun y=>by change f y+(-h)=0 ↔ f y=h;constructor <;> intro H <;> linarith))⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinCompactRegularLevel_smoothCircles
