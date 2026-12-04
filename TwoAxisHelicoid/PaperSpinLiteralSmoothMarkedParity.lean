import TwoAxisHelicoid.PaperSpinLiteralMarkedAtiyah
import TwoAxisHelicoid.PaperSpinRealReflectionOrientation
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Bundle Topology Module
open scoped Topology Manifold ContDiff Bundle SmoothPlanarSpin
local notation "Cp" => 𝓘(ℂ,ℂ)
local notation "Rp" => 𝓘(ℝ,ℂ)
variable {X:Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    [ChartedSpace ℂ X] [IsManifold Cp ω X]
variable (E:X→Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [∀ b,Module ℝ (E b)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E Rp]
    (μ:Bundle.TotalSpace ℂ E→SurfaceCotangentTotal (Y:=X)) (sq:IsSurfaceSpinSquare E μ)

/-- A smooth marking of either orientation onto the standard genus-g model
suffices for the literal H⁰ and normalized geometric Arf formula. -/
theorem SpinOddBranchModel.literal_8_2_6_of_real_diffeomorphism (g:ℕ)
    (M:X ≃ₘ^∞⟮Rp,Rp⟯ (SpinOddBranchModel.standardReal g).Curve) :
    letI:=complexLineBundle_scalar_compatible E
    ∀ A:SpinHolomorphicAtlas E μ, compactSurfaceSpinArf E μ sq=
      (letI:=A.fb; letI:=A.vb; letI:=A.ha; (-1:ℝ)^finrank ℂ (ContMDiffSection Cp ℂ ω E)) := by
  let B:=SpinOddBranchModel.standardReal g
  obtain ⟨N,orient⟩:=B.positive_marking_of_real_diffeomorphism (SpinOddBranchModel.standardReal_branches g) M
  exact B.literal_8_2_6_of_oriented_marking E μ sq (SpinOddBranchModel.standardReal_branches g) N orient
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinOddBranchModel.literal_8_2_6_of_real_diffeomorphism
