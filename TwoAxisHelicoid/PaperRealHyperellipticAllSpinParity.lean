import TwoAxisHelicoid.PaperSpinConstructedDivisorParity
import TwoAxisHelicoid.PaperSpinZeroDifferenceOriginalH0
noncomputable section
namespace TwoAxisHelicoid.Paper.SpinOddBranchModel
open Bundle Module
open scoped Topology Manifold ContDiff
variable (B:SpinOddBranchModel) (rs:∀ e∈B.S,e.im=0)
variable (E:B.Curve→Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ:Bundle.TotalSpace ℂ E→SurfaceCotangentTotal (Y:=B.Curve)) (sq:IsSurfaceSpinSquare E μ)
include rs in
/-- The original parity equality on every genuine real-branched hyperelliptic
compact curve, for every spin line with its given square map. -/
theorem actual_Atiyah_parity_all_spin_structures :
    (-1:ℝ)^finrank ℂ (surfaceOriginalSpinH0 E μ sq)=compactSurfaceSpinArf E μ sq := by
  obtain ⟨D,zero⟩:=B.reduced_divisor_spin_zero_difference rs E μ sq
  obtain ⟨dim,quad⟩:=spinZeroDifference_original_H0_and_quadratic E _ μ (B.divisorForms D).square sq (B.divisorForms D).original_square zero
  rw [dim,compactSurfaceSpinArf,quad]
  exact (B.constructed_reduced_divisor_parity rs D).2

end TwoAxisHelicoid.Paper.SpinOddBranchModel
#print axioms TwoAxisHelicoid.Paper.SpinOddBranchModel.actual_Atiyah_parity_all_spin_structures
