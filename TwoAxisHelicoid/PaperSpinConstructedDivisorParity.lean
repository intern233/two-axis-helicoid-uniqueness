import TwoAxisHelicoid.PaperSpinHyperellipticDifferenceCoverage
noncomputable section
namespace TwoAxisHelicoid.Paper.SpinOddBranchModel
open Module
open scoped Topology
variable (B:SpinOddBranchModel) (rs:∀ e∈B.S,e.im=0)
include rs
theorem constructed_reduced_divisor_parity (D:B.ReducedDivisors) :
    (B.divisorForms D).form false=B.differential D.val ∧
    (-1:ℝ)^finrank ℂ (surfaceOriginalSpinH0 _ (B.divisorForms D).square (B.divisorForms D).original_square)=
      compactSurfaceSpinArf _ (B.divisorForms D).square (B.divisorForms D).original_square :=
  ⟨B.divisorForms_original D,B.originalH0_geometric_Arf_parity rs (B.reduced_sub D) (B.divisorNeighborhoods D)
    (B.divisorForms D) (B.reduced_size D) (B.divisorForms_original D)⟩

theorem exists_actual_divisor_spin_Arf_parity {D:Finset ℂ} (sub:D⊆B.S) (small:D.card≤B.g) :
    ∃ N:SpinDivisorNeighborhoods B.marks (B.evenDifferential sub).c,
      ∃ K:SpinDivisorCanonicalForms (N.overlap (B.evenDifferential sub).k (B.evenDifferential sub).chart (B.evenDifferential sub).zero),
        K.form false=B.differential D ∧
        (-1:ℝ)^finrank ℂ (surfaceOriginalSpinH0 _ K.square K.original_square)=compactSurfaceSpinArf _ K.square K.original_square := by
  classical
  let V:B.ReducedDivisors:=⟨D,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr sub,small⟩⟩
  exact ⟨B.divisorNeighborhoods V,B.divisorForms V,B.constructed_reduced_divisor_parity rs V⟩

end TwoAxisHelicoid.Paper.SpinOddBranchModel
#print axioms TwoAxisHelicoid.Paper.SpinOddBranchModel.exists_actual_divisor_spin_Arf_parity
#print axioms TwoAxisHelicoid.Paper.SpinOddBranchModel.constructed_reduced_divisor_parity
