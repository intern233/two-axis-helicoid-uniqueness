import TwoAxisHelicoid.PaperSpinReducedBranchDivisors

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Module
open scoped Topology BigOperators Manifold ContDiff
namespace SpinOddBranchModel
variable (B:SpinOddBranchModel)

def divisorNeighborhoods (D:B.ReducedDivisors) := (B.genuine_compact_spin (B.reduced_sub D)).choose
def divisorForms (D:B.ReducedDivisors) := (B.genuine_compact_spin (B.reduced_sub D)).choose_spec.choose
theorem divisorForms_original (D:B.ReducedDivisors) : (B.divisorForms D).form false=B.differential D.val :=
  (B.genuine_compact_spin (B.reduced_sub D)).choose_spec.choose_spec.1

variable (rs:∀ e∈B.S,e.im=0)
variable (E:B.Curve→Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ:Bundle.TotalSpace ℂ E→SurfaceCotangentTotal (Y:=B.Curve)) (sq:IsSurfaceSpinSquare E μ)
def reducedDifference (D:B.ReducedDivisors) : Module.Dual (ZMod 2) (geometricSingularH1 B.Curve) :=
  (surfaceSpinDifferenceH1 E _ μ (B.divisorForms D).square sq (B.divisorForms D).original_square).hom

include rs in
theorem reducedDifference_injective : Injective (B.reducedDifference E μ sq) := by
  intro D F eq
  apply B.reduced_divisors_separated
  intro A
  have det (V:B.ReducedDivisors) : spinBranchIndexValue V.val A.val=
      surfaceSpinHomologyQuadratic E μ sq (B.evenCircle rs A).homology+
        B.reducedDifference E μ sq V (B.evenCircle rs A).homology := by
    rw [←B.evenCircle_q rs A V.val (B.reduced_sub V) (B.divisorNeighborhoods V) (B.divisorForms V) (B.divisorForms_original V)]
    exact surfaceSpinHomologyQuadratic_difference E μ sq _ (B.divisorForms V).square (B.divisorForms V).original_square _
  rw [det D,det F,eq]

include rs in
theorem reducedDifference_bijective : Bijective (B.reducedDifference E μ sq) := by
  let _:=compact_riemann_surface_singular_H1_finite (X:=B.Curve)
  let _ : Finite (Module.Dual (ZMod 2) (geometricSingularH1 B.Curve)) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  apply (B.reducedDifference_injective rs E μ sq).bijective_of_nat_card_le
  rw [Module.natCard_eq_pow_finrank (K:=ZMod 2),Subspace.dual_finrank_eq,←Module.natCard_eq_pow_finrank,
    B.real_compact_singular_homology_card rs]
  exact B.enough_reduced_divisors

include rs in
theorem reduced_divisor_spin_zero_difference :
    ∃ D:B.ReducedDivisors,surfaceSpinDifferenceH1 E _ μ (B.divisorForms D).square sq (B.divisorForms D).original_square=0 := by
  obtain ⟨D,h⟩:=(B.reducedDifference_bijective rs E μ sq).2 0
  exact ⟨D,by ext x;exact DFunLike.congr_fun h x⟩

end SpinOddBranchModel
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinOddBranchModel.reduced_divisor_spin_zero_difference
