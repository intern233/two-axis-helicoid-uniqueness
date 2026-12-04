import TwoAxisHelicoid.PaperHarmonicChartSignedConormal
noncomputable section
namespace TwoAxisHelicoid.Paper
open Matrix Topology
open scoped RealInnerProductSpace

/-- A nonzero tangent orthogonal to two vectors detects whether their common
normal plane has dimension two by the corresponding conormal component. -/
theorem raw_flux_level_cross_zero (τ N M : RawSpatialCoordinates)
    (reg : τ ≠ 0) (hn : N ⬝ᵥ τ = 0) (hm : M ⬝ᵥ τ = 0)
    (hf : M ⬝ᵥ (N ⨯₃ τ) = 0) : N ⨯₃ M = 0 := by
  let V := N ⨯₃ M
  have tv : τ ⬝ᵥ V = 0 := by
    rw [show V = -(M ⨯₃ N) from (cross_anticomm M N).symm, dotProduct_neg,
      triple_product_permutation, hf, neg_zero]
  have cross : τ ⨯₃ V = 0 := by
    rw [show V = N ⨯₃ M from rfl,cross_cross_eq_smul_sub_smul', dotProduct_comm τ M,
      hm,hn,zero_smul,zero_smul,sub_self]
  have q := cross_dot_cross τ V τ V
  rw [cross,zero_dotProduct,tv,zero_mul,sub_zero] at q
  exact dotProduct_self_eq_zero.mp ((mul_eq_zero.mp q.symm).resolve_left
    (fun h => reg (dotProduct_self_eq_zero.mp h)))

/-- Linear Cartesian height covector. -/
def physicalHeightCovector (m : RawSpatialCoordinates) : RawSpatialCoordinates →L[ℝ] ℝ :=
  (innerSL ℝ (coordinateToEuclidean m)).comp coordinateToEuclidean.toContinuousLinearMap

theorem physicalHeightCovector_apply (m τ : RawSpatialCoordinates) :
    physicalHeightCovector m τ = m ⬝ᵥ τ := by
  change inner ℝ (coordinateToEuclidean m) (coordinateToEuclidean τ) = _
  exact disk_cartesian_inner m τ
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_flux_level_cross_zero
#print axioms TwoAxisHelicoid.Paper.physicalHeightCovector_apply
