import TwoAxisHelicoid.PaperFluxHeightLinearAlgebra
noncomputable section
namespace TwoAxisHelicoid.Paper
open Matrix Complex Function Topology
open scoped RealInnerProductSpace

/-- The derivative of conjugate height along a planar section equals
physical speed times the sine between its normal and the height vector. -/
theorem true_conormal_speed_on_plane (N m v : RawSpatialCoordinates)
    (nv : N ⬝ᵥ v=0) (mv : m ⬝ᵥ v=0) :
    |m ⬝ᵥ (N ⨯₃ v)| = ‖coordinateToEuclidean (N ⨯₃ m)‖ * ‖coordinateToEuclidean v‖ := by
  let W := N ⨯₃ m
  have cr : v ⨯₃ W=0 := by
    rw [show W=N ⨯₃ m from rfl,cross_cross_eq_smul_sub_smul',dotProduct_comm v m,mv,nv,zero_smul,zero_smul,sub_self]
  have triple : v ⬝ᵥ W = -(m ⬝ᵥ (N ⨯₃ v)) := by
    rw [show W=-(m ⨯₃ N) from (cross_anticomm _ _).symm,dotProduct_neg,triple_product_permutation]
  have alg := cross_dot_cross v W v W
  rw [cr,zero_dotProduct,dotProduct_comm W v,triple] at alg
  have norm (z : RawSpatialCoordinates) : ‖coordinateToEuclidean z‖^2=z ⬝ᵥ z :=
    (real_inner_self_eq_norm_sq _).symm.trans (disk_cartesian_inner z z)
  have sqs : |m ⬝ᵥ (N ⨯₃ v)|^2 = (‖coordinateToEuclidean W‖*‖coordinateToEuclidean v‖)^2 := by
    rw [mul_pow,norm,norm,sq_abs]; linarith only [alg]
  exact (sq_eq_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp sqs
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.true_conormal_speed_on_plane
