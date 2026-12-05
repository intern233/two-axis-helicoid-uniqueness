import TwoAxisHelicoid.PaperGaussianFrame
import TwoAxisHelicoid.PaperGivenAsymptoteAxes
import TwoAxisHelicoid.PaperOrientedTangentComplex
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function InnerProductSpace Matrix
open scoped RealInnerProductSpace Matrix
/-- The physical linear part of a spatial frame preserves the metric and
transports oriented tangent area with its actual determinant sign. -/
theorem any_paper_rigid_frame_has_a_physical_linear_part_and_the_correct_oriented_cross_product_sign
    (F:HelicoidSpatialFrame):
    ∃(L:E3≃L[ℝ]E3)(δ:ℝ),|δ|=1 ∧ (∀v,F.isometry v=coordinateToEuclidean F.offset+L v) ∧
      (∀u v,inner ℝ (L u) (L v)=inner ℝ u v) ∧ (∀v,‖L v‖=‖v‖) ∧
      ∀u v,cross3 (L u) (L v)=δ • L (cross3 u v):=by
  let A:=F.linear
  let L:=surfaceCartesianEquiv.trans (A.trans surfaceCartesianEquiv.symm)
  let δ:ℝ:=(LinearMap.toMatrix' A.toLinearEquiv.toLinearMap).det
  have metric(u v:E3):inner ℝ (L u) (L v)=inner ℝ u v:=by
    simp only [inner_eq_dot]
    exact F.orthogonal _ _
  have sq:δ^2=1:=spatial_orthogonal_det_sq A F.orthogonal
  refine ⟨L,δ,(sq_eq_sq₀ (abs_nonneg δ) zero_le_one).mp (by rwa [sq_abs,one_pow]),fun _=>rfl,metric,?_,?_⟩
  · intro x
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by simpa only [real_inner_self_eq_norm_sq] using metric x x)
  · intro u v
    let a:=WithLp.ofLp u
    let b:=WithLp.ofLp v
    have raw(w:Fin 3→ℝ):w ⬝ᵥ (A a ⨯₃ A b)=w ⬝ᵥ (δ • A (a ⨯₃ b)):=by
      obtain ⟨c,rfl⟩:=A.surjective w
      rw [dotProduct_smul,smul_eq_mul,F.orthogonal]
      exact (spatial_triple_product_map A.toLinearEquiv.toLinearMap c a b).trans (mul_comm _ _)
    apply PiLp.ext
    intro i
    have h:=raw (Pi.single i 1)
    simp only [single_one_dotProduct] at h
    exact h
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.any_paper_rigid_frame_has_a_physical_linear_part_and_the_correct_oriented_cross_product_sign
