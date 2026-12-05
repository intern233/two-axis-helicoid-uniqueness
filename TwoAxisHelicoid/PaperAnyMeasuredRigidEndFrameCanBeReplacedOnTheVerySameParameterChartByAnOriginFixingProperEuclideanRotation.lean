import TwoAxisHelicoid.PaperPoleProperRotation
import TwoAxisHelicoid.PaperProperRotation
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Topology Matrix
open scoped Topology RealInnerProductSpace

private theorem spatial_coordinate_determinant_sign (L : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ))
    (orth : ∀ v w, L v ⬝ᵥ L w = v ⬝ᵥ w) :
    LinearMap.det L.toLinearMap = 1 ∨ LinearMap.det L.toLinearMap = -1 := by
  let D := LinearMap.toMatrix' L.toLinearMap
  have gram : D.transpose * D = 1 := by
    ext i j
    have c := orth (Pi.single i 1) (Pi.single j 1)
    change (fun k => D k i) ⬝ᵥ (fun k => D k j) = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j
    simp only [D,LinearMap.toMatrix'_apply]
    change L (Pi.single i 1) ⬝ᵥ L (Pi.single j 1) = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j
    rw [c,single_dotProduct,one_mul,Matrix.one_apply,Pi.single_apply]
  have sq := congrArg Matrix.det gram
  rw [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] at sq
  rw [show D.det = LinearMap.det L.toLinearMap from LinearMap.det_toMatrix' _] at sq
  rcases mul_eq_zero.mp (show (LinearMap.det L.toLinearMap-1)*(LinearMap.det L.toLinearMap+1)=0 by nlinarith [sq]) with a|a
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)


/-- Remove the translation and correct the handedness on the given
parameter chart, keeping the original immersion and its marking. -/
theorem proper_rotation_of_measured_end_frame
    (Y₀ : ℂ → Fin 3 → ℝ) (F : HelicoidSpatialFrame) {α : ℝ}
    (hz : HasDoublePolesWithDifference (F.homeo ∘ Y₀) α) :
    ∃ (R : E3 ≃ₗᵢ[ℝ] E3) (β : ℝ), paperRotationDeterminant R = 1 ∧
      (β = α ∨ β = -α) ∧
      HasDoublePolesWithDifference (fun w => WithLp.ofLp (R (coordinateToEuclidean (Y₀ w)))) β := by
  suffices rot : ∃ (U : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (β : ℝ),
      (∀ v w, U v ⬝ᵥ U w = v ⬝ᵥ w) ∧ LinearMap.det U.toLinearMap = 1 ∧
      (β = α ∨ β = -α) ∧ HasDoublePolesWithDifference (fun w => U (Y₀ w)) β by
    obtain ⟨U,β,orth,det,sgn,poles⟩ := rot
    let C := paperCartesianCoordinates.toLinearEquiv
    let T := (C.trans U).trans C.symm
    have ip (x y : E3) : ⟪T x,T y⟫ = ⟪x,y⟫ := by
      change ⟪coordinateToEuclidean (U (C x)),coordinateToEuclidean (U (C y))⟫ =
        ⟪coordinateToEuclidean (C x),coordinateToEuclidean (C y)⟫
      simpa only [paper_inner_coordinates] using orth (C x) (C y)
    let R := T.isometryOfInner ip
    refine ⟨R,β,?_,sgn,poles⟩
    change (LinearMap.toMatrix' U.toLinearMap).det=1
    simpa only [LinearMap.det_toMatrix'] using det
  let L := F.linear.toLinearEquiv
  let Z := F.homeo ∘ Y₀
  let Y := fun w => L (Y₀ w)
  have heq : (fun w => -F.offset + Z w) = Y := by
    funext w
    change -F.offset + (F.offset + _) = _
    abel
  have hy := heq ▸ hz.translate (-F.offset)
  rcases spatial_coordinate_determinant_sign L F.orthogonal with hgood | hrev
  · exact ⟨L,α,F.orthogonal,hgood,Or.inl rfl,hy⟩
  let J := L.trans (LinearEquiv.neg ℝ)
  have orth (v w) : J v ⬝ᵥ J w = v ⬝ᵥ w := by
    change (-L v) ⬝ᵥ (-L w) = _
    rw [neg_dotProduct,dotProduct_neg,neg_neg]
    exact F.orthogonal v w
  have dJ : J.toLinearMap = (-1:ℝ) • L.toLinearMap := by
    apply LinearMap.ext
    intro v
    funext i
    change -(L v i) = (-1:ℝ)*(L v i)
    ring
  have det : LinearMap.det J.toLinearMap = 1 := by
    rw [dJ,LinearMap.det_smul,Module.finrank_fintype_fun_eq_card,Fintype.card_fin,hrev]
    norm_num
  exact ⟨J,-α,orth,det,Or.inr rfl,hy.neg⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.proper_rotation_of_measured_end_frame
