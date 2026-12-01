import TwoAxisHelicoid.PaperOrientedTangentComplex
import TwoAxisHelicoid.OrthogonalMeanCurvature

/-! Proper Euclidean rotations preserve the genuine cross product.
Properness is the ordinary determinant-one condition in Cartesian coordinates. -/

noncomputable section
namespace TwoAxisHelicoid.Paper
open Matrix
open scoped RealInnerProductSpace

def paperCartesianCoordinates : E3 ≃L[ℝ] (Fin 3 → ℝ) :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)

def paperRotationCoordinates (R : E3 ≃ₗᵢ[ℝ] E3) : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
  paperCartesianCoordinates.symm.trans (R.toContinuousLinearEquiv.trans paperCartesianCoordinates)

def paperRotationDeterminant (R : E3 ≃ₗᵢ[ℝ] E3) : ℝ :=
  (LinearMap.toMatrix' (paperRotationCoordinates R).toLinearEquiv.toLinearMap).det

theorem paper_inner_coordinates (u v : Fin 3 → ℝ) :
    ⟪coordinateToEuclidean u,coordinateToEuclidean v⟫=u ⬝ᵥ v := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
  exact dotProduct_comm _ _

theorem paperRotationCoordinates_inner (R : E3 ≃ₗᵢ[ℝ] E3) (u v : Fin 3 → ℝ) :
    paperRotationCoordinates R u ⬝ᵥ paperRotationCoordinates R v=u ⬝ᵥ v := by
  have h := R.inner_map_map (coordinateToEuclidean u) (coordinateToEuclidean v)
  change ⟪coordinateToEuclidean (paperRotationCoordinates R u),
    coordinateToEuclidean (paperRotationCoordinates R v)⟫=
      ⟪coordinateToEuclidean u,coordinateToEuclidean v⟫ at h
  simpa only [paper_inner_coordinates] using h

theorem paperRotationCoordinates_cross (R : E3 ≃ₗᵢ[ℝ] E3) (hR : paperRotationDeterminant R=1)
    (u v : Fin 3 → ℝ) :
    paperRotationCoordinates R u ⨯₃ paperRotationCoordinates R v=paperRotationCoordinates R (u ⨯₃ v) := by
  let T := paperRotationCoordinates R
  let δ := T u ⨯₃ T v-T (u ⨯₃ v)
  have h := spatial_triple_product_map T.toLinearEquiv.toLinearMap (T.symm δ) u v
  change T (T.symm δ) ⬝ᵥ (T u ⨯₃ T v)=(T.symm δ ⬝ᵥ (u ⨯₃ v))*paperRotationDeterminant R at h
  rw [hR,mul_one,← paperRotationCoordinates_inner R (T.symm δ) (u ⨯₃ v)] at h
  change T (T.symm δ) ⬝ᵥ (T u ⨯₃ T v)=T (T.symm δ) ⬝ᵥ T (u ⨯₃ v) at h
  rw [T.apply_symm_apply] at h
  apply sub_eq_zero.mp
  apply dotProduct_self_eq_zero.mp
  change δ ⬝ᵥ (T u ⨯₃ T v-T (u ⨯₃ v))=0
  rw [dotProduct_sub,h,sub_self]

theorem paperProperRotation_cross (R : E3 ≃ₗᵢ[ℝ] E3) (hR : paperRotationDeterminant R=1)
    (u v : E3) : cross3 (R u) (R v)=R (cross3 u v) := by
  apply paperCartesianCoordinates.injective
  exact paperRotationCoordinates_cross R hR (paperCartesianCoordinates u) (paperCartesianCoordinates v)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.paperProperRotation_cross
