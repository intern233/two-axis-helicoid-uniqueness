import TwoAxisHelicoid.NormalPlaneProjectionIsomorphism

namespace TwoAxisHelicoid
open Complex Set Metric Submodule

/-- Every tangent reference plane has genuine Euclidean isometric
coordinates on the same fixed copy of the real plane `ℂ`. -/
noncomputable def normalReferencePlaneCoordinates {n : SurfaceEuclideanSpace}
    (unit : ‖n‖ = 1) : ℂ ≃ₗᵢ[ℝ] normalReferencePlane n := by
  have nonzero : n ≠ 0 := by intro h; simp [h] at unit
  let _ : Fact (Module.finrank ℝ SurfaceEuclideanSpace = 2+1) := ⟨finrank_euclideanSpace_fin⟩
  exact Complex.isometryOfOrthonormal (OrthonormalBasis.fromOrthogonalSpanSingleton 2 nonzero)

theorem normalReferencePlaneCoordinates_ball {n : SurfaceEuclideanSpace}
    (unit : ‖n‖ = 1) {z : ℂ} {r : ℝ} :
    normalReferencePlaneCoordinates unit z ∈ ball 0 r ↔ z ∈ ball 0 r := by
  simp only [mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.normalReferencePlaneCoordinates
