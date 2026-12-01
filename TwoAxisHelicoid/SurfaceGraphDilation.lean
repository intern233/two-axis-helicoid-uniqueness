import TwoAxisHelicoid.NormalPlaneProjectionIsomorphism
import TwoAxisHelicoid.SurfaceDilationDifferential

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Manifold
open scoped ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]

/-- Transport an actual physical projection graph through a positive
spatial dilation. The physical derivative bound is unchanged when both
the plane coordinates and the spatial coordinates are rescaled. -/
theorem positive_dilation_plane_section_at
    {Y : M → Fin 3 → ℝ} (p : M) {a : ℝ} (positive : 0<a)
    {V : SurfaceEuclideanSpace} {f : normalReferencePlane V → M}
    (u : normalReferencePlane V)
    (right : (normalReferencePlane V).orthogonalProjectionOnto
      (coordinateToEuclidean (a • (Y (f (a • u))-Y p)))=a • u)
    (smoothSection : ContMDiffAt 𝓘(ℝ,normalReferencePlane V) 𝓘(ℝ,ℂ) ∞ f (a • u))
    (smoothGraph : ContDiffAt ℝ ∞
      (fun w => coordinateToEuclidean (a • (Y (f w)-Y p))) (a • u))
    (bound : ∀ v,‖fderiv ℝ (fun w => coordinateToEuclidean (a • (Y (f w)-Y p)))
      (a • u) v‖≤2*‖v‖) :
    (normalReferencePlane V).orthogonalProjectionOnto
      (coordinateToEuclidean (Y (f (a • u))-Y p))=u ∧
    ContMDiffAt 𝓘(ℝ,normalReferencePlane V) 𝓘(ℝ,ℂ) ∞ (fun w => f (a • w)) u ∧
    ContDiffAt ℝ ∞ (fun w => coordinateToEuclidean (Y (f (a • w)))) u ∧
    ∀ v,‖fderiv ℝ (fun w => coordinateToEuclidean (Y (f (a • w)))) u v‖≤2*‖v‖ := by
  let A : normalReferencePlane V →L[ℝ] normalReferencePlane V := a • ContinuousLinearMap.id ℝ _
  let B : SurfaceEuclideanSpace →L[ℝ] SurfaceEuclideanSpace := a⁻¹ • ContinuousLinearMap.id ℝ _
  let W := fun w => coordinateToEuclidean (a • (Y (f w)-Y p))
  have reconstruct : (fun w => coordinateToEuclidean (Y (f (a • w))))=
      (fun w => B (W (A w))+coordinateToEuclidean (Y p)) := by
    funext w
    change coordinateToEuclidean (Y (f (a • w)))=
      a⁻¹ • coordinateToEuclidean (a • (Y (f (a • w))-Y p))+coordinateToEuclidean (Y p)
    rw [map_smul,smul_smul,inv_mul_cancel₀ positive.ne',one_smul,map_sub,sub_add_cancel]
  have smooth : ContDiffAt ℝ ∞ (fun w => B (W (A w))+coordinateToEuclidean (Y p)) u :=
    (B.contDiff.contDiffAt.comp u (smoothGraph.comp u A.contDiff.contDiffAt)).add contDiffAt_const
  have derivative : HasFDerivAt (fun w => B (W (A w))+coordinateToEuclidean (Y p))
      (B.comp ((fderiv ℝ W (A u)).comp A)) u :=
    (B.hasFDerivAt.comp u (((smoothGraph.differentiableAt (by simp)).hasFDerivAt).comp u
      A.hasFDerivAt)).add_const _
  have rightOriginal := congrArg (fun w : normalReferencePlane V => a⁻¹ • w) right
  simp only [map_smul,smul_smul,inv_mul_cancel₀ positive.ne',one_smul] at rightOriginal
  refine ⟨rightOriginal,smoothSection.comp u A.contDiff.contDiffAt.contMDiffAt,?_,?_⟩
  · rwa [reconstruct]
  · intro v
    rw [reconstruct,derivative.fderiv]
    change ‖a⁻¹ • ((fderiv ℝ W (a • u)) (a • v))‖≤2*‖v‖
    rw [map_smul,smul_smul,inv_mul_cancel₀ positive.ne',one_smul]
    exact bound v

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.positive_dilation_plane_section_at
