import TwoAxisHelicoid.HorizontalProjectionNormBounds
import TwoAxisHelicoid.MinimalGraphCurvatureEstimate

namespace TwoAxisHelicoid
open Complex Set Metric Topology Matrix
open scoped Topology ContDiff RealInnerProductSpace Matrix

/-- Literal Cartesian coordinates on the horizontal reference plane.
Unlike an arbitrarily chosen orthonormal basis, these coordinates have
first and second components exactly `re` and `im`. -/
noncomputable def horizontalComplexReference :
    ℂ →ₗᵢ[ℝ] normalReferencePlane
      (coordinateToEuclidean (![0,0,1] : Fin 3 → ℝ)) where
  toFun z := ⟨coordinateToEuclidean ![z.re,z.im,0],
    (normalReferencePlane_mem _ _).mpr (by
      rw [cartesian_vertical_physical_inner]
      rfl)⟩
  map_add' z w := by
    apply Subtype.ext
    change coordinateToEuclidean ![(z+w).re,(z+w).im,0]=
      coordinateToEuclidean ![z.re,z.im,0]+coordinateToEuclidean ![w.re,w.im,0]
    rw [←map_add]
    congr 1
    ext i
    fin_cases i <;> simp
  map_smul' t z := by
    apply Subtype.ext
    change coordinateToEuclidean ![(t • z).re,(t • z).im,0]=
      t • coordinateToEuclidean ![z.re,z.im,0]
    rw [←map_smul]
    congr 1
    ext i
    fin_cases i <;> simp [Complex.real_smul]
  norm_map' z := by
    change ‖coordinateToEuclidean ![z.re,z.im,0]‖=‖z‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq,←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    simp [Fin.sum_univ_succ]; ring

/-- Physical horizontal projection agrees with the explicit complex
coordinates, without any rotation of the first two Cartesian axes. -/
theorem horizontal_reference_projection_eq (Q : Fin 3 → ℝ) :
    (normalReferencePlane (coordinateToEuclidean (![0,0,1] : Fin 3 → ℝ))).orthogonalProjectionOnto
      (coordinateToEuclidean Q)=horizontalComplexReference (spatialGraphProjection 0 1 Q) := by
  apply Subtype.ext
  rw [normalReferencePlane_projection cartesian_vertical_physical_unit,
    fixedNormalProjection_apply,projectedTangentVelocity,cartesian_vertical_physical_inner]
  change coordinateToEuclidean Q-(Q 2) • coordinateToEuclidean (![0,0,1] : Fin 3 → ℝ)=
    coordinateToEuclidean ![Q 0,Q 1,0]
  rw [←map_smul,←map_sub]
  congr 1
  ext i
  fin_cases i <;> simp

theorem horizontal_complex_projection_norm_le (Q : Fin 3 → ℝ) :
    ‖spatialGraphProjection 0 1 Q‖≤‖coordinateToEuclidean Q‖ := by
  rw [←horizontalComplexReference.norm_map,←horizontal_reference_projection_eq]
  exact Submodule.norm_orthogonalProjectionOnto_apply_le _ _

/-- A smooth physical section of horizontal projection is an actual
smooth Cartesian graph on the entire complex base disk. The scalar
height and all of its smoothness are obtained from that same section. -/
theorem horizontal_section_actual_complex_graph
    {M : Type*} {Y : M → Fin 3 → ℝ}
    {s : normalReferencePlane
      (coordinateToEuclidean (![0,0,1] : Fin 3 → ℝ)) → M} {B : ℝ}
    (data : ∀ v∈ball 0 B,
      (normalReferencePlane (coordinateToEuclidean (![0,0,1] : Fin 3 → ℝ))).orthogonalProjectionOnto
        (coordinateToEuclidean (Y (s v)))=v ∧
      ContDiffAt ℝ ∞ ((coordinateToEuclidean ∘ Y) ∘ s) v) :
    let f := s ∘ horizontalComplexReference
    let u := fun z : ℂ => Y (f z) 2
    ∀ z∈ball 0 B, ContDiffAt ℝ ∞ u z ∧ Y (f z)=euclideanGraph u z := by
  intro f u z hz
  have inside : horizontalComplexReference z∈ball 0 B := by
    simpa only [mem_ball,dist_zero_right,horizontalComplexReference.norm_map] using hz
  have sy : ContDiffAt ℝ ∞ (Y ∘ f) z := by
    have lifted := (data _ inside).2.comp z
      horizontalComplexReference.toContinuousLinearMap.contDiff.contDiffAt
    have original := surfaceCartesianEquiv.contDiff.contDiffAt.comp z lifted
    simpa only [f,Function.comp_def,surfaceCartesian_toEuclidean] using original
  have coordinates : spatialGraphProjection 0 1 (Y (f z))=z := by
    apply horizontalComplexReference.injective
    exact (horizontal_reference_projection_eq (Y (f z))).symm.trans (data _ inside).1
  refine ⟨(ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 3 => ℝ) 2).contDiff.contDiffAt.comp z sy,?_⟩
  ext i
  fin_cases i
  · exact congrArg Complex.re coordinates
  · exact congrArg Complex.im coordinates
  · rfl

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.horizontalComplexReference
#print axioms TwoAxisHelicoid.horizontal_reference_projection_eq
#print axioms TwoAxisHelicoid.horizontal_complex_projection_norm_le
#print axioms TwoAxisHelicoid.horizontal_section_actual_complex_graph
