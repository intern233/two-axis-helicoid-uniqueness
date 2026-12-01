import TwoAxisHelicoid.MinimalChartCurvatureScale
import TwoAxisHelicoid.PhysicalMinimalSimilarity

namespace TwoAxisHelicoid
open Complex Matrix Set Filter Topology
open scoped Topology ContDiff Manifold

private noncomputable def scalarSpatialEquiv {a : ℝ} (nonzero : a ≠ 0) :
    (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) where
  toEquiv := (Homeomorph.smulOfNeZero a nonzero).toEquiv
  map_add' := fun x y => smul_add a x y
  map_smul' := fun r x => smul_comm a r x
  continuous_toFun := (Homeomorph.smulOfNeZero a nonzero).continuous
  continuous_invFun := (Homeomorph.smulOfNeZero a nonzero).symm.continuous

private theorem scalarSpatialEquiv_apply {a : ℝ} (nonzero : a ≠ 0) (v : Fin 3 → ℝ) :
    scalarSpatialEquiv nonzero v = a • v := rfl

theorem coordinate_minimal_dilation_translation {Y : ℂ → Fin 3 → ℝ} {z : ℂ}
    {a : ℝ} (nonzero : a ≠ 0) (c : Fin 3 → ℝ)
    (minimal : coordinateMeanCurvature Y z = 0) :
    coordinateMeanCurvature (fun w => a • (Y w - c)) z = 0 := by
  let L := scalarSpatialEquiv nonzero
  have metric (u v : Fin 3 → ℝ) : L u ⬝ᵥ L v = a ^ 2 * (u ⬝ᵥ v) := by
    change (a • u) ⬝ᵥ (a • v) = _
    rw [smul_dotProduct, dotProduct_smul]
    simp only [smul_eq_mul]
    ring
  have translated : coordinateMeanCurvature (fun w => -c + Y w) z = 0 :=
    coordinate_minimal_orthogonal_affine (ContinuousLinearEquiv.refl ℝ _)
      (fun _ _ => rfl) (-c) minimal
  have result := coordinate_minimal_linear_similarity L metric translated
  change coordinateMeanCurvature (fun w => a • (-c + Y w)) z = 0 at result
  simpa only [Function.comp_def, scalarSpatialEquiv_apply, sub_eq_add_neg, add_comm] using result

private theorem positive_dilation_chart_normal {Y : ℂ → Fin 3 → ℝ} {z : ℂ}
    (differentiable : DifferentiableAt ℝ Y z) {a : ℝ} (positive : 0 < a) (c : Fin 3 → ℝ) :
    euclideanUnitChartNormal (fun w => a • (Y w - c)) z = euclideanUnitChartNormal Y z := by
  have first : fderiv ℝ (fun w => a • (Y w - c)) z = a • fderiv ℝ Y z :=
    ((differentiable.hasFDerivAt.sub_const c).const_smul a).fderiv
  have cross : surfaceTangentCross (fun w => a • (Y w - c)) z = a ^ 2 • surfaceTangentCross Y z := by
    unfold surfaceTangentCross
    rw [first]
    simp only [_root_.smul_apply, map_smul]
    change a • (a • (crossProduct (fderiv ℝ Y z 1) (fderiv ℝ Y z I))) = _
    rw [smul_smul, pow_two]
  have positiveSquare : 0 < a ^ 2 := sq_pos_of_pos positive
  unfold euclideanUnitChartNormal
  dsimp only
  rw [cross, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos positiveSquare,
    _root_.mul_inv_rev, smul_smul, mul_assoc, inv_mul_cancel₀ positiveSquare.ne', mul_one]

theorem regular_chart_positive_dilation {M : Type*} [TopologicalSpace M]
    {X : M → Fin 3 → ℝ} {e : OpenPartialHomeomorph M ℂ}
    (regular : RegularImmersionChart X e) {a : ℝ} (positive : 0 < a) (c : Fin 3 → ℝ) :
    RegularImmersionChart (fun q => a • (X q - c)) e := by
  intro z inside
  have smooth := (regular z inside).1
  refine ⟨(smooth.sub contDiffAt_const).const_smul a, ?_⟩
  have first : fderiv ℝ (fun w => a • ((X ∘ e.symm) w - c)) z =
      a • fderiv ℝ (X ∘ e.symm) z :=
    (((smooth.differentiableAt (by simp)).hasFDerivAt.sub_const c).const_smul a).fderiv
  change Function.Injective (fderiv ℝ (fun w => a • ((X ∘ e.symm) w - c)) z)
  rw [first]
  intro u v equal
  exact (regular z inside).2 ((smul_right_injective _ positive.ne') equal)

/-- A positive spatial dilation leaves the normal-derivative length
unchanged and multiplies every physical tangent length by its factor. -/
theorem positive_dilation_normal_and_tangent_lengths {M : Type*} [TopologicalSpace M]
    {X : M → Fin 3 → ℝ} {e : OpenPartialHomeomorph M ℂ}
    (regular : RegularImmersionChart X e) {z : ℂ} (inside : z ∈ e.target)
    {a : ℝ} (positive : 0 < a) (c : Fin 3 → ℝ) (v : ℂ) :
    let Y := X ∘ e.symm
    ‖fderiv ℝ (euclideanUnitChartNormal (fun w => a • (Y w - c))) z v‖ =
      ‖fderiv ℝ (euclideanUnitChartNormal Y) z v‖ ∧
    ‖coordinateToEuclidean (fderiv ℝ (fun w => a • (Y w - c)) z v)‖ =
      a * ‖coordinateToEuclidean (fderiv ℝ Y z v)‖ := by
  intro Y
  have equal : euclideanUnitChartNormal (fun w => a • (Y w - c)) =ᶠ[𝓝 z]
      euclideanUnitChartNormal Y := by
    filter_upwards [e.open_target.mem_nhds inside] with w hw
    exact positive_dilation_chart_normal ((regular w hw).1.differentiableAt (by simp)) positive c
  refine ⟨congrArg (fun D : ℂ →L[ℝ] SurfaceEuclideanSpace => ‖D v‖) equal.fderiv_eq, ?_⟩
  have first : fderiv ℝ (fun w => a • (Y w - c)) z = a • fderiv ℝ Y z :=
    ((((regular z inside).1.differentiableAt (by simp)).hasFDerivAt.sub_const c).const_smul a).fderiv
  rw [first]
  change ‖coordinateToEuclidean (a • fderiv ℝ Y z v)‖ = _
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos positive]

/-- Scaling lengths by `a` divides the actual principal-curvature scale
by `a`; translation of the chosen blow-up center has no effect. -/
theorem minimal_chart_curvature_scale_positive_dilation {M : Type*} [TopologicalSpace M]
    {X : M → Fin 3 → ℝ} {e : OpenPartialHomeomorph M ℂ}
    (regular : RegularImmersionChart X e) {z : ℂ} (inside : z ∈ e.target)
    (minimal : coordinateMeanCurvature (X ∘ e.symm) z = 0)
    {a : ℝ} (positive : 0 < a) (c : Fin 3 → ℝ) :
    chartCurvatureScale ((fun q => a • (X q - c)) ∘ e.symm) z =
      chartCurvatureScale (X ∘ e.symm) z / a := by
  let Y := X ∘ e.symm
  have reg := regular_chart_positive_dilation regular positive c
  have min := coordinate_minimal_dilation_translation positive.ne' c minimal
  have identity := regular_minimal_chart_normal_derivative_length reg inside min (1 : ℂ)
  obtain ⟨normal, tangent⟩ := positive_dilation_normal_and_tangent_lengths regular inside positive c (1 : ℂ)
  change ‖fderiv ℝ (euclideanUnitChartNormal (fun w => a • (Y w - c))) z 1‖ =
    chartCurvatureScale ((fun q => a • (X q - c)) ∘ e.symm) z *
      ‖coordinateToEuclidean (fderiv ℝ (fun w => a • (Y w - c)) z 1)‖ at identity
  rw [normal, tangent, regular_minimal_chart_normal_derivative_length regular inside minimal] at identity
  have nonzero : ‖coordinateToEuclidean (fderiv ℝ Y z 1)‖ ≠ 0 := by
    intro zero
    have h := congrArg surfaceCartesianEquiv (norm_eq_zero.mp zero)
    rw [surfaceCartesian_toEuclidean, map_zero] at h
    exact one_ne_zero ((regular z inside).2 (h.trans (map_zero _).symm))
  apply (eq_div_iff positive.ne').mpr
  apply (mul_right_cancel₀ nonzero)
  rw [mul_assoc]
  exact identity.symm

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.coordinate_minimal_dilation_translation
#print axioms TwoAxisHelicoid.regular_chart_positive_dilation
#print axioms TwoAxisHelicoid.positive_dilation_normal_and_tangent_lengths
#print axioms TwoAxisHelicoid.minimal_chart_curvature_scale_positive_dilation
