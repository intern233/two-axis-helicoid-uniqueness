import TwoAxisHelicoid.GaussPolarRadialGeodesic
import TwoAxisHelicoid.OneSidedDiskRigidFrame
import TwoAxisHelicoid.RegularGraphCoordinates

/-!
# Rigid normalization for CM II Lemma 1.10

The planar core of CM II Lemma 1.10 is stated for a fixed unit vector `e` and the projection
`Π_e` to `e⊥`; the comparison tools (`harmonic_immersion_one_sided_minimal_graph`,
`minimal_graph_disk_curvature_bound`) are stated for Cartesian graphs over the `x₁x₂`-plane.
A proper rotation `T` with `(T x)₃ = ⟨x, e⟩` (`disk_frame_with_prescribed_halfspace`) converts one
into the other:

* `lemma110_rado_rigid_gaussPolar`: a Gauss polar immersion stays one, with the same metric
  coefficients and curvature scale, after a proper rigid motion;
* `lemma110_rado_frame_projection_norm`: `‖Π₁₂(T y)‖ = ‖Π_e y‖`;
* `lemma110_rado_frame_regular`: where the unit normal is within `1/10` of `e`, the horizontal
  projection of the rotated chart has injective derivative.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Metric Topology Complex Matrix
open scoped Topology ContDiff RealInnerProductSpace Matrix

theorem lemma110_rado_rigid_fderiv (T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (o : Fin 3 → ℝ)
    (F : ℂ → Fin 3 → ℝ) (z v : ℂ) :
    fderiv ℝ (fun w => o + T (F w)) z v = T (fderiv ℝ F z v) := by
  rw [fderiv_const_add]
  change fderiv ℝ (T ∘ F) z v = _
  rw [T.comp_fderiv]
  rfl

/-- A proper rigid motion of a Gauss polar immersion is a Gauss polar immersion with the same
metric coefficients and curvature scale. -/
theorem lemma110_rado_rigid_gaussPolar {F : ℂ → Fin 3 → ℝ} {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ}
    {κ : ℂ → ℝ} {R : ℝ} (h : GaussPolarImmersion F b κ R) (T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ))
    (ortho : ∀ x y, T x ⬝ᵥ T y = x ⬝ᵥ y) (oriented : ∀ x y, T x ⨯₃ T y = T (x ⨯₃ y))
    (o : Fin 3 → ℝ) : GaussPolarImmersion (fun z => o + T (F z)) b κ R := by
  refine ⟨fun z hz => contDiffAt_const.add (T.contDiff.contDiffAt.comp z (h.smooth z hz)),
    ?_, ?_, ?_, h.gauss, ?_, h.nonnegative⟩
  · intro z hz v w hvw
    apply h.immersion z hz
    apply T.injective
    rw [← lemma110_rado_rigid_fderiv T o F z v, ← lemma110_rado_rigid_fderiv T o F z w]
    exact hvw
  · intro z hz
    exact coordinate_minimal_orthogonal_affine T ortho o (h.minimal z hz)
  · intro z hz v w
    rw [lemma110_rado_rigid_fderiv, lemma110_rado_rigid_fderiv, disk_cartesian_inner, ortho,
      ← disk_cartesian_inner]
    exact h.metric z hz v w
  · intro z hz v
    rw [disk_rigid_frame_normal_speed T ortho oriented o F z v, lemma110_rado_rigid_fderiv,
      euclidean_speed_of_orthogonal_frame ortho]
    exact h.curvature z hz v

theorem lemma110_rado_fixedNormalProjection_apply (e x : SurfaceEuclideanSpace) :
    fixedNormalProjection e x = x - ⟪e, x⟫ • e := by
  simp [fixedNormalProjection]

/-- In the rotated frame, the horizontal projection measures the projection to `e⊥`. -/
theorem lemma110_rado_frame_projection_norm {e : SurfaceEuclideanSpace} (unit : ‖e‖ = 1)
    {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} (ortho : ∀ x y, T x ⬝ᵥ T y = x ⬝ᵥ y)
    (third : ∀ x, T x 2 = ⟪coordinateToEuclidean x, e⟫) (y : Fin 3 → ℝ) :
    ‖spatialGraphProjection 0 1 (T y)‖ = ‖fixedNormalProjection e (coordinateToEuclidean y)‖ := by
  have sq1 : ‖spatialGraphProjection 0 1 (T y)‖ ^ 2 = T y 0 ^ 2 + T y 1 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    show T y 0 * T y 0 + T y 1 * T y 1 = _
    ring
  have total : T y 0 ^ 2 + T y 1 ^ 2 + T y 2 ^ 2 = ‖coordinateToEuclidean y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, disk_cartesian_inner, ← ortho y y]
    simp only [dotProduct, Fin.sum_univ_three]
    ring
  have sq2 : ‖fixedNormalProjection e (coordinateToEuclidean y)‖ ^ 2 =
      ‖coordinateToEuclidean y‖ ^ 2 - ⟪coordinateToEuclidean y, e⟫ ^ 2 := by
    rw [lemma110_rado_fixedNormalProjection_apply, norm_sub_sq_real, real_inner_smul_right,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, unit, real_inner_comm e]
    ring
  have equal : ‖spatialGraphProjection 0 1 (T y)‖ ^ 2 =
      ‖fixedNormalProjection e (coordinateToEuclidean y)‖ ^ 2 := by
    rw [sq1, sq2, ← total, third]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp equal

/-- Where the unit normal is within `1/10` of `e`, the horizontal projection of the rotated chart
has injective derivative. -/
theorem lemma110_rado_frame_regular {F : ℂ → Fin 3 → ℝ} {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ}
    {κ : ℂ → ℝ} {R : ℝ} (h : GaussPolarImmersion F b κ R) {e : SurfaceEuclideanSpace}
    (unit : ‖e‖ = 1) {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} (ortho : ∀ x y, T x ⬝ᵥ T y = x ⬝ᵥ y)
    (third : ∀ x, T x 2 = ⟪coordinateToEuclidean x, e⟫) (o : Fin 3 → ℝ) {z : ℂ}
    (hz : z ∈ ball (0:ℂ) R) (tilt : ‖euclideanUnitChartNormal F z - e‖ ≤ 1/10) :
    Function.Injective
      (fderiv ℝ (fun w => spatialGraphProjection 0 1 (o + T (F w))) z) := by
  have smoothW : DifferentiableAt ℝ (fun w => o + T (F w)) z :=
    ((contDiffAt_const.add (T.contDiff.contDiffAt.comp z (h.smooth z hz))).differentiableAt
      (by simp))
  have chain : fderiv ℝ (fun w => spatialGraphProjection 0 1 (o + T (F w))) z =
      (spatialGraphProjection 0 1).comp (fderiv ℝ (fun w => o + T (F w)) z) :=
    ((spatialGraphProjection 0 1).hasFDerivAt.comp z smoothW.hasFDerivAt).fderiv
  rw [chain]
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  rw [ContinuousLinearMap.comp_apply, lemma110_rado_rigid_fderiv] at hv
  set y := coordinateToEuclidean (fderiv ℝ F z v) with hy
  have hproj : fixedNormalProjection e y = 0 := by
    have hn := lemma110_rado_frame_projection_norm unit ortho third (fderiv ℝ F z v)
    rw [hv, norm_zero] at hn
    exact norm_eq_zero.mp hn.symm
  rw [lemma110_rado_fixedNormalProjection_apply, sub_eq_zero] at hproj
  have normal : ⟪euclideanUnitChartNormal F z, y⟫ = 0 := h.normal_tangent hz v
  have unitN : ‖euclideanUnitChartNormal F z‖ = 1 := euclideanUnitChartNormal_unit (h.immersion z hz)
  have inner : ⟪e, euclideanUnitChartNormal F z⟫ ≥ 1 - 1/200 := by
    have hsq := norm_sub_sq_real (euclideanUnitChartNormal F z) e
    rw [unitN, unit] at hsq
    have : ‖euclideanUnitChartNormal F z - e‖ ^ 2 ≤ (1/10) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) tilt 2
    rw [real_inner_comm]
    nlinarith
  have zeroInner : ⟪e, y⟫ = 0 := by
    have key : ⟪euclideanUnitChartNormal F z, y⟫ = ⟪e, y⟫ * ⟪euclideanUnitChartNormal F z, e⟫ := by
      conv_lhs => rw [hproj]
      rw [real_inner_smul_right]
    rw [normal, real_inner_comm e (euclideanUnitChartNormal F z)] at key
    rcases mul_eq_zero.mp key.symm with h0 | h0
    · exact h0
    · exfalso
      linarith
  have yzero : y = 0 := by rw [hproj, zeroInner, zero_smul]
  have dzero : fderiv ℝ F z v = 0 := by
    have := congrArg surfaceCartesianEquiv yzero
    rw [hy, surfaceCartesian_toEuclidean, map_zero] at this
    exact this
  exact h.immersion z hz (dzero.trans (map_zero _).symm)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.lemma110_rado_rigid_gaussPolar
#print axioms TwoAxisHelicoid.lemma110_rado_frame_projection_norm
#print axioms TwoAxisHelicoid.lemma110_rado_frame_regular
