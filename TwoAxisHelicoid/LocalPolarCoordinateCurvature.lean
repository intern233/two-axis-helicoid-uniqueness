import TwoAxisHelicoid.HadamardCartesianCurvature

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Bundle Manifold Complex Filter
open scoped Manifold ContDiff Topology TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M]

/-- Local identification of the polar metric with an actual surface chart
suffices for the actual curvature numerator. No completeness or global
coordinate map is assumed. -/
theorem local_polar_actual_curvature_numerator
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    {F : ℂ → M} {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ}
    (smoothB : ContDiff ℝ ∞ b)
    (symmetric : ∀ z u v,b z u v=b z v u)
    (positive : ∀ z v,v≠0 → 0<b z v v)
    (gauss : ∀ z v,b z z v=inner ℝ z v)
    (origin : ∀ u v,b 0 u v=inner ℝ u v)
    {Ω : Set ℂ} (openΩ : IsOpen Ω)
    (smoothF : ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F Ω)
    (metric : EqOn (pullbackMetricCoefficients g F) b Ω)
    (localF : ∀ w∈Ω,IsLocalDiffeomorphAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F w)
    {z : ℂ} (radius : 0<z.re) (inside : polarCartesian z∈Ω) :
    let P := F ∘ polarCartesian
    let j := signedPolarDensity b
    metricRm04StandardAt g (P z) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) P z (1:ℂ))
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) P z I) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) P z I)
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) P z (1:ℂ))=
      -j z*radialPartial (radialPartial j) z := by
  intro P j
  have localP : IsLocalDiffeomorphAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ P z :=
    (polarCartesian_local_diffeomorph radius.ne').comp 𝓘(ℝ,ℂ) M (localF _ inside)
  rw [local_diffeomorph_curvature_numerator g localP]
  have same : pullbackMetricCoefficients g P=ᶠ[𝓝 z] polarDiagonalBilinear j := by
    have near := polarCartesian_smooth.continuous.continuousAt.preimage_mem_nhds
      (openΩ.mem_nhds inside)
    filter_upwards [near] with w hw
    have chain : mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) P w=
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) F (polarCartesian w)).comp (fderiv ℝ polarCartesian w) := by
      rw [mfderiv_comp w ((smoothF.contMDiffAt (openΩ.mem_nhds hw)).mdifferentiableAt (by simp))
        ((polarCartesian_smooth.contMDiff).mdifferentiableAt (by simp)),mfderiv_eq_fderiv]
      rfl
    have pullback : pullbackMetricCoefficients g P w=polarMetricPullback b w := by
      ext u v
      rw [pullbackMetricCoefficients_apply,chain]
      change pullbackMetricCoefficients g F (polarCartesian w)
        (fderiv ℝ polarCartesian w u) (fderiv ℝ polarCartesian w v)=_
      rw [metric hw]
      rfl
    rw [pullback]
    exact polarMetricPullback_eq_diagonal symmetric positive gauss origin w
  rw [coefficientRm04_germ same]
  have positiveJ : 0<j z := signedPolarDensity_positive positive radius
  have identity := polar_local_curvature_density (signedPolarDensity_smooth smoothB positive) positiveJ
  rw [coefficientSectional_def,polarDiagonalBilinear_radial,
    polarDiagonalBilinear_angular,polarDiagonalBilinear_cross] at identity
  simp only [one_mul,zero_pow (by decide : 2≠0),sub_zero] at identity
  change coefficientRm04 (polarDiagonalBilinear j) z 1 I I 1/(j z)^2*j z=
    -(fderiv ℝ (fun w => fderiv ℝ j w 1) z 1) at identity
  field_simp [positiveJ.ne'] at identity
  change coefficientRm04 (polarDiagonalBilinear j) z 1 I I 1=
    -j z*(fderiv ℝ (fun w => fderiv ℝ j w 1) z 1)
  nlinarith [identity]

/-- The radial Jacobi equation for any actual local normal-coordinate
metric extension. The extension outside the chart does not affect the
curvature identity. -/
theorem local_cartesian_curvature_density
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    {F : ℂ → M} {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ}
    (smoothB : ContDiff ℝ ∞ b)
    (symmetric : ∀ z u v,b z u v=b z v u)
    (positive : ∀ z v,v≠0 → 0<b z v v)
    (gauss : ∀ z v,b z z v=inner ℝ z v)
    (origin : ∀ u v,b 0 u v=inner ℝ u v)
    {Ω : Set ℂ} (openΩ : IsOpen Ω)
    (smoothF : ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F Ω)
    (metric : EqOn (pullbackMetricCoefficients g F) b Ω)
    (localF : ∀ w∈Ω,IsLocalDiffeomorphAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F w)
    {z : ℂ} (radius : 0<z.re) (inside : polarCartesian z∈Ω) :
    let j := signedPolarDensity b
    coefficientSectional b (polarCartesian z) 1 I*j z=
      -radialPartial (radialPartial j) z := by
  intro j
  let D : ℂ →L[ℝ] TangentSpace 𝓘(ℝ,ℂ) (F (polarCartesian z)) := mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) F (polarCartesian z)
  let B := fun a b c d : ℂ =>
    metricRm04StandardAt g (F (polarCartesian z)) (D a) (D b) (D c) (D d)
  have actualForm : IsAlgCurvForm (metricRm04StandardAt g (F (polarCartesian z))) :=
    mem_algebraicCurvatureTensorSubmodule.mp
      (metricRm04At_mem_algebraicCurvatureTensorSubmodule g (F (polarCartesian z)))
  have algebraic : IsAlgCurvForm B := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro a₁ a₂ c d e
      dsimp only [B]
      rw [map_add,actualForm.add_left]
    · intro r a c d e
      dsimp only [B]
      rw [map_smul,actualForm.smul_left]
    · intro a c d e
      exact actualForm.anti_first _ _ _ _
    · intro a c d e
      exact actualForm.anti_last _ _ _ _
    · intro a c d e
      exact actualForm.bianchi _ _ _ _
  have metricGerm : pullbackMetricCoefficients g F=ᶠ[𝓝 (polarCartesian z)] b :=
    Filter.eventuallyEq_of_mem (openΩ.mem_nhds inside) metric
  have cartesian : B 1 I I 1=coefficientRm04 b (polarCartesian z) 1 I I 1 :=
    (local_diffeomorph_curvature_numerator g (localF _ inside) 1 I).trans
      (coefficientRm04_germ metricGerm 1 I I 1)
  have chain : mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (F ∘ polarCartesian) z=
      D.comp (fderiv ℝ polarCartesian z) := by
    rw [mfderiv_comp z ((smoothF.contMDiffAt (openΩ.mem_nhds inside)).mdifferentiableAt (by simp))
      ((polarCartesian_smooth.contMDiff).mdifferentiableAt (by simp)),mfderiv_eq_fderiv]
    rfl
  have numerator := local_polar_actual_curvature_numerator g smoothB symmetric positive gauss origin
    openΩ smoothF metric localF radius inside
  change metricRm04StandardAt g (F (polarCartesian z))
    (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (F ∘ polarCartesian) z (1:ℂ))
    (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (F ∘ polarCartesian) z I)
    (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (F ∘ polarCartesian) z I)
    (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (F ∘ polarCartesian) z (1:ℂ))=
      -j z*radialPartial (radialPartial j) z at numerator
  rw [chain] at numerator
  change metricRm04StandardAt g (F (polarCartesian z))
    (D (fderiv ℝ polarCartesian z 1)) (D (fderiv ℝ polarCartesian z I))
    (D (fderiv ℝ polarCartesian z I)) (D (fderiv ℝ polarCartesian z 1))=_ at numerator
  rw [polarCartesian_radial,polarCartesian_angular] at numerator
  change B (polarUnitDirection z.im) (z.re • (I*polarUnitDirection z.im))
    (z.re • (I*polarUnitDirection z.im)) (polarUnitDirection z.im)=_ at numerator
  rw [planar_curvature_rotated_radial algebraic (polarUnitDirection_norm z.im),cartesian] at numerator
  have positiveJ : 0<j z :=
    signedPolarDensity_positive positive radius
  have positiveDet : 0<planarMetricDeterminant b (polarCartesian z) :=
    planarMetricDeterminant_positive symmetric
      positive _
  have square : (j z)^2=z.re^2*planarMetricDeterminant b (polarCartesian z) := by
    change (signedPolarDensity b z)^2=_
    rw [signedPolarDensity_eq_radial_area symmetric
      gauss origin,mul_pow]
    change z.re^2*(Real.sqrt (planarMetricDeterminant b (polarCartesian z)))^2=_
    rw [Real.sq_sqrt positiveDet.le]
  have multiplied : coefficientRm04 b (polarCartesian z) 1 I I 1*(j z)^2=
      (-j z*radialPartial (radialPartial j) z)*planarMetricDeterminant b (polarCartesian z) := by
    rw [square,←numerator]
    ring
  have cancelled : coefficientRm04 b (polarCartesian z) 1 I I 1*j z=
      -radialPartial (radialPartial j) z*planarMetricDeterminant b (polarCartesian z) := by
    apply (mul_left_cancel₀ positiveJ.ne' : j z*_ = j z*_ → _)
    nlinarith [multiplied]
  change coefficientRm04 b (polarCartesian z) 1 I I 1/
    planarMetricDeterminant b (polarCartesian z)*j z=_
  rw [div_mul_eq_mul_div,cancelled,mul_div_cancel_right₀ _ positiveDet.ne']

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.local_cartesian_curvature_density
