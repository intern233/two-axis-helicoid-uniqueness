import TwoAxisHelicoid.FirstHitDisk

/-!
# CM II Lemma 2.15: the first-hit domain of a conformal disk is `½`-stable

`first_hit_disk_half_stable`: every open subset `Ω` of the first-hit domain
`Ω' = {z ∈ D : ∃ t ∈ (0, ρ), X z + t n z ∈ Y(M)}` of a conformal parametrization `X` of an
embedded minimal surface is `½`-stable for the induced metric:

  `0 ≤ ∫_Ω |∇φ|² - ½ |A|² φ²`   for `φ ∈ C_c^∞(Ω)`.

This is CM II Lemma 2.6 for the first-hit function (`first_hit_domain_half_stable`) with the
data of `first_hit_disk_at`. The harmonicity of `X` needed by Lemma 2.6 is derived: `X` is
minimal, because near each point it is the surface composed with a chart and a local
diffeomorphism (`immersed_parametrization_chart_factor`, `embedded_minimal_surface_parameter`),
and conformal minimal immersions are harmonic (`conformal_minimal_chart_harmonicAt`).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Filter Topology Set Metric Complex InnerProductSpace Function
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.Analysis
open scoped ContDiff Manifold

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

private local instance firstHitDiskLocallyCompact (Ω : TopologicalSpace.Opens ℂ) :
    LocallyCompactSpace Ω :=
  Ω.isOpen.locallyCompactSpace
private local instance firstHitDiskSigmaCompact (Ω : TopologicalSpace.Opens ℂ) :
    SigmaCompactSpace Ω := by infer_instance

private theorem firstHitDiskStable_inner_dot (a b : Fin 3 → ℝ) :
    inner ℝ (coordinateToEuclidean a) (coordinateToEuclidean b) = a ⬝ᵥ b := by
  rw [coordinateToEuclidean_apply, coordinateToEuclidean_apply, EuclideanSpace.inner_toLp_toLp,
    star_trivial, dotProduct_comm]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ}
  {N : M → SurfaceEuclideanSpace}

/-- A conformal parametrization of an embedded minimal surface is minimal. -/
theorem immersed_parametrization_minimal (embedded : IsEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {X : ℂ → Fin 3 → ℝ} {z₀ : ℂ} (onY : ∀ᶠ z in 𝓝 z₀, X z ∈ range Y)
    (smooth : ContDiffAt ℝ ∞ X z₀) (inj : Injective (fderiv ℝ X z₀)) :
    coordinateMeanCurvature X z₀ = 0 := by
  obtain ⟨m₀, hm₀⟩ := onY.self_of_nhds
  obtain ⟨h, _, eqX, _, _⟩ :=
    immersed_parametrization_chart_factor embedded regular hm₀.symm onY smooth inj
  have eq' : X =ᶠ[𝓝 z₀] Y ∘ ((chartAt ℂ m₀).symm ∘ h) := by
    filter_upwards [eqX] with z hz
    exact hz.symm
  rw [coordinateMeanCurvature_congr eq']
  exact embedded_minimal_surface_parameter embedded regular minimal
    (smooth.congr_of_eventuallyEq eq'.symm)

open scoped RealInnerProductSpace in
/-- **CM II Lemma 2.15 (G): the first-hit domain of a conformal disk is `½`-stable.** -/
theorem first_hit_disk_half_stable (embedded : IsEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (unit : ∀ q, ‖N q‖ = 1)
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {X : ℂ → Fin 3 → ℝ} {D : Set ℂ} (openD : IsOpen D) (onY : ∀ z ∈ D, X z ∈ range Y)
    (analytic : ∀ z ∈ D, AnalyticAt ℝ X z)
    (conformal : ∀ z ∈ D, ConformalCoordinateDerivatives X z)
    (injective : ∀ z ∈ D, Injective (fderiv ℝ X z))
    (curvature : ∀ z ∈ D, jacobiPotentialDensity X z ≤ 4 * normalGraphChartMetric X z)
    {B R₁ r τ ρ d : ℝ}
    (sheet : ∀ q : M, (∃ z ∈ D, ‖coordinateToEuclidean (Y q) - coordinateToEuclidean (X z)‖ ≤ ρ) →
      UniformTangentGraph Y N q B R₁)
    (compact : ∀ z ∈ D, IsCompact (range Y ∩ closedBall (X z) (2 * ρ)))
    (Bp : 0 ≤ B) (hρ : 0 < ρ) (rpos : 0 < r) (hrR : r ≤ R₁) (fits : 4 * r + ρ ≤ R₁)
    (hτ : 0 < τ) (hρτ : ρ ≤ τ) (hBτ : 8 * B * τ ≤ 1) (room : 4 * τ < r)
    (hd : 2 * ((ρ + 10 * (8 * B) * τ ^ 2) / τ) ^ 2 ≤ d ^ 2) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (numeric : 4 * d + 4 * (2 * ρ) ≤ 1 / 100)
    (Ω : TopologicalSpace.Opens ℂ)
    (hΩ : (Ω : Set ℂ) ⊆
      {z | z ∈ D ∧ ∃ t ∈ Ioo 0 ρ, X z + t • harmonicChartNormal X z ∈ range Y})
    (smooth : ContDiffOn ℝ ∞ (coordinateToEuclidean ∘ X) Ω)
    (regularU : ∀ z ∈ Ω, Injective (fderiv ℝ (coordinateToEuclidean ∘ X) z))
    {φ : Ω → ℝ} (smoothφ : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ φ) (compactφ : HasCompactSupport φ) :
    0 ≤ intrinsicJacobiEnergy (euclideanChartMetric Ω (coordinateToEuclidean ∘ X) smooth regularU)
      (fun x => -surfaceGaussianCurvature
        (euclideanChartMetric Ω (coordinateToEuclidean ∘ X) smooth regularU) x) φ := by
  have hUX : surfaceCartesianEquiv ∘ (coordinateToEuclidean ∘ X) = X := by
    funext z
    exact surfaceCartesian_toEuclidean (X z)
  have nearD : ∀ z ∈ D, ∀ᶠ w in 𝓝 z, w ∈ D := fun z hz => openD.mem_nhds hz
  have fderivU : ∀ z ∈ D, ∀ v, fderiv ℝ (coordinateToEuclidean ∘ X) z v =
      coordinateToEuclidean (fderiv ℝ X z v) := by
    intro z hz v
    have hfd := (coordinateToEuclidean.hasFDerivAt (x := X z)).comp z
      ((analytic z hz).differentiableAt.hasFDerivAt)
    rw [hfd.fderiv]
    rfl
  have harmonicU : ∀ z ∈ Ω, HarmonicAt (coordinateToEuclidean ∘ X) z := by
    intro z hz
    have hzD := (hΩ hz).1
    have hX : HarmonicAt X z := by
      refine conformal_minimal_chart_harmonicAt (analytic z hzD).contDiffAt
        ((nearD z hzD).mono fun w hw => conformal w hw)
        ((nearD z hzD).mono fun w hw => injective w hw) ?_
      filter_upwards [nearD z hzD] with w hw
      exact immersed_parametrization_minimal embedded regular minimal
        (Filter.eventually_of_mem (openD.mem_nhds hw) fun y hy => onY y hy)
        (analytic w hw).contDiffAt (injective w hw)
    exact hX.comp_CLM coordinateToEuclidean
  have conformalU : ∀ z ∈ Ω, ⟪fderiv ℝ (coordinateToEuclidean ∘ X) z 1,
      fderiv ℝ (coordinateToEuclidean ∘ X) z I⟫ = 0 ∧
      ‖fderiv ℝ (coordinateToEuclidean ∘ X) z 1‖ = ‖fderiv ℝ (coordinateToEuclidean ∘ X) z I‖ := by
    intro z hz
    have hzD := (hΩ hz).1
    obtain ⟨_, _, hab, hperp, _⟩ :=
      harmonicChartNormal_data (analytic z hzD) (conformal z hzD) (injective z hzD)
    rw [fderivU z hzD, fderivU z hzD]
    refine ⟨?_, ?_⟩
    · rw [firstHitDiskStable_inner_dot]
      exact hperp
    · have h1 : ‖coordinateToEuclidean (fderiv ℝ X z 1)‖ ^ 2 =
          ‖coordinateToEuclidean (fderiv ℝ X z I)‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
          firstHitDiskStable_inner_dot, firstHitDiskStable_inner_dot]
        exact hab
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1
  refine first_hit_domain_half_stable Ω smooth harmonicU conformalU regularU
    (S := range Y) (ρ := ρ) ?_ smoothφ compactφ
  intro z hz
  rw [hUX]
  exact (first_hit_disk_at embedded regular minimal unit perpendicular openD onY analytic
    conformal injective curvature sheet compact Bp hρ rpos hrR fits hτ hρτ hBτ room hd hd0 hd1
    numeric (hΩ hz).1 (hΩ hz).2).2

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.immersed_parametrization_minimal
#print axioms TwoAxisHelicoid.first_hit_disk_half_stable
