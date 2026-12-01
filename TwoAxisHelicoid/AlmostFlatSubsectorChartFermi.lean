import TwoAxisHelicoid.AlmostFlatSubsectorChart
import TwoAxisHelicoid.AlmostFlatSubsectorGauss
import TwoAxisHelicoid.ImmersedMinimalParametrization
import TwoAxisHelicoid.LocalMinimalCurvatureTransport

/-!
# CM I §II.1: a smooth minimal immersion read in a strip chart

`almost_flat_chart_fermi_surface`: let `Y : M → ℝ³` be a smooth isometric
minimal immersion (the hypothesis block of
`stable_immersed_universal_curvature_estimate`, without its curvature sign and
stability hypotheses) and let `Φ : ℂ → M` be a local diffeomorphism on an open
`W ⊇` closed strip whose pullback metric is `dt² + J² ds²`. Then `Y ∘ Φ` is an
`AlmostFlatFermiSurface`, and on `W`
* `almostFlatPotential J = -2 K(Φ ·)` (intrinsic Gaussian curvature),
* `chartCurvatureScale (Y ∘ Φ) = κ_Y ∘ Φ` (the surface curvature scale),
* `almostFlatPotential J = 2 κ_Y(Φ ·)²` and it is nonnegative.

`Φ` need not be injective. The last item is the bridge `|A|² = -2K = 2κ²`
needed to turn the curvature estimate `[Sc]` (a bound on `κ_Y`) into the
potential bound of the strip analysis; it is obtained from the strip Gauss
equation `almost_flat_fermi_potential_scale`, so no conformal chart is used.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Function Bundle Manifold Filter Metric Topology
open scoped ContDiff Manifold Topology TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Analysis

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M]

omit [T2Space M] in
/-- The Euclidean first fundamental form of `Y ∘ Φ` is the pullback metric. -/
theorem almost_flat_chart_immersion_metric
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w) =
          g.inner p v w)
    {Φ : ℂ → M} {z : ℂ} (smoothΦ : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ Φ z) (v w : ℂ) :
    inner ℝ (coordinateToEuclidean (fderiv ℝ (Y ∘ Φ) z v))
      (coordinateToEuclidean (fderiv ℝ (Y ∘ Φ) z w)) =
        pullbackMetricCoefficients g Φ z v w := by
  have smoothX : ContDiffAt ℝ ∞ (Y ∘ Φ) z := (smooth.contMDiffAt.comp z smoothΦ).contDiffAt
  have physical := coordinateToEuclidean.contMDiff.comp smooth
  have chain := mfderiv_comp z (physical.mdifferentiable (by simp) _)
    (smoothΦ.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at chain
  have derivative := (coordinateToEuclidean.hasFDerivAt.comp z
    (smoothX.differentiableAt (by simp)).hasFDerivAt).fderiv
  change fderiv ℝ (coordinateToEuclidean ∘ (Y ∘ Φ)) z = _ at chain
  rw [derivative] at chain
  have first := congrArg (fun K : ℂ →L[ℝ] SurfaceEuclideanSpace => K v) chain
  have second := congrArg (fun K : ℂ →L[ℝ] SurfaceEuclideanSpace => K w) chain
  simp only [ContinuousLinearMap.comp_apply] at first second
  rw [first, second]
  exact isometric _ _ _

/-- A smooth isometric minimal immersion, read through a local diffeomorphism
of the strip with pullback metric `dt² + J² ds²`, is a Fermi-parametrized
minimal strip; its strip potential is `-2K = 2κ²`. -/
theorem almost_flat_chart_fermi_surface
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w) =
          g.inner p v w)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {Φ : ℂ → M} {W : Set ℂ} (openW : IsOpen W)
    (localΦ : IsLocalDiffeomorphOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ Φ W)
    {J : ℂ → ℝ} (smoothJ : ContDiff ℝ ∞ J) (positiveJ : ∀ z, 0 < J z)
    (pullback : ∀ z ∈ W, pullbackMetricCoefficients g Φ z = polarDiagonalBilinear J z)
    {L R : ℝ} (closed : almostFlatClosedStrip L R ⊆ W) :
    AlmostFlatFermiSurface (Y ∘ Φ) J W L R ∧
      (∀ z ∈ W, almostFlatPotential J z = -2 * surfaceGaussianCurvature g (Φ z)) ∧
      (∀ z ∈ W, chartCurvatureScale (Y ∘ Φ) z = surfaceCurvatureScale Y (Φ z)) ∧
      (∀ z ∈ W, almostFlatPotential J z = 2 * surfaceCurvatureScale Y (Φ z) ^ 2) ∧
      (∀ z ∈ W, 0 ≤ almostFlatPotential J z) := by
  have smoothΦ : ∀ z ∈ W, ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ Φ z :=
    fun z hz => (localΦ ⟨z, hz⟩).contMDiffAt
  have smoothX : ∀ z ∈ W, ContDiffAt ℝ ∞ (Y ∘ Φ) z :=
    fun z hz => (smooth.contMDiffAt.comp z (smoothΦ z hz)).contDiffAt
  have metric : ∀ z ∈ W, ∀ u v : ℂ,
      inner ℝ (coordinateToEuclidean (fderiv ℝ (Y ∘ Φ) z u))
        (coordinateToEuclidean (fderiv ℝ (Y ∘ Φ) z v)) = polarDiagonalBilinear J z u v := by
    intro z hz u v
    rw [almost_flat_chart_immersion_metric g smooth isometric (smoothΦ z hz) u v, pullback z hz]
  have minimalX : ∀ z ∈ W, coordinateMeanCurvature (Y ∘ Φ) z = 0 := fun z hz =>
    continuous_minimal_surface_parameter regular minimal
      (smoothΦ z hz).continuousAt (smoothX z hz)
  have fermi : AlmostFlatFermiSurface (Y ∘ Φ) J W L R :=
    { openW := openW
      closed := closed
      smoothJ := smoothJ
      positiveJ := positiveJ
      smoothX := fun z hz => (smoothX z hz).contDiffWithinAt
      metric := metric
      minimal := minimalX }
  -- regularity of `Y ∘ Φ`: the metric is positive definite
  have injective : ∀ z ∈ W, Function.Injective (fderiv ℝ (Y ∘ Φ) z) := by
    intro z hz
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra nonzero
    have positive := polarDiagonalBilinear_positive z (positiveJ z) v nonzero
    rw [← metric z hz v v, hv, map_zero, inner_zero_left] at positive
    exact lt_irrefl 0 positive
  have scale : ∀ z ∈ W, chartCurvatureScale (Y ∘ Φ) z = surfaceCurvatureScale Y (Φ z) := by
    intro z hz
    have regularData : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ (Y ∘ Φ) w ∧
        Function.Injective (fderiv ℝ (Y ∘ Φ) w) := by
      filter_upwards [openW.mem_nhds hz] with w hw
      exact ⟨smoothX w hw, injective w hw⟩
    have surface := continuous_minimal_parameter_chart_curvature regular minimal
      (smoothΦ z hz).continuousAt regularData 1
    have chart := local_minimal_normal_derivative_length openW
      (fun w hw => ⟨smoothX w hw, injective w hw⟩) hz (minimalX z hz) 1
    rw [chart] at surface
    have speed : ‖coordinateToEuclidean (fderiv ℝ (Y ∘ Φ) z 1)‖ ≠ 0 := by
      intro zero
      have h := norm_eq_zero.mp zero
      have one : fderiv ℝ (Y ∘ Φ) z 1 = 0 := by
        have := congrArg surfaceCartesianEquiv h
        rwa [surfaceCartesian_toEuclidean, map_zero] at this
      exact one_ne_zero (injective z hz (one.trans (map_zero _).symm))
    exact mul_right_cancel₀ speed surface
  refine ⟨fermi, ?_, scale, ?_, ?_⟩
  · intro z hz
    have curvature := local_diffeomorph_gaussian_curvature g (localΦ ⟨z, hz⟩)
    have germ : pullbackMetricCoefficients g Φ =ᶠ[𝓝 z] polarDiagonalBilinear J :=
      Filter.eventually_of_mem (openW.mem_nhds hz) (fun y hy => pullback y hy)
    rw [coefficientSectional_germ germ] at curvature
    rw [almostFlatPotential, curvature]
  · intro z hz
    rw [(almost_flat_fermi_potential_scale fermi hz).1, scale z hz]
  · intro z hz
    exact (almost_flat_fermi_potential_scale fermi hz).2

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.almost_flat_chart_immersion_metric
#print axioms TwoAxisHelicoid.almost_flat_chart_fermi_surface
