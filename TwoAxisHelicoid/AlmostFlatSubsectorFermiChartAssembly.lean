import TwoAxisHelicoid.AlmostFlatSubsectorFermiChartPositive

/-!
# CM I §II.1, Package A11: the Fermi chart along a curve

`almost_flat_fermi_chart_data`: let `ν` be a smooth unit normal field along a
unit-speed curve `γ = proj ∘ ν` in a surface `M` with a smooth isometric
immersion `Y` and `K ≤ 0`, with `k_g ≥ 0` on `[0, L]` and compact closed
intrinsic balls of radius `R + δ` about `γ(s)`, `s ∈ [0, L]`. Then the Fermi map
`Φ(t + s i) = exp_{γ(s)} (t ν(s))` is a local diffeomorphism on an open
`W ⊇ [0, R] × [0, L]` with pullback metric `dt² + J² ds²` for a smooth positive
`J : ℂ → ℝ` (equal to `√g(∂_sΦ, ∂_sΦ)` on `W`); on the base curve `J = 1` and
`∂_t J = k_g`; `J ≥ 1` on the closed strip; `∂_t² J ≥ 0`; the strip curvature
is the Gaussian curvature of `M`; and `dist(γ(s), Φ(t + s i)) ≤ t`.

No injectivity of the exponential map, completeness, embeddedness or disk
topology is used (CM I spend those only to make `Φ` an embedding).
`almost_flat_fermi_chart` is the blueprint form, and
`almost_flat_fermi_chart_surface` feeds `almost_flat_chart_fermi_surface`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Bundle Manifold Complex Filter Metric
open scoped Manifold ContDiff Topology ENNReal NNReal TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
  [T2Space M] [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)]

/-- The data of the Fermi chart `Φ = almostFlatFermiMap g ν` over `[0, R] × [0, L]`. -/
structure AlmostFlatFermiChartData (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    (Y : M → Fin 3 → ℝ) (ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) M) (L R : ℝ) (W : Set ℂ)
    (J : ℂ → ℝ) : Prop where
  openW : IsOpen W
  closed : almostFlatClosedStrip L R ⊆ W
  smoothJ : ContDiff ℝ ∞ J
  positiveJ : ∀ z, 0 < J z
  diffeo : IsLocalDiffeomorphOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (almostFlatFermiMap g ν) W
  metric : ∀ z ∈ W,
    pullbackMetricCoefficients g (almostFlatFermiMap g ν) z = polarDiagonalBilinear J z
  density : ∀ z ∈ W, J z = Real.sqrt (almostFlatFermiChartLateralSquare g ν z)
  base : ∀ s, almostFlatFermiMap g ν (polarParameterCLM (0, s)) = (ν s).proj
  initial : ∀ s ∈ Icc 0 L, J (polarParameterCLM (0, s)) = 1 ∧
    radialPartial J (polarParameterCLM (0, s)) = almostFlatGeodesicCurvature Y ν s
  lower : ∀ z ∈ almostFlatClosedStrip L R, 1 ≤ J z
  convex : ∀ z ∈ W, 0 ≤ radialPartial (radialPartial J) z
  curvature : ∀ z ∈ W, coefficientSectional (polarDiagonalBilinear J) z 1 I =
    surfaceGaussianCurvature g (almostFlatFermiMap g ν z)
  distance : ∀ z ∈ W, 0 ≤ z.re →
    riemannianEDistOf g (ν z.im).proj (almostFlatFermiMap g ν z) ≤ ENNReal.ofReal z.re

/-- **The Fermi chart along a curve (Package A11).** -/
theorem almost_flat_fermi_chart_data [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w) =
          g.inner p v w)
    (nonpositive : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v ≤ 0)
    {ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) M} (curve : AlmostFlatNormalCurve g ν) {L R δ : ℝ}
    (hR : 0 ≤ R) (hδ : 0 < δ)
    (convex : ∀ s ∈ Icc 0 L, 0 ≤ almostFlatGeodesicCurvature Y ν s)
    (compact : ∀ s ∈ Icc 0 L,
      IsCompact {x | riemannianEDistOf g (ν s).proj x ≤ ENNReal.ofReal (R + δ)}) :
    ∃ (W : Set ℂ) (J : ℂ → ℝ), AlmostFlatFermiChartData g Y ν L R W J := by
  have openD := almost_flat_fermi_chart_domain_open g curve.smooth
  have openU := almost_flat_fermi_chart_regular_open g curve.smooth
  -- the closed strip lies in the Fermi domain
  have inD (t s : ℝ) (ht : t ∈ Icc 0 R) (hs : s ∈ Icc 0 L) :
      polarParameterCLM (t, s) ∈ almostFlatFermiChartDomain g ν :=
    almost_flat_fermi_chart_domain_of_compact g curve.unit (compact s hs)
      (by rw [abs_of_nonneg ht.1]; linarith [ht.2])
  -- `G ≥ 1` on the closed strip
  have lowerG (z : ℂ) (hz : z ∈ almostFlatClosedStrip L R) :
      1 ≤ almostFlatFermiChartLateralSquare g ν z := by
    rw [← almost_flat_fermi_chart_parameter_eq z]
    exact almost_flat_fermi_chart_ray_lower g smooth isometric nonpositive curve
      (inD R z.im ⟨hR, le_rfl⟩ ⟨hz.2.2.1, hz.2.2.2⟩) (convex z.im ⟨hz.2.2.1, hz.2.2.2⟩)
      z.re ⟨hz.1, hz.2.1⟩
  have stripU : almostFlatClosedStrip L R ⊆ almostFlatFermiChartRegular g ν := by
    intro z hz
    refine ⟨?_, show (0:ℝ) < _ from lt_of_lt_of_le zero_lt_one (lowerG z hz)⟩
    rw [← almost_flat_fermi_chart_parameter_eq z]
    exact inD z.re z.im ⟨hz.1, hz.2.1⟩ ⟨hz.2.2.1, hz.2.2.2⟩
  obtain ⟨J, smoothJ, positiveJ, W, openW, stripW, WU, same⟩ :=
    almost_flat_density_extension openU (almost_flat_fermi_chart_root_smooth g curve.smooth)
      (fun w hw => Real.sqrt_pos.mpr hw.2) (isCompact_almostFlatClosedStrip L R) stripU
  have germ (z : ℂ) (hz : z ∈ W) :
      J =ᶠ[𝓝 z] fun w => Real.sqrt (almostFlatFermiChartLateralSquare g ν w) :=
    Filter.eventually_of_mem (openW.mem_nhds hz) (fun w hw => same hw)
  have metric (z : ℂ) (hz : z ∈ W) :
      pullbackMetricCoefficients g (almostFlatFermiMap g ν) z = polarDiagonalBilinear J z := by
    refine almost_flat_fermi_chart_pullback_diagonal g curve (WU hz).1 ?_
    rw [same hz]
    exact Real.sq_sqrt (show (0:ℝ) < _ from (WU hz).2).le
  have diffeoU := almost_flat_fermi_chart_local_diffeo g curve openU inter_subset_left
    (fun w hw => hw.2)
  have diffeo : IsLocalDiffeomorphOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (almostFlatFermiMap g ν) W :=
    fun x => diffeoU ⟨x.1, WU x.2⟩
  refine ⟨W, J, ⟨openW, stripW, smoothJ, positiveJ, diffeo, metric, fun z hz => same hz,
    almost_flat_fermi_chart_base g ν, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro s hs
    have hz : polarParameterCLM (0, s) ∈ almostFlatClosedStrip L R :=
      polarParameterCLM_mem_closedStrip ⟨le_rfl, hR⟩ hs
    constructor
    · rw [same (stripW hz)]
      show Real.sqrt (almostFlatFermiChartLateralSquare g ν (polarParameterCLM (0, s))) = 1
      rw [almost_flat_fermi_chart_lateral_square_base g curve s, Real.sqrt_one]
    · rw [(radialPartial_congr_germ (germ _ (stripW hz))).self_of_nhds]
      exact almost_flat_fermi_chart_root_slope g smooth isometric curve s
  · intro z hz
    rw [same (stripW hz)]
    exact Real.one_le_sqrt.mpr (lowerG z hz)
  · intro z hz
    rw [(radialPartial_congr_germ (radialPartial_congr_germ (germ z hz))).self_of_nhds]
    exact almost_flat_fermi_chart_root_convex g nonpositive curve (WU hz)
  · intro z hz
    have metricGerm : polarDiagonalBilinear J =ᶠ[𝓝 z]
        pullbackMetricCoefficients g (almostFlatFermiMap g ν) := by
      filter_upwards [openW.mem_nhds hz] with w hw
      exact (metric w hw).symm
    rw [coefficientSectional_germ metricGerm]
    exact local_diffeomorph_gaussian_curvature g (diffeo ⟨z, hz⟩)
  · intro z hz hre
    have hzD : polarParameterCLM (z.re, z.im) ∈ almostFlatFermiChartDomain g ν := by
      rw [almost_flat_fermi_chart_parameter_eq z]
      exact (WU hz).1
    have h := almost_flat_fermi_chart_distance g curve.smooth curve.unit hre hzD
    rw [almost_flat_fermi_chart_parameter_eq z] at h
    exact h

/-- **The Fermi chart along a curve**, blueprint form (A11): the chart consumed by
`almost_flat_chart_fermi_surface` and `almost_flat_chart_total_curvature`. -/
theorem almost_flat_fermi_chart [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w) =
          g.inner p v w)
    (nonpositive : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v ≤ 0)
    {ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) M} (curve : AlmostFlatNormalCurve g ν) {L R δ : ℝ}
    (hR : 0 ≤ R) (hδ : 0 < δ)
    (convex : ∀ s ∈ Icc 0 L, 0 ≤ almostFlatGeodesicCurvature Y ν s)
    (compact : ∀ s ∈ Icc 0 L,
      IsCompact {x | riemannianEDistOf g (ν s).proj x ≤ ENNReal.ofReal (R + δ)}) :
    ∃ (W : Set ℂ) (J : ℂ → ℝ), IsOpen W ∧ almostFlatClosedStrip L R ⊆ W ∧
      ContDiff ℝ ∞ J ∧ (∀ z, 0 < J z) ∧
      IsLocalDiffeomorphOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (almostFlatFermiMap g ν) W ∧
      (∀ z ∈ W, pullbackMetricCoefficients g (almostFlatFermiMap g ν) z =
        polarDiagonalBilinear J z) ∧
      (∀ s ∈ Icc 0 L, J (polarParameterCLM (0, s)) = 1 ∧
        radialPartial J (polarParameterCLM (0, s)) = almostFlatGeodesicCurvature Y ν s) ∧
      ∀ z ∈ W, 0 ≤ z.re →
        riemannianEDistOf g (ν z.im).proj (almostFlatFermiMap g ν z) ≤ ENNReal.ofReal z.re := by
  obtain ⟨W, J, data⟩ := almost_flat_fermi_chart_data g smooth isometric nonpositive curve hR hδ
    convex compact
  exact ⟨W, J, data.openW, data.closed, data.smoothJ, data.positiveJ, data.diffeo, data.metric,
    data.initial, data.distance⟩

/-- The Fermi chart of a smooth isometric minimal immersion is a Fermi-parametrized
minimal strip (`AlmostFlatFermiSurface`) with potential `|A|² = -2K = 2κ² ≥ 0`. -/
theorem almost_flat_fermi_chart_surface [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w) =
          g.inner p v w)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (nonpositive : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v ≤ 0)
    {ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) M} (curve : AlmostFlatNormalCurve g ν) {L R δ : ℝ}
    (hR : 0 ≤ R) (hδ : 0 < δ)
    (convex : ∀ s ∈ Icc 0 L, 0 ≤ almostFlatGeodesicCurvature Y ν s)
    (compact : ∀ s ∈ Icc 0 L,
      IsCompact {x | riemannianEDistOf g (ν s).proj x ≤ ENNReal.ofReal (R + δ)}) :
    ∃ (W : Set ℂ) (J : ℂ → ℝ), AlmostFlatFermiChartData g Y ν L R W J ∧
      AlmostFlatFermiSurface (Y ∘ almostFlatFermiMap g ν) J W L R ∧
      (∀ z ∈ W, almostFlatPotential J z =
        -2 * surfaceGaussianCurvature g (almostFlatFermiMap g ν z)) ∧
      (∀ z ∈ W, chartCurvatureScale (Y ∘ almostFlatFermiMap g ν) z =
        surfaceCurvatureScale Y (almostFlatFermiMap g ν z)) ∧
      (∀ z ∈ W, almostFlatPotential J z =
        2 * surfaceCurvatureScale Y (almostFlatFermiMap g ν z) ^ 2) ∧
      (∀ z ∈ W, 0 ≤ almostFlatPotential J z) := by
  obtain ⟨W, J, data⟩ := almost_flat_fermi_chart_data g smooth isometric nonpositive curve hR hδ
    convex compact
  exact ⟨W, J, data, almost_flat_chart_fermi_surface g smooth isometric regular minimal data.openW
    data.diffeo data.smoothJ data.positiveJ data.metric data.closed⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.almost_flat_fermi_chart_data
#print axioms TwoAxisHelicoid.almost_flat_fermi_chart
#print axioms TwoAxisHelicoid.almost_flat_fermi_chart_surface
