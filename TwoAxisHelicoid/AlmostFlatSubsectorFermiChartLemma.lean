import TwoAxisHelicoid.AlmostFlatSubsectorFermiChartAssembly
import TwoAxisHelicoid.AlmostFlatSubsectorChartLemma
import TwoAxisHelicoid.IntrinsicBallContainment
import TwoAxisHelicoid.IntrinsicSurfaceMetric

/-!
# CM I Lemma II.1.1 on the Fermi sector of a curve

`almost_flat_fermi_chart_total_curvature`: the Fermi chart of
`TwoAxisHelicoid.AlmostFlatSubsectorFermiChartAssembly` satisfies every hypothesis of
`almost_flat_chart_total_curvature` (CM I Lemma II.1.1 read through a strip chart).
For a stable smooth isometric minimal immersion and a unit-speed curve
`γ = proj ∘ ν` with `k_g ≥ 0`, `Length γ = L ≤ 3π m r₁` and `∫_γ k_g ≤ K₀ m`,
whose intrinsic `(R + r₁)`-balls about `γ(s)` are compact, CM's (II.1.2) and
(II.1.3) hold for the sector swept out by the normal geodesics of `γ`.
The base length and turning of the strip are computed from `J(0, s) = 1` and
`∂_tJ(0, s) = k_g(s)`; the compact `r₁`-balls about the sector points come from
`dist(γ(s), Φ(t + s i)) ≤ t`. No injectivity of the exponential map, `γ∂` or
disk topology is used.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Bundle Manifold Complex Filter Metric
open scoped Manifold ContDiff Topology ENNReal NNReal TwoAxisHelicoid.PlateauOperators
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)]

omit [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)] in
/-- The base length of the Fermi strip is the length `L` of the curve. -/
theorem almost_flat_fermi_chart_base_length {g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M}
    {Y : M → Fin 3 → ℝ} {ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) M} {L R : ℝ} {W : Set ℂ} {J : ℂ → ℝ}
    (data : AlmostFlatFermiChartData g Y ν L R W J) (hL : 0 ≤ L) :
    almostFlatLevelLength J 0 L 0 = L := by
  unfold almostFlatLevelLength
  rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) (fun s hs =>
    (data.initial s (by rwa [uIcc_of_le hL] at hs)).1)]
  simp

omit [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)] in
/-- The base turning of the Fermi strip is the total geodesic curvature of the curve. -/
theorem almost_flat_fermi_chart_base_turning {g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M}
    {Y : M → Fin 3 → ℝ} {ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) M} {L R : ℝ} {W : Set ℂ} {J : ℂ → ℝ}
    (data : AlmostFlatFermiChartData g Y ν L R W J) (hL : 0 ≤ L) :
    almostFlatLevelCurvature J 0 L 0 = ∫ s in (0:ℝ)..L, almostFlatGeodesicCurvature Y ν s := by
  unfold almostFlatLevelCurvature
  exact intervalIntegral.integral_congr (fun s hs =>
    (data.initial s (by rwa [uIcc_of_le hL] at hs)).2)

omit [SigmaCompactSpace M] [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)] in
/-- Compact intrinsic balls of radius `R + r` about the curve give compact
intrinsic `r`-balls about all points of the Fermi strip. -/
theorem almost_flat_fermi_chart_strip_compact [PreconnectedSpace M]
    {g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M}
    {Y : M → Fin 3 → ℝ} {ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) M} {L R : ℝ} {W : Set ℂ} {J : ℂ → ℝ}
    (data : AlmostFlatFermiChartData g Y ν L R W J) {r : ℝ} (hr : 0 ≤ r)
    (compact : ∀ s ∈ Icc 0 L,
      IsCompact {x | riemannianEDistOf g (ν s).proj x ≤ ENNReal.ofReal (R + r)})
    {z : ℂ} (hz : z ∈ almostFlatClosedStrip L R) :
    IsCompact {x | riemannianEDistOf g (almostFlatFermiMap g ν z) x ≤ ENNReal.ofReal r} := by
  have sub := intrinsic_surface_ball_subset_of_radius_sum g (ν z.im).proj
    (almostFlatFermiMap g ν z) hz.1 hr (data.distance z (data.closed hz) hz.1)
    (show z.re + r ≤ R + r by linarith [hz.2.1])
  exact (compact z.im ⟨hz.2.2.1, hz.2.2.2⟩).of_isClosed_subset
    (intrinsic_surface_closed_ball_isClosed g _ hr) sub

/-- **CM I Lemma II.1.1 on the Fermi sector of a curve.** -/
theorem almost_flat_fermi_chart_total_curvature [PreconnectedSpace M]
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
    (stable : ∀ f : M → ℝ, ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f →
      0 ≤ intrinsicJacobiEnergy g (fun x => -2 * surfaceGaussianCurvature g x) f)
    {ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) M} (curve : AlmostFlatNormalCurve g ν)
    {L R r₁ m K₀ : ℝ} (hL : 0 < L) (hR : 0 ≤ R) (hr : 0 < r₁) (hm : 0 ≤ m) (hK : 0 ≤ K₀)
    (convex : ∀ s ∈ Icc 0 L, 0 ≤ almostFlatGeodesicCurvature Y ν s)
    (length : L ≤ 3 * Real.pi * m * r₁)
    (turning : ∫ s in (0:ℝ)..L, almostFlatGeodesicCurvature Y ν s ≤ K₀ * m)
    (compact : ∀ s ∈ Icc 0 L,
      IsCompact {x | riemannianEDistOf g (ν s).proj x ≤ ENNReal.ofReal (R + r₁)}) :
    ∃ (W : Set ℂ) (J : ℂ → ℝ), AlmostFlatFermiChartData g Y ν L R W J ∧
      (∀ Ω : ℝ, 4 ≤ Ω → Ω * r₁ ≤ R / (3 * Ω) →
        almostFlatTotalCurvature J (Ω * r₁) (R / (3 * Ω)) 0 L ≤
          almostFlatSideConstant almostFlatStableBound * (R / r₁) +
            almostFlatLogConstant almostFlatStableBound K₀ * (m + R / r₁) / Real.log Ω) ∧
      ∀ t ∈ Icc (2 * r₁) (R / 3),
        t * almostFlatLevelCurvature J 0 L 0 ≤ almostFlatLevelLength J 0 L t ∧
        almostFlatLevelLength J 0 L t ≤
          almostFlatLengthConstant almostFlatStableBound K₀ * (m + R / r₁) * t := by
  obtain ⟨W, J, data⟩ := almost_flat_fermi_chart_data g smooth isometric nonpositive curve hR hr
    convex compact
  refine ⟨W, J, data, almost_flat_chart_total_curvature g smooth isometric regular minimal
    nonpositive stable data.openW data.diffeo data.smoothJ data.positiveJ data.metric hL hr hm hK
    data.closed ?_ ?_ ?_ ?_⟩
  · intro s hs
    rw [(data.initial s hs).2]
    exact convex s hs
  · rw [almost_flat_fermi_chart_base_length data hL.le]
    exact length
  · rw [almost_flat_fermi_chart_base_turning data hL.le]
    exact turning
  · intro z hz
    exact almost_flat_fermi_chart_strip_compact data hr.le compact
      (almostFlatStrip_subset_closedStrip L R hz)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.almost_flat_fermi_chart_base_length
#print axioms TwoAxisHelicoid.almost_flat_fermi_chart_base_turning
#print axioms TwoAxisHelicoid.almost_flat_fermi_chart_strip_compact
#print axioms TwoAxisHelicoid.almost_flat_fermi_chart_total_curvature
