import TwoAxisHelicoid.AlmostFlatSubsectorUnconditional

/-!
# CM I §II.1: Outward-Ray Generalization of Corollary II.1.23 (`CM1FermiOutwardCore`)

Generalizes `almost_flat_fermi_chart_data` and `almost_flat_unconditional_subsector_graph`
by replacing the symmetric `(R + r₁ / 2)`-ball compactness assumption along `γ` with the
exact two outward-ray conditions actually used in the proof:

1. `inD`: existence of outward normal geodesics `exp_{γ(s)}(t ν(s))` on `[0, R] × [0, L]`
   (`polarParameterCLM (t, s) ∈ almostFlatFermiChartDomain g ν`);
2. `smallBall`: compactness of the small `r₁ / 2`-intrinsic ball around every point
   `almostFlatFermiMap g ν z` of the outward Fermi strip `almostFlatStrip L R`.

This lets CM I Corollary II.3.1 apply Corollary II.1.23 directly to an incomplete barrier
disk `M = barrierRegularLocus Q = ball 0 1`, where inward paths from `γ₁` can reach `Near`
at cost `≪ R` even though all outward normal rays stay strictly inside the crosscut region
`Σ(i₁, i₂)` on `[0, R]`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Set Function Bundle Manifold Complex Filter Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal TwoAxisHelicoid.PlateauOperators Interval
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

section OutwardFermiCore

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
  [T2Space M] [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)]

/-- Fermi chart data along `ν` assuming only outward ray existence `inD` on `[0, R] × [0, L]`
(no symmetric `(R + δ)`-ball compactness required). -/
theorem cm1_fermi_chart_data_of_inD
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w) =
          g.inner p v w)
    (nonpositive : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v ≤ 0)
    {ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) M} (curve : AlmostFlatNormalCurve g ν) {L R : ℝ}
    (hR : 0 ≤ R)
    (convex : ∀ s ∈ Icc 0 L, 0 ≤ almostFlatGeodesicCurvature Y ν s)
    (inD : ∀ t ∈ Icc 0 R, ∀ s ∈ Icc 0 L,
      polarParameterCLM (t, s) ∈ almostFlatFermiChartDomain g ν) :
    ∃ (W : Set ℂ) (J : ℂ → ℝ), AlmostFlatFermiChartData g Y ν L R W J := by
  have openU := almost_flat_fermi_chart_regular_open g curve.smooth
  have lowerG (z : ℂ) (hz : z ∈ almostFlatClosedStrip L R) :
      1 ≤ almostFlatFermiChartLateralSquare g ν z := by
    rw [← almost_flat_fermi_chart_parameter_eq z]
    exact almost_flat_fermi_chart_ray_lower g smooth isometric nonpositive curve
      (inD R ⟨hR, le_rfl⟩ z.im ⟨hz.2.2.1, hz.2.2.2⟩) (convex z.im ⟨hz.2.2.1, hz.2.2.2⟩)
      z.re ⟨hz.1, hz.2.1⟩
  have stripU : almostFlatClosedStrip L R ⊆ almostFlatFermiChartRegular g ν := by
    intro z hz
    refine ⟨?_, show (0 : ℝ) < _ from lt_of_lt_of_le zero_lt_one (lowerG z hz)⟩
    rw [← almost_flat_fermi_chart_parameter_eq z]
    exact inD z.re ⟨hz.1, hz.2.1⟩ z.im ⟨hz.2.2.1, hz.2.2.2⟩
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
    exact Real.sq_sqrt (show (0 : ℝ) < _ from (WU hz).2).le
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

/-- Fermi surface data from outward ray existence `inD`. -/
theorem cm1_fermi_chart_surface_of_inD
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
    {ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) M} (curve : AlmostFlatNormalCurve g ν) {L R : ℝ}
    (hR : 0 ≤ R)
    (convex : ∀ s ∈ Icc 0 L, 0 ≤ almostFlatGeodesicCurvature Y ν s)
    (inD : ∀ t ∈ Icc 0 R, ∀ s ∈ Icc 0 L,
      polarParameterCLM (t, s) ∈ almostFlatFermiChartDomain g ν) :
    ∃ (W : Set ℂ) (J : ℂ → ℝ), AlmostFlatFermiChartData g Y ν L R W J ∧
      AlmostFlatFermiSurface (Y ∘ almostFlatFermiMap g ν) J W L R ∧
      (∀ z ∈ W, almostFlatPotential J z =
        -2 * surfaceGaussianCurvature g (almostFlatFermiMap g ν z)) ∧
      (∀ z ∈ W, chartCurvatureScale (Y ∘ almostFlatFermiMap g ν) z =
        surfaceCurvatureScale Y (almostFlatFermiMap g ν z)) ∧
      (∀ z ∈ W, almostFlatPotential J z =
        2 * surfaceCurvatureScale Y (almostFlatFermiMap g ν z) ^ 2) ∧
      (∀ z ∈ W, 0 ≤ almostFlatPotential J z) := by
  obtain ⟨W, J, data⟩ := cm1_fermi_chart_data_of_inD g smooth isometric nonpositive curve hR
    convex inD
  exact ⟨W, J, data, almost_flat_chart_fermi_surface g smooth isometric regular minimal data.openW
    data.diffeo data.smoothJ data.positiveJ data.metric data.closed⟩

variable [SigmaCompactSpace M] [PreconnectedSpace M]

/-- `[Sc]` potential bound on the outward Fermi strip assuming only `smallBall` compactness of
the `r₁ / 2`-ball about each strip point. -/
theorem cm1_unconditional_fermi_potential_of_smallBall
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
    {ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) M} {L R r₁ : ℝ} {W : Set ℂ} {J : ℂ → ℝ}
    (data : AlmostFlatFermiChartData g Y ν L R W J) (hr : 0 < r₁)
    (smallBall : ∀ z ∈ almostFlatStrip L R,
      IsCompact {x | riemannianEDistOf g (almostFlatFermiMap g ν z) x ≤ ENNReal.ofReal (r₁ / 2)}) :
    ∀ z ∈ almostFlatStrip L R,
      0 ≤ almostFlatPotential J z ∧
        almostFlatPotential J z ≤ almostFlatUnconditionalStableBound / r₁ ^ 2 := by
  obtain ⟨-, -, -, scale, nonneg⟩ := almost_flat_chart_fermi_surface g smooth isometric regular
    minimal data.openW data.diffeo data.smoothJ data.positiveJ data.metric data.closed
  have stripW : almostFlatStrip L R ⊆ W := (almostFlatStrip_subset_closedStrip L R).trans data.closed
  intro z hz
  refine ⟨nonneg z (stripW hz), ?_⟩
  have hball : IsCompact {x | riemannianEDistOf g (almostFlatFermiMap g ν z) x ≤
      ENNReal.ofReal (2 * (r₁ / 4))} := by
    rw [show 2 * (r₁ / 4) = r₁ / 2 by ring]
    exact smallBall z hz
  have hsc := stable_immersed_universal_curvature_estimate g smooth isometric regular minimal
    nonpositive stable (almostFlatFermiMap g ν z) (r₁ / 4) (by positivity) hball
  have hκ0 := surfaceCurvatureScale_nonnegative Y (almostFlatFermiMap g ν z)
  have hκ : surfaceCurvatureScale Y (almostFlatFermiMap g ν z) ≤
      4 * universalStableCurvatureConstant / r₁ := by
    rw [le_div_iff₀ hr]
    linarith only [hsc]
  have hsq : surfaceCurvatureScale Y (almostFlatFermiMap g ν z) ^ 2 ≤
      (4 * universalStableCurvatureConstant / r₁) ^ 2 :=
    pow_le_pow_left₀ hκ0 hκ 2
  have heq : almostFlatUnconditionalStableBound / r₁ ^ 2 =
      2 * (4 * universalStableCurvatureConstant / r₁) ^ 2 := by
    unfold almostFlatUnconditionalStableBound
    field_simp [hr.ne']
    ring
  rw [scale z (stripW hz), heq]
  linarith only [hsq]

/-- Core-parametrized CM I Corollary II.1.23 assuming only outward ray existence `inD` and
small `r₁ / 2`-ball compactness `smallBall` on the outward Fermi strip. -/
theorem cm1_corII123_of_outward_rays_core {ω₀ ε : ℝ} {m₁ : ℕ} {Ω₁ : ℝ}
    (core : AlmostFlatSectorStatement ω₀ (ε / 2) 2 1 (32 * Real.pi) (64 * Real.pi)
      almostFlatUnconditionalStableBound m₁ Ω₁)
    (hω : 8 < ω₀) (hm : 0 < m₁) (hΩ : 0 < Ω₁)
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
    {r₁ : ℝ} (hr : 0 < r₁)
    (curvature : ∀ s ∈ Icc 0 (32 * Real.pi * (m₁ : ℝ) * r₁),
      1 / (2 * r₁) ≤ almostFlatGeodesicCurvature Y ν s ∧
        almostFlatGeodesicCurvature Y ν s ≤ 2 / r₁)
    (ball : ∀ s ∈ Icc 0 (32 * Real.pi * (m₁ : ℝ) * r₁),
      ‖coordinateToEuclidean (Y (ν s).proj)‖ ≤ 2 * r₁)
    (inD : ∀ t ∈ Icc 0 (Ω₁ ^ 2 * ω₀ * r₁), ∀ s ∈ Icc 0 (32 * Real.pi * (m₁ : ℝ) * r₁),
      polarParameterCLM (t, s) ∈ almostFlatFermiChartDomain g ν)
    (smallBall : ∀ z ∈ almostFlatStrip (32 * Real.pi * (m₁ : ℝ) * r₁) (Ω₁ ^ 2 * ω₀ * r₁),
      IsCompact {x | riemannianEDistOf g (almostFlatFermiMap g ν z) x ≤ ENNReal.ofReal (r₁ / 2)}) :
    ∃ (T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (Ψ : ℂ → M) (u : ℂ → ℝ) (α : ℝ),
      AlmostFlatMultigraph Y (surfaceCurvatureScale Y) T Ψ u
        (Ω₁ * r₁ / 2) (2 * ω₀ * Ω₁ * r₁) α 2 (ε / 2) ∧
      (∀ w ∈ almostFlatLogRegion (Ω₁ * r₁ / 2) (2 * ω₀ * Ω₁ * r₁) α 2,
        ∃ z ∈ almostFlatStrip (32 * Real.pi * (m₁ : ℝ) * r₁) (Ω₁ ^ 2 * ω₀ * r₁),
          Ψ w = almostFlatFermiMap g ν z) ∧
      ∃ w ∈ almostFlatLogRegion (Ω₁ * r₁ / 2) (2 * ω₀ * Ω₁ * r₁) α 2,
        ∃ s ∈ Icc 0 (32 * Real.pi * (m₁ : ℝ) * r₁),
          riemannianEDistOf g (ν s).proj (Ψ w) < ENNReal.ofReal (2 * Ω₁ * r₁) := by
  set L : ℝ := 32 * Real.pi * (m₁ : ℝ) * r₁ with hLdef
  set R : ℝ := Ω₁ ^ 2 * ω₀ * r₁ with hRdef
  have hωpos : 0 < ω₀ := by linarith only [hω]
  have hmReal : (0 : ℝ) < (m₁ : ℝ) := by exact_mod_cast hm
  have hpi := Real.pi_pos
  have hLpos : 0 < L := by rw [hLdef]; positivity
  have hRpos : 0 < R := by rw [hRdef]; positivity
  have hconvex : ∀ s ∈ Icc 0 L, 0 ≤ almostFlatGeodesicCurvature Y ν s := fun s hs =>
    (by positivity : (0 : ℝ) ≤ 1 / (2 * r₁)).trans (curvature s hs).1
  obtain ⟨W, J, data, fermi, -, scaleEq, -, -⟩ :=
    cm1_fermi_chart_surface_of_inD g smooth isometric regular minimal nonpositive curve
      hRpos.le hconvex inD
  have stripW : almostFlatStrip L R ⊆ W := (almostFlatStrip_subset_closedStrip L R).trans data.closed
  have hlenEq : almostFlatLevelLength J 0 L 0 = 32 * Real.pi * (m₁ : ℝ) * r₁ :=
    (almost_flat_fermi_chart_base_length data hLpos.le).trans hLdef
  have hkg : ∀ s ∈ Icc 0 L,
      J (polarParameterCLM (0, s)) ≤ 2 * r₁ * radialPartial J (polarParameterCLM (0, s)) := by
    intro s hs
    rw [(data.initial s hs).1, (data.initial s hs).2]
    exact ((div_le_iff₀ (by positivity : (0 : ℝ) < 2 * r₁)).mp (curvature s hs).1).trans_eq
      (mul_comm _ _)
  have hturning : almostFlatLevelCurvature J 0 L 0 ≤ 64 * Real.pi * (m₁ : ℝ) := by
    have hInt : IntervalIntegrable (fun s => radialPartial J (polarParameterCLM (0, s))) volume 0 L :=
      (almost_flat_slice_continuous (radialPartial_smooth data.smoothJ).continuous 0).intervalIntegrable 0 L
    have hle : almostFlatLevelCurvature J 0 L 0 ≤ ∫ _ in (0 : ℝ)..L, (2 / r₁) := by
      unfold almostFlatLevelCurvature
      apply intervalIntegral.integral_mono_on hLpos.le hInt intervalIntegrable_const
      intro s hs
      rw [(data.initial s hs).2]
      exact (curvature s hs).2
    have heval : (∫ _ in (0 : ℝ)..L, (2 / r₁)) = 64 * Real.pi * (m₁ : ℝ) := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, hLdef]
      field_simp [hr.ne']
      ring
    exact hle.trans_eq heval
  have hbase : ∀ s ∈ Icc 0 L,
      ‖coordinateToEuclidean ((Y ∘ almostFlatFermiMap g ν) (polarParameterCLM (0, s)))‖ ≤ 2 * r₁ := by
    intro s hs
    simp only [Function.comp_apply, data.base s]
    exact ball s hs
  have hpot := cm1_unconditional_fermi_potential_of_smallBall g smooth isometric regular minimal
    nonpositive stable data hr smallBall
  have stableU : ∀ f : M → ℝ, ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f →
      tsupport f ⊆ univ →
      0 ≤ intrinsicJacobiEnergy g (fun x => -2 * 1 * surfaceGaussianCurvature g x) f := by
    intro f hf hc _
    have e : (fun x => -2 * 1 * surfaceGaussianCurvature g x) =
        fun x => -2 * surfaceGaussianCurvature g x := by
      funext x
      ring
    rw [e]
    exact stable f hf hc
  have hstab := almost_flat_chart_stability g stableU data.openW data.diffeo data.smoothJ
    data.positiveJ data.metric (isOpen_almostFlatStrip L R) stripW (subset_univ _)
  obtain ⟨T, Ψc, u, α, graph, located⟩ :=
    core (Y ∘ almostFlatFermiMap g ν) J W r₁ L hr hLpos fermi hlenEq hkg hturning hbase hpot hstab
  have continuousΦ : ContinuousOn (almostFlatFermiMap g ν) W := fun z hz =>
    (data.diffeo ⟨z, hz⟩).contMDiffAt.continuousAt.continuousWithinAt
  have mapsΦ : MapsTo Ψc (almostFlatLogRegion (Ω₁ * r₁ / 2) (2 * ω₀ * Ω₁ * r₁) α 2) W :=
    fun w hw => stripW (located w hw).1
  have graphM := graph.comp continuousΦ mapsΦ (fun _ _ => rfl) (fun z hz => (scaleEq z hz).symm)
  have hΩr : 0 < Ω₁ * r₁ := mul_pos hΩ hr
  let w₀ : ℂ := ⟨Real.log (3 * (Ω₁ * r₁) / 4), α + Real.pi⟩
  have hw₀ : w₀ ∈ almostFlatLogRegion (Ω₁ * r₁ / 2) (2 * ω₀ * Ω₁ * r₁) α 2 := by
    refine ⟨Real.log_lt_log (by positivity) (by linarith only [hΩr]),
      Real.log_lt_log (by positivity) (by nlinarith only [hω, hΩr]),
      by simp only [w₀]; linarith only [hpi],
      by simp only [w₀]; push_cast; linarith only [hpi]⟩
  obtain ⟨hinside, hre⟩ := located w₀ hw₀
  have hexp : Real.exp w₀.re = 3 * (Ω₁ * r₁) / 4 := Real.exp_log (by positivity)
  rw [hexp] at hre
  have hdist := data.distance (Ψc w₀) (stripW hinside) hinside.1.le
  refine ⟨T, almostFlatFermiMap g ν ∘ Ψc, u, α, graphM,
    fun w hw => ⟨Ψc w, (located w hw).1, rfl⟩,
    w₀, hw₀, (Ψc w₀).im, ⟨hinside.2.2.1.le, hinside.2.2.2.le⟩,
    lt_of_le_of_lt hdist ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_)⟩
  linarith only [hre, hΩr]

end OutwardFermiCore

/-- **Unconditional CM I Corollary II.1.23 with outward-ray hypotheses (`inD` + `smallBall`).** -/
theorem cm1_corII123_of_outward_rays.{u} {ω₀ ε : ℝ} (hω : 8 < ω₀) (hε : 0 < ε) :
    ∃ m₁ : ℕ, ∃ Ω₁ : ℝ, 0 < m₁ ∧ 12 < Ω₁ ∧
      ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
        [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
        [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)]
        (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ},
        ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y →
        (∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
          inner ℝ (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v)
            (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w) =
              g.inner p v w) →
        (∀ q, RegularImmersionChart Y (chartAt ℂ q)) →
        (∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0) →
        (∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
          g.inner x (riemannOp (LeviCivita g) x v Z Z) v ≤ 0) →
        (∀ f : M → ℝ, ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f →
          0 ≤ intrinsicJacobiEnergy g (fun x => -2 * surfaceGaussianCurvature g x) f) →
        ∀ {ν : ℝ → TangentBundle 𝓘(ℝ,ℂ) M}, AlmostFlatNormalCurve g ν →
        ∀ {r₁ : ℝ}, 0 < r₁ →
        (∀ s ∈ Icc 0 (32 * Real.pi * (m₁ : ℝ) * r₁),
          1 / (2 * r₁) ≤ almostFlatGeodesicCurvature Y ν s ∧
            almostFlatGeodesicCurvature Y ν s ≤ 2 / r₁) →
        (∀ s ∈ Icc 0 (32 * Real.pi * (m₁ : ℝ) * r₁),
          ‖coordinateToEuclidean (Y (ν s).proj)‖ ≤ 2 * r₁) →
        (∀ t ∈ Icc 0 (Ω₁ ^ 2 * ω₀ * r₁), ∀ s ∈ Icc 0 (32 * Real.pi * (m₁ : ℝ) * r₁),
          polarParameterCLM (t, s) ∈ almostFlatFermiChartDomain g ν) →
        (∀ z ∈ almostFlatStrip (32 * Real.pi * (m₁ : ℝ) * r₁) (Ω₁ ^ 2 * ω₀ * r₁),
          IsCompact {x | riemannianEDistOf g (almostFlatFermiMap g ν z) x ≤ ENNReal.ofReal (r₁ / 2)}) →
        ∃ (T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (Ψ : ℂ → M) (u : ℂ → ℝ) (α : ℝ),
          AlmostFlatMultigraph Y (surfaceCurvatureScale Y) T Ψ u
            (Ω₁ * r₁ / 2) (2 * ω₀ * Ω₁ * r₁) α 2 (ε / 2) ∧
          (∀ w ∈ almostFlatLogRegion (Ω₁ * r₁ / 2) (2 * ω₀ * Ω₁ * r₁) α 2,
            ∃ z ∈ almostFlatStrip (32 * Real.pi * (m₁ : ℝ) * r₁) (Ω₁ ^ 2 * ω₀ * r₁),
              Ψ w = almostFlatFermiMap g ν z) ∧
          ∃ w ∈ almostFlatLogRegion (Ω₁ * r₁ / 2) (2 * ω₀ * Ω₁ * r₁) α 2,
            ∃ s ∈ Icc 0 (32 * Real.pi * (m₁ : ℝ) * r₁),
              riemannianEDistOf g (ν s).proj (Ψ w) < ENNReal.ofReal (2 * Ω₁ * r₁) := by
  obtain ⟨m₁, Ω₁, hm, hΩ12, core⟩ := almost_flat_sector_statement_exists (ω₀ := ω₀) (ε := ε / 2)
    hω (half_pos hε) 2 (c := 1) (Λ := 32 * Real.pi) (K₀ := 64 * Real.pi)
    (Cs := almostFlatUnconditionalStableBound) (by norm_num) (by positivity)
  refine ⟨m₁, Ω₁, hm, hΩ12, ?_⟩
  intro M _ _ _ _ _ _ _ g Y smooth isometric regular minimal nonpositive stable ν curve r₁ hr
    curvature ball inD smallBall
  exact cm1_corII123_of_outward_rays_core core hω hm (by linarith only [hΩ12]) g
    smooth isometric regular minimal nonpositive stable curve hr curvature ball inD smallBall

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_fermi_chart_data_of_inD
#print axioms TwoAxisHelicoid.cm1_fermi_chart_surface_of_inD
#print axioms TwoAxisHelicoid.cm1_corII123_of_outward_rays
