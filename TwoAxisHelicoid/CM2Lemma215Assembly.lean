import TwoAxisHelicoid.CM2Lemma215AssemblyCore
import TwoAxisHelicoid.CM2Lemma215Bumps

/-!
# CM II Lemma 2.15, Lemma 3.1, and Corollary 3.5: final assembly

Instantiates the core assembly (`CM2Lemma215AssemblyCore`) with the small intrinsic bump family
(`cm2_intrinsic_bump_family` from `CM2Lemma215Bumps`), yielding unconditional versions of:

* `cm2_lemma_2_15_of_conformal_disk`: CM II Lemma 2.15 (`HalfStableDecomposition`) with explicit
  universal constant `cm2UniversalDecompositionConst`, parameterized cleanly over the local
  `IsNormalIntrinsicBall g x (4 * cm2BumpScale)` hypothesis for `x ∈ B_r(p)`.
* `cm2_lemma_2_15_of_disk_surface`: eliminates the conformal disk hypothesis via
  `minimal_surface_conformal_disk_cover` (`ConformalDiskCover.lean`).
* `cm2_lemma_3_1_area_bound`: CM II Lemma 3.1 (3.2) via `half_stable_decomposition_area_bound`.
* `cm2_corollary_3_5_doubling`: CM II Corollary 3.5 (3.6) via `half_stable_decomposition_doubling`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
section CM2Lemma215Assembly

open Set Function Bundle Manifold Complex Filter Metric MeasureTheory Topology InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Analysis
open scoped Manifold ContDiff Topology ENNReal TwoAxisHelicoid.PlateauOperators RealInnerProductSpace
open scoped Classical

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

section WithManifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)]

/-- Discharges `CM2SmallBumpFamilyExists` from the local `4 * cm2BumpScale` normal-ball
hypothesis on `B_r(p)`. -/
theorem cm2_smallBumpFamily_of_normalSmall [PreconnectedSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smoothY : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (q : M) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q w⟫ =
        g.inner q v w)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (p : M) {R₀ r R_ext : ℝ} (hr1 : 1 ≤ r) (hrExt : r ≤ R_ext) (hRextR₀ : R_ext + 1 / 2 ≤ R₀)
    (curvatureG : ∀ q, dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y p)) ≤ R₀ →
      -2 * surfaceGaussianCurvature g q ≤ 4)
    (compactP : IsCompact {q | riemannianEDistOf g p q ≤ ENNReal.ofReal (3 * R_ext)})
    (injectiveP : InjOn (framedExpMap g p) (ball (0:ℂ) (3 * R_ext)))
    (normalSmall : ∀ x : M, riemannianEDistOf g p x < ENNReal.ofReal r →
      IsNormalIntrinsicBall g x (4 * cm2BumpScale)) :
    CM2SmallBumpFamilyExists g p r R_ext cm2BumpScale := by
  have hrPos : 0 < r := by linarith
  have nonpositive := minimal_nonpos_curv_sectional g smoothY isometric regular minimal
  have domainP : ∀ z ∈ ball (0:ℂ) (3 * R_ext), normalFrame g p z ∈ expDomain g p :=
    fun z hz => framed_exp_domain_of_compact_distance_ball g p compactP hz
  have normalP : IsNormalIntrinsicBall g p (3 * R_ext) :=
    normal_intrinsic_ball_of_injOn g p compactP nonpositive le_rfl injectiveP
  have hCurvBall : ∀ q, riemannianEDistOf g p q < ENNReal.ofReal (r + 4 * cm2BumpScale) →
      -2 * surfaceGaussianCurvature g q ≤ 4 := by
    intro q hq
    apply curvatureG q
    have hq3 : riemannianEDistOf g p q < ENNReal.ofReal (3 * R_ext) := by
      have hle : r + 4 * cm2BumpScale ≤ 3 * R_ext := by
        have : 4 * cm2BumpScale ≤ 1 := by norm_num [cm2BumpScale]
        linarith
      exact lt_of_lt_of_le hq (ENNReal.ofReal_le_ofReal hle)
    obtain ⟨w, hw3, hwq⟩ := normalP.surjective q hq3
    rw [← hwq]
    have hwn : ‖w‖ < r + 4 * cm2BumpScale := by
      have hpos : 0 < r + 4 * cm2BumpScale := by
        have h0 : 0 < cm2BumpScale := by norm_num [cm2BumpScale]
        linarith
      rw [← hwq, normalP.distance w hw3] at hq
      exact (ENNReal.ofReal_lt_ofReal_iff hpos).mp hq
    have hextr := cm2_exponential_extrinsic_dist_le g smoothY isometric p domainP hw3
    have h4 : 4 * cm2BumpScale ≤ 1 / 2 := by norm_num [cm2BumpScale]
    linarith
  intro U F hFin hFsep hFcov
  exact cm2_intrinsic_bump_family g p hrPos hrExt (by norm_num [cm2BumpScale])
    (le_trans (by norm_num [cm2BumpScale]) hr1)
    (by norm_num [cm2BumpScale]) compactP nonpositive injectiveP hCurvBall normalSmall F hFin
    hFsep hFcov

/-- **CM II Lemma 2.15** (from a conformal disk covering `exp_p(D_r)`): produces an open
`½`-stable set `U` and a `C¹` cutoff `χ` satisfying `HalfStableDecomposition` on `D_r` with the
universal constant `cm2UniversalDecompositionConst`, for the radially extended exponential metric
at any radius `R_ext ≥ r` (`1 ≤ r ≤ R_ext`). -/
theorem cm2_lemma_2_15_of_conformal_disk [PreconnectedSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (embedded : IsEmbedding Y)
    (smoothY : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (q : M) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q w⟫ =
        g.inner q v w)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {N : M → SurfaceEuclideanSpace} (continuousN : Continuous N) (unit : ∀ q, ‖N q‖ = 1)
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (p : M) {R₀ r R_ext : ℝ} (hr1 : 1 ≤ r) (hrExt : r ≤ R_ext) (hRextR₀ : R_ext + 1 / 2 ≤ R₀)
    (proper : IsClosed (range Y ∩ closedBall (Y p) R₀))
    (curvatureG : ∀ q, dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y p)) ≤ R₀ →
      -2 * surfaceGaussianCurvature g q ≤ 4)
    (compactP : IsCompact {q | riemannianEDistOf g p q ≤ ENNReal.ofReal (3 * R_ext)})
    (injectiveP : InjOn (framedExpMap g p) (ball (0:ℂ) (3 * R_ext)))
    (normalSmall : ∀ x : M, riemannianEDistOf g p x < ENNReal.ofReal r →
      IsNormalIntrinsicBall g x (4 * cm2BumpScale))
    {X : ℂ → Fin 3 → ℝ} (D : TopologicalSpace.Opens ℂ)
    (onY : ∀ w ∈ D, X w ∈ range Y)
    (analytic : ∀ w ∈ D, AnalyticAt ℝ X w)
    (conformal : ∀ w ∈ D, ConformalCoordinateDerivatives X w)
    (immersed : ∀ w ∈ D, Injective (fderiv ℝ X w))
    (injX : InjOn X D)
    (coverDisk : ∀ q ∈ framedExpMap g p '' ball (0:ℂ) r, ∃ w ∈ D, X w = Y q) :
    ∃ (U : Set ℂ) (χ : ℂ → ℝ),
      HalfStableDecomposition (radialMetricExtension (hadamardMetricCoefficients g p) R_ext)
        r cm2UniversalDecompositionConst U χ :=
  cm2_lemma_2_15_from_bump_family g embedded smoothY isometric regular minimal continuousN unit
    perpendicular p hr1 hrExt hRextR₀ proper curvatureG compactP injectiveP
    (cm2_smallBumpFamily_of_normalSmall g smoothY isometric regular minimal p hr1 hrExt hRextR₀
      curvatureG compactP injectiveP normalSmall)
    D onY analytic conformal immersed injX coverDisk

/-- **CM II Lemma 2.15 for a conformal minimal disk surface `M ≃ₜ ℂ`** (discharging the conformal
disk cover via `minimal_surface_conformal_disk_cover`). -/
theorem cm2_lemma_2_15_of_disk_surface [PreconnectedSpace M] [IsManifold 𝓘(ℂ,ℂ) ω M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (embedded : IsEmbedding Y)
    (smoothY : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (q : M) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q w⟫ =
        g.inner q v w)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (conformalAtlas : ∀ x : M, ∀ y ∈ (chartAt ℂ x).target,
      ConformalCoordinateDerivatives (Y ∘ (chartAt ℂ x).symm) y)
    (T : M ≃ₜ ℂ)
    {N : M → SurfaceEuclideanSpace} (continuousN : Continuous N) (unit : ∀ q, ‖N q‖ = 1)
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (p : M) {R₀ r R_ext : ℝ} (hr1 : 1 ≤ r) (hrExt : r ≤ R_ext) (hRextR₀ : R_ext + 1 / 2 ≤ R₀)
    (proper : IsClosed (range Y ∩ closedBall (Y p) R₀))
    (curvatureG : ∀ q, dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y p)) ≤ R₀ →
      -2 * surfaceGaussianCurvature g q ≤ 4)
    (compactP : IsCompact {q | riemannianEDistOf g p q ≤ ENNReal.ofReal (3 * R_ext)})
    (injectiveP : InjOn (framedExpMap g p) (ball (0:ℂ) (3 * R_ext)))
    (normalSmall : ∀ x : M, riemannianEDistOf g p x < ENNReal.ofReal r →
      IsNormalIntrinsicBall g x (4 * cm2BumpScale)) :
    ∃ (U : Set ℂ) (χ : ℂ → ℝ),
      HalfStableDecomposition (radialMetricExtension (hadamardMetricCoefficients g p) R_ext)
        r cm2UniversalDecompositionConst U χ :=
  cm2_lemma_2_15_of_disk_surface_from_bump_family g embedded smoothY isometric regular minimal
    conformalAtlas T continuousN unit perpendicular p hr1 hrExt hRextR₀ proper curvatureG
    compactP injectiveP
    (cm2_smallBumpFamily_of_normalSmall g smoothY isometric regular minimal p hr1 hrExt hRextR₀
      curvatureG compactP injectiveP normalSmall)

/-- **CM II Lemma 3.1, (3.2)**: polynomial area bound on the exponential disk `D_R` (`R ≥ 1`). -/
theorem cm2_lemma_3_1_area_bound [PreconnectedSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (embedded : IsEmbedding Y)
    (smoothY : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (q : M) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q w⟫ =
        g.inner q v w)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {N : M → SurfaceEuclideanSpace} (continuousN : Continuous N) (unit : ∀ q, ‖N q‖ = 1)
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (p : M) {R₀ R : ℝ} (hR1 : 1 ≤ R) (hRR₀ : R + 1 / 2 ≤ R₀)
    (proper : IsClosed (range Y ∩ closedBall (Y p) R₀))
    (curvatureG : ∀ q, dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y p)) ≤ R₀ →
      -2 * surfaceGaussianCurvature g q ≤ 4)
    (compactP : IsCompact {q | riemannianEDistOf g p q ≤ ENNReal.ofReal (3 * R)})
    (injectiveP : InjOn (framedExpMap g p) (ball (0:ℂ) (3 * R)))
    (normalSmall : ∀ x : M, riemannianEDistOf g p x < ENNReal.ofReal R →
      IsNormalIntrinsicBall g x (4 * cm2BumpScale))
    {X : ℂ → Fin 3 → ℝ} (D : TopologicalSpace.Opens ℂ)
    (onY : ∀ w ∈ D, X w ∈ range Y)
    (analytic : ∀ w ∈ D, AnalyticAt ℝ X w)
    (conformal : ∀ w ∈ D, ConformalCoordinateDerivatives X w)
    (immersed : ∀ w ∈ D, Injective (fderiv ℝ X w))
    (injX : InjOn X D)
    (coverDisk : ∀ q ∈ framedExpMap g p '' ball (0:ℂ) R, ∃ w ∈ D, X w = Y q) :
    2 * ((∫ z in ball (0:ℂ) R, metricCartesianAreaDensity (hadamardMetricCoefficients g p) z) -
        Real.pi * R ^ 2) ≤
      6 * Real.pi * R ^ 2 + 20 * cm2UniversalDecompositionConst * R ^ 5 :=
  cm2_lemma_3_1_area_bound_from_bump_family g embedded smoothY isometric regular minimal
    continuousN unit perpendicular p hR1 hRR₀ proper curvatureG compactP injectiveP
    (cm2_smallBumpFamily_of_normalSmall g smoothY isometric regular minimal p hR1 le_rfl hRR₀
      curvatureG compactP injectiveP normalSmall)
    D onY analytic conformal immersed injX coverDisk

end WithManifold

/-- **CM II Corollary 3.5, (3.6)**: given `R₀ ≥ 1` and `q : ℕ`, there is `R₂ ≥ R₀` (depending
only on `R₀` and `q`) such that every embedded minimal surface with `|A|² ≤ 4` properly embedded
in `B̄_{R₂ + 1/2}(Y p)` (with compact normal `3R₂`-ball, local `4 * cm2BumpScale` normal balls on
`B_{R₂}(p)`, and a conformal disk covering `exp_p(D_{R₂})`) admits a doubling scale
`R ∈ [R₀, R₂ / (2 · 4^q)]` with
`P(3R) + (4^q)⁻¹⁰ P(2 · 4^q R) ≤ 20 · 4¹⁰ R⁻² Area(D_R)`. -/
theorem cm2_corollary_3_5_doubling {R₀ : ℝ} (hR₀ : 1 ≤ R₀) (q : ℕ) :
    ∃ R₂ : ℝ, R₀ ≤ R₂ ∧
      ∀ (M : Type*) [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
        [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)] [PreconnectedSpace M]
        (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (Y : M → Fin 3 → ℝ)
        (N : M → SurfaceEuclideanSpace) (p : M),
        IsEmbedding Y →
        ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y →
        (∀ (x : M) (v w : TangentSpace 𝓘(ℝ,ℂ) x),
          ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) x v,
            mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) x w⟫ =
            g.inner x v w) →
        (∀ x, RegularImmersionChart Y (chartAt ℂ x)) →
        (∀ x, coordinateMeanCurvature (Y ∘ (chartAt ℂ x).symm) ((chartAt ℂ x) x) = 0) →
        Continuous N → (∀ x, ‖N x‖ = 1) →
        (∀ x v, ⟪coordinateToEuclidean
          (fderiv ℝ (Y ∘ (chartAt ℂ x).symm) ((chartAt ℂ x) x) v), N x⟫ = 0) →
        IsClosed (range Y ∩ closedBall (Y p) (R₂ + 1 / 2)) →
        (∀ x, dist (coordinateToEuclidean (Y x)) (coordinateToEuclidean (Y p)) ≤ R₂ + 1 / 2 →
          -2 * surfaceGaussianCurvature g x ≤ 4) →
        IsCompact {x | riemannianEDistOf g p x ≤ ENNReal.ofReal (3 * R₂)} →
        InjOn (framedExpMap g p) (ball (0:ℂ) (3 * R₂)) →
        (∀ x : M, riemannianEDistOf g p x < ENNReal.ofReal R₂ →
          IsNormalIntrinsicBall g x (4 * cm2BumpScale)) →
        (∃ (X : ℂ → Fin 3 → ℝ) (D : TopologicalSpace.Opens ℂ),
          (∀ w ∈ D, X w ∈ range Y) ∧ (∀ w ∈ D, AnalyticAt ℝ X w) ∧
          (∀ w ∈ D, ConformalCoordinateDerivatives X w) ∧
          (∀ w ∈ D, Injective (fderiv ℝ X w)) ∧ InjOn X D ∧
          ∀ x ∈ framedExpMap g p '' ball (0:ℂ) R₂, ∃ w ∈ D, X w = Y x) →
        ∃ R ∈ Icc R₀ (R₂ / (2 * 4 ^ q)),
          exponentialDiskPotential g p (3 * R) +
            ((4 : ℝ) ^ q)⁻¹ ^ 10 * exponentialDiskPotential g p (2 * 4 ^ q * R) ≤
          20 * 4 ^ 10 / R ^ 2 *
            ∫ z in ball (0:ℂ) R, metricCartesianAreaDensity (hadamardMetricCoefficients g p) z := by
  obtain ⟨R₂, hR₂, hmain⟩ := cm2_corollary_3_5_doubling_from_bump_family hR₀ q
  refine ⟨R₂, hR₂, ?_⟩
  intro M _ _ _ _ _ _ _ g Y N p embedded smoothY isometric regular minimal continuousN unit
    perpendicular proper curvatureG compactP injectiveP normalSmall hDisk
  exact hmain M g Y N p embedded smoothY isometric regular minimal continuousN unit perpendicular
    proper curvatureG compactP injectiveP
    (fun r hr => cm2_smallBumpFamily_of_normalSmall g smoothY isometric regular minimal p
      (hR₀.trans hr.1) hr.2 le_rfl curvatureG compactP injectiveP
      (fun x hx => normalSmall x (lt_of_lt_of_le hx (ENNReal.ofReal_le_ofReal hr.2))))
    hDisk

end CM2Lemma215Assembly
end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm2_smallBumpFamily_of_normalSmall
#print axioms TwoAxisHelicoid.cm2_lemma_2_15_of_conformal_disk
#print axioms TwoAxisHelicoid.cm2_lemma_2_15_of_disk_surface
#print axioms TwoAxisHelicoid.cm2_lemma_3_1_area_bound
#print axioms TwoAxisHelicoid.cm2_corollary_3_5_doubling
