import TwoAxisHelicoid.CM2Lemma215Sheets
import TwoAxisHelicoid.HalfStableSurfaceTransfer
import TwoAxisHelicoid.EmbeddedSurfaceParameterDiffeomorph
import TwoAxisHelicoid.MinimalNonpositiveCurvature
import TwoAxisHelicoid.ConformalChartIntrinsicStability

/-!
# CM II Lemma 2.15, Part 2A: transferring conformal-disk `½`-stability to exponential coordinates

This module bridges the conformal-disk first-hit theorems (`CM2Lemma215Sheets`, `FirstHitDisk`)
with the exponential-coordinate `½`-stability interface (`HalfStableSurfaceTransfer`,
`HalfStableCutoffAssembly`):

* `cm2_conformal_disk_partialDiffeomorph`: lifts an injective smooth regular immersion
  `X : D → range Y` of an embedded minimal surface `(M, g, Y)` into a `PartialDiffeomorph`
  `Φ : ℂ → M` with `Φ.source = D`, `Y ∘ Φ = X` on `D`, and `Φ` isometric from
  `(D, coordinateToEuclidean ∘ X)` to `(M, g)`.
* `cm2_conformal_disk_curvature_density`: identifies
  `jacobiPotentialDensity X z = (-2 * surfaceGaussianCurvature g (Φ z)) * normalGraphChartMetric X z`
  on `D`, so the intrinsic curvature bound `|A|² = -2K ≤ 4` yields both
  `surfaceCurvatureScale Y ≤ 2` and `jacobiPotentialDensity X ≤ 4 * normalGraphChartMetric X`.
* `cm2_first_hit_exponential_half_stable`: shows that the exponential preimage
  `U = ball (0:ℂ) r ∩ framedExpMap g p ⁻¹' (Φ '' Ω')` of the first-hit domain `Ω'` is open and
  satisfies the `HalfStableDecomposition.stable` inequality for
  `radialMetricExtension (hadamardMetricCoefficients g p) R_ext` (`0 < r ≤ R_ext`).
* `cm2_complement_free_normal`: shows that every point of `exp_p(D_r \ U)` has a unit normal
  `ν x ∈ {N x, -N x}` whose open normal segment of length `cm2FirstHitRadius` misses `range Y`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
section CM2Lemma215Transfer

open Set Function Bundle Manifold Complex Filter Metric MeasureTheory Topology InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Analysis
open scoped Manifold ContDiff Topology TwoAxisHelicoid.PlateauOperators RealInnerProductSpace

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

private local instance cm2TransferComplexOpensLocallyCompact (D : TopologicalSpace.Opens ℂ) :
    LocallyCompactSpace D :=
  D.isOpen.locallyCompactSpace

private local instance cm2TransferComplexOpensSigmaCompact (D : TopologicalSpace.Opens ℂ) :
    SigmaCompactSpace D := by infer_instance

private theorem cm2Transfer_inner_dot (a b : Fin 3 → ℝ) :
    ⟪coordinateToEuclidean a, coordinateToEuclidean b⟫ = a ⬝ᵥ b := by
  rw [coordinateToEuclidean_apply, coordinateToEuclidean_apply, EuclideanSpace.inner_toLp_toLp,
    star_trivial, dotProduct_comm]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M]

/-! ### Lifting an injective conformal disk to an isometric `PartialDiffeomorph` -/

omit [T2Space M] [SigmaCompactSpace M] in
/-- **Partial diffeomorphism of an injective regular parametrization.** An injective smooth
regular map `X : D → range Y` into an embedded isometric surface `(M, g, Y)` lifts to a
`PartialDiffeomorph` `Φ : ℂ → M` with `Φ.source = D`, `Y ∘ Φ = X` on `D`, and isometric
differential. -/
theorem cm2_conformal_disk_partialDiffeomorph [Nonempty M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (embedded : IsEmbedding Y)
    (smoothY : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (q : M) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q w⟫ =
        g.inner q v w)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    {X : ℂ → Fin 3 → ℝ} (D : TopologicalSpace.Opens ℂ)
    (onY : ∀ z ∈ D, X z ∈ range Y)
    (smoothX : ∀ z ∈ D, ContDiffAt ℝ ∞ X z)
    (immersedX : ∀ z ∈ D, Injective (fderiv ℝ X z))
    (injX : InjOn X D) :
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ M ∞,
      Φ.source = D ∧
      (∀ z ∈ D, Y (Φ z) = X z) ∧
      (∀ z ∈ D, ∀ v w : ℂ,
        g.inner (Φ z) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ z v) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ z w) =
          ⟪fderiv ℝ (coordinateToEuclidean ∘ X) z v,
            fderiv ℝ (coordinateToEuclidean ∘ X) z w⟫) := by
  classical
  let φ : ℂ → M := fun z => Function.invFun Y (X z)
  have hYφ : ∀ z ∈ D, Y (φ z) = X z := fun z hz => Function.invFun_eq (onY z hz)
  have hev : ∀ z ∈ D, (Y ∘ φ) =ᶠ[𝓝 z] X := fun z hz =>
    Filter.eventually_of_mem (D.isOpen.mem_nhds hz) fun w hw => hYφ w hw
  have smoothYφ : ∀ z ∈ D, ContDiffAt ℝ ∞ (Y ∘ φ) z := fun z hz =>
    (smoothX z hz).congr_of_eventuallyEq (hev z hz)
  have immersedYφ : ∀ z ∈ D, Injective (fderiv ℝ (Y ∘ φ) z) := fun z hz => by
    rw [(hev z hz).fderiv_eq]
    exact immersedX z hz
  have injφ : InjOn φ D := by
    intro z₁ hz₁ z₂ hz₂ h
    apply injX hz₁ hz₂
    rw [← hYφ z₁ hz₁, ← hYφ z₂ hz₂, h]
  obtain ⟨Φ, hΦcoe, hΦsrc⟩ :=
    embedded_surface_parameter_partial_chart embedded regular D smoothYφ immersedYφ injφ
  refine ⟨Φ, hΦsrc, fun z hz => by rw [hΦcoe]; exact hYφ z hz, ?_⟩
  intro z hz v w
  have physical : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) ∞ (coordinateToEuclidean ∘ Y) :=
    coordinateToEuclidean.contDiff.contMDiff.comp smoothY
  have hΦmd : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Φ : ℂ → M) z :=
    (Φ.contMDiffOn_toFun.contMDiffAt (hΦsrc ▸ D.isOpen.mem_nhds hz)).mdifferentiableAt (by simp)
  have hchain := mfderiv_comp z (physical.mdifferentiable (by simp) (Φ z)) hΦmd
  rw [mfderiv_eq_fderiv] at hchain
  have hevU : ((coordinateToEuclidean ∘ Y) ∘ (Φ : ℂ → M)) =ᶠ[𝓝 z] (coordinateToEuclidean ∘ X) := by
    filter_upwards [D.isOpen.mem_nhds hz] with u hu
    change coordinateToEuclidean (Y (Φ u)) = coordinateToEuclidean (X u)
    rw [hΦcoe, hYφ u hu]
  rw [hevU.fderiv_eq] at hchain
  have hv : fderiv ℝ (coordinateToEuclidean ∘ X) z v =
      mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) (Φ z)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Φ : ℂ → M) z v) :=
    congrArg (fun L : ℂ →L[ℝ] SurfaceEuclideanSpace => L v) hchain
  have hw : fderiv ℝ (coordinateToEuclidean ∘ X) z w =
      mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) (Φ z)
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Φ : ℂ → M) z w) :=
    congrArg (fun L : ℂ →L[ℝ] SurfaceEuclideanSpace => L w) hchain
  rw [hv, hw]
  exact (isometric (Φ z) _ _).symm

/-! ### Harmonicity, conformality, and curvature density of the conformal disk -/

omit [SigmaCompactSpace M] in
/-- For a conformal analytic regular disk `X : D → range Y` on an embedded isometric minimal
surface `(M, g, Y)` with lifted partial diffeomorph `Φ`, the Euclidean map
`U = coordinateToEuclidean ∘ X` is smooth, harmonic, conformal, regular, and satisfies
`jacobiPotentialDensity X z = (-2 * surfaceGaussianCurvature g (Φ z)) * normalGraphChartMetric X z`. -/
theorem cm2_conformal_disk_curvature_density
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (embedded : IsEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {X : ℂ → Fin 3 → ℝ} (D : TopologicalSpace.Opens ℂ)
    (Φ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ M ∞)
    (hΦsrc : Φ.source = D)
    (onY : ∀ z ∈ D, X z ∈ range Y)
    (analytic : ∀ z ∈ D, AnalyticAt ℝ X z)
    (conformal : ∀ z ∈ D, ConformalCoordinateDerivatives X z)
    (immersed : ∀ z ∈ D, Injective (fderiv ℝ X z))
    (isometricΦ : ∀ z ∈ D, ∀ v w : ℂ,
      g.inner (Φ z) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ z v) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ z w) =
        ⟪fderiv ℝ (coordinateToEuclidean ∘ X) z v,
          fderiv ℝ (coordinateToEuclidean ∘ X) z w⟫) :
    ContDiffOn ℝ ∞ (coordinateToEuclidean ∘ X) D ∧
      (∀ z ∈ D, HarmonicAt (coordinateToEuclidean ∘ X) z) ∧
      (∀ z ∈ D, ⟪fderiv ℝ (coordinateToEuclidean ∘ X) z 1,
          fderiv ℝ (coordinateToEuclidean ∘ X) z I⟫ = 0 ∧
        ‖fderiv ℝ (coordinateToEuclidean ∘ X) z 1‖ =
          ‖fderiv ℝ (coordinateToEuclidean ∘ X) z I‖) ∧
      (∀ z ∈ D, Injective (fderiv ℝ (coordinateToEuclidean ∘ X) z)) ∧
      (∀ z ∈ D, jacobiPotentialDensity X z =
        (-2 * surfaceGaussianCurvature g (Φ z)) * normalGraphChartMetric X z) := by
  let U : ℂ → SurfaceEuclideanSpace := coordinateToEuclidean ∘ X
  have smoothU : ContDiffOn ℝ ∞ U D := fun z hz =>
    (coordinateToEuclidean.contDiff.contDiffAt.comp z (analytic z hz).contDiffAt).contDiffWithinAt
  have fderivU : ∀ z ∈ D, ∀ v, fderiv ℝ U z v = coordinateToEuclidean (fderiv ℝ X z v) := by
    intro z hz v
    have hfd := (coordinateToEuclidean.hasFDerivAt (x := X z)).comp z
      ((analytic z hz).differentiableAt.hasFDerivAt)
    rw [hfd.fderiv]
    rfl
  have regularU : ∀ z ∈ D, Injective (fderiv ℝ U z) := by
    intro z hz a b hab
    apply immersed z hz
    have h1 := congrArg surfaceCartesianEquiv hab
    rw [fderivU z hz a, fderivU z hz b, surfaceCartesian_toEuclidean,
      surfaceCartesian_toEuclidean] at h1
    exact h1
  have harmonicU : ∀ z ∈ D, HarmonicAt U z := by
    intro z hz
    have nearD : ∀ᶠ w in 𝓝 z, w ∈ (D : Set ℂ) := D.isOpen.mem_nhds hz
    have hX : HarmonicAt X z := by
      refine conformal_minimal_chart_harmonicAt (analytic z hz).contDiffAt
        (nearD.mono fun w hw => conformal w hw)
        (nearD.mono fun w hw => immersed w hw) ?_
      filter_upwards [nearD] with w hw
      exact immersed_parametrization_minimal embedded regular minimal
        (Filter.eventually_of_mem (D.isOpen.mem_nhds hw) fun y hy => onY y hy)
        (analytic w hw).contDiffAt (immersed w hw)
    exact hX.comp_CLM coordinateToEuclidean
  have conformalU : ∀ z ∈ D, ⟪fderiv ℝ U z 1, fderiv ℝ U z I⟫ = 0 ∧
      ‖fderiv ℝ U z 1‖ = ‖fderiv ℝ U z I‖ := by
    intro z hz
    obtain ⟨_, _, hab, hperp, _⟩ :=
      harmonicChartNormal_data (analytic z hz) (conformal z hz) (immersed z hz)
    rw [fderivU z hz, fderivU z hz]
    refine ⟨?_, ?_⟩
    · rw [cm2Transfer_inner_dot]
      exact hperp
    · have h1 : ‖coordinateToEuclidean (fderiv ℝ X z 1)‖ ^ 2 =
          ‖coordinateToEuclidean (fderiv ℝ X z I)‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
          cm2Transfer_inner_dot, cm2Transfer_inner_dot]
        exact hab
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1
  refine ⟨smoothU, harmonicU, conformalU, regularU, ?_⟩
  intro z hz
  have within : (D : Set ℂ) ⊆ Φ.source := by rw [hΦsrc]
  have metricEq : euclideanChartMetric D U smoothU regularU = partialChartMetric g Φ within := by
    apply SmoothRiemannianMetric.ext_inner
    intro q v w
    exact (euclideanChartMetric_inner D U smoothU regularU q v w).trans
      ((isometricΦ q q.property v w).symm.trans (partialChartMetric_inner g Φ within q v w).symm)
  have hdens := (conformal_chart_gaussian_density D smoothU harmonicU conformalU regularU
    ⟨z, hz⟩).2
  have hUX : surfaceCartesianEquiv ∘ U = X := by
    funext w
    exact surfaceCartesian_toEuclidean (X w)
  have hmetric : ‖fderiv ℝ U z 1‖ ^ 2 = normalGraphChartMetric X z := by
    rw [← real_inner_self_eq_norm_sq, fderivU z hz 1, cm2Transfer_inner_dot]
    rfl
  dsimp only at hdens
  rw [hUX, metricEq, partialChartMetric_gaussian_curvature g Φ within ⟨z, hz⟩, hmetric] at hdens
  exact hdens.symm

/-! ### Exponential-coordinate `½`-stability of the first-hit domain -/

/-- **Transfer of CM II Lemma 2.15 (G) to exponential coordinates.** Under `|A|² = -2K ≤ 4` and
properness in `B̄_{R₀}(c)`, the exponential preimage `U = D_r ∩ exp_p⁻¹(Φ(Ω'))` of the first-hit
domain `Ω'` of an injective conformal disk `X : D → B_{R₀ - 1/2}(c)` is open and satisfies the
`½`-stability inequality of `HalfStableDecomposition` for the radially extended exponential metric
at any radius `R_ext ≥ r`. -/
theorem cm2_first_hit_exponential_half_stable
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
    {c : Fin 3 → ℝ} {R₀ : ℝ}
    (proper : IsClosed (range Y ∩ closedBall c R₀))
    (curvatureG : ∀ q, dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean c) ≤ R₀ →
      -2 * surfaceGaussianCurvature g q ≤ 4)
    (p : M) {r R_ext : ℝ} (hr : 0 < r) (hrExt : r ≤ R_ext)
    (domain : ∀ z ∈ ball (0:ℂ) (3 * R_ext), normalFrame g p z ∈ expDomain g p)
    (injectiveExp : InjOn (framedExpMap g p) (ball (0:ℂ) (3 * R_ext)))
    {X : ℂ → Fin 3 → ℝ} (D : TopologicalSpace.Opens ℂ)
    (Φ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ M ∞)
    (hΦsrc : Φ.source = D) (hΦY : ∀ z ∈ D, Y (Φ z) = X z)
    (isometricΦ : ∀ z ∈ D, ∀ v w : ℂ,
      g.inner (Φ z) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ z v) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ z w) =
        ⟪fderiv ℝ (coordinateToEuclidean ∘ X) z v,
          fderiv ℝ (coordinateToEuclidean ∘ X) z w⟫)
    (analytic : ∀ z ∈ D, AnalyticAt ℝ X z)
    (conformal : ∀ z ∈ D, ConformalCoordinateDerivatives X z)
    (immersed : ∀ z ∈ D, Injective (fderiv ℝ X z))
    (insideD : ∀ z ∈ D,
      dist (coordinateToEuclidean (X z)) (coordinateToEuclidean c) + 1 / 2 ≤ R₀) :
    let Ω' : Set ℂ := {w | w ∈ (D : Set ℂ) ∧ ∃ t ∈ Ioo 0 cm2FirstHitRadius,
        X w + t • harmonicChartNormal X w ∈ range Y}
    let U : Set ℂ := ball (0:ℂ) r ∩ framedExpMap g p ⁻¹' (Φ '' Ω')
    IsOpen U ∧
      ∀ v : ℂ → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ U →
        0 ≤ planarMetricJacobiEnergy
            (radialMetricExtension (hadamardMetricCoefficients g p) R_ext)
            (fun z => -coefficientSectional
              (radialMetricExtension (hadamardMetricCoefficients g p) R_ext) z 1 I) v := by
  intro Ω' U
  have onY : ∀ z ∈ D, X z ∈ range Y := fun z hz => ⟨Φ z, hΦY z hz⟩
  have nonpositive := minimal_nonpos_curv_sectional g smoothY isometric regular minimal
  have curvatureY : ∀ q, dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean c) ≤ R₀ →
      surfaceCurvatureScale Y q ≤ cm2SheetCurvature := by
    intro q hq
    have hsq : surfaceCurvatureScale Y q ^ 2 = -surfaceGaussianCurvature g q :=
      minimal_nonpos_curv_scale_sq g smoothY isometric regular minimal q
    have hK := curvatureG q hq
    have hle : surfaceCurvatureScale Y q ^ 2 ≤ cm2SheetCurvature ^ 2 := by
      have : cm2SheetCurvature = 2 := rfl
      rw [this, hsq]
      linarith
    exact (sq_le_sq₀ (surfaceCurvatureScale_nonnegative Y q)
      (by norm_num [cm2SheetCurvature])).mp hle
  obtain ⟨smoothU, harmonicU, conformalU, regularU, curvDens⟩ :=
    cm2_conformal_disk_curvature_density g embedded regular minimal D Φ hΦsrc onY analytic
      conformal immersed isometricΦ
  have curvatureX : ∀ z ∈ D, jacobiPotentialDensity X z ≤ 4 * normalGraphChartMetric X z := by
    intro z hz
    rw [curvDens z hz]
    have hq : dist (coordinateToEuclidean (Y (Φ z))) (coordinateToEuclidean c) ≤ R₀ := by
      rw [hΦY z hz]
      linarith [insideD z hz]
    have hK := curvatureG (Φ z) hq
    have hlam : 0 ≤ normalGraphChartMetric X z := by
      change 0 ≤ fderiv ℝ X z 1 ⬝ᵥ fderiv ℝ X z 1
      rw [← cm2Transfer_inner_dot, real_inner_self_eq_norm_sq]
      exact sq_nonneg _
    exact mul_le_mul_of_nonneg_right hK hlam
  obtain ⟨openΩ', dataΩ'⟩ := cm2_first_hit_disk_lemma_two_six_of_proper_ball embedded regular
    minimal continuousN unit perpendicular proper curvatureY D.isOpen onY analytic conformal
    immersed curvatureX insideD
  let Ωopen : TopologicalSpace.Opens ℂ := ⟨Ω', openΩ'⟩
  have withinΩ : (Ωopen : Set ℂ) ⊆ Φ.source := fun w hw => by rw [hΦsrc]; exact hw.1
  have hsub3 : ball (0:ℂ) (3 * r) ⊆ ball (0:ℂ) (3 * R_ext) := ball_subset_ball (by linarith)
  have hsubr : ball (0:ℂ) r ⊆ ball (0:ℂ) (3 * R_ext) := ball_subset_ball (by linarith)
  have domainR : ∀ z ∈ ball (0:ℂ) (3 * r), normalFrame g p z ∈ expDomain g p :=
    fun z hz => domain z (hsub3 hz)
  have injR : InjOn (framedExpMap g p) (ball (0:ℂ) (3 * r)) := injectiveExp.mono hsub3
  have localExp := (finite_exponential_metric_data g p isOpen_ball domain nonpositive).2.2.2.2
  have openU : IsOpen U :=
    (localExp.contMDiffOn.continuousOn.mono hsubr).isOpen_inter_preimage isOpen_ball
      (image_opens_isOpen Φ withinΩ)
  refine ⟨openU, ?_⟩
  intro v smoothV compactV supportV
  have hUX : surfaceCartesianEquiv ∘ (coordinateToEuclidean ∘ X) = X := by
    funext w
    exact surfaceCartesian_toEuclidean (X w)
  have stR := exponential_lemma_two_six_stable g p hr domainR nonpositive injR Φ Ωopen withinΩ
    (U := coordinateToEuclidean ∘ X)
    (smoothU.mono fun w hw => hw.1) (fun w hw => harmonicU w hw.1)
    (fun w hw => conformalU w hw.1) (fun w hw => regularU w hw.1)
    (fun w hw => isometricΦ w hw.1)
    (u := firstHitHeight (range Y) X (harmonicChartNormal X) cm2FirstHitRadius)
    (fun w hw => (dataΩ' w hw).1.contDiffWithinAt) (fun w hw => (dataΩ' w hw).2.1)
    (fun w hw => by rw [hUX]; exact (dataΩ' w hw).2.2.2)
    (fun w hw => by rw [hUX]; exact (dataΩ' w hw).2.2.1)
    smoothV compactV supportV
  have heqEnergy : planarMetricJacobiEnergy
      (radialMetricExtension (hadamardMetricCoefficients g p) R_ext)
      (fun z => -coefficientSectional
        (radialMetricExtension (hadamardMetricCoefficients g p) R_ext) z 1 I) v =
      planarMetricJacobiEnergy
        (radialMetricExtension (hadamardMetricCoefficients g p) r)
        (fun z => -coefficientSectional
          (radialMetricExtension (hadamardMetricCoefficients g p) r) z 1 I) v := by
    apply planarMetricJacobiEnergy_congr_on_support
    · intro z hz
      have hzr : ‖z‖ ≤ r := (mem_ball_zero_iff.mp (supportV hz).1).le
      rw [radialMetricExtension_eq_on_inner _ (lt_of_lt_of_le hr hrExt) (hzr.trans hrExt),
        radialMetricExtension_eq_on_inner _ hr hzr]
    · intro z hz
      have hzr : z ∈ ball (0:ℂ) r := (supportV hz).1
      have gExt := exponential_radial_extension_germ g p (lt_of_lt_of_le hr hrExt)
        (ball_subset_ball hrExt hzr)
      have gr := exponential_radial_extension_germ g p hr hzr
      rw [coefficientSectional_germ gExt 1 I, coefficientSectional_germ gr 1 I]
  rwa [heqEnergy]

/-! ### Complement of `U` consists of free-normal-segment points `V_B` -/

omit [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M] in
/-- **Points outside the first-hit domain have free normal segments.** If `X : D → range Y` is
lifted to `Φ` and covers `exp_p(D_r)`, then every `x = exp_p z` with `z ∈ D_r \ U` has a unit
normal `ν x ∈ {N x, -N x}` whose open normal segment of length `cm2FirstHitRadius` misses
`range Y`. -/
theorem cm2_complement_free_normal {Y : M → Fin 3 → ℝ}
    (embedded : IsEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    {N : M → SurfaceEuclideanSpace} (unit : ∀ q, ‖N q‖ = 1)
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {X : ℂ → Fin 3 → ℝ} (D : TopologicalSpace.Opens ℂ)
    (Φ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ M ∞)
    (hΦsrc : Φ.source = D) (hΦY : ∀ z ∈ D, Y (Φ z) = X z)
    (analytic : ∀ z ∈ D, AnalyticAt ℝ X z)
    (conformal : ∀ z ∈ D, ConformalCoordinateDerivatives X z)
    (immersed : ∀ z ∈ D, Injective (fderiv ℝ X z))
    {x : M} (hxD : x ∈ Φ '' (D : Set ℂ))
    (hxNotHit : x ∉ Φ '' {w | w ∈ (D : Set ℂ) ∧ ∃ t ∈ Ioo 0 cm2FirstHitRadius,
        X w + t • harmonicChartNormal X w ∈ range Y}) :
    let ν : M → SurfaceEuclideanSpace := fun q =>
      coordinateToEuclidean (harmonicChartNormal X (Φ.symm q))
    (ν x = N x ∨ ν x = -N x) ∧
      ∀ t ∈ Ioo 0 cm2FirstHitRadius, ∀ m : M,
        coordinateToEuclidean (Y m) ≠ coordinateToEuclidean (Y x) + t • ν x := by
  intro ν
  obtain ⟨w, hwD, hΦw⟩ := hxD
  have hwSrc : w ∈ Φ.source := hΦsrc ▸ hwD
  have hsymm : Φ.symm x = w := by
    rw [← hΦw]
    exact Φ.toPartialEquiv.left_inv hwSrc
  have hYx : Y x = X w := by rw [← hΦw, hΦY w hwD]
  have onYev : ∀ᶠ u in 𝓝 w, X u ∈ range Y :=
    Filter.eventually_of_mem (D.isOpen.mem_nhds hwD) fun u hu => ⟨Φ u, hΦY u hu⟩
  have orth := immersed_parametrization_normal embedded regular hYx.symm onYev
    (analytic w hwD).contDiffAt (immersed w hwD) (perpendicular x)
  obtain ⟨ε, hε, hnε⟩ := harmonic_normal_eq_sign (analytic w hwD) (conformal w hwD)
    (immersed w hwD) (unit x) orth
  constructor
  · change coordinateToEuclidean (harmonicChartNormal X (Φ.symm x)) = N x ∨
      coordinateToEuclidean (harmonicChartNormal X (Φ.symm x)) = -N x
    rw [hsymm, hnε]
    rcases hε with rfl | rfl
    · exact Or.inl (one_smul ℝ (N x))
    · exact Or.inr (neg_one_smul ℝ (N x))
  · intro t ht m hm
    apply hxNotHit
    refine ⟨w, ⟨hwD, t, ht, m, ?_⟩, hΦw⟩
    have h1 := congrArg surfaceCartesianEquiv hm
    simp only [map_add, map_smul, surfaceCartesian_toEuclidean, ν, hsymm] at h1
    rw [← hYx]
    exact h1

end CM2Lemma215Transfer
end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm2_conformal_disk_partialDiffeomorph
#print axioms TwoAxisHelicoid.cm2_conformal_disk_curvature_density
#print axioms TwoAxisHelicoid.cm2_first_hit_exponential_half_stable
#print axioms TwoAxisHelicoid.cm2_complement_free_normal
