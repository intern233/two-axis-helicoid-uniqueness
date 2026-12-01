import TwoAxisHelicoid.LocalSheetGraph
import TwoAxisHelicoid.FirstHitDiskStable
import TwoAxisHelicoid.UpperBallPacking

/-!
# CM II Lemma 2.15, Part 1: discharging curvature-scale sheets in a proper ambient ball

Using `local_sheet_of_proper_ball` (`LocalSheetGraph.lean`), this module discharges the `sheet`
and `compact` hypotheses of `FirstHitDisk`, `FirstHitDiskStable`, `UpperBallEmpty`, and
`UpperBallPacking` for an embedded minimal surface `Y : M → ℝ³` properly embedded in an ambient
closed ball `B̄_{R₀}(c)` with curvature scale `surfaceCurvatureScale Y ≤ 2` (in particular
`|A|² ≤ 4`).

All geometric parameters (`B, R₁, r, τ, ρ, d, h₀, η, r', s`) are fixed to explicit rational
constants satisfying every inequality required simultaneously by the sheet constructor, the
normal-gauge first-hit theorems, the empty upper ball theorem, and the upper-ball packing theorem.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
section CM2Lemma215Sheets

open Set Metric Filter Topology Complex Function
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.Analysis
open scoped Topology ContDiff Manifold RealInnerProductSpace

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-! ### Explicit numerical constants for CM II Lemma 2.15 -/

/-- Curvature scale bound `B = 2` (covers `|A|² = 2 κ² ≤ 4`). -/
def cm2SheetCurvature : ℝ := 2

/-- Outer sheet parameter radius `R₁ = 1 / 80`. -/
def cm2SheetOuterRadius : ℝ := 1 / 80

/-- Inner sheet parameter radius `r = 1 / 400`. -/
def cm2SheetInnerRadius : ℝ := 1 / 400

/-- Tilt-scale parameter `τ = 1 / 400000`. -/
def cm2SheetTau : ℝ := 1 / 400000

/-- First-hit normal-segment cutoff `ρ = 10⁻⁹`. -/
def cm2FirstHitRadius : ℝ := 1 / 1000000000

/-- Normal-tilt bound `d = δ = 1 / 500`. -/
def cm2SheetTiltBound : ℝ := 1 / 500

/-- Upper-ball center height `h₀ = ρ / 4`. -/
def cm2UpperBallHeight : ℝ := 1 / 4000000000

/-- Upper-ball radius `η = ρ / 40`. -/
def cm2UpperBallRadius : ℝ := 1 / 40000000000

/-- Graph-over-plane parameter radius `r' = ρ`. -/
def cm2SheetGraphRadius : ℝ := 1 / 1000000000

/-- Sheet-separation and small-bump scale `s = ρ' = ρ / 10 = 10⁻¹⁰`. -/
def cm2BumpScale : ℝ := 1 / 10000000000

/-- Ambient closed-ball margin `ρ₀ = 1 / 8` for `local_sheet_of_proper_ball`. -/
def cm2ProperMargin : ℝ := 1 / 8

/-- Ambient curvature-ball margin `R_curv = 1 / 16` for `local_sheet_of_proper_ball`. -/
def cm2CurvatureMargin : ℝ := 1 / 16

/-! ### Norm comparison and local compactness in a proper ambient ball -/

/-- The sup-norm distance in `Fin 3 → ℝ` is bounded above by the Euclidean distance. -/
theorem cm2_dist_fin3_le_euclidean (a b : Fin 3 → ℝ) :
    dist a b ≤ dist (coordinateToEuclidean a) (coordinateToEuclidean b) := by
  rw [dist_eq_norm, dist_eq_norm]
  have hsub : a - b = surfaceCartesianEquiv.toContinuousLinearMap
      (coordinateToEuclidean a - coordinateToEuclidean b) := by
    rw [map_sub]
    change a - b = surfaceCartesianEquiv (coordinateToEuclidean a) -
      surfaceCartesianEquiv (coordinateToEuclidean b)
    rw [surfaceCartesian_toEuclidean, surfaceCartesian_toEuclidean]
  rw [hsub]
  calc ‖surfaceCartesianEquiv.toContinuousLinearMap
        (coordinateToEuclidean a - coordinateToEuclidean b)‖
      ≤ ‖surfaceCartesianEquiv.toContinuousLinearMap‖ *
          ‖coordinateToEuclidean a - coordinateToEuclidean b‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖coordinateToEuclidean a - coordinateToEuclidean b‖ :=
        mul_le_mul_of_nonneg_right surfaceCartesian_opNorm_le_one (norm_nonneg _)
    _ = ‖coordinateToEuclidean a - coordinateToEuclidean b‖ := one_mul _

/-- A closed subball inside `closedBall c R₀` intersects `range Y` in a compact set. -/
theorem cm2_proper_ball_compact_subball {M : Type*} {Y : M → Fin 3 → ℝ}
    {c x : Fin 3 → ℝ} {R₀ r : ℝ}
    (proper : IsClosed (range Y ∩ closedBall c R₀))
    (inside : dist (coordinateToEuclidean x) (coordinateToEuclidean c) + r ≤ R₀) :
    IsCompact (range Y ∩ closedBall x r) := by
  have sub : closedBall x r ⊆ closedBall c R₀ := by
    intro y hy
    rw [mem_closedBall] at hy ⊢
    have hxc := cm2_dist_fin3_le_euclidean x c
    linarith [dist_triangle y x c]
  have eq : range Y ∩ closedBall x r = (range Y ∩ closedBall c R₀) ∩ closedBall x r := by
    ext y
    constructor
    · rintro ⟨hyY, hyb⟩
      exact ⟨⟨hyY, sub hyb⟩, hyb⟩
    · rintro ⟨⟨hyY, _⟩, hyb⟩
      exact ⟨hyY, hyb⟩
  rw [eq]
  exact (isCompact_closedBall x r).of_isClosed_subset (proper.inter isClosed_closedBall)
    inter_subset_right

/-! ### Discharging `UniformTangentGraph` in a proper ambient ball -/

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ}
  {N : M → SurfaceEuclideanSpace}

/-- **Curvature-scale sheets in a proper ambient ball.** Every point `q` at Euclidean distance at
most `R₀ - 1/4` from `c` has a `UniformTangentGraph` of curvature bound `2` and radius `1/80`. -/
theorem cm2_local_sheet_in_ambient_ball
    (embedded : IsEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (continuousN : Continuous N) (unit : ∀ q, ‖N q‖ = 1)
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {c : Fin 3 → ℝ} {R₀ : ℝ}
    (proper : IsClosed (range Y ∩ closedBall c R₀))
    (curvature : ∀ q, dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean c) ≤ R₀ →
      surfaceCurvatureScale Y q ≤ cm2SheetCurvature)
    {q : M} (hq : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean c) + 1 / 4 ≤ R₀) :
    Nonempty (UniformTangentGraph Y N q cm2SheetCurvature cm2SheetOuterRadius) := by
  refine local_sheet_of_proper_ball embedded regular minimal continuousN unit perpendicular proper
    q (R := cm2CurvatureMargin) (B := cm2SheetCurvature) (r := cm2SheetOuterRadius)
    (ρ₀ := cm2ProperMargin) (by norm_num [cm2SheetCurvature]) (by norm_num [cm2SheetOuterRadius])
    (by norm_num [cm2SheetOuterRadius, cm2CurvatureMargin])
    (by norm_num [cm2SheetCurvature, cm2SheetOuterRadius]) ?_ ?_
    (by norm_num [cm2SheetOuterRadius, cm2ProperMargin])
  · intro q' hq'
    apply curvature q'
    have htri := dist_triangle (coordinateToEuclidean (Y q')) (coordinateToEuclidean (Y q))
      (coordinateToEuclidean c)
    have hmargin : cm2CurvatureMargin ≤ 1 / 4 := by norm_num [cm2CurvatureMargin]
    linarith
  · intro y hy
    rw [mem_closedBall] at hy ⊢
    have hqc := cm2_dist_fin3_le_euclidean (Y q) c
    have hmargin : cm2ProperMargin ≤ 1 / 4 := by norm_num [cm2ProperMargin]
    linarith [dist_triangle y (Y q) c]

/-- Noncomputable choice of a curvature-scale sheet at every point of
`{q | dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean c) + 1 / 4 ≤ R₀}`. -/
def cm2ChosenSheet
    (embedded : IsEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (continuousN : Continuous N) (unit : ∀ q, ‖N q‖ = 1)
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {c : Fin 3 → ℝ} {R₀ : ℝ}
    (proper : IsClosed (range Y ∩ closedBall c R₀))
    (curvature : ∀ q, dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean c) ≤ R₀ →
      surfaceCurvatureScale Y q ≤ cm2SheetCurvature)
    (q : M) (hq : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean c) + 1 / 4 ≤ R₀) :
    UniformTangentGraph Y N q cm2SheetCurvature cm2SheetOuterRadius :=
  Classical.choice (cm2_local_sheet_in_ambient_ball embedded regular minimal continuousN unit
    perpendicular proper curvature hq)

/-! ### Discharging `FirstHitDisk` and `FirstHitDiskStable` -/

/-- **CM II Lemma 2.15 (G) in a proper ambient ball: Lemma 2.6's data on the first-hit domain.**
No `sheet` or `compact` hypotheses remain. -/
theorem cm2_first_hit_disk_lemma_two_six_of_proper_ball
    (embedded : IsEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (continuousN : Continuous N) (unit : ∀ q, ‖N q‖ = 1)
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {c : Fin 3 → ℝ} {R₀ : ℝ}
    (proper : IsClosed (range Y ∩ closedBall c R₀))
    (curvatureY : ∀ q, dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean c) ≤ R₀ →
      surfaceCurvatureScale Y q ≤ cm2SheetCurvature)
    {X : ℂ → Fin 3 → ℝ} {D : Set ℂ} (openD : IsOpen D) (onY : ∀ z ∈ D, X z ∈ range Y)
    (analytic : ∀ z ∈ D, AnalyticAt ℝ X z)
    (conformal : ∀ z ∈ D, ConformalCoordinateDerivatives X z)
    (injective : ∀ z ∈ D, Injective (fderiv ℝ X z))
    (curvatureX : ∀ z ∈ D, jacobiPotentialDensity X z ≤ 4 * normalGraphChartMetric X z)
    (insideD : ∀ z ∈ D,
      dist (coordinateToEuclidean (X z)) (coordinateToEuclidean c) + 1 / 2 ≤ R₀) :
    IsOpen {z | z ∈ D ∧ ∃ t ∈ Ioo 0 cm2FirstHitRadius,
        X z + t • harmonicChartNormal X z ∈ range Y} ∧
    ∀ z ∈ {z | z ∈ D ∧ ∃ t ∈ Ioo 0 cm2FirstHitRadius,
        X z + t • harmonicChartNormal X z ∈ range Y},
      ContDiffAt ℝ ∞ (firstHitHeight (range Y) X (harmonicChartNormal X) cm2FirstHitRadius) z ∧
      0 < firstHitHeight (range Y) X (harmonicChartNormal X) cm2FirstHitRadius z ∧
      coordinateMeanCurvature (fun w => X w +
        firstHitHeight (range Y) X (harmonicChartNormal X) cm2FirstHitRadius w •
          harmonicChartNormal X w) z = 0 ∧
      |firstHitHeight (range Y) X (harmonicChartNormal X) cm2FirstHitRadius z| *
          Real.sqrt (jacobiPotentialDensity X z / normalGraphChartMetric X z) +
        Real.sqrt (((fderiv ℝ (firstHitHeight (range Y) X (harmonicChartNormal X)
            cm2FirstHitRadius) z 1) ^ 2 +
          (fderiv ℝ (firstHitHeight (range Y) X (harmonicChartNormal X)
            cm2FirstHitRadius) z I) ^ 2) /
            normalGraphChartMetric X z) ≤ 1 / 100 := by
  have sheet : ∀ q : M,
      (∃ z ∈ D, ‖coordinateToEuclidean (Y q) - coordinateToEuclidean (X z)‖ ≤ cm2FirstHitRadius) →
      UniformTangentGraph Y N q cm2SheetCurvature cm2SheetOuterRadius := by
    intro q hq
    refine cm2ChosenSheet embedded regular minimal continuousN unit perpendicular proper curvatureY
      q ?_
    rcases hq with ⟨z, hzD, hqz⟩
    have htri := dist_triangle (coordinateToEuclidean (Y q)) (coordinateToEuclidean (X z))
      (coordinateToEuclidean c)
    rw [dist_eq_norm (coordinateToEuclidean (Y q)) (coordinateToEuclidean (X z))] at htri
    have hρ : cm2FirstHitRadius + 1 / 4 ≤ 1 / 2 := by norm_num [cm2FirstHitRadius]
    linarith [insideD z hzD]
  have compact : ∀ z ∈ D, IsCompact (range Y ∩ closedBall (X z) (2 * cm2FirstHitRadius)) := by
    intro z hzD
    refine cm2_proper_ball_compact_subball proper ?_
    have hρ : 2 * cm2FirstHitRadius ≤ 1 / 2 := by norm_num [cm2FirstHitRadius]
    linarith [insideD z hzD]
  exact first_hit_disk_lemma_two_six_data embedded regular minimal unit perpendicular openD onY
    analytic conformal injective curvatureX sheet compact
    (B := cm2SheetCurvature) (R₁ := cm2SheetOuterRadius) (r := cm2SheetInnerRadius)
    (τ := cm2SheetTau) (ρ := cm2FirstHitRadius) (d := cm2SheetTiltBound)
    (by norm_num [cm2SheetCurvature]) (by norm_num [cm2FirstHitRadius])
    (by norm_num [cm2SheetInnerRadius])
    (by norm_num [cm2SheetInnerRadius, cm2SheetOuterRadius])
    (by norm_num [cm2SheetInnerRadius, cm2FirstHitRadius, cm2SheetOuterRadius])
    (by norm_num [cm2SheetTau]) (by norm_num [cm2FirstHitRadius, cm2SheetTau])
    (by norm_num [cm2SheetCurvature, cm2SheetTau])
    (by norm_num [cm2SheetTau, cm2SheetInnerRadius])
    (by norm_num [cm2FirstHitRadius, cm2SheetCurvature, cm2SheetTau, cm2SheetTiltBound])
    (by norm_num [cm2SheetTiltBound]) (by norm_num [cm2SheetTiltBound])
    (by norm_num [cm2SheetTiltBound, cm2FirstHitRadius])

private local instance cm2SheetsOpensLocallyCompact (Ω : TopologicalSpace.Opens ℂ) :
    LocallyCompactSpace Ω :=
  Ω.isOpen.locallyCompactSpace

private local instance cm2SheetsOpensSigmaCompact (Ω : TopologicalSpace.Opens ℂ) :
    SigmaCompactSpace Ω := by infer_instance

/-- **CM II Lemma 2.15 (G) in a proper ambient ball: `½`-stability of the first-hit domain.** -/
theorem cm2_first_hit_disk_half_stable_of_proper_ball
    (embedded : IsEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (continuousN : Continuous N) (unit : ∀ q, ‖N q‖ = 1)
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {c : Fin 3 → ℝ} {R₀ : ℝ}
    (proper : IsClosed (range Y ∩ closedBall c R₀))
    (curvatureY : ∀ q, dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean c) ≤ R₀ →
      surfaceCurvatureScale Y q ≤ cm2SheetCurvature)
    {X : ℂ → Fin 3 → ℝ} {D : Set ℂ} (openD : IsOpen D) (onY : ∀ z ∈ D, X z ∈ range Y)
    (analytic : ∀ z ∈ D, AnalyticAt ℝ X z)
    (conformal : ∀ z ∈ D, ConformalCoordinateDerivatives X z)
    (injective : ∀ z ∈ D, Injective (fderiv ℝ X z))
    (curvatureX : ∀ z ∈ D, jacobiPotentialDensity X z ≤ 4 * normalGraphChartMetric X z)
    (insideD : ∀ z ∈ D,
      dist (coordinateToEuclidean (X z)) (coordinateToEuclidean c) + 1 / 2 ≤ R₀)
    (Ω : TopologicalSpace.Opens ℂ)
    (hΩ : (Ω : Set ℂ) ⊆ {z | z ∈ D ∧ ∃ t ∈ Ioo 0 cm2FirstHitRadius,
        X z + t • harmonicChartNormal X z ∈ range Y})
    (smooth : ContDiffOn ℝ ∞ (coordinateToEuclidean ∘ X) Ω)
    (regularU : ∀ z ∈ Ω, Injective (fderiv ℝ (coordinateToEuclidean ∘ X) z))
    {φ : Ω → ℝ} (smoothφ : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ φ) (compactφ : HasCompactSupport φ) :
    0 ≤ intrinsicJacobiEnergy (euclideanChartMetric Ω (coordinateToEuclidean ∘ X) smooth regularU)
      (fun x => -surfaceGaussianCurvature
        (euclideanChartMetric Ω (coordinateToEuclidean ∘ X) smooth regularU) x) φ := by
  have sheet : ∀ q : M,
      (∃ z ∈ D, ‖coordinateToEuclidean (Y q) - coordinateToEuclidean (X z)‖ ≤ cm2FirstHitRadius) →
      UniformTangentGraph Y N q cm2SheetCurvature cm2SheetOuterRadius := by
    intro q hq
    refine cm2ChosenSheet embedded regular minimal continuousN unit perpendicular proper curvatureY
      q ?_
    rcases hq with ⟨z, hzD, hqz⟩
    have htri := dist_triangle (coordinateToEuclidean (Y q)) (coordinateToEuclidean (X z))
      (coordinateToEuclidean c)
    rw [dist_eq_norm (coordinateToEuclidean (Y q)) (coordinateToEuclidean (X z))] at htri
    have hρ : cm2FirstHitRadius + 1 / 4 ≤ 1 / 2 := by norm_num [cm2FirstHitRadius]
    linarith [insideD z hzD]
  have compact : ∀ z ∈ D, IsCompact (range Y ∩ closedBall (X z) (2 * cm2FirstHitRadius)) := by
    intro z hzD
    refine cm2_proper_ball_compact_subball proper ?_
    have hρ : 2 * cm2FirstHitRadius ≤ 1 / 2 := by norm_num [cm2FirstHitRadius]
    linarith [insideD z hzD]
  exact first_hit_disk_half_stable embedded regular minimal unit perpendicular openD onY analytic
    conformal injective curvatureX sheet compact
    (B := cm2SheetCurvature) (R₁ := cm2SheetOuterRadius) (r := cm2SheetInnerRadius)
    (τ := cm2SheetTau) (ρ := cm2FirstHitRadius) (d := cm2SheetTiltBound)
    (by norm_num [cm2SheetCurvature]) (by norm_num [cm2FirstHitRadius])
    (by norm_num [cm2SheetInnerRadius])
    (by norm_num [cm2SheetInnerRadius, cm2SheetOuterRadius])
    (by norm_num [cm2SheetInnerRadius, cm2FirstHitRadius, cm2SheetOuterRadius])
    (by norm_num [cm2SheetTau]) (by norm_num [cm2FirstHitRadius, cm2SheetTau])
    (by norm_num [cm2SheetCurvature, cm2SheetTau])
    (by norm_num [cm2SheetTau, cm2SheetInnerRadius])
    (by norm_num [cm2FirstHitRadius, cm2SheetCurvature, cm2SheetTau, cm2SheetTiltBound])
    (by norm_num [cm2SheetTiltBound]) (by norm_num [cm2SheetTiltBound])
    (by norm_num [cm2SheetTiltBound, cm2FirstHitRadius])
    Ω hΩ smooth regularU smoothφ compactφ

/-! ### Discharging `UpperBallEmpty` and `UpperBallPacking` -/

/-- **Empty upper ball in a proper ambient ball.** -/
theorem cm2_upper_ball_empty_of_proper_ball
    (embedded : IsEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (continuousN : Continuous N) (unit : ∀ q, ‖N q‖ = 1)
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {c : Fin 3 → ℝ} {R₀ : ℝ}
    (proper : IsClosed (range Y ∩ closedBall c R₀))
    (curvatureY : ∀ q, dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean c) ≤ R₀ →
      surfaceCurvatureScale Y q ≤ cm2SheetCurvature)
    {p₁ : M} {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hp₁ : dist (coordinateToEuclidean (Y p₁)) (coordinateToEuclidean c) + 1 / 2 ≤ R₀)
    (free : ∀ s ∈ Ioo 0 cm2FirstHitRadius, ∀ m : M,
      coordinateToEuclidean (Y m) ≠ coordinateToEuclidean (Y p₁) + s • (ε • N p₁))
    (q : M) :
    coordinateToEuclidean (Y q) ∉
      ball (coordinateToEuclidean (Y p₁) + cm2UpperBallHeight • (ε • N p₁)) cm2UpperBallRadius := by
  have hrR : cm2SheetInnerRadius ≤ cm2SheetOuterRadius := by
    norm_num [cm2SheetInnerRadius, cm2SheetOuterRadius]
  have G₁ := cm2ChosenSheet embedded regular minimal continuousN unit perpendicular proper
    curvatureY p₁ (by linarith)
  have sheet : ∀ q' : M,
      ‖coordinateToEuclidean (Y q') - coordinateToEuclidean (Y p₁)‖ ≤ cm2FirstHitRadius →
      UniformTangentGraph Y N q' cm2SheetCurvature cm2SheetInnerRadius := by
    intro q' hq'
    refine (cm2ChosenSheet embedded regular minimal continuousN unit perpendicular proper
      curvatureY q' ?_).restrict hrR
    have htri := dist_triangle (coordinateToEuclidean (Y q')) (coordinateToEuclidean (Y p₁))
      (coordinateToEuclidean c)
    rw [dist_eq_norm (coordinateToEuclidean (Y q')) (coordinateToEuclidean (Y p₁))] at htri
    have hρ : cm2FirstHitRadius + 1 / 4 ≤ 1 / 2 := by norm_num [cm2FirstHitRadius]
    linarith
  exact upper_ball_empty (r' := cm2SheetGraphRadius) (τ := cm2SheetTau) G₁ sheet embedded regular
    perpendicular unit (by norm_num [cm2SheetCurvature]) hε (by norm_num [cm2UpperBallRadius])
    free hrR (by norm_num [cm2SheetInnerRadius, cm2FirstHitRadius, cm2SheetOuterRadius])
    (by norm_num [cm2SheetInnerRadius]) (by norm_num [cm2SheetTau])
    (by norm_num [cm2FirstHitRadius, cm2SheetTau])
    (by norm_num [cm2SheetCurvature, cm2SheetTau])
    (by norm_num [cm2SheetTau, cm2SheetInnerRadius])
    (by norm_num [cm2FirstHitRadius, cm2SheetCurvature, cm2SheetTau])
    (by norm_num [cm2SheetCurvature, cm2SheetInnerRadius])
    (by norm_num [cm2UpperBallRadius, cm2SheetGraphRadius])
    (by norm_num [cm2SheetGraphRadius, cm2SheetInnerRadius])
    (by norm_num [cm2UpperBallRadius, cm2UpperBallHeight])
    (by norm_num [cm2UpperBallHeight, cm2UpperBallRadius, cm2FirstHitRadius]) q

/-- **Disjoint upper balls of sheet-separated free points in a proper ambient ball.** -/
theorem cm2_upper_balls_disjoint_of_proper_ball
    (embedded : IsEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (continuousN : Continuous N) (unit : ∀ q, ‖N q‖ = 1)
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {c : Fin 3 → ℝ} {R₀ : ℝ}
    (proper : IsClosed (range Y ∩ closedBall c R₀))
    (curvatureY : ∀ q, dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean c) ≤ R₀ →
      surfaceCurvatureScale Y q ≤ cm2SheetCurvature)
    {p p' : M} {ε ε' : ℝ} (hε : ε = 1 ∨ ε = -1) (hε' : ε' = 1 ∨ ε' = -1)
    (hp : dist (coordinateToEuclidean (Y p)) (coordinateToEuclidean c) + 1 / 2 ≤ R₀)
    (free : ∀ t ∈ Ioo 0 cm2FirstHitRadius, ∀ m : M,
      coordinateToEuclidean (Y m) ≠ coordinateToEuclidean (Y p) + t • (ε • N p))
    (free' : ∀ t ∈ Ioo 0 cm2FirstHitRadius, ∀ m : M,
      coordinateToEuclidean (Y m) ≠ coordinateToEuclidean (Y p') + t • (ε' • N p'))
    (notClose : ∀ a ∈ ball (0 : normalReferencePlane (N p)) cm2SheetOuterRadius,
      (cm2ChosenSheet embedded regular minimal continuousN unit perpendicular proper curvatureY
        p (by linarith)).parameter a = p' → cm2BumpScale ≤ ‖a‖) :
    Disjoint (ball (coordinateToEuclidean (Y p) + cm2UpperBallHeight • (ε • N p))
        cm2UpperBallRadius)
      (ball (coordinateToEuclidean (Y p') + cm2UpperBallHeight • (ε' • N p'))
        cm2UpperBallRadius) := by
  have hrR : cm2SheetInnerRadius ≤ cm2SheetOuterRadius := by
    norm_num [cm2SheetInnerRadius, cm2SheetOuterRadius]
  let G := cm2ChosenSheet embedded regular minimal continuousN unit perpendicular proper
    curvatureY p (by linarith)
  have sheet : ∀ q : M,
      ‖coordinateToEuclidean (Y q) - coordinateToEuclidean (Y p)‖ ≤ cm2FirstHitRadius →
      UniformTangentGraph Y N q cm2SheetCurvature cm2SheetInnerRadius := by
    intro q hq
    refine (cm2ChosenSheet embedded regular minimal continuousN unit perpendicular proper
      curvatureY q ?_).restrict hrR
    have htri := dist_triangle (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y p))
      (coordinateToEuclidean c)
    rw [dist_eq_norm (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y p))] at htri
    have hρ : cm2FirstHitRadius + 1 / 4 ≤ 1 / 2 := by norm_num [cm2FirstHitRadius]
    linarith
  exact upper_balls_disjoint (r' := cm2SheetGraphRadius) (τ := cm2SheetTau)
    (δ := cm2SheetTiltBound) (s := cm2BumpScale) G sheet embedded regular minimal perpendicular
    unit (by norm_num [cm2SheetCurvature]) hε hε' free free' hrR
    (by norm_num [cm2SheetInnerRadius, cm2FirstHitRadius, cm2SheetOuterRadius])
    (by norm_num [cm2SheetInnerRadius]) (by norm_num [cm2SheetTau])
    (by norm_num [cm2FirstHitRadius, cm2SheetTau])
    (by norm_num [cm2SheetCurvature, cm2SheetTau])
    (by norm_num [cm2SheetTau, cm2SheetInnerRadius])
    (by norm_num [cm2FirstHitRadius, cm2SheetCurvature, cm2SheetTau])
    (by norm_num [cm2SheetCurvature, cm2SheetInnerRadius])
    (by norm_num [cm2SheetCurvature, cm2SheetInnerRadius])
    (by norm_num [cm2UpperBallRadius]) (by norm_num [cm2UpperBallHeight])
    (by norm_num [cm2SheetCurvature, cm2FirstHitRadius, cm2SheetTiltBound])
    (by norm_num [cm2FirstHitRadius, cm2SheetCurvature, cm2SheetTau, cm2SheetTiltBound])
    (by norm_num [cm2SheetTiltBound]) (by norm_num [cm2SheetTiltBound])
    (by norm_num [cm2UpperBallRadius, cm2UpperBallHeight, cm2FirstHitRadius])
    (by norm_num [cm2UpperBallRadius, cm2UpperBallHeight, cm2SheetTiltBound, cm2SheetGraphRadius])
    (by norm_num [cm2SheetGraphRadius, cm2SheetInnerRadius])
    (by norm_num [cm2UpperBallRadius, cm2UpperBallHeight, cm2SheetTiltBound])
    (by norm_num [cm2UpperBallRadius, cm2UpperBallHeight, cm2SheetTiltBound, cm2FirstHitRadius])
    (by norm_num [cm2UpperBallRadius, cm2UpperBallHeight, cm2SheetTiltBound, cm2SheetInnerRadius])
    (by norm_num [cm2UpperBallRadius, cm2UpperBallHeight, cm2SheetTiltBound, cm2FirstHitRadius])
    (by norm_num [cm2UpperBallRadius, cm2UpperBallHeight, cm2SheetTiltBound, cm2BumpScale])
    notClose

/-- **Upper-ball packing bound in a proper ambient ball** (centered at an arbitrary `c : Fin 3 → ℝ`,
with no `sheet` hypothesis). -/
theorem cm2_upper_ball_packing_of_proper_ball
    (embedded : IsEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (continuousN : Continuous N) (unit : ∀ q, ‖N q‖ = 1)
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {c : Fin 3 → ℝ} {R₀ R : ℝ} (hR : 0 < R) (hRR₀ : R + 1 / 2 ≤ R₀)
    (proper : IsClosed (range Y ∩ closedBall c R₀))
    (curvatureY : ∀ q, dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean c) ≤ R₀ →
      surfaceCurvatureScale Y q ≤ cm2SheetCurvature)
    {F : Finset M} {ν : M → SurfaceEuclideanSpace}
    (orient : ∀ p ∈ F, ν p = N p ∨ ν p = -N p)
    (free : ∀ p ∈ F, ∀ t ∈ Ioo 0 cm2FirstHitRadius, ∀ m : M,
      coordinateToEuclidean (Y m) ≠ coordinateToEuclidean (Y p) + t • ν p)
    (inside : ∀ p ∈ F, dist (coordinateToEuclidean (Y p)) (coordinateToEuclidean c) < R)
    (separated : ∀ p (hp : p ∈ F), ∀ p' ∈ F, p ≠ p' →
      ∀ a ∈ ball (0 : normalReferencePlane (N p)) cm2SheetOuterRadius,
        (cm2ChosenSheet embedded regular minimal continuousN unit perpendicular proper curvatureY
          p (by linarith [inside p hp])).parameter a = p' → cm2BumpScale ≤ ‖a‖) :
    (F.card : ℝ) * cm2UpperBallRadius ^ 3 ≤
      (R + cm2UpperBallHeight + cm2UpperBallRadius) ^ 3 := by
  classical
  have hη : 0 < cm2UpperBallRadius := by norm_num [cm2UpperBallRadius]
  have hh₀ : 0 ≤ cm2UpperBallHeight := by norm_num [cm2UpperBallHeight]
  have sign : ∀ p ∈ F, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ν p = ε • N p := by
    intro p hp
    rcases orient p hp with h | h
    · exact ⟨1, Or.inl rfl, by rw [h, one_smul]⟩
    · exact ⟨-1, Or.inr rfl, by rw [h, neg_one_smul]⟩
  let cen : M → SurfaceEuclideanSpace := fun p =>
    coordinateToEuclidean (Y p) + cm2UpperBallHeight • ν p - coordinateToEuclidean c
  have disjoint : ∀ p ∈ F, ∀ p' ∈ F, p ≠ p' →
      Disjoint (ball (cen p) cm2UpperBallRadius) (ball (cen p') cm2UpperBallRadius) := by
    intro p hp p' hp' hne
    obtain ⟨ε, hε, hνp⟩ := sign p hp
    obtain ⟨ε', hε', hνp'⟩ := sign p' hp'
    have d := cm2_upper_balls_disjoint_of_proper_ball embedded regular minimal continuousN unit
      perpendicular proper curvatureY hε hε' (by linarith [inside p hp])
      (by rw [← hνp]; exact free p hp) (by rw [← hνp']; exact free p' hp')
      (separated p hp p' hp' hne)
    rw [Set.disjoint_left] at d ⊢
    intro x hx hx'
    refine d (a := x + coordinateToEuclidean c) ?_ ?_
    · rw [mem_ball, dist_eq_norm] at hx ⊢
      have heq : x + coordinateToEuclidean c -
          (coordinateToEuclidean (Y p) + cm2UpperBallHeight • (ε • N p)) = x - cen p := by
        simp only [cen, hνp]
        abel
      rwa [heq]
    · rw [mem_ball, dist_eq_norm] at hx' ⊢
      have heq : x + coordinateToEuclidean c -
          (coordinateToEuclidean (Y p') + cm2UpperBallHeight • (ε' • N p')) = x - cen p' := by
        simp only [cen, hνp']
        abel
      rwa [heq]
  have inj : Set.InjOn cen F := by
    intro p hp p' hp' heq
    by_contra hne
    have d := disjoint p hp p' hp' hne
    rw [heq] at d
    exact Set.disjoint_left.mp d (mem_ball_self hη) (mem_ball_self hη)
  have card : (F.image cen).card = F.card := Finset.card_image_of_injOn inj
  have pairwise : ((F.image cen : Finset SurfaceEuclideanSpace) :
      Set SurfaceEuclideanSpace).PairwiseDisjoint (fun x => ball x cm2UpperBallRadius) := by
    intro x hx y hy hxy
    rw [Finset.coe_image] at hx hy
    obtain ⟨p, hp, rfl⟩ := hx
    obtain ⟨p', hp', rfl⟩ := hy
    exact disjoint p hp p' hp' (fun h => hxy (by rw [h]))
  have insideB : ∀ x ∈ F.image cen,
      ball x cm2UpperBallRadius ⊆
        ball (0 : SurfaceEuclideanSpace) (R + cm2UpperBallHeight + cm2UpperBallRadius) := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    apply ball_subset_ball'
    have hν : ‖ν p‖ = 1 := by
      rcases orient p hp with h | h <;> rw [h]
      · exact unit p
      · rw [norm_neg]; exact unit p
    have hdist : dist (cen p) 0 ≤
        dist (coordinateToEuclidean (Y p)) (coordinateToEuclidean c) + cm2UpperBallHeight := by
      rw [dist_zero_right, dist_eq_norm]
      have e : cen p = (coordinateToEuclidean (Y p) - coordinateToEuclidean c) +
          cm2UpperBallHeight • ν p := by
        simp only [cen]
        abel
      rw [e]
      calc ‖(coordinateToEuclidean (Y p) - coordinateToEuclidean c) +
              cm2UpperBallHeight • ν p‖
          ≤ ‖coordinateToEuclidean (Y p) - coordinateToEuclidean c‖ +
              ‖cm2UpperBallHeight • ν p‖ := norm_add_le _ _
        _ = ‖coordinateToEuclidean (Y p) - coordinateToEuclidean c‖ + cm2UpperBallHeight := by
            rw [norm_smul, hν, mul_one, Real.norm_of_nonneg hh₀]
    linarith [inside p hp]
  have bound := disjoint_balls_card_le hη (by linarith) pairwise insideB
  rwa [card] at bound

end CM2Lemma215Sheets
end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm2_local_sheet_in_ambient_ball
#print axioms TwoAxisHelicoid.cm2_first_hit_disk_lemma_two_six_of_proper_ball
#print axioms TwoAxisHelicoid.cm2_first_hit_disk_half_stable_of_proper_ball
#print axioms TwoAxisHelicoid.cm2_upper_ball_empty_of_proper_ball
#print axioms TwoAxisHelicoid.cm2_upper_balls_disjoint_of_proper_ball
#print axioms TwoAxisHelicoid.cm2_upper_ball_packing_of_proper_ball
