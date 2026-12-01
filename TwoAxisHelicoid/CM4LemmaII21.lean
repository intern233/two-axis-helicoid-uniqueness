import TwoAxisHelicoid.ThinSlabConformalDisk
import TwoAxisHelicoid.CM2Cor213DeltaStability
import TwoAxisHelicoid.CM2Cor213SheetUniq
import TwoAxisHelicoid.CM2Cor213IntrinsicSheet
import TwoAxisHelicoid.CM2Cor213LocalSheets
import TwoAxisHelicoid.CM2Cor213SheetPropagation
import TwoAxisHelicoid.CM2Cor213RadialLift
import TwoAxisHelicoid.MinimalNonpositiveCurvatureDisk
import TwoAxisHelicoid.AlmostFlatSubsectorScaleHalfStable

/-!
# Node D7: CM IV Lemma II.2.1 (intrinsic–extrinsic chord-arc bound on embedded minimal disks)

Formalizes Colding–Minicozzi IV, Lemma II.2.1 (Ann. of Math. 160 (2004), p. 595–596):

Given `K₀ > 0` and `R₀ > 0`, there is an explicit uniform radius `R₁ = cm4LemmaII21Radius K₀ R₀ > 0`
such that on any conformal embedded minimal disk `(M, g, Y)` with `M ≃ₜ ℂ`:
if the closed intrinsic ball `ℬ̄_{R₁}(p₀)` is compact, its ambient balls of radius `2 R_stab` are
closed in `range Y`, and `surfaceCurvatureScale Y q ≤ K₀` on `ℬ̄_{R₁}(p₀)`, then the extrinsic ball
component `Σ_{p₀, R₀}` lies strictly inside `ℬ_{R₁}(p₀)`.

## Proof structure (zero universal-cover needed because `M ≃ₜ ℂ` is already simply connected)
1. `cm4_same_surface_cor213_half_stable`: same-surface CM II Corollary 2.13 (`δ = 1/2`) for two
   points `p₁, p₂ ∈ M` with `4 R ≤ d_g(p₁, p₂)` and `‖X p₂ - X p₁‖ ≤ ε(C₀) R`, using the localized
   sheet-disjointness of `cm2_radial_sheet_lift` and `cm2_matched_sheet_normal_graph_delta_stable`.
2. `cm4_half_stable_boundary_sphere_separation`: if `ℬ_{C_hs R₀ / 2}(z)` is `½`-stable, then
   `[Sc]` (`almost_flat_scale_local_weighted_curvature`) bounds `|A| ≤ √2 / (12000 R₀)` on
   `ℬ_{24 R₀}(z)`, so `ℬ_{6 R₀}(z)` is a flat tangent graph and every `w` with `d_g(z, w) = 5 R₀`
   satisfies `4 R₀ < dist (X w) (X z)`.
3. `cm4_lemma_II_2_1_chord_arc`: combines IVT along a curve `σ ⊂ Σ_{p₀, R₀}`, `ℝ³` pigeonhole
   packing (`thin_slab_euclidean_packing_pigeonhole`), `cm4_same_surface_cor213_half_stable`, and
   `cm4_half_stable_boundary_sphere_separation` to derive a contradiction with `dist < 2 R₀`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
section CM4LemmaII21

open Set Function Bundle Manifold Complex Filter Metric MeasureTheory Topology InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Analysis
open scoped Manifold ContDiff Topology ENNReal TwoAxisHelicoid.PlateauOperators RealInnerProductSpace

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-! ## 1. Explicit uniform constants for CM IV Lemma II.2.1 -/

/-- Universal `½`-stability radius factor `C_hs = 48 + 288000 (C_Sc + 1)` ensuring
`surfaceCurvatureScale ≤ 1 / (12000 R₀)` on `ℬ_{24 R₀}(z)` whenever `ℬ_{C_hs R₀ / 2}(z)` is `½`-stable. -/
def cm4HalfStableFactor : ℝ :=
  48 + 288000 * (max universalWeightedStableCurvatureConstant 0 + 1)

theorem cm4HalfStableFactor_gt_288048 : 288048 ≤ cm4HalfStableFactor := by
  unfold cm4HalfStableFactor
  have h0 : 0 ≤ max universalWeightedStableCurvatureConstant 0 := le_max_right _ _
  linarith

/-- Scale-invariant sheet-radius factor `c_r(C₀) ∈ (0, 1 / 200]`. -/
def cm4Cor213RadiusFactor (C₀ : ℝ) : ℝ :=
  min (1 / 200) (1 / (1000 * Real.sqrt (max C₀ 1)))

/-- Number of radial Harnack steps `K(C₀) ≥ 1`. -/
def cm4Cor213Steps (C₀ : ℝ) : ℕ :=
  Nat.ceil (80 / cm4Cor213RadiusFactor C₀) + 1

/-- Scale-invariant proximity constant `ε(C₀) > 0` for `δ = 1 / 2` in CM II Corollary 2.13. -/
def cm4Cor213HalfEpsilon (C₀ : ℝ) : ℝ :=
  let c_r := cm4Cor213RadiusFactor C₀
  let K := cm4Cor213Steps C₀
  let θ := cm2DeltaStabilityThreshold (1 / 2)
  c_r * min (min (1 / 120) (1 / (5 * (K : ℝ)))) (θ ^ 2 / 512) / (cm2HarnackStepFactor ^ K)

theorem cm4Cor213RadiusFactor_pos (C₀ : ℝ) : 0 < cm4Cor213RadiusFactor C₀ := by
  unfold cm4Cor213RadiusFactor
  have h1 : 0 < Real.sqrt (max C₀ 1) :=
    Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  exact lt_min (by norm_num) (by positivity)

theorem cm4Cor213Steps_pos (C₀ : ℝ) : 0 < cm4Cor213Steps C₀ := by
  unfold cm4Cor213Steps; omega

theorem cm4Cor213HalfEpsilon_pos (C₀ : ℝ) : 0 < cm4Cor213HalfEpsilon C₀ := by
  unfold cm4Cor213HalfEpsilon
  have hcr := cm4Cor213RadiusFactor_pos C₀
  have hK : (0 : ℝ) < (cm4Cor213Steps C₀ : ℝ) := by exact_mod_cast cm4Cor213Steps_pos C₀
  have hθ := cm2DeltaStabilityThreshold_pos (by norm_num : (0 : ℝ) < 1 / 2)
  have hCs := cm2HarnackStepFactor_pos
  have hmin : 0 < min (min (1 / 120 : ℝ) (1 / (5 * (cm4Cor213Steps C₀ : ℝ))))
      (cm2DeltaStabilityThreshold (1 / 2) ^ 2 / 512) :=
    lt_min (lt_min (by norm_num) (by positivity)) (by positivity)
  positivity

/-- Stability half-radius `R_stab(R₀) = C_hs * R₀ / 2`. -/
def cm4LemmaII21StabRadius (R₀ : ℝ) : ℝ :=
  cm4HalfStableFactor * R₀ / 2

/-- Dimensionless curvature budget `C₀(K₀, R₀) = 2 K₀² R_stab(R₀)²`. -/
def cm4LemmaII21CurvBudget (K₀ R₀ : ℝ) : ℝ :=
  2 * K₀ ^ 2 * cm4LemmaII21StabRadius R₀ ^ 2

/-- Packing proximity threshold `ε_pack(K₀, R₀) = ε(C₀) * R_stab(R₀)`. -/
def cm4LemmaII21PackEps (K₀ R₀ : ℝ) : ℝ :=
  cm4Cor213HalfEpsilon (cm4LemmaII21CurvBudget K₀ R₀) * cm4LemmaII21StabRadius R₀

/-- Explicit CM IV Lemma II.2.1 chord-arc radius `R₁(K₀, R₀)`. -/
def cm4LemmaII21Radius (K₀ R₀ : ℝ) : ℝ :=
  (3 * (thinSlabPackingCard R₀ (cm4LemmaII21PackEps K₀ R₀) : ℝ) + 2) *
    cm4HalfStableFactor * R₀

theorem cm4LemmaII21StabRadius_pos {R₀ : ℝ} (hR₀ : 0 < R₀) :
    0 < cm4LemmaII21StabRadius R₀ := by
  unfold cm4LemmaII21StabRadius
  have hC := cm4HalfStableFactor_gt_288048
  positivity

theorem cm4LemmaII21PackEps_pos (K₀ : ℝ) {R₀ : ℝ} (hR₀ : 0 < R₀) :
    0 < cm4LemmaII21PackEps K₀ R₀ :=
  mul_pos (cm4Cor213HalfEpsilon_pos _) (cm4LemmaII21StabRadius_pos hR₀)

theorem cm4LemmaII21Radius_pos (K₀ : ℝ) {R₀ : ℝ} (hR₀ : 0 < R₀) :
    0 < cm4LemmaII21Radius K₀ R₀ := by
  unfold cm4LemmaII21Radius
  have hC := cm4HalfStableFactor_gt_288048
  positivity

/-! ## 2. Same-surface CM II Corollary 2.13 (`δ = 1 / 2`) for intrinsically far points -/

/-- **Same-surface CM II Corollary 2.13 (`½`-stability)**: on a single conformal embedded minimal
disk `(M, g, Y)` (`M ≃ₜ ℂ`), two points `p₁, p₂` with intrinsic distance `≥ 4 R` and extrinsic
distance `≤ cm4Cor213HalfEpsilon C₀ * R` yield `½`-stability on `ℬ_R(p₁)`. -/
theorem cm4_same_surface_cor213_half_stable
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    [IsManifold 𝓘(ℂ,ℂ) ω M] [T2Space M] [SigmaCompactSpace M]
    [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)] [PreconnectedSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    {N : M → SurfaceEuclideanSpace}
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
    (hM : M ≃ₜ ℂ)
    (continuousN : Continuous N) (unit : ∀ q, ‖N q‖ = 1)
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (p₁ p₂ : M) {C₀ R : ℝ} (hR : 0 < R)
    (farIntrinsic : ENNReal.ofReal (4 * R) ≤ riemannianEDistOf g p₁ p₂)
    (compact₁ : IsCompact {q | riemannianEDistOf g p₁ q ≤ ENNReal.ofReal (2 * R)})
    (compact₂ : IsCompact {q | riemannianEDistOf g p₂ q ≤ ENNReal.ofReal (2 * R)})
    (proper₁ : IsClosed (range Y ∩ closedBall (Y p₁) (2 * R)))
    (proper₂ : IsClosed (range Y ∩ closedBall (Y p₂) (2 * R)))
    (curv₁ : ∀ q, riemannianEDistOf g p₁ q ≤ ENNReal.ofReal (2 * R) →
      -2 * surfaceGaussianCurvature g q ≤ C₀ / R ^ 2)
    (curv₂ : ∀ q, riemannianEDistOf g p₂ q ≤ ENNReal.ofReal (2 * R) →
      -2 * surfaceGaussianCurvature g q ≤ C₀ / R ^ 2)
    (close : ‖coordinateToEuclidean (Y p₂) - coordinateToEuclidean (Y p₁)‖ ≤
      cm4Cor213HalfEpsilon C₀ * R)
    {f : M → ℝ} (smoothf : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f) (compactf : HasCompactSupport f)
    (supportf : tsupport f ⊆ {q | riemannianEDistOf g p₁ q < ENNReal.ofReal R}) :
    0 ≤ intrinsicJacobiEnergy g (fun x => -2 * (1 / 2) * surfaceGaussianCurvature g x) f := by
  classical
  have : Nonempty M := ⟨p₁⟩
  set δ : ℝ := 1 / 2 with hδ_def
  have hδ : (0 : ℝ) < δ := by norm_num [hδ_def]
  set B₀ : ℝ := Real.sqrt (max C₀ 1) with hB₀def
  set B : ℝ := B₀ / R with hBdef
  set c_r : ℝ := cm4Cor213RadiusFactor C₀ with hcrdef
  set r : ℝ := c_r * R with hrdef
  set K : ℕ := cm4Cor213Steps C₀ with hKdef
  set θ : ℝ := cm2DeltaStabilityThreshold δ with hθdef
  set ρ₀ : ℝ := cm4Cor213HalfEpsilon C₀ * R with hρ₀def
  have hB₀pos : 0 < B₀ := Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  have hB₀sq : max C₀ 1 = B₀ ^ 2 := (Real.sq_sqrt (by positivity)).symm
  have hBpos : 0 < B := div_pos hB₀pos hR
  have hcrpos : 0 < c_r := cm4Cor213RadiusFactor_pos C₀
  have hcr200 : c_r ≤ 1 / 200 := min_le_left _ _
  have hcrB : c_r ≤ 1 / (1000 * B₀) := min_le_right _ _
  have hrpos : 0 < r := mul_pos hcrpos hR
  have hr200 : r ≤ R / 200 := by rw [hrdef]; nlinarith only [hcr200, hR]
  have hsmall5 : 200 * B * (5 * r) ≤ 1 := by
    have h1 : 200 * B * (5 * r) = 1000 * B₀ * c_r := by
      rw [hBdef, hrdef]; field_simp [hR.ne']; ring
    rw [h1]
    have h2 := mul_le_mul_of_nonneg_left hcrB (by positivity : 0 ≤ 1000 * B₀)
    have h3 : 1000 * B₀ * (1 / (1000 * B₀)) = 1 := by field_simp [hB₀pos.ne']
    linarith only [h2, h3]
  have hKpos : 0 < K := cm4Cor213Steps_pos C₀
  have hKreal : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hKpos
  have hstepK : R / (K : ℝ) < r / 80 := by
    have hceil : 80 / c_r < (K : ℝ) := by
      have h1 : 80 / c_r ≤ Nat.ceil (80 / c_r) := Nat.le_ceil _
      rw [hKdef]; unfold cm4Cor213Steps; push_cast; linarith only [h1]
    rw [div_lt_iff₀ hKreal, hrdef]
    have hmul := mul_lt_mul_of_pos_right hceil (by positivity : 0 < c_r * R / 80)
    have hsimp : 80 / c_r * (c_r * R / 80) = R := by field_simp [hcrpos.ne']
    linarith only [hmul, hsimp]
  have hCsPos : 0 < cm2HarnackStepFactor ^ K := pow_pos cm2HarnackStepFactor_pos K
  have hρ₀pos : 0 < ρ₀ := mul_pos (cm4Cor213HalfEpsilon_pos C₀) hR
  have hρFinalEq : cm2HarnackStepFactor ^ K * ρ₀ =
      r * min (min (1 / 120) (1 / (5 * (K : ℝ)))) (θ ^ 2 / 512) := by
    rw [hρ₀def, hrdef]; unfold cm4Cor213HalfEpsilon
    rw [← hcrdef, ← hKdef, ← hδ_def, ← hθdef]
    field_simp [hCsPos.ne']
  have hρMax : 120 * (cm2HarnackStepFactor ^ K * ρ₀) ≤ r := by
    rw [hρFinalEq]
    have h1 : min (min (1 / 120 : ℝ) (1 / (5 * (K : ℝ)))) (θ ^ 2 / 512) ≤ 1 / 120 :=
      (min_le_left _ _).trans (min_le_left _ _)
    nlinarith only [h1, hrpos]
  have hρTravel : (11 / 10) * (2 * (K : ℝ) * (cm2HarnackStepFactor ^ K * ρ₀)) ≤ r / 2 := by
    rw [hρFinalEq]
    have h1 : min (min (1 / 120 : ℝ) (1 / (5 * (K : ℝ)))) (θ ^ 2 / 512) ≤ 1 / (5 * (K : ℝ)) :=
      (min_le_left _ _).trans (min_le_right _ _)
    have h2 : (K : ℝ) * (r * min (min (1 / 120 : ℝ) (1 / (5 * (K : ℝ)))) (θ ^ 2 / 512)) ≤
        (K : ℝ) * (r * (1 / (5 * (K : ℝ)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hrpos.le) hKreal.le
    have h3 : (K : ℝ) * (r * (1 / (5 * (K : ℝ)))) = r / 5 := by field_simp [hKreal.ne']
    linarith only [h2, h3, hrpos]
  have hρMatched : cm2HarnackStepFactor ^ K * ρ₀ ≤ cm2MatchedSheetRho r δ := by
    rw [hρFinalEq]; unfold cm2MatchedSheetRho
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) hrpos.le
  -- Normal intrinsic balls of radius `2 * R` around `p₁` and `p₂`.
  have nonpos := minimal_nonpos_curv_sectional g smoothY isometric regular minimal
  have domain₁ : ∀ z ∈ ball (0 : ℂ) (2 * R), normalFrame g p₁ z ∈ expDomain g p₁ :=
    fun z hz => framed_exp_domain_of_compact_distance_ball g p₁ compact₁ hz
  have domain₂ : ∀ z ∈ ball (0 : ℂ) (2 * R), normalFrame g p₂ z ∈ expDomain g p₂ :=
    fun z hz => framed_exp_domain_of_compact_distance_ball g p₂ compact₂ hz
  have normal₁ : IsNormalIntrinsicBall g p₁ (2 * R) :=
    minimal_nonpos_curv_disk_normal_ball_of_plane g smoothY isometric regular minimal p₁ le_rfl
      compact₁ isOpen_univ ((Homeomorph.Set.univ M).trans hM) (subset_univ _)
  have normal₂ : IsNormalIntrinsicBall g p₂ (2 * R) :=
    minimal_nonpos_curv_disk_normal_ball_of_plane g smoothY isometric regular minimal p₂ le_rfl
      compact₂ isOpen_univ ((Homeomorph.Set.univ M).trans hM) (subset_univ _)
  -- Curvature scale `≤ B` on `ℬ̄_{2 R}(pᵢ)`.
  have hκ_of : ∀ {p₀ : M}
      (_ : ∀ q, riemannianEDistOf g p₀ q ≤ ENNReal.ofReal (2 * R) →
        -2 * surfaceGaussianCurvature g q ≤ C₀ / R ^ 2),
      ∀ q, riemannianEDistOf g p₀ q ≤ ENNReal.ofReal (2 * R) → surfaceCurvatureScale Y q ≤ B := by
    intro p₀ hcurv q hq
    have hK := minimal_nonpos_curv_scale_sq g smoothY isometric regular minimal q
    have hc := hcurv q hq
    have hsq : surfaceCurvatureScale Y q ^ 2 ≤ B ^ 2 := by
      rw [hBdef, div_pow, ← hB₀sq]
      have hdiv : C₀ / R ^ 2 ≤ max C₀ 1 / R ^ 2 :=
        div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg R)
      have hnn : 0 ≤ surfaceCurvatureScale Y q ^ 2 := sq_nonneg _
      linarith
    exact (sq_le_sq₀ (surfaceCurvatureScale_nonnegative Y q) hBpos.le).mp hsq
  have hκ₁ := hκ_of curv₁
  have hκ₂ := hκ_of curv₂
  -- Construct `5 * r`-sheets on `S₁ = ℬ_{3R/2}(p₁)` and `S₂ = ℬ_{3R/2}(p₂)`.
  let S₁ : Set M := {q | riemannianEDistOf g p₁ q < ENNReal.ofReal (3 / 2 * R)}
  let S₂ : Set M := {q | riemannianEDistOf g p₂ q < ENNReal.ofReal (3 / 2 * R)}
  have hGex : ∀ (p₀ : M),
      (∀ z ∈ ball (0 : ℂ) (2 * R), normalFrame g p₀ z ∈ expDomain g p₀) →
      IsNormalIntrinsicBall g p₀ (2 * R) →
      IsClosed (range Y ∩ closedBall (Y p₀) (2 * R)) →
      (∀ q, riemannianEDistOf g p₀ q ≤ ENNReal.ofReal (2 * R) → surfaceCurvatureScale Y q ≤ B) →
      ∀ q, riemannianEDistOf g p₀ q < ENNReal.ofReal (3 / 2 * R) →
        Nonempty (UniformTangentGraph Y N q B (5 * r)) := by
    intro p₀ dom₀ norm₀ prop₀ hκ₀ q hq
    have hq2 : riemannianEDistOf g p₀ q < ENNReal.ofReal (2 * R) :=
      lt_of_lt_of_le hq (ENNReal.ofReal_le_ofReal (by linarith only [hR]))
    obtain ⟨z, hz2, rfl⟩ := norm₀.surjective q hq2
    have hznorm : ‖z‖ < 3 / 2 * R := by
      have hd : riemannianEDistOf g p₀ (framedExpMap g p₀ z) < ENNReal.ofReal (3 / 2 * R) := hq
      rw [norm₀.distance z hz2] at hd
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hd
    have hextr := cm2_exponential_extrinsic_dist_le g smoothY isometric p₀ dom₀ hz2
    have hproperQ : IsClosed (range Y ∩ closedBall (Y (framedExpMap g p₀ z)) (R / 4)) := by
      have hsub : closedBall (Y (framedExpMap g p₀ z)) (R / 4) ⊆ closedBall (Y p₀) (2 * R) := by
        intro y hy
        rw [mem_closedBall] at hy ⊢
        have hd := cm2_dist_fin3_le_euclidean (Y (framedExpMap g p₀ z)) (Y p₀)
        have hextr' : dist (coordinateToEuclidean (Y (framedExpMap g p₀ z)))
            (coordinateToEuclidean (Y p₀)) ≤ ‖z‖ := by
          simpa [dist_eq_norm] using hextr
        have htri := dist_triangle y (Y (framedExpMap g p₀ z)) (Y p₀)
        linarith only [hy, hd, hextr', hznorm, htri, hR]
      have heq : range Y ∩ closedBall (Y (framedExpMap g p₀ z)) (R / 4) =
          (range Y ∩ closedBall (Y p₀) (2 * R)) ∩ closedBall (Y (framedExpMap g p₀ z)) (R / 4) := by
        ext y; constructor
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, hsub h2⟩, h2⟩
        · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
      rw [heq]; exact prop₀.inter isClosed_closedBall
    have hangle5 : 4 * B * (5 * r) ≤ 1 / 4 := by
      have heq : 4 * B * (5 * r) = 200 * B * (5 * r) / 50 := by ring
      linarith only [heq, hsmall5]
    refine cm2_intrinsic_ball_uniform_tangent_graph g embedded smoothY isometric regular
      minimal continuousN unit perpendicular (framedExpMap g p₀ z) (R := R / 4) (B := B)
      (r := 5 * r) (ρ₀ := R / 4) hBpos.le (by positivity) (by linarith only [hr200, hR])
      hangle5 ?_ hproperQ (by linarith only [hr200, hrpos, hR])
    intro q' hq'
    apply hκ₀
    have htri := riemannianEDistOf_triangle g p₀ (framedExpMap g p₀ z) q'
    refine (htri.trans (add_le_add (le_of_lt hq) hq')).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith only [hR])
  let G₁ : ∀ q ∈ S₁, UniformTangentGraph Y N q B (5 * r) :=
    fun q hq => Classical.choice (hGex p₁ domain₁ normal₁ proper₁ hκ₁ q hq)
  let G₂ : ∀ q ∈ S₂, UniformTangentGraph Y N q B (5 * r) :=
    fun q hq => Classical.choice (hGex p₂ domain₂ normal₂ proper₂ hκ₂ q hq)
  have hp₁in : p₁ ∈ S₁ := by
    show riemannianEDistOf g p₁ p₁ < _
    rw [riemannianEDistOf_self]; exact ENNReal.ofReal_pos.mpr (by positivity)
  have hp₂in : p₂ ∈ S₂ := by
    show riemannianEDistOf g p₂ p₂ < _
    rw [riemannianEDistOf_self]; exact ENNReal.ofReal_pos.mpr (by positivity)
  -- Localized disjointness of `5 * r`-sheets over `S₁` and `S₂` from `4 * R ≤ d_g(p₁, p₂)`!
  have hDisjSheets : ∀ (q₁ : M) (hq₁ : q₁ ∈ S₁) (q₂ : M) (hq₂ : q₂ ∈ S₂)
      (a : normalReferencePlane (N q₁)), a ∈ ball 0 (5 * r) →
      ∀ (b : normalReferencePlane (N q₂)), b ∈ ball 0 (5 * r) →
      Y ((G₁ q₁ hq₁).parameter a) ≠ Y ((G₂ q₂ hq₂).parameter b) := by
    intro q₁ hq₁ q₂ hq₂ a ha b hb heq
    have hqq : (G₁ q₁ hq₁).parameter a = (G₂ q₂ hq₂).parameter b := embedded.injective heq
    have hd₁ : riemannianEDistOf g q₁ ((G₁ q₁ hq₁).parameter a) ≤ ENNReal.ofReal (R / 2) := by
      have h1 := cm2_uniformTangentGraph_riemannianEDist_tight g embedded smoothY isometric regular
        perpendicular (G₁ q₁ hq₁) (unit q₁) hBpos.le hsmall5 ha
      have ha' : ‖a‖ < 5 * r := mem_ball_zero_iff.mp ha
      exact h1.trans (ENNReal.ofReal_le_ofReal (by linarith only [ha', hr200, hR]))
    have hd₂ : riemannianEDistOf g q₂ ((G₂ q₂ hq₂).parameter b) ≤ ENNReal.ofReal (R / 2) := by
      have h1 := cm2_uniformTangentGraph_riemannianEDist_tight g embedded smoothY isometric regular
        perpendicular (G₂ q₂ hq₂) (unit q₂) hBpos.le hsmall5 hb
      have hb' : ‖b‖ < 5 * r := mem_ball_zero_iff.mp hb
      exact h1.trans (ENNReal.ofReal_le_ofReal (by linarith only [hb', hr200, hR]))
    have hp₁m : riemannianEDistOf g p₁ ((G₁ q₁ hq₁).parameter a) < ENNReal.ofReal (2 * R) := by
      have htri := riemannianEDistOf_triangle g p₁ q₁ ((G₁ q₁ hq₁).parameter a)
      have hadd : riemannianEDistOf g p₁ q₁ + riemannianEDistOf g q₁ ((G₁ q₁ hq₁).parameter a) <
          ENNReal.ofReal (3 / 2 * R) + ENNReal.ofReal (R / 2) :=
        lt_of_le_of_lt (add_le_add le_rfl hd₁) (ENNReal.add_lt_add_right ENNReal.ofReal_ne_top hq₁)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        show 3 / 2 * R + R / 2 = 2 * R by ring] at hadd
      exact lt_of_le_of_lt htri hadd
    have hp₂m : riemannianEDistOf g p₂ ((G₁ q₁ hq₁).parameter a) < ENNReal.ofReal (2 * R) := by
      rw [hqq]
      have htri := riemannianEDistOf_triangle g p₂ q₂ ((G₂ q₂ hq₂).parameter b)
      have hadd : riemannianEDistOf g p₂ q₂ + riemannianEDistOf g q₂ ((G₂ q₂ hq₂).parameter b) <
          ENNReal.ofReal (3 / 2 * R) + ENNReal.ofReal (R / 2) :=
        lt_of_le_of_lt (add_le_add le_rfl hd₂) (ENNReal.add_lt_add_right ENNReal.ofReal_ne_top hq₂)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        show 3 / 2 * R + R / 2 = 2 * R by ring] at hadd
      exact lt_of_le_of_lt htri hadd
    have htri := riemannianEDistOf_triangle g p₁ ((G₁ q₁ hq₁).parameter a) p₂
    rw [riemannianEDistOf_comm g ((G₁ q₁ hq₁).parameter a) p₂] at htri
    have hsum := ENNReal.add_lt_add hp₁m hp₂m
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      show 2 * R + 2 * R = 4 * R by ring] at hsum
    exact not_lt_of_ge farIntrinsic (lt_of_le_of_lt htri hsum)
  -- Radial Harnack sheet lift over `ball (0 : ℂ) R`.
  obtain ⟨L, hLCont, hLIn, _, hLClose, _⟩ :=
    cm2_radial_sheet_lift g g embedded embedded smoothY smoothY isometric isometric
      regular regular minimal minimal continuousN unit unit perpendicular perpendicular
      p₁ p₂ hR hBpos.le hrpos hsmall5 hρ₀pos.le domain₁ K hKpos hstepK hρMax hρTravel S₁ S₂
      (fun q hq => lt_of_lt_of_le hq (ENNReal.ofReal_le_ofReal (by linarith only [hR])))
      (fun q hq => lt_of_lt_of_le hq (ENNReal.ofReal_le_ofReal (by linarith only [hR, hr200])))
      G₁ G₂
      (fun q₁ hq₁ q₂ hq₂ _ _ a ha b hb =>
        hDisjSheets q₁ hq₁ q₂ hq₂ a ha b (ball_subset_ball (by linarith only [hrpos]) hb))
      hp₁in hp₂in close
      (fun a ha b hb =>
        hDisjSheets p₁ hp₁in p₂ hp₂in a ha b (ball_subset_ball (by linarith only [hrpos]) hb))
  -- Cover compact `ℬ̄_R(p₁)` by a single conformal harmonic disk `(X, ball 0 1)`.
  have hcompR : IsCompact {q | riemannianEDistOf g p₁ q ≤ ENNReal.ofReal R} :=
    compact₁.of_isClosed_subset (intrinsic_surface_closed_ball_isClosed g p₁ hR.le)
      fun q hq => hq.trans (ENNReal.ofReal_le_ofReal (by linarith only [hR]))
  obtain ⟨X, hXdata, hinjX, honY, hcoverK⟩ := minimal_surface_conformal_disk_cover embedded regular
    minimal conformalAtlas hM hcompR
  have hXan : ∀ z ∈ ball (0 : ℂ) 1, AnalyticAt ℝ X z := fun z hz =>
    analyticAt_pi_iff.mpr fun j => _root_.HarmonicAt.analyticAt ((hXdata z hz).1 j)
  let D : TopologicalSpace.Opens ℂ := ⟨ball (0 : ℂ) 1, isOpen_ball⟩
  obtain ⟨Φ, hΦsrc, hYΦ, hisoΦ⟩ := cm2_conformal_disk_partialDiffeomorph g embedded smoothY
    isometric regular D honY (fun z hz => (hXan z hz).contDiffAt) (fun z hz => (hXdata z hz).2.2) hinjX
  let Uexp : TopologicalSpace.Opens ℂ := ⟨ball (0 : ℂ) (2 * R), isOpen_ball⟩
  have hlocExp : IsLocalDiffeomorphOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (framedExpMap g p₁) Uexp :=
    (finite_exponential_metric_data g p₁ isOpen_ball domain₁ nonpos).2.2.2.2
  let Echart := injectiveLocalPartialChart Uexp hlocExp normal₁.injective
  let B_open : Set M := {q | riemannianEDistOf g p₁ q < ENNReal.ofReal R}
  have hBopenEq : B_open = framedExpMap g p₁ '' ball (0 : ℂ) R := by
    ext q; constructor
    · intro hq
      have hq2 : riemannianEDistOf g p₁ q < ENNReal.ofReal (2 * R) :=
        lt_of_lt_of_le hq (ENNReal.ofReal_le_ofReal (by linarith only [hR]))
      obtain ⟨z, hz2, rfl⟩ := normal₁.surjective q hq2
      refine ⟨z, mem_ball_zero_iff.mpr ?_, rfl⟩
      have hd : riemannianEDistOf g p₁ (framedExpMap g p₁ z) < ENNReal.ofReal R := hq
      rw [normal₁.distance z hz2] at hd
      exact (ENNReal.ofReal_lt_ofReal_iff hR).mp hd
    · rintro ⟨z, hz, rfl⟩
      have hz2 : z ∈ ball (0 : ℂ) (2 * R) := ball_subset_ball (by linarith only [hR]) hz
      show riemannianEDistOf g p₁ (framedExpMap g p₁ z) < ENNReal.ofReal R
      rw [normal₁.distance z hz2]
      exact (ENNReal.ofReal_lt_ofReal_iff hR).mpr (mem_ball_zero_iff.mp hz)
  have hBopen_isOpen : IsOpen B_open := by
    rw [hBopenEq, ← injectiveLocalPartialChart_coe Uexp hlocExp normal₁.injective]
    have hsub : ball (0 : ℂ) R ⊆ Echart.source := by
      rw [injectiveLocalPartialChart_source]; exact ball_subset_ball (by linarith only [hR])
    exact (Echart.toOpenPartialHomeomorph.isOpen_image_iff_of_subset_source hsub).mpr isOpen_ball
  have hBopen_sub_tgt : B_open ⊆ Φ.target := by
    intro q hq
    have hqle : q ∈ {x | riemannianEDistOf g p₁ x ≤ ENNReal.ofReal R} :=
      le_of_lt (show riemannianEDistOf g p₁ q < ENNReal.ofReal R from hq)
    obtain ⟨w, hw, hwY⟩ := hcoverK q hqle
    have hΦw : Φ w = q := embedded.injective ((hYΦ w hw).trans hwY)
    rw [← hΦw]
    exact Φ.map_source (by rw [hΦsrc]; exact hw)
  have hBopen_conn : IsPreconnected B_open := by
    rw [hBopenEq]
    have hcont : ContinuousOn (framedExpMap g p₁) (ball (0 : ℂ) R) :=
      fun z hz => (contMDiffAt_framedExpMap g p₁
        (domain₁ z (ball_subset_ball (by linarith only [hR]) hz))).continuousAt.continuousWithinAt
    exact (convex_ball (0 : ℂ) R).isPreconnected.image _ hcont
  let Ωset : Set ℂ := Φ.source ∩ Φ ⁻¹' B_open
  have hΩopen : IsOpen Ωset :=
    Φ.toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage Φ.open_source hBopen_isOpen
  let Ω : TopologicalSpace.Opens ℂ := ⟨Ωset, hΩopen⟩
  have hΩsubD : (Ω : Set ℂ) ⊆ D := by rw [← hΦsrc]; exact inter_subset_left
  have hΩeqImg : Ωset = Φ.symm '' B_open := by
    ext z; constructor
    · rintro ⟨hzs, hzB⟩; exact ⟨Φ z, hzB, Φ.left_inv hzs⟩
    · rintro ⟨q, hqB, rfl⟩
      have hqt := hBopen_sub_tgt hqB
      refine ⟨Φ.map_target hqt, ?_⟩
      have hri : Φ (Φ.symm q) = q := Φ.right_inv hqt
      change Φ (Φ.symm q) ∈ B_open
      rw [hri]; exact hqB
  have hΩconn : IsPreconnected (Ω : Set ℂ) := by
    change IsPreconnected Ωset
    rw [hΩeqImg]
    exact hBopen_conn.image _ (Φ.toOpenPartialHomeomorph.continuousOn_symm.mono hBopen_sub_tgt)
  have hΦimgΩ : Φ '' (Ω : Set ℂ) = B_open := by
    ext q; constructor
    · rintro ⟨z, ⟨_, hzB⟩, rfl⟩; exact hzB
    · intro hqB
      have hqt := hBopen_sub_tgt hqB
      refine ⟨Φ.symm q, ⟨Φ.map_target hqt, ?_⟩, Φ.right_inv hqt⟩
      have hri : Φ (Φ.symm q) = q := Φ.right_inv hqt
      change Φ (Φ.symm q) ∈ B_open
      rw [hri]; exact hqB
  let matchMap : ℂ → M := fun z => L (Echart.symm (Φ z))
  have hEinvMem : ∀ z ∈ Ω, Echart.symm (Φ z) ∈ ball (0 : ℂ) R ∧
      framedExpMap g p₁ (Echart.symm (Φ z)) = Φ z := fun z hz => by
    have hB : Φ z ∈ B_open := hz.2
    rw [hBopenEq] at hB
    obtain ⟨w, hwR, hwEq⟩ := hB
    have hwSrc : w ∈ Echart.source := by
      rw [injectiveLocalPartialChart_source]; exact ball_subset_ball (by linarith only [hR]) hwR
    have hsymm : Echart.symm (Φ z) = w := by rw [← hwEq]; exact Echart.left_inv hwSrc
    rw [hsymm]; exact ⟨hwR, hwEq⟩
  have hmatchCont : ContinuousOn matchMap Ω := by
    have hΦsubEtgt : Φ '' (Ω : Set ℂ) ⊆ Echart.target := by
      rw [hΦimgΩ, hBopenEq]
      rintro _ ⟨w, hwR, rfl⟩
      exact Echart.map_source (by
        rw [injectiveLocalPartialChart_source]; exact ball_subset_ball (by linarith only [hR]) hwR)
    have hEcomp : ContinuousOn (fun z => Echart.symm (Φ z)) Ω :=
      Echart.toOpenPartialHomeomorph.continuousOn_symm.comp
        (Φ.toOpenPartialHomeomorph.continuousOn.mono inter_subset_left) fun z hz =>
          hΦsubEtgt ⟨z, hz, rfl⟩
    exact hLCont.comp hEcomp fun z hz => (hEinvMem z hz).1
  have hΦinS₁ : ∀ z ∈ Ω, Φ z ∈ S₁ := fun z hz =>
    lt_of_lt_of_le hz.2 (ENNReal.ofReal_le_ofReal (by linarith only [hR]))
  have hmatchInS₂ : ∀ z ∈ Ω, matchMap z ∈ S₂ := fun z hz => hLIn _ (hEinvMem z hz).1
  have hRaw := cm2_matched_sheet_normal_graph_delta_stable g embedded embedded smoothY isometric
    regular regular minimal minimal unit unit perpendicular perpendicular Ω hΩconn Φ
    inter_subset_left (fun z hz => hYΦ z (hΩsubD hz)) (fun z hz => hXan z (hΩsubD hz))
    (fun z hz => (hXdata z (hΩsubD hz)).2.1) (fun z hz => (hXdata z (hΩsubD hz)).2.2)
    (hinjX.mono hΩsubD) (fun z hz => hisoΦ z (hΩsubD hz)) hBpos.le hrpos hδ
    (by linarith only [hsmall5])
    (fun z hz => hκ₁ (Φ z) (le_of_lt (lt_of_lt_of_le hz.2 (ENNReal.ofReal_le_ofReal (by linarith only [hR])))))
    matchMap hmatchCont
    (fun z hz => (G₁ (Φ z) (hΦinS₁ z hz)).restrict (show r ≤ 5 * r by linarith only [hrpos]))
    (fun z hz => (G₂ (matchMap z) (hmatchInS₂ z hz)).restrict (show r ≤ 5 * r by linarith only [hrpos]))
    (fun z hz a ha b hb =>
      hDisjSheets (Φ z) (hΦinS₁ z hz) (matchMap z) (hmatchInS₂ z hz)
        a (ball_subset_ball (by linarith only [hrpos]) ha)
        b (ball_subset_ball (by linarith only [hrpos]) hb))
    (fun z hz => by
      have hcl := hLClose (Echart.symm (Φ z)) (hEinvMem z hz).1
      rw [(hEinvMem z hz).2] at hcl
      exact hcl.trans hρMatched)
    smoothf compactf (by rw [hΦimgΩ]; exact supportf)
  simpa only [hδ_def, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using hRaw

/-! ## 3. Boundary sphere separation for a `½`-stable ball (`B_{4R₀}(z) ∩ ∂ℬ_{5R₀}(z) = ∅`) -/

/-- If `ℬ_{R_stab(R₀)}(z)` is `½`-stable, then every `w` at intrinsic distance `5 R₀` from `z`
lies at extrinsic distance `> 4 R₀` from `z`. -/
theorem cm4_half_stable_boundary_sphere_separation
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)] [PreconnectedSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    {N : M → SurfaceEuclideanSpace}
    (embedded : IsEmbedding Y)
    (smoothY : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (q : M) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q w⟫ =
        g.inner q v w)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (continuousN : Continuous N) (unit : ∀ q, ‖N q‖ = 1)
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (z : M) {R₀ : ℝ} (hR₀ : 0 < R₀)
    (compact : IsCompact {q | riemannianEDistOf g z q ≤ ENNReal.ofReal (cm4LemmaII21StabRadius R₀)})
    (proper : IsClosed (range Y ∩ closedBall (Y z) (60 * R₀)))
    (halfStable : ∀ f : M → ℝ, ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f →
      tsupport f ⊆ {q | riemannianEDistOf g z q < ENNReal.ofReal (cm4LemmaII21StabRadius R₀)} →
      0 ≤ intrinsicJacobiEnergy g (fun x => -2 * (1 / 2) * surfaceGaussianCurvature g x) f)
    {w : M} (hw : riemannianEDistOf g z w = ENNReal.ofReal (5 * R₀)) :
    4 * R₀ < dist (coordinateToEuclidean (Y w)) (coordinateToEuclidean (Y z)) := by
  have nonpos := minimal_nonpos_curv_sectional g smoothY isometric regular minimal
  set C_sc : ℝ := max universalWeightedStableCurvatureConstant 0 with hCsc_def
  set ρ_sc : ℝ := 144000 * (C_sc + 1) * R₀ with hρsc_def
  have hCnn : 0 ≤ C_sc := le_max_right _ _
  have hCle : universalWeightedStableCurvatureConstant ≤ C_sc := le_max_left _ _
  have hρsc_pos : 0 < ρ_sc := by rw [hρsc_def]; positivity
  have hRstab_eq : cm4LemmaII21StabRadius R₀ = 24 * R₀ + ρ_sc := by
    unfold cm4LemmaII21StabRadius cm4HalfStableFactor
    rw [hρsc_def, hCsc_def]; ring
  set B : ℝ := 1 / (6000 * R₀) with hB_def
  have hBpos : 0 < B := by rw [hB_def]; positivity
  -- Step 1: `[Sc]` gives `surfaceCurvatureScale Y q ≤ B` for every `q ∈ ℬ̄_{24 R₀}(z)`.
  have hCurv24 : ∀ q, riemannianEDistOf g z q ≤ ENNReal.ofReal (24 * R₀) →
      surfaceCurvatureScale Y q ≤ B := by
    intro q hq
    have hρ_half : 0 < ρ_sc / 2 := by positivity
    have hSub : {x | riemannianEDistOf g q x ≤ ENNReal.ofReal (ρ_sc / 2)} ⊆
        {x | riemannianEDistOf g z x < ENNReal.ofReal (cm4LemmaII21StabRadius R₀)} := by
      intro x hx
      have htri := riemannianEDistOf_triangle g z q x
      have hle := htri.trans (add_le_add hq hx)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at hle
      exact lt_of_le_of_lt hle ((ENNReal.ofReal_lt_ofReal_iff (cm4LemmaII21StabRadius_pos hR₀)).mpr
        (by linarith only [hRstab_eq, hρsc_pos]))
    have hCompQ : IsCompact {x | riemannianEDistOf g q x ≤ ENNReal.ofReal (ρ_sc / 2)} :=
      compact.of_isClosed_subset (intrinsic_surface_closed_ball_isClosed g q hρ_half.le)
        (fun x hx => le_of_lt (show riemannianEDistOf g z x < _ from hSub hx))
    have hsc := almost_flat_scale_local_weighted_curvature g smoothY isometric regular minimal
      nonpos le_rfl halfStable q hρ_half hCompQ hSub
    have h1 : (ρ_sc / 2) * surfaceCurvatureScale Y q ≤ 12 * (C_sc + 1) := by
      linarith only [hsc, hCle]
    have h2 : (ρ_sc / 2) * B = 12 * (C_sc + 1) := by
      rw [hρsc_def, hB_def]; field_simp [hR₀.ne']; ring
    exact le_of_mul_le_mul_left (by linarith only [h1, h2]) hρ_half
  -- Step 2: Construct a flat tangent graph `G` of radius `6 * R₀` around `z`.
  have hSmall : 200 * B * (6 * R₀) ≤ 1 := by
    rw [hB_def]; field_simp [hR₀.ne']; norm_num
  have hAngle : 4 * B * (6 * R₀) ≤ 1 / 4 := by
    rw [hB_def]; field_simp [hR₀.ne']; norm_num
  obtain ⟨G⟩ := cm2_intrinsic_ball_uniform_tangent_graph g embedded smoothY isometric regular
    minimal continuousN unit perpendicular z (R := 24 * R₀) (B := B) (r := 6 * R₀) (ρ₀ := 60 * R₀)
    hBpos.le (by positivity) (by linarith only [hR₀]) hAngle hCurv24 proper (by linarith only [hR₀])
  -- Step 3: `w ∈ ∂ℬ_{5 R₀}(z)` lies on `G`, and `5 R₀ ≤ (11 / 10) * ‖a‖ ≤ (11 / 10) * dist (X w) (X z)`.
  have hw_lt : riemannianEDistOf g z w < ENNReal.ofReal (11 / 2 * R₀) := by
    rw [hw]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith only [hR₀])
  obtain ⟨a, ha, haw⟩ := cm2_intrinsic_ball_on_sheet g embedded smoothY isometric regular G (unit z)
    (by positivity : (0 : ℝ) < 11 / 2 * R₀) (by linarith only [hR₀]) hw_lt
  have ha6 : a ∈ ball (0 : normalReferencePlane (N z)) (6 * R₀) :=
    ball_subset_ball (by linarith only [hR₀]) ha
  have htight := cm2_uniformTangentGraph_riemannianEDist_tight g embedded smoothY isometric regular
    perpendicular G (unit z) hBpos.le hSmall ha6
  rw [haw, hw] at htight
  have h5_le : 5 * R₀ ≤ (11 / 10) * ‖a‖ :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp htight
  have ha_proj : a = (normalReferencePlane (N z)).orthogonalProjectionOnto
      (coordinateToEuclidean (Y w) - coordinateToEuclidean (Y z)) := by
    rw [← haw]
    exact (G.projection a ha6).symm
  have ha_le : ‖a‖ ≤ dist (coordinateToEuclidean (Y w)) (coordinateToEuclidean (Y z)) := by
    rw [ha_proj, dist_eq_norm]
    exact (normalReferencePlane (N z)).norm_orthogonalProjectionOnto_apply_le _
  linarith only [h5_le, ha_le, hR₀]

/-! ## 4. CM IV Lemma II.2.1 (chord-arc bound on embedded minimal disks) -/

/-- **CM IV Lemma II.2.1 (Node D7)**: on a conformal embedded minimal disk `(M, g, Y)` (`M ≃ₜ ℂ`)
with `surfaceCurvatureScale Y q ≤ K₀` on `ℬ̄_{R₁}(p₀)` (`R₁ = cm4LemmaII21Radius K₀ R₀`),
every point of the extrinsic ball component `Σ_{p₀, R₀}` lies strictly inside `ℬ_{R₁}(p₀)`. -/
theorem cm4_lemma_II_2_1_chord_arc
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    [IsManifold 𝓘(ℂ,ℂ) ω M] [T2Space M] [SigmaCompactSpace M]
    [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)] [PreconnectedSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    {N : M → SurfaceEuclideanSpace}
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
    (hM : M ≃ₜ ℂ)
    (continuousN : Continuous N) (unit : ∀ q, ‖N q‖ = 1)
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (p₀ : M) {K₀ R₀ : ℝ} (hK₀ : 0 < K₀) (hR₀ : 0 < R₀)
    (compact : IsCompact {q | riemannianEDistOf g p₀ q ≤ ENNReal.ofReal (cm4LemmaII21Radius K₀ R₀)})
    (proper : ∀ q, riemannianEDistOf g p₀ q ≤ ENNReal.ofReal (cm4LemmaII21Radius K₀ R₀) →
      IsClosed (range Y ∩ closedBall (Y q) (2 * cm4LemmaII21StabRadius R₀)))
    (curv : ∀ q, riemannianEDistOf g p₀ q ≤ ENNReal.ofReal (cm4LemmaII21Radius K₀ R₀) →
      surfaceCurvatureScale Y q ≤ K₀) :
    ∀ q ∈ connectedComponentIn ((coordinateToEuclidean ∘ Y) ⁻¹'
      ball (coordinateToEuclidean (Y p₀)) R₀) p₀,
      riemannianEDistOf g p₀ q < ENNReal.ofReal (cm4LemmaII21Radius K₀ R₀) := by
  classical
  let instMetric : MetricSpace M := intrinsicSurfaceMetric g
  let X : M → SurfaceEuclideanSpace := coordinateToEuclidean ∘ Y
  set C_hs : ℝ := cm4HalfStableFactor with hChs_def
  set R_s : ℝ := cm4LemmaII21StabRadius R₀ with hRs_def
  set C₀ : ℝ := cm4LemmaII21CurvBudget K₀ R₀ with hC₀_def
  set ε_p : ℝ := cm4LemmaII21PackEps K₀ R₀ with hεp_def
  set n : ℕ := thinSlabPackingCard R₀ ε_p with hn_def
  set R₁ : ℝ := cm4LemmaII21Radius K₀ R₀ with hR₁_def
  have hChs_ge : 288048 ≤ C_hs := cm4HalfStableFactor_gt_288048
  have hRs_pos : 0 < R_s := cm4LemmaII21StabRadius_pos hR₀
  have h2Rs : 2 * R_s = C_hs * R₀ := by rw [hRs_def, hChs_def]; unfold cm4LemmaII21StabRadius; ring
  have hεp_pos : 0 < ε_p := cm4LemmaII21PackEps_pos K₀ hR₀
  have hR₁_pos : 0 < R₁ := cm4LemmaII21Radius_pos K₀ hR₀
  have hR₁_eq : R₁ = (3 * (n : ℝ) + 2) * C_hs * R₀ := by
    rw [hR₁_def, hn_def, hεp_def, hChs_def]; rfl
  have hdist_edist : ∀ a b : M, ENNReal.ofReal (dist a b) = riemannianEDistOf g a b := fun a b => by
    rw [← edist_dist, intrinsicSurfaceMetric_edist]
  have hdist_eq_toReal : ∀ a b : M, dist a b = (riemannianEDistOf g a b).toReal := fun a b => by
    rw [← hdist_edist a b, ENNReal.toReal_ofReal dist_nonneg]
  -- Path-connectedness of `U := connectedComponentIn (X ⁻¹' ball (X p₀) R₀) p₀` via `hM : M ≃ₜ ℂ`.
  let W : Set M := X ⁻¹' ball (X p₀) R₀
  have hWopen : IsOpen W := isOpen_ball.preimage (coordinateToEuclidean.continuous.comp embedded.continuous)
  have hp₀W : p₀ ∈ W := mem_ball_self hR₀
  let U : Set M := connectedComponentIn W p₀
  have hUconn : IsConnected U := ⟨⟨p₀, mem_connectedComponentIn hp₀W⟩, isPreconnected_connectedComponentIn⟩
  have hUsub : U ⊆ W := connectedComponentIn_subset W p₀
  have hUopen : IsOpen U := by
    have hVopen : IsOpen (hM '' W) := hM.isOpenMap W hWopen
    have himg : hM '' U = connectedComponentIn (hM '' W) (hM p₀) :=
      Homeomorph.image_connectedComponentIn hM hp₀W
    have hcomp_open : IsOpen (connectedComponentIn (hM '' W) (hM p₀)) :=
      hVopen.connectedComponentIn
    have hpre : U = hM ⁻¹' (hM '' U) := (hM.injective.preimage_image U).symm
    rw [hpre, himg]
    exact hcomp_open.preimage hM.continuous
  intro q hqU
  by_contra hnotlt
  have hge : ENNReal.ofReal R₁ ≤ riemannianEDistOf g p₀ q := not_lt.mp hnotlt
  have hdist_q : R₁ ≤ dist p₀ q := by
    rw [← hdist_edist] at hge
    exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp hge
  -- Connect `p₀` to `q` by a continuous curve `γ : Icc 0 1 → U` via `hM : M ≃ₜ ℂ`.
  have hU_path : IsPathConnected (hM '' U) :=
    (hM.isOpenMap U hUopen).isConnected_iff_isPathConnected.mp (hUconn.image hM hM.continuous.continuousOn)
  obtain ⟨γC, hγC⟩ := hU_path.joinedIn (hM p₀) ⟨p₀, mem_connectedComponentIn hp₀W, rfl⟩
    (hM q) ⟨q, hqU, rfl⟩
  let σ : ℝ → M := fun t => hM.symm (γC (projIcc 0 1 zero_le_one t))
  have hσ_cont : Continuous σ :=
    hM.symm.continuous.comp (γC.continuous.comp continuous_projIcc)
  have hσ0 : σ 0 = p₀ := by
    simp [σ, projIcc_left, γC.source]
  have hσ1 : σ 1 = q := by
    simp [σ, projIcc_right, γC.target]
  have hσU : ∀ t ∈ Icc (0 : ℝ) 1, σ t ∈ U := by
    intro t ht
    have hmem : γC (projIcc 0 1 zero_le_one t) ∈ hM '' U := hγC _
    obtain ⟨m, hmU, hmeq⟩ := hmem
    have : σ t = m := by dsimp [σ]; rw [← hmeq, hM.symm_apply_apply]
    rwa [this]
  have hσBall : ∀ t ∈ Icc (0 : ℝ) 1, X (σ t) ∈ ball (X p₀) R₀ :=
    fun t ht => hUsub (hσU t ht)
  -- Pick `n` points `z_i = σ(t_i)` at intrinsic distances `d_i = (3i + 1) C_hs R₀` from `p₀`.
  let dVal : Fin n → ℝ := fun i => (3 * (i.1 : ℝ) + 1) * C_hs * R₀
  have hdVal_bounds : ∀ i : Fin n, 0 < dVal i ∧ dVal i + C_hs * R₀ ≤ R₁ := by
    intro i
    have hi_lt : (i.1 : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast i.2
    have hChs_pos : 0 < C_hs * R₀ := by nlinarith only [hChs_ge, hR₀]
    constructor
    · dsimp [dVal]; positivity
    · dsimp [dVal]; rw [hR₁_eq]; nlinarith only [hi_lt, hChs_pos]
  have hex_ti : ∀ i : Fin n, ∃ t ∈ Icc (0 : ℝ) 1, dist p₀ (σ t) = dVal i := by
    intro i
    have hcont : ContinuousOn (fun t => dist p₀ (σ t)) (Icc 0 1) :=
      (continuous_const.dist hσ_cont).continuousOn
    have hmem : dVal i ∈ Icc (dist p₀ (σ 0)) (dist p₀ (σ 1)) := by
      rw [hσ0, hσ1, dist_self]
      have ⟨hpos, hle⟩ := hdVal_bounds i
      have hChs_pos : 0 < C_hs * R₀ := by nlinarith only [hChs_ge, hR₀]
      exact ⟨hpos.le, by linarith only [hle, hdist_q, hChs_pos]⟩
    exact intermediate_value_Icc zero_le_one hcont hmem
  choose t_pt ht_mem ht_dist using hex_ti
  let z : Fin n → M := fun i => σ (t_pt i)
  -- Pigeonhole packing in `ball (X p₀) R₀ ⊂ SurfaceEuclideanSpace` yields `i₁ ≠ i₂` with `dist (X z_{i₁}) (X z_{i₂}) < ε_p`.
  obtain ⟨i₁, i₂, hne, hclose⟩ := thin_slab_euclidean_packing_pigeonhole hR₀ hεp_pos
    (fun i => X (z i)) (fun i => hσBall (t_pt i) (ht_mem i))
  -- Intrinsic separation `4 * R_s ≤ d_g(z i₁, z i₂)`.
  have hfar : ENNReal.ofReal (4 * R_s) ≤ riemannianEDistOf g (z i₁) (z i₂) := by
    rw [← hdist_edist]
    refine ENNReal.ofReal_le_ofReal ?_
    have hChs_pos : 0 < C_hs * R₀ := by nlinarith only [hChs_ge, hR₀]
    have hdiff : 3 * C_hs * R₀ ≤ |dVal i₁ - dVal i₂| := by
      have hne_nat : i₁.1 ≠ i₂.1 := fun h => hne (Fin.ext h)
      rcases lt_or_gt_of_ne hne_nat with hlt | hgt
      · have h1 : (i₁.1 : ℝ) + 1 ≤ (i₂.1 : ℝ) := by exact_mod_cast hlt
        have h2 : 3 * C_hs * R₀ ≤ dVal i₂ - dVal i₁ := by dsimp [dVal]; nlinarith only [h1, hChs_pos]
        rw [abs_sub_comm, abs_of_nonneg (by linarith only [h2, hChs_pos])]
        exact h2
      · have h1 : (i₂.1 : ℝ) + 1 ≤ (i₁.1 : ℝ) := by exact_mod_cast hgt
        have h2 : 3 * C_hs * R₀ ≤ dVal i₁ - dVal i₂ := by dsimp [dVal]; nlinarith only [h1, hChs_pos]
        rw [abs_of_nonneg (by linarith only [h2, hChs_pos])]
        exact h2
    have htri1 := dist_triangle p₀ (z i₁) (z i₂)
    have htri2 := dist_triangle p₀ (z i₂) (z i₁)
    rw [dist_comm (z i₂) (z i₁)] at htri2
    have hle_abs : |dist p₀ (z i₁) - dist p₀ (z i₂)| ≤ dist (z i₁) (z i₂) :=
      abs_sub_le_iff.mpr ⟨by linarith only [htri2], by linarith only [htri1]⟩
    rw [ht_dist i₁, ht_dist i₂] at hle_abs
    linarith only [hdiff, hle_abs, h2Rs, hChs_pos]
  -- Helper: `ℬ̄_{2 R_s}(z i) ⊆ ℬ̄_{R₁}(p₀)` for any `i`, giving compactness, properness, and curvature bound.
  have hBallSub : ∀ i : Fin n,
      {x | riemannianEDistOf g (z i) x ≤ ENNReal.ofReal (2 * R_s)} ⊆
        {x | riemannianEDistOf g p₀ x ≤ ENNReal.ofReal R₁} := by
    intro i x hx
    have htri := riemannianEDistOf_triangle g p₀ (z i) x
    have h1 : riemannianEDistOf g p₀ (z i) = ENNReal.ofReal (dVal i) := by
      rw [← hdist_edist, ht_dist i]
    have hle := htri.trans (add_le_add (le_of_eq h1) hx)
    rw [← ENNReal.ofReal_add (hdVal_bounds i).1.le (by positivity), h2Rs] at hle
    exact hle.trans (ENNReal.ofReal_le_ofReal (hdVal_bounds i).2)
  have hCompZ : ∀ i : Fin n, IsCompact {x | riemannianEDistOf g (z i) x ≤ ENNReal.ofReal (2 * R_s)} :=
    fun i => compact.of_isClosed_subset (intrinsic_surface_closed_ball_isClosed g (z i) (by positivity))
      (hBallSub i)
  have hPropZ : ∀ i : Fin n, IsClosed (range Y ∩ closedBall (Y (z i)) (2 * R_s)) := fun i =>
    proper (z i) (hBallSub i (by
      show riemannianEDistOf g (z i) (z i) ≤ ENNReal.ofReal (2 * R_s)
      rw [riemannianEDistOf_self]; exact bot_le))
  have hCurvZ : ∀ i : Fin n, ∀ x, riemannianEDistOf g (z i) x ≤ ENNReal.ofReal (2 * R_s) →
      -2 * surfaceGaussianCurvature g x ≤ C₀ / R_s ^ 2 := by
    intro i x hx
    have hκ : surfaceCurvatureScale Y x ≤ K₀ := curv x (hBallSub i hx)
    have hK := minimal_nonpos_curv_scale_sq g smoothY isometric regular minimal x
    have hsq : surfaceCurvatureScale Y x ^ 2 ≤ K₀ ^ 2 :=
      pow_le_pow_left₀ (surfaceCurvatureScale_nonnegative Y x) hκ 2
    have hC₀_eq : C₀ / R_s ^ 2 = 2 * K₀ ^ 2 := by
      rw [hC₀_def]; unfold cm4LemmaII21CurvBudget; rw [← hRs_def]; field_simp [hRs_pos.ne']
    rw [hC₀_eq]
    linarith only [hK, hsq]
  -- Same-surface CM II Corollary 2.13 gives `½`-stability on `ℬ_{R_s}(z i₁)`.
  have hCloseNorm : ‖X (z i₂) - X (z i₁)‖ ≤ cm4Cor213HalfEpsilon C₀ * R_s := by
    rw [← dist_eq_norm, dist_comm]
    exact hclose.le
  have hHalfStable : ∀ f : M → ℝ, ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f →
      tsupport f ⊆ {x | riemannianEDistOf g (z i₁) x < ENNReal.ofReal R_s} →
      0 ≤ intrinsicJacobiEnergy g (fun x => -2 * (1 / 2) * surfaceGaussianCurvature g x) f :=
    fun _ hf hc hs => cm4_same_surface_cor213_half_stable g embedded smoothY isometric regular
      minimal conformalAtlas hM continuousN unit perpendicular (z i₁) (z i₂) hRs_pos hfar
      (hCompZ i₁) (hCompZ i₂) (hPropZ i₁) (hPropZ i₂) (hCurvZ i₁) (hCurvZ i₂) hCloseNorm hf hc hs
  -- Apply IVT along `σ` on `[0, t_pt i₁]` to find `w = σ(t*) ∈ U` with `d_g(z i₁, w) = 5 * R₀`.
  have h5_le_d : 5 * R₀ ≤ dist (z i₁) (σ 0) := by
    rw [hσ0, dist_comm, ht_dist i₁]
    have hChs_pos : 0 < C_hs * R₀ := by nlinarith only [hChs_ge, hR₀]
    have hge1 : C_hs * R₀ ≤ dVal i₁ := by
      dsimp [dVal]
      have : (0 : ℝ) ≤ (i₁.1 : ℝ) := Nat.cast_nonneg _
      nlinarith only [this, hChs_pos]
    nlinarith only [hge1, hChs_ge, hR₀]
  have hcont_z : ContinuousOn (fun t => dist (z i₁) (σ t)) (Icc 0 (t_pt i₁)) :=
    (continuous_const.dist hσ_cont).continuousOn
  have h5_mem : 5 * R₀ ∈ Icc (dist (z i₁) (σ (t_pt i₁))) (dist (z i₁) (σ 0)) := by
    change 5 * R₀ ∈ Icc (dist (z i₁) (z i₁)) (dist (z i₁) (σ 0))
    rw [dist_self]
    exact ⟨by positivity, h5_le_d⟩
  obtain ⟨t_star, ht_star_mem, ht_star_eq⟩ :=
    intermediate_value_Icc' (ht_mem i₁).1 hcont_z h5_mem
  have ht_star_Icc : t_star ∈ Icc (0 : ℝ) 1 := ⟨ht_star_mem.1, ht_star_mem.2.trans (ht_mem i₁).2⟩
  -- Lower bound `4 * R₀ < dist (X (σ t_star)) (X (z i₁))` from `cm4_half_stable_boundary_sphere_separation`.
  have hCompHalf : IsCompact {x | riemannianEDistOf g (z i₁) x ≤ ENNReal.ofReal R_s} :=
    (hCompZ i₁).of_isClosed_subset (intrinsic_surface_closed_ball_isClosed g (z i₁) hRs_pos.le)
      fun x hx => hx.trans (ENNReal.ofReal_le_ofReal (by linarith only [hRs_pos]))
  have hProp60 : IsClosed (range Y ∩ closedBall (Y (z i₁)) (60 * R₀)) := by
    have hsub : closedBall (Y (z i₁)) (60 * R₀) ⊆ closedBall (Y (z i₁)) (2 * R_s) :=
      closedBall_subset_closedBall (by rw [h2Rs]; nlinarith only [hChs_ge, hR₀])
    have heq : range Y ∩ closedBall (Y (z i₁)) (60 * R₀) =
        (range Y ∩ closedBall (Y (z i₁)) (2 * R_s)) ∩ closedBall (Y (z i₁)) (60 * R₀) := by
      ext y; constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, hsub h2⟩, h2⟩
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    rw [heq]; exact (hPropZ i₁).inter isClosed_closedBall
  have hw_edist : riemannianEDistOf g (z i₁) (σ t_star) = ENNReal.ofReal (5 * R₀) := by
    change dist (z i₁) (σ t_star) = 5 * R₀ at ht_star_eq
    rw [← hdist_edist, ht_star_eq]
  have hgt4 := cm4_half_stable_boundary_sphere_separation g embedded smoothY isometric regular
    minimal continuousN unit perpendicular (z i₁) hR₀ hCompHalf hProp60 hHalfStable hw_edist
  -- Upper bound `dist (X (σ t_star)) (X (z i₁)) < 2 * R₀` since both lie in `ball (X p₀) R₀`.
  have hlt1 : dist (X (σ t_star)) (X p₀) < R₀ := mem_ball.mp (hσBall t_star ht_star_Icc)
  have hlt2 : dist (X (z i₁)) (X p₀) < R₀ := mem_ball.mp (hσBall (t_pt i₁) (ht_mem i₁))
  have htriX := dist_triangle (X (σ t_star)) (X p₀) (X (z i₁))
  rw [dist_comm (X p₀) (X (z i₁))] at htriX
  change 4 * R₀ < dist (X (σ t_star)) (X (z i₁)) at hgt4
  linarith only [hgt4, htriX, hlt1, hlt2, hR₀]

end CM4LemmaII21
end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm4_same_surface_cor213_half_stable
#print axioms TwoAxisHelicoid.cm4_half_stable_boundary_sphere_separation
#print axioms TwoAxisHelicoid.cm4_lemma_II_2_1_chord_arc

