import TwoAxisHelicoid.CM2Cor213DeltaStability
import TwoAxisHelicoid.CM2Cor213SheetUniq
import TwoAxisHelicoid.CM2Lemma215Transfer
import TwoAxisHelicoid.FirstHitDisk

/-!
# CM II Corollary 2.13 & Theorem 0.4 Step 9: matched-sheet `δ`-stability engine

Proves the shared matched-sheet normal-graph `δ`-stability theorem used in both CM II Corollary 2.13
(two disjoint embedded minimal surfaces `M₁, M₂`) and CM II Theorem 0.4 Step 9 (two disjoint sectors
of a single embedded minimal surface `M₁ = M₂`):

* `cm2MatchedSheetRho B r δ`: explicit separation threshold ensuring the normal graph over the
  matched curvature-scale sheet satisfies `|u||A| + |∇u| ≤ cm2DeltaStabilityThreshold δ`.
* `cm2_matched_sheet_normal_graph_delta_stable`: given a connected open subset `Ω` of an injective
  conformal analytic regular disk `X : D → range Y₁` (lifted to an isometric `PartialDiffeomorph`
  `Φ`) and a continuous map `matchMap : ℂ → M₂` on `Ω` such that every `z ∈ Ω` has disjoint
  curvature-scale `r`-sheets `G₁ z` at `Φ z` and `G₂ z` at `matchMap z` with
  `‖Y₂ (matchMap z) - Y₁ (Φ z)‖ ≤ cm2MatchedSheetRho B r δ`, the image `Φ '' Ω ⊆ M₁` is
  `δ`-stable for `(M₁, g₁)` (automatically handling both positive and negative normal sides via
  complex conjugation `cm2_conformal_disk_conjugate_data`).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
section CM2Cor213SheetPropagation

open Set Function Bundle Manifold Complex Filter Metric MeasureTheory Topology InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Analysis
open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-! ### Explicit separation threshold for matched-sheet `δ`-stability -/

/-- Auxiliary tilt scale `τ(r, δ) = r * θ / 8` used in `cm2MatchedSheetRho` (homogeneous of degree 1 in `r`). -/
def cm2MatchedSheetTau (r δ : ℝ) : ℝ :=
  r * (cm2DeltaStabilityThreshold δ / 8)

/-- Explicit scale-invariant separation threshold `ρ(r, δ) = r * θ² / 512` guaranteeing
`|u||A| + |∇u| ≤ cm2DeltaStabilityThreshold δ` for the normal graph onto a disjoint matched
`r`-sheet of curvature `≤ B` (whenever `200 * B * r ≤ 1`). -/
def cm2MatchedSheetRho (r δ : ℝ) : ℝ :=
  r * (cm2DeltaStabilityThreshold δ ^ 2 / 512)

theorem cm2MatchedSheetTau_pos {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    0 < cm2MatchedSheetTau r δ := by
  unfold cm2MatchedSheetTau
  have hθ := cm2DeltaStabilityThreshold_pos hδ
  positivity

theorem cm2MatchedSheetRho_pos {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) :
    0 < cm2MatchedSheetRho r δ := by
  unfold cm2MatchedSheetRho
  have hθ := cm2DeltaStabilityThreshold_pos hδ
  positivity

private theorem cm2_inner_dot (a b : Fin 3 → ℝ) :
    ⟪coordinateToEuclidean a, coordinateToEuclidean b⟫ = a ⬝ᵥ b := by
  rw [coordinateToEuclidean_apply, coordinateToEuclidean_apply, EuclideanSpace.inner_toLp_toLp,
    star_trivial, dotProduct_comm]

private theorem cm2_toEuclidean_cartesian (x : SurfaceEuclideanSpace) :
    coordinateToEuclidean (surfaceCartesianEquiv x) = x :=
  surfaceCartesianEquiv.symm_apply_apply x

private theorem cm2_matched_sheet_point_hit
    {M₁ M₂ : Type*} [TopologicalSpace M₁] [ChartedSpace ℂ M₁]
    [TopologicalSpace M₂] [ChartedSpace ℂ M₂]
    {Y₁ : M₁ → Fin 3 → ℝ} {Y₂ : M₂ → Fin 3 → ℝ}
    {N₁ : M₁ → SurfaceEuclideanSpace} {N₂ : M₂ → SurfaceEuclideanSpace}
    (embedded₁ : IsEmbedding Y₁) (embedded₂ : IsEmbedding Y₂)
    (regular₁ : ∀ q, RegularImmersionChart Y₁ (chartAt ℂ q))
    (regular₂ : ∀ q, RegularImmersionChart Y₂ (chartAt ℂ q))
    (minimal₁ : ∀ q, coordinateMeanCurvature (Y₁ ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (minimal₂ : ∀ q, coordinateMeanCurvature (Y₂ ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (unit₁ : ∀ q, ‖N₁ q‖ = 1) (unit₂ : ∀ q, ‖N₂ q‖ = 1)
    (perpendicular₁ : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y₁ ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N₁ q⟫ = 0)
    (perpendicular₂ : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y₂ ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N₂ q⟫ = 0)
    {X : ℂ → Fin 3 → ℝ} (Ω : TopologicalSpace.Opens ℂ)
    {z : ℂ} (hz : z ∈ Ω) {p₁ : M₁} {p₂ : M₂}
    (onYΩ : ∀ w ∈ Ω, X w ∈ range Y₁) (hYp₁ : Y₁ p₁ = X z)
    (analytic : AnalyticAt ℝ X z) (conformal : ConformalCoordinateDerivatives X z)
    (immersed : Injective (fderiv ℝ X z))
    {B r δ : ℝ} (hB : 0 ≤ B) (hr : 0 < r) (hδ : 0 < δ) (hsmall : 200 * B * r ≤ 1)
    (G₁ : UniformTangentGraph Y₁ N₁ p₁ B r) (G₂ : UniformTangentGraph Y₂ N₂ p₂ B r)
    (disj : ∀ a ∈ ball (0 : normalReferencePlane (N₁ p₁)) r,
      ∀ b ∈ ball (0 : normalReferencePlane (N₂ p₂)) r,
        Y₁ (G₁.parameter a) ≠ Y₂ (G₂.parameter b))
    (hclose : ‖coordinateToEuclidean (Y₂ p₂) - coordinateToEuclidean (Y₁ p₁)‖ ≤
      cm2MatchedSheetRho r δ) :
    let θ := cm2DeltaStabilityThreshold δ
    let ρ := cm2MatchedSheetRho r δ
    let n := harmonicChartNormal X
    ∃ b₀ ∈ ball (0 : normalReferencePlane (N₂ p₂)) (r / 4),
    ∃ t₀ : ℝ, t₀ ≠ 0 ∧ |t₀| ≤ 3 * ρ ∧
      X z + t₀ • n z = Y₂ (G₂.parameter b₀) ∧
      ‖b₀‖ < r / 24 ∧
      (∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
        ‖coordinateToEuclidean (n z) - σ • N₂ p₂‖ ≤ 15 / 100 * θ ∧
        ‖coordinateToEuclidean (n z) - σ • N₂ (G₂.parameter b₀)‖ ≤ 16 / 100 * θ) := by
  set θ : ℝ := cm2DeltaStabilityThreshold δ with hθdef
  set τ : ℝ := cm2MatchedSheetTau r δ with hτdef
  set ρ : ℝ := cm2MatchedSheetRho r δ with hρdef
  set n := harmonicChartNormal X
  have hθpos : 0 < θ := cm2DeltaStabilityThreshold_pos hδ
  have hθ100 : θ ≤ 1 / 100 := cm2DeltaStabilityThreshold_le_one_hundredth δ
  have hτpos : 0 < τ := cm2MatchedSheetTau_pos hr hδ
  have hρpos : 0 < ρ := cm2MatchedSheetRho_pos hr hδ
  have hBr : B * r ≤ 1 / 200 := by linarith
  have hθsq : θ ^ 2 ≤ θ / 100 := by nlinarith
  have hρ120 : ρ ≤ r / 120 := by
    rw [hρdef]; unfold cm2MatchedSheetRho
    have : θ ^ 2 ≤ (1 / 100) ^ 2 := pow_le_pow_left₀ hθpos.le hθ100 2
    nlinarith
  have h60ρ : 60 * ρ ≤ r := by linarith
  have hρτ : ρ ≤ τ := by
    rw [hρdef, hτdef]; unfold cm2MatchedSheetRho cm2MatchedSheetTau
    have : θ ^ 2 / 512 ≤ θ / 8 := by linarith
    exact mul_le_mul_of_nonneg_left this hr.le
  have hBτ8 : 8 * B * τ ≤ 1 := by
    rw [hτdef]; unfold cm2MatchedSheetTau
    have : 8 * B * (r * (θ / 8)) = (B * r) * θ := by ring
    rw [this]; nlinarith
  have h4τr : 4 * τ < r := by
    rw [hτdef]; unfold cm2MatchedSheetTau; nlinarith
  have h80Bτ : 80 * B * τ ≤ θ / 20 := by
    rw [hτdef]; unfold cm2MatchedSheetTau
    have : 80 * B * (r * (θ / 8)) = 10 * (B * r) * θ := by ring
    rw [this]; nlinarith
  have hρdivτ : ρ / τ ≤ θ / 64 := by
    rw [hρdef, hτdef]; unfold cm2MatchedSheetRho cm2MatchedSheetTau
    have : r * (θ ^ 2 / 512) / (r * (θ / 8)) = θ / 64 := by field_simp [hr.ne', hθpos.ne']; ring
    linarith
  have h16Bρ : 16 * B * ρ ≤ θ / 100 := by
    rw [hρdef]; unfold cm2MatchedSheetRho
    have : 16 * B * (r * (θ ^ 2 / 512)) = (B * r) * (θ ^ 2 / 32) := by ring
    rw [this]; nlinarith
  have onYev : ∀ᶠ w in 𝓝 z, X w ∈ range Y₁ :=
    Filter.eventually_of_mem (Ω.isOpen.mem_nhds hz) fun w hw => onYΩ w hw
  have orth := immersed_parametrization_normal embedded₁ regular₁ hYp₁.symm onYev
    analytic.contDiffAt immersed (perpendicular₁ p₁)
  obtain ⟨εs, hεs, hnε⟩ := harmonic_normal_eq_sign analytic conformal immersed (unit₁ p₁) orth
  have hεabs : |εs| = 1 := by rcases hεs with rfl | rfl <;> simp
  have hε2 : εs * εs = 1 := by rcases hεs with rfl | rfl <;> norm_num
  obtain ⟨u₁, u₂, hsheets, h01, h02, hord, _⟩ :=
    uniformTangentGraph_sheet_separation G₁ G₂ embedded₁ embedded₂
      regular₁ regular₂ minimal₁ minimal₂ perpendicular₁ perpendicular₂
      (unit₁ p₁) (unit₂ p₂) hB hr hsmall disj h60ρ hclose
  have h0mem : (0 : ℂ) ∈ ball (0 : ℂ) (r / 6) := mem_ball_self (by positivity)
  obtain ⟨_, ⟨b₀, hb₀r, hhit₀⟩, _, _, _, _, _, _⟩ := hsheets 0 h0mem
  have hhitE : coordinateToEuclidean (Y₂ (G₂.parameter b₀)) =
      coordinateToEuclidean (Y₁ p₁) + u₂ 0 • N₁ p₁ := by
    simpa only [map_zero, Submodule.coe_zero, add_zero] using hhit₀
  have hu₂ne : u₂ 0 ≠ 0 := by
    rcases hord with hlt | hgt
    · have := hlt 0 h0mem; linarith
    · have := hgt 0 h0mem; linarith
  have hb₀le4ρ : ‖b₀‖ ≤ 4 * ρ := by
    have hp := G₂.projection b₀ hb₀r
    have h1 : ‖b₀‖ ≤ ‖coordinateToEuclidean (Y₂ (G₂.parameter b₀)) -
        coordinateToEuclidean (Y₂ p₂)‖ := by
      simpa only [hp] using (normalReferencePlane (N₂ p₂)).norm_orthogonalProjectionOnto_apply_le
        (coordinateToEuclidean (Y₂ (G₂.parameter b₀)) - coordinateToEuclidean (Y₂ p₂))
    have h2 : ‖coordinateToEuclidean (Y₂ (G₂.parameter b₀)) -
        coordinateToEuclidean (Y₁ p₁)‖ = |u₂ 0| := by
      rw [hhitE, add_sub_cancel_left, norm_smul, unit₁ p₁, mul_one, Real.norm_eq_abs]
    have htri := norm_sub_le_norm_sub_add_norm_sub
      (coordinateToEuclidean (Y₂ (G₂.parameter b₀)))
      (coordinateToEuclidean (Y₁ p₁))
      (coordinateToEuclidean (Y₂ p₂))
    have hcl := hclose; rw [norm_sub_rev] at hcl
    linarith
  have hb₀norm : ‖b₀‖ < r / 24 := by linarith
  have hb₀4 : b₀ ∈ ball (0 : normalReferencePlane (N₂ p₂)) (r / 4) := by
    rw [mem_ball_zero_iff]; linarith
  let t₀ : ℝ := εs * u₂ 0
  have ht₀ne : t₀ ≠ 0 := mul_ne_zero (by rcases hεs with rfl | rfl <;> norm_num) hu₂ne
  have ht₀abs : |t₀| ≤ 3 * ρ := by
    dsimp only [t₀]; rw [abs_mul, hεabs, one_mul]; exact h02
  have hhitX : X z + t₀ • n z = Y₂ (G₂.parameter b₀) := by
    apply surfaceCartesianEquiv.symm.injective
    change coordinateToEuclidean (X z + t₀ • n z) = coordinateToEuclidean (Y₂ (G₂.parameter b₀))
    rw [map_add, map_smul, hnε, smul_smul, ← hYp₁, hhitE]
    have : t₀ * εs = u₂ 0 := by dsimp only [t₀]; linear_combination u₂ 0 * hε2
    rw [this]
  have htilt := uniformTangentGraph_sheet_tilt G₁ G₂ embedded₁ embedded₂
    regular₁ regular₂ perpendicular₁ perpendicular₂ (unit₁ p₁) (unit₂ p₂) hB
    disj hτpos hρτ hBτ8 h4τr hclose
  obtain ⟨σ₀, hσ₀, hσ₀sq⟩ := unit_normal_sign_near (unit₁ p₁) (unit₂ p₂)
  have hdivTilt : ‖N₁ p₁ - ⟪N₁ p₁, N₂ p₂⟫ • N₂ p₂‖ ≤ ρ / τ + 80 * B * τ := by
    have h1 : ‖N₁ p₁ - ⟪N₁ p₁, N₂ p₂⟫ • N₂ p₂‖ ≤ (ρ + 10 * (8 * B) * τ ^ 2) / τ :=
      (le_div_iff₀ hτpos).mpr (by linarith)
    refine h1.trans_eq ?_
    field_simp [hτpos.ne']; ring
  have hnormTilt : ‖N₁ p₁ - σ₀ • N₂ p₂‖ ≤ 15 / 100 * θ := by
    have h0 : 0 ≤ ρ / τ + 80 * B * τ := by positivity
    have hsq1 : ‖N₁ p₁ - ⟪N₁ p₁, N₂ p₂⟫ • N₂ p₂‖ ^ 2 ≤ (ρ / τ + 80 * B * τ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hdivTilt 2
    have hsq2 : ‖N₁ p₁ - σ₀ • N₂ p₂‖ ^ 2 ≤ (15 / 100 * θ) ^ 2 := by
      have hsum : ρ / τ + 80 * B * τ ≤ (1 / 64 + 1 / 20) * θ := by linarith
      have hsq3 : (ρ / τ + 80 * B * τ) ^ 2 ≤ ((1 / 64 + 1 / 20) * θ) ^ 2 :=
        pow_le_pow_left₀ h0 hsum 2
      nlinarith [sq_nonneg θ]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq2
  let σ : ℝ := εs * σ₀
  have hσ : σ = 1 ∨ σ = -1 := by
    rcases hεs with rfl | rfl <;> rcases hσ₀ with rfl | rfl <;> norm_num [σ]
  have hnTiltCenter : ‖coordinateToEuclidean (n z) - σ • N₂ p₂‖ ≤ 15 / 100 * θ := by
    rw [hnε]
    have hfac : εs • N₁ p₁ - σ • N₂ p₂ = εs • (N₁ p₁ - σ₀ • N₂ p₂) := by
      dsimp only [σ]; rw [smul_sub, mul_smul]
    rw [hfac, norm_smul, Real.norm_eq_abs, hεabs, one_mul]
    exact hnormTilt
  have hnTiltHit : ‖coordinateToEuclidean (n z) - σ • N₂ (G₂.parameter b₀)‖ ≤ 16 / 100 * θ := by
    have hchg : ‖N₂ (G₂.parameter b₀) - N₂ p₂‖ ≤ 16 * B * ρ := by
      have h1 := G₂.normal_change b₀ hb₀r
      have h3 := mul_le_mul_of_nonneg_left hb₀le4ρ (by positivity : 0 ≤ 4 * B)
      linarith
    have htri : ‖coordinateToEuclidean (n z) - σ • N₂ (G₂.parameter b₀)‖ ≤
        ‖coordinateToEuclidean (n z) - σ • N₂ p₂‖ +
          ‖σ • N₂ p₂ - σ • N₂ (G₂.parameter b₀)‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    have hσabs : |σ| = 1 := by rcases hσ with h | h <;> simp [h]
    have hsm : ‖σ • N₂ p₂ - σ • N₂ (G₂.parameter b₀)‖ = ‖N₂ (G₂.parameter b₀) - N₂ p₂‖ := by
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, hσabs, one_mul, norm_sub_rev]
    rw [hsm] at htri
    linarith
  exact ⟨b₀, hb₀4, t₀, ht₀ne, ht₀abs, hhitX, hb₀norm, σ, hσ, hnTiltCenter, hnTiltHit⟩

private theorem cm2_matched_sheet_eq_local_t
    {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace ℂ M₂]
    {Y₂ : M₂ → Fin 3 → ℝ} {N₂ : M₂ → SurfaceEuclideanSpace}
    (embedded₂ : IsEmbedding Y₂)
    (regular₂ : ∀ q, RegularImmersionChart Y₂ (chartAt ℂ q))
    (unit₂ : ∀ q, ‖N₂ q‖ = 1)
    (perpendicular₂ : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y₂ ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N₂ q⟫ = 0)
    {X : ℂ → Fin 3 → ℝ} (Ω : TopologicalSpace.Opens ℂ)
    (analytic : ∀ z ∈ Ω, AnalyticAt ℝ X z)
    (conformal : ∀ z ∈ Ω, ConformalCoordinateDerivatives X z)
    (immersed : ∀ z ∈ Ω, Injective (fderiv ℝ X z))
    {B r δ : ℝ} (hB : 0 ≤ B) (hr : 0 < r) (hsmall : 200 * B * r ≤ 1)
    (matchMap : ℂ → M₂) (hmatchCont : ContinuousOn matchMap Ω)
    (G₂ : ∀ z ∈ Ω, UniformTangentGraph Y₂ N₂ (matchMap z) B r)
    (u : ℂ → ℝ)
    (huSpec : ∀ z (hz : z ∈ Ω),
      ∃ b₀ ∈ ball (0 : normalReferencePlane (N₂ (matchMap z))) (r / 4),
        u z ≠ 0 ∧ |u z| ≤ 3 * cm2MatchedSheetRho r δ ∧
        X z + u z • harmonicChartNormal X z = Y₂ ((G₂ z hz).parameter b₀) ∧
        ‖b₀‖ < r / 24 ∧
        (∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
          ‖coordinateToEuclidean (harmonicChartNormal X z) - σ • N₂ (matchMap z)‖ ≤
            15 / 100 * cm2DeltaStabilityThreshold δ ∧
          ‖coordinateToEuclidean (harmonicChartNormal X z) - σ • N₂ ((G₂ z hz).parameter b₀)‖ ≤
            16 / 100 * cm2DeltaStabilityThreshold δ))
    {z₀ : ℂ} (hz₀ : z₀ ∈ Ω)
    {b₀ : normalReferencePlane (N₂ (matchMap z₀))} (hb₀24 : ‖b₀‖ < r / 24)
    {w : ℂ → ℂ} {t : ℂ → ℝ}
    (hw0 : w z₀ = chartAt ℂ ((G₂ z₀ hz₀).parameter b₀) ((G₂ z₀ hz₀).parameter b₀))
    (hwsmooth : ContDiffAt ℝ ∞ w z₀)
    (hrel : ∀ᶠ z in 𝓝 z₀, X z + t z • harmonicChartNormal X z =
      (Y₂ ∘ (chartAt ℂ ((G₂ z₀ hz₀).parameter b₀)).symm) (w z)) :
    u =ᶠ[𝓝 z₀] t := by
  set n := harmonicChartNormal X
  have hθ100 : cm2DeltaStabilityThreshold δ ≤ 1 / 100 := cm2DeltaStabilityThreshold_le_one_hundredth δ
  let q₂ : M₂ := (G₂ z₀ hz₀).parameter b₀
  let e₂ := chartAt ℂ q₂
  let w₁ : ℂ := e₂ q₂
  have hw₁t : w₁ ∈ e₂.target := e₂.map_source (mem_chart_source ℂ q₂)
  let G₂₀ := (G₂ z₀ hz₀).restrict (show r / 24 ≤ r by linarith)
  have hopen24 : IsOpen (G₂₀.parameter '' ball (0 : normalReferencePlane (N₂ (matchMap z₀))) (r / 24)) :=
    G₂₀.parameter_image_isOpen embedded₂ regular₂ (unit₂ (matchMap z₀))
  have hcontMatch : ContinuousAt matchMap z₀ :=
    hmatchCont.continuousAt (Ω.isOpen.mem_nhds hz₀)
  have hmatchNear24 : ∀ᶠ z in 𝓝 z₀,
      matchMap z ∈ G₂₀.parameter '' ball (0 : normalReferencePlane (N₂ (matchMap z₀))) (r / 24) :=
    hcontMatch.eventually (hopen24.mem_nhds ⟨0, mem_ball_self (by positivity), G₂₀.center⟩)
  have hmatchClose : ∀ᶠ z in 𝓝 z₀,
      ‖coordinateToEuclidean (Y₂ (matchMap z₀)) - coordinateToEuclidean (Y₂ (matchMap z))‖ < r / 24 := by
    have hcontY : ContinuousAt (fun z => coordinateToEuclidean (Y₂ (matchMap z))) z₀ :=
      (coordinateToEuclidean.continuous.comp embedded₂.continuous).continuousAt.comp hcontMatch
    have hmem := hcontY.eventually (isOpen_ball.mem_nhds (mem_ball_self (by positivity : (0 : ℝ) < r / 24)))
    filter_upwards [hmem] with z hz
    rw [dist_eq_norm, norm_sub_rev] at hz
    exact hz
  have hq₂Near24 : ∀ᶠ z in 𝓝 z₀,
      e₂.symm (w z) ∈ G₂₀.parameter '' ball (0 : normalReferencePlane (N₂ (matchMap z₀))) (r / 24) := by
    have hcontW : ContinuousAt (fun z => e₂.symm (w z)) z₀ := by
      have h1 : ContinuousAt e₂.symm (w z₀) := by
        rw [hw0]; exact e₂.symm.continuousAt (by rw [e₂.symm_source]; exact hw₁t)
      exact h1.comp hwsmooth.continuousAt
    have hmem0 : e₂.symm (w z₀) ∈ G₂₀.parameter '' ball (0 : normalReferencePlane (N₂ (matchMap z₀))) (r / 24) := by
      rw [hw0]
      have heq : e₂.symm w₁ = q₂ := e₂.left_inv (mem_chart_source ℂ q₂)
      rw [heq]
      exact ⟨b₀, mem_ball_zero_iff.mpr hb₀24, rfl⟩
    exact hcontW.eventually (hopen24.mem_nhds hmem0)
  filter_upwards [Ω.isOpen.mem_nhds hz₀, hrel, hmatchNear24, hmatchClose, hq₂Near24] with
    z hz hrelz hmz hclz hqz
  obtain ⟨b_z, hb_z4, _, _, hhit_z, _, σ_z, hσ_z, htilt_z, _⟩ := huSpec z hz
  obtain ⟨a_m, ha_m, ham_eq⟩ := hmz
  let G₂z4 := (G₂ z hz).restrict (by linarith : r / 4 ≤ r)
  have hmeet : ∃ a ∈ ball (0 : normalReferencePlane (N₂ (matchMap z))) (r / 4),
      ∃ b ∈ ball (0 : normalReferencePlane (N₂ (matchMap z₀))) (r / 24),
        G₂z4.parameter a = G₂₀.parameter b :=
    ⟨0, mem_ball_self (by positivity), a_m, ha_m, by rw [G₂z4.center]; exact ham_eq.symm⟩
  have hsub := cm2_uniformTangentGraph_sheet_subset G₂z4 G₂₀ embedded₂ regular₂
    (unit₂ (matchMap z)) hclz.le (by linarith) hmeet
  obtain ⟨a_q, ha_q, haq_eq⟩ := hqz
  obtain ⟨b_t, hb_t4, hbt_eq⟩ := hsub a_q ha_q
  have hhit_t : coordinateToEuclidean (Y₂ (G₂z4.parameter b_t)) =
      coordinateToEuclidean (X z) + t z • coordinateToEuclidean (n z) := by
    rw [hbt_eq, haq_eq]
    change coordinateToEuclidean ((Y₂ ∘ e₂.symm) (w z)) = _
    rw [← hrelz, map_add, map_smul]
  have hhit_u : coordinateToEuclidean (Y₂ (G₂z4.parameter b_z)) =
      coordinateToEuclidean (X z) + u z • coordinateToEuclidean (n z) := by
    change coordinateToEuclidean (Y₂ ((G₂ z hz).parameter b_z)) = _
    rw [← hhit_z, map_add, map_smul]
  have hnunitZ : ‖coordinateToEuclidean (n z)‖ = 1 := by
    obtain ⟨_, _, _, _, _, hnu, _, _⟩ :=
      harmonicChartNormal_data (analytic z hz) (conformal z hz) (immersed z hz)
    have hsq : ‖coordinateToEuclidean (n z)‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, cm2_inner_dot, hnu]
    nlinarith [norm_nonneg (coordinateToEuclidean (n z))]
  exact (cm2_uniformTangentGraph_normal_line_unique G₂z4 embedded₂ regular₂ perpendicular₂
    (unit₂ (matchMap z)) hB (by linarith) hnunitZ hσ_z (by linarith) hb_z4 hb_t4
    hhit_u hhit_t).1

private theorem cm2_matched_sheet_pointwise_graph
    {M₁ M₂ : Type*} [TopologicalSpace M₁] [ChartedSpace ℂ M₁] [IsManifold 𝓘(ℝ,ℂ) ∞ M₁] [T2Space M₁]
    [TopologicalSpace M₂] [ChartedSpace ℂ M₂]
    (g₁ : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M₁)
    {Y₁ : M₁ → Fin 3 → ℝ} {Y₂ : M₂ → Fin 3 → ℝ}
    {N₂ : M₂ → SurfaceEuclideanSpace}
    (embedded₂ : IsEmbedding Y₂)
    (smoothY₁ : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y₁)
    (isometric₁ : ∀ (q : M₁) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y₁) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y₁) q w⟫ =
        g₁.inner q v w)
    (regular₁ : ∀ q, RegularImmersionChart Y₁ (chartAt ℂ q))
    (regular₂ : ∀ q, RegularImmersionChart Y₂ (chartAt ℂ q))
    (minimal₁ : ∀ q, coordinateMeanCurvature (Y₁ ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (minimal₂ : ∀ q, coordinateMeanCurvature (Y₂ ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (unit₂ : ∀ q, ‖N₂ q‖ = 1)
    (perpendicular₂ : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y₂ ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N₂ q⟫ = 0)
    {X : ℂ → Fin 3 → ℝ} (Ω : TopologicalSpace.Opens ℂ)
    (Φ : ℂ → M₁)
    (analytic : ∀ z ∈ Ω, AnalyticAt ℝ X z)
    (conformal : ∀ z ∈ Ω, ConformalCoordinateDerivatives X z)
    (immersed : ∀ z ∈ Ω, Injective (fderiv ℝ X z))
    (hdens : ∀ z ∈ Ω, jacobiPotentialDensity X z =
      (-2 * surfaceGaussianCurvature g₁ (Φ z)) * normalGraphChartMetric X z)
    {B r δ : ℝ} (hB : 0 ≤ B) (hr : 0 < r) (hδ : 0 < δ) (hsmall : 200 * B * r ≤ 1)
    (curv₁ : ∀ z ∈ Ω, surfaceCurvatureScale Y₁ (Φ z) ≤ B)
    (matchMap : ℂ → M₂) (hmatchCont : ContinuousOn matchMap Ω)
    (G₂ : ∀ z ∈ Ω, UniformTangentGraph Y₂ N₂ (matchMap z) B r)
    (u : ℂ → ℝ)
    (huSpec : ∀ z (hz : z ∈ Ω),
      ∃ b₀ ∈ ball (0 : normalReferencePlane (N₂ (matchMap z))) (r / 4),
        u z ≠ 0 ∧ |u z| ≤ 3 * cm2MatchedSheetRho r δ ∧
        X z + u z • harmonicChartNormal X z = Y₂ ((G₂ z hz).parameter b₀) ∧
        ‖b₀‖ < r / 24 ∧
        (∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
          ‖coordinateToEuclidean (harmonicChartNormal X z) - σ • N₂ (matchMap z)‖ ≤
            15 / 100 * cm2DeltaStabilityThreshold δ ∧
          ‖coordinateToEuclidean (harmonicChartNormal X z) - σ • N₂ ((G₂ z hz).parameter b₀)‖ ≤
            16 / 100 * cm2DeltaStabilityThreshold δ))
    {z₀ : ℂ} (hz₀ : z₀ ∈ Ω) :
    ContDiffAt ℝ ∞ u z₀ ∧ u z₀ ≠ 0 ∧
    coordinateMeanCurvature (fun w => X w + u w • harmonicChartNormal X w) z₀ = 0 ∧
    |u z₀| * Real.sqrt (jacobiPotentialDensity X z₀ / normalGraphChartMetric X z₀) +
      Real.sqrt (((fderiv ℝ u z₀ 1) ^ 2 + (fderiv ℝ u z₀ I) ^ 2) /
        normalGraphChartMetric X z₀) ≤ cm2DeltaStabilityThreshold δ := by
  set θ : ℝ := cm2DeltaStabilityThreshold δ with hθdef
  set ρ : ℝ := cm2MatchedSheetRho r δ with hρdef
  set n := harmonicChartNormal X
  have hθpos : 0 < θ := cm2DeltaStabilityThreshold_pos hδ
  have hθ100 : θ ≤ 1 / 100 := cm2DeltaStabilityThreshold_le_one_hundredth δ
  have hρpos : 0 < ρ := cm2MatchedSheetRho_pos hr hδ
  have hBr : B * r ≤ 1 / 200 := by linarith
  have h6Bρ : 6 * B * ρ ≤ θ / 100 := by
    rw [hρdef]; unfold cm2MatchedSheetRho
    have : 6 * B * (r * (θ ^ 2 / 512)) = (B * r) * (3 * θ ^ 2 / 256) := by ring
    rw [this]; nlinarith
  obtain ⟨b₀, hb₀4, hu₀ne, hu₀abs, hhit₀, hb₀24, σ, hσ, htiltC, htiltH⟩ := huSpec z₀ hz₀
  obtain ⟨hNan, hlam, hBconf, _, _, hnunit, hNA, hNB⟩ :=
    harmonicChartNormal_data (analytic z₀ hz₀) (conformal z₀ hz₀) (immersed z₀ hz₀)
  have hXs : ContDiffAt ℝ ∞ X z₀ := (analytic z₀ hz₀).contDiffAt
  have hns : ContDiffAt ℝ ∞ n z₀ := hNan.contDiffAt
  let q₂ : M₂ := (G₂ z₀ hz₀).parameter b₀
  let e₂ := chartAt ℂ q₂
  let w₁ : ℂ := e₂ q₂
  have hw₁t : w₁ ∈ e₂.target := e₂.map_source (mem_chart_source ℂ q₂)
  obtain ⟨hYs, hYi⟩ := regular₂ q₂ w₁ hw₁t
  have hYw₁ : (Y₂ ∘ e₂.symm) w₁ = Y₂ q₂ := congrArg Y₂ (e₂.left_inv (mem_chart_source ℂ q₂))
  have hhitChart : X z₀ + u z₀ • n z₀ = (Y₂ ∘ e₂.symm) w₁ := by rw [hYw₁]; exact hhit₀
  let N₁v : Fin 3 → ℝ := surfaceCartesianEquiv (N₂ q₂)
  have hN₁E : coordinateToEuclidean N₁v = N₂ q₂ := cm2_toEuclidean_cartesian (N₂ q₂)
  have hN₁dot : N₁v ⬝ᵥ N₁v = 1 := by
    rw [← cm2_inner_dot, hN₁E, real_inner_self_eq_norm_sq, unit₂ q₂, one_pow]
  have hnormalY : ∀ v, fderiv ℝ (Y₂ ∘ e₂.symm) w₁ v ⬝ᵥ N₁v = 0 := fun v => by
    rw [← cm2_inner_dot, hN₁E]; exact perpendicular₂ q₂ v
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have htiltDot : (N₁v - σ • n z₀) ⬝ᵥ (N₁v - σ • n z₀) ≤ (16 / 100 * θ) ^ 2 := by
    rw [← cm2_inner_dot, map_sub, map_smul, hN₁E, real_inner_self_eq_norm_sq]
    have hswap : ‖N₂ q₂ - σ • coordinateToEuclidean (n z₀)‖ =
        ‖coordinateToEuclidean (n z₀) - σ • N₂ q₂‖ := by
      rcases hσ with rfl | rfl
      · rw [one_smul, one_smul, norm_sub_rev]
      · rw [neg_one_smul, neg_one_smul, sub_neg_eq_add, sub_neg_eq_add, add_comm]
    rw [hswap]
    exact pow_le_pow_left₀ (norm_nonneg _) htiltH 2
  let ℓ₁ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v => v ⬝ᵥ N₁v
      map_add' := fun a b => add_dotProduct a b N₁v
      map_smul' := fun c a => by simp [smul_dotProduct] }
  have htransv : ℓ₁ (n z₀) ≠ 0 := by
    show n z₀ ⬝ᵥ N₁v ≠ 0
    intro h0
    have hexp : (N₁v - σ • n z₀) ⬝ᵥ (N₁v - σ • n z₀) =
        N₁v ⬝ᵥ N₁v - 2 * σ * (n z₀ ⬝ᵥ N₁v) + σ ^ 2 * (n z₀ ⬝ᵥ n z₀) := by
      simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        dotProduct_comm N₁v (n z₀)]
      ring
    rw [hexp, hN₁dot, h0, hσ2, hnunit] at htiltDot
    nlinarith
  obtain ⟨T₁, hT₁⟩ := exists_transversal_equiv (Module.finrank_fin_fun ℝ)
    (fderiv ℝ (Y₂ ∘ e₂.symm) w₁) hYi (n z₀) ℓ₁ hnormalY htransv
  obtain ⟨w, t, hw0, ht0, hwsmooth, htsmooth, hrel⟩ :=
    local_normal_graph_of_transverse hXs hns hYs hhitChart T₁ hT₁
  have huEq : u =ᶠ[𝓝 z₀] t :=
    cm2_matched_sheet_eq_local_t embedded₂ regular₂ unit₂ perpendicular₂ Ω analytic conformal immersed
      hB hr hsmall matchMap hmatchCont G₂ u huSpec hz₀ hb₀24 hw0 hwsmooth hrel
  have husmooth : ContDiffAt ℝ ∞ u z₀ := htsmooth.congr_of_eventuallyEq huEq
  have hrel' : ∀ᶠ z in 𝓝 z₀, X z + u z • n z = (Y₂ ∘ e₂.symm) (w z) := by
    filter_upwards [huEq, hrel] with z hz hr; rw [hz]; exact hr
  have hminAt : coordinateMeanCurvature (fun z => X z + u z • n z) z₀ = 0 := by
    have hgraphSmooth : ContDiffAt ℝ ∞ (fun z => X z + u z • n z) z₀ := hXs.add (husmooth.smul hns)
    have hsameF : (fun z => X z + u z • n z) =ᶠ[𝓝 z₀] Y₂ ∘ (e₂.symm ∘ w) := hrel'
    have hsurfSmooth : ContDiffAt ℝ ∞ (Y₂ ∘ (e₂.symm ∘ w)) z₀ :=
      hgraphSmooth.congr_of_eventuallyEq hsameF.symm
    rw [coordinateMeanCurvature_congr hsameF]
    exact embedded_minimal_surface_parameter embedded₂ regular₂ minimal₂ hsurfSmooth
  have hYw : DifferentiableAt ℝ (Y₂ ∘ e₂.symm) (w z₀) := by
    rw [hw0]; exact hYs.differentiableAt (by simp)
  have hnormalY' : ∀ v, fderiv ℝ (Y₂ ∘ e₂.symm) (w z₀) v ⬝ᵥ N₁v = 0 := by rw [hw0]; exact hnormalY
  have hid1 := normal_graph_derivative_identity (hXs.differentiableAt (by simp))
    (hns.differentiableAt (by simp)) (husmooth.differentiableAt (by simp))
    (hwsmooth.differentiableAt (by simp)) hYw hrel' hnormalY' 1
  have hidI := normal_graph_derivative_identity (hXs.differentiableAt (by simp))
    (hns.differentiableAt (by simp)) (husmooth.differentiableAt (by simp))
    (hwsmooth.differentiableAt (by simp)) hYw hrel' hnormalY' I
  have hPcurv : jacobiPotentialDensity X z₀ ≤ 2 * B ^ 2 * normalGraphChartMetric X z₀ := by
    rw [hdens z₀ hz₀]
    have hK := minimal_nonpos_curv_scale_sq g₁ smoothY₁ isometric₁ regular₁ minimal₁ (Φ z₀)
    have hκ : surfaceCurvatureScale Y₁ (Φ z₀) ≤ B := curv₁ z₀ hz₀
    have hκ0 := surfaceCurvatureScale_nonnegative Y₁ (Φ z₀)
    have hsq : surfaceCurvatureScale Y₁ (Φ z₀) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hκ0 hκ 2
    have hKbound : -2 * surfaceGaussianCurvature g₁ (Φ z₀) ≤ 2 * B ^ 2 := by linarith
    exact mul_le_mul_of_nonneg_right hKbound hlam.le
  have hPnn : 0 ≤ jacobiPotentialDensity X z₀ :=
    add_nonneg (dotProduct_self_nonneg_fin3 _) (dotProduct_self_nonneg_fin3 _)
  have hue : u z₀ ^ 2 * (fderiv ℝ n z₀ 1 ⬝ᵥ fderiv ℝ n z₀ 1 +
      fderiv ℝ n z₀ I ⬝ᵥ fderiv ℝ n z₀ I) ≤ (6 * B * ρ) ^ 2 * normalGraphChartMetric X z₀ := by
    change u z₀ ^ 2 * jacobiPotentialDensity X z₀ ≤ _
    have hu2 : u z₀ ^ 2 ≤ (3 * ρ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu₀abs 2
    calc u z₀ ^ 2 * jacobiPotentialDensity X z₀
        ≤ (3 * ρ) ^ 2 * jacobiPotentialDensity X z₀ := mul_le_mul_of_nonneg_right hu2 hPnn
      _ ≤ (3 * ρ) ^ 2 * (2 * B ^ 2 * normalGraphChartMetric X z₀) :=
          mul_le_mul_of_nonneg_left hPcurv (sq_nonneg _)
      _ ≤ (6 * B * ρ) ^ 2 * normalGraphChartMetric X z₀ := by
          have h1 : (3 * ρ) ^ 2 * (2 * B ^ 2) ≤ (6 * B * ρ) ^ 2 := by
            have hdiff : (6 * B * ρ) ^ 2 - (3 * ρ) ^ 2 * (2 * B ^ 2) = 18 * (B * ρ) ^ 2 := by ring
            have hnn : 0 ≤ (B * ρ) ^ 2 := sq_nonneg (B * ρ)
            linarith only [hdiff, hnn]
          have h2 : (3 * ρ) ^ 2 * (2 * B ^ 2 * normalGraphChartMetric X z₀) =
              ((3 * ρ) ^ 2 * (2 * B ^ 2)) * normalGraphChartMetric X z₀ := by ring
          rw [h2]; exact mul_le_mul_of_nonneg_right h1 hlam.le
  have hAn : planePartial 1 X z₀ ⬝ᵥ n z₀ = 0 := by rw [dotProduct_comm]; exact hNA
  have hBn : planePartial I X z₀ ⬝ᵥ n z₀ = 0 := by rw [dotProduct_comm]; exact hNB
  have hsm := normal_graph_small_of_tilt hlam rfl hBconf.symm hAn hBn hnunit hN₁dot hσ2
    htiltDot (by positivity) (by linarith) (by positivity) hue hid1 hidI
  refine ⟨husmooth, hu₀ne, hminAt, ?_⟩
  change |u z₀| * Real.sqrt ((fderiv ℝ n z₀ 1 ⬝ᵥ fderiv ℝ n z₀ 1 +
      fderiv ℝ n z₀ I ⬝ᵥ fderiv ℝ n z₀ I) / (planePartial 1 X z₀ ⬝ᵥ planePartial 1 X z₀)) +
    Real.sqrt (((fderiv ℝ u z₀ 1) ^ 2 + (fderiv ℝ u z₀ I) ^ 2) /
      (planePartial 1 X z₀ ⬝ᵥ planePartial 1 X z₀)) ≤ θ
  linarith

/-! ### Matched-sheet normal-graph `δ`-stability -/

/-- **Matched-sheet normal-graph `δ`-stability** (shared engine for CM II Corollary 2.13 and
Theorem 0.4 Step 9): on any connected open `Ω ⊆ D` carrying a continuous `matchMap : ℂ → M₂`
with disjoint `r`-sheets `G₁ z` at `Φ z` and `G₂ z` at `matchMap z` satisfying
`‖Y₂ (matchMap z) - Y₁ (Φ z)‖ ≤ cm2MatchedSheetRho r δ`, the image `Φ '' Ω` is `δ`-stable. -/
theorem cm2_matched_sheet_normal_graph_delta_stable
    {M₁ M₂ : Type*} [TopologicalSpace M₁] [ChartedSpace ℂ M₁] [IsManifold 𝓘(ℝ,ℂ) ∞ M₁]
    [T2Space M₁] [SigmaCompactSpace M₁] [Nonempty M₁]
    [TopologicalSpace M₂] [ChartedSpace ℂ M₂]
    (g₁ : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M₁)
    {Y₁ : M₁ → Fin 3 → ℝ} {Y₂ : M₂ → Fin 3 → ℝ}
    {N₁ : M₁ → SurfaceEuclideanSpace} {N₂ : M₂ → SurfaceEuclideanSpace}
    (embedded₁ : IsEmbedding Y₁) (embedded₂ : IsEmbedding Y₂)
    (smoothY₁ : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y₁)
    (isometric₁ : ∀ (q : M₁) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y₁) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y₁) q w⟫ =
        g₁.inner q v w)
    (regular₁ : ∀ q, RegularImmersionChart Y₁ (chartAt ℂ q))
    (regular₂ : ∀ q, RegularImmersionChart Y₂ (chartAt ℂ q))
    (minimal₁ : ∀ q, coordinateMeanCurvature (Y₁ ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (minimal₂ : ∀ q, coordinateMeanCurvature (Y₂ ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (unit₁ : ∀ q, ‖N₁ q‖ = 1) (unit₂ : ∀ q, ‖N₂ q‖ = 1)
    (perpendicular₁ : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y₁ ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N₁ q⟫ = 0)
    (perpendicular₂ : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y₂ ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N₂ q⟫ = 0)
    {X : ℂ → Fin 3 → ℝ} (Ω : TopologicalSpace.Opens ℂ) (connΩ : IsPreconnected (Ω : Set ℂ))
    (Φ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ M₁ ∞)
    (hΦsrc : (Ω : Set ℂ) ⊆ Φ.source)
    (hYΦ : ∀ z ∈ Ω, Y₁ (Φ z) = X z)
    (analytic : ∀ z ∈ Ω, AnalyticAt ℝ X z)
    (conformal : ∀ z ∈ Ω, ConformalCoordinateDerivatives X z)
    (immersed : ∀ z ∈ Ω, Injective (fderiv ℝ X z))
    (injX : InjOn X Ω)
    (isometricΦ : ∀ z ∈ Ω, ∀ v w : ℂ,
      g₁.inner (Φ z) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ z v) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ z w) =
        ⟪fderiv ℝ (coordinateToEuclidean ∘ X) z v,
          fderiv ℝ (coordinateToEuclidean ∘ X) z w⟫)
    {B r δ : ℝ} (hB : 0 ≤ B) (hr : 0 < r) (hδ : 0 < δ) (hsmall : 200 * B * r ≤ 1)
    (curv₁ : ∀ z ∈ Ω, surfaceCurvatureScale Y₁ (Φ z) ≤ B)
    (matchMap : ℂ → M₂) (hmatchCont : ContinuousOn matchMap Ω)
    (G₁ : ∀ z ∈ Ω, UniformTangentGraph Y₁ N₁ (Φ z) B r)
    (G₂ : ∀ z ∈ Ω, UniformTangentGraph Y₂ N₂ (matchMap z) B r)
    (disjointSheets : ∀ z (hz : z ∈ Ω),
      ∀ a ∈ ball (0 : normalReferencePlane (N₁ (Φ z))) r,
      ∀ b ∈ ball (0 : normalReferencePlane (N₂ (matchMap z))) r,
        Y₁ ((G₁ z hz).parameter a) ≠ Y₂ ((G₂ z hz).parameter b))
    (close : ∀ z ∈ Ω,
      ‖coordinateToEuclidean (Y₂ (matchMap z)) - coordinateToEuclidean (Y₁ (Φ z))‖ ≤
        cm2MatchedSheetRho r δ)
    {f : M₁ → ℝ} (smoothf : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f) (compactf : HasCompactSupport f)
    (supportf : tsupport f ⊆ Φ '' (Ω : Set ℂ)) :
    0 ≤ intrinsicJacobiEnergy g₁ (fun x => -2 * (1 - δ) * surfaceGaussianCurvature g₁ x) f := by
  classical
  rcases Set.eq_empty_or_nonempty (Ω : Set ℂ) with hEmpty | ⟨z_star, hz_star⟩
  · have hf0 : f = 0 := by
      funext x
      by_contra hx
      have hmem : x ∈ Φ '' (Ω : Set ℂ) := supportf (subset_closure hx)
      rw [hEmpty, image_empty] at hmem
      exact hmem
    rw [hf0]
    simp only [intrinsicJacobiEnergy, Pi.zero_apply, zero_pow two_ne_zero, mul_zero, sub_zero]
    refine integral_nonneg fun x => ?_
    change 0 ≤ Operator.normGradSqFun g₁ 0 x
    unfold Operator.normGradSqFun
    rw [← isometric₁ x]
    exact real_inner_self_nonneg
  have onYΩ : ∀ z ∈ Ω, X z ∈ range Y₁ := fun z hz => ⟨Φ z, hYΦ z hz⟩
  obtain ⟨ΦΩ, hΦΩsrc, hYΦΩ, hisoΦΩ⟩ := cm2_conformal_disk_partialDiffeomorph g₁ embedded₁ smoothY₁
    isometric₁ regular₁ Ω onYΩ (fun z hz => (analytic z hz).contDiffAt) immersed injX
  have hΦΩeq : ∀ z ∈ Ω, ΦΩ z = Φ z := fun z hz =>
    embedded₁.injective ((hYΦΩ z hz).trans (hYΦ z hz).symm)
  obtain ⟨smoothU, harmonicU, conformalU, regularU, hdens⟩ :=
    cm2_conformal_disk_curvature_density g₁ embedded₁ regular₁ minimal₁ Ω ΦΩ hΦΩsrc onYΩ
      analytic conformal immersed hisoΦΩ
  have hdensΦ : ∀ z ∈ Ω, jacobiPotentialDensity X z =
      (-2 * surfaceGaussianCurvature g₁ (Φ z)) * normalGraphChartMetric X z := fun z hz => by
    rw [hdens z hz, hΦΩeq z hz]
  set n := harmonicChartNormal X
  have hpointHit : ∀ z (hz : z ∈ Ω),
      ∃ b₀ ∈ ball (0 : normalReferencePlane (N₂ (matchMap z))) (r / 4),
      ∃ t₀ : ℝ, t₀ ≠ 0 ∧ |t₀| ≤ 3 * cm2MatchedSheetRho r δ ∧
        X z + t₀ • n z = Y₂ ((G₂ z hz).parameter b₀) ∧
        ‖b₀‖ < r / 24 ∧
        (∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
          ‖coordinateToEuclidean (n z) - σ • N₂ (matchMap z)‖ ≤
            15 / 100 * cm2DeltaStabilityThreshold δ ∧
          ‖coordinateToEuclidean (n z) - σ • N₂ ((G₂ z hz).parameter b₀)‖ ≤
            16 / 100 * cm2DeltaStabilityThreshold δ) := fun z hz =>
    cm2_matched_sheet_point_hit embedded₁ embedded₂ regular₁ regular₂ minimal₁ minimal₂
      unit₁ unit₂ perpendicular₁ perpendicular₂ Ω hz onYΩ (hYΦ z hz)
      (analytic z hz) (conformal z hz) (immersed z hz) hB hr hδ hsmall
      (G₁ z hz) (G₂ z hz) (disjointSheets z hz) (close z hz)
  let u : ℂ → ℝ := fun z =>
    if hz : z ∈ Ω then (hpointHit z hz).choose_spec.2.choose else 0
  have huSpec : ∀ z (hz : z ∈ Ω),
      ∃ b₀ ∈ ball (0 : normalReferencePlane (N₂ (matchMap z))) (r / 4),
        u z ≠ 0 ∧ |u z| ≤ 3 * cm2MatchedSheetRho r δ ∧
        X z + u z • n z = Y₂ ((G₂ z hz).parameter b₀) ∧
        ‖b₀‖ < r / 24 ∧
        (∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
          ‖coordinateToEuclidean (n z) - σ • N₂ (matchMap z)‖ ≤
            15 / 100 * cm2DeltaStabilityThreshold δ ∧
          ‖coordinateToEuclidean (n z) - σ • N₂ ((G₂ z hz).parameter b₀)‖ ≤
            16 / 100 * cm2DeltaStabilityThreshold δ) := by
    intro z hz
    refine ⟨(hpointHit z hz).choose, (hpointHit z hz).choose_spec.1, ?_⟩
    simp only [u, hz, ↓reduceDIte]
    exact (hpointHit z hz).choose_spec.2.choose_spec
  have hpointwise : ∀ z₀ ∈ Ω,
      ContDiffAt ℝ ∞ u z₀ ∧ u z₀ ≠ 0 ∧
      coordinateMeanCurvature (fun w => X w + u w • n w) z₀ = 0 ∧
      |u z₀| * Real.sqrt (jacobiPotentialDensity X z₀ / normalGraphChartMetric X z₀) +
        Real.sqrt (((fderiv ℝ u z₀ 1) ^ 2 + (fderiv ℝ u z₀ I) ^ 2) /
          normalGraphChartMetric X z₀) ≤ cm2DeltaStabilityThreshold δ := fun z₀ hz₀ =>
    cm2_matched_sheet_pointwise_graph g₁ embedded₂ smoothY₁ isometric₁ regular₁ regular₂
      minimal₁ minimal₂ unit₂ perpendicular₂ Ω Φ analytic conformal immersed hdensΦ
      hB hr hδ hsmall curv₁ matchMap hmatchCont G₂ u huSpec hz₀
  have huCont : ContinuousOn u Ω := fun z hz => (hpointwise z hz).1.continuousAt.continuousWithinAt
  have hsign : (∀ z ∈ Ω, 0 < u z) ∨ (∀ z ∈ Ω, u z < 0) := by
    rcases lt_or_gt_of_ne (hpointwise z_star hz_star).2.1 with hneg | hpos
    · right
      intro z hz
      by_contra hge
      have h0mem : (0 : ℝ) ∈ Icc (u z_star) (u z) := ⟨hneg.le, not_lt.mp hge⟩
      obtain ⟨w, hw, hw0⟩ := connΩ.intermediate_value hz_star hz huCont h0mem
      exact (hpointwise w hw).2.1 hw0
    · left
      intro z hz
      by_contra hle
      have h0mem : (0 : ℝ) ∈ Icc (u z) (u z_star) := ⟨not_lt.mp hle, hpos.le⟩
      obtain ⟨w, hw, hw0⟩ := connΩ.intermediate_value hz hz_star huCont h0mem
      exact (hpointwise w hw).2.1 hw0
  rcases hsign with hposU | hnegU
  · have hUX : surfaceCartesianEquiv ∘ (coordinateToEuclidean ∘ X) = X := by
      funext z; exact surfaceCartesian_toEuclidean (X z)
    have hsmoothU' : ContDiffOn ℝ ∞ u Ω := fun z hz => (hpointwise z hz).1.contDiffWithinAt
    refine cm2_positive_normal_graph_chart_delta_stable g₁ Φ Ω hΦsrc hδ smoothU harmonicU
      conformalU regularU isometricΦ hsmoothU' hposU ?_ ?_ smoothf compactf supportf
    · intro z hz; rw [hUX]; exact (hpointwise z hz).2.2.2
    · intro z hz; rw [hUX]; exact (hpointwise z hz).2.2.1
  · let ΩbarSet : Set ℂ := Complex.conjCLE '' (Ω : Set ℂ)
    have hΩbarOpen : IsOpen ΩbarSet := Complex.conjCLE.toHomeomorph.isOpenMap _ Ω.isOpen
    let Ωbar : TopologicalSpace.Opens ℂ := ⟨ΩbarSet, hΩbarOpen⟩
    have hconjMem : ∀ z, z ∈ Ωbar ↔ Complex.conjCLE z ∈ Ω := fun z => by
      constructor
      · rintro ⟨w, hw, rfl⟩; simpa using hw
      · intro hz; exact ⟨Complex.conjCLE z, hz, by simp⟩
    let Xbar : ℂ → Fin 3 → ℝ := X ∘ Complex.conjCLE
    let ubar : ℂ → ℝ := fun z => -u (Complex.conjCLE z)
    have honYbar : ∀ z ∈ Ωbar, Xbar z ∈ range Y₁ := fun z hz => onYΩ _ ((hconjMem z).mp hz)
    have hbarData : ∀ z ∈ Ωbar,
        AnalyticAt ℝ Xbar z ∧ ConformalCoordinateDerivatives Xbar z ∧
        Injective (fderiv ℝ Xbar z) ∧
        fderiv ℝ Xbar z 1 = fderiv ℝ X (Complex.conjCLE z) 1 ∧
        fderiv ℝ Xbar z I = -fderiv ℝ X (Complex.conjCLE z) I ∧
        harmonicChartNormal Xbar z = -n (Complex.conjCLE z) := fun z hz =>
      cm2_conformal_disk_conjugate_data (analytic _ ((hconjMem z).mp hz))
        (conformal _ ((hconjMem z).mp hz)) (immersed _ ((hconjMem z).mp hz))
    have hinjXbar : InjOn Xbar Ωbar := by
      intro z₁ hz₁ z₂ hz₂ heq
      exact Complex.conjCLE.injective (injX ((hconjMem z₁).mp hz₁) ((hconjMem z₂).mp hz₂) heq)
    obtain ⟨Φbar, hΦbarsrc, hYΦbar, hisoΦbar⟩ := cm2_conformal_disk_partialDiffeomorph g₁ embedded₁
      smoothY₁ isometric₁ regular₁ Ωbar honYbar
      (fun z hz => (hbarData z hz).1.contDiffAt) (fun z hz => (hbarData z hz).2.2.1) hinjXbar
    obtain ⟨smoothUbar, harmonicUbar, conformalUbar, regularUbar, _⟩ :=
      cm2_conformal_disk_curvature_density g₁ embedded₁ regular₁ minimal₁ Ωbar Φbar hΦbarsrc honYbar
        (fun z hz => (hbarData z hz).1) (fun z hz => (hbarData z hz).2.1)
        (fun z hz => (hbarData z hz).2.2.1) hisoΦbar
    have hImgEq : Φbar '' (Ωbar : Set ℂ) = Φ '' (Ω : Set ℂ) := by
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        refine ⟨Complex.conjCLE z, (hconjMem z).mp hz, ?_⟩
        exact embedded₁.injective ((hYΦ _ ((hconjMem z).mp hz)).trans (hYΦbar z hz).symm)
      · rintro ⟨w, hw, rfl⟩
        have hmem : Complex.conjCLE w ∈ Ωbar := (hconjMem _).mpr (by simpa using hw)
        refine ⟨Complex.conjCLE w, hmem, ?_⟩
        apply embedded₁.injective
        rw [hYΦbar _ hmem]
        change X (Complex.conjCLE (Complex.conjCLE w)) = Y₁ (Φ w)
        simp [hYΦ w hw]
    have hsmoothUbar : ContDiffOn ℝ ∞ ubar Ωbar := fun z hz =>
      (((hpointwise _ ((hconjMem z).mp hz)).1.comp z
        Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt).neg).contDiffWithinAt
    have hposUbar : ∀ z ∈ Ωbar, 0 < ubar z := fun z hz =>
      neg_pos.mpr (hnegU _ ((hconjMem z).mp hz))
    have hUXbar : surfaceCartesianEquiv ∘ (coordinateToEuclidean ∘ Xbar) = Xbar := by
      funext z; exact surfaceCartesian_toEuclidean (Xbar z)
    refine cm2_positive_normal_graph_chart_delta_stable g₁ Φbar Ωbar (by rw [hΦbarsrc]) hδ
      smoothUbar harmonicUbar conformalUbar regularUbar hisoΦbar hsmoothUbar hposUbar ?_ ?_
      smoothf compactf (by rw [hImgEq]; exact supportf)
    · intro z hz
      rw [hUXbar]
      have hw : Complex.conjCLE z ∈ Ω := (hconjMem z).mp hz
      have hsmw := (hpointwise _ hw).2.2.2
      have hmEq : normalGraphChartMetric Xbar z = normalGraphChartMetric X (Complex.conjCLE z) := by
        unfold normalGraphChartMetric planePartial
        rw [(hbarData z hz).2.2.2.1]
      have hfdN : ∀ v : ℂ, fderiv ℝ (harmonicChartNormal Xbar) z v =
          -fderiv ℝ n (Complex.conjCLE z) (Complex.conjCLE v) := by
        intro v
        have hloc : harmonicChartNormal Xbar =ᶠ[𝓝 z] (-(n ∘ Complex.conjCLE)) :=
          Filter.eventually_of_mem (Ωbar.isOpen.mem_nhds hz) fun w hw' => (hbarData w hw').2.2.2.2.2
        have hdiffN : DifferentiableAt ℝ n (Complex.conjCLE z) :=
          (harmonicChartNormal_data (analytic _ hw) (conformal _ hw) (immersed _ hw)).1.differentiableAt
        have hcomp := (hdiffN.hasFDerivAt.comp z Complex.conjCLE.toContinuousLinearMap.hasFDerivAt).neg
        rw [hloc.fderiv_eq, hcomp.fderiv]
        rfl
      have hPEq : jacobiPotentialDensity Xbar z = jacobiPotentialDensity X (Complex.conjCLE z) := by
        unfold jacobiPotentialDensity planePartial
        dsimp only
        rw [hfdN 1, hfdN I]
        simp [neg_dotProduct, dotProduct_neg, n]
      have hfdU : ∀ v : ℂ, fderiv ℝ ubar z v = -fderiv ℝ u (Complex.conjCLE z) (Complex.conjCLE v) := by
        intro v
        have hdiffU : DifferentiableAt ℝ u (Complex.conjCLE z) :=
          (hpointwise _ hw).1.differentiableAt (by simp)
        have hcomp := (hdiffU.hasFDerivAt.comp z Complex.conjCLE.toContinuousLinearMap.hasFDerivAt).neg
        change fderiv ℝ (-(u ∘ Complex.conjCLE)) z v = _
        rw [hcomp.fderiv]
        rfl
      have hgradEq : fderiv ℝ ubar z 1 ^ 2 + fderiv ℝ ubar z I ^ 2 =
          fderiv ℝ u (Complex.conjCLE z) 1 ^ 2 + fderiv ℝ u (Complex.conjCLE z) I ^ 2 := by
        rw [hfdU 1, hfdU I]
        simp
      have habsEq : |ubar z| = |u (Complex.conjCLE z)| := abs_neg _
      rw [hmEq, hPEq, hgradEq, habsEq]
      exact hsmw
    · intro z hz
      rw [hUXbar]
      have hw : Complex.conjCLE z ∈ Ω := (hconjMem z).mp hz
      have hloc : (fun w => Xbar w + ubar w • harmonicChartNormal Xbar w) =ᶠ[𝓝 z]
          (fun w => (fun y => X y + u y • n y) (Complex.conjCLE w)) := by
        filter_upwards [Ωbar.isOpen.mem_nhds hz] with w hw'
        dsimp only [Xbar, ubar, Function.comp_apply]
        rw [(hbarData w hw').2.2.2.2.2, neg_smul, smul_neg, neg_neg]
      rw [coordinateMeanCurvature_congr hloc]
      have hFsm : ContDiffAt ℝ ∞ (fun w => X (Complex.conjCLE w) + u (Complex.conjCLE w) • n (Complex.conjCLE w)) z :=
        ((analytic _ hw).contDiffAt.add ((hpointwise _ hw).1.smul
          (harmonicChartNormal_data (analytic _ hw) (conformal _ hw) (immersed _ hw)).1.contDiffAt)).comp z
          Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt
      have honY₂ : ∀ᶠ w in 𝓝 z, X (Complex.conjCLE w) + u (Complex.conjCLE w) • n (Complex.conjCLE w) ∈ range Y₂ := by
        filter_upwards [Ωbar.isOpen.mem_nhds hz] with w hw'
        obtain ⟨b_w, _, _, _, hhit_w, _, _⟩ := huSpec (Complex.conjCLE w) ((hconjMem w).mp hw')
        exact ⟨(G₂ (Complex.conjCLE w) ((hconjMem w).mp hw')).parameter b_w, hhit_w.symm⟩
      have : Nonempty M₂ := ⟨matchMap z_star⟩
      let σ₂ : ℂ → M₂ := fun w => Function.invFun Y₂ (X (Complex.conjCLE w) + u (Complex.conjCLE w) • n (Complex.conjCLE w))
      have hsame : (fun w => X (Complex.conjCLE w) + u (Complex.conjCLE w) • n (Complex.conjCLE w)) =ᶠ[𝓝 z] Y₂ ∘ σ₂ := by
        filter_upwards [honY₂] with w hw'
        exact (Function.invFun_eq hw').symm
      rw [coordinateMeanCurvature_congr hsame]
      exact embedded_minimal_surface_parameter embedded₂ regular₂ minimal₂
        (hFsm.congr_of_eventuallyEq hsame.symm)

end CM2Cor213SheetPropagation
end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm2MatchedSheetTau_pos
#print axioms TwoAxisHelicoid.cm2MatchedSheetRho_pos
#print axioms TwoAxisHelicoid.cm2_matched_sheet_normal_graph_delta_stable
