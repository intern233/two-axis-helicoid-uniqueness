import TwoAxisHelicoid.PositiveGraphStability
import TwoAxisHelicoid.HalfStableSurfaceTransfer
import TwoAxisHelicoid.ConformalChartWeightedStability

/-!
# CM II Corollary 2.13, Part 1: arbitrary `δ`-stability from a small positive normal graph
and conformal-disk orientation reversal

Generalizes CM II Lemma 2.6 (`PositiveGraphStability` and `HalfStableSurfaceTransfer`) from
`½`-stability to arbitrary `δ`-stability (`δ > 0`, Jacobi potential `-2 (1 - δ) K = (1 - δ) |A|²`)
under the explicit smallness threshold `|u||A| + |∇u| ≤ cm2DeltaStabilityThreshold δ`:

* `cm2_positive_graph_barta_pointwise_delta`: pointwise logarithmic Barta inequality for weight
  `1 - δ` (`0 < δ ≤ 1/2`).
* `cm2_positive_normal_graph_delta_stable`: chart-level `δ`-stability on an open conformal harmonic
  domain `Ω ⊆ ℂ` for every `δ > 0`.
* `cm2_positive_normal_graph_domain_delta_stable`: intrinsic `δ`-stability for `euclideanChartMetric`
  via `conformal_chart_weighted_intrinsic_stability`.
* `cm2_positive_normal_graph_chart_delta_stable`: abstract-surface `δ`-stability on `Φ '' N ⊆ M`
  for every `δ > 0`.
* `cm2_conformal_disk_conjugate_data`: composing a conformal analytic regular immersion `X` with
  complex conjugation `Complex.conjCLE` preserves analyticity, conformality, regularity, and
  injectivity on `ball 0 1` while negating `harmonicChartNormal X`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
section CM2Cor213DeltaStability

open Complex Set Filter MeasureTheory Matrix InnerProductSpace Manifold Bundle Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open scoped Topology ContDiff Manifold BigOperators RealInnerProductSpace

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

private local instance cm2Cor213DeltaOpensLocallyCompact (N : TopologicalSpace.Opens ℂ) :
    LocallyCompactSpace N :=
  N.isOpen.locallyCompactSpace

private local instance cm2Cor213DeltaOpensSigmaCompact (N : TopologicalSpace.Opens ℂ) :
    SigmaCompactSpace N := by infer_instance

private local instance cm2Cor213DeltaManifoldOpensSigmaCompact {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M]
    (W : TopologicalSpace.Opens M) : SigmaCompactSpace W := by
  let _instSC : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact ℂ M
  let _instLC : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ,ℂ)
  let _instLCW : LocallyCompactSpace W := W.isOpen.locallyCompactSpace
  infer_instance

/-- Smallness threshold `min (1/100) (min δ (1/2) / 60)` ensuring `δ`-stability in CM II Lemma 2.6
and Corollary 2.13 for any `δ > 0`. -/
def cm2DeltaStabilityThreshold (δ : ℝ) : ℝ :=
  min (1 / 100) (min δ (1 / 2) / 60)

theorem cm2DeltaStabilityThreshold_pos {δ : ℝ} (hδ : 0 < δ) :
    0 < cm2DeltaStabilityThreshold δ := by
  unfold cm2DeltaStabilityThreshold
  have hmin : 0 < min δ (1 / 2) := lt_min hδ (by norm_num)
  exact lt_min (by norm_num) (by linarith)

theorem cm2DeltaStabilityThreshold_le_one_hundredth (δ : ℝ) :
    cm2DeltaStabilityThreshold δ ≤ 1 / 100 :=
  min_le_left _ _

theorem cm2DeltaStabilityThreshold_le_div {δ : ℝ} (hδ : δ ≤ 1 / 2) :
    cm2DeltaStabilityThreshold δ ≤ δ / 60 := by
  unfold cm2DeltaStabilityThreshold
  rw [min_eq_left hδ]
  exact min_le_right _ _

/-- Pointwise logarithmic Barta inequality for arbitrary `δ ∈ (0, 1/2]` and `ε ≤ min (1/100) (δ/60)`:
with `C_p = (1 - δ/4)⁻¹ + 6 * (δ/60)`, the divergence-form integrand is bounded above by
`C_p * ((p1² + p2²) - (1 - δ) * s² * φ²)`. -/
theorem cm2_positive_graph_barta_pointwise_delta
    {δ ε s κ a11 a12 a22 β1 β2 φ p1 p2 w1 w2 : ℝ}
    (hδ0 : 0 < δ) (hδhalf : δ ≤ 1 / 2)
    (hε : 0 ≤ ε) (hε' : ε ≤ min (1 / 100) (δ / 60))
    (h11 : |a11| ≤ 3 * ε) (h12 : |a12| ≤ 3 * ε) (h22 : |a22| ≤ 3 * ε) (hκ : |κ| ≤ ε)
    (hβ1 : |β1| ≤ s * ε) (hβ2 : |β2| ≤ s * ε) :
    let Cp : ℝ := (1 - δ / 4)⁻¹ + 6 * (δ / 60)
    2 * φ * (p1 * ((1 + a11) * w1 + a12 * w2) + p2 * (a12 * w1 + (1 + a22) * w2)) -
        φ ^ 2 * (w1 * ((1 + a11) * w1 + a12 * w2) + w2 * (a12 * w1 + (1 + a22) * w2)) +
        φ ^ 2 * (β1 * w1 + β2 * w2 - (1 - κ) * s ^ 2) ≤
      Cp * ((p1 ^ 2 + p2 ^ 2) - (1 - δ) * s ^ 2 * φ ^ 2) := by
  intro Cp
  set t : ℝ := 1 - δ / 4 with htdef
  have htpos : 0 < t := by rw [htdef]; linarith
  have hε60 : ε ≤ δ / 60 := hε'.trans (min_le_right _ _)
  -- Young inequalities with parameter `t = 1 - δ/4`
  have young_t (p w : ℝ) : 2 * φ * p * w ≤ t * (φ ^ 2 * w ^ 2) + t⁻¹ * p ^ 2 := by
    have hmul : 0 ≤ (t * (φ * w) - p) ^ 2 := sq_nonneg _
    have hdiv : 0 ≤ (t * (φ * w) - p) ^ 2 / t := div_nonneg hmul htpos.le
    have hident : (t * (φ * w) - p) ^ 2 / t =
        t * (φ ^ 2 * w ^ 2) + t⁻¹ * p ^ 2 - 2 * φ * p * w := by
      field_simp [htpos.ne']
      ring
    linarith
  have y1 := young_t p1 w1
  have y2 := young_t p2 w2
  -- Coefficient cross terms
  have c11 := graph_cross_term_le (φ := φ) (p := p1) (w := w1) h11
  have c12 := graph_cross_term_le (φ := φ) (p := p1) (w := w2) h12
  have c21 := graph_cross_term_le (φ := φ) (p := p2) (w := w1) h12
  have c22 := graph_cross_term_le (φ := φ) (p := p2) (w := w2) h22
  -- Quadratic form in w
  have neg12 : |-a12| ≤ 3 * ε := by rwa [abs_neg]
  have q12 := graph_cross_term_le (φ := 1) (p := w1) (w := w2) neg12
  have lower11 : -(3 * ε) * w1 ^ 2 ≤ a11 * w1 ^ 2 :=
    mul_le_mul_of_nonneg_right (abs_le.mp h11).1 (sq_nonneg w1)
  have lower22 : -(3 * ε) * w2 ^ 2 ≤ a22 * w2 ^ 2 :=
    mul_le_mul_of_nonneg_right (abs_le.mp h22).1 (sq_nonneg w2)
  have form : (1 - 6 * ε) * (w1 ^ 2 + w2 ^ 2) ≤
      w1 * ((1 + a11) * w1 + a12 * w2) + w2 * (a12 * w1 + (1 + a22) * w2) := by
    linarith [lower11, lower22, q12]
  have formφ := mul_le_mul_of_nonneg_left form (sq_nonneg φ)
  -- Drift terms: `β * w ≤ (δ/16) * s² + (4/δ) * ε² * w²`
  have drift (β w : ℝ) (hβ : |β| ≤ s * ε) :
      β * w ≤ (δ / 16) * s ^ 2 + (4 / δ) * ε ^ 2 * w ^ 2 := by
    have step : β * w ≤ s * ε * |w| :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hβ (abs_nonneg w))
    have hsq : 0 ≤ (δ / 4 * s - 2 * ε * |w|) ^ 2 / δ := div_nonneg (sq_nonneg _) hδ0.le
    have habs : |w| ^ 2 = w ^ 2 := sq_abs w
    have hident : (δ / 4 * s - 2 * ε * |w|) ^ 2 / δ =
        (δ / 16) * s ^ 2 + (4 / δ) * ε ^ 2 * w ^ 2 - s * ε * |w| := by
      have h1 : (δ / 4 * s - 2 * ε * |w|) ^ 2 =
          δ ^ 2 / 16 * s ^ 2 + 4 * ε ^ 2 * |w| ^ 2 - δ * (s * ε * |w|) := by ring
      rw [h1, habs]
      field_simp [hδ0.ne']
    linarith only [step, hsq, hident]
  have driftSum : β1 * w1 + β2 * w2 ≤ (δ / 8) * s ^ 2 + (4 / δ) * ε ^ 2 * (w1 ^ 2 + w2 ^ 2) := by
    have d1 := drift β1 w1 hβ1
    have d2 := drift β2 w2 hβ2
    linarith only [d1, d2]
  have potential : -(1 - κ) * s ^ 2 ≤ -(1 - ε) * s ^ 2 := by
    have : κ ≤ ε := (abs_le.mp hκ).2
    have hsub := mul_nonneg (sub_nonneg.mpr this) (sq_nonneg s)
    linarith only [hsub]
  have driftφ := mul_le_mul_of_nonneg_left (add_le_add driftSum potential) (sq_nonneg φ)
  -- Combine coefficient bounds
  have W0 : 0 ≤ φ ^ 2 * (w1 ^ 2 + w2 ^ 2) := by positivity
  have P0 : 0 ≤ p1 ^ 2 + p2 ^ 2 := by positivity
  have S0 : 0 ≤ s ^ 2 * φ ^ 2 := by positivity
  -- Coefficient of `φ² * (w1² + w2²)` is `≤ 0`
  have hWcoeff : t + 12 * ε + (4 / δ) * ε ^ 2 - 1 ≤ 0 := by
    have hmul : (4 / δ) * ε ^ 2 ≤ (4 / δ) * (δ / 60) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε hε60 2) (by positivity)
    have hsimp : (4 / δ) * (δ / 60) ^ 2 = δ / 900 := by
      field_simp [hδ0.ne']
      ring
    rw [htdef]
    linarith only [hε60, hmul, hsimp, hδ0]
  have hWterm : (t + 12 * ε + (4 / δ) * ε ^ 2 - 1) * (φ ^ 2 * (w1 ^ 2 + w2 ^ 2)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hWcoeff W0
  -- Coefficient of `p1² + p2²` is `≤ Cp`
  have hPcoeff : t⁻¹ + 6 * ε ≤ Cp := by
    dsimp only [Cp]
    linarith only [hε60]
  have hPterm : (t⁻¹ + 6 * ε) * (p1 ^ 2 + p2 ^ 2) ≤ Cp * (p1 ^ 2 + p2 ^ 2) :=
    mul_le_mul_of_nonneg_right hPcoeff P0
  -- Coefficient of `s² * φ²`: `Cp * (1 - δ) ≤ 1 - ε - δ / 8`
  have hScoeff : Cp * (1 - δ) ≤ 1 - ε - δ / 8 := by
    have hCp_eq : Cp = (1 + (δ / 10) * t) / t := by
      dsimp only [Cp]
      rw [← htdef]
      field_simp [htpos.ne']
      ring
    rw [hCp_eq, div_mul_eq_mul_div, div_le_iff₀ htpos]
    rw [htdef]
    have hδ3 : δ ^ 3 ≤ (1 / 2) * δ ^ 2 := by nlinarith only [hδ0, hδhalf, sq_nonneg δ]
    nlinarith only [hδ0, hδhalf, hε, hε60, hδ3]
  have hSterm : -(1 - ε - δ / 8) * (s ^ 2 * φ ^ 2) ≤ -(Cp * (1 - δ)) * (s ^ 2 * φ ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_right hScoeff S0
    linarith only [hmul]
  -- Assemble all terms
  have hcomb : 2 * φ * (p1 * ((1 + a11) * w1 + a12 * w2) + p2 * (a12 * w1 + (1 + a22) * w2)) -
        φ ^ 2 * (w1 * ((1 + a11) * w1 + a12 * w2) + w2 * (a12 * w1 + (1 + a22) * w2)) +
        φ ^ 2 * (β1 * w1 + β2 * w2 - (1 - κ) * s ^ 2) ≤
      (t⁻¹ + 6 * ε) * (p1 ^ 2 + p2 ^ 2) +
        (t + 12 * ε + (4 / δ) * ε ^ 2 - 1) * (φ ^ 2 * (w1 ^ 2 + w2 ^ 2)) -
        (1 - ε - δ / 8) * (s ^ 2 * φ ^ 2) := by
    linarith only [y1, y2, c11, c12, c21, c22, formφ, driftφ]
  linarith only [hcomb, hWterm, hPterm, hSterm]

/-- **Chart-level `δ`-stability from a small positive minimal normal graph** (CM II Lemma 2.6 for
arbitrary `δ > 0`): if `|u||A| + |∇u| ≤ cm2DeltaStabilityThreshold δ` on `Ω`, then
`0 ≤ ∫ (|∇φ|² - (1 - δ) P φ²)` for every smooth compactly supported `φ` with `tsupport φ ⊆ Ω`. -/
theorem cm2_positive_normal_graph_delta_stable {X : ℂ → Fin 3 → ℝ} {u : ℂ → ℝ} {Ω : Set ℂ}
    {δ : ℝ} (hδ : 0 < δ)
    (openΩ : IsOpen Ω) (harmonic : ∀ z ∈ Ω, ∀ j, HarmonicAt (fun w => X w j) z)
    (conformal : ∀ z ∈ Ω, ConformalCoordinateDerivatives X z)
    (regularX : ∀ z ∈ Ω, Function.Injective (fderiv ℝ X z))
    (smoothU : ContDiffOn ℝ ∞ u Ω) (positiveU : ∀ z ∈ Ω, 0 < u z)
    (small : ∀ z ∈ Ω, |u z| * Real.sqrt (jacobiPotentialDensity X z / normalGraphChartMetric X z) +
      Real.sqrt (((fderiv ℝ u z 1) ^ 2 + (fderiv ℝ u z I) ^ 2) / normalGraphChartMetric X z) ≤
        cm2DeltaStabilityThreshold δ)
    (minimal : ∀ z ∈ Ω,
      coordinateMeanCurvature (fun w => X w + u w • harmonicChartNormal X w) z = 0)
    {φ : ℂ → ℝ} (smoothφ : ContDiff ℝ ∞ φ) (compactφ : HasCompactSupport φ)
    (supportφ : tsupport φ ⊆ Ω) :
    0 ≤ ∫ z, (fderiv ℝ φ z 1) ^ 2 + (fderiv ℝ φ z I) ^ 2 -
      (1 - δ) * jacobiPotentialDensity X z * φ z ^ 2 := by
  have hreg (z : ℂ) (hz : z ∈ Ω) : ∀ᶠ w in 𝓝 z, (∀ j, HarmonicAt (fun p => X p j) w) ∧
      ConformalCoordinateDerivatives X w ∧ Function.Injective (fderiv ℝ X w) := by
    filter_upwards [openΩ.mem_nhds hz] with w hw
    exact ⟨harmonic w hw, conformal w hw, regularX w hw⟩
  have analyticX (z : ℂ) (hz : z ∈ Ω) : AnalyticAt ℝ X z :=
    analyticAt_pi_iff.mpr fun j => _root_.HarmonicAt.analyticAt (harmonic z hz j)
  have smoothX : ContDiffOn ℝ ∞ X Ω := fun z hz => (analyticX z hz).contDiffAt.contDiffWithinAt
  have smoothN : ContDiffOn ℝ ∞ (harmonicChartNormal X) Ω := fun z hz =>
    (harmonicChartNormal_data (analyticX z hz) (conformal z hz) (regularX z hz)).1.contDiffAt
      |>.contDiffWithinAt
  have partialC {f : ℂ → Fin 3 → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) (v : ℂ) :
      ContinuousOn (fun z => planePartial v f z) Ω :=
    (hf.continuousOn_fderiv_of_isOpen openΩ (by simp)).clm_apply continuousOn_const
  have dotC {f h : ℂ → Fin 3 → ℝ} (hf : ContinuousOn f Ω) (hh : ContinuousOn h Ω) :
      ContinuousOn (fun z => f z ⬝ᵥ h z) Ω :=
    continuousOn_finsetSum _ fun i _ =>
      ((continuous_apply i).comp_continuousOn hf).mul ((continuous_apply i).comp_continuousOn hh)
  have contG : ContinuousOn (normalGraphChartMetric X) Ω :=
    dotC (partialC smoothX 1) (partialC smoothX 1)
  have contB : ContinuousOn (normalGraphChartShapeB X) Ω :=
    (dotC (partialC smoothN 1) (partialC smoothX 1)).neg
  have contC : ContinuousOn (normalGraphChartShapeC X) Ω :=
    (dotC (partialC smoothN 1) (partialC smoothX I)).neg
  have contU : ContinuousOn u Ω := smoothU.continuousOn
  have derivU (v : ℂ) : ContinuousOn (fun z => fderiv ℝ u z v) Ω :=
    (smoothU.continuousOn_fderiv_of_isOpen openΩ (by simp)).clm_apply continuousOn_const
  have gpos (z : ℂ) (hz : z ∈ Ω) : 0 < normalGraphChartMetric X z :=
    (harmonic_chart_weingarten_frame (hreg z hz)).metric_pos
  have potential (z : ℂ) (hz : z ∈ Ω) := jacobiPotentialDensity_weingarten (hreg z hz)
  have contP : ContinuousOn (jacobiPotentialDensity X) Ω :=
    ((continuousOn_const.mul ((contB.pow 2).add (contC.pow 2))).div contG
      (fun z hz => (gpos z hz).ne')).congr (fun z hz => potential z hz)
  have zeroφ (z : ℂ) (hz : z ∉ tsupport φ) : φ z = 0 := image_eq_zero_of_notMem_tsupport hz
  have zeroDφ (z : ℂ) (hz : z ∉ tsupport φ) : fderiv ℝ φ z = 0 := by
    simpa using (notMem_tsupport_iff_eventuallyEq.mp hz).fderiv_eq
  have dφC (v : ℂ) : Continuous (fun z => fderiv ℝ φ z v) :=
    (smoothφ.continuous_fderiv (by simp)).clm_apply continuous_const
  -- Reduce to `δ' = min δ (1/2) ∈ (0, 1/2]`
  set δ' : ℝ := min δ (1 / 2) with hδ'def
  have hδ'0 : 0 < δ' := lt_min hδ (by norm_num)
  have hδ'half : δ' ≤ 1 / 2 := min_le_right _ _
  have hδ'le : δ' ≤ δ := min_le_left _ _
  have small100 (z : ℂ) (hz : z ∈ Ω) :
      |u z| * Real.sqrt (jacobiPotentialDensity X z / normalGraphChartMetric X z) +
        Real.sqrt (((fderiv ℝ u z 1) ^ 2 + (fderiv ℝ u z I) ^ 2) / normalGraphChartMetric X z) ≤
          1 / 100 :=
    (small z hz).trans (cm2DeltaStabilityThreshold_le_one_hundredth δ)
  have bounds (z : ℂ) (hz : z ∈ Ω) := normal_graph_chart_coefficient_bounds (hreg z hz) (small100 z hz)
  obtain ⟨cXX, cXY, cYY, cDX, cDY, cK⟩ := normal_graph_coefficients_continuousOn contG contB contC
    contU (derivU 1) (derivU I) gpos (fun z hz => (bounds z hz).1)
  let η : ℂ → ℝ := fun z => φ z ^ 2 * (u z)⁻¹
  have zeroη (z : ℂ) (hz : z ∉ tsupport φ) : η z = 0 := by simp [η, zeroφ z hz]
  have smoothη : ContDiff ℝ ∞ η :=
    contDiff_of_contDiffOn_of_zero_off openΩ (isClosed_tsupport φ) supportφ
      ((smoothφ.contDiffOn.pow 2).mul (smoothU.inv fun z hz => (positiveU z hz).ne')) zeroη
  have compactη : HasCompactSupport η := HasCompactSupport.intro compactφ zeroη
  have supportη : tsupport η ⊆ Ω := by
    refine (closure_minimal ?_ (isClosed_tsupport φ)).trans supportφ
    intro z hz
    by_contra outside
    exact hz (zeroη z outside)
  have weak := normal_graph_minimal_divergence_form openΩ harmonic conformal regularX smoothU
    small100 minimal smoothη compactη supportη
  set Cp : ℝ := (1 - δ' / 4)⁻¹ + 6 * (δ' / 60) with hCpdef
  have hCpPos : 0 < Cp := by
    have h1 : 0 < 1 - δ' / 4 := by linarith
    have h2 : 0 < (1 - δ' / 4)⁻¹ := inv_pos.mpr h1
    have h3 : 0 < 6 * (δ' / 60) := by linarith
    linarith
  set R : ℂ → ℝ := fun z => Cp * (((fderiv ℝ φ z 1) ^ 2 + (fderiv ℝ φ z I) ^ 2) -
    (1 - δ') * jacobiPotentialDensity X z * φ z ^ 2) with hRdef
  have zeroDη (z : ℂ) (hz : z ∉ tsupport φ) : fderiv ℝ η z = 0 := by
    have germ : η =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hz] with y hy
      exact zeroη y hy
    simpa using germ.fderiv_eq
  have dηC (v : ℂ) : Continuous (fun z => fderiv ℝ η z v) :=
    (smoothη.continuous_fderiv (by simp)).clm_apply continuous_const
  have integrableR : Integrable R :=
    integrable_of_continuousOn_of_zero_off openΩ compactφ supportφ
      (continuousOn_const.mul ((((dφC 1).pow 2).add ((dφC I).pow 2)).continuousOn.sub
        ((continuousOn_const.mul contP).mul (smoothφ.continuous.pow 2).continuousOn)))
      (fun z hz => by simp [R, zeroφ z hz, zeroDφ z hz])
  have integrableGoal : Integrable (fun z => (fderiv ℝ φ z 1) ^ 2 + (fderiv ℝ φ z I) ^ 2 -
      (1 - δ) * jacobiPotentialDensity X z * φ z ^ 2) :=
    integrable_of_continuousOn_of_zero_off openΩ compactφ supportφ
      ((((dφC 1).pow 2).add ((dφC I).pow 2)).continuousOn.sub
        ((continuousOn_const.mul contP).mul (smoothφ.continuous.pow 2).continuousOn))
      (fun z hz => by simp [zeroφ z hz, zeroDφ z hz])
  have hR_nonneg : 0 ≤ ∫ z, R z := by
    rw [← weak]
    apply integral_mono ?_ integrableR ?_
    · apply integrable_of_continuousOn_of_zero_off openΩ compactη supportη
      · exact (((dηC 1).continuousOn.mul (((continuousOn_const.add cXX).mul (derivU 1)).add
            (cXY.mul (derivU I)))).add ((dηC I).continuousOn.mul ((cXY.mul (derivU 1)).add
            ((continuousOn_const.add cYY).mul (derivU I))))).add (smoothη.continuous.continuousOn.mul
            (((contP.neg.mul contU).add ((cDX.mul (derivU 1)).add (cDY.mul (derivU I)))).add
              ((cK.mul contP).mul contU)))
      · intro z hz
        have e0 : η z = 0 := image_eq_zero_of_notMem_tsupport hz
        have d0 : fderiv ℝ η z = 0 := by
          simpa using (notMem_tsupport_iff_eventuallyEq.mp hz).fderiv_eq
        simp [e0, d0]
    · intro z
      dsimp only
      by_cases hz : z ∈ Ω
      · have hu : 0 < u z := positiveU z hz
        have huD : DifferentiableAt ℝ u z :=
          (smoothU.contDiffAt (openΩ.mem_nhds hz)).differentiableAt (by simp)
        have hφD : DifferentiableAt ℝ φ z := smoothφ.differentiable (by simp) z
        have has : HasFDerivAt (fun y => φ y ^ 2 * (u y)⁻¹) _ z :=
          (hφD.hasFDerivAt.pow 2).mul ((hasFDerivAt_inv hu.ne').comp z huD.hasFDerivAt)
        have dη (v : ℂ) : fderiv ℝ η z v =
            φ z ^ 2 * (-((u z ^ 2)⁻¹ * fderiv ℝ u z v)) + (u z)⁻¹ * (2 * φ z * fderiv ℝ φ z v) := by
          show fderiv ℝ (fun y => φ y ^ 2 * (u y)⁻¹) z v = _
          rw [has.fderiv]
          simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, nsmul_eq_mul,
            ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply]
          ring
        obtain ⟨_, bXX, bXY, bYY, bK, bDX, bDY⟩ := bounds z hz
        have Pnonneg : 0 ≤ jacobiPotentialDensity X z := by
          rw [potential z hz]
          have := gpos z hz
          positivity
        have hsP : Real.sqrt (jacobiPotentialDensity X z) ^ 2 = jacobiPotentialDensity X z :=
          Real.sq_sqrt Pnonneg
        have εnonneg : 0 ≤ |u z| * Real.sqrt (jacobiPotentialDensity X z / normalGraphChartMetric X z) +
            Real.sqrt (((fderiv ℝ u z 1) ^ 2 + (fderiv ℝ u z I) ^ 2) / normalGraphChartMetric X z) := by
          positivity
        have gradSmall : Real.sqrt (((fderiv ℝ u z 1) ^ 2 + (fderiv ℝ u z I) ^ 2) /
              normalGraphChartMetric X z) ≤
            |u z| * Real.sqrt (jacobiPotentialDensity X z / normalGraphChartMetric X z) +
            Real.sqrt (((fderiv ℝ u z 1) ^ 2 + (fderiv ℝ u z I) ^ 2) / normalGraphChartMetric X z) := by
          have : 0 ≤ |u z| * Real.sqrt (jacobiPotentialDensity X z / normalGraphChartMetric X z) := by
            positivity
          linarith
        have driftScale : Real.sqrt (jacobiPotentialDensity X z / normalGraphChartMetric X z) *
            Real.sqrt ((fderiv ℝ u z 1) ^ 2 + (fderiv ℝ u z I) ^ 2) =
            Real.sqrt (jacobiPotentialDensity X z) *
              Real.sqrt (((fderiv ℝ u z 1) ^ 2 + (fderiv ℝ u z I) ^ 2) /
                normalGraphChartMetric X z) := by
          rw [Real.sqrt_div' _ (gpos z hz).le, Real.sqrt_div' _ (gpos z hz).le]
          ring
        have driftBound (β : ℝ) (hβ : |β| ≤ Real.sqrt (jacobiPotentialDensity X z /
            normalGraphChartMetric X z) * Real.sqrt ((fderiv ℝ u z 1) ^ 2 + (fderiv ℝ u z I) ^ 2)) :
            |β| ≤ Real.sqrt (jacobiPotentialDensity X z) * (|u z| * Real.sqrt
              (jacobiPotentialDensity X z / normalGraphChartMetric X z) + Real.sqrt
              (((fderiv ℝ u z 1) ^ 2 + (fderiv ℝ u z I) ^ 2) / normalGraphChartMetric X z)) := by
          rw [driftScale] at hβ
          exact hβ.trans (mul_le_mul_of_nonneg_left gradSmall (Real.sqrt_nonneg _))
        have hsmall' : |u z| * Real.sqrt (jacobiPotentialDensity X z / normalGraphChartMetric X z) +
            Real.sqrt (((fderiv ℝ u z 1) ^ 2 + (fderiv ℝ u z I) ^ 2) / normalGraphChartMetric X z) ≤
              min (1 / 100) (δ' / 60) := small z hz
        have barta := cm2_positive_graph_barta_pointwise_delta hδ'0 hδ'half εnonneg hsmall'
          bXX bXY bYY bK (driftBound _ bDX) (driftBound _ bDY)
          (φ := φ z) (p1 := fderiv ℝ φ z 1) (p2 := fderiv ℝ φ z I)
          (w1 := fderiv ℝ u z 1 / u z) (w2 := fderiv ℝ u z I / u z)
        rw [hsP] at barta
        refine le_of_eq_of_le ?_ (barta.trans_eq (by simp only [R, hCpdef]))
        rw [dη 1, dη I]
        simp only [η]
        field_simp
        ring
      · have outside : z ∉ tsupport φ := fun h => hz (supportφ h)
        simp [R, zeroφ z outside, zeroDφ z outside, zeroDη z outside, zeroη z outside]
  have hδ'_int : 0 ≤ ∫ z, (fderiv ℝ φ z 1) ^ 2 + (fderiv ℝ φ z I) ^ 2 -
      (1 - δ') * jacobiPotentialDensity X z * φ z ^ 2 := by
    have hmul : (∫ z, R z) = Cp * ∫ z, (fderiv ℝ φ z 1) ^ 2 + (fderiv ℝ φ z I) ^ 2 -
        (1 - δ') * jacobiPotentialDensity X z * φ z ^ 2 := by
      simp only [R]
      exact integral_const_mul Cp _
    rw [hmul] at hR_nonneg
    exact nonneg_of_mul_nonneg_right hR_nonneg hCpPos
  refine hδ'_int.trans (integral_mono (integrableR.const_mul Cp⁻¹ |>.congr
    (Eventually.of_forall fun z => by simp only [R]; field_simp [hCpPos.ne'])) integrableGoal ?_)
  intro z
  by_cases hz : z ∈ Ω
  · have Pnonneg : 0 ≤ jacobiPotentialDensity X z := by
      rw [potential z hz]
      have := gpos z hz
      positivity
    have hprod : (1 - δ) * jacobiPotentialDensity X z * φ z ^ 2 ≤
        (1 - δ') * jacobiPotentialDensity X z * φ z ^ 2 := by
      have : (1 - δ) ≤ (1 - δ') := by linarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this Pnonneg) (sq_nonneg _)
    linarith
  · have outside : z ∉ tsupport φ := fun h => hz (supportφ h)
    simp [zeroφ z outside, zeroDφ z outside]

/-- **Conformal domain `δ`-stability** (CM II Lemma 2.6 for arbitrary `δ > 0`): intrinsic
`(1 - δ)`-weighted Jacobi stability on `euclideanChartMetric N U`. -/
theorem cm2_positive_normal_graph_domain_delta_stable (N : TopologicalSpace.Opens ℂ)
    {δ : ℝ} (hδ : 0 < δ)
    {U : ℂ → EuclideanSpace ℝ (Fin 3)} (smooth : ContDiffOn ℝ ∞ U N)
    (harmonic : ∀ z ∈ N, HarmonicAt U z)
    (conformal : ∀ z ∈ N, ⟪fderiv ℝ U z 1, fderiv ℝ U z I⟫ = 0 ∧ ‖fderiv ℝ U z 1‖ = ‖fderiv ℝ U z I‖)
    (regular : ∀ z ∈ N, Function.Injective (fderiv ℝ U z))
    {u : ℂ → ℝ} (smoothU : ContDiffOn ℝ ∞ u N) (positiveU : ∀ z ∈ N, 0 < u z)
    (small : ∀ z ∈ N, |u z| * Real.sqrt (jacobiPotentialDensity (surfaceCartesianEquiv ∘ U) z /
        normalGraphChartMetric (surfaceCartesianEquiv ∘ U) z) +
      Real.sqrt (((fderiv ℝ u z 1) ^ 2 + (fderiv ℝ u z I) ^ 2) /
        normalGraphChartMetric (surfaceCartesianEquiv ∘ U) z) ≤ cm2DeltaStabilityThreshold δ)
    (minimal : ∀ z ∈ N, coordinateMeanCurvature (fun w => (surfaceCartesianEquiv ∘ U) w +
      u w • harmonicChartNormal (surfaceCartesianEquiv ∘ U) w) z = 0)
    {φ : N → ℝ} (smoothφ : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ φ) (compactφ : HasCompactSupport φ) :
    0 ≤ intrinsicJacobiEnergy (euclideanChartMetric N U smooth regular)
      (fun x => -2 * (1 - δ) * surfaceGaussianCurvature (euclideanChartMetric N U smooth regular) x) φ := by
  let X := surfaceCartesianEquiv ∘ U
  have data (z : ℂ) (hz : z ∈ N) :=
    euclidean_coordinate_data_of_harmonic_conformal (harmonic z hz) (conformal z hz)
  have analytic (z : ℂ) (hz : z ∈ N) : AnalyticAt ℝ X z :=
    analyticAt_pi_iff.mpr fun j => _root_.HarmonicAt.analyticAt ((data z hz).1 j)
  have back : coordinateToEuclidean ∘ X = U := by
    funext w
    exact surfaceEuclidean_toCartesian (U w)
  have derivative (z : ℂ) (hz : z ∈ N) : fderiv ℝ U z = coordinateToEuclidean.comp (fderiv ℝ X z) := by
    rw [← back]
    exact (coordinateToEuclidean.hasFDerivAt.comp z
      (analytic z hz).differentiableAt.hasFDerivAt).fderiv
  have regularX (z : ℂ) (hz : z ∈ N) : Function.Injective (fderiv ℝ X z) := by
    intro a b hab
    apply regular z hz
    rw [derivative z hz, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hab]
  have planar : ∀ v : ℝ × ℝ → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v →
      tsupport (scalarComplexLift v) ⊆ N →
      0 ≤ planarQuadraticEnergy (fun p => (1 - δ) * jacobiPotentialDensity X (planeComplex p)) v := by
    intro v smoothV compactV supportV
    rw [planarQuadraticEnergy_eq_complex_integral (W := fun z => (1 - δ) * jacobiPotentialDensity X z)
      smoothV]
    exact cm2_positive_normal_graph_delta_stable hδ N.isOpen (fun z hz => (data z hz).1)
      (fun z hz => (data z hz).2) regularX smoothU positiveU small minimal
      (smoothV.comp Complex.equivRealProdCLM.contDiff)
      (compactV.comp_homeomorph Complex.equivRealProdCLM.toHomeomorph) supportV
  exact conformal_chart_weighted_intrinsic_stability N smooth harmonic conformal regular
    (1 - δ) planar smoothφ compactφ

/-- **Abstract-surface `δ`-stability from a small positive minimal normal graph** (CM II Lemma 2.6
for arbitrary `δ > 0`): makes `Φ '' N ⊆ M` `δ`-stable for `(M, g)`. -/
theorem cm2_positive_normal_graph_chart_delta_stable
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) (Φ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ M ∞)
    (N : TopologicalSpace.Opens ℂ) (within : (N : Set ℂ) ⊆ Φ.source)
    {δ : ℝ} (hδ : 0 < δ)
    {U : ℂ → EuclideanSpace ℝ (Fin 3)} (smooth : ContDiffOn ℝ ∞ U N)
    (harmonic : ∀ z ∈ N, HarmonicAt U z)
    (conformal : ∀ z ∈ N, ⟪fderiv ℝ U z 1, fderiv ℝ U z I⟫ = 0 ∧
      ‖fderiv ℝ U z 1‖ = ‖fderiv ℝ U z I‖)
    (regular : ∀ z ∈ N, Function.Injective (fderiv ℝ U z))
    (isometric : ∀ z ∈ N, ∀ v w : ℂ,
      g.inner (Φ z) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ z v) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Φ z w) =
        ⟪fderiv ℝ U z v, fderiv ℝ U z w⟫)
    {u : ℂ → ℝ} (smoothU : ContDiffOn ℝ ∞ u N) (positiveU : ∀ z ∈ N, 0 < u z)
    (small : ∀ z ∈ N, |u z| * Real.sqrt (jacobiPotentialDensity (surfaceCartesianEquiv ∘ U) z /
        normalGraphChartMetric (surfaceCartesianEquiv ∘ U) z) +
      Real.sqrt (((fderiv ℝ u z 1) ^ 2 + (fderiv ℝ u z I) ^ 2) /
        normalGraphChartMetric (surfaceCartesianEquiv ∘ U) z) ≤ cm2DeltaStabilityThreshold δ)
    (minimal : ∀ z ∈ N, coordinateMeanCurvature (fun w => (surfaceCartesianEquiv ∘ U) w +
      u w • harmonicChartNormal (surfaceCartesianEquiv ∘ U) w) z = 0)
    {f : M → ℝ} (smoothf : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f) (compactf : HasCompactSupport f)
    (supportf : tsupport f ⊆ Φ '' (N : Set ℂ)) :
    0 ≤ intrinsicJacobiEnergy g (fun x => -2 * (1 - δ) * surfaceGaussianCurvature g x) f := by
  let W : TopologicalSpace.Opens M := ⟨Φ '' (N : Set ℂ), image_opens_isOpen Φ within⟩
  let Ψ := DifferentialGeometry.PartialDiffeomorph.toOpensDiffeo Φ within
  have metricEq : euclideanChartMetric N U smooth regular = partialChartMetric g Φ within := by
    apply SmoothRiemannianMetric.ext_inner
    intro q v w
    exact (euclideanChartMetric_inner N U smooth regular q v w).trans
      ((isometric q q.property v w).symm.trans (partialChartMetric_inner g Φ within q v w).symm)
  have supportW : tsupport f ⊆ W := supportf
  have compactRestrict : HasCompactSupport (f ∘ (Subtype.val : W → M)) := by
    have compactPreimage : IsCompact ((Subtype.val : W → M) ⁻¹' tsupport f) :=
      Topology.IsInducing.subtypeVal.isCompact_preimage' compactf
        (by simpa only [Subtype.range_coe] using supportW)
    apply HasCompactSupport.of_support_subset_isCompact compactPreimage
    intro x hx
    exact subset_closure hx
  have smoothRestrict : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ (f ∘ (Subtype.val : W → M)) :=
    smoothf.comp (contMDiff_subtype_val (I := 𝓘(ℝ,ℂ)) (n := ∞))
  have smoothChart : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ ((f ∘ (Subtype.val : W → M)) ∘ Ψ) :=
    smoothRestrict.comp Ψ.contMDiff
  have compactChart : HasCompactSupport ((f ∘ (Subtype.val : W → M)) ∘ Ψ) :=
    compactRestrict.comp_homeomorph Ψ.toHomeomorph
  have stable := cm2_positive_normal_graph_domain_delta_stable N hδ smooth harmonic conformal regular
    smoothU positiveU small minimal smoothChart compactChart
  rw [metricEq] at stable
  have potential : (fun x => -2 * (1 - δ) * surfaceGaussianCurvature (partialChartMetric g Φ within) x) =
      ((fun x => -2 * (1 - δ) * surfaceGaussianCurvature g x) ∘ (Subtype.val : W → M)) ∘ Ψ := by
    funext q
    simp only [Function.comp_apply, partialChartMetric_gaussian_curvature g Φ within q]
    rfl
  rw [potential] at stable
  have energyChart := intrinsicJacobiEnergy_pullback (g.restrictOpen W) Ψ
    ((fun x => -2 * (1 - δ) * surfaceGaussianCurvature g x) ∘ (Subtype.val : W → M))
    (f ∘ (Subtype.val : W → M)) smoothRestrict
  have energyRestrict := intrinsicJacobiEnergy_restrictOpen g W
    (fun x => -2 * (1 - δ) * surfaceGaussianCurvature g x) smoothf supportW
  rw [← energyRestrict, ← energyChart]
  exact stable

/-! ### Orientation reversal of a conformal disk via complex conjugation -/

/-- Composing a conformal analytic regular immersion `X` with complex conjugation preserves
analyticity, conformality, regularity, and injectivity on `ball 0 1`, while negating
`harmonicChartNormal X`. -/
theorem cm2_conformal_disk_conjugate_data {X : ℂ → Fin 3 → ℝ} {z : ℂ}
    (hX : AnalyticAt ℝ X (Complex.conjCLE z))
    (hconf : ConformalCoordinateDerivatives X (Complex.conjCLE z))
    (hinj : Function.Injective (fderiv ℝ X (Complex.conjCLE z))) :
    let Xbar : ℂ → Fin 3 → ℝ := X ∘ Complex.conjCLE
    AnalyticAt ℝ Xbar z ∧
      ConformalCoordinateDerivatives Xbar z ∧
      Function.Injective (fderiv ℝ Xbar z) ∧
      fderiv ℝ Xbar z 1 = fderiv ℝ X (Complex.conjCLE z) 1 ∧
      fderiv ℝ Xbar z I = -fderiv ℝ X (Complex.conjCLE z) I ∧
      harmonicChartNormal Xbar z = -harmonicChartNormal X (Complex.conjCLE z) := by
  intro Xbar
  have hconjAn : AnalyticAt ℝ (Complex.conjCLE : ℂ → ℂ) z :=
    Complex.conjCLE.toContinuousLinearMap.analyticAt z
  have hAn : AnalyticAt ℝ Xbar z := hX.comp hconjAn
  have hfd : fderiv ℝ Xbar z =
      (fderiv ℝ X (Complex.conjCLE z)).comp Complex.conjCLE.toContinuousLinearMap :=
    (hX.differentiableAt.hasFDerivAt.comp z Complex.conjCLE.toContinuousLinearMap.hasFDerivAt).fderiv
  have h1 : fderiv ℝ Xbar z 1 = fderiv ℝ X (Complex.conjCLE z) 1 := by
    rw [hfd]
    simp
  have hI : fderiv ℝ Xbar z I = -fderiv ℝ X (Complex.conjCLE z) I := by
    rw [hfd]
    simp
  have hconfBar : ConformalCoordinateDerivatives Xbar z := by
    rw [conformalCoordinateDerivatives_iff_dot hAn.differentiableAt]
    obtain ⟨heq, horth⟩ := (conformalCoordinateDerivatives_iff_dot hX.differentiableAt).mp hconf
    rw [h1, hI, neg_dotProduct, dotProduct_neg, neg_neg, dotProduct_neg, horth, neg_zero]
    exact ⟨heq, rfl⟩
  have hinjBar : Function.Injective (fderiv ℝ Xbar z) := by
    intro a b hab
    rw [hfd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply] at hab
    exact Complex.conjCLE.injective (hinj hab)
  have hnormBar : harmonicChartNormal Xbar z = -harmonicChartNormal X (Complex.conjCLE z) := by
    unfold harmonicChartNormal planePartial
    dsimp only
    rw [h1, hI]
    have hcross : ∀ a b : Fin 3 → ℝ, a ⨯₃ (-b) = -(a ⨯₃ b) := by
      intro a b
      ext i
      fin_cases i <;> simp [crossProduct] <;> ring
    rw [hcross, smul_neg]
  exact ⟨hAn, hconfBar, hinjBar, h1, hI, hnormBar⟩

end CM2Cor213DeltaStability
end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm2_positive_graph_barta_pointwise_delta
#print axioms TwoAxisHelicoid.cm2_positive_normal_graph_delta_stable
#print axioms TwoAxisHelicoid.cm2_positive_normal_graph_domain_delta_stable
#print axioms TwoAxisHelicoid.cm2_positive_normal_graph_chart_delta_stable
#print axioms TwoAxisHelicoid.cm2_conformal_disk_conjugate_data
