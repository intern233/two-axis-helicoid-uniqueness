import TwoAxisHelicoid.PlanarDivergenceHarnack
import TwoAxisHelicoid.MinimalGraphClosedForm

/-!
# The difference of two minimal graphs in divergence form

For a graph `u` with slopes `p = ∂ₓu`, `q = ∂ᵧu` and area weight
`W = √(1 + p² + q²)` (`graphAreaWeight`), the flux `(p/W, q/W)` has divergence
`((1 + q²) pₓ - 2 p q qₓ + (1 + p²) qᵧ) / W³`, so the classical minimal graph
equation `MinimalGraphEquation` is `div (∇u / W) = 0`
(`minimalGraphFlux_divergence`).

For two graphs, the flux difference is a matrix times the gradient difference:
with `D = W₁ W₂ (W₁ + W₂)` and `s = ∇u₁ + ∇u₂`,
`∇u₂/W₂ - ∇u₁/W₁ = (W₂⁻¹ I - D⁻¹ ∇u₁ ⊗ s) (∇u₂ - ∇u₁)`
(`minimalGraph_flux_difference`). This coefficient is explicit (no secant
integral). For slopes with `p² + q² ≤ 1/4` it is uniformly elliptic with
`λ = 1/2` and has entries bounded by `Λ = 2`. Hence `w = u₂ - u₁` is a weak
solution of `div (B ∇w) = 0` without lower-order terms
(`minimal_graph_difference_weak`), and the planar Harnack inequality applies to
positive separations (`minimal_graph_separation_harnack`).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Filter MeasureTheory Metric Topology
open scoped ContDiff Topology Matrix

/-! ## The minimal surface equation in divergence form -/

/-- The first component `∂ₓu / W` of the area flux of a graph. -/
def minimalGraphFluxX (u : ℂ → ℝ) (z : ℂ) : ℝ :=
  fderiv ℝ u z 1 / graphAreaWeight (fderiv ℝ u z 1) (fderiv ℝ u z Complex.I)

/-- The second component `∂ᵧu / W` of the area flux of a graph. -/
def minimalGraphFluxY (u : ℂ → ℝ) (z : ℂ) : ℝ :=
  fderiv ℝ u z Complex.I / graphAreaWeight (fderiv ℝ u z 1) (fderiv ℝ u z Complex.I)

theorem minimalGraphFlux_contDiffAt {u : ℂ → ℝ} {z : ℂ} (hu : ContDiffAt ℝ 2 u z) :
    ContDiffAt ℝ 1 (minimalGraphFluxX u) z ∧ ContDiffAt ℝ 1 (minimalGraphFluxY u) z := by
  have hp := graphSlope_smooth hu 1
  have hq := graphSlope_smooth hu Complex.I
  have hW : ContDiffAt ℝ 1
      (fun w => graphAreaWeight (graphSlope u 1 w) (graphSlope u Complex.I w)) z :=
    ((contDiffAt_const.add (hp.pow 2)).add (hq.pow 2)).sqrt (ne_of_gt (by positivity))
  exact ⟨hp.div hW (graphAreaWeight_pos _ _).ne', hq.div hW (graphAreaWeight_pos _ _).ne'⟩

theorem minimalGraph_flux_algebra {a b e P Q W : ℝ} (hW : 0 < W)
    (hW2 : W ^ 2 = 1 + P ^ 2 + Q ^ 2) :
    (a * W - P * ((P * a + Q * b) / W)) / W ^ 2 + (e * W - Q * ((P * b + Q * e) / W)) / W ^ 2 =
      ((1 + Q ^ 2) * a - 2 * P * Q * b + (1 + P ^ 2) * e) / W ^ 3 := by
  have hW0 : W ≠ 0 := hW.ne'
  have key : (a * W - P * ((P * a + Q * b) / W)) / W ^ 2 +
      (e * W - Q * ((P * b + Q * e) / W)) / W ^ 2 =
        (a * W ^ 2 - P * (P * a + Q * b) + (e * W ^ 2 - Q * (P * b + Q * e))) / W ^ 3 := by
    field_simp
  rw [key, hW2]
  congr 1
  ring

/-- The divergence of the area flux is the minimal graph operator over `W³`. -/
theorem minimalGraphFlux_divergence {u : ℂ → ℝ} {z : ℂ} (hu : ContDiffAt ℝ 2 u z) :
    fderiv ℝ (minimalGraphFluxX u) z 1 + fderiv ℝ (minimalGraphFluxY u) z Complex.I =
      ((1 + graphSlope u Complex.I z ^ 2) * fderiv ℝ (graphSlope u 1) z 1 -
          2 * graphSlope u 1 z * graphSlope u Complex.I z *
            fderiv ℝ (graphSlope u Complex.I) z 1 +
          (1 + graphSlope u 1 z ^ 2) * fderiv ℝ (graphSlope u Complex.I) z Complex.I) /
        graphAreaWeight (graphSlope u 1 z) (graphSlope u Complex.I z) ^ 3 := by
  have hpd := (graphSlope_smooth hu 1).differentiableAt one_ne_zero
  have hqd := (graphSlope_smooth hu Complex.I).differentiableAt one_ne_zero
  obtain ⟨hX, hY⟩ := minimalGraphFlux_contDiffAt hu
  have hp1 := graph_line_deriv hpd 1
  have hq1 := graph_line_deriv hqd 1
  have hpI := graph_line_deriv hpd Complex.I
  have hqI := graph_line_deriv hqd Complex.I
  have compX := hp1.div (graphAreaWeight_deriv hp1 hq1) (graphAreaWeight_pos _ _).ne'
  have compY := hqI.div (graphAreaWeight_deriv hpI hqI) (graphAreaWeight_pos _ _).ne'
  have eX := (graph_line_deriv (hX.differentiableAt one_ne_zero) 1).unique
    (compX.congr_of_eventuallyEq (Eventually.of_forall fun s => rfl))
  have eY := (graph_line_deriv (hY.differentiableAt one_ne_zero) Complex.I).unique
    (compY.congr_of_eventuallyEq (Eventually.of_forall fun s => rfl))
  simp only [zero_smul, add_zero] at eX eY
  have hsym : fderiv ℝ (graphSlope u 1) z Complex.I = fderiv ℝ (graphSlope u Complex.I) z 1 := by
    rw [graphSlope_fderiv hu, graphSlope_fderiv hu]
    exact (hu.isSymmSndFDerivAt (by simp)).eq Complex.I 1
  rw [eX, eY, hsym]
  exact minimalGraph_flux_algebra (graphAreaWeight_pos _ _) (graphAreaWeight_sq _ _)

theorem minimalGraphFlux_divergence_zero {u : ℂ → ℝ} {z : ℂ} (hu : ContDiffAt ℝ 2 u z)
    (minimal : MinimalGraphEquation u z) :
    fderiv ℝ (minimalGraphFluxX u) z 1 + fderiv ℝ (minimalGraphFluxY u) z Complex.I = 0 := by
  have hm : (1 + graphSlope u Complex.I z ^ 2) * fderiv ℝ (graphSlope u 1) z 1 -
      2 * graphSlope u 1 z * graphSlope u Complex.I z * fderiv ℝ (graphSlope u Complex.I) z 1 +
      (1 + graphSlope u 1 z ^ 2) * fderiv ℝ (graphSlope u Complex.I) z Complex.I = 0 := minimal
  rw [minimalGraphFlux_divergence hu, hm, zero_div]

/-! ## The explicit difference coefficient -/

/-- `W₁ W₂ (W₁ + W₂)`. -/
def minimalGraphDifferenceDenominator (p₁ q₁ p₂ q₂ : ℝ) : ℝ :=
  graphAreaWeight p₁ q₁ * graphAreaWeight p₂ q₂ * (graphAreaWeight p₁ q₁ + graphAreaWeight p₂ q₂)

/-- The coefficient `W₂⁻¹ I - D⁻¹ ∇u₁ ⊗ (∇u₁ + ∇u₂)`. -/
def minimalGraphDifferenceCoefficient (p₁ q₁ p₂ q₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 / graphAreaWeight p₂ q₂ - p₁ * (p₁ + p₂) / minimalGraphDifferenceDenominator p₁ q₁ p₂ q₂,
    -(p₁ * (q₁ + q₂) / minimalGraphDifferenceDenominator p₁ q₁ p₂ q₂);
    -(q₁ * (p₁ + p₂) / minimalGraphDifferenceDenominator p₁ q₁ p₂ q₂),
    1 / graphAreaWeight p₂ q₂ - q₁ * (q₁ + q₂) / minimalGraphDifferenceDenominator p₁ q₁ p₂ q₂]

theorem graphAreaWeight_ge_one (p q : ℝ) : 1 ≤ graphAreaWeight p q := by
  have h := graphAreaWeight_sq p q
  have hpos := graphAreaWeight_pos p q
  nlinarith [sq_nonneg p, sq_nonneg q]

theorem graphAreaWeight_le_of_small {p q : ℝ} (small : p ^ 2 + q ^ 2 ≤ 1 / 4) :
    graphAreaWeight p q ≤ 9 / 8 := by
  have h := graphAreaWeight_sq p q
  have hpos := graphAreaWeight_pos p q
  nlinarith

theorem minimalGraphDifferenceDenominator_ge_two (p₁ q₁ p₂ q₂ : ℝ) :
    2 ≤ minimalGraphDifferenceDenominator p₁ q₁ p₂ q₂ := by
  unfold minimalGraphDifferenceDenominator
  have a := graphAreaWeight_ge_one p₁ q₁
  have b := graphAreaWeight_ge_one p₂ q₂
  have hab : 1 ≤ graphAreaWeight p₁ q₁ * graphAreaWeight p₂ q₂ := one_le_mul_of_one_le_of_one_le a b
  nlinarith

theorem minimalGraph_secant_scalar {p₁ q₁ p₂ q₂ W₁ W₂ x₁ x₂ : ℝ} (hW₁ : 0 < W₁) (hW₂ : 0 < W₂)
    (h₁ : W₁ ^ 2 = 1 + p₁ ^ 2 + q₁ ^ 2) (h₂ : W₂ ^ 2 = 1 + p₂ ^ 2 + q₂ ^ 2) :
    x₂ / W₂ - x₁ / W₁ = (x₂ - x₁) / W₂ -
      x₁ * ((p₁ + p₂) * (p₂ - p₁) + (q₁ + q₂) * (q₂ - q₁)) / (W₁ * W₂ * (W₁ + W₂)) := by
  have hsum : 0 < W₁ + W₂ := by linarith
  have hW₁0 : W₁ ≠ 0 := hW₁.ne'
  have hW₂0 : W₂ ≠ 0 := hW₂.ne'
  have hS : (p₁ + p₂) * (p₂ - p₁) + (q₁ + q₂) * (q₂ - q₁) = (W₂ - W₁) * (W₁ + W₂) := by
    linear_combination h₁ - h₂
  have split : x₂ / W₂ - x₁ / W₁ = (x₂ - x₁) / W₂ - x₁ * (W₂ - W₁) / (W₁ * W₂) := by
    field_simp
    ring
  rw [split, hS, ← mul_assoc, mul_div_mul_right _ _ hsum.ne']

/-- The flux difference is the coefficient times the gradient difference. -/
theorem minimalGraph_flux_difference (p₁ q₁ p₂ q₂ : ℝ) :
    minimalGraphDifferenceCoefficient p₁ q₁ p₂ q₂ *ᵥ ![p₂ - p₁, q₂ - q₁] =
      ![p₂ / graphAreaWeight p₂ q₂ - p₁ / graphAreaWeight p₁ q₁,
        q₂ / graphAreaWeight p₂ q₂ - q₁ / graphAreaWeight p₁ q₁] := by
  have hW₁ := graphAreaWeight_pos p₁ q₁
  have hW₂ := graphAreaWeight_pos p₂ q₂
  have h₁ := graphAreaWeight_sq p₁ q₁
  have h₂ := graphAreaWeight_sq p₂ q₂
  have key₀ := minimalGraph_secant_scalar (x₁ := p₁) (x₂ := p₂) hW₁ hW₂ h₁ h₂
  have key₁ := minimalGraph_secant_scalar (x₁ := q₁) (x₂ := q₂) hW₁ hW₂ h₁ h₂
  ext i
  fin_cases i
  · rw [key₀]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, minimalGraphDifferenceCoefficient,
      minimalGraphDifferenceDenominator]
    ring
  · rw [key₁]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, minimalGraphDifferenceCoefficient,
      minimalGraphDifferenceDenominator]
    ring

/-- Uniform ellipticity with `λ = 1/2` for slopes with `p² + q² ≤ 1/4`. -/
theorem minimalGraphDifferenceCoefficient_coercive {p₁ q₁ p₂ q₂ : ℝ}
    (small₁ : p₁ ^ 2 + q₁ ^ 2 ≤ 1 / 4) (small₂ : p₂ ^ 2 + q₂ ^ 2 ≤ 1 / 4) (ξ : Fin 2 → ℝ) :
    1 / 2 * (ξ 0 ^ 2 + ξ 1 ^ 2) ≤ (minimalGraphDifferenceCoefficient p₁ q₁ p₂ q₂ *ᵥ ξ) ⬝ᵥ ξ := by
  have expand : (minimalGraphDifferenceCoefficient p₁ q₁ p₂ q₂ *ᵥ ξ) ⬝ᵥ ξ =
      1 / graphAreaWeight p₂ q₂ * (ξ 0 ^ 2 + ξ 1 ^ 2) -
        1 / minimalGraphDifferenceDenominator p₁ q₁ p₂ q₂ *
          ((p₁ * ξ 0 + q₁ * ξ 1) * ((p₁ + p₂) * ξ 0 + (q₁ + q₂) * ξ 1)) := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, minimalGraphDifferenceCoefficient]
    ring
  rw [expand]
  have hW₂ := graphAreaWeight_pos p₂ q₂
  have hm : 8 / 9 ≤ 1 / graphAreaWeight p₂ q₂ := by
    rw [le_div_iff₀ hW₂]
    linarith [graphAreaWeight_le_of_small small₂]
  have hD := minimalGraphDifferenceDenominator_ge_two p₁ q₁ p₂ q₂
  have hk0 : 0 ≤ 1 / minimalGraphDifferenceDenominator p₁ q₁ p₂ q₂ :=
    (one_div_pos.mpr (by linarith)).le
  have hk : 1 / minimalGraphDifferenceDenominator p₁ q₁ p₂ q₂ ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) hD
  have hN : 0 ≤ ξ 0 ^ 2 + ξ 1 ^ 2 := by positivity
  have hX : (p₁ * ξ 0 + q₁ * ξ 1) ^ 2 ≤ 1 / 4 * (ξ 0 ^ 2 + ξ 1 ^ 2) := by
    nlinarith [sq_nonneg (p₁ * ξ 1 - q₁ * ξ 0), mul_le_mul_of_nonneg_right small₁ hN]
  have hS : (p₁ + p₂) ^ 2 + (q₁ + q₂) ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (p₁ - p₂), sq_nonneg (q₁ - q₂)]
  have hY : ((p₁ + p₂) * ξ 0 + (q₁ + q₂) * ξ 1) ^ 2 ≤ ξ 0 ^ 2 + ξ 1 ^ 2 := by
    nlinarith [sq_nonneg ((p₁ + p₂) * ξ 1 - (q₁ + q₂) * ξ 0), mul_le_mul_of_nonneg_right hS hN]
  have hXY : (p₁ * ξ 0 + q₁ * ξ 1) * ((p₁ + p₂) * ξ 0 + (q₁ + q₂) * ξ 1) ≤
      (ξ 0 ^ 2 + ξ 1 ^ 2) / 2 := by
    nlinarith [sq_nonneg ((p₁ * ξ 0 + q₁ * ξ 1) - ((p₁ + p₂) * ξ 0 + (q₁ + q₂) * ξ 1) / 2)]
  have t1 := mul_le_mul_of_nonneg_right hm hN
  have t2 := mul_le_mul_of_nonneg_left hXY hk0
  have t3 := mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ (ξ 0 ^ 2 + ξ 1 ^ 2) / 2)
  linarith

theorem minimalGraphDifference_entry_le {m t D : ℝ} (hm0 : 0 ≤ m) (hm : m ≤ 1) (hD : 2 ≤ D)
    (ht : |t| ≤ 1 / 2) : |m - t / D| ≤ 2 ∧ |-(t / D)| ≤ 2 := by
  have hDpos : 0 < D := by linarith
  have h1 : |t / D| ≤ 1 / 4 := by
    rw [abs_div, abs_of_pos hDpos, div_le_iff₀ hDpos]
    nlinarith
  have h2 := abs_add_le m (-(t / D))
  rw [← sub_eq_add_neg, abs_neg, abs_of_nonneg hm0] at h2
  constructor
  · linarith
  · rw [abs_neg]
    linarith

/-- The entries are bounded by `Λ = 2` for slopes with `p² + q² ≤ 1/4`. -/
theorem minimalGraphDifferenceCoefficient_bounded {p₁ q₁ p₂ q₂ : ℝ}
    (small₁ : p₁ ^ 2 + q₁ ^ 2 ≤ 1 / 4) (small₂ : p₂ ^ 2 + q₂ ^ 2 ≤ 1 / 4) (i j : Fin 2) :
    |minimalGraphDifferenceCoefficient p₁ q₁ p₂ q₂ i j| ≤ 2 := by
  have half (a b : ℝ) (h : a ^ 2 + b ^ 2 ≤ 1 / 4) : |a| ≤ 1 / 2 :=
    abs_le.mpr ⟨by nlinarith [sq_nonneg b, sq_nonneg (a + 1 / 2)],
      by nlinarith [sq_nonneg b, sq_nonneg (a - 1 / 2)]⟩
  have hp₁ := half p₁ q₁ small₁
  have hq₁ := half q₁ p₁ (by linarith)
  have hp₂ := half p₂ q₂ small₂
  have hq₂ := half q₂ p₂ (by linarith)
  have sum (a b : ℝ) (ha : |a| ≤ 1 / 2) (hb : |b| ≤ 1 / 2) : |a + b| ≤ 1 :=
    (abs_add_le a b).trans (by linarith)
  have prod (a b : ℝ) (ha : |a| ≤ 1 / 2) (hb : |b| ≤ 1) : |a * b| ≤ 1 / 2 := by
    rw [abs_mul]
    nlinarith [abs_nonneg a, abs_nonneg b]
  have hm0 : 0 ≤ 1 / graphAreaWeight p₂ q₂ := (one_div_pos.mpr (graphAreaWeight_pos _ _)).le
  have hm : 1 / graphAreaWeight p₂ q₂ ≤ 1 := by
    rw [div_le_one (graphAreaWeight_pos _ _)]
    exact graphAreaWeight_ge_one _ _
  have hD := minimalGraphDifferenceDenominator_ge_two p₁ q₁ p₂ q₂
  fin_cases i <;> fin_cases j
  · exact (minimalGraphDifference_entry_le hm0 hm hD (prod _ _ hp₁ (sum _ _ hp₁ hp₂))).1
  · exact (minimalGraphDifference_entry_le hm0 hm hD (prod _ _ hp₁ (sum _ _ hq₁ hq₂))).2
  · exact (minimalGraphDifference_entry_le hm0 hm hD (prod _ _ hq₁ (sum _ _ hp₁ hp₂))).2
  · exact (minimalGraphDifference_entry_le hm0 hm hD (prod _ _ hq₁ (sum _ _ hq₁ hq₂))).1

/-! ## The separation of two minimal graphs -/

/-- The difference coefficient along two graphs. -/
def minimalGraphDifferenceField (u₁ u₂ : ℂ → ℝ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  minimalGraphDifferenceCoefficient (fderiv ℝ u₁ z 1) (fderiv ℝ u₁ z Complex.I)
    (fderiv ℝ u₂ z 1) (fderiv ℝ u₂ z Complex.I)

theorem minimalGraphDifferenceField_measurable (u₁ u₂ : ℂ → ℝ) (i j : Fin 2) :
    Measurable fun z => minimalGraphDifferenceField u₁ u₂ z i j := by
  have m₁ := measurable_fderiv_apply_const ℝ u₁ (1 : ℂ)
  have n₁ := measurable_fderiv_apply_const ℝ u₁ Complex.I
  have m₂ := measurable_fderiv_apply_const ℝ u₂ (1 : ℂ)
  have n₂ := measurable_fderiv_apply_const ℝ u₂ Complex.I
  have hW (a b : ℂ → ℝ) (ha : Measurable a) (hb : Measurable b) :
      Measurable fun z => graphAreaWeight (a z) (b z) :=
    ((measurable_const.add (ha.pow_const 2)).add (hb.pow_const 2)).sqrt
  have hD : Measurable fun z => minimalGraphDifferenceDenominator (fderiv ℝ u₁ z 1)
      (fderiv ℝ u₁ z Complex.I) (fderiv ℝ u₂ z 1) (fderiv ℝ u₂ z Complex.I) :=
    ((hW _ _ m₁ n₁).mul (hW _ _ m₂ n₂)).mul ((hW _ _ m₁ n₁).add (hW _ _ m₂ n₂))
  fin_cases i <;> fin_cases j
  · exact (measurable_const.div (hW _ _ m₂ n₂)).sub ((m₁.mul (m₁.add m₂)).div hD)
  · exact ((m₁.mul (n₁.add n₂)).div hD).neg
  · exact ((n₁.mul (m₁.add m₂)).div hD).neg
  · exact (measurable_const.div (hW _ _ m₂ n₂)).sub ((n₁.mul (n₁.add n₂)).div hD)

/-- **The separation equation in divergence form.** For two classical minimal
graphs on an open set, `w = u₂ - u₁` solves `div (B ∇w) = 0` weakly, with the
explicit coefficient `minimalGraphDifferenceField`; there are no lower-order
terms. -/
theorem minimal_graph_difference_weak {u₁ u₂ : ℂ → ℝ} {U : Set ℂ} (openU : IsOpen U)
    (smooth₁ : ∀ z ∈ U, ContDiffAt ℝ 2 u₁ z) (smooth₂ : ∀ z ∈ U, ContDiffAt ℝ 2 u₂ z)
    (minimal₁ : ∀ z ∈ U, MinimalGraphEquation u₁ z)
    (minimal₂ : ∀ z ∈ U, MinimalGraphEquation u₂ z) :
    IsPlanarDivergenceWeakSolution (minimalGraphDifferenceField u₁ u₂) (fun z => u₂ z - u₁ z) U := by
  intro φ hφ compact support
  have hG₀ : ContDiffOn ℝ 1 (fun z => minimalGraphFluxX u₂ z - minimalGraphFluxX u₁ z) U :=
    fun z hz => ((minimalGraphFlux_contDiffAt (smooth₂ z hz)).1.sub
      (minimalGraphFlux_contDiffAt (smooth₁ z hz)).1).contDiffWithinAt
  have hG₁ : ContDiffOn ℝ 1 (fun z => minimalGraphFluxY u₂ z - minimalGraphFluxY u₁ z) U :=
    fun z hz => ((minimalGraphFlux_contDiffAt (smooth₂ z hz)).2.sub
      (minimalGraphFlux_contDiffAt (smooth₁ z hz)).2).contDiffWithinAt
  have divergence : ∀ z ∈ U,
      fderiv ℝ (fun z => minimalGraphFluxX u₂ z - minimalGraphFluxX u₁ z) z 1 +
        fderiv ℝ (fun z => minimalGraphFluxY u₂ z - minimalGraphFluxY u₁ z) z Complex.I = 0 := by
    intro z hz
    obtain ⟨hX₁, hY₁⟩ := minimalGraphFlux_contDiffAt (smooth₁ z hz)
    obtain ⟨hX₂, hY₂⟩ := minimalGraphFlux_contDiffAt (smooth₂ z hz)
    rw [fderiv_fun_sub (hX₂.differentiableAt one_ne_zero) (hX₁.differentiableAt one_ne_zero),
      fderiv_fun_sub (hY₂.differentiableAt one_ne_zero) (hY₁.differentiableAt one_ne_zero)]
    have h₁ := minimalGraphFlux_divergence_zero (smooth₁ z hz) (minimal₁ z hz)
    have h₂ := minimalGraphFlux_divergence_zero (smooth₂ z hz) (minimal₂ z hz)
    simp only [sub_apply]
    linarith
  refine (integral_congr_ae (Eventually.of_forall fun z => ?_)).trans
    (planar_weak_of_classical_divergence openU hG₀ hG₁ divergence hφ compact support)
  by_cases hz : z ∈ U
  · have hd₁ := (smooth₁ z hz).differentiableAt two_ne_zero
    have hd₂ := (smooth₂ z hz).differentiableAt two_ne_zero
    have grad : planarLiftGradient (fun z => u₂ z - u₁ z) z =
        ![fderiv ℝ u₂ z 1 - fderiv ℝ u₁ z 1,
          fderiv ℝ u₂ z Complex.I - fderiv ℝ u₁ z Complex.I] := by
      simp only [planarLiftGradient, fderiv_fun_sub hd₂ hd₁, sub_apply]
    rw [minimalGraphDifferenceField, grad, minimalGraph_flux_difference]
    simp [dotProduct, Fin.sum_univ_two, planarLiftGradient, minimalGraphFluxX, minimalGraphFluxY]
  · have h0 : fderiv ℝ φ z = 0 := by
      by_contra hne
      exact hz (support (support_fderiv_subset ℝ hne))
    simp [planarLiftGradient, h0]

/-- The Harnack constant for separations of minimal graphs with slopes
`p² + q² ≤ 1/4`. -/
def minimalGraphSeparationHarnackConstant : ℝ := planarHarnackConstant (1 / 2) 2

/-- **Harnack inequality for the separation of two minimal graphs** (the
planar core of CM II Lemma 2.11). Two classical minimal graphs over a
neighborhood of `D̄_r(c)` with slopes `|∇uᵢ|² ≤ 1/4` and `u₁ < u₂` on `D_r(c)`
satisfy `(u₂ - u₁)(z) ≤ C (u₂ - u₁)(w)` for `z, w ∈ D_{r/2}(c)`, with a
universal constant `C`. -/
theorem minimal_graph_separation_harnack {u₁ u₂ : ℂ → ℝ} {U : Set ℂ} {c : ℂ} {r : ℝ}
    (openU : IsOpen U) (radius : 0 < r) (inside : closedBall c r ⊆ U)
    (smooth₁ : ∀ z ∈ U, ContDiffAt ℝ 2 u₁ z) (smooth₂ : ∀ z ∈ U, ContDiffAt ℝ 2 u₂ z)
    (minimal₁ : ∀ z ∈ U, MinimalGraphEquation u₁ z)
    (minimal₂ : ∀ z ∈ U, MinimalGraphEquation u₂ z)
    (gradient₁ : ∀ z ∈ U, fderiv ℝ u₁ z 1 ^ 2 + fderiv ℝ u₁ z Complex.I ^ 2 ≤ 1 / 4)
    (gradient₂ : ∀ z ∈ U, fderiv ℝ u₂ z 1 ^ 2 + fderiv ℝ u₂ z Complex.I ^ 2 ≤ 1 / 4)
    (ordered : ∀ z ∈ ball c r, u₁ z < u₂ z) {z w : ℂ} (hz : z ∈ ball c (r / 2))
    (hw : w ∈ ball c (r / 2)) :
    u₂ z - u₁ z ≤ minimalGraphSeparationHarnackConstant * (u₂ w - u₁ w) := by
  have hweak := minimal_graph_difference_weak openU smooth₁ smooth₂ minimal₁ minimal₂
  have sub : ball c r ⊆ U := ball_subset_closedBall.trans inside
  exact planar_divergence_harnack (v := fun z => u₂ z - u₁ z) openU radius inside
    (minimalGraphDifferenceField_measurable u₁ u₂) (by norm_num) (by norm_num)
    (fun y hy ξ => minimalGraphDifferenceCoefficient_coercive (gradient₁ y (sub hy))
      (gradient₂ y (sub hy)) ξ)
    (fun y hy i j => minimalGraphDifferenceCoefficient_bounded (gradient₁ y (sub hy))
      (gradient₂ y (sub hy)) i j)
    (fun y hy => (((smooth₂ y hy).sub (smooth₁ y hy)).of_le (by norm_num)).contDiffWithinAt)
    (fun y hy => sub_pos.mpr (ordered y hy))
    (fun φ hφ compact support => hweak φ hφ compact (support.trans sub)) hz hw

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.minimal_graph_difference_weak
#print axioms TwoAxisHelicoid.minimal_graph_separation_harnack
