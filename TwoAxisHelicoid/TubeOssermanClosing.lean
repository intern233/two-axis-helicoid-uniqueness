import TwoAxisHelicoid.TubeBarrierArea

/-!
# Osserman's argument, closing step, with review fix P10 (rounding at a separate small scale)

Route (O) excludes true branch points of an F6 Morrey disk by Osserman's surgery: V-slit
re-uniformization along the double arcs, then rounding of the resulting fold. The adversarial
review (spacer-route-review-20261128.md, lens "branch" and fix P10) found that the saving is
*not* a fixed fraction of the surgery area. Near the branch point both sheets are tangent to
the branch tangent plane, so the fold angle along the double curve tends to 0 there.

The fix is to round at a point of the double curve where the fold angle is at least `θ₀`,
inside a ball of radius `ρ → 0`. The saving is `c(θ₀) ρ²`, and the barrier metric costs
`O(A_surgery ρ⁴)`.

`barrier_small_scale_rounding_contradiction` is this closing step. It instantiates
`barrier_metric_quadratic_saving_contradiction` with `ε := ρ`, `A₀ := A_surgery / ρ²` and
`c₀ := c(θ₀)`; the smallness condition becomes `2 C A_surgery ρ² < c(θ₀)`. Its input
`rounding` asks, for every small `ρ`, for a Lipschitz competitor on the surgery ball with:
* the same sphere values;
* image within `ρ` of the core;
* Euclidean area at most the original minus `c₀ ρ²`.
The fold-rounding lemma has to provide exactly this.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Function Manifold Bundle MeasureTheory Topology InnerProductSpace Metric
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Topology
open scoped Topology ContDiff Manifold RealInnerProductSpace NNReal ENNReal

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-- **Rounding at a separate small scale contradicts Morrey minimality (fix P10).** -/
theorem barrier_small_scale_rounding_contradiction {S Ω : Set 𝔼} {x₀ : 𝔼} {R c : ℝ}
    {δ : 𝔼 → ℝ} (h : IsTubeRegionBarrier S Ω x₀ R c δ) {γU : freeLoop h.positive}
    {q : C(closedDisk,h.positive)}
    (hq : IsMorreyDisk (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) h.smooth
      h.positive h.mem_positive) γU q) {K : ℝ≥0}
    (huLip : ∀ z z',riemannianEDistOf (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼))
      h.smooth h.positive h.mem_positive) (q z) (q z')≤(K : ℝ≥0∞)*edist z z')
    {b : ℂ} {r : ℝ} (hbr : ‖b‖+r<1)
    (core : ∀ z∈closedBall b r,δ ((diskExtension q z : h.positive) : 𝔼)=1)
    {A c₀ ρ₁ : ℝ} (positiveC : 0 < c₀) (positiveρ₁ : 0 < ρ₁)
    (areaBound : riemannianArea ((euclideanMetric (E := 𝔼)).restrictOpen h.positive)
      (diskExtension q) (closedBall b r) ≤ A)
    (rounding : ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₁ → ∃ (v : ℂ → h.positive) (L : ℝ≥0),
      (∀ z∈closedBall b r,∀ z'∈closedBall b r,
        riemannianEDistOf (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) h.smooth
          h.positive h.mem_positive) (v z) (v z')≤(L : ℝ≥0∞)*edist z z') ∧
      (∀ z∈sphere b r,v z=diskExtension q z) ∧
      (∀ z∈closedBall b r,∃ x,δ x=1 ∧ ‖(v z : 𝔼)-x‖≤ ρ) ∧
      IntegrableOn (riemannianAreaDensity ((euclideanMetric (E := 𝔼)).restrictOpen h.positive) v)
        (closedBall b r) ∧
      riemannianArea ((euclideanMetric (E := 𝔼)).restrictOpen h.positive) v (closedBall b r)≤
        riemannianArea ((euclideanMetric (E := 𝔼)).restrictOpen h.positive) (diskExtension q)
          (closedBall b r)-c₀*ρ^2) :
    False := by
  obtain ⟨C, ρf, hC, hρf, lowerFlat⟩ := h.near_core_lower
  set A' := max A 0 with hA'
  have nonnegativeA' : 0 ≤ A' := le_max_right _ _
  have AleA' : A ≤ A' := le_max_left _ _
  have positiveD : 0 < C * A' + 1 := by positivity
  set η := c₀ / (2 * (C * A' + 1)) with hη
  have positiveη : 0 < η := by positivity
  set ρ := min ρ₁ (min ρf (min 1 (min η (1 / (2 * (C + 1)))))) with hρ
  have positiveρ : 0 < ρ := by
    have positiveC1 : 0 < 1 / (2 * (C + 1)) := by positivity
    exact lt_min positiveρ₁ (lt_min hρf (lt_min one_pos (lt_min positiveη positiveC1)))
  have ρρ₁ : ρ ≤ ρ₁ := min_le_left _ _
  have ρρf : ρ ≤ ρf := (min_le_right _ _).trans (min_le_left _ _)
  have ρone : ρ ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have ρη : ρ ≤ η :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ρC : ρ ≤ 1 / (2 * (C + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have square : ρ ^ 2 ≤ ρ := by nlinarith
  have fourth : ρ ^ 4 ≤ ρ := by
    have cube : ρ ^ 3 ≤ 1 := pow_le_one₀ positiveρ.le ρone
    nlinarith [pow_pos positiveρ 3]
  have hCε : C * ρ ^ 4 < 1 := by
    have step₁ : C * ρ ^ 4 ≤ C * ρ := mul_le_mul_of_nonneg_left fourth hC
    have step₂ : C * ρ ≤ C * (1 / (2 * (C + 1))) := mul_le_mul_of_nonneg_left ρC hC
    have step₃ : C * (1 / (2 * (C + 1))) < 1 := by
      rw [mul_one_div, div_lt_one (by positivity)]
      linarith
    linarith
  have small : 2 * C * (A / ρ ^ 2) * ρ ^ 4 < c₀ := by
    have simplify : 2 * C * (A / ρ ^ 2) * ρ ^ 4 = 2 * C * A * ρ ^ 2 := by
      field_simp
    rw [simplify]
    have step₁ : 2 * C * A * ρ ^ 2 ≤ 2 * C * A' * ρ ^ 2 := by
      have := mul_le_mul_of_nonneg_left AleA' (show (0 : ℝ) ≤ 2 * C by positivity)
      nlinarith [sq_nonneg ρ]
    have step₂ : 2 * C * A' * ρ ^ 2 ≤ 2 * C * A' * η := by
      have nonneg : 0 ≤ 2 * C * A' := by positivity
      exact mul_le_mul_of_nonneg_left (square.trans ρη) nonneg
    have step₃ : 2 * C * A' * η < c₀ := by
      rw [hη]
      have identity : 2 * C * A' * (c₀ / (2 * (C * A' + 1))) = c₀ * (C * A') / (C * A' + 1) := by
        field_simp
      rw [identity, div_lt_iff₀ positiveD]
      nlinarith [mul_nonneg hC nonnegativeA']
    linarith
  obtain ⟨v, L, hv, heq, near, integrable, smaller⟩ := rounding ρ positiveρ ρρ₁
  have areaBound' : riemannianArea ((euclideanMetric (E := 𝔼)).restrictOpen h.positive)
      (diskExtension q) (closedBall b r) ≤ A / ρ ^ 2 * ρ ^ 2 := by
    rw [div_mul_cancel₀ A (pow_ne_zero 2 positiveρ.ne')]
    exact areaBound
  exact barrier_metric_quadratic_saving_contradiction h hq huLip hbr hv heq core hC positiveρ
    ρρf lowerFlat near hCε integrable areaBound' smaller small

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.barrier_small_scale_rounding_contradiction
