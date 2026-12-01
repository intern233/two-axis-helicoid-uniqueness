import TwoAxisHelicoid.FiniteGaussSlabGraph
import TwoAxisHelicoid.TubeTrappedThinness
import Mathlib.Analysis.Complex.Schwarz

/-!
# A finite Gauss chart that is nearly flat at its centre is a graph (R1′ step S1, chart level)

`finite_gauss_thin_slab_graph` builds a graph over a reference plane from a *slab*
hypothesis on the whole chart. Step S1 of R1′ (audit study §4.12(A), §4.13) needs a
graph over the plane `V⊥` from the *tilt at the centre* alone. The point is
extension beyond the region where a slab is known.

* `finite_gauss_derivative_difference`: the chart differential
  `nullRealDerivative (finiteGaussTriple g 1)` is `(2B+1)`-Lipschitz in the Gauss
  value `g` on `‖g‖ ≤ B`.
* `finite_gauss_tilt_bound`: by Schwarz's lemma, `‖G z - G 0‖ ≤ (2B/R)‖z‖`.
  Hence the tilt factor `|⟪DF v, V⟫| / ‖DF v‖` at `z` is at most
  `κ(1+B²) + 2(2B+1)(2B/R)‖z‖`, where `κ` is the tilt factor at the centre.
* `finite_gauss_tilted_graph`: once that factor is `≤ 1/2` on `D_ρ`,
  `quantitative_projected_immersion_section` gives a smooth graph over the `V`-plane
  on `D_{ρ/16}`. Its parametrization has speed `≤ 2`, and its height function has
  slope `≤ 2 × (tilt factor)`, which is small when the centre is nearly flat.

Reuses `quantitative_projected_immersion_section`, `finite_gauss_differential_speed`,
`actual_finite_gauss_primitive_regular`, `physical_norm_le_radius_add_height` and
Mathlib's `Complex.dist_le_div_mul_dist_of_mapsTo_ball`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Metric Filter Function Topology
open scoped ContDiff Topology RealInnerProductSpace

/-- The Euclidean norm is at most the sum of the absolute coordinates. -/
theorem physical_norm_le_abs_sum (P : Fin 3 → ℝ) :
    ‖coordinateToEuclidean P‖ ≤ |P 0| + |P 1| + |P 2| := by
  have total := physical_norm_le_radius_add_height P
  have radius : catenoidSpatialRadius P ≤ |P 0| + |P 1| :=
    Complex.norm_le_abs_re_add_abs_im (spatialGraphProjection 0 1 P)
  linarith

/-- The finite Gauss chart differential is Lipschitz in the Gauss value. -/
theorem finite_gauss_derivative_difference {a b : ℂ} {B : ℝ} (ha : ‖a‖ ≤ B) (hb : ‖b‖ ≤ B)
    (v : ℂ) :
    ‖coordinateToEuclidean (nullRealDerivative (finiteGaussTriple a 1) v) -
        coordinateToEuclidean (nullRealDerivative (finiteGaussTriple b 1) v)‖ ≤
      (2 * B + 1) * ‖a - b‖ * ‖v‖ := by
  rw [← map_sub]
  have e0 : (nullRealDerivative (finiteGaussTriple a 1) v -
      nullRealDerivative (finiteGaussTriple b 1) v) 0 = (v * ((b - a) * (b + a) / 2)).re := by
    have unfold : (nullRealDerivative (finiteGaussTriple a 1) v -
        nullRealDerivative (finiteGaussTriple b 1) v) 0 =
        (v * ((1 - a ^ 2) * 1 / 2)).re - (v * ((1 - b ^ 2) * 1 / 2)).re := rfl
    rw [unfold, ← Complex.sub_re]
    congr 1
    ring
  have e1 : (nullRealDerivative (finiteGaussTriple a 1) v -
      nullRealDerivative (finiteGaussTriple b 1) v) 1 = (v * (I * ((a - b) * (a + b)) / 2)).re := by
    have unfold : (nullRealDerivative (finiteGaussTriple a 1) v -
        nullRealDerivative (finiteGaussTriple b 1) v) 1 =
        (v * (I * (1 + a ^ 2) * 1 / 2)).re - (v * (I * (1 + b ^ 2) * 1 / 2)).re := rfl
    rw [unfold, ← Complex.sub_re]
    congr 1
    ring
  have e2 : (nullRealDerivative (finiteGaussTriple a 1) v -
      nullRealDerivative (finiteGaussTriple b 1) v) 2 = (v * (a - b)).re := by
    have unfold : (nullRealDerivative (finiteGaussTriple a 1) v -
        nullRealDerivative (finiteGaussTriple b 1) v) 2 = (v * (a * 1)).re - (v * (b * 1)).re := rfl
    rw [unfold, ← Complex.sub_re]
    congr 1
    ring
  have sum : ‖a + b‖ ≤ 2 * B := (norm_add_le a b).trans (by linarith)
  have sum' : ‖b + a‖ ≤ 2 * B := by
    rw [add_comm]
    exact sum
  have nv := norm_nonneg v
  have nd := norm_nonneg (a - b)
  have b0 : |(v * ((b - a) * (b + a) / 2)).re| ≤ B * ‖a - b‖ * ‖v‖ := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_div, norm_mul, Complex.norm_two, norm_sub_rev b a]
    have h := mul_le_mul_of_nonneg_left sum' nd
    nlinarith
  have b1 : |(v * (I * ((a - b) * (a + b)) / 2)).re| ≤ B * ‖a - b‖ * ‖v‖ := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_I, Complex.norm_two]
    have h := mul_le_mul_of_nonneg_left sum nd
    nlinarith
  have b2 : |(v * (a - b)).re| ≤ ‖a - b‖ * ‖v‖ := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, mul_comm]
  have total := physical_norm_le_abs_sum (nullRealDerivative (finiteGaussTriple a 1) v -
    nullRealDerivative (finiteGaussTriple b 1) v)
  rw [e0, e1, e2] at total
  linarith

/-- **Tilt propagation in a finite Gauss chart.** -/
theorem finite_gauss_tilt_bound {G : ℂ → ℂ} {R B κ : ℝ} (positiveR : 0 < R)
    (analytic : AnalyticOnNhd ℂ G (ball 0 R)) (bound : ∀ z ∈ ball 0 R, ‖G z‖ ≤ B)
    {V : SurfaceEuclideanSpace} (unit : ‖V‖ = 1) (nonnegativeκ : 0 ≤ κ)
    (centerTilt : ∀ v, |⟪coordinateToEuclidean (nullRealDerivative (finiteGaussTriple (G 0) 1) v), V⟫| ≤
      κ * ‖coordinateToEuclidean (nullRealDerivative (finiteGaussTriple (G 0) 1) v)‖)
    {z : ℂ} (hz : z ∈ ball 0 R) (v : ℂ) :
    |⟪coordinateToEuclidean (nullRealDerivative (finiteGaussTriple (G z) 1) v), V⟫| ≤
      (κ * (1 + B ^ 2) + 2 * ((2 * B + 1) * (2 * B / R * ‖z‖))) *
        ‖coordinateToEuclidean (nullRealDerivative (finiteGaussTriple (G z) 1) v)‖ := by
  have zero : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self positiveR
  have nonnegativeB : 0 ≤ B := le_trans (norm_nonneg _) (bound 0 zero)
  have schwarz : ‖G z - G 0‖ ≤ 2 * B / R * ‖z‖ := by
    have maps : MapsTo G (ball 0 R) (closedBall (G 0) (2 * B)) := by
      intro w hw
      rw [mem_closedBall]
      refine (dist_le_norm_add_norm _ _).trans ?_
      linarith [bound w hw, bound 0 zero]
    have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball analytic.differentiableOn maps hz
    rwa [dist_eq_norm, dist_zero_right] at h
  set D₀ := coordinateToEuclidean (nullRealDerivative (finiteGaussTriple (G 0) 1) v) with hD₀
  set Dz := coordinateToEuclidean (nullRealDerivative (finiteGaussTriple (G z) 1) v) with hDz
  have speed₀ : ‖D₀‖ ≤ (1 + B ^ 2) / 2 * ‖v‖ := by
    rw [hD₀, finite_gauss_differential_speed, Complex.normSq_eq_norm_sq]
    have square : ‖G 0‖ ^ 2 ≤ B ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (bound 0 zero) 2
    have := norm_nonneg v
    nlinarith
  have speedZ : ‖v‖ / 2 ≤ ‖Dz‖ := by
    rw [hDz, finite_gauss_differential_speed]
    have := Complex.normSq_nonneg (G z)
    have := norm_nonneg v
    nlinarith
  have difference : ‖Dz - D₀‖ ≤ (2 * B + 1) * ‖G z - G 0‖ * ‖v‖ :=
    finite_gauss_derivative_difference (bound z hz) (bound 0 zero) v
  have split : |⟪Dz, V⟫| ≤ |⟪D₀, V⟫| + ‖Dz - D₀‖ := by
    have expand : ⟪Dz, V⟫ = ⟪D₀, V⟫ + ⟪Dz - D₀, V⟫ := by
      rw [inner_sub_left]
      ring
    rw [expand]
    refine (abs_add_le _ _).trans ?_
    have cauchy := abs_real_inner_le_norm (Dz - D₀) V
    rw [unit, mul_one] at cauchy
    linarith
  have centre := centerTilt v
  rw [← hD₀] at centre
  have step₁ : κ * ‖D₀‖ ≤ κ * ((1 + B ^ 2) / 2 * ‖v‖) := mul_le_mul_of_nonneg_left speed₀ nonnegativeκ
  have step₂ : (2 * B + 1) * ‖G z - G 0‖ * ‖v‖ ≤ (2 * B + 1) * (2 * B / R * ‖z‖) * ‖v‖ := by
    have := mul_le_mul_of_nonneg_left schwarz (by linarith : (0 : ℝ) ≤ 2 * B + 1)
    exact mul_le_mul_of_nonneg_right this (norm_nonneg v)
  have factor : 0 ≤ κ * (1 + B ^ 2) + 2 * ((2 * B + 1) * (2 * B / R * ‖z‖)) := by
    have : 0 ≤ 2 * B / R * ‖z‖ := mul_nonneg (div_nonneg (by linarith) positiveR.le) (norm_nonneg z)
    have : 0 ≤ κ * (1 + B ^ 2) := mul_nonneg nonnegativeκ (by positivity)
    nlinarith
  have step₃ := mul_le_mul_of_nonneg_left speedZ factor
  nlinarith

/-- **A finite Gauss chart that is nearly flat at its centre is a graph** (R1′, S1). -/
theorem finite_gauss_tilted_graph {F : ℂ → Fin 3 → ℝ} {G : ℂ → ℂ} {R B κ ρ : ℝ}
    (positiveR : 0 < R) (analytic : AnalyticOnNhd ℂ G (ball 0 R))
    (bound : ∀ z ∈ ball 0 R, ‖G z‖ ≤ B)
    (derivative : ∀ z ∈ ball 0 R, HasFDerivAt F (nullRealDerivative (finiteGaussTriple (G z) 1)) z)
    {V : SurfaceEuclideanSpace} (unit : ‖V‖ = 1) (nonnegativeκ : 0 ≤ κ)
    (centerTilt : ∀ v, |⟪coordinateToEuclidean (nullRealDerivative (finiteGaussTriple (G 0) 1) v), V⟫| ≤
      κ * ‖coordinateToEuclidean (nullRealDerivative (finiteGaussTriple (G 0) 1) v)‖)
    (positiveρ : 0 < ρ) (inside : ρ ≤ R)
    (tilt : κ * (1 + B ^ 2) + 2 * ((2 * B + 1) * (2 * B / R * ρ)) ≤ 1 / 2) :
    ∃ s : normalReferencePlane V → ℂ, s 0 = 0 ∧
      ∀ u ∈ ball (0 : normalReferencePlane V) (ρ / 16),
        s u ∈ ball (0 : ℂ) (ρ / 2) ∧
        (normalReferencePlane V).orthogonalProjectionOnto
          (coordinateToEuclidean (F (s u) - F 0)) = u ∧
        ContDiffAt ℝ ∞ s u ∧ ContDiffAt ℝ ∞ ((coordinateToEuclidean ∘ F) ∘ s) u ∧
        (∀ v, ‖fderiv ℝ ((coordinateToEuclidean ∘ F) ∘ s) u v‖ ≤ 2 * ‖v‖) ∧
        ∀ v, |⟪fderiv ℝ ((coordinateToEuclidean ∘ F) ∘ s) u v, V⟫| ≤
          2 * (κ * (1 + B ^ 2) + 2 * ((2 * B + 1) * (2 * B / R * ρ))) * ‖v‖ := by
  let X := coordinateToEuclidean ∘ F
  let K := κ * (1 + B ^ 2) + 2 * ((2 * B + 1) * (2 * B / R * ρ))
  have nonnegativeB : 0 ≤ B := le_trans (norm_nonneg _) (bound 0 (mem_ball_self positiveR))
  have full {z : ℂ} (hz : z ∈ ball (0 : ℂ) ρ) : z ∈ ball (0 : ℂ) R :=
    ball_subset_ball inside hz
  have regular := actual_finite_gauss_primitive_regular isOpen_ball analytic derivative
  have smooth : ContDiffOn ℝ ∞ X (ball 0 ρ) := fun z hz =>
    (coordinateToEuclidean.contDiff.contDiffAt.comp z
      (regular.1 z (full hz)).contDiffAt).contDiffWithinAt
  have actual (z : ℂ) (hz : z ∈ ball (0 : ℂ) ρ) :
      HasFDerivAt X (coordinateToEuclidean.comp (nullRealDerivative (finiteGaussTriple (G z) 1))) z :=
    coordinateToEuclidean.hasFDerivAt.comp z (derivative z (full hz))
  have lower (z : ℂ) (hz : z ∈ ball (0 : ℂ) ρ) (v : ℂ) : ‖v‖ ≤ 2 * ‖fderiv ℝ X z v‖ := by
    rw [(actual z hz).fderiv, ContinuousLinearMap.comp_apply, finite_gauss_differential_speed]
    nlinarith [Complex.normSq_nonneg (G z), norm_nonneg v]
  have tiltAt (z : ℂ) (hz : z ∈ ball (0 : ℂ) ρ) (v : ℂ) :
      |⟪fderiv ℝ X z v, V⟫| ≤ K * ‖fderiv ℝ X z v‖ := by
    rw [(actual z hz).fderiv, ContinuousLinearMap.comp_apply]
    have estimate := finite_gauss_tilt_bound positiveR analytic bound unit nonnegativeκ centerTilt
      (full hz) v
    have closer : ‖z‖ ≤ ρ := le_of_lt (mem_ball_zero_iff.mp hz)
    have monotone : κ * (1 + B ^ 2) + 2 * ((2 * B + 1) * (2 * B / R * ‖z‖)) ≤ K := by
      have : 2 * B / R * ‖z‖ ≤ 2 * B / R * ρ :=
        mul_le_mul_of_nonneg_left closer (div_nonneg (by linarith) positiveR.le)
      have : (2 * B + 1) * (2 * B / R * ‖z‖) ≤ (2 * B + 1) * (2 * B / R * ρ) :=
        mul_le_mul_of_nonneg_left this (by linarith)
      linarith
    exact estimate.trans (mul_le_mul_of_nonneg_right monotone (norm_nonneg _))
  have height (z : ℂ) (hz : z ∈ ball (0 : ℂ) ρ) (v : ℂ) :
      |⟪fderiv ℝ X z v, V⟫| ≤ ‖fderiv ℝ X z v‖ / 2 := by
    have h := tiltAt z hz v
    have small : K ≤ 1 / 2 := tilt
    nlinarith [norm_nonneg (fderiv ℝ X z v)]
  obtain ⟨s, centre, graph⟩ := quantitative_projected_immersion_section unit positiveρ
    (by norm_num : (0 : ℝ) ≤ 2) (by positivity : 0 < ρ / 16)
    (by linarith : (2 * (2 : ℝ)) * (ρ / 16) < ρ / 2) smooth lower height
  refine ⟨s, centre, ?_⟩
  intro u hu
  obtain ⟨inSmall, right, smoothSection, smoothGraph, speed⟩ := graph u hu
  refine ⟨inSmall, by simpa only [map_sub, X, comp_apply] using right, smoothSection, smoothGraph,
    speed, ?_⟩
  intro v
  have inBall : s u ∈ ball (0 : ℂ) ρ := ball_subset_ball (by linarith) inSmall
  have differentiableX : DifferentiableAt ℝ X (s u) :=
    ((smooth (s u) inBall).contDiffAt (isOpen_ball.mem_nhds inBall)).differentiableAt (by simp)
  have differentiableS : DifferentiableAt ℝ s u := smoothSection.differentiableAt (by simp)
  have chain : fderiv ℝ (X ∘ s) u v = fderiv ℝ X (s u) (fderiv ℝ s u v) := by
    rw [fderiv_comp u differentiableX differentiableS, ContinuousLinearMap.comp_apply]
  have tangent := tiltAt (s u) inBall (fderiv ℝ s u v)
  rw [← chain] at tangent
  have nonnegativeK : 0 ≤ K := by
    have : 0 ≤ 2 * B / R * ρ := mul_nonneg (div_nonneg (by linarith) positiveR.le) positiveρ.le
    have : 0 ≤ κ * (1 + B ^ 2) := mul_nonneg nonnegativeκ (by positivity)
    nlinarith
  have bounded := mul_le_mul_of_nonneg_left (speed v) nonnegativeK
  change |⟪fderiv ℝ (X ∘ s) u v, V⟫| ≤ 2 * K * ‖v‖
  nlinarith

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.finite_gauss_derivative_difference
#print axioms TwoAxisHelicoid.finite_gauss_tilt_bound
#print axioms TwoAxisHelicoid.finite_gauss_tilted_graph
