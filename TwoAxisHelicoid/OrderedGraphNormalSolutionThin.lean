import TwoAxisHelicoid.OrderedGraphNormalSolution
import TwoAxisHelicoid.MinimalGraphHessianCurvature

/-!
# Thin ordered minimal graphs as normal graphs, with derived constants

`ordered_graph_normal_chart_solution` takes the gradient gap `γ ≥ ‖∇u₂ - ∇u₁‖` and the
Hessian bound `H ≥ ‖D²u₂‖` as hypotheses. For two ordered minimal graphs with slopes
`≤ 1/2` over a neighbourhood of `D̄_{2R}(c)` whose separation at `c` is `ρ₀`, both are
derived here:

* `H = 2 · 7 · 3072 / R` on `D_R(c)`, from Heinz's bound for second directional
  derivatives (`minimal_graph_second_derivative_heinz`) and polarization
  (`ordered_graph_normal_bilinear_polar`, `ordered_graph_normal_hessian_norm`);
* `s = C ρ₀` and `γ = 2 C ρ₀ / t + 2 (7 · 3072 / R) t` on `D_{R/4}(c)` for any
  `0 < t ≤ R/4`, from CM II Lemma 2.11 in planar coordinates
  (`planar_minimal_graph_separation_lemma`), `C = minimalGraphSeparationHarnackConstant`.

`ordered_graph_normal_thin_chart_solution` is then "strict vertical order of two thin
small-slope minimal graphs gives a positive normal-graph solution over the lower
graph" (CM I l. 1529, input of Lemma II.2.10 / Proposition II.2.12): over any regular
harmonic conformal chart of the lower graph with upward normal, feet in `D_{R/8}(c)` and
`|A| ≤ B`, there is `u` with `0 < u ≤ 3 C ρ₀ / 2`, `X + u N` minimal and on the upper
graph, and `|u| |A| + |∇u| ≤ 1/100`, as soon as `16 C ρ₀ ≤ R` and the displayed numerical
smallness holds. With `t = √(C ρ₀ R / (7 · 3072))` the gradient gap is
`O(√(ρ₀ / R))`: this is the interpolation form of Lemma 2.11, not the linear one.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Filter Metric Topology Complex Matrix InnerProductSpace
open scoped ContDiff Topology Matrix

/-- A real functional on `ℂ` bounded by `K` on the closed unit ball has norm `≤ K`. -/
theorem ordered_graph_normal_functional_unit {L : ℂ →L[ℝ] ℝ} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ d : ℂ, ‖d‖ ≤ 1 → |L d| ≤ K) : ‖L‖ ≤ K :=
  ContinuousLinearMap.opNorm_le_of_unit_norm hK fun d hd => by
    rw [Real.norm_eq_abs]
    exact h d hd.le

/-- **Polarization.** A symmetric bilinear form on `ℂ` bounded by `M` on the diagonal of
the unit ball has operator norm `≤ 2M`. -/
theorem ordered_graph_normal_bilinear_polar {Q : ℂ →L[ℝ] ℂ →L[ℝ] ℝ} {M : ℝ} (hM : 0 ≤ M)
    (symm : ∀ a b, Q a b = Q b a) (diag : ∀ d : ℂ, ‖d‖ ≤ 1 → |Q d d| ≤ M) :
    ‖Q‖ ≤ 2 * M := by
  have entry : ∀ a b : ℂ, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → |Q a b| ≤ 2 * M := by
    intro a b ha hb
    have half (x : ℂ) (hx : ‖x‖ ≤ 2) : ‖(1 / 2 : ℝ) • x‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith
    have hp := diag _ (half (a + b) ((norm_add_le a b).trans (by linarith)))
    have hm := diag _ (half (a - b) ((norm_sub_le a b).trans (by linarith)))
    have e : Q a b = Q ((1 / 2 : ℝ) • (a + b)) ((1 / 2 : ℝ) • (a + b)) -
        Q ((1 / 2 : ℝ) • (a - b)) ((1 / 2 : ℝ) • (a - b)) := by
      simp only [map_add, map_sub, map_smul, _root_.add_apply, _root_.sub_apply,
        _root_.smul_apply, smul_eq_mul]
      rw [symm b a]
      ring
    rw [e]
    calc |Q ((1 / 2 : ℝ) • (a + b)) ((1 / 2 : ℝ) • (a + b)) -
          Q ((1 / 2 : ℝ) • (a - b)) ((1 / 2 : ℝ) • (a - b))|
        ≤ |Q ((1 / 2 : ℝ) • (a + b)) ((1 / 2 : ℝ) • (a + b))| +
          |Q ((1 / 2 : ℝ) • (a - b)) ((1 / 2 : ℝ) • (a - b))| := abs_sub _ _
      _ ≤ M + M := add_le_add hp hm
      _ = 2 * M := by ring
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun a ha => ?_
  exact ordered_graph_normal_functional_unit (by positivity) fun b hb => entry a b ha.le hb

/-- **Heinz in operator norm.** A smooth minimal graph over `D_r(y)` with slope `≤ 1/2`
at `y` has `‖D²u(y)‖ ≤ 2 · 7 · 3072 / r`. -/
theorem ordered_graph_normal_hessian_norm {u : ℂ → ℝ} {y : ℂ} {r : ℝ} (hr : 0 < r)
    (smooth : ∀ x ∈ ball y r, ContDiffAt ℝ ∞ u x)
    (minimal : ∀ x ∈ ball y r, MinimalGraphEquation u x)
    (small : fderiv ℝ u y 1 ^ 2 + fderiv ℝ u y I ^ 2 ≤ 1 / 4) :
    ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ 2 * (7 * (3072 / r)) := by
  have hu : ContDiffAt ℝ ∞ u y := smooth y (mem_ball_self hr)
  refine ordered_graph_normal_bilinear_polar (by positivity)
    (fun a b => (hu.isSymmSndFDerivAt (by simp)).eq a b) fun d hd => ?_
  have h := minimal_graph_second_derivative_heinz hr smooth minimal small hd
  have e : fderiv ℝ (fun x => fderiv ℝ u x d) y d = fderiv ℝ (fderiv ℝ u) y d d :=
    graphSlope_fderiv (hu.of_le (by simp)) d d
  rwa [e] at h

/-- Directional bounds for the separation give the operator-norm gradient gap. -/
theorem ordered_graph_normal_gap_of_directional {u₁ u₂ : ℂ → ℝ} {w : ℂ} {K : ℝ} (hK : 0 ≤ K)
    (d₁ : DifferentiableAt ℝ u₁ w) (d₂ : DifferentiableAt ℝ u₂ w)
    (h : ∀ d : ℂ, ‖d‖ ≤ 1 → |fderiv ℝ (fun x => u₂ x - u₁ x) w d| ≤ K) :
    ‖fderiv ℝ u₂ w - fderiv ℝ u₁ w‖ ≤ K := by
  rw [← fderiv_fun_sub d₂ d₁]
  exact ordered_graph_normal_functional_unit hK h

/-- **Thin ordered small-slope minimal graphs give a positive normal-graph solution over
the lower graph**, with all constants derived from Lemma 2.11 and Heinz's estimate except
the curvature bound `|A| ≤ B` of the lower chart. -/
theorem ordered_graph_normal_thin_chart_solution {u₁ u₂ : ℂ → ℝ} {U : Set ℂ} {c : ℂ}
    {R ρ₀ t B : ℝ} (openU : IsOpen U) (radius : 0 < R) (insideU : closedBall c (2 * R) ⊆ U)
    (smooth₁ : ∀ z ∈ U, ContDiffAt ℝ ∞ u₁ z) (smooth₂ : ∀ z ∈ U, ContDiffAt ℝ ∞ u₂ z)
    (minimal₁ : ∀ z ∈ U, MinimalGraphEquation u₁ z)
    (minimal₂ : ∀ z ∈ U, MinimalGraphEquation u₂ z)
    (gradient₁ : ∀ z ∈ U, fderiv ℝ u₁ z 1 ^ 2 + fderiv ℝ u₁ z I ^ 2 ≤ 1 / 4)
    (gradient₂ : ∀ z ∈ U, fderiv ℝ u₂ z 1 ^ 2 + fderiv ℝ u₂ z I ^ 2 ≤ 1 / 4)
    (ordered : ∀ z ∈ ball c R, u₁ z < u₂ z) (close : u₂ c - u₁ c ≤ ρ₀)
    (ht : 0 < t) (htR : t ≤ R / 4)
    (thinR : 16 * (minimalGraphSeparationHarnackConstant * ρ₀) ≤ R) (hB : 0 ≤ B)
    (small : 2 * (2 * (minimalGraphSeparationHarnackConstant * ρ₀) / t +
        2 * (7 * (3072 / R)) * t) +
      2 * (2 * (7 * (3072 / R))) * (minimalGraphSeparationHarnackConstant * ρ₀) +
      6 * B * (minimalGraphSeparationHarnackConstant * ρ₀) ≤ 1 / 100)
    {X : ℂ → Fin 3 → ℝ} {Ω : Set ℂ} (openΩ : IsOpen Ω)
    (harmonic : ∀ z ∈ Ω, ∀ j, HarmonicAt (fun w => X w j) z)
    (conformal : ∀ z ∈ Ω, ConformalCoordinateDerivatives X z)
    (regularX : ∀ z ∈ Ω, Function.Injective (fderiv ℝ X z))
    (onGraph : ∀ z ∈ Ω, X z 2 = u₁ (orderedGraphNormalFoot (X z)))
    (upward : ∀ z ∈ Ω, 0 < harmonicChartNormal X z 2)
    (feet : ∀ z ∈ Ω, orderedGraphNormalFoot (X z) ∈ ball c (R / 8))
    (curvature : ∀ z ∈ Ω, jacobiPotentialDensity X z ≤ B ^ 2 * normalGraphChartMetric X z) :
    ∃ u : ℂ → ℝ, ContDiffOn ℝ ∞ u Ω ∧ (∀ z ∈ Ω, 0 < u z) ∧
      (∀ z ∈ Ω, u z ≤ 3 / 2 * (minimalGraphSeparationHarnackConstant * ρ₀)) ∧
      (∀ z ∈ Ω, (X z + u z • harmonicChartNormal X z) 2 =
        u₂ (orderedGraphNormalFoot (X z + u z • harmonicChartNormal X z))) ∧
      (∀ z ∈ Ω, |u z| * Real.sqrt (jacobiPotentialDensity X z / normalGraphChartMetric X z) +
        Real.sqrt (((fderiv ℝ u z 1) ^ 2 + (fderiv ℝ u z I) ^ 2) / normalGraphChartMetric X z) ≤
          1 / 100) ∧
      (∀ z ∈ Ω, coordinateMeanCurvature (fun w => X w + u w • harmonicChartNormal X w) z = 0) := by
  set C := minimalGraphSeparationHarnackConstant
  have Cpos : 0 < C := planarHarnackConstant_pos _ _
  have ρ0 : 0 < ρ₀ := lt_of_lt_of_le (sub_pos.mpr (ordered c (mem_ball_self radius))) close
  have hs : 0 < C * ρ₀ := mul_pos Cpos ρ0
  set D := ball c (R / 4)
  have DU : D ⊆ U := fun z hz =>
    insideU (ball_subset_closedBall (ball_subset_ball (by linarith) hz))
  have DR : D ⊆ ball c R := ball_subset_ball (by linarith)
  have lemma211 (d : ℂ) (hd : ‖d‖ ≤ 1) (z : ℂ) (hz : z ∈ D) :=
    planar_minimal_graph_separation_lemma openU radius insideU smooth₁ smooth₂ minimal₁
      minimal₂ gradient₁ gradient₂ ordered close hd hz ht htR
  have M0 : 0 ≤ 7 * (3072 / R) := by positivity
  have γ0 : 0 ≤ 2 * (C * ρ₀) / t + 2 * (7 * (3072 / R)) * t := by positivity
  have nearby : ∀ y ∈ D, ball y R ⊆ U := by
    intro y hy x hx
    apply insideU
    rw [mem_closedBall, dist_eq_norm]
    rw [mem_ball, dist_eq_norm] at hx hy
    have h := norm_sub_le_norm_sub_add_norm_sub x y c
    linarith
  obtain ⟨u, smoothU, positive, bounds, graphU, smallU, minimalU⟩ :=
    ordered_graph_normal_chart_solution (D := D) (s := C * ρ₀)
      (γ := 2 * (C * ρ₀) / t + 2 * (7 * (3072 / R)) * t) (H := 2 * (7 * (3072 / R)))
      (B := B) (ρ := R / 8)
      (fun w hw => ((smooth₁ w (DU hw)).differentiableAt (by simp)))
      (fun w hw => smooth₂ w (DU hw)) (fun w hw => minimal₂ w (DU hw))
      (fun w hw => gradient₁ w (DU hw)) (fun w hw => gradient₂ w (DU hw))
      (fun w hw => ordered w (DR hw)) hs
      (fun w hw => (lemma211 0 (by simp) w hw).1)
      (fun w hw => ordered_graph_normal_gap_of_directional γ0
        ((smooth₁ w (DU hw)).differentiableAt (by simp))
        ((smooth₂ w (DU hw)).differentiableAt (by simp))
        (fun d hd => (lemma211 d hd w hw).2))
      (fun w hw => ordered_graph_normal_hessian_norm radius
        (fun x hx => smooth₂ x (nearby w hw hx)) (fun x hx => minimal₂ x (nearby w hw hx))
        (gradient₂ w (DU hw)))
      (by linarith) hB (by linarith) openΩ harmonic conformal regularX onGraph upward
      (fun z hz => by
        intro x hx
        rw [mem_closedBall, dist_eq_norm] at hx
        have hf := feet z hz
        rw [mem_ball, dist_eq_norm] at hf
        show x ∈ ball c (R / 4)
        rw [mem_ball, dist_eq_norm]
        have h := norm_sub_le_norm_sub_add_norm_sub x (orderedGraphNormalFoot (X z)) c
        linarith)
      curvature
  refine ⟨u, smoothU, positive, fun z hz => ?_, graphU, smallU, minimalU⟩
  have hf := feet z hz
  have hmem : orderedGraphNormalFoot (X z) ∈ D := ball_subset_ball (by linarith) hf
  have sep := (lemma211 0 (by simp) _ hmem).1
  linarith [(bounds z hz).2]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.ordered_graph_normal_functional_unit
#print axioms TwoAxisHelicoid.ordered_graph_normal_bilinear_polar
#print axioms TwoAxisHelicoid.ordered_graph_normal_hessian_norm
#print axioms TwoAxisHelicoid.ordered_graph_normal_gap_of_directional
#print axioms TwoAxisHelicoid.ordered_graph_normal_thin_chart_solution
