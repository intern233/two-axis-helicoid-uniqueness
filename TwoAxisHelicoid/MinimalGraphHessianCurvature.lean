import TwoAxisHelicoid.PlanarMinimalGraphSeparationEstimate
import TwoAxisHelicoid.MinimalGraphCurvatureEstimate
import TwoAxisHelicoid.GraphMeanCurvature

/-!
# Second derivatives of small-slope minimal graphs and CM II Lemma 2.11

For a graph with slopes `p, q`, area weight `W` and second derivatives
`a = uₓₓ`, `b = uₓᵧ`, `e = uᵧᵧ`, the Gaussian curvature of `euclideanGraph u`
is `(a e - b²) / W⁴` (`euclideanGraph_chartGaussianCurvature`). The minimal
graph equation eliminates `e`; for `p² + q² ≤ 1/4` this gives
`a² + b² ≤ 3 (-K)`, hence every second directional derivative
`∂²_d u` with `‖d‖ ≤ 1` is at most `7 · chartCurvatureScale` (`= 7 √(-K)`)
(`minimal_graph_second_derivative_le_curvature`). With Heinz's estimate
(`minimal_graph_disk_curvature_bound`) a minimal graph over `D_ρ(y)` has
`|∂²_d u (y)| ≤ 7 · 3072 / ρ`.

This discharges the second-derivative hypothesis of
`planar_minimal_graph_separation_estimate`: `planar_minimal_graph_separation_lemma`
is CM II Lemma 2.11 in planar coordinates for two smooth ordered minimal
graphs over a neighborhood of `D̄_{2R}(c)` with small slopes.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Filter Metric Topology Complex
open scoped ContDiff Topology Matrix

/-- The Gaussian curvature of a graph: `(uₓₓ uᵧᵧ - uₓᵧ²) / W⁴`. -/
theorem euclideanGraph_chartGaussianCurvature {u : ℂ → ℝ} {z : ℂ} (hu : ContDiffAt ℝ 2 u z) :
    chartGaussianCurvature (euclideanGraph u) z =
      (fderiv ℝ (graphSlope u 1) z 1 * fderiv ℝ (graphSlope u I) z I -
          fderiv ℝ (graphSlope u I) z 1 ^ 2) /
        graphAreaWeight (graphSlope u 1 z) (graphSlope u I z) ^ 4 := by
  have hD := hu.differentiableAt two_ne_zero
  set P := graphSlope u 1 z with hP
  set Q := graphSlope u I z with hQ
  set W := graphAreaWeight P Q with hWdef
  have hW : 0 < W := graphAreaWeight_pos _ _
  have hW2 : W ^ 2 = 1 + P ^ 2 + Q ^ 2 := graphAreaWeight_sq _ _
  have hA : fderiv ℝ (euclideanGraph u) z 1 = ![1, 0, P] := by
    rw [euclideanGraph_fderiv hD]
    simp [hP, graphSlope]
  have hB : fderiv ℝ (euclideanGraph u) z I = ![0, 1, Q] := by
    rw [euclideanGraph_fderiv hD]
    simp [hQ, graphSlope]
  have hn : unitCrossNormal ![1, 0, P] ![0, 1, Q] = W⁻¹ • ![-P, -Q, 1] := by
    have he : (![1, 0, P] : Fin 3 → ℝ) ⨯₃ ![0, 1, Q] = ![-P, -Q, 1] := by
      ext j; fin_cases j <;> simp [crossProduct]
    unfold unitCrossNormal
    rw [he]
    have hsq : (![-P, -Q, 1] : Fin 3 → ℝ) ⬝ᵥ ![-P, -Q, 1] = 1 + P ^ 2 + Q ^ 2 := by
      simp [dotProduct, Fin.sum_univ_succ]; ring
    rw [hsq, hWdef]
    rfl
  have second (v w : ℂ) : chartScalarSecondFundamentalForm (euclideanGraph u) z v w =
      W⁻¹ * fderiv ℝ (graphSlope u w) z v := by
    unfold chartScalarSecondFundamentalForm
    rw [iteratedFDeriv_two_apply, hA, hB, hn]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [euclideanGraph_second_derivative hu, dotProduct_smul, smul_eq_mul]
    congr 1
    simp [dotProduct, Fin.sum_univ_three]
  have d₁ : (![1, 0, P] : Fin 3 → ℝ) ⬝ᵥ ![1, 0, P] = 1 + P ^ 2 := by
    simp [dotProduct, Fin.sum_univ_three, sq]
  have d₂ : (![0, 1, Q] : Fin 3 → ℝ) ⬝ᵥ ![0, 1, Q] = 1 + Q ^ 2 := by
    simp [dotProduct, Fin.sum_univ_three, sq]
  have d₃ : (![1, 0, P] : Fin 3 → ℝ) ⬝ᵥ ![0, 1, Q] = P * Q := by
    simp [dotProduct, Fin.sum_univ_three]
  unfold chartGaussianCurvature
  dsimp only
  rw [hA, hB, second, second, second, d₁, d₂, d₃]
  have hden : (1 + P ^ 2) * (1 + Q ^ 2) - (P * Q) ^ 2 = W ^ 2 := by rw [hW2]; ring
  rw [hden]
  field_simp

/-- The algebra behind the second-derivative bound: with `e` eliminated by the
minimal graph equation and slopes `P² + Q² ≤ 1/4`, every second directional
derivative is at most `7 √(-K)`. -/
theorem minimal_graph_hessian_algebra {P Q a b e K W s d₁ d₂ : ℝ}
    (hmse : (1 + Q ^ 2) * a - 2 * P * Q * b + (1 + P ^ 2) * e = 0)
    (small : P ^ 2 + Q ^ 2 ≤ 1 / 4) (hW : 0 < W) (hW2 : W ^ 2 = 1 + P ^ 2 + Q ^ 2)
    (hK : K = (a * e - b ^ 2) / W ^ 4) (hs : s = Real.sqrt (-K))
    (hd : d₁ ^ 2 + d₂ ^ 2 ≤ 1) :
    |d₁ ^ 2 * a + 2 * d₁ * d₂ * b + d₂ ^ 2 * e| ≤ 7 * s := by
  have hW4 : W ^ 4 ≤ 25 / 16 := by
    have h : W ^ 4 = (W ^ 2) ^ 2 := by ring
    rw [h, hW2]
    nlinarith [sq_nonneg P, sq_nonneg Q]
  have hW4pos : 0 < W ^ 4 := by positivity
  have hPQ : -(1 / 8) ≤ P * Q ∧ P * Q ≤ 1 / 8 :=
    ⟨by nlinarith [sq_nonneg (P + Q)], by nlinarith [sq_nonneg (P - Q)]⟩
  have hP2 : P ^ 2 ≤ 1 / 4 := by linarith [sq_nonneg Q]
  have hQ2 : Q ^ 2 ≤ 1 / 4 := by linarith [sq_nonneg P]
  have hab₁ : 0 ≤ (a ^ 2 + b ^ 2) / 2 - a * b := by linarith [sq_nonneg (a - b)]
  have hab₂ : 0 ≤ (a ^ 2 + b ^ 2) / 2 + a * b := by linarith [sq_nonneg (a + b)]
  have hc₁ := mul_nonneg (sub_nonneg.mpr hPQ.2) hab₁
  have hc₂ := mul_nonneg (neg_le_iff_add_nonneg.mp hPQ.1) hab₂
  have hcross : -(2 * (P * Q) * (a * b)) ≥ -(1 / 8) * (a ^ 2 + b ^ 2) := by
    nlinarith [hc₁, hc₂]
  have hnum : (1 + P ^ 2) * (b ^ 2 - a * e) =
      (1 + P ^ 2) * b ^ 2 - 2 * (P * Q) * (a * b) + (1 + Q ^ 2) * a ^ 2 := by
    linear_combination (-a) * hmse
  have hPb : 0 ≤ P ^ 2 * b ^ 2 := by positivity
  have hQa : 0 ≤ Q ^ 2 * a ^ 2 := by positivity
  have h1 : 7 / 8 * (a ^ 2 + b ^ 2) ≤ (1 + P ^ 2) * (b ^ 2 - a * e) := by
    rw [hnum]
    linarith [hcross, hPb, hQa]
  have hpos : 0 < 1 + P ^ 2 := by positivity
  have hX : 0 ≤ b ^ 2 - a * e := by
    by_contra hneg
    have hlt : b ^ 2 - a * e < 0 := lt_of_not_ge hneg
    have hprod := mul_neg_of_pos_of_neg hpos hlt
    linarith [sq_nonneg a, sq_nonneg b]
  have hlow : 7 / 10 * (a ^ 2 + b ^ 2) ≤ b ^ 2 - a * e := by
    have h2 : (1 + P ^ 2) * (b ^ 2 - a * e) ≤ 5 / 4 * (b ^ 2 - a * e) :=
      mul_le_mul_of_nonneg_right (by linarith) hX
    linarith
  have hnegK : -K = (b ^ 2 - a * e) / W ^ 4 := by rw [hK]; ring
  have hnegK0 : 0 ≤ -K := by rw [hnegK]; exact div_nonneg hX hW4pos.le
  have hs2 : s ^ 2 = -K := by rw [hs]; exact Real.sq_sqrt hnegK0
  have hs0 : 0 ≤ s := by rw [hs]; exact Real.sqrt_nonneg _
  have hmass : b ^ 2 - a * e ≤ 25 / 16 * -K := by
    have hinv : 16 / 25 ≤ (W ^ 4)⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hW4pos]
      norm_num
      linarith
    have hdiv : (b ^ 2 - a * e) * (16 / 25) ≤ (b ^ 2 - a * e) / W ^ 4 := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hinv hX
    rw [hnegK]
    linarith [hdiv]
  have hab3 : a ^ 2 + b ^ 2 ≤ 4 * s ^ 2 := by rw [hs2]; linarith
  have habs_a : |a| ≤ 2 * s := abs_le_of_sq_le_sq (by linarith [sq_nonneg b]) (by positivity)
  have habs_b : |b| ≤ 2 * s := abs_le_of_sq_le_sq (by linarith [sq_nonneg a]) (by positivity)
  have he_eq : e = (2 * P * Q * b - (1 + Q ^ 2) * a) / (1 + P ^ 2) := by
    rw [eq_div_iff hpos.ne']
    linarith
  have habs_e : |e| ≤ |b| / 4 + 5 / 4 * |a| := by
    rw [he_eq, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    have t1 : |2 * P * Q * b - (1 + Q ^ 2) * a| ≤ |2 * P * Q * b| + |(1 + Q ^ 2) * a| := by
      have h := abs_add_le (2 * P * Q * b) (-((1 + Q ^ 2) * a))
      rwa [← sub_eq_add_neg, abs_neg] at h
    have t2 : |2 * P * Q * b| ≤ |b| / 4 := by
      rw [show 2 * P * Q * b = (2 * (P * Q)) * b by ring, abs_mul]
      have h : |2 * (P * Q)| ≤ 1 / 4 := by
        rw [abs_le]; constructor <;> linarith [hPQ.1, hPQ.2]
      linarith [mul_le_mul_of_nonneg_right h (abs_nonneg b)]
    have t3 : |(1 + Q ^ 2) * a| ≤ 5 / 4 * |a| := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 + Q ^ 2)]
      exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg a)
    have t4 := mul_nonneg (by positivity : (0 : ℝ) ≤ |b| / 4 + 5 / 4 * |a|) (sq_nonneg P)
    linarith
  have hre : d₁ ^ 2 ≤ 1 := by linarith [sq_nonneg d₂]
  have him : d₂ ^ 2 ≤ 1 := by linarith [sq_nonneg d₁]
  have hmix : |2 * d₁ * d₂| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [sq_nonneg (d₁ + d₂), sq_nonneg (d₁ - d₂)]
  have t := abs_add_le (d₁ ^ 2 * a + 2 * d₁ * d₂ * b) (d₂ ^ 2 * e)
  have t' := abs_add_le (d₁ ^ 2 * a) (2 * d₁ * d₂ * b)
  have u₁ : |d₁ ^ 2 * a| ≤ |a| := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]; exact mul_le_of_le_one_left (abs_nonneg a) hre
  have u₂ : |2 * d₁ * d₂ * b| ≤ |b| := by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg b) hmix
  have u₃ : |d₂ ^ 2 * e| ≤ |e| := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]; exact mul_le_of_le_one_left (abs_nonneg e) him
  linarith

/-- For a classical minimal graph with slopes `p² + q² ≤ 1/4`, every second
directional derivative along `‖d‖ ≤ 1` is at most `7 √(-K)`. -/
theorem minimal_graph_second_derivative_le_curvature {u : ℂ → ℝ} {z : ℂ}
    (hu : ContDiffAt ℝ 2 u z) (minimal : MinimalGraphEquation u z)
    (small : graphSlope u 1 z ^ 2 + graphSlope u I z ^ 2 ≤ 1 / 4) {d : ℂ} (hd : ‖d‖ ≤ 1) :
    |fderiv ℝ (fun x => fderiv ℝ u x d) z d| ≤
      7 * chartCurvatureScale (euclideanGraph u) z := by
  have hsym : fderiv ℝ (graphSlope u 1) z I = fderiv ℝ (graphSlope u I) z 1 := by
    rw [graphSlope_fderiv hu, graphSlope_fderiv hu]
    exact (hu.isSymmSndFDerivAt (by simp)).eq I 1
  have hexp : fderiv ℝ (fun x => fderiv ℝ u x d) z d =
      d.re ^ 2 * fderiv ℝ (graphSlope u 1) z 1 +
        2 * d.re * d.im * fderiv ℝ (graphSlope u I) z 1 +
        d.im ^ 2 * fderiv ℝ (graphSlope u I) z I := by
    have h1 : fderiv ℝ (fun x => fderiv ℝ u x d) z = fderiv ℝ (graphSlope u d) z := rfl
    have hsplit : graphSlope u d =
        fun x => d.re * graphSlope u 1 x + d.im * graphSlope u I x := by
      funext x
      simp only [graphSlope]
      rw [real_linear_complex_expansion (fderiv ℝ u x) d, smul_eq_mul, smul_eq_mul]
    have hp := (graphSlope_smooth hu 1).differentiableAt one_ne_zero
    have hq := (graphSlope_smooth hu I).differentiableAt one_ne_zero
    have hderiv : fderiv ℝ (graphSlope u d) z =
        d.re • fderiv ℝ (graphSlope u 1) z + d.im • fderiv ℝ (graphSlope u I) z := by
      rw [hsplit]
      exact ((hp.hasFDerivAt.const_mul d.re).add (hq.hasFDerivAt.const_mul d.im)).fderiv
    rw [h1, hderiv]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    rw [real_linear_complex_expansion (fderiv ℝ (graphSlope u 1) z) d,
      real_linear_complex_expansion (fderiv ℝ (graphSlope u I) z) d, hsym]
    simp only [smul_eq_mul]
    ring
  have hd2 : d.re ^ 2 + d.im ^ 2 ≤ 1 := by
    have h := Complex.sq_norm d
    rw [Complex.normSq_apply] at h
    nlinarith [norm_nonneg d]
  rw [hexp]
  exact minimal_graph_hessian_algebra minimal small (graphAreaWeight_pos _ _)
    (graphAreaWeight_sq _ _) (euclideanGraph_chartGaussianCurvature hu) rfl hd2

/-- **Heinz-type second derivative bound.** A smooth minimal graph over
`D_ρ(y)` with slope `p² + q² ≤ 1/4` at `y` has `|∂²_d u (y)| ≤ 7 · 3072 / ρ`
for `‖d‖ ≤ 1`. -/
theorem minimal_graph_second_derivative_heinz {u : ℂ → ℝ} {y : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (smooth : ∀ x ∈ ball y ρ, ContDiffAt ℝ ∞ u x)
    (minimal : ∀ x ∈ ball y ρ, MinimalGraphEquation u x)
    (small : fderiv ℝ u y 1 ^ 2 + fderiv ℝ u y I ^ 2 ≤ 1 / 4) {d : ℂ} (hd : ‖d‖ ≤ 1) :
    |fderiv ℝ (fun x => fderiv ℝ u x d) y d| ≤ 7 * (3072 / ρ) :=
  (minimal_graph_second_derivative_le_curvature
      ((smooth y (mem_ball_self hρ)).of_le (by norm_num))
      (minimal y (mem_ball_self hρ)) small hd).trans
    (mul_le_mul_of_nonneg_left (minimal_graph_disk_curvature_bound hρ smooth minimal)
      (by norm_num))

/-- **CM II Lemma 2.11 in planar coordinates, with all estimates derived.**
Two smooth ordered minimal graphs over a neighborhood of `D̄_{2R}(c)` with slopes
`|∇uᵢ|² ≤ 1/4` and separation at most `ρ` at `c` satisfy
`u₂ - u₁ ≤ C ρ` on `D_{R/4}(c)` and
`|∂_d (u₂ - u₁)| ≤ 2 C ρ / t + 2 (7 · 3072 / R) t` there, for `‖d‖ ≤ 1` and
`0 < t ≤ R/4`; `C = minimalGraphSeparationHarnackConstant` is universal. -/
theorem planar_minimal_graph_separation_lemma {u₁ u₂ : ℂ → ℝ} {U : Set ℂ} {c : ℂ}
    {R ρ : ℝ} (openU : IsOpen U) (radius : 0 < R) (inside : closedBall c (2 * R) ⊆ U)
    (smooth₁ : ∀ z ∈ U, ContDiffAt ℝ ∞ u₁ z) (smooth₂ : ∀ z ∈ U, ContDiffAt ℝ ∞ u₂ z)
    (minimal₁ : ∀ z ∈ U, MinimalGraphEquation u₁ z)
    (minimal₂ : ∀ z ∈ U, MinimalGraphEquation u₂ z)
    (gradient₁ : ∀ z ∈ U, fderiv ℝ u₁ z 1 ^ 2 + fderiv ℝ u₁ z I ^ 2 ≤ 1 / 4)
    (gradient₂ : ∀ z ∈ U, fderiv ℝ u₂ z 1 ^ 2 + fderiv ℝ u₂ z I ^ 2 ≤ 1 / 4)
    (ordered : ∀ z ∈ ball c R, u₁ z < u₂ z) (close : u₂ c - u₁ c ≤ ρ)
    {d : ℂ} (hd : ‖d‖ ≤ 1) {z : ℂ} (hz : z ∈ ball c (R / 4)) {t : ℝ} (ht : 0 < t)
    (htR : t ≤ R / 4) :
    u₂ z - u₁ z ≤ minimalGraphSeparationHarnackConstant * ρ ∧
      |fderiv ℝ (fun x => u₂ x - u₁ x) z d| ≤
        2 * (minimalGraphSeparationHarnackConstant * ρ) / t + 2 * (7 * (3072 / R)) * t := by
  have twoInside : closedBall c R ⊆ U :=
    (closedBall_subset_closedBall (by linarith)).trans inside
  have nearby : ∀ y ∈ ball c R, ball y R ⊆ U := by
    intro y hy x hx
    apply inside
    rw [mem_closedBall, dist_eq_norm]
    rw [mem_ball, dist_eq_norm] at hx hy
    have h := norm_sub_le_norm_sub_add_norm_sub x y c
    linarith
  have hessian (u : ℂ → ℝ) (smooth : ∀ z ∈ U, ContDiffAt ℝ ∞ u z)
      (minimal : ∀ z ∈ U, MinimalGraphEquation u z)
      (gradient : ∀ z ∈ U, fderiv ℝ u z 1 ^ 2 + fderiv ℝ u z I ^ 2 ≤ 1 / 4) :
      ∀ y ∈ ball c R, |fderiv ℝ (fun x => fderiv ℝ u x d) y d| ≤ 7 * (3072 / R) := by
    intro y hy
    exact minimal_graph_second_derivative_heinz radius
      (fun x hx => smooth x (nearby y hy hx)) (fun x hx => minimal x (nearby y hy hx))
      (gradient y (nearby y hy (mem_ball_self radius))) hd
  exact planar_minimal_graph_separation_estimate openU radius twoInside
    (fun x hx => (smooth₁ x hx).of_le (by norm_num))
    (fun x hx => (smooth₂ x hx).of_le (by norm_num)) minimal₁ minimal₂
    gradient₁ gradient₂ ordered close hd (hessian u₁ smooth₁ minimal₁ gradient₁)
    (hessian u₂ smooth₂ minimal₂ gradient₂) hz ht htR

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.euclideanGraph_chartGaussianCurvature
#print axioms TwoAxisHelicoid.minimal_graph_hessian_algebra
#print axioms TwoAxisHelicoid.minimal_graph_second_derivative_le_curvature
#print axioms TwoAxisHelicoid.planar_minimal_graph_separation_lemma
