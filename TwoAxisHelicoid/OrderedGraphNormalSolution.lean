import TwoAxisHelicoid.PositiveGraphStability
import TwoAxisHelicoid.MinimalSurfaceGraphChart
import TwoAxisHelicoid.MinimalGraphDivergenceDifference

/-!
# Strict vertical order gives a positive normal-graph solution

CM I Lemma II.2.10 and Proposition II.2.12 (l. 1283–1287) take as input a positive
solution `u` of the minimal graph equation over a minimal sheet `Σ`
(`{x + u(x) n_Σ(x)}` minimal) with `|∇u| + |u| |A| ≤ δ_g` and `0 < u < δ_p R`. At
l. 1529 (Corollary II.3.7) CM obtain it by "writing `Σ` as a graph over itself": two
sheets are ordered vertically (in the spacer route this order comes from R1,
`f6_walls_pinch_free`), and the upper sheet is then a normal graph over the lower one.

This module proves that conversion for two graphs over a fixed plane; neither sheet
needs to be embedded in a larger surface.

* `ordered_graph_normal_line_increment`, `ordered_graph_normal_line_root`,
  `ordered_graph_normal_line_unique`: along the upward normal line `x + t n` of the
  lower graph (slopes `≤ 1/2`) the height above the upper graph increases with slope
  in `[2/3, 5/4]`; it vanishes at a unique `t ∈ [4d/5, 3d/2]`, where `d` is the
  vertical separation at the foot of `x`.
* `ordered_graph_normal_solution`: for a smooth parametrization `X` of the lower graph
  with upward unit normal `N`, the root `u` is smooth (inverse function theorem for
  `(z, t) ↦ (z, gap)`), `X + u N` lies on the upper graph and has zero mean curvature
  (it reparametrizes the graph of `u₂`, `minimal_surface_reparametrization`), and
  `|du(v)| ≤ (2γ + 2Hs + 4Bs) |dX(v)|`, where `γ` bounds `‖∇u₂ - ∇u₁‖`, `H` bounds
  `‖D²u₂‖`, `s` bounds the vertical separation and `|dN(v)| ≤ B |dX(v)|`.
* For a regular harmonic conformal chart of the lower graph with upward normal, the
  chart normal is the graph normal (`ordered_graph_normal_chart_normal`), and
  `ordered_graph_normal_chart_solution` delivers exactly the hypotheses of
  `normal_graph_minimal_divergence_form` and `positive_normal_graph_half_stable`:
  `u` smooth, `0 < u ≤ 3s/2`, `|u| |A| + |∇u| ≤ 1/100` in the conformal normalization
  once `2γ + 2Hs + 6Bs ≤ 1/100`, and `X + u N` minimal.
  `ordered_graph_normal_divergence_form` and `ordered_graph_normal_half_stable` are
  the two compositions.

The repository's version of Proposition II.2.12 (`sublinear_sep_middle_sheet_growth`)
works with the vertical separation of a multivalued graph and needs only its
positivity; the normal-graph form here is the input of the `½`-stability route
(CM II Lemma 2.6, `positive_normal_graph_curvature_estimate`).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Filter Metric Topology Complex Matrix InnerProductSpace
open scoped ContDiff Topology Matrix

/-- The horizontal projection `ℝ³ → ℂ`, `y ↦ y₀ + i y₁`. -/
def orderedGraphNormalFoot : (Fin 3 → ℝ) →L[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.proj 0).prod (ContinuousLinearMap.proj 1))

theorem ordered_graph_normal_foot_re (y : Fin 3 → ℝ) : (orderedGraphNormalFoot y).re = y 0 := by
  simp [orderedGraphNormalFoot]

theorem ordered_graph_normal_foot_im (y : Fin 3 → ℝ) : (orderedGraphNormalFoot y).im = y 1 := by
  simp [orderedGraphNormalFoot]

theorem ordered_graph_normal_dot_self (y : Fin 3 → ℝ) :
    y ⬝ᵥ y = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
  simp [dotProduct, Fin.sum_univ_three, pow_two]

theorem ordered_graph_normal_foot_norm (y : Fin 3 → ℝ) :
    ‖orderedGraphNormalFoot y‖ ≤ Real.sqrt (y ⬝ᵥ y) := by
  rw [Complex.norm_def, Complex.normSq_apply, ordered_graph_normal_foot_re,
    ordered_graph_normal_foot_im, ordered_graph_normal_dot_self]
  apply Real.sqrt_le_sqrt
  nlinarith [sq_nonneg (y 2)]

theorem ordered_graph_normal_height_le (y : Fin 3 → ℝ) : |y 2| ≤ Real.sqrt (y ⬝ᵥ y) := by
  rw [ordered_graph_normal_dot_self]
  apply Real.abs_le_sqrt
  nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]

/-- The operator norm of a real functional on `ℂ` is at most `√(L(1)² + L(i)²)`. -/
theorem ordered_graph_normal_functional_norm (L : ℂ →L[ℝ] ℝ) :
    ‖L‖ ≤ Real.sqrt (L 1 ^ 2 + L I ^ 2) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v => ?_
  have hv : ‖v‖ = Real.sqrt (v.re ^ 2 + v.im ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    congr 1
    ring
  rw [real_linear_complex_expansion L v, hv,
    ← Real.sqrt_mul (add_nonneg (sq_nonneg (L 1)) (sq_nonneg (L I))), Real.norm_eq_abs,
    smul_eq_mul, smul_eq_mul]
  apply Real.abs_le_sqrt
  nlinarith [sq_nonneg (v.re * L I - v.im * L 1)]

/-- Slopes `L(1)² + L(i)² ≤ 1/4` give `‖L‖ ≤ 1/2`. -/
theorem ordered_graph_normal_functional_half {L : ℂ →L[ℝ] ℝ} (h : L 1 ^ 2 + L I ^ 2 ≤ 1 / 4) :
    ‖L‖ ≤ 1 / 2 := by
  refine (ordered_graph_normal_functional_norm L).trans ?_
  rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_le_sqrt h

/-- The upward unit normal `(-∇u, 1) / W` of the graph of `u` over `w`. -/
def orderedGraphNormalUp (u : ℂ → ℝ) (w : ℂ) : Fin 3 → ℝ :=
  (graphAreaWeight (fderiv ℝ u w 1) (fderiv ℝ u w I))⁻¹ •
    ![-fderiv ℝ u w 1, -fderiv ℝ u w I, 1]

theorem ordered_graph_normal_up_apply (u : ℂ → ℝ) (w : ℂ) :
    orderedGraphNormalUp u w 0 =
        -((graphAreaWeight (fderiv ℝ u w 1) (fderiv ℝ u w I))⁻¹ * fderiv ℝ u w 1) ∧
      orderedGraphNormalUp u w 1 =
        -((graphAreaWeight (fderiv ℝ u w 1) (fderiv ℝ u w I))⁻¹ * fderiv ℝ u w I) ∧
      orderedGraphNormalUp u w 2 = (graphAreaWeight (fderiv ℝ u w 1) (fderiv ℝ u w I))⁻¹ := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [orderedGraphNormalUp]

/-- For slopes `≤ 1/2` the upward normal has height `n₂ ∈ [8/9, 1]` and horizontal
part of length at most `n₂ / 2`. -/
theorem ordered_graph_normal_up_spec {u : ℂ → ℝ} {w : ℂ}
    (slope : fderiv ℝ u w 1 ^ 2 + fderiv ℝ u w I ^ 2 ≤ 1 / 4) :
    8 / 9 ≤ orderedGraphNormalUp u w 2 ∧ orderedGraphNormalUp u w 2 ≤ 1 ∧
      ‖orderedGraphNormalFoot (orderedGraphNormalUp u w)‖ ≤ orderedGraphNormalUp u w 2 / 2 := by
  obtain ⟨h0, h1, h2⟩ := ordered_graph_normal_up_apply u w
  set p := fderiv ℝ u w 1
  set q := fderiv ℝ u w I
  set W := graphAreaWeight p q with hW
  have Wpos : 0 < W := graphAreaWeight_pos p q
  have Wge : 1 ≤ W := graphAreaWeight_ge_one p q
  have Wle : W ≤ 9 / 8 := graphAreaWeight_le_of_small slope
  have inv_le : W⁻¹ ≤ 1 := inv_le_one_of_one_le₀ Wge
  have inv_ge : 8 / 9 ≤ W⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) Wpos]
    linarith
  refine ⟨h2 ▸ inv_ge, h2 ▸ inv_le, ?_⟩
  rw [Complex.norm_def, Complex.normSq_apply, ordered_graph_normal_foot_re,
    ordered_graph_normal_foot_im, h0, h1, h2,
    Real.sqrt_le_left (div_nonneg (inv_nonneg.mpr Wpos.le) (by norm_num))]
  have hW2 : 0 ≤ W⁻¹ ^ 2 := sq_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left slope hW2]

/-- The height of `x + t n` above the graph of `u₂`, where `n` is the upward normal of
`u₁` below `x`. -/
def orderedGraphNormalLine (u₁ u₂ : ℂ → ℝ) (x : Fin 3 → ℝ) (t : ℝ) : ℝ :=
  (x + t • orderedGraphNormalUp u₁ (orderedGraphNormalFoot x)) 2 -
    u₂ (orderedGraphNormalFoot (x + t • orderedGraphNormalUp u₁ (orderedGraphNormalFoot x)))

/-- **Monotonicity along the normal line.** For slopes `≤ 1/2`, the height of the normal
line `x + t n` above the graph of `u₂` increases with slope between `2/3` and `5/4`. -/
theorem ordered_graph_normal_line_increment {u₁ u₂ : ℂ → ℝ} {x : Fin 3 → ℝ} {ρ : ℝ}
    (slope₁ : fderiv ℝ u₁ (orderedGraphNormalFoot x) 1 ^ 2 +
      fderiv ℝ u₁ (orderedGraphNormalFoot x) I ^ 2 ≤ 1 / 4)
    (diff₂ : ∀ y ∈ closedBall (orderedGraphNormalFoot x) ρ, DifferentiableAt ℝ u₂ y)
    (slope₂ : ∀ y ∈ closedBall (orderedGraphNormalFoot x) ρ, ‖fderiv ℝ u₂ y‖ ≤ 1 / 2)
    {t t' : ℝ} (ht : |t| ≤ ρ) (ht' : |t'| ≤ ρ) (hlt : t' ≤ t) :
    2 / 3 * (t - t') ≤ orderedGraphNormalLine u₁ u₂ x t - orderedGraphNormalLine u₁ u₂ x t' ∧
      orderedGraphNormalLine u₁ u₂ x t - orderedGraphNormalLine u₁ u₂ x t' ≤ 5 / 4 * (t - t') := by
  set w := orderedGraphNormalFoot x
  set n := orderedGraphNormalUp u₁ w
  obtain ⟨n2lo, n2hi, nfoot⟩ := ordered_graph_normal_up_spec slope₁
  have foot (s : ℝ) : orderedGraphNormalFoot (x + s • n) = w + s • orderedGraphNormalFoot n := by
    rw [map_add, map_smul]
  have mem (s : ℝ) (hs : |s| ≤ ρ) : w + s • orderedGraphNormalFoot n ∈ closedBall w ρ := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    have h1 : ‖orderedGraphNormalFoot n‖ ≤ 1 := by linarith
    calc |s| * ‖orderedGraphNormalFoot n‖ ≤ |s| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg s)
      _ ≤ ρ := by linarith
  have mvt := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) diff₂ slope₂
    (convex_closedBall w ρ) (mem t' ht') (mem t ht)
  have diff : (w + t • orderedGraphNormalFoot n) - (w + t' • orderedGraphNormalFoot n) =
      (t - t') • orderedGraphNormalFoot n := by
    rw [add_sub_add_left_eq_sub, ← sub_smul]
  rw [diff, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hlt)] at mvt
  have key : orderedGraphNormalLine u₁ u₂ x t - orderedGraphNormalLine u₁ u₂ x t' =
      (t - t') * n 2 - (u₂ (w + t • orderedGraphNormalFoot n) -
        u₂ (w + t' • orderedGraphNormalFoot n)) := by
    show (x + t • n) 2 - u₂ (orderedGraphNormalFoot (x + t • n)) -
      ((x + t' • n) 2 - u₂ (orderedGraphNormalFoot (x + t' • n))) = _
    rw [foot t, foot t']
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [key]
  have bound := abs_le.mp mvt
  have dpos : 0 ≤ t - t' := sub_nonneg.mpr hlt
  have prod : (t - t') * ‖orderedGraphNormalFoot n‖ ≤ (t - t') * (n 2 / 2) :=
    mul_le_mul_of_nonneg_left nfoot dpos
  constructor
  · nlinarith
  · nlinarith

/-- The normal line starts below the upper graph by the vertical separation. -/
theorem ordered_graph_normal_line_zero {u₁ u₂ : ℂ → ℝ} {x : Fin 3 → ℝ}
    (onGraph : x 2 = u₁ (orderedGraphNormalFoot x)) :
    orderedGraphNormalLine u₁ u₂ x 0 =
      u₁ (orderedGraphNormalFoot x) - u₂ (orderedGraphNormalFoot x) := by
  simp only [orderedGraphNormalLine, zero_smul, add_zero]
  rw [onGraph]

/-- The foot of the normal line stays in the ball of radius `ρ` for `|t| ≤ ρ`. -/
theorem ordered_graph_normal_line_foot_mem {u₁ : ℂ → ℝ} {x : Fin 3 → ℝ} {ρ t : ℝ}
    (slope₁ : fderiv ℝ u₁ (orderedGraphNormalFoot x) 1 ^ 2 +
      fderiv ℝ u₁ (orderedGraphNormalFoot x) I ^ 2 ≤ 1 / 4) (ht : |t| ≤ ρ) :
    orderedGraphNormalFoot (x + t • orderedGraphNormalUp u₁ (orderedGraphNormalFoot x)) ∈
      closedBall (orderedGraphNormalFoot x) ρ := by
  obtain ⟨-, n2hi, nfoot⟩ := ordered_graph_normal_up_spec slope₁
  rw [map_add, map_smul, mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_eq_abs]
  have h1 : ‖orderedGraphNormalFoot (orderedGraphNormalUp u₁ (orderedGraphNormalFoot x))‖ ≤ 1 := by
    linarith
  calc |t| * ‖orderedGraphNormalFoot (orderedGraphNormalUp u₁ (orderedGraphNormalFoot x))‖
      ≤ |t| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg t)
    _ ≤ ρ := by linarith

/-- **The normal line meets the upper graph.** If `x` lies on the graph of `u₁`, below the
graph of `u₂` by `d > 0`, the normal line `x + t n` meets the graph of `u₂` at some
`t ∈ [4d/5, 3d/2]`. -/
theorem ordered_graph_normal_line_root {u₁ u₂ : ℂ → ℝ} {x : Fin 3 → ℝ} {ρ : ℝ}
    (slope₁ : fderiv ℝ u₁ (orderedGraphNormalFoot x) 1 ^ 2 +
      fderiv ℝ u₁ (orderedGraphNormalFoot x) I ^ 2 ≤ 1 / 4)
    (diff₂ : ∀ y ∈ closedBall (orderedGraphNormalFoot x) ρ, DifferentiableAt ℝ u₂ y)
    (slope₂ : ∀ y ∈ closedBall (orderedGraphNormalFoot x) ρ, ‖fderiv ℝ u₂ y‖ ≤ 1 / 2)
    (onGraph : x 2 = u₁ (orderedGraphNormalFoot x))
    (ordered : u₁ (orderedGraphNormalFoot x) < u₂ (orderedGraphNormalFoot x))
    (room : 3 / 2 * (u₂ (orderedGraphNormalFoot x) - u₁ (orderedGraphNormalFoot x)) ≤ ρ) :
    ∃ t, orderedGraphNormalLine u₁ u₂ x t = 0 ∧
      4 / 5 * (u₂ (orderedGraphNormalFoot x) - u₁ (orderedGraphNormalFoot x)) ≤ t ∧
      t ≤ 3 / 2 * (u₂ (orderedGraphNormalFoot x) - u₁ (orderedGraphNormalFoot x)) := by
  have zero := ordered_graph_normal_line_zero (u₂ := u₂) onGraph
  have dpos : 0 < u₂ (orderedGraphNormalFoot x) - u₁ (orderedGraphNormalFoot x) :=
    sub_pos.mpr ordered
  have h0 : |(0 : ℝ)| ≤ ρ := by rw [abs_zero]; linarith
  have hT : |3 / 2 * (u₂ (orderedGraphNormalFoot x) - u₁ (orderedGraphNormalFoot x))| ≤ ρ := by
    rw [abs_of_nonneg (by linarith)]
    exact room
  have incT := ordered_graph_normal_line_increment slope₁ diff₂ slope₂ hT h0 (by linarith)
  have lineT : 0 ≤ orderedGraphNormalLine u₁ u₂ x
      (3 / 2 * (u₂ (orderedGraphNormalFoot x) - u₁ (orderedGraphNormalFoot x))) := by
    linarith [incT.1]
  have cont : ContinuousOn (orderedGraphNormalLine u₁ u₂ x)
      (Icc 0 (3 / 2 * (u₂ (orderedGraphNormalFoot x) - u₁ (orderedGraphNormalFoot x)))) := by
    intro s hs
    have hs' : |s| ≤ ρ := by rw [abs_of_nonneg hs.1]; linarith [hs.2]
    have hmem := ordered_graph_normal_line_foot_mem (x := x) slope₁ hs'
    have h1 : Continuous fun t : ℝ =>
        x + t • orderedGraphNormalUp u₁ (orderedGraphNormalFoot x) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have h2 : ContinuousAt (fun t : ℝ => u₂ (orderedGraphNormalFoot
        (x + t • orderedGraphNormalUp u₁ (orderedGraphNormalFoot x)))) s :=
      ContinuousAt.comp (g := u₂) (f := fun t : ℝ => orderedGraphNormalFoot
          (x + t • orderedGraphNormalUp u₁ (orderedGraphNormalFoot x)))
        (diff₂ _ hmem).continuousAt (orderedGraphNormalFoot.continuous.comp h1).continuousAt
    have h3 : Continuous fun t : ℝ =>
        (x + t • orderedGraphNormalUp u₁ (orderedGraphNormalFoot x)) 2 :=
      (continuous_apply 2).comp h1
    exact (h3.continuousAt.sub h2).continuousWithinAt
  obtain ⟨t, ⟨ht0, htT⟩, hroot⟩ := intermediate_value_Icc (by linarith) cont
    ⟨by linarith, lineT⟩
  have ht : |t| ≤ ρ := by rw [abs_of_nonneg ht0]; linarith
  have inc := ordered_graph_normal_line_increment slope₁ diff₂ slope₂ ht h0 ht0
  refine ⟨t, hroot, ?_, htT⟩
  linarith [inc.2]

/-- **The meeting point is unique** among `|t| ≤ ρ`. -/
theorem ordered_graph_normal_line_unique {u₁ u₂ : ℂ → ℝ} {x : Fin 3 → ℝ} {ρ : ℝ}
    (slope₁ : fderiv ℝ u₁ (orderedGraphNormalFoot x) 1 ^ 2 +
      fderiv ℝ u₁ (orderedGraphNormalFoot x) I ^ 2 ≤ 1 / 4)
    (diff₂ : ∀ y ∈ closedBall (orderedGraphNormalFoot x) ρ, DifferentiableAt ℝ u₂ y)
    (slope₂ : ∀ y ∈ closedBall (orderedGraphNormalFoot x) ρ, ‖fderiv ℝ u₂ y‖ ≤ 1 / 2)
    {t t' : ℝ} (ht : |t| ≤ ρ) (ht' : |t'| ≤ ρ) (h : orderedGraphNormalLine u₁ u₂ x t = 0)
    (h' : orderedGraphNormalLine u₁ u₂ x t' = 0) : t = t' := by
  rcases le_total t' t with hle | hle
  · have inc := (ordered_graph_normal_line_increment slope₁ diff₂ slope₂ ht ht' hle).1
    linarith
  · have inc := (ordered_graph_normal_line_increment slope₁ diff₂ slope₂ ht' ht hle).1
    linarith

/-! ## The implicit equation -/

/-- The height of `X z + t N z` above the graph of `u₂`, as a function of `(z, t)`. -/
def orderedGraphNormalGap (X N : ℂ → Fin 3 → ℝ) (u₂ : ℂ → ℝ) (q : ℂ × ℝ) : ℝ :=
  (X q.1 + q.2 • N q.1) 2 - u₂ (orderedGraphNormalFoot (X q.1 + q.2 • N q.1))

/-- The differential of `(z, t) ↦ X z + t N z`. -/
def orderedGraphNormalMapDeriv (X N : ℂ → Fin 3 → ℝ) (z : ℂ) (t : ℝ) :
    (ℂ × ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  (fderiv ℝ X z).comp (ContinuousLinearMap.fst ℝ ℂ ℝ) +
    (t • (fderiv ℝ N z).comp (ContinuousLinearMap.fst ℝ ℂ ℝ) +
      (ContinuousLinearMap.snd ℝ ℂ ℝ).smulRight (N z))

theorem ordered_graph_normal_map_deriv_apply (X N : ℂ → Fin 3 → ℝ) (z : ℂ) (t : ℝ) (v : ℂ)
    (s : ℝ) :
    orderedGraphNormalMapDeriv X N z t (v, s) = fderiv ℝ X z v + t • fderiv ℝ N z v + s • N z := by
  simp only [orderedGraphNormalMapDeriv, _root_.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', _root_.smul_apply,
    ContinuousLinearMap.smulRight_apply]
  rw [add_assoc]

theorem ordered_graph_normal_map_hasFDerivAt {X N : ℂ → Fin 3 → ℝ} {z : ℂ} {t : ℝ}
    (hX : DifferentiableAt ℝ X z) (hN : DifferentiableAt ℝ N z) :
    HasFDerivAt (fun q : ℂ × ℝ => X q.1 + q.2 • N q.1) (orderedGraphNormalMapDeriv X N z t)
      (z, t) := by
  have h1 : HasFDerivAt (fun q : ℂ × ℝ => X q.1)
      ((fderiv ℝ X z).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) (z, t) :=
    hX.hasFDerivAt.comp (z, t) hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : ℂ × ℝ => N q.1)
      ((fderiv ℝ N z).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) (z, t) :=
    hN.hasFDerivAt.comp (z, t) hasFDerivAt_fst
  have h3 : HasFDerivAt (fun q : ℂ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℂ ℝ) (z, t) :=
    hasFDerivAt_snd
  exact h1.add (h3.smul h2)

/-- The differential of the gap. -/
theorem ordered_graph_normal_gap_hasFDerivAt {X N : ℂ → Fin 3 → ℝ} {u₂ : ℂ → ℝ} {z : ℂ} {t : ℝ}
    (hX : DifferentiableAt ℝ X z) (hN : DifferentiableAt ℝ N z)
    (hu : DifferentiableAt ℝ u₂ (orderedGraphNormalFoot (X z + t • N z))) :
    HasFDerivAt (orderedGraphNormalGap X N u₂)
      ((ContinuousLinearMap.proj 2 : (Fin 3 → ℝ) →L[ℝ] ℝ).comp
          (orderedGraphNormalMapDeriv X N z t) -
        (fderiv ℝ u₂ (orderedGraphNormalFoot (X z + t • N z))).comp
          (orderedGraphNormalFoot.comp (orderedGraphNormalMapDeriv X N z t))) (z, t) := by
  have hY := ordered_graph_normal_map_hasFDerivAt (t := t) hX hN
  have h1 := (ContinuousLinearMap.proj 2 : (Fin 3 → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp (z, t) hY
  have h2 := hu.hasFDerivAt.comp (z, t) (orderedGraphNormalFoot.hasFDerivAt.comp (z, t) hY)
  exact h1.sub h2

/-! ## Ordered graphs as normal graphs -/

/-- **Strict vertical order gives a positive normal graph** (the input of CM I
Proposition II.2.12 and Lemma II.2.10, l. 1283–1287, used at l. 1529: "writing `Σ` as a
graph over itself").

Let `u₁ < u₂` be graphs over an open set `D` with slopes `≤ 1/2`, vertical separation
`≤ s`, gradient gap `‖∇u₂ - ∇u₁‖ ≤ γ` and `‖D²u₂‖ ≤ H`, with `u₂` smooth and minimal.
Let `X` be a smooth parametrization (over an open `Ω`) of part of the graph of `u₁`
whose feet keep distance `ρ ≥ 2 s` from the boundary of `D`, with upward unit normal `N`
and `|dN(v)| ≤ B |dX(v)|`. Then there is a smooth `u` on `Ω` with
`4/5 (u₂ - u₁) ≤ u ≤ 3/2 (u₂ - u₁)` (at the foot), `X + u N` on the graph of `u₂`,
`|du(v)| ≤ (2γ + 2Hs + 4Bs) |dX(v)|`, and `X + u N` minimal. -/
theorem ordered_graph_normal_solution {u₁ u₂ : ℂ → ℝ} {D : Set ℂ}
    (diff₁ : ∀ w ∈ D, DifferentiableAt ℝ u₁ w) (smooth₂ : ∀ w ∈ D, ContDiffAt ℝ ∞ u₂ w)
    (minimal₂ : ∀ w ∈ D, MinimalGraphEquation u₂ w)
    (slope₁ : ∀ w ∈ D, fderiv ℝ u₁ w 1 ^ 2 + fderiv ℝ u₁ w I ^ 2 ≤ 1 / 4)
    (slope₂ : ∀ w ∈ D, fderiv ℝ u₂ w 1 ^ 2 + fderiv ℝ u₂ w I ^ 2 ≤ 1 / 4)
    (ordered : ∀ w ∈ D, u₁ w < u₂ w)
    {s γ H B ρ : ℝ} (hs : 0 < s) (thin : ∀ w ∈ D, u₂ w - u₁ w ≤ s)
    (gap : ∀ w ∈ D, ‖fderiv ℝ u₂ w - fderiv ℝ u₁ w‖ ≤ γ)
    (hessian : ∀ w ∈ D, ‖fderiv ℝ (fderiv ℝ u₂) w‖ ≤ H) (room : 2 * s ≤ ρ) (hB : 0 ≤ B)
    {X N : ℂ → Fin 3 → ℝ} {Ω : Set ℂ} (openΩ : IsOpen Ω)
    (smoothX : ∀ z ∈ Ω, ContDiffAt ℝ ∞ X z) (smoothN : ∀ z ∈ Ω, ContDiffAt ℝ ∞ N z)
    (onGraph : ∀ z ∈ Ω, X z 2 = u₁ (orderedGraphNormalFoot (X z)))
    (normal : ∀ z ∈ Ω, N z = orderedGraphNormalUp u₁ (orderedGraphNormalFoot (X z)))
    (inside : ∀ z ∈ Ω, closedBall (orderedGraphNormalFoot (X z)) ρ ⊆ D)
    (curvature : ∀ z ∈ Ω, ∀ v, fderiv ℝ N z v ⬝ᵥ fderiv ℝ N z v ≤
      B ^ 2 * (fderiv ℝ X z v ⬝ᵥ fderiv ℝ X z v)) :
    ∃ u : ℂ → ℝ, ∀ z ∈ Ω, ContDiffAt ℝ ∞ u z ∧
      4 / 5 * (u₂ (orderedGraphNormalFoot (X z)) - u₁ (orderedGraphNormalFoot (X z))) ≤ u z ∧
      u z ≤ 3 / 2 * (u₂ (orderedGraphNormalFoot (X z)) - u₁ (orderedGraphNormalFoot (X z))) ∧
      (X z + u z • N z) 2 = u₂ (orderedGraphNormalFoot (X z + u z • N z)) ∧
      (∀ v, |fderiv ℝ u z v| ≤
        (2 * γ + 2 * H * s + 4 * B * s) * Real.sqrt (fderiv ℝ X z v ⬝ᵥ fderiv ℝ X z v)) ∧
      coordinateMeanCurvature (fun y => X y + u y • N y) z = 0 := by
  have hρ : 0 < ρ := by linarith
  have center (z : ℂ) (hz : z ∈ Ω) : orderedGraphNormalFoot (X z) ∈ D :=
    inside z hz (mem_closedBall_self hρ.le)
  have ballDiff (z : ℂ) (hz : z ∈ Ω) :
      ∀ y ∈ closedBall (orderedGraphNormalFoot (X z)) ρ, DifferentiableAt ℝ u₂ y :=
    fun y hy => (smooth₂ y (inside z hz hy)).differentiableAt (by simp)
  have ballSlope (z : ℂ) (hz : z ∈ Ω) :
      ∀ y ∈ closedBall (orderedGraphNormalFoot (X z)) ρ, ‖fderiv ℝ u₂ y‖ ≤ 1 / 2 :=
    fun y hy => ordered_graph_normal_functional_half (slope₂ y (inside z hz hy))
  have lineEq (z : ℂ) (hz : z ∈ Ω) (t : ℝ) :
      orderedGraphNormalGap X N u₂ (z, t) = orderedGraphNormalLine u₁ u₂ (X z) t := by
    simp only [orderedGraphNormalGap, orderedGraphNormalLine, normal z hz]
  -- the pointwise root
  have pointwise : ∀ z, ∃ t : ℝ, z ∈ Ω → orderedGraphNormalLine u₁ u₂ (X z) t = 0 ∧
      4 / 5 * (u₂ (orderedGraphNormalFoot (X z)) - u₁ (orderedGraphNormalFoot (X z))) ≤ t ∧
      t ≤ 3 / 2 * (u₂ (orderedGraphNormalFoot (X z)) - u₁ (orderedGraphNormalFoot (X z))) := by
    intro z
    by_cases hz : z ∈ Ω
    · obtain ⟨t, ht⟩ := ordered_graph_normal_line_root (slope₁ _ (center z hz)) (ballDiff z hz)
        (ballSlope z hz) (onGraph z hz) (ordered _ (center z hz))
        (by linarith [thin _ (center z hz)])
      exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose u hu using pointwise
  have uRange (z : ℂ) (hz : z ∈ Ω) : 0 < u z ∧ u z < ρ := by
    obtain ⟨-, lo, hi⟩ := hu z hz
    have d0 := sub_pos.mpr (ordered _ (center z hz))
    have d1 := thin _ (center z hz)
    constructor <;> nlinarith
  -- smoothness, by the inverse function theorem
  have smoothU : ∀ z₀ ∈ Ω, ContDiffAt ℝ ∞ u z₀ := by
    intro z₀ hz₀
    have root₀ := (hu z₀ hz₀).1
    obtain ⟨u0, uρ⟩ := uRange z₀ hz₀
    have hdX := (smoothX z₀ hz₀).differentiableAt (by simp)
    have hdN := (smoothN z₀ hz₀).differentiableAt (by simp)
    have footMem : orderedGraphNormalFoot (X z₀ + u z₀ • N z₀) ∈ D := by
      apply inside z₀ hz₀
      rw [normal z₀ hz₀]
      exact ordered_graph_normal_line_foot_mem (slope₁ _ (center z₀ hz₀))
        (by rw [abs_of_pos u0]; exact uρ.le)
    have smoothY : ContDiffAt ℝ ∞ (fun q : ℂ × ℝ => X q.1 + q.2 • N q.1) (z₀, u z₀) :=
      ((smoothX z₀ hz₀).comp (z₀, u z₀) contDiffAt_fst).add
        (contDiffAt_snd.smul ((smoothN z₀ hz₀).comp (z₀, u z₀) contDiffAt_fst))
    have smoothGap : ContDiffAt ℝ ∞ (orderedGraphNormalGap X N u₂) (z₀, u z₀) := by
      have a1 : ContDiffAt ℝ ∞ (fun q : ℂ × ℝ => (X q.1 + q.2 • N q.1) 2) (z₀, u z₀) :=
        (ContinuousLinearMap.proj 2 : (Fin 3 → ℝ) →L[ℝ] ℝ).contDiff.contDiffAt.comp _ smoothY
      have a2 : ContDiffAt ℝ ∞
          (fun q : ℂ × ℝ => u₂ (orderedGraphNormalFoot (X q.1 + q.2 • N q.1))) (z₀, u z₀) :=
        (smooth₂ _ footMem).comp (z₀, u z₀)
          (orderedGraphNormalFoot.contDiff.contDiffAt.comp _ smoothY)
      exact a1.sub a2
    let Φ : ℂ × ℝ → ℂ × ℝ := fun q => (q.1, orderedGraphNormalGap X N u₂ q)
    have smoothΦ : ContDiffAt ℝ ∞ Φ (z₀, u z₀) := contDiffAt_fst.prodMk smoothGap
    have hL := ordered_graph_normal_gap_hasFDerivAt (t := u z₀) (u₂ := u₂) hdX hdN
      ((smooth₂ _ footMem).differentiableAt (by simp))
    set L := (ContinuousLinearMap.proj 2 : (Fin 3 → ℝ) →L[ℝ] ℝ).comp
          (orderedGraphNormalMapDeriv X N z₀ (u z₀)) -
        (fderiv ℝ u₂ (orderedGraphNormalFoot (X z₀ + u z₀ • N z₀))).comp
          (orderedGraphNormalFoot.comp (orderedGraphNormalMapDeriv X N z₀ (u z₀))) with hLdef
    let Φ' : (ℂ × ℝ) →L[ℝ] (ℂ × ℝ) := (ContinuousLinearMap.fst ℝ ℂ ℝ).prod L
    have hΦ' : HasFDerivAt Φ Φ' (z₀, u z₀) := hasFDerivAt_fst.prodMk hL
    -- the vertical derivative of the gap is positive
    have vertical : ∀ r : ℝ, L (0, r) = r * (N z₀ 2 -
        fderiv ℝ u₂ (orderedGraphNormalFoot (X z₀ + u z₀ • N z₀)) (orderedGraphNormalFoot (N z₀))) := by
      intro r
      rw [hLdef]
      simp only [_root_.sub_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, ordered_graph_normal_map_deriv_apply, map_zero, smul_zero,
        zero_add, map_smul, smul_eq_mul]
      ring
    have cpos : 0 < N z₀ 2 -
        fderiv ℝ u₂ (orderedGraphNormalFoot (X z₀ + u z₀ • N z₀)) (orderedGraphNormalFoot (N z₀)) := by
      obtain ⟨n2lo, -, nfoot⟩ := ordered_graph_normal_up_spec (slope₁ _ (center z₀ hz₀))
      rw [← normal z₀ hz₀] at n2lo nfoot
      have hP := ordered_graph_normal_functional_half (slope₂ _ footMem)
      have hle := (ContinuousLinearMap.le_opNorm
        (fderiv ℝ u₂ (orderedGraphNormalFoot (X z₀ + u z₀ • N z₀)))
        (orderedGraphNormalFoot (N z₀))).trans
        (mul_le_mul hP nfoot (norm_nonneg _) (by norm_num))
      have habs := (abs_le.mp ((Real.norm_eq_abs _).symm.le.trans hle)).2
      linarith
    have inj : Function.Injective Φ' := by
      refine (injective_iff_map_eq_zero Φ').mpr ?_
      intro q hq
      have h1 : q.1 = 0 := congrArg Prod.fst hq
      have h2 : L q = 0 := congrArg Prod.snd hq
      have hq' : q = (0, q.2) := Prod.ext h1 rfl
      rw [hq', vertical] at h2
      have h3 : q.2 = 0 := by
        rcases mul_eq_zero.mp h2 with h | h
        · exact h
        · exact absurd h cpos.ne'
      exact Prod.ext h1 h3
    let e : (ℂ × ℝ) ≃L[ℝ] (ℂ × ℝ) :=
      (LinearEquiv.ofInjectiveEndo (Φ' : (ℂ × ℝ) →ₗ[ℝ] (ℂ × ℝ)) inj).toContinuousLinearEquiv
    have he : (e : (ℂ × ℝ) →L[ℝ] (ℂ × ℝ)) = Φ' := by
      ext q <;> rfl
    have hΦe : HasFDerivAt Φ (e : (ℂ × ℝ) →L[ℝ] (ℂ × ℝ)) (z₀, u z₀) := by
      rw [he]
      exact hΦ'
    have n0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    have strict := smoothΦ.hasStrictFDerivAt' hΦe n0
    let g := smoothΦ.localInverse hΦe n0
    have smoothG : ContDiffAt ℝ ∞ g (Φ (z₀, u z₀)) := smoothΦ.to_localInverse hΦe n0
    have rightG : ∀ᶠ y in 𝓝 (Φ (z₀, u z₀)), Φ (g y) = y := strict.eventually_right_inverse
    have gCenter : g (Φ (z₀, u z₀)) = (z₀, u z₀) := strict.localInverse_apply_image
    have Φ0 : Φ (z₀, u z₀) = (z₀, 0) := by
      show (z₀, orderedGraphNormalGap X N u₂ (z₀, u z₀)) = (z₀, 0)
      rw [lineEq z₀ hz₀, root₀]
    rw [Φ0] at smoothG rightG gCenter
    have ι : Tendsto (fun z : ℂ => ((z, 0) : ℂ × ℝ)) (𝓝 z₀) (𝓝 (z₀, 0)) :=
      (continuous_id.prodMk continuous_const).tendsto z₀
    have gcont : Tendsto g (𝓝 (z₀, 0)) (𝓝 (z₀, u z₀)) := by
      have h := smoothG.continuousAt.tendsto
      rwa [gCenter] at h
    have nearRoot : ∀ᶠ z in 𝓝 z₀, Φ (g (z, 0)) = (z, 0) := ι.eventually rightG
    have nearInt : ∀ᶠ z in 𝓝 z₀, (g (z, 0)).2 ∈ Ioo (-ρ) ρ := by
      have hmem : u z₀ ∈ Ioo (-ρ) ρ := ⟨by linarith, uρ⟩
      have h := (continuous_snd.tendsto (z₀, u z₀)).comp (gcont.comp ι)
      exact h (Ioo_mem_nhds hmem.1 hmem.2)
    have agree : (fun z => (g (z, 0)).2) =ᶠ[𝓝 z₀] u := by
      filter_upwards [nearRoot, nearInt, openΩ.mem_nhds hz₀] with z h1 h2 h3
      have e1 : (g (z, 0)).1 = z := congrArg Prod.fst h1
      have e2 : orderedGraphNormalGap X N u₂ (g (z, 0)) = 0 := congrArg Prod.snd h1
      have e3 : orderedGraphNormalGap X N u₂ (z, (g (z, 0)).2) = 0 := by
        have hp : (z, (g (z, 0)).2) = g (z, 0) := Prod.ext e1.symm rfl
        rw [hp]
        exact e2
      rw [lineEq z h3] at e3
      obtain ⟨uz0, uzρ⟩ := uRange z h3
      exact ordered_graph_normal_line_unique (slope₁ _ (center z h3)) (ballDiff z h3)
        (ballSlope z h3) (abs_le.mpr ⟨h2.1.le, h2.2.le⟩)
        (abs_le.mpr ⟨by linarith, uzρ.le⟩) e3 (hu z h3).1
    have smoothLift : ContDiffAt ℝ ∞ (fun z => (g (z, 0)).2) z₀ :=
      contDiffAt_snd.comp z₀ (smoothG.comp z₀ (contDiffAt_id.prodMk contDiffAt_const))
    exact smoothLift.congr_of_eventuallyEq agree.symm
  -- the graph identity
  have graphEq : ∀ z ∈ Ω, (X z + u z • N z) 2 = u₂ (orderedGraphNormalFoot (X z + u z • N z)) := by
    intro z hz
    have h := (hu z hz).1
    rw [← lineEq z hz] at h
    exact sub_eq_zero.mp h
  refine ⟨u, fun z hz => ?_⟩
  obtain ⟨-, lo, hi⟩ := hu z hz
  obtain ⟨uz0, uzρ⟩ := uRange z hz
  refine ⟨smoothU z hz, lo, hi, graphEq z hz, ?_, ?_⟩
  · -- the gradient bound
    intro v
    have du := (smoothU z hz).differentiableAt (by simp)
    have dX := (smoothX z hz).differentiableAt (by simp)
    have dN := (smoothN z hz).differentiableAt (by simp)
    have footY : orderedGraphNormalFoot (X z + u z • N z) ∈
        closedBall (orderedGraphNormalFoot (X z)) ρ := by
      rw [normal z hz]
      exact ordered_graph_normal_line_foot_mem (slope₁ _ (center z hz))
        (by rw [abs_of_pos uz0]; exact uzρ.le)
    have hY : HasFDerivAt (fun y => X y + u y • N y)
        (fderiv ℝ X z + (u z • fderiv ℝ N z + (fderiv ℝ u z).smulRight (N z))) z :=
      dX.hasFDerivAt.add (du.hasFDerivAt.smul dN.hasFDerivAt)
    -- differentiate the two graph identities
    have identY : (fderiv ℝ X z v + (u z • fderiv ℝ N z v + fderiv ℝ u z v • N z)) 2 =
        fderiv ℝ u₂ (orderedGraphNormalFoot (X z + u z • N z))
          (orderedGraphNormalFoot (fderiv ℝ X z v + (u z • fderiv ℝ N z v +
            fderiv ℝ u z v • N z))) := by
      have hF := ((ContinuousLinearMap.proj 2 : (Fin 3 → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp z hY).sub
        (((smooth₂ _ (inside z hz footY)).differentiableAt (by simp)).hasFDerivAt.comp z
          (orderedGraphNormalFoot.hasFDerivAt.comp z hY))
      have hzero : (fun y => (ContinuousLinearMap.proj 2 : (Fin 3 → ℝ) →L[ℝ] ℝ)
          (X y + u y • N y) - u₂ (orderedGraphNormalFoot (X y + u y • N y))) =ᶠ[𝓝 z]
          fun _ => 0 := by
        filter_upwards [openΩ.mem_nhds hz] with y hy
        show (X y + u y • N y) 2 - u₂ (orderedGraphNormalFoot (X y + u y • N y)) = 0
        rw [graphEq y hy, sub_self]
      have h0 := (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) z).congr_of_eventuallyEq hzero
      have hu0 := congrArg (fun T : ℂ →L[ℝ] ℝ => T v) (hF.unique h0)
      simp only [_root_.sub_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, _root_.add_apply, _root_.smul_apply,
        ContinuousLinearMap.smulRight_apply, _root_.zero_apply] at hu0
      linarith
    have identX : fderiv ℝ X z v 2 =
        fderiv ℝ u₁ (orderedGraphNormalFoot (X z)) (orderedGraphNormalFoot (fderiv ℝ X z v)) := by
      have hF := ((ContinuousLinearMap.proj 2 : (Fin 3 → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp z
        dX.hasFDerivAt).sub ((diff₁ _ (center z hz)).hasFDerivAt.comp z
          (orderedGraphNormalFoot.hasFDerivAt.comp z dX.hasFDerivAt))
      have hzero : (fun y => (ContinuousLinearMap.proj 2 : (Fin 3 → ℝ) →L[ℝ] ℝ) (X y) -
          u₁ (orderedGraphNormalFoot (X y))) =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [openΩ.mem_nhds hz] with y hy
        show X y 2 - u₁ (orderedGraphNormalFoot (X y)) = 0
        rw [onGraph y hy, sub_self]
      have h0 := (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) z).congr_of_eventuallyEq hzero
      have hu0 := congrArg (fun T : ℂ →L[ℝ] ℝ => T v) (hF.unique h0)
      simp only [_root_.sub_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, _root_.zero_apply] at hu0
      linarith
    -- abbreviations
    set a := fderiv ℝ u z v
    set A := fderiv ℝ X z v
    set Bv := fderiv ℝ N z v
    set P := fderiv ℝ u₂ (orderedGraphNormalFoot (X z + u z • N z))
    set Q := fderiv ℝ u₁ (orderedGraphNormalFoot (X z))
    set c := N z 2 - P (orderedGraphNormalFoot (N z)) with hc
    have key : a * c = (P - Q) (orderedGraphNormalFoot A) +
        u z * (P (orderedGraphNormalFoot Bv) - Bv 2) := by
      simp only [map_add, map_smul, smul_eq_mul, Pi.add_apply, Pi.smul_apply] at identY
      rw [hc, _root_.sub_apply]
      linarith
    obtain ⟨n2lo, -, nfoot⟩ := ordered_graph_normal_up_spec (slope₁ _ (center z hz))
    rw [← normal z hz] at n2lo nfoot
    have hP := ordered_graph_normal_functional_half (slope₂ _ (inside z hz footY))
    have cge : 2 / 3 ≤ c := by
      have hle := (ContinuousLinearMap.le_opNorm P (orderedGraphNormalFoot (N z))).trans
        (mul_le_mul hP nfoot (norm_nonneg _) (by norm_num))
      have habs := (abs_le.mp ((Real.norm_eq_abs _).symm.le.trans hle)).2
      rw [hc]
      linarith
    -- the gradient gap at the two feet
    have γ0 : 0 ≤ γ := le_trans (norm_nonneg (fderiv ℝ u₂ (orderedGraphNormalFoot (X z)) -
      fderiv ℝ u₁ (orderedGraphNormalFoot (X z)))) (gap _ (center z hz))
    have H0 : 0 ≤ H := le_trans (norm_nonneg (fderiv ℝ (fderiv ℝ u₂)
      (orderedGraphNormalFoot (X z)))) (hessian _ (center z hz))
    have mvt := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fderiv ℝ u₂)
      (fun y hy => ((smooth₂ y (inside z hz hy)).fderiv_right (m := 1) (by simp)).differentiableAt
        (by simp))
      (fun y hy => hessian y (inside z hz hy)) (convex_closedBall _ ρ)
      (mem_closedBall_self hρ.le) footY
    have footDiff : orderedGraphNormalFoot (X z + u z • N z) - orderedGraphNormalFoot (X z) =
        u z • orderedGraphNormalFoot (N z) := by
      rw [map_add, map_smul, add_sub_cancel_left]
    rw [footDiff, norm_smul, Real.norm_eq_abs, abs_of_pos uz0] at mvt
    have hPQ : ‖P - Q‖ ≤ H * (u z * (N z 2 / 2)) + γ := by
      have split : P - Q = (P - fderiv ℝ u₂ (orderedGraphNormalFoot (X z))) +
          (fderiv ℝ u₂ (orderedGraphNormalFoot (X z)) - Q) := by abel
      rw [split]
      refine (norm_add_le _ _).trans (add_le_add ?_ (gap _ (center z hz)))
      exact mvt.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left nfoot uz0.le) H0)
    -- Euclidean lengths
    set EA := Real.sqrt (A ⬝ᵥ A)
    have EA0 : 0 ≤ EA := Real.sqrt_nonneg _
    have hEB : Real.sqrt (Bv ⬝ᵥ Bv) ≤ B * EA := by
      calc Real.sqrt (Bv ⬝ᵥ Bv) ≤ Real.sqrt (B ^ 2 * (A ⬝ᵥ A)) :=
            Real.sqrt_le_sqrt (curvature z hz v)
        _ = B * EA := by rw [Real.sqrt_mul (sq_nonneg B), Real.sqrt_sq hB]
    have t1 : |(P - Q) (orderedGraphNormalFoot A)| ≤ (H * (u z * (N z 2 / 2)) + γ) * EA := by
      rw [← Real.norm_eq_abs]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul hPQ (ordered_graph_normal_foot_norm A) (norm_nonneg _)
          (add_nonneg (mul_nonneg H0 (mul_nonneg uz0.le (by linarith))) γ0))
    have t2 : |P (orderedGraphNormalFoot Bv) - Bv 2| ≤ 3 / 2 * (B * EA) := by
      have p1 : |P (orderedGraphNormalFoot Bv)| ≤ 1 / 2 * Real.sqrt (Bv ⬝ᵥ Bv) := by
        rw [← Real.norm_eq_abs]
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul hP (ordered_graph_normal_foot_norm Bv) (norm_nonneg _) (by norm_num))
      have p2 := ordered_graph_normal_height_le Bv
      calc |P (orderedGraphNormalFoot Bv) - Bv 2| ≤ |P (orderedGraphNormalFoot Bv)| + |Bv 2| :=
            abs_sub _ _
        _ ≤ 1 / 2 * Real.sqrt (Bv ⬝ᵥ Bv) + Real.sqrt (Bv ⬝ᵥ Bv) := add_le_add p1 p2
        _ ≤ 3 / 2 * (B * EA) := by linarith
    have total : |a| * c ≤ (H * (u z * (N z 2 / 2)) + γ) * EA + u z * (3 / 2 * (B * EA)) := by
      have ha : |a| * c = |a * c| := by rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < c)]
      rw [ha, key]
      refine (abs_add_le _ _).trans (add_le_add t1 ?_)
      rw [abs_mul, abs_of_pos uz0]
      exact mul_le_mul_of_nonneg_left t2 uz0.le
    have n2le : N z 2 / 2 ≤ 1 / 2 := by
      obtain ⟨-, n2hi', -⟩ := ordered_graph_normal_up_spec (slope₁ _ (center z hz))
      rw [← normal z hz] at n2hi'
      linarith
    have us : u z ≤ 3 / 2 * s := by
      have d1 := thin _ (center z hz)
      linarith
    have m1 : H * (u z * (N z 2 / 2)) * EA ≤ H * (3 / 4 * s) * EA := by
      apply mul_le_mul_of_nonneg_right _ EA0
      apply mul_le_mul_of_nonneg_left _ H0
      nlinarith
    have m2 : u z * (3 / 2 * (B * EA)) ≤ 3 / 2 * s * (3 / 2 * (B * EA)) :=
      mul_le_mul_of_nonneg_right us (by positivity)
    have m3 : |a| * (2 / 3) ≤ |a| * c := mul_le_mul_of_nonneg_left cge (abs_nonneg a)
    have p1 : 0 ≤ H * s * EA := mul_nonneg (mul_nonneg H0 hs.le) EA0
    have p2 : 0 ≤ B * s * EA := mul_nonneg (mul_nonneg hB hs.le) EA0
    have p3 : 0 ≤ γ * EA := mul_nonneg γ0 EA0
    nlinarith
  · -- minimality: the normal graph is a reparametrization of the graph of `u₂`
    have smoothY : ContDiffAt ℝ ∞ (fun y => X y + u y • N y) z :=
      (smoothX z hz).add ((smoothU z hz).smul (smoothN z hz))
    have footY : orderedGraphNormalFoot (X z + u z • N z) ∈ D := by
      apply inside z hz
      rw [normal z hz]
      exact ordered_graph_normal_line_foot_mem (slope₁ _ (center z hz))
        (by rw [abs_of_pos uz0]; exact uzρ.le)
    have germ : (fun y => X y + u y • N y) =ᶠ[𝓝 z]
        euclideanGraph u₂ ∘ (orderedGraphNormalFoot ∘ fun y => X y + u y • N y) := by
      filter_upwards [openΩ.mem_nhds hz] with y hy
      funext j
      fin_cases j
      · show (X y + u y • N y) 0 = (orderedGraphNormalFoot (X y + u y • N y)).re
        rw [ordered_graph_normal_foot_re]
      · show (X y + u y • N y) 1 = (orderedGraphNormalFoot (X y + u y • N y)).im
        rw [ordered_graph_normal_foot_im]
      · show (X y + u y • N y) 2 = u₂ (orderedGraphNormalFoot (X y + u y • N y))
        exact graphEq y hy
    rw [coordinateMeanCurvature_congr germ]
    have hG : ContDiffAt ℝ 2 (euclideanGraph u₂)
        ((orderedGraphNormalFoot ∘ fun y => X y + u y • N y) z) :=
      euclideanGraph_contDiffAt ((smooth₂ _ footY).of_le (by simp))
    have hf : ContDiffAt ℝ 2 (orderedGraphNormalFoot ∘ fun y => X y + u y • N y) z :=
      (orderedGraphNormalFoot.contDiff.contDiffAt.comp z smoothY).of_le (by simp)
    have hm : coordinateMeanCurvature (euclideanGraph u₂)
        ((orderedGraphNormalFoot ∘ fun y => X y + u y • N y) z) = 0 :=
      (euclideanGraph_zero_mean_curvature_iff ((smooth₂ _ footY).of_le (by simp))).mpr
        (minimal₂ _ footY)
    exact minimal_surface_reparametrization hG hf hm


/-! ## Conformal charts: the input of the normal-graph equation and of `½`-stability -/

/-- Differentiating `X₂ = u₁ ∘ foot ∘ X`: the chart is tangent to the graph of `u₁`. -/
theorem ordered_graph_normal_chart_tangent {u₁ : ℂ → ℝ} {X : ℂ → Fin 3 → ℝ} {Ω : Set ℂ}
    (openΩ : IsOpen Ω) (onGraph : ∀ z ∈ Ω, X z 2 = u₁ (orderedGraphNormalFoot (X z)))
    {z : ℂ} (hz : z ∈ Ω) (dX : DifferentiableAt ℝ X z)
    (du : DifferentiableAt ℝ u₁ (orderedGraphNormalFoot (X z))) (v : ℂ) :
    fderiv ℝ X z v 2 =
      fderiv ℝ u₁ (orderedGraphNormalFoot (X z)) (orderedGraphNormalFoot (fderiv ℝ X z v)) := by
  have hF := ((ContinuousLinearMap.proj 2 : (Fin 3 → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp z
    dX.hasFDerivAt).sub (du.hasFDerivAt.comp z
      (orderedGraphNormalFoot.hasFDerivAt.comp z dX.hasFDerivAt))
  have hzero : (fun y => (ContinuousLinearMap.proj 2 : (Fin 3 → ℝ) →L[ℝ] ℝ) (X y) -
      u₁ (orderedGraphNormalFoot (X y))) =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [openΩ.mem_nhds hz] with y hy
    show X y 2 - u₁ (orderedGraphNormalFoot (X y)) = 0
    rw [onGraph y hy, sub_self]
  have h0 := (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) z).congr_of_eventuallyEq hzero
  have hu0 := congrArg (fun T : ℂ →L[ℝ] ℝ => T v) (hF.unique h0)
  simp only [_root_.sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, _root_.zero_apply] at hu0
  linarith

/-- Expansion of `|a x + b y|²`. -/
theorem ordered_graph_normal_dot_combination (a b : ℝ) (x y : Fin 3 → ℝ) :
    (a • x + b • y) ⬝ᵥ (a • x + b • y) =
      a ^ 2 * (x ⬝ᵥ x) + 2 * (a * b) * (x ⬝ᵥ y) + b ^ 2 * (y ⬝ᵥ y) := by
  simp only [dotProduct, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Cauchy–Schwarz: `|a x + b y|² ≤ (a² + b²)(|x|² + |y|²)`. -/
theorem ordered_graph_normal_dot_combination_le (a b : ℝ) (x y : Fin 3 → ℝ) :
    (a • x + b • y) ⬝ᵥ (a • x + b • y) ≤ (a ^ 2 + b ^ 2) * (x ⬝ᵥ x + y ⬝ᵥ y) := by
  simp only [dotProduct, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  nlinarith [sq_nonneg (b * x 0 - a * y 0), sq_nonneg (b * x 1 - a * y 1),
    sq_nonneg (b * x 2 - a * y 2)]

/-- A conformal chart stretches every direction by the conformal factor `g = |X_x|²`. -/
theorem ordered_graph_normal_chart_metric {X : ℂ → Fin 3 → ℝ} {z : ℂ}
    (analytic : AnalyticAt ℝ X z) (conformal : ConformalCoordinateDerivatives X z)
    (regular : Function.Injective (fderiv ℝ X z)) (v : ℂ) :
    fderiv ℝ X z v ⬝ᵥ fderiv ℝ X z v = (v.re ^ 2 + v.im ^ 2) * normalGraphChartMetric X z := by
  obtain ⟨-, -, AA, AB, -, -, -, -⟩ := harmonicChartNormal_data analytic conformal regular
  rw [real_linear_complex_expansion (fderiv ℝ X z) v, ordered_graph_normal_dot_combination]
  have a : fderiv ℝ X z 1 ⬝ᵥ fderiv ℝ X z 1 = normalGraphChartMetric X z := rfl
  have b : fderiv ℝ X z I ⬝ᵥ fderiv ℝ X z I = normalGraphChartMetric X z := AA.symm
  have c : fderiv ℝ X z 1 ⬝ᵥ fderiv ℝ X z I = 0 := AB
  rw [a, b, c]
  ring

/-- **The curvature bound in the chart normalization.** `|A|² = P/g ≤ B²` gives
`|dN(v)| ≤ B |dX(v)|` for the chart normal. -/
theorem ordered_graph_normal_chart_curvature {X : ℂ → Fin 3 → ℝ} {z : ℂ} {B : ℝ}
    (analytic : AnalyticAt ℝ X z) (conformal : ConformalCoordinateDerivatives X z)
    (regular : Function.Injective (fderiv ℝ X z))
    (curvature : jacobiPotentialDensity X z ≤ B ^ 2 * normalGraphChartMetric X z) (v : ℂ) :
    fderiv ℝ (harmonicChartNormal X) z v ⬝ᵥ fderiv ℝ (harmonicChartNormal X) z v ≤
      B ^ 2 * (fderiv ℝ X z v ⬝ᵥ fderiv ℝ X z v) := by
  rw [ordered_graph_normal_chart_metric analytic conformal regular v,
    real_linear_complex_expansion (fderiv ℝ (harmonicChartNormal X) z) v]
  have hN := ordered_graph_normal_dot_combination_le v.re v.im
    (fderiv ℝ (harmonicChartNormal X) z 1) (fderiv ℝ (harmonicChartNormal X) z I)
  have hP : fderiv ℝ (harmonicChartNormal X) z 1 ⬝ᵥ fderiv ℝ (harmonicChartNormal X) z 1 +
      fderiv ℝ (harmonicChartNormal X) z I ⬝ᵥ fderiv ℝ (harmonicChartNormal X) z I =
      jacobiPotentialDensity X z := rfl
  rw [hP] at hN
  calc _ ≤ (v.re ^ 2 + v.im ^ 2) * jacobiPotentialDensity X z := hN
    _ ≤ (v.re ^ 2 + v.im ^ 2) * (B ^ 2 * normalGraphChartMetric X z) :=
        mul_le_mul_of_nonneg_left curvature (by positivity)
    _ = B ^ 2 * ((v.re ^ 2 + v.im ^ 2) * normalGraphChartMetric X z) := by ring

/-- **The chart normal of a graph chart is the upward graph normal**, once it points up. -/
theorem ordered_graph_normal_chart_normal {u₁ : ℂ → ℝ} {X : ℂ → Fin 3 → ℝ} {Ω : Set ℂ}
    (openΩ : IsOpen Ω) (onGraph : ∀ z ∈ Ω, X z 2 = u₁ (orderedGraphNormalFoot (X z)))
    {z : ℂ} (hz : z ∈ Ω) (analytic : AnalyticAt ℝ X z)
    (conformal : ConformalCoordinateDerivatives X z) (regular : Function.Injective (fderiv ℝ X z))
    (du : DifferentiableAt ℝ u₁ (orderedGraphNormalFoot (X z)))
    (upward : 0 < harmonicChartNormal X z 2) :
    harmonicChartNormal X z = orderedGraphNormalUp u₁ (orderedGraphNormalFoot (X z)) := by
  obtain ⟨-, -, -, -, -, unit, perpA, perpB⟩ := harmonicChartNormal_data analytic conformal regular
  have tangent := ordered_graph_normal_chart_tangent openΩ onGraph hz analytic.differentiableAt du
  obtain ⟨up0, up1, up2⟩ := ordered_graph_normal_up_apply u₁ (orderedGraphNormalFoot (X z))
  have W2 := graphAreaWeight_sq (fderiv ℝ u₁ (orderedGraphNormalFoot (X z)) 1)
    (fderiv ℝ u₁ (orderedGraphNormalFoot (X z)) I)
  have Wpos := graphAreaWeight_pos (fderiv ℝ u₁ (orderedGraphNormalFoot (X z)) 1)
    (fderiv ℝ u₁ (orderedGraphNormalFoot (X z)) I)
  set N := harmonicChartNormal X z with hN
  set w := orderedGraphNormalFoot (X z) with hw
  set p := fderiv ℝ u₁ w 1 with hp
  set q := fderiv ℝ u₁ w I with hq
  set W := graphAreaWeight p q with hW
  -- `N ⟂ dX(v)` for every `v`
  have perpV (v : ℂ) : N ⬝ᵥ fderiv ℝ X z v = 0 := by
    have a1 : N ⬝ᵥ fderiv ℝ X z 1 = 0 := perpA
    have a2 : N ⬝ᵥ fderiv ℝ X z I = 0 := perpB
    rw [real_linear_complex_expansion (fderiv ℝ X z) v, dotProduct_add, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, a1, a2]
    ring
  have ell (v : ℂ) : (N 0 + p * N 2) * (orderedGraphNormalFoot (fderiv ℝ X z v)).re +
      (N 1 + q * N 2) * (orderedGraphNormalFoot (fderiv ℝ X z v)).im = 0 := by
    have h := perpV v
    have t := tangent v
    rw [real_linear_complex_expansion (fderiv ℝ u₁ w) (orderedGraphNormalFoot (fderiv ℝ X z v)),
      smul_eq_mul, smul_eq_mul, ordered_graph_normal_foot_re, ordered_graph_normal_foot_im] at t
    rw [ordered_graph_normal_foot_re, ordered_graph_normal_foot_im]
    simp only [dotProduct, Fin.sum_univ_three] at h
    rw [t] at h
    linear_combination h
  -- the horizontal part of `dX` is onto
  let T : ℂ →L[ℝ] ℂ := orderedGraphNormalFoot.comp (fderiv ℝ X z)
  have Tinj : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).mpr fun v hv => regular ?_
    have hv' : orderedGraphNormalFoot (fderiv ℝ X z v) = 0 := hv
    have h0 : fderiv ℝ X z v 0 = 0 := by
      have h := congrArg Complex.re hv'
      rwa [ordered_graph_normal_foot_re, Complex.zero_re] at h
    have h1 : fderiv ℝ X z v 1 = 0 := by
      have h := congrArg Complex.im hv'
      rwa [ordered_graph_normal_foot_im, Complex.zero_im] at h
    have h2 : fderiv ℝ X z v 2 = 0 := by rw [tangent v, hv', map_zero]
    rw [map_zero]
    funext j
    fin_cases j
    · exact h0
    · exact h1
    · exact h2
  have Tsurj : Function.Surjective T :=
    (LinearMap.injective_iff_surjective (f := (T : ℂ →ₗ[ℝ] ℂ))).mp Tinj
  obtain ⟨v₁, hv₁⟩ := Tsurj 1
  obtain ⟨v₂, hv₂⟩ := Tsurj I
  have e1 : N 0 + p * N 2 = 0 := by
    have h := ell v₁
    have hv : orderedGraphNormalFoot (fderiv ℝ X z v₁) = 1 := hv₁
    rw [hv, Complex.one_re, Complex.one_im] at h
    linarith
  have e2 : N 1 + q * N 2 = 0 := by
    have h := ell v₂
    have hv : orderedGraphNormalFoot (fderiv ℝ X z v₂) = I := hv₂
    rw [hv, Complex.I_re, Complex.I_im] at h
    linarith
  have n0 : N 0 = -(p * N 2) := by linarith
  have n1 : N 1 = -(q * N 2) := by linarith
  have unit' : N 0 ^ 2 + N 1 ^ 2 + N 2 ^ 2 = 1 := by
    rw [← ordered_graph_normal_dot_self]
    exact unit
  have sq1 : (N 2 * W) ^ 2 = 1 := by
    calc (N 2 * W) ^ 2 = N 2 ^ 2 * W ^ 2 := by ring
      _ = N 2 ^ 2 * (1 + p ^ 2 + q ^ 2) := by rw [W2]
      _ = N 0 ^ 2 + N 1 ^ 2 + N 2 ^ 2 := by rw [n0, n1]; ring
      _ = 1 := unit'
  have pos : 0 < N 2 * W := mul_pos upward Wpos
  have one : N 2 * W = 1 := le_antisymm (by nlinarith) (by nlinarith)
  have n2 : N 2 = W⁻¹ := eq_inv_of_mul_eq_one_left one
  funext j
  fin_cases j
  · show N 0 = orderedGraphNormalUp u₁ w 0
    rw [up0, n0, n2]
    ring
  · show N 1 = orderedGraphNormalUp u₁ w 1
    rw [up1, n1, n2]
    ring
  · show N 2 = orderedGraphNormalUp u₁ w 2
    rw [up2, n2]

/-- **The smallness `|u||A| + |∇u| ≤ ...` in the chart normalization.** -/
theorem ordered_graph_normal_chart_small {X : ℂ → Fin 3 → ℝ} {u : ℂ → ℝ} {z : ℂ} {B ε t : ℝ}
    (analytic : AnalyticAt ℝ X z) (conformal : ConformalCoordinateDerivatives X z)
    (regular : Function.Injective (fderiv ℝ X z))
    (curvature : jacobiPotentialDensity X z ≤ B ^ 2 * normalGraphChartMetric X z)
    (hB : 0 ≤ B) (hε : 0 ≤ ε) (hu : |u z| ≤ t)
    (slope : ∀ v, |fderiv ℝ u z v| ≤ ε * Real.sqrt (fderiv ℝ X z v ⬝ᵥ fderiv ℝ X z v)) :
    |u z| * Real.sqrt (jacobiPotentialDensity X z / normalGraphChartMetric X z) +
      Real.sqrt (((fderiv ℝ u z 1) ^ 2 + (fderiv ℝ u z I) ^ 2) / normalGraphChartMetric X z) ≤
      t * B + ε := by
  obtain ⟨-, gpos, -, -, -, -, -, -⟩ := harmonicChartNormal_data analytic conformal regular
  have g0 : 0 < normalGraphChartMetric X z := gpos
  have hA : Real.sqrt (jacobiPotentialDensity X z / normalGraphChartMetric X z) ≤ B := by
    rw [Real.sqrt_le_left hB, div_le_iff₀ g0]
    exact curvature
  have t0 : 0 ≤ t := (abs_nonneg _).trans hu
  have term1 : |u z| * Real.sqrt (jacobiPotentialDensity X z / normalGraphChartMetric X z) ≤
      t * B := mul_le_mul hu hA (Real.sqrt_nonneg _) t0
  have S0 : 0 ≤ (fderiv ℝ u z 1) ^ 2 + (fderiv ℝ u z I) ^ 2 := by positivity
  let v : ℂ := ⟨fderiv ℝ u z 1, fderiv ℝ u z I⟩
  have hv : fderiv ℝ u z v = (fderiv ℝ u z 1) ^ 2 + (fderiv ℝ u z I) ^ 2 := by
    rw [real_linear_complex_expansion (fderiv ℝ u z) v, smul_eq_mul, smul_eq_mul]
    show fderiv ℝ u z 1 * fderiv ℝ u z 1 + fderiv ℝ u z I * fderiv ℝ u z I = _
    ring
  have hXv : fderiv ℝ X z v ⬝ᵥ fderiv ℝ X z v =
      ((fderiv ℝ u z 1) ^ 2 + (fderiv ℝ u z I) ^ 2) * normalGraphChartMetric X z :=
    ordered_graph_normal_chart_metric analytic conformal regular v
  have key := slope v
  rw [hv, hXv, abs_of_nonneg S0, Real.sqrt_mul S0] at key
  have hroot : Real.sqrt ((fderiv ℝ u z 1) ^ 2 + (fderiv ℝ u z I) ^ 2) ≤
      ε * Real.sqrt (normalGraphChartMetric X z) := by
    rcases eq_or_lt_of_le (Real.sqrt_nonneg ((fderiv ℝ u z 1) ^ 2 + (fderiv ℝ u z I) ^ 2))
      with h | h
    · rw [← h]
      exact mul_nonneg hε (Real.sqrt_nonneg _)
    · have hSS := Real.mul_self_sqrt S0
      apply le_of_mul_le_mul_left _ h
      rw [hSS]
      linarith [key]
  have term2 : Real.sqrt (((fderiv ℝ u z 1) ^ 2 + (fderiv ℝ u z I) ^ 2) /
      normalGraphChartMetric X z) ≤ ε := by
    rw [Real.sqrt_div S0, div_le_iff₀ (Real.sqrt_pos.mpr g0)]
    exact hroot
  linarith

/-- **Ordered minimal graphs give a positive small solution of the normal-graph minimal
equation over a conformal chart of the lower graph** (CM I Lemma II.2.10 / Prop. II.2.12
input, CM II Lemma 2.4). For a regular harmonic conformal chart `X` of the graph of `u₁`
with upward normal and `|A|² = P/g ≤ B²`: the function `u` of `ordered_graph_normal_solution`
satisfies exactly the hypotheses of `normal_graph_minimal_divergence_form` and
`positive_normal_graph_half_stable`, with `0 < u ≤ 3s/2`. -/
theorem ordered_graph_normal_chart_solution {u₁ u₂ : ℂ → ℝ} {D : Set ℂ}
    (diff₁ : ∀ w ∈ D, DifferentiableAt ℝ u₁ w) (smooth₂ : ∀ w ∈ D, ContDiffAt ℝ ∞ u₂ w)
    (minimal₂ : ∀ w ∈ D, MinimalGraphEquation u₂ w)
    (slope₁ : ∀ w ∈ D, fderiv ℝ u₁ w 1 ^ 2 + fderiv ℝ u₁ w I ^ 2 ≤ 1 / 4)
    (slope₂ : ∀ w ∈ D, fderiv ℝ u₂ w 1 ^ 2 + fderiv ℝ u₂ w I ^ 2 ≤ 1 / 4)
    (ordered : ∀ w ∈ D, u₁ w < u₂ w)
    {s γ H B ρ : ℝ} (hs : 0 < s) (thin : ∀ w ∈ D, u₂ w - u₁ w ≤ s)
    (gap : ∀ w ∈ D, ‖fderiv ℝ u₂ w - fderiv ℝ u₁ w‖ ≤ γ)
    (hessian : ∀ w ∈ D, ‖fderiv ℝ (fderiv ℝ u₂) w‖ ≤ H) (room : 2 * s ≤ ρ) (hB : 0 ≤ B)
    (small : 2 * γ + 2 * H * s + 6 * B * s ≤ 1 / 100)
    {X : ℂ → Fin 3 → ℝ} {Ω : Set ℂ} (openΩ : IsOpen Ω)
    (harmonic : ∀ z ∈ Ω, ∀ j, HarmonicAt (fun w => X w j) z)
    (conformal : ∀ z ∈ Ω, ConformalCoordinateDerivatives X z)
    (regularX : ∀ z ∈ Ω, Function.Injective (fderiv ℝ X z))
    (onGraph : ∀ z ∈ Ω, X z 2 = u₁ (orderedGraphNormalFoot (X z)))
    (upward : ∀ z ∈ Ω, 0 < harmonicChartNormal X z 2)
    (inside : ∀ z ∈ Ω, closedBall (orderedGraphNormalFoot (X z)) ρ ⊆ D)
    (curvature : ∀ z ∈ Ω, jacobiPotentialDensity X z ≤ B ^ 2 * normalGraphChartMetric X z) :
    ∃ u : ℂ → ℝ, ContDiffOn ℝ ∞ u Ω ∧ (∀ z ∈ Ω, 0 < u z) ∧
      (∀ z ∈ Ω,
        4 / 5 * (u₂ (orderedGraphNormalFoot (X z)) - u₁ (orderedGraphNormalFoot (X z))) ≤ u z ∧
        u z ≤ 3 / 2 * (u₂ (orderedGraphNormalFoot (X z)) - u₁ (orderedGraphNormalFoot (X z)))) ∧
      (∀ z ∈ Ω, (X z + u z • harmonicChartNormal X z) 2 =
        u₂ (orderedGraphNormalFoot (X z + u z • harmonicChartNormal X z))) ∧
      (∀ z ∈ Ω, |u z| * Real.sqrt (jacobiPotentialDensity X z / normalGraphChartMetric X z) +
        Real.sqrt (((fderiv ℝ u z 1) ^ 2 + (fderiv ℝ u z I) ^ 2) / normalGraphChartMetric X z) ≤
          1 / 100) ∧
      (∀ z ∈ Ω, coordinateMeanCurvature (fun w => X w + u w • harmonicChartNormal X w) z = 0) := by
  have analytic (z : ℂ) (hz : z ∈ Ω) : AnalyticAt ℝ X z :=
    analyticAt_pi_iff.mpr fun j => _root_.HarmonicAt.analyticAt (harmonic z hz j)
  have center (z : ℂ) (hz : z ∈ Ω) : orderedGraphNormalFoot (X z) ∈ D :=
    inside z hz (mem_closedBall_self (by linarith))
  obtain ⟨u, hu⟩ := ordered_graph_normal_solution diff₁ smooth₂ minimal₂ slope₁ slope₂ ordered hs
    thin gap hessian room hB openΩ (fun z hz => (analytic z hz).contDiffAt)
    (fun z hz => (harmonicChartNormal_data (analytic z hz) (conformal z hz)
      (regularX z hz)).1.contDiffAt) onGraph
    (fun z hz => ordered_graph_normal_chart_normal openΩ onGraph hz (analytic z hz)
      (conformal z hz) (regularX z hz) (diff₁ _ (center z hz)) (upward z hz)) inside
    (fun z hz v => ordered_graph_normal_chart_curvature (analytic z hz) (conformal z hz)
      (regularX z hz) (curvature z hz) v)
  refine ⟨u, fun z hz => (hu z hz).1.contDiffWithinAt, fun z hz => ?_,
    fun z hz => ⟨(hu z hz).2.1, (hu z hz).2.2.1⟩, fun z hz => (hu z hz).2.2.2.1, fun z hz => ?_,
    fun z hz => (hu z hz).2.2.2.2.2⟩
  · have d0 := sub_pos.mpr (ordered _ (center z hz))
    linarith [(hu z hz).2.1]
  · obtain ⟨-, lo, hi, -, slope, -⟩ := hu z hz
    have d0 := sub_pos.mpr (ordered _ (center z hz))
    have d1 := thin _ (center z hz)
    have γ0 : 0 ≤ γ := le_trans (norm_nonneg (fderiv ℝ u₂ (orderedGraphNormalFoot (X z)) -
      fderiv ℝ u₁ (orderedGraphNormalFoot (X z)))) (gap _ (center z hz))
    have H0 : 0 ≤ H := le_trans (norm_nonneg (fderiv ℝ (fderiv ℝ u₂)
      (orderedGraphNormalFoot (X z)))) (hessian _ (center z hz))
    have hε : 0 ≤ 2 * γ + 2 * H * s + 4 * B * s := by positivity
    have habs : |u z| ≤ 3 / 2 * s := by
      rw [abs_of_pos (by linarith)]
      linarith
    have h := ordered_graph_normal_chart_small (analytic z hz) (conformal z hz) (regularX z hz)
      (curvature z hz) hB hε habs slope
    nlinarith

/-- **`½`-stability of the lower sheet** (CM II Lemma 2.6, CM I Lemma II.2.10): the chart
of the lower graph is `½`-stable, `∫ |∇φ|² ≥ ½ ∫ P φ²` for every test function supported
in `Ω`. -/
theorem ordered_graph_normal_half_stable {u₁ u₂ : ℂ → ℝ} {D : Set ℂ}
    (diff₁ : ∀ w ∈ D, DifferentiableAt ℝ u₁ w) (smooth₂ : ∀ w ∈ D, ContDiffAt ℝ ∞ u₂ w)
    (minimal₂ : ∀ w ∈ D, MinimalGraphEquation u₂ w)
    (slope₁ : ∀ w ∈ D, fderiv ℝ u₁ w 1 ^ 2 + fderiv ℝ u₁ w I ^ 2 ≤ 1 / 4)
    (slope₂ : ∀ w ∈ D, fderiv ℝ u₂ w 1 ^ 2 + fderiv ℝ u₂ w I ^ 2 ≤ 1 / 4)
    (ordered : ∀ w ∈ D, u₁ w < u₂ w)
    {s γ H B ρ : ℝ} (hs : 0 < s) (thin : ∀ w ∈ D, u₂ w - u₁ w ≤ s)
    (gap : ∀ w ∈ D, ‖fderiv ℝ u₂ w - fderiv ℝ u₁ w‖ ≤ γ)
    (hessian : ∀ w ∈ D, ‖fderiv ℝ (fderiv ℝ u₂) w‖ ≤ H) (room : 2 * s ≤ ρ) (hB : 0 ≤ B)
    (small : 2 * γ + 2 * H * s + 6 * B * s ≤ 1 / 100)
    {X : ℂ → Fin 3 → ℝ} {Ω : Set ℂ} (openΩ : IsOpen Ω)
    (harmonic : ∀ z ∈ Ω, ∀ j, HarmonicAt (fun w => X w j) z)
    (conformal : ∀ z ∈ Ω, ConformalCoordinateDerivatives X z)
    (regularX : ∀ z ∈ Ω, Function.Injective (fderiv ℝ X z))
    (onGraph : ∀ z ∈ Ω, X z 2 = u₁ (orderedGraphNormalFoot (X z)))
    (upward : ∀ z ∈ Ω, 0 < harmonicChartNormal X z 2)
    (inside : ∀ z ∈ Ω, closedBall (orderedGraphNormalFoot (X z)) ρ ⊆ D)
    (curvature : ∀ z ∈ Ω, jacobiPotentialDensity X z ≤ B ^ 2 * normalGraphChartMetric X z)
    {φ : ℂ → ℝ} (smoothφ : ContDiff ℝ ∞ φ) (compactφ : HasCompactSupport φ)
    (supportφ : tsupport φ ⊆ Ω) :
    0 ≤ ∫ z, (fderiv ℝ φ z 1) ^ 2 + (fderiv ℝ φ z I) ^ 2 -
      1 / 2 * jacobiPotentialDensity X z * φ z ^ 2 := by
  obtain ⟨u, smoothU, positive, -, -, smallU, minimal⟩ := ordered_graph_normal_chart_solution
    diff₁ smooth₂ minimal₂ slope₁ slope₂ ordered hs thin gap hessian room hB small openΩ harmonic
    conformal regularX onGraph upward inside curvature
  exact positive_normal_graph_half_stable openΩ harmonic conformal regularX smoothU positive
    smallU minimal smoothφ compactφ supportφ

/-- **The divergence form of the normal-graph equation for ordered graphs** (CM I
Lemma II.2.10 / CM II Lemma 2.4): the solution of `ordered_graph_normal_chart_solution`
satisfies the weak equation of `normal_graph_minimal_divergence_form`. -/
theorem ordered_graph_normal_divergence_form {u₁ u₂ : ℂ → ℝ} {D : Set ℂ}
    (diff₁ : ∀ w ∈ D, DifferentiableAt ℝ u₁ w) (smooth₂ : ∀ w ∈ D, ContDiffAt ℝ ∞ u₂ w)
    (minimal₂ : ∀ w ∈ D, MinimalGraphEquation u₂ w)
    (slope₁ : ∀ w ∈ D, fderiv ℝ u₁ w 1 ^ 2 + fderiv ℝ u₁ w I ^ 2 ≤ 1 / 4)
    (slope₂ : ∀ w ∈ D, fderiv ℝ u₂ w 1 ^ 2 + fderiv ℝ u₂ w I ^ 2 ≤ 1 / 4)
    (ordered : ∀ w ∈ D, u₁ w < u₂ w)
    {s γ H B ρ : ℝ} (hs : 0 < s) (thin : ∀ w ∈ D, u₂ w - u₁ w ≤ s)
    (gap : ∀ w ∈ D, ‖fderiv ℝ u₂ w - fderiv ℝ u₁ w‖ ≤ γ)
    (hessian : ∀ w ∈ D, ‖fderiv ℝ (fderiv ℝ u₂) w‖ ≤ H) (room : 2 * s ≤ ρ) (hB : 0 ≤ B)
    (small : 2 * γ + 2 * H * s + 6 * B * s ≤ 1 / 100)
    {X : ℂ → Fin 3 → ℝ} {Ω : Set ℂ} (openΩ : IsOpen Ω)
    (harmonic : ∀ z ∈ Ω, ∀ j, HarmonicAt (fun w => X w j) z)
    (conformal : ∀ z ∈ Ω, ConformalCoordinateDerivatives X z)
    (regularX : ∀ z ∈ Ω, Function.Injective (fderiv ℝ X z))
    (onGraph : ∀ z ∈ Ω, X z 2 = u₁ (orderedGraphNormalFoot (X z)))
    (upward : ∀ z ∈ Ω, 0 < harmonicChartNormal X z 2)
    (inside : ∀ z ∈ Ω, closedBall (orderedGraphNormalFoot (X z)) ρ ⊆ D)
    (curvature : ∀ z ∈ Ω, jacobiPotentialDensity X z ≤ B ^ 2 * normalGraphChartMetric X z) :
    ∃ u : ℂ → ℝ, ContDiffOn ℝ ∞ u Ω ∧ (∀ z ∈ Ω, 0 < u z) ∧
      ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ z,fderiv ℝ φ z 1*((1+normalGraphCoeffXX (normalGraphChartMetric X z)
          (normalGraphChartShapeB X z) (normalGraphChartShapeC X z) (u z) (fderiv ℝ u z 1)
          (fderiv ℝ u z I))*fderiv ℝ u z 1+normalGraphCoeffXY (normalGraphChartMetric X z)
          (normalGraphChartShapeB X z) (normalGraphChartShapeC X z) (u z) (fderiv ℝ u z 1)
          (fderiv ℝ u z I)*fderiv ℝ u z I)+
      fderiv ℝ φ z I*(normalGraphCoeffXY (normalGraphChartMetric X z)
          (normalGraphChartShapeB X z) (normalGraphChartShapeC X z) (u z) (fderiv ℝ u z 1)
          (fderiv ℝ u z I)*fderiv ℝ u z 1+(1+normalGraphCoeffYY (normalGraphChartMetric X z)
          (normalGraphChartShapeB X z) (normalGraphChartShapeC X z) (u z) (fderiv ℝ u z 1)
          (fderiv ℝ u z I))*fderiv ℝ u z I)+
      φ z*(-jacobiPotentialDensity X z*u z+
        (normalGraphDriftX (normalGraphChartMetric X z) (normalGraphChartShapeB X z)
            (normalGraphChartShapeC X z) (u z) (fderiv ℝ u z 1) (fderiv ℝ u z I)*fderiv ℝ u z 1+
          normalGraphDriftY (normalGraphChartMetric X z) (normalGraphChartShapeB X z)
            (normalGraphChartShapeC X z) (u z) (fderiv ℝ u z 1) (fderiv ℝ u z I)*fderiv ℝ u z I)+
        normalGraphPotentialError (normalGraphChartMetric X z) (normalGraphChartShapeB X z)
            (normalGraphChartShapeC X z) (u z) (fderiv ℝ u z 1) (fderiv ℝ u z I)*
          jacobiPotentialDensity X z*u z))=0 := by
  obtain ⟨u, smoothU, positive, -, -, smallU, minimal⟩ := ordered_graph_normal_chart_solution
    diff₁ smooth₂ minimal₂ slope₁ slope₂ ordered hs thin gap hessian room hB small openΩ harmonic
    conformal regularX onGraph upward inside curvature
  exact ⟨u, smoothU, positive, fun φ hφ compact support =>
    normal_graph_minimal_divergence_form openΩ harmonic conformal regularX smoothU smallU minimal
      hφ compact support⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.ordered_graph_normal_line_increment
#print axioms TwoAxisHelicoid.ordered_graph_normal_line_root
#print axioms TwoAxisHelicoid.ordered_graph_normal_line_unique
#print axioms TwoAxisHelicoid.ordered_graph_normal_solution
#print axioms TwoAxisHelicoid.ordered_graph_normal_chart_normal
#print axioms TwoAxisHelicoid.ordered_graph_normal_chart_curvature
#print axioms TwoAxisHelicoid.ordered_graph_normal_chart_small
#print axioms TwoAxisHelicoid.ordered_graph_normal_chart_solution
#print axioms TwoAxisHelicoid.ordered_graph_normal_half_stable
#print axioms TwoAxisHelicoid.ordered_graph_normal_divergence_form
