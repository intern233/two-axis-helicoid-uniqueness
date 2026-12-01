import TwoAxisHelicoid.MinimalGraphDivergenceDifference

/-!
# Universal Comparison Principle for Classical Minimal Graphs (`MinimalGraphComparison`)

Proves `minimal_graph_strict_comparison_ball`: for ANY two continuous functions `u₁, u₂` on a
closed disk `closedBall c R` (`R > 0`) that are `C²` and satisfy `MinimalGraphEquation` on
`ball c R` — with **no a priori gradient bound** on either `u₁` or `u₂` — if `u₁ z < u₂ z` on
`sphere c R`, then `u₁ z < u₂ z` on all of `ball c R`.

Proof: if `t* := inf_{closedBall c R} (u₂ - u₁) ≤ 0`, the minimum set
`E := {z ∈ ball c R | u₂ z - u₁ z = t*}` is nonempty and relatively closed in `ball c R`. At any
`z* ∈ E`, `∇u₁(z*) = ∇u₂(z*)`, so `minimalGraphDifferenceField u₁ u₂ z*` is strictly coercive with
constant `W(z*)⁻³ > 0`. By continuity of the difference coefficient at `z*`, `minimalGraphDifferenceField`
is uniformly elliptic and bounded on a small ball `ball z* ρ ⊆ ball c R`; applying
`minimal_graph_difference_weak` + `planar_divergence_harnack` to `(u₂ - t* + ε) - u₁ > 0` and
letting `ε → 0⁺` shows `ball z* (ρ / 2) ⊆ E`. Hence `E` is clopen in `ball c R`, so `E = ball c R`,
contradicting `u₁ < u₂` on `sphere c R` by continuity.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Set Function Filter Metric Topology
open scoped Topology ContDiff Matrix

private lemma minimalGraphDifferenceCoefficient_diag_coercive (p q : ℝ) (ξ : Fin 2 → ℝ) :
    (1 / graphAreaWeight p q ^ 3) * (ξ 0 ^ 2 + ξ 1 ^ 2) ≤
      (minimalGraphDifferenceCoefficient p q p q *ᵥ ξ) ⬝ᵥ ξ := by
  set W : ℝ := graphAreaWeight p q
  have hW : 0 < W := graphAreaWeight_pos p q
  have hW2 : W ^ 2 = 1 + p ^ 2 + q ^ 2 := graphAreaWeight_sq p q
  have hD : minimalGraphDifferenceDenominator p q p q = 2 * W ^ 3 := by
    unfold minimalGraphDifferenceDenominator; change W * W * (W + W) = 2 * W ^ 3; ring
  have expand : (minimalGraphDifferenceCoefficient p q p q *ᵥ ξ) ⬝ᵥ ξ =
      1 / W * (ξ 0 ^ 2 + ξ 1 ^ 2) -
        1 / (2 * W ^ 3) * ((p * ξ 0 + q * ξ 1) * ((p + p) * ξ 0 + (q + q) * ξ 1)) := by
    rw [← hD]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, minimalGraphDifferenceCoefficient, W]
    ring
  rw [expand]
  have hW3 : 0 < W ^ 3 := pow_pos hW 3
  have hW0 : W ≠ 0 := hW.ne'
  have halg : 1 / W * (ξ 0 ^ 2 + ξ 1 ^ 2) -
      1 / (2 * W ^ 3) * ((p * ξ 0 + q * ξ 1) * ((p + p) * ξ 0 + (q + q) * ξ 1)) =
      (W ^ 2 * (ξ 0 ^ 2 + ξ 1 ^ 2) - (p * ξ 0 + q * ξ 1) ^ 2) / W ^ 3 := by
    field_simp; ring
  rw [halg, hW2, one_div, div_eq_mul_inv, mul_comm (W ^ 3)⁻¹]
  refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hW3.le)
  nlinarith only [sq_nonneg (p * ξ 1 - q * ξ 0)]

private lemma minimalGraphDifferenceField_continuousAt {u₁ u₂ : ℂ → ℝ} {z : ℂ}
    (hu₁ : ContDiffAt ℝ 2 u₁ z) (hu₂ : ContDiffAt ℝ 2 u₂ z) (i j : Fin 2) :
    ContinuousAt (fun y => minimalGraphDifferenceField u₁ u₂ y i j) z := by
  have hp₁ : ContinuousAt (fun y => fderiv ℝ u₁ y 1) z := (graphSlope_smooth hu₁ 1).continuousAt
  have hq₁ : ContinuousAt (fun y => fderiv ℝ u₁ y Complex.I) z := (graphSlope_smooth hu₁ Complex.I).continuousAt
  have hp₂ : ContinuousAt (fun y => fderiv ℝ u₂ y 1) z := (graphSlope_smooth hu₂ 1).continuousAt
  have hq₂ : ContinuousAt (fun y => fderiv ℝ u₂ y Complex.I) z := (graphSlope_smooth hu₂ Complex.I).continuousAt
  have hW₁ : ContinuousAt (fun y => graphAreaWeight (fderiv ℝ u₁ y 1) (fderiv ℝ u₁ y Complex.I)) z :=
    ((continuousAt_const.add (hp₁.pow 2)).add (hq₁.pow 2)).sqrt
  have hW₂ : ContinuousAt (fun y => graphAreaWeight (fderiv ℝ u₂ y 1) (fderiv ℝ u₂ y Complex.I)) z :=
    ((continuousAt_const.add (hp₂.pow 2)).add (hq₂.pow 2)).sqrt
  have hD : ContinuousAt (fun y => minimalGraphDifferenceDenominator (fderiv ℝ u₁ y 1)
      (fderiv ℝ u₁ y Complex.I) (fderiv ℝ u₂ y 1) (fderiv ℝ u₂ y Complex.I)) z :=
    (hW₁.mul hW₂).mul (hW₁.add hW₂)
  have hW₂_ne : graphAreaWeight (fderiv ℝ u₂ z 1) (fderiv ℝ u₂ z Complex.I) ≠ 0 :=
    (graphAreaWeight_pos _ _).ne'
  have hD_ne : minimalGraphDifferenceDenominator (fderiv ℝ u₁ z 1) (fderiv ℝ u₁ z Complex.I)
      (fderiv ℝ u₂ z 1) (fderiv ℝ u₂ z Complex.I) ≠ 0 :=
    (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (minimalGraphDifferenceDenominator_ge_two _ _ _ _)).ne'
  fin_cases i <;> fin_cases j
  · exact (continuousAt_const.div hW₂ hW₂_ne).sub ((hp₁.mul (hp₁.add hp₂)).div hD hD_ne)
  · exact ((hp₁.mul (hq₁.add hq₂)).div hD hD_ne).neg
  · exact ((hq₁.mul (hp₁.add hp₂)).div hD hD_ne).neg
  · exact (continuousAt_const.div hW₂ hW₂_ne).sub ((hq₁.mul (hq₁.add hq₂)).div hD hD_ne)

private lemma minimalGraphEquation_add_const {u : ℂ → ℝ} {c : ℝ} {z : ℂ}
    (hmin : MinimalGraphEquation u z) :
    MinimalGraphEquation (fun y => u y + c) z := by
  have hgs : ∀ d : ℂ, graphSlope (fun y => u y + c) d = graphSlope u d := fun d =>
    funext fun y => by simp only [graphSlope, fderiv_add_const]
  unfold MinimalGraphEquation at hmin ⊢
  simpa only [hgs] using hmin

private lemma minimalGraphDifferenceField_add_const (u₁ u₂ : ℂ → ℝ) (c : ℝ) :
    minimalGraphDifferenceField u₁ (fun y => u₂ y + c) = minimalGraphDifferenceField u₁ u₂ := by
  funext z i j
  have hfd_eq : (fderiv ℝ fun y => u₂ y + c) = fderiv ℝ u₂ := by
    funext y; exact fderiv_add_const c
  simp only [minimalGraphDifferenceField, hfd_eq]

private lemma minimal_graph_local_touch_open
    {u₁ u₂ : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U)
    (hu₁ : ∀ z ∈ U, ContDiffAt ℝ 2 u₁ z) (hu₂ : ∀ z ∈ U, ContDiffAt ℝ 2 u₂ z)
    (hm₁ : ∀ z ∈ U, MinimalGraphEquation u₁ z) (hm₂ : ∀ z ∈ U, MinimalGraphEquation u₂ z)
    {t : ℝ} (hge : ∀ z ∈ U, t ≤ u₂ z - u₁ z)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) (htouch : u₂ z₀ - u₁ z₀ = t) :
    ∃ r > 0, ball z₀ r ⊆ U ∧ ∀ z ∈ ball z₀ r, u₂ z - u₁ z = t := by
  -- At the interior minimum `z₀` of `u₂ - u₁`, `fderiv ℝ u₁ z₀ = fderiv ℝ u₂ z₀`.
  have hmin_at : IsLocalMin (fun y => u₂ y - u₁ y) z₀ := by
    filter_upwards [hU.mem_nhds hz₀] with y hy
    rw [htouch]; exact hge y hy
  have hfd0 : fderiv ℝ (fun y => u₂ y - u₁ y) z₀ = 0 := hmin_at.fderiv_eq_zero
  have hd₁ : DifferentiableAt ℝ u₁ z₀ := (hu₁ z₀ hz₀).differentiableAt two_ne_zero
  have hd₂ : DifferentiableAt ℝ u₂ z₀ := (hu₂ z₀ hz₀).differentiableAt two_ne_zero
  have hfd_eq : fderiv ℝ u₁ z₀ = fderiv ℝ u₂ z₀ := by
    have hsub := fderiv_fun_sub hd₂ hd₁
    rw [hfd0] at hsub
    exact (sub_eq_zero.mp hsub.symm).symm
  set p₀ : ℝ := fderiv ℝ u₁ z₀ 1
  set q₀ : ℝ := fderiv ℝ u₁ z₀ Complex.I
  set W₀ : ℝ := graphAreaWeight p₀ q₀
  have hW₀ : 0 < W₀ := graphAreaWeight_pos p₀ q₀
  have hW₀3 : 0 < W₀ ^ 3 := pow_pos hW₀ 3
  set lam : ℝ := 1 / (2 * W₀ ^ 3)
  have hlam : 0 < lam := by positivity
  set η : ℝ := 1 / (8 * W₀ ^ 3)
  have hη : 0 < η := by positivity
  -- Pick `r > 0` with `closedBall z₀ (2 * r) ⊆ U` and `|B y i j - B z₀ i j| ≤ η` on `ball z₀ (2 * r)`.
  have hcontB : ∀ i j : Fin 2, ContinuousAt (fun y => minimalGraphDifferenceField u₁ u₂ y i j) z₀ :=
    fun i j => minimalGraphDifferenceField_continuousAt (hu₁ z₀ hz₀) (hu₂ z₀ hz₀) i j
  have hev_ball : ∀ᶠ y in 𝓝 z₀,
      ∀ i j : Fin 2, |minimalGraphDifferenceField u₁ u₂ y i j - minimalGraphDifferenceField u₁ u₂ z₀ i j| ≤ η := by
    have h00 := (hcontB 0 0).eventually (Metric.ball_mem_nhds _ hη)
    have h01 := (hcontB 0 1).eventually (Metric.ball_mem_nhds _ hη)
    have h10 := (hcontB 1 0).eventually (Metric.ball_mem_nhds _ hη)
    have h11 := (hcontB 1 1).eventually (Metric.ball_mem_nhds _ hη)
    filter_upwards [h00, h01, h10, h11] with y hy00 hy01 hy10 hy11 i j
    fin_cases i <;> fin_cases j
    · exact (Real.dist_eq _ _ ▸ Metric.mem_ball.mp hy00).le
    · exact (Real.dist_eq _ _ ▸ Metric.mem_ball.mp hy01).le
    · exact (Real.dist_eq _ _ ▸ Metric.mem_ball.mp hy10).le
    · exact (Real.dist_eq _ _ ▸ Metric.mem_ball.mp hy11).le
  obtain ⟨ρ₀, hρ₀, hsub_U⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  obtain ⟨ρ₁, hρ₁, hsub_B⟩ := Metric.eventually_nhds_iff.mp hev_ball
  set ρ : ℝ := min (ρ₀ / 2) (ρ₁ / 2)
  have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
  have hcb_U : closedBall z₀ ρ ⊆ U := fun y hy => hsub_U (by
    rw [mem_closedBall] at hy; rw [mem_ball]; linarith [min_le_left (ρ₀ / 2) (ρ₁ / 2)])
  have hb_B : ∀ y ∈ ball z₀ ρ, ∀ i j : Fin 2,
      |minimalGraphDifferenceField u₁ u₂ y i j - minimalGraphDifferenceField u₁ u₂ z₀ i j| ≤ η :=
    fun y hy => hsub_B (by
      rw [mem_ball] at hy; linarith [min_le_right (ρ₀ / 2) (ρ₁ / 2)])
  set B₀ : Matrix (Fin 2) (Fin 2) ℝ := minimalGraphDifferenceField u₁ u₂ z₀
  set Λ : ℝ := max lam (|B₀ 0 0| + |B₀ 0 1| + |B₀ 1 0| + |B₀ 1 1| + η)
  have hlamΛ : lam ≤ Λ := le_max_left _ _
  have hcoerc : ∀ y ∈ ball z₀ ρ, ∀ ξ : Fin 2 → ℝ,
      lam * (ξ 0 ^ 2 + ξ 1 ^ 2) ≤ (minimalGraphDifferenceField u₁ u₂ y *ᵥ ξ) ⬝ᵥ ξ := by
    intro y hy ξ
    have hB0_eq : B₀ = minimalGraphDifferenceCoefficient p₀ q₀ p₀ q₀ := by
      simp only [B₀, minimalGraphDifferenceField, hfd_eq, p₀, q₀]
    have hdiag : (1 / W₀ ^ 3) * (ξ 0 ^ 2 + ξ 1 ^ 2) ≤ (B₀ *ᵥ ξ) ⬝ᵥ ξ := by
      rw [hB0_eq]; exact minimalGraphDifferenceCoefficient_diag_coercive p₀ q₀ ξ
    have hdiff : |(minimalGraphDifferenceField u₁ u₂ y *ᵥ ξ) ⬝ᵥ ξ - (B₀ *ᵥ ξ) ⬝ᵥ ξ| ≤
        2 * η * (ξ 0 ^ 2 + ξ 1 ^ 2) := by
      set d00 := minimalGraphDifferenceField u₁ u₂ y 0 0 - B₀ 0 0
      set d01 := minimalGraphDifferenceField u₁ u₂ y 0 1 - B₀ 0 1
      set d10 := minimalGraphDifferenceField u₁ u₂ y 1 0 - B₀ 1 0
      set d11 := minimalGraphDifferenceField u₁ u₂ y 1 1 - B₀ 1 1
      have hre : (minimalGraphDifferenceField u₁ u₂ y *ᵥ ξ) ⬝ᵥ ξ - (B₀ *ᵥ ξ) ⬝ᵥ ξ =
          d00 * (ξ 0 * ξ 0) + d01 * (ξ 0 * ξ 1) + d10 * (ξ 1 * ξ 0) + d11 * (ξ 1 * ξ 1) := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, d00, d01, d10, d11]; ring
      rw [hre]
      have b00 : |d00| ≤ η := hb_B y hy 0 0
      have b01 : |d01| ≤ η := hb_B y hy 0 1
      have b10 : |d10| ≤ η := hb_B y hy 1 0
      have b11 : |d11| ≤ η := hb_B y hy 1 1
      have t00 : |d00 * (ξ 0 * ξ 0)| ≤ η * (ξ 0 ^ 2) := by
        rw [abs_mul, ← sq, abs_of_nonneg (sq_nonneg (ξ 0))]; exact mul_le_mul_of_nonneg_right b00 (sq_nonneg _)
      have t11 : |d11 * (ξ 1 * ξ 1)| ≤ η * (ξ 1 ^ 2) := by
        rw [abs_mul, ← sq, abs_of_nonneg (sq_nonneg (ξ 1))]; exact mul_le_mul_of_nonneg_right b11 (sq_nonneg _)
      have hxy : |ξ 0 * ξ 1| ≤ (ξ 0 ^ 2 + ξ 1 ^ 2) / 2 := by
        rw [abs_le]; constructor <;> nlinarith only [sq_nonneg (ξ 0 + ξ 1), sq_nonneg (ξ 0 - ξ 1)]
      have t01 : |d01 * (ξ 0 * ξ 1)| ≤ η * ((ξ 0 ^ 2 + ξ 1 ^ 2) / 2) := by
        rw [abs_mul]; exact mul_le_mul b01 hxy (abs_nonneg _) hη.le
      have t10 : |d10 * (ξ 1 * ξ 0)| ≤ η * ((ξ 0 ^ 2 + ξ 1 ^ 2) / 2) := by
        rw [abs_mul, mul_comm (ξ 1) (ξ 0)]; exact mul_le_mul b10 hxy (abs_nonneg _) hη.le
      have htri1 := abs_add_le (d00 * (ξ 0 * ξ 0) + d01 * (ξ 0 * ξ 1) + d10 * (ξ 1 * ξ 0)) (d11 * (ξ 1 * ξ 1))
      have htri2 := abs_add_le (d00 * (ξ 0 * ξ 0) + d01 * (ξ 0 * ξ 1)) (d10 * (ξ 1 * ξ 0))
      have htri3 := abs_add_le (d00 * (ξ 0 * ξ 0)) (d01 * (ξ 0 * ξ 1))
      linarith only [htri1, htri2, htri3, t00, t01, t10, t11]
    have hlam_eq : (1 / W₀ ^ 3 - 2 * η) = 3 / (4 * W₀ ^ 3) := by dsimp [η]; field_simp; ring
    have hlow := (abs_le.mp hdiff).1
    have hnn : 0 ≤ ξ 0 ^ 2 + ξ 1 ^ 2 := by positivity
    have hgap : lam ≤ 1 / W₀ ^ 3 - 2 * η := by
      rw [hlam_eq]; dsimp only [lam]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith only [hW₀3]
    have hmul := mul_le_mul_of_nonneg_right hgap hnn
    linarith only [hdiag, hlow, hmul]
  have hbdd : ∀ y ∈ ball z₀ ρ, ∀ i j : Fin 2, |minimalGraphDifferenceField u₁ u₂ y i j| ≤ Λ := by
    intro y hy i j
    have h1 := abs_sub_le (minimalGraphDifferenceField u₁ u₂ y i j) (B₀ i j) 0
    simp only [sub_zero] at h1
    have h2 : |B₀ i j| ≤ |B₀ 0 0| + |B₀ 0 1| + |B₀ 1 0| + |B₀ 1 1| := by
      fin_cases i <;> fin_cases j <;>
        (dsimp only [Fin.zero_eta, Fin.mk_one];
          linarith only [abs_nonneg (B₀ 0 0), abs_nonneg (B₀ 0 1), abs_nonneg (B₀ 1 0), abs_nonneg (B₀ 1 1)])
    have h3 : |B₀ 0 0| + |B₀ 0 1| + |B₀ 1 0| + |B₀ 1 1| + η ≤ Λ := le_max_right _ _
    linarith only [h1, hb_B y hy i j, h2, h3]
  -- Apply `planar_divergence_harnack` to `(u₂ - t + ε) - u₁ > 0` for arbitrary `ε > 0`.
  refine ⟨ρ / 2, by positivity, (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans hcb_U, ?_⟩
  intro z hz
  have hge_z : t ≤ u₂ z - u₁ z := hge z (hcb_U (ball_subset_closedBall (ball_subset_ball (by linarith) hz)))
  by_contra hne
  have hpos : 0 < u₂ z - u₁ z - t := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exfalso; linarith only [hge_z, hlt]
    · linarith only [hgt]
  set C : ℝ := planarHarnackConstant lam Λ
  set ε : ℝ := (u₂ z - u₁ z - t) / (|C| + 2)
  have hε : 0 < ε := div_pos hpos (by linarith only [abs_nonneg C])
  let u₂' : ℂ → ℝ := fun y => u₂ y + (ε - t)
  have hu₂' : ∀ y ∈ U, ContDiffAt ℝ 2 u₂' y := fun y hy => (hu₂ y hy).add contDiffAt_const
  have hm₂' : ∀ y ∈ U, MinimalGraphEquation u₂' y := fun y hy =>
    minimalGraphEquation_add_const (hm₂ y hy)
  have hweak_all := minimal_graph_difference_weak hU hu₁ hu₂' hm₁ hm₂'
  rw [minimalGraphDifferenceField_add_const] at hweak_all
  have hweak_ball : IsPlanarDivergenceWeakSolution (minimalGraphDifferenceField u₁ u₂)
      (fun y => u₂' y - u₁ y) (ball z₀ ρ) := fun φ hφ hc hsupp =>
    hweak_all φ hφ hc (hsupp.trans (ball_subset_closedBall.trans hcb_U))
  have hharn := planar_divergence_harnack hU hρ hcb_U
    (minimalGraphDifferenceField_measurable u₁ u₂) hlam hlamΛ hcoerc hbdd
    (fun y hy => (((hu₂' y hy).sub (hu₁ y hy)).of_le (by norm_num)).contDiffWithinAt)
    (fun y hy => by
      have hyU := hcb_U (ball_subset_closedBall hy)
      have := hge y hyU
      dsimp only [u₂']; linarith only [this, hε])
    hweak_ball hz (mem_ball_self (by positivity))
  have hvz0 : u₂' z₀ - u₁ z₀ = ε := by dsimp only [u₂']; linarith only [htouch]
  have hvz : u₂' z - u₁ z = (u₂ z - u₁ z - t) + ε := by dsimp only [u₂']; ring
  rw [hvz0, hvz] at hharn
  have hC_le : C * ε ≤ |C| * ε := mul_le_mul_of_nonneg_right (le_abs_self C) hε.le
  have hmul_ε : (|C| + 2) * ε = u₂ z - u₁ z - t := by
    dsimp only [ε]; exact mul_div_cancel₀ _ (by linarith only [abs_nonneg C])
  linarith only [hharn, hC_le, hmul_ε, hε]

/-- **Universal Strict Comparison Principle for Classical Minimal Graphs on a Ball.**
No gradient bound is assumed on either `u₁` or `u₂`. -/
theorem minimal_graph_strict_comparison_ball
    {u₁ u₂ : ℂ → ℝ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hcont₁ : ContinuousOn u₁ (closedBall c R)) (hcont₂ : ContinuousOn u₂ (closedBall c R))
    (hsmooth₁ : ∀ z ∈ ball c R, ContDiffAt ℝ 2 u₁ z)
    (hsmooth₂ : ∀ z ∈ ball c R, ContDiffAt ℝ 2 u₂ z)
    (hmin₁ : ∀ z ∈ ball c R, MinimalGraphEquation u₁ z)
    (hmin₂ : ∀ z ∈ ball c R, MinimalGraphEquation u₂ z)
    (hbd : ∀ z ∈ sphere c R, u₁ z < u₂ z) :
    ∀ z ∈ ball c R, u₁ z < u₂ z := by
  have hcomp : IsCompact (closedBall c R) := isCompact_closedBall c R
  have hne : (closedBall c R).Nonempty := ⟨c, mem_closedBall_self hR.le⟩
  obtain ⟨z_min, hz_min_mem, hz_min_le⟩ :=
    hcomp.exists_isMinOn hne (hcont₂.sub hcont₁)
  set t : ℝ := u₂ z_min - u₁ z_min
  by_cases ht_pos : 0 < t
  · intro z hz
    have hle : t ≤ u₂ z - u₁ z := hz_min_le (ball_subset_closedBall hz)
    linarith only [ht_pos, hle]
  · exfalso
    have hz_min_ball : z_min ∈ ball c R := by
      rcases lt_or_eq_of_le (mem_closedBall.mp hz_min_mem) with hlt | heq
      · exact hlt
      · exfalso
        have hlt := hbd z_min (mem_sphere.mpr heq)
        have : 0 < t := sub_pos.mpr hlt
        exact ht_pos this
    -- `E := {z ∈ ball c R | u₂ z - u₁ z = t}` is nonempty and clopen in `ball c R`.
    let E : Set ℂ := {z ∈ ball c R | u₂ z - u₁ z = t}
    have hE_open : IsOpen E := by
      rw [Metric.isOpen_iff]
      intro z hz
      obtain ⟨r, hr, hsub, heq⟩ := minimal_graph_local_touch_open isOpen_ball
        hsmooth₁ hsmooth₂ hmin₁ hmin₂ (fun y hy => hz_min_le (ball_subset_closedBall hy)) hz.1 hz.2
      exact ⟨r, hr, fun y hy => ⟨hsub hy, heq y hy⟩⟩
    have hE_compl_open : IsOpen (ball c R \ E) := by
      have heq : ball c R \ E = {z ∈ ball c R | t < u₂ z - u₁ z} := by
        ext z; constructor
        · rintro ⟨hzB, hzNot⟩
          refine ⟨hzB, lt_of_le_of_ne (hz_min_le (ball_subset_closedBall hzB)) ?_⟩
          intro hEq; exact hzNot ⟨hzB, hEq.symm⟩
        · rintro ⟨hzB, hlt⟩
          exact ⟨hzB, fun h => hlt.ne h.2.symm⟩
      rw [heq]
      rw [Metric.isOpen_iff]
      intro z ⟨hzB, hlt⟩
      have hcont_at : ContinuousAt (fun y => u₂ y - u₁ y) z :=
        ((hsmooth₂ z hzB).sub (hsmooth₁ z hzB)).continuousAt
      obtain ⟨r₁, hr₁, hsub₁⟩ := Metric.isOpen_iff.mp isOpen_ball z hzB
      obtain ⟨r₂, hr₂, hsub₂⟩ := Metric.eventually_nhds_iff.mp
        (hcont_at.eventually (isOpen_Ioi.mem_nhds hlt))
      exact ⟨min r₁ r₂, lt_min hr₁ hr₂, fun y hy => by
        rw [mem_ball] at hy
        exact ⟨hsub₁ (mem_ball.mpr (lt_of_lt_of_le hy (min_le_left _ _))),
          hsub₂ (lt_of_lt_of_le hy (min_le_right _ _))⟩⟩
    have hball_sub_E : ball c R ⊆ E := by
      classical
      have hpc : IsPreconnected (ball c R) := (convex_ball c R).isPreconnected
      intro z hz
      by_contra hzNot
      have hcov : ball c R ⊆ E ∪ (ball c R \ E) := fun y hy =>
        if h : y ∈ E then Or.inl h else Or.inr ⟨hy, h⟩
      have hmeet1 : (ball c R ∩ E).Nonempty := ⟨z_min, hz_min_ball, hz_min_ball, rfl⟩
      have hmeet2 : (ball c R ∩ (ball c R \ E)).Nonempty := ⟨z, hz, hz, hzNot⟩
      obtain ⟨w, _, hwE, hwNot⟩ := hpc E (ball c R \ E) hE_open hE_compl_open hcov hmeet1 hmeet2
      exact hwNot.2 hwE
    -- Take a boundary point `z_b = c + R` and approach it radially from inside `ball c R`.
    let z_b : ℂ := c + (R : ℂ)
    have hzb_sph : z_b ∈ sphere c R := by
      rw [mem_sphere, dist_eq_norm]; simp [z_b, abs_of_pos hR]
    have hlt_b : t < u₂ z_b - u₁ z_b := by
      have := hbd z_b hzb_sph
      linarith only [this, ht_pos]
    have hcont_b : ContinuousWithinAt (fun y => u₂ y - u₁ y) (closedBall c R) z_b :=
      (hcont₂.sub hcont₁) z_b (sphere_subset_closedBall hzb_sph)
    obtain ⟨δ, hδ, hnear⟩ := Metric.continuousWithinAt_iff.mp hcont_b
      (u₂ z_b - u₁ z_b - t) (sub_pos.mpr hlt_b)
    set s : ℝ := min (R / 2) (δ / 2)
    have hs_pos : 0 < s := lt_min (by positivity) (by positivity)
    set z_in : ℂ := c + ((R - s : ℝ) : ℂ)
    have hzin_ball : z_in ∈ ball c R := by
      rw [mem_ball, dist_eq_norm, show z_in - c = ((R - s : ℝ) : ℂ) by dsimp [z_in]; ring,
        Complex.norm_real, Real.norm_of_nonneg (by linarith only [min_le_left (R / 2) (δ / 2), hR])]
      linarith only [hs_pos]
    have hzin_dist : dist z_in z_b < δ := by
      rw [dist_eq_norm, show z_in - z_b = ((-s : ℝ) : ℂ) by dsimp [z_in, z_b]; push_cast; ring,
        Complex.norm_real, Real.norm_of_nonpos (by linarith only [hs_pos])]
      linarith only [min_le_right (R / 2) (δ / 2), hδ]
    have hEq_in : u₂ z_in - u₁ z_in = t := (hball_sub_E hzin_ball).2
    have hclose := hnear (ball_subset_closedBall hzin_ball) hzin_dist
    rw [hEq_in, Real.dist_eq, abs_of_neg (by linarith only [hlt_b])] at hclose
    linarith only [hclose]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.minimal_graph_strict_comparison_ball
