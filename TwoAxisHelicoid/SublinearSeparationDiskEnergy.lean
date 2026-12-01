import TwoAxisHelicoid.SublinearSeparationEnergyBound
import TwoAxisHelicoid.SublinearSeparationMaximum

/-!
# The logarithmic energy of the separation on a large disk

The logarithmic cutoff of CM I Lemma II.2.1 (`logPolarCutoff` with the
parameters of `cm_logarithmic_cutoff`) is identically one on the disk of radius
`10` around `log R` in the log-polar plane. `sublinear_sep_disk_cutoff` records
this (the statement of `cm_logarithmic_cutoff` exposes only the smaller plateau
`|Re z - log R| ≤ 1`, `|Im z| ≤ 3π`).

With it, (II.2.18) holds on the disk:
`∫_{|z - log R| ≤ 10} |∇ log w|² ≤ ε` for multivalued minimal graphs with
enough sheets (`sublinear_sep_disk_log_energy`).

The module also provides the classical form of the separation equation,
`div_z (M ∇_z w) = 0` with `C¹` coefficient (`sublinear_sep_separation_classical`,
`sublinear_sep_log_coefficient_contDiffAt`), which is what the maximum principle
`sublinear_sep_maximum_principle` needs.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Filter MeasureTheory Metric Topology Complex
open scoped ContDiff Topology Matrix RealInnerProductSpace

/-- **The logarithmic cutoff with a disk plateau** (the cutoff of
`cm_logarithmic_cutoff`, Lemma II.2.1 of CM I): smooth, compactly supported in
the sheet region, identically one on `|z - log R| ≤ 10`, energy `≤ 4π / log N`. -/
theorem sublinear_sep_disk_cutoff {N : ℝ} (large : 36 / (1 - Real.exp (-1 / 3)) ^ 2 < N)
    (R : ℝ) :
    ∃ φ : ℂ → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      (∀ z : ℂ, ‖z - (Real.log R : ℂ)‖ ≤ 10 → φ z = 1) ∧
      tsupport φ ⊆ sublinearSepSheetRegion R N ∧
      logPolarEnergy φ ≤ 4 * Real.pi / Real.log N := by
  obtain ⟨N324, numeric⟩ := cm_cutoff_threshold large
  let c : ℂ := (Real.log R : ℂ)
  let a := Real.log 10
  let b := Real.log (N - 1)
  let η : ℝ := 1 / 8
  have positiveη : 0 < η := by norm_num
  have nonnegativeA : 0 ≤ a := Real.log_nonneg (by norm_num)
  have logN : 0 < Real.log N := Real.log_pos (by linarith)
  have long : a + 2 * η < b := by
    change Real.log 10 + 2 * (1 / 8) < Real.log (N - 1)
    linarith
  have expA : Real.exp a = 10 := Real.exp_log (by norm_num)
  have expB : Real.exp b = N - 1 := Real.exp_log (by linarith)
  let φ := logPolarCutoff c a b η
  have reNorm (z : ℂ) : |z.re - Real.log R| ≤ ‖z - c‖ := by
    have h := Complex.abs_re_le_norm (z - c)
    simpa [c] using h
  have imNorm (z : ℂ) : |z.im| ≤ ‖z - c‖ := by
    have h := Complex.abs_im_le_norm (z - c)
    simpa [c] using h
  have zeroOutside (z : ℂ) (far : N - 1 ≤ ‖z - c‖) : φ z = 0 := by
    apply logPolarCutoff_eq_zero positiveη long
    rw [expB]
    exact far
  have supportBall : tsupport φ ⊆ closedBall c (N - 1) := by
    apply closure_minimal _ isClosed_closedBall
    intro z hz
    by_contra notIn
    apply hz
    apply zeroOutside
    rw [mem_closedBall, dist_eq_norm] at notIn
    linarith
  refine ⟨φ, ?_, ?_, ?_, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro z
    by_cases centre : z = c
    · have locally : φ =ᶠ[𝓝 z] fun _ => 1 := by
        filter_upwards [ball_mem_nhds z (Real.exp_pos a)] with w hw
        apply logPolarCutoff_eq_one positiveη nonnegativeA
        rw [← centre]
        exact le_of_lt (by simpa [dist_eq_norm] using hw)
      exact contDiffAt_const.congr_of_eventuallyEq locally
    · have nonzero : ‖z - c‖ ^ 2 ≠ 0 :=
        pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr centre))
      have inner : ContDiffAt ℝ ∞ (fun w : ℂ => (1 / 2) * Real.log (‖w - c‖ ^ 2)) z :=
        contDiffAt_const.mul ((contDiffAt_id.sub contDiffAt_const).norm_sq ℝ |>.log nonzero)
      exact (logCutoffProfile_contDiff a b η).contDiffAt.comp z inner
  · exact (isCompact_closedBall c (N - 1)).of_isClosed_subset (isClosed_tsupport φ) supportBall
  · intro z hz
    apply logPolarCutoff_eq_one positiveη nonnegativeA
    rw [expA]
    exact hz
  · intro z hz
    have inBall := supportBall hz
    rw [mem_closedBall, dist_eq_norm] at inBall
    refine ⟨by linarith [reNorm z], ?_⟩
    have : N < Real.pi * N := by nlinarith [Real.pi_gt_three]
    linarith [imNorm z]
  · have energy := logPolarCutoff_energy_le (c := c) positiveη nonnegativeA long
    have mass := logCutoffMass_ge positiveη long.le
    have massLarge : Real.log N / 2 ≤ logCutoffMass a b η := by
      change Real.log N / 2 ≤ logCutoffMass (Real.log 10) (Real.log (N - 1)) (1 / 8)
      change Real.log (N - 1) - Real.log 10 - 2 * (1 / 8) ≤
        logCutoffMass (Real.log 10) (Real.log (N - 1)) (1 / 8) at mass
      linarith
    have positiveHalf : 0 < Real.log N / 2 := by linarith
    calc logPolarEnergy φ ≤ 2 * Real.pi / logCutoffMass a b η := energy
      _ ≤ 2 * Real.pi / (Real.log N / 2) :=
        div_le_div_of_nonneg_left (by positivity) positiveHalf massLarge
      _ = 4 * Real.pi / Real.log N := by
        field_simp
        ring

/-- The separation coefficient is `C¹` where both graphs are `C²`. -/
theorem sublinear_sep_log_coefficient_contDiffAt {u₁ u₂ : ℂ → ℝ} {z : ℂ}
    (smooth₁ : ContDiffAt ℝ 2 u₁ z) (smooth₂ : ContDiffAt ℝ 2 u₂ z) (i j : Fin 2) :
    ContDiffAt ℝ 1 (fun y => sublinearSepLogCoefficient u₁ u₂ y i j) z := by
  have he : ContDiffAt ℝ 1 (fun y : ℂ => Real.exp (-y.re)) z :=
    (sublinear_sep_exp_neg_re_contDiff.of_le (by simp)).contDiffAt
  have slope (u : ℂ → ℝ) (hu : ContDiffAt ℝ 2 u z) (d : ℂ) :
      ContDiffAt ℝ 1 (fun y => Real.exp (-y.re) * fderiv ℝ u y d) z :=
    he.mul (graphSlope_smooth hu d)
  have P₁ := slope u₁ smooth₁ 1
  have Q₁ := slope u₁ smooth₁ I
  have P₂ := slope u₂ smooth₂ 1
  have Q₂ := slope u₂ smooth₂ I
  have hW (p q : ℂ → ℝ) (hp : ContDiffAt ℝ 1 p z) (hq : ContDiffAt ℝ 1 q z) :
      ContDiffAt ℝ 1 (fun y => graphAreaWeight (p y) (q y)) z :=
    ((contDiffAt_const.add (hp.pow 2)).add (hq.pow 2)).sqrt (ne_of_gt (by positivity))
  have hD : ContDiffAt ℝ 1 (fun y => minimalGraphDifferenceDenominator
      (Real.exp (-y.re) * fderiv ℝ u₁ y 1) (Real.exp (-y.re) * fderiv ℝ u₁ y I)
      (Real.exp (-y.re) * fderiv ℝ u₂ y 1) (Real.exp (-y.re) * fderiv ℝ u₂ y I)) z :=
    ((hW _ _ P₁ Q₁).mul (hW _ _ P₂ Q₂)).mul ((hW _ _ P₁ Q₁).add (hW _ _ P₂ Q₂))
  have hD0 : minimalGraphDifferenceDenominator
      (Real.exp (-z.re) * fderiv ℝ u₁ z 1) (Real.exp (-z.re) * fderiv ℝ u₁ z I)
      (Real.exp (-z.re) * fderiv ℝ u₂ z 1) (Real.exp (-z.re) * fderiv ℝ u₂ z I) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le two_pos (minimalGraphDifferenceDenominator_ge_two _ _ _ _))
  have hW0 : graphAreaWeight (Real.exp (-z.re) * fderiv ℝ u₂ z 1)
      (Real.exp (-z.re) * fderiv ℝ u₂ z I) ≠ 0 := (graphAreaWeight_pos _ _).ne'
  fin_cases i <;> fin_cases j
  · exact (contDiffAt_const.div (hW _ _ P₂ Q₂) hW0).sub ((P₁.mul (P₁.add P₂)).div hD hD0)
  · exact ((P₁.mul (Q₁.add Q₂)).div hD hD0).neg
  · exact ((Q₁.mul (P₁.add P₂)).div hD hD0).neg
  · exact (contDiffAt_const.div (hW _ _ P₂ Q₂) hW0).sub ((Q₁.mul (Q₁.add Q₂)).div hD hD0)

/-- The log-polar minimal graph equation at a point of the sheet region and at
its translate by one turn. -/
theorem sublinear_sep_minimal_at {u : ℂ → ℝ} {R N : ℝ}
    (graph : SublinearSepMinimalGraph u (sublinearSepGraphRegion R N)) {z : ℂ}
    (hz : z ∈ sublinearSepSheetRegion R N) :
    SublinearSepLogMinimal u z ∧
      SublinearSepLogMinimal (fun y => u (y + logarithmicGraphStep)) z :=
  ⟨sublinear_sep_log_minimal_of_mean_curvature
      (fun y hy => graph.smooth y (sublinear_sep_ball_graphRegion hz (Or.inl hy)))
      (fun y hy => graph.minimal y (sublinear_sep_ball_graphRegion hz (Or.inl hy))),
    sublinear_sep_log_minimal_translate sublinear_sep_step_re
      (sublinear_sep_log_minimal_of_mean_curvature
        (fun y hy => graph.smooth y (sublinear_sep_ball_graphRegion hz (Or.inr hy)))
        (fun y hy => graph.minimal y (sublinear_sep_ball_graphRegion hz (Or.inr hy))))⟩

/-- Both sheets are `C²` on the sheet region. -/
theorem sublinear_sep_sheets_smooth {u : ℂ → ℝ} {R N : ℝ}
    (graph : SublinearSepMinimalGraph u (sublinearSepGraphRegion R N)) {z : ℂ}
    (hz : z ∈ sublinearSepSheetRegion R N) :
    ContDiffAt ℝ 2 u z ∧ ContDiffAt ℝ 2 (fun y => u (y + logarithmicGraphStep)) z :=
  ⟨(graph.smooth z (sublinear_sep_ball_graphRegion hz (Or.inl (mem_ball_self one_pos)))).of_le
      (by simp),
    ((graph.smooth _ (sublinear_sep_ball_graphRegion hz
      (Or.inr (mem_ball_self one_pos)))).of_le (by simp)).comp z
      (contDiffAt_id.add contDiffAt_const)⟩

/-- **The classical separation equation** `div_z (M ∇_z w) = 0` on the sheet
region. -/
theorem sublinear_sep_separation_classical {u : ℂ → ℝ} {R N : ℝ}
    (graph : SublinearSepMinimalGraph u (sublinearSepGraphRegion R N)) :
    ∀ z ∈ sublinearSepSheetRegion R N,
      sublinearSepDivergence (sublinearSepLogCoefficient u (fun y => u (y + logarithmicGraphStep)))
        (sublinearSepSeparation u) z = 0 := by
  intro z hz
  set u₂ : ℂ → ℝ := fun y => u (y + logarithmicGraphStep) with hu₂
  set M := sublinearSepLogCoefficient u u₂ with hM
  have openU := sublinear_sep_sheetRegion_open R N
  have grad : ∀ y ∈ sublinearSepSheetRegion R N, ∀ e : ℂ,
      fderiv ℝ (sublinearSepSeparation u) y e = fderiv ℝ u₂ y e - fderiv ℝ u y e := by
    intro y hy e
    obtain ⟨s₁, s₂⟩ := sublinear_sep_sheets_smooth graph hy
    have h : fderiv ℝ (sublinearSepSeparation u) y = fderiv ℝ u₂ y - fderiv ℝ u y :=
      fderiv_fun_sub (s₂.differentiableAt two_ne_zero) (s₁.differentiableAt two_ne_zero)
    rw [h, _root_.sub_apply]
  have germ0 : (fun y => M y 0 0 * fderiv ℝ (sublinearSepSeparation u) y 1 +
      M y 0 1 * fderiv ℝ (sublinearSepSeparation u) y I) =ᶠ[𝓝 z]
        fun y => sublinearSepLogFluxX u₂ y - sublinearSepLogFluxX u y := by
    filter_upwards [openU.mem_nhds hz] with y hy
    have k := congrFun (sublinear_sep_log_flux_difference u u₂ y) 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one] at k
    rw [grad y hy 1, grad y hy I]
    exact k
  have germ1 : (fun y => M y 1 0 * fderiv ℝ (sublinearSepSeparation u) y 1 +
      M y 1 1 * fderiv ℝ (sublinearSepSeparation u) y I) =ᶠ[𝓝 z]
        fun y => sublinearSepLogFluxY u₂ y - sublinearSepLogFluxY u y := by
    filter_upwards [openU.mem_nhds hz] with y hy
    have k := congrFun (sublinear_sep_log_flux_difference u u₂ y) 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one] at k
    rw [grad y hy 1, grad y hy I]
    exact k
  obtain ⟨s₁, s₂⟩ := sublinear_sep_sheets_smooth graph hz
  obtain ⟨m₁, m₂⟩ := sublinear_sep_minimal_at graph hz
  obtain ⟨hX₁, hY₁⟩ := sublinear_sep_log_flux_contDiffAt s₁
  obtain ⟨hX₂, hY₂⟩ := sublinear_sep_log_flux_contDiffAt s₂
  unfold sublinearSepDivergence
  rw [germ0.fderiv_eq, germ1.fderiv_eq,
    fderiv_fun_sub (hX₂.differentiableAt one_ne_zero) (hX₁.differentiableAt one_ne_zero),
    fderiv_fun_sub (hY₂.differentiableAt one_ne_zero) (hY₁.differentiableAt one_ne_zero)]
  have h₁ : fderiv ℝ (sublinearSepLogFluxX u) z 1 +
      fderiv ℝ (sublinearSepLogFluxY u) z I = 0 := m₁
  have h₂ : fderiv ℝ (sublinearSepLogFluxX u₂) z 1 +
      fderiv ℝ (sublinearSepLogFluxY u₂) z I = 0 := m₂
  simp only [_root_.sub_apply]
  linarith

/-- **CM I (II.2.18) on a disk.** For every `ε > 0` there is `N > 10` such that
for every multivalued minimal graph over the graph region with positive
separation on the sheet region, `∫_{|z - log R| ≤ 10} |∇ log w|² ≤ ε`. -/
theorem sublinear_sep_disk_log_energy {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℝ, 10 < N ∧ ∀ (R : ℝ) (u : ℂ → ℝ),
      SublinearSepMinimalGraph u (sublinearSepGraphRegion R N) →
      (∀ z ∈ sublinearSepSheetRegion R N, 0 < sublinearSepSeparation u z) →
      ∫ z in closedBall (Real.log R : ℂ) 10,
          sublinearSepGradSq (fun y => Real.log (sublinearSepSeparation u y)) z ≤ ε := by
  let K := 1024 * Real.pi / ε
  let N := max (36 / (1 - Real.exp (-1 / 3)) ^ 2 + 1) (Real.exp K)
  have threshold : 36 / (1 - Real.exp (-1 / 3)) ^ 2 < N :=
    lt_of_lt_of_le (lt_add_one _) (le_max_left _ _)
  have N324 := (cm_cutoff_threshold threshold).1
  have positiveN : 0 < N := by linarith
  have logLarge : K ≤ Real.log N := (Real.le_log_iff_exp_le positiveN).mpr (le_max_right _ _)
  have positiveK : 0 < K := by positivity
  refine ⟨N, by linarith, ?_⟩
  intro R u graph positive
  obtain ⟨φ, smooth, compact, one, support, energy⟩ := sublinear_sep_disk_cutoff threshold R
  obtain ⟨weak, contB, coercive, bounded, wsmooth⟩ := sublinear_sep_separation_equation graph
  have diskSub : closedBall (Real.log R : ℂ) 10 ⊆ sublinearSepSheetRegion R N := by
    intro z hz
    have hn : ‖z - (Real.log R : ℂ)‖ ≤ 10 := by rw [← dist_eq_norm]; exact hz
    have h1 := Complex.abs_re_le_norm (z - (Real.log R : ℂ))
    have h2 := Complex.abs_im_le_norm (z - (Real.log R : ℂ))
    simp only [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero] at h1 h2
    refine ⟨by linarith, ?_⟩
    have : 10 < Real.pi * N := by nlinarith [Real.pi_gt_three]
    linarith
  have est := sublinear_sep_log_energy_on (lam := 1 / 2) (Λ := 2)
    (sublinear_sep_sheetRegion_open R N) (by norm_num) contB coercive bounded wsmooth positive
    weak smooth compact support measurableSet_closedBall
    (fun z hz => one z (by rw [← dist_eq_norm]; exact hz))
  have logPositive : 0 < Real.log N := lt_of_lt_of_le positiveK logLarge
  have congrLog : ∫ z in closedBall (Real.log R : ℂ) 10,
        sublinearSepGradSq (fun y => Real.log (sublinearSepSeparation u y)) z =
      ∫ z in closedBall (Real.log R : ℂ) 10,
        sublinearSepGradSq (sublinearSepSeparation u) z / sublinearSepSeparation u z ^ 2 := by
    refine setIntegral_congr_fun measurableSet_closedBall fun z hz => ?_
    exact sublinear_sep_gradSq_log ((wsmooth z (diskSub hz)).differentiableAt (by simp))
      (positive z (diskSub hz))
  have flat : ∫ z, sublinearSepGradSq φ z = logPolarEnergy φ := rfl
  rw [congrLog]
  calc ∫ z in closedBall (Real.log R : ℂ) 10,
        sublinearSepGradSq (sublinearSepSeparation u) z / sublinearSepSeparation u z ^ 2
      ≤ 16 * 2 ^ 2 / (1 / 2) ^ 2 * ∫ z, sublinearSepGradSq φ z := est
    _ = 256 * logPolarEnergy φ := by rw [flat]; norm_num
    _ ≤ 256 * (4 * Real.pi / Real.log N) := mul_le_mul_of_nonneg_left energy (by norm_num)
    _ ≤ ε := by
        rw [show 256 * (4 * Real.pi / Real.log N) = 1024 * Real.pi / Real.log N by ring,
          div_le_iff₀ logPositive]
        have hK : 1024 * Real.pi = K * ε := by
          change 1024 * Real.pi = 1024 * Real.pi / ε * ε
          field_simp
        rw [hK, mul_comm]
        exact mul_le_mul_of_nonneg_left logLarge hε.le

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.sublinear_sep_disk_cutoff
#print axioms TwoAxisHelicoid.sublinear_sep_log_coefficient_contDiffAt
#print axioms TwoAxisHelicoid.sublinear_sep_separation_classical
#print axioms TwoAxisHelicoid.sublinear_sep_disk_log_energy
