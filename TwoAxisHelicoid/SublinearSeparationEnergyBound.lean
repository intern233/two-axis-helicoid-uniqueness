import TwoAxisHelicoid.SublinearSeparationLogEnergy
import TwoAxisHelicoid.SublinearSeparationLogEquation

/-!
# CM I (II.2.18) for the separation of a multivalued minimal graph

Colding–Minicozzi I, proof of Proposition II.2.12, (II.2.15)–(II.2.18): with
the small-energy cutoff of Lemma II.2.1 the logarithm of the separation has
small Dirichlet energy on the middle sheets.

A multivalued minimal graph is written in log-polar coordinates
`z = log ρ + iθ` as `logarithmicGraph u`; `SublinearSepMinimalGraph u Ω`
records that on `Ω` the function `u` is smooth, the actual spatial map has
vanishing mean curvature, and the Cartesian slope is at most `1/2`
(`|∇_z u|² ≤ e^{2 Re z} / 4`). The separation between consecutive sheets is
`w z = u (z + 2πi) - u z`.

`sublinear_sep_plateau_log_energy`: for every `ε > 0` there is `N` such that
for every `R > 0` and every such graph over
`|Re z - log R| < N + 1`, `|Im z| < πN + 2π + 1` (about `N + 2` sheets)
with positive separation on `|Re z - log R| < N`, `|Im z| < πN`,
`∫ |∇_z log w|² ≤ ε` over the plateau `|Re z - log R| ≤ 1`, `|Im z| ≤ 3π`
(that is `R/e ≤ ρ ≤ eR`, `|θ| ≤ 3π`). Since the flat Dirichlet energy is
conformally invariant this is (II.2.18) on `Σ^{-3π,3π}_{R/e,eR}`.

The ingredients are `cm_logarithmic_cutoff` (Lemma II.2.1, energy
`≤ 4π / log N`), `sublinear_sep_log_minimal_of_mean_curvature` (the log-polar
minimal surface equation from the mean curvature),
`sublinear_sep_log_separation_weak` (the separation equation, `λ = 1/2`,
`Λ = 2`) and `sublinear_sep_log_energy_on` (the absorbing inequality, constant
`16 Λ² / λ² = 256`).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Filter MeasureTheory Metric Topology Complex
open scoped ContDiff Topology Matrix

/-- A multivalued minimal graph in log-polar coordinates over `Ω`: smooth, with
vanishing mean curvature of the spatial map `logarithmicGraph u`, and Cartesian
slope at most `1/2`. -/
structure SublinearSepMinimalGraph (u : ℂ → ℝ) (Ω : Set ℂ) : Prop where
  smooth : ∀ z ∈ Ω, ContDiffAt ℝ ∞ u z
  minimal : ∀ z ∈ Ω, coordinateMeanCurvature (logarithmicGraph u) z = 0
  gradient : ∀ z ∈ Ω, fderiv ℝ u z 1 ^ 2 + fderiv ℝ u z I ^ 2 ≤ Real.exp (2 * z.re) / 4

/-- The open sheet region `e^{-N} R < ρ < e^N R`, `|θ| < πN`. -/
def sublinearSepSheetRegion (R N : ℝ) : Set ℂ :=
  {z : ℂ | |z.re - Real.log R| < N ∧ |z.im| < Real.pi * N}

/-- The region of the graph: the sheet region, its unit neighbourhood and its
translate by one turn `2πi`. -/
def sublinearSepGraphRegion (R N : ℝ) : Set ℂ :=
  {z : ℂ | |z.re - Real.log R| < N + 1 ∧ |z.im| < Real.pi * N + 2 * Real.pi + 1}

/-- The plateau `R/e ≤ ρ ≤ eR`, `|θ| ≤ 3π` of the logarithmic cutoff. -/
def sublinearSepPlateau (R : ℝ) : Set ℂ :=
  {z : ℂ | |z.re - Real.log R| ≤ 1 ∧ |z.im| ≤ 3 * Real.pi}

/-- The separation `w z = u (z + 2πi) - u z` between consecutive sheets. -/
def sublinearSepSeparation (u : ℂ → ℝ) (z : ℂ) : ℝ :=
  u (z + logarithmicGraphStep) - u z

theorem sublinear_sep_step_im : logarithmicGraphStep.im = 2 * Real.pi := by
  simp [logarithmicGraphStep]

theorem sublinear_sep_sheetRegion_open (R N : ℝ) : IsOpen (sublinearSepSheetRegion R N) :=
  (isOpen_lt ((continuous_re.sub continuous_const).abs) continuous_const).inter
    (isOpen_lt continuous_im.abs continuous_const)

theorem sublinear_sep_plateau_measurable (R : ℝ) : MeasurableSet (sublinearSepPlateau R) :=
  ((isClosed_le ((continuous_re.sub continuous_const).abs) continuous_const).inter
    (isClosed_le continuous_im.abs continuous_const)).measurableSet

/-- Unit disks around the sheet region and around its translate by `2πi` lie in
the graph region. -/
theorem sublinear_sep_ball_graphRegion {R N : ℝ} {z y : ℂ}
    (hz : z ∈ sublinearSepSheetRegion R N)
    (hy : y ∈ ball z 1 ∨ y ∈ ball (z + logarithmicGraphStep) 1) :
    y ∈ sublinearSepGraphRegion R N := by
  obtain ⟨hre, him⟩ := hz
  have pi0 := Real.pi_pos
  have a1 := abs_lt.mp him
  have b1 := abs_lt.mp hre
  rcases hy with hy | hy
  · have h := mem_ball_iff_norm.mp hy
    have h1 := abs_re_le_norm (y - z)
    have h2 := abs_im_le_norm (y - z)
    rw [sub_re] at h1
    rw [sub_im] at h2
    have c1 := abs_lt.mp (lt_of_le_of_lt h1 h)
    have c2 := abs_lt.mp (lt_of_le_of_lt h2 h)
    refine ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  · have h := mem_ball_iff_norm.mp hy
    have h1 := abs_re_le_norm (y - (z + logarithmicGraphStep))
    have h2 := abs_im_le_norm (y - (z + logarithmicGraphStep))
    rw [sub_re, add_re, sublinear_sep_step_re, add_zero] at h1
    rw [sub_im, add_im, sublinear_sep_step_im] at h2
    have c1 := abs_lt.mp (lt_of_le_of_lt h1 h)
    have c2 := abs_lt.mp (lt_of_le_of_lt h2 h)
    refine ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

/-- The separation is smooth where the graph is. -/
theorem sublinear_sep_separation_contDiffAt {u : ℂ → ℝ} {z : ℂ}
    (h₀ : ContDiffAt ℝ ∞ u z) (h₁ : ContDiffAt ℝ ∞ u (z + logarithmicGraphStep)) :
    ContDiffAt ℝ ∞ (sublinearSepSeparation u) z :=
  (h₁.comp z (contDiffAt_id.add contDiffAt_const)).sub h₀

/-- The slope bound for the translated sheet. -/
theorem sublinear_sep_translate_gradient {u : ℂ → ℝ} {z : ℂ}
    (gradient : fderiv ℝ u (z + logarithmicGraphStep) 1 ^ 2 +
        fderiv ℝ u (z + logarithmicGraphStep) I ^ 2 ≤
      Real.exp (2 * (z + logarithmicGraphStep).re) / 4) :
    fderiv ℝ (fun y => u (y + logarithmicGraphStep)) z 1 ^ 2 +
        fderiv ℝ (fun y => u (y + logarithmicGraphStep)) z I ^ 2 ≤
      Real.exp (2 * z.re) / 4 := by
  rw [fderiv_comp_add_right]
  rw [add_re, sublinear_sep_step_re, add_zero] at gradient
  exact gradient

/-- **The separation equation for a multivalued minimal graph**, with its
coefficient bounds, on the sheet region. -/
theorem sublinear_sep_separation_equation {u : ℂ → ℝ} {R N : ℝ}
    (graph : SublinearSepMinimalGraph u (sublinearSepGraphRegion R N)) :
    IsPlanarDivergenceWeakSolution
        (sublinearSepLogCoefficient u (fun y => u (y + logarithmicGraphStep)))
        (sublinearSepSeparation u) (sublinearSepSheetRegion R N) ∧
      (∀ i j, ContinuousOn (fun z => sublinearSepLogCoefficient u
        (fun y => u (y + logarithmicGraphStep)) z i j) (sublinearSepSheetRegion R N)) ∧
      (∀ z ∈ sublinearSepSheetRegion R N, ∀ ξ : Fin 2 → ℝ, 1 / 2 * (ξ 0 ^ 2 + ξ 1 ^ 2) ≤
        (sublinearSepLogCoefficient u (fun y => u (y + logarithmicGraphStep)) z *ᵥ ξ) ⬝ᵥ ξ) ∧
      (∀ z ∈ sublinearSepSheetRegion R N, ∀ i j,
        |sublinearSepLogCoefficient u (fun y => u (y + logarithmicGraphStep)) z i j| ≤ 2) ∧
      (∀ z ∈ sublinearSepSheetRegion R N, ContDiffAt ℝ ∞ (sublinearSepSeparation u) z) := by
  have inG : ∀ z ∈ sublinearSepSheetRegion R N,
      z ∈ sublinearSepGraphRegion R N ∧
        z + logarithmicGraphStep ∈ sublinearSepGraphRegion R N := fun z hz =>
    ⟨sublinear_sep_ball_graphRegion hz (Or.inl (mem_ball_self one_pos)),
      sublinear_sep_ball_graphRegion hz (Or.inr (mem_ball_self one_pos))⟩
  have smooth2 : ∀ z ∈ sublinearSepSheetRegion R N,
      ContDiffAt ℝ 2 u z ∧ ContDiffAt ℝ 2 u (z + logarithmicGraphStep) := fun z hz =>
    ⟨(graph.smooth z (inG z hz).1).of_le (by simp),
      (graph.smooth _ (inG z hz).2).of_le (by simp)⟩
  have minimalAt : ∀ z ∈ sublinearSepSheetRegion R N,
      SublinearSepLogMinimal u z ∧ SublinearSepLogMinimal u (z + logarithmicGraphStep) :=
    fun z hz => ⟨sublinear_sep_log_minimal_of_mean_curvature
        (fun y hy => graph.smooth y (sublinear_sep_ball_graphRegion hz (Or.inl hy)))
        (fun y hy => graph.minimal y (sublinear_sep_ball_graphRegion hz (Or.inl hy))),
      sublinear_sep_log_minimal_of_mean_curvature
        (fun y hy => graph.smooth y (sublinear_sep_ball_graphRegion hz (Or.inr hy)))
        (fun y hy => graph.minimal y (sublinear_sep_ball_graphRegion hz (Or.inr hy)))⟩
  have shifted : ∀ z ∈ sublinearSepSheetRegion R N,
      ContDiffAt ℝ 2 (fun y => u (y + logarithmicGraphStep)) z :=
    fun z hz => (smooth2 z hz).2.comp z (contDiffAt_id.add contDiffAt_const)
  have grad₁ := fun z (hz : z ∈ sublinearSepSheetRegion R N) => graph.gradient z (inG z hz).1
  have grad₂ := fun z (hz : z ∈ sublinearSepSheetRegion R N) =>
    sublinear_sep_translate_gradient (graph.gradient _ (inG z hz).2)
  refine ⟨sublinear_sep_log_separation_weak (sublinear_sep_sheetRegion_open R N) smooth2
      minimalAt, fun i j => sublinear_sep_log_coefficient_continuousOn
      (fun z hz => (smooth2 z hz).1) shifted i j, fun z hz ξ =>
      sublinear_sep_log_coefficient_coercive (grad₁ z hz) (grad₂ z hz) ξ, fun z hz i j =>
      sublinear_sep_log_coefficient_bounded (grad₁ z hz) (grad₂ z hz) i j, fun z hz =>
      sublinear_sep_separation_contDiffAt (graph.smooth z (inG z hz).1)
        (graph.smooth _ (inG z hz).2)⟩

/-- **CM I (II.2.18) for multivalued minimal graphs.** For every `ε > 0` there
is `N` such that for every `R > 0` and every multivalued minimal graph over the
graph region with positive separation on the sheet region, the logarithm of
the separation has Dirichlet energy at most `ε` on the plateau
`R/e ≤ ρ ≤ eR`, `|θ| ≤ 3π`. -/
theorem sublinear_sep_plateau_log_energy {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℝ, 3 < N ∧ ∀ (R : ℝ) (u : ℂ → ℝ),
      SublinearSepMinimalGraph u (sublinearSepGraphRegion R N) →
      (∀ z ∈ sublinearSepSheetRegion R N, 0 < sublinearSepSeparation u z) →
      ∫ z in sublinearSepPlateau R,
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
  obtain ⟨φ, smooth, compact, bounds, one, -, support, energy⟩ := cm_logarithmic_cutoff threshold R
  obtain ⟨weak, contB, coercive, bounded, wsmooth⟩ := sublinear_sep_separation_equation graph
  have plateauSub : sublinearSepPlateau R ⊆ sublinearSepSheetRegion R N := by
    intro z hz
    obtain ⟨h1, h2⟩ := hz
    refine ⟨by linarith, ?_⟩
    have : 3 * Real.pi < Real.pi * N := by nlinarith [Real.pi_pos]
    linarith
  have est := sublinear_sep_log_energy_on (lam := 1 / 2) (Λ := 2)
    (sublinear_sep_sheetRegion_open R N) (by norm_num) contB coercive bounded wsmooth positive
    weak smooth compact support (sublinear_sep_plateau_measurable R)
    (fun z hz => one z hz.1 hz.2)
  have logPositive : 0 < Real.log N := lt_of_lt_of_le positiveK logLarge
  have congrLog : ∫ z in sublinearSepPlateau R,
        sublinearSepGradSq (fun y => Real.log (sublinearSepSeparation u y)) z =
      ∫ z in sublinearSepPlateau R,
        sublinearSepGradSq (sublinearSepSeparation u) z / sublinearSepSeparation u z ^ 2 := by
    refine setIntegral_congr_fun (sublinear_sep_plateau_measurable R) fun z hz => ?_
    exact sublinear_sep_gradSq_log ((wsmooth z (plateauSub hz)).differentiableAt (by simp))
      (positive z (plateauSub hz))
  have flat : ∫ z, sublinearSepGradSq φ z = logPolarEnergy φ := rfl
  rw [congrLog]
  calc ∫ z in sublinearSepPlateau R,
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

#print axioms TwoAxisHelicoid.sublinear_sep_separation_equation
#print axioms TwoAxisHelicoid.sublinear_sep_plateau_log_energy
