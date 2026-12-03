import TwoAxisHelicoid.TwoAxisBlowdownSubsequence
import TwoAxisHelicoid.TwoAxisBlowdownThirdAxisMiss

/-!
# Track A2-9j: Quadratic Curvature Decay vs. Nonzero Blowdown Singularity Dichotomy

For **any** `PaperSurface` `s`:
- **Either** `s` satisfies uniform quadratic curvature decay outside a compact ball:
  `∃ C > 0, ∃ R₀ > 0, ∀ q : s.carrier, R₀ ≤ ‖X q‖ → ‖X q‖ * |A_s(q)| ≤ C`
  (in which case EVERY blowdown of `s` has `S ⊆ {0}` AND uniform `‖y‖ * |A(y)| ≤ C`),
- **Or** there exists an explicit shrinking sequence `a : ℕ → ℝ` (`0 < a n`, `a n → 0`)
  and a compatible regular blowdown atlas `(S, L, l, A, blowup, regular, hits, outside)`
  such that **`∃ x₀ ∈ S, ‖x₀‖ = 1`** (so `x₀ ≠ 0`, directly entering Branch 2 without ever
  hitting an isolated-origin blowdown `S ⊆ {0}`!).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

namespace TwoAxisHelicoid.Paper
open TwoAxisHelicoid
open Complex Set Function Metric Filter Topology InnerProductSpace Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace

private lemma surface_curvature_dilation_9j (s : PaperSurface) {c : ℝ} (hc : 0 < c) (p : s.carrier) :
    surfaceCurvatureScale (fun x => c • s.position x) p = surfaceCurvatureScale s.position p / c := by
  unfold surfaceCurvatureScale
  simpa only [sub_zero] using minimal_chart_curvature_scale_positive_dilation
    (s.regular_charts p) ((chartAt ℂ p).map_source (mem_chart_source ℂ p)) (s.minimal p) hc 0

/-- **Global Dichotomy for Every `PaperSurface`**:
either `‖X(q)‖ · |A_s(q)|` is bounded outside a compact ball (quadratic curvature decay),
or there exists a concrete blowdown sequence `a : ℕ → ℝ` (`0 < a n`, `a n → 0`) with
compatible regular atlas `(S, L, l, A)` possessing a **unit-norm singular point** `x₀ ∈ S`, `‖x₀‖ = 1`! -/
theorem paper_quadratic_decay_or_nonzero_blowdown_singularity (s : PaperSurface) :
    (∃ C > 0, ∃ R₀ > 0, ∀ q : s.carrier,
      R₀ ≤ ‖coordinateToEuclidean (s.position q)‖ →
        ‖coordinateToEuclidean (s.position q)‖ * surfaceCurvatureScale s.position q ≤ C) ∨
    (∃ (a : ℕ → ℝ) (S L : Set E3) (l : Ultrafilter ℕ),
      (∀ n, 0 < a n) ∧ Tendsto a atTop (𝓝 0) ∧ IsClosed S ∧ IsClosed L ∧
      (0 : E3) ∈ S ∧ S ⊆ L ∧ (l : Filter ℕ) ≤ atTop ∧
      (∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ B : ℝ, ∀ᶠ n in atTop, ∃ q : s.carrier,
        a n • coordinateToEuclidean (s.position q) ∈ V ∧
          B < surfaceCurvatureScale (fun w => a n • s.position w) q) ∧
      (∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
        a n • coordinateToEuclidean (s.position q) ∈ V →
          surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B) ∧
      (∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
        a n • coordinateToEuclidean (s.position q) ∈ V) ∧
      (∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
        a n • coordinateToEuclidean (s.position q) ∉ V) ∧
      Nonempty (BlowdownRegularAtlas s a l S L) ∧
      (∃ x₀ ∈ S, ‖x₀‖ = 1)) := by
  by_cases hquad : ∃ C > 0, ∃ R₀ > 0, ∀ q : s.carrier,
      R₀ ≤ ‖coordinateToEuclidean (s.position q)‖ →
        ‖coordinateToEuclidean (s.position q)‖ * surfaceCurvatureScale s.position q ≤ C
  · exact Or.inl hquad
  · right
    push Not at hquad
    have hex : ∀ n : ℕ, ∃ q : s.carrier,
        ((n : ℝ) + 1) ≤ ‖coordinateToEuclidean (s.position q)‖ ∧
        ((n : ℝ) + 1) < ‖coordinateToEuclidean (s.position q)‖ * surfaceCurvatureScale s.position q :=
      fun n => hquad ((n : ℝ) + 1) (by positivity) ((n : ℝ) + 1) (by positivity)
    choose q hq_rad hq_curv using hex
    let a₀ : ℕ → ℝ := fun n => (‖coordinateToEuclidean (s.position (q n))‖)⁻¹
    have ha₀_pos : ∀ n, 0 < a₀ n := fun n => inv_pos.mpr (lt_of_lt_of_le (by positivity) (hq_rad n))
    have ha₀_shrink : Tendsto a₀ atTop (𝓝 0) := by
      refine squeeze_zero (fun n => (ha₀_pos n).le) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
      dsimp only [a₀]
      rw [one_div]
      exact inv_anti₀ (by positivity) (hq_rad n)
    obtain ⟨φ, S, L, l, hmono, hclosedS, hclosedL, h0S, hSL, hfiner,
      hblowup, hregular, hhits, houtside, hA, _⟩ :=
      paper_raw_blowdown_regular_atlas s a₀ ha₀_pos ha₀_shrink
    let y : ℕ → E3 := fun n => a₀ (φ n) • coordinateToEuclidean (s.position (q (φ n)))
    have hy_sphere : ∀ n, y n ∈ sphere (0 : E3) 1 := fun n => by
      rw [mem_sphere_zero_iff_norm]
      dsimp only [y, a₀]
      have hr_pos : 0 < ‖coordinateToEuclidean (s.position (q (φ n)))‖ :=
        lt_of_lt_of_le (by positivity) (hq_rad (φ n))
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos), inv_mul_cancel₀ hr_pos.ne']
    obtain ⟨x₀, hx₀_sph, ψ, hψ_mono, hψ_lim⟩ :=
      (isCompact_sphere (0 : E3) 1).tendsto_subseq hy_sphere
    have hx₀_S : x₀ ∈ S := by
      by_contra hx₀_notS
      obtain ⟨V, hV_nhds, B, hB_ev⟩ := hregular x₀ hx₀_notS
      have hphi_large : ∀ᶠ k in atTop, B < ((φ (ψ k) : ℝ) + 1) := by
        obtain ⟨N, hN⟩ := exists_nat_gt B
        refine Filter.eventually_atTop.mpr ⟨N, fun k hk => ?_⟩
        have hle : (N : ℝ) ≤ (φ (ψ k) : ℝ) := by
          exact_mod_cast hk.trans ((hψ_mono.id_le k).trans (hmono.id_le (ψ k)))
        linarith
      have hB_ev' : ∀ᶠ k in atTop,
          ∀ p : s.carrier, a₀ (φ (ψ k)) • coordinateToEuclidean (s.position p) ∈ V →
            surfaceCurvatureScale (fun w => a₀ (φ (ψ k)) • s.position w) p ≤ B :=
        hψ_mono.tendsto_atTop.eventually hB_ev
      have hy_ev : ∀ᶠ k in atTop, y (ψ k) ∈ V := hψ_lim.eventually hV_nhds
      obtain ⟨k, hyV, hBk, hφB⟩ := (hy_ev.and (hB_ev'.and hphi_large)).exists
      have hleB : surfaceCurvatureScale (fun w => a₀ (φ (ψ k)) • s.position w) (q (φ (ψ k))) ≤ B :=
        hBk (q (φ (ψ k))) hyV
      rw [surface_curvature_dilation_9j s (ha₀_pos (φ (ψ k))) (q (φ (ψ k)))] at hleB
      dsimp only [a₀] at hleB
      rw [div_inv_eq_mul, mul_comm] at hleB
      linarith [hq_curv (φ (ψ k))]
    refine ⟨a₀ ∘ φ, S, L, l, fun n => ha₀_pos (φ n), ha₀_shrink.comp hmono.tendsto_atTop,
      hclosedS, hclosedL, h0S, hSL, hfiner, hblowup, hregular, hhits, houtside, hA,
      x₀, hx₀_S, mem_sphere_zero_iff_norm.mp hx₀_sph⟩

/-- Under global quadratic curvature decay `‖X(q)‖ · |A_s(q)| ≤ C` outside `R₀`, EVERY
blowdown sequence `a_n → 0⁺` satisfies `S ⊆ {0}`! -/
theorem quadratic_decay_implies_blowdown_S_subset_origin
    (s : PaperSurface) {C R₀ : ℝ} (hC : 0 < C)
    (hquad : ∀ q : s.carrier, R₀ ≤ ‖coordinateToEuclidean (s.position q)‖ →
      ‖coordinateToEuclidean (s.position q)‖ * surfaceCurvatureScale s.position q ≤ C)
    {a : ℕ → ℝ} (hpos : ∀ n, 0 < a n) (hshrink : Tendsto a atTop (𝓝 0))
    {S : Set E3}
    (hblowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ q : s.carrier, a n • coordinateToEuclidean (s.position q) ∈ V ∧
        K < surfaceCurvatureScale (fun w => a n • s.position w) q) :
    S ⊆ {(0 : E3)} := by
  intro x hxS
  rw [mem_singleton_iff]
  by_contra hx_ne
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
  let V : Set E3 := ball x (‖x‖ / 2)
  have hV_nhds : V ∈ 𝓝 x := ball_mem_nhds x (half_pos hx_pos)
  have ha_small : ∀ᶠ n in atTop, a n * R₀ < ‖x‖ / 2 :=
    (hshrink.mul_const R₀).eventually (by
      rw [zero_mul]
      exact Iio_mem_nhds (half_pos hx_pos))
  have hbl := hblowup x hxS V hV_nhds (2 * C / ‖x‖)
  obtain ⟨n, ha_n, q, hqV, hqK⟩ := (ha_small.and hbl).exists
  have hnorm_ge : ‖x‖ / 2 < ‖a n • coordinateToEuclidean (s.position q)‖ := by
    have htri := norm_sub_norm_le x (a n • coordinateToEuclidean (s.position q))
    rw [norm_sub_rev, ← dist_eq_norm] at htri
    linarith [mem_ball.mp hqV]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hpos n)] at hnorm_ge
  have hR_le : R₀ ≤ ‖coordinateToEuclidean (s.position q)‖ := by
    nlinarith [ha_n, hnorm_ge, hpos n]
  have hq_bd := hquad q hR_le
  rw [surface_curvature_dilation_9j s (hpos n) q] at hqK
  have hlt2 : 2 * C / ‖x‖ * a n < surfaceCurvatureScale s.position q :=
    (lt_div_iff₀ (hpos n)).mp hqK
  have hcs_nn : 0 ≤ surfaceCurvatureScale s.position q := by
    have hpos_lhs : 0 < 2 * C / ‖x‖ * a n :=
      mul_pos (div_pos (mul_pos zero_lt_two hC) hx_pos) (hpos n)
    linarith
  have hmul : (‖x‖ / 2) * surfaceCurvatureScale s.position q ≤
      (a n * ‖coordinateToEuclidean (s.position q)‖) * surfaceCurvatureScale s.position q :=
    mul_le_mul_of_nonneg_right hnorm_ge.le hcs_nn
  have hmul2 : (a n * ‖coordinateToEuclidean (s.position q)‖) * surfaceCurvatureScale s.position q ≤
      a n * C := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hq_bd (hpos n).le
  have hlt3 : (‖x‖ / 2) * (2 * C / ‖x‖ * a n) < (‖x‖ / 2) * surfaceCurvatureScale s.position q :=
    mul_lt_mul_of_pos_left hlt2 (half_pos hx_pos)
  have hsimp : (‖x‖ / 2) * (2 * C / ‖x‖ * a n) = a n * C := by field_simp [hx_pos.ne']
  linarith

end TwoAxisHelicoid.Paper
