import TwoAxisHelicoid.TwoAxisRegularClosureAndSlab
import TwoAxisHelicoid.TwoAxisSlabExteriorRegularity
import TwoAxisHelicoid.TwoAxisSingularConicalWedge

/-!
# Track A2-9i-1: Unconditional Planar-Leaf Completeness & Isolated Singular Slice

Lightweight module (zero `DifferentialGeometry` imports) combining:
- Module 9d (`TwoAxisRegularClosureAndSlab.regular_closure_leaf_saturated`),
- Module 9e (`TwoAxisSlabExteriorRegularity.single_flat_leaf_isFlatBlowdownPlane_of_countable_slice`,
  `horizontal_flat_plane_axis_singular`, `x1_flat_plane_axis_singular`),
- Module 9g (`TwoAxisSingularConicalWedge.singular_set_avoids_conical_wedge`)

to prove:
1. **`flat_leaf_fills_plane_and_discrete_singularity`**:
   ANY flat regular blowdown leaf `A.leaf x₀` (`x₀ ∈ L \ S`, tangent to `n₀⊥`, with NO a priori
   countability hypothesis on `S ∩ P`!) automatically satisfies:
   - every `z ∈ (P \ A.leaf x₀) \ {0}` is an isolated puncture of `A.leaf x₀` in `P`,
   - `A.leaf x₀ = P \ S`,
   - `(S ∩ P).Countable`, and
   - `IsFlatBlowdownPlane A n₀ ⟪x₀, n₀⟫`.
2. **`flat_leaf_isFlatBlowdownPlane_of_subset_plane`**:
   the same conclusion assuming only `A.leaf x₀ ⊆ {y : E3 | ⟪y, n₀⟫ = c₀}`.
3. **`flat_blowdown_plane_meets_S`**:
   every flat blowdown plane `IsFlatBlowdownPlane A n₀ c₀` intersects the singular set `S`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

namespace TwoAxisHelicoid.Paper
open TwoAxisHelicoid
open Complex Set Function Metric Filter Topology InnerProductSpace Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace

/-! ### Part 1: Elementary Euclidean, Connectivity, and Countability Helpers -/

private lemma orth_equiv_norm_eq_9i1 (T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ))
    (hT_orth : ∀ u v, T u ⬝ᵥ T v = u ⬝ᵥ v) (v : Fin 3 → ℝ) :
    ‖coordinateToEuclidean (T v)‖ = ‖coordinateToEuclidean v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_eq_dot, inner_eq_dot]
  exact hT_orth v v

private lemma orth_equiv_symm_norm_eq_9i1 (T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ))
    (hT_orth : ∀ u v, T u ⬝ᵥ T v = u ⬝ᵥ v) (v : Fin 3 → ℝ) :
    ‖coordinateToEuclidean (T.symm v)‖ = ‖coordinateToEuclidean v‖ := by
  have h := orth_equiv_norm_eq_9i1 T hT_orth (T.symm v)
  rw [T.apply_symm_apply] at h
  exact h.symm

private lemma coordinateToEuclidean_ofLp_9i1 (v : Fin 3 → ℝ) (j : Fin 3) :
    (coordinateToEuclidean v).ofLp j = v j := rfl

private lemma norm_proj_le_norm_9i1 (v : Fin 3 → ℝ) :
    ‖spatialGraphProjection 0 1 v‖ ≤ ‖coordinateToEuclidean v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← real_inner_self_eq_norm_sq, inner_eq_dot]
  simp only [spatialGraphProjection, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearEquiv.coe_coe,
    Complex.equivRealProdCLM_symm_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
    Complex.add_im, Complex.mul_im, zero_add, dotProduct, Fin.sum_univ_three,
    coordinateToEuclidean_ofLp_9i1]
  nlinarith [sq_nonneg (v 2)]

private lemma vec_eq_proj_and_third_9i1 (v : Fin 3 → ℝ) :
    v = ![(spatialGraphProjection 0 1 v).re, (spatialGraphProjection 0 1 v).im, v 2] := by
  ext j
  fin_cases j
  · simp [spatialGraphProjection]
  · simp [spatialGraphProjection]
  · rfl

private lemma isPathConnected_punctured_ball_complex_9i1 {r : ℝ} (hr : 0 < r) :
    IsPathConnected (ball (0 : ℂ) r \ {(0 : ℂ)}) := by
  refine ⟨((r / 2 : ℝ) : ℂ), ⟨by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
    linarith, fun h => (half_pos hr).ne' (Complex.ofReal_eq_zero.mp h)⟩, fun w hw => ?_⟩
  let z₀ : ℂ := ((r / 2 : ℝ) : ℂ)
  have hw_lt : ‖w‖ < r := mem_ball_zero_iff.mp hw.1
  have hw_ne : w ≠ 0 := hw.2
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  let θ : ℝ := Complex.arg w
  let γ : ℝ → ℂ := fun t => (((1 - t) * (r / 2) + t * ‖w‖ : ℝ) : ℂ) * Complex.exp ((t * θ : ℝ) * I)
  have hγ_cont : Continuous γ := by
    have h1 : Continuous (fun t : ℝ => (((1 - t) * (r / 2) + t * ‖w‖ : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const))
    have h2 : Continuous (fun t : ℝ => Complex.exp ((t * θ : ℝ) * I)) :=
      Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).mul
        continuous_const)
    exact h1.mul h2
  refine ⟨⟨⟨fun t : unitInterval => γ t, hγ_cont.comp continuous_subtype_val⟩, ?_, ?_⟩, ?_⟩
  · change γ 0 = z₀
    simp [γ, z₀]
  · change γ 1 = w
    dsimp only [γ, θ]
    simp only [sub_self, zero_mul, one_mul, zero_add]
    exact Complex.norm_mul_exp_arg_mul_I w
  · intro t
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have hrad_pos : 0 < (1 - (t : ℝ)) * (r / 2) + (t : ℝ) * ‖w‖ := by
      have h1 : 0 ≤ (1 - (t : ℝ)) * (r / 2) := mul_nonneg (sub_nonneg.mpr ht1) (half_pos hr).le
      by_cases ht_eq : (t : ℝ) = 0
      · rw [ht_eq]; linarith
      · have htp : 0 < (t : ℝ) := lt_of_le_of_ne ht0 (Ne.symm ht_eq)
        linarith [mul_pos htp hw_pos]
    have hrad_lt : (1 - (t : ℝ)) * (r / 2) + (t : ℝ) * ‖w‖ < r := by
      nlinarith [hw_lt, hr, ht0, ht1]
    have hnorm : ‖γ t‖ = (1 - (t : ℝ)) * (r / 2) + (t : ℝ) * ‖w‖ := by
      dsimp only [γ]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrad_pos,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    exact ⟨mem_ball_zero_iff.mpr (hnorm.symm ▸ hrad_lt), fun h0 => by
      change γ t = 0 at h0
      rw [h0, norm_zero] at hnorm; linarith⟩

private lemma isPathConnected_complex_sdiff_pt_9i1 (c : ℂ) :
    IsPathConnected (({c} : Set ℂ)ᶜ) := by
  have h1 : IsPathConnected (({(0 : ℂ)} : Set ℂ)ᶜ) := by
    refine ⟨(1 : ℂ), by simp, fun w hw => ?_⟩
    have hw_ne : w ≠ 0 := hw
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    let θ : ℝ := Complex.arg w
    let γ : ℝ → ℂ := fun t => (((1 - t) * 1 + t * ‖w‖ : ℝ) : ℂ) * Complex.exp ((t * θ : ℝ) * I)
    have hγ_cont : Continuous γ :=
      (Complex.continuous_ofReal.comp (((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const))).mul
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).mul
          continuous_const))
    refine ⟨⟨⟨fun t : unitInterval => γ t, hγ_cont.comp continuous_subtype_val⟩, ?_, ?_⟩, ?_⟩
    · change γ 0 = 1; simp [γ]
    · change γ 1 = w
      dsimp only [γ, θ]
      simp only [sub_self, zero_mul, one_mul, zero_add]
      exact Complex.norm_mul_exp_arg_mul_I w
    · intro t
      have ht0 : 0 ≤ (t : ℝ) := t.2.1
      have ht1 : (t : ℝ) ≤ 1 := t.2.2
      have hrad_pos : 0 < (1 - (t : ℝ)) * 1 + (t : ℝ) * ‖w‖ := by
        by_cases ht_eq : (t : ℝ) = 0
        · rw [ht_eq]; norm_num
        · linarith [mul_nonneg (sub_nonneg.mpr ht1) zero_le_one,
            mul_pos (lt_of_le_of_ne ht0 (Ne.symm ht_eq)) hw_pos]
      have hnorm : ‖γ t‖ = (1 - (t : ℝ)) * 1 + (t : ℝ) * ‖w‖ := by
        dsimp only [γ]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrad_pos,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      intro h0
      rw [mem_singleton_iff] at h0
      change γ t = 0 at h0
      rw [h0, norm_zero] at hnorm
      linarith
  have himg : (fun z : ℂ => z + c) '' ({(0 : ℂ)} : Set ℂ)ᶜ = ({c} : Set ℂ)ᶜ := by
    ext w; constructor
    · rintro ⟨z, hz, rfl⟩ hc
      exact hz (by simpa using hc)
    · intro hw
      refine ⟨w - c, fun h0 => hw (sub_eq_zero.mp h0), sub_add_cancel w c⟩
  rw [← himg]
  exact h1.image (continuous_id.add continuous_const)

private lemma plane_isometry_param_9i1 {n₀ : E3} (hn₀ : ‖n₀‖ = 1) (p₀ : E3) :
    ∃ Φ : ℂ → E3, Continuous Φ ∧
      (∀ z : ℂ, ⟪Φ z, n₀⟫ = ⟪p₀, n₀⟫) ∧
      Φ 0 = p₀ ∧
      (∀ z₁ z₂ : ℂ, dist (Φ z₁) (Φ z₂) = dist z₁ z₂) ∧
      range Φ = {y : E3 | ⟪y, n₀⟫ = ⟪p₀, n₀⟫} := by
  obtain ⟨T, hT_orth, _, hT2⟩ := exists_orthogonal_frame_sending_normal_to_e3 hn₀
  let Φ : ℂ → E3 := fun z => p₀ + coordinateToEuclidean (T.symm ![z.re, z.im, 0])
  have hΦ_cont : Continuous Φ := by
    have hvec : Continuous (fun z : ℂ => (![z.re, z.im, 0] : Fin 3 → ℝ)) :=
      continuous_pi fun j => by
        fin_cases j
        · exact Complex.continuous_re
        · exact Complex.continuous_im
        · exact continuous_const
    exact continuous_const.add (coordinateToEuclidean.continuous.comp (T.symm.continuous.comp hvec))
  have hΦ_plane (z : ℂ) : ⟪Φ z, n₀⟫ = ⟪p₀, n₀⟫ := by
    dsimp only [Φ]
    rw [inner_add_left, ← hT2 (coordinateToEuclidean (T.symm ![z.re, z.im, 0]))]
    change ⟪p₀, n₀⟫ + T (T.symm ![z.re, z.im, 0]) 2 = ⟪p₀, n₀⟫
    rw [T.apply_symm_apply]; simp
  have hΦ_zero : Φ 0 = p₀ := by
    dsimp only [Φ]
    have h0 : (![(0 : ℂ).re, (0 : ℂ).im, 0] : Fin 3 → ℝ) = 0 := by ext j; fin_cases j <;> simp
    rw [h0, map_zero, map_zero, add_zero]
  have hΦ_dist (z₁ z₂ : ℂ) : dist (Φ z₁) (Φ z₂) = dist z₁ z₂ := by
    dsimp only [Φ]
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← map_sub, ← map_sub,
      orth_equiv_symm_norm_eq_9i1 T hT_orth]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, inner_eq_dot, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hsub : (![z₁.re, z₁.im, 0] - ![z₂.re, z₂.im, 0] : Fin 3 → ℝ) = ![z₁.re - z₂.re, z₁.im - z₂.im, 0] := by
      ext j; fin_cases j <;> simp
    rw [hsub]
    simp only [dotProduct, Fin.sum_univ_three, coordinateToEuclidean_ofLp_9i1,
      Complex.sub_re, Complex.sub_im]
    change (z₁.re - z₂.re) * (z₁.re - z₂.re) + (z₁.im - z₂.im) * (z₁.im - z₂.im) + 0 * 0 =
      (z₁.re - z₂.re) * (z₁.re - z₂.re) + (z₁.im - z₂.im) * (z₁.im - z₂.im)
    ring
  have hΦ_range : range Φ = {y : E3 | ⟪y, n₀⟫ = ⟪p₀, n₀⟫} := by
    ext y; constructor
    · rintro ⟨z, rfl⟩; exact hΦ_plane z
    · intro hy
      let v : Fin 3 → ℝ := T (y - p₀).ofLp
      have hv2 : v 2 = 0 := by
        have h1 := hT2 (y - p₀)
        change T (y - p₀).ofLp 2 = ⟪y - p₀, n₀⟫ at h1
        rw [inner_sub_left, hy, sub_self] at h1
        exact h1
      let z : ℂ := ⟨v 0, v 1⟩
      refine ⟨z, ?_⟩
      dsimp only [Φ]
      have hvec : ![z.re, z.im, 0] = T (y - p₀).ofLp := by
        ext j; fin_cases j
        · rfl
        · rfl
        · exact hv2.symm
      rw [hvec, T.symm_apply_apply]
      change p₀ + (y - p₀) = y
      abel
  exact ⟨Φ, hΦ_cont, hΦ_plane, hΦ_zero, hΦ_dist, hΦ_range⟩

private lemma isPathConnected_plane_punctured_ball_9i1 {n₀ : E3} (hn₀ : ‖n₀‖ = 1)
    {z : E3} {c₀ r : ℝ} (hz : ⟪z, n₀⟫ = c₀) (hr : 0 < r) :
    IsPathConnected (({y : E3 | ⟪y, n₀⟫ = c₀} ∩ ball z r) \ {z}) := by
  obtain ⟨Φ, hΦ_cont, _, hΦ0, hΦ_dist, hΦ_range⟩ := plane_isometry_param_9i1 hn₀ z
  have himg : Φ '' (ball (0 : ℂ) r \ {(0 : ℂ)}) = ({y : E3 | ⟪y, n₀⟫ = c₀} ∩ ball z r) \ {z} := by
    ext y; constructor
    · rintro ⟨w, ⟨hw_ball, hw_ne⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · have hmem : Φ w ∈ range Φ := ⟨w, rfl⟩
        rw [hΦ_range] at hmem
        exact hmem.trans hz
      · rw [mem_ball, ← hΦ0, hΦ_dist]
        exact mem_ball.mp hw_ball
      · intro heq
        have hd : dist w 0 = 0 := by
          rw [← hΦ_dist, hΦ0, heq, dist_self]
        exact hw_ne (dist_eq_zero.mp hd)
    · rintro ⟨⟨hy_plane, hy_ball⟩, hy_ne⟩
      have hmem : y ∈ range Φ := by rw [hΦ_range]; exact hy_plane.trans hz.symm
      obtain ⟨w, rfl⟩ := hmem
      refine ⟨w, ⟨?_, ?_⟩, rfl⟩
      · rw [mem_ball, ← hΦ_dist, hΦ0]; exact mem_ball.mp hy_ball
      · intro hw0; rw [mem_singleton_iff] at hw0; apply hy_ne; rw [mem_singleton_iff, hw0, hΦ0]
  rw [← himg]
  exact (isPathConnected_punctured_ball_complex_9i1 hr).image hΦ_cont

private lemma isPathConnected_plane_sdiff_origin_9i1 {n₀ : E3} (hn₀ : ‖n₀‖ = 1)
    (p₀ : E3) :
    IsPathConnected ({y : E3 | ⟪y, n₀⟫ = ⟪p₀, n₀⟫} \ {(0 : E3)}) := by
  obtain ⟨Φ, hΦ_cont, _, _, hΦ_dist, hΦ_range⟩ := plane_isometry_param_9i1 hn₀ p₀
  by_cases h0 : (0 : E3) ∈ {y : E3 | ⟪y, n₀⟫ = ⟪p₀, n₀⟫}
  · have hmem : (0 : E3) ∈ range Φ := by rw [hΦ_range]; exact h0
    obtain ⟨c, hc⟩ := hmem
    have himg : Φ '' ({c} : Set ℂ)ᶜ = {y : E3 | ⟪y, n₀⟫ = ⟪p₀, n₀⟫} \ {(0 : E3)} := by
      ext y; constructor
      · rintro ⟨w, hw, rfl⟩
        refine ⟨hΦ_range ▸ ⟨w, rfl⟩, fun h0' => hw ?_⟩
        have hd : dist w c = 0 := by rw [← hΦ_dist, h0', hc, dist_self]
        exact dist_eq_zero.mp hd
      · rintro ⟨hy_plane, hy_ne⟩
        obtain ⟨w, rfl⟩ := hΦ_range ▸ hy_plane
        exact ⟨w, fun hwc => hy_ne (by rw [mem_singleton_iff] at hwc ⊢; rw [hwc, hc]), rfl⟩
    rw [← himg]
    exact (isPathConnected_complex_sdiff_pt_9i1 c).image hΦ_cont
  · have heq : {y : E3 | ⟪y, n₀⟫ = ⟪p₀, n₀⟫} \ {(0 : E3)} = Φ '' univ := by
      rw [image_univ, hΦ_range]
      ext y; constructor
      · exact fun h => h.1
      · exact fun hy => ⟨hy, fun h0' => h0 (h0' ▸ hy)⟩
    rw [heq]
    exact isPathConnected_univ.image hΦ_cont

private lemma countable_of_isolated_points_E3_9i1 {E : Set E3}
    (hiso : ∀ z ∈ E, ∃ ρ > 0, ball z ρ ∩ E ⊆ {z}) :
    E.Countable := by
  have hex : ∀ z : E, ∃ q : Fin 3 → ℚ, ∃ ρ > 0,
      ball z.1 ρ ∩ E ⊆ {z.1} ∧ dist (coordinateToEuclidean (fun j => (q j : ℝ))) z.1 < ρ / 2 := by
    intro ⟨z, hz⟩
    obtain ⟨ρ, hρ_pos, hρ⟩ := hiso z hz
    have hq_j : ∀ j : Fin 3, ∃ r : ℚ, |(r : ℝ) - z j| < ρ / 4 := fun j => by
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show z j - ρ / 4 < z j + ρ / 4 by linarith)
      exact ⟨r, abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩⟩
    choose q hq using hq_j
    refine ⟨q, ρ, hρ_pos, hρ, ?_⟩
    rw [dist_eq_norm]
    apply (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [← real_inner_self_eq_norm_sq, inner_eq_dot]
    simp only [dotProduct, Fin.sum_univ_three]
    change ((q 0 : ℝ) - z 0) * ((q 0 : ℝ) - z 0) +
        ((q 1 : ℝ) - z 1) * ((q 1 : ℝ) - z 1) +
        ((q 2 : ℝ) - z 2) * ((q 2 : ℝ) - z 2) < (ρ / 2) ^ 2
    have hs (j : Fin 3) : ((q j : ℝ) - z j) * ((q j : ℝ) - z j) < (ρ / 4) ^ 2 := by
      rw [← sq, ← sq_abs]; exact pow_lt_pow_left₀ (hq j) (abs_nonneg _) (by norm_num)
    have h0 := hs 0
    have h1 := hs 1
    have h2 := hs 2
    nlinarith [sq_nonneg ρ]
  choose q ρ hρ_pos hρ_iso hdist using hex
  have hq_inj : Injective q := by
    intro z₁ z₂ hqeq
    by_contra hne
    have h12 : dist z₁.1 z₂.1 < ρ z₁ / 2 + ρ z₂ / 2 := by
      calc dist z₁.1 z₂.1
          ≤ dist z₁.1 (coordinateToEuclidean (fun j => (q z₁ j : ℝ))) +
              dist (coordinateToEuclidean (fun j => (q z₁ j : ℝ))) z₂.1 := dist_triangle _ _ _
        _ = dist (coordinateToEuclidean (fun j => (q z₁ j : ℝ))) z₁.1 +
              dist (coordinateToEuclidean (fun j => (q z₂ j : ℝ))) z₂.1 := by rw [dist_comm, hqeq]
        _ < ρ z₁ / 2 + ρ z₂ / 2 := add_lt_add (hdist z₁) (hdist z₂)
    rcases le_total (ρ z₁) (ρ z₂) with hle | hle
    · have hmem : z₁.1 ∈ ball z₂.1 (ρ z₂) ∩ E :=
        ⟨mem_ball.mpr (by linarith), z₁.2⟩
      exact hne (Subtype.ext (mem_singleton_iff.mp (hρ_iso z₂ hmem)))
    · have hmem : z₂.1 ∈ ball z₁.1 (ρ z₁) ∩ E :=
        ⟨mem_ball.mpr (by rw [dist_comm]; linarith), z₂.2⟩
      exact hne (Subtype.ext (mem_singleton_iff.mp (hρ_iso z₁ hmem)).symm)
  have : Countable E := hq_inj.countable
  exact Set.to_countable E

/-! ### Part 2: Tangent-Plane Orthogonality & Clopenness of Flat Leaves -/

private lemma tangentPlane_orth_of_leaf_subset_plane_9i1
    {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) {x : E3} (hx : x ∈ L \ S)
    {n₀ : E3} {c₀ : ℝ} (hsub : A.leaf x ⊆ {y : E3 | ⟪y, n₀⟫ = c₀}) :
    ∀ y ∈ A.leaf x, ∀ v ∈ A.tangentPlane y, ⟪coordinateToEuclidean v, n₀⟫ = 0 := by
  intro y hy v hv
  have hy_reg : y ∈ L \ S := A.leaf_subset_regular hx hy
  let Q := A.patches y hy_reg
  obtain ⟨r, hr_pos, _, _, hQ_leaf⟩ := A.leaf_contains_patch_nbhd hx hy Q
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (1 / 4096) := mem_ball_self (by norm_num)
  rw [← A.tangentPlane_eq_of_patch hy_reg Q h0 Q.center] at hv
  obtain ⟨ζ, rfl⟩ := hv
  let Llin : (Fin 3 → ℝ) →L[ℝ] ℝ := (innerSL ℝ n₀).comp coordinateToEuclidean
  let φ : ℂ → ℝ := fun w => Llin (Q.position w)
  have hφ_const : φ =ᶠ[𝓝 (0 : ℂ)] fun _ => c₀ := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr_pos)] with w hw
    have hmem : coordinateToEuclidean (Q.position w) ∈ A.leaf x := (hQ_leaf w hw).1
    change ⟪n₀, coordinateToEuclidean (Q.position w)⟫ = c₀
    rw [real_inner_comm]
    exact hsub hmem
  have hfd0 : fderiv ℝ φ 0 = 0 := by
    rw [hφ_const.fderiv_eq]
    exact fderiv_const_apply c₀
  have hchain : HasFDerivAt φ (Llin.comp (fderiv ℝ Q.position 0)) 0 :=
    Llin.hasFDerivAt.comp 0 (Q.analytic 0 h0).differentiableAt.hasFDerivAt
  have heq : Llin.comp (fderiv ℝ Q.position 0) = 0 := hchain.fderiv.symm.trans hfd0
  have happ : Llin (fderiv ℝ Q.position 0 ζ) = 0 := by
    have := congrArg (fun f : ℂ →L[ℝ] ℝ => f ζ) heq
    simpa using this
  change ⟪n₀, coordinateToEuclidean (fderiv ℝ Q.position 0 ζ)⟫ = 0 at happ
  rw [real_inner_comm] at happ
  exact happ

private lemma flat_leaf_clopen_in_plane_sdiff_S_9i1
    {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} (hfiner : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {x₀ n₀ : E3} (hx₀ : x₀ ∈ L \ S) (hn₀ : ‖n₀‖ = 1)
    (horth : ∀ y ∈ A.leaf x₀, ∀ v ∈ A.tangentPlane y, ⟪coordinateToEuclidean v, n₀⟫ = 0) :
    closure (A.leaf x₀) ∩ ({y : E3 | ⟪y, n₀⟫ = ⟪x₀, n₀⟫} \ S) = A.leaf x₀ := by
  let P : Set E3 := {y : E3 | ⟪y, n₀⟫ = ⟪x₀, n₀⟫}
  have hU_sub_P : A.leaf x₀ ⊆ P := A.leaf_contained_in_plane_of_constant_normal x₀ n₀ horth
  have hP_closed : IsClosed P := isClosed_eq (continuous_id.inner continuous_const) continuous_const
  have hcl_P : closure (A.leaf x₀) ⊆ P := closure_minimal hU_sub_P hP_closed
  have hcl_L : closure (A.leaf x₀) ⊆ L :=
    closure_minimal (fun y hy => (A.leaf_subset_regular hx₀ hy).1) A.closedL
  ext y; constructor
  · rintro ⟨hy_cl, _, hy_notS⟩
    have hy_reg : y ∈ L \ S := ⟨hcl_L hy_cl, hy_notS⟩
    have hleaf_y_cl : A.leaf y ⊆ closure (A.leaf x₀) :=
      regular_closure_leaf_saturated hfiner A regular hits outside
        (fun z hz => A.leaf_subset_regular hx₀ hz)
        (fun z hz w hw => Relation.EqvGen.trans x₀ z w hz hw)
        hy_cl hy_reg
    have hleaf_y_P : A.leaf y ⊆ P := hleaf_y_cl.trans hcl_P
    have horth_y := tangentPlane_orth_of_leaf_subset_plane_9i1 A hy_reg hleaf_y_P
    obtain ⟨W_y, hWy_open, hWy_eq⟩ := A.leaf_open_in_plane_of_constant_normal hy_reg hn₀ horth_y
    have hy_Wy : y ∈ W_y := (hWy_eq ▸ A.mem_leaf_self y).1
    obtain ⟨w, hw_Wy, hw_U⟩ := (_root_.mem_closure_iff.mp hy_cl) W_y hWy_open hy_Wy
    have hw_y_plane : ⟪w, n₀⟫ = ⟪y, n₀⟫ := (hU_sub_P hw_U).trans (hcl_P hy_cl).symm
    have hw_leaf_y : w ∈ A.leaf y := hWy_eq.symm ▸ ⟨hw_Wy, hw_y_plane⟩
    rcases A.leaf_eq_or_disjoint x₀ y with heq | hdisj
    · exact heq.symm ▸ A.mem_leaf_self y
    · exact (Set.disjoint_left.mp hdisj hw_U hw_leaf_y).elim
  · intro hy
    exact ⟨subset_closure hy, hU_sub_P hy, (A.leaf_subset_regular hx₀ hy).2⟩

private lemma connected_subset_plane_sdiff_S_subset_leaf_9i1
    {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} (hfiner : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {x₀ n₀ : E3} (hx₀ : x₀ ∈ L \ S) (hn₀ : ‖n₀‖ = 1)
    (horth : ∀ y ∈ A.leaf x₀, ∀ v ∈ A.tangentPlane y, ⟪coordinateToEuclidean v, n₀⟫ = 0)
    {K : Set E3} (hK_conn : IsPreconnected K)
    (hK_sub : K ⊆ {y : E3 | ⟪y, n₀⟫ = ⟪x₀, n₀⟫} \ S)
    (hK_hit : (K ∩ A.leaf x₀).Nonempty) :
    K ⊆ A.leaf x₀ := by
  obtain ⟨W, hW_open, hW_eq⟩ := A.leaf_open_in_plane_of_constant_normal hx₀ hn₀ horth
  have hcl_eq := flat_leaf_clopen_in_plane_sdiff_S_9i1 hfiner A regular hits outside hx₀ hn₀ horth
  let subU : Set K := {p : K | p.1 ∈ A.leaf x₀}
  have hsub_open : IsOpen subU := by
    have heq : subU = (Subtype.val : K → E3) ⁻¹' W := by
      ext ⟨p, hp⟩
      change p ∈ A.leaf x₀ ↔ p ∈ W
      rw [hW_eq]
      exact ⟨fun h => h.1, fun hw => ⟨hw, (hK_sub hp).1⟩⟩
    rw [heq]
    exact hW_open.preimage continuous_subtype_val
  have hsub_closed : IsClosed subU := by
    have heq : subU = (Subtype.val : K → E3) ⁻¹' closure (A.leaf x₀) := by
      ext ⟨p, hp⟩
      change p ∈ A.leaf x₀ ↔ p ∈ closure (A.leaf x₀)
      constructor
      · exact fun h => subset_closure h
      · intro hc
        rw [← hcl_eq]
        exact ⟨hc, hK_sub hp⟩
    rw [heq]
    exact isClosed_closure.preimage continuous_subtype_val
  have : PreconnectedSpace K := isPreconnected_iff_preconnectedSpace.mp hK_conn
  obtain ⟨y, hyK, hyU⟩ := hK_hit
  have hmem : (⟨y, hyK⟩ : K) ∈ subU := hyU
  rcases isClopen_iff.mp ⟨hsub_closed, hsub_open⟩ with hemp | huniv
  · exfalso; rw [hemp] at hmem; exact hmem
  · intro p hp
    have : (⟨p, hp⟩ : K) ∈ subU := by rw [huniv]; trivial
    exact this

/-! ### Part 3: Unconditional Flat-Leaf Completeness & Isolated Singularities -/

set_option maxHeartbeats 3200000 in
/-- **Unconditional Planar-Leaf Completeness & Discrete Singular Slice**:
for ANY flat regular blowdown leaf `A.leaf x₀` (`x₀ ∈ L \ S`, tangent to `n₀⊥`), with NO countability
hypothesis on `S ∩ P`:
1. every nonzero point `z ∈ (P \ A.leaf x₀) \ {0}` is an isolated puncture of `A.leaf x₀` in `P`,
2. `A.leaf x₀ = P \ S`,
3. `(S ∩ P).Countable`, and
4. `IsFlatBlowdownPlane A n₀ ⟪x₀, n₀⟫`. -/
theorem flat_leaf_fills_plane_and_discrete_singularity
    (cm : OneSidedEmbeddedMinimalDiskEstimate) (s : PaperSurface)
    {N : s.carrier → E3} (hN_cont : Continuous N) (hN_unit : ∀ q, ‖N q‖ = 1)
    (hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (a : ℕ → ℝ) (shrinks : Tendsto a atTop (𝓝 0))
    {l : Ultrafilter ℕ} (hfiner : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {x₀ n₀ : E3} (hx₀ : x₀ ∈ L \ S) (hn₀ : ‖n₀‖ = 1)
    (horth : ∀ y ∈ A.leaf x₀, ∀ v ∈ A.tangentPlane y, ⟪coordinateToEuclidean v, n₀⟫ = 0) :
    (∀ z ∈ ({y : E3 | ⟪y, n₀⟫ = ⟪x₀, n₀⟫} \ A.leaf x₀) \ {(0 : E3)},
      ∃ ρ > 0, ({y : E3 | ⟪y, n₀⟫ = ⟪x₀, n₀⟫} ∩ ball z ρ) \ {z} ⊆ A.leaf x₀) ∧
    A.leaf x₀ = {y : E3 | ⟪y, n₀⟫ = ⟪x₀, n₀⟫} \ S ∧
    (S ∩ {y : E3 | ⟪y, n₀⟫ = ⟪x₀, n₀⟫}).Countable ∧
    IsFlatBlowdownPlane A n₀ ⟪x₀, n₀⟫ := by
  let P : Set E3 := {y : E3 | ⟪y, n₀⟫ = ⟪x₀, n₀⟫}
  let U : Set E3 := A.leaf x₀
  have hU_sub_P : U ⊆ P := A.leaf_contained_in_plane_of_constant_normal x₀ n₀ horth
  have hP_closed : IsClosed P := isClosed_eq (continuous_id.inner continuous_const) continuous_const
  obtain ⟨W_U, hWU_open, hWU_eq⟩ := A.leaf_open_in_plane_of_constant_normal hx₀ hn₀ horth
  have hWU_eq' : U = W_U ∩ P := hWU_eq
  have hcl_eq : closure U ∩ (P \ S) = U :=
    flat_leaf_clopen_in_plane_sdiff_S_9i1 hfiner A regular hits outside hx₀ hn₀ horth
  -- Pick an orthonormal basis `{e_a, e_b}` of `n₀⊥`
  obtain ⟨T_P, hTP_orth, _, hTP2⟩ := exists_orthogonal_frame_sending_normal_to_e3 hn₀
  let e_a : E3 := coordinateToEuclidean (T_P.symm ![1, 0, 0])
  let e_b : E3 := coordinateToEuclidean (T_P.symm ![0, 1, 0])
  have hea_norm : ‖e_a‖ = 1 := by
    have h1 := orth_equiv_symm_norm_eq_9i1 T_P hTP_orth ![1, 0, 0]
    rw [h1]
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← real_inner_self_eq_norm_sq, inner_eq_dot]
    simp [dotProduct, Fin.sum_univ_three]
  have heb_norm : ‖e_b‖ = 1 := by
    have h1 := orth_equiv_symm_norm_eq_9i1 T_P hTP_orth ![0, 1, 0]
    rw [h1]
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← real_inner_self_eq_norm_sq, inner_eq_dot]
    simp [dotProduct, Fin.sum_univ_three]
  have hea_in : ⟪e_a, e_a⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hea_norm, one_pow]
  have heb_in : ⟪e_b, e_b⟫ = 1 := by rw [real_inner_self_eq_norm_sq, heb_norm, one_pow]
  have hea_orth : ⟪e_a, n₀⟫ = 0 := by
    rw [← hTP2 e_a]; change T_P (T_P.symm ![1, 0, 0]) 2 = 0; rw [T_P.apply_symm_apply]; rfl
  have heb_orth : ⟪e_b, n₀⟫ = 0 := by
    rw [← hTP2 e_b]; change T_P (T_P.symm ![0, 1, 0]) 2 = 0; rw [T_P.apply_symm_apply]; rfl
  have heab_orth : ⟪e_a, e_b⟫ = 0 := by
    rw [inner_eq_dot]
    have h1 := hTP_orth (T_P.symm ![1, 0, 0]) (T_P.symm ![0, 1, 0])
    rw [T_P.apply_symm_apply, T_P.apply_symm_apply] at h1
    change (T_P.symm ![1, 0, 0]) ⬝ᵥ (T_P.symm ![0, 1, 0]) = 0
    rw [← h1]; simp [dotProduct, Fin.sum_univ_three]
  have heba_orth : ⟪e_b, e_a⟫ = 0 := by rw [real_inner_comm]; exact heab_orth
  have hdecomp_plane : ∀ v : E3, ⟪v, n₀⟫ = 0 → v = ⟪v, e_a⟫ • e_a + ⟪v, e_b⟫ • e_b := by
    intro v hv
    have hv2 : T_P v.ofLp 2 = 0 := (hTP2 v).trans hv
    have hvec : T_P v.ofLp = (T_P v.ofLp 0) • ![1, 0, 0] + (T_P v.ofLp 1) • ![0, 1, 0] := by
      ext j; fin_cases j <;> simp [hv2]
    have hv_eq : v = (T_P v.ofLp 0) • e_a + (T_P v.ofLp 1) • e_b := by
      have h1 := congrArg (fun w => coordinateToEuclidean (T_P.symm w)) hvec
      rw [T_P.symm_apply_apply, map_add, map_add, map_smul, map_smul, map_smul, map_smul] at h1
      exact h1
    have hca : ⟪v, e_a⟫ = T_P v.ofLp 0 := by
      conv_lhs => rw [hv_eq]
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hea_in, heba_orth]; ring
    have hcb : ⟪v, e_b⟫ = T_P v.ofLp 1 := by
      conv_lhs => rw [hv_eq]
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, heb_in, heab_orth]; ring
    rw [hca, hcb]; exact hv_eq
  let W_open : Set E3 := {z ∈ P \ {(0 : E3)} | ∃ ρ > 0, (P ∩ ball z ρ) \ {z} ⊆ U}
  have hU_sub_Wopen : U \ {(0 : E3)} ⊆ W_open := by
    intro z ⟨hzU, hz0⟩
    have hzW : z ∈ W_U := by rw [hWU_eq'] at hzU; exact hzU.1
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp hWU_open z hzW
    refine ⟨⟨hU_sub_P hzU, hz0⟩, ρ, hρ_pos, fun y hy => ?_⟩
    rw [hWU_eq']
    exact ⟨hρ_sub hy.1.2, hy.1.1⟩
  have hWopen_sub_clU : W_open ⊆ closure U := by
    intro z ⟨⟨hzP, _⟩, ρ, hρ_pos, hρ_sub⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    let t : ℝ := min ρ ε / 2
    have ht_pos : 0 < t := half_pos (lt_min hρ_pos hε)
    have ht_lt_ρ : t < ρ := by dsimp [t]; linarith [min_le_left ρ ε]
    have ht_lt_ε : t < ε := by dsimp [t]; linarith [min_le_right ρ ε]
    let y : E3 := z + t • e_a
    have hy_P : y ∈ P := by
      change ⟪z + t • e_a, n₀⟫ = ⟪x₀, n₀⟫
      rw [inner_add_left, real_inner_smul_left, hea_orth, mul_zero, add_zero]
      exact hzP
    have hy_dist : dist y z = t := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos,
        hea_norm, mul_one]
    have hy_U : y ∈ U := hρ_sub ⟨⟨hy_P, mem_ball.mpr (hy_dist.trans_lt ht_lt_ρ)⟩, fun heq => by
      rw [heq, dist_self] at hy_dist; linarith⟩
    exact ⟨y, hy_U, by rw [dist_comm, hy_dist]; exact ht_lt_ε⟩
  have hWopen_open_in_P : ∀ z ∈ W_open, ∃ δ > 0, P ∩ ball z δ ⊆ W_open := by
    intro z ⟨⟨hzP, hz0⟩, ρ, hρ_pos, hρ_sub⟩
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    let δ : ℝ := min ρ (‖z‖ / 2)
    have hδ_pos : 0 < δ := lt_min hρ_pos (half_pos hz_pos)
    refine ⟨δ, hδ_pos, fun y ⟨hyP, hy_ball⟩ => ?_⟩
    by_cases hyz : y = z
    · rw [hyz]; exact ⟨⟨hzP, hz0⟩, ρ, hρ_pos, hρ_sub⟩
    · have hy_ne0 : y ≠ 0 := by
        intro hy0
        have hlt : dist y z < ‖z‖ / 2 := lt_of_lt_of_le (mem_ball.mp hy_ball) (min_le_right _ _)
        rw [hy0, dist_zero_left] at hlt
        linarith
      have hy_U : y ∈ U := hρ_sub ⟨⟨hyP, mem_ball.mpr (lt_of_lt_of_le (mem_ball.mp hy_ball) (min_le_left _ _))⟩, hyz⟩
      exact hU_sub_Wopen ⟨hy_U, hy_ne0⟩
  have hWopen_ne : W_open.Nonempty := by
    by_cases hx0_zero : x₀ = 0
    · have hx0_WU : x₀ ∈ W_U := by
        have hm : x₀ ∈ U := A.mem_leaf_self x₀
        rw [hWU_eq'] at hm; exact hm.1
      obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp hWU_open x₀ hx0_WU
      let y : E3 := x₀ + (ρ / 2) • e_a
      have hy_U : y ∈ U := by
        rw [hWU_eq']
        refine ⟨hρ_sub (mem_ball.mpr ?_), ?_⟩
        · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_pos (half_pos hρ_pos), hea_norm, mul_one]; linarith
        · change ⟪x₀ + (ρ / 2) • e_a, n₀⟫ = ⟪x₀, n₀⟫
          rw [inner_add_left, real_inner_smul_left, hea_orth, mul_zero, add_zero]
      have hy_ne0 : y ≠ 0 := by
        intro hy0
        have hnorm : ‖y‖ = ρ / 2 := by
          dsimp only [y]; rw [hx0_zero, zero_add, norm_smul, Real.norm_eq_abs,
            abs_of_pos (half_pos hρ_pos), hea_norm, mul_one]
        rw [hy0, norm_zero] at hnorm; linarith
      exact ⟨y, hU_sub_Wopen ⟨hy_U, hy_ne0⟩⟩
    · exact ⟨x₀, hU_sub_Wopen ⟨A.mem_leaf_self x₀, hx0_zero⟩⟩
  -- Key step: `W_open` is CLOSED in `P \ {0}` (Hopf ball + Conical Wedge + 1D IVT)!
  have hWopen_closed_in_P0 : closure W_open ∩ (P \ {(0 : E3)}) ⊆ W_open := by
    intro z_0 ⟨hz0_cl, hz0_P, hz0_ne⟩
    by_contra hz0_not
    have hz0_pos : 0 < ‖z_0‖ := norm_pos_iff.mpr hz0_ne
    obtain ⟨x₁, hx₁_W, hx₁_dist⟩ := (Metric.mem_closure_iff.mp hz0_cl) (‖z_0‖ / 4) (by positivity)
    let B_bad : Set E3 := P \ W_open
    have hB_closed : IsClosed B_bad := by
      rw [← isOpen_compl_iff]
      rw [Metric.isOpen_iff]
      intro y hy
      by_cases hyP : y ∈ P
      · have hyW : y ∈ W_open := by
          by_contra hnot; exact hy ⟨hyP, hnot⟩
        obtain ⟨δ, hδ_pos, hδ_sub⟩ := hWopen_open_in_P y hyW
        exact ⟨δ, hδ_pos, fun w hw hbad => hbad.2 (hδ_sub ⟨hbad.1, hw⟩)⟩
      · obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hP_closed.isOpen_compl y hyP
        exact ⟨δ, hδ_pos, fun w hw hbad => hδ_sub hw hbad.1⟩
    have hz0_B : z_0 ∈ B_bad := ⟨hz0_P, hz0_not⟩
    let K_cmp : Set E3 := closedBall x₁ (dist x₁ z_0) ∩ B_bad
    have hK_cmp : IsCompact K_cmp := (isCompact_closedBall x₁ (dist x₁ z_0)).inter_right hB_closed
    have hK_ne : K_cmp.Nonempty := ⟨z_0, mem_closedBall.mpr (by rw [dist_comm]), hz0_B⟩
    obtain ⟨z, ⟨hz_cb, hz_B⟩, hz_min⟩ := hK_cmp.exists_isMinOn hK_ne
      (continuous_const.dist continuous_id).continuousOn
    let r : ℝ := dist x₁ z
    obtain ⟨δ_x1, hδ_x1_pos, hδ_x1_sub⟩ := hWopen_open_in_P x₁ hx₁_W
    have hr_pos : 0 < r := by
      by_contra hle; push Not at hle
      have hlt : dist z x₁ < δ_x1 := by rw [dist_comm]; linarith
      exact hz_B.2 (hδ_x1_sub ⟨hz_B.1, mem_ball.mpr hlt⟩)
    have hr_le : r ≤ dist x₁ z_0 := by
      dsimp only [r]; rw [dist_comm]; exact mem_closedBall.mp hz_cb
    have hr_lt_z0 : r < ‖z_0‖ / 4 := lt_of_le_of_lt hr_le (by rw [dist_comm]; exact hx₁_dist)
    have hz_ne0 : z ≠ 0 := by
      intro hz0
      have htri : ‖z_0‖ ≤ dist z_0 x₁ + dist x₁ 0 := by
        simpa [dist_zero_right] using dist_triangle z_0 x₁ 0
      rw [← hz0] at htri
      linarith [hx₁_dist, hr_lt_z0]
    have hball_sub_Wopen : P ∩ ball x₁ r ⊆ W_open := by
      intro y ⟨hyP, hy_ball⟩
      by_contra hy_not
      have hy_K : y ∈ K_cmp :=
        ⟨mem_closedBall.mpr ((mem_ball.mp hy_ball).le.trans hr_le), hyP, hy_not⟩
      have hle : dist x₁ z ≤ dist x₁ y := hz_min hy_K
      have hlt : dist x₁ y < dist x₁ z := by rw [dist_comm]; exact mem_ball.mp hy_ball
      exact not_lt_of_ge hle hlt
    have hz_clU : z ∈ closure U := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      let t : ℝ := min (1 / 2) (ε / (3 * r))
      have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
      have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      let y : E3 := (1 - t) • z + t • x₁
      have hy_P : y ∈ P := by
        change ⟪(1 - t) • z + t • x₁, n₀⟫ = ⟪x₀, n₀⟫
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hz_B.1, hx₁_W.1.1]
        ring
      have hy_ball : y ∈ ball x₁ r := by
        rw [mem_ball, dist_eq_norm]
        have hsub : y - x₁ = (1 - t) • (z - x₁) := by dsimp [y]; module
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr ht_lt1), ← dist_eq_norm,
          dist_comm]
        nlinarith [hr_pos, ht_pos]
      have hy_clU : y ∈ closure U := hWopen_sub_clU (hball_sub_Wopen ⟨hy_P, hy_ball⟩)
      have hyz_dist : dist y z < ε / 2 := by
        rw [dist_eq_norm]
        have hsub : y - z = t • (x₁ - z) := by dsimp [y]; module
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, ← dist_eq_norm]
        have ht_le : t ≤ ε / (3 * r) := min_le_right _ _
        have hmul := mul_le_mul_of_nonneg_right ht_le hr_pos.le
        have hsimp : ε / (3 * r) * r = ε / 3 := by field_simp [hr_pos.ne']
        linarith
      obtain ⟨w, hwU, hw_dist⟩ := (Metric.mem_closure_iff.mp hy_clU) (ε / 2) (half_pos hε)
      exact ⟨w, hwU, by
        have htri := dist_triangle z y w
        rw [dist_comm z y] at htri
        linarith⟩
    have hz_notU : z ∉ U := fun hzU => hz_B.2 (hU_sub_Wopen ⟨hzU, hz_ne0⟩)
    have hz_S : z ∈ S := by
      by_contra hnotS
      apply hz_notU
      rw [← hcl_eq]
      exact ⟨hz_clU, hz_B.1, hnotS⟩
    -- Apply Module 9g (`singular_set_avoids_conical_wedge`) at `z ∈ S \ {0}`!
    obtain ⟨r₀, T, u_ext, y_z, α_cone, hr₀_pos, _, hα_pos, hT_orth, hu0, hu_sm,
      hy_z_reg, hall_leaf, _, hwedge⟩ :=
      singular_set_avoids_conical_wedge cm s hN_cont hN_unit hN_perp a shrinks hfiner A
        blowup regular hits outside hz_S hz_ne0
    let L_u : ℂ →L[ℝ] ℝ := fderiv ℝ u_ext 0
    have hu_fd : HasFDerivAt u_ext L_u 0 := (hu_sm 0 (mem_ball_self hr₀_pos)).1.differentiableAt (by simp) |>.hasFDerivAt
    let π_T : E3 →L[ℝ] ℂ := (spatialGraphProjection 0 1).comp (T.toContinuousLinearMap.comp surfaceCartesianEquiv.toContinuousLinearMap)
    let Λ : E3 →L[ℝ] ℝ := ((ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)).comp
      (T.toContinuousLinearMap.comp surfaceCartesianEquiv.toContinuousLinearMap)) - L_u.comp π_T
    by_cases hΛ_zero : Λ e_a = 0 ∧ Λ e_b = 0
    · -- Case 1: `T_z D(z) = P`! Then `(P ∩ ball z δ₁) \ {z} ⊆ W(z) ⊆ P \ S`, forcing `z ∈ W_open`!
      have hΛ_plane : ∀ v : E3, ⟪v, n₀⟫ = 0 → Λ v = 0 := by
        intro v hv
        rw [hdecomp_plane v hv, map_add, map_smul, map_smul, hΛ_zero.1, hΛ_zero.2, smul_zero, smul_zero, add_zero]
      have ho := hu_fd.isLittleO
      rw [Asymptotics.isLittleO_iff] at ho
      obtain ⟨δ_o, hδ_o_pos, hδ_o⟩ := Metric.eventually_nhds_iff.mp (ho (half_pos hα_pos))
      let δ₁ : ℝ := min r₀ δ_o
      have hδ₁_pos : 0 < δ₁ := lt_min hr₀_pos hδ_o_pos
      have hK_sub_S : (P ∩ ball z δ₁) \ {z} ⊆ P \ S := by
        intro p ⟨⟨hpP, hp_ball⟩, hp_ne⟩
        refine ⟨hpP, ?_⟩
        let d : E3 := p - z
        have hd_orth : ⟪d, n₀⟫ = 0 := by
          dsimp [d]; rw [inner_sub_left, hpP, hz_B.1, sub_self]
        let w : ℂ := π_T d
        have hw_norm_le : ‖w‖ ≤ ‖d‖ := by
          dsimp only [w, π_T]
          calc ‖spatialGraphProjection 0 1 (T d.ofLp)‖
              ≤ ‖coordinateToEuclidean (T d.ofLp)‖ := norm_proj_le_norm_9i1 (T d.ofLp)
            _ = ‖d‖ := orth_equiv_norm_eq_9i1 T hT_orth d.ofLp
        have hd_norm_lt : ‖d‖ < δ₁ := by dsimp [d]; rw [← dist_eq_norm]; exact mem_ball.mp hp_ball
        have hw_lt_r0 : ‖w‖ < r₀ := lt_of_le_of_lt hw_norm_le (lt_of_lt_of_le hd_norm_lt (min_le_left _ _))
        have hw_lt_do : ‖w‖ < δ_o := lt_of_le_of_lt hw_norm_le (lt_of_lt_of_le hd_norm_lt (min_le_right _ _))
        have hthird : T d.ofLp 2 = L_u w := sub_eq_zero.mp (hΛ_plane d hd_orth)
        have hw_ne0 : w ≠ 0 := by
          intro hw0
          have hT0 : T d.ofLp = 0 := by
            rw [vec_eq_proj_and_third_9i1 (T d.ofLp)]
            change ![w.re, w.im, T d.ofLp 2] = 0
            rw [hthird, hw0, map_zero]
            ext j; fin_cases j <;> simp
          have hd0 : d.ofLp = 0 := T.injective (hT0.trans (map_zero T).symm)
          exact hp_ne (sub_eq_zero.mp (surfaceCartesianEquiv.injective hd0))
        have hrem : |u_ext w - L_u w| ≤ (α_cone / 2) * ‖w‖ := by
          have h1 := hδ_o (show dist w 0 < δ_o by simpa [dist_zero_right] using hw_lt_do)
          simpa [hu0, sub_zero, Real.norm_eq_abs] using h1
        have ht_lt : |L_u w - u_ext w| < α_cone * ‖w‖ := by
          rw [abs_sub_comm]
          have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne0
          nlinarith [hrem, hα_pos, hw_pos]
        have hp_eq : p = z + coordinateToEuclidean (T.symm ![w.re, w.im, u_ext w + (L_u w - u_ext w)]) := by
          have hvec : ![w.re, w.im, u_ext w + (L_u w - u_ext w)] = T d.ofLp := by
            rw [add_sub_cancel, ← hthird]
            exact (vec_eq_proj_and_third_9i1 (T d.ofLp)).symm
          rw [hvec, T.symm_apply_apply]
          change p = z + (p - z)
          abel
        rw [hp_eq]
        exact hwedge w ⟨mem_ball_zero_iff.mpr hw_lt_r0, hw_ne0⟩ (L_u w - u_ext w) ht_lt
      let t_in : ℝ := min (δ₁ / 2) (r / 2)
      have htin_pos : 0 < t_in := lt_min (half_pos hδ₁_pos) (half_pos hr_pos)
      have htin_lt_r : t_in < r := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr_pos)
      let p_in : E3 := z + (t_in / r) • (x₁ - z)
      have hp_in_P : p_in ∈ P := by
        change ⟪z + (t_in / r) • (x₁ - z), n₀⟫ = ⟪x₀, n₀⟫
        rw [inner_add_left, real_inner_smul_left, inner_sub_left, hx₁_W.1.1, hz_B.1, sub_self,
          mul_zero, add_zero]
      have hp_in_dist_z : dist p_in z = t_in := by
        rw [dist_eq_norm, show p_in - z = (t_in / r) • (x₁ - z) by dsimp [p_in]; abel,
          norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos htin_pos hr_pos), ← dist_eq_norm]
        exact div_mul_cancel₀ t_in hr_pos.ne'
      have hp_in_K : p_in ∈ (P ∩ ball z δ₁) \ {z} :=
        ⟨⟨hp_in_P, mem_ball.mpr (hp_in_dist_z.trans_lt (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₁_pos)))⟩,
          fun heq => by rw [heq, dist_self] at hp_in_dist_z; linarith⟩
      have hp_in_ball_x1 : p_in ∈ ball x₁ r := by
        rw [mem_ball, dist_eq_norm]
        have hsub : p_in - x₁ = (1 - t_in / r) • (z - x₁) := by dsimp [p_in]; module
        have h1pos : 0 < 1 - t_in / r := sub_pos.mpr ((div_lt_one hr_pos).mpr htin_lt_r)
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos h1pos, ← dist_eq_norm, dist_comm]
        have hmul : (1 - t_in / r) * r = r - t_in := by field_simp [hr_pos.ne']
        linarith
      have hp_in_U : p_in ∈ U := by
        rw [← hcl_eq]
        exact ⟨hWopen_sub_clU (hball_sub_Wopen ⟨hp_in_P, hp_in_ball_x1⟩), hK_sub_S hp_in_K⟩
      have hK_sub_U : (P ∩ ball z δ₁) \ {z} ⊆ U :=
        connected_subset_plane_sdiff_S_subset_leaf_9i1 hfiner A regular hits outside hx₀ hn₀ horth
          (isPathConnected_plane_punctured_ball_9i1 hn₀ hz_B.1 hδ₁_pos).isConnected.isPreconnected
          hK_sub_S ⟨p_in, hp_in_K, hp_in_U⟩
      exact hz_B.2 ⟨⟨hz_B.1, hz_ne0⟩, δ₁, hδ₁_pos, hK_sub_U⟩
    · -- Case 2: `T_z D(z) ≠ P`! Build orthonormal `{v_0, v_1}` in `n₀⊥` with `Λ v_0 = 0`, `Λ v_1 ≠ 0`!
      have hsq_pos : 0 < (Λ e_a) ^ 2 + (Λ e_b) ^ 2 := by
        by_contra hle; push Not at hle
        have h1 : Λ e_a = 0 := by nlinarith [sq_nonneg (Λ e_a), sq_nonneg (Λ e_b)]
        have h2 : Λ e_b = 0 := by nlinarith [sq_nonneg (Λ e_a), sq_nonneg (Λ e_b)]
        exact hΛ_zero ⟨h1, h2⟩
      let normΛ : ℝ := Real.sqrt ((Λ e_a) ^ 2 + (Λ e_b) ^ 2)
      have hnormΛ_pos : 0 < normΛ := Real.sqrt_pos.mpr hsq_pos
      let u_0 : E3 := (Λ e_b / normΛ) • e_a - (Λ e_a / normΛ) • e_b
      let u_1 : E3 := (Λ e_a / normΛ) • e_a + (Λ e_b / normΛ) • e_b
      have hu0_norm : ‖u_0‖ = 1 := by
        apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
        rw [← real_inner_self_eq_norm_sq]
        dsimp only [u_0]
        rw [inner_sub_left, inner_sub_right, inner_sub_right,
          real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
          real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hea_norm, heb_norm,
          heab_orth, heba_orth]
        have hsq : normΛ ^ 2 = (Λ e_a) ^ 2 + (Λ e_b) ^ 2 := Real.sq_sqrt hsq_pos.le
        field_simp [hnormΛ_pos.ne']
        nlinarith
      have hu1_norm : ‖u_1‖ = 1 := by
        apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
        rw [← real_inner_self_eq_norm_sq]
        dsimp only [u_1]
        rw [inner_add_left, inner_add_right, inner_add_right,
          real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
          real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hea_norm, heb_norm,
          heab_orth, heba_orth]
        have hsq : normΛ ^ 2 = (Λ e_a) ^ 2 + (Λ e_b) ^ 2 := Real.sq_sqrt hsq_pos.le
        field_simp [hnormΛ_pos.ne']
        nlinarith
      have hu01_orth : ⟪u_0, u_1⟫ = 0 := by
        dsimp only [u_0, u_1]
        rw [inner_sub_left, inner_add_right, inner_add_right,
          real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
          real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hea_norm, heb_norm,
          heab_orth, heba_orth]
        ring
      have hu0_n0 : ⟪u_0, n₀⟫ = 0 := by
        dsimp only [u_0]; rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, hea_orth, heb_orth]; ring
      have hu1_n0 : ⟪u_1, n₀⟫ = 0 := by
        dsimp only [u_1]; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hea_orth, heb_orth]; ring
      have hΛ_u0 : Λ u_0 = 0 := by
        dsimp only [u_0]; rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
      have hΛ_u1 : Λ u_1 = normΛ := by
        dsimp only [u_1]; rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        have hsq : normΛ ^ 2 = (Λ e_a) ^ 2 + (Λ e_b) ^ 2 := Real.sq_sqrt hsq_pos.le
        field_simp [hnormΛ_pos.ne']
        nlinarith
      let s0 : ℝ := if 0 ≤ ⟪x₁ - z, u_0⟫ then 1 else -1
      let s1 : ℝ := if 0 ≤ ⟪x₁ - z, u_1⟫ then 1 else -1
      obtain ⟨v_0, hv0_def⟩ : ∃ v : E3, v = s0 • u_0 := ⟨s0 • u_0, rfl⟩
      obtain ⟨v_1, hv1_def⟩ : ∃ v : E3, v = s1 • u_1 := ⟨s1 • u_1, rfl⟩
      have hs0_sq : s0 ^ 2 = 1 := by dsimp [s0]; split_ifs <;> norm_num
      have hs1_sq : s1 ^ 2 = 1 := by dsimp [s1]; split_ifs <;> norm_num
      have hv0_norm : ‖v_0‖ = 1 := by
        rw [hv0_def, norm_smul, Real.norm_eq_abs, hu0_norm, mul_one]
        dsimp [s0]; split_ifs <;> norm_num
      have hv1_norm : ‖v_1‖ = 1 := by
        rw [hv1_def, norm_smul, Real.norm_eq_abs, hu1_norm, mul_one]
        dsimp [s1]; split_ifs <;> norm_num
      have hv0_in : ⟪v_0, v_0⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv0_norm, one_pow]
      have hv1_in : ⟪v_1, v_1⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv1_norm, one_pow]
      have hv01_orth : ⟪v_0, v_1⟫ = 0 := by
        rw [hv0_def, hv1_def, real_inner_smul_left, real_inner_smul_right, hu01_orth]; ring
      have hv10_orth : ⟪v_1, v_0⟫ = 0 := by rw [real_inner_comm]; exact hv01_orth
      have hv0_n0 : ⟪v_0, n₀⟫ = 0 := by rw [hv0_def, real_inner_smul_left, hu0_n0, mul_zero]
      have hv1_n0 : ⟪v_1, n₀⟫ = 0 := by rw [hv1_def, real_inner_smul_left, hu1_n0, mul_zero]
      have hΛ_v0 : Λ v_0 = 0 := by rw [hv0_def, map_smul, hΛ_u0, smul_zero]
      let lam : ℝ := Λ v_1
      have hlam_ne : lam ≠ 0 := by
        dsimp only [lam]; rw [hv1_def, map_smul, smul_eq_mul, hΛ_u1]
        have hs1_ne : s1 ≠ 0 := by dsimp [s1]; split_ifs <;> norm_num
        exact mul_ne_zero hs1_ne hnormΛ_pos.ne'
      let ca : ℝ := ⟪x₁ - z, v_0⟫
      let cb : ℝ := ⟪x₁ - z, v_1⟫
      have hca_nn : 0 ≤ ca := by
        dsimp only [ca]; rw [hv0_def, real_inner_smul_right]
        dsimp only [s0]; split_ifs with h <;> linarith
      have hcb_nn : 0 ≤ cb := by
        dsimp only [cb]; rw [hv1_def, real_inner_smul_right]
        dsimp only [s1]; split_ifs with h <;> linarith
      have hx1_decomp : x₁ - z = ca • v_0 + cb • v_1 := by
        have horth_diff : ⟪x₁ - z, n₀⟫ = 0 := by rw [inner_sub_left, hx₁_W.1.1, hz_B.1, sub_self]
        have h1 := hdecomp_plane (x₁ - z) horth_diff
        have h2 : e_a = (Λ e_b / normΛ) • u_0 + (Λ e_a / normΛ) • u_1 := by
          dsimp only [u_0, u_1]
          have hsq : normΛ ^ 2 = (Λ e_a) ^ 2 + (Λ e_b) ^ 2 := Real.sq_sqrt hsq_pos.le
          have hco1 : (Λ e_b / normΛ) * (Λ e_b / normΛ) + (Λ e_a / normΛ) * (Λ e_a / normΛ) = 1 := by
            field_simp [hnormΛ_pos.ne']; linarith
          have hco2 : -(Λ e_b / normΛ) * (Λ e_a / normΛ) + (Λ e_a / normΛ) * (Λ e_b / normΛ) = 0 := by ring
          calc e_a = (1 : ℝ) • e_a + (0 : ℝ) • e_b := by simp
            _ = ((Λ e_b / normΛ) * (Λ e_b / normΛ) + (Λ e_a / normΛ) * (Λ e_a / normΛ)) • e_a +
                  (-(Λ e_b / normΛ) * (Λ e_a / normΛ) + (Λ e_a / normΛ) * (Λ e_b / normΛ)) • e_b := by
                rw [hco1, hco2]
            _ = _ := by module
        have h3 : e_b = (-(Λ e_a / normΛ)) • u_0 + (Λ e_b / normΛ) • u_1 := by
          dsimp only [u_0, u_1]
          have hsq : normΛ ^ 2 = (Λ e_a) ^ 2 + (Λ e_b) ^ 2 := Real.sq_sqrt hsq_pos.le
          have hco1 : -(Λ e_a / normΛ) * (Λ e_b / normΛ) + (Λ e_b / normΛ) * (Λ e_a / normΛ) = 0 := by ring
          have hco2 : (Λ e_a / normΛ) * (Λ e_a / normΛ) + (Λ e_b / normΛ) * (Λ e_b / normΛ) = 1 := by
            field_simp [hnormΛ_pos.ne']; linarith
          calc e_b = (0 : ℝ) • e_a + (1 : ℝ) • e_b := by simp
            _ = (-(Λ e_a / normΛ) * (Λ e_b / normΛ) + (Λ e_b / normΛ) * (Λ e_a / normΛ)) • e_a +
                  ((Λ e_a / normΛ) * (Λ e_a / normΛ) + (Λ e_b / normΛ) * (Λ e_b / normΛ)) • e_b := by
                rw [hco1, hco2]
            _ = _ := by module
        have hu_span : ∃ p q : ℝ, x₁ - z = p • v_0 + q • v_1 := by
          obtain ⟨αa, hαa⟩ : ∃ t : ℝ, t = ⟪x₁ - z, e_a⟫ := ⟨_, rfl⟩
          obtain ⟨αb, hαb⟩ : ∃ t : ℝ, t = ⟪x₁ - z, e_b⟫ := ⟨_, rfl⟩
          have h1' : x₁ - z = αa • ((Λ e_b / normΛ) • u_0 + (Λ e_a / normΛ) • u_1) +
              αb • ((-(Λ e_a / normΛ)) • u_0 + (Λ e_b / normΛ) • u_1) := by
            calc x₁ - z = αa • e_a + αb • e_b := by rw [hαa, hαb]; exact h1
              _ = _ := congrArg₂ (· + ·) (congrArg (αa • ·) h2) (congrArg (αb • ·) h3)
          refine ⟨s0 * (αa * (Λ e_b / normΛ) - αb * (Λ e_a / normΛ)),
            s1 * (αa * (Λ e_a / normΛ) + αb * (Λ e_b / normΛ)), ?_⟩
          have hv0s : s0 • v_0 = u_0 := by rw [hv0_def, smul_smul, ← sq, hs0_sq, one_smul]
          have hv1s : s1 • v_1 = u_1 := by rw [hv1_def, smul_smul, ← sq, hs1_sq, one_smul]
          calc x₁ - z
              = αa • ((Λ e_b / normΛ) • u_0 + (Λ e_a / normΛ) • u_1) +
                  αb • ((-(Λ e_a / normΛ)) • u_0 + (Λ e_b / normΛ) • u_1) := h1'
            _ = (αa * (Λ e_b / normΛ) - αb * (Λ e_a / normΛ)) • u_0 +
                  (αa * (Λ e_a / normΛ) + αb * (Λ e_b / normΛ)) • u_1 := by
                module
            _ = _ := by rw [← hv0s, ← hv1s]; module
        obtain ⟨p, q, hpq⟩ := hu_span
        have hp_eq : ca = p := by
          dsimp only [ca]; rw [hpq, inner_add_left, real_inner_smul_left, real_inner_smul_left,
            hv0_in, hv10_orth]; ring
        have hq_eq : cb = q := by
          dsimp only [cb]; rw [hpq, inner_add_left, real_inner_smul_left, real_inner_smul_left,
            hv1_in, hv01_orth]; ring
        rw [hp_eq, hq_eq]; exact hpq
      have hcab_sq : ca ^ 2 + cb ^ 2 = r ^ 2 := by
        have h1 : r ^ 2 = ⟪x₁ - z, x₁ - z⟫ := by
          dsimp only [r]; rw [dist_eq_norm, real_inner_self_eq_norm_sq]
        rw [h1, hx1_decomp, inner_add_left, inner_add_right, inner_add_right,
          real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
          real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
          hv0_in, hv1_in, hv01_orth, hv10_orth]
        ring
      let w_0 : ℂ := π_T v_0
      let w_1 : ℂ := π_T v_1
      have hw0_ne : w_0 ≠ 0 := by
        intro hw0
        have hthird : T v_0.ofLp 2 = 0 := by
          have h1 : T v_0.ofLp 2 - L_u w_0 = 0 := hΛ_v0
          rw [hw0, map_zero, sub_zero] at h1
          exact h1
        have hT0 : T v_0.ofLp = 0 := by
          rw [vec_eq_proj_and_third_9i1 (T v_0.ofLp)]
          change ![w_0.re, w_0.im, T v_0.ofLp 2] = 0
          rw [hw0, hthird]; ext j; fin_cases j <;> simp
        have hv00 : v_0 = 0 := surfaceCartesianEquiv.injective (T.injective (hT0.trans (map_zero T).symm))
        rw [hv00, norm_zero] at hv0_norm; norm_num at hv0_norm
      have hw0_pos : 0 < ‖w_0‖ := norm_pos_iff.mpr hw0_ne
      let c_0 : ℝ := min (α_cone * ‖w_0‖ / (4 * (1 + |lam|))) (‖w_0‖ / (4 * (1 + ‖w_1‖)))
      have hc0_pos : 0 < c_0 := lt_min (by positivity) (by positivity)
      have hcomb_pos : 0 < ca + c_0 * cb := by
        by_cases hca0 : ca = 0
        · have hcb_pos : 0 < cb := by nlinarith [hcab_sq, hr_pos, hcb_nn]
          nlinarith [mul_pos hc0_pos hcb_pos]
        · have hca_pos : 0 < ca := lt_of_le_of_ne hca_nn (Ne.symm hca0)
          nlinarith [mul_nonneg hc0_pos.le hcb_nn]
      let ε_o : ℝ := min (α_cone / 4) (|lam| * c_0 / (2 * (‖w_0‖ + c_0 * ‖w_1‖ + 1)))
      have hεo_pos : 0 < ε_o := lt_min (by positivity) (by
        have hlam_pos : 0 < |lam| := abs_pos.mpr hlam_ne
        positivity)
      have ho := hu_fd.isLittleO
      rw [Asymptotics.isLittleO_iff] at ho
      obtain ⟨δ_o, hδ_o_pos, hδ_o⟩ := Metric.eventually_nhds_iff.mp (ho hεo_pos)
      let M_w : ℝ := ‖w_0‖ + c_0 * ‖w_1‖ + 1
      have hMw_pos : 0 < M_w := by positivity
      let s_val : ℝ := min (min (r₀ / (2 * M_w)) (δ_o / (2 * M_w))) ((ca + c_0 * cb) / (1 + c_0 ^ 2))
      have hs_pos : 0 < s_val := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
      let seg : ℝ → E3 := fun η => z + s_val • v_0 + η • v_1
      let I_s : Set E3 := seg '' Icc (-(c_0 * s_val)) (c_0 * s_val)
      have hseg_cont : Continuous seg :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hIs_conn : IsPreconnected I_s :=
        (isPreconnected_Icc).image seg hseg_cont.continuousOn
      have hseg_P (η : ℝ) : seg η ∈ P := by
        change ⟪z + s_val • v_0 + η • v_1, n₀⟫ = ⟪x₀, n₀⟫
        rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          hv0_n0, hv1_n0, mul_zero, mul_zero, add_zero, add_zero]
        exact hz_B.1
      have hseg_w (η : ℝ) : π_T (seg η - z) = (s_val : ℝ) • w_0 + η • w_1 := by
        have hsub : seg η - z = s_val • v_0 + η • v_1 := by dsimp [seg]; abel
        rw [hsub, map_add, map_smul, map_smul]
      have hseg_w_bounds (η : ℝ) (hη : η ∈ Icc (-(c_0 * s_val)) (c_0 * s_val)) :
          (3 / 4) * s_val * ‖w_0‖ ≤ ‖π_T (seg η - z)‖ ∧
          ‖π_T (seg η - z)‖ < r₀ ∧ ‖π_T (seg η - z)‖ < δ_o ∧
          ‖π_T (seg η - z)‖ ≤ s_val * M_w := by
        have hη_abs : |η| ≤ c_0 * s_val := abs_le.mpr hη
        rw [hseg_w η]
        have hup1 : ‖(s_val : ℝ) • w_0 + η • w_1‖ ≤ s_val * (‖w_0‖ + c_0 * ‖w_1‖) := by
          calc ‖(s_val : ℝ) • w_0 + η • w_1‖
              ≤ ‖(s_val : ℝ) • w_0‖ + ‖η • w_1‖ := norm_add_le _ _
            _ = s_val * ‖w_0‖ + |η| * ‖w_1‖ := by
                rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hs_pos]
            _ ≤ s_val * ‖w_0‖ + (c_0 * s_val) * ‖w_1‖ := by nlinarith [norm_nonneg w_1]
            _ = s_val * (‖w_0‖ + c_0 * ‖w_1‖) := by ring
        have hup2 : ‖(s_val : ℝ) • w_0 + η • w_1‖ ≤ s_val * M_w := by
          calc ‖(s_val : ℝ) • w_0 + η • w_1‖
              ≤ s_val * (‖w_0‖ + c_0 * ‖w_1‖) := hup1
            _ ≤ s_val * (‖w_0‖ + c_0 * ‖w_1‖ + 1) := by linarith [hs_pos]
        have hlo : (3 / 4) * s_val * ‖w_0‖ ≤ ‖(s_val : ℝ) • w_0 + η • w_1‖ := by
          have htri := norm_sub_norm_le ((s_val : ℝ) • w_0) (-(η • w_1))
          rw [sub_neg_eq_add, norm_neg, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos hs_pos] at htri
          have hc0_le : c_0 * ‖w_1‖ ≤ ‖w_0‖ / 4 := by
            have h1 : c_0 ≤ ‖w_0‖ / (4 * (1 + ‖w_1‖)) := min_le_right _ _
            have h2 := mul_le_mul_of_nonneg_right h1 (norm_nonneg w_1)
            have h3 : ‖w_0‖ / (4 * (1 + ‖w_1‖)) * ‖w_1‖ ≤ ‖w_0‖ / 4 := by
              rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
              nlinarith [norm_nonneg w_0, norm_nonneg w_1]
            linarith
          nlinarith [hη_abs, norm_nonneg w_1]
        have hs_r0 : s_val * M_w ≤ r₀ / 2 := by
          have h1 : s_val ≤ r₀ / (2 * M_w) := (min_le_left _ _).trans (min_le_left _ _)
          have h2 := mul_le_mul_of_nonneg_right h1 hMw_pos.le
          have h3 : r₀ / (2 * M_w) * M_w = r₀ / 2 := by field_simp [hMw_pos.ne']
          linarith
        have hs_do : s_val * M_w ≤ δ_o / 2 := by
          have h1 : s_val ≤ δ_o / (2 * M_w) := (min_le_left _ _).trans (min_le_right _ _)
          have h2 := mul_le_mul_of_nonneg_right h1 hMw_pos.le
          have h3 : δ_o / (2 * M_w) * M_w = δ_o / 2 := by field_simp [hMw_pos.ne']
          linarith
        exact ⟨hlo, by linarith, by linarith, hup2⟩
      have hseg_Λ (η : ℝ) : Λ (seg η - z) = η * lam := by
        have hsub : seg η - z = s_val • v_0 + η • v_1 := by dsimp [seg]; abel
        rw [hsub, map_add, map_smul, map_smul, hΛ_v0, smul_zero, zero_add, smul_eq_mul]
      have hIs_sub_PS : I_s ⊆ P \ S := by
        rintro _ ⟨η, hη, rfl⟩
        refine ⟨hseg_P η, ?_⟩
        let w : ℂ := π_T (seg η - z)
        obtain ⟨hw_lo, hw_r0, hw_do, _⟩ := hseg_w_bounds η hη
        have hw_pos : 0 < ‖w‖ := lt_of_lt_of_le (by positivity) hw_lo
        have hw_ne0 : w ≠ 0 := norm_pos_iff.mp hw_pos
        have hrem : |u_ext w - L_u w| ≤ ε_o * ‖w‖ := by
          have h1 := hδ_o (show dist w 0 < δ_o by rw [dist_zero_right]; exact hw_do)
          simpa [hu0, sub_zero, Real.norm_eq_abs] using h1
        have hη_abs : |η| ≤ c_0 * s_val := abs_le.mpr hη
        have hlam_c0 : |lam| * c_0 ≤ α_cone * ‖w_0‖ / 4 := by
          have h1 : c_0 ≤ α_cone * ‖w_0‖ / (4 * (1 + |lam|)) := min_le_left _ _
          have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg lam)
          have h3 : |lam| * (α_cone * ‖w_0‖ / (4 * (1 + |lam|))) ≤ α_cone * ‖w_0‖ / 4 := by
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
            have hle1 : |lam| ≤ 1 + |lam| := by linarith
            have hmul := mul_le_mul_of_nonneg_right hle1 (show 0 ≤ 4 * (α_cone * ‖w_0‖) by positivity)
            linarith
          linarith
        have hdiff_eq : T (seg η - z).ofLp 2 - u_ext w = η * lam - (u_ext w - L_u w) := by
          have hΛe : T (seg η - z).ofLp 2 - L_u w = η * lam := hseg_Λ η
          linarith
        have ht_lt : |T (seg η - z).ofLp 2 - u_ext w| < α_cone * ‖w‖ := by
          rw [hdiff_eq]
          have h1 : |η * lam - (u_ext w - L_u w)| ≤ |η * lam| + |u_ext w - L_u w| := abs_sub _ _
          have h2 : |η * lam| ≤ (α_cone * ‖w_0‖ / 4) * s_val := by
            rw [abs_mul]
            calc |η| * |lam| ≤ (c_0 * s_val) * |lam| := mul_le_mul_of_nonneg_right hη_abs (abs_nonneg lam)
              _ = (|lam| * c_0) * s_val := by ring
              _ ≤ (α_cone * ‖w_0‖ / 4) * s_val := mul_le_mul_of_nonneg_right hlam_c0 hs_pos.le
          have h3 : ε_o * ‖w‖ ≤ (α_cone / 4) * ‖w‖ :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) hw_pos.le
          have h4 : (α_cone * ‖w_0‖ / 4) * s_val ≤ (α_cone / 3) * ‖w‖ := by
            have hmul := mul_le_mul_of_nonneg_left hw_lo (show (0 : ℝ) ≤ α_cone / 3 by positivity)
            calc (α_cone * ‖w_0‖ / 4) * s_val
                = (α_cone / 3) * ((3 / 4) * s_val * ‖w_0‖) := by ring
              _ ≤ (α_cone / 3) * ‖w‖ := hmul
          have h5 : (α_cone / 3 + α_cone / 4) * ‖w‖ < α_cone * ‖w‖ := by
            have hpos := mul_pos hα_pos hw_pos
            linarith
          calc |η * lam - (u_ext w - L_u w)|
              ≤ |η * lam| + |u_ext w - L_u w| := h1
            _ ≤ (α_cone * ‖w_0‖ / 4) * s_val + ε_o * ‖w‖ := add_le_add h2 hrem
            _ ≤ (α_cone / 3) * ‖w‖ + (α_cone / 4) * ‖w‖ := add_le_add h4 h3
            _ = (α_cone / 3 + α_cone / 4) * ‖w‖ := by ring
            _ < α_cone * ‖w‖ := h5
        have hpt_eq : seg η = z + coordinateToEuclidean
            (T.symm ![w.re, w.im, u_ext w + (T (seg η - z).ofLp 2 - u_ext w)]) := by
          have hvec : ![w.re, w.im, u_ext w + (T (seg η - z).ofLp 2 - u_ext w)] = T (seg η - z).ofLp := by
            rw [add_sub_cancel]
            exact (vec_eq_proj_and_third_9i1 (T (seg η - z).ofLp)).symm
          rw [hvec, T.symm_apply_apply]
          change seg η = z + (seg η - z)
          abel
        rw [hpt_eq]
        exact hwedge w ⟨mem_ball_zero_iff.mpr hw_r0, hw_ne0⟩ (T (seg η - z).ofLp 2 - u_ext w) ht_lt
      have htop_in_ball : seg (c_0 * s_val) ∈ ball x₁ r := by
        rw [mem_ball, dist_eq_norm]
        apply (sq_lt_sq₀ (norm_nonneg _) hr_pos.le).mp
        rw [← real_inner_self_eq_norm_sq]
        have hsub : seg (c_0 * s_val) - x₁ = (s_val - ca) • v_0 + (c_0 * s_val - cb) • v_1 := by
          have h1 : seg (c_0 * s_val) - x₁ = (seg (c_0 * s_val) - z) - (x₁ - z) := by abel
          rw [h1, hx1_decomp]
          dsimp only [seg]
          module
        rw [hsub, inner_add_left, inner_add_right, inner_add_right,
          real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
          real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hv0_norm, hv1_norm,
          hv01_orth, hv10_orth]
        have hs_le : s_val ≤ (ca + c_0 * cb) / (1 + c_0 ^ 2) := min_le_right _ _
        have hs_quad : (1 + c_0 ^ 2) * s_val ≤ ca + c_0 * cb := by
          have h1 := mul_le_mul_of_nonneg_left hs_le (show (0 : ℝ) ≤ 1 + c_0 ^ 2 by positivity)
          have h2 : (1 + c_0 ^ 2) * ((ca + c_0 * cb) / (1 + c_0 ^ 2)) = ca + c_0 * cb := by
            field_simp [show (1 + c_0 ^ 2 : ℝ) ≠ 0 by positivity]
          linarith
        have hcomb_mul : s_val * ((1 + c_0 ^ 2) * s_val) < 2 * s_val * (ca + c_0 * cb) := by
          have h1 : s_val * ((1 + c_0 ^ 2) * s_val) ≤ s_val * (ca + c_0 * cb) :=
            mul_le_mul_of_nonneg_left hs_quad hs_pos.le
          have h2 : 0 < s_val * (ca + c_0 * cb) := mul_pos hs_pos hcomb_pos
          linarith
        have hexp :
            (s_val - ca) * ((s_val - ca) * 1 ^ 2) + (s_val - ca) * ((c_0 * s_val - cb) * 0) +
              ((c_0 * s_val - cb) * ((s_val - ca) * 0) +
                (c_0 * s_val - cb) * ((c_0 * s_val - cb) * 1 ^ 2)) =
            (ca ^ 2 + cb ^ 2) + s_val * ((1 + c_0 ^ 2) * s_val) - 2 * s_val * (ca + c_0 * cb) := by
          ring
        rw [hexp, hcab_sq]
        linarith
      have htop_in_Is : seg (c_0 * s_val) ∈ I_s :=
        ⟨c_0 * s_val, ⟨by linarith [mul_pos hc0_pos hs_pos], le_rfl⟩, rfl⟩
      have htop_U : seg (c_0 * s_val) ∈ U := by
        rw [← hcl_eq]
        exact ⟨hWopen_sub_clU (hball_sub_Wopen ⟨hseg_P (c_0 * s_val), htop_in_ball⟩), hIs_sub_PS htop_in_Is⟩
      have hIs_sub_U : I_s ⊆ U :=
        connected_subset_plane_sdiff_S_subset_leaf_9i1 hfiner A regular hits outside hx₀ hn₀ horth
          hIs_conn hIs_sub_PS ⟨seg (c_0 * s_val), htop_in_Is, htop_U⟩
      let f_ivt : ℝ → ℝ := fun η => T (seg η - z).ofLp 2 - u_ext (π_T (seg η - z))
      have hf_cont : ContinuousOn f_ivt (Icc (-(c_0 * s_val)) (c_0 * s_val)) := by
        have h1 : Continuous (fun η : ℝ => T (seg η - z).ofLp 2) :=
          (continuous_apply 2).comp (T.continuous.comp
            (surfaceCartesianEquiv.continuous.comp (hseg_cont.sub continuous_const)))
        have h2 : ContinuousOn (fun η : ℝ => u_ext (π_T (seg η - z))) (Icc (-(c_0 * s_val)) (c_0 * s_val)) := by
          have hinner : Continuous (fun η : ℝ => π_T (seg η - z)) :=
            π_T.continuous.comp (hseg_cont.sub continuous_const)
          intro η hη
          have hu_c : ContinuousAt u_ext (π_T (seg η - z)) :=
            (hu_sm _ (mem_ball_zero_iff.mpr (hseg_w_bounds η hη).2.1)).1.continuousAt
          exact (hu_c.comp (f := fun η => π_T (seg η - z)) hinner.continuousAt).continuousWithinAt
        exact h1.continuousOn.sub h2
      have hrem_bd (η : ℝ) (hη : η ∈ Icc (-(c_0 * s_val)) (c_0 * s_val)) :
          |u_ext (π_T (seg η - z)) - L_u (π_T (seg η - z))| ≤ |lam| * c_0 * s_val / 2 := by
        obtain ⟨_, _, hw_do, hw_Mw⟩ := hseg_w_bounds η hη
        have h1 := hδ_o (show dist (π_T (seg η - z)) 0 < δ_o by simpa [dist_zero_right] using hw_do)
        have h2 : |u_ext (π_T (seg η - z)) - L_u (π_T (seg η - z))| ≤ ε_o * ‖π_T (seg η - z)‖ := by
          simpa [hu0, sub_zero, Real.norm_eq_abs] using h1
        have h3 : ε_o ≤ |lam| * c_0 / (2 * M_w) := min_le_right _ _
        calc |u_ext (π_T (seg η - z)) - L_u (π_T (seg η - z))|
            ≤ ε_o * ‖π_T (seg η - z)‖ := h2
          _ ≤ (|lam| * c_0 / (2 * M_w)) * (s_val * M_w) :=
              mul_le_mul h3 hw_Mw (norm_nonneg _) (by positivity)
          _ = |lam| * c_0 * s_val / 2 := by field_simp [hMw_pos.ne']
      have hlo_mem : -(c_0 * s_val) ∈ Icc (-(c_0 * s_val)) (c_0 * s_val) :=
        ⟨le_rfl, by linarith [mul_pos hc0_pos hs_pos]⟩
      have hhi_mem : c_0 * s_val ∈ Icc (-(c_0 * s_val)) (c_0 * s_val) :=
        ⟨by linarith [mul_pos hc0_pos hs_pos], le_rfl⟩
      have hf_eq (η : ℝ) : f_ivt η = η * lam - (u_ext (π_T (seg η - z)) - L_u (π_T (seg η - z))) := by
        dsimp only [f_ivt]
        have hΛe : T (seg η - z).ofLp 2 - L_u (π_T (seg η - z)) = η * lam := hseg_Λ η
        linarith
      have h0_ivt : ∃ η_star ∈ Icc (-(c_0 * s_val)) (c_0 * s_val), f_ivt η_star = 0 := by
        have hlo_rem := abs_le.mp (hrem_bd (-(c_0 * s_val)) hlo_mem)
        have hhi_rem := abs_le.mp (hrem_bd (c_0 * s_val) hhi_mem)
        have hab_le : -(c_0 * s_val) ≤ c_0 * s_val := by linarith [mul_pos hc0_pos hs_pos]
        rcases lt_or_gt_of_ne hlam_ne with hlam_neg | hlam_pos
        · have habs_lam : |lam| = -lam := abs_of_neg hlam_neg
          rw [habs_lam] at hlo_rem hhi_rem
          have hlo_pos : 0 ≤ f_ivt (-(c_0 * s_val)) := by
            rw [hf_eq]; nlinarith [hlo_rem, mul_pos hc0_pos hs_pos]
          have hhi_neg : f_ivt (c_0 * s_val) ≤ 0 := by
            rw [hf_eq]; nlinarith [hhi_rem, mul_pos hc0_pos hs_pos]
          exact intermediate_value_Icc' hab_le hf_cont ⟨hhi_neg, hlo_pos⟩
        · have habs_lam : |lam| = lam := abs_of_pos hlam_pos
          rw [habs_lam] at hlo_rem hhi_rem
          have hlo_neg : f_ivt (-(c_0 * s_val)) ≤ 0 := by
            rw [hf_eq]; nlinarith [hlo_rem, mul_pos hc0_pos hs_pos]
          have hhi_pos : 0 ≤ f_ivt (c_0 * s_val) := by
            rw [hf_eq]; nlinarith [hhi_rem, mul_pos hc0_pos hs_pos]
          exact intermediate_value_Icc hab_le hf_cont ⟨hlo_neg, hhi_pos⟩
      obtain ⟨η_star, hη_star_in, hf_star_0⟩ := h0_ivt
      let w_star : ℂ := π_T (seg η_star - z)
      obtain ⟨hw_star_lo, hw_star_r0, _, _⟩ := hseg_w_bounds η_star hη_star_in
      have hw_star_ne0 : w_star ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hw_star_lo)
      have hseg_eq_D : seg η_star = z + coordinateToEuclidean (T.symm ![w_star.re, w_star.im, u_ext w_star]) := by
        have hthird : u_ext w_star = T (seg η_star - z).ofLp 2 := (sub_eq_zero.mp hf_star_0).symm
        have hvec : ![w_star.re, w_star.im, u_ext w_star] = T (seg η_star - z).ofLp := by
          rw [hthird]; exact (vec_eq_proj_and_third_9i1 (T (seg η_star - z).ofLp)).symm
        rw [hvec, T.symm_apply_apply]
        change seg η_star = z + (seg η_star - z)
        abel
      have hmem_leaf_yz : seg η_star ∈ A.leaf y_z := by
        rw [hseg_eq_D]
        exact hall_leaf w_star ⟨mem_ball_zero_iff.mpr hw_star_r0, hw_star_ne0⟩
      have hmem_U : seg η_star ∈ U := hIs_sub_U ⟨η_star, hη_star_in, rfl⟩
      have hleaf_eq : A.leaf y_z = U := by
        rcases A.leaf_eq_or_disjoint y_z x₀ with heq | hdisj
        · exact heq
        · exact (Set.disjoint_left.mp hdisj hmem_leaf_yz hmem_U).elim
      have hD_in_P : ∀ w ∈ ball (0 : ℂ) r₀, ⟪coordinateToEuclidean (T.symm ![w.re, w.im, u_ext w]), n₀⟫ = 0 := by
        intro w hw
        by_cases hw0 : w = 0
        · rw [hw0, hu0]
          have h0vec : (![(0 : ℂ).re, (0 : ℂ).im, (0 : ℝ)] : Fin 3 → ℝ) = 0 := by
            ext j; fin_cases j <;> simp
          rw [h0vec, map_zero, map_zero, inner_zero_left]
        · have hmem : z + coordinateToEuclidean (T.symm ![w.re, w.im, u_ext w]) ∈ U :=
            hleaf_eq ▸ hall_leaf w ⟨hw, hw0⟩
          have hP := hU_sub_P hmem
          change ⟪z + coordinateToEuclidean (T.symm ![w.re, w.im, u_ext w]), n₀⟫ = ⟪x₀, n₀⟫ at hP
          rw [inner_add_left, hz_B.1] at hP
          linarith
      let e₃_T : E3 := coordinateToEuclidean (T.symm ![0, 0, 1])
      let F_lin : ℂ →L[ℝ] ℝ := (innerSL ℝ n₀).comp (coordinateToEuclidean.comp
        (T.symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi fun j : Fin 3 => match j with
            | 0 => Complex.reCLM
            | 1 => Complex.imCLM
            | 2 => L_u)))
      let F_cur : ℂ → ℝ := fun w => ⟪coordinateToEuclidean (T.symm ![w.re, w.im, u_ext w]), n₀⟫
      have hF_fd : HasFDerivAt F_cur F_lin 0 := by
        have hvec_fd : HasFDerivAt (fun w : ℂ => (![w.re, w.im, u_ext w] : Fin 3 → ℝ))
            (ContinuousLinearMap.pi fun j : Fin 3 => match j with
              | 0 => Complex.reCLM
              | 1 => Complex.imCLM
              | 2 => L_u) 0 := by
          rw [hasFDerivAt_pi]
          intro j; fin_cases j
          · exact Complex.reCLM.hasFDerivAt
          · exact Complex.imCLM.hasFDerivAt
          · exact hu_fd
        have h1 := ((innerSL ℝ n₀).comp (coordinateToEuclidean.comp T.symm.toContinuousLinearMap)).hasFDerivAt.comp
          0 hvec_fd
        refine h1.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
        change F_cur w = ⟪n₀, coordinateToEuclidean (T.symm ![w.re, w.im, u_ext w])⟫
        exact real_inner_comm _ _
      have hF_ev0 : F_cur =ᶠ[𝓝 (0 : ℂ)] fun _ => (0 : ℝ) := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr₀_pos)] with w hw
        exact hD_in_P w hw
      have hF_lin_0 : F_lin = 0 :=
        hF_fd.fderiv.symm.trans (by rw [hF_ev0.fderiv_eq]; exact fderiv_const_apply (0 : ℝ))
      have hTan_orth (w : ℂ) : ⟪coordinateToEuclidean (T.symm ![w.re, w.im, L_u w]), n₀⟫ = 0 := by
        have h1 := congrArg (fun f : ℂ →L[ℝ] ℝ => f w) hF_lin_0
        have hvec_eq : (ContinuousLinearMap.pi fun j : Fin 3 => match j with
            | 0 => Complex.reCLM
            | 1 => Complex.imCLM
            | 2 => L_u) w = ![w.re, w.im, L_u w] := by
          ext j; fin_cases j <;> rfl
        have h2 : F_lin w = ⟪n₀, coordinateToEuclidean (T.symm ![w.re, w.im, L_u w])⟫ := by
          change ⟪n₀, coordinateToEuclidean (T.symm ((ContinuousLinearMap.pi fun j : Fin 3 => match j with
            | 0 => Complex.reCLM
            | 1 => Complex.imCLM
            | 2 => L_u) w))⟫ = _
          rw [hvec_eq]
        rw [h2, real_inner_comm] at h1
        exact h1
      have hv1_split : v_1 - coordinateToEuclidean (T.symm ![w_1.re, w_1.im, L_u w_1]) = lam • e₃_T := by
        have h1 : T v_1.ofLp = ![w_1.re, w_1.im, T v_1.ofLp 2] := vec_eq_proj_and_third_9i1 (T v_1.ofLp)
        have hlam_eq : T v_1.ofLp 2 - L_u w_1 = lam := rfl
        have hdiff : T v_1.ofLp - ![w_1.re, w_1.im, L_u w_1] = lam • ![0, 0, 1] := by
          rw [h1]
          ext j; fin_cases j
          · simp
          · simp
          · simp [hlam_eq]
        have h2 := congrArg (fun u => coordinateToEuclidean (T.symm u)) hdiff
        rw [map_sub, map_sub, map_smul, map_smul, T.symm_apply_apply] at h2
        exact h2
      have he3_orth : ⟪e₃_T, n₀⟫ = 0 := by
        have h1 : ⟪lam • e₃_T, n₀⟫ = 0 := by
          rw [← hv1_split, inner_sub_left, hv1_n0, hTan_orth w_1, sub_self]
        rw [real_inner_smul_left] at h1
        exact (mul_eq_zero.mp h1).resolve_left hlam_ne
      have hall_orth : ∀ u : Fin 3 → ℝ, ⟪coordinateToEuclidean (T.symm u), n₀⟫ = 0 := by
        intro u
        let wu : ℂ := ⟨u 0, u 1⟩
        have hu_split : u = ![wu.re, wu.im, L_u wu] + (u 2 - L_u wu) • ![0, 0, 1] := by
          ext j; fin_cases j <;> simp [wu]
        rw [hu_split, map_add, map_add, map_smul, map_smul, inner_add_left, real_inner_smul_left,
          hTan_orth wu, he3_orth, mul_zero, add_zero]
      have hn0_zero : ⟪n₀, n₀⟫ = 0 := by
        have h1 := hall_orth (T n₀.ofLp)
        rw [T.symm_apply_apply] at h1
        exact h1
      rw [real_inner_self_eq_norm_sq, hn₀] at hn0_zero
      norm_num at hn0_zero
  -- Now `W_open` is nonempty and clopen in the connected space `P \ {0}`, so `W_open = P \ {0}`!
  have hWopen_eq : W_open = P \ {(0 : E3)} := by
    let P0 : Set E3 := P \ {(0 : E3)}
    have hP0_conn : IsPreconnected P0 :=
      (isPathConnected_plane_sdiff_origin_9i1 hn₀ x₀).isConnected.isPreconnected
    let subW : Set P0 := {p : P0 | p.1 ∈ W_open}
    have hsubW_open : IsOpen subW := by
      rw [Metric.isOpen_iff]
      intro ⟨y, hyP0⟩ hyW
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := hWopen_open_in_P y hyW
      exact ⟨δ, hδ_pos, fun ⟨w, hwP0⟩ hw => hδ_sub ⟨hwP0.1, hw⟩⟩
    have hsubW_closed : IsClosed subW := by
      have heq : subW = (Subtype.val : P0 → E3) ⁻¹' closure W_open := by
        ext ⟨y, hyP0⟩
        change y ∈ W_open ↔ y ∈ closure W_open
        exact ⟨fun h => subset_closure h, fun hc => hWopen_closed_in_P0 ⟨hc, hyP0⟩⟩
      rw [heq]
      exact isClosed_closure.preimage continuous_subtype_val
    have : PreconnectedSpace P0 := isPreconnected_iff_preconnectedSpace.mp hP0_conn
    obtain ⟨w, hwW⟩ := hWopen_ne
    have hmem : (⟨w, hwW.1⟩ : P0) ∈ subW := hwW
    rcases isClopen_iff.mp ⟨hsubW_closed, hsubW_open⟩ with hemp | huniv
    · exfalso; rw [hemp] at hmem; exact hmem
    · ext y; constructor
      · exact fun hy => hy.1
      · intro hyP0
        have : (⟨y, hyP0⟩ : P0) ∈ subW := by rw [huniv]; trivial
        exact this
  have hiso : ∀ z ∈ (P \ U) \ {(0 : E3)}, ∃ ρ > 0, (P ∩ ball z ρ) \ {z} ⊆ U := by
    intro z ⟨⟨hzP, _⟩, hz0⟩
    have hzW : z ∈ W_open := by rw [hWopen_eq]; exact ⟨hzP, hz0⟩
    exact hzW.2
  have hPU_nz_count : ((P \ U) \ {(0 : E3)}).Countable := by
    refine countable_of_isolated_points_E3_9i1 fun z hz => ?_
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := hiso z hz
    refine ⟨ρ, hρ_pos, fun y ⟨hy_ball, hy_mem⟩ => ?_⟩
    by_contra hy_ne
    exact hy_mem.1.2 (hρ_sub ⟨⟨hy_mem.1.1, hy_ball⟩, hy_ne⟩)
  have hSP_count : (S ∩ P).Countable := by
    have hsub : S ∩ P ⊆ {(0 : E3)} ∪ ((P \ U) \ {(0 : E3)}) := by
      intro z ⟨hzS, hzP⟩
      by_cases hz0 : z = 0
      · exact Or.inl hz0
      · exact Or.inr ⟨⟨hzP, fun hzU => (A.leaf_subset_regular hx₀ hzU).2 hzS⟩, hz0⟩
    exact ((Set.countable_singleton (0 : E3)).union hPU_nz_count).mono hsub
  have hflat : IsFlatBlowdownPlane A n₀ ⟪x₀, n₀⟫ :=
    single_flat_leaf_isFlatBlowdownPlane_of_countable_slice hfiner A regular hits outside
      hx₀ hn₀ horth hSP_count
  have hU_eq : U = P \ S :=
    raw_one_flat_leaf_fills_its_plane hfiner A regular hits outside hx₀ hn₀ horth hSP_count
  exact ⟨hiso, hU_eq, hSP_count, hflat⟩

/-- Convenience wrapper: assuming only `A.leaf x₀ ⊆ {y : E3 | ⟪y, n₀⟫ = c₀}` (`‖n₀‖ = 1`),
`A.leaf x₀` fills the entire punctured plane and yields `IsFlatBlowdownPlane A n₀ c₀`! -/
theorem flat_leaf_isFlatBlowdownPlane_of_subset_plane
    (cm : OneSidedEmbeddedMinimalDiskEstimate) (s : PaperSurface)
    {N : s.carrier → E3} (hN_cont : Continuous N) (hN_unit : ∀ q, ‖N q‖ = 1)
    (hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (a : ℕ → ℝ) (shrinks : Tendsto a atTop (𝓝 0))
    {l : Ultrafilter ℕ} (hfiner : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {x₀ n₀ : E3} {c₀ : ℝ} (hx₀ : x₀ ∈ L \ S) (hn₀ : ‖n₀‖ = 1)
    (hsub : A.leaf x₀ ⊆ {y : E3 | ⟪y, n₀⟫ = c₀}) :
    A.leaf x₀ = {y : E3 | ⟪y, n₀⟫ = c₀} \ S ∧
    (S ∩ {y : E3 | ⟪y, n₀⟫ = c₀}).Countable ∧
    IsFlatBlowdownPlane A n₀ c₀ := by
  have hc₀_eq : ⟪x₀, n₀⟫ = c₀ := hsub (A.mem_leaf_self x₀)
  subst hc₀_eq
  have horth := tangentPlane_orth_of_leaf_subset_plane_9i1 A hx₀ hsub
  obtain ⟨_, h1, h2, h3⟩ := flat_leaf_fills_plane_and_discrete_singularity cm s hN_cont hN_unit hN_perp
    a shrinks hfiner A blowup regular hits outside hx₀ hn₀ horth
  exact ⟨h1, h2, h3⟩

/-- Every flat blowdown plane `IsFlatBlowdownPlane A n₀ c₀` of a two-axis `PaperSurface`
must intersect the singular set `S` (at `0` if `c₀ = 0`, or on the `x₁`- or `x₃`-axis if `c₀ ≠ 0`)! -/
theorem flat_blowdown_plane_meets_S
    (cm : OneSidedEmbeddedMinimalDiskEstimate) (cm2 : TwoNearSheetsCurvatureEstimate)
    (s : PaperSurface)
    (horizontal : ∀ t : ℝ, (![t, 0, 0] : Fin 3 → ℝ) ∈ range s.position)
    (vertical : ∀ t : ℝ, (![0, 0, t] : Fin 3 → ℝ) ∈ range s.position)
    (a : ℕ → ℝ) (shrinks : Tendsto a atTop (𝓝 0))
    {l : Ultrafilter ℕ} (hfiner : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    (hno_x2 : ∀ t : ℝ, t ≠ 0 → coordinateToEuclidean ![0, t, 0] ∉ S)
    {n₀ : E3} {c₀ : ℝ} (hflat : IsFlatBlowdownPlane A n₀ c₀) :
    (S ∩ {y : E3 | ⟪y, n₀⟫ = c₀}).Nonempty := by
  by_cases hc₀ : c₀ = 0
  · refine ⟨0, origin_in_blowdown_singular_set s horizontal vertical A.positive shrinks regular, ?_⟩
    simp [hc₀]
  · rcases flat_plane_nonzero_normal_x1_or_x3 cm s horizontal vertical a shrinks hfiner A
        blowup regular hits outside hno_x2 hc₀ hflat with he1 | hne1 | he3 | hne3
    · rw [he1] at hflat ⊢
      refine ⟨coordinateToEuclidean ![c₀, 0, 0],
        x1_flat_plane_axis_singular cm cm2 s horizontal vertical a shrinks hfiner A
          blowup regular hits outside hflat, ?_⟩
      change ⟪coordinateToEuclidean ![c₀, 0, 0], e1⟫ = c₀
      rw [inner_eq_dot]; simp [dotProduct, Fin.sum_univ_three, e1]
    · rw [hne1] at hflat ⊢
      have hflat' := flat_plane_neg_normal A hflat
      rw [neg_neg] at hflat'
      refine ⟨coordinateToEuclidean ![-c₀, 0, 0],
        x1_flat_plane_axis_singular cm cm2 s horizontal vertical a shrinks hfiner A
          blowup regular hits outside hflat', ?_⟩
      change ⟪coordinateToEuclidean ![-c₀, 0, 0], -e1⟫ = c₀
      rw [inner_neg_right, inner_eq_dot]; simp [dotProduct, Fin.sum_univ_three, e1]
    · rw [he3] at hflat ⊢
      refine ⟨coordinateToEuclidean ![0, 0, c₀],
        horizontal_flat_plane_axis_singular cm cm2 s horizontal vertical a shrinks hfiner A
          blowup regular hits outside hflat, ?_⟩
      change ⟪coordinateToEuclidean ![0, 0, c₀], e3⟫ = c₀
      rw [inner_eq_dot]; simp [dotProduct, Fin.sum_univ_three, e3]
    · rw [hne3] at hflat ⊢
      have hflat' := flat_plane_neg_normal A hflat
      rw [neg_neg] at hflat'
      refine ⟨coordinateToEuclidean ![0, 0, -c₀],
        horizontal_flat_plane_axis_singular cm cm2 s horizontal vertical a shrinks hfiner A
          blowup regular hits outside hflat', ?_⟩
      change ⟪coordinateToEuclidean ![0, 0, -c₀], -e3⟫ = c₀
      rw [inner_neg_right, inner_eq_dot]; simp [dotProduct, Fin.sum_univ_three, e3]

end TwoAxisHelicoid.Paper
