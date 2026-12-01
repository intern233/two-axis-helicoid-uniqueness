import TwoAxisHelicoid.ThinSlabPropII13DiskSplit

/-!
# Thin-slab CM IV Prop II.1.3 `Ehat` inner ball & frontier bounds

Proves `thinSlab_Ehat_inner_sub_comp`, `thinSlab_frontier_U_low_sub`, and
`thinSlab_frontier_U_high_sub`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Metric Matrix Topology Filter Function InnerProductSpace Manifold
open DifferentialGeometry MeasureTheory
open scoped Matrix RealInnerProductSpace ContDiff Manifold ENNReal

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)


/-! ## 1. `Ehat` inner ball containment (`Ehat_inner_sub_comp`) -/

private theorem thinSlab_radial_seg_in_B8s
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    {y : M} {s : ℝ} {C₁ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s)
    {Ψ : ℂ → M} {u : ℂ → ℝ} {r_in r_out α : ℝ} {m : ℕ}
    (hr_in_pos : 0 < r_in)
    (hr_in_lt : r_in < (4 / 5 : ℝ) * s) (hr_out_gt : (4 / 5 : ℝ) * s < r_out)
    (hΨ_cont : ContinuousOn Ψ (almostFlatLogRegion r_in r_out α m))
    (hΨ_V : ∀ z ∈ almostFlatLogRegion r_in r_out α m, Ψ z ∈ V)
    (hdist_sq : ∀ z ∈ almostFlatLogRegion r_in r_out α m,
      dist (coordinateToEuclidean (Y (Ψ z))) (coordinateToEuclidean (Y y)) ^ 2 =
        Real.exp z.re ^ 2 + u z ^ 2)
    (htight_u : ∀ z ∈ almostFlatLogRegion r_in r_out α m,
      |u z| ≤ (175 / 100 : ℝ) * s + (1 / 1000 : ℝ) * |Real.exp z.re - s|)
    (hdu_lip : ∀ θ ∈ Ioo α (α + 2 * Real.pi * (m : ℝ)),
      ∀ r₁ r₂, r_in < r₁ → r₁ ≤ r₂ → r₂ < r_out →
        |u ((Real.log r₂ : ℂ) + (θ : ℂ) * I) - u ((Real.log r₁ : ℂ) + (θ : ℂ) * I)| ≤
          (1 / 1000 : ℝ) * (r₂ - r₁))
    (hbase : ∀ θ ∈ Ioo α (α + 2 * Real.pi * (m : ℝ)),
      Ψ ((Real.log ((4 / 5 : ℝ) * s) : ℂ) + (θ : ℂ) * I) ∈
        thinSlabExtrinsicBallComponent Y V y (2 * s))
    {w : ℂ} (hw : w ∈ almostFlatLogRegion r_in r_out α m)
    (hdist : dist (coordinateToEuclidean (Y (Ψ w))) (coordinateToEuclidean (Y y)) < 8 * s) :
    Ψ w ∈ thinSlabExtrinsicBallComponent Y V y (8 * s) := by
  have hs_pos : 0 < s := hp.s_pos
  set ρ : ℝ := Real.exp w.re
  have hρ_pos : 0 < ρ := Real.exp_pos w.re
  have hρ_lo : r_in < ρ := by rw [← Real.exp_log hr_in_pos]; exact Real.exp_lt_exp.mpr hw.1
  have hρ_hi : ρ < r_out := by
    rw [← Real.exp_log (by linarith only [hr_out_gt, hs_pos] : (0 : ℝ) < r_out)]
    exact Real.exp_lt_exp.mpr hw.2.1
  have hw_eq : (Real.log ρ : ℂ) + (w.im : ℂ) * I = w := by rw [Real.log_exp]; exact Complex.re_add_im w
  have hbase8 : Ψ ((Real.log ((4 / 5 : ℝ) * s) : ℂ) + (w.im : ℂ) * I) ∈
      thinSlabExtrinsicBallComponent Y V y (8 * s) :=
    connectedComponentIn_mono y (inter_subset_inter_right V
      (preimage_mono (ball_subset_ball (by linarith only [hs_pos]))))
      (hbase w.im ⟨hw.2.2.1, hw.2.2.2⟩)
  set a : ℝ := min ρ ((4 / 5 : ℝ) * s)
  set b : ℝ := max ρ ((4 / 5 : ℝ) * s)
  have ha_pos : 0 < a := lt_min hρ_pos (by positivity)
  have ha_lo : r_in < a := lt_min hρ_lo hr_in_lt
  have hb_hi : b < r_out := max_lt hρ_hi hr_out_gt
  have hdom_seg : ∀ t ∈ Icc a b,
      (Real.log t : ℂ) + (w.im : ℂ) * I ∈ almostFlatLogRegion r_in r_out α m := by
    intro t ht
    have htp : 0 < t := ha_pos.trans_le ht.1
    refine ⟨?_, ?_, by simp; exact hw.2.2.1, by simp; exact hw.2.2.2⟩
    · simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero]
      exact Real.log_lt_log hr_in_pos (ha_lo.trans_le ht.1)
    · simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero]
      exact Real.log_lt_log htp (ht.2.trans_lt hb_hi)
  have hseg_ball : ∀ t ∈ Icc a b,
      dist (coordinateToEuclidean (Y (Ψ ((Real.log t : ℂ) + (w.im : ℂ) * I))))
        (coordinateToEuclidean (Y y)) < 8 * s := by
    intro t ht
    have htp : 0 < t := ha_pos.trans_le ht.1
    have hdom_t := hdom_seg t ht
    have hsq_t := hdist_sq _ hdom_t
    have hre_t : ((Real.log t : ℂ) + (w.im : ℂ) * I).re = Real.log t := by simp
    rw [hre_t, Real.exp_log htp] at hsq_t
    by_cases ht_le : t ≤ (4 / 5 : ℝ) * s
    · have hu := htight_u _ hdom_t
      rw [hre_t, Real.exp_log htp] at hu
      have habs : |t - s| ≤ s := abs_le.mpr ⟨by linarith only [htp, hs_pos], by linarith only [ht_le, hs_pos]⟩
      have hu_sq : u ((Real.log t : ℂ) + (w.im : ℂ) * I) ^ 2 ≤ (2 * s) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by linarith only [hu, habs, hs_pos]) 2
      have hd_sq : dist (coordinateToEuclidean (Y (Ψ ((Real.log t : ℂ) + (w.im : ℂ) * I))))
          (coordinateToEuclidean (Y y)) ^ 2 < (8 * s) ^ 2 := by
        nlinarith only [hsq_t, hu_sq, ht_le, htp, hs_pos]
      nlinarith only [hd_sq, hs_pos,
        dist_nonneg (x := coordinateToEuclidean (Y (Ψ ((Real.log t : ℂ) + (w.im : ℂ) * I))))
          (y := coordinateToEuclidean (Y y))]
    · push Not at ht_le
      have hb_eq : b = ρ := by
        apply max_eq_left
        by_contra h
        push Not at h
        have h1 : b = (4 / 5 : ℝ) * s := max_eq_right h.le
        linarith only [ht.2, ht_le, h1]
      have ht_le_ρ : t ≤ ρ := hb_eq ▸ ht.2
      have hsq_w := hdist_sq w hw
      have hu_diff := hdu_lip w.im ⟨hw.2.2.1, hw.2.2.2⟩ t ρ (ha_lo.trans_le ht.1) ht_le_ρ hρ_hi
      rw [hw_eq] at hu_diff
      have hu_t := htight_u _ hdom_t
      rw [hre_t, Real.exp_log htp] at hu_t
      have hu_w := htight_u w hw
      have hρ_lt8 : ρ < 8 * s := by
        have hd_sq : dist (coordinateToEuclidean (Y (Ψ w))) (coordinateToEuclidean (Y y)) ^ 2 < (8 * s) ^ 2 :=
          sq_lt_sq' (by linarith only [dist_nonneg (x := coordinateToEuclidean (Y (Ψ w))) (y := coordinateToEuclidean (Y y)), hs_pos]) hdist
        nlinarith only [hsq_w, hd_sq, sq_nonneg (u w), hρ_pos, hs_pos]
      have habs_t : |t - s| ≤ 8 * s := abs_le.mpr ⟨by linarith only [htp, hs_pos], by linarith only [ht_le_ρ, hρ_lt8, hs_pos]⟩
      have habs_w : |ρ - s| ≤ 8 * s := abs_le.mpr ⟨by linarith only [hρ_pos, hs_pos], by linarith only [hρ_lt8, hs_pos]⟩
      have hsum_u : |u ((Real.log t : ℂ) + (w.im : ℂ) * I) + u w| ≤ 4 * s := by
        have h1 : |u ((Real.log t : ℂ) + (w.im : ℂ) * I)| ≤ 2 * s := by linarith only [hu_t, habs_t, hs_pos]
        have h2 : |u w| ≤ 2 * s := by linarith only [hu_w, habs_w, hs_pos]
        exact (abs_add_le _ _).trans (by linarith only [h1, h2])
      have hdiff_sq : u ((Real.log t : ℂ) + (w.im : ℂ) * I) ^ 2 - u w ^ 2 ≤ (4 / 1000 : ℝ) * s * (ρ - t) := by
        have h1 : |u ((Real.log t : ℂ) + (w.im : ℂ) * I) ^ 2 - u w ^ 2| =
            |u ((Real.log t : ℂ) + (w.im : ℂ) * I) + u w| * |u ((Real.log t : ℂ) + (w.im : ℂ) * I) - u w| := by
          rw [← abs_mul]; congr 1; ring
        have h2 : |u ((Real.log t : ℂ) + (w.im : ℂ) * I) - u w| ≤ (1 / 1000 : ℝ) * (ρ - t) := by
          rwa [abs_sub_comm]
        have h3 := mul_le_mul hsum_u h2 (abs_nonneg _) (by positivity)
        have h4 := (le_abs_self _).trans (h1.symm ▸ h3)
        linarith only [h4]
      have hle_sq : t ^ 2 + u ((Real.log t : ℂ) + (w.im : ℂ) * I) ^ 2 ≤ ρ ^ 2 + u w ^ 2 := by
        nlinarith only [hdiff_sq, ht_le, ht_le_ρ, hs_pos]
      have hd_sq : dist (coordinateToEuclidean (Y (Ψ ((Real.log t : ℂ) + (w.im : ℂ) * I))))
          (coordinateToEuclidean (Y y)) ^ 2 < (8 * s) ^ 2 := by
        have hw_sq : dist (coordinateToEuclidean (Y (Ψ w))) (coordinateToEuclidean (Y y)) ^ 2 < (8 * s) ^ 2 :=
          sq_lt_sq' (by linarith only [dist_nonneg (x := coordinateToEuclidean (Y (Ψ w))) (y := coordinateToEuclidean (Y y)), hs_pos]) hdist
        linarith only [hsq_t, hle_sq, hsq_w, hw_sq]
      nlinarith only [hd_sq, hs_pos,
        dist_nonneg (x := coordinateToEuclidean (Y (Ψ ((Real.log t : ℂ) + (w.im : ℂ) * I))))
          (y := coordinateToEuclidean (Y y))]
  let seg : ℝ → M := fun t => Ψ ((Real.log t : ℂ) + (w.im : ℂ) * I)
  have hseg_cont : ContinuousOn seg (Icc a b) :=
    hΨ_cont.comp (fun t ht => by
      have htp : 0 < t := ha_pos.trans_le ht.1
      exact ((Complex.continuous_ofReal.continuousAt.comp (f := Real.log) (Real.continuousAt_log htp.ne')).add
        continuousAt_const).continuousWithinAt) hdom_seg
  have hseg_conn : IsPreconnected (seg '' Icc a b) := isPreconnected_Icc.image seg hseg_cont
  have hseg_sub : seg '' Icc a b ⊆ V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (coordinateToEuclidean (Y y)) (8 * s) := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨hΨ_V _ (hdom_seg t ht), mem_ball.mpr (hseg_ball t ht)⟩
  have hmem_base : seg ((4 / 5 : ℝ) * s) ∈ seg '' Icc a b :=
    ⟨(4 / 5 : ℝ) * s, ⟨min_le_right _ _, le_max_right _ _⟩, rfl⟩
  have hmem_w : Ψ w ∈ seg '' Icc a b := ⟨ρ, ⟨min_le_left _ _, le_max_left _ _⟩, by simp [seg, hw_eq]⟩
  have hsub_cc : seg '' Icc a b ⊆ thinSlabExtrinsicBallComponent Y V y (8 * s) := by
    have hcomp_eq : connectedComponentIn
        (V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (coordinateToEuclidean (Y y)) (8 * s))
        (seg ((4 / 5 : ℝ) * s)) = thinSlabExtrinsicBallComponent Y V y (8 * s) :=
      (connectedComponentIn_eq (show seg ((4 / 5 : ℝ) * s) ∈ thinSlabExtrinsicBallComponent Y V y (8 * s) from hbase8)).symm
    rw [← hcomp_eq]
    exact hseg_conn.subset_connectedComponentIn hmem_base hseg_sub
  exact hsub_cc hmem_w

private theorem thinSlab_radial_lip_of_mg
    {M : Type} [TopologicalSpace M] {X : M → Fin 3 → ℝ} {κ : M → ℝ}
    {L : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} {Ψ : ℂ → M} {u : ℂ → ℝ}
    {r_in r_out α ε : ℝ} {N : ℕ}
    (hmg : AlmostFlatMultigraph X κ L Ψ u r_in r_out α N ε)
    (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 1000) (hr_in_pos : 0 < r_in)
    {θ r₁ r₂ : ℝ} (hθ : θ ∈ Ioo α (α + 2 * Real.pi * (N : ℝ)))
    (hr₁ : r_in < r₁) (h12 : r₁ ≤ r₂) (hr₂ : r₂ < r_out) :
    |u ((Real.log r₂ : ℂ) + (θ : ℂ) * I) - u ((Real.log r₁ : ℂ) + (θ : ℂ) * I)| ≤
      (1 / 1000 : ℝ) * (r₂ - r₁) := by
  let f : ℝ → ℝ := fun r => u ((Real.log r : ℂ) + (θ : ℂ) * I)
  have hf_dom : ∀ r ∈ Icc r₁ r₂,
      (Real.log r : ℂ) + (θ : ℂ) * I ∈ almostFlatLogRegion r_in r_out α N := fun r hr => by
    have hrp : 0 < r := hr_in_pos.trans (hr₁.trans_le hr.1)
    exact ⟨by simp; exact Real.log_lt_log hr_in_pos (hr₁.trans_le hr.1),
           by simp; exact Real.log_lt_log hrp (hr.2.trans_lt hr₂),
           by simp; exact hθ.1, by simp; exact hθ.2⟩
  have hf_deriv : ∀ r ∈ Icc r₁ r₂,
      ∃ dval : ℝ, HasDerivAt f dval r ∧ |dval| ≤ 1 / 1000 := by
    intro r hr
    have hrp : 0 < r := hr_in_pos.trans (hr₁.trans_le hr.1)
    have hw := hf_dom r hr
    have hdu : DifferentiableAt ℝ u ((Real.log r : ℂ) + (θ : ℂ) * I) :=
      (hmg.smooth _ hw).differentiableAt (by simp)
    have hγd : HasDerivAt (fun x : ℝ => (Real.log x : ℂ) + (θ : ℂ) * I) ((r⁻¹ : ℝ) : ℂ) r := by
      have h1 : HasDerivAt (fun x : ℝ => (Real.log x : ℂ)) ((r⁻¹ : ℝ) : ℂ) r :=
        (Real.hasDerivAt_log hrp.ne').ofReal_comp
      simpa using h1.add_const ((θ : ℂ) * I)
    have hc : HasDerivAt f (r⁻¹ * (fderiv ℝ u ((Real.log r : ℂ) + (θ : ℂ) * I)) 1) r := by
      have h1 := hdu.hasFDerivAt.comp_hasDerivAt r hγd
      rw [show ((r⁻¹ : ℝ) : ℂ) = r⁻¹ • (1 : ℂ) by simp [Complex.real_smul], map_smul, smul_eq_mul] at h1
      exact h1
    refine ⟨_, hc, ?_⟩
    rw [abs_mul, abs_of_pos (inv_pos.mpr hrp)]
    have hgrad := hmg.gradient _ hw
    have hre : ((Real.log r : ℂ) + (θ : ℂ) * I).re = Real.log r := by simp
    rw [hre, show 2 * Real.log r = Real.log r + Real.log r by ring, Real.exp_add, Real.exp_log hrp] at hgrad
    have h1_sq : |(fderiv ℝ u ((Real.log r : ℂ) + (θ : ℂ) * I)) 1| ^ 2 ≤ (ε * r) ^ 2 := by
      rw [sq_abs]
      nlinarith only [hgrad, sq_nonneg ((fderiv ℝ u ((Real.log r : ℂ) + (θ : ℂ) * I)) I)]
    have h1 : |(fderiv ℝ u ((Real.log r : ℂ) + (θ : ℂ) * I)) 1| ≤ ε * r :=
      by nlinarith only [h1_sq, abs_nonneg ((fderiv ℝ u ((Real.log r : ℂ) + (θ : ℂ) * I)) 1),
        mul_nonneg hε_nn hrp.le]
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hrp).le
    have hrew : r⁻¹ * (ε * r) = ε := by field_simp [hrp.ne']
    linarith only [h2, hrew, hε_le]
  have hf_diff : ∀ r ∈ Icc r₁ r₂, DifferentiableAt ℝ f r := fun r hr =>
    (hf_deriv r hr).choose_spec.1.differentiableAt
  have hf_bound : ∀ r ∈ Icc r₁ r₂, ‖deriv f r‖ ≤ (1 / 1000 : ℝ) := fun r hr => by
    obtain ⟨dv, hdv, hbd⟩ := hf_deriv r hr
    rwa [hdv.deriv, Real.norm_eq_abs]
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le hf_diff hf_bound (convex_Icc r₁ r₂)
    (left_mem_Icc.mpr h12) (right_mem_Icc.mpr h12)
  simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h12)] using hmvt

/-- Every point of `Ehat = Core ∪ S₁_full ∪ S₂_full` with `dist (X q) (X y) < 8 * s` lies in
`Σ_{y, 8 * s}`. -/
theorem thinSlab_Ehat_inner_sub_comp
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s)
    (hε_pos : 0 < ε) (hε_milli : ε ≤ 1 / 1000) (hN : 24 ≤ N) (hC₂ : 8 ≤ C₂)
    (hscale : 8 * C₂ * thinSlabPropII13C0 * s < R_loc)
    {g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃}
    (ds : ThinSlabDoubleSpiralData d g)
    {q : M}
    (hq : q ∈ thinSlabExtrinsicBallComponent Y V y (2 * s) ∪
      g.Ψ '' almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N ∪
      ds.Ψ₂ '' almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) ds.α₂ (N - 2))
    (hdist : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) < 8 * s) :
    q ∈ thinSlabExtrinsicBallComponent Y V y (8 * s) := by
  have hs_pos : 0 < s := hp.s_pos
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have hs_out : 100 * s < R_loc / (2 * C₂) := by
    have h1 : 8 * C₂ * 100 * s ≤ 8 * C₂ * thinSlabPropII13C0 * s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left thinSlabPropII13C0_ge_100 (by positivity)) hs_pos.le
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)]
    nlinarith only [h1.trans_lt hscale, hC₂_pos, hs_pos]
  have hs_out4 : 50 * s < R_loc / (4 * C₂) := by
    linarith only [hs_out, show R_loc / (2 * C₂) = 2 * (R_loc / (4 * C₂)) by ring]
  have hN1 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N)
  have hN2 : ((N - 2 : ℕ) : ℝ) + 1 = ((N - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N - 1)
  have htight := thinSlab_doubleSpiral_tight_height hp hε_pos hε_milli hN hC₂ hscale ds
  have hreg₂_sub_ext : ∀ z ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) ds.α₂ (N - 2),
      z ∈ thinSlabOtherHalfUExt s R_loc C₂ g.α N := fun z hz => by
    have h1 : R_loc / (4 * C₂) < (7 / 24 : ℝ) * R_loc / C₂ := by
      have hpos : 0 < R_loc / (4 * C₂) := by linarith only [hs_out4, hs_pos]
      linarith only [hpos, show (7 / 24 : ℝ) * R_loc / C₂ = (7 / 6 : ℝ) * (R_loc / (4 * C₂)) by ring]
    exact ⟨(Real.log_lt_log (by positivity) (by linarith only [hs_pos])).trans hz.1,
           hz.2.1.trans (Real.log_lt_log (by linarith only [hs_out4, hs_pos]) h1),
           by rw [ds.α₂_eq] at hz; linarith only [hz.2.2.1, Real.pi_pos],
           by rw [ds.α₂_eq] at hz; nlinarith only [hz.2.2.2, hN1, hN2, Real.pi_pos]⟩
  have hmg₂_norm : AlmostFlatMultigraph (fun q => Y q - Y y) (surfaceCurvatureScale Y) ds.L_norm
      ds.Ψ₂ ds.u₂_norm (3 * s / 4) (R_loc / (4 * C₂)) ds.α₂ (N - 2) (1 / 1000) := by
    rcases ds.choice with ⟨hff, hL, _⟩ | ⟨hft, hL, _⟩
    · rw [hL, ds.u₂_norm_eq.1 hff]; exact ds.mg₂
    · rw [hL, ds.u₂_norm_eq.2 hft]; exact almostFlatMultigraph_flip_sign ds.mg₂
  rcases hq with (hc | ⟨w, hw, rfl⟩) | ⟨w, hw, rfl⟩
  · exact connectedComponentIn_mono y (inter_subset_inter_right V
      (preimage_mono (ball_subset_ball (by linarith only [hs_pos])))) hc
  · exact thinSlab_radial_seg_in_B8s hp (by positivity) (by linarith only [hs_pos]) (by linarith only [hs_out, hs_pos])
      ds.mg_norm.continuous (fun z hz => (connectedComponentIn_subset _ _ (g.mapsTo_comp z hz)).1)
      (fun z hz => thinSlab_dist_sq_g_eq ds hz)
      (fun z hz => by
        have hρ_lo : s / 4 < Real.exp z.re := by rw [← Real.exp_log (by positivity : (0 : ℝ) < s / 4)]; exact Real.exp_lt_exp.mpr hz.1
        have hρ_hi : Real.exp z.re < R_loc / (2 * C₂) := by
          rw [← Real.exp_log (by linarith only [hs_out, hs_pos] : (0 : ℝ) < R_loc / (2 * C₂))]; exact Real.exp_lt_exp.mpr hz.2.1
        have h := htight.1 (Real.exp z.re) ⟨hρ_lo, hρ_hi⟩ z.im ⟨hz.2.2.1, hz.2.2.2⟩
        rwa [Real.log_exp, Complex.re_add_im] at h)
      (fun θ hθ r₁ r₂ hr₁ h12 hr₂ => thinSlab_radial_lip_of_mg ds.mg_norm hε_pos.le hε_milli (by positivity) hθ hr₁ h12 hr₂)
      ds.g_in_B2s hw hdist
  · exact thinSlab_radial_seg_in_B8s hp (by positivity) (by linarith only [hs_pos]) (by linarith only [hs_out4, hs_pos])
      hmg₂_norm.continuous (fun z hz => (connectedComponentIn_subset _ _ (ds.mapsTo_comp₂ z hz)).1)
      (fun z hz => thinSlab_dist_sq_Ψ₂_eq ds (hreg₂_sub_ext z hz))
      (fun z hz => htight.2 z (hreg₂_sub_ext z hz))
      (fun θ hθ r₁ r₂ hr₁ h12 hr₂ => thinSlab_radial_lip_of_mg hmg₂_norm (by norm_num) le_rfl (by positivity) hθ hr₁ h12 hr₂)
      ds.Ψ₂_in_B2s hw hdist

/-! ## 2. Frontier containment (`frontier_sub` & `frontier_sub_core`) -/

private theorem thinSlab_graph_edge_in_closure
    {M : Type} [TopologicalSpace M] {Ψ : ℂ → M} {r_in r_out a b : ℝ}
    (hΨ : ContinuousOn Ψ {z : ℂ | Real.log r_in < z.re ∧ z.re < Real.log r_out ∧ a < z.im ∧ z.im < b})
    {ρ θ₀ : ℝ} (hρ_lo : Real.log r_in < Real.log ρ) (hρ_hi : Real.log ρ < Real.log r_out)
    (hθ : a < θ₀ ∧ θ₀ < b)
    {c d : ℝ} (hcd : c < d) (hθ_eq : θ₀ = c ∨ θ₀ = d) :
    Ψ ((Real.log ρ : ℂ) + (θ₀ : ℂ) * I) ∈
      closure (Ψ '' {z : ℂ | Real.log r_in < z.re ∧ z.re < Real.log r_out ∧ c < z.im ∧ z.im < d}) := by
  let U : Set ℂ := {z : ℂ | Real.log r_in < z.re ∧ z.re < Real.log r_out ∧ a < z.im ∧ z.im < b}
  have hU_open : IsOpen U := by
    have hEq : U = ({z : ℂ | Real.log r_in < z.re} ∩ {z : ℂ | z.re < Real.log r_out}) ∩
        ({z : ℂ | a < z.im} ∩ {z : ℂ | z.im < b}) := by ext z; simp [U, and_assoc]
    rw [hEq]
    exact ((isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const))
  have hw0 : (Real.log ρ : ℂ) + (θ₀ : ℂ) * I ∈ U := ⟨by simp; exact hρ_lo, by simp; exact hρ_hi, by simp; exact hθ.1, by simp; exact hθ.2⟩
  have hcont_at : ContinuousAt Ψ ((Real.log ρ : ℂ) + (θ₀ : ℂ) * I) :=
    (hΨ _ hw0).continuousAt (hU_open.mem_nhds hw0)
  rcases hθ_eq with hθc | hθd
  · rw [hθc] at hcont_at ⊢
    let seq : ℕ → ℂ := fun n => (Real.log ρ : ℂ) + ((c + (d - c) / (n + 2 : ℝ) : ℝ) : ℂ) * I
    have htend : Tendsto seq atTop (𝓝 ((Real.log ρ : ℂ) + (c : ℂ) * I)) := by
      have h0 : Tendsto (fun n : ℕ => (d - c) / (n + 2 : ℝ)) atTop (𝓝 0) :=
        ((tendsto_const_div_atTop_nhds_zero_nat (d - c)).comp (tendsto_add_atTop_nat 2)).congr
          (fun n => by dsimp only [Function.comp_apply]; push_cast; rfl)
      have h1 : Tendsto (fun n : ℕ => c + (d - c) / (n + 2 : ℝ)) atTop (𝓝 (c + 0)) :=
        tendsto_const_nhds.add h0
      rw [add_zero] at h1
      exact tendsto_const_nhds.add ((Complex.continuous_ofReal.continuousAt.tendsto.comp h1).mul tendsto_const_nhds)
    exact mem_closure_of_tendsto (hcont_at.tendsto.comp htend) (Eventually.of_forall fun n =>
      ⟨seq n, ⟨by simpa only [seq, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero] using hρ_lo,
        by simpa only [seq, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero] using hρ_hi,
        by simp only [seq, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero, zero_add]
           have hpos : 0 < (d - c) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hcd) (by positivity)
           linarith only [hpos],
        by simp only [seq, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero, zero_add]
           have hlt : (d - c) / ((n : ℝ) + 2) < d - c := div_lt_self (sub_pos.mpr hcd) (by linarith [Nat.cast_nonneg (α := ℝ) n])
           linarith only [hlt]⟩, rfl⟩)
  · rw [hθd] at hcont_at ⊢
    let seq : ℕ → ℂ := fun n => (Real.log ρ : ℂ) + ((d - (d - c) / (n + 2 : ℝ) : ℝ) : ℂ) * I
    have htend : Tendsto seq atTop (𝓝 ((Real.log ρ : ℂ) + (d : ℂ) * I)) := by
      have h0 : Tendsto (fun n : ℕ => (d - c) / (n + 2 : ℝ)) atTop (𝓝 0) :=
        ((tendsto_const_div_atTop_nhds_zero_nat (d - c)).comp (tendsto_add_atTop_nat 2)).congr
          (fun n => by dsimp only [Function.comp_apply]; push_cast; rfl)
      have h1 : Tendsto (fun n : ℕ => d - (d - c) / (n + 2 : ℝ)) atTop (𝓝 (d - 0)) :=
        tendsto_const_nhds.sub h0
      rw [sub_zero] at h1
      exact tendsto_const_nhds.add ((Complex.continuous_ofReal.continuousAt.tendsto.comp h1).mul tendsto_const_nhds)
    exact mem_closure_of_tendsto (hcont_at.tendsto.comp htend) (Eventually.of_forall fun n =>
      ⟨seq n, ⟨by simpa only [seq, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero] using hρ_lo,
        by simpa only [seq, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero] using hρ_hi,
        by simp only [seq, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero, zero_add]
           have hlt : (d - c) / ((n : ℝ) + 2) < d - c := div_lt_self (sub_pos.mpr hcd) (by linarith [Nat.cast_nonneg (α := ℝ) n])
           linarith only [hlt],
        by simp only [seq, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero, zero_add]
           have hpos : 0 < (d - c) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hcd) (by positivity)
           linarith only [hpos]⟩, rfl⟩)

theorem thinSlab_frontier_U_low_sub
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s)
    (hN : 24 ≤ N) (hC₂ : 8 ≤ C₂)
    (hscale : 8 * C₂ * thinSlabPropII13C0 * s < R_loc)
    {g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃}
    {ds : ThinSlabDoubleSpiralData d g}
    {base : ThinSlabDiskBaseData d g ds}
    (sp : ThinSlabDiskSplitData d g ds base)
    {q : M} (hq : q ∈ frontier sp.U_low)
    (hdist : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) < R_loc / (5 * C₂)) :
    (q ∈ thinSlabExtrinsicBallComponent Y V y (2 * s) ∪
      g.Ψ '' almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N ∪
      ds.Ψ₂ '' almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) ds.α₂ (N - 2) ∨
      dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) ≤ 4 * s) ∧
    (q ∈ closure (g.Ψ '' almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (g.α + 2 * Real.pi) (N - 2) ∪
      ds.Ψ₂ '' almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) (ds.α₂ + 2 * Real.pi) (N - 4)) ∨
      q ∈ closure (thinSlabExtrinsicBallComponent Y V y (4 * s))) := by
  have hs_pos : 0 < s := hp.s_pos
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have hs_out : 100 * s < R_loc / (2 * C₂) := by
    have h1 : 8 * C₂ * 100 * s ≤ 8 * C₂ * thinSlabPropII13C0 * s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left thinSlabPropII13C0_ge_100 (by positivity)) hs_pos.le
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)]
    nlinarith only [h1.trans_lt hscale, hC₂_pos, hs_pos]
  have hs_out4 : 50 * s < R_loc / (4 * C₂) := by
    linarith only [hs_out, show R_loc / (2 * C₂) = 2 * (R_loc / (4 * C₂)) by ring]
  have hR_pos : 0 < R_loc := by
    have h := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)).mp hs_out; nlinarith only [h, hs_pos, hC₂_pos]
  have hR5_lt : R_loc / (5 * C₂) < base.R_out := by
    have hpos : 0 < R_loc / C₂ := div_pos hR_pos hC₂_pos
    have h1 : R_loc / (5 * C₂) = (1 / 5 : ℝ) * (R_loc / C₂) := by ring
    have h2 : R_loc / (4 * C₂) = (1 / 4 : ℝ) * (R_loc / C₂) := by ring
    linarith only [base.R_out_mem.1, hs_out4, hs_pos, hpos, h1, h2]
  have hR3_lt2 : R_loc / (3 * C₂) < R_loc / (2 * C₂) := by
    have hpos : 0 < R_loc / C₂ := div_pos hR_pos hC₂_pos
    linarith only [hpos, show R_loc / (3 * C₂) = (1 / 3 : ℝ) * (R_loc / C₂) by ring,
      show R_loc / (2 * C₂) = (1 / 2 : ℝ) * (R_loc / C₂) by ring]
  have hN24 : (24 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN1 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N)
  have hN2 : ((N - 2 : ℕ) : ℝ) + 1 = ((N - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N - 1)
  have hN3 : ((N - 3 : ℕ) : ℝ) + 1 = ((N - 2 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N - 2)
  have hN4 : ((N - 4 : ℕ) : ℝ) + 1 = ((N - 3 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N - 3)
  have hN20 : (20 : ℝ) ≤ ((N - 4 : ℕ) : ℝ) := by exact_mod_cast (show 20 ≤ N - 4 by omega)
  have hN21 : (21 : ℝ) ≤ ((N - 3 : ℕ) : ℝ) := by exact_mod_cast (show 21 ≤ N - 3 by omega)
  rcases sp.frontier_U_low_in_D q hq (hdist.trans hR5_lt) with (⟨ρ, hρ, rfl⟩ | ⟨ρ, hρ, rfl⟩) | hcl
  · have ht₁ : g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ) ∈ Icc (g.α + Real.pi) (g.α + 2 * Real.pi * (N : ℝ) - Real.pi) :=
      ⟨by nlinarith only [hN24, hN1, Real.pi_pos], by nlinarith only [hN1, Real.pi_pos]⟩
    have hρp : 0 < ρ := by linarith only [hρ.1, hs_pos]
    have hρ_lo : Real.log (s / 4) < Real.log ρ := Real.log_lt_log (by positivity) (by linarith only [hρ.1, hs_pos])
    have hρ_hi : Real.log ρ < Real.log (R_loc / (2 * C₂)) :=
      Real.log_lt_log hρp ((hρ.2.trans_lt (base.rStar₁_spec _ ht₁).2.1).trans hR3_lt2)
    refine ⟨Or.inl (Or.inl (Or.inr ⟨_, ⟨by simp; exact hρ_lo, by simp; exact hρ_hi,
      by simp; nlinarith only [hN24, hN1, Real.pi_pos], by simp; nlinarith only [hN1, Real.pi_pos]⟩, rfl⟩)), Or.inl ?_⟩
    have hcl1 := thinSlab_graph_edge_in_closure ds.mg_norm.continuous hρ_lo hρ_hi
      (θ₀ := g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ))
      ⟨by nlinarith only [hN24, hN1, Real.pi_pos], by nlinarith only [hN1, Real.pi_pos]⟩
      (c := g.α + 2 * Real.pi) (d := g.α + 2 * Real.pi + 2 * Real.pi * ((N - 2 : ℕ) : ℝ))
      (by nlinarith only [hN21, hN3, Real.pi_pos]) (Or.inr (by nlinarith only [hN2, Real.pi_pos]))
    exact closure_mono subset_union_left hcl1
  · have ht₂ : ds.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ) ∈
        Icc (ds.α₂ + Real.pi / 2) (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2) :=
      ⟨by nlinarith only [hN21, Real.pi_pos], by nlinarith only [hN3, Real.pi_pos]⟩
    have hρp : 0 < ρ := by linarith only [hρ.1, hs_pos]
    have hρ_lo : Real.log (3 * s / 4) < Real.log ρ := Real.log_lt_log (by positivity) (by linarith only [hρ.1, hs_pos])
    have hρ_hi : Real.log ρ < Real.log (R_loc / (4 * C₂)) :=
      Real.log_lt_log hρp ((hρ.2.trans_lt (base.rStar₂_spec _ ht₂).2.1).trans (by linarith only [hs_pos]))
    refine ⟨Or.inl (Or.inr ⟨_, ⟨by simp; exact hρ_lo, by simp; exact hρ_hi,
      by simp; nlinarith only [hN21, Real.pi_pos], by simp; nlinarith only [hN3, Real.pi_pos]⟩, rfl⟩), Or.inl ?_⟩
    have hcl2 := thinSlab_graph_edge_in_closure ds.mg₂.continuous hρ_lo hρ_hi
      (θ₀ := ds.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ))
      ⟨by nlinarith only [hN21, Real.pi_pos], by nlinarith only [hN3, Real.pi_pos]⟩
      (c := ds.α₂ + 2 * Real.pi) (d := ds.α₂ + 2 * Real.pi + 2 * Real.pi * ((N - 4 : ℕ) : ℝ))
      (by nlinarith only [hN20, Real.pi_pos]) (Or.inr (by nlinarith only [hN4, Real.pi_pos]))
    exact closure_mono subset_union_right hcl2
  · have hle2 : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) ≤ 2 * s :=
      closure_minimal (fun p hp' => (mem_ball.mp (connectedComponentIn_subset _ _ hp').2).le)
        (isClosed_le ((coordinateToEuclidean.continuous.comp d.closedEmbedding.continuous).dist continuous_const) continuous_const) hcl
    exact ⟨Or.inr (by linarith only [hle2, hs_pos]), Or.inr (closure_mono
      (connectedComponentIn_mono y (inter_subset_inter_right V
        (preimage_mono (ball_subset_ball (by linarith only [hs_pos]))))) hcl)⟩

theorem thinSlab_frontier_U_high_sub
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s)
    (hN : 24 ≤ N) (hC₂ : 8 ≤ C₂)
    (hscale : 8 * C₂ * thinSlabPropII13C0 * s < R_loc)
    {g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃}
    {ds : ThinSlabDoubleSpiralData d g}
    {base : ThinSlabDiskBaseData d g ds}
    (sp : ThinSlabDiskSplitData d g ds base)
    {q : M} (hq : q ∈ frontier sp.U_high)
    (hdist : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) < R_loc / (5 * C₂)) :
    (q ∈ thinSlabExtrinsicBallComponent Y V y (2 * s) ∪
      g.Ψ '' almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N ∪
      ds.Ψ₂ '' almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) ds.α₂ (N - 2) ∨
      dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) ≤ 4 * s) ∧
    (q ∈ closure (g.Ψ '' almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (g.α + 2 * Real.pi) (N - 2) ∪
      ds.Ψ₂ '' almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) (ds.α₂ + 2 * Real.pi) (N - 4)) ∨
      q ∈ closure (thinSlabExtrinsicBallComponent Y V y (4 * s))) := by
  have hs_pos : 0 < s := hp.s_pos
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have hs_out : 100 * s < R_loc / (2 * C₂) := by
    have h1 : 8 * C₂ * 100 * s ≤ 8 * C₂ * thinSlabPropII13C0 * s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left thinSlabPropII13C0_ge_100 (by positivity)) hs_pos.le
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)]
    nlinarith only [h1.trans_lt hscale, hC₂_pos, hs_pos]
  have hs_out4 : 50 * s < R_loc / (4 * C₂) := by
    linarith only [hs_out, show R_loc / (2 * C₂) = 2 * (R_loc / (4 * C₂)) by ring]
  have hR_pos : 0 < R_loc := by
    have h := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)).mp hs_out; nlinarith only [h, hs_pos, hC₂_pos]
  have hR5_lt : R_loc / (5 * C₂) < base.R_out := by
    have hpos : 0 < R_loc / C₂ := div_pos hR_pos hC₂_pos
    have h1 : R_loc / (5 * C₂) = (1 / 5 : ℝ) * (R_loc / C₂) := by ring
    have h2 : R_loc / (4 * C₂) = (1 / 4 : ℝ) * (R_loc / C₂) := by ring
    linarith only [base.R_out_mem.1, hs_out4, hs_pos, hpos, h1, h2]
  have hR3_lt2 : R_loc / (3 * C₂) < R_loc / (2 * C₂) := by
    have hpos : 0 < R_loc / C₂ := div_pos hR_pos hC₂_pos
    linarith only [hpos, show R_loc / (3 * C₂) = (1 / 3 : ℝ) * (R_loc / C₂) by ring,
      show R_loc / (2 * C₂) = (1 / 2 : ℝ) * (R_loc / C₂) by ring]
  have hN24 : (24 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN1 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N)
  have hN2 : ((N - 2 : ℕ) : ℝ) + 1 = ((N - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N - 1)
  have hN3 : ((N - 3 : ℕ) : ℝ) + 1 = ((N - 2 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N - 2)
  have hN4 : ((N - 4 : ℕ) : ℝ) + 1 = ((N - 3 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N - 3)
  have hN20 : (20 : ℝ) ≤ ((N - 4 : ℕ) : ℝ) := by exact_mod_cast (show 20 ≤ N - 4 by omega)
  have hN22 : (22 : ℝ) ≤ ((N - 2 : ℕ) : ℝ) := by exact_mod_cast (show 22 ≤ N - 2 by omega)
  rcases sp.frontier_U_high_in_D q hq (hdist.trans hR5_lt) with (⟨ρ, hρ, rfl⟩ | ⟨ρ, hρ, rfl⟩) | hcl
  · have ht₁ : g.α + 2 * Real.pi ∈ Icc (g.α + Real.pi) (g.α + 2 * Real.pi * (N : ℝ) - Real.pi) :=
      ⟨by linarith only [Real.pi_pos], by nlinarith only [hN24, Real.pi_pos]⟩
    have hρp : 0 < ρ := by linarith only [hρ.1, hs_pos]
    have hρ_lo : Real.log (s / 4) < Real.log ρ := Real.log_lt_log (by positivity) (by linarith only [hρ.1, hs_pos])
    have hρ_hi : Real.log ρ < Real.log (R_loc / (2 * C₂)) :=
      Real.log_lt_log hρp ((hρ.2.trans_lt (base.rStar₁_spec _ ht₁).2.1).trans hR3_lt2)
    refine ⟨Or.inl (Or.inl (Or.inr ⟨_, ⟨by simp; exact hρ_lo, by simp; exact hρ_hi,
      by simp; linarith only [Real.pi_pos], by simp; nlinarith only [hN24, Real.pi_pos]⟩, rfl⟩)), Or.inl ?_⟩
    have hcl1 := thinSlab_graph_edge_in_closure ds.mg_norm.continuous hρ_lo hρ_hi
      (θ₀ := g.α + 2 * Real.pi)
      ⟨by linarith only [Real.pi_pos], by nlinarith only [hN24, Real.pi_pos]⟩
      (c := g.α + 2 * Real.pi) (d := g.α + 2 * Real.pi + 2 * Real.pi * ((N - 2 : ℕ) : ℝ))
      (by nlinarith only [hN22, Real.pi_pos]) (Or.inl rfl)
    exact closure_mono subset_union_left hcl1
  · have ht₂ : ds.α₂ + 2 * Real.pi ∈
        Icc (ds.α₂ + Real.pi / 2) (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2) :=
      ⟨by linarith only [Real.pi_pos], by nlinarith only [hN22, Real.pi_pos]⟩
    have hρp : 0 < ρ := by linarith only [hρ.1, hs_pos]
    have hρ_lo : Real.log (3 * s / 4) < Real.log ρ := Real.log_lt_log (by positivity) (by linarith only [hρ.1, hs_pos])
    have hρ_hi : Real.log ρ < Real.log (R_loc / (4 * C₂)) :=
      Real.log_lt_log hρp ((hρ.2.trans_lt (base.rStar₂_spec _ ht₂).2.1).trans (by linarith only [hs_pos]))
    refine ⟨Or.inl (Or.inr ⟨_, ⟨by simp; exact hρ_lo, by simp; exact hρ_hi,
      by simp; linarith only [Real.pi_pos], by simp; nlinarith only [hN22, Real.pi_pos]⟩, rfl⟩), Or.inl ?_⟩
    have hcl2 := thinSlab_graph_edge_in_closure ds.mg₂.continuous hρ_lo hρ_hi
      (θ₀ := ds.α₂ + 2 * Real.pi)
      ⟨by linarith only [Real.pi_pos], by nlinarith only [hN22, Real.pi_pos]⟩
      (c := ds.α₂ + 2 * Real.pi) (d := ds.α₂ + 2 * Real.pi + 2 * Real.pi * ((N - 4 : ℕ) : ℝ))
      (by nlinarith only [hN20, Real.pi_pos]) (Or.inl rfl)
    exact closure_mono subset_union_right hcl2
  · have hle2 : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) ≤ 2 * s :=
      closure_minimal (fun p hp' => (mem_ball.mp (connectedComponentIn_subset _ _ hp').2).le)
        (isClosed_le ((coordinateToEuclidean.continuous.comp d.closedEmbedding.continuous).dist continuous_const) continuous_const) hcl
    exact ⟨Or.inr (by linarith only [hle2, hs_pos]), Or.inr (closure_mono
      (connectedComponentIn_mono y (inter_subset_inter_right V
        (preimage_mono (ball_subset_ball (by linarith only [hs_pos]))))) hcl)⟩

/-! ## 3. One-half-turn opposite-ray length contradiction (`intrinsic_ball_in_SigmaMinus`) -/


end TwoAxisHelicoid
