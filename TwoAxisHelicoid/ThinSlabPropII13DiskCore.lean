import TwoAxisHelicoid.ThinSlabPropII13DiskBase

/-!
# Thin-slab CM IV Prop II.1.3 disk-split helpers: `Core`, radial sides & separator ordering

Factored helper theorems for `ThinSlabPropII13DiskSplit`:
1. `thinSlab_dist_sq_g_eq`, `thinSlab_dist_sq_Ψ₂_eq`: `dist² = ρ² + u²` in the normalized frame `ds.L_norm`.
2. `thinSlab_g_in_Core_of_dist_lt_2s`, `thinSlab_Ψ₂_in_Core_of_dist_lt_2s`: any sheet point in `B_{2 * s}(y)`
   lies in `Core = Σ_{y, 2 * s}`.
3. `thinSlab_rStar₁_eq_of_dist_eq`, `thinSlab_rStar₂_eq_of_dist_eq`: uniqueness of `rStar₁`, `rStar₂` on `∂B_{R_out}`.
4. `thinSlab_cut_radial_side`: radial-ray membership in `W_bot` / `W_top` for any crosscut `(t₁, t₂)`.
5. `thinSlab_U_low_below_sep`, `thinSlab_U_high_above_sep`: `pstar_c2_below_graph_outside_B4s` outside `B̄_{3 * s}(y)`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Metric Matrix Topology Filter Function InnerProductSpace Manifold
open scoped Matrix RealInnerProductSpace ContDiff Manifold ENNReal

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

private theorem mem_almostFlatLogRegion_polar {r₁ r₂ α r θ : ℝ} {N : ℕ}
    (hr₁ : 0 < r₁) (hlo : r₁ < r) (hhi : r < r₂)
    (hθ1 : α < θ) (hθ2 : θ < α + 2 * Real.pi * (N : ℝ)) :
    (Real.log r : ℂ) + (θ : ℂ) * I ∈ almostFlatLogRegion r₁ r₂ α N :=
  ⟨by simpa only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero]
        using Real.log_lt_log hr₁ hlo,
   by simpa only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero]
        using Real.log_lt_log (hr₁.trans hlo) hhi,
   by simpa only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero, zero_add]
        using hθ1,
   by simpa only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero, zero_add]
        using hθ2⟩

theorem thinSlab_radial_strict_mono_sq_any
    {M : Type} [TopologicalSpace M] {X : M → Fin 3 → ℝ} {κ : M → ℝ}
    {L : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} {Ψ : ℂ → M} {u : ℂ → ℝ}
    {r_in r_out α ε : ℝ} {N : ℕ}
    (hmg : AlmostFlatMultigraph X κ L Ψ u r_in r_out α N ε)
    (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 1000)
    {θ r₁ r₂ : ℝ} (hr₁_pos : 0 < r₁)
    (hdom : ∀ r ∈ Icc r₁ r₂, (Real.log r : ℂ) + (θ : ℂ) * I ∈ almostFlatLogRegion r_in r_out α N)
    (hu4 : ∀ r ∈ Ioo r₁ r₂, |u ((Real.log r : ℂ) + (θ : ℂ) * I)| ≤ 4 * r) :
    StrictMonoOn (fun r => r ^ 2 + u ((Real.log r : ℂ) + (θ : ℂ) * I) ^ 2) (Icc r₁ r₂) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ ?_
  · refine (continuousOn_id.pow 2).add (ContinuousOn.pow (fun r hr => ?_) 2)
    have hrp : 0 < r := hr₁_pos.trans_le hr.1
    have harg : ContinuousAt (fun t : ℝ => (Real.log t : ℂ) + (θ : ℂ) * I) r :=
      (Complex.continuous_ofReal.continuousAt.comp (f := Real.log) (Real.continuousAt_log hrp.ne')).add continuousAt_const
    exact ((hmg.smooth _ (hdom r hr)).continuousAt.comp (f := fun t : ℝ => (Real.log t : ℂ) + (θ : ℂ) * I) harg).continuousWithinAt
  · rw [interior_Icc]; intro r hr
    have hrp : 0 < r := hr₁_pos.trans hr.1
    have htd := hdom r (Ioo_subset_Icc_self hr)
    have hdu : DifferentiableAt ℝ u ((Real.log r : ℂ) + (θ : ℂ) * I) := (hmg.smooth _ htd).differentiableAt (by simp)
    have hγd : HasDerivAt (fun t : ℝ => (Real.log t : ℂ) + (θ : ℂ) * I) ((r⁻¹ : ℝ) : ℂ) r := by
      simpa using (Real.hasDerivAt_log hrp.ne').ofReal_comp.add_const ((θ : ℂ) * I)
    have hcd : HasDerivAt (fun t : ℝ => u ((Real.log t : ℂ) + (θ : ℂ) * I))
        (r⁻¹ * fderiv ℝ u ((Real.log r : ℂ) + (θ : ℂ) * I) 1) r := by
      have h1 := hdu.hasFDerivAt.comp_hasDerivAt r hγd
      rw [show ((r⁻¹ : ℝ) : ℂ) = r⁻¹ • (1 : ℂ) by simp [Complex.real_smul], map_smul, smul_eq_mul] at h1; exact h1
    have hgrad := hmg.gradient _ htd
    have hre : ((Real.log r : ℂ) + (θ : ℂ) * I).re = Real.log r := by simp
    rw [hre, show 2 * Real.log r = Real.log (r ^ 2) by rw [Real.log_pow]; ring,
      Real.exp_log (sq_pos_of_pos hrp)] at hgrad
    have hdf1 : |fderiv ℝ u ((Real.log r : ℂ) + (θ : ℂ) * I) 1| ≤ ε * r := by
      have hsq : |fderiv ℝ u ((Real.log r : ℂ) + (θ : ℂ) * I) 1| ^ 2 ≤ (ε * r) ^ 2 := by
        rw [sq_abs]; nlinarith only [hgrad, sq_nonneg (fderiv ℝ u ((Real.log r : ℂ) + (θ : ℂ) * I) I)]
      exact le_of_sq_le_sq hsq (mul_nonneg hε_nn hrp.le)
    have hder_le : |deriv (fun t : ℝ => u ((Real.log t : ℂ) + (θ : ℂ) * I)) r| ≤ ε := by
      rw [hcd.deriv, abs_mul, abs_of_pos (inv_pos.mpr hrp)]
      have h1 := mul_le_mul_of_nonneg_left hdf1 (inv_pos.mpr hrp).le
      have hrew : r⁻¹ * (ε * r) = ε := by field_simp [hrp.ne']
      linarith only [h1, hrew]
    have hd : HasDerivAt (fun t => t ^ 2 + u ((Real.log t : ℂ) + (θ : ℂ) * I) ^ 2)
        (2 * r + 2 * u ((Real.log r : ℂ) + (θ : ℂ) * I) *
          deriv (fun t => u ((Real.log t : ℂ) + (θ : ℂ) * I)) r) r := by
      have h1' : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
      have h2' := hcd.differentiableAt.hasDerivAt.fun_pow 2
      exact h1'.fun_add (by simpa [mul_assoc] using h2')
    rw [hd.deriv]
    have hprod : |u ((Real.log r : ℂ) + (θ : ℂ) * I) *
        deriv (fun t => u ((Real.log t : ℂ) + (θ : ℂ) * I)) r| ≤ (4 * r) * ε := by
      rw [abs_mul]; exact mul_le_mul (hu4 r hr) hder_le (abs_nonneg _) (by positivity)
    nlinarith only [(abs_le.mp hprod).1, hε_le, hrp]

/-! ## 1. Distance-squared identities & `Core` membership -/

theorem thinSlab_dist_sq_g_eq
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₂ C₃ : ℝ}
    {g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃}
    (ds : ThinSlabDoubleSpiralData d g)
    {w : ℂ} (hw : w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N) :
    dist (coordinateToEuclidean (Y (g.Ψ w))) (coordinateToEuclidean (Y y)) ^ 2 =
      Real.exp w.re ^ 2 + ds.u_norm w ^ 2 := by
  have hd : dist (coordinateToEuclidean (Y (g.Ψ w))) (coordinateToEuclidean (Y y)) =
      ‖coordinateToEuclidean (ds.L_norm (Y (g.Ψ w) - Y y))‖ := by
    rw [orthogonal_coord_norm_eq ds.L_orth, map_sub, dist_eq_norm]
  rw [hd, ← real_inner_self_eq_norm_sq, ds.mg_norm.graph w hw, coordinateToEuclidean_apply,
    EuclideanSpace.inner_toLp_toLp, star_trivial]
  simp only [dotProduct, Fin.sum_univ_three, logarithmicGraph, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have h1 : (Complex.exp w).re ^ 2 + (Complex.exp w).im ^ 2 = Real.exp w.re ^ 2 := by
    have h2 : (Complex.exp w).re ^ 2 + (Complex.exp w).im ^ 2 = ‖Complex.exp w‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [h2, Complex.norm_exp]
  nlinarith only [h1]

theorem thinSlab_dist_sq_Ψ₂_eq
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₂ C₃ : ℝ}
    {g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃}
    (ds : ThinSlabDoubleSpiralData d g)
    {w : ℂ} (hw : w ∈ thinSlabOtherHalfUExt s R_loc C₂ g.α N) :
    dist (coordinateToEuclidean (Y (ds.Ψ₂ w))) (coordinateToEuclidean (Y y)) ^ 2 =
      Real.exp w.re ^ 2 + ds.u₂_norm w ^ 2 := by
  have hd : dist (coordinateToEuclidean (Y (ds.Ψ₂ w))) (coordinateToEuclidean (Y y)) =
      ‖coordinateToEuclidean (ds.L_norm (Y (ds.Ψ₂ w) - Y y))‖ := by
    rw [orthogonal_coord_norm_eq ds.L_orth, map_sub, dist_eq_norm]
  rw [hd, ← real_inner_self_eq_norm_sq, ds.Ψ₂_graph_ext w hw, coordinateToEuclidean_apply,
    EuclideanSpace.inner_toLp_toLp, star_trivial]
  simp only [dotProduct, Fin.sum_univ_three, logarithmicGraph, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have h1 : (Complex.exp w).re ^ 2 + (Complex.exp w).im ^ 2 = Real.exp w.re ^ 2 := by
    have h2 : (Complex.exp w).re ^ 2 + (Complex.exp w).im ^ 2 = ‖Complex.exp w‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [h2, Complex.norm_exp]
  nlinarith only [h1]

theorem thinSlab_g_in_Core_of_dist_lt_2s
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s)
    (hε_pos : 0 < ε) (hε_milli : ε ≤ 1 / 1000) (hN : 24 ≤ N) (hC₂ : 8 ≤ C₂)
    (hscale : 8 * C₂ * thinSlabPropII13C0 * s < R_loc)
    {g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃}
    (ds : ThinSlabDoubleSpiralData d g)
    {w : ℂ} (hw : w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N)
    (hdist : dist (coordinateToEuclidean (Y (g.Ψ w))) (coordinateToEuclidean (Y y)) < 2 * s) :
    g.Ψ w ∈ thinSlabExtrinsicBallComponent Y V y (2 * s) := by
  have hs_pos : 0 < s := hp.s_pos
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have hs_out : 100 * s < R_loc / (2 * C₂) := by
    have h1 : 8 * C₂ * 100 * s ≤ 8 * C₂ * thinSlabPropII13C0 * s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left thinSlabPropII13C0_ge_100 (by positivity)) hs_pos.le
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)]
    nlinarith only [h1.trans_lt hscale, hC₂_pos, hs_pos]
  set ρ : ℝ := Real.exp w.re
  have hρ_lo : s / 4 < ρ := by rw [← Real.exp_log (by positivity : (0 : ℝ) < s / 4)]; exact Real.exp_lt_exp.mpr hw.1
  have hρ_hi : ρ < R_loc / (2 * C₂) := by
    rw [← Real.exp_log (by linarith only [hs_out, hs_pos] : (0 : ℝ) < R_loc / (2 * C₂))]
    exact Real.exp_lt_exp.mpr hw.2.1
  have hw_eq : (Real.log ρ : ℂ) + (w.im : ℂ) * I = w := by rw [Real.log_exp]; exact Complex.re_add_im w
  have hbase : g.Ψ ((Real.log ((4 / 5 : ℝ) * s) : ℂ) + (w.im : ℂ) * I) ∈
      thinSlabExtrinsicBallComponent Y V y (2 * s) := ds.g_in_B2s w.im ⟨hw.2.2.1, hw.2.2.2⟩
  set a : ℝ := min ρ ((4 / 5 : ℝ) * s)
  set b : ℝ := max ρ ((4 / 5 : ℝ) * s)
  have ha_lo : s / 4 < a := lt_min hρ_lo (by linarith only [hs_pos])
  have hb_hi : b < R_loc / (2 * C₂) := max_lt hρ_hi (by linarith only [hs_out, hs_pos])
  have hab : a ≤ b := le_trans (min_le_left _ _) (le_max_left _ _)
  have htight := (thinSlab_doubleSpiral_tight_height hp hε_pos hε_milli hN hC₂ hscale ds).1
  have hmono_pt : ∀ r ∈ Icc a b,
      dist (coordinateToEuclidean (Y (g.Ψ ((Real.log r : ℂ) + (w.im : ℂ) * I))))
        (coordinateToEuclidean (Y y)) < 2 * s := by
    intro r hr
    have hrp : 0 < r := (by positivity : (0 : ℝ) < s / 4).trans (ha_lo.trans_le hr.1)
    have hr_dom : (Real.log r : ℂ) + (w.im : ℂ) * I ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N :=
      mem_almostFlatLogRegion_polar (by positivity) (ha_lo.trans_le hr.1) (hr.2.trans_lt hb_hi) hw.2.2.1 hw.2.2.2
    have hb_lt_2s : dist (coordinateToEuclidean (Y (g.Ψ ((Real.log b : ℂ) + (w.im : ℂ) * I))))
        (coordinateToEuclidean (Y y)) < 2 * s := by
      rcases max_choice ρ ((4 / 5 : ℝ) * s) with hb_eq | hb_eq
      · dsimp only [b]; rw [hb_eq, hw_eq]; exact hdist
      · dsimp only [b]; rw [hb_eq]; exact mem_ball.mp (connectedComponentIn_subset _ _ hbase).2
    by_cases hrb : r = b
    · subst hrb; exact hb_lt_2s
    · have hlt_b : r < b := lt_of_le_of_ne hr.2 hrb
      by_cases hr_le : r ≤ (4 / 5 : ℝ) * s
      · have hsq_r := thinSlab_dist_sq_g_eq ds hr_dom
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero,
          Real.exp_log hrp] at hsq_r
        have hu := htight r ⟨ha_lo.trans_le hr.1, hr.2.trans_lt hb_hi⟩ w.im ⟨hw.2.2.1, hw.2.2.2⟩
        have habs : |r - s| ≤ s := abs_le.mpr ⟨by linarith only [hrp, hs_pos], by linarith only [hr_le, hs_pos]⟩
        have hu_sq : ds.u_norm ((Real.log r : ℂ) + (w.im : ℂ) * I) ^ 2 ≤ ((176 / 100 : ℝ) * s) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by linarith only [hu, habs, hs_pos]) 2
        have hr_sq : r ^ 2 ≤ ((4 / 5 : ℝ) * s) ^ 2 := pow_le_pow_left₀ hrp.le hr_le 2
        have hlt_sq : dist (coordinateToEuclidean (Y (g.Ψ ((Real.log r : ℂ) + (w.im : ℂ) * I))))
            (coordinateToEuclidean (Y y)) ^ 2 < (2 * s) ^ 2 := by
          have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs_pos
          have h1 : ((4 / 5 : ℝ) * s) ^ 2 + ((176 / 100 : ℝ) * s) ^ 2 < (2 * s) ^ 2 := by
            have hcoeff : ((4 / 5 : ℝ) * s) ^ 2 + ((176 / 100 : ℝ) * s) ^ 2 = (37376 / 10000 : ℝ) * s ^ 2 := by ring
            have hcoeff2 : (2 * s) ^ 2 = 4 * s ^ 2 := by ring
            linarith only [hcoeff, hcoeff2, hs2]
          linarith only [hsq_r, hu_sq, hr_sq, h1]
        have hnn : 0 ≤ dist (coordinateToEuclidean (Y (g.Ψ ((Real.log r : ℂ) + (w.im : ℂ) * I))))
            (coordinateToEuclidean (Y y)) := dist_nonneg
        nlinarith only [hlt_sq, hnn, hs_pos]
      · push Not at hr_le
        have hbp : 0 < b := hrp.trans hlt_b
        have hdom_b : (Real.log b : ℂ) + (w.im : ℂ) * I ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N :=
          mem_almostFlatLogRegion_polar (by positivity) (ha_lo.trans_le hab) hb_hi hw.2.2.1 hw.2.2.2
        have hmono := thinSlab_radial_strict_mono_sq_any ds.mg_norm hε_pos.le hε_milli (θ := w.im) (r₂ := b) hrp
          (fun t ht => mem_almostFlatLogRegion_polar (by positivity) ((ha_lo.trans_le hr.1).trans_le ht.1)
            (ht.2.trans_lt hb_hi) hw.2.2.1 hw.2.2.2)
          (fun t ht => by
            have ht_lo : (4 / 5 : ℝ) * s < t := hr_le.trans ht.1
            have hu := htight t ⟨(ha_lo.trans_le hr.1).trans ht.1, ht.2.trans hb_hi⟩ w.im ⟨hw.2.2.1, hw.2.2.2⟩
            have habs : |t - s| ≤ t + s := abs_le.mpr ⟨by linarith only [ht_lo, hs_pos], by linarith only [ht_lo, hs_pos]⟩
            linarith only [hu, habs, ht_lo, hs_pos])
        have hsq := hmono (left_mem_Icc.mpr hlt_b.le) (right_mem_Icc.mpr hlt_b.le) hlt_b
        have hsq_r := thinSlab_dist_sq_g_eq ds hr_dom
        have hsq_b := thinSlab_dist_sq_g_eq ds hdom_b
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero,
          Real.exp_log hrp, Real.exp_log hbp] at hsq_r hsq_b
        have hle_sq : dist (coordinateToEuclidean (Y (g.Ψ ((Real.log r : ℂ) + (w.im : ℂ) * I))))
            (coordinateToEuclidean (Y y)) ^ 2 ≤
            dist (coordinateToEuclidean (Y (g.Ψ ((Real.log b : ℂ) + (w.im : ℂ) * I))))
            (coordinateToEuclidean (Y y)) ^ 2 := by linarith only [hsq, hsq_r, hsq_b]
        have hnn_b : 0 ≤ dist (coordinateToEuclidean (Y (g.Ψ ((Real.log b : ℂ) + (w.im : ℂ) * I))))
            (coordinateToEuclidean (Y y)) := dist_nonneg
        have hlt_sq : dist (coordinateToEuclidean (Y (g.Ψ ((Real.log b : ℂ) + (w.im : ℂ) * I))))
            (coordinateToEuclidean (Y y)) ^ 2 < (2 * s) ^ 2 :=
          sq_lt_sq' (by linarith only [hnn_b, hs_pos]) hb_lt_2s
        have hnn_r : 0 ≤ dist (coordinateToEuclidean (Y (g.Ψ ((Real.log r : ℂ) + (w.im : ℂ) * I))))
            (coordinateToEuclidean (Y y)) := dist_nonneg
        nlinarith only [hle_sq, hlt_sq, hnn_r, hs_pos]
  let seg : ℝ → M := fun r => g.Ψ ((Real.log r : ℂ) + (w.im : ℂ) * I)
  have hseg_cont : ContinuousOn seg (Icc a b) :=
    ds.mg_norm.continuous.comp (fun r hr => by
      have hrp : 0 < r := (by positivity : (0 : ℝ) < s / 4).trans (ha_lo.trans_le hr.1)
      exact ((Complex.continuous_ofReal.continuousAt.comp (f := Real.log) (Real.continuousAt_log hrp.ne')).add
        continuousAt_const).continuousWithinAt)
      (fun r hr => mem_almostFlatLogRegion_polar (by positivity) (ha_lo.trans_le hr.1)
        (hr.2.trans_lt hb_hi) hw.2.2.1 hw.2.2.2)
  have hseg_sub : seg '' Icc a b ⊆ V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (coordinateToEuclidean (Y y)) (2 * s) := by
    rintro _ ⟨r, hr, rfl⟩
    have hdom : (Real.log r : ℂ) + (w.im : ℂ) * I ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N :=
      mem_almostFlatLogRegion_polar (by positivity) (ha_lo.trans_le hr.1) (hr.2.trans_lt hb_hi) hw.2.2.1 hw.2.2.2
    exact ⟨(connectedComponentIn_subset _ _ (g.mapsTo_comp _ hdom)).1, mem_ball.mpr (hmono_pt r hr)⟩
  have hcomp_eq := (connectedComponentIn_eq hbase).symm
  rw [← hw_eq]; change seg ρ ∈ _; unfold thinSlabExtrinsicBallComponent; rw [← hcomp_eq]
  exact (isPreconnected_Icc.image seg hseg_cont).subset_connectedComponentIn
    ⟨(4 / 5 : ℝ) * s, ⟨min_le_right _ _, le_max_right _ _⟩, rfl⟩ hseg_sub
    ⟨ρ, ⟨min_le_left _ _, le_max_left _ _⟩, rfl⟩

theorem thinSlab_Ψ₂_in_Core_of_dist_lt_2s
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s)
    (hε_pos : 0 < ε) (hε_milli : ε ≤ 1 / 1000) (hN : 24 ≤ N) (hC₂ : 8 ≤ C₂)
    (hscale : 8 * C₂ * thinSlabPropII13C0 * s < R_loc)
    {g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃}
    (ds : ThinSlabDoubleSpiralData d g)
    {w : ℂ} (hw : w ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) ds.α₂ (N - 2))
    (hdist : dist (coordinateToEuclidean (Y (ds.Ψ₂ w))) (coordinateToEuclidean (Y y)) < 2 * s) :
    ds.Ψ₂ w ∈ thinSlabExtrinsicBallComponent Y V y (2 * s) := by
  have hs_pos : 0 < s := hp.s_pos
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have hs_out : 100 * s < R_loc / (2 * C₂) := by
    have h1 : 8 * C₂ * 100 * s ≤ 8 * C₂ * thinSlabPropII13C0 * s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left thinSlabPropII13C0_ge_100 (by positivity)) hs_pos.le
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)]
    nlinarith only [h1.trans_lt hscale, hC₂_pos, hs_pos]
  have hs_out4 : 50 * s < R_loc / (4 * C₂) := by
    linarith only [hs_out, show R_loc / (2 * C₂) = 2 * (R_loc / (4 * C₂)) by ring]
  have hN2 : ((N - 2 : ℕ) : ℝ) + 1 = ((N - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N - 1)
  have hreg₂_sub_ext : ∀ z ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) ds.α₂ (N - 2),
      z ∈ thinSlabOtherHalfUExt s R_loc C₂ g.α N := fun z hz => by
    have h1 : R_loc / (4 * C₂) < (7 / 24 : ℝ) * R_loc / C₂ := by
      have hpos : 0 < R_loc / (4 * C₂) := by linarith only [hs_out4, hs_pos]
      linarith only [hpos, show (7 / 24 : ℝ) * R_loc / C₂ = (7 / 6 : ℝ) * (R_loc / (4 * C₂)) by ring]
    exact ⟨(Real.log_lt_log (by positivity) (by linarith only [hs_pos])).trans hz.1,
           hz.2.1.trans (Real.log_lt_log (by linarith only [hs_out4, hs_pos]) h1),
           by rw [ds.α₂_eq] at hz; linarith only [hz.2.2.1, Real.pi_pos],
           by rw [ds.α₂_eq] at hz; nlinarith only [hz.2.2.2, hN2, Real.pi_pos]⟩
  have hmg₂_norm : AlmostFlatMultigraph (fun q => Y q - Y y) (surfaceCurvatureScale Y) ds.L_norm
      ds.Ψ₂ ds.u₂_norm (3 * s / 4) (R_loc / (4 * C₂)) ds.α₂ (N - 2) (1 / 1000) := by
    rcases ds.choice with ⟨hff, hL, _⟩ | ⟨hft, hL, _⟩
    · rw [hL, ds.u₂_norm_eq.1 hff]; exact ds.mg₂
    · rw [hL, ds.u₂_norm_eq.2 hft]; exact almostFlatMultigraph_flip_sign ds.mg₂
  set ρ : ℝ := Real.exp w.re
  have hρ_lo : 3 * s / 4 < ρ := by rw [← Real.exp_log (by positivity : (0 : ℝ) < 3 * s / 4)]; exact Real.exp_lt_exp.mpr hw.1
  have hρ_hi : ρ < R_loc / (4 * C₂) := by
    rw [← Real.exp_log (by linarith only [hs_out4, hs_pos] : (0 : ℝ) < R_loc / (4 * C₂))]
    exact Real.exp_lt_exp.mpr hw.2.1
  have hw_eq : (Real.log ρ : ℂ) + (w.im : ℂ) * I = w := by rw [Real.log_exp]; exact Complex.re_add_im w
  have hbase : ds.Ψ₂ ((Real.log ((4 / 5 : ℝ) * s) : ℂ) + (w.im : ℂ) * I) ∈
      thinSlabExtrinsicBallComponent Y V y (2 * s) := ds.Ψ₂_in_B2s w.im ⟨hw.2.2.1, hw.2.2.2⟩
  set a : ℝ := min ρ ((4 / 5 : ℝ) * s)
  set b : ℝ := max ρ ((4 / 5 : ℝ) * s)
  have ha_lo : 3 * s / 4 < a := lt_min hρ_lo (by linarith only [hs_pos])
  have hb_hi : b < R_loc / (4 * C₂) := max_lt hρ_hi (by linarith only [hs_out4, hs_pos])
  have hab : a ≤ b := le_trans (min_le_left _ _) (le_max_left _ _)
  have htight₂ := (thinSlab_doubleSpiral_tight_height hp hε_pos hε_milli hN hC₂ hscale ds).2
  have hmono_pt : ∀ r ∈ Icc a b,
      dist (coordinateToEuclidean (Y (ds.Ψ₂ ((Real.log r : ℂ) + (w.im : ℂ) * I))))
        (coordinateToEuclidean (Y y)) < 2 * s := by
    intro r hr
    have hrp : 0 < r := (by positivity : (0 : ℝ) < 3 * s / 4).trans (ha_lo.trans_le hr.1)
    have hr_dom : (Real.log r : ℂ) + (w.im : ℂ) * I ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) ds.α₂ (N - 2) :=
      mem_almostFlatLogRegion_polar (by positivity) (ha_lo.trans_le hr.1) (hr.2.trans_lt hb_hi) hw.2.2.1 hw.2.2.2
    have hb_lt_2s : dist (coordinateToEuclidean (Y (ds.Ψ₂ ((Real.log b : ℂ) + (w.im : ℂ) * I))))
        (coordinateToEuclidean (Y y)) < 2 * s := by
      rcases max_choice ρ ((4 / 5 : ℝ) * s) with hb_eq | hb_eq
      · dsimp only [b]; rw [hb_eq, hw_eq]; exact hdist
      · dsimp only [b]; rw [hb_eq]; exact mem_ball.mp (connectedComponentIn_subset _ _ hbase).2
    by_cases hrb : r = b
    · subst hrb; exact hb_lt_2s
    · have hlt_b : r < b := lt_of_le_of_ne hr.2 hrb
      by_cases hr_le : r ≤ (4 / 5 : ℝ) * s
      · have hsq_r := thinSlab_dist_sq_Ψ₂_eq ds (hreg₂_sub_ext _ hr_dom)
        have hu := htight₂ _ (hreg₂_sub_ext _ hr_dom)
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero,
          Real.exp_log hrp] at hsq_r hu
        have habs : |r - s| ≤ s := abs_le.mpr ⟨by linarith only [hrp, hs_pos], by linarith only [hr_le, hs_pos]⟩
        have hu_sq : ds.u₂_norm ((Real.log r : ℂ) + (w.im : ℂ) * I) ^ 2 ≤ ((176 / 100 : ℝ) * s) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by linarith only [hu, habs, hs_pos]) 2
        have hr_sq : r ^ 2 ≤ ((4 / 5 : ℝ) * s) ^ 2 := pow_le_pow_left₀ hrp.le hr_le 2
        have hlt_sq : dist (coordinateToEuclidean (Y (ds.Ψ₂ ((Real.log r : ℂ) + (w.im : ℂ) * I))))
            (coordinateToEuclidean (Y y)) ^ 2 < (2 * s) ^ 2 := by
          have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs_pos
          have h1 : ((4 / 5 : ℝ) * s) ^ 2 + ((176 / 100 : ℝ) * s) ^ 2 < (2 * s) ^ 2 := by
            have hcoeff : ((4 / 5 : ℝ) * s) ^ 2 + ((176 / 100 : ℝ) * s) ^ 2 = (37376 / 10000 : ℝ) * s ^ 2 := by ring
            have hcoeff2 : (2 * s) ^ 2 = 4 * s ^ 2 := by ring
            linarith only [hcoeff, hcoeff2, hs2]
          linarith only [hsq_r, hu_sq, hr_sq, h1]
        have hnn : 0 ≤ dist (coordinateToEuclidean (Y (ds.Ψ₂ ((Real.log r : ℂ) + (w.im : ℂ) * I))))
            (coordinateToEuclidean (Y y)) := dist_nonneg
        nlinarith only [hlt_sq, hnn, hs_pos]
      · push Not at hr_le
        have hbp : 0 < b := hrp.trans hlt_b
        have hdom_b : (Real.log b : ℂ) + (w.im : ℂ) * I ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) ds.α₂ (N - 2) :=
          mem_almostFlatLogRegion_polar (by positivity) (ha_lo.trans_le hab) hb_hi hw.2.2.1 hw.2.2.2
        have hmono := thinSlab_radial_strict_mono_sq_any hmg₂_norm (by norm_num : (0 : ℝ) ≤ 1 / 1000) le_rfl (θ := w.im) (r₂ := b) hrp
          (fun t ht => mem_almostFlatLogRegion_polar (by positivity) ((ha_lo.trans_le hr.1).trans_le ht.1)
            (ht.2.trans_lt hb_hi) hw.2.2.1 hw.2.2.2)
          (fun t ht => by
            have ht_lo : (4 / 5 : ℝ) * s < t := hr_le.trans ht.1
            have ht_dom := mem_almostFlatLogRegion_polar (by positivity) ((ha_lo.trans_le hr.1).trans ht.1)
              (ht.2.trans hb_hi) hw.2.2.1 hw.2.2.2
            have hu := htight₂ _ (hreg₂_sub_ext _ ht_dom)
            simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero,
              Real.exp_log (hrp.trans ht.1)] at hu
            have habs : |t - s| ≤ t + s := abs_le.mpr ⟨by linarith only [ht_lo, hs_pos], by linarith only [ht_lo, hs_pos]⟩
            linarith only [hu, habs, ht_lo, hs_pos])
        have hsq := hmono (left_mem_Icc.mpr hlt_b.le) (right_mem_Icc.mpr hlt_b.le) hlt_b
        have hsq_r := thinSlab_dist_sq_Ψ₂_eq ds (hreg₂_sub_ext _ hr_dom)
        have hsq_b := thinSlab_dist_sq_Ψ₂_eq ds (hreg₂_sub_ext _ hdom_b)
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero,
          Real.exp_log hrp, Real.exp_log hbp] at hsq_r hsq_b
        have hle_sq : dist (coordinateToEuclidean (Y (ds.Ψ₂ ((Real.log r : ℂ) + (w.im : ℂ) * I))))
            (coordinateToEuclidean (Y y)) ^ 2 ≤
            dist (coordinateToEuclidean (Y (ds.Ψ₂ ((Real.log b : ℂ) + (w.im : ℂ) * I))))
            (coordinateToEuclidean (Y y)) ^ 2 := by linarith only [hsq, hsq_r, hsq_b]
        have hnn_b : 0 ≤ dist (coordinateToEuclidean (Y (ds.Ψ₂ ((Real.log b : ℂ) + (w.im : ℂ) * I))))
            (coordinateToEuclidean (Y y)) := dist_nonneg
        have hlt_sq : dist (coordinateToEuclidean (Y (ds.Ψ₂ ((Real.log b : ℂ) + (w.im : ℂ) * I))))
            (coordinateToEuclidean (Y y)) ^ 2 < (2 * s) ^ 2 :=
          sq_lt_sq' (by linarith only [hnn_b, hs_pos]) hb_lt_2s
        have hnn_r : 0 ≤ dist (coordinateToEuclidean (Y (ds.Ψ₂ ((Real.log r : ℂ) + (w.im : ℂ) * I))))
            (coordinateToEuclidean (Y y)) := dist_nonneg
        nlinarith only [hle_sq, hlt_sq, hnn_r, hs_pos]
  let seg : ℝ → M := fun r => ds.Ψ₂ ((Real.log r : ℂ) + (w.im : ℂ) * I)
  have hseg_cont : ContinuousOn seg (Icc a b) :=
    hmg₂_norm.continuous.comp (fun r hr => by
      have hrp : 0 < r := (by positivity : (0 : ℝ) < 3 * s / 4).trans (ha_lo.trans_le hr.1)
      exact ((Complex.continuous_ofReal.continuousAt.comp (f := Real.log) (Real.continuousAt_log hrp.ne')).add
        continuousAt_const).continuousWithinAt)
      (fun r hr => mem_almostFlatLogRegion_polar (by positivity) (ha_lo.trans_le hr.1)
        (hr.2.trans_lt hb_hi) hw.2.2.1 hw.2.2.2)
  have hseg_sub : seg '' Icc a b ⊆ V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (coordinateToEuclidean (Y y)) (2 * s) := by
    rintro _ ⟨r, hr, rfl⟩
    have hdom : (Real.log r : ℂ) + (w.im : ℂ) * I ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) ds.α₂ (N - 2) :=
      mem_almostFlatLogRegion_polar (by positivity) (ha_lo.trans_le hr.1) (hr.2.trans_lt hb_hi) hw.2.2.1 hw.2.2.2
    exact ⟨ds.Ψ₂_in_V_ext _ (hreg₂_sub_ext _ hdom), mem_ball.mpr (hmono_pt r hr)⟩
  have hcomp_eq := (connectedComponentIn_eq hbase).symm
  rw [← hw_eq]; change seg ρ ∈ _; unfold thinSlabExtrinsicBallComponent; rw [← hcomp_eq]
  exact (isPreconnected_Icc.image seg hseg_cont).subset_connectedComponentIn
    ⟨(4 / 5 : ℝ) * s, ⟨min_le_right _ _, le_max_right _ _⟩, rfl⟩ hseg_sub
    ⟨ρ, ⟨min_le_left _ _, le_max_left _ _⟩, rfl⟩

/-! ## 2. Uniqueness of `rStar₁` and `rStar₂` on `∂B_{R_out}` -/

theorem thinSlab_rStar₁_unique_of_sq_eq
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s)
    (hε_pos : 0 < ε) (hε_milli : ε ≤ 1 / 1000) (hC₂ : 8 ≤ C₂)
    (hscale : 8 * C₂ * thinSlabPropII13C0 * s < R_loc)
    {g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃}
    {ds : ThinSlabDoubleSpiralData d g}
    (base : ThinSlabDiskBaseData d g ds)
    {θ ρ : ℝ} (hθm : θ ∈ Icc (g.α + Real.pi) (g.α + 2 * Real.pi * (N : ℝ) - Real.pi))
    (hρ : ρ ∈ Ioo s (R_loc / (4 * C₂)))
    (hsq : base.R_out ^ 2 = ρ ^ 2 + ds.u_norm ((Real.log ρ : ℂ) + (θ : ℂ) * I) ^ 2) :
    ρ = base.rStar₁ θ := by
  have hs_pos : 0 < s := hp.s_pos
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have hs_out : 100 * s < R_loc / (2 * C₂) := by
    have h1 : 8 * C₂ * 100 * s ≤ 8 * C₂ * thinSlabPropII13C0 * s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left thinSlabPropII13C0_ge_100 (by positivity)) hs_pos.le
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)]
    nlinarith only [h1.trans_lt hscale, hC₂_pos, hs_pos]
  have hR_pos : 0 < R_loc := by
    have h := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)).mp hs_out; nlinarith only [h, hs_pos, hC₂_pos]
  have hR3_lt2 : R_loc / (3 * C₂) < R_loc / (2 * C₂) := by
    have hpos : 0 < R_loc / C₂ := div_pos hR_pos hC₂_pos
    linarith only [hpos, show R_loc / (3 * C₂) = (1 / 3 : ℝ) * (R_loc / C₂) by ring,
      show R_loc / (2 * C₂) = (1 / 2 : ℝ) * (R_loc / C₂) by ring]
  have hρ_le_R3 : ρ ≤ R_loc / (3 * C₂) := by
    have hpos : 0 < R_loc / C₂ := div_pos hR_pos hC₂_pos
    linarith only [hρ.2, hpos, show R_loc / (4 * C₂) = (1 / 4 : ℝ) * (R_loc / C₂) by ring,
      show R_loc / (3 * C₂) = (1 / 3 : ℝ) * (R_loc / C₂) by ring]
  rcases lt_trichotomy ρ (base.rStar₁ θ) with hlt | heq | hgt
  · exact absurd ((base.rStar₁_lt_iff θ hθm ρ ⟨by linarith only [hρ.1, hs_pos], hρ_le_R3⟩).mpr hlt) (by linarith only [hsq])
  · exact heq
  · exfalso
    have hr0_pos : 0 < base.rStar₁ θ := by linarith only [(base.rStar₁_spec θ hθm).1.1, hs_pos]
    have hdom_t : ∀ t ∈ Icc (base.rStar₁ θ) ρ,
        (Real.log t : ℂ) + (θ : ℂ) * I ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N := fun t ht =>
      mem_almostFlatLogRegion_polar (by positivity) (by linarith only [ht.1, (base.rStar₁_spec θ hθm).1.1, hs_pos])
        (ht.2.trans_lt (hρ_le_R3.trans_lt hR3_lt2)) (by linarith only [hθm.1, Real.pi_pos]) (by linarith only [hθm.2, Real.pi_pos])
    have hmono := thinSlab_radial_strict_mono_sq_any ds.mg_norm hε_pos.le hε_milli (θ := θ) (r₂ := ρ) hr0_pos hdom_t (fun t ht => by
      have htd := hdom_t t (Ioo_subset_Icc_self ht)
      have htp : 0 < t := hr0_pos.trans ht.1
      have hu := ds.height_3ρ _ htd (by
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero,
          Real.exp_log htp]
        linarith only [ht.1, (base.rStar₁_spec θ hθm).1.1, hs_pos])
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero,
        Real.exp_log htp] at hu
      linarith only [hu, htp])
    have hlt := hmono (left_mem_Icc.mpr hgt.le) (right_mem_Icc.mpr hgt.le) hgt
    have hsq0 := (base.rStar₁_spec θ hθm).2.2
    linarith only [hlt, hsq, hsq0]

theorem thinSlab_rStar₂_unique_of_sq_eq
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s)
    (hε_pos : 0 < ε) (hε_milli : ε ≤ 1 / 1000) (hN : 24 ≤ N) (hC₂ : 8 ≤ C₂)
    (hscale : 8 * C₂ * thinSlabPropII13C0 * s < R_loc)
    {g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃}
    {ds : ThinSlabDoubleSpiralData d g}
    (base : ThinSlabDiskBaseData d g ds)
    {θ ρ : ℝ} (hθm : θ ∈ Icc (ds.α₂ + Real.pi / 2) (ds.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi / 2))
    (hρ : ρ ∈ Ioo s (R_loc / (4 * C₂)))
    (hsq : base.R_out ^ 2 = ρ ^ 2 + ds.u₂_norm ((Real.log ρ : ℂ) + (θ : ℂ) * I) ^ 2) :
    ρ = base.rStar₂ θ := by
  have hs_pos : 0 < s := hp.s_pos
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have hs_out : 100 * s < R_loc / (2 * C₂) := by
    have h1 : 8 * C₂ * 100 * s ≤ 8 * C₂ * thinSlabPropII13C0 * s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left thinSlabPropII13C0_ge_100 (by positivity)) hs_pos.le
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)]
    nlinarith only [h1.trans_lt hscale, hC₂_pos, hs_pos]
  have hs_out4 : 50 * s < R_loc / (4 * C₂) := by
    linarith only [hs_out, show R_loc / (2 * C₂) = 2 * (R_loc / (4 * C₂)) by ring]
  have hR_out_gt48 : 48 * s < base.R_out := by linarith only [base.R_out_mem.1, hs_out4, hs_pos]
  have hN2 : ((N - 2 : ℕ) : ℝ) + 1 = ((N - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N - 1)
  have hreg₂_sub_ext : ∀ z ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) ds.α₂ (N - 2),
      z ∈ thinSlabOtherHalfUExt s R_loc C₂ g.α N := fun z hz => by
    have h1 : R_loc / (4 * C₂) < (7 / 24 : ℝ) * R_loc / C₂ := by
      have hpos : 0 < R_loc / (4 * C₂) := by linarith only [hs_out4, hs_pos]
      linarith only [hpos, show (7 / 24 : ℝ) * R_loc / C₂ = (7 / 6 : ℝ) * (R_loc / (4 * C₂)) by ring]
    exact ⟨(Real.log_lt_log (by positivity) (by linarith only [hs_pos])).trans hz.1,
           hz.2.1.trans (Real.log_lt_log (by linarith only [hs_out4, hs_pos]) h1),
           by rw [ds.α₂_eq] at hz; linarith only [hz.2.2.1, Real.pi_pos],
           by rw [ds.α₂_eq] at hz; nlinarith only [hz.2.2.2, hN2, Real.pi_pos]⟩
  have hρ_le_rhi : ρ ≤ R_loc / (4 * C₂) - s / 4 := by
    have hρ_le_R : ρ ≤ base.R_out := by
      nlinarith only [hsq, sq_nonneg (ds.u₂_norm ((Real.log ρ : ℂ) + (θ : ℂ) * I)), hs_pos.trans hρ.1, hR_out_gt48, hs_pos]
    linarith only [hρ_le_R, base.R_out_mem.2, hs_pos]
  rcases lt_trichotomy ρ (base.rStar₂ θ) with hlt | heq | hgt
  · exact absurd ((base.rStar₂_lt_iff θ hθm ρ ⟨by linarith only [hρ.1, hs_pos], hρ_le_rhi⟩).mpr hlt) (by linarith only [hsq])
  · exact heq
  · exfalso
    have hmg₂_norm : AlmostFlatMultigraph (fun q => Y q - Y y) (surfaceCurvatureScale Y) ds.L_norm
        ds.Ψ₂ ds.u₂_norm (3 * s / 4) (R_loc / (4 * C₂)) ds.α₂ (N - 2) (1 / 1000) := by
      rcases ds.choice with ⟨hff, hL, _⟩ | ⟨hft, hL, _⟩
      · rw [hL, ds.u₂_norm_eq.1 hff]; exact ds.mg₂
      · rw [hL, ds.u₂_norm_eq.2 hft]; exact almostFlatMultigraph_flip_sign ds.mg₂
    have htight := (thinSlab_doubleSpiral_tight_height hp hε_pos hε_milli hN hC₂ hscale ds).2
    have hr0_pos : 0 < base.rStar₂ θ := by linarith only [(base.rStar₂_spec θ hθm).1.1, hs_pos]
    have hdom_t : ∀ t ∈ Icc (base.rStar₂ θ) ρ,
        (Real.log t : ℂ) + (θ : ℂ) * I ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) ds.α₂ (N - 2) := fun t ht =>
      mem_almostFlatLogRegion_polar (by positivity) (by linarith only [ht.1, (base.rStar₂_spec θ hθm).1.1, hs_pos])
        (ht.2.trans_lt hρ.2) (by linarith only [hθm.1, Real.pi_pos]) (by linarith only [hθm.2, Real.pi_pos])
    have hmono := thinSlab_radial_strict_mono_sq_any hmg₂_norm (by norm_num : (0 : ℝ) ≤ 1 / 1000) le_rfl (θ := θ) (r₂ := ρ) hr0_pos hdom_t (fun t ht => by
      have htd := hdom_t t (Ioo_subset_Icc_self ht)
      have htp : 0 < t := hr0_pos.trans ht.1
      have hu := htight _ (hreg₂_sub_ext _ htd)
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero,
        Real.exp_log htp] at hu
      have habs : |t - s| ≤ t + s := abs_le.mpr ⟨by linarith only [htp, hs_pos], by linarith only [htp, hs_pos]⟩
      linarith only [hu, habs, ht.1, (base.rStar₂_spec θ hθm).1.1, hs_pos])
    have hlt := hmono (left_mem_Icc.mpr hgt.le) (right_mem_Icc.mpr hgt.le) hgt
    have hsq0 := (base.rStar₂_spec θ hθm).2.2
    linarith only [hlt, hsq, hsq0]


end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.thinSlab_g_in_Core_of_dist_lt_2s
#print axioms TwoAxisHelicoid.thinSlab_Ψ₂_in_Core_of_dist_lt_2s
#print axioms TwoAxisHelicoid.thinSlab_rStar₁_unique_of_sq_eq
#print axioms TwoAxisHelicoid.thinSlab_rStar₂_unique_of_sq_eq
