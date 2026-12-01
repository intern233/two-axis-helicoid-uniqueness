import TwoAxisHelicoid.MinimalGraphConformalDisk
import TwoAxisHelicoid.FiniteGaussPositiveHeight
import TwoAxisHelicoid.CM1GraphCurvature
import TwoAxisHelicoid.TubeLiftContinuation
import TwoAxisHelicoid.LocalMinimalCurvatureTransport
import TwoAxisHelicoid.MinimalSurfaceCurvatureScale
import TwoAxisHelicoid.UTSMinimalGraphLogSlope

/-!
# CM I Theorem 0.3 Band Lift: Proper Non-Vertical Covering + Small-Oscillation Gradient & Curvature

Proves the global band-lifting and regularity engine for `CM1Theorem03Statement` (Steps 5–6),
consuming ONLY pointwise non-verticality inside the barrier band `E_Γ` (and disjointness of `U`
from the barrier walls `u_Γ`):

1. `cm1_minimal_graph_small_osc_grad_and_curv`: any smooth minimal graph `u` over `ball a R` with
   oscillation `|u z - u a| < h` (`4096 * h / R ≤ 1 / 3`) satisfies `‖utsMgGrad u a‖ ≤ 1024 * h / R`
   and `chartCurvatureScale (euclideanGraph u) a ≤ 4194304 * h / R ^ 2`, directly from
   `minimal_graph_actual_conformal_disk` + `finite_gauss_positive_height_tangent_bound` +
   `cm1_small_slope_curvature_bound` (zero Schauder estimates, zero stability mass integrals).
2. `cm1_band_lift_almostFlatMultigraph`: lifts a seed point `(q_seed, w_seed) ∈ U × S_band` inside
   the barrier band `u_Γ(w + 2πi) < Y q 2 < u_Γ w` across the entire open log-polar band via
   `TubeLiftContinuation.convex_exhaustion_lift` on compact rectangles, upgrades to a smooth
   injective `AlmostFlatMultigraph` `(Ψ_ext, u_ext)` over `(2 * r_in, r_out / 2) × (α_Γ + π / 2, ...)`
   with gradient and `√2 κ r` at most `ε`, and certifies exact agreement with any initial
   multigraph `(Ψ_g, u_g)` trapped in the band on the overlap.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Function Filter Metric Topology InnerProductSpace Manifold
open scoped Topology ContDiff Manifold RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Small-oscillation gradient & curvature bound for minimal graphs -/

/-- Directional gradient bound for a smooth minimal graph `u` over `ball a R` with `|u z - u a| < h`
and `1024 * h / R ≤ 1 / 2`: `‖utsMgGrad u a‖ ≤ 1024 * h / R`. -/
theorem cm1_minimal_graph_small_osc_grad {u : ℂ → ℝ} {a : ℂ} {R h : ℝ}
    (hR : 0 < R) (hh : 0 < h) (hsmall : 1024 * h / R ≤ 1 / 2)
    (smooth : ∀ z ∈ ball a R, ContDiffAt ℝ ∞ u z)
    (minimal : ∀ z ∈ ball a R, MinimalGraphEquation u z)
    (hosc : ∀ z ∈ ball a R, |u z - u a| < h) :
    ‖utsMgGrad u a‖ ≤ 1024 * h / R := by
  obtain ⟨φ, G, hφ0, hG_an, hdata⟩ := minimal_graph_actual_conformal_disk hR smooth minimal
  let F : ℂ → Fin 3 → ℝ := fun w => euclideanGraph u (φ w) - euclideanGraph u a
  have hF0 : F 0 = 0 := by simp [F, hφ0]
  have hF_deriv : ∀ w ∈ ball (0 : ℂ) (R / 64),
      HasFDerivAt F (nullRealDerivative (finiteGaussTriple (G w) 1)) w := fun w hw =>
    (hdata w hw).2.2.2.sub_const (euclideanGraph u a)
  let e3 : 𝔼 := coordinateToEuclidean (![0, 0, 1] : Fin 3 → ℝ)
  have hpos : ∀ w ∈ ball (0 : ℂ) (R / 64), 0 < ⟪e3, coordinateToEuclidean (F w)⟫ + h := by
    intro w hw
    have hinner : ⟪e3, coordinateToEuclidean (F w)⟫ = u (φ w) - u a := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [e3, F, dotProduct, Fin.sum_univ_three, euclideanGraph]
    rw [hinner]
    have hφ_mem : φ w ∈ ball a R :=
      ball_subset_ball (by linarith only [hR]) (hdata w hw).1
    linarith only [(abs_lt.mp (hosc (φ w) hφ_mem)).1]
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) (R / 64) := mem_ball_self (by positivity)
  have hR64 : (0 : ℝ) < R / 64 := by positivity
  have hbd := fun v : ℂ =>
    finite_gauss_positive_height_tangent_bound hR64 hF0 hG_an hF_deriv e3 hpos v
  -- `fderiv ℝ φ 0` is bijective on `ℂ` because `fderiv ℝ F 0 = fderiv ℝ (euclideanGraph u) a ∘ fderiv ℝ φ 0` is injective.
  obtain ⟨_, _, himm⟩ := actual_finite_gauss_primitive_regular isOpen_ball hG_an hF_deriv
  have hF_inj : Injective (fderiv ℝ F 0) := (himm 0 h0_mem).1
  have hu_diff : DifferentiableAt ℝ u a := (smooth a (mem_ball_self hR)).differentiableAt (by simp)
  have hφ_diff : DifferentiableAt ℝ φ 0 := (hdata 0 h0_mem).2.2.1.differentiableAt (by simp)
  have hF_chain : fderiv ℝ F 0 = (fderiv ℝ (euclideanGraph u) a).comp (fderiv ℝ φ 0) := by
    have hgr_diff : DifferentiableAt ℝ (euclideanGraph u) a :=
      (euclideanGraph_contDiffAt (smooth a (mem_ball_self hR))).differentiableAt (by simp)
    have hgr_at : HasFDerivAt (euclideanGraph u) (fderiv ℝ (euclideanGraph u) a) (φ 0) := by
      rw [hφ0]; exact hgr_diff.hasFDerivAt
    exact ((hgr_at.comp 0 hφ_diff.hasFDerivAt).sub_const (euclideanGraph u a)).fderiv
  have hφ_inj : Injective (fderiv ℝ φ 0) := by
    intro v₁ v₂ hv
    apply hF_inj
    rw [hF_chain, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hv]
  have hφ_surj : Surjective (fderiv ℝ φ 0) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl
      (f := (fderiv ℝ φ 0).toLinearMap)).mp hφ_inj
  -- Test along `d = utsMgGrad u a`.
  let d : ℂ := utsMgGrad u a
  obtain ⟨v, hv⟩ := hφ_surj d
  have hFv : fderiv ℝ F 0 v = fderiv ℝ (euclideanGraph u) a d := by
    rw [hF_chain, ContinuousLinearMap.comp_apply, hv]
  have hbdv := hbd v
  rw [hFv] at hbdv
  have hdu_d : fderiv ℝ u a d = ‖d‖ ^ 2 := by
    have hsplit : d = d.re • (1 : ℂ) + d.im • I := by apply Complex.ext <;> simp
    have hmap : fderiv ℝ u a d = d.re * fderiv ℝ u a 1 + d.im * fderiv ℝ u a I := by
      conv_lhs => rw [hsplit]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [hmap, uts_mg_grad_norm_sq]
    change fderiv ℝ u a 1 * fderiv ℝ u a 1 + fderiv ℝ u a I * fderiv ℝ u a I =
      fderiv ℝ u a 1 ^ 2 + fderiv ℝ u a I ^ 2
    ring
  have hleft : |⟪e3, coordinateToEuclidean (fderiv ℝ (euclideanGraph u) a d)⟫| = ‖d‖ ^ 2 := by
    have h1 : ⟪e3, coordinateToEuclidean (fderiv ℝ (euclideanGraph u) a d)⟫ = fderiv ℝ u a d := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, euclideanGraph_fderiv hu_diff]
      simp [e3, dotProduct, Fin.sum_univ_three]
    rw [h1, hdu_d, abs_of_nonneg (sq_nonneg _)]
  have hnorm_sq : ‖coordinateToEuclidean (fderiv ℝ (euclideanGraph u) a d)‖ ^ 2 =
      ‖d‖ ^ 2 * (1 + ‖d‖ ^ 2) := by
    rw [EuclideanSpace.norm_sq_eq, euclideanGraph_fderiv hu_diff]
    simp only [Fin.sum_univ_three, coordinateToEuclidean_apply, Real.norm_eq_abs, sq_abs,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, hdu_d]
    have hd_sq : ‖d‖ ^ 2 = d.re ^ 2 + d.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    nlinarith only [hd_sq]
  rw [hleft] at hbdv
  set c : ℝ := 512 * h / R
  have hc_eq : 8 * h / (R / 64) = c := by dsimp only [c]; ring
  rw [hc_eq] at hbdv
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hc_le : c ≤ 1 / 4 := by
    have hhalf : c = (1 / 2 : ℝ) * (1024 * h / R) := by dsimp only [c]; ring
    linarith only [hhalf, hsmall]
  by_cases hd0 : ‖d‖ = 0
  · rw [hd0]; positivity
  · have hd_pos : 0 < ‖d‖ := lt_of_le_of_ne (norm_nonneg d) (Ne.symm hd0)
    have hsq_le : (‖d‖ ^ 2) ^ 2 ≤ c ^ 2 * (‖d‖ ^ 2 * (1 + ‖d‖ ^ 2)) := by
      have hsq1 : (‖d‖ ^ 2) ^ 2 ≤ (c * ‖coordinateToEuclidean (fderiv ℝ (euclideanGraph u) a d)‖) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) hbdv 2
      rw [mul_pow, hnorm_sq] at hsq1
      exact hsq1
    have hdiv : ‖d‖ ^ 2 ≤ c ^ 2 * (1 + ‖d‖ ^ 2) := by
      have hpos2 : 0 < ‖d‖ ^ 2 := sq_pos_of_pos hd_pos
      nlinarith only [hsq_le, hpos2]
    have hc2 : c ^ 2 ≤ 1 / 16 := by nlinarith only [hc_pos, hc_le]
    have hfinal : ‖d‖ ^ 2 ≤ (2 * c) ^ 2 := by nlinarith only [hdiv, hc2, hc_pos, sq_nonneg ‖d‖]
    have hle2c : ‖d‖ ≤ 2 * c := by nlinarith only [hfinal, hd_pos, hc_pos]
    have h2c : 2 * c = 1024 * h / R := by dsimp only [c]; ring
    linarith only [hle2c, h2c]

/-- Combined small-oscillation gradient AND curvature bound for a smooth minimal graph over
`ball a R`: if `|u z - u a| < h` on `ball a R` and `4096 * h / R ≤ 1 / 3`, then
`‖utsMgGrad u a‖ ≤ 1024 * h / R` and `chartCurvatureScale (euclideanGraph u) a ≤ 4194304 * h / R ^ 2`. -/
theorem cm1_minimal_graph_small_osc_grad_and_curv {u : ℂ → ℝ} {a : ℂ} {R h : ℝ}
    (hR : 0 < R) (hh : 0 < h) (hsmall : 4096 * h / R ≤ 1 / 3)
    (smooth : ∀ z ∈ ball a R, ContDiffAt ℝ ∞ u z)
    (minimal : ∀ z ∈ ball a R, MinimalGraphEquation u z)
    (hosc : ∀ z ∈ ball a R, |u z - u a| < h) :
    ‖utsMgGrad u a‖ ≤ 1024 * h / R ∧
    chartCurvatureScale (euclideanGraph u) a ≤ 4194304 * h / R ^ 2 := by
  have hgrad0 : ‖utsMgGrad u a‖ ≤ 1024 * h / R := by
    have hsm0 : 1024 * h / R ≤ 1 / 2 := by
      have hq : 1024 * h / R = (1 / 4 : ℝ) * (4096 * h / R) := by ring
      linarith only [hq, hsmall]
    exact cm1_minimal_graph_small_osc_grad hR hh hsm0 smooth minimal hosc
  have hgrad_half : ∀ z ∈ ball a (R / 2), ‖utsMgGrad u z‖ ≤ 4096 * h / R := by
    intro z hz
    have hsub : ball z (R / 2) ⊆ ball a R := fun w hw => by
      rw [mem_ball] at hw hz ⊢
      exact (dist_triangle w z a).trans_lt (by linarith only [hw, hz])
    have hosc_z : ∀ w ∈ ball z (R / 2), |u w - u z| < 2 * h := fun w hw => by
      have h1 := hosc w (hsub hw)
      have h2 := hosc z (ball_subset_ball (by linarith only [hR]) hz)
      have htri : |u w - u z| ≤ |u w - u a| + |u z - u a| := by
        rw [show u w - u z = (u w - u a) - (u z - u a) by ring]
        exact abs_sub _ _
      linarith only [htri, h1, h2]
    have hsm_z : 1024 * (2 * h) / (R / 2) ≤ 1 / 2 := by
      have heq : 1024 * (2 * h) / (R / 2) = 4096 * h / R := by ring
      rw [heq]; linarith only [hsmall]
    have hgz := cm1_minimal_graph_small_osc_grad (half_pos hR) (by linarith only [hh]) hsm_z
      (fun w hw => smooth w (hsub hw)) (fun w hw => minimal w (hsub hw)) hosc_z
    have heq : 1024 * (2 * h) / (R / 2) = 4096 * h / R := by ring
    rwa [heq] at hgz
  have hcurv := cm1_small_slope_curvature_bound (half_pos hR) hsmall
    (fun z hz => smooth z (ball_subset_ball (by linarith only [hR]) hz))
    (fun z hz => minimal z (ball_subset_ball (by linarith only [hR]) hz))
    hgrad_half
  have hcurv_eq : 512 * (4096 * h / R) / (R / 2) = 4194304 * h / R ^ 2 := by field_simp; ring
  rw [hcurv_eq] at hcurv
  exact ⟨hgrad0, hcurv⟩

/-! ### 2. Local MVT oscillation bound along a segment in `almostFlatLogRegion` -/

private lemma cm1_log_pair_osc_le {u : ℂ → ℝ} {r_in r_out α τ : ℝ} {N : ℕ}
    (hτ : 0 < τ)
    (hsmooth : ∀ w ∈ almostFlatLogRegion r_in r_out α N, ContDiffAt ℝ ∞ u w)
    (hgrad : ∀ w ∈ almostFlatLogRegion r_in r_out α N,
      fderiv ℝ u w 1 ^ 2 + fderiv ℝ u w I ^ 2 ≤ τ ^ 2 * Real.exp (2 * w.re))
    {w₁ w₂ : ℂ} (hw₁ : w₁ ∈ almostFlatLogRegion r_in r_out α N)
    (hw₂ : w₂ ∈ almostFlatLogRegion r_in r_out α N)
    {R_max : ℝ} (hR₁ : Real.exp w₁.re ≤ R_max) (hR₂ : Real.exp w₂.re ≤ R_max) :
    |u w₂ - u w₁| ≤ τ * R_max * (|w₂.re - w₁.re| + |w₂.im - w₁.im|) := by
  have hR_pos : 0 < R_max := lt_of_lt_of_le (Real.exp_pos _) hR₁
  let wm : ℂ := (w₂.re : ℂ) + (w₁.im : ℂ) * I
  have hrad : |u wm - u w₁| ≤ τ * R_max * |w₂.re - w₁.re| := by
    let a := min w₁.re w₂.re
    let b := max w₁.re w₂.re
    have hab : a ≤ b := le_trans (min_le_left _ _) (le_max_left _ _)
    let f : ℝ → ℝ := fun t => u ((t : ℂ) + (w₁.im : ℂ) * I)
    have hmem : ∀ t ∈ Icc a b, (t : ℂ) + (w₁.im : ℂ) * I ∈ almostFlatLogRegion r_in r_out α N := by
      intro t ⟨hta, htb⟩
      exact ⟨by simpa using lt_of_lt_of_le (lt_min hw₁.1 hw₂.1) hta,
        by simpa using lt_of_le_of_lt htb (max_lt hw₁.2.1 hw₂.2.1),
        by simpa using hw₁.2.2.1, by simpa using hw₁.2.2.2⟩
    have hf_d : ∀ t ∈ Icc a b, HasDerivAt f (fderiv ℝ u ((t : ℂ) + (w₁.im : ℂ) * I) 1) t := by
      intro t ht
      have hline : HasDerivAt (fun s : ℝ => (s : ℂ) + (w₁.im : ℂ) * I) (1 : ℂ) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).add_const ((w₁.im : ℂ) * I)
      exact ((hsmooth _ (hmem t ht)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hline
    have hbd : ∀ t ∈ Icc a b, |fderiv ℝ u ((t : ℂ) + (w₁.im : ℂ) * I) 1| ≤ τ * R_max := by
      intro t ht
      have hg := hgrad _ (hmem t ht)
      have hre : ((t : ℂ) + (w₁.im : ℂ) * I).re = t := by simp
      rw [hre, two_mul, Real.exp_add, ← sq] at hg
      have hsq : fderiv ℝ u ((t : ℂ) + (w₁.im : ℂ) * I) 1 ^ 2 ≤ (τ * Real.exp t) ^ 2 := by
        nlinarith only [hg, sq_nonneg (fderiv ℝ u ((t : ℂ) + (w₁.im : ℂ) * I) I)]
      have hexp_le : Real.exp t ≤ R_max := by
        have ht_max : t ≤ max w₁.re w₂.re := ht.2
        calc Real.exp t ≤ Real.exp (max w₁.re w₂.re) := Real.exp_le_exp.mpr ht_max
          _ = max (Real.exp w₁.re) (Real.exp w₂.re) := Real.exp_monotone.map_max
          _ ≤ R_max := max_le hR₁ hR₂
      exact (abs_le_of_sq_le_sq hsq (mul_nonneg hτ.le (Real.exp_pos _).le)).trans
        (mul_le_mul_of_nonneg_left hexp_le hτ.le)
    let g_hi : ℝ → ℝ := fun t => f t - τ * R_max * t
    let g_lo : ℝ → ℝ := fun t => f t + τ * R_max * t
    have hhi_d : ∀ t ∈ Icc a b,
        HasDerivAt g_hi (fderiv ℝ u ((t : ℂ) + (w₁.im : ℂ) * I) 1 - τ * R_max) t := fun t ht =>
      (hf_d t ht).sub (by simpa using (hasDerivAt_id t).const_mul (τ * R_max))
    have hlo_d : ∀ t ∈ Icc a b,
        HasDerivAt g_lo (fderiv ℝ u ((t : ℂ) + (w₁.im : ℂ) * I) 1 + τ * R_max) t := fun t ht =>
      (hf_d t ht).add (by simpa using (hasDerivAt_id t).const_mul (τ * R_max))
    have hhi : AntitoneOn g_hi (Icc a b) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
      · exact fun t ht => (hhi_d t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (hhi_d t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have hts := interior_subset ht
        rw [(hhi_d t hts).deriv]
        linarith only [(abs_le.mp (hbd t hts)).2]
    have hlo : MonotoneOn g_lo (Icc a b) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
      · exact fun t ht => (hlo_d t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (hlo_d t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have hts := interior_subset ht
        rw [(hlo_d t hts).deriv]
        linarith only [(abs_le.mp (hbd t hts)).1]
    have hgb := hhi (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
    have hga := hlo (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
    have hfb : |f b - f a| ≤ τ * R_max * (b - a) := by
      dsimp only [g_hi, g_lo] at hgb hga
      exact abs_le.mpr ⟨by linarith only [hga], by linarith only [hgb]⟩
    have hfw2 : f w₂.re = u wm := rfl
    have hfw1 : f w₁.re = u w₁ := by dsimp only [f]; congr 1; apply Complex.ext <;> simp
    rw [← hfw2, ← hfw1]
    rcases le_total w₁.re w₂.re with hle | hle
    · rw [show a = w₁.re from min_eq_left hle, show b = w₂.re from max_eq_right hle] at hfb
      rwa [abs_of_nonneg (sub_nonneg.mpr hle)]
    · rw [show a = w₂.re from min_eq_right hle, show b = w₁.re from max_eq_left hle] at hfb
      rw [abs_sub_comm (f w₂.re), abs_sub_comm w₂.re, abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hfb
  have hang : |u w₂ - u wm| ≤ τ * R_max * |w₂.im - w₁.im| := by
    let c := min w₁.im w₂.im
    let d := max w₁.im w₂.im
    have hcd : c ≤ d := le_trans (min_le_left _ _) (le_max_left _ _)
    let k : ℝ → ℝ := fun s => u ((w₂.re : ℂ) + (s : ℂ) * I)
    have hmem : ∀ s ∈ Icc c d, (w₂.re : ℂ) + (s : ℂ) * I ∈ almostFlatLogRegion r_in r_out α N := by
      intro s ⟨hsc, hsd⟩
      exact ⟨by simpa using hw₂.1, by simpa using hw₂.2.1,
        by simpa using lt_of_lt_of_le (lt_min hw₁.2.2.1 hw₂.2.2.1) hsc,
        by simpa using lt_of_le_of_lt hsd (max_lt hw₁.2.2.2 hw₂.2.2.2)⟩
    have hk_d : ∀ s ∈ Icc c d, HasDerivAt k (fderiv ℝ u ((w₂.re : ℂ) + (s : ℂ) * I) I) s := by
      intro s hs
      have hline : HasDerivAt (fun t : ℝ => (w₂.re : ℂ) + (t : ℂ) * I) I s := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const I).const_add (w₂.re : ℂ)
      exact ((hsmooth _ (hmem s hs)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hline
    have hbd : ∀ s ∈ Icc c d, |fderiv ℝ u ((w₂.re : ℂ) + (s : ℂ) * I) I| ≤ τ * R_max := by
      intro s hs
      have hg := hgrad _ (hmem s hs)
      have hre : ((w₂.re : ℂ) + (s : ℂ) * I).re = w₂.re := by simp
      rw [hre, two_mul, Real.exp_add, ← sq] at hg
      have hsq : fderiv ℝ u ((w₂.re : ℂ) + (s : ℂ) * I) I ^ 2 ≤ (τ * Real.exp w₂.re) ^ 2 := by
        nlinarith only [hg, sq_nonneg (fderiv ℝ u ((w₂.re : ℂ) + (s : ℂ) * I) 1)]
      exact (abs_le_of_sq_le_sq hsq (mul_nonneg hτ.le (Real.exp_pos _).le)).trans
        (mul_le_mul_of_nonneg_left hR₂ hτ.le)
    let q_hi : ℝ → ℝ := fun s => k s - τ * R_max * s
    let q_lo : ℝ → ℝ := fun s => k s + τ * R_max * s
    have hhi_d : ∀ s ∈ Icc c d,
        HasDerivAt q_hi (fderiv ℝ u ((w₂.re : ℂ) + (s : ℂ) * I) I - τ * R_max) s := fun s hs =>
      (hk_d s hs).sub (by simpa using (hasDerivAt_id s).const_mul (τ * R_max))
    have hlo_d : ∀ s ∈ Icc c d,
        HasDerivAt q_lo (fderiv ℝ u ((w₂.re : ℂ) + (s : ℂ) * I) I + τ * R_max) s := fun s hs =>
      (hk_d s hs).add (by simpa using (hasDerivAt_id s).const_mul (τ * R_max))
    have hhi : AntitoneOn q_hi (Icc c d) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc c d)
      · exact fun s hs => (hhi_d s hs).continuousAt.continuousWithinAt
      · exact fun s hs => (hhi_d s (interior_subset hs)).differentiableAt.differentiableWithinAt
      · intro s hs
        have hss := interior_subset hs
        rw [(hhi_d s hss).deriv]
        linarith only [(abs_le.mp (hbd s hss)).2]
    have hlo : MonotoneOn q_lo (Icc c d) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc c d)
      · exact fun s hs => (hlo_d s hs).continuousAt.continuousWithinAt
      · exact fun s hs => (hlo_d s (interior_subset hs)).differentiableAt.differentiableWithinAt
      · intro s hs
        have hss := interior_subset hs
        rw [(hlo_d s hss).deriv]
        linarith only [(abs_le.mp (hbd s hss)).1]
    have hqd := hhi (left_mem_Icc.mpr hcd) (right_mem_Icc.mpr hcd) hcd
    have hqc := hlo (left_mem_Icc.mpr hcd) (right_mem_Icc.mpr hcd) hcd
    have hkd : |k d - k c| ≤ τ * R_max * (d - c) := by
      dsimp only [q_hi, q_lo] at hqd hqc
      exact abs_le.mpr ⟨by linarith only [hqc], by linarith only [hqd]⟩
    have hkw2 : k w₂.im = u w₂ := by dsimp only [k]; congr 1; apply Complex.ext <;> simp
    have hkw1 : k w₁.im = u wm := rfl
    rw [← hkw2, ← hkw1]
    rcases le_total w₁.im w₂.im with hle | hle
    · rw [show c = w₁.im from min_eq_left hle, show d = w₂.im from max_eq_right hle] at hkd
      rwa [abs_of_nonneg (sub_nonneg.mpr hle)]
    · rw [show c = w₂.im from min_eq_right hle, show d = w₁.im from max_eq_left hle] at hkd
      rw [abs_sub_comm (k w₂.im), abs_sub_comm w₂.im, abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hkd
  have htri : |u w₂ - u w₁| ≤ |u w₂ - u wm| + |u wm - u w₁| := by
    rw [show u w₂ - u w₁ = (u w₂ - u wm) + (u wm - u w₁) by ring]
    exact abs_add_le _ _
  linarith only [htri, hrad, hang]

/-! ### 3. Local smooth horizontal section & curvature transport at a non-vertical point -/

private lemma cm1_nonvertical_local_log_section
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    {U : Set M} (hUopen : IsOpen U)
    {u_Γ : ℂ → ℝ} {r_in r_out α_Γ : ℝ} {N : ℕ}
    (huΓ_cont : ContinuousOn u_Γ (almostFlatLogRegion r_in r_out α_Γ (N + 2)))
    {q : M} {w : ℂ} (hqU : q ∈ U) (hw : w ∈ almostFlatLogRegion r_in r_out α_Γ (N + 1))
    (hproj : spatialGraphProjection 0 1 (Y q) = Complex.exp w)
    (hlo : u_Γ (w + logarithmicGraphStep) < Y q 2) (hhi : Y q 2 < u_Γ w)
    (hnonvert : Injective
      (fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y) ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q))) :
    ∃ δ : ℝ, 0 < δ ∧
      ∃ σ : ℂ → M,
        σ w = q ∧
        ContinuousOn σ (ball w δ) ∧
        ContDiffAt ℝ ∞ (fun z => Y (σ z) 2) w ∧
        (∀ z ∈ ball w δ,
          z ∈ almostFlatLogRegion r_in r_out α_Γ (N + 1) ∧
          σ z ∈ U ∧
          spatialGraphProjection 0 1 (Y (σ z)) = Complex.exp z ∧
          u_Γ (z + logarithmicGraphStep) < Y (σ z) 2 ∧
          Y (σ z) 2 < u_Γ z) ∧
        (∃ O ∈ 𝓝 q, ∀ m ∈ O, ∀ z ∈ ball w δ,
          spatialGraphProjection 0 1 (Y m) = Complex.exp z → m = σ z) := by
  let c := chartAt ℂ q
  let z₀ := c q
  have hqc : q ∈ c.source := mem_chart_source ℂ q
  have hz₀ : z₀ ∈ c.target := c.map_source hqc
  let P : ℂ → ℂ := (spatialGraphProjection 0 1 ∘ Y) ∘ c.symm
  have hP_sm : ContDiffAt ℝ ∞ P z₀ :=
    (spatialGraphProjection 0 1).contDiff.contDiffAt.comp z₀ (regular q z₀ hz₀).1
  have hP_bij : Bijective (fderiv ℝ P z₀) :=
    ⟨hnonvert, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl
      (f := (fderiv ℝ P z₀).toLinearMap)).mp hnonvert⟩
  let A : ℂ ≃L[ℝ] ℂ :=
    (LinearEquiv.ofBijective (fderiv ℝ P z₀).toLinearMap hP_bij).toContinuousLinearEquiv
  have hP_strict : HasStrictFDerivAt P A.toContinuousLinearMap z₀ :=
    hP_sm.hasStrictFDerivAt (by simp)
  let e := hP_strict.toOpenPartialHomeomorph P
  have hz₀_e : z₀ ∈ e.source := hP_strict.mem_toOpenPartialHomeomorph_source
  have hez₀ : e z₀ = Complex.exp w := by
    change spatialGraphProjection 0 1 (Y (c.symm z₀)) = Complex.exp w
    rw [c.left_inv hqc]; exact hproj
  let V_src : Set ℂ := e.source ∩ (c.target ∩ c.symm ⁻¹' U)
  have hV_open : IsOpen V_src :=
    e.open_source.inter (c.continuousOn_symm.isOpen_inter_preimage c.open_target hUopen)
  have hz₀_V : z₀ ∈ V_src := ⟨hz₀_e, hz₀, by simpa [z₀, c.left_inv hqc] using hqU⟩
  let W_dom : Set ℂ := e.target ∩ e.symm ⁻¹' V_src
  have hW_open : IsOpen W_dom := e.continuousOn_symm.isOpen_inter_preimage e.open_target hV_open
  have hexpw_W : Complex.exp w ∈ W_dom := by
    refine ⟨hez₀ ▸ e.map_source hz₀_e, ?_⟩
    change e.symm (Complex.exp w) ∈ V_src
    rw [← hez₀, e.left_inv hz₀_e]; exact hz₀_V
  let σ : ℂ → M := fun z => c.symm (e.symm (Complex.exp z))
  have hσw : σ w = q := by
    dsimp only [σ]; rw [← hez₀, e.left_inv hz₀_e, c.left_inv hqc]
  have hS_open : IsOpen (almostFlatLogRegion r_in r_out α_Γ (N + 1)) := by
    have h1 : IsOpen {z : ℂ | Real.log r_in < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have h2 : IsOpen {z : ℂ | z.re < Real.log r_out} := isOpen_lt Complex.continuous_re continuous_const
    have h3 : IsOpen {z : ℂ | α_Γ < z.im} := isOpen_lt continuous_const Complex.continuous_im
    have h4 : IsOpen {z : ℂ | z.im < α_Γ + 2 * Real.pi * ((N + 1 : ℕ) : ℝ)} :=
      isOpen_lt Complex.continuous_im continuous_const
    exact h1.inter (h2.inter (h3.inter h4))
  have hS2_open : IsOpen (almostFlatLogRegion r_in r_out α_Γ (N + 2)) := by
    have h1 : IsOpen {z : ℂ | Real.log r_in < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have h2 : IsOpen {z : ℂ | z.re < Real.log r_out} := isOpen_lt Complex.continuous_re continuous_const
    have h3 : IsOpen {z : ℂ | α_Γ < z.im} := isOpen_lt continuous_const Complex.continuous_im
    have h4 : IsOpen {z : ℂ | z.im < α_Γ + 2 * Real.pi * ((N + 2 : ℕ) : ℝ)} :=
      isOpen_lt Complex.continuous_im continuous_const
    exact h1.inter (h2.inter (h3.inter h4))
  have hw_sub : w ∈ almostFlatLogRegion r_in r_out α_Γ (N + 2) :=
    ⟨hw.1, hw.2.1, hw.2.2.1, by
      have h1 := hw.2.2.2
      have hcast : ((N + 2 : ℕ) : ℝ) = ((N + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast]; nlinarith only [h1, Real.pi_pos]⟩
  have hw_step : w + logarithmicGraphStep ∈ almostFlatLogRegion r_in r_out α_Γ (N + 2) := by
    have hre : (w + logarithmicGraphStep).re = w.re := by simp [logarithmicGraphStep]
    have him : (w + logarithmicGraphStep).im = w.im + 2 * Real.pi := by simp [logarithmicGraphStep]
    have hcast : ((N + 2 : ℕ) : ℝ) = ((N + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    exact ⟨by rw [hre]; exact hw.1, by rw [hre]; exact hw.2.1,
      by rw [him]; linarith only [hw.2.2.1, Real.pi_pos],
      by rw [him, hcast]; linarith only [hw.2.2.2]⟩
  have hσ_contAt : ContinuousAt σ w := by
    have h1 : ContinuousAt (fun z => e.symm (Complex.exp z)) w :=
      ContinuousAt.comp (g := e.symm) (f := Complex.exp)
        (e.symm.continuousAt (hez₀ ▸ e.map_source hz₀_e)) Complex.continuous_exp.continuousAt
    have h2 : e.symm (Complex.exp w) ∈ c.target := by rw [← hez₀, e.left_inv hz₀_e]; exact hz₀
    exact ContinuousAt.comp (g := c.symm) (f := fun z => e.symm (Complex.exp z))
      (c.continuousAt_symm h2) h1
  have hYσ_contAt : ContinuousAt (fun z => Y (σ z) 2) w := by
    have hY_at : ContinuousAt (Y ∘ c.symm) z₀ := (regular q z₀ hz₀).1.continuousAt
    have h1 : ContinuousAt (fun z => (Y ∘ c.symm) (e.symm (Complex.exp z))) w :=
      ContinuousAt.comp (g := Y ∘ c.symm) (f := fun z => e.symm (Complex.exp z))
        (by rw [← hez₀, e.left_inv hz₀_e]; exact hY_at)
        (ContinuousAt.comp (g := e.symm) (f := Complex.exp)
          (e.symm.continuousAt (hez₀ ▸ e.map_source hz₀_e)) Complex.continuous_exp.continuousAt)
    exact (continuous_apply 2).continuousAt.comp h1
  have huΓ_at : ContinuousAt u_Γ w := huΓ_cont.continuousAt (hS2_open.mem_nhds hw_sub)
  have huΓ_step_at : ContinuousAt (fun z => u_Γ (z + logarithmicGraphStep)) w :=
    ContinuousAt.comp (g := u_Γ) (f := fun z => z + logarithmicGraphStep)
      (huΓ_cont.continuousAt (hS2_open.mem_nhds hw_step))
      (continuousAt_id.add continuousAt_const)
  have hnear : ∀ᶠ z in 𝓝 w,
      z ∈ almostFlatLogRegion r_in r_out α_Γ (N + 1) ∧
      Complex.exp z ∈ W_dom ∧
      u_Γ (z + logarithmicGraphStep) < Y (σ z) 2 ∧
      Y (σ z) 2 < u_Γ z := by
    filter_upwards [hS_open.mem_nhds hw,
      Complex.continuous_exp.continuousAt.preimage_mem_nhds (hW_open.mem_nhds hexpw_W),
      (huΓ_step_at.eventually_lt hYσ_contAt (by rwa [hσw])),
      (hYσ_contAt.eventually_lt huΓ_at (by rwa [hσw]))] with z hz hW h1 h2
    exact ⟨hz, hW, h1, h2⟩
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hnear
  -- Smoothness of `z ↦ Y (σ z) 2` at `w` via IFT on `e.symm`.
  have he_symm_sm : ContDiffAt ℝ ∞ e.symm (Complex.exp w) := by
    have hsm' : ContDiffAt ℝ ∞ e.symm (e z₀) := hP_sm.to_localInverse hP_strict.hasFDerivAt (by simp)
    simpa only [hez₀] using hsm'
  have hYσ_sm : ContDiffAt ℝ ∞ (fun z => Y (σ z) 2) w := by
    have hexp_sm : ContDiffAt ℝ ∞ Complex.exp w :=
      (Complex.contDiff_exp (𝕜 := ℂ)).contDiffAt.restrict_scalars ℝ
    have hes_exp : ContDiffAt ℝ ∞ (fun z => e.symm (Complex.exp z)) w := he_symm_sm.comp w hexp_sm
    have hYc_sm : ContDiffAt ℝ ∞ (Y ∘ c.symm) (e.symm (Complex.exp w)) := by
      rw [← hez₀, e.left_inv hz₀_e]; exact (regular q z₀ hz₀).1
    have hcomp : ContDiffAt ℝ ∞ (fun z => (Y ∘ c.symm) (e.symm (Complex.exp z))) w :=
      ContDiffAt.comp (g := Y ∘ c.symm) (f := fun z => e.symm (Complex.exp z)) w hYc_sm hes_exp
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).contDiff.contDiffAt.comp w hcomp
  refine ⟨δ, hδ_pos, σ, hσw, ?_, hYσ_sm, ?_, ?_⟩
  · intro z hz
    have hW := (hδ_sub hz).2.1
    have h1 : ContinuousAt (fun x => e.symm (Complex.exp x)) z :=
      ContinuousAt.comp (g := e.symm) (f := Complex.exp)
        (e.symm.continuousAt hW.1) Complex.continuous_exp.continuousAt
    exact (ContinuousAt.comp (g := c.symm) (f := fun x => e.symm (Complex.exp x))
      (c.continuousAt_symm hW.2.2.1) h1).continuousWithinAt
  · intro z hz
    obtain ⟨hzS, hW, h1, h2⟩ := hδ_sub hz
    refine ⟨hzS, hW.2.2.2, ?_, h1, h2⟩
    change P (e.symm (Complex.exp z)) = Complex.exp z
    exact e.right_inv hW.1
  · let O : Set M := c.source ∩ c ⁻¹' e.source
    have hO_open : IsOpen O := c.continuousOn.isOpen_inter_preimage c.open_source e.open_source
    have hO_nhd : O ∈ 𝓝 q := hO_open.mem_nhds ⟨hqc, hz₀_e⟩
    refine ⟨O, hO_nhd, fun m hm z hz hpm => ?_⟩
    have hW := (hδ_sub hz).2.1
    have he_eq : e (c m) = e (e.symm (Complex.exp z)) := by
      rw [e.right_inv hW.1]
      change spatialGraphProjection 0 1 (Y (c.symm (c m))) = Complex.exp z
      rw [c.left_inv hm.1]; exact hpm
    have hcm : c m = e.symm (Complex.exp z) := e.injOn hm.2 (e.map_target hW.1) he_eq
    calc m = c.symm (c m) := (c.left_inv hm.1).symm
      _ = σ z := congrArg c.symm hcm

/-! ### 4. Global band lift to an injective smooth `AlmostFlatMultigraph` -/

/-- **CM I Theorem 0.3 Band-Lift Engine**:
given a barrier multigraph `u_Γ` on `almostFlatLogRegion r_in r_out α_Γ (N + 2)` (`4 * r_in < r_out`,
`1 ≤ N`, gradient `≤ τ₁`, `|u_Γ| ≤ M_Γ` with `r_out + M_Γ < R_fr`) strictly avoided by `U`,
pointwise non-verticality of `U` inside the band `u_Γ(w + 2πi) < Y q 2 < u_Γ w`, and a seed
`(q_seed, w_seed) ∈ U × S_band`, produces a smooth injective `AlmostFlatMultigraph` `(Ψ_ext, u_ext)`
in `U` over `(2 * r_in, r_out / 2) × (α_Γ + π / 2, α_Γ + π / 2 + 2π N)` with gradient and `√2 κ r`
at most `ε` (whenever `2 ^ 30 * τ₁ ≤ min ε (1 / 3)`), agreeing with any initial multigraph `(Ψ_g, u_g)`
trapped in the band on the overlap! -/
theorem cm1_band_lift_almostFlatMultigraph
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ}
    (embedded : IsClosedEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {U : Set M} (hUopen : IsOpen U) (hUcomp : IsCompact (closure U))
    {R_fr : ℝ} (hU_fr : ∀ q ∈ frontier U, R_fr ≤ ‖coordinateToEuclidean (Y q)‖)
    {u_Γ : ℂ → ℝ} {r_in r_out α_Γ τ₁ M_Γ ε : ℝ} {N : ℕ}
    (hr_in : 0 < r_in) (h4r : 4 * r_in < r_out)
    (hτ₁ : 0 < τ₁) (hτ₁_small : (2 ^ 30 : ℝ) * τ₁ ≤ min ε (1 / 3))
    (huΓ_sm : ∀ w ∈ almostFlatLogRegion r_in r_out α_Γ (N + 2), ContDiffAt ℝ ∞ u_Γ w)
    (huΓ_grad : ∀ w ∈ almostFlatLogRegion r_in r_out α_Γ (N + 2),
      fderiv ℝ u_Γ w 1 ^ 2 + fderiv ℝ u_Γ w I ^ 2 ≤ τ₁ ^ 2 * Real.exp (2 * w.re))
    (huΓ_ht : ∀ w ∈ almostFlatLogRegion r_in r_out α_Γ (N + 2), |u_Γ w| ≤ M_Γ)
    (hR_fr : r_out + M_Γ < R_fr)
    (hU_avoids : ∀ q ∈ U, ∀ w ∈ almostFlatLogRegion r_in r_out α_Γ (N + 2),
      Y q ≠ logarithmicGraph u_Γ w)
    (hNonVert : ∀ q ∈ U, ∀ w ∈ almostFlatLogRegion r_in r_out α_Γ (N + 1),
      spatialGraphProjection 0 1 (Y q) = Complex.exp w →
      u_Γ (w + logarithmicGraphStep) < Y q 2 → Y q 2 < u_Γ w →
      Injective (fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y) ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)))
    {q_seed : M} {w_seed : ℂ}
    (hq_seed : q_seed ∈ U) (hw_seed : w_seed ∈ almostFlatLogRegion r_in r_out α_Γ (N + 1))
    (hseed_proj : spatialGraphProjection 0 1 (Y q_seed) = Complex.exp w_seed)
    (hseed_lo : u_Γ (w_seed + logarithmicGraphStep) < Y q_seed 2)
    (hseed_hi : Y q_seed 2 < u_Γ w_seed) :
    ∃ (Ψ_ext : ℂ → M) (u_ext : ℂ → ℝ),
      AlmostFlatMultigraph Y (surfaceCurvatureScale Y)
        (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_ext u_ext
        (2 * r_in) (r_out / 2) (α_Γ + Real.pi / 2) N ε ∧
      (∀ w ∈ almostFlatLogRegion (2 * r_in) (r_out / 2) (α_Γ + Real.pi / 2) N, Ψ_ext w ∈ U) ∧
      InjOn Ψ_ext (almostFlatLogRegion (2 * r_in) (r_out / 2) (α_Γ + Real.pi / 2) N) ∧
      (∀ w ∈ almostFlatLogRegion (2 * r_in) (r_out / 2) (α_Γ + Real.pi / 2) N,
        u_Γ (w + logarithmicGraphStep) < u_ext w ∧ u_ext w < u_Γ w) ∧
      (∀ (r_ov : ℝ) (Ψ_g : ℂ → M) (u_g : ℂ → ℝ),
        2 * r_in < r_ov → r_ov ≤ r_out / 2 →
        w_seed ∈ almostFlatLogRegion (2 * r_in) r_ov (α_Γ + Real.pi / 2) N →
        Ψ_g w_seed = q_seed →
        ContinuousOn Ψ_g (almostFlatLogRegion (2 * r_in) r_ov (α_Γ + Real.pi / 2) N) →
        (∀ w ∈ almostFlatLogRegion (2 * r_in) r_ov (α_Γ + Real.pi / 2) N,
          Ψ_g w ∈ U ∧ Y (Ψ_g w) = logarithmicGraph u_g w ∧
          u_Γ (w + logarithmicGraphStep) < u_g w ∧ u_g w < u_Γ w) →
        ∀ w ∈ almostFlatLogRegion (2 * r_in) r_ov (α_Γ + Real.pi / 2) N,
          Ψ_ext w = Ψ_g w ∧ u_ext w = u_g w) := by
  classical
  have hpi : 0 < Real.pi := Real.pi_pos
  have hr_out : 0 < r_out := by linarith only [hr_in, h4r]
  let S_band : Set ℂ := almostFlatLogRegion r_in r_out α_Γ (N + 1)
  let S_full : Set ℂ := almostFlatLogRegion r_in r_out α_Γ (N + 2)
  have hS_sub : S_band ⊆ S_full := fun w hw =>
    ⟨hw.1, hw.2.1, hw.2.2.1, by
      have hcast : ((N + 2 : ℕ) : ℝ) = ((N + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast]; nlinarith only [hw.2.2.2, hpi]⟩
  have hS_step : ∀ w ∈ S_band, w + logarithmicGraphStep ∈ S_full := fun w hw => by
    have hre : (w + logarithmicGraphStep).re = w.re := by simp [logarithmicGraphStep]
    have him : (w + logarithmicGraphStep).im = w.im + 2 * Real.pi := by simp [logarithmicGraphStep]
    have hcast : ((N + 2 : ℕ) : ℝ) = ((N + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    exact ⟨by rw [hre]; exact hw.1, by rw [hre]; exact hw.2.1,
      by rw [him]; linarith only [hw.2.2.1, hpi], by rw [him, hcast]; linarith only [hw.2.2.2]⟩
  have huΓ_cont : ContinuousOn u_Γ S_full := fun w hw => (huΓ_sm w hw).continuousAt.continuousWithinAt
  -- Covering space subtype `E_sub` over `S_band`.
  let E_sub := {p : M × ℂ // p.1 ∈ U ∧ p.2 ∈ S_band ∧
    spatialGraphProjection 0 1 (Y p.1) = Complex.exp p.2 ∧
    u_Γ (p.2 + logarithmicGraphStep) < Y p.1 2 ∧ Y p.1 2 < u_Γ p.2}
  let proj : E_sub → ℂ := fun p => p.1.2
  have hproj_cont : Continuous proj := continuous_snd.comp continuous_subtype_val
  let x_seed : E_sub := ⟨(q_seed, w_seed), hq_seed, hw_seed, hseed_proj, hseed_lo, hseed_hi⟩
  -- Every point of `E_sub` has a local section & local injectivity of `proj`.
  have hloc_sec : ∀ x : E_sub,
      ∃ δ : ℝ, 0 < δ ∧
        ∃ σ : ℂ → E_sub,
          σ (proj x) = x ∧
          ContinuousOn σ (ball (proj x) δ) ∧
          ContDiffAt ℝ ∞ (fun z => Y (σ z).1.1 2) (proj x) ∧
          (∀ z ∈ ball (proj x) δ, proj (σ z) = z ∧ LocallyInjectiveAt proj (σ z)) ∧
          (∃ O_E ∈ 𝓝 x, ∀ y ∈ O_E, ∀ z ∈ ball (proj x) δ, proj y = z → y = σ z) := by
    intro x
    obtain ⟨δ, hδ_pos, σM, hσM0, hσM_cont, hσM_sm, hσM_mem, O, hO_nhd, hO_uniq⟩ :=
      cm1_nonvertical_local_log_section regular hUopen huΓ_cont x.2.1 x.2.2.1 x.2.2.2.1
        x.2.2.2.2.1 x.2.2.2.2.2
        (hNonVert x.1.1 x.2.1 x.1.2 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
    let σ : ℂ → E_sub := fun z =>
      if hz : z ∈ ball (proj x) δ then
        ⟨(σM z, z), (hσM_mem z hz).2.1, (hσM_mem z hz).1, (hσM_mem z hz).2.2.1,
          (hσM_mem z hz).2.2.2.1, (hσM_mem z hz).2.2.2.2⟩
      else x
    have hσ_val : ∀ z ∈ ball (proj x) δ, (σ z).1 = (σM z, z) := fun z hz => by
      dsimp only [σ]; split_ifs; rfl
    have hσ_x : σ (proj x) = x := by
      apply Subtype.ext; rw [hσ_val _ (mem_ball_self hδ_pos), hσM0]
    have hσ_cont : ContinuousOn σ (ball (proj x) δ) := by
      have h1 : ContinuousOn (fun z => (σ z).1) (ball (proj x) δ) :=
        (hσM_cont.prodMk continuousOn_id).congr (fun z hz => hσ_val z hz)
      exact continuousOn_iff_continuous_domRestrict.mpr
        (Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp h1) _)
    have hσ_sm : ContDiffAt ℝ ∞ (fun z => Y (σ z).1.1 2) (proj x) := by
      refine hσM_sm.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ_pos)] with z hz
      rw [hσ_val z hz]
    have hσ_locInj : ∀ z ∈ ball (proj x) δ, LocallyInjectiveAt proj (σ z) := by
      intro z hz
      -- Use `cm1_nonvertical_local_log_section` at `σ z` to get a neighborhood where `proj` is injective!
      have hsz := hσM_mem z hz
      obtain ⟨δz, hδz_pos, σz, _, _, _, _, Oz, hOz_nhd, hOz_uniq⟩ :=
        cm1_nonvertical_local_log_section regular hUopen huΓ_cont hsz.2.1 hsz.1 hsz.2.2.1
          hsz.2.2.2.1 hsz.2.2.2.2
          (hNonVert (σM z) hsz.2.1 z hsz.1 hsz.2.2.1 hsz.2.2.2.1 hsz.2.2.2.2)
      let Nz : Set E_sub := {y : E_sub | y.1.1 ∈ Oz ∧ y.1.2 ∈ ball z δz}
      have hNz_nhd : Nz ∈ 𝓝 (σ z) := by
        have h1 : {y : E_sub | y.1.1 ∈ Oz} ∈ 𝓝 (σ z) :=
          (continuous_fst.comp continuous_subtype_val).continuousAt.preimage_mem_nhds
            (by change Oz ∈ 𝓝 (σ z).1.1; rw [hσ_val z hz]; exact hOz_nhd)
        have h2 : {y : E_sub | y.1.2 ∈ ball z δz} ∈ 𝓝 (σ z) :=
          hproj_cont.continuousAt.preimage_mem_nhds
            (isOpen_ball.mem_nhds (by rw [show proj (σ z) = z from by dsimp only [proj]; rw [hσ_val z hz]]; exact mem_ball_self hδz_pos))
        exact Filter.inter_mem h1 h2
      refine ⟨Nz, hNz_nhd, fun y₁ hy₁ y₂ hy₂ heq => ?_⟩
      apply Subtype.ext; apply Prod.ext
      · have h1 := hOz_uniq y₁.1.1 hy₁.1 y₁.1.2 hy₁.2 y₁.2.2.2.1
        have h2 := hOz_uniq y₂.1.1 hy₂.1 y₂.1.2 hy₂.2 y₂.2.2.2.1
        rw [h1, h2]; exact congrArg σz heq
      · exact heq
    let O_E : Set E_sub := {y : E_sub | y.1.1 ∈ O ∧ y.1.2 ∈ ball (proj x) δ}
    have hOE_nhd : O_E ∈ 𝓝 x :=
      Filter.inter_mem ((continuous_fst.comp continuous_subtype_val).continuousAt.preimage_mem_nhds hO_nhd)
        (hproj_cont.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self hδ_pos)))
    refine ⟨δ, hδ_pos, σ, hσ_x, hσ_cont, hσ_sm,
      fun z hz => ⟨by dsimp only [proj]; rw [hσ_val z hz], hσ_locInj z hz⟩,
      O_E, hOE_nhd, fun y hy z hz hpy => ?_⟩
    apply Subtype.ext; rw [hσ_val z hz]; apply Prod.ext
    · exact hO_uniq y.1.1 hy.1 z hz (hpy ▸ y.2.2.2.1)
    · exact hpy
  -- Properness: `proj ⁻¹' K` is compact for every compact `K ⊆ S_band`.
  have hproper : ∀ K : Set ℂ, IsCompact K → K ⊆ S_band → IsCompact (proj ⁻¹' K) := by
    intro K hKc hKS
    let A : Set (M × ℂ) := {p | p ∈ closure U ×ˢ K ∧
      spatialGraphProjection 0 1 (Y p.1) = Complex.exp p.2 ∧
      u_Γ (p.2 + logarithmicGraphStep) ≤ Y p.1 2 ∧ Y p.1 2 ≤ u_Γ p.2}
    have hA_sub : ∀ p ∈ A, p.1 ∈ U ∧ p.2 ∈ S_band ∧
        spatialGraphProjection 0 1 (Y p.1) = Complex.exp p.2 ∧
        u_Γ (p.2 + logarithmicGraphStep) < Y p.1 2 ∧ Y p.1 2 < u_Γ p.2 := by
      intro p ⟨⟨hpUcl, hpK⟩, hpr, hlo, hhi⟩
      have hpS : p.2 ∈ S_band := hKS hpK
      have hpU : p.1 ∈ U := by
        by_contra hnot
        have hfr : p.1 ∈ frontier U := ⟨hpUcl, by rw [hUopen.interior_eq]; exact hnot⟩
        have hge : R_fr ≤ ‖coordinateToEuclidean (Y p.1)‖ := hU_fr p.1 hfr
        have hxy : (Y p.1 0) ^ 2 + (Y p.1 1) ^ 2 = Real.exp p.2.re ^ 2 := by
          have h0 : Y p.1 0 = (Complex.exp p.2).re := by
            simpa [spatialGraphProjection, Complex.equivRealProdCLM_symm_apply] using congrArg Complex.re hpr
          have h1 : Y p.1 1 = (Complex.exp p.2).im := by
            simpa [spatialGraphProjection, Complex.equivRealProdCLM_symm_apply] using congrArg Complex.im hpr
          rw [h0, h1, Complex.exp_re, Complex.exp_im]
          linear_combination Real.exp p.2.re ^ 2 * Real.cos_sq_add_sin_sq p.2.im
        have hexp_lt : Real.exp p.2.re < r_out := by
          calc Real.exp p.2.re < Real.exp (Real.log r_out) := Real.exp_lt_exp.mpr hpS.2.1
            _ = r_out := Real.exp_log hr_out
        have hht_le : |Y p.1 2| ≤ M_Γ := by
          have h1 := abs_le.mp (huΓ_ht _ (hS_sub hpS))
          have h2 := abs_le.mp (huΓ_ht _ (hS_step _ hpS))
          exact abs_le.mpr ⟨by linarith only [hlo, h2.1], by linarith only [hhi, h1.2]⟩
        have hM_nn : 0 ≤ M_Γ := (abs_nonneg _).trans (huΓ_ht _ (hS_sub hpS))
        have hnorm_sq : ‖coordinateToEuclidean (Y p.1)‖ ^ 2 < (r_out + M_Γ) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp only [Fin.sum_univ_three, coordinateToEuclidean_apply, Real.norm_eq_abs, sq_abs]
          have h2sq : Y p.1 2 ^ 2 ≤ M_Γ ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hht_le 2
          nlinarith only [hxy, hexp_lt, h2sq, Real.exp_pos p.2.re, hM_nn]
        have hnorm_lt : ‖coordinateToEuclidean (Y p.1)‖ < r_out + M_Γ := by
          nlinarith only [hnorm_sq, norm_nonneg (coordinateToEuclidean (Y p.1)), hr_out, hM_nn]
        linarith only [hge, hnorm_lt, hR_fr]
      have hlo_lt : u_Γ (p.2 + logarithmicGraphStep) < Y p.1 2 := by
        refine lt_of_le_of_ne hlo fun heq => hU_avoids p.1 hpU _ (hS_step _ hpS) ?_
        have hper := logarithmicGraph_horizontal_period p.2
        ext j; fin_cases j
        · change Y p.1 0 = (Complex.exp (p.2 + logarithmicGraphStep)).re
          rw [hper]
          simpa [spatialGraphProjection, Complex.equivRealProdCLM_symm_apply] using congrArg Complex.re hpr
        · change Y p.1 1 = (Complex.exp (p.2 + logarithmicGraphStep)).im
          rw [hper]
          simpa [spatialGraphProjection, Complex.equivRealProdCLM_symm_apply] using congrArg Complex.im hpr
        · exact heq.symm
      have hhi_lt : Y p.1 2 < u_Γ p.2 := by
        refine lt_of_le_of_ne hhi fun heq => hU_avoids p.1 hpU _ (hS_sub hpS) ?_
        ext j; fin_cases j
        · change Y p.1 0 = (Complex.exp p.2).re
          simpa [spatialGraphProjection, Complex.equivRealProdCLM_symm_apply] using congrArg Complex.re hpr
        · change Y p.1 1 = (Complex.exp p.2).im
          simpa [spatialGraphProjection, Complex.equivRealProdCLM_symm_apply] using congrArg Complex.im hpr
        · exact heq
      exact ⟨hpU, hpS, hpr, hlo_lt, hhi_lt⟩
    -- `A` is closed inside the compact set `closure U ×ˢ K`, hence compact!
    have hA_comp : IsCompact A := by
      have hprod_c : IsCompact (closure U ×ˢ K) := hUcomp.prod hKc
      have hA_eq : A = (closure U ×ˢ K) ∩
          {p : M × ℂ | spatialGraphProjection 0 1 (Y p.1) = Complex.exp p.2} ∩
          {p : M × ℂ | p.2 ∈ K → u_Γ (p.2 + logarithmicGraphStep) ≤ Y p.1 2 ∧ Y p.1 2 ≤ u_Γ p.2} := by
        ext p; constructor
        · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h1, h2⟩, fun _ => ⟨h3, h4⟩⟩
        · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, (h3 h1.2).1, (h3 h1.2).2⟩
      have hcl1 : IsClosed {p : M × ℂ | spatialGraphProjection 0 1 (Y p.1) = Complex.exp p.2} :=
        isClosed_eq ((spatialGraphProjection 0 1).continuous.comp (embedded.continuous.comp continuous_fst))
          (Complex.continuous_exp.comp continuous_snd)
      have hc1 : IsCompact ((closure U ×ˢ K) ∩
          {p : M × ℂ | spatialGraphProjection 0 1 (Y p.1) = Complex.exp p.2}) :=
        hprod_c.inter_right hcl1
      -- Use sequential / subspace closedness inside `closure U ×ˢ K` where `u_Γ` is continuous!
      have hA_sub_prod : A ⊆ closure U ×ˢ K := fun p hp => hp.1
      rw [isCompact_iff_isCompact_univ]
      have hclosed_in : IsClosed {x : (closure U ×ˢ K) | x.1 ∈ A} := by
        have hu1 : Continuous (fun x : (closure U ×ˢ K) => u_Γ (x.1.2 + logarithmicGraphStep)) := by
          have hmaps : MapsTo (fun x : (closure U ×ˢ K) => x.1.2 + logarithmicGraphStep) univ S_full :=
            fun x _ => hS_step _ (hKS x.2.2)
          exact continuousOn_univ.mp (huΓ_cont.comp
            ((continuous_snd.comp continuous_subtype_val).add continuous_const).continuousOn hmaps)
        have hu2 : Continuous (fun x : (closure U ×ˢ K) => u_Γ x.1.2) := by
          have hmaps : MapsTo (fun x : (closure U ×ˢ K) => x.1.2) univ S_full :=
            fun x _ => hS_sub (hKS x.2.2)
          exact continuousOn_univ.mp (huΓ_cont.comp
            (continuous_snd.comp continuous_subtype_val).continuousOn hmaps)
        have hY2 : Continuous (fun x : (closure U ×ˢ K) => Y x.1.1 2) :=
          (continuous_apply 2).comp (embedded.continuous.comp (continuous_fst.comp continuous_subtype_val))
        have hpr_c : Continuous (fun x : (closure U ×ˢ K) => spatialGraphProjection 0 1 (Y x.1.1)) :=
          (spatialGraphProjection 0 1).continuous.comp
            (embedded.continuous.comp (continuous_fst.comp continuous_subtype_val))
        have hexp_c : Continuous (fun x : (closure U ×ˢ K) => Complex.exp x.1.2) :=
          Complex.continuous_exp.comp (continuous_snd.comp continuous_subtype_val)
        have heq_set : {x : (closure U ×ˢ K) | x.1 ∈ A} =
            {x : (closure U ×ˢ K) | spatialGraphProjection 0 1 (Y x.1.1) = Complex.exp x.1.2} ∩
            ({x : (closure U ×ˢ K) | u_Γ (x.1.2 + logarithmicGraphStep) ≤ Y x.1.1 2} ∩
             {x : (closure U ×ˢ K) | Y x.1.1 2 ≤ u_Γ x.1.2}) := by
          ext x
          exact ⟨fun hx => ⟨hx.2.1, hx.2.2.1, hx.2.2.2⟩,
            fun hx => ⟨x.2, hx.1, hx.2.1, hx.2.2⟩⟩
        rw [heq_set]
        exact (isClosed_eq hpr_c hexp_c).inter ((isClosed_le hu1 hY2).inter (isClosed_le hY2 hu2))
      have _ : CompactSpace (closure U ×ˢ K) := isCompact_iff_compactSpace.mp hprod_c
      have hcA' : IsCompact {x : (closure U ×ˢ K) | x.1 ∈ A} := hclosed_in.isCompact
      have himg : (Subtype.val : A → M × ℂ) '' univ =
          (Subtype.val : (closure U ×ˢ K) → M × ℂ) '' {x : (closure U ×ˢ K) | x.1 ∈ A} := by
        ext p; constructor
        · rintro ⟨⟨p, hp⟩, -, rfl⟩; exact ⟨⟨p, hA_sub_prod hp⟩, hp, rfl⟩
        · rintro ⟨⟨p, _⟩, hp, rfl⟩; exact ⟨⟨p, hp⟩, mem_univ _, rfl⟩
      rw [← isCompact_iff_isCompact_univ]
      rw [show A = (Subtype.val : (closure U ×ˢ K) → M × ℂ) '' {x : (closure U ×ˢ K) | x.1 ∈ A} by
        simpa [Subtype.range_coe] using himg]
      exact hcA'.image continuous_subtype_val
    -- Pull back compactness of `A` along `Subtype.val : E_sub → M × ℂ` (embedding!).
    have hpre : (Subtype.val : E_sub → M × ℂ) ⁻¹' A = proj ⁻¹' K := by
      ext x; constructor
      · intro hx; exact hx.1.2
      · intro hx; exact ⟨⟨subset_closure x.2.1, hx⟩, x.2.2.2.1, x.2.2.2.2.1.le, x.2.2.2.2.2.le⟩
    have hrange_A : A ⊆ range (Subtype.val : E_sub → M × ℂ) := fun p hp =>
      ⟨⟨p, hA_sub p hp⟩, rfl⟩
    rw [← hpre]
    exact (Topology.IsInducing.subtypeVal.isCompact_preimage_iff hrange_A).mpr hA_comp
  -- Lift over ANY compact convex subset `K ⊆ S_band` containing `w_seed`.
  have hlift_K : ∀ K : Set ℂ, IsCompact K → Convex ℝ K → K ⊆ S_band → w_seed ∈ K →
      ∃ φ : ℂ → E_sub, ContinuousOn φ K ∧ (∀ w ∈ K, proj (φ w) = w) ∧ φ w_seed = x_seed := by
    intro K hKc hKconv hKS hwK
    have hPK_comp : IsCompact (proj ⁻¹' K) := hproper K hKc hKS
    -- Cover `proj ⁻¹' K` by finitely many half-radius section neighborhoods.
    let U_cov : E_sub → Set E_sub := fun x =>
      let δ := Classical.choose (hloc_sec x)
      let O_E := Classical.choose (Classical.choose_spec (Classical.choose_spec (hloc_sec x)).2).2.2.2.2
      interior O_E ∩ proj ⁻¹' ball (proj x) (δ / 2)
    have hU_open : ∀ x : E_sub, IsOpen (U_cov x) := fun x =>
      isOpen_interior.inter (isOpen_ball.preimage hproj_cont)
    have hU_mem : ∀ x : E_sub, x ∈ U_cov x := fun x => by
      let δ := Classical.choose (hloc_sec x)
      have hδ := (Classical.choose_spec (hloc_sec x)).1
      have hO := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hloc_sec x)).2).2.2.2.2).1
      exact ⟨mem_interior_iff_mem_nhds.mpr hO, mem_ball_self (half_pos hδ)⟩
    obtain ⟨F_fin, hF_cov⟩ := hPK_comp.elim_finite_subcover U_cov hU_open
      (fun x _ => mem_iUnion.mpr ⟨x, hU_mem x⟩)
    have hF_ne : F_fin.Nonempty := by
      by_contra h0; rw [Finset.not_nonempty_iff_eq_empty] at h0
      have hx_mem : x_seed ∈ proj ⁻¹' K := hwK
      have := hF_cov hx_mem
      simp [h0] at this
    let r_K : ℝ := (F_fin.image fun x => Classical.choose (hloc_sec x) / 2).min' (hF_ne.image _)
    have hrK_pos : 0 < r_K := by
      have hmem := Finset.min'_mem (F_fin.image fun x => Classical.choose (hloc_sec x) / 2) (hF_ne.image _)
      obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hmem
      dsimp only [r_K]; rw [← hx]; exact half_pos (Classical.choose_spec (hloc_sec x)).1
    have hsec_unif : ∀ x : E_sub, proj x ∈ K →
        ∃ σ : ℂ → E_sub, σ (proj x) = x ∧ ContinuousOn σ (ball (proj x) r_K) ∧
          ∀ w ∈ ball (proj x) r_K, proj (σ w) = w ∧ LocallyInjectiveAt proj (σ w) := by
      intro x hxK
      obtain ⟨x₀, hx₀F, hx_in⟩ := mem_iUnion₂.mp (hF_cov hxK)
      let δ₀ := Classical.choose (hloc_sec x₀)
      have hspec₀ := Classical.choose_spec (hloc_sec x₀)
      let σ₀ := Classical.choose hspec₀.2
      have hσ₀ := Classical.choose_spec hspec₀.2
      have hrK_le : r_K ≤ δ₀ / 2 :=
        Finset.min'_le _ _ (Finset.mem_image.mpr ⟨x₀, hx₀F, rfl⟩)
      have hsub_ball : ball (proj x) r_K ⊆ ball (proj x₀) δ₀ := fun w hw => by
        rw [mem_ball] at hw ⊢
        have hx_dist : dist (proj x) (proj x₀) < δ₀ / 2 := hx_in.2
        exact (dist_triangle w (proj x) (proj x₀)).trans_lt (by linarith only [hw, hx_dist, hrK_le])
      have hx_eq : σ₀ (proj x) = x := by
        have hO_spec := Classical.choose_spec hσ₀.2.2.2.2
        have hxO : x ∈ Classical.choose hσ₀.2.2.2.2 := interior_subset hx_in.1
        have hx_b : proj x ∈ ball (proj x₀) δ₀ :=
          ball_subset_ball (by linarith only [hspec₀.1]) hx_in.2
        exact (hO_spec.2 x hxO (proj x) hx_b rfl).symm
      exact ⟨σ₀, hx_eq, hσ₀.2.1.mono hsub_ball, fun w hw => hσ₀.2.2.2.1 w (hsub_ball hw)⟩
    let σ_unif : E_sub → ℂ → E_sub := fun x =>
      if h : proj x ∈ K then Classical.choose (hsec_unif x h) else fun _ => x
    obtain ⟨φ, hφ_cont, hφ_lift, hφ_seed⟩ := convex_exhaustion_lift (N := E_sub) (E := ℂ)
      hKconv hKc.isBounded hwK (x₀ := x_seed) rfl (r := r_K) (s := r_K / 2)
      (half_pos hrK_pos) (by linarith only [hrK_pos]) (Good := fun x => proj x ∈ K) hwK σ_unif
      (fun x hx => by dsimp only [σ_unif]; rw [dite_eq_left hx]; exact (Classical.choose_spec (hsec_unif x hx)).1)
      (fun x hx => by dsimp only [σ_unif]; rw [dite_eq_left hx]; exact (Classical.choose_spec (hsec_unif x hx)).2.1)
      (fun x hx w hw => by dsimp only [σ_unif]; rw [dite_eq_left hx]; exact ((Classical.choose_spec (hsec_unif x hx)).2.2 w hw).1)
      (fun x hx w hw => by dsimp only [σ_unif]; rw [dite_eq_left hx]; exact ((Classical.choose_spec (hsec_unif x hx)).2.2 w hw).2)
      (fun n ψ _ hlift _ _ _ u hu => by rw [hlift u (convex_ball_step_subset_thickening hKconv hwK
        (mul_nonneg (Nat.cast_nonneg n) (half_pos hrK_pos).le) hrK_pos (by linarith only [hrK_pos]) hu)]; exact hu.1)
    exact ⟨φ, hφ_cont, fun w hw => (hφ_lift w hw).1, hφ_seed⟩
  -- Define global lift `Φ_glob : ℂ → E_sub` on `S_band` by gluing closed rectangles containing `w_seed`.
  let rectOf : ℂ → Set ℂ := fun w =>
    {z : ℂ | min w_seed.re w.re ≤ z.re ∧ z.re ≤ max w_seed.re w.re ∧
      min w_seed.im w.im ≤ z.im ∧ z.im ≤ max w_seed.im w.im}
  have hrect_props : ∀ w ∈ S_band,
      IsCompact (rectOf w) ∧ Convex ℝ (rectOf w) ∧ rectOf w ⊆ S_band ∧ w_seed ∈ rectOf w ∧ w ∈ rectOf w := by
    intro w hw
    let a := min w_seed.re w.re; let b := max w_seed.re w.re
    let c := min w_seed.im w.im; let d := max w_seed.im w.im
    have hEq : rectOf w = Complex.equivRealProdCLM.symm '' (Icc a b ×ˢ Icc c d) := by
      ext z; constructor
      · intro hz; exact ⟨(z.re, z.im), ⟨⟨hz.1, hz.2.1⟩, ⟨hz.2.2.1, hz.2.2.2⟩⟩, Complex.ext rfl rfl⟩
      · rintro ⟨⟨x, y⟩, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl⟩; exact ⟨h1, h2, h3, h4⟩
    have hcomp : IsCompact (rectOf w) := by
      rw [hEq]; exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
    have hconv : Convex ℝ (rectOf w) := by
      rw [hEq]; exact (convex_Icc a b).prod (convex_Icc c d) |>.linear_image
        Complex.equivRealProdCLM.symm.toLinearMap
    have hsub : rectOf w ⊆ S_band := fun z hz =>
      ⟨lt_of_lt_of_le (lt_min hw_seed.1 hw.1) hz.1,
       lt_of_le_of_lt hz.2.1 (max_lt hw_seed.2.1 hw.2.1),
       lt_of_lt_of_le (lt_min hw_seed.2.2.1 hw.2.2.1) hz.2.2.1,
       lt_of_le_of_lt hz.2.2.2 (max_lt hw_seed.2.2.2 hw.2.2.2)⟩
    exact ⟨hcomp, hconv, hsub,
      ⟨min_le_left _ _, le_max_left _ _, min_le_left _ _, le_max_left _ _⟩,
      ⟨min_le_right _ _, le_max_right _ _, min_le_right _ _, le_max_right _ _⟩⟩
  have hlift_uniq : ∀ (K₁ K₂ : Set ℂ) (φ₁ φ₂ : ℂ → E_sub),
      Convex ℝ K₁ → Convex ℝ K₂ → w_seed ∈ K₁ → w_seed ∈ K₂ →
      ContinuousOn φ₁ K₁ → ContinuousOn φ₂ K₂ →
      (∀ w ∈ K₁, proj (φ₁ w) = w) → (∀ w ∈ K₂, proj (φ₂ w) = w) →
      φ₁ w_seed = x_seed → φ₂ w_seed = x_seed →
      ∀ w ∈ K₁ ∩ K₂, φ₁ w = φ₂ w := by
    intro K₁ K₂ φ₁ φ₂ hC₁ hC₂ hw₁ hw₂ hc₁ hc₂ hl₁ hl₂ hs₁ hs₂ w hw
    have hloc_all : ∀ z ∈ K₁ ∩ K₂, LocallyInjectiveAt proj (φ₁ z) := fun z _ => by
      obtain ⟨δ, hδ, σ, hσ0, _, _, hσp, _⟩ := hloc_sec (φ₁ z)
      have := (hσp (proj (φ₁ z)) (mem_ball_self hδ)).2
      rwa [hσ0] at this
    exact lift_eqOn_of_isPreconnected (hC₁.inter hC₂).isPreconnected
      (hc₁.mono inter_subset_left) (hc₂.mono inter_subset_right)
      (fun z hz => by rw [hl₁ z hz.1, hl₂ z hz.2]) hloc_all ⟨hw₁, hw₂⟩ (hs₁.trans hs₂.symm) hw
  let Φ_glob : ℂ → E_sub := fun w =>
    if hw : w ∈ S_band then
      let hp := hrect_props w hw
      Classical.choose (hlift_K (rectOf w) hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1) w
    else x_seed
  have hΦ_agree_K : ∀ K : Set ℂ, IsCompact K → Convex ℝ K → K ⊆ S_band → w_seed ∈ K →
      ∀ φ : ℂ → E_sub, ContinuousOn φ K → (∀ w ∈ K, proj (φ w) = w) → φ w_seed = x_seed →
      ∀ w ∈ K, Φ_glob w = φ w := by
    intro K _ hKconv hKS hwK φ hφc hφl hφs w hwK_w
    have hwS : w ∈ S_band := hKS hwK_w
    dsimp only [Φ_glob]; split_ifs
    have hp := hrect_props w hwS
    have hspec := Classical.choose_spec (hlift_K (rectOf w) hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1)
    exact hlift_uniq (rectOf w) K _ φ hp.2.1 hKconv hp.2.2.2.1 hwK hspec.1 hφc hspec.2.1 hφl
      hspec.2.2 hφs w ⟨hp.2.2.2.2, hwK_w⟩
  have hΦ_proj : ∀ w ∈ S_band, proj (Φ_glob w) = w := fun w hw => by
    have hp := hrect_props w hw
    obtain ⟨φ, hφc, hφl, hφs⟩ := hlift_K (rectOf w) hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1
    rw [hΦ_agree_K _ hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 φ hφc hφl hφs w hp.2.2.2.2]
    exact hφl w hp.2.2.2.2
  have hΦ_seed : Φ_glob w_seed = x_seed := by
    have hp := hrect_props w_seed hw_seed
    obtain ⟨φ, hφc, hφl, hφs⟩ := hlift_K (rectOf w_seed) hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1
    rw [hΦ_agree_K _ hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 φ hφc hφl hφs w_seed hp.2.2.2.1]
    exact hφs
  -- Local agreement of `Φ_glob` with the smooth local section `σ` at every `w ∈ S_band`!
  have hΦ_loc_eq : ∀ w ∈ S_band,
      ∃ δ : ℝ, 0 < δ ∧
        ∃ σ : ℂ → E_sub,
          σ w = Φ_glob w ∧
          ContinuousOn σ (ball w δ) ∧
          ContDiffAt ℝ ∞ (fun z => Y (σ z).1.1 2) w ∧
          ∀ z ∈ ball w δ, Φ_glob z = σ z := by
    intro w hw
    have hpw : proj (Φ_glob w) = w := hΦ_proj w hw
    obtain ⟨δ, hδ_pos, σ, hσ0, hσc, hσsm, hσp, _⟩ := hloc_sec (Φ_glob w)
    rw [hpw] at hσ0 hσc hσsm hσp
    -- Shrink `δ` to `δ'` so `closedBall w δ' ⊆ S_band`, then cover `rectOf w ∪ closedBall w δ'` by a big rectangle!
    have hS_open : IsOpen S_band := by
      have h1 : IsOpen {z : ℂ | Real.log r_in < z.re} := isOpen_lt continuous_const Complex.continuous_re
      have h2 : IsOpen {z : ℂ | z.re < Real.log r_out} := isOpen_lt Complex.continuous_re continuous_const
      have h3 : IsOpen {z : ℂ | α_Γ < z.im} := isOpen_lt continuous_const Complex.continuous_im
      have h4 : IsOpen {z : ℂ | z.im < α_Γ + 2 * Real.pi * ((N + 1 : ℕ) : ℝ)} :=
        isOpen_lt Complex.continuous_im continuous_const
      exact h1.inter (h2.inter (h3.inter h4))
    obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.isOpen_iff.mp hS_open w hw
    let δ' : ℝ := min (δ / 2) (δ₁ / 2)
    have hδ'_pos : 0 < δ' := lt_min (half_pos hδ_pos) (half_pos hδ₁_pos)
    have hball_sub_δ : ball w δ' ⊆ ball w δ := ball_subset_ball (by linarith only [min_le_left (δ / 2) (δ₁ / 2), hδ_pos])
    have hcb_sub_S : closedBall w δ' ⊆ S_band :=
      (closedBall_subset_ball (by linarith only [min_le_right (δ / 2) (δ₁ / 2), hδ₁_pos])).trans hδ₁_sub
    let a := min w_seed.re (w.re - δ'); let b := max w_seed.re (w.re + δ')
    let c := min w_seed.im (w.im - δ'); let d := max w_seed.im (w.im + δ')
    let K_big : Set ℂ := {z : ℂ | a ≤ z.re ∧ z.re ≤ b ∧ c ≤ z.im ∧ z.im ≤ d}
    have hK_eq : K_big = Complex.equivRealProdCLM.symm '' (Icc a b ×ˢ Icc c d) := by
      ext z; constructor
      · intro hz; exact ⟨(z.re, z.im), ⟨⟨hz.1, hz.2.1⟩, ⟨hz.2.2.1, hz.2.2.2⟩⟩, Complex.ext rfl rfl⟩
      · rintro ⟨⟨x, y⟩, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl⟩; exact ⟨h1, h2, h3, h4⟩
    have hKc : IsCompact K_big := by
      rw [hK_eq]; exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
    have hKconv : Convex ℝ K_big := by
      rw [hK_eq]; exact ((convex_Icc a b).prod (convex_Icc c d)).linear_image
        Complex.equivRealProdCLM.symm.toLinearMap
    have hKS : K_big ⊆ S_band := by
      have hw_l : (w.re - δ' : ℂ) + (w.im : ℂ) * I ∈ closedBall w δ' := by
        rw [mem_closedBall, dist_eq_norm]
        have heq : ((w.re - δ' : ℂ) + (w.im : ℂ) * I) - w = (-(δ' : ℂ)) := by apply Complex.ext <;> simp
        rw [heq, norm_neg, Complex.norm_real, Real.norm_of_nonneg hδ'_pos.le]
      have hw_r : (w.re + δ' : ℂ) + (w.im : ℂ) * I ∈ closedBall w δ' := by
        rw [mem_closedBall, dist_eq_norm]
        have heq : ((w.re + δ' : ℂ) + (w.im : ℂ) * I) - w = (δ' : ℂ) := by apply Complex.ext <;> simp
        rw [heq, Complex.norm_real, Real.norm_of_nonneg hδ'_pos.le]
      have hw_d : (w.re : ℂ) + ((w.im - δ' : ℝ) : ℂ) * I ∈ closedBall w δ' := by
        rw [mem_closedBall, dist_eq_norm]
        have heq : ((w.re : ℂ) + ((w.im - δ' : ℝ) : ℂ) * I) - w = (-(δ' : ℂ)) * I := by
          apply Complex.ext <;> simp
        rw [heq, norm_mul, norm_neg, Complex.norm_real, Complex.norm_I, mul_one,
          Real.norm_of_nonneg hδ'_pos.le]
      have hw_u : (w.re : ℂ) + ((w.im + δ' : ℝ) : ℂ) * I ∈ closedBall w δ' := by
        rw [mem_closedBall, dist_eq_norm]
        have heq : ((w.re : ℂ) + ((w.im + δ' : ℝ) : ℂ) * I) - w = (δ' : ℂ) * I := by
          apply Complex.ext <;> simp
        rw [heq, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
          Real.norm_of_nonneg hδ'_pos.le]
      have h1 := (hcb_sub_S hw_l).1; simp at h1
      have h2 := (hcb_sub_S hw_r).2.1; simp at h2
      have h3 := (hcb_sub_S hw_d).2.2.1; simp at h3
      have h4 := (hcb_sub_S hw_u).2.2.2
      have h4' : w.im + δ' < α_Γ + 2 * Real.pi * ((N + 1 : ℕ) : ℝ) := by
        simpa only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, Complex.I_re, mul_one, mul_zero, zero_add, add_zero] using h4
      intro z hz
      exact ⟨lt_of_lt_of_le (lt_min hw_seed.1 h1) hz.1,
        lt_of_le_of_lt hz.2.1 (max_lt hw_seed.2.1 h2),
        lt_of_lt_of_le (lt_min hw_seed.2.2.1 h3) hz.2.2.1,
        lt_of_le_of_lt hz.2.2.2 (max_lt hw_seed.2.2.2 h4')⟩
    have hw_seed_K : w_seed ∈ K_big :=
      ⟨min_le_left _ _, le_max_left _ _, min_le_left _ _, le_max_left _ _⟩
    have hball_K : ball w δ' ⊆ K_big := fun z hz => by
      have hd : ‖z - w‖ < δ' := by simpa [dist_eq_norm] using mem_ball.mp hz
      have hre : |z.re - w.re| < δ' := (Complex.abs_re_le_norm (z - w)).trans_lt hd
      have him : |z.im - w.im| < δ' := (Complex.abs_im_le_norm (z - w)).trans_lt hd
      exact ⟨(min_le_right _ _).trans (by linarith only [(abs_lt.mp hre).1]),
        le_trans (by linarith only [(abs_lt.mp hre).2]) (le_max_right _ _),
        (min_le_right _ _).trans (by linarith only [(abs_lt.mp him).1]),
        le_trans (by linarith only [(abs_lt.mp him).2]) (le_max_right _ _)⟩
    obtain ⟨φ, hφc, hφl, hφs⟩ := hlift_K K_big hKc hKconv hKS hw_seed_K
    have hφ_eq_σ : EqOn φ σ (ball w δ') := by
      refine lift_eqOn_of_isPreconnected (π := proj) (convex_ball w δ').isPreconnected
        (hφc.mono hball_K) (hσc.mono hball_sub_δ)
        (fun z hz => by rw [hφl z (hball_K hz), (hσp z (hball_sub_δ hz)).1])
        (fun z hz => by
          obtain ⟨δz, hδz, σz, hσz0, _, _, hσzp, _⟩ := hloc_sec (φ z)
          have hlj := (hσzp (proj (φ z)) (mem_ball_self hδz)).2
          rwa [hσz0] at hlj)
        (mem_ball_self hδ'_pos) ?_
      rw [hσ0, hΦ_agree_K K_big hKc hKconv hKS hw_seed_K φ hφc hφl hφs w (hball_K (mem_ball_self hδ'_pos))]
    refine ⟨δ', hδ'_pos, σ, hσ0, hσc.mono hball_sub_δ, hσsm, fun z hz => ?_⟩
    rw [hΦ_agree_K K_big hKc hKconv hKS hw_seed_K φ hφc hφl hφs z (hball_K hz), hφ_eq_σ hz]
  -- Define `Ψ_ext` and `u_ext` from `Φ_glob`!
  let Ψ_ext : ℂ → M := fun w => (Φ_glob w).1.1
  let u_ext : ℂ → ℝ := fun w => Y (Ψ_ext w) 2
  have hΨ_cont : ContinuousOn Ψ_ext S_band := fun w hw => by
    obtain ⟨δ, hδ, σ, _, hσc, _, hEq⟩ := hΦ_loc_eq w hw
    have h1 : ContinuousAt (fun z => (σ z).1.1) w :=
      (continuous_fst.comp continuous_subtype_val).continuousAt.comp
        (hσc.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hδ)))
    have hger : Ψ_ext =ᶠ[𝓝 w] fun z => (σ z).1.1 := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ)] with z hz
      exact congrArg (fun x : E_sub => x.1.1) (hEq z hz)
    exact (h1.congr hger.symm).continuousWithinAt
  have hΨ_U : ∀ w ∈ S_band, Ψ_ext w ∈ U := fun w _ => (Φ_glob w).2.1
  have hΨ_graph : ∀ w ∈ S_band, Y (Ψ_ext w) = logarithmicGraph u_ext w := fun w hw => by
    have hpr : spatialGraphProjection 0 1 (Y (Ψ_ext w)) = Complex.exp w := by
      have h1 := (Φ_glob w).2.2.2.1; rw [show (Φ_glob w).1.2 = w from hΦ_proj w hw] at h1; exact h1
    ext j; fin_cases j
    · change Y (Ψ_ext w) 0 = (Complex.exp w).re
      simpa [spatialGraphProjection, Complex.equivRealProdCLM_symm_apply] using congrArg Complex.re hpr
    · change Y (Ψ_ext w) 1 = (Complex.exp w).im
      simpa [spatialGraphProjection, Complex.equivRealProdCLM_symm_apply] using congrArg Complex.im hpr
    · rfl
  have hΨ_sand : ∀ w ∈ S_band, u_Γ (w + logarithmicGraphStep) < u_ext w ∧ u_ext w < u_Γ w :=
    fun w hw => by
      have h1 := (Φ_glob w).2.2.2.2
      rw [show (Φ_glob w).1.2 = w from hΦ_proj w hw] at h1
      exact h1
  have hu_sm : ∀ w ∈ S_band, ContDiffAt ℝ ∞ u_ext w := fun w hw => by
    obtain ⟨δ, hδ, σ, _, _, hσsm, hEq⟩ := hΦ_loc_eq w hw
    refine hσsm.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ)] with z hz
    exact congrArg (fun x : E_sub => Y x.1.1 2) (hEq z hz)
  -- Local minimal surface reparametrization: `coordinateMeanCurvature (logarithmicGraph u_ext) w = 0`
  -- AND `surfaceCurvatureScale Y (Ψ_ext w) = chartCurvatureScale (logarithmicGraph u_ext) w`!
  have hu_min_curv : ∀ w ∈ S_band,
      coordinateMeanCurvature (logarithmicGraph u_ext) w = 0 ∧
      surfaceCurvatureScale Y (Ψ_ext w) = chartCurvatureScale (logarithmicGraph u_ext) w := by
    intro w hw
    let q := Ψ_ext w
    let c := chartAt ℂ q
    have hqc : q ∈ c.source := mem_chart_source ℂ q
    let z₀ := c q
    have hz₀ : z₀ ∈ c.target := c.map_source hqc
    have hS_open : IsOpen S_band := by
      have h1 : IsOpen {z : ℂ | Real.log r_in < z.re} := isOpen_lt continuous_const Complex.continuous_re
      have h2 : IsOpen {z : ℂ | z.re < Real.log r_out} := isOpen_lt Complex.continuous_re continuous_const
      have h3 : IsOpen {z : ℂ | α_Γ < z.im} := isOpen_lt continuous_const Complex.continuous_im
      have h4 : IsOpen {z : ℂ | z.im < α_Γ + 2 * Real.pi * ((N + 1 : ℕ) : ℝ)} :=
        isOpen_lt Complex.continuous_im continuous_const
      exact h1.inter (h2.inter (h3.inter h4))
    -- Construct local smooth chart change `k : ℂ → ℂ` with `k w = z₀` and `logarithmicGraph u_ext =ᶠ[𝓝 w] (Y ∘ c.symm) ∘ k`.
    have hnonvert_q : Injective
        (fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y) ∘ c.symm) z₀) := by
      have hpr := (Φ_glob w).2.2.2.1; rw [show (Φ_glob w).1.2 = w from hΦ_proj w hw] at hpr
      exact hNonVert q (hΨ_U w hw) w hw hpr (hΨ_sand w hw).1 (hΨ_sand w hw).2
    let P : ℂ → ℂ := (spatialGraphProjection 0 1 ∘ Y) ∘ c.symm
    have hP_sm : ContDiffAt ℝ ∞ P z₀ :=
      (spatialGraphProjection 0 1).contDiff.contDiffAt.comp z₀ (regular q z₀ hz₀).1
    have hP_bij : Bijective (fderiv ℝ P z₀) :=
      ⟨hnonvert_q, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl
        (f := (fderiv ℝ P z₀).toLinearMap)).mp hnonvert_q⟩
    let A : ℂ ≃L[ℝ] ℂ :=
      (LinearEquiv.ofBijective (fderiv ℝ P z₀).toLinearMap hP_bij).toContinuousLinearEquiv
    have hP_strict : HasStrictFDerivAt P A.toContinuousLinearMap z₀ :=
      hP_sm.hasStrictFDerivAt (by simp)
    let e := hP_strict.toOpenPartialHomeomorph P
    have hz₀_e : z₀ ∈ e.source := hP_strict.mem_toOpenPartialHomeomorph_source
    have hez₀ : e z₀ = Complex.exp w := by
      change spatialGraphProjection 0 1 (Y (c.symm z₀)) = Complex.exp w
      rw [c.left_inv hqc]
      have h1 := (Φ_glob w).2.2.2.1; rw [show (Φ_glob w).1.2 = w from hΦ_proj w hw] at h1; exact h1
    let k : ℂ → ℂ := fun z => e.symm (Complex.exp z)
    have hkw : k w = z₀ := by dsimp only [k]; rw [← hez₀, e.left_inv hz₀_e]
    have hk_sm : ContDiffAt ℝ ∞ k w := by
      have he_sm : ContDiffAt ℝ ∞ e.symm (Complex.exp w) := by
        have hsm' : ContDiffAt ℝ ∞ e.symm (e z₀) := hP_sm.to_localInverse hP_strict.hasFDerivAt (by simp)
        simpa only [hez₀] using hsm'
      exact he_sm.comp w ((Complex.contDiff_exp (𝕜 := ℂ)).contDiffAt.restrict_scalars ℝ)
    have hΨ_at : ContinuousAt Ψ_ext w := hΨ_cont.continuousAt (hS_open.mem_nhds hw)
    have hO_nhd : c.source ∩ c ⁻¹' e.source ∈ 𝓝 q :=
      (c.continuousOn.isOpen_inter_preimage c.open_source e.open_source).mem_nhds ⟨hqc, hz₀_e⟩
    have hgerm : logarithmicGraph u_ext =ᶠ[𝓝 w] (Y ∘ c.symm) ∘ k := by
      filter_upwards [hS_open.mem_nhds hw, hΨ_at.preimage_mem_nhds hO_nhd,
        Complex.continuous_exp.continuousAt.preimage_mem_nhds
          (e.open_target.mem_nhds (hez₀ ▸ e.map_source hz₀_e))] with z hz hΨO hexp_t
      rw [← hΨ_graph z hz]
      have he_eq : e (c (Ψ_ext z)) = e (k z) := by
        rw [e.right_inv hexp_t]
        change spatialGraphProjection 0 1 (Y (c.symm (c (Ψ_ext z)))) = Complex.exp z
        rw [c.left_inv hΨO.1]
        have h1 := (Φ_glob z).2.2.2.1; rw [show (Φ_glob z).1.2 = z from hΦ_proj z hz] at h1; exact h1
      have hc_eq : c (Ψ_ext z) = k z := e.injOn hΨO.2 (e.map_target hexp_t) he_eq
      change Y (Ψ_ext z) = Y (c.symm (k z))
      rw [← hc_eq, c.left_inv hΨO.1]
    have hmin_w : coordinateMeanCurvature (logarithmicGraph u_ext) w = 0 := by
      rw [coordinateMeanCurvature_congr hgerm]
      exact minimal_surface_reparametrization
        (by rw [hkw]; exact ((regular q z₀ hz₀).1).of_le (by norm_num))
        (hk_sm.of_le (by norm_num)) (by rw [hkw]; exact minimal q)
    have hcurv_w : surfaceCurvatureScale Y q = chartCurvatureScale (logarithmicGraph u_ext) w := by
      unfold surfaceCurvatureScale
      have hreg_log : ∀ z ∈ S_band,
          ContDiffAt ℝ ∞ (logarithmicGraph u_ext) z ∧ Injective (fderiv ℝ (logarithmicGraph u_ext) z) :=
        fun z hz => ⟨logarithmicGraph_contDiffAt (hu_sm z hz),
          logarithmicGraph_immersion ((hu_sm z hz).differentiableAt (by simp))⟩
      have htr := local_minimal_curvature_scale_of_change hS_open c.open_target hreg_log
        (regular q) hw (hkw.symm ▸ hz₀) hmin_w (by rw [hkw]; exact minimal q) hgerm
        (hk_sm.of_le (by norm_num))
      rw [hkw] at htr; exact htr.symm
    exact ⟨hmin_w, hcurv_w⟩
  -- Now restrict to `S_out := almostFlatLogRegion (2 * r_in) (r_out / 2) (α_Γ + π / 2) N` and derive
  -- sharp gradient and curvature bounds via `cm1_minimal_graph_small_osc_grad_and_curv`!
  let S_out : Set ℂ := almostFlatLogRegion (2 * r_in) (r_out / 2) (α_Γ + Real.pi / 2) N
  have hSout_sub : S_out ⊆ S_band := fun w hw => by
    have hlog2 : Real.log r_in < Real.log (2 * r_in) := Real.log_lt_log hr_in (by linarith only [hr_in])
    have hlogh : Real.log (r_out / 2) < Real.log r_out := Real.log_lt_log (half_pos hr_out) (by linarith only [hr_out])
    have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
    exact ⟨hlog2.trans hw.1, hw.2.1.trans hlogh, by linarith only [hw.2.2.1, hpi],
      by rw [hcast]; nlinarith only [hw.2.2.2, hpi]⟩
  have hhalf_lt_log2 : (1 / 2 : ℝ) < Real.log 2 := by
    have h1 : Real.exp (1 / 2 : ℝ) ^ 2 < (2 : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul]
      have h2 : (2 : ℕ) * (1 / 2 : ℝ) = 1 := by norm_num
      rw [h2]
      have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      linarith only [he]
    have h2 : Real.exp (1 / 2 : ℝ) < 2 := by nlinarith only [h1, Real.exp_pos (1 / 2 : ℝ)]
    exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr h2
  have hpi_gt3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_lt4 : Real.pi < 3.15 := lt_trans Real.pi_lt_d4 (by norm_num)
  -- For every `w ∈ S_out`, check `ball w (1/2) ⊆ S_band` and get gradient + curvature via Cartesian branch!
  have hgrad_curv_out : ∀ w ∈ S_out,
      fderiv ℝ u_ext w 1 ^ 2 + fderiv ℝ u_ext w I ^ 2 ≤ ε ^ 2 * Real.exp (2 * w.re) ∧
      Real.sqrt 2 * surfaceCurvatureScale Y (Ψ_ext w) * Real.exp w.re ≤ ε := by
    intro w hw
    have hwB : w ∈ S_band := hSout_sub hw
    set r : ℝ := Real.exp w.re
    have hr_pos : 0 < r := Real.exp_pos w.re
    have hr_lo : 2 * r_in < r := by
      have := Real.exp_lt_exp.mpr hw.1; rwa [Real.exp_log (by linarith only [hr_in])] at this
    have hr_hi : r < r_out / 2 := by
      have := Real.exp_lt_exp.mpr hw.2.1; rwa [Real.exp_log (half_pos hr_out)] at this
    -- Every `z ∈ ball 0 (r / 4)` maps under `logarithmicGraphBranch w` into `ball w (1/2) ⊆ S_band`.
    have hball_half_sub : ball w (1 / 2) ⊆ S_band := by
      intro w' hw'
      have hd : ‖w' - w‖ < 1 / 2 := by simpa [dist_eq_norm] using mem_ball.mp hw'
      have hre : |w'.re - w.re| < 1 / 2 := (Complex.abs_re_le_norm (w' - w)).trans_lt hd
      have him : |w'.im - w.im| < 1 / 2 := (Complex.abs_im_le_norm (w' - w)).trans_lt hd
      have hlog_mul : Real.log (2 * r_in) = Real.log 2 + Real.log r_in :=
        Real.log_mul (by norm_num) hr_in.ne'
      have hlog_div : Real.log (r_out / 2) = Real.log r_out - Real.log 2 :=
        Real.log_div hr_out.ne' (by norm_num)
      have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
      refine ⟨by linarith only [hw.1, hlog_mul, hhalf_lt_log2, (abs_lt.mp hre).1],
        by linarith only [hw.2.1, hlog_div, hhalf_lt_log2, (abs_lt.mp hre).2],
        by linarith only [hw.2.2.1, hpi_gt3, (abs_lt.mp him).1],
        by rw [hcast]; nlinarith only [hw.2.2.2, hpi_gt3, (abs_lt.mp him).2]⟩
    let s := logarithmicGraphBranch w
    let v : ℂ → ℝ := u_ext ∘ s
    have hbr_in : ∀ z ∈ ball (0 : ℂ) (r / 4),
        s z ∈ ball w (1 / 2) ∧ AnalyticAt ℂ s z ∧ Complex.exp (s z) = Complex.exp w + z := by
      intro z hz
      have hz_norm : ‖z‖ < r / 4 := by simpa [mem_ball_zero_iff] using hz
      have hdiv_norm : ‖z / Complex.exp w‖ < 1 / 4 := by
        rw [norm_div, Complex.norm_exp, div_lt_iff₀ hr_pos]; linarith only [hz_norm]
      have hctrl := logarithmicGraphBranch_control (a := w) (w := z) (by
        rw [mem_ball_zero_iff, Complex.norm_exp]; linarith only [hz_norm, hr_pos])
      refine ⟨?_, hctrl.2.1, hctrl.2.2⟩
      rw [mem_ball, dist_eq_norm]
      change ‖(w + Complex.log (1 + z / Complex.exp w)) - w‖ < 1 / 2
      rw [add_sub_cancel_left]
      have hlb := norm_log_one_add_half_le_self (by linarith only [hdiv_norm] : ‖z / Complex.exp w‖ ≤ 1 / 2)
      linarith only [hlb, hdiv_norm]
    have hv_sm_min : ∀ z ∈ ball (0 : ℂ) (r / 4),
        ContDiffAt ℝ ∞ v z ∧ MinimalGraphEquation v z ∧
        logarithmicGraph u_ext (s z) = ![(Complex.exp w).re, (Complex.exp w).im, 0] + euclideanGraph v z := by
      intro z hz
      have hbz := hbr_in z hz
      have hss : ContDiffAt ℝ ∞ s z := hbz.2.1.contDiffAt.restrict_scalars ℝ
      have hszB : s z ∈ S_band := hball_half_sub hbz.1
      have hsv : ContDiffAt ℝ ∞ v z := (hu_sm _ hszB).comp z hss
      let c0 : Fin 3 → ℝ := ![(Complex.exp w).re, (Complex.exp w).im, 0]
      have heq_all : ∀ t ∈ ball (0 : ℂ) (r / 4),
          logarithmicGraph u_ext (s t) = c0 + euclideanGraph v t := fun t ht => by
        have he := (hbr_in t ht).2.2
        ext j; fin_cases j <;> simp [logarithmicGraph, euclideanGraph, c0, v, s, he,
          Complex.add_re, Complex.add_im]
      have hgerm : euclideanGraph v =ᶠ[𝓝 z] fun t => logarithmicGraph u_ext (s t) - c0 := by
        filter_upwards [isOpen_ball.mem_nhds hz] with t ht
        rw [heq_all t ht]; abel
      have hcomp_min : coordinateMeanCurvature (logarithmicGraph u_ext ∘ s) z = 0 :=
        minimal_surface_reparametrization ((logarithmicGraph_contDiffAt (hu_sm _ hszB)).of_le (by norm_num))
          (hss.of_le (by norm_num)) (hu_min_curv _ hszB).1
      have htr_min : coordinateMeanCurvature (fun t => logarithmicGraph u_ext (s t) - c0) z = 0 := by
        simpa only [one_smul, Function.comp_def] using
          coordinate_minimal_dilation_translation (a := 1) one_ne_zero c0 hcomp_min
      refine ⟨hsv, (euclideanGraph_zero_mean_curvature_iff (hsv.of_le (by norm_num))).mp ?_, heq_all z hz⟩
      rw [coordinateMeanCurvature_congr hgerm]; exact htr_min
    -- Oscillation bound `|v z - v 0| < 8 * τ₁ * r` on `ball 0 (r / 4)` from `u_Γ` sandwich!
    have hv_osc : ∀ z ∈ ball (0 : ℂ) (r / 4), |v z - v 0| < 8 * τ₁ * r := by
      intro z hz
      have hbz := hbr_in z hz
      have hszB : s z ∈ S_band := hball_half_sub hbz.1
      have hs0 : s 0 = w := logarithmicGraphBranch_center w
      have hv0 : v 0 = u_ext w := by simp [v, hs0]
      have hsz_exp : Real.exp (s z).re ≤ (5 / 4 : ℝ) * r := by
        have h1 : Real.exp (s z).re = ‖Complex.exp (s z)‖ := (Complex.norm_exp (s z)).symm
        rw [h1, hbz.2.2]
        have hz_n : ‖z‖ < r / 4 := by simpa [mem_ball_zero_iff] using hz
        calc ‖Complex.exp w + z‖ ≤ ‖Complex.exp w‖ + ‖z‖ := norm_add_le _ _
          _ = r + ‖z‖ := by rw [Complex.norm_exp]
          _ ≤ (5 / 4 : ℝ) * r := by linarith only [hz_n]
      have hd_sw : ‖s z - w‖ < 1 / 2 := by simpa [dist_eq_norm] using mem_ball.mp hbz.1
      have hre_sw : |(s z).re - w.re| < 1 / 2 := (Complex.abs_re_le_norm (s z - w)).trans_lt hd_sw
      have him_sw : |(s z).im - w.im| < 1 / 2 := (Complex.abs_im_le_norm (s z - w)).trans_lt hd_sw
      have hosc_step : |u_Γ (w + logarithmicGraphStep) - u_Γ w| ≤ 2 * Real.pi * τ₁ * r := by
        have h := cm1_log_pair_osc_le hτ₁ huΓ_sm huΓ_grad (hS_sub hwB) (hS_step w hwB)
          (R_max := r) le_rfl (by simp [logarithmicGraphStep]; exact le_rfl)
        have hre0 : (w + logarithmicGraphStep).re - w.re = 0 := by simp [logarithmicGraphStep]
        have him0 : |(w + logarithmicGraphStep).im - w.im| = 2 * Real.pi := by
          simp [logarithmicGraphStep, abs_of_pos hpi]
        rw [hre0, abs_zero, zero_add, him0] at h
        linarith only [h]
      have hosc_top : |u_Γ (s z) - u_Γ w| ≤ (5 / 4 : ℝ) * τ₁ * r := by
        have h := cm1_log_pair_osc_le hτ₁ huΓ_sm huΓ_grad (hS_sub hwB) (hS_sub hszB)
          (R_max := (5 / 4 : ℝ) * r) (by linarith only [hr_pos]) hsz_exp
        have hsum : |(s z).re - w.re| + |(s z).im - w.im| ≤ 1 := by linarith only [hre_sw, him_sw]
        have htr : 0 ≤ τ₁ * ((5 / 4 : ℝ) * r) := by positivity
        calc |u_Γ (s z) - u_Γ w| ≤ τ₁ * ((5 / 4 : ℝ) * r) * (|(s z).re - w.re| + |(s z).im - w.im|) := h
          _ ≤ τ₁ * ((5 / 4 : ℝ) * r) * 1 := mul_le_mul_of_nonneg_left hsum htr
          _ = (5 / 4 : ℝ) * τ₁ * r := by ring
      have hosc_bot : |u_Γ (s z + logarithmicGraphStep) - u_Γ (w + logarithmicGraphStep)| ≤
          (5 / 4 : ℝ) * τ₁ * r := by
        have h := cm1_log_pair_osc_le hτ₁ huΓ_sm huΓ_grad (hS_step w hwB) (hS_step (s z) hszB)
          (R_max := (5 / 4 : ℝ) * r)
          (by simp [logarithmicGraphStep]; linarith only [hr_pos])
          (by simp [logarithmicGraphStep]; exact hsz_exp)
        have hre_eq : (s z + logarithmicGraphStep).re - (w + logarithmicGraphStep).re = (s z).re - w.re := by
          simp [logarithmicGraphStep]
        have him_eq : (s z + logarithmicGraphStep).im - (w + logarithmicGraphStep).im = (s z).im - w.im := by
          simp [logarithmicGraphStep]
        rw [hre_eq, him_eq] at h
        have hsum : |(s z).re - w.re| + |(s z).im - w.im| ≤ 1 := by linarith only [hre_sw, him_sw]
        have htr : 0 ≤ τ₁ * ((5 / 4 : ℝ) * r) := by positivity
        calc |u_Γ (s z + logarithmicGraphStep) - u_Γ (w + logarithmicGraphStep)|
            ≤ τ₁ * ((5 / 4 : ℝ) * r) * (|(s z).re - w.re| + |(s z).im - w.im|) := h
          _ ≤ τ₁ * ((5 / 4 : ℝ) * r) * 1 := mul_le_mul_of_nonneg_left hsum htr
          _ = (5 / 4 : ℝ) * τ₁ * r := by ring
      have hs_z := hΨ_sand (s z) hszB
      have hs_w := hΨ_sand w hwB
      rw [hv0]
      have htr_pos : 0 < τ₁ * r := mul_pos hτ₁ hr_pos
      have hup : u_ext (s z) - u_ext w < 8 * τ₁ * r := by
        have h1 := (abs_le.mp hosc_top).2
        have h2 := (abs_le.mp hosc_step).1
        nlinarith only [hs_z.2, hs_w.1, h1, h2, hpi_lt4, htr_pos]
      have hdn : -(8 * τ₁ * r) < u_ext (s z) - u_ext w := by
        have h1 := (abs_le.mp hosc_bot).1
        have h2 := (abs_le.mp hosc_step).1
        nlinarith only [hs_z.1, hs_w.2, h1, h2, hpi_lt4, htr_pos]
      exact abs_lt.mpr ⟨hdn, hup⟩
    -- Apply `cm1_minimal_graph_small_osc_grad_and_curv` on `ball 0 (r / 4)` with `h = 8 * τ₁ * r`!
    have hsm_cond : 4096 * (8 * τ₁ * r) / (r / 4) ≤ 1 / 3 := by
      have heq : 4096 * (8 * τ₁ * r) / (r / 4) = 131072 * τ₁ := by field_simp; ring
      rw [heq]; have := hτ₁_small.trans (min_le_right _ _); linarith only [this, hτ₁]
    obtain ⟨hvg, hvc⟩ := cm1_minimal_graph_small_osc_grad_and_curv
      (by positivity : 0 < r / 4) (by positivity : 0 < 8 * τ₁ * r) hsm_cond
      (fun z hz => (hv_sm_min z hz).1) (fun z hz => (hv_sm_min z hz).2.1) hv_osc
    -- Translate `hvg` to `u_ext` gradient bound!
    have hgrad_w : fderiv ℝ u_ext w 1 ^ 2 + fderiv ℝ u_ext w I ^ 2 ≤ ε ^ 2 * Real.exp (2 * w.re) := by
      have hslope_eq : utsMgGrad v 0 = utsMgSlope u_ext w := by
        have h0 := uts_mg_branch_slope (u := u_ext) (ζ := w) (x := 0)
          (by rw [mem_ball_zero_iff, norm_zero, Complex.norm_exp]; exact half_pos hr_pos)
          (by rw [logarithmicGraphBranch_center]; exact (hu_sm w hwB).differentiableAt (by simp))
        simpa only [v, s, logarithmicGraphBranch_center] using h0
      have hnorm_u : ‖utsMgGrad u_ext w‖ = r * ‖utsMgGrad v 0‖ := by
        rw [hslope_eq, uts_mg_slope_norm, ← mul_assoc, show r = Real.exp w.re from rfl,
          ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      have hvg' : ‖utsMgGrad v 0‖ ≤ ε := by
        have heq : 1024 * (8 * τ₁ * r) / (r / 4) = 32768 * τ₁ := by field_simp; ring
        rw [heq] at hvg
        have hτe : (2 ^ 30 : ℝ) * τ₁ ≤ ε := hτ₁_small.trans (min_le_left _ _)
        linarith only [hvg, hτe, hτ₁]
      rw [← uts_mg_grad_norm_sq, hnorm_u, mul_pow, two_mul, Real.exp_add, ← sq]
      have h1 : ‖utsMgGrad v 0‖ ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hvg' 2
      nlinarith only [h1, sq_nonneg r]
    -- Translate `hvc` to `surfaceCurvatureScale Y (Ψ_ext w)` bound!
    have hcurv_w : Real.sqrt 2 * surfaceCurvatureScale Y (Ψ_ext w) * r ≤ ε := by
      rw [(hu_min_curv w hwB).2]
      -- Transport `chartCurvatureScale (logarithmicGraph u_ext) w = chartCurvatureScale (euclideanGraph v) 0`!
      have hcurv_eq : chartCurvatureScale (logarithmicGraph u_ext) w =
          chartCurvatureScale (euclideanGraph v) 0 := by
        let c0 : Fin 3 → ℝ := ![(Complex.exp w).re, (Complex.exp w).im, 0]
        have hS_open : IsOpen S_band := by
          have h1 : IsOpen {z : ℂ | Real.log r_in < z.re} := isOpen_lt continuous_const Complex.continuous_re
          have h2 : IsOpen {z : ℂ | z.re < Real.log r_out} := isOpen_lt Complex.continuous_re continuous_const
          have h3 : IsOpen {z : ℂ | α_Γ < z.im} := isOpen_lt continuous_const Complex.continuous_im
          have h4 : IsOpen {z : ℂ | z.im < α_Γ + 2 * Real.pi * ((N + 1 : ℕ) : ℝ)} :=
            isOpen_lt Complex.continuous_im continuous_const
          exact h1.inter (h2.inter (h3.inter h4))
        have hreg_v : ∀ z ∈ ball (0 : ℂ) (r / 4),
            ContDiffAt ℝ ∞ (fun t => c0 + euclideanGraph v t) z ∧
            Injective (fderiv ℝ (fun t => c0 + euclideanGraph v t) z) := fun z hz => by
          have hsv := (hv_sm_min z hz).1
          refine ⟨contDiffAt_const.add (euclideanGraph_contDiffAt hsv), ?_⟩
          rw [fderiv_const_add c0]
          exact euclideanGraph_immersion (hsv.differentiableAt (by simp))
        have hreg_log : ∀ z ∈ S_band,
            ContDiffAt ℝ ∞ (logarithmicGraph u_ext) z ∧ Injective (fderiv ℝ (logarithmicGraph u_ext) z) :=
          fun z hz => ⟨logarithmicGraph_contDiffAt (hu_sm z hz),
            logarithmicGraph_immersion ((hu_sm z hz).differentiableAt (by simp))⟩
        have h0_in : (0 : ℂ) ∈ ball (0 : ℂ) (r / 4) := mem_ball_self (by positivity)
        have hmin_c0 : coordinateMeanCurvature (fun t => c0 + euclideanGraph v t) 0 = 0 := by
          have hm0 := (euclideanGraph_zero_mean_curvature_iff ((hv_sm_min 0 h0_in).1.of_le (by norm_num))).mpr
            (hv_sm_min 0 h0_in).2.1
          simpa only [one_smul, sub_neg_eq_add, add_comm] using
            coordinate_minimal_dilation_translation (a := 1) one_ne_zero (-c0) hm0
        have hgerm_s : (fun t => c0 + euclideanGraph v t) =ᶠ[𝓝 (0 : ℂ)] logarithmicGraph u_ext ∘ s := by
          filter_upwards [isOpen_ball.mem_nhds h0_in] with t ht
          exact ((hv_sm_min t ht).2.2).symm
        have htr := local_minimal_curvature_scale_of_change isOpen_ball hS_open hreg_v hreg_log
          h0_in (by dsimp only [s]; rw [logarithmicGraphBranch_center]; exact hwB) hmin_c0
          (by dsimp only [s]; rw [logarithmicGraphBranch_center]; exact (hu_min_curv w hwB).1) hgerm_s
          (((hbr_in 0 h0_in).2.1.contDiffAt (n := 2)).restrict_scalars ℝ)
        dsimp only [s] at htr
        rw [logarithmicGraphBranch_center] at htr
        rw [← htr]
        have hdil := minimal_chart_curvature_scale_positive_dilation (X := euclideanGraph v)
          (e := OpenPartialHomeomorph.ofSet (ball (0 : ℂ) (r / 4)) isOpen_ball)
          (fun z hz => ⟨euclideanGraph_contDiffAt (hv_sm_min z hz).1,
            euclideanGraph_immersion ((hv_sm_min z hz).1.differentiableAt (by simp))⟩)
          h0_in
          ((euclideanGraph_zero_mean_curvature_iff ((hv_sm_min 0 h0_in).1.of_le (by norm_num))).mpr
            (hv_sm_min 0 h0_in).2.1)
          zero_lt_one (-c0)
        have hfun_eq : (fun t => (1 : ℝ) • (euclideanGraph v t - (-c0))) = fun t => c0 + euclideanGraph v t := by
          funext t; simp [add_comm]
        rw [hfun_eq, div_one] at hdil
        exact hdil
      rw [hcurv_eq]
      have hvc_eq : 4194304 * (8 * τ₁ * r) / (r / 4) ^ 2 = (2 ^ 29 : ℝ) * τ₁ / r := by field_simp; ring
      rw [hvc_eq] at hvc
      have hsqrt2 : Real.sqrt 2 ≤ 2 := by
        rw [Real.sqrt_le_iff]; norm_num
      have hcurv_nn : 0 ≤ chartCurvatureScale (euclideanGraph v) 0 := by
        unfold chartCurvatureScale; exact Real.sqrt_nonneg _
      have hprod1 : chartCurvatureScale (euclideanGraph v) 0 * r ≤ (2 ^ 29 : ℝ) * τ₁ :=
        (le_div_iff₀ hr_pos).mp hvc
      have hτe : (2 ^ 30 : ℝ) * τ₁ ≤ ε := hτ₁_small.trans (min_le_left _ _)
      have hprod2 : Real.sqrt 2 * (chartCurvatureScale (euclideanGraph v) 0 * r) ≤ 2 * ((2 ^ 29 : ℝ) * τ₁) :=
        mul_le_mul hsqrt2 hprod1 (mul_nonneg hcurv_nn hr_pos.le) (by norm_num)
      linarith only [hprod2, hτe, show Real.sqrt 2 * chartCurvatureScale (euclideanGraph v) 0 * r =
        Real.sqrt 2 * (chartCurvatureScale (euclideanGraph v) 0 * r) by ring]
    exact ⟨hgrad_w, hcurv_w⟩
  -- Strict sheet decrease of `u_ext` on `S_out` → immediate `InjOn Ψ_ext S_out`!
  have hΨ_inj : InjOn Ψ_ext S_out := by
    intro w₁ hw₁ w₂ hw₂ hΨeq
    have hexp_eq : Complex.exp w₁ = Complex.exp w₂ := by
      have h1 := hΨ_graph w₁ (hSout_sub hw₁)
      have h2 := hΨ_graph w₂ (hSout_sub hw₂)
      rw [hΨeq] at h1
      have hlg := h1.symm.trans h2
      apply Complex.ext
      · exact congrFun hlg 0
      · exact congrFun hlg 1
    rw [Complex.exp_eq_exp_iff_exists_int] at hexp_eq
    obtain ⟨k, hk⟩ := hexp_eq
    have hu_eq : u_ext w₁ = u_ext w₂ := congrArg (fun m => Y m 2) hΨeq
    have hstep_dec : ∀ w ∈ S_band, w + logarithmicGraphStep ∈ S_band →
        u_ext (w + logarithmicGraphStep) < u_ext w := fun w hw hw' =>
      (hΨ_sand _ hw').2.trans (hΨ_sand w hw).1
    have hiter_dec : ∀ m : ℕ, 1 ≤ m → ∀ w ∈ S_band,
        w + (m : ℂ) * logarithmicGraphStep ∈ S_band →
        u_ext (w + (m : ℂ) * logarithmicGraphStep) < u_ext w := by
      intro m hm
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm
      induction j with
      | zero =>
        intro w hw hw'
        simpa using hstep_dec w hw (by simpa using hw')
      | succ j ih =>
        intro w hw hw'
        have hmid_mem : w + ((j + 1 : ℕ) : ℂ) * logarithmicGraphStep ∈ S_band := by
          have hre : (w + ((j + 1 : ℕ) : ℂ) * logarithmicGraphStep).re = w.re := by
            simp [logarithmicGraphStep]
          have him : (w + ((j + 1 : ℕ) : ℂ) * logarithmicGraphStep).im =
              w.im + ((j + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
            simp [logarithmicGraphStep]
          have him' : (w + ((j + 1 + 1 : ℕ) : ℂ) * logarithmicGraphStep).im =
              w.im + (((j + 1 : ℕ) : ℝ) + 1) * (2 * Real.pi) := by
            simp [logarithmicGraphStep]
          have hj0 : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
          have h2 := hw'.2.2.2; rw [him'] at h2
          exact ⟨by rw [hre]; exact hw.1, by rw [hre]; exact hw.2.1,
            by rw [him]; nlinarith only [hw.2.2.1, hj0, hpi],
            by rw [him]; nlinarith only [h2, hpi]⟩
        have h1 := ih (Nat.succ_pos j) w hw hmid_mem
        have hstep_eq : w + ((j + 1 + 1 : ℕ) : ℂ) * logarithmicGraphStep =
            (w + ((j + 1 : ℕ) : ℂ) * logarithmicGraphStep) + logarithmicGraphStep := by
          push_cast; ring
        rw [hstep_eq] at hw' ⊢
        exact (hstep_dec _ hmid_mem hw').trans h1
    rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
    · obtain ⟨m, hm_eq⟩ := Int.exists_eq_neg_ofNat (le_of_lt hk_neg)
      have hm1 : 1 ≤ m := by omega
      have hw2_eq : w₂ = w₁ + (m : ℂ) * logarithmicGraphStep := by
        rw [hk, hm_eq]; unfold logarithmicGraphStep; push_cast; ring
      rw [hw2_eq] at hw₂ hu_eq
      exact absurd hu_eq.symm (ne_of_lt (hiter_dec m hm1 w₁ (hSout_sub hw₁) (hSout_sub hw₂)))
    · simpa using hk
    · obtain ⟨m, hm_eq⟩ := Int.eq_ofNat_of_zero_le (le_of_lt hk_pos)
      have hm1 : 1 ≤ m := by omega
      have hw1_eq : w₁ = w₂ + (m : ℂ) * logarithmicGraphStep := by
        rw [hk, hm_eq]; unfold logarithmicGraphStep; push_cast; ring
      rw [hw1_eq] at hw₁ hu_eq
      exact absurd hu_eq (ne_of_lt (hiter_dec m hm1 w₂ (hSout_sub hw₂) (hSout_sub hw₁)))
  -- Package `AlmostFlatMultigraph` + overlap uniqueness!
  refine ⟨Ψ_ext, u_ext,
    { orthogonal := fun _ _ => rfl
      continuous := hΨ_cont.mono hSout_sub
      graph := fun w hw => hΨ_graph w (hSout_sub hw)
      smooth := fun w hw => hu_sm w (hSout_sub hw)
      minimal := fun w hw => (hu_min_curv w (hSout_sub hw)).1
      gradient := fun w hw => (hgrad_curv_out w hw).1
      curvature := fun w hw => (hgrad_curv_out w hw).2 },
    fun w hw => hΨ_U w (hSout_sub hw), hΨ_inj, fun w hw => hΨ_sand w (hSout_sub hw), ?_⟩
  -- Overlap uniqueness against any initial multigraph `(Ψ_g, u_g)` trapped in the band!
  intro r_ov Ψ_g u_g hrov_lo hrov_hi hseed_ov hΨg_seed hΨg_cont hΨg_spec w hw_ov
  let S_ov : Set ℂ := almostFlatLogRegion (2 * r_in) r_ov (α_Γ + Real.pi / 2) N
  have hSov_sub_out : S_ov ⊆ S_out := fun z hz =>
    ⟨hz.1, hz.2.1.trans_le (Real.log_le_log (by linarith only [hr_in, hrov_lo]) hrov_hi),
     hz.2.2.1, hz.2.2.2⟩
  have hSov_sub : S_ov ⊆ S_band := hSov_sub_out.trans hSout_sub
  let Φ_g : ℂ → E_sub := fun z =>
    if hz : z ∈ S_ov then
      have hsp := hΨg_spec z hz
      have hpr : spatialGraphProjection 0 1 (Y (Ψ_g z)) = Complex.exp z := by
        rw [hsp.2.1]
        apply Complex.ext
        · simp [spatialGraphProjection, Complex.equivRealProdCLM_symm_apply, logarithmicGraph]
        · simp [spatialGraphProjection, Complex.equivRealProdCLM_symm_apply, logarithmicGraph]
      have hY2 : Y (Ψ_g z) 2 = u_g z := by rw [hsp.2.1]; rfl
      ⟨(Ψ_g z, z), hsp.1, hSov_sub hz, hpr, hY2 ▸ hsp.2.2.1, hY2 ▸ hsp.2.2.2⟩
    else x_seed
  have hΦg_val : ∀ z ∈ S_ov, (Φ_g z).1 = (Ψ_g z, z) := fun z hz => by
    dsimp only [Φ_g]; split_ifs; rfl
  have hΦg_cont : ContinuousOn Φ_g S_ov := by
    have h1 : ContinuousOn (fun z => (Φ_g z).1) S_ov :=
      (hΨg_cont.prodMk continuousOn_id).congr (fun z hz => hΦg_val z hz)
    exact continuousOn_iff_continuous_domRestrict.mpr
      (Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp h1) _)
  have hΦglob_cont : ContinuousOn Φ_glob S_ov := fun z hz => by
    obtain ⟨δ, hδ, σ, _, hσc, _, hEq⟩ := hΦ_loc_eq z (hSov_sub hz)
    have h1 : ContinuousAt σ z := hσc.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hδ))
    have hger : Φ_glob =ᶠ[𝓝 z] σ := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ)] with x hx; exact hEq x hx
    exact (h1.congr hger.symm).continuousWithinAt
  have hSov_conv : Convex ℝ S_ov := by
    intro x hx y hy a b ha hb hab
    have hre : (a • x + b • y).re = a * x.re + b * y.re := by
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
    have him : (a • x + b • y).im = a * x.im + b * y.im := by
      simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hre]
      rcases eq_or_lt_of_le ha with rfl | ha'
      · simp at hab; subst hab; simpa using hy.1
      · have h1 := mul_lt_mul_of_pos_left hx.1 ha'
        have h2 := mul_le_mul_of_nonneg_left hy.1.le hb
        have h3 : a * Real.log (2 * r_in) + b * Real.log (2 * r_in) = Real.log (2 * r_in) := by
          rw [← add_mul, hab, one_mul]
        linarith only [h1, h2, h3]
    · rw [hre]
      rcases eq_or_lt_of_le ha with rfl | ha'
      · simp at hab; subst hab; simpa using hy.2.1
      · have h1 := mul_lt_mul_of_pos_left hx.2.1 ha'
        have h2 := mul_le_mul_of_nonneg_left hy.2.1.le hb
        have h3 : a * Real.log r_ov + b * Real.log r_ov = Real.log r_ov := by
          rw [← add_mul, hab, one_mul]
        linarith only [h1, h2, h3]
    · rw [him]
      rcases eq_or_lt_of_le ha with rfl | ha'
      · simp at hab; subst hab; simpa using hy.2.2.1
      · have h1 := mul_lt_mul_of_pos_left hx.2.2.1 ha'
        have h2 := mul_le_mul_of_nonneg_left hy.2.2.1.le hb
        have h3 : a * (α_Γ + Real.pi / 2) + b * (α_Γ + Real.pi / 2) = α_Γ + Real.pi / 2 := by
          rw [← add_mul, hab, one_mul]
        linarith only [h1, h2, h3]
    · rw [him]
      rcases eq_or_lt_of_le ha with rfl | ha'
      · simp at hab; subst hab; simpa using hy.2.2.2
      · have h1 := mul_lt_mul_of_pos_left hx.2.2.2 ha'
        have h2 := mul_le_mul_of_nonneg_left hy.2.2.2.le hb
        have h3 : a * (α_Γ + Real.pi / 2 + 2 * Real.pi * (N : ℝ)) +
            b * (α_Γ + Real.pi / 2 + 2 * Real.pi * (N : ℝ)) =
            α_Γ + Real.pi / 2 + 2 * Real.pi * (N : ℝ) := by
          rw [← add_mul, hab, one_mul]
        linarith only [h1, h2, h3]
  have hΦ_eq_Φg : Φ_glob w = Φ_g w :=
    lift_eqOn_of_isPreconnected (π := proj) hSov_conv.isPreconnected hΦglob_cont hΦg_cont
      (fun z hz => by
        rw [hΦ_proj z (hSov_sub hz)]
        dsimp only [proj]; rw [hΦg_val z hz])
      (fun z _ => by
        obtain ⟨δ, hδ, σ, hσ0, _, _, hσp, _⟩ := hloc_sec (Φ_glob z)
        have := (hσp (proj (Φ_glob z)) (mem_ball_self hδ)).2
        rwa [hσ0] at this)
      hseed_ov
      (by
        rw [hΦ_seed]
        apply Subtype.ext; rw [hΦg_val w_seed hseed_ov, hΨg_seed])
      hw_ov
  have hΨ_eq : Ψ_ext w = Ψ_g w := by
    have := congrArg (fun x : E_sub => x.1.1) hΦ_eq_Φg
    rwa [hΦg_val w hw_ov] at this
  refine ⟨hΨ_eq, ?_⟩
  dsimp only [u_ext]
  rw [hΨ_eq, (hΨg_spec w hw_ov).2.1]
  rfl

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_minimal_graph_small_osc_grad
#print axioms TwoAxisHelicoid.cm1_minimal_graph_small_osc_grad_and_curv
#print axioms TwoAxisHelicoid.cm1_band_lift_almostFlatMultigraph
