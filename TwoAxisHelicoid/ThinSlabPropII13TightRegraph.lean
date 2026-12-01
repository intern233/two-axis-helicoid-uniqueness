import TwoAxisHelicoid.ThinSlabStackingAux
import TwoAxisHelicoid.ThinSlabPropII13B2s

/-!
# Frame verticality and tight horizontal re-graphing for CM IV Prop II.1.3 nesting

Provides two self-contained geometric ingredients for `ThinSlabPropII13StepOrder` and
`ThinSlabPropII13`:

1. `thinSlab_frame_almost_vertical`: semicircle angular MVT + slab bound yields
   `‖π_{xy}(g.T ![0, 0, 1])‖ ≤ 1 / 2000` whenever `ε ≤ 1 / 10000` and
   `β₀ * r ≤ (1 / (16000 * C₂)) * R_loc`.
2. `ThinSlabTightHorizData` & `thinSlab_regraph_horizontal_tight`: tight horizontal re-graphing
   of any `AlmostFlatMultigraph` onto `((25 / 24) * ρ₁, (24 / 25) * ρ₂)` with angular margin
   only `1 / 10` rad, including `w_map_inner`, `surj_on_inner`, and half-plane sheet extraction
   `thinSlab_tight_horiz_sheet_on_halfplane`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Metric Matrix Topology Filter Function
open scoped Matrix RealInnerProductSpace ContDiff Manifold ENNReal

/-! ## 1. Semicircle MVT frame verticality bound -/

/-- Under `ε ≤ 1 / 10000` and `β₀ * r ≤ (1 / (16000 * C₂)) * R_loc`, any `ThinSlabPairGraph`
frame has horizontal vertical-axis tilt `≤ 1 / 2000` (hence `< 1 / 1000` and `< 1 / 100`). -/
theorem thinSlab_frame_almost_vertical
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀)
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s)
    (hN : 24 ≤ N) (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 10000)
    (hC₂ : 8 ≤ C₂) (hscale : 8 * C₂ * thinSlabPropII13C0 * s < R_loc)
    (hβ : β₀ * r ≤ (1 / (16000 * C₂)) * R_loc)
    (g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃) :
    Real.sqrt ((g.T ![0, 0, 1] 0) ^ 2 + (g.T ![0, 0, 1] 1) ^ 2) ≤ 1 / 2000 := by
  have hs_pos : 0 < s := hp.s_pos
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have hs_out : 100 * s < R_loc / (2 * C₂) := by
    have h1 : 8 * C₂ * 100 * s ≤ 8 * C₂ * thinSlabPropII13C0 * s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left thinSlabPropII13C0_ge_100 (by positivity)) hs_pos.le
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)]
    nlinarith only [h1.trans_lt hscale, hC₂_pos, hs_pos]
  set ρ : ℝ := R_loc / (4 * C₂)
  have hρ_gt : 50 * s < ρ := by
    dsimp only [ρ]; linarith only [hs_out, show R_loc / (2 * C₂) = 2 * (R_loc / (4 * C₂)) by ring]
  have hρ_pos : 0 < ρ := by linarith only [hρ_gt, hs_pos]
  have hρ_lt : ρ < R_loc / (2 * C₂) := by
    dsimp only [ρ]; linarith only [hρ_pos, show R_loc / (2 * C₂) = 2 * (R_loc / (4 * C₂)) by ring]
  set a : Fin 3 → ℝ := g.T ![0, 0, 1]
  set a_h : ℂ := ⟨a 0, a 1⟩
  have hah_norm : ‖a_h‖ = Real.sqrt (a 0 ^ 2 + a 1 ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]; simp [a_h, sq]
  rw [← hah_norm]
  by_cases hah0 : ‖a_h‖ = 0
  · rw [hah0]; norm_num
  have hah_pos : 0 < ‖a_h‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hah0)
  have ha_unit : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1 := by
    have h1 := g.mg.orthogonal ![0, 0, 1] ![0, 0, 1]
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h1
    change a 0 * a 0 + a 1 * a 1 + a 2 * a 2 = 0 * 0 + 0 * 0 + 1 * 1 at h1
    nlinarith only [h1]
  have ha2_le : |a 2| ≤ 1 :=
    abs_le_of_sq_le_sq (by nlinarith only [ha_unit, sq_nonneg (a 0), sq_nonneg (a 1)]) zero_le_one
  set u_dir : ℂ := a_h / (‖a_h‖ : ℂ)
  have hu_norm : ‖u_dir‖ = 1 := by
    dsimp only [u_dir]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hah_pos.le, div_self hah_pos.ne']
  obtain ⟨θ₀, hθ₀_ge, hθ₀_lt, hθ₀_exp⟩ := thin_slab_exists_angle_in_band (g.α + 1) hu_norm
  have hN_real : (24 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hdom_arc : ∀ θ ∈ Icc θ₀ (θ₀ + Real.pi),
      (Real.log ρ : ℂ) + (θ : ℂ) * I ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N := by
    intro θ hθ
    exact ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [hρ_gt, hs_pos]),
      by simp; exact Real.log_lt_log hρ_pos hρ_lt,
      by simp; linarith only [hθ.1, hθ₀_ge],
      by simp; nlinarith only [hθ.2, hθ₀_lt, hN_real, Real.pi_pos, Real.pi_gt_three]⟩
  have hlip : ∀ θ ∈ Icc θ₀ (θ₀ + Real.pi),
      DifferentiableAt ℝ (fun t : ℝ => g.u ((Real.log ρ : ℂ) + (t : ℂ) * I)) θ ∧
      ‖deriv (fun t : ℝ => g.u ((Real.log ρ : ℂ) + (t : ℂ) * I)) θ‖ ≤ ε * ρ := by
    intro θ hθ
    have htd := hdom_arc θ hθ
    have hdu : DifferentiableAt ℝ g.u ((Real.log ρ : ℂ) + (θ : ℂ) * I) :=
      (g.mg.smooth _ htd).differentiableAt (by simp)
    have hγd : HasDerivAt (fun t : ℝ => (Real.log ρ : ℂ) + (t : ℂ) * I) I θ := by
      simpa using ((hasDerivAt_id θ).ofReal_comp.mul_const I).const_add (Real.log ρ : ℂ)
    have hc : HasDerivAt (fun t : ℝ => g.u ((Real.log ρ : ℂ) + (t : ℂ) * I))
        ((fderiv ℝ g.u ((Real.log ρ : ℂ) + (θ : ℂ) * I)) I) θ :=
      hdu.hasFDerivAt.comp_hasDerivAt θ hγd
    refine ⟨hc.differentiableAt, ?_⟩
    rw [Real.norm_eq_abs, hc.deriv]
    have hgrad := g.mg.gradient _ htd
    have hre : ((Real.log ρ : ℂ) + (θ : ℂ) * I).re = Real.log ρ := by simp
    rw [hre, show 2 * Real.log ρ = Real.log (ρ ^ 2) by rw [Real.log_pow]; ring,
      Real.exp_log (sq_pos_of_pos hρ_pos)] at hgrad
    have hsq : |fderiv ℝ g.u ((Real.log ρ : ℂ) + (θ : ℂ) * I) I| ^ 2 ≤ (ε * ρ) ^ 2 := by
      rw [sq_abs]; nlinarith only [hgrad, sq_nonneg (fderiv ℝ g.u ((Real.log ρ : ℂ) + (θ : ℂ) * I) 1)]
    exact le_of_sq_le_sq hsq (by positivity)
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun θ hθ => (hlip θ hθ).1) (fun θ hθ => (hlip θ hθ).2) (convex_Icc _ _)
    (left_mem_Icc.mpr (by linarith only [Real.pi_pos]))
    (right_mem_Icc.mpr (by linarith only [Real.pi_pos]))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, show θ₀ + Real.pi - θ₀ = Real.pi by ring,
    abs_of_pos Real.pi_pos] at hmvt
  set w_pos : ℂ := (Real.log ρ : ℂ) + (θ₀ : ℂ) * I
  set w_neg : ℂ := (Real.log ρ : ℂ) + ((θ₀ + Real.pi : ℝ) : ℂ) * I
  have hw_pos : w_pos ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N :=
    hdom_arc θ₀ (left_mem_Icc.mpr (by linarith only [Real.pi_pos]))
  have hw_neg : w_neg ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N :=
    hdom_arc (θ₀ + Real.pi) (right_mem_Icc.mpr (by linarith only [Real.pi_pos]))
  have hY2_eq : ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N,
      Y (g.Ψ w) 2 - Y y 2 = (exp w).re * a 0 + (exp w).im * a 1 + g.u w * a 2 := by
    intro w hw
    have hdot : (Y (g.Ψ w) - Y y) ⬝ᵥ ![0, 0, 1] = g.T (Y (g.Ψ w) - Y y) ⬝ᵥ a :=
      (g.mg.orthogonal _ _).symm
    rw [g.mg.graph w hw] at hdot
    simp only [dotProduct, Fin.sum_univ_three, Pi.sub_apply, logarithmicGraph,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, mul_zero, mul_one, zero_add] at hdot
    exact hdot
  have hexp_pos : exp w_pos = (ρ : ℂ) * u_dir := by
    dsimp only [w_pos]; rw [exp_add, ← Complex.ofReal_exp, Real.exp_log hρ_pos, hθ₀_exp]
  have hexp_neg : exp w_neg = -((ρ : ℂ) * u_dir) := by
    dsimp only [w_neg]
    rw [show ((θ₀ + Real.pi : ℝ) : ℂ) * I = (θ₀ : ℂ) * I + (Real.pi : ℂ) * I by push_cast; ring,
      ← add_assoc, exp_add, Complex.exp_pi_mul_I, mul_neg_one, ← hexp_pos]
  have hdot_u : u_dir.re * a 0 + u_dir.im * a 1 = ‖a_h‖ := by
    have hre : u_dir.re = a 0 / ‖a_h‖ := by simp [u_dir, a_h, Complex.div_ofReal_re]
    have him : u_dir.im = a 1 / ‖a_h‖ := by simp [u_dir, a_h, Complex.div_ofReal_im]
    have hsq : a 0 ^ 2 + a 1 ^ 2 = ‖a_h‖ ^ 2 := by
      rw [hah_norm, Real.sq_sqrt (by positivity)]
    rw [hre, him]; field_simp [hah_pos.ne']; linarith only [hsq]
  have hterm_pos : (exp w_pos).re * a 0 + (exp w_pos).im * a 1 = ρ * ‖a_h‖ := by
    rw [hexp_pos]; simp only [mul_re, mul_im, ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero]
    rw [← hdot_u]; ring
  have hterm_neg : (exp w_neg).re * a 0 + (exp w_neg).im * a 1 = -(ρ * ‖a_h‖) := by
    rw [hexp_neg]; simp only [neg_re, neg_im, mul_re, mul_im, ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero]
    rw [← hdot_u]; ring
  have hdiff : Y (g.Ψ w_pos) 2 - Y (g.Ψ w_neg) 2 = 2 * ρ * ‖a_h‖ + (g.u w_pos - g.u w_neg) * a 2 := by
    have h1 := hY2_eq w_pos hw_pos
    have h2 := hY2_eq w_neg hw_neg
    rw [hterm_pos] at h1; rw [hterm_neg] at h2
    linarith only [h1, h2]
  have hslab_pos : |Y (g.Ψ w_pos) 2| ≤ β₀ * r :=
    d.slab (g.Ψ w_pos) (subset_closure (connectedComponentIn_subset _ _ (g.mapsTo_comp w_pos hw_pos)).1)
  have hslab_neg : |Y (g.Ψ w_neg) 2| ≤ β₀ * r :=
    d.slab (g.Ψ w_neg) (subset_closure (connectedComponentIn_subset _ _ (g.mapsTo_comp w_neg hw_neg)).1)
  have hYdiff_le : |Y (g.Ψ w_pos) 2 - Y (g.Ψ w_neg) 2| ≤ (1 / 2000 : ℝ) * ρ := by
    have h1 := abs_sub (Y (g.Ψ w_pos) 2) (Y (g.Ψ w_neg) 2)
    have h2 : 2 * ((1 / (16000 * C₂)) * R_loc) = (1 / 2000 : ℝ) * ρ := by
      dsimp only [ρ]; field_simp [hC₂_pos.ne']; ring
    linarith only [h1, hslab_pos, hslab_neg, hβ, h2]
  have hudiff_le : |(g.u w_pos - g.u w_neg) * a 2| ≤ (4 / 10000 : ℝ) * ρ := by
    rw [abs_mul, abs_sub_comm]
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have hm1 : |g.u w_neg - g.u w_pos| ≤ (4 / 10000 : ℝ) * ρ := by
      have h1 : ε * ρ * Real.pi ≤ (1 / 10000 : ℝ) * ρ * 4 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hε_le hρ_pos.le) hpi4.le Real.pi_pos.le (by positivity)
      linarith only [hmvt, h1]
    nlinarith only [hm1, ha2_le, abs_nonneg (g.u w_neg - g.u w_pos), abs_nonneg (a 2), hρ_pos]
  have h2ρ : 2 * ρ * ‖a_h‖ ≤ (9 / 10000 : ℝ) * ρ := by
    have h1 := (abs_le.mp hYdiff_le).2
    have h2 := (abs_le.mp hudiff_le).1
    linarith only [hdiff, h1, h2]
  nlinarith only [h2ρ, hρ_pos]

/-! ## 2. Tight horizontal re-graphing on `((25 / 24) * ρ₁, (24 / 25) * ρ₂)` -/

/-- Tight Banach fixed-point inversion of `F(w) = w + i θ₀ + h(w)` on
`(log ((25/24) ρ₁), log ((24/25) ρ₂)) × (α + θ₀ + 1/10, α + θ₀ + 2π N - 1/10)`. -/
private theorem thinSlab_log_contraction_inverse_tight {h : ℂ → ℂ} {ρ₁ ρ₂ α θ₀ η : ℝ} {N : ℕ}
    (_hη0 : 0 ≤ η) (hη : η ≤ 1 / 1000) (hρ₁ : 0 < ρ₁) (hρ₁₂ : (25 / 24 : ℝ) * ρ₁ < (24 / 25 : ℝ) * ρ₂)
    (hN : 2 ≤ N)
    (hh_norm : ∀ w ∈ almostFlatLogRegion ρ₁ ρ₂ α N, ‖h w‖ ≤ 10 * η)
    (hh_sm : ∀ w ∈ almostFlatLogRegion ρ₁ ρ₂ α N, ContDiffAt ℝ ∞ h w)
    (hh_df : ∀ w ∈ almostFlatLogRegion ρ₁ ρ₂ α N, ‖fderiv ℝ h w‖ ≤ 1 / 50) :
    let Ω_h := {ξ : ℂ | Real.log ((25 / 24 : ℝ) * ρ₁) < ξ.re ∧ ξ.re < Real.log ((24 / 25 : ℝ) * ρ₂) ∧
      α + θ₀ + 1 / 10 < ξ.im ∧ ξ.im < α + θ₀ + 2 * Real.pi * (N : ℝ) - 1 / 10}
    ∃ w_map : ℂ → ℂ,
      MapsTo w_map Ω_h (almostFlatLogRegion ρ₁ ρ₂ α N) ∧
      (∀ ξ ∈ Ω_h, w_map ξ + (θ₀ : ℂ) * I + h (w_map ξ) = ξ) ∧
      (∀ ξ ∈ Ω_h, ‖w_map ξ - (ξ - (θ₀ : ℂ) * I)‖ ≤ 10 * η) ∧
      (∀ ξ ∈ Ω_h, ContDiffAt ℝ ∞ w_map ξ) ∧
      (∀ w ∈ almostFlatLogRegion ((11 / 10 : ℝ) * ρ₁) ((9 / 10 : ℝ) * ρ₂) (α + Real.pi) (N - 1),
        ∃ ξ ∈ Ω_h, w_map ξ = w) := by
  classical
  intro Ω_h
  have hρ₂_pos : 0 < ρ₂ := by nlinarith only [hρ₁, hρ₁₂]
  have hlog2524 : (1 / 25 : ℝ) ≤ Real.log (25 / 24 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 24 / 25)
    have h2 : Real.log (25 / 24 : ℝ) = -Real.log (24 / 25 : ℝ) := by
      rw [← Real.log_inv]; norm_num
    linarith only [h1, h2]
  have hΩ_open : IsOpen Ω_h :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        ((isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_lt Complex.continuous_im continuous_const)))
  have hball_sub (ξ : ℂ) (hξ : ξ ∈ Ω_h) :
      closedBall (ξ - (θ₀ : ℂ) * I) (1 / 50) ⊆ almostFlatLogRegion ρ₁ ρ₂ α N := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    have hre := abs_le.mp ((abs_re_le_norm _).trans hw)
    have him := abs_le.mp ((abs_im_le_norm _).trans hw)
    simp only [sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im,
      mul_zero, mul_one, sub_zero, add_zero] at hre him
    have hlog_l : Real.log ((25 / 24 : ℝ) * ρ₁) = Real.log (25 / 24 : ℝ) + Real.log ρ₁ :=
      Real.log_mul (by norm_num) hρ₁.ne'
    have hlog_u : Real.log ((24 / 25 : ℝ) * ρ₂) = Real.log ρ₂ - Real.log (25 / 24 : ℝ) := by
      rw [show (24 / 25 : ℝ) * ρ₂ = ρ₂ / (25 / 24 : ℝ) by ring, Real.log_div hρ₂_pos.ne' (by norm_num)]
    exact ⟨by linarith only [hξ.1, hlog_l, hlog2524, hre.1],
      by linarith only [hξ.2.1, hlog_u, hlog2524, hre.2],
      by linarith only [hξ.2.2.1, him.1],
      by linarith only [hξ.2.2.2, him.2]⟩
  have hh_lip (ξ : ℂ) (hξ : ξ ∈ Ω_h) :
      LipschitzOnWith (1 / 50 : NNReal) h (closedBall (ξ - (θ₀ : ℂ) * I) (1 / 50)) :=
    Convex.lipschitzOnWith_of_nnnorm_fderiv_le
      (fun w hw => (hh_sm w (hball_sub ξ hξ hw)).differentiableAt (by simp))
      (fun w hw => by rw [← NNReal.coe_le_coe, coe_nnnorm]; exact hh_df w (hball_sub ξ hξ hw))
      (convex_closedBall _ _)
  have hexists (ξ : ℂ) (hξ : ξ ∈ Ω_h) :
      ∃ w ∈ closedBall (ξ - (θ₀ : ℂ) * I) (1 / 50), w + (θ₀ : ℂ) * I + h w = ξ := by
    let B := closedBall (ξ - (θ₀ : ℂ) * I) (1 / 50)
    let instCompleteB : CompleteSpace B := isClosed_closedBall.completeSpace_coe
    let x0 : B := ⟨ξ - (θ₀ : ℂ) * I, mem_closedBall_self (by norm_num)⟩
    let instNonemptyB : Nonempty B := ⟨x0⟩
    let Φ : B → B := fun w =>
      ⟨ξ - (θ₀ : ℂ) * I - h w.1, by
        rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]
        exact (hh_norm w.1 (hball_sub ξ hξ w.2)).trans (by linarith only [hη])⟩
    have hcontr : ContractingWith (1 / 50 : NNReal) Φ := by
      refine ⟨by norm_num, fun x y => ?_⟩
      change edist (ξ - (θ₀ : ℂ) * I - h x.1) (ξ - (θ₀ : ℂ) * I - h y.1) ≤ (1 / 50 : NNReal) * edist x.1 y.1
      rw [edist_sub_left]; exact hh_lip ξ hξ x.2 y.2
    let w_fix : B := hcontr.fixedPoint Φ
    refine ⟨w_fix.1, w_fix.2, ?_⟩
    have hval : ξ - (θ₀ : ℂ) * I - h w_fix.1 = w_fix.1 := congrArg Subtype.val hcontr.fixedPoint_isFixedPt
    linear_combination -hval
  let w_map : ℂ → ℂ := fun ξ => if hξ : ξ ∈ Ω_h then Classical.choose (hexists ξ hξ) else 0
  have hw_ball (ξ : ℂ) (hξ : ξ ∈ Ω_h) : w_map ξ ∈ closedBall (ξ - (θ₀ : ℂ) * I) (1 / 50) := by
    simp only [w_map, dite_eq_left, hξ]; exact (Classical.choose_spec (hexists ξ hξ)).1
  have hw_F (ξ : ℂ) (hξ : ξ ∈ Ω_h) : w_map ξ + (θ₀ : ℂ) * I + h (w_map ξ) = ξ := by
    simp only [w_map, dite_eq_left, hξ]; exact (Classical.choose_spec (hexists ξ hξ)).2
  have hw_mem (ξ : ℂ) (hξ : ξ ∈ Ω_h) : w_map ξ ∈ almostFlatLogRegion ρ₁ ρ₂ α N :=
    hball_sub ξ hξ (hw_ball ξ hξ)
  have hw_close (ξ : ℂ) (hξ : ξ ∈ Ω_h) : ‖w_map ξ - (ξ - (θ₀ : ℂ) * I)‖ ≤ 10 * η := by
    have hF := hw_F ξ hξ
    rw [show w_map ξ - (ξ - (θ₀ : ℂ) * I) = -h (w_map ξ) by linear_combination hF, norm_neg]
    exact hh_norm _ (hw_mem ξ hξ)
  have hw_unique (ξ : ℂ) (hξ : ξ ∈ Ω_h) (w : ℂ)
      (hw_b : w ∈ closedBall (ξ - (θ₀ : ℂ) * I) (1 / 50)) (hw_eq : w + (θ₀ : ℂ) * I + h w = ξ) :
      w_map ξ = w := by
    have hdiff : w_map ξ - w = -(h (w_map ξ) - h w) := by linear_combination hw_F ξ hξ - hw_eq
    have h1 : ‖w_map ξ - w‖ = ‖h (w_map ξ) - h w‖ := by rw [hdiff, norm_neg]
    have h2 : ‖h (w_map ξ) - h w‖ ≤ (1 / 50 : ℝ) * ‖w_map ξ - w‖ := by
      have hlip := (hh_lip ξ hξ).dist_le_mul (w_map ξ) (hw_ball ξ hξ) w hw_b
      simpa only [dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using hlip
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith only [h1, h2, norm_nonneg (w_map ξ - w)]))
  have hw_contAt (ξ : ℂ) (hξ : ξ ∈ Ω_h) : ContinuousAt w_map ξ := by
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hΩ_open ξ hξ
    set δ' := min δ (1 / 100)
    have hlip_loc : ∀ ξ' ∈ ball ξ δ', ‖w_map ξ' - w_map ξ‖ ≤ 2 * ‖ξ' - ξ‖ := by
      intro ξ' hξ'
      have hξ'_mem : ξ' ∈ Ω_h := hδ_sub (ball_subset_ball (min_le_left _ _) hξ')
      have hξ'_ball : w_map ξ' ∈ closedBall (ξ - (θ₀ : ℂ) * I) (1 / 50) := by
        rw [mem_closedBall, dist_eq_norm]
        have h1 := hw_close ξ' hξ'_mem
        have h2 : ‖ξ' - ξ‖ < 1 / 100 := by
          rw [← dist_eq_norm]; exact (mem_ball.mp hξ').trans_le (min_le_right _ _)
        have htri := norm_add_le (w_map ξ' - (ξ' - (θ₀ : ℂ) * I)) (ξ' - ξ)
        rw [show (w_map ξ' - (ξ' - (θ₀ : ℂ) * I)) + (ξ' - ξ) = w_map ξ' - (ξ - (θ₀ : ℂ) * I) by ring] at htri
        linarith only [htri, h1, h2, hη]
      have hdiff : w_map ξ' - w_map ξ = (ξ' - ξ) - (h (w_map ξ') - h (w_map ξ)) := by
        linear_combination hw_F ξ' hξ'_mem - hw_F ξ hξ
      have hh_diff : ‖h (w_map ξ') - h (w_map ξ)‖ ≤ (1 / 50 : ℝ) * ‖w_map ξ' - w_map ξ‖ := by
        have h1 := (hh_lip ξ hξ).dist_le_mul (w_map ξ') hξ'_ball (w_map ξ) (hw_ball ξ hξ)
        simpa only [dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using h1
      have htri : ‖w_map ξ' - w_map ξ‖ ≤ ‖ξ' - ξ‖ + ‖h (w_map ξ') - h (w_map ξ)‖ := by
        rw [hdiff]; exact norm_sub_le _ _
      linarith only [htri, hh_diff, norm_nonneg (ξ' - ξ)]
    rw [Metric.continuousAt_iff]
    intro r hr
    refine ⟨min δ' (r / 2), lt_min (lt_min hδ_pos (by norm_num)) (by positivity), fun ξ' hξ' => ?_⟩
    rw [dist_eq_norm] at hξ' ⊢
    have h1 := hlip_loc ξ' (mem_ball.mpr (by rw [dist_eq_norm]; exact lt_of_lt_of_le hξ' (min_le_left _ _)))
    have h2 : ‖ξ' - ξ‖ < r / 2 := lt_of_lt_of_le hξ' (min_le_right _ _)
    linarith only [h1, h2]
  have hw_sm (ξ : ℂ) (hξ : ξ ∈ Ω_h) : ContDiffAt ℝ ∞ w_map ξ := by
    let F : ℂ → ℂ := fun w => w + (θ₀ : ℂ) * I + h w
    have hF_sm : ContDiffAt ℝ ∞ F (w_map ξ) :=
      (contDiffAt_id.add contDiffAt_const).add (hh_sm _ (hw_mem ξ hξ))
    have hF_inj : Function.Injective (fderiv ℝ F (w_map ξ)) := by
      have hdh := (hh_sm _ (hw_mem ξ hξ)).differentiableAt (by simp)
      have hFd : HasFDerivAt F (ContinuousLinearMap.id ℝ ℂ + fderiv ℝ h (w_map ξ)) (w_map ξ) :=
        ((hasFDerivAt_id (w_map ξ)).add_const ((θ₀ : ℂ) * I)).fun_add hdh.hasFDerivAt
      rw [hFd.fderiv, injective_iff_map_eq_zero]
      intro d hd
      simp only [_root_.add_apply, ContinuousLinearMap.id_apply] at hd
      have hd_eq : d = -fderiv ℝ h (w_map ξ) d := eq_neg_of_add_eq_zero_left hd
      have h1 : ‖d‖ = ‖fderiv ℝ h (w_map ξ) d‖ := by
        calc ‖d‖ = ‖-fderiv ℝ h (w_map ξ) d‖ := congrArg norm hd_eq
          _ = ‖fderiv ℝ h (w_map ξ) d‖ := norm_neg _
      have h2 := (fderiv ℝ h (w_map ξ)).le_opNorm d
      have h3 := hh_df _ (hw_mem ξ hξ)
      have h4 : ‖d‖ ≤ (1 / 50 : ℝ) * ‖d‖ :=
        calc ‖d‖ = ‖fderiv ℝ h (w_map ξ) d‖ := h1
          _ ≤ ‖fderiv ℝ h (w_map ξ)‖ * ‖d‖ := h2
          _ ≤ (1 / 50 : ℝ) * ‖d‖ := mul_le_mul_of_nonneg_right h3 (norm_nonneg d)
      exact norm_le_zero_iff.mp (by linarith only [h4])
    have hgerm : F ∘ w_map =ᶠ[𝓝 ξ] id := by
      filter_upwards [hΩ_open.mem_nhds hξ] with ξ' hξ'
      exact hw_F ξ' hξ'
    exact contDiffAt_of_comp_immersion hF_sm hF_inj (hw_contAt ξ hξ)
      (contDiffAt_id.congr_of_eventuallyEq hgerm)
  have hsurj : ∀ w ∈ almostFlatLogRegion ((11 / 10 : ℝ) * ρ₁) ((9 / 10 : ℝ) * ρ₂) (α + Real.pi) (N - 1),
      ∃ ξ ∈ Ω_h, w_map ξ = w := by
    intro w hw
    have hNcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ N)
    have hw_full : w ∈ almostFlatLogRegion ρ₁ ρ₂ α N :=
      ⟨(Real.log_lt_log hρ₁ (by linarith only [hρ₁])).trans hw.1,
       hw.2.1.trans (Real.log_lt_log (by positivity) (by linarith only [hρ₂_pos])),
       by linarith only [hw.2.2.1, Real.pi_pos],
       by have h2 : w.im < α + Real.pi + 2 * Real.pi * ((N : ℝ) - 1) := by simpa [hNcast] using hw.2.2.2
          linarith only [h2, Real.pi_pos]⟩
    set ξ : ℂ := w + (θ₀ : ℂ) * I + h w
    have hhw : ‖h w‖ ≤ 10 * η := hh_norm w hw_full
    have hre_h := abs_le.mp ((abs_re_le_norm (h w)).trans hhw)
    have him_h := abs_le.mp ((abs_im_le_norm (h w)).trans hhw)
    have hlog_lo : Real.log (25 / 24 : ℝ) + 1 / 25 ≤ Real.log (11 / 10 : ℝ) := by
      have hdiv : Real.log (11 / 10 : ℝ) - Real.log (25 / 24 : ℝ) = Real.log (132 / 125 : ℝ) := by
        rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
      have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 125 / 132)
      have h3 : Real.log (132 / 125 : ℝ) = -Real.log (125 / 132 : ℝ) := by
        rw [← Real.log_inv]; norm_num
      linarith only [hdiv, h2, h3]
    have hlog_hi : Real.log (9 / 10 : ℝ) + 1 / 25 ≤ Real.log (24 / 25 : ℝ) := by
      have hdiv : Real.log (24 / 25 : ℝ) - Real.log (9 / 10 : ℝ) = Real.log (16 / 15 : ℝ) := by
        rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
      have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 15 / 16)
      have h3 : Real.log (16 / 15 : ℝ) = -Real.log (15 / 16 : ℝ) := by
        rw [← Real.log_inv]; norm_num
      linarith only [hdiv, h2, h3]
    have hξ_mem : ξ ∈ Ω_h := by
      have hξre : ξ.re = w.re + (h w).re := by simp [ξ]
      have hξim : ξ.im = w.im + θ₀ + (h w).im := by simp [ξ]
      have h1 : Real.log ((11 / 10 : ℝ) * ρ₁) = Real.log (11 / 10 : ℝ) + Real.log ρ₁ :=
        Real.log_mul (by norm_num) hρ₁.ne'
      have h2 : Real.log ((25 / 24 : ℝ) * ρ₁) = Real.log (25 / 24 : ℝ) + Real.log ρ₁ :=
        Real.log_mul (by norm_num) hρ₁.ne'
      have h3 : Real.log ((9 / 10 : ℝ) * ρ₂) = Real.log (9 / 10 : ℝ) + Real.log ρ₂ :=
        Real.log_mul (by norm_num) hρ₂_pos.ne'
      have h4 : Real.log ((24 / 25 : ℝ) * ρ₂) = Real.log (24 / 25 : ℝ) + Real.log ρ₂ :=
        Real.log_mul (by norm_num) hρ₂_pos.ne'
      have hw_hi : w.im < α + Real.pi + 2 * Real.pi * ((N : ℝ) - 1) := by simpa [hNcast] using hw.2.2.2
      refine ⟨by rw [hξre, h2]; linarith only [hw.1, h1, hlog_lo, hre_h.1, hη],
        by rw [hξre, h4]; linarith only [hw.2.1, h3, hlog_hi, hre_h.2, hη],
        by rw [hξim]; linarith only [hw.2.2.1, him_h.1, hη, Real.pi_gt_three],
        by rw [hξim]; linarith only [hw_hi, him_h.2, hη, Real.pi_gt_three]⟩
    refine ⟨ξ, hξ_mem, hw_unique ξ hξ_mem w ?_ rfl⟩
    rw [mem_closedBall, dist_eq_norm, show w - (ξ - (θ₀ : ℂ) * I) = -h w by dsimp only [ξ]; ring, norm_neg]
    exact hhw.trans (by linarith only [hη])
  exact ⟨w_map, hw_mem, hw_F, hw_close, hw_sm, hsurj⟩

/-- Tight horizontal re-graphing bundle on `((25 / 24) * ρ₁, (24 / 25) * ρ₂)` losing only `1 / 10` rad
at each angular end (so ALL interior turns, including `Ray₁_low` and `Ray₁_high`, stay strictly inside). -/
structure ThinSlabTightHorizData
    {M : Type} [TopologicalSpace M] {Y : M → Fin 3 → ℝ} {κ : M → ℝ}
    {y : M} {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} {Ψ : ℂ → M} {u : ℂ → ℝ}
    {ρ₁ ρ₂ α : ℝ} {N : ℕ} {ε : ℝ}
    (mg : AlmostFlatMultigraph (fun q => Y q - Y y) κ T Ψ u ρ₁ ρ₂ α N ε) where
  α_lo : ℝ
  α_hi : ℝ
  w_map : ℂ → ℂ
  u_h : ℂ → ℝ
  span_eq : α_hi - α_lo = 2 * Real.pi * (N : ℝ) - 1 / 5
  mapsTo_w : MapsTo w_map
    {ξ : ℂ | Real.log ((25 / 24 : ℝ) * ρ₁) < ξ.re ∧ ξ.re < Real.log ((24 / 25 : ℝ) * ρ₂) ∧
      α_lo < ξ.im ∧ ξ.im < α_hi}
    (almostFlatLogRegion ρ₁ ρ₂ α N)
  cont_Φ : ContinuousOn (Ψ ∘ w_map)
    {ξ : ℂ | Real.log ((25 / 24 : ℝ) * ρ₁) < ξ.re ∧ ξ.re < Real.log ((24 / 25 : ℝ) * ρ₂) ∧
      α_lo < ξ.im ∧ ξ.im < α_hi}
  smooth_u : ∀ ξ ∈ {ξ : ℂ | Real.log ((25 / 24 : ℝ) * ρ₁) < ξ.re ∧ ξ.re < Real.log ((24 / 25 : ℝ) * ρ₂) ∧
      α_lo < ξ.im ∧ ξ.im < α_hi}, ContDiffAt ℝ ∞ u_h ξ
  graph_h : ∀ ξ ∈ {ξ : ℂ | Real.log ((25 / 24 : ℝ) * ρ₁) < ξ.re ∧ ξ.re < Real.log ((24 / 25 : ℝ) * ρ₂) ∧
      α_lo < ξ.im ∧ ξ.im < α_hi},
    Y (Ψ (w_map ξ)) - Y y = logarithmicGraph u_h ξ
  re_close : ∀ ξ ∈ {ξ : ℂ | Real.log ((25 / 24 : ℝ) * ρ₁) < ξ.re ∧ ξ.re < Real.log ((24 / 25 : ℝ) * ρ₂) ∧
      α_lo < ξ.im ∧ ξ.im < α_hi},
    |(w_map ξ).re - ξ.re| ≤ 1 / 100
  w_map_inner4 : ∀ ξ ∈ {ξ : ℂ | Real.log ((25 / 24 : ℝ) * ρ₁) < ξ.re ∧ ξ.re < Real.log ((24 / 25 : ℝ) * ρ₂) ∧
      α_lo < ξ.im ∧ ξ.im < α_hi},
    α_lo + 4 * Real.pi ≤ ξ.im → ξ.im ≤ α_hi - 4 * Real.pi →
    w_map ξ ∈ almostFlatLogRegion ρ₁ ρ₂ (α + 4 * Real.pi) (N - 4)
  surj_inner : ∀ w ∈ almostFlatLogRegion ((11 / 10 : ℝ) * ρ₁) ((9 / 10 : ℝ) * ρ₂) (α + Real.pi) (N - 1),
    ∃ ξ ∈ {ξ : ℂ | Real.log ((25 / 24 : ℝ) * ρ₁) < ξ.re ∧ ξ.re < Real.log ((24 / 25 : ℝ) * ρ₂) ∧
      α_lo < ξ.im ∧ ξ.im < α_hi},
      w_map ξ = w
  surj_inner2 : ∀ w : ℂ,
    Real.log ((11 / 10 : ℝ) * ρ₁) < w.re → w.re < Real.log ((9 / 10 : ℝ) * ρ₂) →
    α + 3 * Real.pi / 2 ≤ w.im → w.im ≤ α + 2 * Real.pi * (N : ℝ) - 3 * Real.pi / 2 →
    ∃ ξ ∈ {ξ : ℂ | Real.log ((25 / 24 : ℝ) * ρ₁) < ξ.re ∧ ξ.re < Real.log ((24 / 25 : ℝ) * ρ₂) ∧
      α_lo + Real.pi < ξ.im ∧ ξ.im < α_hi - Real.pi},
      w_map ξ = w

private theorem thinSlab_regraph_tight_pos_det
    {M : Type} [TopologicalSpace M] {Y : M → Fin 3 → ℝ} {κ : M → ℝ}
    {y : M} {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} {Ψ : ℂ → M} {u : ℂ → ℝ}
    {ρ₁ ρ₂ α : ℝ} {N : ℕ} {ε η : ℝ}
    (mg : AlmostFlatMultigraph (fun q => Y q - Y y) κ T Ψ u ρ₁ ρ₂ α N ε)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 1000) (hη0 : 0 ≤ η) (hη : η ≤ 1 / 1000)
    (htilt : Real.sqrt ((T ![0, 0, 1] 0) ^ 2 + (T ![0, 0, 1] 1) ^ 2) ≤ η)
    (hdet : 0 < (spatialGraphProjection 0 1 (T.symm ![1, 0, 0])).re *
        (spatialGraphProjection 0 1 (T.symm ![0, 1, 0])).im -
      (spatialGraphProjection 0 1 (T.symm ![1, 0, 0])).im *
        (spatialGraphProjection 0 1 (T.symm ![0, 1, 0])).re)
    (hρ₁ : 0 < ρ₁) (hρ₁₂ : (25 / 24 : ℝ) * ρ₁ < (24 / 25 : ℝ) * ρ₂) (hN : 6 ≤ N)
    (hheight : ∀ w ∈ almostFlatLogRegion ρ₁ ρ₂ α N, |u w| ≤ 4 * Real.exp w.re) :
    Nonempty (ThinSlabTightHorizData mg) := by
  set a₀ := spatialGraphProjection 0 1 (T.symm ![1, 0, 0])
  set a₁ := spatialGraphProjection 0 1 (T.symm ![0, 1, 0])
  set b := spatialGraphProjection 0 1 (T.symm ![0, 0, 1])
  let A : ℂ →L[ℝ] ℂ := Complex.reCLM.smulRight a₀ + Complex.imCLM.smulRight a₁
  obtain ⟨e₀, θ₀, L, he₀_norm, he₀_exp, hb_norm, hA_eq, hL_bound⟩ :=
    thin_slab_horizontal_block_deviation mg.orthogonal hη0 hη htilt hdet
  have he₀_ne : e₀ ≠ 0 := by intro h0; rw [h0, norm_zero] at he₀_norm; norm_num at he₀_norm
  set b' : ℂ := e₀⁻¹ * b
  have hb'_norm : ‖b'‖ ≤ η := by
    rw [norm_mul, norm_inv, he₀_norm, inv_one, one_mul]; exact hb_norm
  let E : ℂ → ℂ := fun w => (L (exp w) + (u w : ℂ) * b') * exp (-w)
  let h : ℂ → ℂ := fun w => Complex.log (1 + E w)
  have hpert := thin_slab_log_perturbation_bounds hε0 hε hη0 hη hL_bound hb'_norm
    mg.smooth mg.gradient hheight
  obtain ⟨w_map, hw_mem, hw_F, hw_close, hw_sm, hsurj⟩ :=
    thinSlab_log_contraction_inverse_tight (h := h) hη0 hη hρ₁ hρ₁₂ (by omega)
      (fun w hw => (hpert w hw).2.1) (fun w hw => (hpert w hw).2.2.1) (fun w hw => (hpert w hw).2.2.2)
  let Ω_h : Set ℂ := {ξ : ℂ | Real.log ((25 / 24 : ℝ) * ρ₁) < ξ.re ∧ ξ.re < Real.log ((24 / 25 : ℝ) * ρ₂) ∧
    α + θ₀ + 1 / 10 < ξ.im ∧ ξ.im < α + θ₀ + 2 * Real.pi * (N : ℝ) - 1 / 10}
  have hproj_exp (w : ℂ) (hw : w ∈ almostFlatLogRegion ρ₁ ρ₂ α N) :
      spatialGraphProjection 0 1 (Y (Ψ w) - Y y) = exp (w + (θ₀ : ℂ) * I + h w) := by
    have hgr := congrArg T.symm (mg.graph w hw)
    simp only [ContinuousLinearEquiv.symm_apply_apply] at hgr
    have hdecomp : logarithmicGraph u w =
        (exp w).re • ![1, 0, 0] + (exp w).im • ![0, 1, 0] + u w • ![0, 0, 1] := by
      ext j; fin_cases j <;> simp [logarithmicGraph]
    have hproj_eq : spatialGraphProjection 0 1 (Y (Ψ w) - Y y) = A (exp w) + (u w : ℂ) * b := by
      rw [hgr, hdecomp]
      simp only [map_add, map_smul, A, a₀, a₁, b, _root_.add_apply,
        ContinuousLinearMap.smulRight_apply, Complex.reCLM_apply, Complex.imCLM_apply, Complex.real_smul]
    have hE := (hpert w hw).1
    have hslit : 1 + E w ∈ Complex.slitPlane := Complex.mem_slitPlane_of_norm_lt_one (by linarith only [hE, hη])
    rw [hproj_eq, hA_eq (exp w)]
    have h1 : e₀ * (exp w + L (exp w)) + (u w : ℂ) * b = e₀ * (exp w * (1 + E w)) := by
      have hb_eq : (u w : ℂ) * b = e₀ * ((u w : ℂ) * b') := by dsimp only [b']; field_simp [he₀_ne]
      rw [hb_eq, ← mul_add]; congr 1
      dsimp only [E]
      have hexp_mul : exp w * exp (-w) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
      calc exp w + L (exp w) + (u w : ℂ) * b'
          = exp w * 1 + (L (exp w) + (u w : ℂ) * b') * (exp (-w) * exp w) := by rw [mul_one, mul_comm (exp (-w)), hexp_mul, mul_one]; ring
        _ = exp w * (1 + (L (exp w) + (u w : ℂ) * b') * exp (-w)) := by ring
    rw [h1, ← he₀_exp, ← Complex.exp_log (Complex.slitPlane_ne_zero hslit), ← exp_add, ← exp_add]
    congr 1; ring
  let u_h : ℂ → ℝ := fun ξ => (Y (Ψ (w_map ξ)) - Y y) 2
  have hY2_eq : ∀ w ∈ almostFlatLogRegion ρ₁ ρ₂ α N,
      (Y (Ψ w) - Y y) 2 = (exp w).re * (T ![0, 0, 1] 0) + (exp w).im * (T ![0, 0, 1] 1) + u w * (T ![0, 0, 1] 2) := by
    intro w hw
    have hdot : (Y (Ψ w) - Y y) ⬝ᵥ ![0, 0, 1] = T (Y (Ψ w) - Y y) ⬝ᵥ T ![0, 0, 1] := (mg.orthogonal _ _).symm
    rw [mg.graph w hw] at hdot
    simp only [dotProduct, Fin.sum_univ_three, logarithmicGraph, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero,
      mul_one, zero_add] at hdot
    exact hdot
  have hΩ_open : IsOpen Ω_h :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        ((isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_lt Complex.continuous_im continuous_const)))
  have hN4 : ((N - 4 : ℕ) : ℝ) = (N : ℝ) - 4 := by simpa using Nat.cast_sub (R := ℝ) (by omega : 4 ≤ N)
  refine ⟨{
    α_lo := α + θ₀ + 1 / 10
    α_hi := α + θ₀ + 2 * Real.pi * (N : ℝ) - 1 / 10
    w_map := w_map
    u_h := u_h
    span_eq := by ring
    mapsTo_w := hw_mem
    cont_Φ := mg.continuous.comp (fun ξ hξ => (hw_sm ξ hξ).continuousAt.continuousWithinAt) hw_mem
    smooth_u := fun ξ hξ => by
      have hexp_sm : ContDiffAt ℝ ∞ Complex.exp (w_map ξ) :=
        ((analyticAt_id (𝕜 := ℂ) (z := w_map ξ)).cexp).contDiffAt.restrict_scalars ℝ
      have hsm_w : ContDiffAt ℝ ∞ (fun w : ℂ =>
          (exp w).re * (T ![0, 0, 1] 0) + (exp w).im * (T ![0, 0, 1] 1) + u w * (T ![0, 0, 1] 2)) (w_map ξ) :=
        (((Complex.reCLM.contDiff.contDiffAt.comp _ hexp_sm).mul contDiffAt_const).add
          ((Complex.imCLM.contDiff.contDiffAt.comp _ hexp_sm).mul contDiffAt_const)).add
            ((mg.smooth _ (hw_mem hξ)).mul contDiffAt_const)
      have hcomp := hsm_w.comp ξ (hw_sm ξ hξ)
      refine hcomp.congr_of_eventuallyEq ?_
      filter_upwards [hΩ_open.mem_nhds hξ] with ξ' hξ'
      exact hY2_eq (w_map ξ') (hw_mem hξ')
    graph_h := fun ξ hξ => by
      have hp := hproj_exp (w_map ξ) (hw_mem hξ)
      rw [hw_F ξ hξ] at hp
      ext j; fin_cases j
      · simpa [logarithmicGraph, spatialGraphProjection] using congrArg Complex.re hp
      · simpa [logarithmicGraph, spatialGraphProjection] using congrArg Complex.im hp
      · rfl
    re_close := fun ξ hξ => by
      have h1 := (abs_re_le_norm _).trans (hw_close ξ hξ)
      simp only [sub_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, sub_zero] at h1
      linarith only [h1, hη]
    w_map_inner4 := fun ξ hξ hlo hhi => by
      have h1 := (abs_im_le_norm _).trans (hw_close ξ hξ)
      simp only [sub_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, add_zero] at h1
      have h1' := abs_le.mp h1
      have hw := hw_mem hξ
      exact ⟨hw.1, hw.2.1, by linarith only [h1'.1, hlo, hη],
        by rw [hN4]; linarith only [h1'.2, hhi, hη]⟩
    surj_inner := hsurj
    surj_inner2 := fun w hre1 hre2 him1 him2 => by
      have hN1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ N)
      have hw : w ∈ almostFlatLogRegion ((11 / 10 : ℝ) * ρ₁) ((9 / 10 : ℝ) * ρ₂) (α + Real.pi) (N - 1) :=
        ⟨hre1, hre2, by linarith only [him1, Real.pi_pos], by rw [hN1]; linarith only [him2, Real.pi_pos]⟩
      obtain ⟨ξ, hξ, hEq⟩ := hsurj w hw
      have h1 := (abs_im_le_norm _).trans (hw_close ξ hξ)
      rw [hEq] at h1
      simp only [sub_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, add_zero] at h1
      have h1' := abs_le.mp h1
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      exact ⟨ξ, ⟨hξ.1, hξ.2.1, by linarith only [h1'.2, him1, hη, hpi],
        by linarith only [h1'.1, him2, hη, hpi]⟩, hEq⟩
  }⟩

/-- Tight horizontal re-graphing of ANY `AlmostFlatMultigraph` (both `0 < det` and `det < 0`). -/
theorem thinSlab_regraph_horizontal_tight
    {M : Type} [TopologicalSpace M] {Y : M → Fin 3 → ℝ} {κ : M → ℝ}
    {y : M} {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} {Ψ : ℂ → M} {u : ℂ → ℝ}
    {ρ₁ ρ₂ α : ℝ} {N : ℕ} {ε η : ℝ}
    (mg : AlmostFlatMultigraph (fun q => Y q - Y y) κ T Ψ u ρ₁ ρ₂ α N ε)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 1000) (hη0 : 0 ≤ η) (hη : η ≤ 1 / 1000)
    (htilt : Real.sqrt ((T ![0, 0, 1] 0) ^ 2 + (T ![0, 0, 1] 1) ^ 2) ≤ η)
    (hρ₁ : 0 < ρ₁) (hρ₁₂ : (25 / 24 : ℝ) * ρ₁ < (24 / 25 : ℝ) * ρ₂) (hN : 6 ≤ N)
    (hheight : ∀ w ∈ almostFlatLogRegion ρ₁ ρ₂ α N, |u w| ≤ 4 * Real.exp w.re) :
    Nonempty (ThinSlabTightHorizData mg) := by
  set v : Fin 3 → ℝ := T ![0, 0, 1] with hv_def
  set c₀ : Fin 3 → ℝ := T.symm ![1, 0, 0] with hc₀_def
  set c₁ : Fin 3 → ℝ := T.symm ![0, 1, 0] with hc₁_def
  set a₀ : ℂ := spatialGraphProjection 0 1 c₀
  set a₁ : ℂ := spatialGraphProjection 0 1 c₁
  set detA : ℝ := a₀.re * a₁.im - a₀.im * a₁.re
  have hdet_ne : detA ≠ 0 := by
    have hsin_sq : v 0 ^ 2 + v 1 ^ 2 ≤ η ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) htilt 2; rwa [Real.sq_sqrt (by positivity)] at this
    have hc02 : c₀ 2 = v 0 := by
      have h1 : c₀ 2 = c₀ ⬝ᵥ ![0, 0, 1] := by simp [dotProduct, Fin.sum_univ_three]
      rw [h1, hc₀_def, orthogonal_symm_dot_right mg.orthogonal]; simp [dotProduct, Fin.sum_univ_three, hv_def]
    have hc12 : c₁ 2 = v 1 := by
      have h1 : c₁ 2 = c₁ ⬝ᵥ ![0, 0, 1] := by simp [dotProduct, Fin.sum_univ_three]
      rw [h1, hc₁_def, orthogonal_symm_dot_right mg.orthogonal]; simp [dotProduct, Fin.sum_univ_three, hv_def]
    have hR := orthogonal_symm mg.orthogonal
    have h00 := hR ![1, 0, 0] ![1, 0, 0]; have h11 := hR ![0, 1, 0] ![0, 1, 0]; have h01 := hR ![1, 0, 0] ![0, 1, 0]
    rw [← hc₀_def] at h00 h01; rw [← hc₁_def] at h11 h01
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hc02, hc12] at h00 h11 h01
    have hsq : detA ^ 2 = 1 - (v 0 ^ 2 + v 1 ^ 2) := by
      change (c₀ 0 * c₁ 1 - c₀ 1 * c₁ 0) ^ 2 = _
      have hlag : (c₀ 0 * c₁ 1 - c₀ 1 * c₁ 0) ^ 2 =
          (c₀ 0 ^ 2 + c₀ 1 ^ 2) * (c₁ 0 ^ 2 + c₁ 1 ^ 2) - (c₀ 0 * c₁ 0 + c₀ 1 * c₁ 1) ^ 2 := by ring
      have s0 : c₀ 0 ^ 2 + c₀ 1 ^ 2 = 1 - v 0 ^ 2 := by nlinarith only [h00]
      have s1 : c₁ 0 ^ 2 + c₁ 1 ^ 2 = 1 - v 1 ^ 2 := by nlinarith only [h11]
      have s01 : c₀ 0 * c₁ 0 + c₀ 1 * c₁ 1 = -v 0 * v 1 := by linarith only [h01]
      rw [hlag, s0, s1, s01]; ring
    intro h0; rw [h0, zero_pow two_ne_zero] at hsq; nlinarith only [hsq, hsin_sq, hη0, hη]
  rcases lt_or_gt_of_ne hdet_ne with hneg | hpos
  · have mg' := almostFlatMultigraph_conj_reflect mg
    have htilt' : Real.sqrt (((T.trans utsHorizontalReflect) ![0, 0, 1] 0) ^ 2 +
        ((T.trans utsHorizontalReflect) ![0, 0, 1] 1) ^ 2) ≤ η := by
      simpa only [ContinuousLinearEquiv.trans_apply, utsHorizontalReflect_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.tail_cons, neg_sq] using htilt
    have hdet' : 0 < (spatialGraphProjection 0 1 ((T.trans utsHorizontalReflect).symm ![1, 0, 0])).re *
        (spatialGraphProjection 0 1 ((T.trans utsHorizontalReflect).symm ![0, 1, 0])).im -
      (spatialGraphProjection 0 1 ((T.trans utsHorizontalReflect).symm ![1, 0, 0])).im *
        (spatialGraphProjection 0 1 ((T.trans utsHorizontalReflect).symm ![0, 1, 0])).re := by
      have hc0' : (T.trans utsHorizontalReflect).symm ![1, 0, 0] = c₀ := by
        change T.symm (utsHorizontalReflect.symm ![1, 0, 0]) = c₀
        have : utsHorizontalReflect.symm ![1, 0, 0] = ![1, 0, 0] := by ext j; fin_cases j <;> simp [utsHorizontalReflect]
        rw [this]
      have hc1' : (T.trans utsHorizontalReflect).symm ![0, 1, 0] = -c₁ := by
        change T.symm (utsHorizontalReflect.symm ![0, 1, 0]) = -c₁
        have : utsHorizontalReflect.symm ![0, 1, 0] = -![0, 1, 0] := by ext j; fin_cases j <;> simp [utsHorizontalReflect]
        rw [this, map_neg]
      rw [hc0', hc1']
      change a₀.re * (-a₁.im) - a₀.im * (-a₁.re) > 0
      linarith only [hneg]
    have hheight' : ∀ w ∈ almostFlatLogRegion ρ₁ ρ₂ (-(α + 2 * Real.pi * (N : ℝ))) N,
        |u ((starRingEnd ℂ) w)| ≤ 4 * Real.exp w.re := by
      intro w hw
      have hconj : (starRingEnd ℂ) w ∈ almostFlatLogRegion ρ₁ ρ₂ α N :=
        ⟨by simpa using hw.1, by simpa using hw.2.1,
         by simp only [conj_im]; linarith only [hw.2.2.2], by simp only [conj_im]; linarith only [hw.2.2.1]⟩
      simpa using hheight _ hconj
    obtain ⟨th'⟩ := thinSlab_regraph_tight_pos_det mg' hε0 hε hη0 hη htilt' hdet' hρ₁ hρ₁₂ hN hheight'
    have hN4 : ((N - 4 : ℕ) : ℝ) = (N : ℝ) - 4 := by simpa using Nat.cast_sub (R := ℝ) (by omega : 4 ≤ N)
    have hN1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ N)
    refine ⟨{
      α_lo := th'.α_lo
      α_hi := th'.α_hi
      w_map := fun ξ => (starRingEnd ℂ) (th'.w_map ξ)
      u_h := th'.u_h
      span_eq := th'.span_eq
      mapsTo_w := fun ξ hξ => by
        have hw := th'.mapsTo_w hξ
        exact ⟨by simpa using hw.1, by simpa using hw.2.1,
          by simp only [conj_im]; linarith only [hw.2.2.2], by simp only [conj_im]; linarith only [hw.2.2.1]⟩
      cont_Φ := th'.cont_Φ
      smooth_u := th'.smooth_u
      graph_h := th'.graph_h
      re_close := fun ξ hξ => by simpa using th'.re_close ξ hξ
      w_map_inner4 := fun ξ hξ hlo hhi => by
        have hw := th'.w_map_inner4 ξ hξ hlo hhi
        have him2 : (th'.w_map ξ).im < -(α + 2 * Real.pi * (N : ℝ)) + 4 * Real.pi + 2 * Real.pi * ((N : ℝ) - 4) := by
          simpa [hN4] using hw.2.2.2
        exact ⟨by simpa using hw.1, by simpa using hw.2.1,
          by simp only [conj_im]; linarith only [him2],
          by simp only [conj_im]; rw [hN4]; linarith only [hw.2.2.1]⟩
      surj_inner := fun w hw => by
        have hw_im2 : w.im < α + Real.pi + 2 * Real.pi * ((N : ℝ) - 1) := by simpa [hN1] using hw.2.2.2
        have hwc : (starRingEnd ℂ) w ∈
            almostFlatLogRegion ((11 / 10 : ℝ) * ρ₁) ((9 / 10 : ℝ) * ρ₂) (-(α + 2 * Real.pi * (N : ℝ)) + Real.pi) (N - 1) :=
          ⟨by simpa using hw.1, by simpa using hw.2.1,
           by simp only [conj_im]; linarith only [hw_im2],
           by simp only [conj_im]; rw [hN1]; linarith only [hw.2.2.1]⟩
        obtain ⟨ξ, hξ, hEq⟩ := th'.surj_inner ((starRingEnd ℂ) w) hwc
        exact ⟨ξ, hξ, by simp [hEq]⟩
      surj_inner2 := fun w hre1 hre2 him1 him2 => by
        obtain ⟨ξ, hξ, hEq⟩ := th'.surj_inner2 ((starRingEnd ℂ) w)
          (by simpa using hre1) (by simpa using hre2)
          (by simp only [conj_im]; linarith only [him2])
          (by simp only [conj_im]; linarith only [him1])
        exact ⟨ξ, hξ, by simp [hEq]⟩
    }⟩
  · exact thinSlab_regraph_tight_pos_det mg hε0 hε hη0 hη htilt hpos hρ₁ hρ₁₂ hN hheight

/-! ## 3. Half-plane sheet extraction for `ThinSlabTightHorizData` -/

/-- Single-valued smooth horizontal graph sheet on an open half-annulus from `ThinSlabTightHorizData`. -/
theorem thinSlab_tight_horiz_sheet_on_halfplane
    {M : Type} [TopologicalSpace M] {Y : M → Fin 3 → ℝ} {κ : M → ℝ}
    {y : M} {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} {Ψ : ℂ → M} {u : ℂ → ℝ}
    {ρ₁ ρ₂ α : ℝ} {N : ℕ} {ε : ℝ}
    {mg : AlmostFlatMultigraph (fun q => Y q - Y y) κ T Ψ u ρ₁ ρ₂ α N ε}
    (th : ThinSlabTightHorizData mg) (hρ₁ : 0 < ρ₁)
    {θ_mid : ℝ} (hθ₁ : th.α_lo + Real.pi / 2 ≤ θ_mid) (hθ₂ : θ_mid ≤ th.α_hi - Real.pi / 2) :
    let y' : ℂ := spatialGraphProjection 0 1 (Y y)
    let U : Set ℂ := thinSlabHalfAnnulus y' ((25 / 24 : ℝ) * ρ₁) ((24 / 25 : ℝ) * ρ₂) θ_mid
    let L : ℂ → ℂ := thinSlabHalfLog y' θ_mid
    (∀ w ∈ U, L w ∈ {ξ : ℂ | Real.log ((25 / 24 : ℝ) * ρ₁) < ξ.re ∧ ξ.re < Real.log ((24 / 25 : ℝ) * ρ₂) ∧
      th.α_lo < ξ.im ∧ ξ.im < th.α_hi}) ∧
    ContinuousOn ((Ψ ∘ th.w_map) ∘ L) U ∧
    (∀ w ∈ U, ContDiffAt ℝ ∞ (fun z => Y y 2 + th.u_h (L z)) w) ∧
    (∀ w ∈ U, Y ((Ψ ∘ th.w_map) (L w)) = euclideanGraph (fun z => Y y 2 + th.u_h (L z)) w) := by
  intro y' U L
  have hnorm_e : ‖exp (-((θ_mid : ℂ) * I))‖ = 1 := by rw [Complex.norm_exp]; simp
  have hL_mem : ∀ w ∈ U, L w ∈ {ξ : ℂ | Real.log ((25 / 24 : ℝ) * ρ₁) < ξ.re ∧
      ξ.re < Real.log ((24 / 25 : ℝ) * ρ₂) ∧ th.α_lo < ξ.im ∧ ξ.im < th.α_hi} := by
    intro w ⟨hre_pos, hlow, hhigh⟩
    set ζ : ℂ := (w - y') * exp (-((θ_mid : ℂ) * I))
    have harg := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre_pos))
    have hre_L : (L w).re = Real.log ‖w - y'‖ := by simp [L, thinSlabHalfLog, Complex.log_re, hnorm_e]
    have him_L : (L w).im = Complex.arg ζ + θ_mid := by simp [L, thinSlabHalfLog, Complex.log_im]; rfl
    exact ⟨by rw [hre_L]; exact Real.log_lt_log (by positivity) hlow,
      by rw [hre_L]; exact Real.log_lt_log ((by positivity : (0 : ℝ) < (25 / 24 : ℝ) * ρ₁).trans hlow) hhigh,
      by rw [him_L]; linarith only [harg.1, hθ₁],
      by rw [him_L]; linarith only [harg.2, hθ₂]⟩
  have hL_sm : ∀ w ∈ U, ContDiffAt ℝ ∞ L w := by
    intro w ⟨hre_pos, _, _⟩
    have hlin : ContDiffAt ℝ ∞ (fun z : ℂ => (z - y') * exp (-((θ_mid : ℂ) * I))) w :=
      ((contDiffAt_id (𝕜 := ℂ)).sub contDiffAt_const |>.mul contDiffAt_const).restrict_scalars ℝ
    have hslit : (w - y') * exp (-((θ_mid : ℂ) * I)) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl hre_pos)
    have hlog : ContDiffAt ℝ ∞ Complex.log ((w - y') * exp (-((θ_mid : ℂ) * I))) :=
      ((analyticAt_id (𝕜 := ℂ)).clog hslit).contDiffAt.restrict_scalars ℝ
    exact (ContDiffAt.comp w hlog hlin).add contDiffAt_const
  refine ⟨hL_mem,
    th.cont_Φ.comp (fun w hw => (hL_sm w hw).continuousAt.continuousWithinAt) hL_mem,
    fun w hw => contDiffAt_const.add ((th.smooth_u _ (hL_mem w hw)).comp w (hL_sm w hw)),
    fun w hw => ?_⟩
  have hre_pos := hw.1
  set ζ : ℂ := (w - y') * exp (-((θ_mid : ℂ) * I))
  have hζ_ne : ζ ≠ 0 := by intro h0; rw [h0, zero_re] at hre_pos; exact lt_irrefl 0 hre_pos
  have hexp_L : exp (L w) = w - y' := by
    dsimp only [L, thinSlabHalfLog]
    rw [exp_add, Complex.exp_log hζ_ne]
    dsimp only [ζ]
    rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
  have hgr := th.graph_h (L w) (hL_mem w hw)
  have hsub0 : Y (Ψ (th.w_map (L w))) 0 - Y y 0 = (w - y').re := by
    have h := congrFun hgr 0; simpa [logarithmicGraph, hexp_L] using h
  have hsub1 : Y (Ψ (th.w_map (L w))) 1 - Y y 1 = (w - y').im := by
    have h := congrFun hgr 1; simpa [logarithmicGraph, hexp_L] using h
  have hsub2 : Y (Ψ (th.w_map (L w))) 2 - Y y 2 = th.u_h (L w) := by
    have h := congrFun hgr 2; simpa [logarithmicGraph] using h
  ext j; fin_cases j
  · simp only [euclideanGraph]; change Y (Ψ (th.w_map (L w))) 0 = w.re
    simp [y', spatialGraphProjection] at hsub0; linarith only [hsub0]
  · simp only [euclideanGraph]; change Y (Ψ (th.w_map (L w))) 1 = w.im
    simp [y', spatialGraphProjection] at hsub1; linarith only [hsub1]
  · simp only [euclideanGraph]; change Y (Ψ (th.w_map (L w))) 2 = Y y 2 + th.u_h (L w)
    linarith only [hsub2]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.thinSlab_frame_almost_vertical
#print axioms TwoAxisHelicoid.thinSlab_regraph_horizontal_tight
#print axioms TwoAxisHelicoid.thinSlab_tight_horiz_sheet_on_halfplane
