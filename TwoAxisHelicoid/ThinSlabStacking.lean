import TwoAxisHelicoid.ThinSlabStackingBasics

/-!
# CM IV Part III stacking core: Nodes C4, C8, and C6

* **Node C4 (`thin_slab_lemma_III16_general`)**: sublinear lower bound on consecutive-sheet
  separation `(c_in / C_H ^ n_h) * (r_in / ρ) ^ part3SepExp ≤ |w(log ρ + i θ)|` via
  `sector_harnack_log_segment` + `part3SepSheets_spec` + radial MVT;
* **Node C8 (`thin_slab_Ehat_curvature_bound`)**: `dist (X q) (X y) * κ(q) ≤ 5 * ε` on
  `oh.Ehat` outside `B_{2 s}(y)` and inside `B_{R_loc / (4 C₂)}(y)`;
* **Node C6 (`thin_slab_lemma_III12`)**: next `(III.1.1')` pair `(y₋, s₋)` below with
  `ℬ̄_{R₁ s₋}(y₋) ⊆ oh.SigmaMinus \ (oh.E ∪ Σ_{y, 4 s})`, handling both Alt (1) and Alt (2)
  of the Direct T5 Bypass `(P★)`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Metric Matrix Topology Filter
open scoped Matrix RealInnerProductSpace ContDiff Manifold ENNReal

/-! ## Node C4: Lemma III.1.6 (sublinear separation decay) -/

/-- Auxiliary horizontal rotation preserving `coordinateMeanCurvature = 0` under `z ↦ z + i θ`. -/
private theorem coordinateMeanCurvature_log_angle_shift {u : ℂ → ℝ} {θ : ℝ} {z : ℂ}
    (hsm : ContDiffAt ℝ ∞ u (z + (θ : ℂ) * I))
    (hmin : coordinateMeanCurvature (logarithmicGraph u) (z + (θ : ℂ) * I) = 0) :
    coordinateMeanCurvature (logarithmicGraph (fun w => u (w + (θ : ℂ) * I))) z = 0 := by
  let Rθ : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun v => ![Real.cos θ * v 0 + Real.sin θ * v 1,
            -Real.sin θ * v 0 + Real.cos θ * v 1, v 2]
        map_add' := fun a b => by ext j; fin_cases j <;> simp <;> ring
        map_smul' := fun c a => by ext j; fin_cases j <;> simp <;> ring
        invFun := fun v => ![Real.cos θ * v 0 - Real.sin θ * v 1,
            Real.sin θ * v 0 + Real.cos θ * v 1, v 2]
        left_inv := fun v => by
          ext j; fin_cases j
          · simp; linear_combination v 0 * Real.cos_sq_add_sin_sq θ
          · simp; linear_combination v 1 * Real.cos_sq_add_sin_sq θ
          · simp
        right_inv := fun v => by
          ext j; fin_cases j
          · simp; linear_combination v 0 * Real.cos_sq_add_sin_sq θ
          · simp; linear_combination v 1 * Real.cos_sq_add_sin_sq θ
          · simp }
  have hRθ_apply (v : Fin 3 → ℝ) :
      Rθ v = ![Real.cos θ * v 0 + Real.sin θ * v 1, -Real.sin θ * v 0 + Real.cos θ * v 1, v 2] := rfl
  have hRθ_orth : ∀ a b : Fin 3 → ℝ, Rθ a ⬝ᵥ Rθ b = a ⬝ᵥ b := fun a b => by
    rw [hRθ_apply, hRθ_apply]
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linear_combination (a 0 * b 0 + a 1 * b 1) * Real.cos_sq_add_sin_sq θ
  have hmap_eq : logarithmicGraph (fun w => u (w + (θ : ℂ) * I)) =
      fun w => Rθ (logarithmicGraph u (w + (θ : ℂ) * I)) := by
    funext w
    have hce : exp (-((θ : ℂ) * I)) = ⟨Real.cos θ, -Real.sin θ⟩ := by
      rw [show -((θ : ℂ) * I) = ((-θ : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I]
      apply Complex.ext <;> simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re,
        Complex.cos_ofReal_im, Complex.sin_ofReal_im]
    have hrot : exp w = exp (-((θ : ℂ) * I)) * exp (w + (θ : ℂ) * I) := by
      rw [← exp_add]; congr 1; ring
    rw [hRθ_apply]
    ext j; fin_cases j
    · simp [logarithmicGraph, hrot, hce]
    · simp [logarithmicGraph, hrot, hce]; ring
    · simp [logarithmicGraph]
  rw [hmap_eq]
  have h2 : coordinateMeanCurvature (Rθ ∘ logarithmicGraph u) (z + (θ : ℂ) * I) = 0 := by
    simpa only [zero_add, Function.comp_def] using
      coordinate_minimal_orthogonal_affine Rθ hRθ_orth 0 hmin
  have hsm1 : ContDiffAt ℝ 2 (Rθ ∘ logarithmicGraph u) (z + (θ : ℂ) * I) :=
    Rθ.contDiff.contDiffAt.comp _ ((logarithmicGraph_contDiffAt hsm).of_le (by norm_num))
  have hsm2 : ContDiffAt ℝ 2 (fun w : ℂ => w + (θ : ℂ) * I) z :=
    (contDiffAt_id (n := 2)).add contDiffAt_const
  have h3 := minimal_surface_reparametrization (f := fun w : ℂ => w + (θ : ℂ) * I) hsm1 hsm2 h2
  simpa only [Function.comp_def] using h3

/-- Positive-separation case of Node C4 (`thin_slab_lemma_III16_general`). -/
private theorem thin_slab_lemma_III16_pos {P : Type*} [TopologicalSpace P]
    {X : P → Fin 3 → ℝ} {κ : P → ℝ} {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}
    {Ψ : ℂ → P} {u : ℂ → ℝ} {ρ₁ ρ₂ α : ℝ} {N : ℕ} {ε r_in ρ θ c_in : ℝ} {n_h : ℕ}
    (mg : AlmostFlatMultigraph X κ T Ψ u ρ₁ ρ₂ α N ε)
    (hρ₁ : 0 < ρ₁) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) (hN : 2 ≤ N)
    (hpos : ∀ w ∈ almostFlatLogRegion ρ₁ ρ₂ α N,
        w + logarithmicGraphStep ∈ almostFlatLogRegion ρ₁ ρ₂ α N →
        0 < sublinearSepSeparation u w)
    (hr_in_low : Real.exp (1 / 2) * ρ₁ < r_in)
    (hρ_low : r_in ≤ ρ) (hρ_high : Real.exp (part3SepSheets + 1) * ρ < ρ₂)
    (hθ₁ : α + Real.pi * part3SepSheets + 2 * Real.pi + 2 ≤ θ)
    (hθ₂ : θ ≤ α + 2 * Real.pi * (N : ℝ) - (Real.pi * part3SepSheets + 4 * Real.pi + 2))
    (hc_in0 : 0 ≤ c_in)
    (hcin : c_in ≤ sublinearSepSeparation u ((Real.log r_in : ℂ) + (θ : ℂ) * I))
    (hn_h : 8 * (part3SepSheets + 1) < (n_h : ℝ)) :
    (c_in / minimalGraphSeparationHarnackConstant ^ n_h) * (r_in / ρ) ^ part3SepExp ≤
      sublinearSepSeparation u ((Real.log ρ : ℂ) + (θ : ℂ) * I) := by
  have hr_in_pos : 0 < r_in := lt_of_lt_of_le (by positivity) hr_in_low.le
  have hρ_pos : 0 < ρ := lt_of_lt_of_le hr_in_pos hρ_low
  have hCH1 : 1 ≤ minimalGraphSeparationHarnackConstant := sector_harnack_constant_one_le
  have hCHn_pos : 0 < minimalGraphSeparationHarnackConstant ^ n_h := by positivity
  have hlog_in_strict : Real.log ρ₁ + 1 / 2 < Real.log r_in := by
    have h1 := Real.log_lt_log (by positivity) hr_in_low
    rwa [Real.log_mul (Real.exp_pos _).ne' hρ₁.ne', Real.log_exp, add_comm] at h1
  have hlog_out_strict : Real.log ρ + (part3SepSheets + 1) < Real.log ρ₂ := by
    have h1 := Real.log_lt_log (by positivity) hρ_high
    rwa [Real.log_mul (Real.exp_pos _).ne' hρ_pos.ne', Real.log_exp, add_comm] at h1
  have hN1_le : 1 ≤ N := by omega
  have hNcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hN1_le
  have hharnack : ∀ {ρ_mid : ℝ}, r_in ≤ ρ_mid → ρ_mid ≤ ρ →
      Real.log ρ_mid - Real.log r_in ≤ part3SepSheets + 1 →
      sublinearSepSeparation u ((Real.log r_in : ℂ) + (θ : ℂ) * I) ≤
        minimalGraphSeparationHarnackConstant ^ n_h *
          sublinearSepSeparation u ((Real.log ρ_mid : ℂ) + (θ : ℂ) * I) := by
    intro ρ_mid hrm1 hrm2 hlen
    set U : Set ℂ := almostFlatLogRegion ρ₁ ρ₂ α (N - 1)
    have hU_open : IsOpen U := isOpen_almostFlatLogRegion _ _ _ _
    have hΩ_open : IsOpen (almostFlatLogRegion ρ₁ ρ₂ α N) := isOpen_almostFlatLogRegion _ _ _ _
    have hU_sub : ∀ z ∈ U,
        z ∈ almostFlatLogRegion ρ₁ ρ₂ α N ∧
        z + logarithmicGraphStep ∈ almostFlatLogRegion ρ₁ ρ₂ α N := by
      intro z hz
      have hz2 : z.im < α + 2 * Real.pi * ((N : ℝ) - 1) := by simpa [hNcast] using hz.2.2.2
      refine ⟨⟨hz.1, hz.2.1, hz.2.2.1, by linarith only [hz2, Real.pi_pos]⟩,
        ⟨by simpa [logarithmicGraphStep] using hz.1, by simpa [logarithmicGraphStep] using hz.2.1,
         by simp [logarithmicGraphStep]; linarith only [hz.2.2.1, Real.pi_pos],
         by simp [logarithmicGraphStep]; linarith only [hz2]⟩⟩
    have hsm1 : ∀ z ∈ U, ContDiffAt ℝ 2 u z := fun z hz => (mg.smooth z (hU_sub z hz).1).of_le (by simp)
    have hsm2 : ∀ z ∈ U, ContDiffAt ℝ 2 (fun y => u (y + logarithmicGraphStep)) z := fun z hz =>
      ((mg.smooth _ (hU_sub z hz).2).of_le (by simp)).comp z (contDiffAt_id.add contDiffAt_const)
    have hmin1 : ∀ z ∈ U, SublinearSepLogMinimal u z := fun z hz =>
      sublinear_sep_log_minimal_of_open hΩ_open (hU_sub z hz).1 mg.smooth mg.minimal
    have hmin2 : ∀ z ∈ U, SublinearSepLogMinimal (fun y => u (y + logarithmicGraphStep)) z := fun z hz =>
      sublinear_sep_log_minimal_translate sublinear_sep_step_re
        (sublinear_sep_log_minimal_of_open hΩ_open (hU_sub z hz).2 mg.smooth mg.minimal)
    have hgrad1 : ∀ z ∈ U, fderiv ℝ u z 1 ^ 2 + fderiv ℝ u z I ^ 2 ≤ Real.exp (2 * z.re) / 4 :=
      fun z hz => (mg.sublinearSep hε0 hε).gradient z (hU_sub z hz).1
    have hgrad2 : ∀ z ∈ U,
        fderiv ℝ (fun y => u (y + logarithmicGraphStep)) z 1 ^ 2 +
        fderiv ℝ (fun y => u (y + logarithmicGraphStep)) z I ^ 2 ≤ Real.exp (2 * z.re) / 4 := by
      intro z hz
      have h1 := (mg.sublinearSep hε0 hε).gradient _ (hU_sub z hz).2
      simpa [fderiv_comp_add_right, sublinear_sep_step_re] using h1
    set ζ₁ : ℂ := (Real.log r_in : ℂ) + (θ : ℂ) * I
    set ζ₂ : ℂ := (Real.log ρ_mid : ℂ) + (θ : ℂ) * I
    have hSeg_sub : ∀ c ∈ segment ℝ ζ₁ ζ₂, closedBall c (1 / 4) ⊆ U := by
      rintro c ⟨a, b, ha, hb, hab, rfl⟩ z hz
      have hz_dist : ‖z - (a • ζ₁ + b • ζ₂)‖ ≤ 1 / 4 := by rwa [mem_closedBall, dist_eq_norm] at hz
      have hre_c : (a • ζ₁ + b • ζ₂).re = a * Real.log r_in + b * Real.log ρ_mid := by simp [ζ₁, ζ₂]
      have him_c : (a • ζ₁ + b • ζ₂).im = θ := by
        simp only [add_im, smul_im, smul_eq_mul, ζ₁, ζ₂, ofReal_im, mul_im, ofReal_re, I_re, I_im,
          mul_one, mul_zero, zero_add, add_zero]
        linear_combination θ * hab
      have hre_diff := abs_le.mp ((Complex.abs_re_le_norm _).trans hz_dist)
      have him_diff := abs_le.mp ((Complex.abs_im_le_norm _).trans hz_dist)
      rw [Complex.sub_re, hre_c] at hre_diff
      rw [Complex.sub_im, him_c] at him_diff
      have hlog_mid1 : Real.log r_in ≤ Real.log ρ_mid := Real.log_le_log hr_in_pos hrm1
      have hlog_mid2 : Real.log ρ_mid ≤ Real.log ρ := Real.log_le_log (lt_of_lt_of_le hr_in_pos hrm1) hrm2
      have hmix1 : Real.log r_in ≤ a * Real.log r_in + b * Real.log ρ_mid := by
        have h1 : b * Real.log r_in ≤ b * Real.log ρ_mid := mul_le_mul_of_nonneg_left hlog_mid1 hb
        have h2 : a * Real.log r_in + b * Real.log r_in = Real.log r_in := by
          linear_combination Real.log r_in * hab
        linarith only [h1, h2]
      have hmix2 : a * Real.log r_in + b * Real.log ρ_mid ≤ Real.log ρ := by
        have h1 : a * Real.log r_in ≤ a * Real.log ρ :=
          mul_le_mul_of_nonneg_left (hlog_mid1.trans hlog_mid2) ha
        have h2 : b * Real.log ρ_mid ≤ b * Real.log ρ := mul_le_mul_of_nonneg_left hlog_mid2 hb
        have h3 : a * Real.log ρ + b * Real.log ρ = Real.log ρ := by
          linear_combination Real.log ρ * hab
        linarith only [h1, h2, h3]
      have hNS := part3SepSheets_gt_ten
      have hpi := Real.pi_pos
      refine ⟨?_, ?_, ?_, ?_⟩
      · linarith only [hre_diff.1, hmix1, hlog_in_strict]
      · linarith only [hre_diff.2, hmix2, hlog_out_strict, hNS]
      · nlinarith only [him_diff.1, hθ₁, hNS, hpi]
      · rw [hNcast]; nlinarith only [him_diff.2, hθ₂, hNS, hpi]
    have hdist_seg : 2 * ‖ζ₂ - ζ₁‖ < (n_h : ℝ) * (1 / 4) := by
      have hdiff : ζ₂ - ζ₁ = ((Real.log ρ_mid - Real.log r_in : ℝ) : ℂ) := by
        simp only [ζ₁, ζ₂]; push_cast; ring
      rw [hdiff, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (Real.log_le_log hr_in_pos hrm1))]
      linarith only [hlen, hn_h]
    exact sector_harnack_log_segment hU_open hsm1 hsm2 hmin1 hmin2 hgrad1 hgrad2
      (convex_segment ζ₁ ζ₂) (by norm_num : (0 : ℝ) < 1 / 4) hSeg_sub
      (fun c hc z hz => sub_pos.mp (hpos z (hU_sub z (hSeg_sub c hc (ball_subset_closedBall hz))).1
        (hU_sub z (hSeg_sub c hc (ball_subset_closedBall hz))).2))
      (left_mem_segment ℝ ζ₁ ζ₂) (right_mem_segment ℝ ζ₁ ζ₂) hdist_seg
  set ρ_mid : ℝ := Real.exp (part3SepSheets + 1) * r_in
  by_cases hshort : ρ ≤ ρ_mid
  · have hlen : Real.log ρ - Real.log r_in ≤ part3SepSheets + 1 := by
      have h1 := Real.log_le_log hρ_pos hshort
      rw [Real.log_mul (Real.exp_pos _).ne' hr_in_pos.ne', Real.log_exp] at h1; linarith only [h1]
    have hh := hharnack hρ_low le_rfl hlen
    have hdiv : c_in / minimalGraphSeparationHarnackConstant ^ n_h ≤
        sublinearSepSeparation u ((Real.log ρ : ℂ) + (θ : ℂ) * I) := by
      rw [div_le_iff₀ hCHn_pos]; linarith only [hh, hcin]
    have hrpow_le : (r_in / ρ) ^ part3SepExp ≤ 1 :=
      Real.rpow_le_one (by positivity) ((div_le_one hρ_pos).mpr hρ_low) part3SepExp_pos.le
    calc (c_in / minimalGraphSeparationHarnackConstant ^ n_h) * (r_in / ρ) ^ part3SepExp
        ≤ (c_in / minimalGraphSeparationHarnackConstant ^ n_h) * 1 :=
          mul_le_mul_of_nonneg_left hrpow_le (by positivity)
      _ = c_in / minimalGraphSeparationHarnackConstant ^ n_h := mul_one _
      _ ≤ sublinearSepSeparation u ((Real.log ρ : ℂ) + (θ : ℂ) * I) := hdiv
  · push Not at hshort
    have hρm_pos : 0 < ρ_mid := by positivity
    have hrm_ge : r_in ≤ ρ_mid := by
      have h1 : 1 ≤ Real.exp (part3SepSheets + 1) := Real.one_le_exp (by linarith only [part3SepSheets_gt_ten])
      nlinarith only [h1, hr_in_pos]
    have hlen_m : Real.log ρ_mid - Real.log r_in ≤ part3SepSheets + 1 := by
      rw [Real.log_mul (Real.exp_pos _).ne' hr_in_pos.ne', Real.log_exp]; linarith
    have hh := hharnack hrm_ge hshort.le hlen_m
    have hw_mid_ge : c_in / minimalGraphSeparationHarnackConstant ^ n_h ≤
        sublinearSepSeparation u ((Real.log ρ_mid : ℂ) + (θ : ℂ) * I) := by
      rw [div_le_iff₀ hCHn_pos]; linarith only [hh, hcin]
    have hlog_le : Real.log ρ_mid ≤ Real.log ρ := Real.log_le_log hρm_pos hshort.le
    set γ : ℝ → ℂ := fun x => (x : ℂ) + (θ : ℂ) * I
    set L : ℂ → ℝ := fun z => Real.log (sublinearSepSeparation u z)
    have hlog_m : Real.log ρ_mid = (part3SepSheets + 1) + Real.log r_in := by
      rw [Real.log_mul (Real.exp_pos _).ne' hr_in_pos.ne', Real.log_exp]
    have hsub_graph : ∀ x ∈ Icc (Real.log ρ_mid) (Real.log ρ),
        ∀ z ∈ sublinearSepGraphRegion (Real.exp x) part3SepSheets,
          z + (θ : ℂ) * I ∈ almostFlatLogRegion ρ₁ ρ₂ α N := by
      intro x hx z hz
      have hre_z := abs_lt.mp (by simpa [Real.log_exp] using hz.1 : |z.re - x| < part3SepSheets + 1)
      have him_z := abs_lt.mp hz.2
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp; linarith only [hre_z.1, hx.1, hlog_m, hlog_in_strict]
      · simp; linarith only [hre_z.2, hx.2, hlog_out_strict]
      · simp; linarith only [him_z.1, hθ₁]
      · simp; linarith only [him_z.2, hθ₂, Real.pi_pos]
    have hgrad_ray : ∀ x ∈ Icc (Real.log ρ_mid) (Real.log ρ),
        ContDiffAt ℝ 1 L (γ x) ∧ -part3SepExp ≤ fderiv ℝ L (γ x) 1 := by
      intro x hx
      let u_s : ℂ → ℝ := fun z => u (z + (θ : ℂ) * I)
      have hsm_s : SublinearSepMinimalGraph u_s (sublinearSepGraphRegion (Real.exp x) part3SepSheets) :=
        { smooth := fun z hz => (mg.smooth _ (hsub_graph x hx z hz)).comp z (contDiffAt_id.add contDiffAt_const)
          minimal := fun z hz => coordinateMeanCurvature_log_angle_shift
            (mg.smooth _ (hsub_graph x hx z hz)) (mg.minimal _ (hsub_graph x hx z hz))
          gradient := fun z hz => by
            have h1 := (mg.sublinearSep hε0 hε).gradient _ (hsub_graph x hx z hz)
            have hre : (z + (θ : ℂ) * I).re = z.re := by simp
            simpa [u_s, fderiv_comp_add_right, hre] using h1 }
      have hpos_s : ∀ z ∈ sublinearSepSheetRegion (Real.exp x) part3SepSheets,
          0 < sublinearSepSeparation u_s z := by
        intro z hz
        have h1 : z ∈ sublinearSepGraphRegion (Real.exp x) part3SepSheets :=
          ⟨by linarith only [hz.1], by linarith only [hz.2, Real.pi_pos]⟩
        have h2 : z + logarithmicGraphStep ∈ sublinearSepGraphRegion (Real.exp x) part3SepSheets := by
          refine ⟨by simpa [logarithmicGraphStep] using (by linarith only [hz.1] :
            |z.re - Real.log (Real.exp x)| < part3SepSheets + 1), ?_⟩
          have him : (z + logarithmicGraphStep).im = z.im + 2 * Real.pi := by simp [logarithmicGraphStep]
          rw [him, abs_lt]; have := abs_lt.mp hz.2; constructor <;> linarith only [this.1, this.2, Real.pi_pos]
        have hsub1 := hsub_graph x hx z h1
        have hsub2 := hsub_graph x hx (z + logarithmicGraphStep) h2
        have hcomm : (z + logarithmicGraphStep) + (θ : ℂ) * I = (z + (θ : ℂ) * I) + logarithmicGraphStep := by ring
        rw [hcomm] at hsub2
        simpa [sublinearSepSeparation, u_s, hcomm] using hpos _ hsub1 hsub2
      have hgs := part3SepSheets_spec (Real.exp x) u_s hsm_s hpos_s (Real.log (Real.exp x) : ℂ)
        (mem_closedBall_self (by norm_num))
      rw [Real.log_exp] at hgs
      have hNS := part3SepSheets_gt_ten
      have hpi := Real.pi_pos
      have hcenter : (x : ℂ) ∈ sublinearSepSheetRegion (Real.exp x) part3SepSheets := by
        simp only [sublinearSepSheetRegion, Set.mem_ofPred_eq, ofReal_re, Real.log_exp, sub_self,
          abs_zero, ofReal_im]
        exact ⟨by linarith only [hNS], by nlinarith only [hNS, hpi]⟩
      have hcomp_L : (fun y => Real.log (sublinearSepSeparation u_s y)) = fun y => L (y + (θ : ℂ) * I) := by
        funext y; simp only [L, sublinearSepSeparation, u_s,
          show y + logarithmicGraphStep + (θ : ℂ) * I = y + (θ : ℂ) * I + logarithmicGraphStep by ring]
      rw [hcomp_L] at hgs
      have hgx_pos : 0 < sublinearSepSeparation u (γ x) := by
        simpa [sublinearSepSeparation, u_s, γ,
          show (x : ℂ) + logarithmicGraphStep + (θ : ℂ) * I = γ x + logarithmicGraphStep by simp [γ]; ring] using
          hpos_s (x : ℂ) hcenter
      have hLsm : ContDiffAt ℝ 1 L (γ x) := by
        have h1 := hsub_graph x hx (x : ℂ) ⟨by simp [Real.log_exp]; linarith only [hNS],
          by simp; nlinarith only [hNS, hpi]⟩
        have h2 := hsub_graph x hx ((x : ℂ) + logarithmicGraphStep)
          ⟨by simp [logarithmicGraphStep, Real.log_exp]; linarith only [hNS],
           by simp [logarithmicGraphStep, abs_of_pos (by positivity : 0 < 2 * Real.pi)]; nlinarith only [hNS, hpi]⟩
        have hcomm : (x : ℂ) + logarithmicGraphStep + (θ : ℂ) * I = γ x + logarithmicGraphStep := by simp [γ]; ring
        rw [hcomm] at h2
        have hw_sm : ContDiffAt ℝ 1 (sublinearSepSeparation u) (γ x) :=
          (((mg.smooth _ h2).of_le (by simp)).comp (γ x) (contDiffAt_id.add contDiffAt_const)).sub
            ((mg.smooth _ h1).of_le (by simp))
        exact hw_sm.log hgx_pos.ne'
      refine ⟨hLsm, ?_⟩
      unfold sublinearSepGradSq at hgs
      rw [fderiv_comp_add_right] at hgs
      have h1 : fderiv ℝ L (γ x) 1 ^ 2 ≤ part3SepExp ^ 2 := by
        change fderiv ℝ L (γ x) 1 ^ 2 + fderiv ℝ L (γ x) I ^ 2 ≤ part3SepExp ^ 2 at hgs
        linarith only [hgs, sq_nonneg (fderiv ℝ L (γ x) I)]
      exact (abs_le.mp (abs_le_of_sq_le_sq h1 part3SepExp_pos.le)).1
    have hderiv : ∀ x ∈ Icc (Real.log ρ_mid) (Real.log ρ),
        HasDerivAt (fun t => -L (γ t)) (-(fderiv ℝ L (γ x) 1)) x := fun x hx => by
      have hline : HasDerivAt γ 1 x := by
        simpa [γ] using ((hasDerivAt_id x).ofReal_comp).add_const ((θ : ℂ) * I)
      exact (((hgrad_ray x hx).1.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt x hline).neg
    have hmvt := (convex_Icc (Real.log ρ_mid) (Real.log ρ)).image_sub_le_mul_sub_of_deriv_le
      (f := fun t => -L (γ t))
      (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [(hderiv x (interior_subset hx)).deriv]; linarith only [(hgrad_ray x (interior_subset hx)).2])
      (Real.log ρ_mid) (left_mem_Icc.mpr hlog_le) (Real.log ρ) (right_mem_Icc.mpr hlog_le) hlog_le
    have hpos_end : ∀ x ∈ Icc (Real.log ρ_mid) (Real.log ρ), 0 < sublinearSepSeparation u (γ x) := by
      intro x hx
      have hNS := part3SepSheets_gt_ten; have hpi := Real.pi_pos
      have h1 := hsub_graph x hx (x : ℂ) ⟨by simp [Real.log_exp]; linarith only [hNS],
        by simp; nlinarith only [hNS, hpi]⟩
      have h2 := hsub_graph x hx ((x : ℂ) + logarithmicGraphStep)
        ⟨by simp [logarithmicGraphStep, Real.log_exp]; linarith only [hNS],
         by simp [logarithmicGraphStep, abs_of_pos (by positivity : 0 < 2 * Real.pi)]; nlinarith only [hNS, hpi]⟩
      have hcomm : (x : ℂ) + logarithmicGraphStep + (θ : ℂ) * I = γ x + logarithmicGraphStep := by simp [γ]; ring
      rw [hcomm] at h2; exact hpos _ h1 h2
    have hw_mid_pos := hpos_end (Real.log ρ_mid) (left_mem_Icc.mpr hlog_le)
    have hw_ρ_pos := hpos_end (Real.log ρ) (right_mem_Icc.mpr hlog_le)
    have hrat_le : (r_in / ρ) ^ part3SepExp ≤ (ρ_mid / ρ) ^ part3SepExp :=
      Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hrm_ge hρ_pos.le) part3SepExp_pos.le
    have hrat_eq : (ρ_mid / ρ) ^ part3SepExp = Real.exp (-(part3SepExp * (Real.log ρ - Real.log ρ_mid))) := by
      rw [Real.rpow_def_of_pos (div_pos hρm_pos hρ_pos), Real.log_div hρm_pos.ne' hρ_pos.ne']
      congr 1; ring
    have hstep1 : (ρ_mid / ρ) ^ part3SepExp * sublinearSepSeparation u (γ (Real.log ρ_mid)) ≤
        sublinearSepSeparation u (γ (Real.log ρ)) := by
      rw [hrat_eq, ← Real.exp_log hw_mid_pos, ← Real.exp_add, ← Real.exp_log hw_ρ_pos]
      exact Real.exp_le_exp.mpr (by dsimp [L] at hmvt; linarith only [hmvt])
    calc (c_in / minimalGraphSeparationHarnackConstant ^ n_h) * (r_in / ρ) ^ part3SepExp
        ≤ (c_in / minimalGraphSeparationHarnackConstant ^ n_h) * (ρ_mid / ρ) ^ part3SepExp :=
          mul_le_mul_of_nonneg_left hrat_le (by positivity)
      _ = (ρ_mid / ρ) ^ part3SepExp * (c_in / minimalGraphSeparationHarnackConstant ^ n_h) := mul_comm _ _
      _ ≤ (ρ_mid / ρ) ^ part3SepExp * sublinearSepSeparation u (γ (Real.log ρ_mid)) :=
          mul_le_mul_of_nonneg_left hw_mid_ge (by positivity)
      _ ≤ sublinearSepSeparation u (γ (Real.log ρ)) := hstep1

/-- **Node C4 (CM IV Lemma III.1.6, general `AlmostFlatMultigraph` form).** -/
theorem thin_slab_lemma_III16_general {P : Type*} [TopologicalSpace P]
    {X : P → Fin 3 → ℝ} {κ : P → ℝ} {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}
    {Ψ : ℂ → P} {u : ℂ → ℝ} {ρ₁ ρ₂ α : ℝ} {N : ℕ} {ε r_in ρ θ c_in : ℝ} {n_h : ℕ}
    (mg : AlmostFlatMultigraph X κ T Ψ u ρ₁ ρ₂ α N ε)
    (hρ₁ : 0 < ρ₁) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) (hN : 2 ≤ N)
    (hsign : (∀ w ∈ almostFlatLogRegion ρ₁ ρ₂ α N,
        w + logarithmicGraphStep ∈ almostFlatLogRegion ρ₁ ρ₂ α N →
        0 < sublinearSepSeparation u w) ∨
      (∀ w ∈ almostFlatLogRegion ρ₁ ρ₂ α N,
        w + logarithmicGraphStep ∈ almostFlatLogRegion ρ₁ ρ₂ α N →
        sublinearSepSeparation u w < 0))
    (hr_in_low : Real.exp (1 / 2) * ρ₁ < r_in)
    (hρ_low : r_in ≤ ρ) (hρ_high : Real.exp (part3SepSheets + 1) * ρ < ρ₂)
    (hθ₁ : α + Real.pi * part3SepSheets + 2 * Real.pi + 2 ≤ θ)
    (hθ₂ : θ ≤ α + 2 * Real.pi * (N : ℝ) - (Real.pi * part3SepSheets + 4 * Real.pi + 2))
    (hc_in0 : 0 ≤ c_in)
    (hc_in : c_in ≤ |sublinearSepSeparation u ((Real.log r_in : ℂ) + (θ : ℂ) * I)|)
    (hn_h : 8 * (part3SepSheets + 1) < (n_h : ℝ)) :
    (c_in / minimalGraphSeparationHarnackConstant ^ n_h) * (r_in / ρ) ^ part3SepExp ≤
      |sublinearSepSeparation u ((Real.log ρ : ℂ) + (θ : ℂ) * I)| := by
  have hr_in_pos : 0 < r_in := lt_of_lt_of_le (by positivity) hr_in_low.le
  have hρ_pos : 0 < ρ := lt_of_lt_of_le hr_in_pos hρ_low
  have hsep_mem : ∀ t : ℝ, Real.log r_in ≤ t → t ≤ Real.log ρ →
      ((t : ℂ) + (θ : ℂ) * I) ∈ almostFlatLogRegion ρ₁ ρ₂ α N ∧
      ((t : ℂ) + (θ : ℂ) * I) + logarithmicGraphStep ∈ almostFlatLogRegion ρ₁ ρ₂ α N := by
    intro t ht1 ht2
    have hre1 : Real.log ρ₁ < t := (Real.log_lt_log hρ₁ (lt_of_le_of_lt
      (by nlinarith only [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1 / 2), hρ₁]) hr_in_low)).trans_le ht1
    have hre2 : t < Real.log ρ₂ := ht2.trans_lt (Real.log_lt_log hρ_pos (lt_of_le_of_lt
      (by nlinarith only [Real.one_le_exp (by linarith only [part3SepSheets_gt_ten] : (0 : ℝ) ≤ part3SepSheets + 1), hρ_pos]) hρ_high))
    have hpi := Real.pi_pos; have hNS := part3SepSheets_gt_ten
    refine ⟨⟨by simpa using hre1, by simpa using hre2, by simpa using (by nlinarith only [hθ₁, hpi, hNS] : α < θ),
        by simpa using (by nlinarith only [hθ₂, hpi, hNS] : θ < α + 2 * Real.pi * (N : ℝ))⟩,
      ⟨by simpa [logarithmicGraphStep] using hre1, by simpa [logarithmicGraphStep] using hre2,
        by simp [logarithmicGraphStep]; nlinarith only [hθ₁, hpi, hNS],
        by simp [logarithmicGraphStep]; nlinarith only [hθ₂, hpi, hNS]⟩⟩
  have h1 := hsep_mem (Real.log r_in) le_rfl (Real.log_le_log hr_in_pos hρ_low)
  have h2 := hsep_mem (Real.log ρ) (Real.log_le_log hr_in_pos hρ_low) le_rfl
  rcases hsign with hp | hn
  · rw [abs_of_pos (hp _ h1.1 h1.2)] at hc_in
    rw [abs_of_pos (hp _ h2.1 h2.2)]
    exact thin_slab_lemma_III16_pos mg hρ₁ hε0 hε hN hp hr_in_low hρ_low hρ_high hθ₁ hθ₂ hc_in0 hc_in hn_h
  · have hmg' := almostFlatMultigraph_flip_sign mg
    have hp' : ∀ w ∈ almostFlatLogRegion ρ₁ ρ₂ α N,
        w + logarithmicGraphStep ∈ almostFlatLogRegion ρ₁ ρ₂ α N →
        0 < sublinearSepSeparation (fun z => -u z) w := fun w hw hw2 => by
      have hneg := hn w hw hw2; unfold sublinearSepSeparation at hneg ⊢; linarith only [hneg]
    have hc' : c_in ≤ sublinearSepSeparation (fun z => -u z) ((Real.log r_in : ℂ) + (θ : ℂ) * I) := by
      rw [abs_of_neg (hn _ h1.1 h1.2)] at hc_in
      unfold sublinearSepSeparation at hc_in ⊢; linarith only [hc_in]
    have hres := thin_slab_lemma_III16_pos hmg' hρ₁ hε0 hε hN hp' hr_in_low hρ_low hρ_high hθ₁ hθ₂ hc_in0 hc' hn_h
    rw [abs_of_neg (hn _ h2.1 h2.2)]
    unfold sublinearSepSeparation at hres ⊢; linarith only [hres]

/-! ## Node C8: Curvature smallness on `Ê` -/

/-- **Node C8 (CM IV `|x|² |A|² ≤ C` on `Ê ∩ B_{R_loc/(5 C₂)} \ B_{2 s}`).** -/
theorem thin_slab_Ehat_curvature_bound {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀} {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₂ C₃ : ℝ}
    (g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃)
    (oh : ThinSlabOtherHalfData d g) (hN : 1 ≤ N)
    (hs : 0 < s) (hC₂ : 0 < C₂) (hscale : 4 * C₂ * s < R_loc)
    (hε0 : 0 ≤ ε) (hε1000 : ε ≤ 1 / 1000) (hNε : 2 * Real.pi * (N : ℝ) * ε ≤ 1 / 2)
    {q : M} (hq : q ∈ oh.Ehat)
    (hlow : 2 * s < dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)))
    (hhigh : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) < R_loc / (5 * C₂)) :
    dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) * surfaceCurvatureScale Y q ≤
      25 / 1000 := by
  have hg_h := g.height_linear_bound_all hN hs hC₂ hscale hε0 hNε
  obtain ⟨T₂, Ψ₂, u₂, α₂, mg₂, hu₂_h, hcover⟩ := oh.other_half_graph
  have hu₂_24 : ∀ w ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) α₂ (N - 2),
      |u₂ w| ≤ 24 * Real.exp w.re := fun w hw =>
    (hu₂_h w hw).trans (by nlinarith only [Real.exp_pos w.re])
  have hcurv_of : ∀ {ρ₁ ρ₂ : ℝ} {N' : ℕ} {ε' : ℝ}
      {T' : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} {Ψ' : ℂ → M} {u' : ℂ → ℝ} {α' : ℝ},
      ε' ≤ 1 / 1000 →
      AlmostFlatMultigraph (fun p => Y p - Y y) (surfaceCurvatureScale Y) T' Ψ' u'
        ρ₁ ρ₂ α' N' ε' →
      (∀ w ∈ almostFlatLogRegion ρ₁ ρ₂ α' N', |u' w| ≤ 24 * Real.exp w.re) →
      (∃ w ∈ almostFlatLogRegion ρ₁ ρ₂ α' N', Ψ' w = q) →
      dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) * surfaceCurvatureScale Y q ≤
        25 / 1000 := by
    intro ρ₁ ρ₂ N' ε' T' Ψ' u' α' hε' mg' hu' ⟨w, hw, hΨq⟩
    subst hΨq
    have hdist_le : dist (coordinateToEuclidean (Y (Ψ' w))) (coordinateToEuclidean (Y y)) ≤
        25 * Real.exp w.re := by
      have hnorm_eq : dist (coordinateToEuclidean (Y (Ψ' w))) (coordinateToEuclidean (Y y)) =
          ‖coordinateToEuclidean (T' (Y (Ψ' w) - Y y))‖ := by
        rw [orthogonal_coord_norm_eq mg'.orthogonal, dist_eq_norm, ← map_sub]
      rw [hnorm_eq, mg'.graph w hw]
      apply le_of_sq_le_sq _ (by positivity)
      rw [← real_inner_self_eq_norm_sq, coordinateToEuclidean_apply,
        EuclideanSpace.inner_toLp_toLp, star_trivial]
      simp only [dotProduct, Fin.sum_univ_three, logarithmicGraph, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have hexp_sq : (exp w).re ^ 2 + (exp w).im ^ 2 = Real.exp w.re ^ 2 := by
        rw [← Complex.norm_exp, Complex.sq_norm, Complex.normSq_apply]; ring
      have hu_sq : u' w ^ 2 ≤ (24 * Real.exp w.re) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hu' w hw) 2
      nlinarith only [hexp_sq, hu_sq, Real.exp_pos w.re]
    have hcurv := mg'.curvature w hw
    have hκ0 : 0 ≤ surfaceCurvatureScale Y (Ψ' w) := surfaceCurvatureScale_nonnegative _ _
    have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt zero_le_one (by norm_num)]; norm_num
    have hκ_exp : surfaceCurvatureScale Y (Ψ' w) * Real.exp w.re ≤ 1 / 1000 := by
      have h1 : 1 * (surfaceCurvatureScale Y (Ψ' w) * Real.exp w.re) ≤
          Real.sqrt 2 * (surfaceCurvatureScale Y (Ψ' w) * Real.exp w.re) :=
        mul_le_mul_of_nonneg_right hsqrt2 (mul_nonneg hκ0 (Real.exp_pos _).le)
      linarith only [h1, hcurv, hε']
    calc dist (coordinateToEuclidean (Y (Ψ' w))) (coordinateToEuclidean (Y y)) *
            surfaceCurvatureScale Y (Ψ' w)
        ≤ (25 * Real.exp w.re) * surfaceCurvatureScale Y (Ψ' w) :=
          mul_le_mul_of_nonneg_right hdist_le hκ0
      _ = 25 * (surfaceCurvatureScale Y (Ψ' w) * Real.exp w.re) := by ring
      _ ≤ 25 / 1000 := by linarith only [hκ_exp]
  rcases hcover q hq hlow hhigh with h1 | h2
  · exact hcurv_of hε1000 g.mg hg_h h1
  · exact hcurv_of le_rfl mg₂ hu₂_24 h2

/-! ## Node C6: Lemma III.1.2 (next blow-up pair below, Alt (1) and Alt (2)) -/

/-- **Node C6 (CM IV Lemma III.1.2, Direct T5 Bypass form).** -/
theorem thin_slab_lemma_III12 {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r β : ℝ}
    (c : ThinSlabPart3Constants) (d : ThinSlabVerticalDisk M Y V r β)
    {y : M} {s R_loc : ℝ}
    (pair : ThinSlabPairIII11 d c.C₁ c.R₁ y s)
    (hR : 0 < R_loc) (hinside : dist (coordinateToEuclidean (Y y)) 0 + R_loc < 2 * r)
    (hscale : 4 * c.C₄ * c.C₂ * s < R_loc)
    (g : ThinSlabPairGraph d y s R_loc part3N c.ε c.C₂ c.C₃)
    (oh : ThinSlabOtherHalfData d g) :
    ∃ (y1 : M) (s1 : ℝ),
      ThinSlabPairIII11 d c.C₁ c.R₁ y1 s1 ∧
      y1 ∈ oh.SigmaMinus ∧
      y1 ∈ thinSlabExtrinsicBallComponent Y V y (c.C₄ * s) ∧
      thinSlabIntrinsicClosedBall d y1 (c.R₁ * s1) ⊆
        oh.SigmaMinus \ (oh.E ∪ thinSlabExtrinsicBallComponent Y V y (4 * s)) ∧
      dist (coordinateToEuclidean (Y y1)) (coordinateToEuclidean (Y y)) < c.C₄ * s ∧
      s1 < c.C₄ * s := by
  have hs : 0 < s := pair.s_pos
  have hC₁ : 1 ≤ c.C₁ := c.hC₁
  have hC₂ : 8 ≤ c.C₂ := c.hC₂
  have hR₁ : 8 ≤ c.R₁ := c.hR₁
  have hC₄ : 32 ≤ c.C₄ := c.hC₄
  have hN1 : 1 ≤ part3N := le_trans (by norm_num) part3N_ge_30
  have hκ_cont : Continuous (surfaceCurvatureScale Y) :=
    surfaceCurvatureScale_continuous d.regular d.minimal
  have hC₂s_pos : 0 < c.C₂ * s := by nlinarith only [hC₂, hs]
  have hC₄s_pos : 0 < c.C₄ * s := by nlinarith only [hC₄, hs]
  have h4C₂s : 4 * c.C₂ * s < R_loc := by
    have h1 : 4 * (c.C₂ * s) ≤ 4 * c.C₄ * (c.C₂ * s) := by nlinarith only [hC₄, hC₂s_pos]
    linarith only [h1, hscale]
  have h4C₄C₂s_eq : 4 * c.C₄ * c.C₂ * s = 4 * c.C₂ * (c.C₄ * s) := by ring
  have hC₄s_lt_R4C₂ : c.C₄ * s < R_loc / (4 * c.C₂) := by
    rw [lt_div_iff₀ (by linarith only [hC₂])]; linarith only [hscale, h4C₄C₂s_eq]
  have hR₁C₄ : 32 * 8 ≤ c.R₁ * c.C₄ := by nlinarith only [hR₁, hC₄]
  have hpstar := c.pStar_C₄ M Y V r β d y s R_loc pair hR hinside hscale g oh
  rcases hpstar with ⟨z, hz_sm, hz_comp, hz_far, hz_curv⟩ |
      ⟨z, hz_sm, hz_comp, hz_near, _hz_not8, hz_ball, hz_curv⟩
  · have hzV : z ∈ V := (connectedComponentIn_subset _ _ hz_comp).1
    have hz_dist_lt : dist (coordinateToEuclidean (Y z)) (coordinateToEuclidean (Y y)) <
        c.C₄ * s / 2 := mem_ball.mp (connectedComponentIn_subset _ _ hz_comp).2
    have hR_lt_8C₂ : dist (coordinateToEuclidean (Y z)) (coordinateToEuclidean (Y y)) <
        R_loc / (8 * c.C₂) := by
      have h1 : R_loc / (4 * c.C₂) / 2 = R_loc / (8 * c.C₂) := by ring
      linarith only [hz_dist_lt, hC₄s_lt_R4C₂, h1]
    have hR_lt_5C₂ : dist (coordinateToEuclidean (Y z)) (coordinateToEuclidean (Y y)) <
        R_loc / (5 * c.C₂) := by
      have h1 : R_loc / (8 * c.C₂) ≤ R_loc / (5 * c.C₂) :=
        div_le_div_of_nonneg_left hR.le (by linarith only [hC₂]) (by linarith only [hC₂])
      linarith only [hR_lt_8C₂, h1]
    have hR_lt_4C₂ : dist (coordinateToEuclidean (Y z)) (coordinateToEuclidean (Y y)) <
        R_loc / (4 * c.C₂) := by linarith only [hz_dist_lt, hC₄s_lt_R4C₂, hC₄s_pos]
    have hz_not_Ehat : z ∉ oh.Ehat := by
      intro hEhat
      have hbd := thin_slab_Ehat_curvature_bound g oh hN1 hs (by linarith only [hC₂]) h4C₂s
        c.hε_pos.le c.hε_le_1000 (c.hε_height_budget.trans (by norm_num)) hEhat
        (by linarith only [hz_far, hs]) hR_lt_5C₂
      have h25 : (25 : ℝ) / 1000 < 32 * c.R₁ * c.C₁ := by nlinarith only [hR₁, hC₁]
      linarith only [hz_curv, hbd, h25]
    have hball_sm : thinSlabIntrinsicClosedBall d z
        (dist (coordinateToEuclidean (Y z)) (coordinateToEuclidean (Y y)) / 2) ⊆ oh.SigmaMinus :=
      oh.intrinsic_ball_in_SigmaMinus z hz_sm hz_not_Ehat (by linarith only [hz_far, hs])
        (by
          have h1 : R_loc / (8 * c.C₂) * 3 / 2 < R_loc / (5 * c.C₂) := by
            have hpos : 0 < R_loc / c.C₂ := div_pos hR (by linarith only [hC₂])
            have ha : R_loc / (8 * c.C₂) * 3 / 2 = (3 / 16) * (R_loc / c.C₂) := by ring
            have hb : R_loc / (5 * c.C₂) = (1 / 5) * (R_loc / c.C₂) := by ring
            linarith only [hpos, ha, hb]
          linarith only [hR_lt_8C₂, h1])
    set R_pick : ℝ := dist (coordinateToEuclidean (Y z)) (coordinateToEuclidean (Y y)) / 4 with hR_pick_def
    have hR_pick_pos : 0 < R_pick := by rw [hR_pick_def]; linarith only [hz_far, hs]
    have h2R_eq : 2 * R_pick = dist (coordinateToEuclidean (Y z)) (coordinateToEuclidean (Y y)) / 2 := by
      rw [hR_pick_def]; ring
    have hz_in : dist (coordinateToEuclidean (Y z)) 0 + 2 * R_pick < 2 * r := by
      have htri := dist_triangle (coordinateToEuclidean (Y z)) (coordinateToEuclidean (Y y)) 0
      rw [h2R_eq]
      have h1 : (3 / 2 : ℝ) * dist (coordinateToEuclidean (Y z)) (coordinateToEuclidean (Y y)) < R_loc := by
        have h2 : R_loc / (4 * c.C₂) ≤ R_loc / 32 :=
          div_le_div_of_nonneg_left hR.le (by norm_num) (by linarith only [hC₂])
        linarith only [hR_lt_4C₂, h2, hR]
      linarith only [htri, hinside, h1]
    have hκz_pos : 0 < surfaceCurvatureScale Y z := by
      have hpos : 0 < 32 * c.R₁ * c.C₁ := by nlinarith only [hR₁, hC₁]
      have hd_pos : 0 < dist (coordinateToEuclidean (Y z)) (coordinateToEuclidean (Y y)) := by
        linarith only [hz_far, hs]
      nlinarith only [hz_curv, hpos, hd_pos]
    obtain ⟨y1, ρ, hy1V, hρ_pos, hρ_le, hsub_open, hscale_pick, hκy_pos, hbound⟩ :=
      thin_slab_intrinsic_point_selection d hzV hR_pick_pos hz_in hκ_cont hκz_pos
    set s1 : ℝ := c.C₁ / surfaceCurvatureScale Y y1
    have hs1_pos : 0 < s1 := div_pos (by linarith only [hC₁]) hκy_pos
    have hκy_eq : surfaceCurvatureScale Y y1 = c.C₁ / s1 := by dsimp [s1]; field_simp [hκy_pos.ne']
    have hR₁s_le_ρ : c.R₁ * s1 ≤ ρ := by
      have h1 : 8 * c.R₁ * c.C₁ ≤ ρ * (c.C₁ / s1) := by
        rw [← hκy_eq]
        have h4R : dist (coordinateToEuclidean (Y z)) (coordinateToEuclidean (Y y)) = 4 * R_pick := by
          rw [hR_pick_def]; ring
        rw [h4R] at hz_curv
        linarith only [hz_curv, hscale_pick]
      have h2 : (8 * c.R₁ * s1) * c.C₁ ≤ ρ * c.C₁ := by
        have hm := mul_le_mul_of_nonneg_right h1 hs1_pos.le
        have heq : ρ * (c.C₁ / s1) * s1 = ρ * c.C₁ := by field_simp [hs1_pos.ne']
        have heq2 : 8 * c.R₁ * c.C₁ * s1 = (8 * c.R₁ * s1) * c.C₁ := by ring
        linarith only [hm, heq, heq2]
      have h3 : 8 * c.R₁ * s1 ≤ ρ := le_of_mul_le_mul_right h2 (by linarith only [hC₁])
      nlinarith only [h3, hR₁, hs1_pos]
    have hpair1 : ThinSlabPairIII11 d c.C₁ c.R₁ y1 s1 :=
      { memV := hy1V
        s_pos := hs1_pos
        scale_eq := hκy_eq
        intrinsic_controlled := fun q hq =>
          hbound q (hq.trans (ENNReal.ofReal_le_ofReal hR₁s_le_ρ)) }
    have hball_sub_open : thinSlabIntrinsicClosedBall d y1 (c.R₁ * s1) ⊆
        thinSlabIntrinsicOpenBall d z (2 * R_pick) :=
      fun q hq => hsub_open (hq.trans (ENNReal.ofReal_le_ofReal hR₁s_le_ρ))
    have hy1_open : y1 ∈ thinSlabIntrinsicOpenBall d z (2 * R_pick) :=
      hball_sub_open (by show thinSlabIntrinsicEDist d y1 y1 ≤ _; rw [thinSlabIntrinsicEDist_self]; exact zero_le)
    have hball_sub_all : thinSlabIntrinsicClosedBall d y1 (c.R₁ * s1) ⊆
        oh.SigmaMinus \ (oh.E ∪ thinSlabExtrinsicBallComponent Y V y (4 * s)) := by
      intro q hq
      have hq_open : thinSlabIntrinsicEDist d z q < ENNReal.ofReal (2 * R_pick) := hball_sub_open hq
      have hq_sm : q ∈ oh.SigmaMinus := hball_sm (by rw [← h2R_eq]; exact hq_open.le)
      refine ⟨hq_sm, ?_⟩
      rintro (hqE | hq4)
      · exact oh.disjoint_E_SigmaMinus.le_bot ⟨hqE, hq_sm⟩
      · have hq_d4 : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) < 4 * s :=
          mem_ball.mp (connectedComponentIn_subset _ _ hq4).2
        have hq_dz : dist (coordinateToEuclidean (Y z)) (coordinateToEuclidean (Y q)) ≤ 2 * R_pick :=
          dist_le_of_thinSlabIntrinsicEDist_le d (by positivity) hq_open.le
        have htri := dist_triangle (coordinateToEuclidean (Y z)) (coordinateToEuclidean (Y q))
          (coordinateToEuclidean (Y y))
        rw [h2R_eq] at hq_dz; linarith only [htri, hq_d4, hq_dz, hz_far]
    have hy1_sm : y1 ∈ oh.SigmaMinus :=
      (hball_sub_all (by show thinSlabIntrinsicEDist d y1 y1 ≤ _; rw [thinSlabIntrinsicEDist_self]; exact zero_le)).1
    have hy1_comp_z : y1 ∈ thinSlabExtrinsicBallComponent Y V z (2 * R_pick) :=
      mem_extrinsicBallComponent_of_intrinsicEDist_lt d hzV (by positivity) hz_in hy1_open
    have hy1_comp_y : y1 ∈ thinSlabExtrinsicBallComponent Y V y (c.C₄ * s) := by
      have hsub_ball : V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (coordinateToEuclidean (Y z)) (2 * R_pick) ⊆
          V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (coordinateToEuclidean (Y y)) (c.C₄ * s) := by
        intro q ⟨hqV, hqb⟩
        refine ⟨hqV, mem_ball.mpr ?_⟩
        change dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) < c.C₄ * s
        have htri := dist_triangle (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y z))
          (coordinateToEuclidean (Y y))
        have hqb' : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y z)) < 2 * R_pick :=
          mem_ball.mp hqb
        rw [h2R_eq] at hqb'; linarith only [htri, hqb', hz_dist_lt, hC₄s_pos]
      have hz_in_comp : z ∈ thinSlabExtrinsicBallComponent Y V y (c.C₄ * s) := by
        have hsub2 : V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (coordinateToEuclidean (Y y)) (c.C₄ * s / 2) ⊆
            V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (coordinateToEuclidean (Y y)) (c.C₄ * s) :=
          fun q ⟨hqV, hqb⟩ => ⟨hqV, ball_subset_ball (by nlinarith only [hC₄, hs]) hqb⟩
        exact connectedComponentIn_mono y hsub2 hz_comp
      have hz_self : z ∈ thinSlabExtrinsicBallComponent Y V z (2 * R_pick) :=
        mem_connectedComponentIn ⟨hzV, mem_ball_self (by positivity)⟩
      have hcomp_eq : thinSlabExtrinsicBallComponent Y V y (c.C₄ * s) =
          connectedComponentIn (V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (coordinateToEuclidean (Y y)) (c.C₄ * s)) z :=
        connectedComponentIn_eq hz_in_comp
      rw [hcomp_eq]
      exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hz_self
        ((connectedComponentIn_subset _ _).trans hsub_ball) hy1_comp_z
    have hy1_dist : dist (coordinateToEuclidean (Y y1)) (coordinateToEuclidean (Y y)) < c.C₄ * s :=
      mem_ball.mp (connectedComponentIn_subset _ _ hy1_comp_y).2
    have hs1_lt : s1 < c.C₄ * s := by
      have h1 : c.R₁ * s1 ≤ R_pick := hR₁s_le_ρ.trans hρ_le
      have h2 : R_pick < c.C₄ * s / 8 := by rw [hR_pick_def]; linarith only [hz_dist_lt]
      have h3 : s1 < c.R₁ * s1 := by nlinarith only [hR₁, hs1_pos]
      linarith only [h1, h2, h3, hC₄s_pos]
    exact ⟨y1, s1, hpair1, hy1_sm, hy1_comp_y, hball_sub_all, hy1_dist, hs1_lt⟩
  · have hzV : z ∈ V := (connectedComponentIn_subset _ _ hz_comp).1
    have hz_in : dist (coordinateToEuclidean (Y z)) 0 + 2 * s < 2 * r := by
      have htri := dist_triangle (coordinateToEuclidean (Y z)) (coordinateToEuclidean (Y y)) 0
      have h1 : 10 * s < R_loc := by
        have h2 : 10 * s ≤ 4 * c.C₂ * s := by nlinarith only [hC₂, hs]
        linarith only [h2, h4C₂s]
      linarith only [htri, hz_near, hinside, h1]
    have hκz_pos : 0 < surfaceCurvatureScale Y z := by
      have hpos : 0 < 32 * c.R₁ * c.C₁ := by nlinarith only [hR₁, hC₁]
      nlinarith only [hz_curv, hpos, hs]
    obtain ⟨y1, ρ, hy1V, hρ_pos, hρ_le, hsub_open, hscale_pick, hκy_pos, hbound⟩ :=
      thin_slab_intrinsic_point_selection d hzV hs hz_in hκ_cont hκz_pos
    set s1 : ℝ := c.C₁ / surfaceCurvatureScale Y y1
    have hs1_pos : 0 < s1 := div_pos (by linarith only [hC₁]) hκy_pos
    have hκy_eq : surfaceCurvatureScale Y y1 = c.C₁ / s1 := by dsimp [s1]; field_simp [hκy_pos.ne']
    have hR₁s_le_ρ : c.R₁ * s1 ≤ ρ := by
      have h1 : 4 * c.R₁ * c.C₁ ≤ ρ * (c.C₁ / s1) := by
        rw [← hκy_eq]; linarith only [hz_curv, hscale_pick]
      have h2 : (4 * c.R₁ * s1) * c.C₁ ≤ ρ * c.C₁ := by
        have hm := mul_le_mul_of_nonneg_right h1 hs1_pos.le
        have heq : ρ * (c.C₁ / s1) * s1 = ρ * c.C₁ := by field_simp [hs1_pos.ne']
        have heq2 : 4 * c.R₁ * c.C₁ * s1 = (4 * c.R₁ * s1) * c.C₁ := by ring
        linarith only [hm, heq, heq2]
      have h3 : 4 * c.R₁ * s1 ≤ ρ := le_of_mul_le_mul_right h2 (by linarith only [hC₁])
      nlinarith only [h3, hR₁, hs1_pos]
    have hpair1 : ThinSlabPairIII11 d c.C₁ c.R₁ y1 s1 :=
      { memV := hy1V
        s_pos := hs1_pos
        scale_eq := hκy_eq
        intrinsic_controlled := fun q hq =>
          hbound q (hq.trans (ENNReal.ofReal_le_ofReal hR₁s_le_ρ)) }
    have hball_sub_open : thinSlabIntrinsicClosedBall d y1 (c.R₁ * s1) ⊆
        thinSlabIntrinsicOpenBall d z (2 * s) :=
      fun q hq => hsub_open (hq.trans (ENNReal.ofReal_le_ofReal hR₁s_le_ρ))
    have hball_sub_all : thinSlabIntrinsicClosedBall d y1 (c.R₁ * s1) ⊆
        oh.SigmaMinus \ (oh.E ∪ thinSlabExtrinsicBallComponent Y V y (4 * s)) :=
      fun q hq => hz_ball (le_of_lt (show thinSlabIntrinsicEDist d z q < ENNReal.ofReal (2 * s) from
        hball_sub_open hq))
    have hy1_open : y1 ∈ thinSlabIntrinsicOpenBall d z (2 * s) :=
      hball_sub_open (by show thinSlabIntrinsicEDist d y1 y1 ≤ _; rw [thinSlabIntrinsicEDist_self]; exact zero_le)
    have hy1_sm : y1 ∈ oh.SigmaMinus :=
      (hball_sub_all (by show thinSlabIntrinsicEDist d y1 y1 ≤ _; rw [thinSlabIntrinsicEDist_self]; exact zero_le)).1
    have hy1_comp_z : y1 ∈ thinSlabExtrinsicBallComponent Y V z (2 * s) :=
      mem_extrinsicBallComponent_of_intrinsicEDist_lt d hzV (by positivity) hz_in hy1_open
    have hy1_comp_y : y1 ∈ thinSlabExtrinsicBallComponent Y V y (c.C₄ * s) := by
      have hsub_ball : V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (coordinateToEuclidean (Y z)) (2 * s) ⊆
          V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (coordinateToEuclidean (Y y)) (c.C₄ * s) := by
        intro q ⟨hqV, hqb⟩
        refine ⟨hqV, mem_ball.mpr ?_⟩
        change dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) < c.C₄ * s
        have htri := dist_triangle (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y z))
          (coordinateToEuclidean (Y y))
        have hqb' : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y z)) < 2 * s :=
          mem_ball.mp hqb
        nlinarith only [htri, hqb', hz_near, hC₄, hs]
      have hz_in_comp : z ∈ thinSlabExtrinsicBallComponent Y V y (c.C₄ * s) := by
        have hsub2 : V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (coordinateToEuclidean (Y y)) (c.C₄ * s / 2) ⊆
            V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (coordinateToEuclidean (Y y)) (c.C₄ * s) :=
          fun q ⟨hqV, hqb⟩ => ⟨hqV, ball_subset_ball (by nlinarith only [hC₄, hs]) hqb⟩
        exact connectedComponentIn_mono y hsub2 hz_comp
      have hz_self : z ∈ thinSlabExtrinsicBallComponent Y V z (2 * s) :=
        mem_connectedComponentIn ⟨hzV, mem_ball_self (by positivity)⟩
      have hcomp_eq : thinSlabExtrinsicBallComponent Y V y (c.C₄ * s) =
          connectedComponentIn (V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (coordinateToEuclidean (Y y)) (c.C₄ * s)) z :=
        connectedComponentIn_eq hz_in_comp
      rw [hcomp_eq]
      exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hz_self
        ((connectedComponentIn_subset _ _).trans hsub_ball) hy1_comp_z
    have hy1_dist : dist (coordinateToEuclidean (Y y1)) (coordinateToEuclidean (Y y)) < c.C₄ * s :=
      mem_ball.mp (connectedComponentIn_subset _ _ hy1_comp_y).2
    have hs1_lt : s1 < c.C₄ * s := by
      have h1 : c.R₁ * s1 ≤ s := hR₁s_le_ρ.trans hρ_le
      have h2 : s1 < c.R₁ * s1 := by nlinarith only [hR₁, hs1_pos]
      have h3 : s < c.C₄ * s := by nlinarith only [hC₄, hs]
      linarith only [h1, h2, h3]
    exact ⟨y1, s1, hpair1, hy1_sm, hy1_comp_y, hball_sub_all, hy1_dist, hs1_lt⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.thin_slab_lemma_III16_general
#print axioms TwoAxisHelicoid.thin_slab_Ehat_curvature_bound
#print axioms TwoAxisHelicoid.thin_slab_lemma_III12
