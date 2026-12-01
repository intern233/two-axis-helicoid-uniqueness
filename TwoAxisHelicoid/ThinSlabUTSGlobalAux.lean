import TwoAxisHelicoid.ThinSlabUTSBasics
import TwoAxisHelicoid.LogarithmicGraphRegularity
import TwoAxisHelicoid.RegularGraphCoordinates
import TwoAxisHelicoid.SmoothImmersionLeftInverse
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Global horizontal re-graphing helpers (block deviation, log perturbation, contraction inverse)
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Metric Matrix Topology Filter
open scoped Matrix RealInnerProductSpace ContDiff

/-- Reflection across the second horizontal coordinate `x₁ ↦ -x₁`. -/
def utsHorizontalReflect : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
  (show (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) from
    { toFun := fun v => ![v 0, -v 1, v 2]
      invFun := fun v => ![v 0, -v 1, v 2]
      left_inv := fun v => by ext j; fin_cases j <;> simp
      right_inv := fun v => by ext j; fin_cases j <;> simp
      map_add' := fun v w => by ext j; fin_cases j <;> simp; ring
      map_smul' := fun r v => by ext j; fin_cases j <;> simp }).toContinuousLinearEquiv

theorem utsHorizontalReflect_apply (v : Fin 3 → ℝ) :
    utsHorizontalReflect v = ![v 0, -v 1, v 2] := rfl

theorem utsHorizontalReflect_orth (v w : Fin 3 → ℝ) :
    utsHorizontalReflect v ⬝ᵥ utsHorizontalReflect w = v ⬝ᵥ w := by
  simp only [utsHorizontalReflect_apply, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem almostFlatMultigraph_conj_reflect {P : Type*} [TopologicalSpace P]
    {X : P → Fin 3 → ℝ} {κ : P → ℝ} {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}
    {Ψ : ℂ → P} {u : ℂ → ℝ} {ρ₁ ρ₂ α : ℝ} {N : ℕ} {ε : ℝ}
    (mg : AlmostFlatMultigraph X κ T Ψ u ρ₁ ρ₂ α N ε) :
    AlmostFlatMultigraph X κ (T.trans utsHorizontalReflect)
      (fun w => Ψ (starRingEnd ℂ w)) (fun w => u (starRingEnd ℂ w))
      ρ₁ ρ₂ (-(α + 2 * Real.pi * (N : ℝ))) N ε := by
  have hconj_mem : ∀ w ∈ almostFlatLogRegion ρ₁ ρ₂ (-(α + 2 * Real.pi * (N : ℝ))) N,
      (starRingEnd ℂ) w ∈ almostFlatLogRegion ρ₁ ρ₂ α N := by
    intro w hw
    exact ⟨by simpa using hw.1, by simpa using hw.2.1,
      by simp only [conj_im]; linarith [hw.2.2.2],
      by simp only [conj_im]; linarith [hw.2.2.1]⟩
  have hlog_eq : ∀ w, logarithmicGraph (fun z => u ((starRingEnd ℂ) z)) w =
      utsHorizontalReflect (logarithmicGraph u ((starRingEnd ℂ) w)) := by
    intro w
    have hexp : exp ((starRingEnd ℂ) w) = (starRingEnd ℂ) (exp w) := Complex.exp_conj w
    ext j; fin_cases j <;> simp [logarithmicGraph, utsHorizontalReflect_apply, hexp]
  refine
    { orthogonal := fun a b => by
        simp only [ContinuousLinearEquiv.trans_apply]; rw [utsHorizontalReflect_orth, mg.orthogonal]
      continuous := mg.continuous.comp conjCLE.continuous.continuousOn hconj_mem
      graph := fun w hw => by
        simp only [ContinuousLinearEquiv.trans_apply, mg.graph _ (hconj_mem w hw)]
        exact (hlog_eq w).symm
      smooth := fun w hw => (mg.smooth _ (hconj_mem w hw)).comp w conjCLE.contDiff.contDiffAt
      minimal := fun w hw => by
        have h1 := coordinate_minimal_orthogonal_affine utsHorizontalReflect utsHorizontalReflect_orth
          0 (mg.minimal _ (hconj_mem w hw))
        have h2 : coordinateMeanCurvature (utsHorizontalReflect ∘ logarithmicGraph u) ((starRingEnd ℂ) w) = 0 := by
          simpa only [zero_add, Function.comp_def] using h1
        have hsm : ContDiffAt ℝ 2 (utsHorizontalReflect ∘ logarithmicGraph u) ((starRingEnd ℂ) w) :=
          utsHorizontalReflect.contDiff.contDiffAt.comp _
            ((logarithmicGraph_contDiffAt (mg.smooth _ (hconj_mem w hw))).of_le (by norm_num))
        have h3 := minimal_surface_reparametrization hsm
          (conjCLE.contDiff.contDiffAt (n := 2)) h2
        have hfun : (utsHorizontalReflect ∘ logarithmicGraph u) ∘ (starRingEnd ℂ) =
            logarithmicGraph (fun z => u ((starRingEnd ℂ) z)) := by
          funext z; exact (hlog_eq z).symm
        rwa [hfun] at h3
      gradient := fun w hw => by
        have hdu := (mg.smooth _ (hconj_mem w hw)).differentiableAt (by simp)
        have hfd : fderiv ℝ (fun z => u ((starRingEnd ℂ) z)) w =
            (fderiv ℝ u ((starRingEnd ℂ) w)).comp conjCLE.toContinuousLinearMap :=
          (hdu.hasFDerivAt.comp w conjCLE.hasFDerivAt).fderiv
        rw [hfd]
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, conjCLE_apply,
          map_one, Complex.conj_I, map_neg, neg_sq]
        simpa using mg.gradient _ (hconj_mem w hw)
      curvature := fun w hw => by simpa using mg.curvature _ (hconj_mem w hw) }

/-- Helper 1: `2 × 2` horizontal projection block of `T.symm` is `e₀ * (I + L)` with `‖L z‖ ≤ 6 η² ‖z‖`. -/
theorem thin_slab_horizontal_block_deviation {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} {η : ℝ}
    (ortho : ∀ a b, T a ⬝ᵥ T b = a ⬝ᵥ b)
    (hη0 : 0 ≤ η) (hη : η ≤ 1 / 1000)
    (htilt : Real.sqrt ((T ![0, 0, 1] 0) ^ 2 + (T ![0, 0, 1] 1) ^ 2) ≤ η)
    (hdet : 0 < (spatialGraphProjection 0 1 (T.symm ![1, 0, 0])).re *
        (spatialGraphProjection 0 1 (T.symm ![0, 1, 0])).im -
      (spatialGraphProjection 0 1 (T.symm ![1, 0, 0])).im *
        (spatialGraphProjection 0 1 (T.symm ![0, 1, 0])).re) :
    let a₀ := spatialGraphProjection 0 1 (T.symm ![1, 0, 0])
    let a₁ := spatialGraphProjection 0 1 (T.symm ![0, 1, 0])
    let b := spatialGraphProjection 0 1 (T.symm ![0, 0, 1])
    let A : ℂ →L[ℝ] ℂ := Complex.reCLM.smulRight a₀ + Complex.imCLM.smulRight a₁
    ∃ (e₀ : ℂ) (θ₀ : ℝ) (L : ℂ →L[ℝ] ℂ),
      ‖e₀‖ = 1 ∧ Complex.exp ((θ₀ : ℂ) * I) = e₀ ∧ ‖b‖ ≤ η ∧
      (∀ z : ℂ, A z = e₀ * (z + L z)) ∧
      (∀ z : ℂ, ‖L z‖ ≤ 6 * η ^ 2 * ‖z‖) := by
  intro a₀ a₁ b A
  set v : Fin 3 → ℝ := T ![0, 0, 1] with hv_def
  set c₀ : Fin 3 → ℝ := T.symm ![1, 0, 0] with hc₀_def
  set c₁ : Fin 3 → ℝ := T.symm ![0, 1, 0] with hc₁_def
  set c₂ : Fin 3 → ℝ := T.symm ![0, 0, 1] with hc₂_def
  have hsin_sq : v 0 ^ 2 + v 1 ^ 2 ≤ η ^ 2 := by
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) htilt 2
    rwa [Real.sq_sqrt (by positivity)] at h1
  have hunit_v : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
    have h := ortho ![0, 0, 1] ![0, 0, 1]
    simp only [← hv_def, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h
    nlinarith only [h]
  have hR := orthogonal_symm ortho
  have hc02 : c₀ 2 = v 0 := by
    have h1 : c₀ 2 = c₀ ⬝ᵥ ![0, 0, 1] := by simp [dotProduct, Fin.sum_univ_three]
    rw [h1, hc₀_def, orthogonal_symm_dot_right ortho]; simp [dotProduct, Fin.sum_univ_three, hv_def]
  have hc12 : c₁ 2 = v 1 := by
    have h1 : c₁ 2 = c₁ ⬝ᵥ ![0, 0, 1] := by simp [dotProduct, Fin.sum_univ_three]
    rw [h1, hc₁_def, orthogonal_symm_dot_right ortho]; simp [dotProduct, Fin.sum_univ_three, hv_def]
  have hc22 : c₂ 2 = v 2 := by
    have h1 : c₂ 2 = c₂ ⬝ᵥ ![0, 0, 1] := by simp [dotProduct, Fin.sum_univ_three]
    rw [h1, hc₂_def, orthogonal_symm_dot_right ortho]; simp [dotProduct, Fin.sum_univ_three, hv_def]
  have ha0_sq : ‖a₀‖ ^ 2 = 1 - v 0 ^ 2 := by
    have h := hR ![1, 0, 0] ![1, 0, 0]
    rw [← hc₀_def] at h
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hc02] at h
    rw [Complex.sq_norm, Complex.normSq_apply]; change c₀ 0 * c₀ 0 + c₀ 1 * c₀ 1 = _
    nlinarith only [h]
  have ha1_sq : ‖a₁‖ ^ 2 = 1 - v 1 ^ 2 := by
    have h := hR ![0, 1, 0] ![0, 1, 0]
    rw [← hc₁_def] at h
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hc12] at h
    rw [Complex.sq_norm, Complex.normSq_apply]; change c₁ 0 * c₁ 0 + c₁ 1 * c₁ 1 = _
    nlinarith only [h]
  have ha01_dot : a₀.re * a₁.re + a₀.im * a₁.im = -v 0 * v 1 := by
    have h := hR ![1, 0, 0] ![0, 1, 0]
    rw [← hc₀_def, ← hc₁_def] at h
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hc02, hc12] at h
    change c₀ 0 * c₁ 0 + c₀ 1 * c₁ 1 = _
    nlinarith only [h]
  have hb_norm : ‖b‖ ≤ η := by
    have h := hR ![0, 0, 1] ![0, 0, 1]
    rw [← hc₂_def] at h
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hc22] at h
    apply le_of_sq_le_sq _ hη0
    rw [Complex.sq_norm, Complex.normSq_apply]; change c₂ 0 * c₂ 0 + c₂ 1 * c₂ 1 ≤ _
    nlinarith only [h, hunit_v, hsin_sq]
  have ha0_ge : 9 / 10 ≤ ‖a₀‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _); rw [ha0_sq]
    nlinarith only [hsin_sq, hη0, hη, sq_nonneg (v 1)]
  have ha0_pos : 0 < ‖a₀‖ := by linarith only [ha0_ge]
  have ha0_le : ‖a₀‖ ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one; rw [ha0_sq]; nlinarith only [sq_nonneg (v 0)]
  set e₀ : ℂ := (‖a₀‖⁻¹ : ℝ) • a₀ with he₀_def
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [he₀_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha0_pos),
      inv_mul_cancel₀ ha0_pos.ne']
  have he₀_ne : e₀ ≠ 0 := by intro h0; rw [h0, norm_zero] at he₀_norm; norm_num at he₀_norm
  set θ₀ : ℝ := Complex.arg e₀
  have he₀_exp : Complex.exp ((θ₀ : ℂ) * I) = e₀ := by
    have h := Complex.norm_mul_exp_arg_mul_I e₀; rw [he₀_norm, ofReal_one, one_mul] at h; exact h
  let L : ℂ →L[ℝ] ℂ :=
    (((ContinuousLinearMap.mulLeftRight ℝ ℂ e₀⁻¹ 1).restrictScalars ℝ).comp A) -
      ContinuousLinearMap.id ℝ ℂ
  have hL_apply (z : ℂ) : L z = e₀⁻¹ * A z - z := by
    change e₀⁻¹ * A z * 1 - z = e₀⁻¹ * A z - z; rw [mul_one]
  have hA_eq (z : ℂ) : A z = e₀ * (z + L z) := by
    rw [hL_apply, add_sub_cancel, ← mul_assoc, mul_inv_cancel₀ he₀_ne, one_mul]
  have hL1 : ‖L 1‖ ≤ η ^ 2 := by
    have hinv : e₀⁻¹ * a₀ = (‖a₀‖ : ℂ) := by
      rw [inv_mul_eq_iff_eq_mul₀ he₀_ne, he₀_def, Complex.real_smul, mul_right_comm,
        ← ofReal_mul, inv_mul_cancel₀ ha0_pos.ne', ofReal_one, one_mul]
    rw [hL_apply]
    change ‖e₀⁻¹ * ((1 : ℂ).re • a₀ + (1 : ℂ).im • a₁) - 1‖ ≤ η ^ 2
    rw [Complex.one_re, Complex.one_im, one_smul, zero_smul, add_zero, hinv,
      show ((‖a₀‖ : ℂ) - 1) = ((‖a₀‖ - 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith only [ha0_le])]
    have h1 : (1 - ‖a₀‖) * (1 + ‖a₀‖) = v 0 ^ 2 := by nlinarith only [ha0_sq]
    nlinarith only [h1, ha0_ge, hsin_sq, sq_nonneg (v 1)]
  have hLI : ‖L I‖ ≤ 5 * η ^ 2 := by
    rw [hL_apply]
    change ‖e₀⁻¹ * ((I : ℂ).re • a₀ + (I : ℂ).im • a₁) - I‖ ≤ 5 * η ^ 2
    rw [Complex.I_re, Complex.I_im, zero_smul, one_smul, zero_add]
    have he₀_inv : e₀⁻¹ = (starRingEnd ℂ) e₀ := by
      rw [Complex.inv_def, Complex.normSq_eq_norm_sq, he₀_norm]; simp
    rw [he₀_inv]
    have he₀_re : e₀.re = ‖a₀‖⁻¹ * a₀.re := by simp [he₀_def, Complex.real_smul]
    have he₀_im : e₀.im = ‖a₀‖⁻¹ * a₀.im := by simp [he₀_def, Complex.real_smul]
    have hre_e : ((starRingEnd ℂ) e₀ * a₁).re = -v 0 * v 1 / ‖a₀‖ := by
      rw [mul_re, conj_re, conj_im, he₀_re, he₀_im]
      have h1 : ‖a₀‖⁻¹ * a₀.re * a₁.re - -(‖a₀‖⁻¹ * a₀.im) * a₁.im =
          (a₀.re * a₁.re + a₀.im * a₁.im) / ‖a₀‖ := by field_simp [ha0_pos.ne']; ring
      rw [h1, ha01_dot]
    have hdet_eq : ((starRingEnd ℂ) e₀ * a₁).im = (a₀.re * a₁.im - a₀.im * a₁.re) / ‖a₀‖ := by
      rw [mul_im, conj_re, conj_im, he₀_re, he₀_im]
      field_simp [ha0_pos.ne']; ring
    have him_pos : 0 < ((starRingEnd ℂ) e₀ * a₁).im := by rw [hdet_eq]; exact div_pos hdet ha0_pos
    have him_sq : (((starRingEnd ℂ) e₀ * a₁).im) ^ 2 = (1 - (v 0 ^ 2 + v 1 ^ 2)) / ‖a₀‖ ^ 2 := by
      rw [hdet_eq, div_pow]; congr 1
      have hlag : (a₀.re * a₁.im - a₀.im * a₁.re) ^ 2 =
          (a₀.re ^ 2 + a₀.im ^ 2) * (a₁.re ^ 2 + a₁.im ^ 2) - (a₀.re * a₁.re + a₀.im * a₁.im) ^ 2 := by ring
      have h0' : a₀.re ^ 2 + a₀.im ^ 2 = ‖a₀‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have h1' : a₁.re ^ 2 + a₁.im ^ 2 = ‖a₁‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [hlag, h0', h1', ha0_sq, ha1_sq, ha01_dot]; ring
    have hre_abs : |((starRingEnd ℂ) e₀ * a₁).re| ≤ 2 * η ^ 2 := by
      rw [hre_e, abs_div, abs_of_pos ha0_pos, div_le_iff₀ ha0_pos]
      have hv0 : |v 0| ≤ η := abs_le_of_sq_le_sq (by nlinarith only [hsin_sq, sq_nonneg (v 1)]) hη0
      have hv1 : |v 1| ≤ η := abs_le_of_sq_le_sq (by nlinarith only [hsin_sq, sq_nonneg (v 0)]) hη0
      have h1 : |-v 0 * v 1| ≤ η ^ 2 := by
        rw [neg_mul, abs_neg, abs_mul]; nlinarith only [hv0, hv1, abs_nonneg (v 0), abs_nonneg (v 1)]
      nlinarith only [h1, ha0_ge, sq_nonneg η]
    have him_abs : |((starRingEnd ℂ) e₀ * a₁).im - 1| ≤ 2 * η ^ 2 := by
      have hsq_diff : (((starRingEnd ℂ) e₀ * a₁).im) ^ 2 - 1 = -v 1 ^ 2 / ‖a₀‖ ^ 2 := by
        rw [him_sq, ha0_sq]; have hne : 1 - v 0 ^ 2 ≠ 0 := by rw [← ha0_sq]; positivity
        field_simp [hne]; ring
      have hprod : |((starRingEnd ℂ) e₀ * a₁).im - 1| * (((starRingEnd ℂ) e₀ * a₁).im + 1) =
          v 1 ^ 2 / ‖a₀‖ ^ 2 := by
        have h1 : |(((starRingEnd ℂ) e₀ * a₁).im) ^ 2 - 1| = v 1 ^ 2 / ‖a₀‖ ^ 2 := by
          rw [hsq_diff, neg_div, abs_neg, abs_of_nonneg (by positivity)]
        rw [show (((starRingEnd ℂ) e₀ * a₁).im) ^ 2 - 1 =
          (((starRingEnd ℂ) e₀ * a₁).im - 1) * (((starRingEnd ℂ) e₀ * a₁).im + 1) by ring,
          abs_mul, abs_of_pos (show 0 < ((starRingEnd ℂ) e₀ * a₁).im + 1 by linarith only [him_pos])] at h1
        exact h1
      have h81 : (81 / 100 : ℝ) ≤ ‖a₀‖ ^ 2 := by nlinarith only [ha0_ge]
      have hv1_sq : v 1 ^ 2 / ‖a₀‖ ^ 2 ≤ 2 * η ^ 2 := by
        rw [div_le_iff₀ (sq_pos_of_pos ha0_pos)]
        nlinarith only [h81, sq_nonneg (v 0), hsin_sq, sq_nonneg η]
      nlinarith only [hprod, hv1_sq, him_pos, abs_nonneg (((starRingEnd ℂ) e₀ * a₁).im - 1)]
    have hnl := Complex.norm_le_abs_re_add_abs_im ((starRingEnd ℂ) e₀ * a₁ - I)
    simp only [sub_re, sub_im, Complex.I_re, Complex.I_im, sub_zero] at hnl
    linarith only [hnl, hre_abs, him_abs, sq_nonneg η]
  refine ⟨e₀, θ₀, L, he₀_norm, he₀_exp, hb_norm, hA_eq, fun z => ?_⟩
  rw [real_linear_complex_expansion L z]
  calc ‖z.re • L 1 + z.im • L I‖ ≤ |z.re| * ‖L 1‖ + |z.im| * ‖L I‖ := by
        simpa only [norm_smul, Real.norm_eq_abs] using norm_add_le (z.re • L 1) (z.im • L I)
    _ ≤ ‖z‖ * (η ^ 2) + ‖z‖ * (5 * η ^ 2) :=
        add_le_add (mul_le_mul (abs_re_le_norm z) hL1 (norm_nonneg _) (norm_nonneg _))
          (mul_le_mul (abs_im_le_norm z) hLI (norm_nonneg _) (norm_nonneg _))
    _ = 6 * η ^ 2 * ‖z‖ := by ring

/-- Helper 2: log-perturbation `h(w) = log(1 + E(w))` satisfies `‖h‖ ≤ 10 η` and `‖Dh‖ ≤ 1 / 50`. -/
theorem thin_slab_log_perturbation_bounds {u : ℂ → ℝ} {Ω : Set ℂ}
    {L : ℂ →L[ℝ] ℂ} {b' : ℂ} {ε η : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 1000) (hη0 : 0 ≤ η) (hη : η ≤ 1 / 1000)
    (hL : ∀ z : ℂ, ‖L z‖ ≤ 6 * η ^ 2 * ‖z‖) (hb' : ‖b'‖ ≤ η)
    (hsmooth : ∀ w ∈ Ω, ContDiffAt ℝ ∞ u w)
    (hgrad : ∀ w ∈ Ω, fderiv ℝ u w 1 ^ 2 + fderiv ℝ u w I ^ 2 ≤ ε ^ 2 * Real.exp (2 * w.re))
    (hheight : ∀ w ∈ Ω, |u w| ≤ 4 * Real.exp w.re) :
    let E : ℂ → ℂ := fun w => (L (exp w) + (u w : ℂ) * b') * exp (-w)
    let h : ℂ → ℂ := fun w => Complex.log (1 + E w)
    ∀ w ∈ Ω, ‖E w‖ ≤ 5 * η ∧ ‖h w‖ ≤ 10 * η ∧ ContDiffAt ℝ ∞ h w ∧ ‖fderiv ℝ h w‖ ≤ 1 / 50 := by
  intro E h w hw
  have hne : ‖exp (-w)‖ * ‖exp w‖ = 1 := by
    rw [← norm_mul, ← exp_add, neg_add_cancel, exp_zero, norm_one]
  have hE : ‖E w‖ ≤ 5 * η := by
    have h1 : ‖L (exp w) + (u w : ℂ) * b'‖ ≤ (6 * η ^ 2 + 4 * η) * ‖exp w‖ := by
      calc ‖L (exp w) + (u w : ℂ) * b'‖ ≤ ‖L (exp w)‖ + ‖(u w : ℂ) * b'‖ := norm_add_le _ _
        _ ≤ 6 * η ^ 2 * ‖exp w‖ + (4 * Real.exp w.re) * η := by
            apply add_le_add (hL (exp w))
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul (hheight w hw) hb' (norm_nonneg _) (by positivity)
        _ = (6 * η ^ 2 + 4 * η) * ‖exp w‖ := by rw [Complex.norm_exp]; ring
    calc ‖E w‖ = ‖L (exp w) + (u w : ℂ) * b'‖ * ‖exp (-w)‖ := norm_mul _ _
      _ ≤ (6 * η ^ 2 + 4 * η) * (‖exp (-w)‖ * ‖exp w‖) := by
          have := mul_le_mul_of_nonneg_right h1 (norm_nonneg (exp (-w))); linarith
      _ ≤ 5 * η := by rw [hne, mul_one]; nlinarith only [hη0, hη]
  have hh : ‖h w‖ ≤ 10 * η :=
    (norm_log_one_add_half_le_self (by linarith only [hE, hη])).trans (by linarith only [hE, hη0])
  have hslit : 1 + E w ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_of_norm_lt_one (by linarith only [hE, hη])
  have hE_sm : ContDiffAt ℝ ∞ E w := by
    have hexp : ContDiffAt ℝ ∞ Complex.exp w :=
      (show ContDiff ℂ ∞ Complex.exp from Complex.contDiff_exp).contDiffAt.restrict_scalars ℝ
    have hexp_neg : ContDiffAt ℝ ∞ (fun z : ℂ => Complex.exp (-z)) w :=
      ((show ContDiff ℂ ∞ Complex.exp from Complex.contDiff_exp).contDiffAt.restrict_scalars ℝ).comp
        w contDiffAt_id.neg
    have hu_c : ContDiffAt ℝ ∞ (fun z : ℂ => (u z : ℂ)) w :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp w (hsmooth w hw)
    exact ((L.contDiff.contDiffAt.comp w hexp).add (hu_c.mul contDiffAt_const)).mul hexp_neg
  have hh_sm : ContDiffAt ℝ ∞ h w := by
    have hlog_sm : ContDiffAt ℝ ∞ Complex.log (1 + E w) :=
      ((analyticAt_id (𝕜 := ℂ) (z := 1 + E w)).clog hslit).contDiffAt.restrict_scalars ℝ
    exact hlog_sm.comp w (contDiffAt_const.add hE_sm)
  have hh_df : ‖fderiv ℝ h w‖ ≤ 1 / 50 := by
    have hdu : DifferentiableAt ℝ u w := (hsmooth w hw).differentiableAt (by simp)
    have hexp_d : HasFDerivAt Complex.exp
        (((1 : ℂ →L[ℂ] ℂ).smulRight (exp w)).restrictScalars ℝ) w :=
      (Complex.hasDerivAt_exp w).hasFDerivAt.restrictScalars ℝ
    have hexp_neg_d : HasFDerivAt (fun z : ℂ => exp (-z))
        ((-((1 : ℂ →L[ℂ] ℂ).smulRight (exp (-w)))).restrictScalars ℝ) w := by
      have h1 : HasFDerivAt (fun z : ℂ => exp (-z))
          ((((1 : ℂ →L[ℂ] ℂ).smulRight (exp (-w))).restrictScalars ℝ).comp
            (-ContinuousLinearMap.id ℝ ℂ)) w :=
        ((Complex.hasDerivAt_exp (-w)).hasFDerivAt.restrictScalars ℝ).comp w (hasFDerivAt_id w).neg
      convert h1 using 1; ext z; simp
    have hterm1 : HasFDerivAt (fun z => L (exp z) + (u z : ℂ) * b')
        (L.comp (((1 : ℂ →L[ℂ] ℂ).smulRight (exp w)).restrictScalars ℝ) +
          ((ContinuousLinearMap.mulLeftRight ℝ ℂ 1 b').restrictScalars ℝ).comp
            (Complex.ofRealCLM.comp (fderiv ℝ u w))) w := by
      have hA := L.hasFDerivAt.comp w hexp_d
      have hB : HasFDerivAt (fun z : ℂ => (u z : ℂ) * b')
          (((ContinuousLinearMap.mulLeftRight ℝ ℂ 1 b').restrictScalars ℝ).comp
            (Complex.ofRealCLM.comp (fderiv ℝ u w))) w := by
        have huc := Complex.ofRealCLM.hasFDerivAt.comp w hdu.hasFDerivAt
        have hmul := ((ContinuousLinearMap.mulLeftRight ℝ ℂ 1 b').restrictScalars ℝ).hasFDerivAt (x := (u w : ℂ))
        simpa [Function.comp_def, ContinuousLinearMap.mulLeftRight_apply] using hmul.comp w huc
      exact hA.fun_add hB
    have hEd := hterm1.fun_mul hexp_neg_d
    let dlog : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.toSpanSingleton ℂ (1 + E w)⁻¹).restrictScalars ℝ
    have hlog_d : HasFDerivAt Complex.log dlog (1 + E w) :=
      (Complex.hasDerivAt_log hslit).hasFDerivAt.restrictScalars ℝ
    have hhd : HasFDerivAt h (dlog.comp (fderiv ℝ E w)) w := by
      simpa only [Function.comp_def] using
        hlog_d.comp w ((hE_sm.differentiableAt (by simp)).hasFDerivAt.const_add 1)
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro d
    rw [hhd.fderiv]
    have hhh_apply : (dlog.comp (fderiv ℝ E w)) d = fderiv ℝ E w d * (1 + E w)⁻¹ := by
      change (fderiv ℝ E w d) • (1 + E w)⁻¹ = _; exact smul_eq_mul _ _
    rw [hhh_apply, norm_mul, norm_inv]
    have hinv_le : ‖1 + E w‖⁻¹ ≤ 2 := by
      have htri := norm_sub_norm_le (1 : ℂ) (-E w)
      simp only [sub_neg_eq_add, norm_one, norm_neg] at htri
      rw [inv_le_comm₀ (by linarith only [htri, hE, hη]) (by norm_num)]
      linarith only [htri, hE, hη]
    have hEd_d : ‖fderiv ℝ E w d‖ ≤ 6 * η * ‖d‖ := by
      have hEd_apply : fderiv ℝ E w d =
          (L (exp w) + (u w : ℂ) * b') * (-(d * exp (-w))) +
            exp (-w) * (L (d * exp w) + ((fderiv ℝ u w d : ℂ) * b')) := by
        rw [hEd.fderiv]
        simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.coe_restrictScalars', _root_.neg_apply,
          ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
          ContinuousLinearMap.mulLeftRight_apply, Complex.ofRealCLM_apply, smul_eq_mul, one_mul]
      rw [hEd_apply]
      have hdu_le : |fderiv ℝ u w d| ≤ ε * ‖exp w‖ * ‖d‖ := by
        have hg := hgrad w hw
        have hexp := real_linear_complex_expansion (fderiv ℝ u w) d
        simp only [smul_eq_mul] at hexp; rw [hexp]
        apply abs_le_of_sq_le_sq _ (by positivity)
        have hdsq : d.re ^ 2 + d.im ^ 2 = ‖d‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
        have hesq : ‖exp w‖ ^ 2 = Real.exp (2 * w.re) := by rw [Complex.norm_exp, sq, ← Real.exp_add]; congr 1; ring
        rw [← hesq] at hg
        have hcs : (d.re * fderiv ℝ u w 1 + d.im * fderiv ℝ u w I) ^ 2 ≤
            ‖d‖ ^ 2 * (fderiv ℝ u w 1 ^ 2 + fderiv ℝ u w I ^ 2) := by
          rw [← hdsq]; nlinarith only [sq_nonneg (d.re * fderiv ℝ u w I - d.im * fderiv ℝ u w 1)]
        nlinarith only [hcs, hg, sq_nonneg ‖d‖]
      have h1 : ‖(L (exp w) + (u w : ℂ) * b') * (-(d * exp (-w)))‖ ≤ 5 * η * ‖d‖ := by
        have hrew : ‖(L (exp w) + (u w : ℂ) * b') * (-(d * exp (-w)))‖ = ‖E w‖ * ‖d‖ := by
          rw [norm_mul, norm_neg, norm_mul]; dsimp only [E]; rw [norm_mul]; ring
        rw [hrew]; exact mul_le_mul_of_nonneg_right hE (norm_nonneg d)
      have h2 : ‖exp (-w) * (L (d * exp w) + ((fderiv ℝ u w d : ℂ) * b'))‖ ≤ (6 * η ^ 2 + ε * η) * ‖d‖ := by
        rw [mul_comm, norm_mul]
        have h2a : ‖L (d * exp w) + (fderiv ℝ u w d : ℂ) * b'‖ ≤ (6 * η ^ 2 + ε * η) * ‖d‖ * ‖exp w‖ := by
          calc _ ≤ ‖L (d * exp w)‖ + ‖(fderiv ℝ u w d : ℂ) * b'‖ := norm_add_le _ _
            _ ≤ 6 * η ^ 2 * ‖d * exp w‖ + (ε * ‖exp w‖ * ‖d‖) * η := by
                apply add_le_add (hL _)
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
                exact mul_le_mul hdu_le hb' (norm_nonneg _) (by positivity)
            _ = (6 * η ^ 2 + ε * η) * ‖d‖ * ‖exp w‖ := by rw [norm_mul]; ring
        calc _ ≤ ((6 * η ^ 2 + ε * η) * ‖d‖ * ‖exp w‖) * ‖exp (-w)‖ := mul_le_mul_of_nonneg_right h2a (norm_nonneg _)
          _ = (6 * η ^ 2 + ε * η) * ‖d‖ * (‖exp (-w)‖ * ‖exp w‖) := by ring
          _ = (6 * η ^ 2 + ε * η) * ‖d‖ := by rw [hne, mul_one]
      have h6 : 6 * η ^ 2 + ε * η ≤ η := by nlinarith only [hη0, hη, hε0, hε]
      calc _ ≤ 5 * η * ‖d‖ + (6 * η ^ 2 + ε * η) * ‖d‖ := (norm_add_le _ _).trans (add_le_add h1 h2)
        _ ≤ 6 * η * ‖d‖ := by nlinarith only [h6, norm_nonneg d]
    calc ‖fderiv ℝ E w d‖ * ‖1 + E w‖⁻¹ ≤ (6 * η * ‖d‖) * 2 :=
          mul_le_mul hEd_d hinv_le (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
      _ ≤ (1 / 50 : ℝ) * ‖d‖ := by nlinarith only [hη0, hη, norm_nonneg d]
  exact ⟨hE, hh, hh_sm, hh_df⟩

/-- Helper 3: Banach fixed-point inversion of `F(w) = w + i θ₀ + h(w)` on `Ω_h`. -/
theorem thin_slab_log_contraction_inverse {h : ℂ → ℂ} {ρ₁ ρ₂ α θ₀ η : ℝ} {N : ℕ}
    (_hη0 : 0 ≤ η) (hη : η ≤ 1 / 1000) (hρ₁ : 0 < ρ₁) (hρ₁₂ : 4 * ρ₁ < ρ₂) (hN : 2 ≤ N)
    (hh_norm : ∀ w ∈ almostFlatLogRegion ρ₁ ρ₂ α N, ‖h w‖ ≤ 10 * η)
    (hh_sm : ∀ w ∈ almostFlatLogRegion ρ₁ ρ₂ α N, ContDiffAt ℝ ∞ h w)
    (hh_df : ∀ w ∈ almostFlatLogRegion ρ₁ ρ₂ α N, ‖fderiv ℝ h w‖ ≤ 1 / 50) :
    let α_h := α + θ₀ + 1
    let Ω_h := almostFlatLogRegion (2 * ρ₁) (ρ₂ / 2) α_h (N - 1)
    ∃ w_map : ℂ → ℂ,
      MapsTo w_map Ω_h (almostFlatLogRegion ρ₁ ρ₂ α N) ∧
      (∀ ξ ∈ Ω_h, w_map ξ + (θ₀ : ℂ) * I + h (w_map ξ) = ξ) ∧
      (∀ ξ ∈ Ω_h, ‖w_map ξ - (ξ - (θ₀ : ℂ) * I)‖ ≤ 10 * η) ∧
      (∀ ξ ∈ Ω_h, closedBall (ξ - (θ₀ : ℂ) * I) (1 / 2) ⊆ almostFlatLogRegion ρ₁ ρ₂ α N) ∧
      (∀ ξ ∈ Ω_h, ContDiffAt ℝ ∞ w_map ξ) := by
  classical
  intro α_h Ω_h
  have hball_sub (ξ : ℂ) (hξ : ξ ∈ Ω_h) :
      closedBall (ξ - (θ₀ : ℂ) * I) (1 / 2) ⊆ almostFlatLogRegion ρ₁ ρ₂ α N := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    have hre := abs_le.mp ((abs_re_le_norm _).trans hw)
    have him := abs_le.mp ((abs_im_le_norm _).trans hw)
    simp only [sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im,
      mul_zero, mul_one, sub_zero, add_zero] at hre him
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlog_l : Real.log (2 * ρ₁) = Real.log 2 + Real.log ρ₁ := Real.log_mul (by norm_num) hρ₁.ne'
    have hlog_u : Real.log (ρ₂ / 2) = Real.log ρ₂ - Real.log 2 := Real.log_div (by linarith) (by norm_num)
    have hpi3 : 3 < Real.pi := Real.pi_gt_three
    have hN1 : 1 ≤ N := by omega
    have hNcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hN1
    refine ⟨by linarith [hξ.1, hlog_l], by linarith [hξ.2.1, hlog_u], by linarith [hξ.2.2.1], ?_⟩
    have h2 := hξ.2.2.2; rw [hNcast] at h2; dsimp [α_h] at h2; linarith
  have hh_lip (ξ : ℂ) (hξ : ξ ∈ Ω_h) :
      LipschitzOnWith (1 / 50 : NNReal) h (closedBall (ξ - (θ₀ : ℂ) * I) (1 / 2)) :=
    Convex.lipschitzOnWith_of_nnnorm_fderiv_le
      (fun w hw => (hh_sm w (hball_sub ξ hξ hw)).differentiableAt (by simp))
      (fun w hw => by rw [← NNReal.coe_le_coe, coe_nnnorm]; exact hh_df w (hball_sub ξ hξ hw))
      (convex_closedBall _ _)
  have hexists (ξ : ℂ) (hξ : ξ ∈ Ω_h) :
      ∃ w ∈ closedBall (ξ - (θ₀ : ℂ) * I) (1 / 2), w + (θ₀ : ℂ) * I + h w = ξ := by
    let B := closedBall (ξ - (θ₀ : ℂ) * I) (1 / 2)
    let instCompleteB : CompleteSpace B := isClosed_closedBall.completeSpace_coe
    let x0 : B := ⟨ξ - (θ₀ : ℂ) * I, mem_closedBall_self (by norm_num)⟩
    let instNonemptyB : Nonempty B := ⟨x0⟩
    let Φ : B → B := fun w =>
      ⟨ξ - (θ₀ : ℂ) * I - h w.1, by
        rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]
        exact (hh_norm w.1 (hball_sub ξ hξ w.2)).trans (by linarith)⟩
    have hcontr : ContractingWith (1 / 50 : NNReal) Φ := by
      refine ⟨by norm_num, fun x y => ?_⟩
      change edist (ξ - (θ₀ : ℂ) * I - h x.1) (ξ - (θ₀ : ℂ) * I - h y.1) ≤ (1 / 50 : NNReal) * edist x.1 y.1
      rw [edist_sub_left]; exact hh_lip ξ hξ x.2 y.2
    let w_fix : B := hcontr.fixedPoint Φ
    refine ⟨w_fix.1, w_fix.2, ?_⟩
    have hval : ξ - (θ₀ : ℂ) * I - h w_fix.1 = w_fix.1 := congrArg Subtype.val hcontr.fixedPoint_isFixedPt
    linear_combination -hval
  let w_map : ℂ → ℂ := fun ξ => if hξ : ξ ∈ Ω_h then Classical.choose (hexists ξ hξ) else 0
  have hw_ball (ξ : ℂ) (hξ : ξ ∈ Ω_h) : w_map ξ ∈ closedBall (ξ - (θ₀ : ℂ) * I) (1 / 2) := by
    simp only [w_map, dite_eq_left, hξ]; exact (Classical.choose_spec (hexists ξ hξ)).1
  have hw_F (ξ : ℂ) (hξ : ξ ∈ Ω_h) : w_map ξ + (θ₀ : ℂ) * I + h (w_map ξ) = ξ := by
    simp only [w_map, dite_eq_left, hξ]; exact (Classical.choose_spec (hexists ξ hξ)).2
  have hw_mem (ξ : ℂ) (hξ : ξ ∈ Ω_h) : w_map ξ ∈ almostFlatLogRegion ρ₁ ρ₂ α N :=
    hball_sub ξ hξ (hw_ball ξ hξ)
  have hw_close (ξ : ℂ) (hξ : ξ ∈ Ω_h) : ‖w_map ξ - (ξ - (θ₀ : ℂ) * I)‖ ≤ 10 * η := by
    have hF := hw_F ξ hξ
    rw [show w_map ξ - (ξ - (θ₀ : ℂ) * I) = -h (w_map ξ) by linear_combination hF, norm_neg]
    exact hh_norm _ (hw_mem ξ hξ)
  have hw_contAt (ξ : ℂ) (hξ : ξ ∈ Ω_h) : ContinuousAt w_map ξ := by
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp (isOpen_almostFlatLogRegion _ _ _ _) ξ hξ
    set δ' := min δ (1 / 4)
    have hlip_loc : ∀ ξ' ∈ ball ξ δ', ‖w_map ξ' - w_map ξ‖ ≤ 2 * ‖ξ' - ξ‖ := by
      intro ξ' hξ'
      have hξ'_mem : ξ' ∈ Ω_h := hδ_sub (ball_subset_ball (min_le_left _ _) hξ')
      have hξ'_ball : w_map ξ' ∈ closedBall (ξ - (θ₀ : ℂ) * I) (1 / 2) := by
        rw [mem_closedBall, dist_eq_norm]
        have h1 := hw_close ξ' hξ'_mem
        have h2 : ‖ξ' - ξ‖ < 1 / 4 := by
          rw [← dist_eq_norm]; exact (mem_ball.mp hξ').trans_le (min_le_right _ _)
        have htri := norm_add_le (w_map ξ' - (ξ' - (θ₀ : ℂ) * I)) (ξ' - ξ)
        rw [show (w_map ξ' - (ξ' - (θ₀ : ℂ) * I)) + (ξ' - ξ) = w_map ξ' - (ξ - (θ₀ : ℂ) * I) by ring] at htri
        linarith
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
    linarith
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
      filter_upwards [(isOpen_almostFlatLogRegion _ _ _ _).mem_nhds hξ] with ξ' hξ'
      exact hw_F ξ' hξ'
    exact contDiffAt_of_comp_immersion hF_sm hF_inj (hw_contAt ξ hξ)
      (contDiffAt_id.congr_of_eventuallyEq hgerm)
  exact ⟨w_map, hw_mem, hw_F, hw_close, hball_sub, hw_sm⟩

/-- Helper 4: lower bound `‖exp δ - 1‖ ≥ (1 / 2) ‖δ‖` for `‖δ‖ ≤ 1 / 50`. -/
theorem norm_exp_sub_one_ge_half {δ : ℂ} (hδ : ‖δ‖ ≤ 1 / 50) :
    (1 / 2 : ℝ) * ‖δ‖ ≤ ‖exp δ - 1‖ := by
  have hderiv_e (t : ℝ) : HasDerivAt (fun τ : ℝ => exp ((τ : ℂ) * δ)) (δ * exp ((t : ℂ) * δ)) t := by
    have hline : HasDerivAt (fun τ : ℝ => (τ : ℂ) * δ) δ t := by
      simpa using (hasDerivAt_id t).ofReal_comp.mul_const δ
    have hcomp := ((Complex.hasDerivAt_exp ((t : ℂ) * δ)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hline
    exact hcomp.congr_deriv (smul_eq_mul _ _)
  have hexp_bound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖exp ((t : ℂ) * δ)‖ ≤ 2 := by
    rw [Complex.norm_exp]
    have hre : ((t : ℂ) * δ).re ≤ 1 / 2 := by
      have h1 : ((t : ℂ) * δ).re = t * δ.re := by simp
      rw [h1]
      have h2 := (abs_le.mp ((abs_re_le_norm δ).trans hδ)).2
      nlinarith only [ht.1, ht.2, h2]
    have h3 := Real.exp_le_exp.mpr hre
    have h4 : Real.exp (1 / 2) ≤ 2 := by
      apply le_of_sq_le_sq _ (by norm_num); rw [sq, ← Real.exp_add]; norm_num; linarith [Real.exp_one_lt_d9]
    exact h3.trans h4
  have hstep1 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖exp ((t : ℂ) * δ) - 1‖ ≤ 2 * ‖δ‖ := by
    have hlip := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun τ : ℝ => exp ((τ : ℂ) * δ))
      (fun τ _ => (hderiv_e τ).hasDerivWithinAt)
      (fun τ hτ => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hexp_bound τ (Ico_subset_Icc_self hτ)) (norm_nonneg δ) |>.trans (by ring_nf; rfl))
      t ht
    simp only [ofReal_zero, zero_mul, exp_zero, sub_zero] at hlip
    nlinarith only [hlip, ht.2, norm_nonneg δ]
  have hrem : ‖exp δ - 1 - δ‖ ≤ 2 * ‖δ‖ ^ 2 := by
    have hderiv_r (t : ℝ) : HasDerivAt (fun τ : ℝ => exp ((τ : ℂ) * δ) - (τ : ℂ) * δ)
        (δ * (exp ((t : ℂ) * δ) - 1)) t := by
      have hline : HasDerivAt (fun τ : ℝ => (τ : ℂ) * δ) δ t := by
        simpa using (hasDerivAt_id t).ofReal_comp.mul_const δ
      convert (hderiv_e t).fun_sub hline using 1; ring
    have hlip := norm_image_sub_le_of_norm_deriv_le_segment'
      (f := fun τ : ℝ => exp ((τ : ℂ) * δ) - (τ : ℂ) * δ)
      (fun τ _ => (hderiv_r τ).hasDerivWithinAt)
      (fun τ hτ => by
        rw [norm_mul]
        calc ‖δ‖ * ‖exp ((τ : ℂ) * δ) - 1‖ ≤ ‖δ‖ * (2 * ‖δ‖) :=
              mul_le_mul_of_nonneg_left (hstep1 τ (Ico_subset_Icc_self hτ)) (norm_nonneg δ)
          _ = 2 * ‖δ‖ ^ 2 := by ring)
      1 ⟨zero_le_one, le_rfl⟩
    simp only [ofReal_one, one_mul, ofReal_zero, zero_mul, exp_zero, sub_zero, mul_one] at hlip
    rwa [show exp δ - δ - 1 = exp δ - 1 - δ by ring] at hlip
  have htri := norm_sub_norm_le δ (exp δ - 1)
  rw [show δ - (exp δ - 1) = -(exp δ - 1 - δ) by ring, norm_neg] at htri
  nlinarith only [htri, hrem, hδ, norm_nonneg δ]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.utsHorizontalReflect_orth
#print axioms TwoAxisHelicoid.almostFlatMultigraph_conj_reflect
#print axioms TwoAxisHelicoid.thin_slab_horizontal_block_deviation
#print axioms TwoAxisHelicoid.thin_slab_log_perturbation_bounds
#print axioms TwoAxisHelicoid.thin_slab_log_contraction_inverse
#print axioms TwoAxisHelicoid.norm_exp_sub_one_ge_half
