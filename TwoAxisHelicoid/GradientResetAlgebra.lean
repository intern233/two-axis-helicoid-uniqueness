import TwoAxisHelicoid.MinimalGraphClosedForm

/-!
# Gradient reset, part 1: the Weierstrass data of a graph and the constants (K1)–(K5)

Study: `audit/independent-annals-20261127/gradient-reset-study.md`, §2.1 and §3.2
(replacement for [CM9] Thm 3.36, task key `grlean`).

A graph with complex gradient `v = u_x + i u_y` has area weight `W = √(1+|v|²)`
(`graphAreaWeight v.re v.im`, reused from `TwoAxisHelicoid.MinimalGraphConjugate`), stereographic Gauss
map `g = v/(1+W)` (`gradientResetGauss`) and Weierstrass form `η = F dz̄ + G dz`,
`F = 1/(1-|g|⁴)`, `G = ḡ²/(1-|g|⁴)` (`gradientResetForm g e = F ē + G e`).

Constants of the study's §3.2, in the explicit numeric form used by the gradient reset theorem:
* `gradient_reset_gauss_norm_le`: `|v| ≤ 1 → |g| ≤ 0.4143` (study: `|g| ≤ √2 - 1`);
* (K1) `gradient_reset_gauss_lipschitz`: `|g(v) - g(v')| ≤ |v - v'|/2`, all `v, v'`;
* (K2) `gradient_reset_gauss_inv_lipschitz`: `|v - v'| ≤ 3.42 |g(v) - g(v')|` for `|v|, |v'| ≤ 1`
  (study: `2 + √2`);
* (K3) `gradient_reset_F_sub_norm_G`, `gradient_reset_F_add_norm_G`:
  `0.8534 ≤ F - |G|` and `F + |G| ≤ 1.2073` on `|g| ≤ 0.4143`;
* (K4) `gradient_reset_FG_lipschitz`: `|F(g) - F(g')| + |G(g) - G(g')| ≤ 1.21 |g - g'|`;
* (K5) `gradient_reset_form_norm_le`, `gradient_reset_form_norm_ge`,
  `gradient_reset_form_sub_norm_le`.
It also records `F(g(v)) = (1+W)²/(4W)`, `G(g(v)) = v̄²/(4W)`, the Cartesian components
`η(1) = ((1+W+p²) - i pq)/(2W)`, `η(i) = (pq - i(1+W+q²))/(2W)` (the study's `P`, `Q`), the
inversion `v = 2g/(1-|g|²)`, smoothness of `g`, and its derivative along curves.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter
open scoped ComplexConjugate Topology ContDiff

/-- Stereographic Gauss map `g = v/(1+√(1+|v|²))` of a graph with complex gradient `v`. -/
def gradientResetGauss (v : ℂ) : ℂ := (1 + graphAreaWeight v.re v.im)⁻¹ • v

/-- Coefficient `F = 1/(1-|g|⁴)` of `dz̄` in the Weierstrass form. -/
def gradientResetF (g : ℂ) : ℝ := (1 - ‖g‖ ^ 4)⁻¹

/-- Coefficient `G = ḡ²/(1-|g|⁴)` of `dz` in the Weierstrass form. -/
def gradientResetG (g : ℂ) : ℂ := (1 - ‖g‖ ^ 4)⁻¹ • conj g ^ 2

/-- Weierstrass form `η = F dz̄ + G dz` at the Gauss value `g`: `e ↦ F ē + G e`. -/
def gradientResetForm (g : ℂ) : ℂ →L[ℝ] ℂ :=
  reCLM.smulRight ((gradientResetF g : ℂ) + gradientResetG g) +
    imCLM.smulRight (I * (gradientResetG g - gradientResetF g))

theorem gradientResetForm_apply (g e : ℂ) :
    gradientResetForm g e = (gradientResetF g : ℂ) * conj e + gradientResetG g * e := by
  apply Complex.ext <;>
    simp only [gradientResetForm, _root_.add_apply,
      ContinuousLinearMap.smulRight_apply, reCLM_apply, imCLM_apply, real_smul, add_re, add_im,
      mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, conj_re, conj_im, sub_re, sub_im] <;>
    ring

theorem gradient_reset_weight_sq_norm (v : ℂ) : graphAreaWeight v.re v.im ^ 2 = 1 + ‖v‖ ^ 2 := by
  rw [graphAreaWeight_sq, Complex.sq_norm, Complex.normSq_apply]; ring

theorem gradient_reset_weight_one_le (p q : ℝ) : 1 ≤ graphAreaWeight p q := by
  unfold graphAreaWeight
  exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg p, sq_nonneg q])

theorem gradient_reset_norm_le_weight (v : ℂ) : ‖v‖ ≤ graphAreaWeight v.re v.im := by
  unfold graphAreaWeight
  apply Real.le_sqrt_of_sq_le
  rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith

theorem gradient_reset_weight_comm (p q : ℝ) : graphAreaWeight q p = graphAreaWeight p q := by
  unfold graphAreaWeight; congr 1; ring

theorem gradient_reset_gauss_norm (v : ℂ) :
    ‖gradientResetGauss v‖ = ‖v‖ / (1 + graphAreaWeight v.re v.im) := by
  have hW := (graphAreaWeight_pos v.re v.im).le
  rw [gradientResetGauss, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos (by linarith : (0:ℝ) < 1 + graphAreaWeight v.re v.im), inv_mul_eq_div]

/-- `|v| ≤ 1` gives `|g| ≤ 0.4143` (the study's `|g| ≤ √2 - 1`). -/
theorem gradient_reset_gauss_norm_le {v : ℂ} (hv : ‖v‖ ≤ 1) :
    ‖gradientResetGauss v‖ ≤ 0.4143 := by
  rw [gradient_reset_gauss_norm]
  have hW2 := gradient_reset_weight_sq_norm v
  have hW1 := gradient_reset_weight_one_le v.re v.im
  have hn := norm_nonneg v
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_nonneg hn (sub_nonneg.mpr hv)]

theorem gradient_reset_gauss_norm_lt_one (v : ℂ) : ‖gradientResetGauss v‖ < 1 := by
  rw [gradient_reset_gauss_norm, div_lt_one (by linarith [graphAreaWeight_pos v.re v.im])]
  linarith [gradient_reset_norm_le_weight v]

theorem gradient_reset_gauss_norm_sq (v : ℂ) :
    ‖gradientResetGauss v‖ ^ 2 =
      (graphAreaWeight v.re v.im - 1) / (graphAreaWeight v.re v.im + 1) := by
  have hW2 := gradient_reset_weight_sq_norm v
  have hW1 := gradient_reset_weight_one_le v.re v.im
  rw [gradient_reset_gauss_norm, div_pow, div_eq_div_iff (by positivity) (by linarith)]
  linear_combination (-(graphAreaWeight v.re v.im + 1)) * hW2

theorem gradient_reset_one_sub_pow_four_pos {g : ℂ} (hg : ‖g‖ < 1) : 0 < 1 - ‖g‖ ^ 4 := by
  have := pow_lt_one₀ (norm_nonneg g) hg (by norm_num : (4:ℕ) ≠ 0)
  linarith

theorem gradient_reset_F_pos {g : ℂ} (hg : ‖g‖ < 1) : 0 < gradientResetF g :=
  inv_pos.mpr (gradient_reset_one_sub_pow_four_pos hg)

theorem gradient_reset_norm_G {g : ℂ} (hg : ‖g‖ < 1) :
    ‖gradientResetG g‖ = gradientResetF g * ‖g‖ ^ 2 := by
  have hF : (0:ℝ) < (1 - ‖g‖ ^ 4)⁻¹ := gradient_reset_F_pos hg
  rw [gradientResetG, norm_smul, norm_pow, Complex.norm_conj, Real.norm_eq_abs, abs_of_pos hF]
  rfl

theorem gradient_reset_F_mul_one_sub {g : ℂ} (hg : ‖g‖ < 1) :
    gradientResetF g * (1 - ‖g‖ ^ 2) = (1 + ‖g‖ ^ 2)⁻¹ := by
  have hA : (1:ℝ) - ‖g‖ ^ 4 ≠ 0 := (gradient_reset_one_sub_pow_four_pos hg).ne'
  have h4 : (1:ℝ) - ‖g‖ ^ 4 = (1 - ‖g‖ ^ 2) * (1 + ‖g‖ ^ 2) := by ring
  apply eq_inv_of_mul_eq_one_left
  rw [mul_assoc, ← h4]
  exact inv_mul_cancel₀ hA

theorem gradient_reset_F_mul_one_add {g : ℂ} (hg : ‖g‖ < 1) :
    gradientResetF g * (1 + ‖g‖ ^ 2) = (1 - ‖g‖ ^ 2)⁻¹ := by
  have hA : (1:ℝ) - ‖g‖ ^ 4 ≠ 0 := (gradient_reset_one_sub_pow_four_pos hg).ne'
  have h4 : (1:ℝ) - ‖g‖ ^ 4 = (1 + ‖g‖ ^ 2) * (1 - ‖g‖ ^ 2) := by ring
  apply eq_inv_of_mul_eq_one_left
  rw [mul_assoc, ← h4]
  exact inv_mul_cancel₀ hA

theorem gradient_reset_norm_sq_le {g : ℂ} (hg : ‖g‖ ≤ 0.4143) : ‖g‖ ^ 2 ≤ 0.1717 := by
  have h0 := norm_nonneg g
  nlinarith [mul_nonneg (sub_nonneg.mpr hg) (by linarith : (0:ℝ) ≤ 0.4143 + ‖g‖)]

/-- (K3), lower half: `F - |G| = 1/(1+|g|²) ≥ 0.8534`. -/
theorem gradient_reset_F_sub_norm_G {g : ℂ} (hg : ‖g‖ ≤ 0.4143) :
    0.8534 ≤ gradientResetF g - ‖gradientResetG g‖ := by
  have hg1 : ‖g‖ < 1 := by linarith
  have hx := gradient_reset_norm_sq_le hg
  rw [gradient_reset_norm_G hg1, ← mul_one_sub, gradient_reset_F_mul_one_sub hg1, inv_eq_one_div,
    le_div_iff₀ (by positivity)]
  nlinarith

/-- (K3), upper half: `F + |G| = 1/(1-|g|²) ≤ 1.2073`. -/
theorem gradient_reset_F_add_norm_G {g : ℂ} (hg : ‖g‖ ≤ 0.4143) :
    gradientResetF g + ‖gradientResetG g‖ ≤ 1.2073 := by
  have hg1 : ‖g‖ < 1 := by linarith
  have hx := gradient_reset_norm_sq_le hg
  rw [gradient_reset_norm_G hg1, ← mul_one_add, gradient_reset_F_mul_one_add hg1, inv_eq_one_div,
    div_le_iff₀ (by linarith)]
  nlinarith

/-- (K5): `|η(e)| ≤ (F + |G|) |e|`. -/
theorem gradient_reset_form_norm_le {g : ℂ} (hg : ‖g‖ < 1) (e : ℂ) :
    ‖gradientResetForm g e‖ ≤ (gradientResetF g + ‖gradientResetG g‖) * ‖e‖ := by
  rw [gradientResetForm_apply]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (gradient_reset_F_pos hg)]
  ring

/-- `|η(e)| ≥ (F - |G|) |e|`. -/
theorem gradient_reset_form_norm_ge {g : ℂ} (hg : ‖g‖ < 1) (e : ℂ) :
    (gradientResetF g - ‖gradientResetG g‖) * ‖e‖ ≤ ‖gradientResetForm g e‖ := by
  rw [gradientResetForm_apply]
  have h := norm_add_le ((gradientResetF g : ℂ) * conj e + gradientResetG g * e)
    (-(gradientResetG g * e))
  rw [add_neg_cancel_right, norm_neg, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (gradient_reset_F_pos hg)] at h
  rw [sub_mul]
  linarith

/-- `|η_g(e) - η_{g'}(e)| ≤ (|F - F'| + |G - G'|) |e|`. -/
theorem gradient_reset_form_sub_norm_le (g g' e : ℂ) :
    ‖gradientResetForm g e - gradientResetForm g' e‖ ≤
      (|gradientResetF g - gradientResetF g'| + ‖gradientResetG g - gradientResetG g'‖) * ‖e‖ := by
  rw [gradientResetForm_apply, gradientResetForm_apply]
  have h : (gradientResetF g : ℂ) * conj e + gradientResetG g * e -
      ((gradientResetF g' : ℂ) * conj e + gradientResetG g' * e) =
      ((gradientResetF g - gradientResetF g' : ℝ) : ℂ) * conj e +
        (gradientResetG g - gradientResetG g') * e := by
    push_cast; ring
  rw [h]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
  ring

/-- (K4): `|F(g) - F(g')| + |G(g) - G(g')| ≤ 1.21 |g - g'|` on `|g|, |g'| ≤ 0.4143`. -/
theorem gradient_reset_FG_lipschitz {g g' : ℂ} (hg : ‖g‖ ≤ 0.4143) (hg' : ‖g'‖ ≤ 0.4143) :
    |gradientResetF g - gradientResetF g'| + ‖gradientResetG g - gradientResetG g'‖ ≤
      1.21 * ‖g - g'‖ := by
  have ha0 : 0 ≤ ‖g‖ := norm_nonneg g
  have hb0 : 0 ≤ ‖g'‖ := norm_nonneg g'
  have hab : |‖g‖ - ‖g'‖| ≤ ‖g - g'‖ := abs_norm_sub_norm_le g g'
  have hδ0 : 0 ≤ ‖g - g'‖ := norm_nonneg _
  have ha4 : ‖g‖ ^ 4 ≤ 0.03 := by
    have := pow_le_pow_left₀ ha0 hg 4; norm_num at this ⊢; linarith
  have hb4 : ‖g'‖ ^ 4 ≤ 0.03 := by
    have := pow_le_pow_left₀ hb0 hg' 4; norm_num at this ⊢; linarith
  have hA : (0.97:ℝ) ≤ 1 - ‖g‖ ^ 4 := by linarith
  have hB : (0.97:ℝ) ≤ 1 - ‖g'‖ ^ 4 := by linarith
  have hsum : ‖g‖ + ‖g'‖ ≤ 2 * 0.4143 := by linarith
  have hsq : ‖g‖ ^ 2 + ‖g'‖ ^ 2 ≤ 2 * 0.4143 ^ 2 := by
    nlinarith [pow_le_pow_left₀ ha0 hg 2, pow_le_pow_left₀ hb0 hg' 2]
  have h4 : |‖g‖ ^ 4 - ‖g'‖ ^ 4| ≤ ‖g - g'‖ * (4 * 0.4143 ^ 3) := by
    have e : ‖g‖ ^ 4 - ‖g'‖ ^ 4 =
        (‖g‖ - ‖g'‖) * ((‖g‖ + ‖g'‖) * (‖g‖ ^ 2 + ‖g'‖ ^ 2)) := by ring
    rw [e, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (‖g‖ + ‖g'‖) * (‖g‖ ^ 2 + ‖g'‖ ^ 2))]
    have hprod : (‖g‖ + ‖g'‖) * (‖g‖ ^ 2 + ‖g'‖ ^ 2) ≤ 4 * 0.4143 ^ 3 := by
      calc (‖g‖ + ‖g'‖) * (‖g‖ ^ 2 + ‖g'‖ ^ 2) ≤ (2 * 0.4143) * (2 * 0.4143 ^ 2) :=
            mul_le_mul hsum hsq (by positivity) (by norm_num)
        _ = 4 * 0.4143 ^ 3 := by ring
    exact mul_le_mul hab hprod (by positivity) hδ0
  have hFe : gradientResetF g - gradientResetF g' =
      (‖g‖ ^ 4 - ‖g'‖ ^ 4) / ((1 - ‖g‖ ^ 4) * (1 - ‖g'‖ ^ 4)) := by
    have hA0 : (1:ℝ) - ‖g‖ ^ 4 ≠ 0 := ne_of_gt (by linarith)
    have hB0 : (1:ℝ) - ‖g'‖ ^ 4 ≠ 0 := ne_of_gt (by linarith)
    unfold gradientResetF
    rw [inv_sub_inv hA0 hB0]
    ring
  have hAB : (0.97:ℝ) * 0.97 ≤ (1 - ‖g‖ ^ 4) * (1 - ‖g'‖ ^ 4) :=
    mul_le_mul hA hB (by norm_num) (by linarith)
  have hFb : |gradientResetF g - gradientResetF g'| ≤ ‖g - g'‖ * (4 * 0.4143 ^ 3) / (0.97 * 0.97) := by
    rw [hFe, abs_div, abs_of_pos (mul_pos (by linarith : (0:ℝ) < 1 - ‖g‖ ^ 4)
      (by linarith : (0:ℝ) < 1 - ‖g'‖ ^ 4))]
    exact div_le_div₀ (by positivity) h4 (by norm_num) hAB
  have hGe : gradientResetG g - gradientResetG g' =
      (1 - ‖g‖ ^ 4)⁻¹ • (conj g ^ 2 - conj g' ^ 2) +
        (gradientResetF g - gradientResetF g') • conj g' ^ 2 := by
    unfold gradientResetG gradientResetF
    rw [smul_sub, sub_smul]; abel
  have hconj : ‖conj g ^ 2 - conj g' ^ 2‖ ≤ ‖g - g'‖ * (2 * 0.4143) := by
    have e : conj g ^ 2 - conj g' ^ 2 = conj ((g - g') * (g + g')) := by
      simp only [map_mul, map_sub, map_add]; ring
    rw [e, Complex.norm_conj, norm_mul]
    exact mul_le_mul_of_nonneg_left ((norm_add_le g g').trans hsum) hδ0
  have hGb : ‖gradientResetG g - gradientResetG g'‖ ≤
      ‖g - g'‖ * (2 * 0.4143) / 0.97 + |gradientResetF g - gradientResetF g'| * 0.4143 ^ 2 := by
    rw [hGe]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith : (0:ℝ) < 1 - ‖g‖ ^ 4),
        inv_mul_eq_div]
      exact div_le_div₀ (by positivity) hconj (by norm_num) hA
    · rw [norm_smul, Real.norm_eq_abs, norm_pow, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb0 hg' 2) (abs_nonneg _)
  have hFb' : |gradientResetF g - gradientResetF g'| * 0.4143 ^ 2 ≤
      ‖g - g'‖ * (4 * 0.4143 ^ 3) / (0.97 * 0.97) * 0.4143 ^ 2 :=
    mul_le_mul_of_nonneg_right hFb (by positivity)
  have hsplit : ‖g - g'‖ * (4 * 0.4143 ^ 3) / (0.97 * 0.97) * 0.4143 ^ 2 +
      ‖g - g'‖ * (4 * 0.4143 ^ 3) / (0.97 * 0.97) + ‖g - g'‖ * (2 * 0.4143) / 0.97 =
      ‖g - g'‖ * (4 * 0.4143 ^ 3 / (0.97 * 0.97) * (1 + 0.4143 ^ 2) + 2 * 0.4143 / 0.97) := by
    ring
  have hsumb : |gradientResetF g - gradientResetF g'| + ‖gradientResetG g - gradientResetG g'‖ ≤
      ‖g - g'‖ * (4 * 0.4143 ^ 3 / (0.97 * 0.97) * (1 + 0.4143 ^ 2) + 2 * 0.4143 / 0.97) := by
    linarith
  refine hsumb.trans ?_
  rw [mul_comm (1.21:ℝ)]
  exact mul_le_mul_of_nonneg_left (by norm_num) hδ0


/-- `1 - |g|⁴ = 4W/(1+W)²` at `g = gauss v`. -/
theorem gradient_reset_one_sub_gauss_pow_four (v : ℂ) :
    1 - ‖gradientResetGauss v‖ ^ 4 =
      4 * graphAreaWeight v.re v.im / (1 + graphAreaWeight v.re v.im) ^ 2 := by
  have h := gradient_reset_gauss_norm_sq v
  have hW1 := gradient_reset_weight_one_le v.re v.im
  have h1 : graphAreaWeight v.re v.im + 1 ≠ 0 := ne_of_gt (by linarith)
  have h2 : 1 + graphAreaWeight v.re v.im ≠ 0 := ne_of_gt (by linarith)
  rw [show ‖gradientResetGauss v‖ ^ 4 = (‖gradientResetGauss v‖ ^ 2) ^ 2 by ring, h]
  field_simp
  ring

/-- `F(g(v)) = (1+W)²/(4W)`. -/
theorem gradient_reset_F_gauss (v : ℂ) :
    gradientResetF (gradientResetGauss v) =
      (1 + graphAreaWeight v.re v.im) ^ 2 / (4 * graphAreaWeight v.re v.im) := by
  unfold gradientResetF
  rw [gradient_reset_one_sub_gauss_pow_four, inv_div]

/-- `G(g(v)) = v̄²/(4W)`. -/
theorem gradient_reset_G_gauss (v : ℂ) :
    gradientResetG (gradientResetGauss v) =
      (((4 * graphAreaWeight v.re v.im)⁻¹ : ℝ) : ℂ) * conj v ^ 2 := by
  have hW1 := gradient_reset_weight_one_le v.re v.im
  have hW0 : (graphAreaWeight v.re v.im : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (ne_of_gt (by linarith))
  have h1W : (1 : ℂ) + (graphAreaWeight v.re v.im : ℂ) ≠ 0 := by
    have : (1 : ℝ) + graphAreaWeight v.re v.im ≠ 0 := ne_of_gt (by linarith)
    exact_mod_cast this
  unfold gradientResetG
  rw [gradient_reset_one_sub_gauss_pow_four, gradientResetGauss, real_smul, real_smul, map_mul,
    conj_ofReal, mul_pow]
  push_cast
  field_simp

/-- The Weierstrass form of the graph with slopes `(p, q)` at `e = 1` (`η_x` in the study). -/
theorem gradient_reset_form_gauss_one (p q : ℝ) :
    gradientResetForm (gradientResetGauss ⟨p, q⟩) 1 =
      ⟨(1 + graphAreaWeight p q + p ^ 2) / (2 * graphAreaWeight p q),
        -(p * q) / (2 * graphAreaWeight p q)⟩ := by
  have hW2 : graphAreaWeight p q ^ 2 = 1 + p ^ 2 + q ^ 2 := graphAreaWeight_sq p q
  rw [gradientResetForm_apply, gradient_reset_F_gauss, gradient_reset_G_gauss]
  apply Complex.ext
  · simp only [map_one, mul_one, add_re, ofReal_re, mul_re, ofReal_im, pow_two, conj_re,
      conj_im, zero_mul, sub_zero]
    linear_combination (1 / (4 * graphAreaWeight p q)) * hW2
  · simp only [map_one, mul_one, add_im, ofReal_re, ofReal_im, mul_im, pow_two, conj_re,
      conj_im, zero_mul, add_zero, zero_add]
    ring

/-- The Weierstrass form of the graph with slopes `(p, q)` at `e = i` (`η_y` in the study). -/
theorem gradient_reset_form_gauss_I (p q : ℝ) :
    gradientResetForm (gradientResetGauss ⟨p, q⟩) I =
      ⟨(p * q) / (2 * graphAreaWeight p q),
        -(1 + graphAreaWeight p q + q ^ 2) / (2 * graphAreaWeight p q)⟩ := by
  have hW2 : graphAreaWeight p q ^ 2 = 1 + p ^ 2 + q ^ 2 := graphAreaWeight_sq p q
  rw [gradientResetForm_apply, gradient_reset_F_gauss, gradient_reset_G_gauss]
  apply Complex.ext
  · simp only [conj_I, add_re, mul_re, ofReal_re, ofReal_im, neg_re, I_re, I_im, pow_two,
      conj_re, conj_im, mul_im, zero_mul, mul_zero, sub_zero, zero_sub, mul_neg,
      mul_one, neg_zero, add_zero, zero_add]
    ring
  · simp only [conj_I, add_im, mul_im, mul_re, ofReal_re, ofReal_im, neg_im, I_re, I_im,
      pow_two, conj_re, conj_im, zero_mul, mul_zero, sub_zero, mul_neg,
      mul_one, add_zero]
    linear_combination (-1 / (4 * graphAreaWeight p q)) * hW2

/-- Inversion of the Gauss map: `v = 2g/(1-|g|²)`. -/
theorem gradient_reset_gauss_inverse (v : ℂ) :
    v = (2 / (1 - ‖gradientResetGauss v‖ ^ 2)) • gradientResetGauss v := by
  have hW1 := gradient_reset_weight_one_le v.re v.im
  have h1 : graphAreaWeight v.re v.im + 1 ≠ 0 := ne_of_gt (by linarith)
  have h2 : 2 / (1 - ‖gradientResetGauss v‖ ^ 2) = 1 + graphAreaWeight v.re v.im := by
    have h3 : 1 - ‖gradientResetGauss v‖ ^ 2 = 2 / (graphAreaWeight v.re v.im + 1) := by
      rw [gradient_reset_gauss_norm_sq]
      field_simp
      ring
    rw [h3]
    field_simp
    ring
  rw [h2, gradientResetGauss, smul_smul, mul_inv_cancel₀ (ne_of_gt (by linarith)), one_smul]

/-- (K2): `|v - v'| ≤ 3.42 |g(v) - g(v')|` for `|v|, |v'| ≤ 1`. -/
theorem gradient_reset_gauss_inv_lipschitz {v v' : ℂ} (hv : ‖v‖ ≤ 1) (hv' : ‖v'‖ ≤ 1) :
    ‖v - v'‖ ≤ 3.42 * ‖gradientResetGauss v - gradientResetGauss v'‖ := by
  have hg := gradient_reset_gauss_norm_le hv
  have hg' := gradient_reset_gauss_norm_le hv'
  have hiv := gradient_reset_gauss_inverse v
  have hiv' := gradient_reset_gauss_inverse v'
  have hx := gradient_reset_norm_sq_le hg
  have hx' := gradient_reset_norm_sq_le hg'
  set g := gradientResetGauss v
  set g' := gradientResetGauss v'
  have hn0 := norm_nonneg g
  have hn0' := norm_nonneg g'
  have hδ0 := norm_nonneg (g - g')
  have ha : (0:ℝ) < 1 - ‖g‖ ^ 2 := by linarith
  have hb : (0:ℝ) < 1 - ‖g'‖ ^ 2 := by linarith
  have key : v - v' = (2 / ((1 - ‖g‖ ^ 2) * (1 - ‖g'‖ ^ 2))) •
      ((1 - ‖g‖ ^ 2) • (g - g') - (‖g'‖ ^ 2 - ‖g‖ ^ 2) • g) := by
    rw [hiv, hiv']
    have ha' := ha.ne'
    have hb' := hb.ne'
    apply Complex.ext <;> simp only [sub_re, sub_im, smul_re, smul_im, smul_eq_mul] <;>
      field_simp <;> ring
  have hba : |‖g'‖ ^ 2 - ‖g‖ ^ 2| ≤ ‖g - g'‖ * (‖g‖ + ‖g'‖) := by
    have e : ‖g'‖ ^ 2 - ‖g‖ ^ 2 = (‖g'‖ - ‖g‖) * (‖g'‖ + ‖g‖) := by ring
    rw [e, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ ‖g'‖ + ‖g‖), abs_sub_comm,
      add_comm ‖g'‖]
    exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le g g') (by positivity)
  have hinner : ‖(1 - ‖g‖ ^ 2) • (g - g') - (‖g'‖ ^ 2 - ‖g‖ ^ 2) • g‖ ≤
      ‖g - g'‖ * (1 + ‖g‖ * ‖g'‖) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ha]
    have h1 := mul_le_mul_of_nonneg_right hba hn0
    have h2 : (1 - ‖g‖ ^ 2) * ‖g - g'‖ + ‖g - g'‖ * (‖g‖ + ‖g'‖) * ‖g‖ =
        ‖g - g'‖ * (1 + ‖g‖ * ‖g'‖) := by ring
    linarith
  have hprod : 0.8283 * 0.8283 ≤ (1 - ‖g‖ ^ 2) * (1 - ‖g'‖ ^ 2) :=
    mul_le_mul (by linarith) (by linarith) (by norm_num) ha.le
  have hgg : ‖g‖ * ‖g'‖ ≤ 0.4143 * 0.4143 := mul_le_mul hg hg' hn0' (by norm_num)
  rw [key, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  calc 2 / ((1 - ‖g‖ ^ 2) * (1 - ‖g'‖ ^ 2)) *
        ‖(1 - ‖g‖ ^ 2) • (g - g') - (‖g'‖ ^ 2 - ‖g‖ ^ 2) • g‖
      ≤ 2 / ((1 - ‖g‖ ^ 2) * (1 - ‖g'‖ ^ 2)) * (‖g - g'‖ * (1 + ‖g‖ * ‖g'‖)) :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
    _ ≤ 2 / (0.8283 * 0.8283) * (‖g - g'‖ * (1 + 0.4143 * 0.4143)) := by
        apply mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hprod)
          (mul_le_mul_of_nonneg_left (by linarith) hδ0) (by positivity) (by positivity)
    _ = ‖g - g'‖ * (2 * (1 + 0.4143 * 0.4143) / (0.8283 * 0.8283)) := by ring
    _ ≤ ‖g - g'‖ * 3.42 := mul_le_mul_of_nonneg_left (by norm_num) hδ0
    _ = 3.42 * ‖g - g'‖ := mul_comm _ _

/-- The derivative of the Gauss map along a curve with velocity `d`. -/
def gradientResetGaussDeriv (v d : ℂ) : ℂ :=
  (1 + graphAreaWeight v.re v.im)⁻¹ • d +
    (-((v.re * d.re + v.im * d.im) / graphAreaWeight v.re v.im) /
      (1 + graphAreaWeight v.re v.im) ^ 2) • v

theorem gradient_reset_weight_contDiffAt {n : ℕ∞ω} (v : ℂ) :
    ContDiffAt ℝ n (fun w : ℂ => graphAreaWeight w.re w.im) v := by
  have hre : ContDiffAt ℝ n (fun w : ℂ => w.re) v := reCLM.contDiff.contDiffAt
  have him : ContDiffAt ℝ n (fun w : ℂ => w.im) v := imCLM.contDiff.contDiffAt
  exact ((contDiffAt_const.add (hre.pow 2)).add (him.pow 2)).sqrt (ne_of_gt (by positivity))

/-- The Gauss map is smooth. -/
theorem gradient_reset_gauss_contDiffAt {n : ℕ∞ω} (v : ℂ) :
    ContDiffAt ℝ n gradientResetGauss v :=
  ((contDiffAt_const.add (gradient_reset_weight_contDiffAt v)).inv
    (ne_of_gt (by linarith [graphAreaWeight_pos v.re v.im]))).smul contDiffAt_id

theorem gradient_reset_gauss_hasDerivAt {w : ℝ → ℂ} {d : ℂ} {t : ℝ} (hw : HasDerivAt w d t) :
    HasDerivAt (fun s => gradientResetGauss (w s)) (gradientResetGaussDeriv (w t) d) t := by
  have hre : HasDerivAt (fun s => (w s).re) d.re t := reCLM.hasFDerivAt.comp_hasDerivAt t hw
  have him : HasDerivAt (fun s => (w s).im) d.im t := imCLM.hasFDerivAt.comp_hasDerivAt t hw
  have hne : (1:ℝ) + graphAreaWeight (w t).re (w t).im ≠ 0 :=
    ne_of_gt (by linarith [graphAreaWeight_pos (w t).re (w t).im])
  exact ((graphAreaWeight_deriv hre him).const_add 1).fun_inv hne |>.fun_smul hw

/-- `|Dg(d)| ≤ |d|/2`. -/
theorem gradient_reset_gaussDeriv_norm_le (v d : ℂ) :
    ‖gradientResetGaussDeriv v d‖ ≤ ‖d‖ / 2 := by
  have hW2 : graphAreaWeight v.re v.im ^ 2 = 1 + v.re ^ 2 + v.im ^ 2 := graphAreaWeight_sq _ _
  have hW1 : 1 ≤ graphAreaWeight v.re v.im := gradient_reset_weight_one_le _ _
  have hd : ‖d‖ ^ 2 = d.re ^ 2 + d.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hX : ‖gradientResetGaussDeriv v d‖ ^ 2 =
      (gradientResetGaussDeriv v d).re ^ 2 + (gradientResetGaussDeriv v d).im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero, hX, div_pow, hd]
  unfold gradientResetGaussDeriv
  simp only [add_re, add_im, smul_re, smul_im, smul_eq_mul]
  generalize graphAreaWeight v.re v.im = W at hW2 hW1 ⊢
  have hW0 : W ≠ 0 := ne_of_gt (by linarith)
  have h1W : 1 + W ≠ 0 := ne_of_gt (by linarith)
  have hnum : (W * (1 + W) * d.re - (v.re * d.re + v.im * d.im) * v.re) ^ 2 +
      (W * (1 + W) * d.im - (v.re * d.re + v.im * d.im) * v.im) ^ 2 =
      (1 + W) ^ 2 * (W ^ 2 * (d.re ^ 2 + d.im ^ 2) - (v.re * d.re + v.im * d.im) ^ 2) := by
    linear_combination (-(v.re * d.re + v.im * d.im) ^ 2) * hW2
  calc _ = ((W * (1 + W) * d.re - (v.re * d.re + v.im * d.im) * v.re) ^ 2 +
          (W * (1 + W) * d.im - (v.re * d.re + v.im * d.im) * v.im) ^ 2) /
          (W * (1 + W) ^ 2) ^ 2 := by
        field_simp
        ring
    _ = (1 + W) ^ 2 * (W ^ 2 * (d.re ^ 2 + d.im ^ 2) - (v.re * d.re + v.im * d.im) ^ 2) /
          (W * (1 + W) ^ 2) ^ 2 := by rw [hnum]
    _ ≤ (d.re ^ 2 + d.im ^ 2) / 2 ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h4 : 4 ≤ (1 + W) ^ 2 := by nlinarith
        have hA : 0 ≤ (d.re ^ 2 + d.im ^ 2) * W ^ 2 * (1 + W) ^ 2 := by positivity
        have hB : 0 ≤ (1 + W) ^ 2 * (v.re * d.re + v.im * d.im) ^ 2 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left h4 hA]

/-- (K1): the Gauss map is `1/2`-Lipschitz. -/
theorem gradient_reset_gauss_lipschitz (v v' : ℂ) :
    ‖gradientResetGauss v - gradientResetGauss v'‖ ≤ ‖v - v'‖ / 2 := by
  have hderiv : ∀ t ∈ Icc (0:ℝ) 1,
      HasDerivWithinAt (fun s : ℝ => gradientResetGauss (v' + (s : ℂ) * (v - v')))
        (gradientResetGaussDeriv (v' + (t : ℂ) * (v - v')) (v - v')) (Icc 0 1) t := by
    intro t _
    have hw : HasDerivAt (fun s : ℝ => v' + (s : ℂ) * (v - v')) (v - v') t := by
      simpa using ((hasDerivAt_id t).ofReal_comp.mul_const (v - v')).const_add v'
    exact (gradient_reset_gauss_hasDerivAt hw).hasDerivWithinAt
  have hbound : ∀ t ∈ Ico (0:ℝ) 1,
      ‖gradientResetGaussDeriv (v' + (t : ℂ) * (v - v')) (v - v')‖ ≤ ‖v - v'‖ / 2 :=
    fun t _ => gradient_reset_gaussDeriv_norm_le _ _
  simpa using norm_image_sub_le_of_norm_deriv_le_segment_01' hderiv hbound

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.gradientResetForm_apply
#print axioms TwoAxisHelicoid.gradient_reset_gauss_norm_le
#print axioms TwoAxisHelicoid.gradient_reset_gauss_lipschitz
#print axioms TwoAxisHelicoid.gradient_reset_gauss_inv_lipschitz
#print axioms TwoAxisHelicoid.gradient_reset_F_sub_norm_G
#print axioms TwoAxisHelicoid.gradient_reset_F_add_norm_G
#print axioms TwoAxisHelicoid.gradient_reset_FG_lipschitz
#print axioms TwoAxisHelicoid.gradient_reset_form_norm_le
#print axioms TwoAxisHelicoid.gradient_reset_form_norm_ge
#print axioms TwoAxisHelicoid.gradient_reset_form_sub_norm_le
#print axioms TwoAxisHelicoid.gradient_reset_form_gauss_one
#print axioms TwoAxisHelicoid.gradient_reset_form_gauss_I
#print axioms TwoAxisHelicoid.gradient_reset_gauss_hasDerivAt
#print axioms TwoAxisHelicoid.gradient_reset_gauss_contDiffAt
