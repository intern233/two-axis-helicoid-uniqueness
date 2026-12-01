import TwoAxisHelicoid.GradientResetAlgebra

/-!
# Gradient reset, part 2: Lemmas A and B on a Cartesian minimal graph

Study: `audit/independent-annals-20261127/gradient-reset-study.md`, §3.1 (task key `grlean`).

Let `u` be a `C²` height function over the `(x, y)`-plane, `p = u_x`, `q = u_y` (`graphSlope`),
`v = p + i q` (`gradientResetCartGrad`), `g = v/(1+W)` (`gradientResetCartGauss`) and
`η = F dz̄ + G dz` (`gradientResetCartForm`). On the set where the classical minimal graph
equation `MinimalGraphEquation u` holds:

* **Lemma A** (`gradient_reset_cartesian_primitive`): on every convex open set `η` has a `C²`
  primitive `H`. Explicitly `H = ½[(z̄ + Φ_F) - i Φ_G]`, where `Φ_G` is the repo's horizontal
  conjugate (`minimal_graph_horizontal_conjugate`, primitive of `ω_G = (pq dx + (1+q²) dy)/W`)
  and `Φ_F` is the primitive of the mirrored Osserman form `ω_F = ((1+p²) dx + pq dy)/W`
  (`gradientResetDualForm`), whose closedness `gradient_reset_dual_closed` is the study's
  `greset_closed_re`.
* **Lemma B** (`gradient_reset_cartesian_wedge`): `Dg(e)·η(e') = Dg(e')·η(e)` for all `e, e'`,
  i.e. `dg ∧ η = 0`; its real and imaginary parts are the probed identities
  `greset_wedge_re`, `greset_wedge_im` (restated here as `gradient_reset_wedge_re_aux`,
  `gradient_reset_wedge_im_aux`).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter
open scoped ComplexConjugate Topology ContDiff

/-! ### The mirrored closed form `ω_F` -/

/-- `ω_F = ((1+p²) dx + p q dy)/W`, the mirror of `graphConjugateForm` (`ω_G`). -/
def gradientResetDualForm (p q : ℂ → ℝ) (z : ℂ) : ℂ →L[ℝ] ℝ :=
  graphConjugateB (q z) (p z) • reCLM + graphConjugateA (p z) (q z) • imCLM

theorem gradientResetDualForm_smooth {p q : ℂ → ℝ} {n : ℕ∞ω} {z : ℂ}
    (hp : ContDiffAt ℝ n p z) (hq : ContDiffAt ℝ n q z) :
    ContDiffAt ℝ n (gradientResetDualForm p q) z := by
  have hD : ContDiffAt ℝ n (fun w => graphAreaWeight (p w) (q w)) z :=
    ((contDiffAt_const.add (hp.pow 2)).add (hq.pow 2)).sqrt (ne_of_gt (by positivity))
  have hD' : ContDiffAt ℝ n (fun w => graphAreaWeight (q w) (p w)) z :=
    ((contDiffAt_const.add (hq.pow 2)).add (hp.pow 2)).sqrt (ne_of_gt (by positivity))
  exact (((contDiffAt_const.add (hp.pow 2)).div hD' (graphAreaWeight_pos _ _).ne').smul
    contDiffAt_const).add (((hp.mul hq).div hD (graphAreaWeight_pos _ _).ne').smul contDiffAt_const)

/-- The algebraic core of `dω_F = 0` (the study's `greset_closed_re`). -/
theorem gradient_reset_dual_closed_aux (P Q r s t W : ℝ) (hW : W ≠ 0)
    (hW2 : W ^ 2 = 1 + P ^ 2 + Q ^ 2)
    (hmin : (1 + Q ^ 2) * r - 2 * P * Q * s + (1 + P ^ 2) * t = 0) :
    ((r * Q + P * s) * W - P * Q * ((P * r + Q * s) / W)) / W ^ 2 =
      (2 * P * s * W - (1 + P ^ 2) * ((Q * t + P * s) / W)) / W ^ 2 := by
  have key : ((r * Q + P * s) * W - P * Q * ((P * r + Q * s) / W)) / W ^ 2 -
      (2 * P * s * W - (1 + P ^ 2) * ((Q * t + P * s) / W)) / W ^ 2 =
      (Q * ((1 + Q ^ 2) * r - 2 * P * Q * s + (1 + P ^ 2) * t) +
        (r * Q - P * s) * (W ^ 2 - (1 + P ^ 2 + Q ^ 2))) / W ^ 3 := by
    field_simp
    ring
  have hz : W ^ 2 - (1 + P ^ 2 + Q ^ 2) = 0 := by rw [hW2]; ring
  rw [hmin, hz, mul_zero, mul_zero, add_zero, zero_div] at key
  exact sub_eq_zero.mp key

/-- The minimal graph equation makes `ω_F` closed (mirror of `minimal_graph_conjugate_closed`). -/
theorem gradient_reset_dual_closed {p q : ℂ → ℝ} {z : ℂ}
    (hp : ContDiffAt ℝ 1 p z) (hq : ContDiffAt ℝ 1 q z)
    (hmix : fderiv ℝ p z I = fderiv ℝ q z 1)
    (hmin : (1+(q z)^2)*fderiv ℝ p z 1-2*p z*q z*fderiv ℝ q z 1+
      (1+(p z)^2)*fderiv ℝ q z I = 0)
    (v w : ℂ) :
    fderiv ℝ (gradientResetDualForm p q) z v w = fderiv ℝ (gradientResetDualForm p q) z w v := by
  apply complex_bilinear_symm_of_basis
  let D := fderiv ℝ (gradientResetDualForm p q) z
  have hline (v w : ℂ) : HasDerivAt (fun s : ℝ => gradientResetDualForm p q (z+s • v) w)
      (D v w) 0 := by
    simpa only [map_zero,add_zero] using!
      (graph_line_deriv ((gradientResetDualForm_smooth hp hq).differentiableAt one_ne_zero)
        v).clm_apply (hasDerivAt_const (0 : ℝ) w)
  have hA := graphConjugateA_deriv (graph_line_deriv (hp.differentiableAt one_ne_zero) 1)
    (graph_line_deriv (hq.differentiableAt one_ne_zero) 1)
  have hB := graphConjugateB_deriv (graph_line_deriv (hq.differentiableAt one_ne_zero) I)
    (graph_line_deriv (hp.differentiableAt one_ne_zero) I)
  have hrA := (hline 1 I).unique (hA.congr_of_eventuallyEq
    (Filter.Eventually.of_forall (fun s => by simp [gradientResetDualForm])))
  have hrB := (hline I 1).unique (hB.congr_of_eventuallyEq
    (Filter.Eventually.of_forall (fun s => by simp [gradientResetDualForm])))
  simp only [zero_smul,add_zero] at hrA hrB
  change D 1 I = D I 1
  rw [hrA, hrB, hmix, gradient_reset_weight_comm (p z) (q z)]
  exact gradient_reset_dual_closed_aux (p z) (q z) _ _ _ _ (graphAreaWeight_pos _ _).ne'
    (graphAreaWeight_sq _ _) hmin

/-- A primitive of `ω_F` on convex open sets (mirror of `minimal_graph_horizontal_conjugate`). -/
theorem gradient_reset_dual_primitive {u : ℂ → ℝ} {U : Set ℂ}
    (hU : IsOpen U) (hconv : Convex ℝ U) (hu : ∀ z ∈ U, ContDiffAt ℝ 2 u z)
    (hm : ∀ z ∈ U, MinimalGraphEquation u z) :
    ∃ Φ : ℂ → ℝ, ∀ z ∈ U, HasFDerivAt Φ
      (gradientResetDualForm (graphSlope u 1) (graphSlope u I) z) z := by
  apply hconv.exists_forall_hasFDerivAt_of_fderiv_symmetric hU
  · intro z hz
    exact ((gradientResetDualForm_smooth (graphSlope_smooth (hu z hz) 1)
      (graphSlope_smooth (hu z hz) I)).differentiableAt one_ne_zero).differentiableWithinAt
  · intro z hz v w
    apply gradient_reset_dual_closed (graphSlope_smooth (hu z hz) 1)
      (graphSlope_smooth (hu z hz) I) _ (hm z hz)
    rw [graphSlope_fderiv (hu z hz),graphSlope_fderiv (hu z hz)]
    exact ((hu z hz).isSymmSndFDerivAt (by simp)).eq I 1

/-! ### The Cartesian Weierstrass data -/

/-- The complex gradient `u_x + i u_y` of a height function `u` over the `(x, y)`-plane. -/
def gradientResetCartGrad (u : ℂ → ℝ) (z : ℂ) : ℂ := ⟨graphSlope u 1 z, graphSlope u I z⟩

/-- The stereographic Gauss map of the graph of `u`. -/
def gradientResetCartGauss (u : ℂ → ℝ) (z : ℂ) : ℂ :=
  gradientResetGauss (gradientResetCartGrad u z)

/-- The Weierstrass form `η = F dz̄ + G dz` of the graph of `u` at `z`. -/
def gradientResetCartForm (u : ℂ → ℝ) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  gradientResetForm (gradientResetCartGauss u z)

/-- Two real-linear maps `ℂ → ℂ` agreeing at `1` and `i` are equal. -/
theorem gradient_reset_clm_ext {A B : ℂ →L[ℝ] ℂ} (h1 : A 1 = B 1) (hI : A I = B I) : A = B :=
  ContinuousLinearMap.ext fun e => by
    rw [real_linear_complex_expansion A e, real_linear_complex_expansion B e, h1, hI]

/-- A wedge identity on the basis `1, i` extends to all vectors. -/
theorem gradient_reset_wedge_of_basis (A B : ℂ →L[ℝ] ℂ) (h : A 1 * B I = A I * B 1)
    (e e' : ℂ) : A e * B e' = A e' * B e := by
  rw [real_linear_complex_expansion A e, real_linear_complex_expansion B e',
    real_linear_complex_expansion A e', real_linear_complex_expansion B e]
  simp only [real_smul]
  linear_combination ((e.re : ℂ) * e'.im - (e.im : ℂ) * e'.re) * h

theorem gradient_reset_cartGrad_contDiffAt {u : ℂ → ℝ} {z : ℂ} (hu : ContDiffAt ℝ 2 u z) :
    ContDiffAt ℝ 1 (gradientResetCartGrad u) z :=
  equivRealProdCLM.symm.contDiff.contDiffAt.comp z
    ((graphSlope_smooth hu 1).prodMk (graphSlope_smooth hu I))

theorem gradient_reset_cartGauss_contDiffAt {u : ℂ → ℝ} {z : ℂ} (hu : ContDiffAt ℝ 2 u z) :
    ContDiffAt ℝ 1 (gradientResetCartGauss u) z :=
  (gradient_reset_gauss_contDiffAt _).comp z (gradient_reset_cartGrad_contDiffAt hu)

theorem gradient_reset_dualForm_one (p q : ℂ → ℝ) (z : ℂ) :
    gradientResetDualForm p q z 1 = (1 + p z ^ 2) / graphAreaWeight (q z) (p z) := by
  simp [gradientResetDualForm, graphConjugateB]

theorem gradient_reset_dualForm_I (p q : ℂ → ℝ) (z : ℂ) :
    gradientResetDualForm p q z I = p z * q z / graphAreaWeight (p z) (q z) := by
  simp [gradientResetDualForm, graphConjugateA]

theorem gradient_reset_conjForm_one (p q : ℂ → ℝ) (z : ℂ) :
    graphConjugateForm p q z 1 = p z * q z / graphAreaWeight (p z) (q z) := by
  simp [graphConjugateForm, graphConjugateA]

theorem gradient_reset_conjForm_I (p q : ℂ → ℝ) (z : ℂ) :
    graphConjugateForm p q z I = (1 + q z ^ 2) / graphAreaWeight (p z) (q z) := by
  simp [graphConjugateForm, graphConjugateB]

theorem gradient_reset_primitive_deriv_one (a b : ℂ →L[ℝ] ℝ) :
    ((1 / 2 : ℝ) • ((conjCLE : ℂ →L[ℝ] ℂ) + ofRealCLM.comp a - I • ofRealCLM.comp b)) 1 =
      ⟨(1 + a 1) / 2, -(b 1) / 2⟩ := by
  apply Complex.ext
  all_goals simp
  all_goals ring

theorem gradient_reset_primitive_deriv_I (a b : ℂ →L[ℝ] ℝ) :
    ((1 / 2 : ℝ) • ((conjCLE : ℂ →L[ℝ] ℂ) + ofRealCLM.comp a - I • ofRealCLM.comp b)) I =
      ⟨a I / 2, (-1 - b I) / 2⟩ := by
  apply Complex.ext
  all_goals simp
  all_goals ring

/-- **Lemma A** (closedness of `η`, primitive form): on a convex open set where `u` is `C²`
and solves the minimal graph equation, the Weierstrass form has a `C²` primitive. -/
theorem gradient_reset_cartesian_primitive {u : ℂ → ℝ} {U : Set ℂ}
    (hU : IsOpen U) (hconv : Convex ℝ U) (hu : ∀ z ∈ U, ContDiffAt ℝ 2 u z)
    (hm : ∀ z ∈ U, MinimalGraphEquation u z) :
    ∃ H : ℂ → ℂ, ∀ z ∈ U, HasFDerivAt H (gradientResetCartForm u z) z ∧ ContDiffAt ℝ 2 H z := by
  obtain ⟨ΦG, hG⟩ := minimal_graph_horizontal_conjugate hU hconv hu hm
  obtain ⟨ΦF, hF⟩ := gradient_reset_dual_primitive hU hconv hu hm
  refine ⟨fun z => (1 / 2 : ℝ) • (conjCLE z + (ΦF z : ℂ) - I * (ΦG z : ℂ)),
    fun z hz => ⟨?_, ?_⟩⟩
  · have h2 : HasFDerivAt (fun z => (ΦF z : ℂ))
        (ofRealCLM.comp (gradientResetDualForm (graphSlope u 1) (graphSlope u I) z)) z :=
      ofRealCLM.hasFDerivAt.comp z (hF z hz)
    have h3 : HasFDerivAt (fun z => (ΦG z : ℂ))
        (ofRealCLM.comp (graphConjugateForm (graphSlope u 1) (graphSlope u I) z)) z :=
      ofRealCLM.hasFDerivAt.comp z (hG z hz)
    have h := ((conjCLE.hasFDerivAt.add h2).sub (h3.const_mul I)).const_smul (1 / 2 : ℝ)
    convert h using 1
    have hW1 := gradient_reset_weight_one_le (graphSlope u 1 z) (graphSlope u I z)
    have hW0 : graphAreaWeight (graphSlope u 1 z) (graphSlope u I z) ≠ 0 :=
      ne_of_gt (by linarith)
    apply gradient_reset_clm_ext
    · rw [gradientResetCartForm, gradientResetCartGauss, gradientResetCartGrad,
        gradient_reset_form_gauss_one, gradient_reset_primitive_deriv_one,
        gradient_reset_dualForm_one, gradient_reset_conjForm_one,
        gradient_reset_weight_comm (graphSlope u 1 z) (graphSlope u I z)]
      congr 1
      all_goals field_simp
      all_goals ring
    · rw [gradientResetCartForm, gradientResetCartGauss, gradientResetCartGrad,
        gradient_reset_form_gauss_I, gradient_reset_primitive_deriv_I,
        gradient_reset_dualForm_I, gradient_reset_conjForm_I]
      congr 1
      all_goals field_simp
      all_goals ring
  · have hFc : ContDiffAt ℝ 2 ΦF z := by
      apply (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mpr
      exact ⟨_, ⟨U, hU.mem_nhds hz, hF⟩, gradientResetDualForm_smooth
        (graphSlope_smooth (hu z hz) 1) (graphSlope_smooth (hu z hz) I)⟩
    have hGc : ContDiffAt ℝ 2 ΦG z := by
      apply (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mpr
      exact ⟨_, ⟨U, hU.mem_nhds hz, hG⟩, graphConjugateForm_smooth
        (graphSlope_smooth (hu z hz) 1) (graphSlope_smooth (hu z hz) I)⟩
    exact ((conjCLE.contDiff.contDiffAt.add
      (ofRealCLM.contDiff.contDiffAt.comp z hFc)).sub
      (contDiffAt_const.mul (ofRealCLM.contDiff.contDiffAt.comp z hGc))).const_smul _

/-! ### Lemma B -/

/-- Real part of `dg ∧ η = 0` (the study's `greset_wedge_re`). -/
theorem gradient_reset_wedge_re_aux (p q r s t W : ℝ) (hW : 0 < W)
    (hW2 : W ^ 2 = 1 + p ^ 2 + q ^ 2) :
    (r / (1 + W) - p * ((p * r + q * s) / W) / (1 + W) ^ 2) * (p * q / (2 * W))
      - (s / (1 + W) - q * ((p * r + q * s) / W) / (1 + W) ^ 2) * (-(W + 1 + q ^ 2) / (2 * W))
      - (s / (1 + W) - p * ((p * s + q * t) / W) / (1 + W) ^ 2) * ((W + 1 + p ^ 2) / (2 * W))
      + (t / (1 + W) - q * ((p * s + q * t) / W) / (1 + W) ^ 2) * (-(p * q) / (2 * W)) = 0 := by
  have h1 : (1 + W) ≠ 0 := (by linarith : (0 : ℝ) < 1 + W).ne'
  have h2 : W ≠ 0 := hW.ne'
  have key :
      (r / (1 + W) - p * ((p * r + q * s) / W) / (1 + W) ^ 2) * (p * q / (2 * W))
        - (s / (1 + W) - q * ((p * r + q * s) / W) / (1 + W) ^ 2) * (-(W + 1 + q ^ 2) / (2 * W))
        - (s / (1 + W) - p * ((p * s + q * t) / W) / (1 + W) ^ 2) * ((W + 1 + p ^ 2) / (2 * W))
        + (t / (1 + W) - q * ((p * s + q * t) / W) / (1 + W) ^ 2) * (-(p * q) / (2 * W)) =
      (-p ^ 2 * s + p * q * r - p * q * t + q ^ 2 * s) / (2 * W ^ 2 * (W + 1) ^ 2) *
        (W ^ 2 - (1 + p ^ 2 + q ^ 2)) := by
    field_simp
    ring
  have zero : W ^ 2 - (1 + p ^ 2 + q ^ 2) = 0 := by linarith
  rw [key, zero, mul_zero]

/-- Imaginary part of `dg ∧ η = 0` (the study's `greset_wedge_im`). -/
theorem gradient_reset_wedge_im_aux (p q r s t W : ℝ) (hW : 0 < W)
    (hW2 : W ^ 2 = 1 + p ^ 2 + q ^ 2)
    (hmin : (1 + q ^ 2) * r - 2 * p * q * s + (1 + p ^ 2) * t = 0) :
    (r / (1 + W) - p * ((p * r + q * s) / W) / (1 + W) ^ 2) * (-(W + 1 + q ^ 2) / (2 * W))
      + (s / (1 + W) - q * ((p * r + q * s) / W) / (1 + W) ^ 2) * (p * q / (2 * W))
      - (s / (1 + W) - p * ((p * s + q * t) / W) / (1 + W) ^ 2) * (-(p * q) / (2 * W))
      - (t / (1 + W) - q * ((p * s + q * t) / W) / (1 + W) ^ 2) * ((W + 1 + p ^ 2) / (2 * W))
      = 0 := by
  have h1 : (1 + W) ≠ 0 := (by linarith : (0 : ℝ) < 1 + W).ne'
  have h2 : W ≠ 0 := hW.ne'
  have key :
      (r / (1 + W) - p * ((p * r + q * s) / W) / (1 + W) ^ 2) * (-(W + 1 + q ^ 2) / (2 * W))
        + (s / (1 + W) - q * ((p * r + q * s) / W) / (1 + W) ^ 2) * (p * q / (2 * W))
        - (s / (1 + W) - p * ((p * s + q * t) / W) / (1 + W) ^ 2) * (-(p * q) / (2 * W))
        - (t / (1 + W) - q * ((p * s + q * t) / W) / (1 + W) ^ 2) * ((W + 1 + p ^ 2) / (2 * W)) =
      -((1 + q ^ 2) * r - 2 * p * q * s + (1 + p ^ 2) * t) / (2 * W ^ 2)
        - (r + t) / (2 * W ^ 2 * (W + 1)) * (W ^ 2 - (1 + p ^ 2 + q ^ 2)) := by
    field_simp
    ring
  have zero : W ^ 2 - (1 + p ^ 2 + q ^ 2) = 0 := by linarith
  rw [key, zero, hmin]
  ring

/-- The Gauss map along a line `s ↦ z + s d`. -/
theorem gradient_reset_cartGauss_line {u : ℂ → ℝ} {z : ℂ} (hu : ContDiffAt ℝ 2 u z) (d : ℂ) :
    HasDerivAt (fun s : ℝ => gradientResetCartGauss u (z + s • d))
      (gradientResetGaussDeriv (gradientResetCartGrad u z)
        ⟨fderiv ℝ (graphSlope u 1) z d, fderiv ℝ (graphSlope u I) z d⟩) 0 := by
  have hw : HasDerivAt (fun s : ℝ => gradientResetCartGrad u (z + s • d))
      ⟨fderiv ℝ (graphSlope u 1) z d, fderiv ℝ (graphSlope u I) z d⟩ 0 :=
    equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt 0
      ((graph_line_deriv ((graphSlope_smooth hu 1).differentiableAt one_ne_zero) d).prodMk
        (graph_line_deriv ((graphSlope_smooth hu I).differentiableAt one_ne_zero) d))
  have h := gradient_reset_gauss_hasDerivAt hw
  simp only [zero_smul, add_zero] at h
  exact h

/-- **Lemma B** (`dg ∧ η = 0`): on a Cartesian minimal graph, `Dg(e)·η(e') = Dg(e')·η(e)`. -/
theorem gradient_reset_cartesian_wedge {u : ℂ → ℝ} {z : ℂ} (hu : ContDiffAt ℝ 2 u z)
    (hm : MinimalGraphEquation u z) (e e' : ℂ) :
    fderiv ℝ (gradientResetCartGauss u) z e * gradientResetCartForm u z e' =
      fderiv ℝ (gradientResetCartGauss u) z e' * gradientResetCartForm u z e := by
  apply gradient_reset_wedge_of_basis
  have hdiff := (gradient_reset_cartGauss_contDiffAt hu).differentiableAt one_ne_zero
  have hd1 := (graph_line_deriv hdiff 1).unique (gradient_reset_cartGauss_line hu 1)
  have hdI := (graph_line_deriv hdiff I).unique (gradient_reset_cartGauss_line hu I)
  have hmix : fderiv ℝ (graphSlope u 1) z I = fderiv ℝ (graphSlope u I) z 1 := by
    rw [graphSlope_fderiv hu, graphSlope_fderiv hu]
    exact (hu.isSymmSndFDerivAt (by simp)).eq I 1
  have hmin : (1 + (graphSlope u I z) ^ 2) * fderiv ℝ (graphSlope u 1) z 1 -
      2 * graphSlope u 1 z * graphSlope u I z * fderiv ℝ (graphSlope u I) z 1 +
      (1 + (graphSlope u 1 z) ^ 2) * fderiv ℝ (graphSlope u I) z I = 0 := hm
  rw [hd1, hdI, hmix, gradientResetCartForm, gradientResetCartGauss, gradientResetCartGrad,
    gradient_reset_form_gauss_one, gradient_reset_form_gauss_I]
  have hW := graphAreaWeight_pos (graphSlope u 1 z) (graphSlope u I z)
  have hW2 := graphAreaWeight_sq (graphSlope u 1 z) (graphSlope u I z)
  apply Complex.ext
  · simp only [gradientResetGaussDeriv, mul_re, add_re, add_im, smul_re, smul_im, smul_eq_mul]
    linear_combination gradient_reset_wedge_re_aux (graphSlope u 1 z) (graphSlope u I z)
      (fderiv ℝ (graphSlope u 1) z 1) (fderiv ℝ (graphSlope u I) z 1)
      (fderiv ℝ (graphSlope u I) z I) _ hW hW2
  · simp only [gradientResetGaussDeriv, mul_im, add_re, add_im, smul_re, smul_im, smul_eq_mul]
    linear_combination gradient_reset_wedge_im_aux (graphSlope u 1 z) (graphSlope u I z)
      (fderiv ℝ (graphSlope u 1) z 1) (fderiv ℝ (graphSlope u I) z 1)
      (fderiv ℝ (graphSlope u I) z I) _ hW hW2 hmin

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.gradient_reset_dual_closed
#print axioms TwoAxisHelicoid.gradient_reset_cartesian_primitive
#print axioms TwoAxisHelicoid.gradient_reset_cartesian_wedge
