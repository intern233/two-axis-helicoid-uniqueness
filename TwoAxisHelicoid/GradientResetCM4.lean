import TwoAxisHelicoid.GradientReset

/-!
# Gradient reset, part 10: Corollary GR-IV (CM IV l. 504–512, CM III l. 1413–1418)

Study: `audit/independent-annals-20261127/gradient-reset-study.md`, §2.3 and §4.1
(task key `grlean`).

CM IV l. 504–512: "if `u` satisfies the MSE ... with `|∇u| ≤ 1` and `w < 0`, then
`ρ|Hess u| + ρ|∇w|/|w| ≤ α` on `S^{0,2π}_{1,R}`. Theorem 3.36 of [CM9] then yields
`|∇u - ∇u(1,0)| ≤ Cα`." Here `w(s) = u(s + 2πi) - u(s)` is the separation along the slit and
`|∇w|` at `θ = 0` is the jump `J(s) = |v(s+2πi) - v(s)|`, so CM's `ρ|∇w|/|w| ≤ α` is
`J(s) ≤ α e^{-s} |w(s)|` (hypothesis `sep`; `w ≠ 0` is then not needed). The angular part of
`ρ|Hess u| ≤ α` is the hypothesis `angular`.

`gradient_reset_cm4`: with `0 < α ≤ 1/28000` these give `|v(ζ) - v(0)| ≤ 1710 α` on `Q_L`.
Proof (study §4.1): `|w'| ≤ J e^s ≤ α|w|` on the lower edge, so Grönwall gives
`|w(s)| ≤ |w(0)| e^{αs}`; `|w(0)| ≤ 2π` since `|u_θ| ≤ |v|`; hence
`∫₀^L J ≤ 2πα/(1-α) ≤ 6.3 α`, and Theorem GR with `6.3 α ≤ 1/4000` gives `270 · 6.3 α ≤ 1710 α`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Metric MeasureTheory intervalIntegral
open scoped ComplexConjugate Topology ContDiff

/-- `u_s + i u_θ = v · conj(e^ζ)`. -/
theorem gradient_reset_cartGrad_eq_logGrad (u : ℂ → ℝ) (ζ : ℂ) :
    gradientResetCartGrad u ζ = gradientResetLogGrad u ζ * conj (exp ζ) := by
  rw [gradientResetLogGrad, div_mul_cancel₀ _ ((map_ne_zero _).mpr (exp_ne_zero ζ))]

theorem gradient_reset_fderiv_one (u : ℂ → ℝ) (ζ : ℂ) :
    fderiv ℝ u ζ 1 = (gradientResetLogGrad u ζ * conj (exp ζ)).re := by
  rw [← gradient_reset_cartGrad_eq_logGrad]; rfl

theorem gradient_reset_fderiv_I (u : ℂ → ℝ) (ζ : ℂ) :
    fderiv ℝ u ζ I = (gradientResetLogGrad u ζ * conj (exp ζ)).im := by
  rw [← gradient_reset_cartGrad_eq_logGrad]; rfl

/-- Mean value bound for a real function along a vertical segment. -/
theorem gradient_reset_vertical_lipschitz_real {u : ℂ → ℝ} {S : Set ℂ} {M c a b : ℝ}
    (hab : a ≤ b) (hseg : ∀ t ∈ Icc a b, (c : ℂ) + (t : ℂ) * I ∈ S)
    (hdiff : ∀ ζ ∈ S, DifferentiableAt ℝ u ζ) (hbound : ∀ ζ ∈ S, ‖fderiv ℝ u ζ I‖ ≤ M) :
    ‖u ((c : ℂ) + (b : ℂ) * I) - u ((c : ℂ) + (a : ℂ) * I)‖ ≤ M * (b - a) := by
  have hderiv : ∀ t ∈ Icc a b, HasDerivWithinAt (fun t : ℝ => u ((c : ℂ) + (t : ℂ) * I))
      (fderiv ℝ u ((c : ℂ) + (t : ℂ) * I) I) (Icc a b) t := by
    intro t ht
    have hl : HasDerivAt (fun t : ℝ => (c : ℂ) + (t : ℂ) * I) I t := by
      simpa using ((hasDerivAt_id t).ofReal_comp.mul_const I).const_add (c : ℂ)
    exact ((hdiff _ (hseg t ht)).hasFDerivAt.comp_hasDerivAt t hl).hasDerivWithinAt
  exact norm_image_sub_le_of_norm_deriv_le_segment' hderiv
    (fun t ht => hbound _ (hseg t (Ico_subset_Icc_self ht))) b (right_mem_Icc.mpr hab)

/-- `∫₀^L e^{-(1-α)s} ds ≤ 1/(1-α)` for `α < 1`. -/
theorem gradient_reset_integral_exp_decay {α : ℝ} (hα1 : α < 1) (L : ℝ) :
    ∫ s in (0:ℝ)..L, Real.exp ((α - 1) * s) ≤ 1 / (1 - α) := by
  have hne : α - 1 ≠ 0 := by linarith
  have hF : ∀ s ∈ uIcc (0:ℝ) L, HasDerivAt (fun s => Real.exp ((α - 1) * s) / (α - 1))
      (Real.exp ((α - 1) * s)) s := by
    intro s _
    have h1 : HasDerivAt (fun s : ℝ => (α - 1) * s) (α - 1) s := by
      simpa using (hasDerivAt_id s).const_mul (α - 1)
    have h := h1.exp.div_const (α - 1)
    convert h using 1
    field_simp
  rw [integral_eq_sub_of_hasDerivAt hF
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 L)]
  simp only [mul_zero, Real.exp_zero]
  have hexp : 0 < Real.exp ((α - 1) * L) := Real.exp_pos _
  rw [div_sub_div_same, ← neg_div_neg_eq, neg_sub, neg_sub]
  exact div_le_div_of_nonneg_right (by linarith) (by linarith)

/-- **Corollary GR-IV** (CM IV l. 504–512): with `ρ|∇w|/|w| ≤ α` along the slit (as
`J(s) ≤ α e^{-s}|w(s)|`) and the angular Hessian bound, `|∇u - ∇u(1,0)| ≤ 1710 α`. -/
theorem gradient_reset_cm4 {u : ℂ → ℝ} {U : Set ℂ} {L α : ℝ} (hL : 0 ≤ L)
    (hU : ∀ ζ ∈ gradientResetRect L, ball ζ 1 ⊆ U)
    (smooth : ∀ ζ ∈ U, ContDiffAt ℝ ∞ u ζ)
    (minimal : ∀ ζ ∈ U, coordinateMeanCurvature (logarithmicGraph u) ζ = 0)
    (slope : ∀ ζ ∈ gradientResetRect L, ‖gradientResetLogGrad u ζ‖ ≤ 1)
    (hα : 0 < α) (small : α ≤ 1 / 28000)
    (angular : ∀ ζ ∈ gradientResetRect L, ‖fderiv ℝ (gradientResetLogGrad u) ζ I‖ ≤ α)
    (sep : ∀ s ∈ Icc (0:ℝ) L,
      ‖gradientResetLogGrad u ((s : ℂ) + 2 * Real.pi * I) - gradientResetLogGrad u s‖ ≤
        α * Real.exp (-s) * |u ((s : ℂ) + 2 * Real.pi * I) - u s|) :
    ∀ ζ ∈ gradientResetRect L,
      ‖gradientResetLogGrad u ζ - gradientResetLogGrad u 0‖ ≤ 1710 * α := by
  set v := gradientResetLogGrad u with hv
  have hudiff : ∀ ζ ∈ gradientResetRect L, DifferentiableAt ℝ u ζ := fun ζ hζ =>
    (smooth ζ (hU ζ hζ (mem_ball_self one_pos))).differentiableAt (by simp)
  have hvcont : ContinuousOn v (gradientResetRect L) := fun ζ hζ =>
    ((gradient_reset_logGrad_contDiffAt ((smooth ζ (hU ζ hζ (mem_ball_self one_pos))).of_le
      (by norm_num))).differentiableAt one_ne_zero).continuousAt.continuousWithinAt
  -- the separation `w(s) = u(s + 2πi) - u(s)` and Grönwall
  set w : ℝ → ℝ := fun s => u ((s : ℂ) + 2 * Real.pi * I) - u (s : ℂ) with hw
  have hpathT : ∀ s : ℝ, HasDerivAt (fun s : ℝ => (s : ℂ) + 2 * Real.pi * I) 1 s := fun s => by
    simpa using (hasDerivAt_id s).ofReal_comp.add_const (2 * Real.pi * I : ℂ)
  have hpathB : ∀ s : ℝ, HasDerivAt (fun s : ℝ => (s : ℂ)) 1 s := fun s => by
    simpa using (hasDerivAt_id s).ofReal_comp
  have hwd : ∀ s ∈ Icc (0:ℝ) L, HasDerivAt w
      (fderiv ℝ u ((s : ℂ) + 2 * Real.pi * I) 1 - fderiv ℝ u (s : ℂ) 1) s := fun s hs =>
    ((hudiff _ (gradient_reset_rect_top hs)).hasFDerivAt.comp_hasDerivAt s (hpathT s)).sub
      ((hudiff _ (gradient_reset_rect_bottom hs)).hasFDerivAt.comp_hasDerivAt s (hpathB s))
  have hw0 : ‖w 0‖ ≤ 2 * Real.pi := by
    have h2pi : (0:ℝ) ≤ 2 * Real.pi := by positivity
    have hseg : ∀ t ∈ Icc (0:ℝ) (2 * Real.pi),
        ((0:ℝ) : ℂ) + (t : ℂ) * I ∈ {ζ | ζ ∈ gradientResetRect L ∧ ζ.re = 0} := fun t ht =>
      ⟨gradient_reset_rect_vertical ⟨le_rfl, hL⟩ ht, by simp⟩
    have h := gradient_reset_vertical_lipschitz_real (M := 1) h2pi hseg
      (fun ζ hζ => hudiff ζ hζ.1) (fun ζ hζ => by
        rw [gradient_reset_fderiv_I, Real.norm_eq_abs]
        refine (abs_im_le_norm _).trans ?_
        rw [norm_mul, Complex.norm_conj, Complex.norm_exp, hζ.2, Real.exp_zero, mul_one]
        exact slope ζ hζ.1)
    have e : w 0 = u (((0:ℝ) : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * I) -
        u (((0:ℝ) : ℂ) + ((0:ℝ) : ℂ) * I) := by
      simp only [hw]; push_cast; ring_nf
    rw [e]
    linarith
  have hderiv_le : ∀ s ∈ Icc (0:ℝ) L,
      ‖fderiv ℝ u ((s : ℂ) + 2 * Real.pi * I) 1 - fderiv ℝ u (s : ℂ) 1‖ ≤
        ‖v ((s : ℂ) + 2 * Real.pi * I) - v s‖ * Real.exp s := by
    intro s _
    rw [gradient_reset_fderiv_one, gradient_reset_fderiv_one, gradient_reset_exp_top,
      ← sub_re, ← sub_mul, Real.norm_eq_abs]
    refine (abs_re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj, Complex.norm_exp, ofReal_re]
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le (f := w) (δ := 2 * Real.pi)
    (K := α) (ε := 0) (a := 0) (b := L)
    (fun s hs => (hwd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hwd s (Ico_subset_Icc_self hs)).hasDerivWithinAt) hw0
    (fun s hs => by
      have hs' := Ico_subset_Icc_self hs
      refine (hderiv_le s hs').trans ?_
      have hsep := sep s hs'
      have he := Real.exp_pos s
      have hee : Real.exp (-s) * Real.exp s = 1 := by rw [← Real.exp_add]; simp
      rw [add_zero, Real.norm_eq_abs]
      calc ‖v ((s : ℂ) + 2 * Real.pi * I) - v s‖ * Real.exp s ≤
            α * Real.exp (-s) * |w s| * Real.exp s := mul_le_mul_of_nonneg_right hsep he.le
        _ = α * |w s| := by rw [mul_right_comm, mul_assoc α, hee, mul_one])
  -- the jump integral
  have hJle : ∀ s ∈ Icc (0:ℝ) L, ‖v ((s : ℂ) + 2 * Real.pi * I) - v s‖ ≤
      2 * Real.pi * α * Real.exp ((α - 1) * s) := by
    intro s hs
    have hg := hgron s hs
    rw [gronwallBound_ε0, sub_zero, Real.norm_eq_abs] at hg
    refine (sep s hs).trans ?_
    have he := Real.exp_pos (-s)
    calc α * Real.exp (-s) * |w s| ≤ α * Real.exp (-s) * (2 * Real.pi * Real.exp (α * s)) :=
          mul_le_mul_of_nonneg_left hg (by positivity)
      _ = 2 * Real.pi * α * Real.exp ((α - 1) * s) := by
          rw [show (α - 1) * s = -s + α * s by ring, Real.exp_add]; ring
  have hJcont : ContinuousOn (fun s : ℝ => ‖v ((s : ℂ) + 2 * Real.pi * I) - v s‖) (Icc 0 L) :=
    ((hvcont.comp ((continuous_ofReal.add continuous_const).continuousOn)
      fun s hs => gradient_reset_rect_top hs).sub
      (hvcont.comp continuous_ofReal.continuousOn fun s hs => gradient_reset_rect_bottom hs)).norm
  have hjump : ∫ s in (0:ℝ)..L, ‖v ((s : ℂ) + 2 * Real.pi * I) - v s‖ ≤ 6.3 * α := by
    have hint2 : IntervalIntegrable (fun s : ℝ => 2 * Real.pi * α * Real.exp ((α - 1) * s))
        volume 0 L :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).intervalIntegrable 0 L
    have hmono := intervalIntegral.integral_mono_on hL
      (hJcont.intervalIntegrable_of_Icc (μ := volume) hL) hint2 hJle
    rw [intervalIntegral.integral_const_mul] at hmono
    have hdec := gradient_reset_integral_exp_decay (by linarith : α < 1) L
    have hpi := Real.pi_lt_d4
    have h1 : 2 * Real.pi * α * (1 / (1 - α)) ≤ 6.3 * α := by
      rw [mul_one_div, div_le_iff₀ (by linarith)]
      nlinarith
    calc _ ≤ 2 * Real.pi * α * ∫ s in (0:ℝ)..L, Real.exp ((α - 1) * s) := hmono
      _ ≤ 2 * Real.pi * α * (1 / (1 - α)) :=
          mul_le_mul_of_nonneg_left hdec (by positivity)
      _ ≤ 6.3 * α := h1
  have hGR := gradient_reset_slit_annulus hL hU smooth minimal slope (by positivity : 0 < 6.3 * α)
    (by linarith) (fun ζ hζ => (angular ζ hζ).trans (by linarith)) hjump
  intro ζ hζ
  exact (hGR ζ hζ 0 (gradient_reset_rect_zero_mem hL)).trans (by linarith)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.gradient_reset_cm4
