import TwoAxisHelicoid.GradientResetLogForms

/-!
# Gradient reset, part 4: the log-polar rectangle, segment integrals, pointwise bounds

Study: `audit/independent-annals-20261127/gradient-reset-study.md`, §2.1 and §3.2 (K5)
(task key `grlean`).

* `gradientResetRect L = Q_L = {0 ≤ s ≤ L, 0 ≤ θ ≤ 2π}` (the slit annulus `S^{0,2π}_{1,e^L}`):
  convex, compact, monotone in `L`.
* `gradient_reset_segment_ftc`: the fundamental theorem of calculus along a segment inside a
  set on which a function has a within-derivative.
* `gradient_reset_logForm_norm_le`, `gradient_reset_logForm_sub_norm_le`,
  `gradient_reset_logForm_norm_ge`: (K3)–(K5) for the pulled-back form
  `η_ζ(e) = F conj(e e^ζ) + G e e^ζ`, with the factor `|e^ζ| = e^{Re ζ}`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Metric MeasureTheory intervalIntegral
open scoped ComplexConjugate Topology ContDiff

/-- The log-polar rectangle `Q_L = {0 ≤ s ≤ L, 0 ≤ θ ≤ 2π}`. -/
def gradientResetRect (L : ℝ) : Set ℂ :=
  {ζ | 0 ≤ ζ.re ∧ ζ.re ≤ L ∧ 0 ≤ ζ.im ∧ ζ.im ≤ 2 * Real.pi}

theorem mem_gradientResetRect {L : ℝ} {ζ : ℂ} :
    ζ ∈ gradientResetRect L ↔ 0 ≤ ζ.re ∧ ζ.re ≤ L ∧ 0 ≤ ζ.im ∧ ζ.im ≤ 2 * Real.pi := Iff.rfl

theorem gradientResetRect_eq (L : ℝ) :
    gradientResetRect L = Icc 0 L ×ℂ Icc 0 (2 * Real.pi) := by
  ext ζ
  simp only [mem_gradientResetRect, mem_reProdIm, mem_Icc]
  tauto

theorem gradientResetRect_convex (L : ℝ) : Convex ℝ (gradientResetRect L) := by
  have h := ((convex_halfSpace_re_ge 0).inter (convex_halfSpace_re_le L)).inter
    ((convex_halfSpace_im_ge 0).inter (convex_halfSpace_im_le (2 * Real.pi)))
  convert h using 1
  ext ζ
  simp only [mem_gradientResetRect, mem_inter_iff, Set.mem_ofPred_eq]
  tauto

theorem gradientResetRect_isCompact (L : ℝ) : IsCompact (gradientResetRect L) := by
  rw [gradientResetRect_eq]
  exact isCompact_Icc.reProdIm isCompact_Icc

theorem gradientResetRect_mono {ℓ L : ℝ} (h : ℓ ≤ L) :
    gradientResetRect ℓ ⊆ gradientResetRect L := fun _ hζ =>
  ⟨hζ.1, hζ.2.1.trans h, hζ.2.2⟩

theorem gradient_reset_rect_zero_mem {L : ℝ} (hL : 0 ≤ L) : (0:ℂ) ∈ gradientResetRect L := by
  simp only [mem_gradientResetRect, zero_re, zero_im, le_refl, true_and, hL]
  positivity

/-- Points of the bottom edge `θ = 0`. -/
theorem gradient_reset_rect_bottom {L s : ℝ} (hs : s ∈ Icc 0 L) :
    ((s : ℂ)) ∈ gradientResetRect L := by
  simp only [mem_gradientResetRect, ofReal_re, ofReal_im, le_refl, hs.1, hs.2, true_and]
  positivity

/-- Points of the top edge `θ = 2π`. -/
theorem gradient_reset_rect_top {L s : ℝ} (hs : s ∈ Icc 0 L) :
    (s : ℂ) + 2 * Real.pi * I ∈ gradientResetRect L := by
  have hre : ((s : ℂ) + 2 * Real.pi * I).re = s := by simp
  have him : ((s : ℂ) + 2 * Real.pi * I).im = 2 * Real.pi := by simp
  rw [mem_gradientResetRect, hre, him]
  exact ⟨hs.1, hs.2, by positivity, le_rfl⟩

/-- Points of the vertical segment `Re = c`. -/
theorem gradient_reset_rect_vertical {L c t : ℝ} (hc : c ∈ Icc 0 L)
    (ht : t ∈ Icc 0 (2 * Real.pi)) : (c : ℂ) + (t : ℂ) * I ∈ gradientResetRect L := by
  simp only [mem_gradientResetRect, add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, add_im,
    mul_im]
  refine ⟨by linarith [hc.1], by linarith [hc.2], by linarith [ht.1], by linarith [ht.2]⟩

theorem gradient_reset_exp_top (s : ℝ) : exp ((s : ℂ) + 2 * Real.pi * I) = exp (s : ℂ) := by
  rw [exp_add, exp_two_pi_mul_I, mul_one]

/-- **Fundamental theorem of calculus along a segment** inside a set on which `Φ` has the
within-derivative `φ`. -/
theorem gradient_reset_segment_ftc {Φ : ℂ → ℂ} {φ : ℂ → ℂ →L[ℝ] ℂ} {S : Set ℂ}
    (hΦ : ∀ ζ ∈ S, HasFDerivWithinAt Φ (φ ζ) S ζ) {a d : ℂ} {T : ℝ} (hT : 0 ≤ T)
    (seg : ∀ t ∈ Icc (0:ℝ) T, a + (t : ℂ) * d ∈ S)
    (cont : ContinuousOn (fun t : ℝ => φ (a + t * d) d) (Icc 0 T)) :
    ∫ t in (0:ℝ)..T, φ (a + t * d) d = Φ (a + T * d) - Φ a := by
  have hderiv : ∀ t ∈ Icc (0:ℝ) T, HasDerivWithinAt (fun t : ℝ => Φ (a + t * d))
      (φ (a + t * d) d) (Icc 0 T) t := by
    intro t ht
    have hl : HasDerivAt (fun t : ℝ => a + (t : ℂ) * d) d t := by
      simpa using ((hasDerivAt_id t).ofReal_comp.mul_const d).const_add a
    exact (hΦ _ (seg t ht)).comp_hasDerivWithinAt t hl.hasDerivWithinAt (fun s hs => seg s hs)
  have h := integral_eq_sub_of_hasDerivAt_of_le hT
    (fun t ht => (hderiv t ht).continuousWithinAt)
    (fun t ht => (hderiv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    (cont.intervalIntegrable_of_Icc hT)
  simpa using h

theorem gradient_reset_segment_continuous (a d : ℂ) :
    Continuous (fun t : ℝ => a + (t : ℂ) * d) :=
  continuous_const.add (continuous_ofReal.mul continuous_const)

/-- Continuity of `t ↦ φ (a + t d) e` along a segment inside `S`. -/
theorem gradient_reset_segment_continuousOn_clm {φ : ℂ → ℂ →L[ℝ] ℂ} {S : Set ℂ}
    (hφ : ContinuousOn φ S) {a d : ℂ} {T : ℝ} (seg : ∀ t ∈ Icc (0:ℝ) T, a + (t : ℂ) * d ∈ S)
    (e : ℂ) : ContinuousOn (fun t : ℝ => φ (a + t * d) e) (Icc 0 T) :=
  (hφ.comp (gradient_reset_segment_continuous a d).continuousOn (fun t ht => seg t ht)).clm_apply
    continuousOn_const

/-- Continuity of `t ↦ f (a + t d)` along a segment inside `S`. -/
theorem gradient_reset_segment_continuousOn {f : ℂ → ℂ} {S : Set ℂ}
    (hf : ContinuousOn f S) {a d : ℂ} {T : ℝ} (seg : ∀ t ∈ Icc (0:ℝ) T, a + (t : ℂ) * d ∈ S) :
    ContinuousOn (fun t : ℝ => f (a + t * d)) (Icc 0 T) :=
  hf.comp (gradient_reset_segment_continuous a d).continuousOn (fun t ht => seg t ht)

/-- (K5) for the pulled-back form: `|η_ζ(e)| ≤ 1.2073 |e| e^{Re ζ}`. -/
theorem gradient_reset_logForm_norm_le {g : ℂ → ℂ} {ζ : ℂ} (hg : ‖g ζ‖ ≤ 0.4143) (e : ℂ) :
    ‖gradientResetLogFormOf g ζ e‖ ≤ 1.2073 * (‖e‖ * Real.exp ζ.re) := by
  rw [gradientResetLogFormOf_apply]
  refine (gradient_reset_form_norm_le (by linarith) _).trans ?_
  rw [norm_mul, Complex.norm_exp]
  exact mul_le_mul_of_nonneg_right (gradient_reset_F_add_norm_G hg) (by positivity)

/-- (K3) for the pulled-back form: `|η_ζ(e)| ≥ 0.8534 |e| e^{Re ζ}`. -/
theorem gradient_reset_form_exp_norm_ge {g₀ : ℂ} (hg : ‖g₀‖ ≤ 0.4143) (k : ℂ) :
    0.8534 * ‖k‖ ≤ ‖gradientResetForm g₀ k‖ :=
  (mul_le_mul_of_nonneg_right (gradient_reset_F_sub_norm_G hg) (norm_nonneg k)).trans
    (gradient_reset_form_norm_ge (by linarith) k)

/-- (K4)+(K5): `|η_{g₁}(k) - η_{g₂}(k)| ≤ 1.21 |g₁ - g₂| |k|`. -/
theorem gradient_reset_form_sub_le {g₁ g₂ : ℂ} (h1 : ‖g₁‖ ≤ 0.4143) (h2 : ‖g₂‖ ≤ 0.4143)
    (k : ℂ) : ‖gradientResetForm g₁ k - gradientResetForm g₂ k‖ ≤ 1.21 * ‖g₁ - g₂‖ * ‖k‖ :=
  (gradient_reset_form_sub_norm_le g₁ g₂ k).trans
    (mul_le_mul_of_nonneg_right (gradient_reset_FG_lipschitz h1 h2) (norm_nonneg k))

theorem gradient_reset_norm_mul_exp (e ζ : ℂ) : ‖e * exp ζ‖ = ‖e‖ * Real.exp ζ.re := by
  rw [norm_mul, Complex.norm_exp]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.gradient_reset_segment_ftc
#print axioms TwoAxisHelicoid.gradientResetRect_isCompact
#print axioms TwoAxisHelicoid.gradient_reset_logForm_norm_le
#print axioms TwoAxisHelicoid.gradient_reset_form_sub_le
