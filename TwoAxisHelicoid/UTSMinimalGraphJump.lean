import TwoAxisHelicoid.UTSMinimalGraphLogSlope
import TwoAxisHelicoid.SublinearSepSheetGradientWindow
import TwoAxisHelicoid.SublinearSeparationMultiscale

/-!
# The jump hypothesis of UTS from the repository's sublinear growth (Theorem 2.2)

Study: `audit/independent-annals-20261127/cm7-replacement-uts.md`, §2.2 and §3.7.

The study derives the jump bound from interpolation plus Lemma P (exponent `1/4`). Since
the repository now proves the *linear* estimate between the sheets
(`sublinear_sep_sheet_grad_estimate`, `SublinearSepSheetGradient*`, gap G1 of the F11
batch), the jump is obtained more directly and with the better exponent `1/2`:

* `uts_mg_jump_of_separation`: for ordered sheets with slope `≤ 1/2` on the unit disks
  around `ζ` and `ζ + 2πi`, `|v(ζ+2πi) - v(ζ)| ≤ 2 C_S w(ζ) / e^{Re ζ}`, where
  `C_S = sublinearSepSheetGradientConstant` and `w` is the separation;
* `uts_mg_separation_le_slope`: `|w(z₀)| ≤ 2π ε₀ e^{Re z₀}` if the slope is `≤ ε₀` on the
  vertical segment `[z₀, z₀ + 2πi]`;
* `uts_mg_slope_shift`: the slope field is invariant under deck shifts `u ↦ u(· + 2πℓi)`;
* `uts_mg_jump_decay` (Theorem 2.2): with the hypotheses of `sublinear_sep_multiscale_growth`
  (`α = 1/2`) at the dyadic scales `2^j R₀`, `j ≤ k`, for the `ℓ`-th sheet, and slope `≤ ε₀`
  on the inner circle of that sheet,
  `|v(ζ+2πi) - v(ζ)| ≤ 8π C_S ε₀ e^{-(Re ζ - log R₀)/2}` on
  `log R₀ ≤ Re ζ ≤ log(2^{k+1} R₀)`, `2πℓ ≤ Im ζ ≤ 2πℓ + 2π`. This is hypothesis (ii) of
  UTS-M with `a = 1/2`, `Λ = 4π C_S`, `t₁ ≥ log R₀` (`uts_mg_jump_hypothesis`).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Filter Metric Topology Complex
open scoped ContDiff Topology

theorem uts_mg_grad_sub {f g : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    utsMgGrad (fun x => f x - g x) z = utsMgGrad f z - utsMgGrad g z := by
  have h : fderiv ℝ (fun x => f x - g x) z = fderiv ℝ f z - fderiv ℝ g z := fderiv_sub hf hg
  apply Complex.ext <;> simp [utsMgGrad, h]

theorem uts_mg_gradSq_eq (f : ℂ → ℝ) (z : ℂ) : sublinearSepGradSq f z = ‖utsMgGrad f z‖ ^ 2 := by
  rw [uts_mg_grad_norm_sq]; rfl

theorem uts_mg_grad_norm_eq (u : ℂ → ℝ) (z : ℂ) :
    ‖utsMgGrad u z‖ = Real.exp z.re * ‖utsMgSlope u z‖ := by
  rw [uts_mg_slope_norm, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

/-- **The jump from the separation.** -/
theorem uts_mg_jump_of_separation {u : ℂ → ℝ} {ζ : ℂ}
    (smooth : ∀ z ∈ ball ζ 1 ∪ ball (ζ + logarithmicGraphStep) 1, ContDiffAt ℝ ∞ u z)
    (minimal : ∀ z ∈ ball ζ 1 ∪ ball (ζ + logarithmicGraphStep) 1,
      coordinateMeanCurvature (logarithmicGraph u) z = 0)
    (slope : ∀ z ∈ ball ζ 1 ∪ ball (ζ + logarithmicGraphStep) 1, ‖utsMgSlope u z‖ ≤ 1 / 2)
    (positive : ∀ z ∈ ball ζ 1, 0 < sublinearSepSeparation u z) :
    ‖utsMgSlope u (ζ + logarithmicGraphStep) - utsMgSlope u ζ‖ ≤
      2 * sublinearSepSheetGradientConstant * sublinearSepSeparation u ζ / ‖exp ζ‖ := by
  have hρ : 0 < ‖exp ζ‖ := norm_pos_iff.mpr (exp_ne_zero ζ)
  have rpos : 0 < ‖exp ζ‖ / 2 := by positivity
  have zero : (0 : ℂ) ∈ ball (0 : ℂ) (‖exp ζ‖ / 2) := mem_ball_self rpos
  have ballStep : ∀ x ∈ ball (0 : ℂ) (‖exp ζ‖ / 2),
      x ∈ ball (0 : ℂ) (‖exp (ζ + logarithmicGraphStep)‖ / 2) :=
    fun x hx => by rw [logarithmicGraph_horizontal_period]; exact hx
  have data₁ := logarithmic_minimal_graph_cartesian_branch (a := ζ)
    (fun z hz => smooth z (Or.inl hz)) (fun z hz => minimal z (Or.inl hz))
  have data₂ := logarithmic_minimal_graph_cartesian_branch (a := ζ + logarithmicGraphStep)
    (fun z hz => smooth z (Or.inr hz)) (fun z hz => minimal z (Or.inr hz))
  have in₁ : ∀ x ∈ ball (0 : ℂ) (‖exp ζ‖ / 2), logarithmicGraphBranch ζ x ∈ ball ζ 1 :=
    fun x hx => (logarithmicGraphBranch_control hx).1
  have in₂ : ∀ x ∈ ball (0 : ℂ) (‖exp ζ‖ / 2),
      logarithmicGraphBranch (ζ + logarithmicGraphStep) x ∈ ball (ζ + logarithmicGraphStep) 1 :=
    fun x hx => (logarithmicGraphBranch_control (ballStep x hx)).1
  have grad₁ : ∀ x ∈ ball (0 : ℂ) (‖exp ζ‖ / 2), utsMgGrad (u ∘ logarithmicGraphBranch ζ) x =
      utsMgSlope u (logarithmicGraphBranch ζ x) := fun x hx =>
    uts_mg_branch_slope hx ((smooth _ (Or.inl (in₁ x hx))).differentiableAt (by simp))
  have grad₂ : ∀ x ∈ ball (0 : ℂ) (‖exp ζ‖ / 2),
      utsMgGrad (u ∘ logarithmicGraphBranch (ζ + logarithmicGraphStep)) x =
        utsMgSlope u (logarithmicGraphBranch (ζ + logarithmicGraphStep) x) := fun x hx =>
    uts_mg_branch_slope (ballStep x hx) ((smooth _ (Or.inr (in₂ x hx))).differentiableAt (by simp))
  have sep : ∀ x, u (logarithmicGraphBranch (ζ + logarithmicGraphStep) x) -
      u (logarithmicGraphBranch ζ x) = sublinearSepSeparation u (logarithmicGraphBranch ζ x) :=
    fun x => by simp only [sublinearSepSeparation, sublinear_sep_branch_step]
  have quarter (z : ℂ) (hz : ‖z‖ ≤ 1 / 2) : ‖z‖ ^ 2 ≤ 1 / 4 := by
    have := pow_le_pow_left₀ (norm_nonneg z) hz 2
    norm_num at this ⊢
    linarith
  have est := sublinear_sep_sheet_grad_estimate (u ∘ logarithmicGraphBranch ζ)
    (u ∘ logarithmicGraphBranch (ζ + logarithmicGraphStep)) (‖exp ζ‖ / 2) rpos
    (fun x hx => by
      refine ⟨(data₁ x hx).1, (data₂ x (ballStep x hx)).1, (data₁ x hx).2.1,
        (data₂ x (ballStep x hx)).2.1, ?_, ?_, ?_⟩
      · rw [uts_mg_gradSq_eq, grad₁ x hx]
        exact quarter _ (slope _ (Or.inl (in₁ x hx)))
      · rw [uts_mg_gradSq_eq, grad₂ x hx]
        exact quarter _ (slope _ (Or.inr (in₂ x hx)))
      · have h1 := positive _ (in₁ x hx)
        have h2 := sep x
        simp only [Function.comp_apply]
        linarith)
  have d₁ : DifferentiableAt ℝ (u ∘ logarithmicGraphBranch ζ) 0 :=
    (data₁ 0 zero).1.differentiableAt (by simp)
  have d₂ : DifferentiableAt ℝ (u ∘ logarithmicGraphBranch (ζ + logarithmicGraphStep)) 0 :=
    (data₂ 0 (ballStep 0 zero)).1.differentiableAt (by simp)
  rw [uts_mg_gradSq_eq, uts_mg_grad_sub d₂ d₁, grad₁ 0 zero, grad₂ 0 zero,
    logarithmicGraphBranch_center, logarithmicGraphBranch_center] at est
  simp only [Function.comp_apply, logarithmicGraphBranch_center] at est
  have w0 : u (ζ + logarithmicGraphStep) - u ζ = sublinearSepSeparation u ζ := rfl
  rw [w0] at est
  have wpos := positive ζ (mem_ball_self one_pos)
  have hC := sublinearSepSheetGradientConstant_pos
  have hrhs : 0 ≤ sublinearSepSheetGradientConstant * sublinearSepSeparation u ζ / (‖exp ζ‖ / 2) := by
    positivity
  have j := (pow_le_pow_iff_left₀ (norm_nonneg _) hrhs two_ne_zero).mp est
  calc _ ≤ sublinearSepSheetGradientConstant * sublinearSepSeparation u ζ / (‖exp ζ‖ / 2) := j
    _ = _ := by field_simp

/-- **The base value.** The separation is at most `2π ε₀ e^{Re z₀}` if the slope is at most
`ε₀` along the vertical segment `[z₀, z₀ + 2πi]`. -/
theorem uts_mg_separation_le_slope {u : ℂ → ℝ} {z₀ : ℂ} {ε₀ : ℝ}
    (diff : ∀ s ∈ Icc (0 : ℝ) (2 * Real.pi), DifferentiableAt ℝ u (z₀ + s * I))
    (slope : ∀ s ∈ Icc (0 : ℝ) (2 * Real.pi), ‖utsMgSlope u (z₀ + s * I)‖ ≤ ε₀) :
    |sublinearSepSeparation u z₀| ≤ 2 * Real.pi * ε₀ * ‖exp z₀‖ := by
  have hpi := Real.pi_pos
  have hd : ∀ s ∈ Icc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun s : ℝ => u (z₀ + s * I)) (fderiv ℝ u (z₀ + s * I) I) s := by
    intro s hs
    have hγ : HasDerivAt (fun s : ℝ => z₀ + (s : ℂ) * I) I s := by
      have h := (((hasDerivAt_id s).ofReal_comp).mul_const I).const_add z₀
      simpa using h
    exact (diff s hs).hasFDerivAt.comp_hasDerivAt s hγ
  have bound : ∀ s ∈ Ico (0 : ℝ) (2 * Real.pi),
      ‖fderiv ℝ u (z₀ + s * I) I‖ ≤ Real.exp z₀.re * ε₀ := by
    intro s hs
    have hs' : s ∈ Icc (0 : ℝ) (2 * Real.pi) := Ico_subset_Icc_self hs
    have e1 : fderiv ℝ u (z₀ + s * I) I = (utsMgGrad u (z₀ + s * I)).im := rfl
    rw [e1, Real.norm_eq_abs]
    have e2 : (z₀ + (s : ℂ) * I).re = z₀.re := by simp
    calc |(utsMgGrad u (z₀ + s * I)).im| ≤ ‖utsMgGrad u (z₀ + s * I)‖ := abs_im_le_norm _
      _ = Real.exp z₀.re * ‖utsMgSlope u (z₀ + s * I)‖ := by rw [uts_mg_grad_norm_eq, e2]
      _ ≤ Real.exp z₀.re * ε₀ := mul_le_mul_of_nonneg_left (slope s hs') (Real.exp_pos _).le
  have mvt := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun s : ℝ => u (z₀ + s * I)) (fun s hs => (hd s hs).hasDerivWithinAt) bound
    (2 * Real.pi) (right_mem_Icc.mpr (by positivity))
  have e3 : z₀ + ((2 * Real.pi : ℝ) : ℂ) * I = z₀ + logarithmicGraphStep := by
    rw [logarithmicGraphStep]; push_cast; ring
  simp only [ofReal_zero, zero_mul, add_zero, sub_zero, Real.norm_eq_abs] at mvt
  rw [e3] at mvt
  rw [Complex.norm_exp]
  unfold sublinearSepSeparation
  linarith

/-- Deck shifts by whole turns leave the slope field unchanged. -/
theorem uts_mg_slope_shift (u : ℂ → ℝ) (ℓ : ℤ) (z : ℂ) :
    utsMgSlope (fun w => u (w + ℓ * logarithmicGraphStep)) z =
      utsMgSlope u (z + ℓ * logarithmicGraphStep) := by
  have hgrad : utsMgGrad (fun w => u (w + ℓ * logarithmicGraphStep)) z =
      utsMgGrad u (z + ℓ * logarithmicGraphStep) := by
    unfold utsMgGrad
    rw [fderiv_comp_add_right]
  have hexp : exp (-(z + ℓ * logarithmicGraphStep)) = exp (-z) := by
    rw [neg_add, exp_add]
    have : exp (-(ℓ * logarithmicGraphStep)) = 1 := by
      rw [logarithmicGraphStep, ← neg_mul, ← Int.cast_neg]
      exact Complex.exp_int_mul_two_pi_mul_I (-ℓ)
    rw [this, mul_one]
  unfold utsMgSlope
  rw [hgrad, hexp]

theorem uts_mg_step_shift_re (ℓ : ℤ) : ((ℓ : ℂ) * logarithmicGraphStep).re = 0 := by
  simp [logarithmicGraphStep]

theorem uts_mg_step_shift_im (ℓ : ℤ) : ((ℓ : ℂ) * logarithmicGraphStep).im = 2 * Real.pi * ℓ := by
  simp [logarithmicGraphStep]; ring

/-- The dyadic shell containing a radius. -/
theorem uts_mg_dyadic_index {R₀ t : ℝ} (k : ℕ) (h1 : Real.log R₀ ≤ t)
    (h2 : t ≤ Real.log (2 ^ (k + 1) * R₀)) :
    ∃ j : ℕ, j ≤ k ∧ Real.log (2 ^ j * R₀) ≤ t ∧ t ≤ Real.log (2 ^ (j + 1) * R₀) := by
  induction k with
  | zero => exact ⟨0, le_rfl, by simpa using h1, h2⟩
  | succ k ih =>
    by_cases h : t ≤ Real.log (2 ^ (k + 1) * R₀)
    · obtain ⟨j, hj, a1, a2⟩ := ih h
      exact ⟨j, hj.trans (Nat.le_succ k), a1, a2⟩
    · exact ⟨k + 1, le_rfl, (not_le.mp h).le, h2⟩

/-- **Theorem 2.2 (the jump hypothesis from the dyadic sublinear growth).** -/
theorem uts_mg_jump_decay :
    ∃ N : ℝ, 10 < N ∧ ∀ (R₀ ε₀ : ℝ) (u : ℂ → ℝ) (k : ℕ) (ℓ : ℤ), 0 < R₀ →
      (∀ j : ℕ, j ≤ k →
        SublinearSepMinimalGraph (fun z => u (z + ℓ * logarithmicGraphStep))
            (sublinearSepGraphRegion (2 ^ j * R₀) N) ∧
          ∀ z ∈ sublinearSepSheetRegion (2 ^ j * R₀) N,
            0 < sublinearSepSeparation (fun z => u (z + ℓ * logarithmicGraphStep)) z) →
      (∀ s ∈ Icc (0 : ℝ) (2 * Real.pi),
        ‖utsMgSlope u ((Real.log R₀ : ℂ) + ℓ * logarithmicGraphStep + s * I)‖ ≤ ε₀) →
      ∀ ζ : ℂ, Real.log R₀ ≤ ζ.re → ζ.re ≤ Real.log (2 ^ (k + 1) * R₀) →
        2 * Real.pi * ℓ ≤ ζ.im → ζ.im ≤ 2 * Real.pi * ℓ + 2 * Real.pi →
        ‖utsMgSlope u (ζ + logarithmicGraphStep) - utsMgSlope u ζ‖ ≤
          8 * Real.pi * sublinearSepSheetGradientConstant * ε₀ *
            Real.exp (-(ζ.re - Real.log R₀) / 2) := by
  obtain ⟨N, hN, growth⟩ := sublinear_sep_multiscale_growth (α := 1 / 2) (by norm_num)
  refine ⟨N, hN, ?_⟩
  intro R₀ ε₀ u k ℓ hR hyp base ζ h1 h2 h3 h4
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hlog2 := Real.log_two_lt_d9
  have hlog2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have piN : 2 * Real.pi + 1 < Real.pi * N := by
    have := mul_lt_mul_of_pos_left (show (3 : ℝ) < N by linarith) hpi
    linarith
  obtain ⟨uℓ, huℓ⟩ : ∃ uℓ : ℂ → ℝ, uℓ = fun z => u (z + ℓ * logarithmicGraphStep) := ⟨_, rfl⟩
  rw [← huℓ] at hyp
  have shift : ∀ z, utsMgSlope uℓ z = utsMgSlope u (z + ℓ * logarithmicGraphStep) := fun z => by
    rw [huℓ]; exact uts_mg_slope_shift u ℓ z
  obtain ⟨j, hjk, hj1, hj2⟩ := uts_mg_dyadic_index k h1 h2
  obtain ⟨ζ', hζ'⟩ : ∃ ζ' : ℂ, ζ' = ζ - ℓ * logarithmicGraphStep := ⟨_, rfl⟩
  have re' : ζ'.re = ζ.re := by rw [hζ', sub_re, uts_mg_step_shift_re, sub_zero]
  have im' : ζ'.im = ζ.im - 2 * Real.pi * ℓ := by rw [hζ', sub_im, uts_mg_step_shift_im]
  have hscale : 0 < 2 ^ j * R₀ := by positivity
  have hlogj : Real.log (2 ^ (j + 1) * R₀) = Real.log 2 + Real.log (2 ^ j * R₀) := by
    rw [pow_succ, mul_comm ((2 : ℝ) ^ j) 2, mul_assoc, Real.log_mul (by norm_num) hscale.ne']
  have graph := (hyp j hjk).1
  have pos := (hyp j hjk).2
  -- growth of the separation of the shifted graph
  have gw := growth R₀ uℓ j hR (fun j' hj' => hyp j' (hj'.trans hjk)) ζ'
    (by rw [re']; exact hj1) (by rw [re']; exact hj2) (by rw [im']; linarith)
    (by rw [im']; linarith) (Real.log R₀ : ℂ) (by simp) (by simp) (by simp; positivity)
  -- the base value on the inner circle
  have graph0 := (hyp 0 (Nat.zero_le k)).1
  have inG : ∀ s ∈ Icc (0 : ℝ) (2 * Real.pi),
      (Real.log R₀ : ℂ) + s * I ∈ sublinearSepGraphRegion (2 ^ 0 * R₀) N := by
    intro s hs
    refine ⟨?_, ?_⟩
    · simp only [pow_zero, one_mul, add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im,
        mul_zero, mul_one, add_zero, sub_self, abs_zero]
      linarith
    · simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_zero, mul_one, zero_add,
        add_zero]
      rw [abs_of_nonneg hs.1]
      linarith [hs.2]
  have wb : sublinearSepSeparation uℓ (Real.log R₀ : ℂ) ≤ 2 * Real.pi * ε₀ * R₀ := by
    have h := uts_mg_separation_le_slope (u := uℓ) (z₀ := (Real.log R₀ : ℂ)) (ε₀ := ε₀)
      (fun s hs => (graph0.smooth _ (inG s hs)).differentiableAt (by simp))
      (fun s hs => by
        rw [shift]
        have e : (Real.log R₀ : ℂ) + s * I + ℓ * logarithmicGraphStep =
            (Real.log R₀ : ℂ) + ℓ * logarithmicGraphStep + s * I := by ring
        rw [e]
        exact base s hs)
    rw [Complex.norm_exp, ofReal_re, Real.exp_log hR] at h
    exact (le_abs_self _).trans h
  -- the jump of the shifted graph at `ζ'`
  have sheet' : ζ' ∈ sublinearSepSheetRegion (2 ^ j * R₀) N := by
    refine ⟨?_, ?_⟩
    · rw [re', abs_lt]; constructor <;> linarith
    · rw [im', abs_lt]; constructor <;> linarith
  have inGraph (z : ℂ) (hz : z ∈ ball ζ' 1 ∪ ball (ζ' + logarithmicGraphStep) 1) :
      z ∈ sublinearSepGraphRegion (2 ^ j * R₀) N := sublinear_sep_ball_graphRegion sheet' hz
  have inSheet (z : ℂ) (hz : z ∈ ball ζ' 1) : z ∈ sublinearSepSheetRegion (2 ^ j * R₀) N := by
    rw [mem_ball, dist_eq_norm] at hz
    have a1 := abs_lt.mp (lt_of_le_of_lt (abs_re_le_norm (z - ζ')) hz)
    have a2 := abs_lt.mp (lt_of_le_of_lt (abs_im_le_norm (z - ζ')) hz)
    rw [sub_re, re'] at a1
    rw [sub_im, im'] at a2
    exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  have slopeHalf (z : ℂ) (hz : z ∈ sublinearSepGraphRegion (2 ^ j * R₀) N) :
      ‖utsMgSlope uℓ z‖ ≤ 1 / 2 := by
    have g := graph.gradient z hz
    have e := uts_mg_grad_norm_eq uℓ z
    have e2 := uts_mg_grad_norm_sq uℓ z
    have hE := Real.exp_pos z.re
    have hE2 : Real.exp z.re ^ 2 = Real.exp (2 * z.re) := by
      rw [← Real.exp_nat_mul]; push_cast; ring_nf
    have sq : (Real.exp z.re * ‖utsMgSlope uℓ z‖) ^ 2 ≤ (Real.exp z.re * (1 / 2)) ^ 2 := by
      rw [← e, e2, mul_pow, hE2]
      linarith
    have := (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp sq
    exact le_of_mul_le_mul_left this hE
  have J := uts_mg_jump_of_separation (u := uℓ) (ζ := ζ')
    (fun z hz => graph.smooth z (inGraph z hz)) (fun z hz => graph.minimal z (inGraph z hz))
    (fun z hz => slopeHalf z (inGraph z hz)) (fun z hz => pos z (inSheet z hz))
  rw [shift, shift] at J
  have back1 : ζ' + logarithmicGraphStep + ℓ * logarithmicGraphStep = ζ + logarithmicGraphStep := by
    rw [hζ']; ring
  have back2 : ζ' + ℓ * logarithmicGraphStep = ζ := by rw [hζ']; ring
  rw [back1, back2, Complex.norm_exp, re'] at J
  -- the dyadic factor
  have hC := sublinearSepSheetGradientConstant_pos
  have hε0 : 0 ≤ ε₀ := (norm_nonneg _).trans (base 0 ⟨le_rfl, by positivity⟩)
  have factor : (2 : ℝ) ^ (((j : ℝ) + 2) * (1 / 2)) ≤
      2 * Real.exp ((ζ.re - Real.log R₀) / 2) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hj : (j : ℝ) * Real.log 2 ≤ ζ.re - Real.log R₀ := by
      have : Real.log (2 ^ j * R₀) = (j : ℝ) * Real.log 2 + Real.log R₀ := by
        rw [Real.log_mul (by positivity) hR.ne', Real.log_pow]
      linarith
    have e : Real.log 2 * (((j : ℝ) + 2) * (1 / 2)) = Real.log 2 + (j : ℝ) * Real.log 2 / 2 := by
      ring
    rw [e, Real.exp_add, Real.exp_log (by norm_num)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact Real.exp_le_exp.mpr (by linarith)
  have hpow : 0 ≤ (2 : ℝ) ^ (((j : ℝ) + 2) * (1 / 2)) := Real.rpow_nonneg (by norm_num) _
  have wζ : sublinearSepSeparation uℓ ζ' ≤
      2 * Real.exp ((ζ.re - Real.log R₀) / 2) * (2 * Real.pi * ε₀ * R₀) :=
    gw.trans ((mul_le_mul_of_nonneg_left wb hpow).trans
      (mul_le_mul_of_nonneg_right factor (by positivity)))
  have hEt := Real.exp_pos ζ.re
  have e1 : Real.exp ((ζ.re - Real.log R₀) / 2) * R₀ / Real.exp ζ.re =
      Real.exp (-(ζ.re - Real.log R₀) / 2) := by
    calc Real.exp ((ζ.re - Real.log R₀) / 2) * R₀ / Real.exp ζ.re =
        Real.exp ((ζ.re - Real.log R₀) / 2) * Real.exp (Real.log R₀) / Real.exp ζ.re := by
          rw [Real.exp_log hR]
      _ = Real.exp ((ζ.re - Real.log R₀) / 2 + Real.log R₀ - ζ.re) := by
          rw [Real.exp_sub, Real.exp_add]
      _ = Real.exp (-(ζ.re - Real.log R₀) / 2) := by congr 1; ring
  calc ‖utsMgSlope u (ζ + logarithmicGraphStep) - utsMgSlope u ζ‖
      ≤ 2 * sublinearSepSheetGradientConstant * sublinearSepSeparation uℓ ζ' / Real.exp ζ.re := J
    _ ≤ 2 * sublinearSepSheetGradientConstant *
          (2 * Real.exp ((ζ.re - Real.log R₀) / 2) * (2 * Real.pi * ε₀ * R₀)) / Real.exp ζ.re := by
        apply div_le_div_of_nonneg_right _ hEt.le
        exact mul_le_mul_of_nonneg_left wζ (by positivity)
    _ = 8 * Real.pi * sublinearSepSheetGradientConstant * ε₀ *
          (Real.exp ((ζ.re - Real.log R₀) / 2) * R₀ / Real.exp ζ.re) := by ring
    _ = _ := by rw [e1]

/-- **The jump hypothesis of UTS-M.** On a window whose inner end `t₁` is at least `log R₀`,
Theorem 2.2 is hypothesis (ii) of `uts_mg_uniform` with `a = 1/2`, `Λ = 4π C_S`. -/
theorem uts_mg_jump_hypothesis {u : ℂ → ℝ} {R₀ ε₀ t₁ : ℝ} {ζ : ℂ} (ht₁ : Real.log R₀ ≤ t₁)
    (jump : ‖utsMgSlope u (ζ + logarithmicGraphStep) - utsMgSlope u ζ‖ ≤
      8 * Real.pi * sublinearSepSheetGradientConstant * ε₀ *
        Real.exp (-(ζ.re - Real.log R₀) / 2)) (hε : 0 ≤ ε₀) :
    ‖utsMgSlope u (ζ + logarithmicGraphStep) - utsMgSlope u ζ‖ ≤
      2 * (4 * Real.pi * sublinearSepSheetGradientConstant) * ε₀ *
        Real.exp (-(1 / 2) * (ζ.re - t₁)) := by
  have hC := sublinearSepSheetGradientConstant_pos
  have hpi := Real.pi_pos
  have k : -(ζ.re - Real.log R₀) / 2 ≤ -(1 / 2) * (ζ.re - t₁) := by linarith
  have := Real.exp_le_exp.mpr k
  calc _ ≤ 8 * Real.pi * sublinearSepSheetGradientConstant * ε₀ *
        Real.exp (-(ζ.re - Real.log R₀) / 2) := jump
    _ ≤ 8 * Real.pi * sublinearSepSheetGradientConstant * ε₀ *
        Real.exp (-(1 / 2) * (ζ.re - t₁)) := mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := by ring

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.uts_mg_jump_of_separation
#print axioms TwoAxisHelicoid.uts_mg_separation_le_slope
#print axioms TwoAxisHelicoid.uts_mg_slope_shift
#print axioms TwoAxisHelicoid.uts_mg_dyadic_index
#print axioms TwoAxisHelicoid.uts_mg_jump_decay
#print axioms TwoAxisHelicoid.uts_mg_jump_hypothesis
