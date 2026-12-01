import TwoAxisHelicoid.GradientResetApplicationHessian
import TwoAxisHelicoid.SublinearSeparationGradient

/-!
# Gradient reset applications, part 3: the slit jump from the separation (study §4.2 (b))

Task key `gr2`; study `audit/independent-annals-20261127/gradient-reset-study.md`, §2.4 and
§4.2 (b) (Lemma II.4.1′).

At the bottom-edge point `s` of the slit annulus the two sheets beside the slit are the centred
Cartesian branches `U₁ = u ∘ logarithmicGraphBranch s` (lower) and
`U₂ = u ∘ logarithmicGraphBranch (s + 2πi)` (upper) over the horizontal disk `D(0, e^s/2)`
(`logarithmic_minimal_graph_cartesian_branch`). The slit jump is
`J(s) = |v(s + 2πi) - v(s)| = |∇(U₂ - U₁)(0)|`. CM II Lemma 2.11 in planar form
(`planar_minimal_graph_separation_lemma`: Harnack + Heinz interpolation) gives
`|∂_d (U₂ - U₁)(0)| ≤ 2 C_H ρ_s / t + 2 (7·3072/R) t`, `R = e^s/8`, for ordered sheets with
slopes `≤ 1/2` and separation `|w(s)| ≤ ρ_s`.

* `gradient_reset_app_dual_norm_le`: `|ℓ d| ≤ B` on the unit ball gives `|(ℓ 1, ℓ i)| ≤ B`.
* `gradient_reset_app_branch_cartGrad`: the branch at `a` has gradient `v` at the lifted point.
* `gradient_reset_app_planar_jump`: the planar estimate for `|∇U₂(0) - ∇U₁(0)|`, either order.
* `gradient_reset_app_jump_bound`: if `|w(s)| ≤ 4πε e^{s/2}` with `0 < ε ≤ 1/1024`, then
  `J(s) ≤ K √ε e^{-s/4}` with `K = gradientResetAppJumpConstant = 8π C_H + 344064`
  (take `t = √ε e^{3s/4}`). This is CM's "separation ≤ 4πε₁ t^{1/2} over ∂D_t" (CM I
  Lemma II.4.1) turned into an integrable jump bound.

The constant `C_H = minimalGraphSeparationHarnackConstant` is the repo's universal Harnack
constant (a fixed real number, not evaluated numerically), so `K` is universal but not numeric.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Metric
open scoped ComplexConjugate Topology ContDiff

/-- The constant of the jump bound: `K = 8 π C_H + 344064`. -/
def gradientResetAppJumpConstant : ℝ :=
  8 * Real.pi * minimalGraphSeparationHarnackConstant + 344064

theorem gradientResetAppJumpConstant_pos : 0 < gradientResetAppJumpConstant := by
  have h : 0 < minimalGraphSeparationHarnackConstant := planarHarnackConstant_pos (1 / 2) 2
  have h1 : 0 < 8 * Real.pi * minimalGraphSeparationHarnackConstant :=
    mul_pos (mul_pos (by norm_num) Real.pi_pos) h
  unfold gradientResetAppJumpConstant
  linarith

/-- `|ℓ d| ≤ B` for `‖d‖ ≤ 1` gives `|(ℓ 1, ℓ i)| ≤ B`. -/
theorem gradient_reset_app_dual_norm_le {ℓ : ℂ →L[ℝ] ℝ} {B : ℝ}
    (h : ∀ d : ℂ, ‖d‖ ≤ 1 → |ℓ d| ≤ B) : ‖(⟨ℓ 1, ℓ I⟩ : ℂ)‖ ≤ B := by
  obtain ⟨G, hG⟩ : ∃ G : ℂ, G = ⟨ℓ 1, ℓ I⟩ := ⟨_, rfl⟩
  rw [← hG]
  have hre : G.re = ℓ 1 := by rw [hG]
  have him : G.im = ℓ I := by rw [hG]
  have hsq : ‖G‖ ^ 2 = ℓ G := by
    rw [real_linear_complex_expansion ℓ G, Complex.sq_norm, Complex.normSq_apply,
      smul_eq_mul, smul_eq_mul, hre, him]
  rcases eq_or_lt_of_le (norm_nonneg G) with h0 | hpos
  · rw [← h0]; exact (abs_nonneg _).trans (h 0 (by simp))
  · have hne : ‖G‖ ≠ 0 := hpos.ne'
    have hd : ‖(‖G‖⁻¹ : ℝ) • G‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hne]
    have h1 := h _ hd
    rw [map_smul, smul_eq_mul, ← hsq] at h1
    have e : ‖G‖⁻¹ * ‖G‖ ^ 2 = ‖G‖ := by
      rw [sq, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    rw [e, abs_norm] at h1
    exact h1

/-- The Cartesian branch at `a` has gradient `v` at the lifted point. -/
theorem gradient_reset_app_branch_cartGrad {u : ℂ → ℝ} {a w : ℂ}
    (hw : w ∈ ball (0:ℂ) (‖exp a‖ / 2))
    (hu : DifferentiableAt ℝ u (logarithmicGraphBranch a w)) :
    gradientResetCartGrad (u ∘ logarithmicGraphBranch a) w =
      gradientResetLogGrad u (logarithmicGraphBranch a w) := by
  have ctrl := logarithmicGraphBranch_control hw
  have hdiff : DifferentiableAt ℝ (u ∘ logarithmicGraphBranch a) w :=
    hu.comp w (ctrl.2.1.differentiableAt.restrictScalars ℝ)
  have e : exp (logarithmicGraphBranch a w) - exp a = w := by rw [ctrl.2.2]; ring
  have h := gradient_reset_logGrad_branch ctrl.1 (by rw [e]; exact hdiff)
  rw [e] at h
  exact h.symm

/-- **The planar two-sheet jump estimate**: two smooth minimal graphs over `D(0, r)` with slopes
`≤ 1/2`, strictly ordered (either way) and with `|U₂(0) - U₁(0)| ≤ ρ`, have
`|∇U₂(0) - ∇U₁(0)| ≤ 2 C_H ρ / t + 2 (7·3072/(r/4)) t` for `0 < t ≤ r/16`. -/
theorem gradient_reset_app_planar_jump {U₁ U₂ : ℂ → ℝ} {r ρ t : ℝ} (hr : 0 < r)
    (smooth₁ : ∀ z ∈ ball (0:ℂ) r, ContDiffAt ℝ ∞ U₁ z)
    (smooth₂ : ∀ z ∈ ball (0:ℂ) r, ContDiffAt ℝ ∞ U₂ z)
    (minimal₁ : ∀ z ∈ ball (0:ℂ) r, MinimalGraphEquation U₁ z)
    (minimal₂ : ∀ z ∈ ball (0:ℂ) r, MinimalGraphEquation U₂ z)
    (gradient₁ : ∀ z ∈ ball (0:ℂ) r, fderiv ℝ U₁ z 1 ^ 2 + fderiv ℝ U₁ z I ^ 2 ≤ 1 / 4)
    (gradient₂ : ∀ z ∈ ball (0:ℂ) r, fderiv ℝ U₂ z 1 ^ 2 + fderiv ℝ U₂ z I ^ 2 ≤ 1 / 4)
    (ordered : (∀ z ∈ ball (0:ℂ) r, U₁ z < U₂ z) ∨ (∀ z ∈ ball (0:ℂ) r, U₂ z < U₁ z))
    (close : |U₂ 0 - U₁ 0| ≤ ρ) (ht : 0 < t) (htr : t ≤ r / 16) :
    ‖gradientResetCartGrad U₂ 0 - gradientResetCartGrad U₁ 0‖ ≤
      2 * (minimalGraphSeparationHarnackConstant * ρ) / t + 2 * (7 * (3072 / (r / 4))) * t := by
  have hR : 0 < r / 4 := by positivity
  have inside : closedBall (0:ℂ) (2 * (r / 4)) ⊆ ball (0:ℂ) r :=
    closedBall_subset_ball (by linarith)
  have sub : ball (0:ℂ) (r / 4) ⊆ ball (0:ℂ) r := ball_subset_ball (by linarith)
  have z0 : (0:ℂ) ∈ ball (0:ℂ) (r / 4 / 4) := mem_ball_self (by positivity)
  have htR : t ≤ r / 4 / 4 := by linarith
  have hd₁ : DifferentiableAt ℝ U₁ 0 := (smooth₁ 0 (mem_ball_self hr)).differentiableAt (by simp)
  have hd₂ : DifferentiableAt ℝ U₂ 0 := (smooth₂ 0 (mem_ball_self hr)).differentiableAt (by simp)
  obtain ⟨cl₁, cl₂⟩ := abs_le.mp close
  have dir : ∀ d : ℂ, ‖d‖ ≤ 1 → |fderiv ℝ (fun x => U₂ x - U₁ x) 0 d| ≤
      2 * (minimalGraphSeparationHarnackConstant * ρ) / t + 2 * (7 * (3072 / (r / 4))) * t := by
    intro d hd
    rcases ordered with ord | ord
    · exact (planar_minimal_graph_separation_lemma (ρ := ρ) isOpen_ball hR inside smooth₁
        smooth₂ minimal₁ minimal₂ gradient₁ gradient₂ (fun z hz => ord z (sub hz))
        (by linarith) hd z0 ht htR).2
    · have h := (planar_minimal_graph_separation_lemma (ρ := ρ) isOpen_ball hR inside smooth₂
        smooth₁ minimal₂ minimal₁ gradient₂ gradient₁ (fun z hz => ord z (sub hz))
        (by linarith) hd z0 ht htR).2
      have e : fderiv ℝ (fun x => U₁ x - U₂ x) 0 d =
          -(fderiv ℝ (fun x => U₂ x - U₁ x) 0 d) := by
        rw [fderiv_fun_sub hd₁ hd₂, fderiv_fun_sub hd₂ hd₁]
        simp only [_root_.sub_apply]
        ring
      rwa [e, abs_neg] at h
  have heq : gradientResetCartGrad U₂ 0 - gradientResetCartGrad U₁ 0 =
      ⟨fderiv ℝ (fun x => U₂ x - U₁ x) 0 1, fderiv ℝ (fun x => U₂ x - U₁ x) 0 I⟩ := by
    rw [fderiv_fun_sub hd₂ hd₁]
    apply Complex.ext <;> simp [gradientResetCartGrad, graphSlope]
  rw [heq]
  exact gradient_reset_app_dual_norm_le dir

/-- **The slit jump bound** (study §4.2 (b)): at a bottom-edge point `s ≥ 0` whose two unit
log-disks (around `s` and `s + 2πi`) carry a smooth minimal log-graph with `|v| ≤ 1/2`, with
ordered sheets beside the slit and separation `|w(s)| ≤ 4πε e^{s/2}`, `0 < ε ≤ 1/1024`,
the jump satisfies `J(s) = |v(s+2πi) - v(s)| ≤ K √ε e^{-s/4}`. -/
theorem gradient_reset_app_jump_bound {u : ℂ → ℝ} {Ω : Set ℂ} {s ε : ℝ} (hs : 0 ≤ s)
    (hε : 0 < ε) (hε1 : ε ≤ 1 / 1024)
    (ball₁ : ball (s : ℂ) 1 ⊆ Ω) (ball₂ : ball ((s : ℂ) + 2 * Real.pi * I) 1 ⊆ Ω)
    (smooth : ∀ ζ ∈ Ω, ContDiffAt ℝ ∞ u ζ)
    (minimal : ∀ ζ ∈ Ω, coordinateMeanCurvature (logarithmicGraph u) ζ = 0)
    (slope : ∀ ζ ∈ Ω, ‖gradientResetLogGrad u ζ‖ ≤ 1 / 2)
    (ordered : (∀ ζ ∈ ball (s : ℂ) 1, u ζ < u (ζ + logarithmicGraphStep)) ∨
      (∀ ζ ∈ ball (s : ℂ) 1, u (ζ + logarithmicGraphStep) < u ζ))
    (sep : |u ((s : ℂ) + 2 * Real.pi * I) - u s| ≤ 4 * Real.pi * ε * Real.exp (s / 2)) :
    ‖gradientResetLogGrad u ((s : ℂ) + 2 * Real.pi * I) - gradientResetLogGrad u s‖ ≤
      gradientResetAppJumpConstant * Real.sqrt ε * Real.exp (-(s / 4)) := by
  have hstep : (2 : ℂ) * Real.pi * I = logarithmicGraphStep := rfl
  rw [hstep] at ball₂ sep ⊢
  -- the two centred Cartesian branches over the horizontal disk `D(0, e^s/2)`
  have hn₁ : ‖exp (s : ℂ)‖ = Real.exp s := by rw [Complex.norm_exp, ofReal_re]
  have hn₂ : ‖exp ((s : ℂ) + logarithmicGraphStep)‖ = Real.exp s := by
    rw [logarithmicGraph_horizontal_period, hn₁]
  have hr : 0 < Real.exp s / 2 := by positivity
  have mem₁ : ∀ w ∈ ball (0:ℂ) (Real.exp s / 2), w ∈ ball (0:ℂ) (‖exp (s : ℂ)‖ / 2) :=
    fun w hw => by rw [hn₁]; exact hw
  have mem₂ : ∀ w ∈ ball (0:ℂ) (Real.exp s / 2),
      w ∈ ball (0:ℂ) (‖exp ((s : ℂ) + logarithmicGraphStep)‖ / 2) :=
    fun w hw => by rw [hn₂]; exact hw
  have data₁ := logarithmic_minimal_graph_cartesian_branch (a := (s : ℂ))
    (fun z hz => smooth z (ball₁ hz)) (fun z hz => minimal z (ball₁ hz))
  have data₂ := logarithmic_minimal_graph_cartesian_branch (a := (s : ℂ) + logarithmicGraphStep)
    (fun z hz => smooth z (ball₂ hz)) (fun z hz => minimal z (ball₂ hz))
  have in₁ : ∀ w ∈ ball (0:ℂ) (Real.exp s / 2),
      logarithmicGraphBranch (s : ℂ) w ∈ ball (s : ℂ) 1 :=
    fun w hw => (logarithmicGraphBranch_control (mem₁ w hw)).1
  have in₂ : ∀ w ∈ ball (0:ℂ) (Real.exp s / 2),
      logarithmicGraphBranch ((s : ℂ) + logarithmicGraphStep) w ∈
        ball ((s : ℂ) + logarithmicGraphStep) 1 :=
    fun w hw => (logarithmicGraphBranch_control (mem₂ w hw)).1
  have grad₁ : ∀ w ∈ ball (0:ℂ) (Real.exp s / 2),
      fderiv ℝ (u ∘ logarithmicGraphBranch (s : ℂ)) w 1 ^ 2 +
        fderiv ℝ (u ∘ logarithmicGraphBranch (s : ℂ)) w I ^ 2 ≤ 1 / 4 := by
    intro w hw
    have hζ := ball₁ (in₁ w hw)
    rw [← gradient_reset_app_cartGrad_norm_sq, gradient_reset_app_branch_cartGrad (mem₁ w hw)
      ((smooth _ hζ).differentiableAt (by simp))]
    have h1 := slope _ hζ
    have h0 := norm_nonneg (gradientResetLogGrad u (logarithmicGraphBranch (s : ℂ) w))
    nlinarith
  have grad₂ : ∀ w ∈ ball (0:ℂ) (Real.exp s / 2),
      fderiv ℝ (u ∘ logarithmicGraphBranch ((s : ℂ) + logarithmicGraphStep)) w 1 ^ 2 +
        fderiv ℝ (u ∘ logarithmicGraphBranch ((s : ℂ) + logarithmicGraphStep)) w I ^ 2 ≤
          1 / 4 := by
    intro w hw
    have hζ := ball₂ (in₂ w hw)
    rw [← gradient_reset_app_cartGrad_norm_sq, gradient_reset_app_branch_cartGrad (mem₂ w hw)
      ((smooth _ hζ).differentiableAt (by simp))]
    have h1 := slope _ hζ
    have h0 := norm_nonneg
      (gradientResetLogGrad u (logarithmicGraphBranch ((s : ℂ) + logarithmicGraphStep) w))
    nlinarith
  have ord : (∀ w ∈ ball (0:ℂ) (Real.exp s / 2), (u ∘ logarithmicGraphBranch (s : ℂ)) w <
        (u ∘ logarithmicGraphBranch ((s : ℂ) + logarithmicGraphStep)) w) ∨
      (∀ w ∈ ball (0:ℂ) (Real.exp s / 2),
        (u ∘ logarithmicGraphBranch ((s : ℂ) + logarithmicGraphStep)) w <
          (u ∘ logarithmicGraphBranch (s : ℂ)) w) := by
    rcases ordered with h | h
    · left
      intro w hw
      simp only [Function.comp_apply, sublinear_sep_branch_step]
      exact h _ (in₁ w hw)
    · right
      intro w hw
      simp only [Function.comp_apply, sublinear_sep_branch_step]
      exact h _ (in₁ w hw)
  have close : |(u ∘ logarithmicGraphBranch ((s : ℂ) + logarithmicGraphStep)) 0 -
      (u ∘ logarithmicGraphBranch (s : ℂ)) 0| ≤ 4 * Real.pi * ε * Real.exp (s / 2) := by
    simp only [Function.comp_apply, logarithmicGraphBranch_center]
    exact sep
  have g₁ : gradientResetLogGrad u (s : ℂ) =
      gradientResetCartGrad (u ∘ logarithmicGraphBranch (s : ℂ)) 0 := by
    have h := gradient_reset_app_branch_cartGrad (u := u) (mem₁ 0 (mem_ball_self hr))
      (by rw [logarithmicGraphBranch_center]
          exact (smooth _ (ball₁ (mem_ball_self one_pos))).differentiableAt (by simp))
    rw [logarithmicGraphBranch_center] at h
    exact h.symm
  have g₂ : gradientResetLogGrad u ((s : ℂ) + logarithmicGraphStep) =
      gradientResetCartGrad (u ∘ logarithmicGraphBranch ((s : ℂ) + logarithmicGraphStep)) 0 := by
    have h := gradient_reset_app_branch_cartGrad (u := u) (mem₂ 0 (mem_ball_self hr))
      (by rw [logarithmicGraphBranch_center]
          exact (smooth _ (ball₂ (mem_ball_self one_pos))).differentiableAt (by simp))
    rw [logarithmicGraphBranch_center] at h
    exact h.symm
  rw [g₁, g₂]
  -- the planar estimate with `t = √ε e^{3s/4}`
  obtain ⟨σ, hσdef⟩ : ∃ σ, σ = Real.sqrt ε := ⟨_, rfl⟩
  obtain ⟨E, hEdef⟩ : ∃ E, E = Real.exp (s / 4) := ⟨_, rfl⟩
  have hσ : 0 < σ := by rw [hσdef]; exact Real.sqrt_pos.mpr hε
  have hσ1 : σ ≤ 1 / 32 := by
    rw [hσdef]
    calc Real.sqrt ε ≤ Real.sqrt ((1 / 32) ^ 2) := Real.sqrt_le_sqrt (by norm_num; linarith)
      _ = 1 / 32 := Real.sqrt_sq (by norm_num)
  have hE : 0 < E := by rw [hEdef]; exact Real.exp_pos _
  have hE1 : 1 ≤ E := by rw [hEdef]; exact Real.one_le_exp (by linarith)
  have hεσ : ε = σ ^ 2 := by rw [hσdef, Real.sq_sqrt hε.le]
  have hexp1 : Real.exp s = E ^ 4 := by
    rw [hEdef, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hexp2 : Real.exp (s / 2) = E ^ 2 := by
    rw [hEdef, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hexp3 : Real.exp (-(s / 4)) = E⁻¹ := by rw [hEdef, Real.exp_neg]
  have ht : 0 < σ * E ^ 3 := by positivity
  have htr : σ * E ^ 3 ≤ Real.exp s / 2 / 16 := by
    rw [hexp1]
    have h3 : E ^ 3 ≤ E ^ 4 := pow_le_pow_right₀ hE1 (by norm_num)
    have h4 : σ * E ^ 3 ≤ 1 / 32 * E ^ 3 := mul_le_mul_of_nonneg_right hσ1 (by positivity)
    linarith
  have main := gradient_reset_app_planar_jump hr (fun w hw => (data₁ w (mem₁ w hw)).1)
    (fun w hw => (data₂ w (mem₂ w hw)).1) (fun w hw => (data₁ w (mem₁ w hw)).2.1)
    (fun w hw => (data₂ w (mem₂ w hw)).2.1) grad₁ grad₂ ord close ht htr
  refine main.trans (le_of_eq ?_)
  have hσ0 : σ ≠ 0 := hσ.ne'
  have hE0 : E ≠ 0 := hE.ne'
  rw [hexp2, hexp1, hexp3, ← hσdef, hεσ]
  unfold gradientResetAppJumpConstant
  field_simp
  ring

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.gradientResetAppJumpConstant_pos
#print axioms TwoAxisHelicoid.gradient_reset_app_dual_norm_le
#print axioms TwoAxisHelicoid.gradient_reset_app_branch_cartGrad
#print axioms TwoAxisHelicoid.gradient_reset_app_planar_jump
#print axioms TwoAxisHelicoid.gradient_reset_app_jump_bound
