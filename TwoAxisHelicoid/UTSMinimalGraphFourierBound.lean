import TwoAxisHelicoid.UTSMinimalGraphFourier

/-!
# Lemma M: the mean-square bound on circles (UTS)

Study: `audit/independent-annals-20261127/cm7-replacement-uts.md`, §3.4.

`uts_mg_fourier_mean_bound`: let `G` be `C¹` near `[t₁-1, t₂+1] × [θa, θa+2π]` with
* `|G| ≤ m` on `[t₁, t₂] × [θa, θa+2π]`;
* source `|∂_t G + i ∂_θ G| ≤ M_A e^{-a(t-t₁)} + M_B e^{-b(t₂-t)}`;
* jump `|G(t + i(θa+2π)) - G(t + iθa)| ≤ 2π d₀ e^{-a(t-t₁)}`;
* the zero mode vanishing at a minimum point `t_m` of the weight `Φ`.

Then for `t ∈ [t₁+1, t₂-1]`:
`(1/2π) ∫ |G(t+iθ)|² dθ ≤ (2m + 3(d₀ + M_A + M_B)/κ)² Φ(t)²`, `κ = min a b`, `a, b ≤ 1/2`.

Each mode `c_n` solves `c_n' = n c_n + r_n` (`uts_mg_coeff_ode`) with
`|r_n| ≤ (M_A + d₀) e^{-a(t-t₁)} + M_B e^{-b(t₂-t)}`; the nonzero modes are bounded by
`(m + 2A + 2B) Φ / |n|` and the zero mode by `(A/a + B/b) Φ` (`UTSMinimalGraphModes`);
Parseval (`uts_mg_parseval`) and `∑ 1/n² ≤ 4` finish the proof.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Filter MeasureTheory Metric Complex intervalIntegral
open scoped Topology

/-- The forcing of the mode ODE. -/
def utsMgForcing (G : ℂ → ℂ) (θa : ℝ) (n : ℤ) (τ : ℝ) : ℂ :=
  utsMgCoeff (fun z => fderiv ℝ G z 1 + I * fderiv ℝ G z I) θa τ n -
    I * fourier (-n) (θa : AddCircle (θa + 2 * Real.pi - θa)) *
      (G (τ + (θa + 2 * Real.pi) * I) - G (τ + θa * I)) / (2 * Real.pi)

theorem uts_mg_forcing_bound {G : ℂ → ℂ} {t₁ t₂ θa a b d₀ MA MB : ℝ} (n : ℤ)
    (source : ∀ t ∈ Icc t₁ t₂, ∀ θ ∈ Icc θa (θa + 2 * Real.pi),
      ‖fderiv ℝ G (t + θ * I) 1 + I * fderiv ℝ G (t + θ * I) I‖ ≤
        MA * Real.exp (-a * (t - t₁)) + MB * Real.exp (-b * (t₂ - t)))
    (jump : ∀ t ∈ Icc t₁ t₂, ‖G (t + (θa + 2 * Real.pi) * I) - G (t + θa * I)‖ ≤
      2 * Real.pi * d₀ * Real.exp (-a * (t - t₁)))
    {τ : ℝ} (hτ : τ ∈ Icc t₁ t₂) :
    ‖utsMgForcing G θa n τ‖ ≤
      (MA + d₀) * Real.exp (-a * (τ - t₁)) + MB * Real.exp (-b * (t₂ - τ)) := by
  have hpi := Real.pi_pos
  have h1 := uts_mg_coeff_norm_le (f := fun θ : ℝ =>
    fderiv ℝ G (τ + θ * I) 1 + I * fderiv ℝ G (τ + θ * I) I) (fun θ hθ => source τ hτ θ hθ) n
  have h2 : ‖I * fourier (-n) (θa : AddCircle (θa + 2 * Real.pi - θa)) *
      (G (τ + (θa + 2 * Real.pi) * I) - G (τ + θa * I)) / (2 * Real.pi)‖ ≤
        d₀ * Real.exp (-a * (τ - t₁)) := by
    rw [norm_div, norm_mul, norm_mul, Complex.norm_I, uts_mg_fourier_norm, one_mul, one_mul]
    have e : ‖(2 * (Real.pi : ℂ))‖ = 2 * Real.pi := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpi]
      norm_num
    rw [e, div_le_iff₀ (by positivity)]
    have := jump τ hτ
    linarith
  unfold utsMgForcing
  calc _ ≤ ‖utsMgCoeff (fun z => fderiv ℝ G z 1 + I * fderiv ℝ G z I) θa τ n‖ +
        ‖I * fourier (-n) (θa : AddCircle (θa + 2 * Real.pi - θa)) *
          (G (τ + (θa + 2 * Real.pi) * I) - G (τ + θa * I)) / (2 * Real.pi)‖ := norm_sub_le _ _
    _ ≤ (MA * Real.exp (-a * (τ - t₁)) + MB * Real.exp (-b * (t₂ - τ))) +
          d₀ * Real.exp (-a * (τ - t₁)) := add_le_add h1 h2
    _ = _ := by ring

/-- All modes at an interior time, in harmonic form. -/
theorem uts_mg_modes_interior {G : ℂ → ℂ} {t₁ t₂ θa a b m d₀ MA MB tm : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1 / 2) (hb : 0 < b) (hb' : b ≤ 1 / 2)
    (hm : 0 ≤ m) (hd : 0 ≤ d₀) (hMA : 0 ≤ MA) (hMB : 0 ≤ MB)
    (smooth : ∀ t ∈ Icc (t₁ - 1) (t₂ + 1), ∀ θ ∈ Icc θa (θa + 2 * Real.pi),
      ContDiffAt ℝ 1 G (t + θ * I))
    (bounded : ∀ t ∈ Icc t₁ t₂, ∀ θ ∈ Icc θa (θa + 2 * Real.pi), ‖G (t + θ * I)‖ ≤ m)
    (source : ∀ t ∈ Icc t₁ t₂, ∀ θ ∈ Icc θa (θa + 2 * Real.pi),
      ‖fderiv ℝ G (t + θ * I) 1 + I * fderiv ℝ G (t + θ * I) I‖ ≤
        MA * Real.exp (-a * (t - t₁)) + MB * Real.exp (-b * (t₂ - t)))
    (jump : ∀ t ∈ Icc t₁ t₂, ‖G (t + (θa + 2 * Real.pi) * I) - G (t + θa * I)‖ ≤
      2 * Real.pi * d₀ * Real.exp (-a * (t - t₁)))
    (htm : tm ∈ Icc t₁ t₂)
    (minimum : ∀ t ∈ Icc t₁ t₂, utsMgWeight a b t₁ t₂ tm ≤ utsMgWeight a b t₁ t₂ t)
    (vanish : utsMgCoeff G θa tm 0 = 0) {t : ℝ} (ht : t ∈ Icc (t₁ + 1) (t₂ - 1)) :
    ‖utsMgCoeff G θa t 0‖ ≤ ((MA + d₀) / a + MB / b) * utsMgWeight a b t₁ t₂ t ∧
      ∀ n : ℤ, n ≠ 0 → ‖utsMgCoeff G θa t n‖ ≤
        (m + 2 * (MA + d₀) + 2 * MB) * utsMgWeight a b t₁ t₂ t / |(n : ℝ)| := by
  have hA : 0 ≤ MA + d₀ := by positivity
  have ht' : t ∈ Icc t₁ t₂ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h12 : t₁ ≤ t₂ := ht'.1.trans ht'.2
  have ode : ∀ n : ℤ, ∀ τ ∈ Icc t₁ t₂, HasDerivAt (fun s => utsMgCoeff G θa s n)
      ((n : ℝ) • utsMgCoeff G θa τ n + utsMgForcing G θa n τ) τ := by
    intro n τ hτ
    exact uts_mg_coeff_ode n (fun s hs θ hθ =>
      smooth s ⟨by linarith [hs.1, hτ.1], by linarith [hs.2, hτ.2]⟩ θ hθ)
  have forcing : ∀ n : ℤ, ∀ τ ∈ Icc t₁ t₂, ‖utsMgForcing G θa n τ‖ ≤
      (MA + d₀) * Real.exp (-a * (τ - t₁)) + MB * Real.exp (-b * (t₂ - τ)) :=
    fun n τ hτ => uts_mg_forcing_bound n source jump hτ
  have endpt : ∀ n : ℤ, ∀ τ ∈ Icc t₁ t₂, ‖utsMgCoeff G θa τ n‖ ≤ m :=
    fun n τ hτ => uts_mg_coeff_norm_le (fun θ hθ => bounded τ hτ θ hθ) n
  refine ⟨?_, ?_⟩
  · have z := uts_mg_mode_zero (c := fun s => utsMgCoeff G θa s 0) (r := utsMgForcing G θa 0)
      ha hb hA hMB
      (fun τ hτ => by
        have h := ode 0 τ hτ
        rw [Int.cast_zero, zero_smul, zero_add] at h
        exact h)
      (forcing 0) htm minimum vanish t ht'
    exact z
  · intro n hn
    rcases lt_or_gt_of_ne hn with hneg | hpos
    · have hn1 : (1 : ℝ) ≤ -(n : ℝ) := by
        have : n ≤ -1 := by omega
        have : (n : ℝ) ≤ -1 := by exact_mod_cast this
        linarith
      have habs : |(n : ℝ)| = -(n : ℝ) := abs_of_neg (by exact_mod_cast hneg)
      rw [habs]
      have h := uts_mg_mode_neg (c := fun s => utsMgCoeff G θa s n) (r := utsMgForcing G θa n)
        (μ := -(n : ℝ)) ha.le hb.le (by linarith) hA hMB
        (fun τ hτ => by
          have h := ode n τ hτ
          rwa [neg_neg])
        (forcing n) (endpt n t₁ ⟨le_rfl, h12⟩) t ht'
      exact h.trans (uts_mg_mode_neg_harmonic ha' hb.le hA hMB hm hn1 ht.1)
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpos
      have habs : |(n : ℝ)| = (n : ℝ) := abs_of_pos (by exact_mod_cast hpos)
      rw [habs]
      have h := uts_mg_mode_pos (c := fun s => utsMgCoeff G θa s n) (r := utsMgForcing G θa n)
        (lam := (n : ℝ)) ha.le hb.le (by linarith) hA hMB (ode n) (forcing n)
        (endpt n t₂ ⟨h12, le_rfl⟩) t ht'
      exact h.trans (uts_mg_mode_pos_harmonic ha.le hb' hA hMB hm hn1 ht.2)

/-- **Lemma M.** -/
theorem uts_mg_fourier_mean_bound {G : ℂ → ℂ} {t₁ t₂ θa a b m d₀ MA MB tm : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1 / 2) (hb : 0 < b) (hb' : b ≤ 1 / 2)
    (hm : 0 ≤ m) (hd : 0 ≤ d₀) (hMA : 0 ≤ MA) (hMB : 0 ≤ MB)
    (smooth : ∀ t ∈ Icc (t₁ - 1) (t₂ + 1), ∀ θ ∈ Icc θa (θa + 2 * Real.pi),
      ContDiffAt ℝ 1 G (t + θ * I))
    (bounded : ∀ t ∈ Icc t₁ t₂, ∀ θ ∈ Icc θa (θa + 2 * Real.pi), ‖G (t + θ * I)‖ ≤ m)
    (source : ∀ t ∈ Icc t₁ t₂, ∀ θ ∈ Icc θa (θa + 2 * Real.pi),
      ‖fderiv ℝ G (t + θ * I) 1 + I * fderiv ℝ G (t + θ * I) I‖ ≤
        MA * Real.exp (-a * (t - t₁)) + MB * Real.exp (-b * (t₂ - t)))
    (jump : ∀ t ∈ Icc t₁ t₂, ‖G (t + (θa + 2 * Real.pi) * I) - G (t + θa * I)‖ ≤
      2 * Real.pi * d₀ * Real.exp (-a * (t - t₁)))
    (htm : tm ∈ Icc t₁ t₂)
    (minimum : ∀ t ∈ Icc t₁ t₂, utsMgWeight a b t₁ t₂ tm ≤ utsMgWeight a b t₁ t₂ t)
    (vanish : utsMgCoeff G θa tm 0 = 0) :
    ∀ t ∈ Icc (t₁ + 1) (t₂ - 1),
      (2 * Real.pi)⁻¹ * ∫ θ in θa..(θa + 2 * Real.pi), ‖G (t + θ * I)‖ ^ 2 ≤
        (2 * m + 3 * (d₀ + MA + MB) / min a b) ^ 2 * utsMgWeight a b t₁ t₂ t ^ 2 := by
  intro t ht
  obtain ⟨zero, modes⟩ := uts_mg_modes_interior ha ha' hb hb' hm hd hMA hMB smooth bounded
    source jump htm minimum vanish ht
  have ht' : t ∈ Icc t₁ t₂ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have sm : ∀ θ ∈ Icc θa (θa + 2 * Real.pi), ContDiffAt ℝ 1 G (t + θ * I) :=
    fun θ hθ => smooth t ⟨by linarith [ht'.1], by linarith [ht'.2]⟩ θ hθ
  have pars := uts_mg_parseval (uts_mg_slice_continuousOn sm)
  have sum := uts_mg_sum_le_of_modes (C := fun n => utsMgCoeff G θa t n) pars zero modes
  set Φ := utsMgWeight a b t₁ t₂ t with hΦ
  have hΦ0 : 0 < Φ := uts_mg_weight_pos _ _ _ _ _
  set κ := min a b with hκ
  have hκ0 : 0 < κ := lt_min ha hb
  have hκa : κ ≤ a := min_le_left _ _
  have hκb : κ ≤ b := min_le_right _ _
  have hκ2 : κ ≤ 1 / 2 := hκa.trans ha'
  set A := MA + d₀ with hAdef
  have hA : 0 ≤ A := by positivity
  have e1 : A / a ≤ A / κ := div_le_div_of_nonneg_left hA hκ0 hκa
  have e2 : MB / b ≤ MB / κ := div_le_div_of_nonneg_left hMB hκ0 hκb
  have e3 : 4 * (A + MB) ≤ 2 * (A + MB) / κ := by
    rw [le_div_iff₀ hκ0]
    nlinarith
  have X0 : 0 ≤ (A / a + MB / b) * Φ := by positivity
  have Y0 : 0 ≤ (m + 2 * A + 2 * MB) * Φ := by positivity
  have sumle : ((A / a + MB / b) * Φ) ^ 2 + 4 * ((m + 2 * A + 2 * MB) * Φ) ^ 2 ≤
      ((A / a + MB / b) * Φ + 2 * ((m + 2 * A + 2 * MB) * Φ)) ^ 2 := by
    nlinarith [mul_nonneg X0 Y0]
  have lin : (A / a + MB / b) * Φ + 2 * ((m + 2 * A + 2 * MB) * Φ) ≤
      (2 * m + 3 * (d₀ + MA + MB) / κ) * Φ := by
    have h3 : 3 * (d₀ + MA + MB) / κ = (A + MB) / κ + 2 * (A + MB) / κ := by
      rw [hAdef]; ring
    rw [h3]
    have k : (A / a + MB / b) + 2 * (m + 2 * A + 2 * MB) ≤
        2 * m + ((A + MB) / κ + 2 * (A + MB) / κ) := by
      have : (A + MB) / κ = A / κ + MB / κ := add_div _ _ _
      linarith
    nlinarith
  have lin0 : 0 ≤ (A / a + MB / b) * Φ + 2 * ((m + 2 * A + 2 * MB) * Φ) := by positivity
  calc (2 * Real.pi)⁻¹ * ∫ θ in θa..(θa + 2 * Real.pi), ‖G (t + θ * I)‖ ^ 2
      ≤ ((A / a + MB / b) * Φ) ^ 2 + 4 * ((m + 2 * A + 2 * MB) * Φ) ^ 2 := sum
    _ ≤ ((A / a + MB / b) * Φ + 2 * ((m + 2 * A + 2 * MB) * Φ)) ^ 2 := sumle
    _ ≤ ((2 * m + 3 * (d₀ + MA + MB) / κ) * Φ) ^ 2 := pow_le_pow_left₀ lin0 lin 2
    _ = (2 * m + 3 * (d₀ + MA + MB) / κ) ^ 2 * Φ ^ 2 := by ring

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.uts_mg_forcing_bound
#print axioms TwoAxisHelicoid.uts_mg_modes_interior
#print axioms TwoAxisHelicoid.uts_mg_fourier_mean_bound
