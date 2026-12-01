import TwoAxisHelicoid.UTSMinimalGraphFourierBound
import TwoAxisHelicoid.UTSMinimalGraphAgmon
import TwoAxisHelicoid.UTSMinimalGraphLogSlope

/-!
# The slope on circles: Lemma M and Lemma A for a minimal graph (UTS, Steps 2–3)

Study: `audit/independent-annals-20261127/cm7-replacement-uts.md`, §3.6 Steps 2–3.

`G = conj v - V₀` is the almost-holomorphic slope (`v = utsMgSlope u`) minus its mean `V₀`
over one turn at a minimum point `t_m` of the weight. On the box
`utsMgBox t₁ t₂ θc = [t₁-1, t₂+1] × [θc-π-2, θc+π+2]` assume smoothness, minimality and slope
`≤ ε₀`; on the jump circle `θ = θc - π` the jump `≤ 2Λε₀ e^{-a(t-t₁)}`; and on the window
`[t₁, t₂] × [θc-π, θc+π]` the Hessian bound `H ≤ 𝔥 Φ`. Then (`uts_mg_circle_bound`)
there is `V` with `‖V‖ ≤ ε₀` and, on `[t₁+1, t₂-1] × [θc-π, θc+π]`,
`‖v - V‖² ≤ Φ² (β² + 4π β 𝔥)` with `β = 4ε₀ + 3(Λε₀/π + 2ε₀²𝔥)/κ`.

The source of `G` is `conj (D v 1 - i D v i)`, bounded by `ε₀² 𝔥 Φ` through Lemma S2
(`uts_mg_source_bound`); its `θ`-derivative is bounded by `H ≤ 𝔥 Φ` (Lemma S1).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Filter MeasureTheory Metric Complex intervalIntegral
open scoped Topology ContDiff

/-- The box `[t₁-1, t₂+1] × [θc-π-2, θc+π+2]` of the UTS theorem. -/
def utsMgBox (t₁ t₂ θc : ℝ) : Set ℂ :=
  {z | t₁ - 1 ≤ z.re ∧ z.re ≤ t₂ + 1 ∧ |z.im - θc| ≤ Real.pi + 2}

theorem uts_mg_rect_re (t θ : ℝ) : ((t : ℂ) + θ * I).re = t := by simp
theorem uts_mg_rect_im (t θ : ℝ) : ((t : ℂ) + θ * I).im = θ := by simp

/-- The unit disk around a window point lies in the box. -/
theorem uts_mg_ball_sub_box {t₁ t₂ θc : ℝ} {z : ℂ} (h1 : t₁ ≤ z.re) (h2 : z.re ≤ t₂)
    (h3 : |z.im - θc| ≤ Real.pi) : ball z 1 ⊆ utsMgBox t₁ t₂ θc := by
  intro w hw
  rw [mem_ball, dist_eq_norm] at hw
  have hre := abs_re_le_norm (w - z)
  have him := abs_im_le_norm (w - z)
  rw [sub_re] at hre
  rw [sub_im] at him
  have a1 := abs_lt.mp (lt_of_le_of_lt hre hw)
  have a2 := abs_lt.mp (lt_of_le_of_lt him hw)
  have a3 := abs_le.mp h3
  refine ⟨by linarith, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩

theorem uts_mg_rect_mem_box {t₁ t₂ θc t θ : ℝ} (ht : t ∈ Icc (t₁ - 1) (t₂ + 1))
    (hθ : θ ∈ Icc (θc - Real.pi) (θc - Real.pi + 2 * Real.pi)) :
    (t : ℂ) + θ * I ∈ utsMgBox t₁ t₂ θc := by
  refine ⟨by rw [uts_mg_rect_re]; exact ht.1, by rw [uts_mg_rect_re]; exact ht.2, ?_⟩
  rw [uts_mg_rect_im]
  have := Real.pi_pos
  exact abs_le.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩

theorem uts_mg_conj_hasFDerivAt {v : ℂ → ℂ} {z V : ℂ} (hv : DifferentiableAt ℝ v z) :
    HasFDerivAt (fun w => (starRingEnd ℂ) (v w) - V)
      (conjCLE.toContinuousLinearMap.comp (fderiv ℝ v z)) z :=
  (conjCLE.toContinuousLinearMap.hasFDerivAt.comp z hv.hasFDerivAt).sub_const V

theorem uts_mg_conj_fderiv {v : ℂ → ℂ} {z V : ℂ} (hv : DifferentiableAt ℝ v z) (k : ℂ) :
    fderiv ℝ (fun w => (starRingEnd ℂ) (v w) - V) z k = (starRingEnd ℂ) (fderiv ℝ v z k) := by
  rw [(uts_mg_conj_hasFDerivAt hv).fderiv]
  rfl

theorem uts_mg_conj_contDiffAt {v : ℂ → ℂ} {z V : ℂ} (hv : ContDiffAt ℝ 1 v z) :
    ContDiffAt ℝ 1 (fun w => (starRingEnd ℂ) (v w) - V) z :=
  (conjCLE.contDiff.contDiffAt.comp z hv).sub contDiffAt_const

/-- The zero coefficient of a constant. -/
theorem uts_mg_coeff_one_zero (θa : ℝ) :
    fourierCoeffOn (uts_mg_turn_lt θa) (fun _ : ℝ => (1 : ℂ)) 0 = 1 := by
  have hpi := Real.pi_pos
  rw [fourierCoeffOn_eq_integral]
  simp only [neg_zero, fourier_zero, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  rw [show θa + 2 * Real.pi - θa = 2 * Real.pi by ring, Complex.real_smul, Complex.real_smul]
  push_cast
  field_simp

/-- **The circle bound (Steps 2–3).** -/
theorem uts_mg_circle_bound {u : ℂ → ℝ} {t₁ t₂ θc ε₀ Λ a b 𝔥 tm : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1 / 2) (hb : 0 < b) (hb' : b ≤ 1 / 2) (hε : 0 < ε₀)
    (hΛ : 0 ≤ Λ) (h𝔥 : 0 ≤ 𝔥)
    (smooth : ∀ z ∈ utsMgBox t₁ t₂ θc, ContDiffAt ℝ ∞ u z)
    (minimal : ∀ z ∈ utsMgBox t₁ t₂ θc, coordinateMeanCurvature (logarithmicGraph u) z = 0)
    (slope : ∀ z ∈ utsMgBox t₁ t₂ θc, ‖utsMgSlope u z‖ ≤ ε₀)
    (jump : ∀ t ∈ Icc t₁ t₂,
      ‖utsMgSlope u ((t : ℂ) + (θc - Real.pi : ℝ) * I + logarithmicGraphStep) -
          utsMgSlope u ((t : ℂ) + (θc - Real.pi : ℝ) * I)‖ ≤
        2 * Λ * ε₀ * Real.exp (-a * (t - t₁)))
    (hess : ∀ t ∈ Icc t₁ t₂, ∀ θ ∈ Icc (θc - Real.pi) (θc - Real.pi + 2 * Real.pi),
      utsMgHess u ((t : ℂ) + θ * I) ≤ 𝔥 * utsMgWeight a b t₁ t₂ t)
    (htm : tm ∈ Icc t₁ t₂)
    (minimum : ∀ t ∈ Icc t₁ t₂, utsMgWeight a b t₁ t₂ tm ≤ utsMgWeight a b t₁ t₂ t) :
    ∃ V : ℂ, ‖V‖ ≤ ε₀ ∧ ∀ t ∈ Icc (t₁ + 1) (t₂ - 1),
      ∀ θ ∈ Icc (θc - Real.pi) (θc - Real.pi + 2 * Real.pi),
        ‖utsMgSlope u ((t : ℂ) + θ * I) - V‖ ^ 2 ≤ utsMgWeight a b t₁ t₂ t ^ 2 *
          ((4 * ε₀ + 3 * (Λ * ε₀ / Real.pi + 2 * (ε₀ ^ 2 * 𝔥)) / min a b) ^ 2 +
            4 * Real.pi * (4 * ε₀ + 3 * (Λ * ε₀ / Real.pi + 2 * (ε₀ ^ 2 * 𝔥)) / min a b) * 𝔥) := by
  have hpi := Real.pi_pos
  obtain ⟨θa, hθa⟩ : ∃ θa : ℝ, θa = θc - Real.pi := ⟨_, rfl⟩
  rw [← hθa] at jump hess ⊢
  have inBox (t θ : ℝ) (ht : t ∈ Icc (t₁ - 1) (t₂ + 1)) (hθ : θ ∈ Icc θa (θa + 2 * Real.pi)) :
      (t : ℂ) + θ * I ∈ utsMgBox t₁ t₂ θc := by
    rw [hθa] at hθ; exact uts_mg_rect_mem_box ht hθ
  have v1 (z : ℂ) (hz : z ∈ utsMgBox t₁ t₂ θc) : ContDiffAt ℝ 1 (utsMgSlope u) z :=
    uts_mg_slope_contDiffAt ((smooth z hz).of_le (by simp))
  have sliceIn (t θ : ℝ) (ht : t ∈ Icc t₁ t₂) (hθ : θ ∈ Icc θa (θa + 2 * Real.pi)) :
      t₁ ≤ ((t : ℂ) + θ * I).re ∧ ((t : ℂ) + θ * I).re ≤ t₂ ∧
        |((t : ℂ) + θ * I).im - θc| ≤ Real.pi := by
    rw [uts_mg_rect_re, uts_mg_rect_im]
    rw [hθa] at hθ
    exact ⟨ht.1, ht.2, abs_le.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩⟩
  have Fb (t θ : ℝ) (ht : t ∈ Icc t₁ t₂) (hθ : θ ∈ Icc θa (θa + 2 * Real.pi)) :
      ‖(starRingEnd ℂ) (utsMgSlope u ((t : ℂ) + θ * I))‖ ≤ ε₀ := by
    rw [Complex.norm_conj]
    exact slope _ (inBox t θ ⟨by linarith [ht.1], by linarith [ht.2]⟩ hθ)
  obtain ⟨V₀, hV₀⟩ : ∃ V₀ : ℂ,
      V₀ = utsMgCoeff (fun z => (starRingEnd ℂ) (utsMgSlope u z)) θa tm 0 := ⟨_, rfl⟩
  have V₀b : ‖V₀‖ ≤ ε₀ := by
    rw [hV₀]; exact uts_mg_coeff_norm_le (fun θ hθ => Fb tm θ htm hθ) 0
  refine ⟨(starRingEnd ℂ) V₀, by rw [Complex.norm_conj]; exact V₀b, ?_⟩
  obtain ⟨G, hG⟩ : ∃ G : ℂ → ℂ, G = fun z => (starRingEnd ℂ) (utsMgSlope u z) - V₀ :=
    ⟨_, rfl⟩
  -- the hypotheses of Lemma M for `G`
  have smoothG : ∀ t ∈ Icc (t₁ - 1) (t₂ + 1), ∀ θ ∈ Icc θa (θa + 2 * Real.pi),
      ContDiffAt ℝ 1 G ((t : ℂ) + θ * I) := by
    intro t ht θ hθ
    rw [hG]
    exact uts_mg_conj_contDiffAt (v1 _ (inBox t θ ht hθ))
  have boundedG : ∀ t ∈ Icc t₁ t₂, ∀ θ ∈ Icc θa (θa + 2 * Real.pi),
      ‖G ((t : ℂ) + θ * I)‖ ≤ 2 * ε₀ := by
    intro t ht θ hθ
    simp only [hG]
    calc ‖(starRingEnd ℂ) (utsMgSlope u ((t : ℂ) + θ * I)) - V₀‖
        ≤ ‖(starRingEnd ℂ) (utsMgSlope u ((t : ℂ) + θ * I))‖ + ‖V₀‖ := norm_sub_le _ _
      _ ≤ ε₀ + ε₀ := add_le_add (Fb t θ ht hθ) V₀b
      _ = 2 * ε₀ := by ring
  have sourceG : ∀ t ∈ Icc t₁ t₂, ∀ θ ∈ Icc θa (θa + 2 * Real.pi),
      ‖fderiv ℝ G ((t : ℂ) + θ * I) 1 + I * fderiv ℝ G ((t : ℂ) + θ * I) I‖ ≤
        (ε₀ ^ 2 * 𝔥) * Real.exp (-a * (t - t₁)) + (ε₀ ^ 2 * 𝔥) * Real.exp (-b * (t₂ - t)) := by
    intro t ht θ hθ
    obtain ⟨r1, r2, r3⟩ := sliceIn t θ ht hθ
    have sub := uts_mg_ball_sub_box r1 r2 r3
    have hz : (t : ℂ) + θ * I ∈ utsMgBox t₁ t₂ θc := sub (mem_ball_self one_pos)
    have dv := (v1 _ hz).differentiableAt one_ne_zero
    rw [hG, uts_mg_conj_fderiv dv, uts_mg_conj_fderiv dv]
    have e : (starRingEnd ℂ) (fderiv ℝ (utsMgSlope u) ((t : ℂ) + θ * I) 1) +
        I * (starRingEnd ℂ) (fderiv ℝ (utsMgSlope u) ((t : ℂ) + θ * I) I) =
        (starRingEnd ℂ) (fderiv ℝ (utsMgSlope u) ((t : ℂ) + θ * I) 1 -
          I * fderiv ℝ (utsMgSlope u) ((t : ℂ) + θ * I) I) := by
      simp only [map_sub, map_mul, Complex.conj_I]
      ring
    rw [e, Complex.norm_conj]
    have s2 := uts_mg_source_bound (fun w hw => smooth w (sub hw)) (fun w hw => minimal w (sub hw))
    have sl := slope _ hz
    have hH := hess t ht θ hθ
    have Hn : 0 ≤ utsMgHess u ((t : ℂ) + θ * I) := norm_nonneg _
    have sq : ‖utsMgSlope u ((t : ℂ) + θ * I)‖ ^ 2 ≤ ε₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) sl 2
    calc _ ≤ ‖utsMgSlope u ((t : ℂ) + θ * I)‖ ^ 2 * utsMgHess u ((t : ℂ) + θ * I) := s2
      _ ≤ ε₀ ^ 2 * (𝔥 * utsMgWeight a b t₁ t₂ t) := mul_le_mul sq hH Hn (sq_nonneg _)
      _ = _ := by unfold utsMgWeight; ring
  have jumpG : ∀ t ∈ Icc t₁ t₂, ‖G ((t : ℂ) + (θa + 2 * Real.pi) * I) - G ((t : ℂ) + θa * I)‖ ≤
      2 * Real.pi * (Λ * ε₀ / Real.pi) * Real.exp (-a * (t - t₁)) := by
    intro t ht
    have e1 : (t : ℂ) + ((θa : ℂ) + 2 * Real.pi) * I =
        (t : ℂ) + (θa : ℂ) * I + logarithmicGraphStep := by
      rw [logarithmicGraphStep]; ring
    simp only [hG]
    rw [e1, sub_sub_sub_cancel_right, ← map_sub, Complex.norm_conj]
    have e3 : 2 * Real.pi * (Λ * ε₀ / Real.pi) = 2 * Λ * ε₀ := by field_simp
    rw [e3]
    exact jump t ht
  have vanish : utsMgCoeff G θa tm 0 = 0 := by
    have sm0 : ∀ θ ∈ Icc θa (θa + 2 * Real.pi),
        ContDiffAt ℝ 1 (fun z => (starRingEnd ℂ) (utsMgSlope u z)) ((tm : ℂ) + θ * I) :=
      fun θ hθ => (conjCLE.contDiff.contDiffAt.comp _
        (v1 _ (inBox tm θ ⟨by linarith [htm.1], by linarith [htm.2]⟩ hθ)))
    have e := uts_mg_coeff_sub
      (f := fun θ : ℝ => (starRingEnd ℂ) (utsMgSlope u ((tm : ℂ) + θ * I)))
      (g := fun _ => (1 : ℂ)) (θa := θa) (uts_mg_slice_continuousOn sm0) continuousOn_const V₀ 0
    rw [uts_mg_coeff_one_zero] at e
    simp only [mul_one] at e
    have lhs : utsMgCoeff G θa tm 0 = fourierCoeffOn (uts_mg_turn_lt θa)
        (fun θ : ℝ => (starRingEnd ℂ) (utsMgSlope u ((tm : ℂ) + θ * I)) - V₀) 0 := by
      simp only [utsMgCoeff, hG]
    have rhs : V₀ = fourierCoeffOn (uts_mg_turn_lt θa)
        (fun θ : ℝ => (starRingEnd ℂ) (utsMgSlope u ((tm : ℂ) + θ * I))) 0 := by
      rw [hV₀]; rfl
    rw [lhs, e, ← rhs, sub_self]
  have M := uts_mg_fourier_mean_bound (G := G) (m := 2 * ε₀) (d₀ := Λ * ε₀ / Real.pi)
    (MA := ε₀ ^ 2 * 𝔥) (MB := ε₀ ^ 2 * 𝔥) ha ha' hb hb' (by positivity) (by positivity)
    (by positivity) (by positivity) smoothG boundedG sourceG jumpG htm minimum vanish
  -- Agmon on each circle
  intro t ht θ hθ
  have ht' : t ∈ Icc t₁ t₂ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hΦ0 : 0 < utsMgWeight a b t₁ t₂ t := uts_mg_weight_pos _ _ _ _ _
  obtain ⟨β, hβ⟩ : ∃ β : ℝ,
      β = 4 * ε₀ + 3 * (Λ * ε₀ / Real.pi + 2 * (ε₀ ^ 2 * 𝔥)) / min a b := ⟨_, rfl⟩
  rw [← hβ]
  have hβ0 : 0 < β := by
    have : 0 < min a b := lt_min ha hb
    rw [hβ]; positivity
  have mean := M t ht
  rw [show 2 * (2 * ε₀) + 3 * (Λ * ε₀ / Real.pi + ε₀ ^ 2 * 𝔥 + ε₀ ^ 2 * 𝔥) / min a b = β by
    rw [hβ]; ring] at mean
  have smt : ∀ θ ∈ Icc θa (θa + 2 * Real.pi), ContDiffAt ℝ 1 G ((t : ℂ) + θ * I) :=
    fun θ hθ => smoothG t ⟨by linarith [ht'.1], by linarith [ht'.2]⟩ θ hθ
  have lip : ∀ x ∈ Icc θa (θa + 2 * Real.pi),
      ‖fderiv ℝ G ((t : ℂ) + x * I) I‖ ≤ 𝔥 * utsMgWeight a b t₁ t₂ t := by
    intro x hx
    obtain ⟨r1, r2, r3⟩ := sliceIn t x ht' hx
    have hz := uts_mg_ball_sub_box r1 r2 r3 (mem_ball_self one_pos)
    have dv := (v1 _ hz).differentiableAt one_ne_zero
    rw [hG, uts_mg_conj_fderiv dv, Complex.norm_conj]
    calc ‖fderiv ℝ (utsMgSlope u) ((t : ℂ) + x * I) I‖
        ≤ ‖fderiv ℝ (utsMgSlope u) ((t : ℂ) + x * I)‖ * ‖I‖ := (fderiv ℝ _ _).le_opNorm I
      _ = utsMgHess u ((t : ℂ) + x * I) := by rw [Complex.norm_I, mul_one]; rfl
      _ ≤ 𝔥 * utsMgWeight a b t₁ t₂ t := hess t ht' x hx
  have agmon := uts_mg_agmon (f := fun θ : ℝ => G ((t : ℂ) + θ * I))
    (f' := fun θ : ℝ => fderiv ℝ G ((t : ℂ) + θ * I) I) (α := θa)
    (B := β * utsMgWeight a b t₁ t₂ t) (L := 𝔥 * utsMgWeight a b t₁ t₂ t)
    (by positivity)
    (fun θ hθ => uts_mg_vertical_hasDerivAt ((smt θ hθ).differentiableAt one_ne_zero))
    (uts_mg_slice_fderiv_continuousOn I smt)
    (by rw [mul_pow]; exact mean) lip θ hθ
  have e : ‖utsMgSlope u ((t : ℂ) + θ * I) - (starRingEnd ℂ) V₀‖ = ‖G ((t : ℂ) + θ * I)‖ := by
    simp only [hG]
    rw [← Complex.norm_conj (utsMgSlope u ((t : ℂ) + θ * I) - (starRingEnd ℂ) V₀), map_sub,
      Complex.conj_conj]
  rw [e]
  calc ‖G ((t : ℂ) + θ * I)‖ ^ 2 ≤ (β * utsMgWeight a b t₁ t₂ t) ^ 2 +
        4 * Real.pi * (β * utsMgWeight a b t₁ t₂ t) * (𝔥 * utsMgWeight a b t₁ t₂ t) := agmon
    _ = utsMgWeight a b t₁ t₂ t ^ 2 * (β ^ 2 + 4 * Real.pi * β * 𝔥) := by ring

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.uts_mg_ball_sub_box
#print axioms TwoAxisHelicoid.uts_mg_coeff_one_zero
#print axioms TwoAxisHelicoid.uts_mg_circle_bound
