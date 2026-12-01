import TwoAxisHelicoid.GradientResetWinding

/-!
# Gradient reset: Theorem GR (replacement for [CM9] Thm 3.36)

Study: `audit/independent-annals-20261127/gradient-reset-study.md`, §2.2 and §3.3 Steps 1–2
(task key `grlean`).

* `GradientResetCore.restrict`: the abstract hypotheses restrict from `Q_L` to `Q_ℓ`, `ℓ ≤ L`.
* `GradientResetCore.oscillation`: the continuity (bootstrap) argument of Step 2. Instead of the
  study's open-closed argument on `ℓ`, it takes the point `ζ₁` of minimal `Re` in the compact set
  `{|g - g*| ≥ 1/50}`; the main estimate on every `Q_ℓ`, `ℓ < Re ζ₁`, and continuity of `g` at
  `ζ₁` give `|g(ζ₁) - g*| ≤ 39α < 1/50`, a contradiction. So `|g - g*| ≤ 39 α` on `Q_L`.
* `gradient_reset_slit_annulus` (**Theorem GR**): let `logarithmicGraph u` be smooth with
  vanishing mean curvature on a set containing the unit log-disk around every point of `Q_L`,
  and let `v = gradientResetLogGrad u` (the Cartesian gradient `∇u`, `gradient_reset_logGrad_branch`)
  satisfy `|v| ≤ 1`, `|∂_θ v| ≤ α` on `Q_L` and `∫₀^L |v(s+2πi) - v(s)| ds ≤ α`, with
  `0 < α ≤ 1/4000`. Then `|v(ζ) - v(ζ')| ≤ 270 α` on `Q_L`, uniformly in `L`.
  In CM notation: `|∇u| ≤ 1`, `ρ|∂_θ∇u|`-type angular bound `≤ α` and
  `∫₁^R |∇u(ρ,2π) - ∇u(ρ,0)| dρ/ρ ≤ α` give `|∇u(p) - ∇u(q)| ≤ 270 α` on `S^{0,2π}_{1,R}`.
  No embeddedness, stability or sign of the separation is assumed.

Hypothesis on the domain: the study allows any open `U ⊇ Q_L`; here `U` must contain the unit
log-disk around each point of `Q_L` (the size of the repo's Cartesian branch,
`logarithmic_minimal_graph_cartesian_branch`). Every consumer (CM IV l. 504–512, CM I
Lemma II.4.1 with its collar `N`) has this.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Metric MeasureTheory intervalIntegral
open scoped ComplexConjugate Topology ContDiff

namespace GradientResetCore

variable {L α : ℝ} {g h : ℂ → ℂ} {j : ℝ → ℝ}

/-- The hypotheses restrict to sub-rectangles. -/
theorem restrict (core : GradientResetCore L α g h j) {ℓ : ℝ} (hℓ0 : 0 ≤ ℓ) (hℓ : ℓ ≤ L) :
    GradientResetCore ℓ α g h j where
  hL := hℓ0
  hα := core.hα
  gbound := fun ζ hζ => core.gbound ζ (gradientResetRect_mono hℓ hζ)
  gderiv := fun ζ hζ => by
    obtain ⟨D, hD, hw⟩ := core.gderiv ζ (gradientResetRect_mono hℓ hζ)
    exact ⟨D, hD.mono (gradientResetRect_mono hℓ), hw⟩
  hprim := fun ζ hζ =>
    (core.hprim ζ (gradientResetRect_mono hℓ hζ)).mono (gradientResetRect_mono hℓ)
  formderiv := fun ζ hζ => by
    obtain ⟨D, hD, hs⟩ := core.formderiv ζ (gradientResetRect_mono hℓ hζ)
    exact ⟨D, hD.mono (gradientResetRect_mono hℓ), hs⟩
  circle := fun ζ hζ ζ' hζ' he =>
    core.circle ζ (gradientResetRect_mono hℓ hζ) ζ' (gradientResetRect_mono hℓ hζ') he
  jcont := core.jcont
  jnonneg := core.jnonneg
  jump := fun s hs => core.jump s ⟨hs.1, hs.2.trans hℓ⟩
  jint := (intervalIntegral.integral_mono_interval le_rfl hℓ0 hℓ
    (Eventually.of_forall fun t => core.jnonneg t) (core.jcont.intervalIntegrable 0 L)).trans
    core.jint

/-- **Step 2** (the bootstrap): `|g - g*| ≤ 39 α` on `Q_L` when `α ≤ 1/4000`. -/
theorem oscillation (core : GradientResetCore L α g h j) (small : α ≤ 1 / 4000) :
    ∀ p ∈ gradientResetRect L, ‖g p - g 0‖ ≤ 39 * α := by
  have h39 : 39 * α < 1 / 50 := by linarith
  have hα := core.hα
  by_cases hK : ∃ ζ ∈ gradientResetRect L, 1 / 50 ≤ ‖g ζ - g 0‖
  · exfalso
    obtain ⟨ζ₀, hζ₀, hζ₀K⟩ := hK
    set K := gradientResetRect L ∩ (fun ζ => ‖g ζ - g 0‖) ⁻¹' Ici (1 / 50) with hKdef
    have hcl : IsClosed K :=
      ((core.gcont.sub continuousOn_const).norm).preimage_isClosed_of_isClosed
        (gradientResetRect_isCompact L).isClosed isClosed_Ici
    have hKc : IsCompact K := (gradientResetRect_isCompact L).of_isClosed_subset hcl
      inter_subset_left
    obtain ⟨ζ₁, hζ₁K, hmin⟩ := hKc.exists_isMinOn ⟨ζ₀, hζ₀, hζ₀K⟩ continuous_re.continuousOn
    have hζ₁ : ζ₁ ∈ gradientResetRect L := hζ₁K.1
    have hζ₁b : 1 / 50 ≤ ‖g ζ₁ - g 0‖ := hζ₁K.2
    rcases (eq_or_lt_of_le hζ₁.1 : 0 = ζ₁.re ∨ 0 < ζ₁.re) with h0 | hpos
    · -- `Re ζ₁ = 0`: the circle bound gives `|g ζ₁ - g*| ≤ πα < 1/50`.
      have hc := core.circle ζ₁ hζ₁ 0 core.zero_mem (by rw [← h0, zero_re])
      have hpi := Real.pi_lt_d4
      nlinarith
    · -- `Re ζ₁ > 0`: the main estimate on `Q_ℓ`, `ℓ < Re ζ₁`, and continuity at `ζ₁`.
      have hev : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), ‖g (ζ₁ - (t : ℂ)) - g 0‖ ≤ 39 * α := by
        filter_upwards [Ioo_mem_nhdsGT hpos] with t ht
        have hℓ0 : 0 ≤ ζ₁.re - t := by linarith [ht.2]
        have hℓL : ζ₁.re - t ≤ L := by linarith [ht.1, hζ₁.2.1]
        have core' := core.restrict hℓ0 hℓL
        have boot' : ∀ ζ ∈ gradientResetRect (ζ₁.re - t), ‖g ζ - g 0‖ ≤ 1 / 50 := by
          intro ζ hζ
          by_contra hcon
          have hζK : ζ ∈ K := ⟨gradientResetRect_mono hℓL hζ, (not_le.mp hcon).le⟩
          have hle : ζ₁.re ≤ ζ.re := hmin hζK
          linarith [hζ.2.1, ht.1]
        have hmem : ζ₁ - (t : ℂ) ∈ gradientResetRect (ζ₁.re - t) := by
          refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [sub_re, sub_im, ofReal_re, ofReal_im, sub_zero]
          · exact hℓ0
          · exact le_rfl
          · exact hζ₁.2.2.1
          · exact hζ₁.2.2.2
        exact core'.main_estimate boot' _ hmem
      have hlim : Tendsto (fun t : ℝ => ζ₁ - (t : ℂ)) (𝓝[>] 0) (𝓝[gradientResetRect L] ζ₁) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have hc : Tendsto (fun t : ℝ => ζ₁ - (t : ℂ)) (𝓝 0) (𝓝 (ζ₁ - ((0:ℝ) : ℂ))) :=
            (continuous_const.sub continuous_ofReal).tendsto 0
          rw [ofReal_zero, sub_zero] at hc
          exact hc.mono_left nhdsWithin_le_nhds
        · filter_upwards [Ioo_mem_nhdsGT hpos] with t ht
          refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [sub_re, sub_im, ofReal_re, ofReal_im, sub_zero]
          · linarith [ht.2]
          · linarith [ht.1, hζ₁.2.1]
          · exact hζ₁.2.2.1
          · exact hζ₁.2.2.2
      have hF : Tendsto (fun t : ℝ => ‖g (ζ₁ - (t : ℂ)) - g 0‖) (𝓝[>] 0)
          (𝓝 ‖g ζ₁ - g 0‖) :=
        (((core.gcont ζ₁ hζ₁).tendsto.comp hlim).sub_const (g 0)).norm
      have := le_of_tendsto hF hev
      linarith
  · push Not at hK
    exact core.main_estimate fun ζ hζ => (hK ζ hζ).le

end GradientResetCore

/-- Mean value bound along a vertical segment. -/
theorem gradient_reset_vertical_lipschitz {v : ℂ → ℂ} {S : Set ℂ} {α c a b : ℝ} (hab : a ≤ b)
    (hseg : ∀ t ∈ Icc a b, (c : ℂ) + (t : ℂ) * I ∈ S)
    (hdiff : ∀ ζ ∈ S, DifferentiableAt ℝ v ζ) (hbound : ∀ ζ ∈ S, ‖fderiv ℝ v ζ I‖ ≤ α) :
    ‖v ((c : ℂ) + (b : ℂ) * I) - v ((c : ℂ) + (a : ℂ) * I)‖ ≤ α * (b - a) := by
  have hderiv : ∀ t ∈ Icc a b, HasDerivWithinAt (fun t : ℝ => v ((c : ℂ) + (t : ℂ) * I))
      (fderiv ℝ v ((c : ℂ) + (t : ℂ) * I) I) (Icc a b) t := by
    intro t ht
    have hl : HasDerivAt (fun t : ℝ => (c : ℂ) + (t : ℂ) * I) I t := by
      simpa using ((hasDerivAt_id t).ofReal_comp.mul_const I).const_add (c : ℂ)
    exact ((hdiff _ (hseg t ht)).hasFDerivAt.comp_hasDerivAt t hl).hasDerivWithinAt
  exact norm_image_sub_le_of_norm_deriv_le_segment' hderiv
    (fun t ht => hbound _ (hseg t (Ico_subset_Icc_self ht))) b (right_mem_Icc.mpr hab)

/-- **Theorem GR** (gradient reset; replacement for [CM9] Thm 3.36). -/
theorem gradient_reset_slit_annulus {u : ℂ → ℝ} {U : Set ℂ} {L α : ℝ} (hL : 0 ≤ L)
    (hU : ∀ ζ ∈ gradientResetRect L, ball ζ 1 ⊆ U)
    (smooth : ∀ ζ ∈ U, ContDiffAt ℝ ∞ u ζ)
    (minimal : ∀ ζ ∈ U, coordinateMeanCurvature (logarithmicGraph u) ζ = 0)
    (slope : ∀ ζ ∈ gradientResetRect L, ‖gradientResetLogGrad u ζ‖ ≤ 1)
    (hα : 0 < α) (small : α ≤ 1 / 4000)
    (angular : ∀ ζ ∈ gradientResetRect L, ‖fderiv ℝ (gradientResetLogGrad u) ζ I‖ ≤ α)
    (jump : ∫ s in (0:ℝ)..L,
      ‖gradientResetLogGrad u ((s : ℂ) + 2 * Real.pi * I) - gradientResetLogGrad u s‖ ≤ α) :
    ∀ ζ ∈ gradientResetRect L, ∀ ζ' ∈ gradientResetRect L,
      ‖gradientResetLogGrad u ζ - gradientResetLogGrad u ζ'‖ ≤ 270 * α := by
  set v := gradientResetLogGrad u with hv
  set g := gradientResetLogGauss u with hg
  have hsm : ∀ ζ ∈ gradientResetRect L, ∀ z ∈ ball ζ 1, ContDiffAt ℝ ∞ u z :=
    fun ζ hζ z hz => smooth z (hU ζ hζ hz)
  have hmn : ∀ ζ ∈ gradientResetRect L, ∀ z ∈ ball ζ 1,
      coordinateMeanCurvature (logarithmicGraph u) z = 0 :=
    fun ζ hζ z hz => minimal z (hU ζ hζ hz)
  have hvC1 : ∀ ζ ∈ gradientResetRect L, ContDiffAt ℝ 1 v ζ := fun ζ hζ =>
    gradient_reset_logGrad_contDiffAt
      ((hsm ζ hζ ζ (mem_ball_self one_pos)).of_le (by norm_num))
  have hvdiff : ∀ ζ ∈ gradientResetRect L, DifferentiableAt ℝ v ζ :=
    fun ζ hζ => (hvC1 ζ hζ).differentiableAt one_ne_zero
  have hvcont : ContinuousOn v (gradientResetRect L) :=
    fun ζ hζ => (hvdiff ζ hζ).continuousAt.continuousWithinAt
  obtain ⟨h, hprim⟩ := gradient_reset_log_primitive (gradientResetRect_convex L) hU smooth minimal
  -- the jump majorant, extended continuously to `ℝ` by clamping to `[0, L]`
  set pr : ℝ → ℝ := fun s => (projIcc 0 L hL s : ℝ) with hpr
  have hprc : Continuous pr := continuous_subtype_val.comp continuous_projIcc
  have hprmem : ∀ s, pr s ∈ Icc (0:ℝ) L := fun s => (projIcc 0 L hL s).2
  have hpreq : ∀ s ∈ Icc (0:ℝ) L, pr s = s := fun s hs => by
    simp only [hpr, projIcc_of_mem hL hs]
  set jf : ℝ → ℝ := fun s => ‖v ((pr s : ℂ) + 2 * Real.pi * I) - v (pr s)‖ / 2 with hjf
  have hjcont : Continuous jf := by
    have htop : Continuous fun s => v ((pr s : ℂ) + 2 * Real.pi * I) :=
      hvcont.comp_continuous ((continuous_ofReal.comp hprc).add continuous_const)
        fun s => gradient_reset_rect_top (hprmem s)
    have hbot : Continuous fun s => v (pr s : ℂ) :=
      hvcont.comp_continuous (continuous_ofReal.comp hprc) fun s =>
        gradient_reset_rect_bottom (hprmem s)
    exact ((htop.sub hbot).norm).div_const 2
  have core : GradientResetCore L α g h jf :=
    { hL := hL
      hα := hα
      gbound := fun ζ hζ => gradient_reset_gauss_norm_le (slope ζ hζ)
      gderiv := fun ζ hζ => by
        obtain ⟨D, hD, hw⟩ := gradient_reset_log_local_wedge (hsm ζ hζ) (hmn ζ hζ)
        exact ⟨D, hD.hasFDerivWithinAt, hw⟩
      hprim := hprim
      formderiv := fun ζ hζ => by
        obtain ⟨D, hD, hs⟩ := gradient_reset_log_form_regular (hsm ζ hζ) (hmn ζ hζ)
        exact ⟨D, hD.hasFDerivWithinAt, hs⟩
      circle := fun ζ hζ ζ' hζ' he => by
        have hgv : ‖g ζ - g ζ'‖ ≤ ‖v ζ - v ζ'‖ / 2 := gradient_reset_gauss_lipschitz _ _
        have hζe : ζ = (ζ.re : ℂ) + (ζ.im : ℂ) * I := (re_add_im ζ).symm
        have hζ'e : ζ' = (ζ.re : ℂ) + (ζ'.im : ℂ) * I := by rw [he]; exact (re_add_im ζ').symm
        have hseg : ∀ a b : ℝ, a ∈ Icc (0:ℝ) (2 * Real.pi) → b ∈ Icc (0:ℝ) (2 * Real.pi) →
            ∀ t ∈ Icc a b, (ζ.re : ℂ) + (t : ℂ) * I ∈ gradientResetRect L :=
          fun a b ha hb t ht => gradient_reset_rect_vertical ⟨hζ.1, hζ.2.1⟩
            ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩
        have him : ζ.im ∈ Icc (0:ℝ) (2 * Real.pi) := ⟨hζ.2.2.1, hζ.2.2.2⟩
        have him' : ζ'.im ∈ Icc (0:ℝ) (2 * Real.pi) := ⟨hζ'.2.2.1, hζ'.2.2.2⟩
        have hvb : ‖v ζ - v ζ'‖ ≤ α * (2 * Real.pi) := by
          rcases le_total ζ'.im ζ.im with hle | hle
          · have := gradient_reset_vertical_lipschitz hle (hseg _ _ him' him) hvdiff angular
            rw [← hζe, ← hζ'e] at this
            refine this.trans (mul_le_mul_of_nonneg_left ?_ hα.le)
            linarith [him.2, him'.1]
          · have := gradient_reset_vertical_lipschitz hle (hseg _ _ him him') hvdiff angular
            rw [← hζe, ← hζ'e, norm_sub_rev] at this
            refine this.trans (mul_le_mul_of_nonneg_left ?_ hα.le)
            linarith [him'.2, him.1]
        linarith
      jcont := hjcont
      jnonneg := fun s => by positivity
      jump := fun s hs => by
        rw [hjf]
        simp only [hpreq s hs]
        exact gradient_reset_gauss_lipschitz _ _
      jint := by
        have heq : ∫ s in (0:ℝ)..L, jf s = (∫ s in (0:ℝ)..L,
            ‖v ((s : ℂ) + 2 * Real.pi * I) - v s‖) / 2 := by
          rw [← intervalIntegral.integral_div]
          refine intervalIntegral.integral_congr fun s hs => ?_
          rw [uIcc_of_le hL] at hs
          simp only [hjf, hpreq s hs]
        rw [heq]
        linarith }
  have hosc := core.oscillation small
  intro ζ hζ ζ' hζ'
  have hK2 := gradient_reset_gauss_inv_lipschitz (slope ζ hζ) (slope ζ' hζ')
  have h1 := hosc ζ hζ
  have h2 := hosc ζ' hζ'
  have htri : ‖gradientResetGauss (v ζ) - gradientResetGauss (v ζ')‖ ≤
      ‖g ζ - g 0‖ + ‖g ζ' - g 0‖ := by
    have : gradientResetGauss (v ζ) - gradientResetGauss (v ζ') = (g ζ - g 0) - (g ζ' - g 0) := by
      simp only [hg, gradientResetLogGauss, hv]; ring
    rw [this]; exact norm_sub_le _ _
  nlinarith

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.GradientResetCore.oscillation
#print axioms TwoAxisHelicoid.gradient_reset_slit_annulus
