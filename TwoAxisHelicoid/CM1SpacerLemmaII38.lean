import TwoAxisHelicoid.CM1SpacerLemmaII38Half

/-!
# Node H7 Complete: Full-Band Single Pass & CM I Lemma II.3.8-R1 Multi-Sheet Advance (`R₂ → (3/2) R₂`)

Assembles:
1. `cm1_spacer_single_pass`: applies `cm1_spacer_single_pass_half` to `ctx` (upper half) and to
   `ctx.rotX0` (lower half), pasting along `[α_mid, α_mid + 3π]` to recover and sharpen all sheets
   on `cm1LogBand ((205 / 100) * s) ((29 / 10) * s) (-N_tot π - 11 / 32) (N_tot π + 11 / 32)`.
2. `cm1_spacer_lemmaII38_advance`: composes Pass 1 (`s₁ = (44 / 100) R₂`, advancing `R₂ → 1.276 R₂`)
   and Pass 2 (`s₂ = (56 / 100) R₂`, advancing `1.276 R₂ → 1.624 R₂`), pastes into
   `(0.902 R₂, 1.624 R₂) × (-N_tot π - 11 / 32, N_tot π + 11 / 32)`, applies
   `cm1_spacer_logBand_curvature_of_slope` at radius `R₂ / 25`, and glues with `(Ψ_g, u_g)` on
   `(r₂, R₂)` to advance the entire `N_tot`-sheet multigraph from `R₂` to `(3 / 2) R₂` on the
   exact same open band `(-N_tot π - 1 / 4, N_tot π + 1 / 4)` with zero constant degradation.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Function Filter MeasureTheory Metric Topology Manifold Bundle InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
  DifferentialGeometry.Topology
open scoped ContDiff Topology Manifold TwoAxisHelicoid.PlateauOperators RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ## 1. `rotX0`-conjugation transport helpers -/

private theorem cm1II38_log_conj_of_re_pos {q : ℂ} (hq : 0 < q.re) :
    Complex.log (starRingEnd ℂ q) = starRingEnd ℂ (Complex.log q) := by
  have hq_ne : q ≠ 0 := fun h0 => by rw [h0, zero_re] at hq; exact lt_irrefl 0 hq
  have hcq_re : 0 < (starRingEnd ℂ q).re := by simpa using hq
  have hcq_ne : starRingEnd ℂ q ≠ 0 := fun h0 => by rw [h0, zero_re] at hcq_re; exact lt_irrefl 0 hcq_re
  have hexp : Complex.exp (Complex.log (starRingEnd ℂ q)) =
      Complex.exp (starRingEnd ℂ (Complex.log q)) := by
    rw [Complex.exp_log hcq_ne, Complex.exp_conj, Complex.exp_log hq_ne]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have him : (Complex.log (starRingEnd ℂ q)).im - (starRingEnd ℂ (Complex.log q)).im =
      (k : ℝ) * (2 * Real.pi) := by
    have h1 := congrArg Complex.im hk; simp [mul_assoc] at h1
    rw [Complex.conj_im]; linarith only [h1]
  have harg1 : |Complex.arg (starRingEnd ℂ q)| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hcq_re)
  have harg2 : |Complex.arg q| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hq)
  have habs : |(k : ℝ) * (2 * Real.pi)| < 2 * Real.pi := by
    rw [← him, Complex.log_im, Complex.conj_im, Complex.log_im]
    have h1 := abs_lt.mp harg1; have h2 := abs_lt.mp harg2
    rw [abs_lt]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, Real.pi_pos]
  have hk_abs : |(k : ℝ)| < 1 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at habs
    nlinarith only [habs, Real.pi_pos]
  have hk0 : k = 0 := by
    have h1 : (-1 : ℤ) < k := by exact_mod_cast (abs_lt.mp hk_abs).1
    have h2 : k < (1 : ℤ) := by exact_mod_cast (abs_lt.mp hk_abs).2
    omega
  rw [hk, hk0]; simp

/-- Transports a smooth minimal log-polar lift `(Ψ, u)` on `cm1LogBand r₁ r₂ θ₁ θ₂` into `ctx.rotX0`
via `Ψ'(w) = ctx.rotX0Lift (Ψ (conj w))` and `u'(w) = -u (conj w)` on `cm1LogBand r₁ r₂ (-θ₂) (-θ₁)`. -/
private theorem cm1II38_conj_lift_to_rotX0
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M)
    {Ψ : ℂ → barrierRegularLocus ctx.Q} {u : ℂ → ℝ} {r₁ r₂ θ₁ θ₂ δ Mh : ℝ}
    (hcont : ContinuousOn Ψ (cm1LogBand r₁ r₂ θ₁ θ₂))
    (hgr : ∀ w ∈ cm1LogBand r₁ r₂ θ₁ θ₂, regularLocusCartesian ctx.Q (Ψ w) = logarithmicGraph u w)
    (hsm : ∀ w ∈ cm1LogBand r₁ r₂ θ₁ θ₂, ContDiffAt ℝ ∞ u w)
    (hmin : ∀ w ∈ cm1LogBand r₁ r₂ θ₁ θ₂, coordinateMeanCurvature (logarithmicGraph u) w = 0)
    (hsl : ∀ w ∈ cm1LogBand r₁ r₂ θ₁ θ₂, ∀ d : ℂ, |fderiv ℝ u w d| ≤ δ * Real.exp w.re * ‖d‖)
    (hht : ∀ w ∈ cm1LogBand r₁ r₂ θ₁ θ₂, |u w| ≤ Mh)
    (hloc : ∀ w ∈ cm1LogBand r₁ r₂ θ₁ θ₂,
      LocallyInjectiveAt (fun y => spatialGraphProjection 0 1 (regularLocusCartesian ctx.Q y)) (Ψ w)) :
    let Ψ' : ℂ → barrierRegularLocus ctx.rotX0.Q := fun w => ctx.rotX0Lift (Ψ (starRingEnd ℂ w))
    let u' : ℂ → ℝ := fun w => -u (starRingEnd ℂ w)
    ContinuousOn Ψ' (cm1LogBand r₁ r₂ (-θ₂) (-θ₁)) ∧
    (∀ w ∈ cm1LogBand r₁ r₂ (-θ₂) (-θ₁),
      regularLocusCartesian ctx.rotX0.Q (Ψ' w) = logarithmicGraph u' w ∧
      ContDiffAt ℝ ∞ u' w ∧
      coordinateMeanCurvature (logarithmicGraph u') w = 0 ∧
      (∀ d : ℂ, |fderiv ℝ u' w d| ≤ δ * Real.exp w.re * ‖d‖) ∧
      |u' w| ≤ Mh ∧
      LocallyInjectiveAt (fun y => spatialGraphProjection 0 1 (regularLocusCartesian ctx.rotX0.Q y)) (Ψ' w)) := by
  intro Ψ' u'
  have hmaps : MapsTo (starRingEnd ℂ) (cm1LogBand r₁ r₂ (-θ₂) (-θ₁)) (cm1LogBand r₁ r₂ θ₁ θ₂) := by
    intro w hw; exact ⟨by simpa using hw.1, by simpa using hw.2.1,
      by simp only [conj_im]; linarith only [hw.2.2.2], by simp only [conj_im]; linarith only [hw.2.2.1]⟩
  have hlift_cont : Continuous ctx.rotX0Lift := continuous_subtype_val.subtype_mk _
  have hunlift_cont : Continuous ctx.rotX0Unlift := continuous_subtype_val.subtype_mk _
  have hrot_dot : ∀ v w : Fin 3 → ℝ, cm1RotX0Cart v ⬝ᵥ cm1RotX0Cart w = v ⬝ᵥ w := fun v w => by
    simp only [dotProduct, Fin.sum_univ_three, cm1RotX0Cart]; norm_num
  refine ⟨hlift_cont.comp_continuousOn (hcont.comp Complex.continuous_conj.continuousOn hmaps), fun w hw => ?_⟩
  have hcw := hmaps hw
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change regularLocusCartesian ctx.rotX0.Q (ctx.rotX0Lift (Ψ (starRingEnd ℂ w))) = _
    rw [ctx.rotX0_regularLocusCartesian, hgr _ hcw]
    ext k; fin_cases k
    · simp [cm1RotX0Cart, logarithmicGraph, Complex.exp_conj]
    · simp [cm1RotX0Cart, logarithmicGraph, Complex.exp_conj]
    · simp [cm1RotX0Cart, logarithmicGraph, u']
  · exact ((hsm _ hcw).comp w Complex.conjCLE.contDiff.contDiffAt).neg
  · have hgerm : logarithmicGraph u' =ᶠ[𝓝 w]
        (fun x => 0 + cm1RotX0Cart x) ∘ (logarithmicGraph u ∘ Complex.conjCLE) :=
      Filter.Eventually.of_forall fun z => by
        ext k; fin_cases k
        · simp [cm1RotX0Cart, logarithmicGraph, Complex.exp_conj]
        · simp [cm1RotX0Cart, logarithmicGraph, Complex.exp_conj]
        · simp [cm1RotX0Cart, logarithmicGraph, u']
    rw [coordinateMeanCurvature_congr hgerm]
    have hre := minimal_surface_reparametrization (f := (Complex.conjCLE : ℂ → ℂ))
      ((logarithmicGraph_contDiffAt (hsm _ hcw)).of_le (by norm_num))
      (Complex.conjCLE.contDiff (n := (2 : WithTop ℕ∞))).contDiffAt (hmin _ hcw)
    exact coordinate_minimal_orthogonal_affine cm1RotX0Cart hrot_dot 0 hre
  · intro d
    have hfd := (((hsm _ hcw).differentiableAt (by simp)).hasFDerivAt.comp w
      Complex.conjCLE.hasFDerivAt).neg.fderiv
    change |fderiv ℝ (-(u ∘ starRingEnd ℂ)) w d| ≤ _
    rw [hfd, neg_apply, ContinuousLinearMap.comp_apply, abs_neg]
    have h1 := hsl _ hcw (Complex.conjCLE d)
    simpa [Complex.conjCLE_apply, Complex.norm_conj] using h1
  · dsimp only [u']; rw [abs_neg]; exact hht _ hcw
  · obtain ⟨O, hO_nhds, hO_inj⟩ := hloc _ hcw
    have hback : ctx.rotX0Unlift (Ψ' w) = Ψ (starRingEnd ℂ w) := Subtype.ext rfl
    refine ⟨ctx.rotX0Unlift ⁻¹' O, hunlift_cont.continuousAt.preimage_mem_nhds (by rw [hback]; exact hO_nhds), ?_⟩
    intro y₁ hy₁ y₂ hy₂ heq
    dsimp only at heq
    have h1 : spatialGraphProjection 0 1 (regularLocusCartesian ctx.Q (ctx.rotX0Unlift y₁)) =
        spatialGraphProjection 0 1 (regularLocusCartesian ctx.Q (ctx.rotX0Unlift y₂)) := by
      rw [ctx.rotX0_unlift_regularLocusCartesian, ctx.rotX0_unlift_regularLocusCartesian,
        cm1RotX0Cart_proj, cm1RotX0Cart_proj, heq]
    exact Subtype.ext (congrArg (fun y : barrierRegularLocus ctx.Q => y.1) (hO_inj hy₁ hy₂ h1))

/-- Transports a smooth minimal log-polar lift `(Ψ', u')` from `ctx.rotX0` back into `ctx` via
`Ψ(w) = ctx.rotX0Unlift (Ψ' (conj w))` and `u(w) = -u' (conj w)`. -/
private theorem cm1II38_conj_lift_from_rotX0
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M)
    {Ψ' : ℂ → barrierRegularLocus ctx.rotX0.Q} {u' : ℂ → ℝ} {r₁ r₂ θ₁ θ₂ δ Mh : ℝ}
    (hcont : ContinuousOn Ψ' (cm1LogBand r₁ r₂ θ₁ θ₂))
    (hgr : ∀ w ∈ cm1LogBand r₁ r₂ θ₁ θ₂,
      regularLocusCartesian ctx.rotX0.Q (Ψ' w) = logarithmicGraph u' w)
    (hsm : ∀ w ∈ cm1LogBand r₁ r₂ θ₁ θ₂, ContDiffAt ℝ ∞ u' w)
    (hmin : ∀ w ∈ cm1LogBand r₁ r₂ θ₁ θ₂, coordinateMeanCurvature (logarithmicGraph u') w = 0)
    (hsl : ∀ w ∈ cm1LogBand r₁ r₂ θ₁ θ₂, ∀ d : ℂ, |fderiv ℝ u' w d| ≤ δ * Real.exp w.re * ‖d‖)
    (hht : ∀ w ∈ cm1LogBand r₁ r₂ θ₁ θ₂, |u' w| ≤ Mh)
    (hloc : ∀ w ∈ cm1LogBand r₁ r₂ θ₁ θ₂,
      LocallyInjectiveAt (fun y => spatialGraphProjection 0 1 (regularLocusCartesian ctx.rotX0.Q y)) (Ψ' w)) :
    let Ψ : ℂ → barrierRegularLocus ctx.Q := fun w => ctx.rotX0Unlift (Ψ' (starRingEnd ℂ w))
    let u : ℂ → ℝ := fun w => -u' (starRingEnd ℂ w)
    ContinuousOn Ψ (cm1LogBand r₁ r₂ (-θ₂) (-θ₁)) ∧
    (∀ w ∈ cm1LogBand r₁ r₂ (-θ₂) (-θ₁),
      regularLocusCartesian ctx.Q (Ψ w) = logarithmicGraph u w ∧
      ContDiffAt ℝ ∞ u w ∧
      coordinateMeanCurvature (logarithmicGraph u) w = 0 ∧
      (∀ d : ℂ, |fderiv ℝ u w d| ≤ δ * Real.exp w.re * ‖d‖) ∧
      |u w| ≤ Mh ∧
      LocallyInjectiveAt (fun y => spatialGraphProjection 0 1 (regularLocusCartesian ctx.Q y)) (Ψ w)) := by
  intro Ψ u
  have hmaps : MapsTo (starRingEnd ℂ) (cm1LogBand r₁ r₂ (-θ₂) (-θ₁)) (cm1LogBand r₁ r₂ θ₁ θ₂) := by
    intro w hw; exact ⟨by simpa using hw.1, by simpa using hw.2.1,
      by simp only [conj_im]; linarith only [hw.2.2.2], by simp only [conj_im]; linarith only [hw.2.2.1]⟩
  have hlift_cont : Continuous ctx.rotX0Lift := continuous_subtype_val.subtype_mk _
  have hunlift_cont : Continuous ctx.rotX0Unlift := continuous_subtype_val.subtype_mk _
  have hrot_dot : ∀ v w : Fin 3 → ℝ, cm1RotX0Cart v ⬝ᵥ cm1RotX0Cart w = v ⬝ᵥ w := fun v w => by
    simp only [dotProduct, Fin.sum_univ_three, cm1RotX0Cart]; norm_num
  refine ⟨hunlift_cont.comp_continuousOn (hcont.comp Complex.continuous_conj.continuousOn hmaps), fun w hw => ?_⟩
  have hcw := hmaps hw
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change regularLocusCartesian ctx.Q (ctx.rotX0Unlift (Ψ' (starRingEnd ℂ w))) = _
    rw [ctx.rotX0_unlift_regularLocusCartesian, hgr _ hcw]
    ext k; fin_cases k
    · simp [cm1RotX0Cart, logarithmicGraph, Complex.exp_conj]
    · simp [cm1RotX0Cart, logarithmicGraph, Complex.exp_conj]
    · simp [cm1RotX0Cart, logarithmicGraph, u]
  · exact ((hsm _ hcw).comp w Complex.conjCLE.contDiff.contDiffAt).neg
  · have hgerm : logarithmicGraph u =ᶠ[𝓝 w]
        (fun x => 0 + cm1RotX0Cart x) ∘ (logarithmicGraph u' ∘ Complex.conjCLE) :=
      Filter.Eventually.of_forall fun z => by
        ext k; fin_cases k
        · simp [cm1RotX0Cart, logarithmicGraph, Complex.exp_conj]
        · simp [cm1RotX0Cart, logarithmicGraph, Complex.exp_conj]
        · simp [cm1RotX0Cart, logarithmicGraph, u]
    rw [coordinateMeanCurvature_congr hgerm]
    have hre := minimal_surface_reparametrization (f := (Complex.conjCLE : ℂ → ℂ))
      ((logarithmicGraph_contDiffAt (hsm _ hcw)).of_le (by norm_num))
      (Complex.conjCLE.contDiff (n := (2 : WithTop ℕ∞))).contDiffAt (hmin _ hcw)
    exact coordinate_minimal_orthogonal_affine cm1RotX0Cart hrot_dot 0 hre
  · intro d
    have hfd := (((hsm _ hcw).differentiableAt (by simp)).hasFDerivAt.comp w
      Complex.conjCLE.hasFDerivAt).neg.fderiv
    change |fderiv ℝ (-(u' ∘ starRingEnd ℂ)) w d| ≤ _
    rw [hfd, neg_apply, ContinuousLinearMap.comp_apply, abs_neg]
    have h1 := hsl _ hcw (Complex.conjCLE d)
    simpa [Complex.conjCLE_apply, Complex.norm_conj] using h1
  · dsimp only [u]; rw [abs_neg]; exact hht _ hcw
  · obtain ⟨O, hO_nhds, hO_inj⟩ := hloc _ hcw
    have hback : ctx.rotX0Lift (Ψ w) = Ψ' (starRingEnd ℂ w) := Subtype.ext rfl
    refine ⟨ctx.rotX0Lift ⁻¹' O, hlift_cont.continuousAt.preimage_mem_nhds (by rw [hback]; exact hO_nhds), ?_⟩
    intro y₁ hy₁ y₂ hy₂ heq
    dsimp only at heq
    have h1 : spatialGraphProjection 0 1 (regularLocusCartesian ctx.rotX0.Q (ctx.rotX0Lift y₁)) =
        spatialGraphProjection 0 1 (regularLocusCartesian ctx.rotX0.Q (ctx.rotX0Lift y₂)) := by
      rw [ctx.rotX0_regularLocusCartesian, ctx.rotX0_regularLocusCartesian,
        cm1RotX0Cart_proj, cm1RotX0Cart_proj, heq]
    exact Subtype.ext (congrArg (fun y : barrierRegularLocus ctx.rotX0.Q => y.1) (hO_inj hy₁ hy₂ h1))

/-! ## 2. Full symmetric-band single pass (`cm1_spacer_single_pass`) -/

/-- **Full-band Lemma II.3.8-R1 single pass**: recovers and sharpens all sheets symmetrically across
`(-N_tot π - 11 / 32, N_tot π + 11 / 32)` on `((205 / 100) * s, (29 / 10) * s)` by running
`cm1_spacer_single_pass_half` once on `ctx` (upward) and once on `ctx.rotX0` (downward) and
pasting along the base band `(α_mid, α_mid + 3π)`. -/
theorem cm1_spacer_single_pass
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M)
    {N_tot : ℕ} (hN_tot : 1 ≤ N_tot) (oddN : Odd N_tot)
    {r₂ R_cur s α_mid δ₃ τ_known Mh_base Mh_wall : ℝ}
    (hr₂ : 0 < r₂) (h4r₂ : 4 * r₂ < s)
    (h2sR : (21 / 10 : ℝ) * s < R_cur) (hR_lt : R_cur < (29 / 10 : ℝ) * s)
    (haBound : ctx.a_slab < s)
    (hα_lo : -((N_tot : ℝ) * Real.pi) ≤ α_mid)
    (hα_hi : α_mid + 3 * Real.pi ≤ (N_tot : ℝ) * Real.pi)
    (hδ0 : 0 ≤ δ₃) (hδ_le : δ₃ ≤ spacerDelta2 (cm1II38C3 N_tot))
    (hτ0 : 0 ≤ τ_known) (hτ_le : τ_known ≤ 1 / 10 ^ 6)
    (hMh0 : 0 ≤ Mh_base) (hMh_le : Mh_base + cm1II38C3 N_tot * δ₃ * s ≤ Mh_wall)
    (hRf : 3 * s + Mh_wall + cm1II38C3 N_tot * δ₃ * s + s / 4 < ctx.Rf)
    {φstrip : ℝ × ℝ → ℂ}
    (strip : param_disk_minp_strip ctx.F φstrip ((39 / 40 : ℝ) * s) (2 * s)
      (-((N_tot : ℝ) * Real.pi)) ((N_tot : ℝ) * Real.pi))
    {θη : ℝ} (hθη : θη ∈ Icc (-((N_tot : ℝ) * Real.pi)) ((N_tot : ℝ) * Real.pi))
    (eta : param_disk_recov_escape ctx.F ctx.Near ((39 / 40 : ℝ) * s) (φstrip ((39 / 40 : ℝ) * s, θη)))
    {Ψ_g : ℂ → barrierRegularLocus ctx.Q} {u_g : ℂ → ℝ}
    (hcont_g : ContinuousOn Ψ_g (cm1LogBand r₂ R_cur (-((N_tot : ℝ) * Real.pi) - 1 / 4) ((N_tot : ℝ) * Real.pi + 1 / 4)))
    (hgr_g : ∀ w ∈ cm1LogBand r₂ R_cur (-((N_tot : ℝ) * Real.pi) - 1 / 4) ((N_tot : ℝ) * Real.pi + 1 / 4),
      regularLocusCartesian ctx.Q (Ψ_g w) = logarithmicGraph u_g w)
    (hsm_g : ∀ w ∈ cm1LogBand r₂ R_cur (-((N_tot : ℝ) * Real.pi) - 1 / 4) ((N_tot : ℝ) * Real.pi + 1 / 4),
      ContDiffAt ℝ ∞ u_g w)
    (hmin_g : ∀ w ∈ cm1LogBand r₂ R_cur (-((N_tot : ℝ) * Real.pi) - 1 / 4) ((N_tot : ℝ) * Real.pi + 1 / 4),
      coordinateMeanCurvature (logarithmicGraph u_g) w = 0)
    (hsl_g : ∀ w ∈ cm1LogBand r₂ R_cur (-((N_tot : ℝ) * Real.pi) - 1 / 4) ((N_tot : ℝ) * Real.pi + 1 / 4),
      ∀ d : ℂ, |fderiv ℝ u_g w d| ≤ spacerDeltaW * Real.exp w.re * ‖d‖)
    (hht_g : ∀ w ∈ cm1LogBand r₂ R_cur (-((N_tot : ℝ) * Real.pi) - 1 / 4) ((N_tot : ℝ) * Real.pi + 1 / 4),
      |u_g w| ≤ Mh_wall)
    (hloc_g : ∀ w ∈ cm1LogBand r₂ R_cur (-((N_tot : ℝ) * Real.pi) - 1 / 4) ((N_tot : ℝ) * Real.pi + 1 / 4),
      LocallyInjectiveAt (fun y => spatialGraphProjection 0 1 (regularLocusCartesian ctx.Q y)) (Ψ_g w))
    (hstrip_g : ∀ w ∈ cm1LogBand r₂ R_cur (-((N_tot : ℝ) * Real.pi) - 1 / 4) ((N_tot : ℝ) * Real.pi + 1 / 4),
      Real.log ((39 / 40 : ℝ) * s) ≤ w.re → w.re ≤ Real.log (2 * s) →
      -((N_tot : ℝ) * Real.pi) ≤ w.im → w.im ≤ (N_tot : ℝ) * Real.pi →
      (Ψ_g w : ℂ) = φstrip (Real.exp w.re, w.im))
    {Ψ_M : ℂ → barrierRegularLocus ctx.Q} {u_M : ℂ → ℝ}
    (hcont_M : ContinuousOn Ψ_M (cm1LogBand r₂ (3 * s) α_mid (α_mid + 3 * Real.pi)))
    (hgr_M : ∀ w ∈ cm1LogBand r₂ (3 * s) α_mid (α_mid + 3 * Real.pi),
      regularLocusCartesian ctx.Q (Ψ_M w) = logarithmicGraph u_M w)
    (hsm_M : ∀ w ∈ cm1LogBand r₂ (3 * s) α_mid (α_mid + 3 * Real.pi), ContDiffAt ℝ ∞ u_M w)
    (hmin_M : ∀ w ∈ cm1LogBand r₂ (3 * s) α_mid (α_mid + 3 * Real.pi),
      coordinateMeanCurvature (logarithmicGraph u_M) w = 0)
    (hsl_M : ∀ w ∈ cm1LogBand r₂ (3 * s) α_mid (α_mid + 3 * Real.pi),
      ∀ d : ℂ, |fderiv ℝ u_M w d| ≤ τ_known * Real.exp w.re * ‖d‖)
    (hht_M : ∀ w ∈ cm1LogBand r₂ (3 * s) α_mid (α_mid + 3 * Real.pi), |u_M w| ≤ Mh_base)
    (hagree_Mg : ∀ w ∈ cm1LogBand r₂ R_cur α_mid (α_mid + 3 * Real.pi), Ψ_M w = Ψ_g w)
    (hloc_M : ∀ w ∈ cm1LogBand r₂ (3 * s) α_mid (α_mid + 3 * Real.pi),
      LocallyInjectiveAt (fun y => spatialGraphProjection 0 1 (regularLocusCartesian ctx.Q y)) (Ψ_M w))
    (hgap_M : ∀ w ∈ cm1LogBand r₂ (3 * s) α_mid (α_mid + Real.pi),
      0 < u_M (w + logarithmicGraphStep) - u_M w ∧ u_M (w + logarithmicGraphStep) - u_M w ≤ δ₃ * s)
    (hpres_M : ∀ (r θ : ℝ), (3 / 2 : ℝ) * s ≤ r → r ≤ (5 / 2 : ℝ) * s →
      α_mid + 2 * Real.pi + 1 / 4 ≤ θ → θ ≤ α_mid + 3 * Real.pi - 1 / 4 →
      ∃ y : M, ‖spatialGraphProjection 0 1 (ctx.Y y) - param_disk_minp_polar (r, θ)‖ < r / 128 ∧
        u_M (cm1SectorLog θ (spatialGraphProjection 0 1 (ctx.Y y)) - logarithmicGraphStep) < ctx.Y y 2 ∧
        ctx.Y y 2 < u_M (cm1SectorLog θ (spatialGraphProjection 0 1 (ctx.Y y)))) :
    let τ_sharp := τ_known + 4 * Real.sqrt (10 * (7 * 3072) * cm1II38C3 N_tot * δ₃)
    let C_step := (cm1II38Ceil N_tot) ^ (cm1II38KSteps N_tot * (cm1II38PStep + 1))
    ∃ (Ψ_pass : ℂ → barrierRegularLocus ctx.Q) (u_pass : ℂ → ℝ),
      ContinuousOn Ψ_pass (cm1LogBand ((205 / 100 : ℝ) * s) ((29 / 10 : ℝ) * s)
        (-((N_tot : ℝ) * Real.pi) - 11 / 32) ((N_tot : ℝ) * Real.pi + 11 / 32)) ∧
      (∀ w ∈ cm1LogBand ((205 / 100 : ℝ) * s) ((29 / 10 : ℝ) * s)
          (-((N_tot : ℝ) * Real.pi) - 11 / 32) ((N_tot : ℝ) * Real.pi + 11 / 32),
        regularLocusCartesian ctx.Q (Ψ_pass w) = logarithmicGraph u_pass w ∧
        ContDiffAt ℝ ∞ u_pass w ∧
        coordinateMeanCurvature (logarithmicGraph u_pass) w = 0 ∧
        (∀ d : ℂ, |fderiv ℝ u_pass w d| ≤ τ_sharp * Real.exp w.re * ‖d‖) ∧
        |u_pass w| ≤ Mh_wall ∧
        LocallyInjectiveAt (fun y => spatialGraphProjection 0 1 (regularLocusCartesian ctx.Q y))
          (Ψ_pass w)) ∧
      (∀ w ∈ cm1LogBand ((205 / 100 : ℝ) * s) ((29 / 10 : ℝ) * s) α_mid (α_mid + 3 * Real.pi),
        Ψ_pass w = Ψ_M w ∧ u_pass w = u_M w) ∧
      (∀ w ∈ cm1LogBand ((205 / 100 : ℝ) * s) R_cur
          (-((N_tot : ℝ) * Real.pi) - 1 / 4) ((N_tot : ℝ) * Real.pi + 1 / 4),
        Ψ_pass w = Ψ_g w ∧ u_pass w = u_g w) ∧
      (∀ w ∈ cm1LogBand ((205 / 100 : ℝ) * s) ((29 / 10 : ℝ) * s)
          (-((N_tot : ℝ) * Real.pi) - 11 / 32) ((N_tot : ℝ) * Real.pi + 11 / 32),
        w + logarithmicGraphStep ∈ cm1LogBand ((205 / 100 : ℝ) * s) ((29 / 10 : ℝ) * s)
          (-((N_tot : ℝ) * Real.pi) - 11 / 32) ((N_tot : ℝ) * Real.pi + 11 / 32) →
        0 < u_pass (w + logarithmicGraphStep) - u_pass w ∧
        u_pass (w + logarithmicGraphStep) - u_pass w ≤ C_step * (δ₃ * s)) := by
  intro τ_sharp C_step
  have hs : 0 < s := by linarith only [hr₂, h4r₂]
  -- 1. Upper half on `ctx`
  have hsub_g_up : cm1LogBand r₂ R_cur α_mid ((N_tot : ℝ) * Real.pi + 1 / 4) ⊆
      cm1LogBand r₂ R_cur (-((N_tot : ℝ) * Real.pi) - 1 / 4) ((N_tot : ℝ) * Real.pi + 1 / 4) :=
    fun w hw => ⟨hw.1, hw.2.1, by linarith only [hα_lo, hw.2.2.1], hw.2.2.2⟩
  obtain ⟨Ψ_up, u_up, hcont_up, hprops_up, hagree_upM, hgap_up⟩ :=
    cm1_spacer_single_pass_half ctx hN_tot oddN hr₂ h4r₂ h2sR hR_lt haBound hα_lo hα_hi
      hδ0 hδ_le hτ0 hτ_le hMh0 hMh_le hRf strip hθη eta
      (hcont_g.mono hsub_g_up) (fun w hw => hgr_g w (hsub_g_up hw))
      (fun w hw => hsm_g w (hsub_g_up hw)) (fun w hw => hmin_g w (hsub_g_up hw))
      (fun w hw => hsl_g w (hsub_g_up hw)) (fun w hw => hht_g w (hsub_g_up hw))
      (fun w hw => hloc_g w (hsub_g_up hw))
      (fun w hw hr1 hr2 him => hstrip_g w (hsub_g_up hw) hr1 hr2 (by linarith only [hα_lo, hw.2.2.1]) him)
      hcont_M hgr_M hsm_M hmin_M hsl_M hht_M hagree_Mg hloc_M hgap_M hpres_M
  -- 2. Lower half via `ctx.rotX0` with `α_mid' = -(α_mid + 3π)`
  set α_mid' := -(α_mid + 3 * Real.pi)
  have hα'_eq : α_mid' + 3 * Real.pi = -α_mid := by dsimp only [α_mid']; ring
  obtain ⟨hcont_g', hprops_g'⟩ := cm1II38_conj_lift_to_rotX0 ctx hcont_g hgr_g hsm_g hmin_g hsl_g hht_g hloc_g
  obtain ⟨hcont_M', hprops_M'⟩ := cm1II38_conj_lift_to_rotX0 ctx hcont_M hgr_M hsm_M hmin_M hsl_M hht_M hloc_M
  have hband_sym : cm1LogBand r₂ R_cur (-((N_tot : ℝ) * Real.pi + 1 / 4)) (-(-((N_tot : ℝ) * Real.pi) - 1 / 4)) =
      cm1LogBand r₂ R_cur (-((N_tot : ℝ) * Real.pi) - 1 / 4) ((N_tot : ℝ) * Real.pi + 1 / 4) := by
    congr 1 <;> ring
  rw [hband_sym] at hcont_g' hprops_g'
  have hsub_g'_up : cm1LogBand r₂ R_cur α_mid' ((N_tot : ℝ) * Real.pi + 1 / 4) ⊆
      cm1LogBand r₂ R_cur (-((N_tot : ℝ) * Real.pi) - 1 / 4) ((N_tot : ℝ) * Real.pi + 1 / 4) :=
    fun w hw => ⟨hw.1, hw.2.1, by dsimp only [α_mid'] at hw; linarith only [hα_hi, hw.2.2.1], hw.2.2.2⟩
  have hband_M' : cm1LogBand r₂ (3 * s) α_mid' (α_mid' + 3 * Real.pi) =
      cm1LogBand r₂ (3 * s) (-(α_mid + 3 * Real.pi)) (-α_mid) := by
    rw [hα'_eq]
  obtain ⟨Ψ_dn', u_dn', hcont_dn', hprops_dn', hagree_dn'M, hgap_dn'⟩ :=
    cm1_spacer_single_pass_half ctx.rotX0 hN_tot oddN hr₂ h4r₂ h2sR hR_lt haBound
      (by dsimp only [α_mid']; linarith only [hα_hi]) (by rw [hα'_eq]; linarith only [hα_lo])
      hδ0 hδ_le hτ0 hτ_le hMh0 hMh_le hRf (cm1_spacer_strip_rotX0_gen ctx strip)
      (⟨by linarith only [hθη.2], by linarith only [hθη.1]⟩ : -θη ∈ Icc (-((N_tot : ℝ) * Real.pi)) ((N_tot : ℝ) * Real.pi))
      (cm1_spacer_escape_rotX0 ctx (by simpa using eta))
      (hcont_g'.mono hsub_g'_up)
      (fun w hw => (hprops_g' w (hsub_g'_up hw)).1) (fun w hw => (hprops_g' w (hsub_g'_up hw)).2.1)
      (fun w hw => (hprops_g' w (hsub_g'_up hw)).2.2.1) (fun w hw => (hprops_g' w (hsub_g'_up hw)).2.2.2.1)
      (fun w hw => (hprops_g' w (hsub_g'_up hw)).2.2.2.2.1) (fun w hw => (hprops_g' w (hsub_g'_up hw)).2.2.2.2.2)
      (fun w hw hr1 hr2 him => by
        have hcw : starRingEnd ℂ w ∈
            cm1LogBand r₂ R_cur (-((N_tot : ℝ) * Real.pi) - 1 / 4) ((N_tot : ℝ) * Real.pi + 1 / 4) :=
          ⟨by simpa using hw.1, by simpa using hw.2.1,
            by simp only [conj_im]; linarith only [hw.2.2.2],
            by simp only [conj_im]; dsimp only [α_mid'] at hw; linarith only [hw.2.2.1, hα_hi]⟩
        have hst := hstrip_g (starRingEnd ℂ w) hcw (by simpa using hr1) (by simpa using hr2)
          (by simp only [conj_im]; linarith only [him])
          (by simp only [conj_im]; dsimp only [α_mid'] at hw; linarith only [hw.2.2.1, hα_hi])
        simpa [CM1SpacerDiskContext.rotX0Lift] using hst)
      (by rwa [hband_M'])
      (fun w hw => (hprops_M' w (by rwa [← hband_M'])).1)
      (fun w hw => (hprops_M' w (by rwa [← hband_M'])).2.1)
      (fun w hw => (hprops_M' w (by rwa [← hband_M'])).2.2.1)
      (fun w hw => (hprops_M' w (by rwa [← hband_M'])).2.2.2.1)
      (fun w hw => (hprops_M' w (by rwa [← hband_M'])).2.2.2.2.1)
      (fun w hw => by
        have hcw : starRingEnd ℂ w ∈ cm1LogBand r₂ R_cur α_mid (α_mid + 3 * Real.pi) :=
          ⟨by simpa using hw.1, by simpa using hw.2.1,
            by simp only [conj_im]; rw [hα'_eq] at hw; linarith only [hw.2.2.2],
            by simp only [conj_im]; dsimp only [α_mid'] at hw; linarith only [hw.2.2.1]⟩
        exact congrArg ctx.rotX0Lift (hagree_Mg _ hcw))
      (fun w hw => (hprops_M' w (by rwa [← hband_M'])).2.2.2.2.2)
      (fun w hw => by
        set w' := starRingEnd ℂ w - logarithmicGraphStep
        have hw'_in : w' ∈ cm1LogBand r₂ (3 * s) α_mid (α_mid + Real.pi) := by
          have hre : w'.re = w.re := by simp [w', logarithmicGraphStep]
          have him : w'.im = -w.im - 2 * Real.pi := by simp [w', logarithmicGraphStep]
          exact ⟨by rw [hre]; exact hw.1, by rw [hre]; exact hw.2.1,
            by rw [him]; dsimp only [α_mid'] at hw; linarith only [hw.2.2.2],
            by rw [him]; dsimp only [α_mid'] at hw; linarith only [hw.2.2.1]⟩
        have hconj_step : starRingEnd ℂ (w + logarithmicGraphStep) = w' := by
          dsimp only [w', logarithmicGraphStep]; apply Complex.ext <;> simp [sub_eq_add_neg]
        have hstep_back : w' + logarithmicGraphStep = starRingEnd ℂ w := sub_add_cancel _ _
        have hg := hgap_M w' hw'_in
        rw [hstep_back] at hg
        change 0 < -u_M (starRingEnd ℂ (w + logarithmicGraphStep)) - -u_M (starRingEnd ℂ w) ∧
          -u_M (starRingEnd ℂ (w + logarithmicGraphStep)) - -u_M (starRingEnd ℂ w) ≤ δ₃ * s
        rw [hconj_step]
        exact ⟨by linarith only [hg.1], by linarith only [hg.2]⟩)
      (fun r θ hr1 hr2 hθ1 hθ2 => by
        set θ_pos := -θ + 2 * Real.pi
        obtain ⟨y, hy_dist, hy_lo, hy_hi⟩ := hpres_M r θ_pos hr1 hr2
          (by rw [hα'_eq] at hθ2; linarith only [hθ2])
          (by dsimp only [α_mid'] at hθ1; linarith only [hθ1])
        set z := spatialGraphProjection 0 1 (ctx.Y y)
        have hpol_conj : param_disk_minp_polar (r, θ_pos) = starRingEnd ℂ (param_disk_minp_polar (r, θ)) := by
          unfold param_disk_minp_polar; dsimp only [θ_pos]
          rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
          have h1 : (((-θ + 2 * Real.pi : ℝ) : ℂ) * I) = (-(θ : ℂ) * I) + (2 * Real.pi * I) := by
            push_cast; ring
          rw [h1, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]; simp
        have hrot_dist : ‖spatialGraphProjection 0 1 (ctx.rotX0.Y y) - param_disk_minp_polar (r, θ)‖ < r / 128 := by
          change ‖spatialGraphProjection 0 1 (cm1RotX0Cart (ctx.Y y)) - param_disk_minp_polar (r, θ)‖ < r / 128
          rw [cm1RotX0Cart_proj]
          have : starRingEnd ℂ z - param_disk_minp_polar (r, θ) =
              starRingEnd ℂ (z - param_disk_minp_polar (r, θ_pos)) := by
            rw [map_sub, hpol_conj, Complex.conj_conj]
          rw [this, Complex.norm_conj]; exact hy_dist
        set q := z * Complex.exp (-((θ_pos : ℂ) * I))
        have hq_re : 0 < q.re := by
          have hrot_pol : param_disk_minp_polar (r, θ_pos) * Complex.exp (-((θ_pos : ℂ) * I)) = (r : ℂ) := by
            unfold param_disk_minp_polar; rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
          have hd : ‖q - (r : ℂ)‖ < r / 128 := by
            rw [← hrot_pol, ← sub_mul, spacer_norm_rot]; exact hy_dist
          have hre_d := (Complex.abs_re_le_norm (q - (r : ℂ))).trans_lt hd
          simp only [sub_re, ofReal_re] at hre_d
          linarith only [(abs_lt.mp hre_d).1, hr1, hs]
        have hcq_eq : starRingEnd ℂ z * Complex.exp (-((θ : ℂ) * I)) = starRingEnd ℂ q := by
          dsimp only [q, θ_pos]; rw [map_mul, ← Complex.exp_conj]
          congr 1
          have h1 : starRingEnd ℂ (-(((-θ + 2 * Real.pi : ℝ) : ℂ) * I)) =
              (-(θ : ℂ) * I) + (2 * Real.pi * I) := by
            rw [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
          rw [h1, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]; congr 1; ring
        have hlog_conj_eq : starRingEnd ℂ (cm1SectorLog θ (starRingEnd ℂ z)) =
            cm1SectorLog θ_pos z - logarithmicGraphStep := by
          unfold cm1SectorLog
          rw [hcq_eq, cm1II38_log_conj_of_re_pos hq_re]
          change starRingEnd ℂ (starRingEnd ℂ (Complex.log q) + (θ : ℂ) * I) =
            Complex.log q + (θ_pos : ℂ) * I - logarithmicGraphStep
          rw [map_add, Complex.conj_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
          dsimp only [θ_pos, logarithmicGraphStep]; push_cast; ring
        have hlog_sub_eq : starRingEnd ℂ (cm1SectorLog θ (starRingEnd ℂ z) - logarithmicGraphStep) =
            cm1SectorLog θ_pos z := by
          rw [map_sub, hlog_conj_eq]
          have : starRingEnd ℂ logarithmicGraphStep = -logarithmicGraphStep := by
            unfold logarithmicGraphStep; apply Complex.ext <;> simp
          rw [this]; ring
        refine ⟨y, hrot_dist, ?_, ?_⟩
        · change -u_M (starRingEnd ℂ (cm1SectorLog θ (spatialGraphProjection 0 1 (cm1RotX0Cart (ctx.Y y))) -
            logarithmicGraphStep)) < cm1RotX0Cart (ctx.Y y) 2
          rw [cm1RotX0Cart_proj, hlog_sub_eq]
          change -u_M (cm1SectorLog θ_pos z) < -(ctx.Y y 2); linarith only [hy_hi]
        · change cm1RotX0Cart (ctx.Y y) 2 <
            -u_M (starRingEnd ℂ (cm1SectorLog θ (spatialGraphProjection 0 1 (cm1RotX0Cart (ctx.Y y)))))
          rw [cm1RotX0Cart_proj, hlog_conj_eq]
          change -(ctx.Y y 2) < -u_M (cm1SectorLog θ_pos z - logarithmicGraphStep); linarith only [hy_lo])
  -- 3. Unrotate `(Ψ_dn', u_dn')` back to `ctx` on `(-N_tot π - 11/32, α_mid + 3π)` and paste!
  obtain ⟨hcont_dn, hprops_dn⟩ := cm1II38_conj_lift_from_rotX0 ctx hcont_dn'
    (fun w hw => (hprops_dn' w hw).1) (fun w hw => (hprops_dn' w hw).2.1)
    (fun w hw => (hprops_dn' w hw).2.2.1) (fun w hw => (hprops_dn' w hw).2.2.2.1)
    (fun w hw => (hprops_dn' w hw).2.2.2.2.1) (fun w hw => (hprops_dn' w hw).2.2.2.2.2)
  let Ψ_dn : ℂ → barrierRegularLocus ctx.Q := fun w => ctx.rotX0Unlift (Ψ_dn' (starRingEnd ℂ w))
  let u_dn : ℂ → ℝ := fun w => -u_dn' (starRingEnd ℂ w)
  have hband_dn : cm1LogBand ((205 / 100 : ℝ) * s) ((29 / 10 : ℝ) * s)
      (-((N_tot : ℝ) * Real.pi + 11 / 32)) (-α_mid') =
      cm1LogBand ((205 / 100 : ℝ) * s) ((29 / 10 : ℝ) * s)
        (-((N_tot : ℝ) * Real.pi) - 11 / 32) (α_mid + 3 * Real.pi) := by
    dsimp only [α_mid']; congr 1 <;> ring
  rw [hband_dn] at hcont_dn hprops_dn
  set B_up := cm1LogBand ((205 / 100 : ℝ) * s) ((29 / 10 : ℝ) * s) α_mid ((N_tot : ℝ) * Real.pi + 11 / 32)
  set B_dn := cm1LogBand ((205 / 100 : ℝ) * s) ((29 / 10 : ℝ) * s)
    (-((N_tot : ℝ) * Real.pi) - 11 / 32) (α_mid + 3 * Real.pi)
  have hagree_dnM : ∀ w ∈ cm1LogBand ((205 / 100 : ℝ) * s) ((29 / 10 : ℝ) * s) α_mid (α_mid + 3 * Real.pi),
      Ψ_dn w = Ψ_M w ∧ u_dn w = u_M w := by
    intro w hw
    have hcw : starRingEnd ℂ w ∈ cm1LogBand ((205 / 100 : ℝ) * s) ((29 / 10 : ℝ) * s) α_mid' (α_mid' + 3 * Real.pi) :=
      ⟨by simpa using hw.1, by simpa using hw.2.1,
        by simp only [conj_im]; dsimp only [α_mid']; linarith only [hw.2.2.2],
        by simp only [conj_im]; rw [hα'_eq]; linarith only [hw.2.2.1]⟩
    have h1 := hagree_dn'M (starRingEnd ℂ w) hcw
    exact ⟨by dsimp only [Ψ_dn]; rw [h1.1]; exact Subtype.ext (by simp [CM1SpacerDiskContext.rotX0Unlift,
        CM1SpacerDiskContext.rotX0Lift]),
      by dsimp only [u_dn]; rw [h1.2]; simp⟩
  have hagree_ud : EqOn Ψ_up Ψ_dn (B_up ∩ B_dn) := by
    rintro w ⟨hwu, hwd⟩
    have hM : w ∈ cm1LogBand ((205 / 100 : ℝ) * s) ((29 / 10 : ℝ) * s) α_mid (α_mid + 3 * Real.pi) :=
      ⟨hwu.1, hwu.2.1, hwu.2.2.1, hwd.2.2.2⟩
    rw [(hagree_upM w hM).1, (hagree_dnM w hM).1]
  obtain ⟨Ψ_pass, u_pass, hΨ_up, hΨ_dn, hu_up, hu_dn, hcont_pass, hgr_pass, hsm_pass, hmin_pass⟩ :=
    cm1_spacer_paste_open_lifts ctx (cm1LogBand_isOpen _ _ _ _) (cm1LogBand_isOpen _ _ _ _)
      hcont_up hcont_dn (fun w hw => (hprops_up w hw).1) (fun w hw => (hprops_dn w hw).1)
      (fun w hw => (hprops_up w hw).2.1) (fun w hw => (hprops_dn w hw).2.1)
      (fun w hw => (hprops_up w hw).2.2.1) (fun w hw => (hprops_dn w hw).2.2.1) hagree_ud
  set B_full := cm1LogBand ((205 / 100 : ℝ) * s) ((29 / 10 : ℝ) * s)
    (-((N_tot : ℝ) * Real.pi) - 11 / 32) ((N_tot : ℝ) * Real.pi + 11 / 32)
  have hfull_eq : B_full ⊆ B_up ∪ B_dn := fun w hw => by
    by_cases hgt : α_mid < w.im
    · exact Or.inl ⟨hw.1, hw.2.1, hgt, hw.2.2.2⟩
    · exact Or.inr ⟨hw.1, hw.2.1, hw.2.2.1, by linarith only [hgt, Real.pi_pos]⟩
  refine ⟨Ψ_pass, u_pass, hcont_pass.mono hfull_eq, ?_, ?_, ?_, ?_⟩
  · intro w hw; have hmem := hfull_eq hw
    refine ⟨hgr_pass w hmem, hsm_pass w hmem, hmin_pass w hmem, ?_, ?_, ?_⟩
    · intro d
      rcases hmem with hwu | hwd
      · have hgerm : u_pass =ᶠ[𝓝 w] u_up :=
          Filter.eventually_of_mem ((cm1LogBand_isOpen _ _ _ _).mem_nhds hwu) hu_up
        rw [hgerm.fderiv_eq]; exact (hprops_up w hwu).2.2.2.1 d
      · have hgerm : u_pass =ᶠ[𝓝 w] u_dn :=
          Filter.eventually_of_mem ((cm1LogBand_isOpen _ _ _ _).mem_nhds hwd) hu_dn
        rw [hgerm.fderiv_eq]; exact (hprops_dn w hwd).2.2.2.1 d
    · rcases hmem with hwu | hwd
      · rw [hu_up hwu]; exact (hprops_up w hwu).2.2.2.2.1
      · rw [hu_dn hwd]; exact (hprops_dn w hwd).2.2.2.2.1
    · rcases hmem with hwu | hwd
      · rw [hΨ_up hwu]; exact (hprops_up w hwu).2.2.2.2.2
      · rw [hΨ_dn hwd]; exact (hprops_dn w hwd).2.2.2.2.2
  · intro w hw
    have hwu : w ∈ B_up := ⟨hw.1, hw.2.1, hw.2.2.1, lt_of_lt_of_le hw.2.2.2 (by linarith only [hα_hi])⟩
    rw [hΨ_up hwu, hu_up hwu]; exact hagree_upM w hw
  · -- Agreement with `Ψ_g` on `((205/100)*s, R_cur) × (-N_tot π - 1/4, N_tot π + 1/4)` via `cm1_spacer_logBand_lift_eqOn`
    set D_ov := cm1LogBand ((205 / 100 : ℝ) * s) R_cur
      (-((N_tot : ℝ) * Real.pi) - 1 / 4) ((N_tot : ℝ) * Real.pi + 1 / 4)
    have hDov_full : D_ov ⊆ B_full := fun w hw =>
      ⟨hw.1, hw.2.1.trans (Real.log_lt_log (by linarith only [h2sR, hs]) hR_lt),
        by linarith only [hw.2.2.1], by linarith only [hw.2.2.2]⟩
    have hDov_g : D_ov ⊆ cm1LogBand r₂ R_cur (-((N_tot : ℝ) * Real.pi) - 1 / 4) ((N_tot : ℝ) * Real.pi + 1 / 4) :=
      fun w hw => ⟨lt_trans (Real.log_lt_log hr₂ (by linarith only [h4r₂, hs])) hw.1, hw.2⟩
    set w_anc : ℂ := (Real.log ((207 / 100 : ℝ) * s) : ℂ) + ((α_mid + Real.pi : ℝ) : ℂ) * I
    have hwanc_re : w_anc.re = Real.log ((207 / 100 : ℝ) * s) := by simp [w_anc]
    have hwanc_im : w_anc.im = α_mid + Real.pi := by simp [w_anc]
    have hwanc_Dov : w_anc ∈ D_ov :=
      ⟨by rw [hwanc_re]; exact Real.log_lt_log (by positivity) (by linarith only [hs]),
        by rw [hwanc_re]; exact Real.log_lt_log (by positivity) (by linarith only [h2sR, hs]),
        by rw [hwanc_im]; linarith only [hα_lo, Real.pi_pos],
        by rw [hwanc_im]; linarith only [hα_hi, Real.pi_pos]⟩
    have hwanc_M : w_anc ∈ cm1LogBand ((205 / 100 : ℝ) * s) ((29 / 10 : ℝ) * s) α_mid (α_mid + 3 * Real.pi) :=
      ⟨hwanc_Dov.1, (hDov_full hwanc_Dov).2.1, by rw [hwanc_im]; linarith only [Real.pi_pos],
        by rw [hwanc_im]; linarith only [Real.pi_pos]⟩
    have hEq_ov : EqOn Ψ_pass Ψ_g D_ov :=
      cm1_spacer_logBand_lift_eqOn ctx (hcont_pass.mono (hDov_full.trans hfull_eq)) (hcont_g.mono hDov_g)
        (fun w hw => by rw [hgr_pass w (hfull_eq (hDov_full hw))]; apply Complex.ext <;> simp [spatialGraphProjection, logarithmicGraph])
        (fun w hw => by rw [hgr_g w (hDov_g hw)]; apply Complex.ext <;> simp [spatialGraphProjection, logarithmicGraph])
        (fun w hw => by
          rcases hfull_eq (hDov_full hw) with hwu | hwd
          · rw [hΨ_up hwu]; exact (hprops_up w hwu).2.2.2.2.2
          · rw [hΨ_dn hwd]; exact (hprops_dn w hwd).2.2.2.2.2)
        hwanc_Dov (by
          have hwu : w_anc ∈ B_up := ⟨hwanc_M.1, hwanc_M.2.1, hwanc_M.2.2.1,
            lt_of_lt_of_le hwanc_M.2.2.2 (by linarith only [hα_hi])⟩
          rw [hΨ_up hwu, (hagree_upM w_anc hwanc_M).1]
          exact hagree_Mg w_anc ⟨(hDov_g hwanc_Dov).1, hwanc_Dov.2.1, hwanc_M.2.2⟩)
    intro w hw
    have hΨe := hEq_ov hw
    refine ⟨hΨe, ?_⟩
    have hg1 := hgr_pass w (hfull_eq (hDov_full hw))
    have hg2 := hgr_g w (hDov_g hw)
    rw [hΨe] at hg1
    simpa [logarithmicGraph] using congrFun (hg1.symm.trans hg2) 2
  · -- Ordering & gap on `B_full`
    intro w hw hw'
    have him_step : (w + logarithmicGraphStep).im = w.im + 2 * Real.pi := by simp [logarithmicGraphStep]
    by_cases hgt : α_mid < w.im
    · have hwu : w ∈ B_up := ⟨hw.1, hw.2.1, hgt, hw.2.2.2⟩
      have hwu' : w + logarithmicGraphStep ∈ B_up :=
        ⟨hw'.1, hw'.2.1, by rw [him_step]; linarith only [hgt, Real.pi_pos], hw'.2.2.2⟩
      rw [hu_up hwu, hu_up hwu']; exact hgap_up w hwu hwu'
    · push Not at hgt
      have hwd : w ∈ B_dn := ⟨hw.1, hw.2.1, hw.2.2.1, by linarith only [hgt, Real.pi_pos]⟩
      have hwd' : w + logarithmicGraphStep ∈ B_dn :=
        ⟨hw'.1, hw'.2.1, by rw [him_step]; linarith only [hw.2.2.1, Real.pi_pos],
          by rw [him_step]; linarith only [hgt, Real.pi_pos]⟩
      rw [hu_dn hwd, hu_dn hwd']
      set w' := starRingEnd ℂ (w + logarithmicGraphStep)
      have hstep : w' + logarithmicGraphStep = starRingEnd ℂ w := by
        dsimp only [w', logarithmicGraphStep]; apply Complex.ext <;> simp
      have hw'_in : w' ∈ cm1LogBand ((205 / 100 : ℝ) * s) ((29 / 10 : ℝ) * s)
          α_mid' ((N_tot : ℝ) * Real.pi + 11 / 32) :=
        ⟨by simpa [w'] using hw'.1, by simpa [w'] using hw'.2.1,
          by simp only [w', conj_im]; dsimp only [α_mid']; linarith only [hwd'.2.2.2],
          by simp only [w', conj_im]; linarith only [hwd'.2.2.1]⟩
      have hw's_in : w' + logarithmicGraphStep ∈ cm1LogBand ((205 / 100 : ℝ) * s) ((29 / 10 : ℝ) * s)
          α_mid' ((N_tot : ℝ) * Real.pi + 11 / 32) := by
        rw [hstep]
        exact ⟨by simpa using hw.1, by simpa using hw.2.1,
          by simp only [conj_im]; dsimp only [α_mid']; linarith only [hwd.2.2.2],
          by simp only [conj_im]; linarith only [hwd.2.2.1]⟩
      have hg := hgap_dn' w' hw'_in hw's_in
      rw [hstep] at hg
      dsimp only [u_dn]
      exact ⟨by linarith only [hg.1], by linarith only [hg.2]⟩

/-! ## 3. Full two-pass CM I Lemma II.3.8-R1 advance (`cm1_spacer_lemmaII38_advance`) -/

/-- **Node H7 Complete — CM I Lemma II.3.8-R1 multi-sheet advance (`R₂ → (3/2) R₂`)**:
Composes Pass 1 (`s₁ = (44 / 100) R₂`) and Pass 2 (`s₂ = (56 / 100) R₂`), glues with `(Ψ_g, u_g)`
on `(r₂, R₂)`, and applies `cm1_spacer_logBand_curvature_of_slope` at radius `R₂ / 25` to advance
the entire `N_tot`-sheet multigraph from `R₂` to `(3 / 2) R₂` on `(-N_tot π - 1/4, N_tot π + 1/4)`
with zero angular shrinkage and zero constant degradation. -/
theorem cm1_spacer_lemmaII38_advance
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M)
    {N_tot : ℕ} (hN_tot : 1 ≤ N_tot) (oddN : Odd N_tot)
    {r₂ R₂ r_E α_mid δ₃ τ_known Mh_base Mh_wall : ℝ}
    (hr₂ : 0 < r₂) (h10r₂ : 10 * r₂ < R₂)
    (haBound : ctx.a_slab < (44 / 100 : ℝ) * R₂)
    (hα_lo : -((N_tot : ℝ) * Real.pi) ≤ α_mid)
    (hα_hi : α_mid + 3 * Real.pi ≤ (N_tot : ℝ) * Real.pi)
    (hδ0 : 0 ≤ δ₃) (hδ_le : δ₃ ≤ spacerDelta2 (cm1II38C3 N_tot))
    (hτ0 : 0 ≤ τ_known) (hτ_le : τ_known ≤ 1 / 10 ^ 6)
    (hMh0 : 0 ≤ Mh_base) (hMh_le : Mh_base + cm1II38C3 N_tot * δ₃ * R₂ ≤ Mh_wall)
    (hRf : 2 * R₂ + Mh_wall + cm1II38C3 N_tot * δ₃ * R₂ < ctx.Rf)
    {Ψ_g : ℂ → barrierRegularLocus ctx.Q} {u_g : ℂ → ℝ}
    (hcont_g : ContinuousOn Ψ_g (cm1LogBand r₂ R₂ (-((N_tot : ℝ) * Real.pi) - 1 / 4) ((N_tot : ℝ) * Real.pi + 1 / 4)))
    (hgr_g : ∀ w ∈ cm1LogBand r₂ R₂ (-((N_tot : ℝ) * Real.pi) - 1 / 4) ((N_tot : ℝ) * Real.pi + 1 / 4),
      regularLocusCartesian ctx.Q (Ψ_g w) = logarithmicGraph u_g w)
    (hsm_g : ∀ w ∈ cm1LogBand r₂ R₂ (-((N_tot : ℝ) * Real.pi) - 1 / 4) ((N_tot : ℝ) * Real.pi + 1 / 4),
      ContDiffAt ℝ ∞ u_g w)
    (hmin_g : ∀ w ∈ cm1LogBand r₂ R₂ (-((N_tot : ℝ) * Real.pi) - 1 / 4) ((N_tot : ℝ) * Real.pi + 1 / 4),
      coordinateMeanCurvature (logarithmicGraph u_g) w = 0)
    (hsl_g : ∀ w ∈ cm1LogBand r₂ R₂ (-((N_tot : ℝ) * Real.pi) - 1 / 4) ((N_tot : ℝ) * Real.pi + 1 / 4),
      ∀ d : ℂ, |fderiv ℝ u_g w d| ≤ spacerDeltaW * Real.exp w.re * ‖d‖)
    (hht_g : ∀ w ∈ cm1LogBand r₂ R₂ (-((N_tot : ℝ) * Real.pi) - 1 / 4) ((N_tot : ℝ) * Real.pi + 1 / 4),
      |u_g w| ≤ Mh_wall)
    (hloc_g : ∀ w ∈ cm1LogBand r₂ R₂ (-((N_tot : ℝ) * Real.pi) - 1 / 4) ((N_tot : ℝ) * Real.pi + 1 / 4),
      LocallyInjectiveAt (fun y => spatialGraphProjection 0 1 (regularLocusCartesian ctx.Q y)) (Ψ_g w))
    (hord_g : ∀ w ∈ cm1LogBand r₂ R₂ (-((N_tot : ℝ) * Real.pi) - 1 / 4) ((N_tot : ℝ) * Real.pi + 1 / 4),
      w + logarithmicGraphStep ∈ cm1LogBand r₂ R₂ (-((N_tot : ℝ) * Real.pi) - 1 / 4) ((N_tot : ℝ) * Real.pi + 1 / 4) →
      u_g w < u_g (w + logarithmicGraphStep))
    (hrE_pos : 0 < r_E) (hrE_le : r_E ≤ (4 / 10 : ℝ) * R₂)
    {w_η : ℂ} (hwη_re_lo : Real.log r₂ < w_η.re) (hwη_re_hi : w_η.re < Real.log r_E)
    (hwη_im_lo : -((N_tot : ℝ) * Real.pi) ≤ w_η.im) (hwη_im_hi : w_η.im ≤ (N_tot : ℝ) * Real.pi)
    (hesc : CM1SpacerEscape ctx r_E (Ψ_g w_η : ℂ))
    {Ψ_M : ℂ → barrierRegularLocus ctx.Q} {u_M : ℂ → ℝ}
    (hcont_M : ContinuousOn Ψ_M (cm1LogBand r₂ (2 * R₂) α_mid (α_mid + 3 * Real.pi)))
    (hgr_M : ∀ w ∈ cm1LogBand r₂ (2 * R₂) α_mid (α_mid + 3 * Real.pi),
      regularLocusCartesian ctx.Q (Ψ_M w) = logarithmicGraph u_M w)
    (hsm_M : ∀ w ∈ cm1LogBand r₂ (2 * R₂) α_mid (α_mid + 3 * Real.pi), ContDiffAt ℝ ∞ u_M w)
    (hmin_M : ∀ w ∈ cm1LogBand r₂ (2 * R₂) α_mid (α_mid + 3 * Real.pi),
      coordinateMeanCurvature (logarithmicGraph u_M) w = 0)
    (hsl_M : ∀ w ∈ cm1LogBand r₂ (2 * R₂) α_mid (α_mid + 3 * Real.pi),
      ∀ d : ℂ, |fderiv ℝ u_M w d| ≤ τ_known * Real.exp w.re * ‖d‖)
    (hht_M : ∀ w ∈ cm1LogBand r₂ (2 * R₂) α_mid (α_mid + 3 * Real.pi), |u_M w| ≤ Mh_base)
    (hagree_Mg : ∀ w ∈ cm1LogBand r₂ R₂ α_mid (α_mid + 3 * Real.pi), Ψ_M w = Ψ_g w)
    (hloc_M : ∀ w ∈ cm1LogBand r₂ (2 * R₂) α_mid (α_mid + 3 * Real.pi),
      LocallyInjectiveAt (fun y => spatialGraphProjection 0 1 (regularLocusCartesian ctx.Q y)) (Ψ_M w))
    (hgap_M : ∀ w ∈ cm1LogBand r₂ (2 * R₂) α_mid (α_mid + Real.pi),
      0 < u_M (w + logarithmicGraphStep) - u_M w ∧ u_M (w + logarithmicGraphStep) - u_M w ≤ δ₃ * ((44 / 100 : ℝ) * R₂))
    (hpres_M : ∀ (r θ : ℝ), (3 / 5 : ℝ) * R₂ ≤ r → r ≤ (3 / 2 : ℝ) * R₂ →
      α_mid + 2 * Real.pi + 1 / 4 ≤ θ → θ ≤ α_mid + 3 * Real.pi - 1 / 4 →
      ∃ y : M, ‖spatialGraphProjection 0 1 (ctx.Y y) - param_disk_minp_polar (r, θ)‖ < r / 128 ∧
        u_M (cm1SectorLog θ (spatialGraphProjection 0 1 (ctx.Y y)) - logarithmicGraphStep) < ctx.Y y 2 ∧
        ctx.Y y 2 < u_M (cm1SectorLog θ (spatialGraphProjection 0 1 (ctx.Y y)))) :
    let τ_sharp := τ_known + 4 * Real.sqrt (10 * (7 * 3072) * cm1II38C3 N_tot * δ₃)
    let C_step := (cm1II38Ceil N_tot) ^ (cm1II38KSteps N_tot * (cm1II38PStep + 1))
    let B_adv := cm1LogBand r₂ ((3 / 2 : ℝ) * R₂) (-((N_tot : ℝ) * Real.pi) - 1 / 4) ((N_tot : ℝ) * Real.pi + 1 / 4)
    ∃ (Ψ_adv : ℂ → barrierRegularLocus ctx.Q) (u_adv : ℂ → ℝ),
      ContinuousOn Ψ_adv B_adv ∧
      InjOn Ψ_adv B_adv ∧
      (∀ w ∈ B_adv,
        regularLocusCartesian ctx.Q (Ψ_adv w) = logarithmicGraph u_adv w ∧
        ContDiffAt ℝ ∞ u_adv w ∧
        coordinateMeanCurvature (logarithmicGraph u_adv) w = 0 ∧
        (∀ d : ℂ, |fderiv ℝ u_adv w d| ≤ spacerDeltaW * Real.exp w.re * ‖d‖) ∧
        |u_adv w| ≤ Mh_wall ∧
        LocallyInjectiveAt (fun y => spatialGraphProjection 0 1 (regularLocusCartesian ctx.Q y)) (Ψ_adv w)) ∧
      (∀ w ∈ cm1LogBand r₂ R₂ (-((N_tot : ℝ) * Real.pi) - 1 / 4) ((N_tot : ℝ) * Real.pi + 1 / 4),
        Ψ_adv w = Ψ_g w ∧ u_adv w = u_g w) ∧
      (∀ w ∈ cm1LogBand r₂ ((3 / 2 : ℝ) * R₂) α_mid (α_mid + 3 * Real.pi),
        Ψ_adv w = Ψ_M w ∧ u_adv w = u_M w) ∧
      (∀ w ∈ B_adv, w + logarithmicGraphStep ∈ B_adv → u_adv w < u_adv (w + logarithmicGraphStep)) ∧
      (∀ w ∈ cm1LogBand ((98 / 100 : ℝ) * R₂) ((3 / 2 : ℝ) * R₂)
          (-((N_tot : ℝ) * Real.pi) - 1 / 4) ((N_tot : ℝ) * Real.pi + 1 / 4),
        (∀ d : ℂ, |fderiv ℝ u_adv w d| ≤ τ_sharp * Real.exp w.re * ‖d‖) ∧
        Real.sqrt 2 * surfaceCurvatureScale (regularLocusCartesian ctx.Q) (Ψ_adv w) * Real.exp w.re ≤
          50000 * τ_sharp ∧
        (w + logarithmicGraphStep ∈ cm1LogBand ((98 / 100 : ℝ) * R₂) ((3 / 2 : ℝ) * R₂)
            (-((N_tot : ℝ) * Real.pi) - 1 / 4) ((N_tot : ℝ) * Real.pi + 1 / 4) →
          u_adv (w + logarithmicGraphStep) - u_adv w ≤ C_step * (δ₃ * R₂))) := by
  intro τ_sharp C_step B_adv
  have hR₂ : 0 < R₂ := by linarith only [hr₂, h10r₂]
  have hC3δ0 : 0 ≤ cm1II38C3 N_tot * δ₃ := mul_nonneg (cm1II38C3_pos hN_tot).le hδ0
  have hτ_sharp_le : τ_sharp ≤ spacerDeltaW := by
    have hCS : 1 ≤ universalStableCurvatureConstant := universalStableCurvatureConstant_ge_one
    have h1 : δ₃ ≤ (39 / 10 ^ 32 : ℝ) / (cm1II38C3 N_tot * universalStableCurvatureConstant) :=
      hδ_le.trans (min_le_right _ _)
    have hC3pos := cm1II38C3_pos hN_tot
    have hm := mul_le_mul_of_nonneg_left h1 hC3pos.le
    have hsimp : cm1II38C3 N_tot * ((39 / 10 ^ 32 : ℝ) /
        (cm1II38C3 N_tot * universalStableCurvatureConstant)) =
        (39 / 10 ^ 32 : ℝ) / universalStableCurvatureConstant := by
      field_simp [hC3pos.ne', (by linarith only [hCS] : universalStableCurvatureConstant ≠ 0)]
    have hdiv : (39 / 10 ^ 32 : ℝ) / universalStableCurvatureConstant ≤ 39 / 10 ^ 32 :=
      div_le_self (by norm_num) hCS
    have hbud := spacer_aposteriori_within_known_budget (s := 1) one_pos hτ_le
      (by simpa using (by linarith only [hm, hsimp, hdiv] : cm1II38C3 N_tot * δ₃ ≤ 39 / 10 ^ 32))
    have hsq_eq : 10 * (7 * 3072) * cm1II38C3 N_tot * δ₃ = 10 * (7 * 3072) * (cm1II38C3 N_tot * δ₃) / 1 := by ring
    dsimp only [τ_sharp]; rw [hsq_eq]; exact hbud
  -- Helper: injectivity and horizontal projection of `Ψ_g`
  have hinj_g : InjOn Ψ_g (cm1LogBand r₂ R₂ (-((N_tot : ℝ) * Real.pi) - 1 / 4) ((N_tot : ℝ) * Real.pi + 1 / 4)) :=
    cm1_spacer_injOn_of_strictOrder ctx hgr_g hord_g
  have hproj_g : ∀ w ∈ cm1LogBand r₂ R₂ (-((N_tot : ℝ) * Real.pi) - 1 / 4) ((N_tot : ℝ) * Real.pi + 1 / 4),
      spatialGraphProjection 0 1 (regularLocusCartesian ctx.Q (Ψ_g w)) = Complex.exp w := fun w hw => by
    rw [hgr_g w hw]; apply Complex.ext <;> simp [spatialGraphProjection, logarithmicGraph]
  -- Pass 1: `s₁ = (44 / 100) * R₂` advances `R₂ → 1.276 * R₂`
  set s₁ : ℝ := (44 / 100 : ℝ) * R₂
  have hs₁_pos : 0 < s₁ := by dsimp only [s₁]; positivity
  have hN_ang : -((N_tot : ℝ) * Real.pi) < (N_tot : ℝ) * Real.pi := by
    have : (1 : ℝ) ≤ (N_tot : ℝ) := by exact_mod_cast hN_tot
    nlinarith only [this, Real.pi_pos]
  let φstrip₁ : ℝ × ℝ → ℂ := fun p => (Ψ_g ((Real.log p.1 : ℂ) + (p.2 : ℂ) * I) : ℂ)
  have strip₁ := cm1_spacer_strip_of_lift (r_a := (39 / 40 : ℝ) * s₁) (r_b := 2 * s₁)
    ctx hr₂ (by dsimp only [s₁]; linarith only [h10r₂, hR₂])
    (by linarith only [hs₁_pos]) (by dsimp only [s₁]; linarith only [hR₂]) hN_ang
    hcont_g hinj_g hproj_g hloc_g
  have eta₁ : param_disk_recov_escape ctx.F ctx.Near ((39 / 40 : ℝ) * s₁)
      (φstrip₁ ((39 / 40 : ℝ) * s₁, w_η.im)) :=
    cm1_spacer_escape_extend_radial ctx hr₂ hcont_g hproj_g hrE_pos
      (by dsimp only [s₁]; linarith only [hrE_le, hR₂]) (by dsimp only [s₁]; linarith only [hR₂])
      hwη_re_lo hwη_re_hi (by linarith only [hwη_im_lo]) (by linarith only [hwη_im_hi]) hesc
  have hsub_M1 : cm1LogBand r₂ (3 * s₁) α_mid (α_mid + 3 * Real.pi) ⊆
      cm1LogBand r₂ (2 * R₂) α_mid (α_mid + 3 * Real.pi) := fun w hw =>
    ⟨hw.1, hw.2.1.trans (Real.log_lt_log (by positivity) (by dsimp only [s₁]; linarith only [hR₂])), hw.2.2⟩
  obtain ⟨Ψ_p1, u_p1, hcont_p1, hprops_p1, hagree_p1M, hagree_p1g, hgap_p1⟩ :=
    cm1_spacer_single_pass ctx hN_tot oddN hr₂
      (by dsimp only [s₁]; linarith only [h10r₂, hR₂])
      (by dsimp only [s₁]; linarith only [hR₂]) (by dsimp only [s₁]; linarith only [hR₂])
      haBound hα_lo hα_hi hδ0 hδ_le hτ0 hτ_le hMh0
      (by dsimp only [s₁]; nlinarith only [hMh_le, hC3δ0, hR₂])
      (by dsimp only [s₁]; nlinarith only [hRf, hC3δ0, hR₂])
      strip₁ ⟨hwη_im_lo, hwη_im_hi⟩ eta₁ hcont_g hgr_g hsm_g hmin_g hsl_g hht_g hloc_g
      (fun w hw hr1 _ _ _ => by
        have hpos : 0 < Real.exp w.re := Real.exp_pos w.re
        dsimp only [φstrip₁]
        have heq : (Real.log (Real.exp w.re) : ℂ) + (w.im : ℂ) * I = w := by
          rw [Real.log_exp]; exact Complex.re_add_im w
        rw [heq])
      (hcont_M.mono hsub_M1) (fun w hw => hgr_M w (hsub_M1 hw))
      (fun w hw => hsm_M w (hsub_M1 hw)) (fun w hw => hmin_M w (hsub_M1 hw))
      (fun w hw => hsl_M w (hsub_M1 hw)) (fun w hw => hht_M w (hsub_M1 hw))
      hagree_Mg (fun w hw => hloc_M w (hsub_M1 hw))
      (fun w hw => hgap_M w ⟨hw.1, hw.2.1.trans (Real.log_lt_log (by positivity)
        (by dsimp only [s₁]; linarith only [hR₂])), hw.2.2⟩)
      (fun r θ hr1 hr2 => hpres_M r θ (by dsimp only [s₁] at hr1; linarith only [hr1, hR₂])
        (by dsimp only [s₁] at hr2; linarith only [hr2, hR₂]))
  -- Paste `Ψ_g` on `(r₂, R₂)` and `Ψ_p1` on `((205/100)*s₁, (29/10)*s₁)` into `(Ψ_mid, u_mid)` on `(r₂, (29/10)*s₁)`
  set R_mid := (29 / 10 : ℝ) * s₁
  set B_g := cm1LogBand r₂ R₂ (-((N_tot : ℝ) * Real.pi) - 1 / 4) ((N_tot : ℝ) * Real.pi + 1 / 4)
  set B_p1_sub := cm1LogBand ((205 / 100 : ℝ) * s₁) R_mid
    (-((N_tot : ℝ) * Real.pi) - 1 / 4) ((N_tot : ℝ) * Real.pi + 1 / 4)
  have hBp1_sub : B_p1_sub ⊆ cm1LogBand ((205 / 100 : ℝ) * s₁) ((29 / 10 : ℝ) * s₁)
      (-((N_tot : ℝ) * Real.pi) - 11 / 32) ((N_tot : ℝ) * Real.pi + 11 / 32) := fun w hw =>
    ⟨hw.1, hw.2.1, by linarith only [hw.2.2.1], by linarith only [hw.2.2.2]⟩
  obtain ⟨Ψ_mid, u_mid, hΨmid_g, hΨmid_p1, humid_g, humid_p1, hcont_mid, hgr_mid, hsm_mid, hmin_mid⟩ :=
    cm1_spacer_paste_open_lifts ctx (cm1LogBand_isOpen _ _ _ _) (cm1LogBand_isOpen _ _ _ _)
      hcont_g (hcont_p1.mono hBp1_sub) hgr_g (fun w hw => (hprops_p1 w (hBp1_sub hw)).1)
      hsm_g (fun w hw => (hprops_p1 w (hBp1_sub hw)).2.1)
      hmin_g (fun w hw => (hprops_p1 w (hBp1_sub hw)).2.2.1)
      (fun w ⟨hwg, hwp⟩ => (hagree_p1g w ⟨hwp.1, hwg.2.1, hwg.2.2⟩).1.symm)
  set B_mid := cm1LogBand r₂ R_mid (-((N_tot : ℝ) * Real.pi) - 1 / 4) ((N_tot : ℝ) * Real.pi + 1 / 4)
  have hBmid_cov : B_mid ⊆ B_g ∪ B_p1_sub := fun w hw => by
    by_cases hr : w.re < Real.log R₂
    · exact Or.inl ⟨hw.1, hr, hw.2.2⟩
    · exact Or.inr ⟨lt_of_lt_of_le (Real.log_lt_log (by positivity)
        (by dsimp only [s₁]; linarith only [hR₂])) (not_lt.mp hr), hw.2.1, hw.2.2⟩
  have hord_mid : ∀ w ∈ B_mid, w + logarithmicGraphStep ∈ B_mid → u_mid w < u_mid (w + logarithmicGraphStep) := by
    intro w hw hw'
    have hre : (w + logarithmicGraphStep).re = w.re := by simp [logarithmicGraphStep]
    rcases hBmid_cov hw with hwg | hwp
    · have hwg' : w + logarithmicGraphStep ∈ B_g := ⟨hw'.1, by rw [hre]; exact hwg.2.1, hw'.2.2⟩
      rw [humid_g hwg, humid_g hwg']; exact hord_g w hwg hwg'
    · have hwp' : w + logarithmicGraphStep ∈ B_p1_sub := ⟨by rw [hre]; exact hwp.1, hw'.2.1, hw'.2.2⟩
      rw [humid_p1 hwp, humid_p1 hwp']
      have hg := hgap_p1 w (hBp1_sub hwp) (hBp1_sub hwp'); linarith only [hg.1]
  have hinj_mid : InjOn Ψ_mid B_mid :=
    cm1_spacer_injOn_of_strictOrder ctx (fun w hw => hgr_mid w (hBmid_cov hw)) hord_mid
  have hloc_mid : ∀ w ∈ B_mid,
      LocallyInjectiveAt (fun y => spatialGraphProjection 0 1 (regularLocusCartesian ctx.Q y)) (Ψ_mid w) := fun w hw => by
    rcases hBmid_cov hw with hwg | hwp
    · rw [hΨmid_g hwg]; exact hloc_g w hwg
    · rw [hΨmid_p1 hwp]; exact (hprops_p1 w (hBp1_sub hwp)).2.2.2.2.2
  have hproj_mid : ∀ w ∈ B_mid,
      spatialGraphProjection 0 1 (regularLocusCartesian ctx.Q (Ψ_mid w)) = Complex.exp w := fun w hw => by
    rw [hgr_mid w (hBmid_cov hw)]; apply Complex.ext <;> simp [spatialGraphProjection, logarithmicGraph]
  -- Pass 2: `s₂ = (56 / 100) * R₂` advances `R_mid = 1.276 * R₂ → 1.624 * R₂`
  set s₂ : ℝ := (56 / 100 : ℝ) * R₂
  have hs₂_pos : 0 < s₂ := by dsimp only [s₂]; positivity
  let φstrip₂ : ℝ × ℝ → ℂ := fun p => (Ψ_mid ((Real.log p.1 : ℂ) + (p.2 : ℂ) * I) : ℂ)
  have strip₂ := cm1_spacer_strip_of_lift (r_a := (39 / 40 : ℝ) * s₂) (r_b := 2 * s₂)
    ctx hr₂ (by dsimp only [s₂]; linarith only [h10r₂, hR₂])
    (by linarith only [hs₂_pos]) (by dsimp only [s₂, R_mid, s₁]; linarith only [hR₂]) hN_ang
    (hcont_mid.mono hBmid_cov) hinj_mid hproj_mid hloc_mid
  have eta₂ : param_disk_recov_escape ctx.F ctx.Near ((39 / 40 : ℝ) * s₂)
      (φstrip₂ ((39 / 40 : ℝ) * s₂, w_η.im)) :=
    cm1_spacer_escape_extend_radial ctx hr₂ (hcont_mid.mono hBmid_cov) hproj_mid hrE_pos
      (by dsimp only [s₂]; linarith only [hrE_le, hR₂])
      (by dsimp only [s₂, R_mid, s₁]; linarith only [hR₂])
      hwη_re_lo hwη_re_hi (by linarith only [hwη_im_lo]) (by linarith only [hwη_im_hi])
      (by
        have hwη_g : w_η ∈ B_g := ⟨hwη_re_lo, hwη_re_hi.trans (Real.log_lt_log hrE_pos
          (by linarith only [hrE_le, hR₂])), by linarith only [hwη_im_lo], by linarith only [hwη_im_hi]⟩
        rwa [hΨmid_g hwη_g])
  have hsub_M2 : cm1LogBand r₂ (3 * s₂) α_mid (α_mid + 3 * Real.pi) ⊆
      cm1LogBand r₂ (2 * R₂) α_mid (α_mid + 3 * Real.pi) := fun w hw =>
    ⟨hw.1, hw.2.1.trans (Real.log_lt_log (by positivity) (by dsimp only [s₂]; linarith only [hR₂])), hw.2.2⟩
  obtain ⟨Ψ_p2, u_p2, hcont_p2, hprops_p2, hagree_p2M, hagree_p2mid, hgap_p2⟩ :=
    cm1_spacer_single_pass (Mh_wall := Mh_wall) ctx hN_tot oddN hr₂
      (by dsimp only [s₂]; linarith only [h10r₂, hR₂])
      (by dsimp only [s₂, R_mid, s₁]; linarith only [hR₂])
      (by dsimp only [s₂, R_mid, s₁]; linarith only [hR₂])
      (by dsimp only [s₂]; dsimp only [s₁] at haBound; linarith only [haBound, hR₂])
      hα_lo hα_hi hδ0 hδ_le hτ0 hτ_le hMh0
      (by
        have hm := mul_le_mul_of_nonneg_left (by dsimp only [s₂]; linarith only [hR₂] : s₂ ≤ R₂) hC3δ0
        linarith only [hMh_le, hm])
      (by
        have hm := mul_le_mul_of_nonneg_left (by dsimp only [s₂]; linarith only [hR₂] : s₂ ≤ R₂) hC3δ0
        dsimp only [s₂] at hm ⊢; linarith only [hRf, hm, hR₂])
      strip₂ ⟨hwη_im_lo, hwη_im_hi⟩ eta₂
      (hcont_mid.mono hBmid_cov) (fun w hw => hgr_mid w (hBmid_cov hw))
      (fun w hw => hsm_mid w (hBmid_cov hw)) (fun w hw => hmin_mid w (hBmid_cov hw))
      (fun w hw d => by
        rcases hBmid_cov hw with hwg | hwp
        · have hgerm : u_mid =ᶠ[𝓝 w] u_g := Filter.eventually_of_mem ((cm1LogBand_isOpen _ _ _ _).mem_nhds hwg) humid_g
          rw [hgerm.fderiv_eq]; exact hsl_g w hwg d
        · have hgerm : u_mid =ᶠ[𝓝 w] u_p1 := Filter.eventually_of_mem ((cm1LogBand_isOpen _ _ _ _).mem_nhds hwp) humid_p1
          rw [hgerm.fderiv_eq]
          exact ((hprops_p1 w (hBp1_sub hwp)).2.2.2.1 d).trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hτ_sharp_le (Real.exp_pos _).le) (norm_nonneg d)))
      (fun w hw => by
        rcases hBmid_cov hw with hwg | hwp
        · rw [humid_g hwg]; exact hht_g w hwg
        · rw [humid_p1 hwp]; exact (hprops_p1 w (hBp1_sub hwp)).2.2.2.2.1)
      hloc_mid
      (fun w _ _ _ _ _ => by
        dsimp only [φstrip₂]
        have heq : (Real.log (Real.exp w.re) : ℂ) + (w.im : ℂ) * I = w := by rw [Real.log_exp]; exact Complex.re_add_im w
        rw [heq])
      (hcont_M.mono hsub_M2) (fun w hw => hgr_M w (hsub_M2 hw))
      (fun w hw => hsm_M w (hsub_M2 hw)) (fun w hw => hmin_M w (hsub_M2 hw))
      (fun w hw => hsl_M w (hsub_M2 hw)) (fun w hw => hht_M w (hsub_M2 hw))
      (fun w hw => by
        have hw_mid : w ∈ B_mid := ⟨hw.1, hw.2.1, by linarith only [hα_lo, hw.2.2.1], by linarith only [hα_hi, hw.2.2.2]⟩
        rcases hBmid_cov hw_mid with hwg | hwp
        · rw [hΨmid_g hwg]; exact hagree_Mg w ⟨hw.1, hwg.2.1, hw.2.2⟩
        · rw [hΨmid_p1 hwp, (hagree_p1M w ⟨hwp.1, hw.2.1, hw.2.2⟩).1])
      (fun w hw => hloc_M w (hsub_M2 hw))
      (fun w hw => by
        have hg := hgap_M w ⟨hw.1, hw.2.1.trans (Real.log_lt_log (by positivity)
          (by dsimp only [s₂]; linarith only [hR₂])), hw.2.2⟩
        exact ⟨hg.1, hg.2.trans (by dsimp only [s₁] at hg ⊢; dsimp only [s₂]; nlinarith only [hδ0, hR₂])⟩)
      (fun r θ hr1 hr2 => hpres_M r θ (by dsimp only [s₂] at hr1; linarith only [hr1, hR₂])
        (by dsimp only [s₂] at hr2; linarith only [hr2, hR₂]))
  -- Paste `Ψ_p1` and `Ψ_p2` on the FULL outer annulus `(0.902 R₂, 1.624 R₂) × (-N_tot π - 11/32, N_tot π + 11/32)`!
  set B_p1 := cm1LogBand ((205 / 100 : ℝ) * s₁) R_mid
    (-((N_tot : ℝ) * Real.pi) - 11 / 32) ((N_tot : ℝ) * Real.pi + 11 / 32)
  set B_p2 := cm1LogBand ((205 / 100 : ℝ) * s₂) ((29 / 10 : ℝ) * s₂)
    (-((N_tot : ℝ) * Real.pi) - 11 / 32) ((N_tot : ℝ) * Real.pi + 11 / 32)
  have hp12_agree : EqOn Ψ_p1 Ψ_p2 (B_p1 ∩ B_p2) := by
    set D := cm1LogBand ((205 / 100 : ℝ) * s₂) R_mid
      (-((N_tot : ℝ) * Real.pi) - 11 / 32) ((N_tot : ℝ) * Real.pi + 11 / 32)
    have hD_p1 : D ⊆ B_p1 := fun w hw =>
      ⟨lt_trans (Real.log_lt_log (by positivity) (by dsimp only [s₁, s₂]; linarith only [hR₂])) hw.1, hw.2⟩
    have hD_p2 : D ⊆ B_p2 := fun w hw =>
      ⟨hw.1, hw.2.1.trans (Real.log_lt_log (by dsimp only [R_mid, s₁]; positivity)
        (by dsimp only [R_mid, s₁, s₂]; linarith only [hR₂])), hw.2.2⟩
    set w₀ : ℂ := (Real.log ((12 / 10 : ℝ) * R₂) : ℂ) + ((α_mid + Real.pi : ℝ) : ℂ) * I
    have hw0_re : w₀.re = Real.log ((12 / 10 : ℝ) * R₂) := by simp [w₀]
    have hw0_im : w₀.im = α_mid + Real.pi := by simp [w₀]
    have hw0_D : w₀ ∈ D :=
      ⟨by rw [hw0_re]; exact Real.log_lt_log (by positivity) (by dsimp only [s₂]; linarith only [hR₂]),
        by rw [hw0_re]; exact Real.log_lt_log (by positivity) (by dsimp only [R_mid, s₁]; linarith only [hR₂]),
        by rw [hw0_im]; linarith only [hα_lo, Real.pi_pos],
        by rw [hw0_im]; linarith only [hα_hi, Real.pi_pos]⟩
    have hEq_D : EqOn Ψ_p1 Ψ_p2 D :=
      cm1_spacer_logBand_lift_eqOn ctx (hcont_p1.mono hD_p1) (hcont_p2.mono hD_p2)
        (fun w hw => by rw [(hprops_p1 w (hD_p1 hw)).1]; apply Complex.ext <;> simp [spatialGraphProjection, logarithmicGraph])
        (fun w hw => by rw [(hprops_p2 w (hD_p2 hw)).1]; apply Complex.ext <;> simp [spatialGraphProjection, logarithmicGraph])
        (fun w hw => (hprops_p1 w (hD_p1 hw)).2.2.2.2.2) hw0_D (by
          have hM1 : w₀ ∈ cm1LogBand ((205 / 100 : ℝ) * s₁) ((29 / 10 : ℝ) * s₁) α_mid (α_mid + 3 * Real.pi) :=
            ⟨(hD_p1 hw0_D).1, hw0_D.2.1, by rw [hw0_im]; linarith only [Real.pi_pos], by rw [hw0_im]; linarith only [Real.pi_pos]⟩
          have hM2 : w₀ ∈ cm1LogBand ((205 / 100 : ℝ) * s₂) ((29 / 10 : ℝ) * s₂) α_mid (α_mid + 3 * Real.pi) :=
            ⟨hw0_D.1, (hD_p2 hw0_D).2.1, by rw [hw0_im]; linarith only [Real.pi_pos], by rw [hw0_im]; linarith only [Real.pi_pos]⟩
          rw [(hagree_p1M w₀ hM1).1, (hagree_p2M w₀ hM2).1])
    rintro w ⟨h1, h2⟩; exact hEq_D ⟨h2.1, h1.2.1, h1.2.2⟩
  obtain ⟨Ψ_out, u_out, hΨout_1, hΨout_2, huout_1, huout_2, hcont_out, hgr_out, hsm_out, hmin_out⟩ :=
    cm1_spacer_paste_open_lifts ctx (cm1LogBand_isOpen _ _ _ _) (cm1LogBand_isOpen _ _ _ _)
      hcont_p1 hcont_p2 (fun w hw => (hprops_p1 w hw).1) (fun w hw => (hprops_p2 w hw).1)
      (fun w hw => (hprops_p1 w hw).2.1) (fun w hw => (hprops_p2 w hw).2.1)
      (fun w hw => (hprops_p1 w hw).2.2.1) (fun w hw => (hprops_p2 w hw).2.2.1) hp12_agree
  set B_out_wide := cm1LogBand ((205 / 100 : ℝ) * s₁) ((29 / 10 : ℝ) * s₂)
    (-((N_tot : ℝ) * Real.pi) - 11 / 32) ((N_tot : ℝ) * Real.pi + 11 / 32)
  have hBout_cov : B_out_wide ⊆ B_p1 ∪ B_p2 := fun w hw => by
    by_cases hr : w.re < Real.log R_mid
    · exact Or.inl ⟨hw.1, hr, hw.2.2⟩
    · exact Or.inr ⟨lt_of_lt_of_le (Real.log_lt_log (by positivity)
        (by dsimp only [R_mid, s₁, s₂]; linarith only [hR₂])) (not_lt.mp hr), hw.2.1, hw.2.2⟩
  have hsl_out_wide : ∀ w ∈ B_out_wide, ∀ d : ℂ, |fderiv ℝ u_out w d| ≤ τ_sharp * Real.exp w.re * ‖d‖ := by
    intro w hw d
    rcases hBout_cov hw with h1 | h2
    · have hgerm : u_out =ᶠ[𝓝 w] u_p1 := Filter.eventually_of_mem ((cm1LogBand_isOpen _ _ _ _).mem_nhds h1) huout_1
      rw [hgerm.fderiv_eq]; exact (hprops_p1 w h1).2.2.2.1 d
    · have hgerm : u_out =ᶠ[𝓝 w] u_p2 := Filter.eventually_of_mem ((cm1LogBand_isOpen _ _ _ _).mem_nhds h2) huout_2
      rw [hgerm.fderiv_eq]; exact (hprops_p2 w h2).2.2.2.1 d
  -- Paste `Ψ_mid` on `B_mid` and `Ψ_out` on `B_out_wide ∩ {θ ∈ (-N_tot π - 1/4, N_tot π + 1/4)}` into `(Ψ_adv, u_adv)`!
  set B_out_narrow := cm1LogBand ((205 / 100 : ℝ) * s₁) ((29 / 10 : ℝ) * s₂)
    (-((N_tot : ℝ) * Real.pi) - 1 / 4) ((N_tot : ℝ) * Real.pi + 1 / 4)
  have hBnar_sub : B_out_narrow ⊆ B_out_wide := fun w hw =>
    ⟨hw.1, hw.2.1, by linarith only [hw.2.2.1], by linarith only [hw.2.2.2]⟩
  have hmid_out_agree : EqOn Ψ_mid Ψ_out (B_mid ∩ B_out_narrow) := by
    rintro w ⟨hwm, hwo⟩
    have hwp1 : w ∈ B_p1_sub := ⟨hwo.1, hwm.2.1, hwm.2.2⟩
    rw [hΨmid_p1 hwp1, hΨout_1 (hBp1_sub hwp1)]
  obtain ⟨Ψ_adv, u_adv, hΨadv_mid, hΨadv_out, huadv_mid, huadv_out, hcont_adv, hgr_adv, hsm_adv, hmin_adv⟩ :=
    cm1_spacer_paste_open_lifts ctx (cm1LogBand_isOpen _ _ _ _) (cm1LogBand_isOpen _ _ _ _)
      (hcont_mid.mono hBmid_cov) (hcont_out.mono (hBnar_sub.trans hBout_cov))
      (fun w hw => hgr_mid w (hBmid_cov hw)) (fun w hw => hgr_out w (hBout_cov (hBnar_sub hw)))
      (fun w hw => hsm_mid w (hBmid_cov hw)) (fun w hw => hsm_out w (hBout_cov (hBnar_sub hw)))
      (fun w hw => hmin_mid w (hBmid_cov hw)) (fun w hw => hmin_out w (hBout_cov (hBnar_sub hw)))
      hmid_out_agree
  have hBadv_cov : B_adv ⊆ B_mid ∪ B_out_narrow := fun w hw => by
    by_cases hr : w.re < Real.log R_mid
    · exact Or.inl ⟨hw.1, hr, hw.2.2⟩
    · exact Or.inr ⟨lt_of_lt_of_le (Real.log_lt_log (by positivity)
        (by dsimp only [R_mid, s₁]; linarith only [hR₂])) (not_lt.mp hr),
        hw.2.1.trans (Real.log_lt_log (by positivity) (by dsimp only [s₂]; linarith only [hR₂])), hw.2.2⟩
  have hord_adv : ∀ w ∈ B_adv, w + logarithmicGraphStep ∈ B_adv → u_adv w < u_adv (w + logarithmicGraphStep) := by
    intro w hw hw'
    have hre : (w + logarithmicGraphStep).re = w.re := by simp [logarithmicGraphStep]
    rcases hBadv_cov hw with hwm | hwo
    · have hwm' : w + logarithmicGraphStep ∈ B_mid := ⟨hw'.1, by rw [hre]; exact hwm.2.1, hw'.2.2⟩
      rw [huadv_mid hwm, huadv_mid hwm']; exact hord_mid w hwm hwm'
    · have hwo' : w + logarithmicGraphStep ∈ B_out_narrow := ⟨by rw [hre]; exact hwo.1,
        by rw [hre]; exact hwo.2.1, hw'.2.2⟩
      rw [huadv_out hwo, huadv_out hwo']
      rcases hBout_cov (hBnar_sub hwo) with h1 | h2
      · have h1' : w + logarithmicGraphStep ∈ B_p1 := ⟨by rw [hre]; exact h1.1, by rw [hre]; exact h1.2.1,
          (hBnar_sub hwo').2.2⟩
        rw [huout_1 h1, huout_1 h1']; linarith only [(hgap_p1 w h1 h1').1]
      · have h2' : w + logarithmicGraphStep ∈ B_p2 := ⟨by rw [hre]; exact h2.1, by rw [hre]; exact h2.2.1,
          (hBnar_sub hwo').2.2⟩
        rw [huout_2 h2, huout_2 h2']; linarith only [(hgap_p2 w h2 h2').1]
  refine ⟨Ψ_adv, u_adv, hcont_adv.mono hBadv_cov,
    cm1_spacer_injOn_of_strictOrder ctx (fun w hw => hgr_adv w (hBadv_cov hw)) hord_adv,
    ?_, ?_, ?_, hord_adv, ?_⟩
  · -- Core properties on `B_adv`
    intro w hw; have hmem := hBadv_cov hw
    refine ⟨hgr_adv w hmem, hsm_adv w hmem, hmin_adv w hmem, ?_, ?_, ?_⟩
    · intro d
      rcases hmem with hwm | hwo
      · have hgerm : u_adv =ᶠ[𝓝 w] u_mid := Filter.eventually_of_mem ((cm1LogBand_isOpen _ _ _ _).mem_nhds hwm) huadv_mid
        rw [hgerm.fderiv_eq]
        rcases hBmid_cov hwm with hwg | hwp
        · have hg2 : u_mid =ᶠ[𝓝 w] u_g := Filter.eventually_of_mem ((cm1LogBand_isOpen _ _ _ _).mem_nhds hwg) humid_g
          rw [hg2.fderiv_eq]; exact hsl_g w hwg d
        · have hg2 : u_mid =ᶠ[𝓝 w] u_p1 := Filter.eventually_of_mem ((cm1LogBand_isOpen _ _ _ _).mem_nhds hwp) humid_p1
          rw [hg2.fderiv_eq]
          exact ((hprops_p1 w (hBp1_sub hwp)).2.2.2.1 d).trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hτ_sharp_le (Real.exp_pos _).le) (norm_nonneg d))
      · have hgerm : u_adv =ᶠ[𝓝 w] u_out := Filter.eventually_of_mem ((cm1LogBand_isOpen _ _ _ _).mem_nhds hwo) huadv_out
        rw [hgerm.fderiv_eq]
        exact (hsl_out_wide w (hBnar_sub hwo) d).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hτ_sharp_le (Real.exp_pos _).le) (norm_nonneg d))
    · rcases hmem with hwm | hwo
      · rw [huadv_mid hwm]
        rcases hBmid_cov hwm with hwg | hwp
        · rw [humid_g hwg]; exact hht_g w hwg
        · rw [humid_p1 hwp]; exact (hprops_p1 w (hBp1_sub hwp)).2.2.2.2.1
      · rw [huadv_out hwo]
        rcases hBout_cov (hBnar_sub hwo) with h1 | h2
        · rw [huout_1 h1]; exact (hprops_p1 w h1).2.2.2.2.1
        · rw [huout_2 h2]; exact (hprops_p2 w h2).2.2.2.2.1
    · rcases hmem with hwm | hwo
      · rw [hΨadv_mid hwm]; exact hloc_mid w hwm
      · rw [hΨadv_out hwo]
        rcases hBout_cov (hBnar_sub hwo) with h1 | h2
        · rw [hΨout_1 h1]; exact (hprops_p1 w h1).2.2.2.2.2
        · rw [hΨout_2 h2]; exact (hprops_p2 w h2).2.2.2.2.2
  · -- Agreement with `Ψ_g` on `(r₂, R₂)`
    intro w hw
    have hwm : w ∈ B_mid := ⟨hw.1, hw.2.1.trans (Real.log_lt_log hR₂ (by dsimp only [R_mid, s₁]; linarith only [hR₂])), hw.2.2⟩
    rw [hΨadv_mid hwm, hΨmid_g hw, huadv_mid hwm, humid_g hw]; exact ⟨rfl, rfl⟩
  · -- Agreement with `Ψ_M` on `(r₂, (3/2) R₂) × (α_mid, α_mid + 3π)`
    intro w hw
    have hw_adv : w ∈ B_adv := ⟨hw.1, hw.2.1, by linarith only [hα_lo, hw.2.2.1], by linarith only [hα_hi, hw.2.2.2]⟩
    rcases hBadv_cov hw_adv with hwm | hwo
    · rw [hΨadv_mid hwm, huadv_mid hwm]
      rcases hBmid_cov hwm with hwg | hwp
      · rw [hΨmid_g hwg, humid_g hwg]
        have hΨe := hagree_Mg w ⟨hw.1, hwg.2.1, hw.2.2⟩
        refine ⟨hΨe.symm, ?_⟩
        have hg1 := hgr_g w hwg; have hm1 := hgr_M w ⟨hw.1, hw.2.1.trans (Real.log_lt_log (by positivity)
          (by linarith only [hR₂])), hw.2.2⟩
        rw [← hΨe] at hg1; simpa [logarithmicGraph] using congrFun (hg1.symm.trans hm1) 2
      · rw [hΨmid_p1 hwp, humid_p1 hwp]; exact hagree_p1M w ⟨hwp.1, hwp.2.1, hw.2.2⟩
    · rw [hΨadv_out hwo, huadv_out hwo]
      rcases hBout_cov (hBnar_sub hwo) with h1 | h2
      · rw [hΨout_1 h1, huout_1 h1]; exact hagree_p1M w ⟨h1.1, h1.2.1, hw.2.2⟩
      · rw [hΨout_2 h2, huout_2 h2]; exact hagree_p2M w ⟨h2.1, h2.2.1, hw.2.2⟩
  · -- Outer annulus `((98/100) R₂, (3/2) R₂)`: sharpened slope, curvature, and step gap!
    intro w hw
    have hwo : w ∈ B_out_narrow :=
      ⟨lt_trans (Real.log_lt_log (by positivity) (by dsimp only [s₁]; linarith only [hR₂])) hw.1,
        hw.2.1.trans (Real.log_lt_log (by positivity) (by dsimp only [s₂]; linarith only [hR₂])), hw.2.2⟩
    have hgerm : u_adv =ᶠ[𝓝 w] u_out :=
      Filter.eventually_of_mem ((cm1LogBand_isOpen _ _ _ _).mem_nhds hwo) huadv_out
    have hsl_w : ∀ d : ℂ, |fderiv ℝ u_adv w d| ≤ τ_sharp * Real.exp w.re * ‖d‖ := fun d => by
      rw [hgerm.fderiv_eq]; exact hsl_out_wide w (hBnar_sub hwo) d
    have hexp_lo : (98 / 100 : ℝ) * R₂ < Real.exp w.re := by
      rw [← Real.exp_log (by positivity : 0 < (98 / 100 : ℝ) * R₂)]; exact Real.exp_lt_exp.mpr hw.1
    have hexp_hi : Real.exp w.re < (3 / 2 : ℝ) * R₂ := by
      rw [← Real.exp_log (by positivity : 0 < (3 / 2 : ℝ) * R₂)]; exact Real.exp_lt_exp.mpr hw.2.1
    have hcurv_out := cm1_spacer_logBand_curvature_of_slope
      (r_lo := (205 / 100 : ℝ) * s₁) (r_hi := (29 / 10 : ℝ) * s₂)
      (θ_lo := -((N_tot : ℝ) * Real.pi) - 11 / 32) (θ_hi := (N_tot : ℝ) * Real.pi + 11 / 32)
      (R_b := R₂ / 25) (ε := τ_sharp) (w₀ := w) ctx
      (hr_lo := (by positivity : 0 < (205 / 100 : ℝ) * s₁))
      (hRb_pos := (by positivity : 0 < R₂ / 25))
      (hRb_small := by linarith only [hexp_lo, hR₂])
      (hε0 := by dsimp only [τ_sharp]; linarith only [hτ0, Real.sqrt_nonneg (10 * (7 * 3072) * cm1II38C3 N_tot * δ₃)])
      (hε_le := hτ_sharp_le.trans (by norm_num [spacerDeltaW]))
      (hlo := by dsimp only [s₁]; linarith only [hexp_lo, hR₂])
      (hhi := by dsimp only [s₂]; linarith only [hexp_hi, hR₂])
      (hang_lo := by
        have h1 : 2 * ((R₂ / 25) / Real.exp w.re) ≤ 3 / 32 := by
          rw [show 2 * (R₂ / 25 / Real.exp w.re) = (2 * R₂ / 25) / Real.exp w.re by ring,
            div_le_iff₀ (Real.exp_pos _)]; linarith only [hexp_lo, hR₂]
        linarith only [hw.2.2.1, h1])
      (hang_hi := by
        have h1 : 2 * ((R₂ / 25) / Real.exp w.re) ≤ 3 / 32 := by
          rw [show 2 * (R₂ / 25 / Real.exp w.re) = (2 * R₂ / 25) / Real.exp w.re by ring,
            div_le_iff₀ (Real.exp_pos _)]; linarith only [hexp_lo, hR₂]
        linarith only [hw.2.2.2, h1])
      (hcont_out.mono hBout_cov) (fun z hz => hgr_out z (hBout_cov hz))
      (fun z hz => hsm_out z (hBout_cov hz)) (fun z hz => hmin_out z (hBout_cov hz))
      hsl_out_wide
    have hcurv_w : Real.sqrt 2 * surfaceCurvatureScale (regularLocusCartesian ctx.Q) (Ψ_adv w) *
        Real.exp w.re ≤ 50000 * τ_sharp := by
      rw [hΨadv_out hwo]
      have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have hτ0' : 0 ≤ τ_sharp := by
        dsimp only [τ_sharp]; linarith only [hτ0, Real.sqrt_nonneg (10 * (7 * 3072) * cm1II38C3 N_tot * δ₃)]
      have hcurv_mul : surfaceCurvatureScale (regularLocusCartesian ctx.Q) (Ψ_out w) * Real.exp w.re ≤
          (512 * τ_sharp / (R₂ / 25)) * ((3 / 2 : ℝ) * R₂) := by
        have hκ0 : 0 ≤ surfaceCurvatureScale (regularLocusCartesian ctx.Q) (Ψ_out w) := by
          unfold surfaceCurvatureScale chartCurvatureScale; positivity
        exact mul_le_mul hcurv_out hexp_hi.le (Real.exp_pos _).le (by positivity)
      have hsimp : (512 * τ_sharp / (R₂ / 25)) * ((3 / 2 : ℝ) * R₂) = 19200 * τ_sharp := by
        field_simp [hR₂.ne']; ring
      rw [hsimp] at hcurv_mul
      have hκ0 : 0 ≤ surfaceCurvatureScale (regularLocusCartesian ctx.Q) (Ψ_out w) * Real.exp w.re := by
        unfold surfaceCurvatureScale chartCurvatureScale; positivity
      nlinarith only [hsqrt2, hcurv_mul, hκ0, hτ0']
    refine ⟨hsl_w, hcurv_w, fun hw' => ?_⟩
    have hwo' : w + logarithmicGraphStep ∈ B_out_narrow :=
      ⟨lt_trans (Real.log_lt_log (by positivity) (by dsimp only [s₁]; linarith only [hR₂])) hw'.1,
        hw'.2.1.trans (Real.log_lt_log (by positivity) (by dsimp only [s₂]; linarith only [hR₂])), hw'.2.2⟩
    rw [huadv_out hwo, huadv_out hwo']
    have hre : (w + logarithmicGraphStep).re = w.re := by simp [logarithmicGraphStep]
    have hC0 : 0 ≤ C_step := pow_nonneg (by linarith only [cm1II38Ceil_ge_one N_tot]) _
    rcases hBout_cov (hBnar_sub hwo) with h1 | h2
    · have h1' : w + logarithmicGraphStep ∈ B_p1 := ⟨by rw [hre]; exact h1.1, by rw [hre]; exact h1.2.1, (hBnar_sub hwo').2.2⟩
      rw [huout_1 h1, huout_1 h1']
      have hg := (hgap_p1 w h1 h1').2
      dsimp only [s₁] at hg; dsimp only [C_step] at hC0 ⊢
      exact hg.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith only [hR₂]) hδ0) hC0)
    · have h2' : w + logarithmicGraphStep ∈ B_p2 := ⟨by rw [hre]; exact h2.1, by rw [hre]; exact h2.2.1, (hBnar_sub hwo').2.2⟩
      rw [huout_2 h2, huout_2 h2']
      have hg := (hgap_p2 w h2 h2').2
      dsimp only [s₂] at hg; dsimp only [C_step] at hC0 ⊢
      exact hg.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith only [hR₂]) hδ0) hC0)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_spacer_single_pass
#print axioms TwoAxisHelicoid.cm1_spacer_lemmaII38_advance
