import TwoAxisHelicoid.CM1SpacerThmII021Helpers
import TwoAxisHelicoid.CM1SpacerLemmaII38

/-!
# Node H4 Step Module: CM I Theorem II.0.21-R1 Inductive Round (`R₂ → (3 / 2) * R₂`)

Factors out the `AlmostFlatMultigraph` helpers, round invariant `CM1SpacerThmII021Inv`, double
even-`2π` gradient reset (`cm1_thmII021_step_reset`), and Lemma II.3.8 advance + invariant closure
(`cm1_thmII021_step_advance`) from `TwoAxisHelicoid.CM1SpacerThmII021` so every module probes rapidly well
within the AutoDL diagnostic budget.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Function Filter MeasureTheory Metric Topology Manifold Bundle InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
  DifferentialGeometry.Topology
open scoped ContDiff Topology Manifold TwoAxisHelicoid.PlateauOperators RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ## 1. `AlmostFlatMultigraph` shift, restriction & slope helpers -/

/-- Directional derivative bound `|D_w u(d)| ≤ ε e^{re w} ‖d‖` from `AlmostFlatMultigraph.gradient`. -/
lemma cm1_afm_slope_of_gradient {u : ℂ → ℝ} {w : ℂ} {ε : ℝ} (hε : 0 ≤ ε)
    (hg : fderiv ℝ u w 1 ^ 2 + fderiv ℝ u w I ^ 2 ≤ ε ^ 2 * Real.exp (2 * w.re)) (d : ℂ) :
    |fderiv ℝ u w d| ≤ ε * Real.exp w.re * ‖d‖ := by
  have hd : d = d.re • (1 : ℂ) + d.im • I := by apply Complex.ext <;> simp
  have hlin : fderiv ℝ u w d = d.re * fderiv ℝ u w 1 + d.im * fderiv ℝ u w I := by
    conv_lhs => rw [hd]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hsq_d : d.re ^ 2 + d.im ^ 2 = ‖d‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hcs : (d.re * fderiv ℝ u w 1 + d.im * fderiv ℝ u w I) ^ 2 ≤
      (d.re ^ 2 + d.im ^ 2) * (fderiv ℝ u w 1 ^ 2 + fderiv ℝ u w I ^ 2) := by
    nlinarith only [sq_nonneg (d.re * fderiv ℝ u w I - d.im * fderiv ℝ u w 1)]
  have hexp2 : Real.exp (2 * w.re) = Real.exp w.re ^ 2 := by rw [two_mul, Real.exp_add, sq]
  have hsq : |fderiv ℝ u w d| ^ 2 ≤ (ε * Real.exp w.re * ‖d‖) ^ 2 := by
    rw [sq_abs, hlin]
    calc (d.re * fderiv ℝ u w 1 + d.im * fderiv ℝ u w I) ^ 2
        ≤ ‖d‖ ^ 2 * (fderiv ℝ u w 1 ^ 2 + fderiv ℝ u w I ^ 2) := by rw [← hsq_d]; exact hcs
      _ ≤ ‖d‖ ^ 2 * (ε ^ 2 * Real.exp w.re ^ 2) := by
          rw [← hexp2]; exact mul_le_mul_of_nonneg_left hg (sq_nonneg _)
      _ = (ε * Real.exp w.re * ‖d‖) ^ 2 := by ring
  nlinarith only [hsq, abs_nonneg (fderiv ℝ u w d),
    mul_nonneg (mul_nonneg hε (Real.exp_pos w.re).le) (norm_nonneg d)]

/-- Recovers `AlmostFlatMultigraph.gradient` at tolerance `ε` from directional slope `≤ ε / 2`. -/
lemma cm1_afm_gradient_of_half_slope {u : ℂ → ℝ} {w : ℂ} {ε : ℝ}
    (hsl : ∀ d : ℂ, |fderiv ℝ u w d| ≤ (ε / 2) * Real.exp w.re * ‖d‖) :
    fderiv ℝ u w 1 ^ 2 + fderiv ℝ u w I ^ 2 ≤ ε ^ 2 * Real.exp (2 * w.re) := by
  have h1 := hsl 1; rw [norm_one, mul_one] at h1
  have hI := hsl I; rw [Complex.norm_I, mul_one] at hI
  have hsq1 : fderiv ℝ u w 1 ^ 2 ≤ ((ε / 2) * Real.exp w.re) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hsqI : fderiv ℝ u w I ^ 2 ≤ ((ε / 2) * Real.exp w.re) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hI 2
  have hexp2 : Real.exp (2 * w.re) = Real.exp w.re ^ 2 := by rw [two_mul, Real.exp_add, sq]
  rw [hexp2]
  nlinarith only [hsq1, hsqI, sq_nonneg (ε * Real.exp w.re)]

/-- Integer `2π k`-shift invariance for `AlmostFlatMultigraph`. -/
theorem cm1_almostFlatMultigraph_shift_two_pi
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M)
    {Ψ : ℂ → barrierRegularLocus ctx.Q} {u : ℂ → ℝ} {r₁ r₂ α ε : ℝ} {N : ℕ} {k : ℤ}
    (hmg : AlmostFlatMultigraph (regularLocusCartesian ctx.Q)
      (surfaceCurvatureScale (regularLocusCartesian ctx.Q))
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ u r₁ r₂ α N ε) :
    AlmostFlatMultigraph (regularLocusCartesian ctx.Q)
      (surfaceCurvatureScale (regularLocusCartesian ctx.Q))
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ))
      (fun w => Ψ (w - (k : ℂ) * logarithmicGraphStep))
      (fun w => u (w - (k : ℂ) * logarithmicGraphStep))
      r₁ r₂ (α + (k : ℝ) * (2 * Real.pi)) N ε := by
  have hmaps : MapsTo (fun w : ℂ => w - (k : ℂ) * logarithmicGraphStep)
      (almostFlatLogRegion r₁ r₂ (α + (k : ℝ) * (2 * Real.pi)) N)
      (almostFlatLogRegion r₁ r₂ α N) := by
    intro w hw
    have hre : (w - (k : ℂ) * logarithmicGraphStep).re = w.re := by simp [logarithmicGraphStep]
    have him : (w - (k : ℂ) * logarithmicGraphStep).im = w.im - (k : ℝ) * (2 * Real.pi) := by
      simp [logarithmicGraphStep]
    exact ⟨by rw [hre]; exact hw.1, by rw [hre]; exact hw.2.1,
      by rw [him]; linarith only [hw.2.2.1], by rw [him]; linarith only [hw.2.2.2]⟩
  have hexp : ∀ w : ℂ, Complex.exp (w - (k : ℂ) * logarithmicGraphStep) = Complex.exp w := fun w => by
    unfold logarithmicGraphStep
    rw [Complex.exp_sub, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, div_one]
  exact
    { orthogonal := hmg.orthogonal
      continuous := hmg.continuous.comp (continuous_id.sub continuous_const).continuousOn hmaps
      graph := fun w hw => by
        rw [hmg.graph _ (hmaps hw)]
        ext j; fin_cases j <;> simp [logarithmicGraph, hexp]
      smooth := fun w hw => (hmg.smooth _ (hmaps hw)).comp w (contDiffAt_id.sub contDiffAt_const)
      minimal := fun w hw => by
        have hgerm : logarithmicGraph (fun z => u (z - (k : ℂ) * logarithmicGraphStep)) =ᶠ[𝓝 w]
            logarithmicGraph u ∘ (fun z => z - (k : ℂ) * logarithmicGraphStep) :=
          Filter.Eventually.of_forall fun z => by ext j; fin_cases j <;> simp [logarithmicGraph, hexp]
        rw [coordinateMeanCurvature_congr hgerm]
        exact minimal_surface_reparametrization (f := fun z => z - (k : ℂ) * logarithmicGraphStep)
          ((logarithmicGraph_contDiffAt (hmg.smooth _ (hmaps hw))).of_le (by norm_num))
          ((contDiffAt_id (n := (2 : WithTop ℕ∞))).sub contDiffAt_const) (hmg.minimal _ (hmaps hw))
      gradient := fun w hw => by
        have hfd := (((hmg.smooth _ (hmaps hw)).differentiableAt (by simp)).hasFDerivAt.comp w
          ((hasFDerivAt_id w).sub_const _)).fderiv
        have h1 : fderiv ℝ (fun z => u (z - (k : ℂ) * logarithmicGraphStep)) w 1 =
            fderiv ℝ u (w - (k : ℂ) * logarithmicGraphStep) 1 := by
          change fderiv ℝ (u ∘ fun x => id x - (k : ℂ) * logarithmicGraphStep) w 1 = _
          rw [hfd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
        have hI : fderiv ℝ (fun z => u (z - (k : ℂ) * logarithmicGraphStep)) w I =
            fderiv ℝ u (w - (k : ℂ) * logarithmicGraphStep) I := by
          change fderiv ℝ (u ∘ fun x => id x - (k : ℂ) * logarithmicGraphStep) w I = _
          rw [hfd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
        rw [h1, hI]
        have hg := hmg.gradient _ (hmaps hw)
        have hre : (w - (k : ℂ) * logarithmicGraphStep).re = w.re := by simp [logarithmicGraphStep]
        rwa [hre] at hg
      curvature := fun w hw => by
        have h1 := hmg.curvature _ (hmaps hw)
        have hre : (w - (k : ℂ) * logarithmicGraphStep).re = w.re := by simp [logarithmicGraphStep]
        rwa [hre] at h1 }

/-- Restricts an `AlmostFlatMultigraph` to any sub-band with weaker tolerance. -/
theorem cm1_almostFlatMultigraph_mono
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M)
    {Ψ : ℂ → barrierRegularLocus ctx.Q} {u : ℂ → ℝ}
    {r₁ r₂ r₁' r₂' α α' ε ε' : ℝ} {N N' : ℕ}
    (hr1 : 0 < r₁) (hr1' : 0 < r₁') (hr12' : r₁' < r₂')
    (hlo : r₁ ≤ r₁') (hhi : r₂' ≤ r₂)
    (hαlo : α ≤ α') (hαhi : α' + 2 * Real.pi * (N' : ℝ) ≤ α + 2 * Real.pi * (N : ℝ))
    (hε0 : 0 ≤ ε) (hε : ε ≤ ε')
    (hmg : AlmostFlatMultigraph (regularLocusCartesian ctx.Q)
      (surfaceCurvatureScale (regularLocusCartesian ctx.Q))
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ u r₁ r₂ α N ε) :
    AlmostFlatMultigraph (regularLocusCartesian ctx.Q)
      (surfaceCurvatureScale (regularLocusCartesian ctx.Q))
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ u r₁' r₂' α' N' ε' :=
  hmg.mono (almost_flat_log_region_mono hr1 hlo (hr1'.trans hr12') hhi hαlo hαhi) hε0 hε

/-! ## 2. Inductive round invariant `CM1SpacerThmII021Inv` -/

/-- Seven-part round invariant at radius `R₂` for the `(3/2)^k` exhaustion in
`CM1SpacerThmII021`. -/
def CM1SpacerThmII021Inv
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M)
    (Ψ_s0 : ℂ → barrierRegularLocus ctx.Q) (u_s0 : ℂ → ℝ)
    (N_tot : ℕ) (r₂ r_init r_base α_mid τ_out ε₁ ε_init C_step δ₃ R₂ : ℝ) : Prop :=
  ∃ (Ψ_g : ℂ → barrierRegularLocus ctx.Q) (u_g : ℂ → ℝ),
    let B := cm1LogBand r₂ R₂ (-((N_tot : ℝ) * Real.pi) - 1 / 4) ((N_tot : ℝ) * Real.pi + 1 / 4)
    ContinuousOn Ψ_g B ∧
    InjOn Ψ_g B ∧
    (∀ w ∈ B,
      regularLocusCartesian ctx.Q (Ψ_g w) = logarithmicGraph u_g w ∧
      ContDiffAt ℝ ∞ u_g w ∧
      coordinateMeanCurvature (logarithmicGraph u_g) w = 0 ∧
      (∀ d : ℂ, |fderiv ℝ u_g w d| ≤ (τ_out / 2) * Real.exp w.re * ‖d‖) ∧
      Real.sqrt 2 * surfaceCurvatureScale (regularLocusCartesian ctx.Q) (Ψ_g w) * Real.exp w.re ≤ τ_out ∧
      |u_g w| ≤ r₂ / 2 + τ_out * Real.exp w.re ∧
      LocallyInjectiveAt (fun y => spatialGraphProjection 0 1 (regularLocusCartesian ctx.Q y)) (Ψ_g w)) ∧
    (∀ w ∈ cm1LogBand r₂ r_init (-((N_tot : ℝ) * Real.pi) - 1 / 4) ((N_tot : ℝ) * Real.pi + 1 / 4),
      Ψ_g w = Ψ_s0 w ∧ u_g w = u_s0 w) ∧
    (∀ w ∈ B, w + logarithmicGraphStep ∈ B →
      0 < u_g (w + logarithmicGraphStep) - u_g w ∧
      u_g (w + logarithmicGraphStep) - u_g w ≤ 2 * C_step * δ₃ * Real.exp w.re) ∧
    (∀ w ∈ cm1LogBand r₂ R₂ (α_mid - 1 / 2) (α_mid + 4 * Real.pi + 1 / 2),
      Real.sqrt 2 * surfaceCurvatureScale (regularLocusCartesian ctx.Q) (Ψ_g w) * Real.exp w.re ≤ ε₁) ∧
    (∀ θ : ℝ, α_mid ≤ θ → θ ≤ α_mid + 2 * Real.pi →
      ∀ t : ℝ, r_base ≤ t → t < R₂ →
        u_g ((Real.log t : ℂ) + (θ : ℂ) * I + logarithmicGraphStep) -
          u_g ((Real.log t : ℂ) + (θ : ℂ) * I) ≤
          3 * Real.pi * ε_init * r_base * Real.sqrt (t / r_base))

/-! ## 3. Step part A: double even-`2π` gradient reset & base-sheet gap/presence -/

/-- Given the Cor II.3.7 middle-sheet output `(Ψ_M, u_M)` over `(r₂, w_ext * R₂)`, establishes
the sublinear separation bound on `[r_base, 2 * R₂] × [α_mid, α_mid + 2π]` and the double
even-`2π` reset slope bound `≤ τ₀` on `cm1LogBand r₂ (2 * R₂) α_mid (α_mid + 3π)`. -/
theorem cm1_thmII021_step_reset
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M)
    {Ψ_s0 Ψ_g Ψ_M : ℂ → barrierRegularLocus ctx.Q} {u_s0 u_g u_M : ℂ → ℝ}
    {N_tot N_init m₀ k_M m : ℕ} {k_mid_int : ℤ}
    {r₂ r_E r_init R₂ α_0 α_sub α_M α_mid w_ext τ_eff ε₁ ε_init : ℝ}
    (hr₂ : 0 < r₂) (h2r₂ : 2 * r₂ ≤ r_E) (hr_init_gt10 : 10 * r_E < r_init) (hR₂_ge : r_init ≤ R₂)
    (hw_ext_gt : 8 < w_ext)
    (hτ_eff_pos : 0 < τ_eff)
    (hε₁_eq : ε₁ = spacerThmII021Eps1 τ_eff)
    (hε_init_pos : 0 < ε_init) (hε_init_le_ε1 : ε_init ≤ ε₁ / 4)
    (hε_init_le_τ₀ : ε_init ≤ spacerThmII021Tau0 τ_eff)
    (hkM1 : 1 ≤ k_M) (hm_ge21 : 21 ≤ m) (hkMm : k_M + m ≤ m₀) (_hm2 : m + 2 ≤ m₀)
    (hα_M_eq : α_M = α_sub + 2 * Real.pi * (k_M : ℝ))
    (hα_mid_def : α_mid = (k_mid_int : ℝ) * (2 * Real.pi))
    (hα_mid_eq : α_mid = α_sub + 2 * Real.pi * ((k_M + m / 2 : ℕ) : ℝ))
    (hα₀_lo_band : α_0 < -((N_tot : ℝ) * Real.pi) - 1 / 4)
    (hα₀_hi_band : (N_tot : ℝ) * Real.pi + 1 / 4 < α_0 + 2 * Real.pi * (N_init : ℝ))
    (hsub_in_band : -((N_tot : ℝ) * Real.pi) ≤ α_sub ∧ α_sub + 2 * Real.pi * (m₀ : ℝ) ≤ (N_tot : ℝ) * Real.pi)
    (hα_mid_in : -((N_tot : ℝ) * Real.pi) ≤ α_mid ∧ α_mid + 3 * Real.pi ≤ (N_tot : ℝ) * Real.pi)
    (hmg_s0 : AlmostFlatMultigraph (regularLocusCartesian ctx.Q)
      (surfaceCurvatureScale (regularLocusCartesian ctx.Q))
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_s0 u_s0 r₂ r_init α_0 N_init ε_init)
    (hagree_g0 : ∀ w ∈ cm1LogBand r₂ r_init (-((N_tot : ℝ) * Real.pi) - 1 / 4) ((N_tot : ℝ) * Real.pi + 1 / 4),
      Ψ_g w = Ψ_s0 w ∧ u_g w = u_s0 w)
    (hcurv_mid_g : ∀ w ∈ cm1LogBand r₂ R₂ (α_mid - 1 / 2) (α_mid + 4 * Real.pi + 1 / 2),
      Real.sqrt 2 * surfaceCurvatureScale (regularLocusCartesian ctx.Q) (Ψ_g w) * Real.exp w.re ≤ ε₁)
    (hsublin_g : ∀ θ : ℝ, α_mid ≤ θ → θ ≤ α_mid + 2 * Real.pi →
      ∀ t : ℝ, (3 / 4 : ℝ) * r_init ≤ t → t < R₂ →
        u_g ((Real.log t : ℂ) + (θ : ℂ) * I + logarithmicGraphStep) -
          u_g ((Real.log t : ℂ) + (θ : ℂ) * I) ≤
          3 * Real.pi * ε_init * ((3 / 4 : ℝ) * r_init) * Real.sqrt (t / ((3 / 4 : ℝ) * r_init)))
    (hmg_M : AlmostFlatMultigraph (regularLocusCartesian ctx.Q)
      (surfaceCurvatureScale (regularLocusCartesian ctx.Q))
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_M u_M r₂ (w_ext * R₂) α_M m spacerKappaPrime)
    (hagree_Mg : ∀ w ∈ almostFlatLogRegion r₂ R₂ α_M m, Ψ_M w = Ψ_g w ∧ u_M w = u_g w)
    (hcurv_M_ext : ∀ w ∈ almostFlatLogRegion ((9 / 10 : ℝ) * R₂) (w_ext * R₂) α_M m,
      Real.sqrt 2 * surfaceCurvatureScale (regularLocusCartesian ctx.Q) (Ψ_M w) * Real.exp w.re ≤ ε₁)
    (hord_M_ext : ∀ w ∈ almostFlatLogRegion ((8 / 7 : ℝ) * r₂) ((8 / 9 : ℝ) * w_ext * R₂) (α_M + 2 * Real.pi) (m - 2),
      w + logarithmicGraphStep ∈ almostFlatLogRegion ((8 / 7 : ℝ) * r₂) ((8 / 9 : ℝ) * w_ext * R₂) (α_M + 2 * Real.pi) (m - 2) →
      u_M w < u_M (w + logarithmicGraphStep))
    (hsublin_M : ∀ θ : ℝ, α_sub + 2 * Real.pi * ((k_M + m / 2 : ℕ) : ℝ) ≤ θ →
      θ ≤ α_sub + 2 * Real.pi * (((k_M + m / 2) + 1 : ℕ) : ℝ) →
      ∀ s : ℝ, R₂ ≤ s → s ≤ 2 * R₂ →
        u_M ((Real.log s : ℂ) + (θ : ℂ) * I + logarithmicGraphStep) - u_M ((Real.log s : ℂ) + (θ : ℂ) * I) ≤
          Real.sqrt (s / R₂) *
            (u_M ((Real.log R₂ : ℂ) + (θ : ℂ) * I + logarithmicGraphStep) - u_M ((Real.log R₂ : ℂ) + (θ : ℂ) * I))) :
    let r_base : ℝ := (3 / 4 : ℝ) * r_init
    let τ₀ : ℝ := spacerThmII021Tau0 τ_eff
    (∀ θ : ℝ, α_mid ≤ θ → θ ≤ α_mid + 2 * Real.pi →
      ∀ t ∈ Icc r_base (2 * R₂),
        u_M ((Real.log t : ℂ) + (θ : ℂ) * I + logarithmicGraphStep) -
          u_M ((Real.log t : ℂ) + (θ : ℂ) * I) ≤
          3 * Real.pi * ε_init * r_base * Real.sqrt (t / r_base)) ∧
    (∀ w ∈ cm1LogBand r₂ (2 * R₂) α_mid (α_mid + 3 * Real.pi),
      ∀ d : ℂ, |fderiv ℝ u_M w d| ≤ τ₀ * Real.exp w.re * ‖d‖) := by
  intro r_base τ₀
  have hr_E_pos : 0 < r_E := by linarith only [hr₂, h2r₂]
  have hr_init_pos : 0 < r_init := by linarith only [hr_init_gt10, hr_E_pos]
  have hR₂_pos : 0 < R₂ := hr_init_pos.trans_le hR₂_ge
  have hr_base_pos : 0 < r_base := by dsimp only [r_base]; positivity
  have hε₁_pos : 0 < ε₁ := hε₁_eq ▸ spacerThmII021Eps1_pos hτ_eff_pos
  set k_mid : ℕ := k_M + m / 2
  have hk1_1 : (k_M : ℝ) + 1 ≤ (k_mid : ℝ) := by exact_mod_cast (show k_M + 1 ≤ k_mid by omega)
  have hk1_2 : (k_M : ℝ) + 2 ≤ (k_mid : ℝ) := by exact_mod_cast (show k_M + 2 ≤ k_mid by omega)
  have hk2_2 : (k_mid : ℝ) + 2 ≤ (k_M : ℝ) + (m : ℝ) := by exact_mod_cast (show k_mid + 2 ≤ k_M + m by omega)
  have hk2_3 : (k_mid : ℝ) + 3 ≤ (k_M : ℝ) + (m : ℝ) := by exact_mod_cast (show k_mid + 3 ≤ k_M + m by omega)
  have hk2_m2_4 : (k_mid : ℝ) + 4 ≤ (k_M : ℝ) + ((m - 2 : ℕ) : ℝ) := by
    exact_mod_cast (show k_mid + 4 ≤ k_M + (m - 2) by omega)
  have hkm : (k_M : ℝ) + (m : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hkMm
  have him_step : ∀ z : ℂ, (z + logarithmicGraphStep).im = z.im + 2 * Real.pi := fun z => by
    simp [logarithmicGraphStep]
  -- 1. Combined curvature bound `≤ ε₁` on `[r_base, 2 * R₂] × [α_mid, α_mid + 4π]`
  have hcurv_M_all : ∀ w : ℂ, Real.log r_base ≤ w.re → w.re ≤ Real.log (2 * R₂) →
      α_mid ≤ w.im → w.im ≤ α_mid + 4 * Real.pi →
      Real.sqrt 2 * surfaceCurvatureScale (regularLocusCartesian ctx.Q) (Ψ_M w) * Real.exp w.re ≤ ε₁ := by
    intro w hw1 hw2 hw3 hw4
    by_cases hlt : w.re < Real.log R₂
    · have hw_inM : w ∈ almostFlatLogRegion r₂ R₂ α_M m :=
        ⟨lt_of_lt_of_le (Real.log_lt_log hr₂ (by dsimp only [r_base]; linarith only [hr₂, h2r₂, hr_init_gt10])) hw1,
          hlt, by rw [hα_mid_eq] at hw3; rw [hα_M_eq]; nlinarith only [hw3, hk1_1, Real.pi_pos],
          by rw [hα_mid_eq] at hw4; rw [hα_M_eq]; nlinarith only [hw4, hk2_3, Real.pi_pos]⟩
      rw [(hagree_Mg w hw_inM).1]
      exact hcurv_mid_g w ⟨hw_inM.1, hlt, by linarith only [hw3], by linarith only [hw4]⟩
    · push Not at hlt
      have hw_ext_in : w ∈ almostFlatLogRegion ((9 / 10 : ℝ) * R₂) (w_ext * R₂) α_M m :=
        ⟨lt_of_lt_of_le (Real.log_lt_log (by positivity) (by linarith only [hR₂_pos])) hlt,
          hw2.trans_lt (Real.log_lt_log (by positivity) (by nlinarith only [hw_ext_gt, hR₂_pos])),
          by rw [hα_mid_eq] at hw3; rw [hα_M_eq]; nlinarith only [hw3, hk1_1, Real.pi_pos],
          by rw [hα_mid_eq] at hw4; rw [hα_M_eq]; nlinarith only [hw4, hk2_3, Real.pi_pos]⟩
      exact hcurv_M_ext w hw_ext_in
  -- 2. Combined `(II.2.14)` separation bound on `[r_base, 2 * R₂] × [α_mid, α_mid + 2π]`
  have hsublin_M_all : ∀ θ : ℝ, α_mid ≤ θ → θ ≤ α_mid + 2 * Real.pi →
      ∀ t ∈ Icc r_base (2 * R₂),
        u_M ((Real.log t : ℂ) + (θ : ℂ) * I + logarithmicGraphStep) -
          u_M ((Real.log t : ℂ) + (θ : ℂ) * I) ≤
          3 * Real.pi * ε_init * r_base * Real.sqrt (t / r_base) := by
    intro θ hθ1 hθ2 t ht
    have ht_pos : 0 < t := hr_base_pos.trans_le ht.1
    by_cases hlt : t < R₂
    · have hw1 : (Real.log t : ℂ) + (θ : ℂ) * I ∈ almostFlatLogRegion r₂ R₂ α_M m :=
        ⟨by simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_zero, add_zero]; exact Real.log_lt_log hr₂ (by dsimp only [r_base] at ht; linarith only [hr₂, h2r₂, hr_init_gt10, ht.1]),
          by simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_zero, add_zero]; exact Real.log_lt_log ht_pos hlt,
          by simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
            add_zero, zero_add]; rw [hα_mid_eq] at hθ1; rw [hα_M_eq]; nlinarith only [hθ1, hk1_1, Real.pi_pos],
          by simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
            add_zero, zero_add]; rw [hα_mid_eq] at hθ2; rw [hα_M_eq]; nlinarith only [hθ2, hk2_3, Real.pi_pos]⟩
      have hw2 : (Real.log t : ℂ) + (θ : ℂ) * I + logarithmicGraphStep ∈ almostFlatLogRegion r₂ R₂ α_M m :=
        ⟨by simpa [logarithmicGraphStep] using hw1.1, by simpa [logarithmicGraphStep] using hw1.2.1,
          by rw [him_step]; simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
            add_zero, zero_add]; rw [hα_mid_eq] at hθ1; rw [hα_M_eq]; nlinarith only [hθ1, hk1_1, Real.pi_pos],
          by rw [him_step]; simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
            add_zero, zero_add]; rw [hα_mid_eq] at hθ2; rw [hα_M_eq]; nlinarith only [hθ2, hk2_3, Real.pi_pos]⟩
      rw [(hagree_Mg _ hw1).2, (hagree_Mg _ hw2).2]
      exact hsublin_g θ hθ1 hθ2 t ht.1 hlt
    · push Not at hlt
      have h1 := hsublin_M θ (by rw [← hα_mid_eq]; exact hθ1)
        (by rw [show α_sub + 2 * Real.pi * ((k_mid + 1 : ℕ) : ℝ) = α_mid + 2 * Real.pi by
              rw [hα_mid_eq]; push_cast; ring]; exact hθ2) t hlt ht.2
      have hR2_le : u_M ((Real.log R₂ : ℂ) + (θ : ℂ) * I + logarithmicGraphStep) -
          u_M ((Real.log R₂ : ℂ) + (θ : ℂ) * I) ≤
          3 * Real.pi * ε_init * r_base * Real.sqrt (R₂ / r_base) := by
        let f : ℝ → ℝ := fun s =>
          u_M ((Real.log s : ℂ) + (θ : ℂ) * I + logarithmicGraphStep) -
            u_M ((Real.log s : ℂ) + (θ : ℂ) * I)
        let g : ℝ → ℝ := fun s => 3 * Real.pi * ε_init * r_base * Real.sqrt (s / r_base)
        have hmem1 : (Real.log R₂ : ℂ) + (θ : ℂ) * I ∈ almostFlatLogRegion r₂ (w_ext * R₂) α_M m :=
          ⟨by simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
              sub_zero, add_zero]; exact Real.log_lt_log hr₂ (by linarith only [hr₂, h2r₂, hr_init_gt10, hR₂_ge]),
            by simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
              sub_zero, add_zero]; exact Real.log_lt_log hR₂_pos (by nlinarith only [hw_ext_gt, hR₂_pos]),
            by simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
              add_zero, zero_add]; rw [hα_mid_eq] at hθ1; rw [hα_M_eq]; nlinarith only [hθ1, hk1_1, Real.pi_pos],
            by simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
              add_zero, zero_add]; rw [hα_mid_eq] at hθ2; rw [hα_M_eq]; nlinarith only [hθ2, hk2_3, Real.pi_pos]⟩
        have hmem2 : (Real.log R₂ : ℂ) + (θ : ℂ) * I + logarithmicGraphStep ∈ almostFlatLogRegion r₂ (w_ext * R₂) α_M m :=
          ⟨by simpa [logarithmicGraphStep] using hmem1.1, by simpa [logarithmicGraphStep] using hmem1.2.1,
            by rw [him_step]; simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
              add_zero, zero_add]; rw [hα_mid_eq] at hθ1; rw [hα_M_eq]; nlinarith only [hθ1, hk1_1, Real.pi_pos],
            by rw [him_step]; simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
              add_zero, zero_add]; rw [hα_mid_eq] at hθ2; rw [hα_M_eq]; nlinarith only [hθ2, hk2_3, Real.pi_pos]⟩
        have hf_cont : ContinuousAt f R₂ := by
          have hlog_c : ContinuousAt (fun s : ℝ => (Real.log s : ℂ) + (θ : ℂ) * I) R₂ :=
            (Complex.continuous_ofReal.continuousAt.comp (f := Real.log) (Real.continuousAt_log hR₂_pos.ne')).add continuousAt_const
          exact ((hmg_M.smooth _ hmem2).continuousAt.comp
              (f := fun s : ℝ => (Real.log s : ℂ) + (θ : ℂ) * I + logarithmicGraphStep)
              (hlog_c.add continuousAt_const)).sub
            ((hmg_M.smooth _ hmem1).continuousAt.comp
              (f := fun s : ℝ => (Real.log s : ℂ) + (θ : ℂ) * I) hlog_c)
        have hg_cont : ContinuousAt g R₂ :=
          continuousAt_const.mul (Real.continuous_sqrt.continuousAt.comp
            (f := fun s : ℝ => s / r_base) (continuousAt_id.div_const r_base))
        have hle_left : ∀ s ∈ Ico r_base R₂, f s ≤ g s := fun s hs => by
          have hs_pos : 0 < s := hr_base_pos.trans_le hs.1
          have hw1 : (Real.log s : ℂ) + (θ : ℂ) * I ∈ almostFlatLogRegion r₂ R₂ α_M m :=
            ⟨by simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
                sub_zero, add_zero]; exact Real.log_lt_log hr₂ (by dsimp only [r_base] at hs; linarith only [hr₂, h2r₂, hr_init_gt10, hs.1]),
              by simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
                sub_zero, add_zero]; exact Real.log_lt_log hs_pos hs.2, hmem1.2.2⟩
          have hw2 : (Real.log s : ℂ) + (θ : ℂ) * I + logarithmicGraphStep ∈ almostFlatLogRegion r₂ R₂ α_M m :=
            ⟨by simpa [logarithmicGraphStep] using hw1.1, by simpa [logarithmicGraphStep] using hw1.2.1, hmem2.2.2⟩
          dsimp only [f, g]; rw [(hagree_Mg _ hw1).2, (hagree_Mg _ hw2).2]
          exact hsublin_g θ hθ1 hθ2 s hs.1 hs.2
        have hmem_nhds : Ico r_base R₂ ∈ 𝓝[<] R₂ :=
          Ico_mem_nhdsLT (by dsimp only [r_base]; linarith only [hr_init_pos, hR₂_ge])
        exact le_of_tendsto_of_tendsto (hf_cont.tendsto.mono_left nhdsWithin_le_nhds)
          (hg_cont.tendsto.mono_left nhdsWithin_le_nhds) (by
            filter_upwards [hmem_nhds] with s hs; exact hle_left s hs)
      have hsqrt_mul : Real.sqrt (t / R₂) * Real.sqrt (R₂ / r_base) = Real.sqrt (t / r_base) := by
        rw [← Real.sqrt_mul (div_nonneg ht_pos.le hR₂_pos.le)]
        congr 1; field_simp [hR₂_pos.ne', hr_base_pos.ne']
      have hmul := mul_le_mul_of_nonneg_left hR2_le (Real.sqrt_nonneg (t / R₂))
      have hrearr : Real.sqrt (t / R₂) * (3 * Real.pi * ε_init * r_base * Real.sqrt (R₂ / r_base)) =
          3 * Real.pi * ε_init * r_base * (Real.sqrt (t / R₂) * Real.sqrt (R₂ / r_base)) := by ring
      rw [hrearr, hsqrt_mul] at hmul
      exact h1.trans hmul
  -- 3. Double even-`2π` gradient reset on `cm1LogBand r₂ (2 * R₂) α_mid (α_mid + 3π)`
  have hr_base_collar : (8 / 7 : ℝ) * r₂ < r_base * Real.exp (-1) := by
    have he1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have he_inv : (1 / 3 : ℝ) < Real.exp (-1) := by
      rw [Real.exp_neg, ← one_div]; exact (one_div_lt_one_div (by norm_num) (Real.exp_pos 1)).mpr he1
    dsimp only [r_base]; nlinarith only [he_inv, hr₂, h2r₂, hr_init_gt10]
  have h2R2_collar : 2 * R₂ * Real.exp 1 < (8 / 9 : ℝ) * w_ext * R₂ := by
    have he1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    nlinarith only [he1, hw_ext_gt, hR₂_pos]
  have hsub_M_ext : cm1LogBand ((8 / 7 : ℝ) * r₂) ((8 / 9 : ℝ) * w_ext * R₂)
      (α_M + 2 * Real.pi) (α_M + 2 * Real.pi + 2 * Real.pi * ((m - 2 : ℕ) : ℝ)) ⊆
      almostFlatLogRegion r₂ (w_ext * R₂) α_M m := fun w hw => by
    have hm_cast : ((m - 2 : ℕ) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (show m - 2 + 1 ≤ m by omega)
    exact ⟨lt_trans (Real.log_lt_log hr₂ (by linarith only [hr₂])) hw.1,
      hw.2.1.trans (Real.log_lt_log (by positivity) (by nlinarith only [hw_ext_gt, hR₂_pos])),
      by linarith only [hw.2.2.1, Real.pi_pos], by nlinarith only [hw.2.2.2, hm_cast, Real.pi_pos]⟩
  have hreset_k : ∀ k_idx : ℤ, k_idx = k_mid_int ∨ k_idx = k_mid_int + 1 →
      ∀ w : ℂ, Real.log r_base ≤ w.re → w.re ≤ Real.log (2 * R₂) →
        (k_idx : ℝ) * (2 * Real.pi) ≤ w.im → w.im ≤ (k_idx : ℝ) * (2 * Real.pi) + 2 * Real.pi →
        ∀ d : ℂ, |fderiv ℝ u_M w d| ≤ τ₀ * Real.exp w.re * ‖d‖ := by
    intro k_idx hk_cases
    have hθ_k_eq : (k_idx : ℝ) * (2 * Real.pi) = α_mid ∨ (k_idx : ℝ) * (2 * Real.pi) = α_mid + 2 * Real.pi := by
      rcases hk_cases with rfl | rfl
      · exact Or.inl hα_mid_def.symm
      · right; rw [hα_mid_def]; push_cast; ring
    have hθ_lo_k : α_M + 2 * Real.pi < (k_idx : ℝ) * (2 * Real.pi) - 1 := by
      rcases hθ_k_eq with h | h <;> rw [h, hα_mid_eq, hα_M_eq] <;> nlinarith only [hk1_2, Real.pi_gt_three]
    have hθ_hi_k : (k_idx : ℝ) * (2 * Real.pi) + 2 * Real.pi + 1 <
        α_M + 2 * Real.pi + 2 * Real.pi * ((m - 2 : ℕ) : ℝ) := by
      rcases hθ_k_eq with h | h <;> rw [h, hα_mid_eq, hα_M_eq] <;> nlinarith only [hk2_m2_4, Real.pi_gt_three]
    exact cm1_thmII021_reset_even_pi ctx (k := k_idx) (by positivity) hτ_eff_pos hr_base_collar
      (by dsimp only [r_base]; linarith only [hr_init_pos, hR₂_ge]) h2R2_collar hθ_lo_k hθ_hi_k
      (hmg_M.continuous.mono hsub_M_ext)
      (fun w hw => hmg_M.graph w (hsub_M_ext hw))
      (fun w hw => hmg_M.smooth w (hsub_M_ext hw))
      (fun w hw => hmg_M.minimal w (hsub_M_ext hw))
      (fun w hw d => (cm1_afm_slope_of_gradient (by norm_num [spacerKappaPrime]) (hmg_M.gradient w (hsub_M_ext hw)) d).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by norm_num [spacerKappaPrime] : spacerKappaPrime ≤ 1 / 2)
            (Real.exp_pos _).le) (norm_nonneg d)))
      (fun w hw hw' => hord_M_ext w hw hw')
      (fun d => by
        set w_st : ℂ := (Real.log r_base : ℂ) + (((k_idx : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I
        have hw_st_in : w_st ∈ almostFlatLogRegion r₂ r_init α_M m :=
          ⟨by simp only [w_st, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
              mul_one, sub_zero, add_zero]; exact Real.log_lt_log hr₂ (by dsimp only [r_base]; linarith only [hr₂, h2r₂, hr_init_gt10]),
            by simp only [w_st, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
              mul_one, sub_zero, add_zero]; exact Real.log_lt_log hr_base_pos (by dsimp only [r_base]; linarith only [hr_init_pos]),
            by simp only [w_st, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
              add_zero, zero_add]
               rcases hθ_k_eq with h | h <;> rw [h, hα_mid_eq, hα_M_eq] <;> nlinarith only [hk1_2, Real.pi_pos],
            by simp only [w_st, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
              add_zero, zero_add]
               rcases hθ_k_eq with h | h <;> rw [h, hα_mid_eq, hα_M_eq] <;> nlinarith only [hk2_3, Real.pi_pos]⟩
        have hgerm : u_M =ᶠ[𝓝 w_st] u_s0 :=
          Filter.eventually_of_mem ((cm1LogBand_isOpen _ _ _ _).mem_nhds hw_st_in) fun z hz => by
            have hz_R2 : z ∈ almostFlatLogRegion r₂ R₂ α_M m :=
              ⟨hz.1, hz.2.1.trans_le (Real.log_le_log hr_init_pos hR₂_ge), hz.2.2⟩
            have hz_B0 : z ∈ cm1LogBand r₂ r_init (-((N_tot : ℝ) * Real.pi) - 1 / 4) ((N_tot : ℝ) * Real.pi + 1 / 4) :=
              ⟨hz.1, hz.2.1,
                by rw [hα_M_eq] at hz; nlinarith only [hsub_in_band.1, hz.2.2.1, (Nat.cast_nonneg k_M : (0 : ℝ) ≤ (k_M : ℝ)), Real.pi_pos],
                by rw [hα_M_eq] at hz; nlinarith only [hsub_in_band.2, hz.2.2.2, hkm, Real.pi_pos]⟩
            rw [(hagree_Mg z hz_R2).2, (hagree_g0 z hz_B0).2]
        rw [hgerm.fderiv_eq]
        have hw_st_s0 : w_st ∈ almostFlatLogRegion r₂ r_init α_0 N_init :=
          ⟨hw_st_in.1, hw_st_in.2.1,
            by rw [hα_M_eq] at hw_st_in; linarith only [hα₀_lo_band, hsub_in_band.1, hw_st_in.2.2.1,
              show 0 ≤ 2 * Real.pi * (k_M : ℝ) by positivity],
            by rw [hα_M_eq] at hw_st_in; nlinarith only [hα₀_hi_band, hsub_in_band.2, hw_st_in.2.2.2, hkm, Real.pi_pos]⟩
        have h1 := cm1_afm_slope_of_gradient hε_init_pos.le (hmg_s0.gradient w_st hw_st_s0) d
        have hre_st : w_st.re = Real.log r_base := by simp [w_st]
        rw [hre_st, Real.exp_log hr_base_pos] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (by rw [← hε₁_eq]; linarith only [hε_init_le_ε1, hε₁_pos]) hr_base_pos.le) (norm_nonneg d)))
      (fun w hw1 hw2 hw3 hw4 => by
        rw [← hε₁_eq]
        exact hcurv_M_all w hw1 hw2
          (by rcases hθ_k_eq with h | h <;> linarith only [h, hw3, Real.pi_pos])
          (by rcases hθ_k_eq with h | h <;> linarith only [h, hw4, Real.pi_pos]))
      (fun t ht => by
        have hsub := hsublin_M_all ((k_idx : ℝ) * (2 * Real.pi))
          (by rcases hθ_k_eq with h | h <;> linarith only [h, Real.pi_pos])
          (by rcases hθ_k_eq with h | h <;> linarith only [h, Real.pi_pos]) t ht
        have ht_pos : 0 < t := hr_base_pos.trans_le ht.1
        have ht_gt_87 : (8 / 7 : ℝ) * r₂ < t := by
          dsimp only [r_base] at ht; linarith only [hr₂, h2r₂, hr_init_gt10, ht.1]
        have hord_t : u_M ((Real.log t : ℂ) + (((k_idx : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I) <
            u_M ((Real.log t : ℂ) + (((k_idx : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I + logarithmicGraphStep) := by
          have h1 : (Real.log t : ℂ) + (((k_idx : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I ∈
              almostFlatLogRegion ((8 / 7 : ℝ) * r₂) ((8 / 9 : ℝ) * w_ext * R₂) (α_M + 2 * Real.pi) (m - 2) :=
            ⟨by simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
                sub_zero, add_zero]; exact Real.log_lt_log (by positivity) ht_gt_87,
              by simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
                sub_zero, add_zero]; exact Real.log_lt_log ht_pos (by nlinarith only [ht.2, hw_ext_gt, hR₂_pos]),
              by simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
                add_zero, zero_add]; rcases hθ_k_eq with h | h <;> rw [h, hα_mid_eq, hα_M_eq] <;> nlinarith only [hk1_2, Real.pi_pos],
              by simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
                add_zero, zero_add]; rcases hθ_k_eq with h | h <;> rw [h, hα_mid_eq, hα_M_eq] <;> nlinarith only [hk2_m2_4, Real.pi_pos]⟩
          have h2 : (Real.log t : ℂ) + (((k_idx : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I + logarithmicGraphStep ∈
              almostFlatLogRegion ((8 / 7 : ℝ) * r₂) ((8 / 9 : ℝ) * w_ext * R₂) (α_M + 2 * Real.pi) (m - 2) :=
            ⟨by simpa [logarithmicGraphStep] using h1.1, by simpa [logarithmicGraphStep] using h1.2.1,
              by rw [him_step]; simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
                add_zero, zero_add]; rcases hθ_k_eq with h | h <;> rw [h, hα_mid_eq, hα_M_eq] <;> nlinarith only [hk1_2, Real.pi_pos],
              by rw [him_step]; simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
                add_zero, zero_add]; rcases hθ_k_eq with h | h <;> rw [h, hα_mid_eq, hα_M_eq] <;> nlinarith only [hk2_m2_4, Real.pi_pos]⟩
          exact hord_M_ext _ h1 h2
        rw [abs_of_pos (by linarith only [hord_t])]
        refine hsub.trans ?_
        have hfac : 0 ≤ Real.pi * r_base * Real.sqrt (t / r_base) := by positivity
        rw [← hε₁_eq]; nlinarith only [hε_init_le_ε1, hε₁_pos, hfac])
  have hsl_M_reset : ∀ w ∈ cm1LogBand r₂ (2 * R₂) α_mid (α_mid + 3 * Real.pi),
      ∀ d : ℂ, |fderiv ℝ u_M w d| ≤ τ₀ * Real.exp w.re * ‖d‖ := by
    intro w hw d
    by_cases hlt : w.re < Real.log r_base
    · have hw_in : w ∈ almostFlatLogRegion r₂ r_init α_M m :=
        ⟨hw.1, hlt.trans (Real.log_lt_log hr_base_pos (by dsimp only [r_base]; linarith only [hr_init_pos])),
          by rw [hα_mid_eq] at hw; rw [hα_M_eq]; nlinarith only [hw.2.2.1, hk1_1, Real.pi_pos],
          by rw [hα_mid_eq] at hw; rw [hα_M_eq]; nlinarith only [hw.2.2.2, hk2_2, Real.pi_pos]⟩
      have hgerm : u_M =ᶠ[𝓝 w] u_s0 :=
        Filter.eventually_of_mem ((cm1LogBand_isOpen _ _ _ _).mem_nhds hw_in) fun z hz => by
          have hz_R2 : z ∈ almostFlatLogRegion r₂ R₂ α_M m :=
            ⟨hz.1, hz.2.1.trans_le (Real.log_le_log hr_init_pos hR₂_ge), hz.2.2⟩
          have hz_B0 : z ∈ cm1LogBand r₂ r_init (-((N_tot : ℝ) * Real.pi) - 1 / 4) ((N_tot : ℝ) * Real.pi + 1 / 4) :=
            ⟨hz.1, hz.2.1,
              by rw [hα_M_eq] at hz; linarith only [hsub_in_band.1, hz.2.2.1, show 0 ≤ 2 * Real.pi * (k_M : ℝ) by positivity],
              by rw [hα_M_eq] at hz; nlinarith only [hsub_in_band.2, hz.2.2.2, hkm, Real.pi_pos]⟩
          rw [(hagree_Mg z hz_R2).2, (hagree_g0 z hz_B0).2]
      rw [hgerm.fderiv_eq]
      have hw_s0 : w ∈ almostFlatLogRegion r₂ r_init α_0 N_init :=
        ⟨hw_in.1, hw_in.2.1, by linarith only [hα₀_lo_band, hα_mid_in.1, hw.2.2.1],
          by linarith only [hα₀_hi_band, hα_mid_in.2, hw.2.2.2]⟩
      exact (cm1_afm_slope_of_gradient hε_init_pos.le (hmg_s0.gradient w hw_s0) d).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hε_init_le_τ₀ (Real.exp_pos _).le) (norm_nonneg d))
    · push Not at hlt
      by_cases hmid : w.im ≤ α_mid + 2 * Real.pi
      · exact hreset_k k_mid_int (Or.inl rfl) w hlt hw.2.1.le (by rw [← hα_mid_def]; exact hw.2.2.1.le)
          (by rw [← hα_mid_def]; exact hmid) d
      · push Not at hmid
        have h2pi_eq : ((k_mid_int + 1 : ℤ) : ℝ) * (2 * Real.pi) = α_mid + 2 * Real.pi := by
          rw [hα_mid_def]; push_cast; ring
        exact hreset_k (k_mid_int + 1) (Or.inr rfl) w hlt hw.2.1.le
          (by rw [h2pi_eq]; exact hmid.le) (by rw [h2pi_eq]; linarith only [hw.2.2.2, Real.pi_pos]) d
  exact ⟨hsublin_M_all, hsl_M_reset⟩

/-! ## 3b. Step part A2: base-sheet height, trapped presence, and gap bounds on `(r₂, 2 * R₂)` -/

/-- Produces the remaining three base-sheet inputs for `cm1_spacer_lemmaII38_advance`:
1. Height `|u_M| ≤ R₂` on `cm1LogBand r₂ (2 * R₂) α_mid (α_mid + 3π)`;
2. Step gap `0 < u_M(w + 2πi) - u_M(w) ≤ δ₃ * ((44 / 100) * R₂)` on `cm1LogBand r₂ (2 * R₂) α_mid (α_mid + π)`;
3. Trapped vertical presence at `3/5 * R₂ ≤ r ≤ 3/2 * R₂`, `α_mid + 2π + 1/4 ≤ θ ≤ α_mid + 3π - 1/4`. -/
theorem cm1_thmII021_step_gap_pres
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M)
    {Ψ_s0 Ψ_g Ψ_M : ℂ → barrierRegularLocus ctx.Q} {u_s0 u_g u_M : ℂ → ℝ}
    {N_tot N_init m₀ k_M m : ℕ}
    {r₂ r_E r_init R₂ α_0 α_sub α_M α_mid w_ext τ_out ε_init δ₃ C_step : ℝ}
    (hr₂ : 0 < r₂) (h2r₂ : 2 * r₂ ≤ r_E) (hr_init_gt10 : 10 * r_E < r_init) (hR₂_ge : r_init ≤ R₂)
    (hw_ext_gt : 8 < w_ext) (h4R₂_Rf : 4 * R₂ < ctx.Rf)
    (hτ_out_le : τ_out ≤ 1 / 10 ^ 6)
    (hε_init_pos : 0 < ε_init)
    (hδ₃_eq : δ₃ = 10 * Real.pi * Real.sqrt 2 * ε_init)
    (hkM1 : 1 ≤ k_M) (hm_ge21 : 21 ≤ m) (hkMm : k_M + m ≤ m₀) (_hm2 : m + 2 ≤ m₀)
    (hα_M_eq : α_M = α_sub + 2 * Real.pi * (k_M : ℝ))
    (hα_mid_eq : α_mid = α_sub + 2 * Real.pi * ((k_M + m / 2 : ℕ) : ℝ))
    (hα₀_lo_band : α_0 < -((N_tot : ℝ) * Real.pi) - 1 / 4)
    (hα₀_hi_band : (N_tot : ℝ) * Real.pi + 1 / 4 < α_0 + 2 * Real.pi * (N_init : ℝ))
    (hsub_in_band : -((N_tot : ℝ) * Real.pi) ≤ α_sub ∧ α_sub + 2 * Real.pi * (m₀ : ℝ) ≤ (N_tot : ℝ) * Real.pi)
    (hα_mid_in : -((N_tot : ℝ) * Real.pi) ≤ α_mid ∧ α_mid + 3 * Real.pi ≤ (N_tot : ℝ) * Real.pi)
    (hmg_s0 : AlmostFlatMultigraph (regularLocusCartesian ctx.Q)
      (surfaceCurvatureScale (regularLocusCartesian ctx.Q))
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_s0 u_s0 r₂ r_init α_0 N_init ε_init)
    (hht_g : ∀ w ∈ cm1LogBand r₂ R₂ (-((N_tot : ℝ) * Real.pi) - 1 / 4) ((N_tot : ℝ) * Real.pi + 1 / 4),
      |u_g w| ≤ r₂ / 2 + τ_out * Real.exp w.re)
    (hagree_g0 : ∀ w ∈ cm1LogBand r₂ r_init (-((N_tot : ℝ) * Real.pi) - 1 / 4) ((N_tot : ℝ) * Real.pi + 1 / 4),
      Ψ_g w = Ψ_s0 w ∧ u_g w = u_s0 w)
    (hgap_g : ∀ w ∈ cm1LogBand r₂ R₂ (-((N_tot : ℝ) * Real.pi) - 1 / 4) ((N_tot : ℝ) * Real.pi + 1 / 4),
      w + logarithmicGraphStep ∈ cm1LogBand r₂ R₂ (-((N_tot : ℝ) * Real.pi) - 1 / 4) ((N_tot : ℝ) * Real.pi + 1 / 4) →
      0 < u_g (w + logarithmicGraphStep) - u_g w ∧
      u_g (w + logarithmicGraphStep) - u_g w ≤ 2 * C_step * δ₃ * Real.exp w.re)
    (hpres_g_sub : CM1SpacerVerticalPresence ctx u_g r₂ r_E α_sub m₀)
    (hmg_M : AlmostFlatMultigraph (regularLocusCartesian ctx.Q)
      (surfaceCurvatureScale (regularLocusCartesian ctx.Q))
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_M u_M r₂ (w_ext * R₂) α_M m spacerKappaPrime)
    (hagree_Mg : ∀ w ∈ almostFlatLogRegion r₂ R₂ α_M m, Ψ_M w = Ψ_g w ∧ u_M w = u_g w)
    (hord_M_ext : ∀ w ∈ almostFlatLogRegion ((8 / 7 : ℝ) * r₂) ((8 / 9 : ℝ) * w_ext * R₂) (α_M + 2 * Real.pi) (m - 2),
      w + logarithmicGraphStep ∈ almostFlatLogRegion ((8 / 7 : ℝ) * r₂) ((8 / 9 : ℝ) * w_ext * R₂) (α_M + 2 * Real.pi) (m - 2) →
      u_M w < u_M (w + logarithmicGraphStep))
    (hsublin_M_all : ∀ θ : ℝ, α_mid ≤ θ → θ ≤ α_mid + 2 * Real.pi →
      ∀ t ∈ Icc ((3 / 4 : ℝ) * r_init) (2 * R₂),
        u_M ((Real.log t : ℂ) + (θ : ℂ) * I + logarithmicGraphStep) -
          u_M ((Real.log t : ℂ) + (θ : ℂ) * I) ≤
          3 * Real.pi * ε_init * ((3 / 4 : ℝ) * r_init) * Real.sqrt (t / ((3 / 4 : ℝ) * r_init))) :
    (∀ w ∈ cm1LogBand r₂ (2 * R₂) α_mid (α_mid + 3 * Real.pi), |u_M w| ≤ R₂) ∧
    (∀ w ∈ cm1LogBand r₂ (2 * R₂) α_mid (α_mid + Real.pi),
      0 < u_M (w + logarithmicGraphStep) - u_M w ∧
      u_M (w + logarithmicGraphStep) - u_M w ≤ δ₃ * ((44 / 100 : ℝ) * R₂)) ∧
    (∀ (r θ : ℝ),
      (3 / 5 : ℝ) * R₂ ≤ r → r ≤ (3 / 2 : ℝ) * R₂ →
      α_mid + 2 * Real.pi + 1 / 4 ≤ θ → θ ≤ α_mid + 3 * Real.pi - 1 / 4 →
        ∃ y : M,
          ‖spatialGraphProjection 0 1 (ctx.Y y) - param_disk_minp_polar (r, θ)‖ < r / 128 ∧
          u_M (cm1SectorLog θ (spatialGraphProjection 0 1 (ctx.Y y)) - logarithmicGraphStep) < ctx.Y y 2 ∧
          ctx.Y y 2 < u_M (cm1SectorLog θ (spatialGraphProjection 0 1 (ctx.Y y)))) := by
  have hr_E_pos : 0 < r_E := by linarith only [hr₂, h2r₂]
  have hr_init_pos : 0 < r_init := by linarith only [hr_init_gt10, hr_E_pos]
  have hR₂_pos : 0 < R₂ := hr_init_pos.trans_le hR₂_ge
  set r_base : ℝ := (3 / 4 : ℝ) * r_init
  have hr_base_pos : 0 < r_base := by dsimp only [r_base]; positivity
  set k_mid : ℕ := k_M + m / 2
  set B_g := cm1LogBand r₂ R₂ (-((N_tot : ℝ) * Real.pi) - 1 / 4) ((N_tot : ℝ) * Real.pi + 1 / 4)
  have hk1_1 : (k_M : ℝ) + 1 ≤ (k_mid : ℝ) := by exact_mod_cast (show k_M + 1 ≤ k_mid by omega)
  have hk1_2 : (k_M : ℝ) + 2 ≤ (k_mid : ℝ) := by exact_mod_cast (show k_M + 2 ≤ k_mid by omega)
  have hk2_2 : (k_mid : ℝ) + 2 ≤ (k_M : ℝ) + (m : ℝ) := by exact_mod_cast (show k_mid + 2 ≤ k_M + m by omega)
  have hk2_m2_3 : (k_mid : ℝ) + 3 ≤ (k_M : ℝ) + ((m - 2 : ℕ) : ℝ) := by
    exact_mod_cast (show k_mid + 3 ≤ k_M + (m - 2) by omega)
  have hkm : (k_M : ℝ) + (m : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hkMm
  have him_step : ∀ z : ℂ, (z + logarithmicGraphStep).im = z.im + 2 * Real.pi := fun z => by
    simp [logarithmicGraphStep]
  have hmg_M_2R2 := cm1_almostFlatMultigraph_mono (r₁' := r₂) (r₂' := 2 * R₂) ctx hr₂ hr₂
    (by linarith only [hr₂, h2r₂, hr_init_gt10, hR₂_ge])
    le_rfl (by nlinarith only [hw_ext_gt, hR₂_pos]) le_rfl le_rfl (by norm_num [spacerKappaPrime]) le_rfl hmg_M
  have hht_M_2R2 : ∀ w ∈ almostFlatLogRegion r₂ (2 * R₂) α_M m,
      |u_M w| ≤ r₂ / 2 + spacerKappaPrime * Real.exp w.re :=
    cm1_thmII021_mvt_height hr₂ (by linarith only [hr₂, h2r₂, hr_init_gt10, hR₂_ge])
      (by linarith only [hR₂_pos] : (9 / 10 : ℝ) * R₂ < R₂) (by linarith only [hR₂_pos])
      (fun w hw => hmg_M_2R2.smooth w ⟨lt_trans (Real.log_lt_log hr₂ (by linarith only [hr₂, h2r₂, hr_init_gt10, hR₂_ge])) hw.1, hw.2⟩)
      (fun w hw => cm1_afm_slope_of_gradient (by norm_num [spacerKappaPrime])
        (hmg_M_2R2.gradient w ⟨lt_trans (Real.log_lt_log hr₂ (by linarith only [hr₂, h2r₂, hr_init_gt10, hR₂_ge])) hw.1, hw.2⟩))
      (fun w hw => by
        rw [(hagree_Mg w hw).2]
        have hw_Bg : w ∈ B_g :=
          ⟨hw.1, hw.2.1,
            by rw [hα_M_eq] at hw; linarith only [hsub_in_band.1, hw.2.2.1, show 0 ≤ 2 * Real.pi * (k_M : ℝ) by positivity],
            by rw [hα_M_eq] at hw; nlinarith only [hsub_in_band.2, hw.2.2.2, hkm, Real.pi_pos]⟩
        exact (hht_g w hw_Bg).trans (by
          have hle : τ_out ≤ spacerKappaPrime := hτ_out_le.trans (by norm_num [spacerKappaPrime])
          nlinarith only [hle, Real.exp_pos w.re]))
  have hsub_M_3pi : cm1LogBand r₂ (2 * R₂) α_mid (α_mid + 3 * Real.pi) ⊆
      almostFlatLogRegion r₂ (2 * R₂) α_M m := fun w hw =>
    ⟨hw.1, hw.2.1, by rw [hα_mid_eq] at hw; rw [hα_M_eq]; nlinarith only [hw.2.2.1, hk1_1, Real.pi_pos],
      by rw [hα_mid_eq] at hw; rw [hα_M_eq]; nlinarith only [hw.2.2.2, hk2_2, Real.pi_pos]⟩
  have hht_M_R2 : ∀ w ∈ cm1LogBand r₂ (2 * R₂) α_mid (α_mid + 3 * Real.pi), |u_M w| ≤ R₂ := fun w hw => by
    have h1 := hht_M_2R2 w (hsub_M_3pi hw)
    have hexp : Real.exp w.re < 2 * R₂ := by
      rw [← Real.exp_log (by positivity : 0 < 2 * R₂)]; exact Real.exp_lt_exp.mpr hw.2.1
    norm_num [spacerKappaPrime] at h1
    linarith only [h1, hexp, hr₂, h2r₂, hr_init_gt10, hR₂_ge]
  have hpres_M_adv := cm1_thmII021_base_trapped_presence (α_mid := α_mid) ctx hr₂ h2r₂
    (by linarith only [hr_init_gt10, hR₂_ge, hr_E_pos])
    (by norm_num [spacerKappaPrime]) (by norm_num [spacerKappaPrime]) h4R₂_Rf
    (by rw [hα_mid_eq, hα_M_eq]; nlinarith only [hk1_1, Real.pi_pos])
    (by rw [hα_mid_eq, hα_M_eq]; nlinarith only [hk2_2, Real.pi_pos])
    hmg_M_2R2
    (fun w hw hw' => by
      have hw_b : w ∈ cm1LogBand r₂ (2 * R₂) α_M (α_M + 2 * Real.pi * (m : ℝ)) := hw
      have hw'_b : w + ((1 : ℕ) : ℂ) * logarithmicGraphStep ∈ cm1LogBand r₂ (2 * R₂) α_M (α_M + 2 * Real.pi * (m : ℝ)) := by
        rw [Nat.cast_one, one_mul]; exact ⟨hw'.1, hw'.2.1, hw'.2.2.1, hw'.2.2.2⟩
      have hg := cm1_thmII021_mvt_angle_gap (by norm_num [spacerKappaPrime]) hmg_M_2R2.smooth
        (fun z hz => cm1_afm_slope_of_gradient (by norm_num [spacerKappaPrime]) (hmg_M_2R2.gradient z hz))
        (k := 1) hw_b hw'_b
      simp only [Nat.cast_one, one_mul, mul_one] at hg
      exact hg.trans (mul_le_mul_of_nonneg_right
        (by have hpi := Real.pi_lt_d2; norm_num [spacerKappaPrime] at *; nlinarith only [hpi])
        (Real.exp_pos _).le))
    hht_M_2R2
    (fun w hw hw' => by
      have hsub_M : ∀ z ∈ almostFlatLogRegion r₂ r_E α_M m, z ∈ almostFlatLogRegion r₂ r_E α_sub m₀ := fun z hz =>
        ⟨hz.1, hz.2.1, by rw [hα_M_eq] at hz; linarith only [hz.2.2.1, show 0 ≤ 2 * Real.pi * (k_M : ℝ) by positivity],
          by rw [hα_M_eq] at hz; nlinarith only [hz.2.2.2, hkm, Real.pi_pos]⟩
      obtain ⟨q, hqp, hqlo, hqhi⟩ := hpres_g_sub w (hsub_M w hw) (hsub_M _ hw')
      have hw_R2 : w ∈ almostFlatLogRegion r₂ R₂ α_M m :=
        ⟨hw.1, hw.2.1.trans (Real.log_lt_log hr_E_pos (by linarith only [hr_init_gt10, hR₂_ge, hr_E_pos])), hw.2.2⟩
      have hw'_R2 : w + logarithmicGraphStep ∈ almostFlatLogRegion r₂ R₂ α_M m :=
        ⟨hw'.1, hw'.2.1.trans (Real.log_lt_log hr_E_pos (by linarith only [hr_init_gt10, hR₂_ge, hr_E_pos])), hw'.2.2⟩
      rw [(hagree_Mg w hw_R2).2, (hagree_Mg _ hw'_R2).2]
      exact ⟨q, hqp, hqlo, hqhi⟩)
  have hgap_M_adv : ∀ w ∈ cm1LogBand r₂ (2 * R₂) α_mid (α_mid + Real.pi),
      0 < u_M (w + logarithmicGraphStep) - u_M w ∧
      u_M (w + logarithmicGraphStep) - u_M w ≤ δ₃ * ((44 / 100 : ℝ) * R₂) := by
    intro w hw
    have ht_pos : 0 < Real.exp w.re := Real.exp_pos w.re
    have ht_lt : Real.exp w.re < 2 * R₂ := by
      rw [← Real.exp_log (by positivity : 0 < 2 * R₂)]; exact Real.exp_lt_exp.mpr hw.2.1
    have hgt : 0 < u_M (w + logarithmicGraphStep) - u_M w := by
      by_cases hlt : Real.exp w.re < R₂
      · have hw_M : w ∈ almostFlatLogRegion r₂ R₂ α_M m :=
          ⟨hw.1, by rw [← Real.log_exp w.re]; exact Real.log_lt_log ht_pos hlt,
            (hsub_M_3pi ⟨hw.1, hw.2.1, hw.2.2.1, by linarith only [hw.2.2.2, Real.pi_pos]⟩).2.2⟩
        have hw_Bg : w ∈ B_g := ⟨hw_M.1, hw_M.2.1, by linarith only [hα_mid_in.1, hw.2.2.1],
          by linarith only [hα_mid_in.2, hw.2.2.2, Real.pi_pos]⟩
        have hw'_Bg : w + logarithmicGraphStep ∈ B_g :=
          ⟨by simpa [logarithmicGraphStep] using hw_M.1, by simpa [logarithmicGraphStep] using hw_M.2.1,
            by rw [him_step]; linarith only [hα_mid_in.1, hw.2.2.1, Real.pi_pos],
            by rw [him_step]; linarith only [hα_mid_in.2, hw.2.2.2]⟩
        have hw'_M : w + logarithmicGraphStep ∈ almostFlatLogRegion r₂ R₂ α_M m :=
          ⟨hw'_Bg.1, hw'_Bg.2.1,
            by rw [him_step]; rw [hα_mid_eq] at hw; rw [hα_M_eq]; nlinarith only [hw.2.2.1, hk1_1, Real.pi_pos],
            by rw [him_step]; rw [hα_mid_eq] at hw; rw [hα_M_eq]; nlinarith only [hw.2.2.2, hk2_2, Real.pi_pos]⟩
        rw [(hagree_Mg w hw_M).2, (hagree_Mg _ hw'_M).2]
        exact (hgap_g w hw_Bg hw'_Bg).1
      · push Not at hlt
        have h1 : w ∈ almostFlatLogRegion ((8 / 7 : ℝ) * r₂) ((8 / 9 : ℝ) * w_ext * R₂) (α_M + 2 * Real.pi) (m - 2) :=
          ⟨by rw [← Real.log_exp w.re]; exact Real.log_lt_log (by positivity) (by linarith only [hlt, hr₂, h2r₂, hr_init_gt10, hR₂_ge]),
            hw.2.1.trans (Real.log_lt_log (by positivity) (by nlinarith only [hw_ext_gt, hR₂_pos])),
            by rw [hα_mid_eq] at hw; rw [hα_M_eq]; nlinarith only [hw.2.2.1, hk1_2, Real.pi_pos],
            by rw [hα_mid_eq] at hw; rw [hα_M_eq]; nlinarith only [hw.2.2.2, hk2_m2_3, Real.pi_pos]⟩
        have h2 : w + logarithmicGraphStep ∈
            almostFlatLogRegion ((8 / 7 : ℝ) * r₂) ((8 / 9 : ℝ) * w_ext * R₂) (α_M + 2 * Real.pi) (m - 2) :=
          ⟨by simpa [logarithmicGraphStep] using h1.1, by simpa [logarithmicGraphStep] using h1.2.1,
            by rw [him_step]; rw [hα_mid_eq] at hw; rw [hα_M_eq]; nlinarith only [hw.2.2.1, hk1_2, Real.pi_pos],
            by rw [him_step]; rw [hα_mid_eq] at hw; rw [hα_M_eq]; nlinarith only [hw.2.2.2, hk2_m2_3, Real.pi_pos]⟩
        linarith only [hord_M_ext w h1 h2]
    refine ⟨hgt, ?_⟩
    by_cases hlt : Real.exp w.re < r_base
    · have hw_M : w ∈ almostFlatLogRegion r₂ r_init α_M m :=
        ⟨hw.1, by rw [← Real.log_exp w.re]; exact Real.log_lt_log ht_pos (by dsimp only [r_base] at hlt; linarith only [hlt, hr_init_pos]),
          (hsub_M_3pi ⟨hw.1, hw.2.1, hw.2.2.1, by linarith only [hw.2.2.2, Real.pi_pos]⟩).2.2⟩
      have hw'_M : w + logarithmicGraphStep ∈ almostFlatLogRegion r₂ r_init α_M m :=
        ⟨by simpa [logarithmicGraphStep] using hw_M.1, by simpa [logarithmicGraphStep] using hw_M.2.1,
          by rw [him_step]; linarith only [hw_M.2.2.1, Real.pi_pos],
          by rw [him_step]; rw [hα_mid_eq] at hw; rw [hα_M_eq]; nlinarith only [hw.2.2.2, hk2_2, Real.pi_pos]⟩
      have hw_s0 : w ∈ cm1LogBand r₂ r_init α_0 (α_0 + 2 * Real.pi * (N_init : ℝ)) :=
        ⟨hw_M.1, hw_M.2.1, by linarith only [hα₀_lo_band, hα_mid_in.1, hw.2.2.1],
          by linarith only [hα₀_hi_band, hα_mid_in.2, hw.2.2.2, Real.pi_pos]⟩
      have hw'_s0 : w + ((1 : ℕ) : ℂ) * logarithmicGraphStep ∈ cm1LogBand r₂ r_init α_0 (α_0 + 2 * Real.pi * (N_init : ℝ)) := by
        rw [Nat.cast_one, one_mul]
        exact ⟨hw'_M.1, hw'_M.2.1,
          by rw [him_step]; linarith only [hα₀_lo_band, hα_mid_in.1, hw.2.2.1, Real.pi_pos],
          by rw [him_step]; linarith only [hα₀_hi_band, hα_mid_in.2, hw.2.2.2]⟩
      have hw_B0 : w ∈ cm1LogBand r₂ r_init (-((N_tot : ℝ) * Real.pi) - 1 / 4) ((N_tot : ℝ) * Real.pi + 1 / 4) :=
        ⟨hw_M.1, hw_M.2.1, by linarith only [hα_mid_in.1, hw.2.2.1], by linarith only [hα_mid_in.2, hw.2.2.2, Real.pi_pos]⟩
      have hw'_B0 : w + logarithmicGraphStep ∈ cm1LogBand r₂ r_init (-((N_tot : ℝ) * Real.pi) - 1 / 4) ((N_tot : ℝ) * Real.pi + 1 / 4) :=
        ⟨hw'_M.1, hw'_M.2.1,
          by rw [him_step]; linarith only [hα_mid_in.1, hw.2.2.1, Real.pi_pos],
          by rw [him_step]; linarith only [hα_mid_in.2, hw.2.2.2]⟩
      rw [(hagree_Mg w ⟨hw_M.1, hw_M.2.1.trans_le (Real.log_le_log hr_init_pos hR₂_ge), hw_M.2.2⟩).2,
        (hagree_Mg _ ⟨hw'_M.1, hw'_M.2.1.trans_le (Real.log_le_log hr_init_pos hR₂_ge), hw'_M.2.2⟩).2,
        (hagree_g0 w hw_B0).2, (hagree_g0 _ hw'_B0).2]
      have hg := cm1_thmII021_mvt_angle_gap hε_init_pos.le hmg_s0.smooth
        (fun z hz => cm1_afm_slope_of_gradient hε_init_pos.le (hmg_s0.gradient z hz))
        (k := 1) hw_s0 hw'_s0
      simp only [Nat.cast_one, one_mul, mul_one] at hg
      have hle := (le_abs_self _).trans hg
      have hsqrt2 : 1 ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      have hr_le_R2 : Real.exp w.re ≤ R₂ := by dsimp only [r_base] at hlt; linarith only [hlt, hR₂_ge, hr_init_pos]
      have h1 : 2 * Real.pi * ε_init * Real.exp w.re ≤ 2 * Real.pi * ε_init * R₂ :=
        mul_le_mul_of_nonneg_left hr_le_R2 (by positivity)
      have h2 : 2 * Real.pi * ε_init * R₂ ≤ 2 * Real.pi * ε_init * R₂ * Real.sqrt 2 :=
        le_mul_of_one_le_right (by positivity) hsqrt2
      have h3 : 2 * Real.pi * ε_init * R₂ * Real.sqrt 2 ≤ δ₃ * ((44 / 100 : ℝ) * R₂) := by
        rw [hδ₃_eq]
        have hpos_f : 0 ≤ Real.pi * ε_init * R₂ * Real.sqrt 2 := by positivity
        nlinarith only [hpos_f]
      linarith only [hle, h1, h2, h3]
    · push Not at hlt
      have hsub := hsublin_M_all w.im hw.2.2.1.le (by linarith only [hw.2.2.2, Real.pi_pos])
        (Real.exp w.re) ⟨hlt, ht_lt.le⟩
      have hw_eq : (Real.log (Real.exp w.re) : ℂ) + (w.im : ℂ) * I = w := by
        rw [Real.log_exp]; exact Complex.re_add_im w
      rw [hw_eq] at hsub
      have hsqrt_bd : r_base * Real.sqrt (Real.exp w.re / r_base) ≤ Real.sqrt 2 * R₂ := by
        have h1 : (r_base * Real.sqrt (Real.exp w.re / r_base)) ^ 2 = r_base * Real.exp w.re := by
          rw [mul_pow, Real.sq_sqrt (div_nonneg ht_pos.le hr_base_pos.le)]; field_simp [hr_base_pos.ne']
        have h2 : (Real.sqrt 2 * R₂) ^ 2 = 2 * R₂ ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
        have hrb_le : r_base ≤ R₂ := by dsimp only [r_base]; linarith only [hr_init_pos, hR₂_ge]
        have hsq_le : (r_base * Real.sqrt (Real.exp w.re / r_base)) ^ 2 ≤ (Real.sqrt 2 * R₂) ^ 2 := by
          rw [h1, h2]; nlinarith only [hrb_le, ht_lt, hr_base_pos, hR₂_pos]
        nlinarith only [hsq_le, show 0 ≤ r_base * Real.sqrt (Real.exp w.re / r_base) by positivity,
          show 0 ≤ Real.sqrt 2 * R₂ by positivity]
      have hmul := mul_le_mul_of_nonneg_left hsqrt_bd (by positivity : 0 ≤ 3 * Real.pi * ε_init)
      have h3_le : 3 * Real.pi * ε_init * (Real.sqrt 2 * R₂) ≤ δ₃ * ((44 / 100 : ℝ) * R₂) := by
        rw [hδ₃_eq]; nlinarith only [show 0 ≤ Real.pi * Real.sqrt 2 * ε_init * R₂ by positivity]
      linarith only [hsub, hmul, h3_le]
  exact ⟨hht_M_R2, hgap_M_adv, hpres_M_adv⟩

/-! ## 4. Step part B: Node H7 advance + 7-part invariant closure (`R₂ → (3 / 2) * R₂`) -/

/-- Invokes `cm1_spacer_lemmaII38_advance` (Node H7) with the reset base sheet `(Ψ_M, u_M)` and
closes all 7 invariants of `CM1SpacerThmII021Inv` at radius `(3 / 2) * R₂`. -/
theorem cm1_thmII021_step_advance
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M)
    {Ψ_s0 Ψ_g Ψ_M : ℂ → barrierRegularLocus ctx.Q} {u_s0 u_g u_M : ℂ → ℝ}
    {N_tot m₀ k_M m : ℕ}
    {r₂ r_E r_init R₂ α_sub α_M α_mid w_ext τ_out τ_eff ε₁ ε_init δ₃ C_step : ℝ}
    {w_η : ℂ}
    (hN_tot_ge1 : 1 ≤ N_tot) (hN_tot_odd : Odd N_tot)
    (hr₂ : 0 < r₂) (h2r₂ : 2 * r₂ ≤ r_E) (hr_init_gt10 : 10 * r_E < r_init) (hR₂_ge : r_init ≤ R₂)
    (ha_slab : ctx.a_slab < r_E / 2)
    (hw_ext_gt : 8 < w_ext) (h4R₂_Rf : 4 * R₂ < ctx.Rf)
    (hτ_out_pos : 0 < τ_out) (hτ_out_le : τ_out ≤ 1 / 10 ^ 6)
    (hτ_eff_eq : τ_eff = τ_out / 50000)
    (hδ₃_pos : 0 < δ₃) (hδ₃_le_δ₂ : δ₃ ≤ spacerDelta2 (cm1II38C3 N_tot))
    (hsharp_lt_τ₀ : 4 * Real.sqrt (10 * (7 * 3072) * cm1II38C3 N_tot * δ₃) < spacerThmII021Tau0 τ_eff)
    (hC3δ3_lt_half : cm1II38C3 N_tot * δ₃ < 1 / 2)
    (hC_step_eq : C_step = cm1II38Ceil N_tot ^ (cm1II38KSteps N_tot * (cm1II38PStep + 1)))
    (hkM1 : 1 ≤ k_M) (hm_ge21 : 21 ≤ m) (hkMm : k_M + m ≤ m₀) (_hm2 : m + 2 ≤ m₀)
    (hα_M_eq : α_M = α_sub + 2 * Real.pi * (k_M : ℝ))
    (hα_mid_eq : α_mid = α_sub + 2 * Real.pi * ((k_M + m / 2 : ℕ) : ℝ))
    (hsub_in_band : -((N_tot : ℝ) * Real.pi) ≤ α_sub ∧ α_sub + 2 * Real.pi * (m₀ : ℝ) ≤ (N_tot : ℝ) * Real.pi)
    (hα_mid_in : -((N_tot : ℝ) * Real.pi) ≤ α_mid ∧ α_mid + 3 * Real.pi ≤ (N_tot : ℝ) * Real.pi)
    (hwη_re1 : Real.log r₂ < w_η.re) (hwη_re2 : w_η.re < Real.log r_E) (hwη_im : w_η.im = 0)
    (hwη_esc_g : CM1SpacerEscape ctx r_E (Ψ_g w_η : ℂ))
    -- Current round `Inv R₂` fields
    (hcont_g : ContinuousOn Ψ_g (cm1LogBand r₂ R₂ (-((N_tot : ℝ) * Real.pi) - 1 / 4) ((N_tot : ℝ) * Real.pi + 1 / 4)))
    (hprops_g : ∀ w ∈ cm1LogBand r₂ R₂ (-((N_tot : ℝ) * Real.pi) - 1 / 4) ((N_tot : ℝ) * Real.pi + 1 / 4),
      regularLocusCartesian ctx.Q (Ψ_g w) = logarithmicGraph u_g w ∧
      ContDiffAt ℝ ∞ u_g w ∧
      coordinateMeanCurvature (logarithmicGraph u_g) w = 0 ∧
      (∀ d : ℂ, |fderiv ℝ u_g w d| ≤ (τ_out / 2) * Real.exp w.re * ‖d‖) ∧
      Real.sqrt 2 * surfaceCurvatureScale (regularLocusCartesian ctx.Q) (Ψ_g w) * Real.exp w.re ≤ τ_out ∧
      |u_g w| ≤ r₂ / 2 + τ_out * Real.exp w.re ∧
      LocallyInjectiveAt (fun y => spatialGraphProjection 0 1 (regularLocusCartesian ctx.Q y)) (Ψ_g w))
    (hagree_g0 : ∀ w ∈ cm1LogBand r₂ r_init (-((N_tot : ℝ) * Real.pi) - 1 / 4) ((N_tot : ℝ) * Real.pi + 1 / 4),
      Ψ_g w = Ψ_s0 w ∧ u_g w = u_s0 w)
    (hgap_g : ∀ w ∈ cm1LogBand r₂ R₂ (-((N_tot : ℝ) * Real.pi) - 1 / 4) ((N_tot : ℝ) * Real.pi + 1 / 4),
      w + logarithmicGraphStep ∈ cm1LogBand r₂ R₂ (-((N_tot : ℝ) * Real.pi) - 1 / 4) ((N_tot : ℝ) * Real.pi + 1 / 4) →
      0 < u_g (w + logarithmicGraphStep) - u_g w ∧
      u_g (w + logarithmicGraphStep) - u_g w ≤ 2 * C_step * δ₃ * Real.exp w.re)
    (hcurv_mid_g : ∀ w ∈ cm1LogBand r₂ R₂ (α_mid - 1 / 2) (α_mid + 4 * Real.pi + 1 / 2),
      Real.sqrt 2 * surfaceCurvatureScale (regularLocusCartesian ctx.Q) (Ψ_g w) * Real.exp w.re ≤ ε₁)
    -- Reset middle-sheet `(Ψ_M, u_M)` inputs
    (hmg_M : AlmostFlatMultigraph (regularLocusCartesian ctx.Q)
      (surfaceCurvatureScale (regularLocusCartesian ctx.Q))
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_M u_M r₂ (w_ext * R₂) α_M m spacerKappaPrime)
    (hagree_Mg : ∀ w ∈ almostFlatLogRegion r₂ R₂ α_M m, Ψ_M w = Ψ_g w ∧ u_M w = u_g w)
    (hcurv_M_ext : ∀ w ∈ almostFlatLogRegion ((9 / 10 : ℝ) * R₂) (w_ext * R₂) α_M m,
      Real.sqrt 2 * surfaceCurvatureScale (regularLocusCartesian ctx.Q) (Ψ_M w) * Real.exp w.re ≤ ε₁)
    (hsublin_M_all : ∀ θ : ℝ, α_mid ≤ θ → θ ≤ α_mid + 2 * Real.pi →
      ∀ t ∈ Icc ((3 / 4 : ℝ) * r_init) (2 * R₂),
        u_M ((Real.log t : ℂ) + (θ : ℂ) * I + logarithmicGraphStep) -
          u_M ((Real.log t : ℂ) + (θ : ℂ) * I) ≤
          3 * Real.pi * ε_init * ((3 / 4 : ℝ) * r_init) * Real.sqrt (t / ((3 / 4 : ℝ) * r_init)))
    (hsl_M_reset : ∀ w ∈ cm1LogBand r₂ (2 * R₂) α_mid (α_mid + 3 * Real.pi),
      ∀ d : ℂ, |fderiv ℝ u_M w d| ≤ spacerThmII021Tau0 τ_eff * Real.exp w.re * ‖d‖)
    (hht_M_R2 : ∀ w ∈ cm1LogBand r₂ (2 * R₂) α_mid (α_mid + 3 * Real.pi), |u_M w| ≤ R₂)
    (hgap_M_adv : ∀ w ∈ cm1LogBand r₂ (2 * R₂) α_mid (α_mid + Real.pi),
      0 < u_M (w + logarithmicGraphStep) - u_M w ∧
      u_M (w + logarithmicGraphStep) - u_M w ≤ δ₃ * ((44 / 100 : ℝ) * R₂))
    (hpres_M_adv : ∀ (r θ : ℝ),
      (3 / 5 : ℝ) * R₂ ≤ r → r ≤ (3 / 2 : ℝ) * R₂ →
      α_mid + 2 * Real.pi + 1 / 4 ≤ θ → θ ≤ α_mid + 3 * Real.pi - 1 / 4 →
        ∃ y : M,
          ‖spatialGraphProjection 0 1 (ctx.Y y) - param_disk_minp_polar (r, θ)‖ < r / 128 ∧
          u_M (cm1SectorLog θ (spatialGraphProjection 0 1 (ctx.Y y)) - logarithmicGraphStep) < ctx.Y y 2 ∧
          ctx.Y y 2 < u_M (cm1SectorLog θ (spatialGraphProjection 0 1 (ctx.Y y)))) :
    CM1SpacerThmII021Inv ctx Ψ_s0 u_s0 N_tot r₂ r_init ((3 / 4 : ℝ) * r_init) α_mid τ_out ε₁ ε_init C_step δ₃
      ((3 / 2 : ℝ) * R₂) := by
  have hr_E_pos : 0 < r_E := by linarith only [hr₂, h2r₂]
  have hr_init_pos : 0 < r_init := by linarith only [hr_init_gt10, hr_E_pos]
  have hR₂_pos : 0 < R₂ := hr_init_pos.trans_le hR₂_ge
  set r_base : ℝ := (3 / 4 : ℝ) * r_init
  have hr_base_pos : 0 < r_base := by dsimp only [r_base]; positivity
  have hτ_eff_pos : 0 < τ_eff := by rw [hτ_eff_eq]; positivity
  set τ₀ : ℝ := spacerThmII021Tau0 τ_eff
  have hτ₀_pos : 0 < τ₀ := spacerThmII021Tau0_pos hτ_eff_pos
  have hτ₀_b := spacerThmII021Tau0_bounds τ_eff
  set C₃ : ℝ := cm1II38C3 N_tot
  have hC₃_pos : 0 < C₃ := cm1II38C3_pos hN_tot_ge1
  set k_mid : ℕ := k_M + m / 2
  have hk1_1 : (k_M : ℝ) + 1 ≤ (k_mid : ℝ) := by exact_mod_cast (show k_M + 1 ≤ k_mid by omega)
  have hk2_2 : (k_mid : ℝ) + 2 ≤ (k_M : ℝ) + (m : ℝ) := by exact_mod_cast (show k_mid + 2 ≤ k_M + m by omega)
  have hk2_3 : (k_mid : ℝ) + 3 ≤ (k_M : ℝ) + (m : ℝ) := by exact_mod_cast (show k_mid + 3 ≤ k_M + m by omega)
  have hk3_m0 : (k_mid : ℝ) + 3 ≤ (m₀ : ℝ) := by exact_mod_cast (show k_mid + 3 ≤ m₀ by omega)
  set B_g := cm1LogBand r₂ R₂ (-((N_tot : ℝ) * Real.pi) - 1 / 4) ((N_tot : ℝ) * Real.pi + 1 / 4)
  have him_step : ∀ z : ℂ, (z + logarithmicGraphStep).im = z.im + 2 * Real.pi := fun z => by
    simp [logarithmicGraphStep]
  have hmg_M_2R2 := cm1_almostFlatMultigraph_mono (r₁' := r₂) (r₂' := 2 * R₂) ctx hr₂ hr₂
    (by linarith only [hr₂, h2r₂, hr_init_gt10, hR₂_ge])
    le_rfl (by nlinarith only [hw_ext_gt, hR₂_pos]) le_rfl le_rfl (by norm_num [spacerKappaPrime]) le_rfl hmg_M
  have hsub_M_3pi : cm1LogBand r₂ (2 * R₂) α_mid (α_mid + 3 * Real.pi) ⊆
      almostFlatLogRegion r₂ (2 * R₂) α_M m := fun w hw =>
    ⟨hw.1, hw.2.1, by rw [hα_mid_eq] at hw; rw [hα_M_eq]; nlinarith only [hw.2.2.1, hk1_1, Real.pi_pos],
      by rw [hα_mid_eq] at hw; rw [hα_M_eq]; nlinarith only [hw.2.2.2, hk2_2, Real.pi_pos]⟩
  have hht_g_R2 : ∀ w ∈ B_g, |u_g w| ≤ R₂ + C₃ * δ₃ * R₂ := fun w hw => by
    have h1 := (hprops_g w hw).2.2.2.2.2.1
    have hexp : Real.exp w.re < R₂ := by rw [← Real.exp_log hR₂_pos]; exact Real.exp_lt_exp.mpr hw.2.1
    have h0 : 0 ≤ C₃ * δ₃ * R₂ := by positivity
    nlinarith only [h1, hexp, hτ_out_le, hτ_out_pos, hr₂, h2r₂, hr_init_gt10, hR₂_ge, h0]
  have hhalf_le_dW : τ_out / 2 ≤ spacerDeltaW := by
    have h1 : (1 / 10 ^ 6 : ℝ) / 2 ≤ spacerDeltaW := by norm_num [spacerDeltaW]
    linarith only [hτ_out_le, h1]
  -- 1. Invoke `cm1_spacer_lemmaII38_advance` (Node H7)
  have hN_ge1_R : (1 : ℝ) ≤ (N_tot : ℝ) := by exact_mod_cast hN_tot_ge1
  obtain ⟨Ψ_adv, u_adv, hcont_adv, hinj_adv, hprops_adv, hagree_adv_g, hagree_adv_M, hord_adv, houter_adv⟩ :=
    cm1_spacer_lemmaII38_advance (Mh_base := R₂) (Mh_wall := R₂ + C₃ * δ₃ * R₂)
      ctx hN_tot_ge1 hN_tot_odd hr₂
      (by linarith only [hr₂, h2r₂, hr_init_gt10, hR₂_ge])
      (by linarith only [ha_slab, hr_init_gt10, hR₂_ge, hr_E_pos]) hα_mid_in.1 hα_mid_in.2
      hδ₃_pos.le hδ₃_le_δ₂ hτ₀_pos.le (hτ₀_b.2.2.trans (by norm_num)) hR₂_pos.le le_rfl
      (by nlinarith only [h4R₂_Rf, hC3δ3_lt_half, hR₂_pos])
      hcont_g (fun w hw => (hprops_g w hw).1) (fun w hw => (hprops_g w hw).2.1)
      (fun w hw => (hprops_g w hw).2.2.1)
      (fun w hw d => ((hprops_g w hw).2.2.2.1 d).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hhalf_le_dW (Real.exp_pos _).le) (norm_nonneg d)))
      hht_g_R2 (fun w hw => (hprops_g w hw).2.2.2.2.2.2)
      (fun w hw hw' => by linarith only [(hgap_g w hw hw').1])
      hr_E_pos (by linarith only [hr_init_gt10, hR₂_ge, hr_E_pos])
      hwη_re1 hwη_re2
      (by rw [hwη_im]; nlinarith only [hN_ge1_R, Real.pi_pos])
      (by rw [hwη_im]; nlinarith only [hN_ge1_R, Real.pi_pos])
      hwη_esc_g
      (hmg_M_2R2.continuous.mono hsub_M_3pi)
      (fun w hw => hmg_M_2R2.graph w (hsub_M_3pi hw))
      (fun w hw => hmg_M_2R2.smooth w (hsub_M_3pi hw))
      (fun w hw => hmg_M_2R2.minimal w (hsub_M_3pi hw))
      hsl_M_reset hht_M_R2
      (fun w hw => (hagree_Mg w ⟨hw.1, hw.2.1, (hsub_M_3pi ⟨hw.1, hw.2.1.trans (Real.log_lt_log hR₂_pos (by linarith only [hR₂_pos])), hw.2.2⟩).2.2⟩).1)
      (fun w hw => cm1_spacer_locallyInjective_of_multigraph ctx hmg_M_2R2 (hsub_M_3pi hw))
      hgap_M_adv hpres_M_adv
  -- 2. Close ALL 7 invariants of `CM1SpacerThmII021Inv ... ((3 / 2) * R₂)`
  set τ_sh := τ₀ + 4 * Real.sqrt (10 * (7 * 3072) * C₃ * δ₃)
  have hτsh_le_eff : τ_sh ≤ τ_eff := by
    have h1 : τ_sh < 2 * τ₀ := by dsimp only [τ_sh]; linarith only [hsharp_lt_τ₀]
    exact h1.le.trans hτ₀_b.1
  have hτsh_le_half_out : τ_sh ≤ τ_out / 2 :=
    hτsh_le_eff.trans (by rw [hτ_eff_eq]; linarith only [hτ_out_pos])
  have h50k_le_out : 50000 * τ_sh ≤ τ_out := by
    have h1 := mul_le_mul_of_nonneg_left hτsh_le_eff (by norm_num : (0 : ℝ) ≤ 50000)
    rw [hτ_eff_eq] at h1; linarith only [h1]
  set B_adv := cm1LogBand r₂ ((3 / 2 : ℝ) * R₂) (-((N_tot : ℝ) * Real.pi) - 1 / 4) ((N_tot : ℝ) * Real.pi + 1 / 4)
  have hsl_adv_out : ∀ w ∈ B_adv, ∀ d : ℂ, |fderiv ℝ u_adv w d| ≤ (τ_out / 2) * Real.exp w.re * ‖d‖ := by
    intro w hw d
    by_cases hlt : w.re < Real.log R₂
    · have hwg : w ∈ B_g := ⟨hw.1, hlt, hw.2.2⟩
      have hgerm : u_adv =ᶠ[𝓝 w] u_g :=
        Filter.eventually_of_mem ((cm1LogBand_isOpen _ _ _ _).mem_nhds hwg) fun z hz => (hagree_adv_g z hz).2
      rw [hgerm.fderiv_eq]; exact (hprops_g w hwg).2.2.2.1 d
    · push Not at hlt
      have hw_out : w ∈ cm1LogBand ((98 / 100 : ℝ) * R₂) ((3 / 2 : ℝ) * R₂)
          (-((N_tot : ℝ) * Real.pi) - 1 / 4) ((N_tot : ℝ) * Real.pi + 1 / 4) :=
        ⟨lt_of_lt_of_le (Real.log_lt_log (by positivity) (by linarith only [hR₂_pos])) hlt, hw.2.1, hw.2.2⟩
      exact ((houter_adv w hw_out).1 d).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hτsh_le_half_out (Real.exp_pos _).le) (norm_nonneg d))
  have hht_adv_out : ∀ w ∈ B_adv, |u_adv w| ≤ r₂ / 2 + τ_out * Real.exp w.re :=
    cm1_thmII021_mvt_height hr₂ (by linarith only [hr₂, h2r₂, hr_init_gt10, hR₂_ge])
      (by linarith only [hR₂_pos] : (98 / 100 : ℝ) * R₂ < R₂) (by linarith only [hR₂_pos])
      (fun w hw => (hprops_adv w ⟨lt_trans (Real.log_lt_log hr₂ (by linarith only [hr₂, h2r₂, hr_init_gt10, hR₂_ge])) hw.1, hw.2⟩).2.1)
      (fun w hw d => (hsl_adv_out w ⟨lt_trans (Real.log_lt_log hr₂ (by linarith only [hr₂, h2r₂, hr_init_gt10, hR₂_ge])) hw.1, hw.2⟩ d).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hτ_out_pos]) (Real.exp_pos _).le) (norm_nonneg d)))
      (fun w hw => by rw [(hagree_adv_g w hw).2]; exact (hprops_g w hw).2.2.2.2.2.1)
  have hα_mid_lo_strict : -((N_tot : ℝ) * Real.pi) - 1 / 4 < α_mid - 1 / 2 := by
    have hk_ge1 : (1 : ℝ) ≤ (k_mid : ℝ) := by exact_mod_cast (show 1 ≤ k_mid by omega)
    rw [hα_mid_eq]; nlinarith only [hsub_in_band.1, hk_ge1, Real.pi_gt_three]
  have h4pi : α_mid + 4 * Real.pi + 1 / 2 < (N_tot : ℝ) * Real.pi + 1 / 4 := by
    rw [hα_mid_eq]; nlinarith only [hsub_in_band.2, hk3_m0, Real.pi_gt_three]
  -- Unique continuation: `Ψ_adv = Ψ_M` on `(r₂, (3/2) R₂) × (α_mid - 1/2, α_mid + 4π + 1/2)`
  have hadv_eq_M_wide : EqOn Ψ_adv Ψ_M (cm1LogBand r₂ ((3 / 2 : ℝ) * R₂) (α_mid - 1 / 2) (α_mid + 4 * Real.pi + 1 / 2)) := by
    set D := cm1LogBand r₂ ((3 / 2 : ℝ) * R₂) (α_mid - 1 / 2) (α_mid + 4 * Real.pi + 1 / 2)
    have hD_adv : D ⊆ B_adv := fun w hw =>
      ⟨hw.1, hw.2.1, by linarith only [hα_mid_lo_strict, hw.2.2.1], by linarith only [h4pi, hw.2.2.2]⟩
    have hD_M : D ⊆ almostFlatLogRegion r₂ (2 * R₂) α_M m := fun w hw => by
      dsimp only [D] at hw
      exact ⟨hw.1, hw.2.1.trans (Real.log_lt_log (by positivity) (by linarith only [hR₂_pos])),
        by rw [hα_mid_eq] at hw; rw [hα_M_eq]; nlinarith only [hw.2.2.1, hk1_1, Real.pi_gt_three],
        by rw [hα_mid_eq] at hw; rw [hα_M_eq]; nlinarith only [hw.2.2.2, hk2_3, Real.pi_gt_three]⟩
    set w_a : ℂ := (Real.log R₂ : ℂ) + ((α_mid + Real.pi : ℝ) : ℂ) * I
    have hwa_re : w_a.re = Real.log R₂ := by simp [w_a]
    have hwa_im : w_a.im = α_mid + Real.pi := by simp [w_a]
    have hwa_D : w_a ∈ D :=
      ⟨by rw [hwa_re]; exact Real.log_lt_log hr₂ (by linarith only [hr₂, h2r₂, hr_init_gt10, hR₂_ge]),
        by rw [hwa_re]; exact Real.log_lt_log hR₂_pos (by linarith only [hR₂_pos]),
        by rw [hwa_im]; linarith only [Real.pi_pos], by rw [hwa_im]; linarith only [Real.pi_pos]⟩
    exact cm1_spacer_logBand_lift_eqOn ctx (hcont_adv.mono hD_adv) (hmg_M_2R2.continuous.mono hD_M)
      (fun w hw => by rw [(hprops_adv w (hD_adv hw)).1]; apply Complex.ext <;> simp [spatialGraphProjection, logarithmicGraph])
      (fun w hw => by
        have hgr : regularLocusCartesian ctx.Q (Ψ_M w) = logarithmicGraph u_M w := hmg_M_2R2.graph w (hD_M hw)
        rw [hgr]; apply Complex.ext <;> simp [spatialGraphProjection, logarithmicGraph])
      (fun w hw => (hprops_adv w (hD_adv hw)).2.2.2.2.2) hwa_D
      (hagree_adv_M w_a ⟨hwa_D.1, hwa_D.2.1, by rw [hwa_im]; linarith only [Real.pi_pos],
        by rw [hwa_im]; linarith only [Real.pi_pos]⟩).1
  have huadv_eq_M_wide : ∀ w ∈ cm1LogBand r₂ ((3 / 2 : ℝ) * R₂) (α_mid - 1 / 2) (α_mid + 4 * Real.pi + 1 / 2),
      u_adv w = u_M w := by
    intro w hw
    have hw_adv : w ∈ B_adv := ⟨hw.1, hw.2.1, by linarith only [hα_mid_lo_strict, hw.2.2.1], by linarith only [h4pi, hw.2.2.2]⟩
    have hw_M : w ∈ almostFlatLogRegion r₂ (2 * R₂) α_M m :=
      ⟨hw.1, hw.2.1.trans (Real.log_lt_log (by positivity) (by linarith only [hR₂_pos])),
        by rw [hα_mid_eq] at hw; rw [hα_M_eq]; nlinarith only [hw.2.2.1, hk1_1, Real.pi_gt_three],
        by rw [hα_mid_eq] at hw; rw [hα_M_eq]; nlinarith only [hw.2.2.2, hk2_3, Real.pi_gt_three]⟩
    have h1 := (hprops_adv w hw_adv).1; rw [hadv_eq_M_wide hw] at h1
    have h2 := hmg_M_2R2.graph w hw_M
    simpa [logarithmicGraph] using congrFun (h1.symm.trans h2) 2
  refine ⟨Ψ_adv, u_adv, hcont_adv, hinj_adv, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    have hp := hprops_adv w hw
    have hcurv_w : Real.sqrt 2 * surfaceCurvatureScale (regularLocusCartesian ctx.Q) (Ψ_adv w) *
        Real.exp w.re ≤ τ_out := by
      by_cases hlt : w.re < Real.log R₂
      · have hwg : w ∈ B_g := ⟨hw.1, hlt, hw.2.2⟩
        rw [(hagree_adv_g w hwg).1]; exact (hprops_g w hwg).2.2.2.2.1
      · push Not at hlt
        have hw_out : w ∈ cm1LogBand ((98 / 100 : ℝ) * R₂) ((3 / 2 : ℝ) * R₂)
            (-((N_tot : ℝ) * Real.pi) - 1 / 4) ((N_tot : ℝ) * Real.pi + 1 / 4) :=
          ⟨lt_of_lt_of_le (Real.log_lt_log (by positivity) (by linarith only [hR₂_pos])) hlt, hw.2.1, hw.2.2⟩
        exact (houter_adv w hw_out).2.1.trans h50k_le_out
    exact ⟨hp.1, hp.2.1, hp.2.2.1, hsl_adv_out w hw, hcurv_w, hht_adv_out w hw, hp.2.2.2.2.2⟩
  · intro w hw
    have hwg : w ∈ B_g := ⟨hw.1, hw.2.1.trans_le (Real.log_le_log hr_init_pos hR₂_ge), hw.2.2⟩
    rw [(hagree_adv_g w hwg).1, (hagree_adv_g w hwg).2]; exact hagree_g0 w hw
  · intro w hw hw'
    refine ⟨by linarith only [hord_adv w hw hw'], ?_⟩
    by_cases hlt : w.re < Real.log R₂
    · have hwg : w ∈ B_g := ⟨hw.1, hlt, hw.2.2⟩
      have hwg' : w + logarithmicGraphStep ∈ B_g := ⟨hw'.1, by simpa [logarithmicGraphStep] using hlt, hw'.2.2⟩
      rw [(hagree_adv_g w hwg).2, (hagree_adv_g _ hwg').2]; exact (hgap_g w hwg hwg').2
    · push Not at hlt
      have hw_out : w ∈ cm1LogBand ((98 / 100 : ℝ) * R₂) ((3 / 2 : ℝ) * R₂)
          (-((N_tot : ℝ) * Real.pi) - 1 / 4) ((N_tot : ℝ) * Real.pi + 1 / 4) :=
        ⟨lt_of_lt_of_le (Real.log_lt_log (by positivity) (by linarith only [hR₂_pos])) hlt, hw.2.1, hw.2.2⟩
      have hw'_out : w + logarithmicGraphStep ∈ cm1LogBand ((98 / 100 : ℝ) * R₂) ((3 / 2 : ℝ) * R₂)
          (-((N_tot : ℝ) * Real.pi) - 1 / 4) ((N_tot : ℝ) * Real.pi + 1 / 4) :=
        ⟨by simpa [logarithmicGraphStep] using hw_out.1, hw'.2.1, hw'.2.2⟩
      have hg := (houter_adv w hw_out).2.2 hw'_out
      have hR2_le_exp : R₂ ≤ Real.exp w.re := by rw [← Real.exp_log hR₂_pos]; exact Real.exp_le_exp.mpr hlt
      have hC_step_ge1 : 1 ≤ C_step := by
        rw [hC_step_eq]; exact one_le_pow₀ (cm1II38Ceil_ge_one N_tot)
      have hpos_C : 0 ≤ C_step * (δ₃ * R₂) := by positivity
      have h0 : 0 ≤ 2 * C_step * δ₃ := by positivity
      rw [← hC_step_eq] at hg
      have hg' : u_adv (w + logarithmicGraphStep) - u_adv w ≤ (2 * C_step * δ₃) * R₂ := by
        linarith only [hg, hpos_C]
      exact hg'.trans (mul_le_mul_of_nonneg_left hR2_le_exp h0)
  · intro w hw
    by_cases hlt : w.re < Real.log R₂
    · have hwg : w ∈ B_g :=
        ⟨hw.1, hlt, by linarith only [hα_mid_lo_strict, hw.2.2.1], by linarith only [h4pi, hw.2.2.2]⟩
      rw [(hagree_adv_g w hwg).1]; exact hcurv_mid_g w ⟨hw.1, hlt, hw.2.2⟩
    · push Not at hlt
      rw [hadv_eq_M_wide hw]
      exact hcurv_M_ext w ⟨lt_of_lt_of_le (Real.log_lt_log (by positivity) (by linarith only [hR₂_pos])) hlt,
        hw.2.1.trans (Real.log_lt_log (by positivity) (by nlinarith only [hw_ext_gt, hR₂_pos])),
        by rw [hα_mid_eq] at hw; rw [hα_M_eq]; nlinarith only [hw.2.2.1, hk1_1, Real.pi_gt_three],
        by rw [hα_mid_eq] at hw; rw [hα_M_eq]; nlinarith only [hw.2.2.2, hk2_3, Real.pi_gt_three]⟩
  · intro θ hθ1 hθ2 t ht1 ht2
    have ht_pos : 0 < t := hr_base_pos.trans_le ht1
    have hw1 : (Real.log t : ℂ) + (θ : ℂ) * I ∈
        cm1LogBand r₂ ((3 / 2 : ℝ) * R₂) (α_mid - 1 / 2) (α_mid + 4 * Real.pi + 1 / 2) :=
      ⟨by simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_zero, add_zero]; exact Real.log_lt_log hr₂ (by dsimp only [r_base] at ht1; linarith only [hr₂, h2r₂, hr_init_gt10, ht1]),
        by simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_zero, add_zero]; exact Real.log_lt_log ht_pos ht2,
        by simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
          add_zero, zero_add]; linarith only [hθ1],
        by simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
          add_zero, zero_add]; linarith only [hθ2, Real.pi_pos]⟩
    have hw2 : (Real.log t : ℂ) + (θ : ℂ) * I + logarithmicGraphStep ∈
        cm1LogBand r₂ ((3 / 2 : ℝ) * R₂) (α_mid - 1 / 2) (α_mid + 4 * Real.pi + 1 / 2) :=
      ⟨by simpa [logarithmicGraphStep] using hw1.1, by simpa [logarithmicGraphStep] using hw1.2.1,
        by rw [him_step]; simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
          add_zero, zero_add]; linarith only [hθ1, Real.pi_pos],
        by rw [him_step]; simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
          add_zero, zero_add]; linarith only [hθ2]⟩
    rw [huadv_eq_M_wide _ hw1, huadv_eq_M_wide _ hw2]
    exact hsublin_M_all θ hθ1 hθ2 t ⟨ht1, by linarith only [ht2, hR₂_pos]⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_thmII021_step_reset
#print axioms TwoAxisHelicoid.cm1_thmII021_step_gap_pres
#print axioms TwoAxisHelicoid.cm1_thmII021_step_advance
