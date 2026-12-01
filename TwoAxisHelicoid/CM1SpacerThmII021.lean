import TwoAxisHelicoid.CM1SpacerThmII021Step

/-!
# Node H4 Master Assembly: CM I Theorem II.0.21-R1 (`(3/2)^k` Exhaustion)

Wires `TwoAxisHelicoid.CM1SpacerCorII37`, `TwoAxisHelicoid.CM1SpacerLemmaII38`, `TwoAxisHelicoid.CM1SpacerThmII021Helpers`, and
`TwoAxisHelicoid.CM1SpacerThmII021Step` into the full `(3/2)^k` exhaustion theorem of Colding–Minicozzi I
Theorem II.0.21-R1 on an unconditionally immersed F6 spacer disk `ctx : CM1SpacerDiskContext M`:

1. `cm1_spacer_thmII021`: increasing-sheet orientation (`u_0 w < u_0 (w + 2πi)`), extending an
   initial `N_init`-sheet `AlmostFlatMultigraph` on `(r₂, r_init)` all the way out to
   `ctx.Rf / Ω₁_out` with zero angular shrinkage and zero constant degradation, parametrized cleanly
   over `hII31 : CM1CorII31Step` (discharged by `TwoAxisHelicoid.CM1SpacerCorII31.cm1_spacer_corII31_step`).
2. `cm1_spacer_thmII021_decreasing`: decreasing-sheet orientation (`u_0 (w + 2πi) < u_0 w`,
   matching `CM1PropI016Core` / `CM1PushoffDisk` / `CM1Thm03`), obtained in 20 lines via `ctx.reflZ`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Function Filter MeasureTheory Metric Topology Manifold Bundle InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
  DifferentialGeometry.Topology
open scoped ContDiff Topology Manifold TwoAxisHelicoid.PlateauOperators RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ## 0. Private modular helpers for `cm1_spacer_thmII021` -/

private lemma cm1_spacer_thmII021_m0_sum_gap
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M)
    {u_g : ℂ → ℝ} {N_tot m₀ : ℕ} {r₂ R₂ α_sub C_step δ₃ δ₀ : ℝ}
    (hr₂ : 0 < r₂) (hN_tot_ge_m0 : m₀ + 1 ≤ N_tot)
    (hC_step_ge1 : 1 ≤ C_step) (hδ₃_pos : 0 < δ₃)
    (hsub_in_band : -((N_tot : ℝ) * Real.pi) ≤ α_sub ∧
      α_sub + 2 * Real.pi * (m₀ : ℝ) ≤ (N_tot : ℝ) * Real.pi)
    (hstep_gap_budget : 2 * C_step * δ₃ * (N_tot : ℝ) ≤ min δ₀ (1 / 12800 : ℝ))
    (hgap_g : ∀ w ∈ cm1LogBand r₂ R₂ (-((N_tot : ℝ) * Real.pi) - 1 / 4) ((N_tot : ℝ) * Real.pi + 1 / 4),
      w + logarithmicGraphStep ∈ cm1LogBand r₂ R₂ (-((N_tot : ℝ) * Real.pi) - 1 / 4) ((N_tot : ℝ) * Real.pi + 1 / 4) →
      0 < u_g (w + logarithmicGraphStep) - u_g w ∧
      u_g (w + logarithmicGraphStep) - u_g w ≤ 2 * C_step * δ₃ * Real.exp w.re) :
    ∀ (t θ : ℝ), r₂ < t → t < R₂ → α_sub < θ → θ < α_sub + 2 * Real.pi →
      u_g ((Real.log t : ℂ) + ((θ + 2 * Real.pi * ((m₀ - 1 : ℕ) : ℝ) : ℝ) : ℂ) * I) -
        u_g ((Real.log t : ℂ) + (θ : ℂ) * I) ≤ min δ₀ (1 / 12800 : ℝ) * t := by
  have _ := ctx
  set B_g := cm1LogBand r₂ R₂ (-((N_tot : ℝ) * Real.pi) - 1 / 4) ((N_tot : ℝ) * Real.pi + 1 / 4)
  have hsub_sub : almostFlatLogRegion r₂ R₂ α_sub m₀ ⊆ B_g := fun w hw =>
    ⟨hw.1, hw.2.1, by linarith only [hsub_in_band.1, hw.2.2.1], by linarith only [hsub_in_band.2, hw.2.2.2]⟩
  intro t θ ht1 ht2 hθ1 hθ2
  have ht_pos : 0 < t := hr₂.trans ht1
  have htele : ∀ j : ℕ, j ≤ m₀ - 1 →
      u_g ((Real.log t : ℂ) + ((θ + 2 * Real.pi * (j : ℝ) : ℝ) : ℂ) * I) -
        u_g ((Real.log t : ℂ) + (θ : ℂ) * I) ≤ (j : ℝ) * (2 * C_step * δ₃ * t) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ n ihn =>
      intro hnj
      have h1 := ihn (Nat.le_of_succ_le hnj)
      set w_n : ℂ := (Real.log t : ℂ) + ((θ + 2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * I
      have hwn_in : w_n ∈ B_g := hsub_sub
        ⟨by simp only [w_n, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_zero, add_zero]; exact Real.log_lt_log hr₂ ht1,
          by simp only [w_n, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_zero, add_zero]; exact Real.log_lt_log ht_pos ht2,
          by simp only [w_n, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
            add_zero, zero_add]; nlinarith only [hθ1, (Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ)), Real.pi_pos],
          by simp only [w_n, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
            add_zero, zero_add]
             have hnR : (n : ℝ) + 1 ≤ (m₀ : ℝ) := by exact_mod_cast (show n + 1 ≤ m₀ by omega)
             nlinarith only [hθ2, hnR, Real.pi_pos]⟩
      have hwn_step : w_n + logarithmicGraphStep =
          (Real.log t : ℂ) + ((θ + 2 * Real.pi * ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) * I := by
        dsimp only [w_n, logarithmicGraphStep]; push_cast; ring
      have hwn'_in : w_n + logarithmicGraphStep ∈ B_g := hsub_sub
        ⟨by rw [hwn_step]; simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
            mul_one, sub_zero, add_zero]; exact Real.log_lt_log hr₂ ht1,
          by rw [hwn_step]; simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
            mul_one, sub_zero, add_zero]; exact Real.log_lt_log ht_pos ht2,
          by rw [hwn_step]; simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re,
            mul_zero, add_zero, zero_add]
             nlinarith only [hθ1, (Nat.cast_nonneg (n + 1) : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ)), Real.pi_pos],
          by rw [hwn_step]; simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re,
            mul_zero, add_zero, zero_add]
             have hnR : ((n + 1 : ℕ) : ℝ) + 1 ≤ (m₀ : ℝ) := by exact_mod_cast (show n + 2 ≤ m₀ by omega)
             nlinarith only [hθ2, hnR, Real.pi_pos]⟩
      have hstep := (hgap_g w_n hwn_in hwn'_in).2
      have hre_n : w_n.re = Real.log t := by simp [w_n]
      rw [hre_n, Real.exp_log ht_pos, hwn_step] at hstep
      have hsum : ((n + 1 : ℕ) : ℝ) * (2 * C_step * δ₃ * t) =
          (n : ℝ) * (2 * C_step * δ₃ * t) + 2 * C_step * δ₃ * t := by push_cast; ring
      have hstep' : u_g ((Real.log t : ℂ) + ((θ + 2 * Real.pi * ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) * I) -
          u_g ((Real.log t : ℂ) + ((θ + 2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * I) ≤ 2 * C_step * δ₃ * t := hstep
      linarith only [h1, hstep', hsum]
  have hlast := htele (m₀ - 1) le_rfl
  have hm_le_N : ((m₀ - 1 : ℕ) : ℝ) ≤ (N_tot : ℝ) := by exact_mod_cast (show m₀ - 1 ≤ N_tot by omega)
  have hpos_g : 0 ≤ 2 * C_step * δ₃ * t := by positivity
  have hmul1 : ((m₀ - 1 : ℕ) : ℝ) * (2 * C_step * δ₃ * t) ≤ (2 * C_step * δ₃ * (N_tot : ℝ)) * t := by
    nlinarith only [hm_le_N, hpos_g]
  have hmul2 : (2 * C_step * δ₃ * (N_tot : ℝ)) * t ≤ min δ₀ (1 / 12800 : ℝ) * t :=
    mul_le_mul_of_nonneg_right hstep_gap_budget ht_pos.le
  linarith only [hlast, hmul1, hmul2]

private lemma cm1_spacer_thmII021_base_inv
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M)
    {Ψ_0 : ℂ → barrierRegularLocus ctx.Q} {u_0 : ℂ → ℝ}
    {N_tot N_init m₀ k_mid : ℕ} {k_sh : ℤ}
    {r₂ r_E r_init r_base α α_0 α_sub α_mid τ_out ε₁ ε_init C_step δ₃ : ℝ}
    (hr₂ : 0 < r₂) (h2r₂ : 2 * r₂ ≤ r_E) (hr_init_gt10 : 10 * r_E < r_init)
    (hr_base_def : r_base = (3 / 4 : ℝ) * r_init)
    (hα_0_def : α_0 = α + (k_sh : ℝ) * (2 * Real.pi))
    (hα₀_hi_bound : α_0 < -((N_tot : ℝ) + 1) * Real.pi)
    (hα₀_lo_band : α_0 < -((N_tot : ℝ) * Real.pi) - 1 / 4)
    (hα₀_hi_band : (N_tot : ℝ) * Real.pi + 1 / 4 < α_0 + 2 * Real.pi * (N_init : ℝ))
    (hα_mid_eq : α_mid = α_sub + 2 * Real.pi * (k_mid : ℝ))
    (hsub_in_band : -((N_tot : ℝ) * Real.pi) ≤ α_sub ∧
      α_sub + 2 * Real.pi * (m₀ : ℝ) ≤ (N_tot : ℝ) * Real.pi)
    (hα_mid_in : -((N_tot : ℝ) * Real.pi) ≤ α_mid ∧ α_mid + 3 * Real.pi ≤ (N_tot : ℝ) * Real.pi)
    (hkmid_m0 : k_mid + 3 ≤ m₀)
    (hε_init_pos : 0 < ε_init) (hε_init_le_half_out : ε_init ≤ τ_out / 2)
    (hε_init_le_out : ε_init ≤ τ_out) (hε_init_le_ε1 : ε_init ≤ ε₁ / 4) (hε₁_pos : 0 < ε₁)
    (hC_step_ge1 : 1 ≤ C_step) (hδ₃_def : δ₃ = 10 * Real.pi * Real.sqrt 2 * ε_init)
    (hmg_0 : AlmostFlatMultigraph (regularLocusCartesian ctx.Q)
      (surfaceCurvatureScale (regularLocusCartesian ctx.Q))
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_0 u_0 r₂ r_init α N_init ε_init)
    (hord_0 : ∀ w ∈ almostFlatLogRegion r₂ r_init α N_init,
      w + logarithmicGraphStep ∈ almostFlatLogRegion r₂ r_init α N_init →
      u_0 w < u_0 (w + logarithmicGraphStep))
    (hht_0 : ∀ w ∈ almostFlatLogRegion r₂ r_init α N_init,
      |u_0 w| ≤ r₂ / 2 + ε_init * Real.exp w.re) :
    CM1SpacerThmII021Inv ctx
      (fun w => Ψ_0 (w - (k_sh : ℂ) * logarithmicGraphStep))
      (fun w => u_0 (w - (k_sh : ℂ) * logarithmicGraphStep))
      N_tot r₂ r_init r_base α_mid τ_out ε₁ ε_init C_step δ₃ r_init := by
  let Ψ_s0 : ℂ → barrierRegularLocus ctx.Q := fun w => Ψ_0 (w - (k_sh : ℂ) * logarithmicGraphStep)
  let u_s0 : ℂ → ℝ := fun w => u_0 (w - (k_sh : ℂ) * logarithmicGraphStep)
  have hmg_s0 : AlmostFlatMultigraph (regularLocusCartesian ctx.Q)
      (surfaceCurvatureScale (regularLocusCartesian ctx.Q))
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_s0 u_s0 r₂ r_init α_0 N_init ε_init := by
    rw [hα_0_def]; exact cm1_almostFlatMultigraph_shift_two_pi ctx (k := k_sh) hmg_0
  have hr_E_pos : 0 < r_E := by linarith only [hr₂, h2r₂]
  have hr_init_pos : 0 < r_init := by linarith only [hr_init_gt10, hr_E_pos]
  have hr_base_pos : 0 < r_base := by rw [hr_base_def]; positivity
  set B₀ := cm1LogBand r₂ r_init (-((N_tot : ℝ) * Real.pi) - 1 / 4) ((N_tot : ℝ) * Real.pi + 1 / 4)
  have hB₀_sub : B₀ ⊆ almostFlatLogRegion r₂ r_init α_0 N_init := fun w hw =>
    ⟨hw.1, hw.2.1, hα₀_lo_band.trans hw.2.2.1, hw.2.2.2.trans hα₀_hi_band⟩
  have hord_s0 : ∀ w ∈ almostFlatLogRegion r₂ r_init α_0 N_init,
      w + logarithmicGraphStep ∈ almostFlatLogRegion r₂ r_init α_0 N_init →
      u_s0 w < u_s0 (w + logarithmicGraphStep) := by
    intro w hw hw'
    have hsub1 : w - (k_sh : ℂ) * logarithmicGraphStep ∈ almostFlatLogRegion r₂ r_init α N_init := by
      have hre : (w - (k_sh : ℂ) * logarithmicGraphStep).re = w.re := by simp [logarithmicGraphStep]
      have him : (w - (k_sh : ℂ) * logarithmicGraphStep).im = w.im - (k_sh : ℝ) * (2 * Real.pi) := by
        simp [logarithmicGraphStep]
      exact ⟨by rw [hre]; exact hw.1, by rw [hre]; exact hw.2.1,
        by rw [him]; rw [hα_0_def] at hw; linarith only [hw.2.2.1],
        by rw [him]; rw [hα_0_def] at hw; linarith only [hw.2.2.2]⟩
    have hsub2 : w - (k_sh : ℂ) * logarithmicGraphStep + logarithmicGraphStep ∈
        almostFlatLogRegion r₂ r_init α N_init := by
      have hre : (w - (k_sh : ℂ) * logarithmicGraphStep + logarithmicGraphStep).re = w.re := by
        simp [logarithmicGraphStep]
      have him : (w - (k_sh : ℂ) * logarithmicGraphStep + logarithmicGraphStep).im =
          (w + logarithmicGraphStep).im - (k_sh : ℝ) * (2 * Real.pi) := by
        simp [logarithmicGraphStep]; ring
      exact ⟨by rw [hre]; exact hw.1, by rw [hre]; exact hw.2.1,
        by rw [him]; rw [hα_0_def] at hw'; linarith only [hw'.2.2.1],
        by rw [him]; rw [hα_0_def] at hw'; linarith only [hw'.2.2.2]⟩
    have heq : w + logarithmicGraphStep - (k_sh : ℂ) * logarithmicGraphStep =
        w - (k_sh : ℂ) * logarithmicGraphStep + logarithmicGraphStep := by ring
    dsimp only [u_s0]; rw [heq]; exact hord_0 _ hsub1 hsub2
  refine ⟨Ψ_s0, u_s0, hmg_s0.continuous.mono hB₀_sub,
    cm1_spacer_injOn_of_strictOrder ctx (fun w hw => hmg_s0.graph w (hB₀_sub hw))
      (fun w hw hw' => hord_s0 w (hB₀_sub hw) (hB₀_sub hw')),
    fun w hw => ⟨hmg_s0.graph w (hB₀_sub hw), hmg_s0.smooth w (hB₀_sub hw),
      hmg_s0.minimal w (hB₀_sub hw),
      fun d => (cm1_afm_slope_of_gradient hε_init_pos.le (hmg_s0.gradient w (hB₀_sub hw)) d).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hε_init_le_half_out (Real.exp_pos _).le) (norm_nonneg d)),
      (hmg_s0.curvature w (hB₀_sub hw)).trans hε_init_le_out,
      by
        have hsub : w - (k_sh : ℂ) * logarithmicGraphStep ∈ almostFlatLogRegion r₂ r_init α N_init := by
          have hre : (w - (k_sh : ℂ) * logarithmicGraphStep).re = w.re := by simp [logarithmicGraphStep]
          have him : (w - (k_sh : ℂ) * logarithmicGraphStep).im = w.im - (k_sh : ℝ) * (2 * Real.pi) := by
            simp [logarithmicGraphStep]
          have hw0 := hB₀_sub hw
          rw [hα_0_def] at hw0
          exact ⟨by rw [hre]; exact hw0.1, by rw [hre]; exact hw0.2.1,
            by rw [him]; linarith only [hw0.2.2.1],
            by rw [him]; linarith only [hw0.2.2.2]⟩
        have hh := hht_0 _ hsub
        have hre : (w - (k_sh : ℂ) * logarithmicGraphStep).re = w.re := by simp [logarithmicGraphStep]
        rw [hre] at hh
        exact hh.trans (by nlinarith only [hε_init_le_out, Real.exp_pos w.re]),
      cm1_spacer_locallyInjective_of_multigraph ctx hmg_s0 (hB₀_sub hw)⟩,
    fun _ _ => ⟨rfl, rfl⟩,
    fun w hw hw' => by
      have hlt := hord_s0 w (hB₀_sub hw) (hB₀_sub hw')
      have hw_b : w ∈ cm1LogBand r₂ r_init α_0 (α_0 + 2 * Real.pi * (N_init : ℝ)) := hB₀_sub hw
      have hw'_b : w + ((1 : ℕ) : ℂ) * logarithmicGraphStep ∈ cm1LogBand r₂ r_init α_0 (α_0 + 2 * Real.pi * (N_init : ℝ)) := by
        rw [Nat.cast_one, one_mul]
        have h := hB₀_sub hw'
        exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩
      have hgap := cm1_thmII021_mvt_angle_gap hε_init_pos.le hmg_s0.smooth
        (fun z hz => cm1_afm_slope_of_gradient hε_init_pos.le (hmg_s0.gradient z hz))
        (k := 1) hw_b hw'_b
      simp only [Nat.cast_one, one_mul, mul_one] at hgap
      rw [abs_of_pos (by linarith only [hlt])] at hgap
      refine ⟨by linarith only [hlt], hgap.trans ?_⟩
      have hsqrt2 : 1 ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      rw [hδ₃_def]
      have hpos : 0 < Real.pi * ε_init * Real.exp w.re := by positivity
      have h20 : 2 ≤ 20 * C_step * Real.sqrt 2 := by nlinarith only [hC_step_ge1, hsqrt2]
      have hrew : 2 * C_step * (10 * Real.pi * Real.sqrt 2 * ε_init) * Real.exp w.re =
          (20 * C_step * Real.sqrt 2) * (Real.pi * ε_init * Real.exp w.re) := by ring
      rw [hrew]; nlinarith only [h20, hpos],
    fun w hw => by
      have hw_in : w ∈ almostFlatLogRegion r₂ r_init α_0 N_init := by
        refine ⟨hw.1, hw.2.1, ?_, ?_⟩
        · linarith only [hα₀_hi_bound, hα_mid_in.1, hw.2.2.1, Real.pi_gt_three]
        · have hk2 : (k_mid : ℝ) + 3 ≤ (m₀ : ℝ) := by exact_mod_cast hkmid_m0
          have h4pi : α_mid + 4 * Real.pi + 1 / 2 < (N_tot : ℝ) * Real.pi + 1 / 4 := by
            rw [hα_mid_eq]; nlinarith only [hsub_in_band.2, hk2, Real.pi_gt_three]
          linarith only [hw.2.2.2, h4pi, hα₀_hi_band]
      exact (hmg_s0.curvature w hw_in).trans (hε_init_le_ε1.trans (by linarith only [hε₁_pos])),
    fun θ hθ1 hθ2 t ht1 ht2 => by
      set w : ℂ := (Real.log t : ℂ) + (θ : ℂ) * I
      have ht_pos : 0 < t := hr_base_pos.trans_le ht1
      have hw_re : w.re = Real.log t := by simp [w]
      have hw_im : w.im = θ := by simp [w]
      have hk3 : (k_mid : ℝ) + 3 ≤ (m₀ : ℝ) := by exact_mod_cast hkmid_m0
      have h4pi : α_mid + 4 * Real.pi < (N_tot : ℝ) * Real.pi := by
        rw [hα_mid_eq]; nlinarith only [hsub_in_band.2, hk3, Real.pi_pos]
      have hw_in : w ∈ almostFlatLogRegion r₂ r_init α_0 N_init :=
        ⟨by rw [hw_re]; exact Real.log_lt_log hr₂ (by rw [hr_base_def] at ht1; linarith only [hr₂, h2r₂, hr_init_gt10, ht1]),
          by rw [hw_re]; exact Real.log_lt_log ht_pos ht2,
          by rw [hw_im]; linarith only [hα₀_lo_band, hα_mid_in.1, hθ1],
          by rw [hw_im]; linarith only [hθ2, h4pi, hα₀_hi_band, Real.pi_pos]⟩
      have him_step : (w + logarithmicGraphStep).im = w.im + 2 * Real.pi := by simp [logarithmicGraphStep]
      have hw_in2 : w + logarithmicGraphStep ∈ almostFlatLogRegion r₂ r_init α_0 N_init :=
        ⟨by simpa [logarithmicGraphStep] using hw_in.1, by simpa [logarithmicGraphStep] using hw_in.2.1,
          by rw [him_step, hw_im]; linarith only [hα₀_lo_band, hα_mid_in.1, hθ1, Real.pi_pos],
          by rw [him_step, hw_im]; linarith only [hθ2, h4pi, hα₀_hi_band]⟩
      have hw_b : w ∈ cm1LogBand r₂ r_init α_0 (α_0 + 2 * Real.pi * (N_init : ℝ)) := hw_in
      have hw'_b : w + ((1 : ℕ) : ℂ) * logarithmicGraphStep ∈ cm1LogBand r₂ r_init α_0 (α_0 + 2 * Real.pi * (N_init : ℝ)) := by
        rw [Nat.cast_one, one_mul]
        exact ⟨hw_in2.1, hw_in2.2.1, hw_in2.2.2.1, hw_in2.2.2.2⟩
      have hgap := cm1_thmII021_mvt_angle_gap hε_init_pos.le hmg_s0.smooth
        (fun z hz => cm1_afm_slope_of_gradient hε_init_pos.le (hmg_s0.gradient z hz))
        (k := 1) hw_b hw'_b
      simp only [Nat.cast_one, one_mul, mul_one, hw_re, Real.exp_log ht_pos] at hgap
      have hle := (le_abs_self _).trans hgap
      have hratio_le : t / r_base ≤ 4 / 3 := by
        rw [div_le_iff₀ hr_base_pos, hr_base_def]; linarith only [ht2]
      have hsqrt_le : Real.sqrt (t / r_base) ≤ 3 / 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; linarith only [hratio_le]
      have hsq_id : t = r_base * Real.sqrt (t / r_base) * Real.sqrt (t / r_base) := by
        rw [mul_assoc, Real.mul_self_sqrt (div_nonneg ht_pos.le hr_base_pos.le)]
        field_simp [hr_base_pos.ne']
      have h2t : 2 * Real.pi * ε_init * t =
          (2 * Real.sqrt (t / r_base)) * (Real.pi * ε_init * r_base * Real.sqrt (t / r_base)) := by
        conv_lhs => rw [hsq_id]
        ring
      have hmul_pos : 0 ≤ Real.pi * ε_init * r_base * Real.sqrt (t / r_base) := by positivity
      nlinarith only [hle, h2t, hsqrt_le, hmul_pos]⟩

private lemma cm1_spacer_thmII021_extract
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M)
    {Ψ_0 : ℂ → barrierRegularLocus ctx.Q} {u_0 : ℂ → ℝ}
    {N_out N_tot N_init : ℕ} {k_sh : ℤ}
    {r₂ r_init r_base R_end Ω₁_out α α_mid τ_out ε₁ ε_init C_step δ₃ : ℝ}
    (hN_init_def : N_init = N_tot + 3) (hN_tot_ge_out : N_out ≤ N_tot)
    (hr_init_pos : 0 < r_init) (hr_init_le : r_init ≤ ctx.Rf / Ω₁_out)
    (hR_ge_tgt : ctx.Rf / Ω₁_out ≤ R_end)
    (hα₀_bounds : -((N_tot : ℝ) + 3) * Real.pi ≤ α + (k_sh : ℝ) * (2 * Real.pi) ∧
      α + (k_sh : ℝ) * (2 * Real.pi) < -((N_tot : ℝ) + 1) * Real.pi)
    (hInv_end : CM1SpacerThmII021Inv ctx
      (fun w => Ψ_0 (w - (k_sh : ℂ) * logarithmicGraphStep))
      (fun w => u_0 (w - (k_sh : ℂ) * logarithmicGraphStep))
      N_tot r₂ r_init r_base α_mid τ_out ε₁ ε_init C_step δ₃ R_end) :
    ∃ (α_out : ℝ) (Ψ_out : ℂ → barrierRegularLocus ctx.Q) (u_out : ℂ → ℝ),
      α ≤ α_out ∧ α_out + 2 * Real.pi * (N_out : ℝ) ≤ α + 2 * Real.pi * (N_init : ℝ) ∧
      AlmostFlatMultigraph (regularLocusCartesian ctx.Q)
        (surfaceCurvatureScale (regularLocusCartesian ctx.Q))
        (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_out u_out
        r₂ (ctx.Rf / Ω₁_out) α_out N_out τ_out ∧
      (∀ w ∈ almostFlatLogRegion r₂ r_init α_out N_out, Ψ_out w = Ψ_0 w ∧ u_out w = u_0 w) ∧
      (∀ w ∈ almostFlatLogRegion r₂ (ctx.Rf / Ω₁_out) α_out N_out,
        w + logarithmicGraphStep ∈ almostFlatLogRegion r₂ (ctx.Rf / Ω₁_out) α_out N_out →
        u_out w < u_out (w + logarithmicGraphStep)) ∧
      InjOn Ψ_out (almostFlatLogRegion r₂ (ctx.Rf / Ω₁_out) α_out N_out) ∧
      (∀ w ∈ almostFlatLogRegion r₂ (ctx.Rf / Ω₁_out) α_out N_out,
        |u_out w| ≤ r₂ / 2 + τ_out * Real.exp w.re) := by
  obtain ⟨Ψ_end, u_end, hcont_end, hinj_end, hprops_end, hagree_end0, hgap_end, _, _⟩ := hInv_end
  set α_out_0 : ℝ := -((N_out : ℝ) * Real.pi)
  set α_out : ℝ := α_out_0 - (k_sh : ℝ) * (2 * Real.pi)
  have hα_out_lo : α ≤ α_out := by
    have hN : (N_out : ℝ) ≤ (N_tot : ℝ) := by exact_mod_cast hN_tot_ge_out
    dsimp only [α_out, α_out_0]; nlinarith only [hα₀_bounds.2, hN, Real.pi_pos]
  have hα_out_hi : α_out + 2 * Real.pi * (N_out : ℝ) ≤ α + 2 * Real.pi * (N_init : ℝ) := by
    have hN : (N_out : ℝ) ≤ (N_tot : ℝ) := by exact_mod_cast hN_tot_ge_out
    have hNi : (N_init : ℝ) = (N_tot : ℝ) + 3 := by rw [hN_init_def]; push_cast; rfl
    dsimp only [α_out, α_out_0]; rw [hNi]; nlinarith only [hα₀_bounds.1, hN, Real.pi_pos]
  have hsub_end : almostFlatLogRegion r₂ (ctx.Rf / Ω₁_out) α_out_0 N_out ⊆
      cm1LogBand r₂ R_end (-((N_tot : ℝ) * Real.pi) - 1 / 4) ((N_tot : ℝ) * Real.pi + 1 / 4) := fun w hw => by
    have hN : (N_out : ℝ) ≤ (N_tot : ℝ) := by exact_mod_cast hN_tot_ge_out
    have hR_pos : 0 < ctx.Rf / Ω₁_out := hr_init_pos.trans_le hr_init_le
    dsimp only [α_out_0] at hw
    exact ⟨hw.1, hw.2.1.trans_le (Real.log_le_log hR_pos hR_ge_tgt),
      by nlinarith only [hw.2.2.1, hN, Real.pi_pos], by nlinarith only [hw.2.2.2, hN, Real.pi_pos]⟩
  have hmg_end_0 : AlmostFlatMultigraph (regularLocusCartesian ctx.Q)
      (surfaceCurvatureScale (regularLocusCartesian ctx.Q))
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_end u_end r₂ (ctx.Rf / Ω₁_out) α_out_0 N_out τ_out :=
    { orthogonal := fun _ _ => rfl
      continuous := hcont_end.mono hsub_end
      graph := fun w hw => (hprops_end w (hsub_end hw)).1
      smooth := fun w hw => (hprops_end w (hsub_end hw)).2.1
      minimal := fun w hw => (hprops_end w (hsub_end hw)).2.2.1
      gradient := fun w hw => cm1_afm_gradient_of_half_slope (hprops_end w (hsub_end hw)).2.2.2.1
      curvature := fun w hw => (hprops_end w (hsub_end hw)).2.2.2.2.1 }
  have hmg_out := cm1_almostFlatMultigraph_shift_two_pi ctx (k := -k_sh) hmg_end_0
  have hα_shift_eq : α_out_0 + ((-k_sh : ℤ) : ℝ) * (2 * Real.pi) = α_out := by
    dsimp only [α_out]; push_cast; ring
  rw [hα_shift_eq] at hmg_out
  let Ψ_out : ℂ → barrierRegularLocus ctx.Q := fun w => Ψ_end (w - ((-k_sh : ℤ) : ℂ) * logarithmicGraphStep)
  let u_out : ℂ → ℝ := fun w => u_end (w - ((-k_sh : ℤ) : ℂ) * logarithmicGraphStep)
  have hmap_out : ∀ {R : ℝ}, ∀ w ∈ almostFlatLogRegion r₂ R α_out N_out,
      w - ((-k_sh : ℤ) : ℂ) * logarithmicGraphStep ∈ almostFlatLogRegion r₂ R α_out_0 N_out := by
    intro R w hw
    have hre : (w - ((-k_sh : ℤ) : ℂ) * logarithmicGraphStep).re = w.re := by simp [logarithmicGraphStep]
    have him : (w - ((-k_sh : ℤ) : ℂ) * logarithmicGraphStep).im = w.im + (k_sh : ℝ) * (2 * Real.pi) := by
      simp [logarithmicGraphStep]
    exact ⟨by rw [hre]; exact hw.1, by rw [hre]; exact hw.2.1,
      by rw [him]; dsimp only [α_out] at hw; linarith only [hw.2.2.1],
      by rw [him]; dsimp only [α_out] at hw; linarith only [hw.2.2.2]⟩
  refine ⟨α_out, Ψ_out, u_out, hα_out_lo, hα_out_hi, hmg_out, ?_, ?_, ?_, ?_⟩
  · intro w hw
    have hw0 := hmap_out w hw
    have hw_B0 : w - ((-k_sh : ℤ) : ℂ) * logarithmicGraphStep ∈
        cm1LogBand r₂ r_init (-((N_tot : ℝ) * Real.pi) - 1 / 4) ((N_tot : ℝ) * Real.pi + 1 / 4) := by
      have hN : (N_out : ℝ) ≤ (N_tot : ℝ) := by exact_mod_cast hN_tot_ge_out
      dsimp only [α_out_0] at hw0
      exact ⟨hw0.1, hw0.2.1, by nlinarith only [hw0.2.2.1, hN, Real.pi_pos], by nlinarith only [hw0.2.2.2, hN, Real.pi_pos]⟩
    have hcancel : w - ((-k_sh : ℤ) : ℂ) * logarithmicGraphStep - (k_sh : ℂ) * logarithmicGraphStep = w := by
      push_cast; ring
    have ha := hagree_end0 _ hw_B0
    dsimp only [Ψ_out, u_out] at ha ⊢
    rw [ha.1, ha.2, hcancel]; exact ⟨rfl, rfl⟩
  · intro w hw hw'
    have h1 := hsub_end (hmap_out w hw)
    have h2 := hsub_end (hmap_out _ hw')
    have hstep_eq : w + logarithmicGraphStep - ((-k_sh : ℤ) : ℂ) * logarithmicGraphStep =
        w - ((-k_sh : ℤ) : ℂ) * logarithmicGraphStep + logarithmicGraphStep := by ring
    dsimp only [u_out]; rw [hstep_eq]; rw [hstep_eq] at h2
    linarith only [(hgap_end _ h1 h2).1]
  · intro w₁ hw₁ w₂ hw₂ heq
    exact sub_left_inj.mp (hinj_end (hsub_end (hmap_out w₁ hw₁)) (hsub_end (hmap_out w₂ hw₂)) heq)
  · intro w hw
    have h1 := (hprops_end _ (hsub_end (hmap_out w hw))).2.2.2.2.2.1
    have hre : (w - ((-k_sh : ℤ) : ℂ) * logarithmicGraphStep).re = w.re := by simp [logarithmicGraphStep]
    rwa [hre] at h1

/-! ## 1. CM I Theorem II.0.21-R1 — Increasing orientation (`cm1_spacer_thmII021`) -/

/-- **Node H4 Master Theorem — CM I Theorem II.0.21-R1 (increasing orientation, parametrized over
`CM1CorII31Step`)**: extends an initial `N_init`-sheet `AlmostFlatMultigraph` on `(r₂, r_init)`
all the way out to `ctx.Rf / Ω₁_out` via `(3/2)^k` inductive rounds with zero angular shrinkage
and zero constant degradation. -/
theorem cm1_spacer_thmII021
    (hII31 : CM1CorII31Step)
    {τ : ℝ} (hτ : 0 < τ) {N_out : ℕ} (hN_out : 1 ≤ N_out) :
    ∃ (N_init : ℕ) (Ω₁_out Ω₀_init ε_init : ℝ),
      N_out ≤ N_init ∧ 12 < Ω₁_out ∧ 4 < Ω₀_init ∧ 0 < ε_init ∧ ε_init ≤ min τ (1 / 10 ^ 6) ∧
      ∀ {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
        (ctx : CM1SpacerDiskContext M)
        {Ψ_0 : ℂ → barrierRegularLocus ctx.Q} {u_0 : ℂ → ℝ}
        {r₂ r_E r_init α : ℝ},
        0 < r₂ → 2 * r₂ ≤ r_E → Ω₀_init * r_E < r_init →
        r_init ≤ ctx.Rf / Ω₁_out →
        ctx.a_slab < r_E / 2 →
        AlmostFlatMultigraph (regularLocusCartesian ctx.Q)
          (surfaceCurvatureScale (regularLocusCartesian ctx.Q))
          (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_0 u_0 r₂ r_init α N_init ε_init →
        (∀ w ∈ almostFlatLogRegion r₂ r_init α N_init,
          w + logarithmicGraphStep ∈ almostFlatLogRegion r₂ r_init α N_init →
          u_0 w < u_0 (w + logarithmicGraphStep)) →
        (∀ w ∈ almostFlatLogRegion r₂ r_init α N_init,
          |u_0 w| ≤ r₂ / 2 + ε_init * Real.exp w.re) →
        CM1SpacerVerticalPresence ctx u_0 r₂ r_E α N_init →
        (∃ w_η ∈ almostFlatLogRegion r₂ r_E α N_init,
          CM1SpacerEscape ctx r_E (Ψ_0 w_η : ℂ)) →
        ∃ (α_out : ℝ) (Ψ_out : ℂ → barrierRegularLocus ctx.Q) (u_out : ℂ → ℝ),
          α ≤ α_out ∧ α_out + 2 * Real.pi * (N_out : ℝ) ≤ α + 2 * Real.pi * (N_init : ℝ) ∧
          AlmostFlatMultigraph (regularLocusCartesian ctx.Q)
            (surfaceCurvatureScale (regularLocusCartesian ctx.Q))
            (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_out u_out
            r₂ (ctx.Rf / Ω₁_out) α_out N_out (min τ (1 / 10 ^ 6)) ∧
          (∀ w ∈ almostFlatLogRegion r₂ r_init α_out N_out,
            Ψ_out w = Ψ_0 w ∧ u_out w = u_0 w) ∧
          (∀ w ∈ almostFlatLogRegion r₂ (ctx.Rf / Ω₁_out) α_out N_out,
            w + logarithmicGraphStep ∈ almostFlatLogRegion r₂ (ctx.Rf / Ω₁_out) α_out N_out →
            u_out w < u_out (w + logarithmicGraphStep)) ∧
          InjOn Ψ_out (almostFlatLogRegion r₂ (ctx.Rf / Ω₁_out) α_out N_out) ∧
          (∀ w ∈ almostFlatLogRegion r₂ (ctx.Rf / Ω₁_out) α_out N_out,
            |u_out w| ≤ r₂ / 2 + (min τ (1 / 10 ^ 6)) * Real.exp w.re) := by
  -- 1. Universal parameter selection (depend ONLY on `τ` and `N_out`)
  set τ_out : ℝ := min τ (1 / 10 ^ 6 : ℝ)
  have hτ_out_pos : 0 < τ_out := lt_min hτ (by norm_num)
  have hτ_out_le : τ_out ≤ 1 / 10 ^ 6 := min_le_right _ _
  set τ_eff : ℝ := τ_out / 50000
  have hτ_eff_pos : 0 < τ_eff := by positivity
  set τ₀ : ℝ := spacerThmII021Tau0 τ_eff
  have hτ₀_pos : 0 < τ₀ := spacerThmII021Tau0_pos hτ_eff_pos
  have hτ₀_b := spacerThmII021Tau0_bounds τ_eff
  set ε₁ : ℝ := spacerThmII021Eps1 τ_eff
  have hε₁_pos : 0 < ε₁ := spacerThmII021Eps1_pos hτ_eff_pos
  have hε₁_b := spacerThmII021Eps1_bounds τ_eff
  obtain ⟨N_g, Ω₁, Ω₀, δ₀, m₀, k_M, m, hNg10, hΩ₁12, hΩ₀_def, hδ₀_pos, hm_def, hkMm, hkM1, hm2,
      hcor37⟩ := cm1_spacer_corII37 hII31 (ε := ε₁) (δ_p := 1) hε₁_pos (by linarith only [hε₁_b.2]) (by norm_num)
  set w_ext : ℝ := 2 * Real.exp (N_g + 1)
  have hw_ext_gt : 8 < w_ext := by
    have he2 : (4 : ℝ) < Real.exp (N_g + 1) := by
      have h1 : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9.trans' (by norm_num)
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have h3 : Real.exp 2 ≤ Real.exp (N_g + 1) := Real.exp_le_exp.mpr (by linarith only [hNg10])
      nlinarith only [h1, h2, h3]
    dsimp only [w_ext]; linarith only [he2]
  have hm_ge21 : 21 ≤ m := by
    have h1 : 11 ≤ ⌈N_g⌉₊ := Nat.lt_ceil.mpr (by norm_num; linarith only [hNg10])
    omega
  have hm₀_ge23 : 23 ≤ m₀ := by omega
  set N_req : ℕ := max (m₀ + 1) N_out
  set N_tot : ℕ := if Odd N_req then N_req else N_req + 1
  have hN_tot_odd : Odd N_tot := by
    dsimp only [N_tot]
    split_ifs with h
    · exact h
    · exact (Nat.not_odd_iff_even.mp h).add_one
  have hN_tot_ge_m0 : m₀ + 1 ≤ N_tot := by
    have h1 : m₀ + 1 ≤ N_req := le_max_left _ _
    dsimp only [N_tot]; split_ifs <;> omega
  have hN_tot_ge_out : N_out ≤ N_tot := by
    have h1 : N_out ≤ N_req := le_max_right _ _
    dsimp only [N_tot]; split_ifs <;> omega
  have hN_tot_ge1 : 1 ≤ N_tot := by omega
  set N_init : ℕ := N_tot + 3
  set C₃ : ℝ := cm1II38C3 N_tot
  set C_step : ℝ := cm1II38Ceil N_tot ^ (cm1II38KSteps N_tot * (cm1II38PStep + 1))
  have hC₃_pos : 0 < C₃ := cm1II38C3_pos hN_tot_ge1
  have hC_step_ge1 : 1 ≤ C_step := one_le_pow₀ (cm1II38Ceil_ge_one N_tot)
  set Ω₁_out : ℝ := max (4 * Ω₁ * w_ext + 1) 13
  set Ω₀_init : ℝ := max (Ω₀ + 1) 10
  set ε_raw : ℝ := spacerThmII021Eps τ_eff δ₀ C₃ N_tot
  have hε_raw_pos : 0 < ε_raw := spacerThmII021Eps_pos hτ_eff_pos hδ₀_pos hC₃_pos hN_tot_ge1
  set ε_init : ℝ := min (ε_raw / 16)
    (min τ_eff (min (min δ₀ (1 / 12800 : ℝ) / (32 * Real.pi * (N_tot : ℝ) * C_step)) (ε₁ / 4)))
  have hε_init_pos : 0 < ε_init := by
    have hN_pos : (0 : ℝ) < (N_tot : ℝ) := by exact_mod_cast hN_tot_ge1
    have hmin_pos : 0 < min δ₀ (1 / 12800 : ℝ) := lt_min hδ₀_pos (by norm_num)
    exact lt_min (by positivity) (lt_min hτ_eff_pos (lt_min (by positivity) (by positivity)))
  have hε_init_le_eff : ε_init ≤ τ_eff := (min_le_right _ _).trans (min_le_left _ _)
  have hε_init_le_out : ε_init ≤ τ_out := hε_init_le_eff.trans (by dsimp only [τ_eff]; linarith only [hτ_out_pos])
  have hε_init_le_ε1 : ε_init ≤ ε₁ / 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  set δ₃ : ℝ := 10 * Real.pi * Real.sqrt 2 * ε_init
  have hδ₃_pos : 0 < δ₃ := by positivity
  have hε_half_all := spacer_thmII021_eps_all_bounds (δ₀ := δ₀) hτ_eff_pos hC₃_pos hN_tot_ge1
    (by positivity : 0 ≤ ε_raw / 2) (by linarith only [hε_raw_pos])
  have hδ₃_le_half : δ₃ ≤ 4 * Real.pi * Real.sqrt 2 * (ε_raw / 2) := by
    have h0 : ε_init ≤ ε_raw / 16 := min_le_left _ _
    have h1 : 10 * ε_init ≤ 2 * ε_raw := by linarith only [h0, hε_raw_pos]
    have hfac : 0 < Real.pi * Real.sqrt 2 := by positivity
    dsimp only [δ₃]; nlinarith only [h1, hfac]
  have hδ₃_le_δ₂ : δ₃ ≤ spacerDelta2 C₃ := by
    have h5 := hε_half_all.2.2.2.2.1
    have hfac : 0 < 4 * Real.pi * Real.sqrt 2 := by positivity
    have h5' := (lt_div_iff₀ hfac).mp h5
    linarith only [hδ₃_le_half, h5']
  have hsharp_lt_τ₀ : 4 * Real.sqrt (10 * (7 * 3072) * C₃ * δ₃) < τ₀ := by
    have h8 := hε_half_all.2.2.2.2.2.2.2
    have hmono : Real.sqrt (10 * (7 * 3072) * C₃ * δ₃) ≤
        Real.sqrt (10 * (7 * 3072) * C₃ * (4 * Real.pi * Real.sqrt 2 * (ε_raw / 2))) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hδ₃_le_half (by positivity))
    exact (mul_le_mul_of_nonneg_left hmono (by norm_num)).trans_lt h8
  have hε_init_le_τ₀ : ε_init ≤ τ₀ := by
    have h2 := hε_half_all.2.1
    have hC3_ge1 : 1 ≤ C₃ := cm1II38C3_ge_one hN_tot_ge1
    have hsqrt2 : 1 ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hpi12 : 12 < 4 * Real.pi := by linarith only [Real.pi_gt_three]
    have hpi12s : 12 ≤ 4 * Real.pi * Real.sqrt 2 := by nlinarith only [hpi12, hsqrt2]
    have hbig : 1 ≤ 4 * Real.pi * Real.sqrt 2 * C₃ := by nlinarith only [hpi12s, hC3_ge1]
    have h1 : ε_init ≤ ε_raw / 16 := min_le_left _ _
    dsimp only [τ₀]; nlinarith only [h1, h2, hbig, hε_raw_pos]
  have hstep_gap_budget : 2 * C_step * δ₃ * (N_tot : ℝ) ≤ min δ₀ (1 / 12800 : ℝ) := by
    have h1 : ε_init ≤ min δ₀ (1 / 12800 : ℝ) / (32 * Real.pi * (N_tot : ℝ) * C_step) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hN_pos : (0 : ℝ) < (N_tot : ℝ) := by exact_mod_cast hN_tot_ge1
    have hden_pos : 0 < 32 * Real.pi * (N_tot : ℝ) * C_step := by positivity
    have h1' := (le_div_iff₀ hden_pos).mp h1
    have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have h2 : 2 * C_step * δ₃ * (N_tot : ℝ) ≤ 30 * Real.pi * (N_tot : ℝ) * C_step * ε_init := by
      dsimp only [δ₃]
      have : 2 * C_step * (10 * Real.pi * Real.sqrt 2 * ε_init) * (N_tot : ℝ) =
          Real.sqrt 2 * (20 * Real.pi * (N_tot : ℝ) * C_step * ε_init) := by ring
      rw [this]
      nlinarith only [hsqrt2, show 0 ≤ 20 * Real.pi * (N_tot : ℝ) * C_step * ε_init by positivity]
    nlinarith only [h2, h1', show 0 ≤ Real.pi * (N_tot : ℝ) * C_step * ε_init by positivity]
  have hC3δ3_lt_half : C₃ * δ₃ < 1 / 2 := by
    have h1 : δ₃ ≤ (39 / 10 ^ 32 : ℝ) / (C₃ * universalStableCurvatureConstant) :=
      hδ₃_le_δ₂.trans (min_le_right _ _)
    have hCS : 1 ≤ universalStableCurvatureConstant := universalStableCurvatureConstant_ge_one
    have hm := mul_le_mul_of_nonneg_left h1 hC₃_pos.le
    have hsimp : C₃ * ((39 / 10 ^ 32 : ℝ) / (C₃ * universalStableCurvatureConstant)) =
        (39 / 10 ^ 32 : ℝ) / universalStableCurvatureConstant := by
      field_simp [hC₃_pos.ne', (by linarith only [hCS] : universalStableCurvatureConstant ≠ 0)]
    have hdiv : (39 / 10 ^ 32 : ℝ) / universalStableCurvatureConstant ≤ 39 / 10 ^ 32 :=
      div_le_self (by norm_num) hCS
    linarith only [hm, hsimp, hdiv]
  refine ⟨N_init, Ω₁_out, Ω₀_init, ε_init, by omega, by dsimp only [Ω₁_out]; linarith [le_max_right (4 * Ω₁ * w_ext + 1) (13 : ℝ)],
    by dsimp only [Ω₀_init]; linarith [le_max_right (Ω₀ + 1) (10 : ℝ)], hε_init_pos, hε_init_le_out, ?_⟩
  -- 2. Main quantified proof for any `ctx`, `Ψ_0`, `u_0`
  intro M _ _ _ ctx Ψ_0 u_0 r₂ r_E r_init α hr₂ h2r₂ hΩ₀_init hr_init_le ha_slab
    hmg_0 hord_0 hht_0 hpres_0 hη_0
  have hr_E_pos : 0 < r_E := by linarith only [hr₂, h2r₂]
  have hΩ₀_ge10 : 10 ≤ Ω₀_init := le_max_right _ _
  have hr_init_gt10 : 10 * r_E < r_init := by nlinarith only [hΩ₀_init, hΩ₀_ge10, hr_E_pos]
  have hr_init_pos : 0 < r_init := by linarith only [hr_init_gt10, hr_E_pos]
  have hΩ₁_out_gt : 4 * Ω₁ * w_ext < Ω₁_out := by
    dsimp only [Ω₁_out]; linarith only [le_max_left (4 * Ω₁ * w_ext + 1) (13 : ℝ)]
  have hΩ₁_out_pos : 0 < Ω₁_out := by
    dsimp only [Ω₁_out]; linarith only [le_max_right (4 * Ω₁ * w_ext + 1) (13 : ℝ)]
  set k_sh : ℤ := -⌊(α + ((N_tot : ℝ) + 3) * Real.pi) / (2 * Real.pi)⌋
  set α_0 : ℝ := α + (k_sh : ℝ) * (2 * Real.pi)
  have hα₀_bounds : -((N_tot : ℝ) + 3) * Real.pi ≤ α_0 ∧ α_0 < -((N_tot : ℝ) + 1) * Real.pi := by
    have hfl1 : (⌊(α + ((N_tot : ℝ) + 3) * Real.pi) / (2 * Real.pi)⌋ : ℝ) ≤
        (α + ((N_tot : ℝ) + 3) * Real.pi) / (2 * Real.pi) := Int.floor_le _
    have hfl2 : (α + ((N_tot : ℝ) + 3) * Real.pi) / (2 * Real.pi) <
        (⌊(α + ((N_tot : ℝ) + 3) * Real.pi) / (2 * Real.pi)⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have h1 := (le_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hfl1
    have h2 := (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hfl2
    have hkcast : (k_sh : ℝ) = -(⌊(α + ((N_tot : ℝ) + 3) * Real.pi) / (2 * Real.pi)⌋ : ℝ) := by
      dsimp only [k_sh]; push_cast; rfl
    dsimp only [α_0]; rw [hkcast]; exact ⟨by linarith only [h1], by linarith only [h2]⟩
  have hα₀_lo_band : α_0 < -((N_tot : ℝ) * Real.pi) - 1 / 4 := by
    linarith only [hα₀_bounds.2, Real.pi_gt_three]
  have hα₀_hi_band : (N_tot : ℝ) * Real.pi + 1 / 4 < α_0 + 2 * Real.pi * (N_init : ℝ) := by
    have hN : (N_init : ℝ) = (N_tot : ℝ) + 3 := by dsimp only [N_init]; push_cast; rfl
    rw [hN]; linarith only [hα₀_bounds.1, Real.pi_gt_three]
  let Ψ_s0 : ℂ → barrierRegularLocus ctx.Q := fun w => Ψ_0 (w - (k_sh : ℂ) * logarithmicGraphStep)
  let u_s0 : ℂ → ℝ := fun w => u_0 (w - (k_sh : ℂ) * logarithmicGraphStep)
  have hmg_s0 := cm1_almostFlatMultigraph_shift_two_pi ctx (k := k_sh) hmg_0
  set k_sub : ℤ := -((m₀ / 2 : ℕ) : ℤ)
  set α_sub : ℝ := (k_sub : ℝ) * (2 * Real.pi)
  set k_mid : ℕ := k_M + m / 2
  set k_mid_int : ℤ := k_sub + (k_mid : ℤ)
  set α_mid : ℝ := (k_mid_int : ℝ) * (2 * Real.pi)
  have hα_mid_eq : α_mid = α_sub + 2 * Real.pi * (k_mid : ℝ) := by
    dsimp only [α_mid, α_sub, k_mid_int]; push_cast; ring
  have hsub_in_band : -((N_tot : ℝ) * Real.pi) ≤ α_sub ∧ α_sub + 2 * Real.pi * (m₀ : ℝ) ≤ (N_tot : ℝ) * Real.pi := by
    have h1 : 2 * (m₀ / 2) ≤ m₀ := Nat.mul_div_le m₀ 2
    have h2 : m₀ ≤ 2 * (m₀ / 2) + 1 := by omega
    have h1R : 2 * ((m₀ / 2 : ℕ) : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast h1
    have h2R : (m₀ : ℝ) ≤ 2 * ((m₀ / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h2
    have hN : (m₀ : ℝ) + 1 ≤ (N_tot : ℝ) := by exact_mod_cast hN_tot_ge_m0
    have hkc : (k_sub : ℝ) = -((m₀ / 2 : ℕ) : ℝ) := by dsimp only [k_sub]; simp only [Int.cast_neg, Int.cast_natCast]
    dsimp only [α_sub]; rw [hkc]
    exact ⟨by nlinarith only [h1R, hN, Real.pi_pos], by nlinarith only [h2R, hN, Real.pi_pos]⟩
  have hα_mid_in : -((N_tot : ℝ) * Real.pi) ≤ α_mid ∧ α_mid + 3 * Real.pi ≤ (N_tot : ℝ) * Real.pi := by
    rw [hα_mid_eq]
    have hk1 : (1 : ℝ) ≤ (k_mid : ℝ) := by exact_mod_cast (show 1 ≤ k_mid by omega)
    have hk2 : (k_mid : ℝ) + 2 ≤ (m₀ : ℝ) := by exact_mod_cast (show k_mid + 2 ≤ m₀ by omega)
    exact ⟨by nlinarith only [hsub_in_band.1, hk1, Real.pi_pos],
      by nlinarith only [hsub_in_band.2, hk2, Real.pi_pos]⟩
  obtain ⟨w_η0, hwη0_in, hη0_esc⟩ := hη_0
  set w_ηs : ℂ := w_η0 + (k_sh : ℂ) * logarithmicGraphStep
  have hwηs_in : w_ηs ∈ cm1LogBand r₂ r_E α_0 (α_0 + 2 * Real.pi * (N_init : ℝ)) := by
    have hre : w_ηs.re = w_η0.re := by simp [w_ηs, logarithmicGraphStep]
    have him : w_ηs.im = w_η0.im + (k_sh : ℝ) * (2 * Real.pi) := by simp [w_ηs, logarithmicGraphStep]
    exact ⟨by rw [hre]; exact hwη0_in.1, by rw [hre]; exact hwη0_in.2.1,
      by rw [him]; dsimp only [α_0]; linarith only [hwη0_in.2.2.1],
      by rw [him]; dsimp only [α_0]; linarith only [hwη0_in.2.2.2]⟩
  have hmg_s0_rE := cm1_almostFlatMultigraph_mono (r₁' := r₂) (r₂' := r_E) ctx hr₂ hr₂
    (by linarith only [hr₂, h2r₂])
    le_rfl (by linarith only [hr_init_gt10, hr_E_pos]) le_rfl le_rfl hε_init_pos.le le_rfl hmg_s0
  have hN_ge1_R : (1 : ℝ) ≤ (N_tot : ℝ) := by exact_mod_cast hN_tot_ge1
  set w_η : ℂ := (w_ηs.re : ℂ) + (0 : ℂ) * I
  have hwη_esc : CM1SpacerEscape ctx r_E (Ψ_s0 w_η : ℂ) := by
    have h1 := cm1_thmII021_escape_shift_angle (θ_target := 0) ctx hr₂ (by linarith only [hr₂, h2r₂])
      hmg_s0_rE.continuous
      (fun w hw => by
        have hgr : regularLocusCartesian ctx.Q (Ψ_s0 w) = logarithmicGraph u_s0 w := hmg_s0_rE.graph w hw
        rw [hgr]; apply Complex.ext <;> simp [spatialGraphProjection, logarithmicGraph])
      hwηs_in (by nlinarith only [hα₀_lo_band, hN_ge1_R, Real.pi_pos])
      (by nlinarith only [hα₀_hi_band, hN_ge1_R, Real.pi_pos])
      (by rwa [show w_ηs - (k_sh : ℂ) * logarithmicGraphStep = w_η0 by dsimp only [w_ηs]; ring])
    simpa [w_η] using h1
  set r_base : ℝ := (3 / 4 : ℝ) * r_init
  have hr_base_pos : 0 < r_base := by positivity
  let Inv : ℝ → Prop := CM1SpacerThmII021Inv ctx Ψ_s0 u_s0 N_tot r₂ r_init r_base α_mid τ_out ε₁ ε_init C_step δ₃
  -- 3. Base case `Inv r_init`
  have hInv_init : Inv r_init :=
    cm1_spacer_thmII021_base_inv ctx hr₂ h2r₂ hr_init_gt10 rfl rfl
      hα₀_bounds.2 hα₀_lo_band hα₀_hi_band hα_mid_eq hsub_in_band hα_mid_in (by omega)
      hε_init_pos (hε_init_le_eff.trans (by dsimp only [τ_eff]; linarith only [hτ_out_pos]))
      hε_init_le_out hε_init_le_ε1 hε₁_pos hC_step_ge1 rfl hmg_0 hord_0 hht_0
  -- 4. Inductive advance step `Inv R₂ → Inv ((3 / 2) * R₂)` via `cm1_spacer_corII37` + `CM1SpacerThmII021Step`!
  have hInv_step : ∀ R₂ : ℝ, r_init ≤ R₂ → R₂ < ctx.Rf / Ω₁_out → Inv R₂ → Inv ((3 / 2 : ℝ) * R₂) := by
    intro R₂ hR₂_ge hR₂_lt hInv_cur
    obtain ⟨Ψ_g, u_g, hcont_g, _, hprops_g, hagree_g0, hgap_g, hcurv_mid_g, hsublin_g⟩ := hInv_cur
    have hR₂_pos : 0 < R₂ := hr_init_pos.trans_le hR₂_ge
    have hRf_big : 4 * Ω₁ * w_ext * R₂ < ctx.Rf := by
      have h1 : Ω₁_out * R₂ < ctx.Rf := by
        have hlt := (lt_div_iff₀ hΩ₁_out_pos).mp hR₂_lt
        rwa [mul_comm] at hlt
      nlinarith only [h1, hΩ₁_out_gt, hR₂_pos]
    have h4R₂_Rf : 4 * R₂ < ctx.Rf := by
      have hfac : 4 < 4 * Ω₁ * w_ext := by nlinarith only [hΩ₁12, hw_ext_gt]
      nlinarith only [hRf_big, hfac, hR₂_pos]
    set B_g := cm1LogBand r₂ R₂ (-((N_tot : ℝ) * Real.pi) - 1 / 4) ((N_tot : ℝ) * Real.pi + 1 / 4)
    have hsub_sub : almostFlatLogRegion r₂ R₂ α_sub m₀ ⊆ B_g := fun w hw =>
      ⟨hw.1, hw.2.1, by linarith only [hsub_in_band.1, hw.2.2.1], by linarith only [hsub_in_band.2, hw.2.2.2]⟩
    have hmg_g_sub : AlmostFlatMultigraph (regularLocusCartesian ctx.Q)
        (surfaceCurvatureScale (regularLocusCartesian ctx.Q))
        (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_g u_g r₂ R₂ α_sub m₀ τ_out :=
      { orthogonal := fun _ _ => rfl
        continuous := hcont_g.mono hsub_sub
        graph := fun w hw => (hprops_g w (hsub_sub hw)).1
        smooth := fun w hw => (hprops_g w (hsub_sub hw)).2.1
        minimal := fun w hw => (hprops_g w (hsub_sub hw)).2.2.1
        gradient := fun w hw => cm1_afm_gradient_of_half_slope (hprops_g w (hsub_sub hw)).2.2.2.1
        curvature := fun w hw => (hprops_g w (hsub_sub hw)).2.2.2.2.1 }
    have hm0_sum_gap := cm1_spacer_thmII021_m0_sum_gap ctx hr₂ hN_tot_ge_m0
      hC_step_ge1 hδ₃_pos hsub_in_band hstep_gap_budget hgap_g
    have hpres_g_sub : CM1SpacerVerticalPresence ctx u_g r₂ r_E α_sub m₀ := by
      intro w hw hw'
      have hB_rinit : ∀ z ∈ almostFlatLogRegion r₂ r_E α_sub m₀,
          z ∈ cm1LogBand r₂ r_init (-((N_tot : ℝ) * Real.pi) - 1 / 4) ((N_tot : ℝ) * Real.pi + 1 / 4) := fun z hz =>
        ⟨hz.1, hz.2.1.trans (Real.log_lt_log hr_E_pos (by linarith only [hr_init_gt10, hr_E_pos])),
          by linarith only [hsub_in_band.1, hz.2.2.1], by linarith only [hsub_in_band.2, hz.2.2.2]⟩
      have h1 : w - (k_sh : ℂ) * logarithmicGraphStep ∈ almostFlatLogRegion r₂ r_E α N_init := by
        have hre : (w - (k_sh : ℂ) * logarithmicGraphStep).re = w.re := by simp [logarithmicGraphStep]
        have him : (w - (k_sh : ℂ) * logarithmicGraphStep).im = w.im - (k_sh : ℝ) * (2 * Real.pi) := by
          simp [logarithmicGraphStep]
        exact ⟨by rw [hre]; exact hw.1, by rw [hre]; exact hw.2.1,
          by rw [him]; dsimp only [α_0] at hα₀_lo_band; linarith only [hα₀_lo_band, hsub_in_band.1, hw.2.2.1],
          by rw [him]; dsimp only [α_0] at hα₀_hi_band; linarith only [hα₀_hi_band, hsub_in_band.2, hw.2.2.2]⟩
      have h2 : w - (k_sh : ℂ) * logarithmicGraphStep + logarithmicGraphStep ∈ almostFlatLogRegion r₂ r_E α N_init := by
        have hre : (w - (k_sh : ℂ) * logarithmicGraphStep + logarithmicGraphStep).re = w.re := by
          simp [logarithmicGraphStep]
        have him : (w - (k_sh : ℂ) * logarithmicGraphStep + logarithmicGraphStep).im =
            (w + logarithmicGraphStep).im - (k_sh : ℝ) * (2 * Real.pi) := by
          simp [logarithmicGraphStep]; ring
        exact ⟨by rw [hre]; exact hw.1, by rw [hre]; exact hw.2.1,
          by rw [him]; dsimp only [α_0] at hα₀_lo_band; linarith only [hα₀_lo_band, hsub_in_band.1, hw'.2.2.1],
          by rw [him]; dsimp only [α_0] at hα₀_hi_band; linarith only [hα₀_hi_band, hsub_in_band.2, hw'.2.2.2]⟩
      obtain ⟨q, hqp, hqlo, hqhi⟩ := hpres_0 _ h1 h2
      have hexp_q : Complex.exp (w - (k_sh : ℂ) * logarithmicGraphStep) = Complex.exp w := by
        unfold logarithmicGraphStep
        rw [Complex.exp_sub, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, div_one]
      rw [hexp_q] at hqp
      rw [(hagree_g0 w (hB_rinit w hw)).2, (hagree_g0 _ (hB_rinit _ hw')).2]
      have heq : w + logarithmicGraphStep - (k_sh : ℂ) * logarithmicGraphStep =
          w - (k_sh : ℂ) * logarithmicGraphStep + logarithmicGraphStep := by ring
      dsimp only [u_s0]; rw [heq]; exact ⟨q, hqp, hqlo, hqhi⟩
    have hwη_sub : w_η ∈ almostFlatLogRegion r₂ r_E α_sub m₀ := by
      have h1 : (1 : ℝ) ≤ ((m₀ / 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m₀ / 2 by omega)
      have h2 : ((m₀ / 2 : ℕ) : ℝ) + 1 ≤ (m₀ : ℝ) := by exact_mod_cast (show m₀ / 2 + 1 ≤ m₀ by omega)
      have hkc : (k_sub : ℝ) = -((m₀ / 2 : ℕ) : ℝ) := by dsimp only [k_sub]; simp only [Int.cast_neg, Int.cast_natCast]
      have hwη_im : w_η.im = 0 := by simp [w_η]
      refine ⟨by simpa [w_η] using hwηs_in.1, by simpa [w_η] using hwηs_in.2.1,
        by rw [hwη_im]; dsimp only [α_sub]; rw [hkc]; nlinarith only [h1, Real.pi_pos],
        by rw [hwη_im]; dsimp only [α_sub]; rw [hkc]; nlinarith only [h2, Real.pi_pos]⟩
    have hwη_esc_g : CM1SpacerEscape ctx r_E (Ψ_g w_η : ℂ) := by
      have hwη_rinit : w_η ∈ cm1LogBand r₂ r_init (-((N_tot : ℝ) * Real.pi) - 1 / 4) ((N_tot : ℝ) * Real.pi + 1 / 4) :=
        ⟨hwη_sub.1, hwη_sub.2.1.trans (Real.log_lt_log hr_E_pos (by linarith only [hr_init_gt10, hr_E_pos])),
          by linarith only [hsub_in_band.1, hwη_sub.2.2.1], by linarith only [hsub_in_band.2, hwη_sub.2.2.2]⟩
      rwa [(hagree_g0 w_η hwη_rinit).1]
    obtain ⟨Ψ_M, u_M, hmg_M, hagree_Mg, hcurv_M_ext, hord_M_ext, _, _, hsublin_M⟩ :=
      hcor37 ctx hr₂ h2r₂ (by linarith only [hr_init_gt10, hR₂_ge, hr_E_pos])
        (by have h1 : Ω₀ ≤ Ω₀_init := by dsimp only [Ω₀_init]; linarith only [le_max_left (Ω₀ + 1) (10 : ℝ)]
            nlinarith only [h1, hΩ₀_init, hR₂_ge, hr_E_pos])
        hRf_big ha_slab hτ_out_pos.le hτ_out_le hmg_g_sub
        (fun w hw hw' => by linarith only [(hgap_g w (hsub_sub hw) (hsub_sub hw')).1])
        (fun w hw => (hprops_g w (hsub_sub hw)).2.2.2.2.2.1)
        (fun t θ h1 h2 h3 h4 => (hm0_sum_gap t θ h1 h2 h3 h4).trans
          (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (by norm_num)) (hr₂.trans h1).le))
        (fun θ h1 h2 t ht => (hm0_sum_gap t θ (by linarith only [hr₂, h2r₂, hr_init_gt10, hR₂_ge, ht.1])
          ht.2 h1 h2).trans (by
            have hmin : min δ₀ (1 / 12800 : ℝ) ≤ δ₀ := min_le_left _ _
            nlinarith only [hmin, ht.2, hδ₀_pos, hr₂, h2r₂, hr_init_gt10, hR₂_ge, ht.1]))
        hpres_g_sub ⟨w_η, hwη_sub, hwη_esc_g⟩
    obtain ⟨hsublin_M_all, hsl_M_reset⟩ :=
      cm1_thmII021_step_reset ctx hr₂ h2r₂ hr_init_gt10 hR₂_ge hw_ext_gt
        hτ_eff_pos rfl hε_init_pos hε_init_le_ε1 hε_init_le_τ₀
        hkM1 hm_ge21 hkMm hm2 rfl rfl hα_mid_eq hα₀_lo_band hα₀_hi_band hsub_in_band hα_mid_in
        hmg_s0 hagree_g0 hcurv_mid_g hsublin_g
        hmg_M hagree_Mg hcurv_M_ext hord_M_ext hsublin_M
    obtain ⟨hht_M_R2, hgap_M_adv, hpres_M_adv⟩ :=
      cm1_thmII021_step_gap_pres ctx hr₂ h2r₂ hr_init_gt10 hR₂_ge hw_ext_gt h4R₂_Rf
        hτ_out_le hε_init_pos rfl
        hkM1 hm_ge21 hkMm hm2 rfl hα_mid_eq hα₀_lo_band hα₀_hi_band hsub_in_band hα_mid_in
        hmg_s0 (fun w hw => (hprops_g w hw).2.2.2.2.2.1) hagree_g0 hgap_g
        hpres_g_sub hmg_M hagree_Mg hord_M_ext hsublin_M_all
    exact cm1_thmII021_step_advance ctx hN_tot_ge1 hN_tot_odd hr₂ h2r₂ hr_init_gt10 hR₂_ge
      ha_slab hw_ext_gt h4R₂_Rf hτ_out_pos hτ_out_le rfl hδ₃_pos hδ₃_le_δ₂ hsharp_lt_τ₀
      hC3δ3_lt_half rfl hkM1 hm_ge21 hkMm hm2 rfl hα_mid_eq hsub_in_band hα_mid_in
      hwη_sub.1 hwη_sub.2.1 (by simp [w_η]) hwη_esc_g
      hcont_g hprops_g hagree_g0 hgap_g hcurv_mid_g
      hmg_M hagree_Mg hcurv_M_ext hsublin_M_all hsl_M_reset hht_M_R2 hgap_M_adv hpres_M_adv
  -- 5. Exhaust via `spacer_thmII021_iteration_reaches_target` and unshift back to `α_out`!
  obtain ⟨k_end, hR_ge_tgt, hInv_end⟩ :=
    spacer_thmII021_iteration_reaches_target hr_init_pos hInv_init hInv_step
  exact cm1_spacer_thmII021_extract ctx rfl hN_tot_ge_out hr_init_pos hr_init_le hR_ge_tgt
    hα₀_bounds hInv_end

/-! ## 2. CM I Theorem II.0.21-R1 — Decreasing orientation (`cm1_spacer_thmII021_decreasing`) -/

/-- **Node H4 Master Theorem (decreasing orientation — matches `CM1PropI016Core` / `CM1PushoffDisk` /
`CM1Thm03`)**: 20-line wrapper of `cm1_spacer_thmII021` via `ctx.reflZ` (`CM1SpacerIsometry.lean`). -/
theorem cm1_spacer_thmII021_decreasing
    (hII31 : CM1CorII31Step)
    {τ : ℝ} (hτ : 0 < τ) {N_out : ℕ} (hN_out : 1 ≤ N_out) :
    ∃ (N_init : ℕ) (Ω₁_out Ω₀_init ε_init : ℝ),
      N_out ≤ N_init ∧ 12 < Ω₁_out ∧ 4 < Ω₀_init ∧ 0 < ε_init ∧ ε_init ≤ min τ (1 / 10 ^ 6) ∧
      ∀ {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
        (ctx : CM1SpacerDiskContext M)
        {Ψ_0 : ℂ → barrierRegularLocus ctx.Q} {u_0 : ℂ → ℝ}
        {r₂ r_E r_init α : ℝ},
        0 < r₂ → 2 * r₂ ≤ r_E → Ω₀_init * r_E < r_init →
        r_init ≤ ctx.Rf / Ω₁_out →
        ctx.a_slab < r_E / 2 →
        AlmostFlatMultigraph (regularLocusCartesian ctx.Q)
          (surfaceCurvatureScale (regularLocusCartesian ctx.Q))
          (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_0 u_0 r₂ r_init α N_init ε_init →
        (∀ w ∈ almostFlatLogRegion r₂ r_init α N_init,
          w + logarithmicGraphStep ∈ almostFlatLogRegion r₂ r_init α N_init →
          u_0 (w + logarithmicGraphStep) < u_0 w) →
        (∀ w ∈ almostFlatLogRegion r₂ r_init α N_init,
          |u_0 w| ≤ r₂ / 2 + ε_init * Real.exp w.re) →
        CM1SpacerVerticalPresenceDec ctx u_0 r₂ r_E α N_init →
        (∃ w_η ∈ almostFlatLogRegion r₂ r_E α N_init,
          CM1SpacerEscape ctx r_E (Ψ_0 w_η : ℂ)) →
        ∃ (α_out : ℝ) (Ψ_out : ℂ → barrierRegularLocus ctx.Q) (u_out : ℂ → ℝ),
          α ≤ α_out ∧ α_out + 2 * Real.pi * (N_out : ℝ) ≤ α + 2 * Real.pi * (N_init : ℝ) ∧
          AlmostFlatMultigraph (regularLocusCartesian ctx.Q)
            (surfaceCurvatureScale (regularLocusCartesian ctx.Q))
            (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_out u_out
            r₂ (ctx.Rf / Ω₁_out) α_out N_out (min τ (1 / 10 ^ 6)) ∧
          (∀ w ∈ almostFlatLogRegion r₂ r_init α_out N_out,
            Ψ_out w = Ψ_0 w ∧ u_out w = u_0 w) ∧
          (∀ w ∈ almostFlatLogRegion r₂ (ctx.Rf / Ω₁_out) α_out N_out,
            w + logarithmicGraphStep ∈ almostFlatLogRegion r₂ (ctx.Rf / Ω₁_out) α_out N_out →
            u_out (w + logarithmicGraphStep) < u_out w) ∧
          InjOn Ψ_out (almostFlatLogRegion r₂ (ctx.Rf / Ω₁_out) α_out N_out) ∧
          (∀ w ∈ almostFlatLogRegion r₂ (ctx.Rf / Ω₁_out) α_out N_out,
            |u_out w| ≤ r₂ / 2 + (min τ (1 / 10 ^ 6)) * Real.exp w.re) := by
  obtain ⟨N_init, Ω₁_out, Ω₀_init, ε_init, hN, hΩ₁, hΩ₀, hε0, hεle, hmain⟩ :=
    cm1_spacer_thmII021 hII31 hτ hN_out
  refine ⟨N_init, Ω₁_out, Ω₀_init, ε_init, hN, hΩ₁, hΩ₀, hε0, hεle, ?_⟩
  intro M _ _ _ ctx Ψ_0 u_0 r₂ r_E r_init α hr₂ h2r₂ hΩ₀_init hr_init_le ha_slab
    hmg_0 hdec_0 hht_0 hpres_0 hη_0
  obtain ⟨α_out, Ψ'_out, u'_out, hαlo, hαhi, hmg', hagree', hord', hinj', hht'⟩ :=
    hmain ctx.reflZ hr₂ h2r₂ hΩ₀_init hr_init_le ha_slab
      (cm1_almostFlatMultigraph_reflZ ctx hmg_0)
      (fun w hw hw' => neg_lt_neg (hdec_0 w hw hw'))
      (fun w hw => by simpa [abs_neg] using hht_0 w hw)
      (cm1_spacerVerticalPresence_reflZ_of_dec hpres_0)
      (let ⟨w_η, hw_η, hη⟩ := hη_0; ⟨w_η, hw_η, cm1_spacerEscape_reflZ hη⟩)
  refine ⟨α_out, ctx.reflZUnlift ∘ Ψ'_out, fun w => -u'_out w, hαlo, hαhi,
    cm1_almostFlatMultigraph_unreflZ ctx hmg', ?_, fun w hw hw' => neg_lt_neg (hord' w hw hw'),
    fun w₁ hw₁ w₂ hw₂ heq => hinj' hw₁ hw₂ (Subtype.ext (by
      simpa [CM1SpacerDiskContext.reflZUnlift] using
        congrArg (fun y : barrierRegularLocus ctx.Q => y.1) heq)),
    fun w hw => by simpa [abs_neg] using hht' w hw⟩
  intro w hw
  obtain ⟨h1, h2⟩ := hagree' w hw
  exact ⟨Subtype.ext (by
    simpa [CM1SpacerDiskContext.reflZUnlift, CM1SpacerDiskContext.reflZLift] using
      congrArg (fun y : barrierRegularLocus ctx.reflZ.Q => y.1) h1), by linarith only [h2]⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_spacer_thmII021
#print axioms TwoAxisHelicoid.cm1_spacer_thmII021_decreasing
