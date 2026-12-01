import TwoAxisHelicoid.CM1SpacerLemmaII38Tools

/-!
# Node H7 (Part 2B-0b): Half-Step Chain Recovery & Open-Set Pasting

Lightweight module (~25s build) exporting `cm1II38_half_step_paste`, which executes one active
half-turn chain recovery (`cm1_spacer_recover_chain_up` + `cm1_spacer_glue_wedge_chain`) and pastes
`(Φ_m, Ψ_g, Φ_log)` into `(Φ_new, u_new)` on `(U₁ ∪ U₂) ∪ B_ch`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Function Filter MeasureTheory Metric Topology Manifold Bundle InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
  DifferentialGeometry.Topology
open scoped ContDiff Topology Manifold TwoAxisHelicoid.PlateauOperators RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

private theorem cm1II38_step_sectorLog_contAt {θ₀ : ℝ} {z : ℂ}
    (hre : 0 < (z * Complex.exp (-((θ₀ : ℂ) * I))).re) :
    ContinuousAt (cm1SectorLog θ₀) z := by
  let e : ℂ := Complex.exp (-((θ₀ : ℂ) * I))
  have hslit : z * e ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hre)
  have hlog : ContDiffAt ℝ ∞ Complex.log (z * e) :=
    ((analyticAt_id (𝕜 := ℂ) (z := z * e)).clog hslit).contDiffAt.restrict_scalars ℝ
  exact ((hlog.comp z (contDiffAt_id.mul contDiffAt_const)).add contDiffAt_const).continuousAt

/-- Factored recovery + gluing step (separated from open-set pasting for fast elaboration). -/
private theorem cm1II38_half_step_recover
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M)
    {N_tot m p : ℕ} (hN_tot : 1 ≤ N_tot) (oddN : Odd N_tot) (hmK : m + 1 ≤ cm1II38KSteps N_tot)
    {r₂ R_cur s s_cur r_out_m α_mid θ_hi_m θ_start θ_target δ₃ Mh_wall w_start : ℝ}
    (hr₂ : 0 < r₂) (h4r₂ : 4 * r₂ < s)
    (h2sR : (21 / 10 : ℝ) * s < R_cur) (hs_cur_lo : (39 / 40 : ℝ) * s ≤ s_cur) (hs_cur_hi : s_cur ≤ s)
    (hroutm_ge : (29 / 10 : ℝ) * s ≤ r_out_m) (hr_diff : r_out_m - 3 * s_cur = s / (40 * (cm1II38KSteps N_tot : ℝ)))
    (haBound : ctx.a_slab < s)
    (hα_lo : -((N_tot : ℝ) * Real.pi) ≤ α_mid)
    (hθ_start_ge : α_mid + 3 * Real.pi - 1 / 2 ≤ θ_start)
    (hθ_m_eq : θ_hi_m = θ_start + 1 / 2)
    (hθ_start_lt_N : θ_start < (N_tot : ℝ) * Real.pi)
    (hθ_target_le_pi : θ_target ≤ θ_start + Real.pi + 1 / 2)
    (hθ_target_le_N : θ_target ≤ (N_tot : ℝ) * Real.pi + 11 / 32)
    (hp_le_real : (p : ℝ) ≤ (θ_target + 1 / 32 - θ_start) * 16)
    (hp_le_step : p ≤ cm1II38PStep)
    (hδ0 : 0 ≤ δ₃) (hδ_le : δ₃ ≤ spacerDelta2 (cm1II38C3 N_tot))
    (hw_start_eq : w_start = (cm1II38Ceil N_tot) ^ (m * (cm1II38PStep + 1)) * (δ₃ * s))
    (hRf : 3 * s + Mh_wall + cm1II38C3 N_tot * δ₃ * s + s / 4 < ctx.Rf)
    {φstrip : ℝ × ℝ → ℂ}
    (strip : param_disk_minp_strip ctx.F φstrip ((39 / 40 : ℝ) * s) (2 * s)
      (-((N_tot : ℝ) * Real.pi)) ((N_tot : ℝ) * Real.pi))
    {θη : ℝ} (hθη : θη ∈ Icc (-((N_tot : ℝ) * Real.pi)) ((N_tot : ℝ) * Real.pi))
    (eta : param_disk_recov_escape ctx.F ctx.Near ((39 / 40 : ℝ) * s) (φstrip ((39 / 40 : ℝ) * s, θη)))
    {Ψ_g : ℂ → barrierRegularLocus ctx.Q}
    (hstrip_g : ∀ w ∈ cm1LogBand r₂ R_cur α_mid ((N_tot : ℝ) * Real.pi + 1 / 4),
      Real.log ((39 / 40 : ℝ) * s) ≤ w.re → w.re ≤ Real.log (2 * s) → w.im ≤ (N_tot : ℝ) * Real.pi →
      (Ψ_g w : ℂ) = φstrip (Real.exp w.re, w.im))
    {Φ_m : ℂ → barrierRegularLocus ctx.Q} {u_m : ℂ → ℝ}
    (hcont_Bin : ContinuousOn Φ_m (cm1LogBand r₂ r_out_m α_mid (min θ_hi_m ((N_tot : ℝ) * Real.pi + 1 / 4))))
    (hprops_Bin : ∀ w ∈ cm1LogBand r₂ r_out_m α_mid (min θ_hi_m ((N_tot : ℝ) * Real.pi + 1 / 4)),
      regularLocusCartesian ctx.Q (Φ_m w) = logarithmicGraph u_m w ∧
      ContDiffAt ℝ ∞ u_m w ∧
      coordinateMeanCurvature (logarithmicGraph u_m) w = 0 ∧
      (∀ d : ℂ, |fderiv ℝ u_m w d| ≤ spacerDeltaW * Real.exp w.re * ‖d‖) ∧
      |u_m w| ≤ Mh_wall)
    (hagree_mg : ∀ w ∈ cm1LogBand r₂ R_cur α_mid (min θ_hi_m ((N_tot : ℝ) * Real.pi + 1 / 4)), Φ_m w = Ψ_g w)
    (hgap0_m : ∀ u ∈ spacerRecoveryWedge s_cur θ_start ∩
        closedBall (spacerRecoveryCenter s_cur θ_start) (s_cur / 64),
      0 < u_m (cm1SectorLog θ_start u) - u_m (cm1SectorLog θ_start u - logarithmicGraphStep) ∧
      u_m (cm1SectorLog θ_start u) - u_m (cm1SectorLog θ_start u - logarithmicGraphStep) ≤ w_start)
    (hpres0_m : ∃ y : M, ctx.Y y ∈ trappedRegion
      (spacerRecoveryWedge s_cur θ_start ∩
        closedBall (spacerRecoveryCenter s_cur θ_start) (s_cur / 64))
      (fun z => u_m (cm1SectorLog θ_start z - logarithmicGraphStep))
      (fun z => regularLocusCartesian ctx.Q (Φ_m (cm1SectorLog θ_start z)) 2)) :
    let K := cm1II38KSteps N_tot
    let C_ceil := cm1II38Ceil N_tot
    let R_step := s_cur / (16 * (K : ℝ))
    let u_lo : ℂ → ℝ := fun w => u_m (w - logarithmicGraphStep)
    let B_ch := cm1LogBand (2 * s_cur) (3 * s_cur)
      (θ_start - 1 / 16) (θ_start + (p : ℝ) * (1 / 16) + 1 / 16)
    ∃ (Φ_ch : Fin (p + 1) → ℂ → barrierRegularLocus ctx.Q)
      (Φ_log : ℂ → barrierRegularLocus ctx.Q) (u_log : ℂ → ℝ),
      EqOn (Φ_ch ⟨0, Nat.zero_lt_succ p⟩) (fun u => Φ_m (cm1SectorLog θ_start u))
        (spacerRecoveryWedge s_cur θ_start ∩ closedBall (spacerRecoveryCenter s_cur θ_start) (s_cur / 64)) ∧
      (∀ i : Fin (p + 1),
        ContinuousOn (Φ_ch i) (spacerRecoveryWedge s_cur (θ_start + (i.1 : ℝ) * (1 / 16))) ∧
        (∀ u ∈ spacerRecoveryWedge s_cur (θ_start + (i.1 : ℝ) * (1 / 16)),
          spatialGraphProjection 0 1 (regularLocusCartesian ctx.Q (Φ_ch i u)) = u ∧
          u_lo (cm1SectorLog (θ_start + (i.1 : ℝ) * (1 / 16)) u) < regularLocusCartesian ctx.Q (Φ_ch i u) 2 ∧
          regularLocusCartesian ctx.Q (Φ_ch i u) 2 - u_lo (cm1SectorLog (θ_start + (i.1 : ℝ) * (1 / 16)) u) ≤
            C_ceil ^ (i.1 + 1) * w_start ∧
          ChartTilt (regularLocusCartesian ctx.Q) verticalUnit spacerKappa (Φ_ch i u) ∧
          IsCompact {y : barrierRegularLocus ctx.Q |
            riemannianEDistOf (barrierRegularMetric ctx.hQ) (Φ_ch i u) y ≤ ENNReal.ofReal (2 * R_step)}) ∧
        (∀ x, closedBall x (spacerR1 R_step) ⊆ spacerRecoveryWedge s_cur (θ_start + (i.1 : ℝ) * (1 / 16)) →
          TrappedPresence ctx.Y (spacerRecoveryWedge s_cur (θ_start + (i.1 : ℝ) * (1 / 16)))
            (fun u => u_lo (cm1SectorLog (θ_start + (i.1 : ℝ) * (1 / 16)) u))
            (fun z => regularLocusCartesian ctx.Q (Φ_ch i z) 2) x (spacerR1 R_step))) ∧
      ContinuousOn Φ_log B_ch ∧
      (∀ i : Fin (p + 1), ∀ w ∈ B_ch,
        |w.im - (θ_start + (i.1 : ℝ) * (1 / 16))| < 1 / 16 → Φ_log w = Φ_ch i (Complex.exp w)) ∧
      (∀ w ∈ B_ch,
        regularLocusCartesian ctx.Q (Φ_log w) = logarithmicGraph u_log w ∧
        ContDiffAt ℝ ∞ u_log w ∧
        coordinateMeanCurvature (logarithmicGraph u_log) w = 0 ∧
        (∀ d : ℂ, |fderiv ℝ u_log w d| ≤ spacerS1 * Real.exp w.re * ‖d‖) ∧
        ChartTilt (regularLocusCartesian ctx.Q) verticalUnit spacerKappa (Φ_log w) ∧
        (u_lo w < u_log w ∧ u_log w - u_lo w ≤ C_ceil ^ (p + 1) * w_start)) := by
  intro K C_ceil R_step u_lo B_ch
  have hK1 : 1 ≤ K := cm1II38KSteps_pos hN_tot
  have hK2 : 2 ≤ K := by dsimp only [K, cm1II38KSteps]; omega
  have hKR : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK2
  have hKpos : (0 : ℝ) < (K : ℝ) := by linarith only [hKR]
  have hs : 0 < s := by linarith only [hr₂, h4r₂]
  have hs_cur_pos : 0 < s_cur := by linarith only [hs, hs_cur_lo]
  have hC_ge1 : 1 ≤ C_ceil := cm1II38Ceil_ge_one N_tot
  have hδs0 : 0 ≤ δ₃ * s := mul_nonneg hδ0 hs.le
  have hC3δs0 : 0 ≤ cm1II38C3 N_tot * δ₃ * s := mul_nonneg (mul_nonneg (cm1II38C3_pos hN_tot).le hδ0) hs.le
  set C_step := C_ceil ^ (K * (cm1II38PStep + 1))
  have hwtot_le_C3 : (K : ℝ) * C_step * (δ₃ * s) ≤ cm1II38C3 N_tot * δ₃ * s := by
    have hsH_pos : 0 < s / (4 * (K : ℝ)) := by positivity
    have hval : (K : ℝ) * C_step * (δ₃ * s) = cm1II38C3 N_tot * δ₃ * (s / (4 * (K : ℝ))) := by
      simpa [K, C_step] using (div_eq_iff hsH_pos.ne').mp (cm1II38_wtot_div_sH hN_tot (δ₃ := δ₃) hs.ne')
    rw [hval]
    have hsH_le_s : s / (4 * (K : ℝ)) ≤ s := by rw [div_le_iff₀ (by positivity)]; nlinarith only [hs, hKR]
    have hC3δ : 0 ≤ cm1II38C3 N_tot * δ₃ := mul_nonneg (cm1II38C3_pos hN_tot).le hδ0
    nlinarith only [hsH_le_s, hC3δ]
  have hθ_start_lt_m : θ_start < min θ_hi_m ((N_tot : ℝ) * Real.pi + 1 / 4) :=
    lt_min (by linarith only [hθ_m_eq]) (by linarith only [hθ_start_lt_N])
  have hR_bounds := cm1_spacer_R_bounds hs_cur_pos hK1
  obtain ⟨hlo_graph, hlo_smooth, hlo_min, hlo_slope, hlo_height⟩ :=
    cm1II38_shifted_lower_wall ctx
      (fun w hw => (hprops_Bin w hw).1) (fun w hw => (hprops_Bin w hw).2.1)
      (fun w hw => (hprops_Bin w hw).2.2.1) (fun w hw => (hprops_Bin w hw).2.2.2.1)
      (fun w hw => (hprops_Bin w hw).2.2.2.2)
  have hRS_tiny : 2 * spacerRS R_step < s / (40 * (K : ℝ)) := by
    have hCS : 1 ≤ universalStableCurvatureConstant := universalStableCurvatureConstant_ge_one
    unfold spacerRS spacerRho
    have hdiv1 : R_step / universalStableCurvatureConstant ≤ R_step := div_le_self hR_bounds.1.le hCS
    have hR_le_s : R_step ≤ s / (16 * (K : ℝ)) := by
      dsimp only [R_step]; exact div_le_div_of_nonneg_right hs_cur_hi (by positivity)
    have h1 : 2 * (R_step / universalStableCurvatureConstant * (1 / 10 ^ 11 / 16)) ≤ R_step / 10 ^ 11 := by
      linarith only [hdiv1, hR_bounds.1]
    have h2 : s / (16 * (K : ℝ)) / 10 ^ 11 < s / (40 * (K : ℝ)) := by
      rw [div_div, div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hs, hKpos]
    linarith only [h1, h2, hR_le_s]
  have hsub_rad_hi : 3 * s_cur + 2 * spacerRS R_step < r_out_m := by linarith only [hr_diff, hRS_tiny]
  have hsub_ang_hi : θ_start + (p : ℝ) * (1 / 16) + 1 / 4 <
      min θ_hi_m ((N_tot : ℝ) * Real.pi + 1 / 4) + 2 * Real.pi := by
    have hp_cap : θ_start + (p : ℝ) * (1 / 16) ≤ θ_target + 1 / 32 := by linarith only [hp_le_real]
    rcases le_total θ_hi_m ((N_tot : ℝ) * Real.pi + 1 / 4) with hle | hle
    · rw [min_eq_left hle]; linarith only [hp_cap, hθ_target_le_pi, hθ_m_eq, Real.pi_gt_three]
    · rw [min_eq_right hle]; linarith only [hp_cap, hθ_target_le_N, Real.pi_gt_three]
  let φ₀ : ℂ → barrierRegularLocus ctx.Q := fun u => Φ_m (cm1SectorLog θ_start u)
  have hpow_next_le : C_ceil ^ (p + 1) * w_start ≤ C_ceil ^ ((m + 1) * (cm1II38PStep + 1)) * (δ₃ * s) := by
    rw [hw_start_eq, ← mul_assoc, ← pow_add]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC_ge1 ?_) hδs0
    have : (m + 1) * (cm1II38PStep + 1) = (cm1II38PStep + 1) + m * (cm1II38PStep + 1) := by ring
    omega
  have hw_top_star : C_ceil ^ (p + 1) * w_start ≤ spacerW0Star R_step :=
    hpow_next_le.trans (cm1II38_gap_le_w0Star hN_tot hmK hs hs_cur_lo hδ0 hδ_le)
  have hpow_le_C3 : C_ceil ^ (p + 1) * w_start ≤ cm1II38C3 N_tot * δ₃ * s := by
    have h1 : C_ceil ^ ((m + 1) * (cm1II38PStep + 1)) ≤ C_step :=
      pow_le_pow_right₀ hC_ge1 (Nat.mul_le_mul_right _ hmK)
    have h2 : C_step * (δ₃ * s) ≤ (K : ℝ) * C_step * (δ₃ * s) := by
      have h0 : 0 ≤ C_step * (δ₃ * s) := mul_nonneg (pow_nonneg (by linarith only [hC_ge1]) _) hδs0
      nlinarith only [hKR, h0]
    exact hpow_next_le.trans ((mul_le_mul_of_nonneg_right h1 hδs0).trans (h2.trans hwtot_le_C3))
  have hRf_chain : 3 * s_cur + Mh_wall + C_ceil ^ (p + 1) * w_start + s_cur / 8 < ctx.Rf := by
    linarith only [hRf, hpow_le_C3, hs_cur_hi, hs]
  have hroom_lo : 3 * s_cur + Mh_wall + 9 * spacerR1 R_step + 2 * spacerRS R_step < ctx.Rf := by
    have hR1_le : spacerR1 R_step ≤ s_cur / 64 := cm1_spacerR1_le_s_div_64 hs_cur_pos hR_bounds.2
    have hRS_s : spacerRS R_step ≤ s / 80 := by
      have h2eq : s / (40 * (K : ℝ)) = 2 * (s / (80 * (K : ℝ))) := by ring
      have hRS_le : spacerRS R_step ≤ s / (80 * (K : ℝ)) := by linarith only [hRS_tiny, h2eq]
      exact hRS_le.trans (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hs, hKR])
    linarith only [hRf, hR1_le, hRS_s, hs_cur_hi, hs, hC3δs0]
  have hanc_maps : ∀ u ∈ spacerRecoveryWedge s_cur θ_start ∩
      closedBall (spacerRecoveryCenter s_cur θ_start) (s_cur / 64),
      0 < (u * Complex.exp (-((θ_start : ℂ) * I))).re ∧
      cm1SectorLog θ_start u ∈ cm1LogBand r₂ r_out_m α_mid (min θ_hi_m ((N_tot : ℝ) * Real.pi + 1 / 4)) ∧
      Complex.exp (cm1SectorLog θ_start u) = u := by
    intro u hu
    have hsec := cm1_wedge_thickening_subset_polarSector hs_cur_pos hR_bounds.1 hR_bounds.2
      (self_subset_thickening (spacerRS_pos hR_bounds.1) _ hu.1)
    have hdist : ‖u - spacerRecoveryCenter s_cur θ_start‖ ≤ s_cur / 64 := by
      have := mem_closedBall.mp hu.2; rwa [dist_eq_norm] at this
    have hkn : ‖spacerRecoveryCenter s_cur θ_start‖ = 2 * s_cur := by
      unfold spacerRecoveryCenter
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith only [hs_cur_pos])]
    have hunorm_hi : ‖u‖ ≤ (129 / 64 : ℝ) * s_cur := by
      have htri := norm_add_le (u - spacerRecoveryCenter s_cur θ_start) (spacerRecoveryCenter s_cur θ_start)
      simp only [sub_add_cancel] at htri; linarith only [htri, hdist, hkn]
    have hunorm_pos : 0 < ‖u‖ := lt_trans (by positivity) hsec.1
    have hre_log : (cm1SectorLog θ_start u).re = Real.log ‖u‖ := by
      unfold cm1SectorLog; rw [add_re, Complex.log_re, spacer_norm_rot]; simp
    have him_log : (cm1SectorLog θ_start u).im =
        θ_start + Complex.arg (u * Complex.exp (-((θ_start : ℂ) * I))) := by
      unfold cm1SectorLog; rw [add_im, Complex.log_im]; simp [add_comm]
    have hne : u * Complex.exp (-((θ_start : ℂ) * I)) ≠ 0 := fun h0 => by
      have := hsec.2.2.1; rw [h0, zero_re] at this; exact lt_irrefl 0 this
    have hexp : Complex.exp (cm1SectorLog θ_start u) = u := by
      unfold cm1SectorLog
      rw [Complex.exp_add, Complex.exp_log hne, mul_assoc, ← Complex.exp_add,
        neg_add_cancel, Complex.exp_zero, mul_one]
    have harg := abs_lt.mp hsec.2.2.2
    refine ⟨hsec.2.2.1, ⟨by rw [hre_log]; exact Real.log_lt_log hr₂ (by linarith only [h4r₂, hs_cur_lo, hsec.1, hs]),
      by rw [hre_log]; exact Real.log_lt_log hunorm_pos (by linarith only [hunorm_hi, hs_cur_hi, hroutm_ge, hs]),
      by rw [him_log]; linarith only [harg.1, hθ_start_ge, Real.pi_gt_three],
      by rw [him_log]; exact lt_min (by linarith only [harg.2, hθ_m_eq])
           (by linarith only [hθ_start_lt_N, harg.2])⟩, hexp⟩
  have hcont₀ : ContinuousOn φ₀ (spacerRecoveryWedge s_cur θ_start ∩
      closedBall (spacerRecoveryCenter s_cur θ_start) (s_cur / 64)) :=
    hcont_Bin.comp (fun u hu => (cm1II38_step_sectorLog_contAt (hanc_maps u hu).1).continuousWithinAt)
      (fun u hu => (hanc_maps u hu).2.1)
  have hinit₀ : ∀ u ∈ spacerRecoveryWedge s_cur θ_start ∩
      closedBall (spacerRecoveryCenter s_cur θ_start) (s_cur / 64),
      spatialGraphProjection 0 1 (regularLocusCartesian ctx.Q (φ₀ u)) = u ∧
      (u_lo (cm1SectorLog θ_start u) < regularLocusCartesian ctx.Q (φ₀ u) 2 ∧
        regularLocusCartesian ctx.Q (φ₀ u) 2 - u_lo (cm1SectorLog θ_start u) ≤ w_start) ∧
      ChartTilt (regularLocusCartesian ctx.Q) verticalUnit spacerKappa (φ₀ u) := by
    intro u hu
    have hmap := hanc_maps u hu
    have hgr_u := (hprops_Bin _ hmap.2.1).1
    have h2 : regularLocusCartesian ctx.Q (φ₀ u) 2 = u_m (cm1SectorLog θ_start u) := by
      change regularLocusCartesian ctx.Q (Φ_m (cm1SectorLog θ_start u)) 2 = _; rw [hgr_u]; rfl
    refine ⟨?_, ?_, cm1II38_chartTilt_of_logBand_slope ctx hcont_Bin
        (fun w hw => (hprops_Bin w hw).1) (fun w hw => (hprops_Bin w hw).2.1)
        (fun w hw => (hprops_Bin w hw).2.2.2.1) hmap.1 hmap.2.1⟩
    · change spatialGraphProjection 0 1 (regularLocusCartesian ctx.Q (Φ_m (cm1SectorLog θ_start u))) = u
      rw [hgr_u]
      have : spatialGraphProjection 0 1 (logarithmicGraph u_m (cm1SectorLog θ_start u)) =
          Complex.exp (cm1SectorLog θ_start u) := by
        apply Complex.ext <;> simp [spatialGraphProjection, logarithmicGraph]
      rw [this, hmap.2.2]
    · rw [h2]; exact ⟨by linarith only [(hgap0_m u hu).1], (hgap0_m u hu).2⟩
  have hanchor₀ : θ_start < (N_tot : ℝ) * Real.pi →
      (φ₀ (spacerRecoveryCenter s_cur θ_start) : ℂ) = φstrip (2 * s_cur, θ_start) := by
    intro hlt_N
    have hlog_c : cm1SectorLog θ_start (spacerRecoveryCenter s_cur θ_start) =
        (Real.log (2 * s_cur) : ℂ) + (θ_start : ℂ) * I := by
      have hrot : spacerRecoveryCenter s_cur θ_start * Complex.exp (-((θ_start : ℂ) * I)) =
          ((2 * s_cur : ℝ) : ℂ) := by
        unfold spacerRecoveryCenter; rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
      unfold cm1SectorLog; rw [hrot]
      apply Complex.ext
      · rw [add_re, Complex.log_re, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * s_cur)]; simp
      · rw [add_im, Complex.log_im, Complex.arg_ofReal_of_nonneg (by positivity : 0 ≤ 2 * s_cur)]; simp
    have hre_val : (cm1SectorLog θ_start (spacerRecoveryCenter s_cur θ_start)).re = Real.log (2 * s_cur) := by
      rw [hlog_c]; simp
    have him_val : (cm1SectorLog θ_start (spacerRecoveryCenter s_cur θ_start)).im = θ_start := by
      rw [hlog_c]; simp
    have hmem_g : cm1SectorLog θ_start (spacerRecoveryCenter s_cur θ_start) ∈
        cm1LogBand r₂ R_cur α_mid (min θ_hi_m ((N_tot : ℝ) * Real.pi + 1 / 4)) :=
      ⟨by rw [hre_val]; exact Real.log_lt_log hr₂ (by linarith only [h4r₂, hs_cur_lo, hs]),
        by rw [hre_val]; exact Real.log_lt_log (by positivity) (by linarith only [hs_cur_hi, h2sR, hs]),
        by rw [him_val]; linarith only [hθ_start_ge, Real.pi_gt_three],
        by rw [him_val]; exact hθ_start_lt_m⟩
    have hst := hstrip_g _ ⟨hmem_g.1, hmem_g.2.1, hmem_g.2.2.1, lt_of_lt_of_le hmem_g.2.2.2 (min_le_right _ _)⟩
      (by rw [hre_val]; exact Real.log_le_log (by positivity) (by linarith only [hs_cur_lo, hs]))
      (by rw [hre_val]; exact Real.log_le_log (by positivity) (by linarith only [hs_cur_hi]))
      (by rw [him_val]; exact hlt_N.le)
    change (Φ_m (cm1SectorLog θ_start (spacerRecoveryCenter s_cur θ_start)) : ℂ) = _
    rw [hagree_mg _ hmem_g, hst, hre_val, him_val, Real.exp_log (by positivity)]
  obtain ⟨Φ_ch, heq0_ch, hprops_ch, hglue_ch⟩ := cm1_spacer_recover_chain_up ctx (u_lo := u_lo)
    hr₂ spacerDeltaW_nonneg le_rfl hlo_graph hlo_smooth hlo_min hlo_slope hlo_height
    hs_cur_pos hK1 (by linarith only [h4r₂, hs_cur_lo, hs]) hsub_rad_hi
    (by linarith only [hθ_start_ge, Real.pi_gt_three])
    hsub_ang_hi oddN (cm1_spacer_strip_restrict ctx strip hs_cur_pos hs_cur_lo (by linarith only [hs_cur_hi]))
    (by linarith only [haBound, hs_cur_lo, hs]) hθη
    (cm1_spacer_escape_extend_strip ctx strip hθη hs_cur_lo (by linarith only [hs_cur_hi, hs]) eta)
    (by linarith only [hα_lo, hθ_start_ge, Real.pi_gt_three])
    (by linarith only [hp_le_real, hθ_target_le_N])
    hw_top_star hRf_chain hroom_lo φ₀ hcont₀ hinit₀ hanchor₀ hpres0_m
  obtain ⟨Φ_log, u_log, hcont_log, hagree_log_i, hgr_log, hsm_log, hmin_log, hsl_log,
    htilt_log, hgap_log⟩ := cm1_spacer_glue_wedge_chain ctx (u_lo := u_lo) hs_cur_pos hK1
    (fun i => ⟨(hprops_ch i).1, (hprops_ch i).2.1⟩) hglue_ch
  exact ⟨Φ_ch, Φ_log, u_log, heq0_ch, hprops_ch, hcont_log, hagree_log_i,
    fun w hw => ⟨hgr_log w hw, hsm_log w hw, hmin_log w hw, hsl_log w hw, htilt_log w hw, hgap_log w hw⟩⟩

/-- Executes chain recovery + gluing + open-set pasting of `Φ_m`, `Ψ_g`, and `Φ_log` for one active
step `m → m + 1` of `cm1_spacer_single_pass_half`. -/
theorem cm1II38_half_step_paste
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M)
    {N_tot m : ℕ} (hN_tot : 1 ≤ N_tot) (oddN : Odd N_tot) (hmK : m + 1 ≤ cm1II38KSteps N_tot)
    {r₂ R_cur s α_mid δ₃ Mh_wall : ℝ}
    (hr₂ : 0 < r₂) (h4r₂ : 4 * r₂ < s)
    (h2sR : (21 / 10 : ℝ) * s < R_cur) (hR_lt : R_cur < (29 / 10 : ℝ) * s)
    (haBound : ctx.a_slab < s)
    (hα_lo : -((N_tot : ℝ) * Real.pi) ≤ α_mid)
    (hδ0 : 0 ≤ δ₃) (hδ_le : δ₃ ≤ spacerDelta2 (cm1II38C3 N_tot))
    (hRf : 3 * s + Mh_wall + cm1II38C3 N_tot * δ₃ * s + s / 4 < ctx.Rf)
    {φstrip : ℝ × ℝ → ℂ}
    (strip : param_disk_minp_strip ctx.F φstrip ((39 / 40 : ℝ) * s) (2 * s)
      (-((N_tot : ℝ) * Real.pi)) ((N_tot : ℝ) * Real.pi))
    {θη : ℝ} (hθη : θη ∈ Icc (-((N_tot : ℝ) * Real.pi)) ((N_tot : ℝ) * Real.pi))
    (eta : param_disk_recov_escape ctx.F ctx.Near ((39 / 40 : ℝ) * s) (φstrip ((39 / 40 : ℝ) * s, θη)))
    {Ψ_g : ℂ → barrierRegularLocus ctx.Q} {u_g : ℂ → ℝ}
    (hcont_g : ContinuousOn Ψ_g (cm1LogBand r₂ R_cur α_mid ((N_tot : ℝ) * Real.pi + 1 / 4)))
    (hgr_g : ∀ w ∈ cm1LogBand r₂ R_cur α_mid ((N_tot : ℝ) * Real.pi + 1 / 4),
      regularLocusCartesian ctx.Q (Ψ_g w) = logarithmicGraph u_g w)
    (hsm_g : ∀ w ∈ cm1LogBand r₂ R_cur α_mid ((N_tot : ℝ) * Real.pi + 1 / 4), ContDiffAt ℝ ∞ u_g w)
    (hmin_g : ∀ w ∈ cm1LogBand r₂ R_cur α_mid ((N_tot : ℝ) * Real.pi + 1 / 4),
      coordinateMeanCurvature (logarithmicGraph u_g) w = 0)
    (hloc_g : ∀ w ∈ cm1LogBand r₂ R_cur α_mid ((N_tot : ℝ) * Real.pi + 1 / 4),
      LocallyInjectiveAt (fun y => spatialGraphProjection 0 1 (regularLocusCartesian ctx.Q y)) (Ψ_g w))
    (hstrip_g : ∀ w ∈ cm1LogBand r₂ R_cur α_mid ((N_tot : ℝ) * Real.pi + 1 / 4),
      Real.log ((39 / 40 : ℝ) * s) ≤ w.re → w.re ≤ Real.log (2 * s) → w.im ≤ (N_tot : ℝ) * Real.pi →
      (Ψ_g w : ℂ) = φstrip (Real.exp w.re, w.im))
    (hdone : α_mid + ((m + 3 : ℕ) : ℝ) * Real.pi < (N_tot : ℝ) * Real.pi + 11 / 32)
    {Φ_m : ℂ → barrierRegularLocus ctx.Q} {u_m : ℂ → ℝ}
    (hcont_m : let K := cm1II38KSteps N_tot
      let s_of : ℕ → ℝ := fun k => s * (1 - (k : ℝ) / (40 * (K : ℝ)))
      let r_in : ℕ → ℝ := fun k => 2 * s + (k : ℝ) * (s / (20 * (K : ℝ)))
      let r_out : ℕ → ℝ := fun k => 3 * s_of k - s / (20 * (K : ℝ))
      let θ_hi : ℕ → ℝ := fun k => min (α_mid + ((k + 3 : ℕ) : ℝ) * Real.pi) ((N_tot : ℝ) * Real.pi + 11 / 32)
      ContinuousOn Φ_m (cm1LogBand (r_in m) (r_out m) α_mid (θ_hi m) ∪
        cm1LogBand r₂ (r_out m) α_mid (min (θ_hi m) ((N_tot : ℝ) * Real.pi + 1 / 4))))
    (hprops_m : let K := cm1II38KSteps N_tot
      let s_of : ℕ → ℝ := fun k => s * (1 - (k : ℝ) / (40 * (K : ℝ)))
      let r_in : ℕ → ℝ := fun k => 2 * s + (k : ℝ) * (s / (20 * (K : ℝ)))
      let r_out : ℕ → ℝ := fun k => 3 * s_of k - s / (20 * (K : ℝ))
      let θ_hi : ℕ → ℝ := fun k => min (α_mid + ((k + 3 : ℕ) : ℝ) * Real.pi) ((N_tot : ℝ) * Real.pi + 11 / 32)
      ∀ w ∈ cm1LogBand (r_in m) (r_out m) α_mid (θ_hi m) ∪
          cm1LogBand r₂ (r_out m) α_mid (min (θ_hi m) ((N_tot : ℝ) * Real.pi + 1 / 4)),
        regularLocusCartesian ctx.Q (Φ_m w) = logarithmicGraph u_m w ∧
        ContDiffAt ℝ ∞ u_m w ∧
        coordinateMeanCurvature (logarithmicGraph u_m) w = 0 ∧
        (∀ d : ℂ, |fderiv ℝ u_m w d| ≤ spacerDeltaW * Real.exp w.re * ‖d‖) ∧
        |u_m w| ≤ Mh_wall ∧
        LocallyInjectiveAt (fun y => spatialGraphProjection 0 1 (regularLocusCartesian ctx.Q y)) (Φ_m w))
    (hagree_mg : let θ_hi : ℕ → ℝ := fun k => min (α_mid + ((k + 3 : ℕ) : ℝ) * Real.pi) ((N_tot : ℝ) * Real.pi + 11 / 32)
      ∀ w ∈ cm1LogBand r₂ R_cur α_mid (min (θ_hi m) ((N_tot : ℝ) * Real.pi + 1 / 4)),
        Φ_m w = Ψ_g w ∧ u_m w = u_g w)
    (hgap0_m : let K := cm1II38KSteps N_tot
      let s_cur := s * (1 - ((m + 1 : ℕ) : ℝ) / (40 * (K : ℝ)))
      let θ_start := α_mid + ((m + 3 : ℕ) : ℝ) * Real.pi - 1 / 2
      ∀ u ∈ spacerRecoveryWedge s_cur θ_start ∩
          closedBall (spacerRecoveryCenter s_cur θ_start) (s_cur / 64),
        0 < u_m (cm1SectorLog θ_start u) - u_m (cm1SectorLog θ_start u - logarithmicGraphStep) ∧
        u_m (cm1SectorLog θ_start u) - u_m (cm1SectorLog θ_start u - logarithmicGraphStep) ≤
          (cm1II38Ceil N_tot) ^ (m * (cm1II38PStep + 1)) * (δ₃ * s))
    (hpres0_m : let K := cm1II38KSteps N_tot
      let s_cur := s * (1 - ((m + 1 : ℕ) : ℝ) / (40 * (K : ℝ)))
      let θ_start := α_mid + ((m + 3 : ℕ) : ℝ) * Real.pi - 1 / 2
      ∃ y : M, ctx.Y y ∈ trappedRegion
        (spacerRecoveryWedge s_cur θ_start ∩
          closedBall (spacerRecoveryCenter s_cur θ_start) (s_cur / 64))
        (fun z => u_m (cm1SectorLog θ_start z - logarithmicGraphStep))
        (fun z => regularLocusCartesian ctx.Q (Φ_m (cm1SectorLog θ_start z)) 2)) :
    let K := cm1II38KSteps N_tot
    let C_ceil := cm1II38Ceil N_tot
    let s_of : ℕ → ℝ := fun k => s * (1 - (k : ℝ) / (40 * (K : ℝ)))
    let s_cur := s_of (m + 1)
    let r_in : ℕ → ℝ := fun k => 2 * s + (k : ℝ) * (s / (20 * (K : ℝ)))
    let r_out : ℕ → ℝ := fun k => 3 * s_of k - s / (20 * (K : ℝ))
    let θ_hi : ℕ → ℝ := fun k => min (α_mid + ((k + 3 : ℕ) : ℝ) * Real.pi) ((N_tot : ℝ) * Real.pi + 11 / 32)
    let θ_start := α_mid + ((m + 3 : ℕ) : ℝ) * Real.pi - 1 / 2
    let θ_target := θ_hi (m + 1)
    let p : ℕ := ⌊(θ_target + 1 / 32 - θ_start) * 16⌋₊
    let R_step := s_cur / (16 * (K : ℝ))
    let w_start := C_ceil ^ (m * (cm1II38PStep + 1)) * (δ₃ * s)
    let u_lo : ℂ → ℝ := fun w => u_m (w - logarithmicGraphStep)
    let B_ch := cm1LogBand (2 * s_cur) (3 * s_cur)
      (θ_start - 1 / 16) (θ_start + (p : ℝ) * (1 / 16) + 1 / 16)
    let U₁ := cm1LogBand (r_in m) (r_out m) α_mid (θ_hi m) ∪
      cm1LogBand r₂ (r_out m) α_mid (min (θ_hi m) ((N_tot : ℝ) * Real.pi + 1 / 4))
    let U₂ := cm1LogBand r₂ R_cur α_mid (min (θ_hi (m + 1)) ((N_tot : ℝ) * Real.pi + 1 / 4))
    ∃ (Φ_ch : Fin (p + 1) → ℂ → barrierRegularLocus ctx.Q)
      (Φ_log Φ_new : ℂ → barrierRegularLocus ctx.Q) (u_log u_new : ℂ → ℝ),
      (∀ i : Fin (p + 1),
        ContinuousOn (Φ_ch i) (spacerRecoveryWedge s_cur (θ_start + (i.1 : ℝ) * (1 / 16))) ∧
        (∀ u ∈ spacerRecoveryWedge s_cur (θ_start + (i.1 : ℝ) * (1 / 16)),
          spatialGraphProjection 0 1 (regularLocusCartesian ctx.Q (Φ_ch i u)) = u ∧
          u_lo (cm1SectorLog (θ_start + (i.1 : ℝ) * (1 / 16)) u) < regularLocusCartesian ctx.Q (Φ_ch i u) 2 ∧
          regularLocusCartesian ctx.Q (Φ_ch i u) 2 - u_lo (cm1SectorLog (θ_start + (i.1 : ℝ) * (1 / 16)) u) ≤
            C_ceil ^ (i.1 + 1) * w_start ∧
          ChartTilt (regularLocusCartesian ctx.Q) verticalUnit spacerKappa (Φ_ch i u) ∧
          IsCompact {y : barrierRegularLocus ctx.Q |
            riemannianEDistOf (barrierRegularMetric ctx.hQ) (Φ_ch i u) y ≤ ENNReal.ofReal (2 * R_step)}) ∧
        (∀ x, closedBall x (spacerR1 R_step) ⊆ spacerRecoveryWedge s_cur (θ_start + (i.1 : ℝ) * (1 / 16)) →
          TrappedPresence ctx.Y (spacerRecoveryWedge s_cur (θ_start + (i.1 : ℝ) * (1 / 16)))
            (fun u => u_lo (cm1SectorLog (θ_start + (i.1 : ℝ) * (1 / 16)) u))
            (fun z => regularLocusCartesian ctx.Q (Φ_ch i z) 2) x (spacerR1 R_step))) ∧
      (∀ i : Fin (p + 1), ∀ w ∈ B_ch,
        |w.im - (θ_start + (i.1 : ℝ) * (1 / 16))| < 1 / 16 → Φ_log w = Φ_ch i (Complex.exp w)) ∧
      (∀ w ∈ B_ch, ContDiffAt ℝ ∞ u_log w ∧
        coordinateMeanCurvature (logarithmicGraph u_log) w = 0 ∧
        (∀ d : ℂ, |fderiv ℝ u_log w d| ≤ spacerS1 * Real.exp w.re * ‖d‖) ∧
        ChartTilt (regularLocusCartesian ctx.Q) verticalUnit spacerKappa (Φ_log w) ∧
        (u_lo w < u_log w ∧ u_log w - u_lo w ≤ C_ceil ^ (p + 1) * w_start)) ∧
      ContinuousOn Φ_new ((U₁ ∪ U₂) ∪ B_ch) ∧
      (∀ w ∈ (U₁ ∪ U₂) ∪ B_ch,
        regularLocusCartesian ctx.Q (Φ_new w) = logarithmicGraph u_new w ∧
        ContDiffAt ℝ ∞ u_new w ∧
        coordinateMeanCurvature (logarithmicGraph u_new) w = 0) ∧
      (∀ w ∈ U₁, Φ_new w = Φ_m w ∧ u_new w = u_m w) ∧
      (∀ w ∈ U₂, Φ_new w = Ψ_g w ∧ u_new w = u_g w) ∧
      (∀ w ∈ B_ch, Φ_new w = Φ_log w ∧ u_new w = u_log w) := by
  intro K C_ceil s_of s_cur r_in r_out θ_hi θ_start θ_target p R_step w_start u_lo B_ch U₁ U₂
  have hK1 : 1 ≤ K := cm1II38KSteps_pos hN_tot
  have hK2 : 2 ≤ K := by dsimp only [K, cm1II38KSteps]; omega
  have hKR : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK2
  have hKpos : (0 : ℝ) < (K : ℝ) := by linarith only [hKR]
  have hs : 0 < s := by linarith only [hr₂, h4r₂]
  have hm_le : m ≤ K := Nat.le_of_succ_le hmK
  have hs_of_bounds : ∀ k ≤ K, (39 / 40 : ℝ) * s ≤ s_of k ∧ s_of k ≤ s := by
    intro k hk
    have hkR : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk
    have hdiv_le : (k : ℝ) / (40 * (K : ℝ)) ≤ 1 / 40 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hkR]
    have hdiv_0 : 0 ≤ (k : ℝ) / (40 * (K : ℝ)) := by positivity
    dsimp only [s_of]; exact ⟨by nlinarith only [hs, hdiv_le], by nlinarith only [hs, hdiv_0]⟩
  have hr_in_bounds : ∀ k ≤ K, 2 * s ≤ r_in k ∧ r_in k ≤ (205 / 100 : ℝ) * s := by
    intro k hk
    have hkR : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hdiv_pos : 0 < s / (20 * (K : ℝ)) := by positivity
    have hK_eq : (K : ℝ) * (s / (20 * (K : ℝ))) = s / 20 := by field_simp [hKpos.ne']
    dsimp only [r_in]
    exact ⟨by nlinarith only [hdiv_pos, hk0], by nlinarith only [hdiv_pos, hkR, hK_eq]⟩
  have hr_out_ge : ∀ k ≤ K, (29 / 10 : ℝ) * s ≤ r_out k := fun k hk => by
    have hdiv_le : s / (20 * (K : ℝ)) ≤ s / 40 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hs, hKR]
    dsimp only [r_out]; linarith only [(hs_of_bounds k hk).1, hdiv_le, hs]
  have hs_cur_b := hs_of_bounds (m + 1) hmK
  have hs_cur_pos : 0 < s_cur := by linarith only [hs, hs_cur_b.1]
  have hs_step_diff : s_of m - s_cur = s / (40 * (K : ℝ)) := by dsimp only [s_cur, s_of]; push_cast; ring
  have hr_diff : r_out m - 3 * s_cur = s / (40 * (K : ℝ)) := by
    dsimp only [r_out]; have : s / (20 * (K : ℝ)) = 2 * (s / (40 * (K : ℝ))) := by ring
    linarith only [hs_step_diff, this]
  have h3scur_lt_routm : 3 * s_cur < r_out m := by
    have hpos : 0 < s / (40 * (K : ℝ)) := by positivity
    linarith only [hr_diff, hpos]
  have hrin_pos : 0 < r_in m := by linarith only [(hr_in_bounds m hm_le).1, hs]
  have hθ_start_ge : α_mid + 3 * Real.pi - 1 / 2 ≤ θ_start := by
    dsimp only [θ_start]; have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    push_cast; nlinarith only [hm0, Real.pi_pos]
  have hθ_m_eq : θ_hi m = α_mid + ((m + 3 : ℕ) : ℝ) * Real.pi := min_eq_left hdone.le
  have hθ_m_start : θ_hi m = θ_start + 1 / 2 := by rw [hθ_m_eq]; dsimp only [θ_start]; ring
  have hθ_start_lt_N : θ_start < (N_tot : ℝ) * Real.pi := by dsimp only [θ_start]; linarith only [hdone]
  have hθ_start_lt_m : θ_start < min (θ_hi m) ((N_tot : ℝ) * Real.pi + 1 / 4) :=
    lt_min (by linarith only [hθ_m_start]) (by linarith only [hθ_start_lt_N])
  have hθ_target_ge : θ_start + 1 / 2 ≤ θ_target := by
    dsimp only [θ_target, θ_hi, θ_start]
    exact le_min (by push_cast; linarith only [Real.pi_pos]) (by linarith only [hdone])
  have hθ_target_le_pi : θ_target ≤ θ_start + Real.pi + 1 / 2 := by
    dsimp only [θ_target, θ_hi, θ_start]; exact (min_le_left _ _).trans (by push_cast; linarith)
  have hspan_pos : 0 < (θ_target + 1 / 32 - θ_start) * 16 := by linarith only [hθ_target_ge]
  have hp_le_real : (p : ℝ) ≤ (θ_target + 1 / 32 - θ_start) * 16 := Nat.floor_le hspan_pos.le
  have hp_gt_real : (θ_target + 1 / 32 - θ_start) * 16 < (p : ℝ) + 1 := Nat.lt_floor_add_one _
  have hp_le_step : p ≤ cm1II38PStep := by
    have h1 : (p : ℝ) < 64 := by linarith only [hp_le_real, hθ_target_le_pi, Real.pi_lt_d2]
    have h2 : p < 64 := by exact_mod_cast h1
    unfold cm1II38PStep; omega
  have hch_hi_gt : θ_target + 1 / 32 < θ_start + (p : ℝ) * (1 / 16) + 1 / 16 := by linarith only [hp_gt_real]
  -- Step 1: Recover & glue chain via `cm1II38_half_step_recover`
  obtain ⟨Φ_ch, Φ_log, u_log, heq0_ch, hprops_ch, hcont_log, hagree_log_i, hlog_all⟩ :=
    cm1II38_half_step_recover ctx hN_tot oddN hmK hr₂ h4r₂ h2sR hs_cur_b.1 hs_cur_b.2
      (hr_out_ge m hm_le) hr_diff haBound hα_lo hθ_start_ge hθ_m_start hθ_start_lt_N
      hθ_target_le_pi (min_le_right _ _) hp_le_real hp_le_step hδ0 hδ_le rfl hRf
      strip hθη eta hstrip_g (hcont_m.mono subset_union_right)
      (fun w hw => let h := hprops_m w (Or.inr hw); ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩)
      (fun w hw => (hagree_mg w hw).1) hgap0_m hpres0_m
  -- Step 2: Paste `Φ_m` on `U₁`, `Ψ_g` on `U₂`, and `Φ_log` on `B_ch`
  have hU₁_open : IsOpen U₁ := (cm1LogBand_isOpen _ _ _ _).union (cm1LogBand_isOpen _ _ _ _)
  have hU₂_open : IsOpen U₂ := cm1LogBand_isOpen _ _ _ _
  have hU₂_sub_g : U₂ ⊆ cm1LogBand r₂ R_cur α_mid ((N_tot : ℝ) * Real.pi + 1 / 4) :=
    fun w hw => ⟨hw.1, hw.2.1, hw.2.2.1, lt_of_lt_of_le hw.2.2.2 (min_le_right _ _)⟩
  obtain ⟨Φ_12, u_12, hΦ12_1, hΦ12_2, hu12_1, hu12_2, hcont_12, hgr_12, hsm_12, hmin_12⟩ :=
    cm1_spacer_paste_open_lifts ctx hU₁_open hU₂_open hcont_m (hcont_g.mono hU₂_sub_g)
      (fun w hw => (hprops_m w hw).1) (fun w hw => hgr_g w (hU₂_sub_g hw))
      (fun w hw => (hprops_m w hw).2.1) (fun w hw => hsm_g w (hU₂_sub_g hw))
      (fun w hw => (hprops_m w hw).2.2.1) (fun w hw => hmin_g w (hU₂_sub_g hw))
      (fun w ⟨hw1, hw2⟩ => (hagree_mg w ⟨hw2.1, hw2.2.1, hw2.2.2.1, lt_min
        (by rcases hw1 with h | h; exact h.2.2.2; exact lt_of_lt_of_le h.2.2.2 (min_le_left _ _))
        (lt_of_lt_of_le hw2.2.2.2 (min_le_right _ _))⟩).1)
  set w_pt : ℂ := (Real.log (2 * s_cur + s_cur / 128) : ℂ) + (θ_start : ℂ) * I
  have hwpt_re : w_pt.re = Real.log (2 * s_cur + s_cur / 128) := by simp [w_pt]
  have hwpt_im : w_pt.im = θ_start := by simp [w_pt]
  have hwpt_exp : Complex.exp w_pt = ((2 * s_cur + s_cur / 128 : ℝ) : ℂ) *
      Complex.exp (((θ_start : ℝ) : ℂ) * I) := by
    dsimp only [w_pt]; rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (by positivity)]
  have hwpt_in_Bch : w_pt ∈ B_ch :=
    ⟨by rw [hwpt_re]; exact Real.log_lt_log (by positivity) (by linarith only [hs_cur_pos]),
      by rw [hwpt_re]; exact Real.log_lt_log (by positivity) (by linarith only [hs_cur_pos]),
      by rw [hwpt_im]; linarith, by rw [hwpt_im]; linarith only [hch_hi_gt, hθ_target_ge]⟩
  have hwpt_in_Binm : w_pt ∈ cm1LogBand r₂ (r_out m) α_mid (min (θ_hi m) ((N_tot : ℝ) * Real.pi + 1 / 4)) :=
    ⟨by rw [hwpt_re]; exact Real.log_lt_log hr₂ (by linarith only [h4r₂, hs_cur_b.1, hs]),
      by rw [hwpt_re]; exact Real.log_lt_log (by positivity) (by linarith only [hs_cur_b.2, hr_out_ge m hm_le, hs]),
      by rw [hwpt_im]; linarith only [hθ_start_ge, Real.pi_gt_three],
      by rw [hwpt_im]; exact hθ_start_lt_m⟩
  have hwpt_eq : Φ_log w_pt = Φ_m w_pt := by
    have h1 := hagree_log_i ⟨0, Nat.zero_lt_succ p⟩ w_pt hwpt_in_Bch (by simp [hwpt_im])
    have hball_pt : Complex.exp w_pt ∈ closedBall (spacerRecoveryCenter s_cur θ_start) (s_cur / 64) := by
      rw [mem_closedBall, dist_eq_norm, hwpt_exp, spacerRecoveryCenter, ← sub_mul]
      have : (((2 * s_cur + s_cur / 128 : ℝ) : ℂ) - ((2 * s_cur : ℝ) : ℂ)) = ((s_cur / 128 : ℝ) : ℂ) := by
        push_cast; ring
      rw [this, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]; linarith only [hs_cur_pos]
    have hmem_pt : Complex.exp w_pt ∈ spacerRecoveryWedge s_cur θ_start ∩
        closedBall (spacerRecoveryCenter s_cur θ_start) (s_cur / 64) :=
      ⟨cm1_spacerRecoveryWedge_anchor_ball_subset hs_cur_pos (by simp : |θ_start - θ_start| ≤ 1 / 32) hball_pt, hball_pt⟩
    have hlog_pt : cm1SectorLog θ_start (Complex.exp w_pt) = w_pt :=
      (cm1_exp_mem_interior_wedge hs_cur_pos
        (by rw [hwpt_re, Real.exp_log (by positivity)]; linarith only [hs_cur_pos])
        (by rw [hwpt_re, Real.exp_log (by positivity)]; linarith only [hs_cur_pos]) (by simp [hwpt_im])).2
    rw [h1, heq0_ch hmem_pt]; change Φ_m (cm1SectorLog θ_start (Complex.exp w_pt)) = Φ_m w_pt; rw [hlog_pt]
  have hproj_12 : ∀ w ∈ U₁ ∪ U₂,
      spatialGraphProjection 0 1 (regularLocusCartesian ctx.Q (Φ_12 w)) = Complex.exp w := fun w hw => by
    rw [hgr_12 w hw]; apply Complex.ext <;> simp [spatialGraphProjection, logarithmicGraph]
  have hproj_log : ∀ w ∈ B_ch,
      spatialGraphProjection 0 1 (regularLocusCartesian ctx.Q (Φ_log w)) = Complex.exp w := fun w hw => by
    rw [(hlog_all w hw).1]; apply Complex.ext <;> simp [spatialGraphProjection, logarithmicGraph]
  have hBin_ch_eq : EqOn Φ_12 Φ_log
      (cm1LogBand (2 * s_cur) (3 * s_cur) (θ_start - 1 / 16) (min (θ_hi m) ((N_tot : ℝ) * Real.pi + 1 / 4))) := by
    set D := cm1LogBand (2 * s_cur) (3 * s_cur) (θ_start - 1 / 16) (min (θ_hi m) ((N_tot : ℝ) * Real.pi + 1 / 4))
    have hD_Bin : D ⊆ cm1LogBand r₂ (r_out m) α_mid (min (θ_hi m) ((N_tot : ℝ) * Real.pi + 1 / 4)) := fun w hw =>
      ⟨lt_trans (Real.log_lt_log hr₂ (by linarith only [h4r₂, hs_cur_b.1, hs])) hw.1,
        hw.2.1.trans (Real.log_lt_log (by positivity) h3scur_lt_routm),
        lt_trans (by linarith only [hθ_start_ge, Real.pi_gt_three]) hw.2.2.1, hw.2.2.2⟩
    have hD_Bch : D ⊆ B_ch := fun w hw => ⟨hw.1, hw.2.1, hw.2.2.1,
      lt_of_lt_of_le hw.2.2.2 ((min_le_left _ _).trans (by linarith only [hθ_m_start, hch_hi_gt, hθ_target_ge]))⟩
    exact cm1_spacer_logBand_lift_eqOn ctx (hcont_12.mono (hD_Bin.trans (subset_union_right.trans subset_union_left)))
      (hcont_log.mono hD_Bch) (fun w hw => hproj_12 w (Or.inl (Or.inr (hD_Bin hw))))
      (fun w hw => hproj_log w (hD_Bch hw))
      (fun w hw => by rw [hΦ12_1 (Or.inr (hD_Bin hw))]; exact (hprops_m w (Or.inr (hD_Bin hw))).2.2.2.2.2)
      ⟨hwpt_in_Bch.1, hwpt_in_Bch.2.1, hwpt_in_Bch.2.2.1, hwpt_in_Binm.2.2.2⟩
      (by rw [hΦ12_1 (Or.inr hwpt_in_Binm), hwpt_eq])
  have hBout_ch_eq : EqOn Φ_12 Φ_log (cm1LogBand (r_in m) (3 * s_cur) (θ_start - 1 / 16) (θ_hi m)) := by
    set D := cm1LogBand (r_in m) (3 * s_cur) (θ_start - 1 / 16) (θ_hi m)
    have hD_Bout : D ⊆ cm1LogBand (r_in m) (r_out m) α_mid (θ_hi m) := fun w hw =>
      ⟨hw.1, hw.2.1.trans (Real.log_lt_log (by positivity) h3scur_lt_routm),
        lt_trans (by linarith only [hθ_start_ge, Real.pi_gt_three]) hw.2.2.1, hw.2.2.2⟩
    have hD_Bch : D ⊆ B_ch := fun w hw =>
      ⟨lt_of_le_of_lt (Real.log_le_log (by positivity) (by linarith only [(hr_in_bounds m hm_le).1, hs_cur_b.2])) hw.1,
        hw.2.1, hw.2.2.1, lt_of_lt_of_le hw.2.2.2 (by linarith only [hθ_m_start, hch_hi_gt, hθ_target_ge])⟩
    set w_pt2 : ℂ := (Real.log ((r_in m + 3 * s_cur) / 2) : ℂ) + (θ_start : ℂ) * I
    have hmid_lo : r_in m < (r_in m + 3 * s_cur) / 2 := by linarith only [(hr_in_bounds m hm_le).2, hs_cur_b.1, hs]
    have hmid_hi : (r_in m + 3 * s_cur) / 2 < 3 * s_cur := by linarith only [(hr_in_bounds m hm_le).2, hs_cur_b.1, hs]
    have hwpt2_D : w_pt2 ∈ D :=
      ⟨by simp only [w_pt2, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_zero, add_zero]; exact Real.log_lt_log hrin_pos hmid_lo,
        by simp only [w_pt2, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_zero, add_zero]; exact Real.log_lt_log (hrin_pos.trans hmid_lo) hmid_hi,
        by simp [w_pt2],
        by simp only [w_pt2, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
            add_zero, zero_add]; linarith only [hθ_m_start]⟩
    exact cm1_spacer_logBand_lift_eqOn ctx (hcont_12.mono (hD_Bout.trans (subset_union_left.trans subset_union_left)))
      (hcont_log.mono hD_Bch) (fun w hw => hproj_12 w (Or.inl (Or.inl (hD_Bout hw))))
      (fun w hw => hproj_log w (hD_Bch hw))
      (fun w hw => by rw [hΦ12_1 (Or.inl (hD_Bout hw))]; exact (hprops_m w (Or.inl (hD_Bout hw))).2.2.2.2.2)
      hwpt2_D (hBin_ch_eq ⟨(hD_Bch hwpt2_D).1, hwpt2_D.2.1, hwpt2_D.2.2.1,
        by simp only [w_pt2, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
            add_zero, zero_add]; exact hθ_start_lt_m⟩)
  have hU2_ch_eq : EqOn Φ_12 Φ_log
      (cm1LogBand (2 * s_cur) R_cur (θ_start - 1 / 16) (min (θ_hi (m + 1)) ((N_tot : ℝ) * Real.pi + 1 / 4))) := by
    set D := cm1LogBand (2 * s_cur) R_cur (θ_start - 1 / 16) (min (θ_hi (m + 1)) ((N_tot : ℝ) * Real.pi + 1 / 4))
    have hD_U2 : D ⊆ U₂ := fun w hw =>
      ⟨lt_trans (Real.log_lt_log hr₂ (by linarith only [h4r₂, hs_cur_b.1, hs])) hw.1, hw.2.1,
        lt_trans (by linarith only [hθ_start_ge, Real.pi_gt_three]) hw.2.2.1, hw.2.2.2⟩
    have hD_Bch : D ⊆ B_ch := fun w hw =>
      ⟨hw.1, hw.2.1.trans (Real.log_lt_log (by linarith only [h2sR, hs]) (by linarith only [hR_lt, hs_cur_b.1, hs])),
        hw.2.2.1, lt_of_lt_of_le hw.2.2.2 ((min_le_left _ _).trans (by linarith only [hch_hi_gt]))⟩
    exact cm1_spacer_logBand_lift_eqOn ctx (hcont_12.mono (hD_U2.trans subset_union_right))
      (hcont_log.mono hD_Bch) (fun w hw => hproj_12 w (Or.inr (hD_U2 hw)))
      (fun w hw => hproj_log w (hD_Bch hw))
      (fun w hw => by rw [hΦ12_2 (hD_U2 hw)]; exact hloc_g w (hU₂_sub_g (hD_U2 hw)))
      ⟨hwpt_in_Bch.1,
        by rw [hwpt_re]; exact Real.log_lt_log (by positivity) (by linarith only [hs_cur_b.2, h2sR, hs]),
        hwpt_in_Bch.2.2.1,
        lt_of_lt_of_le hwpt_in_Binm.2.2.2 (min_le_min (by
          dsimp only [θ_hi]; exact min_le_min (by push_cast; linarith only [Real.pi_pos]) le_rfl) le_rfl)⟩
      (by rw [hΦ12_1 (Or.inr hwpt_in_Binm), hwpt_eq])
  obtain ⟨Φ_new, u_new, hΦnew_12, hΦnew_ch, hunew_12, hunew_ch, hcont_new, hgr_new,
    hsm_new, hmin_new⟩ := cm1_spacer_paste_open_lifts ctx (hU₁_open.union hU₂_open)
    (cm1LogBand_isOpen _ _ _ _) hcont_12 hcont_log hgr_12 (fun w hw => (hlog_all w hw).1)
    hsm_12 (fun w hw => (hlog_all w hw).2.1) hmin_12 (fun w hw => (hlog_all w hw).2.2.1) (by
      rintro w ⟨(hw1a | hw1b) | hw2, hwc⟩
      · exact hBout_ch_eq ⟨hw1a.1, hwc.2.1, hwc.2.2.1, hw1a.2.2.2⟩
      · exact hBin_ch_eq ⟨hwc.1, hwc.2.1, hwc.2.2.1, hw1b.2.2.2⟩
      · exact hU2_ch_eq ⟨hwc.1, hw2.2.1, hwc.2.2.1, hw2.2.2.2⟩)
  exact ⟨Φ_ch, Φ_log, Φ_new, u_log, u_new, hprops_ch, hagree_log_i,
    fun w hw => ⟨(hlog_all w hw).2.1, (hlog_all w hw).2.2.1, (hlog_all w hw).2.2.2.1,
      (hlog_all w hw).2.2.2.2.1, (hlog_all w hw).2.2.2.2.2⟩,
    hcont_new, fun w hw => ⟨hgr_new w hw, hsm_new w hw, hmin_new w hw⟩,
    fun w hw => ⟨by rw [hΦnew_12 (Or.inl hw), hΦ12_1 hw], by rw [hunew_12 (Or.inl hw), hu12_1 hw]⟩,
    fun w hw => ⟨by rw [hΦnew_12 (Or.inr hw), hΦ12_2 hw], by rw [hunew_12 (Or.inr hw), hu12_2 hw]⟩,
    fun w hw => ⟨hΦnew_ch hw, hunew_ch hw⟩⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1II38_half_step_paste
