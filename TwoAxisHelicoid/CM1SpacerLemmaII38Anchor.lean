import TwoAxisHelicoid.CM1SpacerLemmaII38Tools

/-!
# Node H7 (Part 2B-0a): Sector-Log Continuity & Next-Anchor Transfer

Lightweight module (~20s build) exporting:
1. `cm1II38_sectorLog_continuousAt`: continuity of `cm1SectorLog θ₀` on the right half-plane
   `{z | 0 < (z * exp (-θ₀ i)).re}`.
2. `cm1II38_step_next_anchor`: transfers the wedge gap bound and trapped spacer presence from
   `Φ_ch i_next` onto the next anchor ball
   `closedBall (spacerRecoveryCenter s_next θ_next) (s_next / 64)`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Function Filter MeasureTheory Metric Topology Manifold Bundle InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
  DifferentialGeometry.Topology
open scoped ContDiff Topology Manifold TwoAxisHelicoid.PlateauOperators RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-- Continuity of `cm1SectorLog θ₀` wherever `(z * exp (-θ₀ i)).re > 0`. -/
theorem cm1II38_sectorLog_continuousAt {θ₀ : ℝ} {z : ℂ}
    (hre : 0 < (z * Complex.exp (-((θ₀ : ℂ) * I))).re) :
    ContinuousAt (cm1SectorLog θ₀) z := by
  let e : ℂ := Complex.exp (-((θ₀ : ℂ) * I))
  have hslit : z * e ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hre)
  have hlog : ContDiffAt ℝ ∞ Complex.log (z * e) :=
    ((analyticAt_id (𝕜 := ℂ) (z := z * e)).clog hslit).contDiffAt.restrict_scalars ℝ
  exact ((hlog.comp z (contDiffAt_id.mul contDiffAt_const)).add contDiffAt_const).continuousAt

/-- Transfers the wedge gap bound and trapped spacer presence from `Φ_ch i_next` on
`spacerRecoveryWedge s_cur θ_c` to `(Φ_new, u_new)` on the next anchor ball
`closedBall (spacerRecoveryCenter s_next θ_next) (s_next / 64)`. -/
theorem cm1II38_step_next_anchor
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M)
    {N_tot p : ℕ} (hN_tot : 1 ≤ N_tot)
    {r₂ R_cur s s_cur s_next r_out_m α_mid θ_start θ_hi_m θ_target θ_next w_start w_next : ℝ}
    (hr₂ : 0 < r₂) (h4r₂ : 4 * r₂ < s)
    (h2sR : (21 / 10 : ℝ) * s < R_cur) (hR_lt : R_cur < r_out_m)
    (hs_cur_lo : (39 / 40 : ℝ) * s ≤ s_cur) (hs_cur_hi : s_cur ≤ s)
    (hs_next_lo : (39 / 40 : ℝ) * s ≤ s_next) (hs_next_hi : s_next ≤ s_cur)
    (hs_next_ratio : (195 / 200 : ℝ) * s_cur ≤ s_next)
    (hθ_start_ge : α_mid + 3 * Real.pi - 1 / 2 ≤ θ_start)
    (hθ_next_eq : θ_next = θ_start + Real.pi)
    (hθ_target_eq : θ_target = θ_next + 1 / 2)
    (hθ_target_lt : θ_target < (N_tot : ℝ) * Real.pi + 11 / 32)
    (hθ_m_ge : θ_next - Real.pi + 1 / 2 ≤ θ_hi_m)
    (hp_floor : ⌊(θ_target + 1 / 32 - θ_start) * 16⌋₊ = p)
    (hw_start_0 : 0 ≤ w_start)
    (hw_pow : (cm1II38Ceil N_tot) ^ (p + 1) * w_start ≤ w_next)
    {u_lo : ℂ → ℝ} {Φ_ch : Fin (p + 1) → ℂ → barrierRegularLocus ctx.Q}
    {Φ_new : ℂ → barrierRegularLocus ctx.Q} {u_new : ℂ → ℝ}
    {U₂ B_ch B_in_m : Set ℂ}
    (hU₂_def : U₂ = cm1LogBand r₂ R_cur α_mid (min θ_target ((N_tot : ℝ) * Real.pi + 1 / 4)))
    (hBch_def : B_ch = cm1LogBand (2 * s_cur) (3 * s_cur)
      (θ_start - 1 / 16) (θ_start + (p : ℝ) * (1 / 16) + 1 / 16))
    (hBinm_def : B_in_m = cm1LogBand r₂ r_out_m α_mid (min θ_hi_m ((N_tot : ℝ) * Real.pi + 1 / 4)))
    (hprops_ch : let R := s_cur / (16 * (cm1II38KSteps N_tot : ℝ))
      let C_ceil := cm1II38Ceil N_tot
      let θ : ℕ → ℝ := fun i => θ_start + (i : ℝ) * (1 / 16)
      ∀ i : Fin (p + 1),
        ContinuousOn (Φ_ch i) (spacerRecoveryWedge s_cur (θ i)) ∧
        (∀ u ∈ spacerRecoveryWedge s_cur (θ i),
          spatialGraphProjection 0 1 (regularLocusCartesian ctx.Q (Φ_ch i u)) = u ∧
          u_lo (cm1SectorLog (θ i) u) < regularLocusCartesian ctx.Q (Φ_ch i u) 2 ∧
          regularLocusCartesian ctx.Q (Φ_ch i u) 2 - u_lo (cm1SectorLog (θ i) u) ≤
            C_ceil ^ (i.1 + 1) * w_start ∧
          ChartTilt (regularLocusCartesian ctx.Q) verticalUnit spacerKappa (Φ_ch i u) ∧
          IsCompact {y : barrierRegularLocus ctx.Q |
            riemannianEDistOf (barrierRegularMetric ctx.hQ) (Φ_ch i u) y ≤ ENNReal.ofReal (2 * R)}) ∧
        (∀ x, closedBall x (spacerR1 R) ⊆ spacerRecoveryWedge s_cur (θ i) →
          TrappedPresence ctx.Y (spacerRecoveryWedge s_cur (θ i))
            (fun u => u_lo (cm1SectorLog (θ i) u))
            (fun z => regularLocusCartesian ctx.Q (Φ_ch i z) 2) x (spacerR1 R)))
    (hcont_new : ContinuousOn Φ_new U₂)
    (hgr_new : ∀ w ∈ U₂, regularLocusCartesian ctx.Q (Φ_new w) = logarithmicGraph u_new w)
    (hagree_ch : ∀ i : Fin (p + 1), ∀ w ∈ B_ch,
      |w.im - (θ_start + (i.1 : ℝ) * (1 / 16))| < 1 / 16 → Φ_new w = Φ_ch i (Complex.exp w))
    (hlo_eq_new : ∀ w ∈ B_in_m, u_lo (w + logarithmicGraphStep) = u_new w) :
    (∀ u ∈ spacerRecoveryWedge s_next θ_next ∩
        closedBall (spacerRecoveryCenter s_next θ_next) (s_next / 64),
      0 < u_new (cm1SectorLog θ_next u) - u_new (cm1SectorLog θ_next u - logarithmicGraphStep) ∧
      u_new (cm1SectorLog θ_next u) - u_new (cm1SectorLog θ_next u - logarithmicGraphStep) ≤ w_next) ∧
    ∃ y : M, ctx.Y y ∈ trappedRegion
      (spacerRecoveryWedge s_next θ_next ∩
        closedBall (spacerRecoveryCenter s_next θ_next) (s_next / 64))
      (fun z => u_new (cm1SectorLog θ_next z - logarithmicGraphStep))
      (fun z => regularLocusCartesian ctx.Q (Φ_new (cm1SectorLog θ_next z)) 2) := by
  set K := cm1II38KSteps N_tot
  have hK1 : 1 ≤ K := cm1II38KSteps_pos hN_tot
  have hK2 : 2 ≤ K := by dsimp only [K, cm1II38KSteps]; omega
  have hKR : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK2
  have hs : 0 < s := by linarith only [hr₂, h4r₂]
  have hs_cur_pos : 0 < s_cur := by linarith only [hs, hs_cur_lo]
  have hs_next_pos : 0 < s_next := by linarith only [hs, hs_next_lo]
  set R_step := s_cur / (16 * (K : ℝ))
  have hR_bounds := cm1_spacer_R_bounds hs_cur_pos hK1
  have hC_ge1 : 1 ≤ cm1II38Ceil N_tot := cm1II38Ceil_ge_one N_tot
  set i_nat : ℕ := ⌊(θ_next - θ_start) * 16 + 1 / 2⌋₊
  have hi_le_p : i_nat ≤ p := by
    rw [← hp_floor]
    exact Nat.floor_mono (by linarith only [hθ_target_eq])
  let i_next : Fin (p + 1) := ⟨i_nat, Nat.lt_succ_of_le hi_le_p⟩
  set θ_c := θ_start + (i_next.1 : ℝ) * (1 / 16)
  have hθ_dist : |θ_next - θ_c| ≤ 1 / 32 := by
    have hpos : 0 ≤ (θ_next - θ_start) * 16 + 1 / 2 := by rw [hθ_next_eq]; linarith only [Real.pi_pos]
    have hfl1 : (i_nat : ℝ) ≤ (θ_next - θ_start) * 16 + 1 / 2 := Nat.floor_le hpos
    have hfl2 : (θ_next - θ_start) * 16 + 1 / 2 < (i_nat : ℝ) + 1 := Nat.lt_floor_add_one _
    dsimp only [θ_c, i_next]; rw [abs_le]; constructor <;> linarith only [hfl1, hfl2]
  have hθc_lt_N : θ_c < (N_tot : ℝ) * Real.pi - 1 / 8 := by
    linarith only [(abs_le.mp hθ_dist).1, hθ_target_eq, hθ_target_lt]
  have hball_in_w : closedBall (spacerRecoveryCenter s_next θ_next) (s_cur / 64) ⊆
      spacerRecoveryWedge s_cur θ_c :=
    cm1II38_next_center_ball_subset_wedge hs hs_cur_lo hs_next_ratio hs_next_hi hθ_dist
  set S_ov := spacerRecoveryWedge s_cur θ_c ∩ ball (0 : ℂ) R_cur
  have hSov_maps : ∀ z ∈ S_ov,
      0 < (z * Complex.exp (-((θ_c : ℂ) * I))).re ∧
      |Complex.arg (z * Complex.exp (-((θ_c : ℂ) * I)))| < 1 / 4 ∧
      cm1SectorLog θ_c z ∈ U₂ ∧
      cm1SectorLog θ_c z - logarithmicGraphStep ∈ B_in_m ∧
      Complex.exp (cm1SectorLog θ_c z) = z := by
    intro z hz
    have hsec := cm1_wedge_thickening_subset_polarSector hs_cur_pos hR_bounds.1 hR_bounds.2
      (self_subset_thickening (spacerRS_pos hR_bounds.1) _ hz.1)
    have hznorm_lt : ‖z‖ < R_cur := by simpa [mem_ball_zero_iff] using hz.2
    have hznorm_pos : 0 < ‖z‖ := lt_trans (by positivity) hsec.1
    have hre_log : (cm1SectorLog θ_c z).re = Real.log ‖z‖ := by
      unfold cm1SectorLog; rw [add_re, Complex.log_re, spacer_norm_rot]; simp
    have him_log : (cm1SectorLog θ_c z).im = θ_c + Complex.arg (z * Complex.exp (-((θ_c : ℂ) * I))) := by
      unfold cm1SectorLog; rw [add_im, Complex.log_im]; simp [add_comm]
    have hne : z * Complex.exp (-((θ_c : ℂ) * I)) ≠ 0 := fun h0 => by
      have := hsec.2.2.1; rw [h0, zero_re] at this; exact lt_irrefl 0 this
    have hexp : Complex.exp (cm1SectorLog θ_c z) = z := by
      unfold cm1SectorLog
      rw [Complex.exp_add, Complex.exp_log hne, mul_assoc, ← Complex.exp_add, neg_add_cancel,
        Complex.exp_zero, mul_one]
    have hr1 : Real.log r₂ < (cm1SectorLog θ_c z).re := by
      rw [hre_log]; exact Real.log_lt_log hr₂ (by linarith only [h4r₂, hs_cur_lo, hsec.1, hs])
    have hr2 : (cm1SectorLog θ_c z).re < Real.log R_cur := by
      rw [hre_log]; exact Real.log_lt_log hznorm_pos hznorm_lt
    have hr2_m : (cm1SectorLog θ_c z).re < Real.log r_out_m :=
      hr2.trans (Real.log_lt_log (by linarith only [h2sR, hs]) hR_lt)
    have him_hi_U2 : (cm1SectorLog θ_c z).im < min θ_target ((N_tot : ℝ) * Real.pi + 1 / 4) := by
      rw [him_log]
      exact lt_min (by linarith only [(abs_le.mp hθ_dist).1, (abs_lt.mp hsec.2.2.2).2, hθ_target_eq])
        (by linarith only [hθc_lt_N, (abs_lt.mp hsec.2.2.2).2])
    have him_lo_sub : α_mid < (cm1SectorLog θ_c z).im - 2 * Real.pi := by
      rw [him_log]
      linarith only [(abs_le.mp hθ_dist).2, (abs_lt.mp hsec.2.2.2).1, hθ_next_eq, hθ_start_ge, Real.pi_gt_three]
    have him_hi_sub : (cm1SectorLog θ_c z).im - 2 * Real.pi < min θ_hi_m ((N_tot : ℝ) * Real.pi + 1 / 4) := by
      rw [him_log]
      exact lt_min (by linarith only [(abs_le.mp hθ_dist).1, (abs_lt.mp hsec.2.2.2).2, hθ_m_ge, Real.pi_gt_three])
        (by linarith only [hθc_lt_N, (abs_lt.mp hsec.2.2.2).2, Real.pi_gt_three])
    have hre_s : (cm1SectorLog θ_c z - logarithmicGraphStep).re = (cm1SectorLog θ_c z).re := by
      simp [logarithmicGraphStep]
    have him_s : (cm1SectorLog θ_c z - logarithmicGraphStep).im = (cm1SectorLog θ_c z).im - 2 * Real.pi := by
      simp [logarithmicGraphStep]
    rw [hU₂_def, hBinm_def]
    exact ⟨hsec.2.2.1, hsec.2.2.2,
      ⟨hr1, hr2, by linarith only [him_lo_sub, Real.pi_pos], him_hi_U2⟩,
      ⟨by rw [hre_s]; exact hr1, by rw [hre_s]; exact hr2_m,
        by rw [him_s]; exact him_lo_sub, by rw [him_s]; exact him_hi_sub⟩, hexp⟩
  have hSov_eq : EqOn (Φ_ch i_next) (fun z => Φ_new (cm1SectorLog θ_c z)) S_ov := by
    set z_ov : ℂ := ((2 * s_cur + s_cur / 128 : ℝ) : ℂ) * Complex.exp (((θ_c : ℝ) : ℂ) * I)
    set w_ov : ℂ := (Real.log (2 * s_cur + s_cur / 128) : ℂ) + (θ_c : ℂ) * I
    have hwov_exp : Complex.exp w_ov = z_ov := by
      dsimp only [w_ov, z_ov]; rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (by positivity)]
    have hzov_norm : ‖z_ov‖ = 2 * s_cur + s_cur / 128 := by
      dsimp only [z_ov]
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    have hwov_re : w_ov.re = Real.log (2 * s_cur + s_cur / 128) := by simp [w_ov]
    have hwov_im : w_ov.im = θ_c := by simp [w_ov]
    have hwov_in : w_ov ∈ B_ch := by
      rw [hBch_def]
      refine ⟨by rw [hwov_re]; exact Real.log_lt_log (by positivity) (by linarith only [hs_cur_pos]),
        by rw [hwov_re]; exact Real.log_lt_log (by positivity) (by linarith only [hs_cur_pos]),
        by rw [hwov_im]; dsimp only [θ_c]; have : (0 : ℝ) ≤ (i_next.1 : ℝ) := Nat.cast_nonneg _; linarith only [this],
        by rw [hwov_im]; dsimp only [θ_c]; have : (i_next.1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hi_le_p
           linarith only [this]⟩
    have hwov_int := cm1_exp_mem_interior_wedge hs_cur_pos
      (by rw [hwov_re, Real.exp_log (by positivity)]; linarith only [hs_cur_pos])
      (by rw [hwov_re, Real.exp_log (by positivity)]; linarith only [hs_cur_pos])
      (by rw [hwov_im, sub_self, abs_zero]; norm_num)
    rw [hwov_exp] at hwov_int
    have hzov_mem : z_ov ∈ S_ov :=
      ⟨interior_subset hwov_int.1, by rw [mem_ball_zero_iff, hzov_norm]; linarith only [hs_cur_hi, h2sR, hs]⟩
    have hzov_eq : Φ_ch i_next z_ov = Φ_new (cm1SectorLog θ_c z_ov) := by
      rw [hwov_int.2, hagree_ch i_next w_ov hwov_in (by rw [hwov_im, sub_self, abs_zero]; norm_num), hwov_exp]
    exact @lift_eqOn_of_isPreconnected (barrierRegularLocus ctx.Q) ℂ _ _ _
      (fun y => spatialGraphProjection 0 1 (regularLocusCartesian ctx.Q y))
      S_ov ((spacerRecoveryWedge_convex s_cur θ_c).inter (convex_ball (0 : ℂ) R_cur)).isPreconnected
      (Φ_ch i_next) (fun z => Φ_new (cm1SectorLog θ_c z))
      ((hprops_ch i_next).1.mono inter_subset_left)
      (hcont_new.comp
        (fun z hz => (cm1II38_sectorLog_continuousAt (hSov_maps z hz).1).continuousWithinAt)
        (fun z hz => (hSov_maps z hz).2.2.1))
      (fun z hz => by
        rw [((hprops_ch i_next).2.1 z hz.1).1, hgr_new _ (hSov_maps z hz).2.2.1]
        symm
        have : spatialGraphProjection 0 1 (logarithmicGraph u_new (cm1SectorLog θ_c z)) =
            Complex.exp (cm1SectorLog θ_c z) := by
          apply Complex.ext <;> simp [spatialGraphProjection, logarithmicGraph]
        rw [this, (hSov_maps z hz).2.2.2.2])
      (fun z hz => cm1_spacer_locallyInjective_of_tilt ctx ((hprops_ch i_next).2.1 z hz.1).2.2.2.1)
      z_ov hzov_mem hzov_eq
  have hball_Sov : ∀ u ∈ spacerRecoveryWedge s_next θ_next ∩
      closedBall (spacerRecoveryCenter s_next θ_next) (s_next / 64),
      u ∈ S_ov ∧ cm1SectorLog θ_next u = cm1SectorLog θ_c u := by
    intro u hu
    have hu_w : u ∈ spacerRecoveryWedge s_cur θ_c :=
      hball_in_w (closedBall_subset_closedBall (by linarith only [hs_next_hi]) hu.2)
    have hu_norm : ‖u‖ < R_cur := by
      have hdist : ‖u - spacerRecoveryCenter s_next θ_next‖ ≤ s_next / 64 := by
        have := mem_closedBall.mp hu.2; rwa [dist_eq_norm] at this
      have hkn : ‖spacerRecoveryCenter s_next θ_next‖ = 2 * s_next := by
        unfold spacerRecoveryCenter
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by linarith only [hs_next_pos])]
      have htri := norm_add_le (u - spacerRecoveryCenter s_next θ_next) (spacerRecoveryCenter s_next θ_next)
      simp only [sub_add_cancel] at htri
      linarith only [htri, hdist, hkn, hs_next_hi, hs_cur_hi, h2sR, hs]
    have hu_Sov : u ∈ S_ov := ⟨hu_w, by simpa [mem_ball_zero_iff] using hu_norm⟩
    have hsec_n := cm1_wedge_thickening_subset_polarSector hs_next_pos
      (cm1_spacer_R_bounds hs_next_pos hK1).1 (cm1_spacer_R_bounds hs_next_pos hK1).2
      (self_subset_thickening (spacerRS_pos (cm1_spacer_R_bounds hs_next_pos hK1).1) _ hu.1)
    exact ⟨hu_Sov, cm1II38_sectorLog_eq_of_close (hθ_dist.trans (by norm_num))
      hsec_n.2.2.1 (hSov_maps u hu_Sov).1 hsec_n.2.2.2 (hSov_maps u hu_Sov).2.1⟩
  refine ⟨fun u hu => ?_, ?_⟩
  · obtain ⟨hu_Sov, hlog_eq⟩ := hball_Sov u hu
    have hp_u := (hprops_ch i_next).2.1 u hu_Sov.1
    have hhi_eq : regularLocusCartesian ctx.Q (Φ_ch i_next u) 2 = u_new (cm1SectorLog θ_next u) := by
      have heq_u : Φ_ch i_next u = Φ_new (cm1SectorLog θ_c u) := hSov_eq hu_Sov
      rw [heq_u, ← hlog_eq, hgr_new _ (by rw [hlog_eq]; exact (hSov_maps u hu_Sov).2.2.1)]; rfl
    have hlo_eq : u_lo (cm1SectorLog θ_c u) = u_new (cm1SectorLog θ_next u - logarithmicGraphStep) := by
      rw [hlog_eq]; simpa only [sub_add_cancel] using hlo_eq_new _ (hSov_maps u hu_Sov).2.2.2.1
    rw [hhi_eq, hlo_eq] at hp_u
    have hpow_i : (cm1II38Ceil N_tot) ^ (i_next.1 + 1) * w_start ≤ w_next :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC_ge1 (Nat.succ_le_succ hi_le_p)) hw_start_0).trans hw_pow
    exact ⟨by linarith only [hp_u.2.1], hp_u.2.2.1.trans hpow_i⟩
  · have hR1_le_next : spacerR1 R_step ≤ s_next / 64 := by
      have hR_le_next : R_step ≤ s_next / 16 := by
        dsimp only [R_step]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith only [hs_next_ratio, hs_cur_pos, hKR]
      exact cm1_spacerR1_le_s_div_64 hs_next_pos hR_le_next
    have hR1_sub : closedBall (spacerRecoveryCenter s_next θ_next) (spacerR1 R_step) ⊆
        spacerRecoveryWedge s_cur θ_c :=
      (closedBall_subset_closedBall (hR1_le_next.trans (by linarith only [hs_next_hi]))).trans hball_in_w
    obtain ⟨y, ⟨_, hlow_y, hhigh_y⟩, hclose_y⟩ :=
      (hprops_ch i_next).2.2 (spacerRecoveryCenter s_next θ_next) hR1_sub
    have hproj_dist : ‖spatialGraphProjection 0 1 (ctx.Y y) - spacerRecoveryCenter s_next θ_next‖ <
        spacerR1 R_step := by
      have hb := horizontal_complex_projection_norm_le
        (ctx.Y y - wallMidpoint (fun u => u_lo (cm1SectorLog θ_c u))
          (fun z => regularLocusCartesian ctx.Q (Φ_ch i_next z) 2)
          (spacerRecoveryCenter s_next θ_next))
      rw [spatialGraphProjection_sub_wallMidpoint] at hb; linarith only [hb, hclose_y]
    have hy_ball : spatialGraphProjection 0 1 (ctx.Y y) ∈
        closedBall (spacerRecoveryCenter s_next θ_next) (s_next / 64) := by
      rw [mem_closedBall, dist_eq_norm]; exact hproj_dist.le.trans hR1_le_next
    have hy_w : spatialGraphProjection 0 1 (ctx.Y y) ∈ spacerRecoveryWedge s_next θ_next :=
      cm1_spacerRecoveryWedge_anchor_ball_subset hs_next_pos (by simp : |θ_next - θ_next| ≤ 1 / 32) hy_ball
    obtain ⟨hy_Sov, hlog_y⟩ := hball_Sov _ ⟨hy_w, hy_ball⟩
    have hlo_y : u_lo (cm1SectorLog θ_c (spatialGraphProjection 0 1 (ctx.Y y))) =
        u_new (cm1SectorLog θ_next (spatialGraphProjection 0 1 (ctx.Y y)) - logarithmicGraphStep) := by
      rw [hlog_y]; simpa only [sub_add_cancel] using hlo_eq_new _ (hSov_maps _ hy_Sov).2.2.2.1
    have heq_y : Φ_ch i_next (spatialGraphProjection 0 1 (ctx.Y y)) =
        Φ_new (cm1SectorLog θ_c (spatialGraphProjection 0 1 (ctx.Y y))) := hSov_eq hy_Sov
    refine ⟨y, ⟨hy_w, hy_ball⟩, ?_, ?_⟩
    · dsimp only; rwa [← hlo_y]
    · dsimp only; rw [hlog_y, ← heq_y]; exact hhigh_y

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1II38_sectorLog_continuousAt
#print axioms TwoAxisHelicoid.cm1II38_step_next_anchor
