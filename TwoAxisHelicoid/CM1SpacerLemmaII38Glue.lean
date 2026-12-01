import TwoAxisHelicoid.CM1SpacerIsometry
import TwoAxisHelicoid.CM1SpacerLemmaII38Wedges
import TwoAxisHelicoid.CM1GraphCurvature
import TwoAxisHelicoid.ImmersedParameterCurvatureScale
import TwoAxisHelicoid.SpacerThmII021

/-!
# Node H7 (Part 2A): Log-Band Gluing, Polar-Ball Heinz Sharpening, Curvature & `rotX0` Symmetry

Bridges `CM1SpacerLemmaII38Wedges` to `CM1SpacerLemmaII38`:
1. `cm1_spacer_glue_wedge_chain`: glues the output `Φ : Fin (p + 1) → ...` of
   `cm1_spacer_recover_chain_up` into a single smooth minimal log-polar lift `(Φ_log, u_log)` on
   `cm1LogBand (2 * s) (3 * s) (θ_start - 1 / 16) (θ_start + p / 16 + 1 / 16)`.
2. `cm1_spacer_logBand_lift_eqOn` & `cm1_spacer_glue_two_logBands`: unique continuation and
   pasting of overlapping smooth minimal horizontal lifts on `cm1LogBand`.
3. `cm1_spacer_logBand_ball_sector`: Euclidean ball containment `ball (exp w₀) R_b ⊆ cm1PolarSector`
   and log-polar branch mapping into `cm1LogBand`.
4. `cm1_spacer_sharpen_logBand` & `cm1_spacer_logBand_curvature_of_slope`: log-polar wrappers for
   `spacer_aposteriori_slope_sharpening` and `cm1_small_slope_curvature_bound`.
5. `cm1RotX0` & `CM1SpacerDiskContext.rotX0`: orientation-preserving π-rotation `(x₀, x₁, x₂) ↦
   (x₀, -x₁, -x₂)` around the `x₀`-axis (via `cm1_isMorreyDisk_map_isometry`), preserving `Near`,
   `a_slab`, `Rf`, `barrierRegularLocus`, `surfaceCurvatureScale`, AND increasing sheet order while
   flipping `θ ↦ -θ` (`ũ(w) = -u(conj w)`).
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Function Filter MeasureTheory Metric Topology Manifold Bundle InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
  DifferentialGeometry.Topology
open scoped ContDiff Topology Manifold TwoAxisHelicoid.PlateauOperators RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ## 1. Open interior of `spacerRecoveryWedge` and gluing a wedge chain -/

/-- Any point `exp w` with `2 * s < exp w.re < 3 * s` and `|w.im - θ₀| < 1 / 16` lies in the
topological interior of `spacerRecoveryWedge s θ₀`, and `cm1SectorLog θ₀ (exp w) = w`. -/
theorem cm1_exp_mem_interior_wedge {s θ₀ : ℝ} (hs : 0 < s) {w : ℂ}
    (hr1 : 2 * s < Real.exp w.re) (hr2 : Real.exp w.re < 3 * s) (hθ : |w.im - θ₀| < 1 / 16) :
    Complex.exp w ∈ interior (spacerRecoveryWedge s θ₀) ∧ cm1SectorLog θ₀ (Complex.exp w) = w := by
  let U_in : Set ℂ :=
    {z : ℂ | (19 / 10 : ℝ) * s < (z * Complex.exp (-((θ₀ : ℂ) * I))).re ∧
      ‖z‖ < 3 * s ∧
      |(z * Complex.exp (-((θ₀ : ℂ) * I))).im| <
        (1 / 10 : ℝ) * (z * Complex.exp (-((θ₀ : ℂ) * I))).re}
  have hU_open : IsOpen U_in := by
    have hrot : Continuous (fun z : ℂ => z * Complex.exp (-((θ₀ : ℂ) * I))) :=
      continuous_id.mul continuous_const
    exact (isOpen_lt continuous_const (Complex.continuous_re.comp hrot)).inter
      ((isOpen_lt continuous_norm continuous_const).inter
        (isOpen_lt (continuous_abs.comp (Complex.continuous_im.comp hrot))
          (continuous_const.mul (Complex.continuous_re.comp hrot))))
  have hU_sub : U_in ⊆ spacerRecoveryWedge s θ₀ := fun z hz =>
    ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩
  have hrot_eq : Complex.exp w * Complex.exp (-((θ₀ : ℂ) * I)) =
      ((Real.exp w.re : ℝ) : ℂ) * Complex.exp (((w.im - θ₀ : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; apply Complex.ext <;> simp; ring
  have hre : (Complex.exp w * Complex.exp (-((θ₀ : ℂ) * I))).re =
      Real.exp w.re * Real.cos (w.im - θ₀) := by
    rw [hrot_eq, mul_re, ofReal_re, ofReal_im, Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
  have him : (Complex.exp w * Complex.exp (-((θ₀ : ℂ) * I))).im =
      Real.exp w.re * Real.sin (w.im - θ₀) := by
    rw [hrot_eq, mul_im, ofReal_re, ofReal_im, Complex.exp_ofReal_mul_I_im, zero_mul, add_zero]
  have hcos : (19 / 20 : ℝ) ≤ Real.cos (w.im - θ₀) := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := w.im - θ₀)
    have hsq : (w.im - θ₀) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hθ.le 2
    linarith only [h1, hsq]
  have hsin : |Real.sin (w.im - θ₀)| < 1 / 16 :=
    lt_of_le_of_lt Real.abs_sin_le_abs hθ
  have hexp_pos : 0 < Real.exp w.re := Real.exp_pos w.re
  have hmem_U : Complex.exp w ∈ U_in := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hre]; nlinarith only [hr1, hcos, hs]
    · rw [Complex.norm_exp]; exact hr2
    · rw [him, hre, abs_mul, abs_of_pos hexp_pos]
      nlinarith only [hexp_pos, hcos, hsin]
  have hlog : cm1SectorLog θ₀ (Complex.exp w) = w := by
    apply Complex.ext
    · unfold cm1SectorLog
      rw [add_re, Complex.log_re, spacer_norm_rot, Complex.norm_exp, Real.log_exp]
      simp
    · unfold cm1SectorLog
      rw [add_im, Complex.log_im, hrot_eq, Complex.arg_real_mul _ hexp_pos]
      have hpi : w.im - θ₀ ∈ Ioc (-Real.pi) Real.pi := by
        obtain ⟨h1, h2⟩ := abs_lt.mp hθ
        exact ⟨by linarith only [h1, Real.pi_gt_three], by linarith only [h2, Real.pi_gt_three]⟩
      rw [Complex.exp_mul_I, Complex.arg_cos_add_sin_mul_I hpi]
      simp
  exact ⟨mem_interior.mpr ⟨U_in, hU_sub, hU_open, hmem_U⟩, hlog⟩

/-- **Gluing a wedge chain `Φ : Fin (p + 1) → ...` into a single smooth minimal log-polar lift**
on `cm1LogBand (2 * s) (3 * s) (θ_start - 1 / 16) (θ_start + p / 16 + 1 / 16)`. -/
theorem cm1_spacer_glue_wedge_chain
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M)
    {u_lo : ℂ → ℝ} {s θ_start w_start : ℝ} {K_scale p : ℕ}
    (hs : 0 < s) (hK : 1 ≤ K_scale)
    {Φ : Fin (p + 1) → ℂ → barrierRegularLocus ctx.Q}
    (hprops : let R := s / (16 * (K_scale : ℝ))
      let C_ceil := spacerCeilingFactor (2 * (K_scale : ℝ))
      let θ : ℕ → ℝ := fun i => θ_start + (i : ℝ) * (1 / 16)
      ∀ i : Fin (p + 1),
        ContinuousOn (Φ i) (spacerRecoveryWedge s (θ i)) ∧
        (∀ u ∈ spacerRecoveryWedge s (θ i),
          spatialGraphProjection 0 1 (regularLocusCartesian ctx.Q (Φ i u)) = u ∧
          u_lo (cm1SectorLog (θ i) u) < regularLocusCartesian ctx.Q (Φ i u) 2 ∧
          regularLocusCartesian ctx.Q (Φ i u) 2 - u_lo (cm1SectorLog (θ i) u) ≤
            C_ceil ^ (i.1 + 1) * w_start ∧
          ChartTilt (regularLocusCartesian ctx.Q) verticalUnit spacerKappa (Φ i u) ∧
          IsCompact {y : barrierRegularLocus ctx.Q |
            riemannianEDistOf (barrierRegularMetric ctx.hQ) (Φ i u) y ≤ ENNReal.ofReal (2 * R)}))
    (hglue : let θ : ℕ → ℝ := fun i => θ_start + (i : ℝ) * (1 / 16)
      ∀ i : Fin (p + 1), ∀ (hi : i.1 + 1 < p + 1),
        EqOn (Φ i) (Φ ⟨i.1 + 1, hi⟩)
          (spacerRecoveryWedge s (θ i.1) ∩ spacerRecoveryWedge s (θ (i.1 + 1)))) :
    let B := cm1LogBand (2 * s) (3 * s) (θ_start - 1 / 16) (θ_start + (p : ℝ) * (1 / 16) + 1 / 16)
    let C_ceil := spacerCeilingFactor (2 * (K_scale : ℝ))
    let θ : ℕ → ℝ := fun i => θ_start + (i : ℝ) * (1 / 16)
    ∃ (Φ_log : ℂ → barrierRegularLocus ctx.Q) (u_log : ℂ → ℝ),
      ContinuousOn Φ_log B ∧
      (∀ i : Fin (p + 1), ∀ w ∈ B, |w.im - θ i.1| < 1 / 16 → Φ_log w = Φ i (Complex.exp w)) ∧
      (∀ w ∈ B, regularLocusCartesian ctx.Q (Φ_log w) = logarithmicGraph u_log w) ∧
      (∀ w ∈ B, ContDiffAt ℝ ∞ u_log w) ∧
      (∀ w ∈ B, coordinateMeanCurvature (logarithmicGraph u_log) w = 0) ∧
      (∀ w ∈ B, ∀ d : ℂ, |fderiv ℝ u_log w d| ≤ spacerS1 * Real.exp w.re * ‖d‖) ∧
      (∀ w ∈ B, ChartTilt (regularLocusCartesian ctx.Q) verticalUnit spacerKappa (Φ_log w)) ∧
      (∀ w ∈ B, u_lo w < u_log w ∧ u_log w - u_lo w ≤ C_ceil ^ (p + 1) * w_start) := by
  intro B C_ceil θ
  have ⟨hRpos, _⟩ := cm1_spacer_R_bounds hs hK
  have hC_ge1 : 1 ≤ C_ceil := spacerCeilingFactor_ge_one _
  have hwin0 : 0 ≤ w_start := by
    have hk := spacerRecoveryCenter_mem_wedge hs (θ 0)
    have hp0 := (hprops ⟨0, Nat.zero_lt_succ p⟩).2 _ hk
    have hCpos : 0 < C_ceil ^ 1 := pow_pos (spacerCeilingFactor_pos _) 1
    have hdiff : 0 < C_ceil ^ 1 * w_start := by linarith only [hp0.2.1, hp0.2.2.1]
    exact (mul_pos_iff_of_pos_left hCpos).mp hdiff |>.le
  -- Choose canonical wedge index for any `w : ℂ`
  let idx : ℂ → Fin (p + 1) := fun w =>
    ⟨min p ⌊max 0 ((w.im - θ_start) * 16 + 1 / 2)⌋₊, Nat.lt_succ_of_le (min_le_left _ _)⟩
  have hidx_dist : ∀ w ∈ B, |w.im - θ (idx w).1| < 1 / 16 := by
    intro w hw
    set t : ℝ := (w.im - θ_start) * 16 with htdef
    have ht_lo : -1 < t := by linarith only [hw.2.2.1]
    have ht_hi : t < (p : ℝ) + 1 := by linarith only [hw.2.2.2]
    dsimp only [idx, θ]
    by_cases hneg : t + 1 / 2 < 0
    · have hmax : max 0 (t + 1 / 2) = 0 := max_eq_left hneg.le
      have hmin : min p ⌊max 0 (t + 1 / 2)⌋₊ = 0 := by rw [hmax, Nat.floor_zero]; exact Nat.min_zero p
      rw [hmin]; simp only [Nat.cast_zero, zero_mul, add_zero]
      rw [abs_lt]; constructor <;> linarith only [ht_lo, hneg, htdef]
    · push Not at hneg
      have hmax : max 0 (t + 1 / 2) = t + 1 / 2 := max_eq_right hneg
      rw [hmax]
      by_cases hbig : p ≤ ⌊t + 1 / 2⌋₊
      · rw [min_eq_left hbig]
        have hfl_ge : (p : ℝ) ≤ t + 1 / 2 := by
          have hpR : (p : ℝ) ≤ (⌊t + 1 / 2⌋₊ : ℝ) := by exact_mod_cast hbig
          linarith only [hpR, Nat.floor_le hneg]
        rw [abs_lt]; constructor <;> linarith only [ht_hi, hfl_ge, htdef]
      · push Not at hbig
        rw [min_eq_right hbig.le]
        have hfl1 : (⌊t + 1 / 2⌋₊ : ℝ) ≤ t + 1 / 2 := Nat.floor_le hneg
        have hfl2 : t + 1 / 2 < (⌊t + 1 / 2⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
        rw [abs_lt]; constructor <;> linarith only [hfl1, hfl2, htdef]
  -- Pairwise agreement on any point `w ∈ B` whenever two indices both have `|w.im - θ i| < 1 / 16`
  have hagree_pair : ∀ w ∈ B, ∀ i j : Fin (p + 1),
      |w.im - θ i.1| < 1 / 16 → |w.im - θ j.1| < 1 / 16 →
      Φ i (Complex.exp w) = Φ j (Complex.exp w) := by
    intro w hw i j hi hj
    have hr1 : 2 * s < Real.exp w.re := by
      rw [← Real.exp_log (by linarith only [hs] : 0 < 2 * s)]; exact Real.exp_lt_exp.mpr hw.1
    have hr2 : Real.exp w.re < 3 * s := by
      rw [← Real.exp_log (by linarith only [hs] : 0 < 3 * s)]; exact Real.exp_lt_exp.mpr hw.2.1
    have hmem_i : Complex.exp w ∈ spacerRecoveryWedge s (θ i.1) :=
      interior_subset (cm1_exp_mem_interior_wedge hs hr1 hr2 hi).1
    have hmem_j : Complex.exp w ∈ spacerRecoveryWedge s (θ j.1) :=
      interior_subset (cm1_exp_mem_interior_wedge hs hr1 hr2 hj).1
    have hdiff_lt : |(i.1 : ℝ) - (j.1 : ℝ)| < 2 := by
      have h1 := abs_lt.mp hi
      have h2 := abs_lt.mp hj
      dsimp only [θ] at h1 h2
      rw [abs_lt]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]
    have hij : i.1 = j.1 ∨ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := by
      have hlt2 := abs_lt.mp hdiff_lt
      have h1 : (i.1 : ℤ) - (j.1 : ℤ) < 2 := by exact_mod_cast hlt2.2
      have h2 : -2 < (i.1 : ℤ) - (j.1 : ℤ) := by exact_mod_cast hlt2.1
      omega
    rcases hij with heq | hsucc | hpred
    · have : i = j := Fin.ext heq; rw [this]
    · have hj' : j = ⟨i.1 + 1, by omega⟩ := Fin.ext hsucc.symm
      have hmem_j' : Complex.exp w ∈ spacerRecoveryWedge s (θ (i.1 + 1)) := by rwa [hsucc]
      rw [hj']
      exact hglue i (by omega) ⟨hmem_i, hmem_j'⟩
    · have hi' : i = ⟨j.1 + 1, by omega⟩ := Fin.ext hpred.symm
      have hmem_i' : Complex.exp w ∈ spacerRecoveryWedge s (θ (j.1 + 1)) := by rwa [hpred]
      rw [hi']
      exact (hglue j (by omega) ⟨hmem_j, hmem_i'⟩).symm
  let Φ_log : ℂ → barrierRegularLocus ctx.Q := fun w => Φ (idx w) (Complex.exp w)
  let u_log : ℂ → ℝ := fun w => regularLocusCartesian ctx.Q (Φ_log w) 2
  have hagree_i : ∀ i : Fin (p + 1), ∀ w ∈ B, |w.im - θ i.1| < 1 / 16 →
      Φ_log w = Φ i (Complex.exp w) := fun i w hw hi =>
    hagree_pair w hw (idx w) i (hidx_dist w hw) hi
  -- Each wedge `i` produces a smooth minimal graph on `interior (spacerRecoveryWedge s (θ i))`
  have hmg_i : ∀ i : Fin (p + 1), ∀ z ∈ interior (spacerRecoveryWedge s (θ i.1)),
      ContDiffAt ℝ ∞ (fun x => regularLocusCartesian ctx.Q (Φ i x) 2) z ∧
      MinimalGraphEquation (fun x => regularLocusCartesian ctx.Q (Φ i x) 2) z ∧
      (∀ d : ℂ, |fderiv ℝ (fun x => regularLocusCartesian ctx.Q (Φ i x) 2) z d| ≤ spacerS1 * ‖d‖) := by
    intro i z hz
    have hres := spacer_recovered_lift_minimal_graph ctx.hδ ctx.U ctx.hU ctx.flat ctx.hγ ctx.hq
      ctx.hQ ctx.core ctx.harmonic isOpen_interior hRpos
      ((hprops i).1.mono interior_subset)
      (fun u hu => ((hprops i).2 u (interior_subset hu)).1)
      (fun u hu => ((hprops i).2 u (interior_subset hu)).2.2.2.1)
      (fun u hu => ((hprops i).2 u (interior_subset hu)).2.2.2.2) z hz
    exact ⟨hres.1, hres.2.1, hres.2.2.1⟩
  -- Local coincidence germ around any `w ∈ B` with wedge `i := idx w`
  have hgerm_at : ∀ w ∈ B,
      Φ_log =ᶠ[𝓝 w] (fun w' => Φ (idx w) (Complex.exp w')) ∧
      u_log =ᶠ[𝓝 w] (fun w' => regularLocusCartesian ctx.Q (Φ (idx w) (Complex.exp w')) 2) := by
    intro w hw
    have hBopen : IsOpen B := cm1LogBand_isOpen _ _ _ _
    have hang_open : IsOpen {w' : ℂ | |w'.im - θ (idx w).1| < 1 / 16} :=
      isOpen_lt (continuous_abs.comp (Complex.continuous_im.sub continuous_const)) continuous_const
    have hnhds : B ∩ {w' : ℂ | |w'.im - θ (idx w).1| < 1 / 16} ∈ 𝓝 w :=
      (hBopen.inter hang_open).mem_nhds ⟨hw, hidx_dist w hw⟩
    have h1 : Φ_log =ᶠ[𝓝 w] (fun w' => Φ (idx w) (Complex.exp w')) := by
      filter_upwards [hnhds] with w' hw'
      exact hagree_i (idx w) w' hw'.1 hw'.2
    exact ⟨h1, h1.mono fun w' hw' => by simp only [u_log, hw']⟩
  refine ⟨Φ_log, u_log, ?_, hagree_i, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Continuity on `B`
    intro w hw
    have hr1 : 2 * s < Real.exp w.re := by
      rw [← Real.exp_log (by linarith only [hs] : 0 < 2 * s)]; exact Real.exp_lt_exp.mpr hw.1
    have hr2 : Real.exp w.re < 3 * s := by
      rw [← Real.exp_log (by linarith only [hs] : 0 < 3 * s)]; exact Real.exp_lt_exp.mpr hw.2.1
    have hint := (cm1_exp_mem_interior_wedge hs hr1 hr2 (hidx_dist w hw)).1
    have hcont_i : ContinuousAt (Φ (idx w)) (Complex.exp w) :=
      (hprops (idx w)).1.continuousAt (mem_interior_iff_mem_nhds.mp hint)
    exact ((hcont_i.comp Complex.continuous_exp.continuousAt).congr
      (hgerm_at w hw).1.symm).continuousWithinAt
  · -- Graph equation
    intro w hw
    have hr1 : 2 * s < Real.exp w.re := by
      rw [← Real.exp_log (by linarith only [hs] : 0 < 2 * s)]; exact Real.exp_lt_exp.mpr hw.1
    have hr2 : Real.exp w.re < 3 * s := by
      rw [← Real.exp_log (by linarith only [hs] : 0 < 3 * s)]; exact Real.exp_lt_exp.mpr hw.2.1
    have hmem := interior_subset (cm1_exp_mem_interior_wedge hs hr1 hr2 (hidx_dist w hw)).1
    have hp := ((hprops (idx w)).2 (Complex.exp w) hmem).1
    ext k; fin_cases k
    · exact congrArg Complex.re hp
    · exact congrArg Complex.im hp
    · rfl
  · -- Smoothness
    intro w hw
    have hr1 : 2 * s < Real.exp w.re := by
      rw [← Real.exp_log (by linarith only [hs] : 0 < 2 * s)]; exact Real.exp_lt_exp.mpr hw.1
    have hr2 : Real.exp w.re < 3 * s := by
      rw [← Real.exp_log (by linarith only [hs] : 0 < 3 * s)]; exact Real.exp_lt_exp.mpr hw.2.1
    have hint := (cm1_exp_mem_interior_wedge hs hr1 hr2 (hidx_dist w hw)).1
    have hsm_v := (hmg_i (idx w) (Complex.exp w) hint).1
    have hexp_sm : ContDiffAt ℝ ∞ Complex.exp w := contDiffAt_id.cexp
    exact (hsm_v.comp w hexp_sm).congr_of_eventuallyEq (hgerm_at w hw).2
  · -- Minimality
    intro w hw
    have hr1 : 2 * s < Real.exp w.re := by
      rw [← Real.exp_log (by linarith only [hs] : 0 < 2 * s)]; exact Real.exp_lt_exp.mpr hw.1
    have hr2 : Real.exp w.re < 3 * s := by
      rw [← Real.exp_log (by linarith only [hs] : 0 < 3 * s)]; exact Real.exp_lt_exp.mpr hw.2.1
    have hint := (cm1_exp_mem_interior_wedge hs hr1 hr2 (hidx_dist w hw)).1
    let v := fun x => regularLocusCartesian ctx.Q (Φ (idx w) x) 2
    have hsm_v := (hmg_i (idx w) (Complex.exp w) hint).1
    have hmin_v := (hmg_i (idx w) (Complex.exp w) hint).2.1
    have hzero_v : coordinateMeanCurvature (euclideanGraph v) (Complex.exp w) = 0 :=
      (euclideanGraph_zero_mean_curvature_iff (hsm_v.of_le (by norm_num))).mpr hmin_v
    have hgerm_g : logarithmicGraph u_log =ᶠ[𝓝 w] euclideanGraph v ∘ Complex.exp := by
      filter_upwards [(hgerm_at w hw).2] with w' hw'
      ext k; fin_cases k <;> simp [logarithmicGraph, euclideanGraph, v, hw']
    rw [coordinateMeanCurvature_congr hgerm_g]
    exact minimal_surface_reparametrization (f := Complex.exp)
      ((euclideanGraph_contDiffAt hsm_v).of_le (by norm_num))
      ((contDiffAt_id (n := (2 : WithTop ℕ∞))).cexp) hzero_v
  · -- Slope `≤ spacerS1 * exp w.re`
    intro w hw d
    have hr1 : 2 * s < Real.exp w.re := by
      rw [← Real.exp_log (by linarith only [hs] : 0 < 2 * s)]; exact Real.exp_lt_exp.mpr hw.1
    have hr2 : Real.exp w.re < 3 * s := by
      rw [← Real.exp_log (by linarith only [hs] : 0 < 3 * s)]; exact Real.exp_lt_exp.mpr hw.2.1
    have hint := (cm1_exp_mem_interior_wedge hs hr1 hr2 (hidx_dist w hw)).1
    let v := fun x => regularLocusCartesian ctx.Q (Φ (idx w) x) 2
    have hsm_v := (hmg_i (idx w) (Complex.exp w) hint).1
    have hsl_v := (hmg_i (idx w) (Complex.exp w) hint).2.2
    have hfd_exp : HasFDerivAt Complex.exp
        ((ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp w)).restrictScalars ℝ) w :=
      (Complex.hasDerivAt_exp w).hasFDerivAt.restrictScalars ℝ
    have hfd := ((hsm_v.differentiableAt (by simp)).hasFDerivAt.comp w hfd_exp).fderiv
    rw [(hgerm_at w hw).2.fderiv_eq]
    change |fderiv ℝ (v ∘ Complex.exp) w d| ≤ spacerS1 * Real.exp w.re * ‖d‖
    rw [hfd, ContinuousLinearMap.comp_apply]
    have h1 := hsl_v (d * Complex.exp w)
    rw [norm_mul, Complex.norm_exp] at h1
    change |fderiv ℝ v (Complex.exp w) (d * Complex.exp w)| ≤ spacerS1 * Real.exp w.re * ‖d‖
    linarith only [h1]
  · -- ChartTilt
    intro w hw
    have hr1 : 2 * s < Real.exp w.re := by
      rw [← Real.exp_log (by linarith only [hs] : 0 < 2 * s)]; exact Real.exp_lt_exp.mpr hw.1
    have hr2 : Real.exp w.re < 3 * s := by
      rw [← Real.exp_log (by linarith only [hs] : 0 < 3 * s)]; exact Real.exp_lt_exp.mpr hw.2.1
    have hmem := interior_subset (cm1_exp_mem_interior_wedge hs hr1 hr2 (hidx_dist w hw)).1
    exact ((hprops (idx w)).2 (Complex.exp w) hmem).2.2.2.1
  · -- Ordering & gap
    intro w hw
    have hr1 : 2 * s < Real.exp w.re := by
      rw [← Real.exp_log (by linarith only [hs] : 0 < 2 * s)]; exact Real.exp_lt_exp.mpr hw.1
    have hr2 : Real.exp w.re < 3 * s := by
      rw [← Real.exp_log (by linarith only [hs] : 0 < 3 * s)]; exact Real.exp_lt_exp.mpr hw.2.1
    obtain ⟨hint, hlog⟩ := cm1_exp_mem_interior_wedge hs hr1 hr2 (hidx_dist w hw)
    have hp := (hprops (idx w)).2 (Complex.exp w) (interior_subset hint)
    rw [hlog] at hp
    have hpow : C_ceil ^ ((idx w).1 + 1) * w_start ≤ C_ceil ^ (p + 1) * w_start :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hC_ge1 (Nat.succ_le_succ (Nat.lt_succ_iff.mp (idx w).2))) hwin0
    exact ⟨hp.2.1, hp.2.2.1.trans hpow⟩

/-! ## 2. Unique continuation & pasting of overlapping `cm1LogBand` lifts -/

/-- Two continuous horizontal lifts on a `cm1LogBand` agreeing at one point agree everywhere on
the band (assuming local horizontal injectivity of `Ψ₁`, e.g. from `ChartTilt ≤ spacerKappa`
or `AlmostFlatMultigraph`). -/
theorem cm1_spacer_logBand_lift_eqOn
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M)
    {r₁ r₂ θ₁ θ₂ : ℝ} {Ψ₁ Ψ₂ : ℂ → barrierRegularLocus ctx.Q}
    (hcont₁ : ContinuousOn Ψ₁ (cm1LogBand r₁ r₂ θ₁ θ₂))
    (hcont₂ : ContinuousOn Ψ₂ (cm1LogBand r₁ r₂ θ₁ θ₂))
    (hproj₁ : ∀ w ∈ cm1LogBand r₁ r₂ θ₁ θ₂,
      spatialGraphProjection 0 1 (regularLocusCartesian ctx.Q (Ψ₁ w)) = Complex.exp w)
    (hproj₂ : ∀ w ∈ cm1LogBand r₁ r₂ θ₁ θ₂,
      spatialGraphProjection 0 1 (regularLocusCartesian ctx.Q (Ψ₂ w)) = Complex.exp w)
    (hloc : ∀ w ∈ cm1LogBand r₁ r₂ θ₁ θ₂,
      LocallyInjectiveAt (fun y => spatialGraphProjection 0 1 (regularLocusCartesian ctx.Q y)) (Ψ₁ w))
    {w₀ : ℂ} (hw₀ : w₀ ∈ cm1LogBand r₁ r₂ θ₁ θ₂) (hstart : Ψ₁ w₀ = Ψ₂ w₀) :
    EqOn Ψ₁ Ψ₂ (cm1LogBand r₁ r₂ θ₁ θ₂) :=
  @lift_eqOn_of_isPreconnected (barrierRegularLocus ctx.Q) ℂ _ _ _
    (fun y => spatialGraphProjection 0 1 (regularLocusCartesian ctx.Q y))
    (cm1LogBand r₁ r₂ θ₁ θ₂) (cm1LogBand_convex r₁ r₂ θ₁ θ₂).isPreconnected Ψ₁ Ψ₂
    hcont₁ hcont₂ (fun w hw => (hproj₁ w hw).trans (hproj₂ w hw).symm) hloc w₀ hw₀ hstart

/-- Local horizontal injectivity from `AlmostFlatMultigraph` (wrapper into `LocallyInjectiveAt`). -/
theorem cm1_spacer_locallyInjective_of_multigraph
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M)
    {Ψ : ℂ → barrierRegularLocus ctx.Q} {u : ℂ → ℝ} {r₁ r₂ α ε : ℝ} {N : ℕ}
    (hmg : AlmostFlatMultigraph (regularLocusCartesian ctx.Q)
      (surfaceCurvatureScale (regularLocusCartesian ctx.Q))
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ u r₁ r₂ α N ε)
    {w : ℂ} (hw : w ∈ almostFlatLogRegion r₁ r₂ α N) :
    LocallyInjectiveAt (fun y => spatialGraphProjection 0 1 (regularLocusCartesian ctx.Q y)) (Ψ w) := by
  obtain ⟨O, hO, hinjO⟩ := cm1_regularLocus_proj_locally_injective_of_multigraph ctx.hQ hmg hw
  refine ⟨Subtype.val ⁻¹' O, continuous_subtype_val.continuousAt.preimage_mem_nhds hO, ?_⟩
  intro x hx y hy hxy
  exact Subtype.ext (hinjO hx hy hxy)

/-- Local horizontal injectivity from `ChartTilt ≤ spacerKappa`. -/
theorem cm1_spacer_locallyInjective_of_tilt
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M) {y : barrierRegularLocus ctx.Q}
    (htilt : ChartTilt (regularLocusCartesian ctx.Q) verticalUnit spacerKappa y) :
    LocallyInjectiveAt (fun p => spatialGraphProjection 0 1 (regularLocusCartesian ctx.Q p)) y := by
  obtain ⟨_, _, regX, _, _, _⟩ :=
    canonical_domain_regular_stable_immersion ctx.hδ ctx.U ctx.hU ctx.flat ctx.hq ctx.hQ ctx.core
      ctx.harmonic (barrierRegularLocus ctx.Q) (barrierRegularLocus_inside ctx.Q)
      (barrierRegularLocus_regular ctx.Q)
  exact horizontal_locally_injective_of_chart_tilt regX (by norm_num [spacerKappa]) htilt

/-- Pasting two smooth minimal horizontal lifts on open sets `B₁, B₂` that agree on `B₁ ∩ B₂`. -/
theorem cm1_spacer_paste_open_lifts
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M)
    {B₁ B₂ : Set ℂ} (hB₁ : IsOpen B₁) (hB₂ : IsOpen B₂)
    {Ψ₁ Ψ₂ : ℂ → barrierRegularLocus ctx.Q} {u₁ u₂ : ℂ → ℝ}
    (hcont₁ : ContinuousOn Ψ₁ B₁) (hcont₂ : ContinuousOn Ψ₂ B₂)
    (hgr₁ : ∀ w ∈ B₁, regularLocusCartesian ctx.Q (Ψ₁ w) = logarithmicGraph u₁ w)
    (hgr₂ : ∀ w ∈ B₂, regularLocusCartesian ctx.Q (Ψ₂ w) = logarithmicGraph u₂ w)
    (hsm₁ : ∀ w ∈ B₁, ContDiffAt ℝ ∞ u₁ w) (hsm₂ : ∀ w ∈ B₂, ContDiffAt ℝ ∞ u₂ w)
    (hmin₁ : ∀ w ∈ B₁, coordinateMeanCurvature (logarithmicGraph u₁) w = 0)
    (hmin₂ : ∀ w ∈ B₂, coordinateMeanCurvature (logarithmicGraph u₂) w = 0)
    (hagree : EqOn Ψ₁ Ψ₂ (B₁ ∩ B₂)) :
    ∃ (Ψ : ℂ → barrierRegularLocus ctx.Q) (u : ℂ → ℝ),
      EqOn Ψ Ψ₁ B₁ ∧ EqOn Ψ Ψ₂ B₂ ∧ EqOn u u₁ B₁ ∧ EqOn u u₂ B₂ ∧
      ContinuousOn Ψ (B₁ ∪ B₂) ∧
      (∀ w ∈ B₁ ∪ B₂, regularLocusCartesian ctx.Q (Ψ w) = logarithmicGraph u w) ∧
      (∀ w ∈ B₁ ∪ B₂, ContDiffAt ℝ ∞ u w) ∧
      (∀ w ∈ B₁ ∪ B₂, coordinateMeanCurvature (logarithmicGraph u) w = 0) := by
  classical
  let Ψ : ℂ → barrierRegularLocus ctx.Q := fun w => if w ∈ B₁ then Ψ₁ w else Ψ₂ w
  let u : ℂ → ℝ := fun w => regularLocusCartesian ctx.Q (Ψ w) 2
  have hΨ1 : EqOn Ψ Ψ₁ B₁ := fun w hw => by simp only [Ψ, hw, ↓reduceIte]
  have hΨ2 : EqOn Ψ Ψ₂ B₂ := fun w hw => by
    by_cases h1 : w ∈ B₁
    · simp only [Ψ, h1, ↓reduceIte]; exact hagree ⟨h1, hw⟩
    · simp only [Ψ, h1, ↓reduceIte]
  have hu1 : EqOn u u₁ B₁ := fun w hw => by
    change regularLocusCartesian ctx.Q (Ψ w) 2 = u₁ w
    rw [hΨ1 hw, hgr₁ w hw]; rfl
  have hu2 : EqOn u u₂ B₂ := fun w hw => by
    change regularLocusCartesian ctx.Q (Ψ w) 2 = u₂ w
    rw [hΨ2 hw, hgr₂ w hw]; rfl
  have hgerm1 : ∀ w ∈ B₁, Ψ =ᶠ[𝓝 w] Ψ₁ ∧ u =ᶠ[𝓝 w] u₁ := fun w hw =>
    ⟨Filter.eventually_of_mem (hB₁.mem_nhds hw) hΨ1,
      Filter.eventually_of_mem (hB₁.mem_nhds hw) hu1⟩
  have hgerm2 : ∀ w ∈ B₂, Ψ =ᶠ[𝓝 w] Ψ₂ ∧ u =ᶠ[𝓝 w] u₂ := fun w hw =>
    ⟨Filter.eventually_of_mem (hB₂.mem_nhds hw) hΨ2,
      Filter.eventually_of_mem (hB₂.mem_nhds hw) hu2⟩
  refine ⟨Ψ, u, hΨ1, hΨ2, hu1, hu2, ?_, ?_, ?_, ?_⟩
  · intro w hw
    rcases hw with hw1 | hw2
    · exact ((hcont₁.continuousAt (hB₁.mem_nhds hw1)).congr (hgerm1 w hw1).1.symm).continuousWithinAt
    · exact ((hcont₂.continuousAt (hB₂.mem_nhds hw2)).congr (hgerm2 w hw2).1.symm).continuousWithinAt
  · intro w hw
    rcases hw with hw1 | hw2
    · rw [hΨ1 hw1, hgr₁ w hw1]
      ext k; fin_cases k <;> simp [logarithmicGraph, hu1 hw1]
    · rw [hΨ2 hw2, hgr₂ w hw2]
      ext k; fin_cases k <;> simp [logarithmicGraph, hu2 hw2]
  · intro w hw
    rcases hw with hw1 | hw2
    · exact (hsm₁ w hw1).congr_of_eventuallyEq (hgerm1 w hw1).2
    · exact (hsm₂ w hw2).congr_of_eventuallyEq (hgerm2 w hw2).2
  · intro w hw
    rcases hw with hw1 | hw2
    · have hgg : logarithmicGraph u =ᶠ[𝓝 w] logarithmicGraph u₁ :=
        (hgerm1 w hw1).2.mono fun w' hw' => by ext k; fin_cases k <;> simp [logarithmicGraph, hw']
      rw [coordinateMeanCurvature_congr hgg]; exact hmin₁ w hw1
    · have hgg : logarithmicGraph u =ᶠ[𝓝 w] logarithmicGraph u₂ :=
        (hgerm2 w hw2).2.mono fun w' hw' => by ext k; fin_cases k <;> simp [logarithmicGraph, hw']
      rw [coordinateMeanCurvature_congr hgg]; exact hmin₂ w hw2

/-! ## 3. Polar-ball containment, Heinz slope sharpening, and curvature in `cm1LogBand` -/

/-- Any Euclidean ball `ball (exp w₀) R_b` with `R_b ≤ exp w₀.re / 8` maps via `cm1SectorLog w₀.im`
into `cm1LogBand r_lo r_hi θ_lo θ_hi`, provided `r_lo ≤ exp w₀.re - R_b`,
`exp w₀.re + R_b ≤ r_hi`, and `2 * (R_b / exp w₀.re) ≤ min (w₀.im - θ_lo) (θ_hi - w₀.im)`. -/
theorem cm1_spacer_ball_maps_logBand {w₀ : ℂ} {r_lo r_hi θ_lo θ_hi R_b : ℝ}
    (hr_lo : 0 < r_lo) (hRb_pos : 0 < R_b) (hRb_small : R_b ≤ Real.exp w₀.re / 8)
    (hlo : r_lo ≤ Real.exp w₀.re - R_b) (hhi : Real.exp w₀.re + R_b ≤ r_hi)
    (hang_lo : θ_lo + 2 * (R_b / Real.exp w₀.re) ≤ w₀.im)
    (hang_hi : w₀.im + 2 * (R_b / Real.exp w₀.re) ≤ θ_hi) :
    ∀ z ∈ ball (Complex.exp w₀) R_b,
      0 < (z * Complex.exp (-((w₀.im : ℂ) * I))).re ∧
      cm1SectorLog w₀.im z ∈ cm1LogBand r_lo r_hi θ_lo θ_hi ∧
      Complex.exp (cm1SectorLog w₀.im z) = z := by
  intro z hz
  rw [mem_ball, dist_eq_norm] at hz
  set r₀ : ℝ := Real.exp w₀.re
  have hr₀_pos : 0 < r₀ := Real.exp_pos w₀.re
  let e : ℂ := Complex.exp (-((w₀.im : ℂ) * I))
  have hrot0 : Complex.exp w₀ * e = (r₀ : ℂ) := by
    dsimp only [e, r₀]
    rw [← Complex.exp_add, Complex.ofReal_exp]
    congr 1; apply Complex.ext <;> simp
  let q : ℂ := z * e
  have hq_dist : ‖q - (r₀ : ℂ)‖ < R_b := by
    rw [← hrot0, ← sub_mul, spacer_norm_rot]; exact hz
  have hq_re_diff : |q.re - r₀| < R_b := by
    have h1 := (Complex.abs_re_le_norm (q - (r₀ : ℂ))).trans_lt hq_dist
    simpa only [sub_re, ofReal_re] using h1
  have hq_im_abs : |q.im| < R_b := by
    have h1 := (Complex.abs_im_le_norm (q - (r₀ : ℂ))).trans_lt hq_dist
    simpa only [sub_im, ofReal_im, sub_zero] using h1
  have hq_re_gt : r₀ - R_b < q.re := by linarith only [(abs_lt.mp hq_re_diff).1]
  have hq_re_pos : 0 < q.re := by linarith only [hq_re_gt, hRb_small, hr₀_pos]
  have hq_ne : q ≠ 0 := fun h0 => by rw [h0, zero_re] at hq_re_pos; exact lt_irrefl 0 hq_re_pos
  have hznorm_lo : r₀ - R_b < ‖z‖ := by
    have h1 := Complex.re_le_norm q
    rw [spacer_norm_rot] at h1
    linarith only [hq_re_gt, h1]
  have hznorm_hi : ‖z‖ < r₀ + R_b := by
    have htri : ‖z‖ ≤ ‖z - Complex.exp w₀‖ + ‖Complex.exp w₀‖ := by
      have := norm_add_le (z - Complex.exp w₀) (Complex.exp w₀)
      simpa only [sub_add_cancel] using this
    rw [Complex.norm_exp] at htri
    linarith only [htri, hz]
  have hznorm_pos : 0 < ‖z‖ := lt_of_le_of_lt hr_lo.le (hlo.trans_lt hznorm_lo)
  -- Angle bound `|arg q| < 2 * (R_b / r₀)`
  have harg_pi2 : |Complex.arg q| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hq_re_pos)
  set c : ℝ := R_b / r₀
  have hc_pos : 0 < c := div_pos hRb_pos hr₀_pos
  have hc_le : c ≤ 1 / 8 := (div_le_iff₀ hr₀_pos).mpr (by linarith only [hRb_small])
  have hsin_q : Real.sin |Complex.arg q| < c / (1 - c) := by
    have hsinEq : Real.sin |Complex.arg q| = |q.im| / ‖q‖ := by
      have h1 : |Real.sin (Complex.arg q)| = |q.im| / ‖q‖ := by
        rw [Complex.sin_arg, abs_div, abs_of_pos (norm_pos_iff.mpr hq_ne)]
      rw [← h1]
      rcases le_total 0 (Complex.arg q) with hge | hle
      · rw [abs_of_nonneg hge,
          abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hge
            (by linarith only [(abs_lt.mp harg_pi2).2, Real.pi_pos]))]
      · rw [abs_of_nonpos hle, Real.sin_neg,
          abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le hle
            (by linarith only [(abs_lt.mp harg_pi2).1, Real.pi_pos]))]
    rw [hsinEq]
    have hqn_gt : r₀ * (1 - c) < ‖q‖ := by
      rw [spacer_norm_rot]
      have h1 : r₀ * (1 - c) = r₀ - R_b := by dsimp only [c]; field_simp [hr₀_pos.ne']
      linarith only [h1, hznorm_lo]
    have h1mc_pos : 0 < 1 - c := by linarith only [hc_le]
    rw [div_lt_div_iff₀ (norm_pos_iff.mpr hq_ne) h1mc_pos]
    have hmul : |q.im| * (1 - c) < R_b * (1 - c) := mul_lt_mul_of_pos_right hq_im_abs h1mc_pos
    have hRbeq : R_b * (1 - c) = c * (r₀ * (1 - c)) := by dsimp only [c]; field_simp [hr₀_pos.ne']
    have hmul2 : c * (r₀ * (1 - c)) < c * ‖q‖ := mul_lt_mul_of_pos_left hqn_gt hc_pos
    linarith only [hmul, hmul2, hRbeq]
  have harg_lt : |Complex.arg q| < 2 * c := by
    have hsin_2c : c / (1 - c) ≤ Real.sin (2 * c) := by
      have hsub := Real.sin_gt_sub_cube (by linarith only [hc_pos] : 0 < 2 * c)
      have h1mc_pos : 0 < 1 - c := by linarith only [hc_le]
      have hc2 : c ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by nlinarith only [hc_pos, hc_le]
      have hcube : (2 * c) ^ 3 / 4 ≤ c / 4 := by
        have h1 : (2 * c) ^ 3 / 4 = 2 * c * c ^ 2 := by ring
        rw [h1]; nlinarith only [hc2, hc_pos]
      rw [div_le_iff₀ h1mc_pos]
      nlinarith only [hsub, hcube, hc_pos, hc_le]
    by_contra hge
    push Not at hge
    have h2c_mem : 2 * c ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith only [hc_pos, Real.pi_pos], by linarith only [hc_le, Real.pi_gt_three]⟩
    have harg_mem : |Complex.arg q| ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith only [abs_nonneg (Complex.arg q), Real.pi_pos], harg_pi2.le⟩
    rcases eq_or_lt_of_le hge with heq | hlt
    · rw [← heq] at hsin_q; linarith only [hsin_q, hsin_2c]
    · have hmono := Real.strictMonoOn_sin h2c_mem harg_mem hlt
      linarith only [hmono, hsin_q, hsin_2c]
  have hre_log : (cm1SectorLog w₀.im z).re = Real.log ‖z‖ := by
    unfold cm1SectorLog; rw [add_re, Complex.log_re, spacer_norm_rot]; simp
  have him_log : (cm1SectorLog w₀.im z).im = w₀.im + Complex.arg q := by
    unfold cm1SectorLog; rw [add_im, Complex.log_im]; simp [q, e, add_comm]
  have hexp_log : Complex.exp (cm1SectorLog w₀.im z) = z := by
    unfold cm1SectorLog
    rw [Complex.exp_add, Complex.exp_log hq_ne, mul_assoc, ← Complex.exp_add, neg_add_cancel,
      Complex.exp_zero, mul_one]
  refine ⟨hq_re_pos, ⟨?_, ?_, ?_, ?_⟩, hexp_log⟩
  · rw [hre_log]; exact Real.log_lt_log hr_lo (hlo.trans_lt hznorm_lo)
  · rw [hre_log]; exact Real.log_lt_log hznorm_pos (hznorm_hi.trans_le hhi)
  · rw [him_log]; linarith only [(abs_lt.mp harg_lt).1, hang_lo]
  · rw [him_log]; linarith only [(abs_lt.mp harg_lt).2, hang_hi]

/-- **Log-polar Heinz a-posteriori slope sharpening**: if `u₁, u₂` are smooth minimal log-polar
graphs on `cm1LogBand r_lo r_hi θ_lo θ_hi` with slopes `≤ 1 / 4`, `|∇u₁(w₀)| ≤ τ_known * exp w₀.re`,
and `|u₂ - u₁| ≤ w_tot` on the `s_H / 10`-ball around `exp w₀`, then
`|∂_d u₂(w₀)| ≤ (τ_known + 4 √(10 · 21504 · w_tot / s_H)) · exp w₀.re · ‖d‖`. -/
theorem cm1_spacer_sharpen_logBand
    {u₁ u₂ : ℂ → ℝ} {r_lo r_hi θ_lo θ_hi s_H τ_known w_tot : ℝ} {w₀ : ℂ}
    (hr_lo : 0 < r_lo) (hsH : 0 < s_H) (hw0 : 0 ≤ w_tot)
    (hwSmall : w_tot ≤ (7 * 3072 / 10 : ℝ) * s_H)
    (hsH_small : s_H / 5 ≤ Real.exp w₀.re / 8)
    (hlo : r_lo ≤ Real.exp w₀.re - s_H / 5) (hhi : Real.exp w₀.re + s_H / 5 ≤ r_hi)
    (hang_lo : θ_lo + 2 * ((s_H / 5) / Real.exp w₀.re) ≤ w₀.im)
    (hang_hi : w₀.im + 2 * ((s_H / 5) / Real.exp w₀.re) ≤ θ_hi)
    (hsm₁ : ∀ w ∈ cm1LogBand r_lo r_hi θ_lo θ_hi, ContDiffAt ℝ ∞ u₁ w)
    (hsm₂ : ∀ w ∈ cm1LogBand r_lo r_hi θ_lo θ_hi, ContDiffAt ℝ ∞ u₂ w)
    (hmin₁ : ∀ w ∈ cm1LogBand r_lo r_hi θ_lo θ_hi,
      coordinateMeanCurvature (logarithmicGraph u₁) w = 0)
    (hmin₂ : ∀ w ∈ cm1LogBand r_lo r_hi θ_lo θ_hi,
      coordinateMeanCurvature (logarithmicGraph u₂) w = 0)
    (hsl₁ : ∀ w ∈ cm1LogBand r_lo r_hi θ_lo θ_hi,
      ∀ d : ℂ, |fderiv ℝ u₁ w d| ≤ (1 / 4 : ℝ) * Real.exp w.re * ‖d‖)
    (hsl₂ : ∀ w ∈ cm1LogBand r_lo r_hi θ_lo θ_hi,
      ∀ d : ℂ, |fderiv ℝ u₂ w d| ≤ (1 / 4 : ℝ) * Real.exp w.re * ‖d‖)
    (hbase : ∀ d : ℂ, |fderiv ℝ u₁ w₀ d| ≤ τ_known * Real.exp w₀.re * ‖d‖)
    (hclose : ∀ w ∈ cm1LogBand r_lo r_hi θ_lo θ_hi, |u₂ w - u₁ w| ≤ w_tot) :
    ∀ d : ℂ, |fderiv ℝ u₂ w₀ d| ≤
      (τ_known + 4 * Real.sqrt (10 * (7 * 3072) * w_tot / s_H)) * Real.exp w₀.re * ‖d‖ := by
  set z₀ := Complex.exp w₀
  set U := ball z₀ (s_H / 5)
  let v₁ : ℂ → ℝ := fun z => u₁ (cm1SectorLog w₀.im z)
  let v₂ : ℂ → ℝ := fun z => u₂ (cm1SectorLog w₀.im z)
  have hmaps := cm1_spacer_ball_maps_logBand hr_lo (by positivity : 0 < s_H / 5) hsH_small
    hlo hhi hang_lo hang_hi
  have hlog_z0 : cm1SectorLog w₀.im z₀ = w₀ := by
    have hre : 0 < (z₀ * Complex.exp (-((w₀.im : ℂ) * I))).re :=
      (hmaps z₀ (mem_ball_self (by positivity))).1
    apply Complex.ext
    · unfold cm1SectorLog; rw [add_re, Complex.log_re, spacer_norm_rot, Complex.norm_exp, Real.log_exp]; simp
    · unfold cm1SectorLog
      have hrot : z₀ * Complex.exp (-((w₀.im : ℂ) * I)) = ((Real.exp w₀.re : ℝ) : ℂ) := by
        dsimp only [z₀]; rw [← Complex.exp_add, Complex.ofReal_exp]
        congr 1; apply Complex.ext <;> simp
      rw [add_im, Complex.log_im, hrot, Complex.arg_ofReal_of_nonneg (Real.exp_pos w₀.re).le]
      simp
  have hlog_sm : ∀ z ∈ U, ContDiffAt ℝ ∞ (cm1SectorLog w₀.im) z := fun z hz => by
    have hslit : z * Complex.exp (-((w₀.im : ℂ) * I)) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (hmaps z hz).1)
    exact (((analyticAt_id (𝕜 := ℂ) (z := z * Complex.exp (-((w₀.im : ℂ) * I)))).clog hslit).contDiffAt.restrict_scalars ℝ
      |>.comp z (contDiffAt_id.mul contDiffAt_const)).add contDiffAt_const
  have hlog_fderiv : ∀ z ∈ U, HasFDerivAt (cm1SectorLog w₀.im)
      ((ContinuousLinearMap.toSpanSingleton ℂ z⁻¹).restrictScalars ℝ) z := fun z hz => by
    let e : ℂ := Complex.exp (-((w₀.im : ℂ) * I))
    have he : e ≠ 0 := Complex.exp_ne_zero _
    have hslit : z * e ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl (hmaps z hz).1)
    have hcomp := (((Complex.hasDerivAt_log hslit).hasFDerivAt.restrictScalars ℝ).comp z
      ((ContinuousLinearMap.toSpanSingleton ℂ e).restrictScalars ℝ).hasFDerivAt).add_const ((w₀.im : ℂ) * I)
    have hL : (ContinuousLinearMap.toSpanSingleton ℂ z⁻¹).restrictScalars ℝ =
        ((ContinuousLinearMap.toSpanSingleton ℂ (z * e)⁻¹).restrictScalars ℝ).comp
          ((ContinuousLinearMap.toSpanSingleton ℂ e).restrictScalars ℝ) := by
      ext d; change d * z⁻¹ = (d * e) * (z * e)⁻¹; field_simp [he]
    rwa [hL]
  have hsm_v₁ : ∀ z ∈ U, ContDiffAt ℝ ∞ v₁ z := fun z hz =>
    (hsm₁ _ (hmaps z hz).2.1).comp z (hlog_sm z hz)
  have hsm_v₂ : ∀ z ∈ U, ContDiffAt ℝ ∞ v₂ z := fun z hz =>
    (hsm₂ _ (hmaps z hz).2.1).comp z (hlog_sm z hz)
  have hmin_v₁ : ∀ z ∈ U, MinimalGraphEquation v₁ z := fun z hz => by
    have hgerm : euclideanGraph v₁ =ᶠ[𝓝 z] logarithmicGraph u₁ ∘ cm1SectorLog w₀.im := by
      filter_upwards [isOpen_ball.mem_nhds hz] with z' hz'
      ext k; fin_cases k <;> simp [euclideanGraph, logarithmicGraph, v₁, (hmaps z' hz').2.2]
    have hre := minimal_surface_reparametrization (f := cm1SectorLog w₀.im)
      ((logarithmicGraph_contDiffAt (hsm₁ _ (hmaps z hz).2.1)).of_le (by norm_num))
      ((hlog_sm z hz).of_le (by norm_num)) (hmin₁ _ (hmaps z hz).2.1)
    exact (euclideanGraph_zero_mean_curvature_iff ((hsm_v₁ z hz).of_le (by norm_num))).mp
      (by rw [coordinateMeanCurvature_congr hgerm]; exact hre)
  have hmin_v₂ : ∀ z ∈ U, MinimalGraphEquation v₂ z := fun z hz => by
    have hgerm : euclideanGraph v₂ =ᶠ[𝓝 z] logarithmicGraph u₂ ∘ cm1SectorLog w₀.im := by
      filter_upwards [isOpen_ball.mem_nhds hz] with z' hz'
      ext k; fin_cases k <;> simp [euclideanGraph, logarithmicGraph, v₂, (hmaps z' hz').2.2]
    have hre := minimal_surface_reparametrization (f := cm1SectorLog w₀.im)
      ((logarithmicGraph_contDiffAt (hsm₂ _ (hmaps z hz).2.1)).of_le (by norm_num))
      ((hlog_sm z hz).of_le (by norm_num)) (hmin₂ _ (hmaps z hz).2.1)
    exact (euclideanGraph_zero_mean_curvature_iff ((hsm_v₂ z hz).of_le (by norm_num))).mp
      (by rw [coordinateMeanCurvature_congr hgerm]; exact hre)
  have hslope_pull : ∀ (u : ℂ → ℝ) (z : ℂ) (hz : z ∈ U) (δ : ℝ),
      ContDiffAt ℝ ∞ u (cm1SectorLog w₀.im z) →
      (∀ d, |fderiv ℝ u (cm1SectorLog w₀.im z) d| ≤ δ * Real.exp (cm1SectorLog w₀.im z).re * ‖d‖) →
      ∀ d, |fderiv ℝ (fun x => u (cm1SectorLog w₀.im x)) z d| ≤ δ * ‖d‖ := by
    intro u z hz δ hsu hslu d
    have hznorm_pos : 0 < ‖z‖ := by
      have hre := (hmaps z hz).1
      have h1 := Complex.re_le_norm (z * Complex.exp (-((w₀.im : ℂ) * I)))
      rw [spacer_norm_rot] at h1; linarith only [hre, h1]
    have hfd := ((hsu.differentiableAt (by simp)).hasFDerivAt.comp z (hlog_fderiv z hz)).fderiv
    change |fderiv ℝ (u ∘ cm1SectorLog w₀.im) z d| ≤ δ * ‖d‖
    rw [hfd, ContinuousLinearMap.comp_apply]
    have h1 := hslu (d * z⁻¹)
    have hre_z : (cm1SectorLog w₀.im z).re = Real.log ‖z‖ := by
      unfold cm1SectorLog; rw [add_re, Complex.log_re, spacer_norm_rot]; simp
    have hexp_re : Real.exp (cm1SectorLog w₀.im z).re = ‖z‖ := by
      rw [hre_z, Real.exp_log hznorm_pos]
    rw [hexp_re, norm_mul, norm_inv] at h1
    have hcancel : δ * ‖z‖ * (‖d‖ * ‖z‖⁻¹) = δ * ‖d‖ := by field_simp [hznorm_pos.ne']
    change |fderiv ℝ u (cm1SectorLog w₀.im z) (d * z⁻¹)| ≤ δ * ‖d‖
    linarith only [h1, hcancel]
  have hgrad_v₁ : ∀ z ∈ U, fderiv ℝ v₁ z 1 ^ 2 + fderiv ℝ v₁ z Complex.I ^ 2 ≤ 1 / 4 := fun z hz =>
    spacer_gradSq_le_quarter_of_slope le_rfl
      (hslope_pull u₁ z hz (1 / 4) (hsm₁ _ (hmaps z hz).2.1) (hsl₁ _ (hmaps z hz).2.1))
  have hgrad_v₂ : ∀ z ∈ U, fderiv ℝ v₂ z 1 ^ 2 + fderiv ℝ v₂ z Complex.I ^ 2 ≤ 1 / 4 := fun z hz =>
    spacer_gradSq_le_quarter_of_slope le_rfl
      (hslope_pull u₂ z hz (1 / 4) (hsm₂ _ (hmaps z hz).2.1) (hsl₂ _ (hmaps z hz).2.1))
  have hbase_v₁ : ∀ d : ℂ, |fderiv ℝ v₁ z₀ d| ≤ τ_known * ‖d‖ :=
    hslope_pull u₁ z₀ (mem_ball_self (by positivity)) τ_known
      (by rw [hlog_z0]; exact hsm₁ w₀ (by rw [← hlog_z0]; exact (hmaps z₀ (mem_ball_self (by positivity))).2.1))
      (by rw [hlog_z0]; exact hbase)
  have hclose_ball : ∀ y ∈ closedBall z₀ (s_H / 10), |v₂ y - v₁ y| ≤ w_tot := fun y hy =>
    hclose _ (hmaps y (closedBall_subset_ball (by linarith only [hsH]) hy)).2.1
  have hsharp := spacer_aposteriori_slope_sharpening hsH hw0 hwSmall Subset.rfl
    hsm_v₁ hsm_v₂ hmin_v₁ hmin_v₂ hgrad_v₁ hgrad_v₂ hbase_v₁ hclose_ball
  -- Push the derivative bound on `v₂` at `z₀ = exp w₀` back to `u₂` at `w₀`
  intro d
  have hgerm_u₂ : u₂ =ᶠ[𝓝 w₀] v₂ ∘ Complex.exp := by
    have hpre : Complex.exp ⁻¹' U ∈ 𝓝 w₀ :=
      Complex.continuous_exp.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self (by positivity)))
    have hopen_im : {w : ℂ | |w.im - w₀.im| < Real.pi / 2} ∈ 𝓝 w₀ :=
      (isOpen_lt (continuous_abs.comp (Complex.continuous_im.sub continuous_const)) continuous_const).mem_nhds
        (by simp [Real.pi_pos])
    filter_upwards [hpre, hopen_im] with w hwU hwIm
    dsimp only [Function.comp_apply, v₂]
    have hlog_w : cm1SectorLog w₀.im (Complex.exp w) = w := by
      have hrot : Complex.exp w * Complex.exp (-((w₀.im : ℂ) * I)) =
          ((Real.exp w.re : ℝ) : ℂ) * Complex.exp (((w.im - w₀.im : ℝ) : ℂ) * I) := by
        rw [← Complex.exp_add, Complex.ofReal_exp, ← Complex.exp_add]
        congr 1; apply Complex.ext <;> simp; ring
      apply Complex.ext
      · unfold cm1SectorLog; rw [add_re, Complex.log_re, spacer_norm_rot, Complex.norm_exp, Real.log_exp]; simp
      · unfold cm1SectorLog
        rw [add_im, Complex.log_im, hrot, Complex.arg_real_mul _ (Real.exp_pos w.re)]
        have hpi : w.im - w₀.im ∈ Ioc (-Real.pi) Real.pi := by
          obtain ⟨h1, h2⟩ := abs_lt.mp hwIm
          exact ⟨by linarith only [h1, Real.pi_pos], by linarith only [h2, Real.pi_pos]⟩
        rw [Complex.exp_mul_I, Complex.arg_cos_add_sin_mul_I hpi]; simp
    rw [hlog_w]
  have hfd_exp : HasFDerivAt Complex.exp
      ((ContinuousLinearMap.toSpanSingleton ℂ z₀).restrictScalars ℝ) w₀ :=
    (Complex.hasDerivAt_exp w₀).hasFDerivAt.restrictScalars ℝ
  have hfd := (((hsm_v₂ z₀ (mem_ball_self (by positivity))).differentiableAt (by simp)).hasFDerivAt.comp
    w₀ hfd_exp).fderiv
  rw [hgerm_u₂.fderiv_eq, hfd, ContinuousLinearMap.comp_apply]
  have h1 := hsharp (d * z₀)
  rw [norm_mul, Complex.norm_exp] at h1
  change |fderiv ℝ v₂ z₀ (d * z₀)| ≤ _
  linarith only [h1]

/-- **Log-polar small-slope curvature bound**: if `(Ψ, u)` is a smooth minimal horizontal lift on
`cm1LogBand r_lo r_hi θ_lo θ_hi` with slope `≤ ε` (`0 ≤ ε ≤ 1 / 3`), and `ball (exp w₀) R_b`
fits inside the band, then `surfaceCurvatureScale (regularLocusCartesian ctx.Q) (Ψ w₀) ≤ 512 * ε / R_b`. -/
theorem cm1_spacer_logBand_curvature_of_slope
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M)
    {Ψ : ℂ → barrierRegularLocus ctx.Q} {u : ℂ → ℝ}
    {r_lo r_hi θ_lo θ_hi R_b ε : ℝ} {w₀ : ℂ}
    (hr_lo : 0 < r_lo) (hRb_pos : 0 < R_b) (hRb_small : R_b ≤ Real.exp w₀.re / 8)
    (hε0 : 0 ≤ ε) (hε_le : ε ≤ 1 / 3)
    (hlo : r_lo ≤ Real.exp w₀.re - R_b) (hhi : Real.exp w₀.re + R_b ≤ r_hi)
    (hang_lo : θ_lo + 2 * (R_b / Real.exp w₀.re) ≤ w₀.im)
    (hang_hi : w₀.im + 2 * (R_b / Real.exp w₀.re) ≤ θ_hi)
    (hcont : ContinuousOn Ψ (cm1LogBand r_lo r_hi θ_lo θ_hi))
    (hgr : ∀ w ∈ cm1LogBand r_lo r_hi θ_lo θ_hi,
      regularLocusCartesian ctx.Q (Ψ w) = logarithmicGraph u w)
    (hsm : ∀ w ∈ cm1LogBand r_lo r_hi θ_lo θ_hi, ContDiffAt ℝ ∞ u w)
    (hmin : ∀ w ∈ cm1LogBand r_lo r_hi θ_lo θ_hi,
      coordinateMeanCurvature (logarithmicGraph u) w = 0)
    (hsl : ∀ w ∈ cm1LogBand r_lo r_hi θ_lo θ_hi,
      ∀ d : ℂ, |fderiv ℝ u w d| ≤ ε * Real.exp w.re * ‖d‖) :
    surfaceCurvatureScale (regularLocusCartesian ctx.Q) (Ψ w₀) ≤ 512 * ε / R_b := by
  obtain ⟨_, _, regX, minimalX, _, _⟩ :=
    canonical_domain_regular_stable_immersion ctx.hδ ctx.U ctx.hU ctx.flat ctx.hq ctx.hQ ctx.core
      ctx.harmonic (barrierRegularLocus ctx.Q) (barrierRegularLocus_inside ctx.Q)
      (barrierRegularLocus_regular ctx.Q)
  set z₀ := Complex.exp w₀
  set U := ball z₀ R_b
  let φ_loc : ℂ → barrierRegularLocus ctx.Q := fun z => Ψ (cm1SectorLog w₀.im z)
  let v : ℂ → ℝ := fun z => u (cm1SectorLog w₀.im z)
  have hmaps := cm1_spacer_ball_maps_logBand hr_lo hRb_pos hRb_small hlo hhi hang_lo hang_hi
  have hlog_z0 : cm1SectorLog w₀.im z₀ = w₀ := by
    apply Complex.ext
    · unfold cm1SectorLog; rw [add_re, Complex.log_re, spacer_norm_rot, Complex.norm_exp, Real.log_exp]; simp
    · unfold cm1SectorLog
      have hrot : z₀ * Complex.exp (-((w₀.im : ℂ) * I)) = ((Real.exp w₀.re : ℝ) : ℂ) := by
        dsimp only [z₀]; rw [← Complex.exp_add, Complex.ofReal_exp]
        congr 1; apply Complex.ext <;> simp
      rw [add_im, Complex.log_im, hrot, Complex.arg_ofReal_of_nonneg (Real.exp_pos w₀.re).le]; simp
  have hlog_sm : ∀ z ∈ U, ContDiffAt ℝ ∞ (cm1SectorLog w₀.im) z := fun z hz => by
    have hslit : z * Complex.exp (-((w₀.im : ℂ) * I)) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (hmaps z hz).1)
    exact (((analyticAt_id (𝕜 := ℂ) (z := z * Complex.exp (-((w₀.im : ℂ) * I)))).clog hslit).contDiffAt.restrict_scalars ℝ
      |>.comp z (contDiffAt_id.mul contDiffAt_const)).add contDiffAt_const
  have hlog_fderiv : ∀ z ∈ U, HasFDerivAt (cm1SectorLog w₀.im)
      ((ContinuousLinearMap.toSpanSingleton ℂ z⁻¹).restrictScalars ℝ) z := fun z hz => by
    let e : ℂ := Complex.exp (-((w₀.im : ℂ) * I))
    have he : e ≠ 0 := Complex.exp_ne_zero _
    have hslit : z * e ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl (hmaps z hz).1)
    have hcomp := (((Complex.hasDerivAt_log hslit).hasFDerivAt.restrictScalars ℝ).comp z
      ((ContinuousLinearMap.toSpanSingleton ℂ e).restrictScalars ℝ).hasFDerivAt).add_const ((w₀.im : ℂ) * I)
    have hL : (ContinuousLinearMap.toSpanSingleton ℂ z⁻¹).restrictScalars ℝ =
        ((ContinuousLinearMap.toSpanSingleton ℂ (z * e)⁻¹).restrictScalars ℝ).comp
          ((ContinuousLinearMap.toSpanSingleton ℂ e).restrictScalars ℝ) := by
      ext d; change d * z⁻¹ = (d * e) * (z * e)⁻¹; field_simp [he]
    rwa [hL]
  have hsm_v : ∀ z ∈ U, ContDiffAt ℝ ∞ v z := fun z hz =>
    (hsm _ (hmaps z hz).2.1).comp z (hlog_sm z hz)
  have hgr_loc : ∀ z ∈ U, regularLocusCartesian ctx.Q (φ_loc z) = euclideanGraph v z := fun z hz => by
    change regularLocusCartesian ctx.Q (Ψ (cm1SectorLog w₀.im z)) = euclideanGraph v z
    rw [hgr _ (hmaps z hz).2.1]
    ext k; fin_cases k <;> simp [logarithmicGraph, euclideanGraph, v, (hmaps z hz).2.2]
  have hmin_v : ∀ z ∈ U, MinimalGraphEquation v z := fun z hz => by
    have hgerm : euclideanGraph v =ᶠ[𝓝 z] logarithmicGraph u ∘ cm1SectorLog w₀.im := by
      filter_upwards [isOpen_ball.mem_nhds hz] with z' hz'
      ext k; fin_cases k <;> simp [euclideanGraph, logarithmicGraph, v, (hmaps z' hz').2.2]
    have hre := minimal_surface_reparametrization (f := cm1SectorLog w₀.im)
      ((logarithmicGraph_contDiffAt (hsm _ (hmaps z hz).2.1)).of_le (by norm_num))
      ((hlog_sm z hz).of_le (by norm_num)) (hmin _ (hmaps z hz).2.1)
    exact (euclideanGraph_zero_mean_curvature_iff ((hsm_v z hz).of_le (by norm_num))).mp
      (by rw [coordinateMeanCurvature_congr hgerm]; exact hre)
  have hgrad_v : ∀ z ∈ U, ‖utsMgGrad v z‖ ≤ ε := by
    intro z hz
    have hznorm_pos : 0 < ‖z‖ := by
      have hre := (hmaps z hz).1
      have h1 := Complex.re_le_norm (z * Complex.exp (-((w₀.im : ℂ) * I)))
      rw [spacer_norm_rot] at h1; linarith only [hre, h1]
    have hdir : ∀ d : ℂ, |fderiv ℝ v z d| ≤ ε * ‖d‖ := by
      intro d
      have hfd := (((hsm _ (hmaps z hz).2.1).differentiableAt (by simp)).hasFDerivAt.comp z
        (hlog_fderiv z hz)).fderiv
      change |fderiv ℝ (u ∘ cm1SectorLog w₀.im) z d| ≤ ε * ‖d‖
      rw [hfd, ContinuousLinearMap.comp_apply]
      have h1 := hsl _ (hmaps z hz).2.1 (d * z⁻¹)
      have hre_z : (cm1SectorLog w₀.im z).re = Real.log ‖z‖ := by
        unfold cm1SectorLog; rw [add_re, Complex.log_re, spacer_norm_rot]; simp
      have hexp_re : Real.exp (cm1SectorLog w₀.im z).re = ‖z‖ := by
        rw [hre_z, Real.exp_log hznorm_pos]
      rw [hexp_re, norm_mul, norm_inv] at h1
      have hcancel : ε * ‖z‖ * (‖d‖ * ‖z‖⁻¹) = ε * ‖d‖ := by field_simp [hznorm_pos.ne']
      change |fderiv ℝ u (cm1SectorLog w₀.im z) (d * z⁻¹)| ≤ ε * ‖d‖
      linarith only [h1, hcancel]
    set d := utsMgGrad v z
    have hd_val : fderiv ℝ v z d = ‖d‖ ^ 2 := by
      have hdecomp : d = d.re • (1 : ℂ) + d.im • Complex.I := by
        apply Complex.ext <;> simp
      conv_lhs => rw [hdecomp]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have hsq : ‖d‖ ^ 2 = d.re * d.re + d.im * d.im := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      rw [hsq]; simp [d, utsMgGrad]
    have hle := hdir d
    rw [hd_val, abs_of_nonneg (sq_nonneg _)] at hle
    by_cases hd0 : ‖d‖ = 0
    · rw [hd0]; exact hε0
    · have hdpos : 0 < ‖d‖ := lt_of_le_of_ne (norm_nonneg d) (Ne.symm hd0)
      nlinarith only [hle, hdpos]
  have hcurv_v := cm1_small_slope_curvature_bound hRb_pos hε_le hsm_v hmin_v hgrad_v
  -- Identify `chartCurvatureScale (euclideanGraph v) z₀ = surfaceCurvatureScale X (Ψ w₀)`
  have hz0_U : z₀ ∈ U := mem_ball_self hRb_pos
  have hgerm : regularLocusCartesian ctx.Q ∘ φ_loc =ᶠ[𝓝 z₀] euclideanGraph v :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hz0_U) hgr_loc
  have hreg_eucl : ∀ z ∈ U,
      ContDiffAt ℝ ∞ (euclideanGraph v) z ∧ Function.Injective (fderiv ℝ (euclideanGraph v) z) :=
    fun z hz => ⟨euclideanGraph_contDiffAt (hsm_v z hz),
      euclideanGraph_immersion ((hsm_v z hz).differentiableAt (by simp))⟩
  have hreg_par : ∀ z ∈ U,
      ContDiffAt ℝ ∞ (regularLocusCartesian ctx.Q ∘ φ_loc) z ∧
      Function.Injective (fderiv ℝ (regularLocusCartesian ctx.Q ∘ φ_loc) z) := fun z hz => by
    have hgz : regularLocusCartesian ctx.Q ∘ φ_loc =ᶠ[𝓝 z] euclideanGraph v :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) hgr_loc
    exact ⟨(hreg_eucl z hz).1.congr_of_eventuallyEq hgz,
      by rw [hgz.fderiv_eq]; exact (hreg_eucl z hz).2⟩
  have hφ_cont : ContinuousAt φ_loc z₀ :=
    (hcont.continuousAt ((cm1LogBand_isOpen _ _ _ _).mem_nhds (hmaps z₀ hz0_U).2.1)).comp
      (hlog_sm z₀ hz0_U).continuousAt
  have hpar := continuous_minimal_parameter_curvature_scale regX minimalX isOpen_ball hz0_U
    hφ_cont hreg_par
  have hmin_e : coordinateMeanCurvature (euclideanGraph v) z₀ = 0 :=
    (euclideanGraph_zero_mean_curvature_iff ((hsm_v z₀ hz0_U).of_le (by norm_num))).mpr
      (hmin_v z₀ hz0_U)
  have hmin_p : coordinateMeanCurvature (regularLocusCartesian ctx.Q ∘ φ_loc) z₀ = 0 := by
    rwa [coordinateMeanCurvature_congr hgerm]
  have heq_curv : chartCurvatureScale (euclideanGraph v) z₀ =
      surfaceCurvatureScale (regularLocusCartesian ctx.Q) (Ψ w₀) := by
    have hφ0 : φ_loc z₀ = Ψ w₀ := by change Ψ (cm1SectorLog w₀.im z₀) = Ψ w₀; rw [hlog_z0]
    rw [← hφ0, ← hpar]
    exact local_minimal_curvature_scale_of_change (X := euclideanGraph v)
      (Y := regularLocusCartesian ctx.Q ∘ φ_loc) (k := id) isOpen_ball isOpen_ball
      hreg_eucl hreg_par hz0_U hz0_U hmin_e hmin_p hgerm.symm contDiffAt_id
  rwa [heq_curv] at hcurv_v

/-! ## 4. Orientation-preserving `x₀`-axis π-rotation (`cm1RotX0`) for downward spiral recovery -/

/-- Linear equivalence `(x₀, x₁, x₂) ↦ (x₀, -x₁, -x₂)` on `Fin 3 → ℝ`. -/
def cm1RotX0Cart : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
  { toFun := fun x i => if i = 0 then x 0 else -x i
    invFun := fun x i => if i = 0 then x 0 else -x i
    left_inv := fun x => by ext i; fin_cases i <;> simp
    right_inv := fun x => by ext i; fin_cases i <;> simp
    map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
    map_smul' := fun c x => by ext i; fin_cases i <;> simp
    continuous_toFun := continuous_pi fun i => by
      fin_cases i
      · exact continuous_apply (0 : Fin 3)
      · exact (continuous_apply (1 : Fin 3)).neg
      · exact (continuous_apply (2 : Fin 3)).neg
    continuous_invFun := continuous_pi fun i => by
      fin_cases i
      · exact continuous_apply (0 : Fin 3)
      · exact (continuous_apply (1 : Fin 3)).neg
      · exact (continuous_apply (2 : Fin 3)).neg }

/-- Orientation-preserving π-rotation around the `x₀`-axis `(x₀, x₁, x₂) ↦ (x₀, -x₁, -x₂)` on `𝔼`. -/
def cm1RotX0 : 𝔼 ≃ₗᵢ[ℝ] 𝔼 :=
  { toLinearEquiv :=
      (surfaceCartesianEquiv.toLinearEquiv.trans cm1RotX0Cart.toLinearEquiv).trans
        surfaceCartesianEquiv.toLinearEquiv.symm
    norm_map' := fun x => by
      change ‖surfaceCartesianEquiv.toLinearEquiv.symm
        (cm1RotX0Cart (surfaceCartesianEquiv x))‖ = ‖x‖
      have hsq : ‖(surfaceCartesianEquiv.toLinearEquiv.symm
          (cm1RotX0Cart (surfaceCartesianEquiv x)))‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
        simp [surfaceCartesianEquiv, cm1RotX0Cart]
      nlinarith only [hsq, norm_nonneg x,
        norm_nonneg (surfaceCartesianEquiv.toLinearEquiv.symm
          (cm1RotX0Cart (surfaceCartesianEquiv x)))] }

@[simp]
theorem cm1RotX0_cartesian (x : 𝔼) :
    surfaceCartesianEquiv (cm1RotX0 x) = cm1RotX0Cart (surfaceCartesianEquiv x) := by
  ext i; fin_cases i <;> simp [cm1RotX0, cm1RotX0Cart, surfaceCartesianEquiv]

@[simp]
theorem cm1RotX0_symm_eq : cm1RotX0.symm = cm1RotX0 := by
  apply LinearIsometryEquiv.ext
  intro x
  have h1 : cm1RotX0 (cm1RotX0 x) = x := by
    apply surfaceCartesianEquiv.injective
    rw [cm1RotX0_cartesian, cm1RotX0_cartesian]
    ext i; fin_cases i <;> simp [cm1RotX0Cart]
  exact (cm1RotX0.symm_apply_eq).mpr h1.symm

@[simp]
theorem cm1RotX0Cart_proj (v : Fin 3 → ℝ) :
    spatialGraphProjection 0 1 (cm1RotX0Cart v) = starRingEnd ℂ (spatialGraphProjection 0 1 v) := by
  apply Complex.ext <;> simp [spatialGraphProjection, cm1RotX0Cart]

/-- Rotated `CM1SpacerDiskContext` under `(x₀, x₁, x₂) ↦ (x₀, -x₁, -x₂)`.
Preserves `x₀`, `Near`, `a_slab`, `Rf`, `barrierRegularLocus`, `surfaceCurvatureScale`,
AND preserves increasing sheet order while mapping `θ ↦ -θ` (`ũ(w) = -u(conj w)`). -/
def CM1SpacerDiskContext.rotX0 {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M) : CM1SpacerDiskContext M :=
  have htr := cm1_isMorreyDisk_map_isometry cm1RotX0 ctx.hδ ctx.U ctx.hU ctx.hγ ctx.hq ctx.hQ ctx.harmonic
  let e : ctx.U ≃ₜ cm1OpensMap cm1RotX0 ctx.U := cm1OpensHomeo cm1RotX0 ctx.U
  let eC : C(ctx.U, cm1OpensMap cm1RotX0 ctx.U) := ⟨e, e.continuous⟩
  have hregY : ∀ y : M, RegularImmersionChart (cm1RotX0Cart ∘ ctx.Y) (chartAt ℂ y) := fun y z hz => by
    have hsm := cm1RotX0Cart.contDiff.contDiffAt.comp z (ctx.regularY y z hz).1
    have hfd : fderiv ℝ ((cm1RotX0Cart ∘ ctx.Y) ∘ (chartAt ℂ y).symm) z =
        cm1RotX0Cart.toContinuousLinearMap.comp (fderiv ℝ (ctx.Y ∘ (chartAt ℂ y).symm) z) :=
      (cm1RotX0Cart.toContinuousLinearMap.hasFDerivAt.comp z
        ((ctx.regularY y z hz).1.differentiableAt (by simp)).hasFDerivAt).fderiv
    exact ⟨hsm, by rw [hfd]; exact cm1RotX0Cart.injective.comp (ctx.regularY y z hz).2⟩
  have hrot_dot : ∀ v w : Fin 3 → ℝ, cm1RotX0Cart v ⬝ᵥ cm1RotX0Cart w = v ⬝ᵥ w := by
    intro v w
    simp only [dotProduct, Fin.sum_univ_three, cm1RotX0Cart]
    norm_num
  have hrot_orth : ∀ v w : Fin 3 → ℝ,
      ⟪coordinateToEuclidean (cm1RotX0Cart v), coordinateToEuclidean (cm1RotX0Cart w)⟫ =
      ⟪coordinateToEuclidean v, coordinateToEuclidean w⟫ := by
    intro v w
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, dotProduct, Fin.sum_univ_three, Fin.sum_univ_three]
    simp [coordinateToEuclidean, cm1RotX0Cart]
  have hminY : ∀ y : M,
      coordinateMeanCurvature ((cm1RotX0Cart ∘ ctx.Y) ∘ (chartAt ℂ y).symm) ((chartAt ℂ y) y) = 0 := by
    intro y
    have h := coordinate_minimal_orthogonal_affine cm1RotX0Cart hrot_dot 0 (ctx.minimalY y)
    simpa only [zero_add, Function.comp_def] using h
  { δ := ctx.δ ∘ cm1RotX0.symm
    hδ := ctx.hδ.comp (contMDiff_iff_contDiff.mpr
      cm1RotX0.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff)
    U := cm1OpensMap cm1RotX0 ctx.U
    hU := fun x => ctx.hU (cm1RotX0.symm x)
    flat := by
      obtain ⟨C, ρ, hρ, hfl⟩ := ctx.flat
      refine ⟨C, ρ, hρ, fun x hx w hw => ?_⟩
      change 1 - C * ‖w‖ ^ 4 ≤ ctx.δ (cm1RotX0.symm (x + w))
      rw [map_add]
      have hnw : ‖cm1RotX0.symm w‖ ≤ ρ := by simpa using hw
      simpa using hfl (cm1RotX0.symm x) hx (cm1RotX0.symm w) hnw
    γU := eC.comp ctx.γU
    hγ := htr.1
    q := eC.comp ctx.q
    hq := htr.2.2.1
    Q := e ∘ ctx.Q
    hQ := htr.2.1
    hReg := htr.2.2.2.2.trans ctx.hReg
    core := fun z hz => by
      change ctx.δ (cm1RotX0.symm (cm1RotX0 (ctx.Q z : 𝔼))) = 1
      rw [cm1RotX0.symm_apply_apply]; exact ctx.core z hz
    harmonic := htr.2.2.2.1
    Y := cm1RotX0Cart ∘ ctx.Y
    continuousY := cm1RotX0Cart.continuous.comp ctx.continuousY
    regularY := hregY
    minimalY := hminY
    O := cm1RotX0Cart '' ctx.O
    properY := fun K hKc hKsub => by
      have hpre : (cm1RotX0Cart ∘ ctx.Y) ⁻¹' K = ctx.Y ⁻¹' (cm1RotX0Cart.symm '' K) := by
        ext m; simp only [mem_preimage, Function.comp_apply, mem_image]
        constructor
        · intro hm; exact ⟨cm1RotX0Cart (ctx.Y m), hm, cm1RotX0Cart.symm_apply_apply _⟩
        · rintro ⟨v, hv, heq⟩; rwa [← heq, cm1RotX0Cart.apply_symm_apply]
      rw [hpre]
      refine ctx.properY _ (hKc.image cm1RotX0Cart.symm.continuous) ?_
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨w, hwO, rfl⟩ := hKsub hv
      rwa [cm1RotX0Cart.symm_apply_apply]
    avoid := fun y a ha heq => by
      have h1 : cm1RotX0Cart (surfaceCartesianEquiv (ctx.Q a : 𝔼)) = cm1RotX0Cart (ctx.Y y) := by
        simpa [e, cm1OpensHomeo, cm1RotX0_cartesian] using heq
      exact ctx.avoid y a ha (cm1RotX0Cart.injective h1)
    Near := ctx.Near
    nearSub := ctx.nearSub
    connNear := ctx.connNear
    a_slab := ctx.a_slab
    Rf := ctx.Rf
    hRf_pos := ctx.hRf_pos
    nearSlab := fun z hz => by
      have h0 : surfaceCartesianEquiv ((e (ctx.Q z) : cm1OpensMap cm1RotX0 ctx.U) : 𝔼) 0 =
          surfaceCartesianEquiv (ctx.Q z : 𝔼) 0 := by
        change surfaceCartesianEquiv (cm1RotX0 (ctx.Q z : 𝔼)) 0 = _
        rw [cm1RotX0_cartesian]; simp [cm1RotX0Cart]
      change |surfaceCartesianEquiv ((e (ctx.Q z) : cm1OpensMap cm1RotX0 ctx.U) : 𝔼) 0| ≤ ctx.a_slab
      rw [h0]; exact ctx.nearSlab z hz
    farBig := fun z hzS hzN => by
      change ctx.Rf ≤ ‖cm1RotX0 (ctx.Q z : 𝔼)‖
      rw [cm1RotX0.norm_map]; exact ctx.farBig z hzS hzN
    roomO := fun P hP => by
      refine ⟨cm1RotX0Cart.symm P, ctx.roomO (cm1RotX0Cart.symm P) ?_, cm1RotX0Cart.apply_symm_apply P⟩
      have hsymmP : cm1RotX0Cart.symm P = cm1RotX0Cart P := rfl
      rw [hsymmP]
      have hnorm : ‖coordinateToEuclidean (cm1RotX0Cart P)‖ = ‖coordinateToEuclidean P‖ := by
        have hsq : ‖coordinateToEuclidean (cm1RotX0Cart P)‖ ^ 2 = ‖coordinateToEuclidean P‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]; exact hrot_orth P P
        nlinarith only [hsq, norm_nonneg (coordinateToEuclidean (cm1RotX0Cart P)),
          norm_nonneg (coordinateToEuclidean P)]
      rwa [hnorm] }

/-- Lifting `barrierRegularLocus ctx.Q → barrierRegularLocus ctx.rotX0.Q`. -/
def CM1SpacerDiskContext.rotX0Lift {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M) (x : barrierRegularLocus ctx.Q) :
    barrierRegularLocus ctx.rotX0.Q :=
  ⟨x.1, by
    show x.1 ∈ (barrierRegularLocus ctx.rotX0.Q : Set ℂ)
    rw [ctx.rotX0.hReg]
    exact barrierRegularLocus_inside ctx.Q x.2⟩

/-- Inverse lift `barrierRegularLocus ctx.rotX0.Q → barrierRegularLocus ctx.Q`. -/
def CM1SpacerDiskContext.rotX0Unlift {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M) (x : barrierRegularLocus ctx.rotX0.Q) :
    barrierRegularLocus ctx.Q :=
  ⟨x.1, by
    show x.1 ∈ (barrierRegularLocus ctx.Q : Set ℂ)
    rw [ctx.hReg]
    exact barrierRegularLocus_inside ctx.rotX0.Q x.2⟩

theorem CM1SpacerDiskContext.rotX0_F {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M) (z : ℂ) :
    ctx.rotX0.F z = cm1RotX0Cart (ctx.F z) := by
  change surfaceCartesianEquiv (cm1RotX0 (ctx.Q z : 𝔼)) = _
  exact cm1RotX0_cartesian (ctx.Q z : 𝔼)

theorem CM1SpacerDiskContext.rotX0_regularLocusCartesian
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M) (x : barrierRegularLocus ctx.Q) :
    regularLocusCartesian ctx.rotX0.Q (ctx.rotX0Lift x) =
      cm1RotX0Cart (regularLocusCartesian ctx.Q x) :=
  ctx.rotX0_F x.1

theorem CM1SpacerDiskContext.rotX0_unlift_regularLocusCartesian
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M) (x : barrierRegularLocus ctx.rotX0.Q) :
    regularLocusCartesian ctx.Q (ctx.rotX0Unlift x) =
      cm1RotX0Cart (regularLocusCartesian ctx.rotX0.Q x) := by
  have h1 := ctx.rotX0_F x.1
  change ctx.F x.1 = cm1RotX0Cart (ctx.rotX0.F x.1)
  rw [h1]
  ext i; fin_cases i <;> simp [cm1RotX0Cart]

/-- Transport of a `param_disk_minp_strip` under `ctx.rotX0`:
`φ'(r, θ) = φ(r, -θ)` on `[s, 2 s] × [-N π, N π]`. -/
theorem cm1_spacer_strip_rotX0
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M)
    {φ : ℝ × ℝ → ℂ} {s : ℝ} {N : ℕ}
    (strip : param_disk_minp_strip ctx.F φ s (2 * s)
      (-((N : ℝ) * Real.pi)) ((N : ℝ) * Real.pi)) :
    param_disk_minp_strip ctx.rotX0.F (fun x : ℝ × ℝ => φ (x.1, -x.2)) s (2 * s)
      (-((N : ℝ) * Real.pi)) ((N : ℝ) * Real.pi) := by
  let revH : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
    { toFun := fun x => (x.1, -x.2)
      invFun := fun x => (x.1, -x.2)
      left_inv := fun ⟨_, _⟩ => by simp
      right_inv := fun ⟨_, _⟩ => by simp
      continuous_toFun := continuous_fst.prodMk continuous_snd.neg
      continuous_invFun := continuous_fst.prodMk continuous_snd.neg }
  have hrev_maps : MapsTo revH (Icc s (2 * s) ×ˢ Icc (-((N : ℝ) * Real.pi)) ((N : ℝ) * Real.pi))
      (Icc s (2 * s) ×ˢ Icc (-((N : ℝ) * Real.pi)) ((N : ℝ) * Real.pi)) := by
    rintro ⟨r, θ⟩ ⟨hr, hθ1, hθ2⟩
    refine ⟨hr, ?_, ?_⟩
    · change -((N : ℝ) * Real.pi) ≤ -θ; linarith only [hθ2]
    · change -θ ≤ (N : ℝ) * Real.pi; linarith only [hθ1]
  exact
    { pos := strip.pos
      radii := strip.radii
      angles := strip.angles
      cont := strip.cont.comp revH.continuous.continuousOn hrev_maps
      inj := strip.inj.comp revH.injective.injOn hrev_maps
      disk := fun x hx => strip.disk (hrev_maps hx)
      isOpenAt := fun x hx N_nhds hN => by
        have hrev_Ioo : revH x ∈ Ioo s (2 * s) ×ˢ Ioo (-((N : ℝ) * Real.pi)) ((N : ℝ) * Real.pi) :=
          ⟨hx.1, by change -((N : ℝ) * Real.pi) < -x.2; linarith only [hx.2.2],
            by change -x.2 < (N : ℝ) * Real.pi; linarith only [hx.2.1]⟩
        have himg_nhds : revH '' N_nhds ∈ 𝓝 (revH x) := revH.isOpenMap.image_mem_nhds hN
        have h1 := strip.isOpenAt (revH x) hrev_Ioo (revH '' N_nhds) himg_nhds
        rwa [image_image] at h1
      polar := fun x hx => by
        rw [ctx.rotX0_F, cm1RotX0Cart_proj]
        have hp := strip.polar (revH x) (hrev_maps hx)
        change (starRingEnd ℂ) (spatialGraphProjection 0 1 (ctx.F (φ (revH x)))) = _
        rw [hp]
        unfold param_disk_minp_polar; dsimp only [revH]
        rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
        simp }

/-- Transport of `param_disk_recov_escape` under `ctx.rotX0`. -/
theorem cm1_spacer_escape_rotX0
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    (ctx : CM1SpacerDiskContext M) {s : ℝ} {y : ℂ}
    (eta : param_disk_recov_escape ctx.F ctx.Near s y) :
    param_disk_recov_escape ctx.rotX0.F ctx.rotX0.Near s y := by
  obtain ⟨K, hKconn, hyK, hmeet, hnear, hrad⟩ := eta
  refine ⟨K, hKconn, hyK, hmeet, hnear, fun z hz => ?_⟩
  rw [ctx.rotX0_F, cm1RotX0Cart_proj, Complex.norm_conj]
  exact hrad z hz

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_spacer_glue_wedge_chain
#print axioms TwoAxisHelicoid.cm1_spacer_logBand_lift_eqOn
#print axioms TwoAxisHelicoid.cm1_spacer_paste_open_lifts
#print axioms TwoAxisHelicoid.cm1_spacer_sharpen_logBand
#print axioms TwoAxisHelicoid.cm1_spacer_logBand_curvature_of_slope
#print axioms TwoAxisHelicoid.CM1SpacerDiskContext.rotX0
#print axioms TwoAxisHelicoid.cm1_spacer_strip_rotX0
