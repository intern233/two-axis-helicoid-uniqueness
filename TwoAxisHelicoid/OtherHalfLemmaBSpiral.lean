import TwoAxisHelicoid.OtherHalfLemmaBHelpers

/-!
# Lemma B Step 5: No re-entry into `E₁` and compactness spiral contradiction

Completes Steps 4–5 of Lemma B (`cm3-case-i-and-ii13b.md` §1.3) on top of `OtherHalfLemmaBHelpers`:
* `otherHalf_lemmaB_no_reentry`: rules out any re-entry of the discrete continuation arc into `E₁`
  past the band end `φ_b` (`dir = 1`) or `φ_a` (`dir = -1`) by comparing the first re-entry height
  at `φ_a + 2π k` (resp. `φ_b - 2π k`) against `otherHalf_lemmaB_r1_iter` + `otherHalf_band_strictSep_iter`.
* `otherHalf_lemmaB_step_extend`: extends any valid prefix of length `N` to `N + 1`.
* `otherHalf_lemmaB_spiral_contradiction`: global `Nat.rec` continuation + compactness cluster
  point + `LocallyInjectiveAt` contradiction ruling out any interior exit point at `φ₁ ± π`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Function Manifold Topology InnerProductSpace Metric
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. First re-entry contradiction (`Q(γ_N s) ∉ E₁` past the band end) -/

set_option maxHeartbeats 600000 in
private theorem otherHalf_lemmaB_no_reentry
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} {δb : 𝔼 → ℝ} {hδ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ δb}
    {U : TopologicalSpace.Opens 𝔼} {hU : ∀ x : 𝔼, x ∈ U ↔ 0 < δb x}
    {γU : freeLoop U} {q : C(closedDisk, U)} {Q : ℂ → U}
    {m : ℕ} {r_in r_out φ_a φ_b : ℝ} {u : ℝ × ℝ → ℝ} {g : Fin m → ℝ × ℝ → ℝ}
    {k₁ k₂ : Fin (m + 1)} {ρstar φ₁ φ₂ : ℝ} {V_s c_s : SurfaceEuclideanSpace} {H dir : ℝ}
    (ctx : OtherHalfLemmaBHyp Y hδ U hU γU q Q r_in r_out φ_a φ_b u g k₁ k₂ ρstar φ₁ φ₂ V_s c_s H dir)
    {p₀ : barrierRegularLocus Q} {N : ℕ}
    {p : ℕ → barrierRegularLocus Q} {f : ℕ → ℂ → barrierRegularLocus Q}
    (hPref : OtherHalfLemmaBPrefix r_in r_out φ_a φ_b u g k₁ ρstar φ₁ dir p₀ N p f)
    {s_exit s_bad : ℝ} (hs_ex_nn : 0 ≤ s_exit) (hs_ex_le : s_exit ≤ s_bad)
    (hs_bad_le : s_bad ≤ otherHalfLemmaBDPhi ρstar)
    (hge_end : ∀ s ∈ Icc s_exit s_bad,
      (dir = 1 → φ_b ≤ otherHalfLemmaBPhiGrid ρstar φ₁ dir N + 1 * s) ∧
      (dir = -1 → otherHalfLemmaBPhiGrid ρstar φ₁ dir N + (-1) * s ≤ φ_a))
    (hγ_cont : ContinuousOn (fun s => (Q (f N (otherHalfLemmaBZArc ρstar
      (otherHalfLemmaBPhiGrid ρstar φ₁ dir N + dir * s))) : 𝔼)) (Icc 0 (otherHalfLemmaBDPhi ρstar)))
    (hγ_proj : ∀ s ∈ Icc (0:ℝ) (otherHalfLemmaBDPhi ρstar),
      otherHalfStep2Proj (Q (f N (otherHalfLemmaBZArc ρstar
        (otherHalfLemmaBPhiGrid ρstar φ₁ dir N + dir * s))) : 𝔼) =
      otherHalfLemmaBZArc ρstar (otherHalfLemmaBPhiGrid ρstar φ₁ dir N + dir * s))
    (hs_exit_out : (Q (f N (otherHalfLemmaBZArc ρstar
      (otherHalfLemmaBPhiGrid ρstar φ₁ dir N + dir * s_exit))) : 𝔼) ∉
      coordinateToEuclidean '' otherHalfBandSpace r_in r_out φ_a φ_b u)
    (hbad_E : (Q (f N (otherHalfLemmaBZArc ρstar
      (otherHalfLemmaBPhiGrid ρstar φ₁ dir N + dir * s_bad))) : 𝔼) ∈
      coordinateToEuclidean '' otherHalfBandSpace r_in r_out φ_a φ_b u) :
    False := by
  let hB := ctx.hS.band
  set K_turn := otherHalfLemmaBKTurn ρstar
  have hKpos_nat : 1 ≤ K_turn := le_trans (by norm_num) (otherHalfLemmaBKTurn_ge16 ρstar)
  let Δφ := otherHalfLemmaBDPhi ρstar
  let φ₀ := φ₁ + dir * Real.pi
  let φ_grid := otherHalfLemmaBPhiGrid ρstar φ₁ dir
  let z_arc := otherHalfLemmaBZArc ρstar
  let E1_E : Set 𝔼 := coordinateToEuclidean '' otherHalfBandSpace r_in r_out φ_a φ_b u
  let γ_N : ℝ → barrierRegularLocus Q := fun s => f N (z_arc (φ_grid N + dir * s))
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hΔφ_pos : 0 < Δφ := otherHalfLemmaBDPhi_pos
  have hK_pos : (0 : ℝ) < (K_turn : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 16) (otherHalfLemmaBKTurn_ge16 ρstar))
  have hρ_in_band : ρstar ∈ Ioo r_in r_out := ⟨by linarith [ctx.hr_in, ctx.hρ_pos], by linarith [ctx.hr_out, ctx.hρ_pos]⟩
  have hρ_in_Icc : ρstar ∈ Icc r_in r_out := ⟨hρ_in_band.1.le, hρ_in_band.2.le⟩
  have hE1_open : IsOpen E1_E :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toHomeomorph.isOpenMap _ hB.space_isOpen
  have avoidS1 : ∀ z ∈ ball (0:ℂ) 1, ∀ x ∈ Icc r_in r_out ×ˢ Icc φ_a (φ_b + 2 * Real.pi),
      (Q z : 𝔼) ≠ coordinateToEuclidean (otherHalfBandMap (x.1, x.2, u x)) := fun z hz x hx => by
    obtain ⟨qm, hqm⟩ := ctx.hU_on_Y x hx
    rw [← hqm]; exact ctx.avoidY z hz qm
  -- First re-entry `s₀ := sInf S_ent`.
  let S_ent : Set ℝ := {s ∈ Icc s_exit s_bad | (Q (γ_N s) : 𝔼) ∈ E1_E}
  have hS_ne : S_ent.Nonempty := ⟨s_bad, ⟨hs_ex_le, le_rfl⟩, hbad_E⟩
  have hS_bdd : BddBelow S_ent := ⟨s_exit, fun s hs => hs.1.1⟩
  let s₀ : ℝ := sInf S_ent
  have hs₀_in : s₀ ∈ Icc s_exit s_bad :=
    ⟨le_csInf hS_ne (fun s hs => hs.1.1), csInf_le hS_bdd ⟨⟨hs_ex_le, le_rfl⟩, hbad_E⟩⟩
  have hs₀_ab : s₀ ∈ Icc (0:ℝ) Δφ := ⟨hs_ex_nn.trans hs₀_in.1, hs₀_in.2.trans hs_bad_le⟩
  have hs₀_notE : (Q (γ_N s₀) : 𝔼) ∉ E1_E := by
    intro hE
    have hne_ex : s₀ ≠ s_exit := fun h => hs_exit_out (h ▸ hE)
    have hgt_ex : s_exit < s₀ := lt_of_le_of_ne hs₀_in.1 hne_ex.symm
    have hnhds := (hγ_cont s₀ hs₀_ab).eventually (hE1_open.mem_nhds hE)
    rw [eventually_nhdsWithin_iff] at hnhds
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.eventually_nhds_iff.mp hnhds
    let t_l := max s_exit (s₀ - δ / 2)
    have ht_lt : t_l < s₀ := max_lt hgt_ex (by linarith)
    have ht_in : t_l ∈ Icc (0:ℝ) Δφ := ⟨hs_ex_nn.trans (le_max_left _ _), ht_lt.le.trans hs₀_ab.2⟩
    have ht_dist : dist t_l s₀ < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht_lt)]
      have : s₀ - δ / 2 ≤ t_l := le_max_right _ _
      linarith
    have ht_E : (Q (γ_N t_l) : 𝔼) ∈ E1_E := hδ_sub ht_dist ht_in
    have hle_s0 : s₀ ≤ t_l := csInf_le hS_bdd ⟨⟨le_max_left _ _, ht_lt.le.trans hs₀_in.2⟩, ht_E⟩
    linarith
  -- Sequence `s_seq n ∈ S_ent` with `s₀ < s_seq n < s₀ + 1 / (n + 1)`.
  have hseq_ex : ∀ n : ℕ, ∃ s ∈ S_ent, s₀ < s ∧ s < s₀ + 1 / ((n : ℝ) + 1) := fun n => by
    obtain ⟨s, hs, hlt⟩ := exists_lt_of_csInf_lt hS_ne (show sInf S_ent < s₀ + 1 / ((n : ℝ) + 1) by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      dsimp only [s₀]; linarith)
    have hge : s₀ ≤ s := csInf_le hS_bdd hs
    have hne : s ≠ s₀ := fun h => hs₀_notE (h ▸ hs.2)
    exact ⟨s, hs, lt_of_le_of_ne hge hne.symm, hlt⟩
  choose s_seq hs_seq hs_gt hs_lt using hseq_ex
  have hq_ex : ∀ n : ℕ, ∃ q_c ∈ otherHalfBandCoordSet r_in r_out φ_a φ_b u,
      (Q (γ_N (s_seq n)) : 𝔼) = coordinateToEuclidean (otherHalfBandMap q_c) := fun n => by
    obtain ⟨P, ⟨q_c, hqc, rfl⟩, hEq⟩ := (hs_seq n).2
    exact ⟨q_c, hqc, hEq.symm⟩
  choose q_seq hq_seq hq_map using hq_ex
  have hq_r : ∀ n : ℕ, (q_seq n).1 = ρstar := fun n => by
    have hs_ab : s_seq n ∈ Icc (0:ℝ) Δφ :=
      ⟨hs_ex_nn.trans (hs_seq n).1.1, (hs_seq n).1.2.trans hs_bad_le⟩
    have h1 := hγ_proj (s_seq n) hs_ab
    have h2 : otherHalfStep2Proj (Q (γ_N (s_seq n)) : 𝔼) =
        ((q_seq n).1 : ℂ) * Complex.exp (((q_seq n).2.1 : ℂ) * I) := by
      rw [hq_map n]; change spatialGraphProjection 0 1 (surfaceCartesianEquiv (coordinateToEuclidean (otherHalfBandMap _))) = _
      rw [surfaceCartesian_toEuclidean, spatialGraphProjection_otherHalfBandMap]
    have h3 := congrArg norm (h2.symm.trans h1)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hB.r_in_pos.trans (hq_seq n).1.1).le,
      Complex.norm_exp_ofReal_mul_I, mul_one, otherHalfLemmaBZArc_norm ctx.hρ_pos] at h3
    exact h3
  obtain ⟨φ_lim, hφ_lim_mem, ψ, hψ_mono, hψ_tend⟩ :=
    isCompact_Icc.tendsto_subseq (x := fun n => (q_seq n).2.1)
      (fun n => ⟨(hq_seq n).2.1.1.le, (hq_seq n).2.1.2.le⟩)
  have hs_tend : Tendsto (fun n => s_seq (ψ n)) atTop (𝓝 s₀) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by
        have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((ψ n : ℝ) + 1)) atTop (𝓝 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat).comp hψ_mono.tendsto_atTop
        simpa using tendsto_const_nhds.add h0)
      (fun n => (hs_gt (ψ n)).le) (fun n => (hs_lt (ψ n)).le)
  have hγ_tend : Tendsto (fun n => (Q (γ_N (s_seq (ψ n))) : 𝔼)) atTop (𝓝 (Q (γ_N s₀) : 𝔼)) :=
    (hγ_cont s₀ hs₀_ab).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hs_tend
        (Filter.Eventually.of_forall fun n =>
          ⟨hs_ex_nn.trans (hs_seq (ψ n)).1.1, (hs_seq (ψ n)).1.2.trans hs_bad_le⟩))
  have ht_tend : Tendsto (fun n => (q_seq (ψ n)).2.2) atTop (𝓝 ((Q (γ_N s₀) : 𝔼) 2)) := by
    have h1 : Tendsto (fun n => (Q (γ_N (s_seq (ψ n))) : 𝔼) 2) atTop (𝓝 ((Q (γ_N s₀) : 𝔼) 2)) :=
      ((EuclideanSpace.proj (2 : Fin 3)).continuous.tendsto _).comp hγ_tend
    have hEq : (fun n => (Q (γ_N (s_seq (ψ n))) : 𝔼) 2) = fun n => (q_seq (ψ n)).2.2 := by
      funext n; rw [hq_map (ψ n)]; rfl
    rwa [hEq] at h1
  have hQ_lim_eq : (Q (γ_N s₀) : 𝔼) =
      coordinateToEuclidean (otherHalfBandMap (ρstar, φ_lim, (Q (γ_N s₀) : 𝔼) 2)) := by
    have htriple : Tendsto (fun n => q_seq (ψ n)) atTop (𝓝 (ρstar, φ_lim, (Q (γ_N s₀) : 𝔼) 2)) := by
      have hr_t : Tendsto (fun n => (q_seq (ψ n)).1) atTop (𝓝 ρstar) := by
        simp only [hq_r]; exact tendsto_const_nhds
      exact hr_t.prodMk_nhds (hψ_tend.prodMk_nhds ht_tend)
    have hmap_t := (coordinateToEuclidean.continuous.comp otherHalfBandMap_continuous).continuousAt.tendsto.comp htriple
    have hEq : (fun n => (Q (γ_N (s_seq (ψ n))) : 𝔼)) =
        fun n => coordinateToEuclidean (otherHalfBandMap (q_seq (ψ n))) := by
      funext n; exact hq_map (ψ n)
    rw [hEq] at hγ_tend
    exact tendsto_nhds_unique hγ_tend hmap_t
  have hbot_lt : u (ρstar, φ_lim + 2 * Real.pi) < (Q (γ_N s₀) : 𝔼) 2 := by
    have hu_t : Tendsto (fun n => u (ρstar, (q_seq (ψ n)).2.1 + 2 * Real.pi)) atTop
        (𝓝 (u (ρstar, φ_lim + 2 * Real.pi))) := by
      have hpair : Tendsto (fun n => (ρstar, (q_seq (ψ n)).2.1 + 2 * Real.pi)) atTop
          (𝓝[Icc r_in r_out ×ˢ Icc φ_a (φ_b + 2 * Real.pi)] (ρstar, φ_lim + 2 * Real.pi)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_const_nhds.prodMk_nhds (hψ_tend.add tendsto_const_nhds))
          (Filter.Eventually.of_forall fun n => ⟨hρ_in_Icc,
            ⟨by linarith [(hq_seq (ψ n)).2.1.1, hpi_pos], by linarith [(hq_seq (ψ n)).2.1.2]⟩⟩)
      exact (hB.continuousU (ρstar, φ_lim + 2 * Real.pi)
        ⟨hρ_in_Icc, ⟨by linarith [hφ_lim_mem.1, hpi_pos], by linarith [hφ_lim_mem.2]⟩⟩).tendsto.comp hpair
    have hle := le_of_tendsto_of_tendsto hu_t ht_tend (Filter.Eventually.of_forall fun n => by
      have h1 := (hq_seq (ψ n)).2.2.1; rw [hq_r (ψ n)] at h1; exact h1.le)
    refine lt_of_le_of_ne hle fun heq => ?_
    apply avoidS1 (γ_N s₀).1 (ctx.hReg ▸ (γ_N s₀).2) (ρstar, φ_lim + 2 * Real.pi)
      ⟨hρ_in_Icc, ⟨by linarith [hφ_lim_mem.1, hpi_pos], by linarith [hφ_lim_mem.2]⟩⟩
    rw [hQ_lim_eq, ← heq]
    congr 1; ext i; fin_cases i
    · change ρstar * Real.cos φ_lim = ρstar * Real.cos (φ_lim + 2 * Real.pi); rw [Real.cos_add_two_pi]
    · change ρstar * Real.sin φ_lim = ρstar * Real.sin (φ_lim + 2 * Real.pi); rw [Real.sin_add_two_pi]
    · rfl
  have htop_lt : (Q (γ_N s₀) : 𝔼) 2 < u (ρstar, φ_lim) := by
    have hu_t : Tendsto (fun n => u (ρstar, (q_seq (ψ n)).2.1)) atTop (𝓝 (u (ρstar, φ_lim))) := by
      have hpair : Tendsto (fun n => (ρstar, (q_seq (ψ n)).2.1)) atTop
          (𝓝[Icc r_in r_out ×ˢ Icc φ_a (φ_b + 2 * Real.pi)] (ρstar, φ_lim)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_const_nhds.prodMk_nhds hψ_tend)
          (Filter.Eventually.of_forall fun n => ⟨hρ_in_Icc,
            ⟨(hq_seq (ψ n)).2.1.1.le, by linarith [(hq_seq (ψ n)).2.1.2, hpi_pos]⟩⟩)
      exact (hB.continuousU (ρstar, φ_lim)
        ⟨hρ_in_Icc, ⟨hφ_lim_mem.1, by linarith [hφ_lim_mem.2, hpi_pos]⟩⟩).tendsto.comp hpair
    have hle := le_of_tendsto_of_tendsto ht_tend hu_t (Filter.Eventually.of_forall fun n => by
      have h1 := (hq_seq (ψ n)).2.2.2; rw [hq_r (ψ n)] at h1; exact h1.le)
    refine lt_of_le_of_ne hle fun heq => ?_
    exact avoidS1 (γ_N s₀).1 (ctx.hReg ▸ (γ_N s₀).2) (ρstar, φ_lim)
      ⟨hρ_in_Icc, ⟨hφ_lim_mem.1, by linarith [hφ_lim_mem.2, hpi_pos]⟩⟩ (by rw [hQ_lim_eq, heq])
  have hφ_lim_end : φ_lim = φ_a ∨ φ_lim = φ_b := by
    by_contra hneither; push Not at hneither
    have hin : φ_lim ∈ Ioo φ_a φ_b :=
      ⟨lt_of_le_of_ne hφ_lim_mem.1 hneither.1.symm, lt_of_le_of_ne hφ_lim_mem.2 hneither.2⟩
    exact hs₀_notE ⟨otherHalfBandMap (ρstar, φ_lim, (Q (γ_N s₀) : 𝔼) 2),
      ⟨(ρstar, φ_lim, (Q (γ_N s₀) : 𝔼) 2), ⟨hρ_in_band, hin, hbot_lt, htop_lt⟩, rfl⟩, hQ_lim_eq.symm⟩
  -- Integer shift `k_seq n` stabilizes at `k₀ : ℤ`.
  have hshift_n : ∀ n : ℕ, ∃ k : ℤ,
      (φ_grid N + dir * s_seq (ψ n)) - (q_seq (ψ n)).2.1 = 2 * Real.pi * (k : ℝ) := fun n => by
    have hs_ab : s_seq (ψ n) ∈ Icc (0:ℝ) Δφ :=
      ⟨hs_ex_nn.trans (hs_seq (ψ n)).1.1, (hs_seq (ψ n)).1.2.trans hs_bad_le⟩
    have h1 := hγ_proj (s_seq (ψ n)) hs_ab
    have h2 : otherHalfStep2Proj (Q (γ_N (s_seq (ψ n))) : 𝔼) =
        (ρstar : ℂ) * Complex.exp (((q_seq (ψ n)).2.1 : ℂ) * I) := by
      rw [hq_map (ψ n), ← hq_r (ψ n)]
      change spatialGraphProjection 0 1 (surfaceCartesianEquiv (coordinateToEuclidean (otherHalfBandMap _))) = _
      rw [surfaceCartesian_toEuclidean, spatialGraphProjection_otherHalfBandMap]
    have hexp := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr ctx.hρ_pos.ne') (h1.symm.trans h2)
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
    refine ⟨k, ?_⟩
    have hmul : (((φ_grid N + dir * s_seq (ψ n)) - (q_seq (ψ n)).2.1 : ℝ) : ℂ) * I =
        ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * I := by
      rw [Complex.ofReal_sub, sub_mul, hk]; push_cast; ring
    exact Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero hmul)
  choose k_seq hk_seq using hshift_n
  have hdiff_tend : Tendsto (fun n => ((φ_grid N + dir * s_seq (ψ n)) - (q_seq (ψ n)).2.1) / (2 * Real.pi))
      atTop (𝓝 (((φ_grid N + dir * s₀) - φ_lim) / (2 * Real.pi))) :=
    ((tendsto_const_nhds.add (tendsto_const_nhds.mul hs_tend)).sub hψ_tend).div_const _
  have hk_eq_div : ∀ n, (k_seq n : ℝ) = ((φ_grid N + dir * s_seq (ψ n)) - (q_seq (ψ n)).2.1) / (2 * Real.pi) :=
    fun n => by rw [hk_seq n]; field_simp [(by positivity : (2 * Real.pi : ℝ) ≠ 0)]
  have hk_tend : Tendsto (fun n => (k_seq n : ℝ)) atTop (𝓝 (((φ_grid N + dir * s₀) - φ_lim) / (2 * Real.pi))) := by
    simpa only [hk_eq_div] using hdiff_tend
  obtain ⟨n₀, hn₀⟩ := (Metric.tendsto_atTop.mp hk_tend) (1 / 4) (by norm_num)
  let k₀ : ℤ := k_seq n₀
  have hk_const : ∀ n ≥ n₀, k_seq n = k₀ := fun n hn => by
    have d1 := hn₀ n hn; have d0 := hn₀ n₀ le_rfl
    have hd : |(k_seq n : ℝ) - (k₀ : ℝ)| < 1 / 2 := by
      have := dist_triangle (k_seq n : ℝ) (((φ_grid N + dir * s₀) - φ_lim) / (2 * Real.pi)) (k₀ : ℝ)
      rw [dist_comm (((φ_grid N + dir * s₀) - φ_lim) / (2 * Real.pi)), Real.dist_eq] at this; linarith
    have hsub : |((k_seq n - k₀ : ℤ) : ℝ)| < 1 := by push_cast; linarith
    have habs_int : |k_seq n - k₀| < 1 := by exact_mod_cast hsub
    rcases abs_lt.mp habs_int with ⟨hlo, hhi⟩
    omega
  have hlim_shift : (φ_grid N + dir * s₀) - φ_lim = 2 * Real.pi * (k₀ : ℝ) := by
    have hconst_t : Tendsto (fun n => (k_seq n : ℝ)) atTop (𝓝 (k₀ : ℝ)) :=
      tendsto_atTop_of_eventually_const (i₀ := n₀) (fun n hn => by rw [hk_const n hn])
    have heq := tendsto_nhds_unique hk_tend hconst_t
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have := congrArg (fun x => x * (2 * Real.pi)) heq
    field_simp [h2pi] at this; linarith
  have hlt_s0 : s₀ < Δφ := by
    by_contra hge; push Not at hge
    have heq_d : s₀ = Δφ := le_antisymm hs₀_ab.2 hge
    linarith [hs_gt (ψ n₀), (hs_seq (ψ n₀)).1.2, hs_bad_le]
  -- Split on `dir = 1` vs `dir = -1`.
  rcases ctx.hdir with h1 | h1
  · have hφ_lim_a : φ_lim = φ_a := by
      rcases hφ_lim_end with ha | hb
      · exact ha
      · exfalso
        have hkn := hk_seq n₀; rw [hk_const n₀ le_rfl] at hkn
        rw [h1] at hkn hlim_shift; rw [hb] at hlim_shift
        linarith [hs_gt (ψ n₀), (hq_seq (ψ n₀)).2.1.2]
    rw [hφ_lim_a, h1] at hlim_shift
    have hge_b : φ_b ≤ φ_grid N + 1 * s₀ := (hge_end s₀ hs₀_in).1 h1
    let m_nat : ℕ := Nat.ceil ((φ₀ - φ_a) / (2 * Real.pi))
    have hm_ge2 : 2 ≤ m_nat := by
      have h1' : (2 : ℝ) < (φ₀ - φ_a) / (2 * Real.pi) := by
        rw [lt_div_iff₀ (by positivity : (0:ℝ) < 2 * Real.pi)]
        dsimp [φ₀]; rw [h1]; linarith [ctx.hφ₁_in.1, hpi_pos]
      have : (2 : ℕ) < m_nat := by exact_mod_cast (h1'.trans_le (Nat.le_ceil _))
      omega
    let φ'' : ℝ := φ_a + 2 * Real.pi * (m_nat : ℝ)
    have hφ''_ge : φ₀ ≤ φ'' := by
      have h2' := (div_le_iff₀ (by positivity : (0:ℝ) < 2 * Real.pi)).mp (Nat.le_ceil ((φ₀ - φ_a) / (2 * Real.pi)))
      dsimp [φ'']; linarith
    have hφ''_lt : φ'' < φ_b := by
      have hnn_div : 0 ≤ (φ₀ - φ_a) / (2 * Real.pi) :=
        div_nonneg (by dsimp [φ₀]; rw [h1]; linarith [ctx.hφ₁_in.1, hpi_pos]) (by positivity)
      have h1' := Nat.ceil_lt_add_one hnn_div
      have hmul := mul_lt_mul_of_pos_left h1' (by positivity : (0:ℝ) < 2 * Real.pi)
      field_simp [(by positivity : (2 * Real.pi : ℝ) ≠ 0)] at hmul
      dsimp only [φ'', φ₀, m_nat] at hmul ⊢; rw [h1] at hmul ⊢
      linarith [ctx.hφ₁_in.2, hpi_pos]
    have hk_gt_m : (m_nat : ℤ) < k₀ := by
      have hlt : 2 * Real.pi * (m_nat : ℝ) < 2 * Real.pi * (k₀ : ℝ) := by dsimp [φ''] at hφ''_lt; linarith
      exact_mod_cast (lt_of_mul_lt_mul_left hlt (by positivity))
    let k'' : ℕ := Int.toNat (k₀ - m_nat)
    have hk''_pos : 1 ≤ k'' := by omega
    have hk''_eq : φ'' + 2 * Real.pi * (k'' : ℝ) = φ_grid N + 1 * s₀ := by
      have hcast : (k'' : ℝ) = (k₀ : ℝ) - (m_nat : ℝ) := by
        have : (k'' : ℤ) = k₀ - m_nat := Int.toNat_of_nonneg (by omega)
        exact_mod_cast this
      dsimp [φ'']; rw [hcast]; linarith
    have hturn : (k'' * K_turn : ℝ) * Δφ = 2 * Real.pi * (k'' : ℝ) := by
      have hK_ne : (otherHalfLemmaBKTurn ρstar : ℝ) ≠ 0 := hK_pos.ne'
      dsimp only [Δφ, otherHalfLemmaBDPhi, K_turn]; field_simp [hK_ne]
    have hgridN : φ_grid N = φ₀ + (N : ℝ) * Δφ := by dsimp [φ_grid, otherHalfLemmaBPhiGrid, φ₀]; rw [h1]; ring
    have hN_ge : k'' * K_turn ≤ N := by
      by_contra hlt; push Not at hlt
      have hR : (N : ℝ) + 1 ≤ (k'' * K_turn : ℝ) := by exact_mod_cast (show N + 1 ≤ k'' * K_turn by omega)
      have hgeR := mul_le_mul_of_nonneg_right hR hΔφ_pos.le
      linarith
    let j'' : ℕ := N - k'' * K_turn
    have hj''_lt : j'' < N := by
      have : 1 ≤ k'' * K_turn := Nat.mul_pos (by omega) hKpos_nat
      omega
    have hj''_eq : φ_grid j'' + 1 * s₀ = φ'' := by
      have h1' : (j'' : ℝ) + (k'' * K_turn : ℝ) = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel hN_ge
      have hmul := congrArg (fun x => x * Δφ) h1'
      dsimp [φ_grid, otherHalfLemmaBPhiGrid, φ₀] at hk''_eq ⊢; rw [h1] at hk''_eq ⊢
      linear_combination hmul - hturn - hk''_eq
    have hrewN : j'' + k'' * K_turn = N := Nat.sub_add_cancel hN_ge
    have hiter := (otherHalf_lemmaB_r1_iter ctx hPref hs₀_ab hrewN.le hk''_pos).1 h1
    rw [hrewN] at hiter
    have hφ_in_j'' : φ_grid j'' + dir * s₀ ∈ Ioo φ_a φ_b := by
      rw [h1, hj''_eq]; exact ⟨by dsimp [φ'']; linarith [hpi_pos, show (0 : ℝ) < 2 * Real.pi * (m_nat : ℝ) by positivity], hφ''_lt⟩
    have hj''_hi : (Q (f j'' (z_arc (φ_grid j'' + dir * s₀))) : 𝔼) 2 < u (ρstar, φ'') := by
      have hsub := ((hPref.2.2.2 j'' hj''_lt s₀ hs₀_ab).2.1 hφ_in_j'').1
      have hband := (ctx.hS.coord_subset k₁ hsub).2.2.2
      dsimp only [φ_grid] at hj''_eq
      rw [h1] at hj''_eq
      have hband' : (Q (f j'' (z_arc (φ_grid j'' + dir * s₀))) : 𝔼) 2 <
          u (ρstar, otherHalfLemmaBPhiGrid ρstar φ₁ dir j'' + dir * s₀) := hband
      rw [h1] at hband' ⊢
      rwa [hj''_eq] at hband'
    have hu_cmp : u (ρstar, φ'') < u (ρstar, φ_a + 2 * Real.pi) := by
      have hrew_m : φ'' = (φ_a + 2 * Real.pi) + 2 * Real.pi * ((m_nat - 1 : ℕ) : ℝ) := by
        dsimp [φ'']
        have : ((m_nat - 1 : ℕ) : ℝ) = (m_nat : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ m_nat)
        rw [this]; ring
      rw [hrew_m]
      exact (otherHalf_band_strictSep_iter hB hρ_in_Icc (m_nat - 1)
        (by linarith [hpi_pos]) (by linarith [hφ''_lt, hrew_m, hpi_pos])).2 (by omega)
    have hsame_z : z_arc (φ_grid j'' + dir * s₀) = z_arc (φ_grid N + dir * s₀) := by
      rw [h1, hj''_eq, ← hk''_eq]
      dsimp [z_arc, otherHalfLemmaBZArc]; congr 1
      push_cast; rw [add_mul, Complex.exp_add]
      have : (2 * ↑Real.pi * (k'' : ℂ)) * I = (k'' : ℂ) * (2 * ↑Real.pi * I) := by ring
      rw [this, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
    dsimp only [z_arc, φ_grid] at hsame_z hj''_hi
    dsimp only [γ_N, z_arc, φ_grid] at hbot_lt
    rw [hsame_z] at hiter hj''_hi
    rw [hφ_lim_a] at hbot_lt
    linarith
  · have hφ_lim_b : φ_lim = φ_b := by
      rcases hφ_lim_end with ha | hb
      · exfalso
        have hkn := hk_seq n₀; rw [hk_const n₀ le_rfl] at hkn
        rw [h1] at hkn hlim_shift; rw [ha] at hlim_shift
        linarith [hs_gt (ψ n₀), (hq_seq (ψ n₀)).2.1.1]
      · exact hb
    rw [hφ_lim_b, h1] at hlim_shift
    have hle_a : φ_grid N + (-1) * s₀ ≤ φ_a := (hge_end s₀ hs₀_in).2 h1
    let m_nat : ℕ := Nat.ceil ((φ_b - φ₀) / (2 * Real.pi))
    have hm_ge2 : 2 ≤ m_nat := by
      have h1' : (2 : ℝ) < (φ_b - φ₀) / (2 * Real.pi) := by
        rw [lt_div_iff₀ (by positivity : (0:ℝ) < 2 * Real.pi)]
        dsimp [φ₀]; rw [h1]; linarith [ctx.hφ₁_in.2, hpi_pos]
      have : (2 : ℕ) < m_nat := by exact_mod_cast (h1'.trans_le (Nat.le_ceil _))
      omega
    let φ'' : ℝ := φ_b - 2 * Real.pi * (m_nat : ℝ)
    have hφ''_le : φ'' ≤ φ₀ := by
      have h2' := (div_le_iff₀ (by positivity : (0:ℝ) < 2 * Real.pi)).mp (Nat.le_ceil ((φ_b - φ₀) / (2 * Real.pi)))
      dsimp [φ'']; linarith
    have hφ''_gt : φ_a < φ'' := by
      have hnn_div : 0 ≤ (φ_b - φ₀) / (2 * Real.pi) :=
        div_nonneg (by dsimp [φ₀]; rw [h1]; linarith [ctx.hφ₁_in.2, hpi_pos]) (by positivity)
      have h1' := Nat.ceil_lt_add_one hnn_div
      have hmul := mul_lt_mul_of_pos_left h1' (by positivity : (0:ℝ) < 2 * Real.pi)
      field_simp [(by positivity : (2 * Real.pi : ℝ) ≠ 0)] at hmul
      dsimp only [φ'', φ₀, m_nat] at hmul ⊢; rw [h1] at hmul ⊢
      linarith [ctx.hφ₁_in.1, hpi_pos]
    have hk_gt_m : (m_nat : ℤ) < -k₀ := by
      have hlt : 2 * Real.pi * (m_nat : ℝ) < 2 * Real.pi * ((-k₀ : ℤ) : ℝ) := by
        push_cast; dsimp [φ''] at hφ''_gt; linarith
      exact_mod_cast (lt_of_mul_lt_mul_left hlt (by positivity))
    let k'' : ℕ := Int.toNat (-k₀ - m_nat)
    have hk''_pos : 1 ≤ k'' := by omega
    have hk''_eq : φ'' - 2 * Real.pi * (k'' : ℝ) = φ_grid N + (-1) * s₀ := by
      have hcast : (k'' : ℝ) = -(k₀ : ℝ) - (m_nat : ℝ) := by
        have : (k'' : ℤ) = -k₀ - m_nat := Int.toNat_of_nonneg (by omega)
        exact_mod_cast this
      dsimp [φ'']; rw [hcast]; linarith
    have hturn : (k'' * K_turn : ℝ) * Δφ = 2 * Real.pi * (k'' : ℝ) := by
      have hK_ne : (otherHalfLemmaBKTurn ρstar : ℝ) ≠ 0 := hK_pos.ne'
      dsimp only [Δφ, otherHalfLemmaBDPhi, K_turn]; field_simp [hK_ne]
    have hgridN : φ_grid N = φ₀ - (N : ℝ) * Δφ := by dsimp [φ_grid, otherHalfLemmaBPhiGrid, φ₀]; rw [h1]; ring
    have hN_ge : k'' * K_turn ≤ N := by
      by_contra hlt; push Not at hlt
      have hR : (N : ℝ) + 1 ≤ (k'' * K_turn : ℝ) := by exact_mod_cast (show N + 1 ≤ k'' * K_turn by omega)
      have hgeR := mul_le_mul_of_nonneg_right hR hΔφ_pos.le
      linarith
    let j'' : ℕ := N - k'' * K_turn
    have hj''_lt : j'' < N := by
      have : 1 ≤ k'' * K_turn := Nat.mul_pos (by omega) hKpos_nat
      omega
    have hj''_eq : φ_grid j'' + (-1) * s₀ = φ'' := by
      have h1' : (j'' : ℝ) + (k'' * K_turn : ℝ) = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel hN_ge
      have hmul := congrArg (fun x => x * Δφ) h1'
      dsimp [φ_grid, otherHalfLemmaBPhiGrid, φ₀] at hk''_eq ⊢; rw [h1] at hk''_eq ⊢
      linear_combination -hmul + hturn - hk''_eq
    have hrewN : j'' + k'' * K_turn = N := Nat.sub_add_cancel hN_ge
    have hiter := (otherHalf_lemmaB_r1_iter ctx hPref hs₀_ab hrewN.le hk''_pos).2 h1
    rw [hrewN] at hiter
    have hφ_in_j'' : φ_grid j'' + dir * s₀ ∈ Ioo φ_a φ_b := by
      rw [h1, hj''_eq]; exact ⟨hφ''_gt, by dsimp [φ'']; linarith [hpi_pos, show (0 : ℝ) < 2 * Real.pi * (m_nat : ℝ) by positivity]⟩
    have hj''_lo : u (ρstar, φ'' + 2 * Real.pi) < (Q (f j'' (z_arc (φ_grid j'' + dir * s₀))) : 𝔼) 2 := by
      have hsub := ((hPref.2.2.2 j'' hj''_lt s₀ hs₀_ab).2.1 hφ_in_j'').1
      have hband := (ctx.hS.coord_subset k₁ hsub).2.2.1
      dsimp only [φ_grid] at hj''_eq
      rw [h1] at hj''_eq
      have hband' : u (ρstar, otherHalfLemmaBPhiGrid ρstar φ₁ dir j'' + dir * s₀ + 2 * Real.pi) <
          (Q (f j'' (z_arc (φ_grid j'' + dir * s₀))) : 𝔼) 2 := hband
      rw [h1] at hband' ⊢
      rwa [hj''_eq] at hband'
    have hu_cmp : u (ρstar, φ_b) < u (ρstar, φ'' + 2 * Real.pi) := by
      have hrew_m : φ_b = (φ'' + 2 * Real.pi) + 2 * Real.pi * ((m_nat - 1 : ℕ) : ℝ) := by
        dsimp [φ'']
        have : ((m_nat - 1 : ℕ) : ℝ) = (m_nat : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ m_nat)
        rw [this]; ring
      rw [hrew_m]
      exact (otherHalf_band_strictSep_iter hB hρ_in_Icc (m_nat - 1)
        (by linarith [hφ''_gt, hpi_pos]) (by linarith [hrew_m, hpi_pos])).2 (by omega)
    have hsame_z : z_arc (φ_grid j'' + dir * s₀) = z_arc (φ_grid N + dir * s₀) := by
      rw [h1, hj''_eq, ← hk''_eq]
      dsimp [z_arc, otherHalfLemmaBZArc]; congr 1
      push_cast; rw [sub_mul, Complex.exp_sub]
      have : (2 * ↑Real.pi * (k'' : ℂ)) * I = (k'' : ℂ) * (2 * ↑Real.pi * I) := by ring
      rw [this, Complex.exp_nat_mul_two_pi_mul_I, div_one]
    dsimp only [z_arc, φ_grid] at hsame_z hj''_lo
    dsimp only [γ_N, z_arc, φ_grid] at htop_lt
    rw [hsame_z] at hiter hj''_lo
    rw [hφ_lim_b] at htop_lt
    linarith

/-! ### 2. Prefix extension step (`PrefixValid N → PrefixValid (N + 1)`) -/

private theorem otherHalf_lemmaB_step_extend
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} {δb : 𝔼 → ℝ} {hδ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ δb}
    {U : TopologicalSpace.Opens 𝔼} {hU : ∀ x : 𝔼, x ∈ U ↔ 0 < δb x}
    {γU : freeLoop U} {q : C(closedDisk, U)} {Q : ℂ → U}
    {m : ℕ} {r_in r_out φ_a φ_b : ℝ} {u : ℝ × ℝ → ℝ} {g : Fin m → ℝ × ℝ → ℝ}
    {k₁ k₂ : Fin (m + 1)} {ρstar φ₁ φ₂ : ℝ} {V_s c_s : SurfaceEuclideanSpace} {H dir : ℝ}
    (ctx : OtherHalfLemmaBHyp Y hδ U hU γU q Q r_in r_out φ_a φ_b u g k₁ k₂ ρstar φ₁ φ₂ V_s c_s H dir)
    {p₀ : barrierRegularLocus Q} {N : ℕ}
    {p : ℕ → barrierRegularLocus Q} {f : ℕ → ℂ → barrierRegularLocus Q}
    (hPref : OtherHalfLemmaBPrefix r_in r_out φ_a φ_b u g k₁ ρstar φ₁ dir p₀ N p f) :
    ∃ (p' : ℕ → barrierRegularLocus Q) (f' : ℕ → ℂ → barrierRegularLocus Q),
      OtherHalfLemmaBPrefix r_in r_out φ_a φ_b u g k₁ ρstar φ₁ dir p₀ (N + 1) p' f' ∧
      (∀ j ≤ N, p' j = p j ∧ f' j = f j) := by
  let Δφ := otherHalfLemmaBDPhi ρstar
  let φ_grid := otherHalfLemmaBPhiGrid ρstar φ₁ dir
  let z_arc := otherHalfLemmaBZArc ρstar
  have hrG_pos : 0 < otherHalfLemmaBRg ρstar := otherHalfLemmaBRg_pos ctx.hρ_pos
  have hΔφ_pos : 0 < Δφ := otherHalfLemmaBDPhi_pos
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hρ_in_band : ρstar ∈ Ioo r_in r_out := ⟨by linarith [ctx.hr_in, ctx.hρ_pos], by linarith [ctx.hr_out, ctx.hρ_pos]⟩
  have hPN := hPref.2.1 N le_rfl
  let γ_N : ℝ → barrierRegularLocus Q := fun s => f N (z_arc (φ_grid N + dir * s))
  have hγ_ball : ∀ s ∈ Icc (0:ℝ) Δφ, z_arc (φ_grid N + dir * s) ∈ ball (otherHalfLemmaBZGrid ρstar φ₁ dir N) (otherHalfLemmaBRg ρstar) := fun s hs => by
    rw [mem_ball, dist_eq_norm]
    have hle := otherHalfLemmaBZArc_step_dist ctx.hρ_pos (φ_grid N) (dir * s) (by
      rw [abs_mul, abs_of_nonneg hs.1]; rcases ctx.hdir with h1 | h1 <;> rw [h1] <;> simp [Δφ, hs.2])
    change ‖otherHalfLemmaBZArc ρstar (φ_grid N + dir * s) - otherHalfLemmaBZArc ρstar (φ_grid N)‖ < _
    linarith
  have hγ_proj : ∀ s ∈ Icc (0:ℝ) Δφ,
      spatialGraphProjection 0 1 (regularLocusCartesian Q (γ_N s)) = z_arc (φ_grid N + dir * s) :=
    fun s hs => (hPN.2.2 _ (hγ_ball s hs)).1
  have hγ_cont : ContinuousOn (fun s => (Q (γ_N s) : 𝔼)) (Icc (0:ℝ) Δφ) := by
    have hz_c : Continuous (fun s : ℝ => z_arc (φ_grid N + dir * s)) :=
      continuous_const.mul (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.add (continuous_const.mul continuous_id))).mul continuous_const))
    intro s hs
    have hf_c := (hPN.2.2 _ (hγ_ball s hs)).2.2.1.continuousAt
    have h1 := ContinuousAt.comp (g := fun w => regularLocusCartesian Q (f N w))
      (f := fun s : ℝ => z_arc (φ_grid N + dir * s)) hf_c hz_c.continuousAt
    have h2 := coordinateToEuclidean.continuous.continuousAt.comp h1
    have hEq : (coordinateToEuclidean ∘ fun s => regularLocusCartesian Q (γ_N s)) = fun s => (Q (γ_N s) : 𝔼) := by
      funext t; exact surfaceEuclidean_toCartesian _
    exact (hEq ▸ h2).continuousWithinAt
  have hγ_0 : γ_N 0 = p N := by
    dsimp [γ_N]; simp only [mul_zero, add_zero]; exact hPN.2.1
  have hN_side : (dir = 1 → φ_a < φ_grid N) ∧ (dir = -1 → φ_grid N < φ_b) := by
    dsimp [φ_grid, otherHalfLemmaBPhiGrid]
    constructor
    · intro h1; rw [h1]; have hnn : 0 ≤ 1 * (N : ℝ) * otherHalfLemmaBDPhi ρstar := by positivity
      linarith [ctx.hφ₁_in.1, hpi_pos]
    · intro h1; rw [h1]; have hnn : 0 ≤ (N : ℝ) * otherHalfLemmaBDPhi ρstar := by positivity
      linarith [ctx.hφ₁_in.2, hpi_pos]
  have hmono_in : ∀ s ∈ Icc (0:ℝ) Δφ, φ_grid N + dir * s ∈ Ioo φ_a φ_b →
      ∀ t ∈ Icc (0:ℝ) s, φ_grid N + dir * t ∈ Ioo φ_a φ_b := fun s hs hsin t ht => by
    rcases ctx.hdir with h1 | h1
    · rw [h1] at hsin ⊢; exact ⟨by linarith [hN_side.1 h1, ht.1], by linarith [hsin.2, ht.2]⟩
    · rw [h1] at hsin ⊢; exact ⟨by linarith [hsin.1, ht.2], by linarith [hN_side.2 h1, ht.1]⟩
  have hinside_ok : ∀ s ∈ Icc (0:ℝ) Δφ, φ_grid N + dir * s ∈ Ioo φ_a φ_b →
      (ρstar, φ_grid N + dir * s, (Q (γ_N s) : 𝔼) 2) ∈ otherHalfSubBandCoord r_in r_out φ_a φ_b u g k₁ ∧
      (Q (γ_N s) : 𝔼) = coordinateToEuclidean (otherHalfBandMap (ρstar, φ_grid N + dir * s, (Q (γ_N s) : 𝔼) 2)) := by
    intro s hs hsin
    have h0_in : φ_grid N ∈ Ioo φ_a φ_b := by
      have := hmono_in s hs hsin 0 ⟨le_rfl, hs.1⟩; simpa using this
    have hstay := otherHalf_lemmaB_arc_stays_in_subBand ctx.hS k₁ hs.1 hρ_in_band
      (hγ_cont.mono (Icc_subset_Icc_right hs.2))
      (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
      (hmono_in s hs hsin)
      (fun t ht => hγ_proj t ⟨ht.1, ht.2.trans hs.2⟩)
      (fun t ht x hx => by
        obtain ⟨qm, hqm⟩ := ctx.hU_on_Y x hx; rw [← hqm]; exact ctx.avoidY (γ_N t).1 (ctx.hReg ▸ (γ_N t).2) qm)
      (fun t ht l x hx => by
        obtain ⟨qm, hqm⟩ := ctx.hG_on_Y l x hx; rw [← hqm]; exact ctx.avoidY (γ_N t).1 (ctx.hReg ▸ (γ_N t).2) qm)
      (by simpa [hγ_0] using (hPN.1.2.1 h0_in).1)
    exact hstay s ⟨hs.1, le_rfl⟩
  have houtside_ok : ∀ s ∈ Icc (0:ℝ) Δφ, φ_grid N + dir * s ∉ Ioo φ_a φ_b →
      (Q (γ_N s) : 𝔼) ∉ coordinateToEuclidean '' otherHalfBandSpace r_in r_out φ_a φ_b u := by
    intro s_bad hs_bad hs_out hbad_E
    let s_exit : ℝ :=
      if φ_grid N ∈ Ioo φ_a φ_b then (if dir = 1 then φ_b - φ_grid N else φ_grid N - φ_a) else 0
    have hs_ex : 0 ≤ s_exit ∧ s_exit ≤ s_bad := by
      dsimp only [s_exit]; split_ifs with hN_in h1
      · have : φ_b ≤ φ_grid N + 1 * s_bad := by
          by_contra hlt; push Not at hlt
          exact hs_out ⟨by rw [h1]; linarith [hN_in.1, hs_bad.1], by rw [h1]; linarith⟩
        exact ⟨by linarith [hN_in.2], by linarith⟩
      · have hm1 : dir = -1 := ctx.hdir.resolve_left h1
        have : φ_grid N + (-1) * s_bad ≤ φ_a := by
          by_contra hlt; push Not at hlt
          exact hs_out ⟨by rw [hm1]; linarith, by rw [hm1]; linarith [hN_in.2, hs_bad.1]⟩
        exact ⟨by linarith [hN_in.1], by linarith⟩
      · exact ⟨le_rfl, hs_bad.1⟩
    have hge_end : ∀ s ∈ Icc s_exit s_bad,
        (dir = 1 → φ_b ≤ φ_grid N + 1 * s) ∧ (dir = -1 → φ_grid N + (-1) * s ≤ φ_a) := fun s hs => by
      dsimp only [s_exit] at hs; split_ifs at hs with hN_in h1
      · exact ⟨fun _ => by linarith [hs.1], fun hm1 => by linarith⟩
      · exact ⟨fun h1' => absurd h1' h1, fun _ => by linarith [hs.1]⟩
      · constructor
        · intro h1'; have hNb : φ_b ≤ φ_grid N := by
            by_contra hlt; push Not at hlt; exact hN_in ⟨hN_side.1 h1', hlt⟩
          linarith [hs.1]
        · intro h1'; have hNa : φ_grid N ≤ φ_a := by
            by_contra hgt; push Not at hgt; exact hN_in ⟨hgt, hN_side.2 h1'⟩
          linarith [hs.1]
    have hs_exit_out : (Q (γ_N s_exit) : 𝔼) ∉ coordinateToEuclidean '' otherHalfBandSpace r_in r_out φ_a φ_b u := by
      have hs_ex_le : s_exit ≤ Δφ := hs_ex.2.trans hs_bad.2
      dsimp only [s_exit] at hs_ex_le ⊢; split_ifs at hs_ex_le ⊢ with hN_in h1
      · exact otherHalf_lemmaB_exit_outside_band ctx.hS k₁ ctx.hρ_pos ctx.hr_in ctx.hr_out ctx.hdir
          (by linarith [hN_in.2]) hN_in ⟨fun _ => by rw [h1]; ring, fun hm1 => by linarith⟩
          (hγ_cont.mono (Icc_subset_Icc_right hs_ex_le))
          (hγ_proj _ ⟨by linarith [hN_in.2], hs_ex_le⟩)
          (fun t ht => (hinside_ok t ⟨ht.1, ht.2.le.trans hs_ex_le⟩
            (by rw [h1]; exact ⟨by linarith [hN_in.1, ht.1], by linarith [ht.2]⟩)).1)
      · have hm1 : dir = -1 := ctx.hdir.resolve_left h1
        exact otherHalf_lemmaB_exit_outside_band ctx.hS k₁ ctx.hρ_pos ctx.hr_in ctx.hr_out ctx.hdir
          (by linarith [hN_in.1]) hN_in ⟨fun h1' => absurd h1' h1, fun _ => by rw [hm1]; ring⟩
          (hγ_cont.mono (Icc_subset_Icc_right hs_ex_le))
          (hγ_proj _ ⟨by linarith [hN_in.1], hs_ex_le⟩)
          (fun t ht => (hinside_ok t ⟨ht.1, ht.2.le.trans hs_ex_le⟩
            (by rw [hm1]; exact ⟨by linarith [ht.2], by linarith [hN_in.2, ht.1]⟩)).1)
      · rw [hγ_0]; exact hPN.1.2.2 hN_in
    exact otherHalf_lemmaB_no_reentry ctx hPref hs_ex.1 hs_ex.2 hs_bad.2 hge_end hγ_cont hγ_proj
      hs_exit_out hbad_E
  have hseg_good : ∀ s ∈ Icc (0:ℝ) Δφ,
      OtherHalfLemmaBArcGood r_in r_out φ_a φ_b u g k₁ ρstar (φ_grid N + dir * s) (γ_N s) :=
    fun s hs => ⟨hγ_proj s hs, hinside_ok s hs, houtside_ok s hs⟩
  let p_next := γ_N Δφ
  have hφ_next_eq : φ_grid N + dir * Δφ = φ_grid (N + 1) := by
    dsimp [φ_grid, otherHalfLemmaBPhiGrid, Δφ]; push_cast; ring
  have hArc_next : OtherHalfLemmaBArcGood r_in r_out φ_a φ_b u g k₁ ρstar (φ_grid (N + 1)) p_next := by
    have h1 := hseg_good Δφ ⟨hΔφ_pos.le, le_rfl⟩; rwa [hφ_next_eq] at h1
  have hnext_far : Real.pi ≤ |φ_grid (N + 1) - φ₁| := by
    dsimp [φ_grid, otherHalfLemmaBPhiGrid]
    rcases ctx.hdir with h1 | h1 <;> rw [h1]
    · have hnn : 0 ≤ 1 * ((N + 1 : ℕ) : ℝ) * otherHalfLemmaBDPhi ρstar := by positivity
      rw [abs_of_pos (by linarith)]; linarith
    · have hnn : 0 ≤ ((N + 1 : ℕ) : ℝ) * otherHalfLemmaBDPhi ρstar := by positivity
      rw [abs_of_neg (by linarith)]; linarith
  obtain ⟨f_next, hf_next⟩ := otherHalf_lemmaB_mk_local_graph ctx p_next (φ_grid (N + 1)) hArc_next.1 (by
    by_cases hin : φ_grid (N + 1) ∈ Ioo φ_a φ_b
    · exact Or.inl ⟨hin, hnext_far, hArc_next.2.1 hin⟩
    · exact Or.inr (hArc_next.2.2 hin))
  classical
  let p' : ℕ → barrierRegularLocus Q := fun j => if j ≤ N then p j else p_next
  let f' : ℕ → ℂ → barrierRegularLocus Q := fun j => if j ≤ N then f j else f_next
  refine ⟨p', f', ⟨?_, ?_, ?_, ?_⟩, fun j hj => ⟨by simp only [p', hj, ↓reduceIte], by simp only [f', hj, ↓reduceIte]⟩⟩
  · simp only [p', Nat.zero_le N, ↓reduceIte]; exact hPref.1
  · intro j hj
    by_cases hjN : j ≤ N
    · simp only [p', f', hjN, ↓reduceIte]; exact hPref.2.1 j hjN
    · have hjeq : j = N + 1 := by omega
      have hnot : ¬ (N + 1 ≤ N) := by omega
      subst hjeq
      simp only [p', f', hnot, ↓reduceIte]; exact ⟨hArc_next, hf_next⟩
  · intro j hj
    by_cases hjN : j < N
    · have h1 : j + 1 ≤ N := by omega
      have h2 : j ≤ N := by omega
      simp only [p', f', h1, h2, ↓reduceIte]; exact hPref.2.2.1 j hjN
    · have hjeq : j = N := by omega
      have hnot : ¬ (N + 1 ≤ N) := by omega
      simp only [hjeq, p', f', hnot, le_rfl, ↓reduceIte]
      dsimp [p_next, γ_N, otherHalfLemmaBZGrid]; rw [hφ_next_eq]
  · intro j hj s hs
    by_cases hjN : j < N
    · have h1 : j ≤ N := by omega
      simp only [f', h1, ↓reduceIte]; exact hPref.2.2.2 j hjN s hs
    · have hjeq : j = N := by omega
      simp only [hjeq, f', le_rfl, ↓reduceIte]; exact hseg_good s hs

/-! ### 3. Main spiral contradiction (`otherHalf_lemmaB_spiral_contradiction`) -/

/-- **Lemma B Steps 4–5 (unified signed spiral contradiction, E-free and unconditional on `T_I`).**
Any interior point `p₀ : barrierRegularLocus Q` lying in sub-band `R_{k₁}` at
`(ρ*, φ₁ + dir * π, t₀)` (`dir ∈ {+1, -1}`) yields `False`. -/
theorem otherHalf_lemmaB_spiral_contradiction
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (continuousY : Continuous Y)
    (properY : ∀ K : Set (Fin 3 → ℝ), IsCompact K → IsCompact (Y ⁻¹' K))
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {δb : 𝔼 → ℝ} {hδ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ δb}
    {U : TopologicalSpace.Opens 𝔼} {hU : ∀ x : 𝔼, x ∈ U ↔ 0 < δb x}
    (flat : ∃ C ρ : ℝ, 0 < ρ ∧ ∀ x : 𝔼, δb x = 1 → ∀ w : 𝔼, ‖w‖ ≤ ρ → 1 - C * ‖w‖ ^ 4 ≤ δb (x + w))
    {γU : freeLoop U} (hγ : IsSmoothEmbeddedLoop (E := 𝔼) γU)
    {q : C(closedDisk, U)}
    (hq : IsMorreyDisk (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) hδ U hU) γU q)
    {Q : ℂ → U} (hQ : SmoothDiskExtension (E := 𝔼) q Q)
    (core : ∀ z ∈ closedBall (0:ℂ) 1, δb (Q z) = 1)
    (harmonic : ∀ z ∈ ball (0:ℂ) 1, HarmonicAt (fun w => (Q w : 𝔼)) z)
    (hReg : (barrierRegularLocus Q : Set ℂ) = ball (0:ℂ) 1)
    {m : ℕ} {r_in r_out φ_a φ_b : ℝ} {u : ℝ × ℝ → ℝ} {g : Fin m → ℝ × ℝ → ℝ}
    (hS : OtherHalfOrderedSheets r_in r_out φ_a φ_b u g)
    (hU_on_Y : ∀ x ∈ Icc r_in r_out ×ˢ Icc φ_a (φ_b + 2 * Real.pi),
      ∃ qm : M, Y qm = otherHalfBandMap (x.1, x.2, u x))
    (hG_on_Y : ∀ l : Fin m, ∀ x ∈ otherHalfBandStrip r_in r_out φ_a φ_b,
      ∃ qm : M, Y qm = otherHalfBandMap (x.1, x.2, g l x))
    (avoidY : ∀ z ∈ ball (0:ℂ) 1, ∀ qm : M, (Q z : 𝔼) ≠ coordinateToEuclidean (Y qm))
    {k₁ k₂ : Fin (m + 1)} (hk_ne : k₁ ≠ k₂)
    {ρstar φ₁ φ₂ : ℝ} (hρ_pos : 0 < ρstar)
    (hr_in : r_in ≤ ρstar / 4) (hr_out : 3 * ρstar / 2 ≤ r_out)
    (hφ₁_in : φ_a + 4 * Real.pi ≤ φ₁ ∧ φ₁ ≤ φ_b - 4 * Real.pi)
    (hφ₂_in : φ_a + 4 * Real.pi ≤ φ₂ ∧ φ₂ ≤ φ_b - 4 * Real.pi)
    (hγ_cover : ∀ θ : loopCircle,
      ‖otherHalfStep2Proj (γU θ : 𝔼)‖ < 3 * ρstar / 4 ∨
      9 * ρstar / 8 < ‖otherHalfStep2Proj (γU θ : 𝔼)‖ ∨
      (γU θ : 𝔼) ∈ otherHalfLemmaBSubWedge r_in r_out φ_a φ_b u g k₁ ρstar φ₁ ∨
      (γU θ : 𝔼) ∈ otherHalfLemmaBSubWedge r_in r_out φ_a φ_b u g k₂ ρstar φ₂)
    (hbd_rho : ∀ w ∈ sphere (0:ℂ) 1, ‖otherHalfStep2Proj (Q w : 𝔼)‖ = ρstar →
      (Q w : 𝔼) ∈ otherHalfLemmaBSubWedge r_in r_out φ_a φ_b u g k₁ ρstar φ₁ ∨
      (Q w : 𝔼) ∈ otherHalfLemmaBSubWedge r_in r_out φ_a φ_b u g k₂ ρstar φ₂)
    {V_s c_s : SurfaceEuclideanSpace} {H : ℝ} (hH_pos : 0 < H)
    (hH_le : H ≤ otherHalfLemmaBHMax ρstar)
    (hV_unit : ‖V_s‖ = 1) (hV_tilt : ‖verticalUnit - V_s‖ ≤ otherHalfLemmaBTiltMax)
    (hSlab : ∀ z ∈ ball (0:ℂ) 1, |⟪V_s, (Q z : 𝔼) - c_s⟫| ≤ H)
    {dir : ℝ} (hdir : dir = 1 ∨ dir = -1)
    (p₀ : barrierRegularLocus Q)
    (hp₀_sub : (ρstar, φ₁ + dir * Real.pi, (Q p₀ : 𝔼) 2) ∈
      otherHalfSubBandCoord r_in r_out φ_a φ_b u g k₁)
    (hp₀_map : (Q p₀ : 𝔼) =
      coordinateToEuclidean (otherHalfBandMap (ρstar, φ₁ + dir * Real.pi, (Q p₀ : 𝔼) 2))) :
    False := by
  let ctx : OtherHalfLemmaBHyp Y hδ U hU γU q Q r_in r_out φ_a φ_b u g k₁ k₂ ρstar φ₁ φ₂ V_s c_s H dir :=
    ⟨continuousY, properY, regular, minimal, flat, hγ, hq, hQ, core, harmonic, hReg, hS,
     hU_on_Y, hG_on_Y, avoidY, hk_ne, hρ_pos, hr_in, hr_out, hφ₁_in, hφ₂_in, hγ_cover,
     hbd_rho, hH_pos, hH_le, hV_unit, hV_tilt, hSlab, hdir⟩
  set K_turn := otherHalfLemmaBKTurn ρstar
  let z_grid := otherHalfLemmaBZGrid ρstar φ₁ dir
  let E1_E : Set 𝔼 := coordinateToEuclidean '' otherHalfBandSpace r_in r_out φ_a φ_b u
  have hE1_open : IsOpen E1_E :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toHomeomorph.isOpenMap _ hS.band.space_isOpen
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hrG_pos : 0 < otherHalfLemmaBRg ρstar := otherHalfLemmaBRg_pos hρ_pos
  have hK_pos : (0 : ℝ) < (K_turn : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 16) (otherHalfLemmaBKTurn_ge16 ρstar))
  have hp0_proj : spatialGraphProjection 0 1 (regularLocusCartesian Q p₀) = z_grid 0 := by
    have h1 : otherHalfStep2Proj (Q p₀ : 𝔼) = z_grid 0 := by
      rw [hp₀_map]; change spatialGraphProjection 0 1 (surfaceCartesianEquiv (coordinateToEuclidean (otherHalfBandMap _))) = _
      rw [surfaceCartesian_toEuclidean, spatialGraphProjection_otherHalfBandMap]
      dsimp [z_grid, otherHalfLemmaBZGrid, otherHalfLemmaBZArc, otherHalfLemmaBPhiGrid]; simp
    exact h1
  have hφ0_in : otherHalfLemmaBPhiGrid ρstar φ₁ dir 0 ∈ Ioo φ_a φ_b := by
    dsimp [otherHalfLemmaBPhiGrid]
    rcases hdir with rfl | rfl <;> simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero] <;>
      constructor <;> linarith [hφ₁_in.1, hφ₁_in.2]
  have hφ0_far : Real.pi ≤ |otherHalfLemmaBPhiGrid ρstar φ₁ dir 0 - φ₁| := by
    dsimp [otherHalfLemmaBPhiGrid]; rcases hdir with rfl | rfl <;> simp [abs_of_pos hpi_pos]
  obtain ⟨f₀, hf₀⟩ := otherHalf_lemmaB_mk_local_graph ctx p₀ (otherHalfLemmaBPhiGrid ρstar φ₁ dir 0) hp0_proj
    (Or.inl ⟨hφ0_in, hφ0_far, by simpa [otherHalfLemmaBPhiGrid] using hp₀_sub,
      by simpa [otherHalfLemmaBPhiGrid] using hp₀_map⟩)
  let BaseData : {d : (ℕ → barrierRegularLocus Q) × (ℕ → ℂ → barrierRegularLocus Q) //
      OtherHalfLemmaBPrefix r_in r_out φ_a φ_b u g k₁ ρstar φ₁ dir p₀ 0 d.1 d.2} :=
    ⟨(fun _ => p₀, fun _ => f₀), ⟨rfl, fun j hj => by
      have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj; subst hj0
      refine ⟨⟨hp0_proj, fun _ => ⟨by simpa [otherHalfLemmaBPhiGrid] using hp₀_sub,
        by simpa [otherHalfLemmaBPhiGrid] using hp₀_map⟩, fun h => absurd hφ0_in h⟩, hf₀⟩,
      fun _ h => by omega, fun _ h => by omega⟩⟩
  let nextData : ∀ N,
      {d : (ℕ → barrierRegularLocus Q) × (ℕ → ℂ → barrierRegularLocus Q) //
        OtherHalfLemmaBPrefix r_in r_out φ_a φ_b u g k₁ ρstar φ₁ dir p₀ N d.1 d.2} →
      {d : (ℕ → barrierRegularLocus Q) × (ℕ → ℂ → barrierRegularLocus Q) //
        OtherHalfLemmaBPrefix r_in r_out φ_a φ_b u g k₁ ρstar φ₁ dir p₀ (N + 1) d.1 d.2} :=
    fun _ d =>
      let h := otherHalf_lemmaB_step_extend ctx d.2
      ⟨(Classical.choose h, Classical.choose (Classical.choose_spec h)),
        (Classical.choose_spec (Classical.choose_spec h)).1⟩
  let seqData : ∀ N,
      {d : (ℕ → barrierRegularLocus Q) × (ℕ → ℂ → barrierRegularLocus Q) //
        OtherHalfLemmaBPrefix r_in r_out φ_a φ_b u g k₁ ρstar φ₁ dir p₀ N d.1 d.2} :=
    fun N => Nat.rec BaseData nextData N
  have hcoh : ∀ {M₀ N : ℕ}, M₀ ≤ N → ∀ j ≤ M₀,
      (seqData N).1.1 j = (seqData M₀).1.1 j ∧ (seqData N).1.2 j = (seqData M₀).1.2 j := by
    intro M₀ N hMN
    induction hMN with
    | refl => intro j _; exact ⟨rfl, rfl⟩
    | @step k hMk ih =>
      intro j hj
      have hspec := (Classical.choose_spec (Classical.choose_spec
        (otherHalf_lemmaB_step_extend ctx (seqData k).2))).2 j (hj.trans hMk)
      exact ⟨hspec.1.trans (ih j hj).1, hspec.2.trans (ih j hj).2⟩
  let w_pt : ℕ → barrierRegularLocus Q := fun k => (seqData (k * K_turn)).1.1 (k * K_turn)
  have hw_proj : ∀ k : ℕ, spatialGraphProjection 0 1 (regularLocusCartesian Q (w_pt k)) = z_grid 0 := by
    intro k
    have hz_eq : z_grid (k * K_turn) = z_grid 0 := by
      induction k with
      | zero => simp
      | succ t iht =>
        have hzt : z_grid (t * K_turn + K_turn) = z_grid (t * K_turn) :=
          otherHalfLemmaBZGrid_turn hdir ρstar φ₁ (t * K_turn)
        rw [show (t + 1) * K_turn = t * K_turn + K_turn by ring, hzt, iht]
    have h1 := ((seqData (k * K_turn)).2.2.1 (k * K_turn) le_rfl).1.1
    exact h1.trans hz_eq
  have hw_strict : ∀ k : ℕ,
      (dir = 1 → (Q (w_pt (k + 1)) : 𝔼) 2 < (Q (w_pt k) : 𝔼) 2) ∧
      (dir = -1 → (Q (w_pt k) : 𝔼) 2 < (Q (w_pt (k + 1)) : 𝔼) 2) := by
    intro k
    let N := (k + 1) * K_turn
    have hKN : K_turn ≤ N := Nat.le_mul_of_pos_left K_turn (Nat.succ_pos k)
    have hsub : k * K_turn ≤ N - K_turn := by dsimp [N]; rw [Nat.succ_mul]; omega
    have hR1 := otherHalf_lemmaB_r1_chain_order ctx (seqData N).2 hKN (k * K_turn) hsub
      (z_grid (k * K_turn)) (mem_closedBall_self (by positivity))
    have hf_k : (seqData N).1.2 (k * K_turn) (z_grid (k * K_turn)) = w_pt k := by
      have h1 := ((seqData N).2.2.1 (k * K_turn) (by dsimp [N]; rw [Nat.succ_mul]; omega)).2.1
      have h2 := (hcoh (show k * K_turn ≤ N by dsimp [N]; rw [Nat.succ_mul]; omega) (k * K_turn) le_rfl).1
      exact h1.trans h2
    have hf_k1 : (seqData N).1.2 (k * K_turn + K_turn) (z_grid (k * K_turn)) = w_pt (k + 1) := by
      have hzt : z_grid (k * K_turn + K_turn) = z_grid (k * K_turn) :=
        otherHalfLemmaBZGrid_turn hdir ρstar φ₁ (k * K_turn)
      rw [← hzt]
      have heqN : k * K_turn + K_turn = N := by dsimp [N]; ring
      rw [heqN]
      exact ((seqData N).2.2.1 N le_rfl).2.1
    rw [hf_k, hf_k1] at hR1
    exact hR1
  -- Extract cluster point `w_inf ∈ ball 0 1` outside `E1_E` and apply `LocallyInjectiveAt`.
  obtain ⟨w_inf, hw_inf_cl, ψ, hψ_mono, hψ_tend⟩ :=
    (isCompact_closedBall (0:ℂ) 1).tendsto_subseq (x := fun k => (w_pt k).1)
      (fun k => ball_subset_closedBall (hReg ▸ (w_pt k).2))
  obtain ⟨K_out, hK_out⟩ : ∃ K_out : ℕ, ∀ k ≥ K_out, otherHalfLemmaBPhiGrid ρstar φ₁ dir (k * K_turn) ∉ Ioo φ_a φ_b := by
    refine ⟨Nat.ceil ((φ_b - φ_a) / (2 * Real.pi)) + 2, fun k hk => ?_⟩
    have hφ_val : otherHalfLemmaBPhiGrid ρstar φ₁ dir (k * K_turn) =
        (φ₁ + dir * Real.pi) + dir * (2 * Real.pi * (k : ℝ)) := by
      have hK_ne : (otherHalfLemmaBKTurn ρstar : ℝ) ≠ 0 := hK_pos.ne'
      dsimp only [otherHalfLemmaBPhiGrid, otherHalfLemmaBDPhi, K_turn]
      push_cast; field_simp [hK_ne]
    have hkR : (φ_b - φ_a) / (2 * Real.pi) + 2 ≤ (k : ℝ) := by
      have h1 : (φ_b - φ_a) / (2 * Real.pi) ≤ (Nat.ceil ((φ_b - φ_a) / (2 * Real.pi)) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil ((φ_b - φ_a) / (2 * Real.pi)) : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hmul := mul_le_mul_of_nonneg_left hkR (by positivity : (0:ℝ) ≤ 2 * Real.pi)
    field_simp [(by positivity : (2 * Real.pi : ℝ) ≠ 0)] at hmul
    rw [hφ_val]
    rcases hdir with rfl | rfl
    · intro hmem; linarith [hmem.2, hφ₁_in.1, hpi_pos]
    · intro hmem; linarith [hmem.1, hφ₁_in.2, hpi_pos]
  have hQ_cont_cl : ContinuousOn (fun z : ℂ => (Q z : 𝔼)) (closedBall (0:ℂ) 1) := by
    obtain ⟨_, O, _, subO, smoothQ⟩ := hQ
    exact ((contMDiff_subtype_val.comp_contMDiffOn smoothQ).continuousOn).mono subO
  have hQ_tend : Tendsto (fun n => (Q (w_pt (ψ n)) : 𝔼)) atTop (𝓝 (Q w_inf : 𝔼)) :=
    (hQ_cont_cl w_inf hw_inf_cl).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hψ_tend
        (Filter.Eventually.of_forall fun n => ball_subset_closedBall (hReg ▸ (w_pt (ψ n)).2)))
  have hw_inf_notE : (Q w_inf : 𝔼) ∉ E1_E := by
    intro hE
    have hev1 := hQ_tend.eventually (hE1_open.mem_nhds hE)
    have hev2 : ∀ᶠ n in atTop, K_out ≤ ψ n := hψ_mono.tendsto_atTop.eventually (eventually_ge_atTop K_out)
    obtain ⟨n, hnE, hnK⟩ := (hev1.and hev2).exists
    exact ((seqData (ψ n * K_turn)).2.2.1 _ le_rfl).1.2.2 (hK_out (ψ n) hnK) hnE
  have hw_inf_proj : otherHalfStep2Proj (Q w_inf : 𝔼) = z_grid 0 := by
    have h1 : Tendsto (fun n => otherHalfStep2Proj (Q (w_pt (ψ n)) : 𝔼)) atTop
        (𝓝 (otherHalfStep2Proj (Q w_inf : 𝔼))) :=
      (otherHalfStep2Proj.continuous.tendsto _).comp hQ_tend
    have hconst : (fun n => otherHalfStep2Proj (Q (w_pt (ψ n)) : 𝔼)) = fun _ => z_grid 0 := by
      funext n; exact hw_proj (ψ n)
    rw [hconst] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hw_inf_ball : w_inf ∈ ball (0:ℂ) 1 := by
    have hle : ‖w_inf‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hw_inf_cl
    rw [mem_ball, dist_zero_right]
    refine lt_of_le_of_ne hle fun hsp => ?_
    have hsp' : w_inf ∈ sphere (0:ℂ) 1 := by rwa [mem_sphere, dist_zero_right]
    have hnorm : ‖otherHalfStep2Proj (Q w_inf : 𝔼)‖ = ρstar := by
      rw [hw_inf_proj]
      exact otherHalfLemmaBZArc_norm hρ_pos _
    rcases hbd_rho w_inf hsp' hnorm with hW1 | hW2
    · rcases hW1 with ⟨P, ⟨p, ⟨hpk, _, _⟩, rfl⟩, hEq⟩
      exact hw_inf_notE ⟨otherHalfBandMap p, ⟨p, hS.coord_subset k₁ hpk, rfl⟩, hEq⟩
    · rcases hW2 with ⟨P, ⟨p, ⟨hpk, _, _⟩, rfl⟩, hEq⟩
      exact hw_inf_notE ⟨otherHalfBandMap p, ⟨p, hS.coord_subset k₂ hpk, rfl⟩, hEq⟩
  let p_inf : barrierRegularLocus Q :=
    ⟨w_inf, show w_inf ∈ (barrierRegularLocus Q : Set ℂ) by rw [hReg]; exact hw_inf_ball⟩
  obtain ⟨f_inf, hf_inf⟩ := otherHalf_lemmaB_mk_local_graph ctx p_inf
    (otherHalfLemmaBPhiGrid ρstar φ₁ dir 0) hw_inf_proj (Or.inr hw_inf_notE)
  obtain ⟨O_inj, hO_nhds, hO_inj⟩ := (hf_inf.2 (z_grid 0) (mem_ball_self hrG_pos)).2.2.2.2.1
  have hO_nhds' : O_inj ∈ 𝓝 p_inf := by
    change O_inj ∈ 𝓝 (f_inf (otherHalfLemmaBZArc ρstar (otherHalfLemmaBPhiGrid ρstar φ₁ dir 0))) at hO_nhds
    rwa [hf_inf.1] at hO_nhds
  have hw_pt_tend : Tendsto (fun n => w_pt (ψ n)) atTop (𝓝 p_inf) := tendsto_subtype_rng.mpr hψ_tend
  obtain ⟨N_inj, hN_inj⟩ := eventually_atTop.mp (hw_pt_tend.eventually hO_nhds')
  have heq_pts : w_pt (ψ N_inj) = w_pt (ψ (N_inj + 1)) :=
    hO_inj (hN_inj N_inj le_rfl) (hN_inj (N_inj + 1) (Nat.le_succ _))
      ((hw_proj (ψ N_inj)).trans (hw_proj (ψ (N_inj + 1))).symm)
  have hlt_sub : ∀ {a b : ℕ}, a < b →
      (dir = 1 → (Q (w_pt b) : 𝔼) 2 < (Q (w_pt a) : 𝔼) 2) ∧
      (dir = -1 → (Q (w_pt a) : 𝔼) 2 < (Q (w_pt b) : 𝔼) 2) := by
    intro a b hab
    induction hab with
    | refl => exact hw_strict a
    | @step m _ ih =>
      have hs := hw_strict m
      exact ⟨fun h1 => (hs.1 h1).trans (ih.1 h1), fun h1 => (ih.2 h1).trans (hs.2 h1)⟩
  have hcontra := hlt_sub (hψ_mono (Nat.lt_succ_self N_inj))
  rcases hdir with h1 | h1
  · have := hcontra.1 h1; rw [heq_pts] at this; exact lt_irrefl _ this
  · have := hcontra.2 h1; rw [heq_pts] at this; exact lt_irrefl _ this

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.otherHalf_lemmaB_spiral_contradiction
