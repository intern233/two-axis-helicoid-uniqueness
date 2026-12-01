import TwoAxisHelicoid.CM1PushoffNodalCore
import TwoAxisHelicoid.CM1PushoffLoopCore

/-!
# CM I Prop I.0.16 `(NBA)` Core: Loop Minimum Principle & Nodal Path Thickening

Provides the two planar complex-analysis / topology engines for the harmonic minimum-principle
discharge of `(NBA)` (`TwoAxisHelicoid.CM1PropI016NBA`):

1. `cm1_loop_minp_single_crossing_contradiction`: for ANY (not necessarily simple) continuous
   `1`-periodic loop `γ : ℝ → ℂ` inside `ball (0 : ℂ) 1` on which a nonconstant harmonic function
   `f` satisfies `m ≤ f (γ t)`, if `γ` crosses a local `C¹` chart `ξ` cleanly once along the
   imaginary axis `s ↦ ξ (s * I)` and both sides `ξ (±ε)` escape inside `ball (0 : ℂ) 1 \ range γ`
   to points where `f < m`, we obtain a contradiction via the Möbius quotient degree `0 = -1`
   (zero Jordan curves or Schoenflies extraction needed!).
2. `cm1_nodal_component_path_in_interior`: given a closed topological disk `closure U ≃ₜ closedBall 0 1`
   and two interior points `a, b ∈ U` in the same connected component of `{m ∈ closure U | Y m 0 = x_P}`,
   thickening by `δ > 0` and pulling radially inward off `frontier U` yields a genuine continuous
   `Path a b` staying completely inside the open disk `U` with `x_P - δ < Y (σ t) 0 < x_P + δ`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Function Filter Metric Topology InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace

/-! ### 1. Escape to `2 : ℂ` off `range γ` from harmonic minimum principle -/

/-- Any point `z ∈ ball (0 : ℂ) 1 \ range γ` joined inside `ball (0 : ℂ) 1 \ range γ` to a point
`w ∈ ball (0 : ℂ) 1` with `f w < m` (where `f` is nonconstant harmonic on `ball 0 1` and `m ≤ f`
on `range γ ⊆ ball 0 1`) is joined inside `(range γ)ᶜ` to `2 : ℂ`. -/
private lemma cm1_loop_minp_escape_to_two
    {f : ℂ → ℝ} (hf : HarmonicOnNhd f (ball (0 : ℂ) 1))
    {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1) (hnc : fderiv ℝ f z₀ ≠ 0)
    {γ : ℝ → ℂ} (hγ_cont : Continuous γ) (hγ_per : ∀ t, γ (t + 1) = γ t)
    (hγ_ball : ∀ t, γ t ∈ ball (0 : ℂ) 1)
    {m : ℝ} (hγ_ge : ∀ t, m ≤ f (γ t))
    {z w : ℂ} (hfw : f w < m)
    (hjoin : JoinedIn (ball (0 : ℂ) 1 \ range γ) z w) :
    JoinedIn (range γ)ᶜ z (2 : ℂ) := by
  have hrange_eq : range γ = γ '' Icc (0 : ℝ) 1 := by
    ext p; constructor
    · rintro ⟨t, rfl⟩
      let k : ℤ := ⌊t⌋
      refine ⟨t - (k : ℝ), ⟨by linarith [Int.floor_le t], by linarith [Int.lt_floor_add_one t]⟩, ?_⟩
      have hp : Function.Periodic γ 1 := hγ_per
      simpa only [mul_one, sub_add_cancel] using (hp.int_mul k (t - (k : ℝ))).symm
    · rintro ⟨t, -, rfl⟩; exact ⟨t, rfl⟩
  have hrange_comp : IsCompact (range γ) := by
    rw [hrange_eq]; exact isCompact_Icc.image hγ_cont
  have hrange_closed : IsClosed (range γ) := hrange_comp.isClosed
  have hrange_open : IsOpen (range γ)ᶜ := hrange_closed.isOpen_compl
  -- Compact `range γ ⊆ ball 0 1` lies inside `closedBall 0 r_γ` for some `r_γ ∈ (0, 1)`.
  have hr_ex : ∃ r_γ : ℝ, 0 < r_γ ∧ r_γ < 1 ∧ range γ ⊆ closedBall (0 : ℂ) r_γ := by
    obtain ⟨t_max, ht_mem, hmax⟩ := hrange_comp.exists_isMaxOn ⟨γ 0, ⟨0, rfl⟩⟩ continuous_norm.continuousOn
    obtain ⟨t₀, rfl⟩ := ht_mem
    have hlt1 : ‖γ t₀‖ < 1 := mem_ball_zero_iff.mp (hγ_ball t₀)
    let r_γ : ℝ := (max ‖γ t₀‖ (1 / 2) + 1) / 2
    refine ⟨r_γ, by dsimp [r_γ]; linarith [le_max_right ‖γ t₀‖ (1 / 2)],
      by dsimp [r_γ]; linarith [max_lt hlt1 (by norm_num : (1 / 2 : ℝ) < 1)], fun p hp => ?_⟩
    rw [mem_closedBall_zero_iff]
    have hle : ‖p‖ ≤ ‖γ t₀‖ := isMaxOn_iff.mp hmax p hp
    dsimp only [r_γ]
    linarith [le_max_left ‖γ t₀‖ (1 / 2), max_lt hlt1 (by norm_num : (1 / 2 : ℝ) < 1)]
  obtain ⟨r_γ, hr_pos, hr_lt1, hrange_sub⟩ := hr_ex
  -- `w ∈ (range γ)ᶜ`, so `W := connectedComponentIn (range γ)ᶜ w` is open and path-connected.
  have hw_compl : w ∈ (range γ)ᶜ := (hjoin.target_mem).2
  let W : Set ℂ := connectedComponentIn (range γ)ᶜ w
  have hW_open : IsOpen W := hrange_open.connectedComponentIn
  -- Show `W` cannot stay inside `closedBall (0 : ℂ) r_γ`, else harmonic min principle gives `m < f w`!
  have hW_escapes : ∃ p ∈ W, r_γ < ‖p‖ := by
    by_contra hall
    push Not at hall
    have hW_sub_cb : W ⊆ closedBall (0 : ℂ) r_γ := fun p hp => mem_closedBall_zero_iff.mpr (hall p hp)
    have hcl_sub_cb : closure W ⊆ closedBall (0 : ℂ) r_γ :=
      closure_minimal hW_sub_cb isClosed_closedBall
    have hcl_sub_ball : closure W ⊆ ball (0 : ℂ) 1 :=
      hcl_sub_cb.trans (closedBall_subset_ball hr_lt1)
    have hcl_comp : IsCompact (closure W) :=
      (isCompact_closedBall (0 : ℂ) r_γ).of_isClosed_subset isClosed_closure hcl_sub_cb
    have hfr_sub : frontier W ⊆ range γ := by
      intro p ⟨hp_cl, hp_notint⟩
      rw [hW_open.interior_eq] at hp_notint
      by_contra hp_notγ
      have hp_comp_open : IsOpen (connectedComponentIn (range γ)ᶜ p) := hrange_open.connectedComponentIn
      have hp_mem : p ∈ connectedComponentIn (range γ)ᶜ p := mem_connectedComponentIn hp_notγ
      obtain ⟨q, hq_comp, hq_W⟩ := mem_closure_iff.mp hp_cl _ hp_comp_open hp_mem
      have hEq : connectedComponentIn (range γ)ᶜ p = W :=
        (connectedComponentIn_eq hq_comp).trans (connectedComponentIn_eq hq_W).symm
      exact hp_notint (hEq ▸ hp_mem)
    have hgt := cm1_harmonic_gt_of_frontier_ge hf hz₀ hnc hW_open hcl_comp hcl_sub_ball
      (fun p hp => by obtain ⟨t, rfl⟩ := hfr_sub hp; exact hγ_ge t) w (mem_connectedComponentIn hw_compl)
    linarith
  obtain ⟨p, hp_W, hp_rad⟩ := hW_escapes
  -- Join `w` to `p` in `(range γ)ᶜ` (since `W` is an open connected set in `ℂ`, hence path-connected).
  have hjoin_wp : JoinedIn (range γ)ᶜ w p := by
    have hpc : IsPathConnected W := hW_open.isConnected_iff_isPathConnected.mp
      ⟨⟨w, mem_connectedComponentIn hw_compl⟩, isPreconnected_connectedComponentIn⟩
    exact (hpc.joinedIn w (mem_connectedComponentIn hw_compl) p hp_W).mono (connectedComponentIn_subset _ _)
  -- Join `p` to `2 : ℂ` inside `{u : ℂ | r_γ < ‖u‖} ⊆ (range γ)ᶜ`!
  have houter_sub : {u : ℂ | r_γ < ‖u‖} ⊆ (range γ)ᶜ := fun u hu hmem => by
    have hlt : r_γ < ‖u‖ := hu
    have hle := mem_closedBall_zero_iff.mp (hrange_sub hmem)
    linarith only [hlt, hle]
  have hjoin_p2 : JoinedIn (range γ)ᶜ p (2 : ℂ) := by
    let p_out : ℂ := (2 / ‖p‖ : ℝ) • p
    have hp_norm_pos : 0 < ‖p‖ := hr_pos.trans hp_rad
    have hnorm_pout : ‖p_out‖ = 2 := by
      dsimp only [p_out]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp [hp_norm_pos.ne']
    -- Step A: radial segment from `p` to `p_out` stays in `{r_γ < ‖·‖}`.
    have hrad_join : JoinedIn {u : ℂ | r_γ < ‖u‖} p p_out := by
      refine ⟨{ toFun := fun t => (1 + (t : ℝ) * (2 / ‖p‖ - 1)) • p
                continuous_toFun := ((continuous_const.add (continuous_subtype_val.mul continuous_const)).smul continuous_const)
                source' := by simp
                target' := by simp [p_out] }, fun t => ?_⟩
      show r_γ < ‖(1 + (t : ℝ) * (2 / ‖p‖ - 1)) • p‖
      have hc : 0 < 1 + (t : ℝ) * (2 / ‖p‖ - 1) := by
        have ht0 : (0 : ℝ) ≤ t := t.2.1; have ht1 : (t : ℝ) ≤ 1 := t.2.2
        have hpos2 : 0 < 2 / ‖p‖ := by positivity
        have heq : 1 + (t : ℝ) * (2 / ‖p‖ - 1) = (1 - (t : ℝ)) + (t : ℝ) * (2 / ‖p‖) := by ring
        rw [heq]
        by_cases ht_eq : (t : ℝ) = 0
        · rw [ht_eq]; norm_num
        · have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne ht0 (Ne.symm ht_eq)
          nlinarith only [ht_pos, ht1, hpos2]
      rw [norm_smul, Real.norm_of_nonneg hc.le]
      have hmul : (1 + (t : ℝ) * (2 / ‖p‖ - 1)) * ‖p‖ = (1 - (t : ℝ)) * ‖p‖ + (t : ℝ) * 2 := by
        field_simp [hp_norm_pos.ne']; ring
      rw [hmul]
      have ht0 : (0 : ℝ) ≤ t := t.2.1; have ht1 : (t : ℝ) ≤ 1 := t.2.2
      have hdiff : (1 - (t : ℝ)) * ‖p‖ + (t : ℝ) * 2 - r_γ =
          (1 - (t : ℝ)) * (‖p‖ - r_γ) + (t : ℝ) * (2 - r_γ) := by ring
      by_cases ht_eq : (t : ℝ) = 0
      · rw [ht_eq]; linarith only [hp_rad]
      · have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne ht0 (Ne.symm ht_eq)
        nlinarith only [ht_pos, ht1, hp_rad, hr_lt1, hdiff]
    -- Step B: circular arc of radius `2` from `p_out` to `2` stays in `{‖·‖ = 2} ⊆ {r_γ < ‖·‖}`.
    have harc_join : JoinedIn {u : ℂ | r_γ < ‖u‖} p_out (2 : ℂ) := by
      let θ := Complex.arg p_out
      refine ⟨{ toFun := fun t => (2 : ℂ) * Complex.exp ((((1 - (t : ℝ)) * θ : ℝ) : ℂ) * I)
                continuous_toFun := continuous_const.mul
                  (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
                    ((continuous_const.sub continuous_subtype_val).mul continuous_const)).mul continuous_const))
                source' := by
                  simp only [Set.Icc.coe_zero, sub_zero, one_mul]
                  have hpol := Complex.norm_mul_exp_arg_mul_I p_out
                  rwa [hnorm_pout] at hpol
                target' := by simp }, fun t => ?_⟩
      show r_γ < ‖(2 : ℂ) * Complex.exp ((((1 - (t : ℝ)) * θ : ℝ) : ℂ) * I)‖
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_ofNat]; linarith
    exact (hrad_join.trans harc_join).mono houter_sub
  exact ((hjoin.mono (fun _ h => h.2)).trans hjoin_wp).trans hjoin_p2

/-! ### 2. Ideal Möbius ratio sign checks for `(-ε + s * I) / (ε + s * I)` -/

private lemma cm1_mobius_posI_props {ε s : ℝ} (hε : 0 < ε) :
    ((-(ε : ℂ) + (s : ℂ) * I) / ((ε : ℂ) + (s : ℂ) * I)).re = (s ^ 2 - ε ^ 2) / (s ^ 2 + ε ^ 2) ∧
    ((-(ε : ℂ) + (s : ℂ) * I) / ((ε : ℂ) + (s : ℂ) * I)).im = (2 * ε * s) / (s ^ 2 + ε ^ 2) := by
  have h1 := cm1_mobius_ideal_props (ε := ε) (s := -s) hε
  have heq : (-(ε : ℂ) + (s : ℂ) * I) / ((ε : ℂ) + (s : ℂ) * I) =
      (-(ε : ℂ) - ((-s : ℝ) : ℂ) * I) / ((ε : ℂ) - ((-s : ℝ) : ℂ) * I) := by
    push_cast; ring
  rw [heq]
  refine ⟨by rw [h1.1, neg_sq], by rw [h1.2, neg_sq]; ring⟩

private lemma cm1_mobius_posI_signs {ε s : ℝ} {z : ℂ} (hε : 0 < ε)
    (hM : ‖z - (-(ε : ℂ) + (s : ℂ) * I) / ((ε : ℂ) + (s : ℂ) * I)‖ < 1 / 10) :
    (|s| ≤ ε / 2 → z.re ≤ 0 ∧ z ≠ 0) ∧
    (s = -(ε / 2) → z.im < 0) ∧
    (s = ε / 2 → 0 < z.im) ∧
    (ε / 2 ≤ |s| → z ∈ Complex.slitPlane) := by
  set M : ℂ := (-(ε : ℂ) + (s : ℂ) * I) / ((ε : ℂ) + (s : ℂ) * I)
  have hre_diff : |z.re - M.re| < 1 / 10 := (Complex.abs_re_le_norm (z - M)).trans_lt hM
  have him_diff : |z.im - M.im| < 1 / 10 := (Complex.abs_im_le_norm (z - M)).trans_lt hM
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hs_le
    have hMre : M.re ≤ -(3 / 5 : ℝ) := by
      rw [(cm1_mobius_posI_props (s := s) hε).1, div_le_iff₀ (by positivity)]
      have hsq : s ^ 2 ≤ (ε / 2) ^ 2 := by nlinarith only [abs_le.mp hs_le]
      nlinarith only [hsq, hε]
    have hre_lt : z.re < -(1 / 2 : ℝ) := by linarith only [(abs_lt.mp hre_diff).2, hMre]
    exact ⟨by linarith only [hre_lt], fun h0 => by rw [h0] at hre_lt; norm_num at hre_lt⟩
  · intro hs_eq
    have hMim : M.im = -(4 / 5) := by
      rw [(cm1_mobius_posI_props (s := s) hε).2, hs_eq]; field_simp [hε.ne']; ring
    linarith only [(abs_lt.mp him_diff).2, hMim]
  · intro hs_eq
    have hMim : M.im = 4 / 5 := by
      rw [(cm1_mobius_posI_props (s := s) hε).2, hs_eq]; field_simp [hε.ne']; ring
    linarith only [(abs_lt.mp him_diff).1, hMim]
  · intro hs_ge
    rw [Complex.mem_slitPlane_iff]
    by_cases hs2 : 2 * ε ≤ |s|
    · left
      have hMre : 3 / 5 ≤ M.re := by
        rw [(cm1_mobius_posI_props (s := s) hε).1, le_div_iff₀ (by positivity)]
        have hsq : (2 * ε) ^ 2 ≤ s ^ 2 := by rw [← sq_abs s]; nlinarith only [hs2, hε]
        nlinarith only [hsq, hε]
      linarith only [(abs_lt.mp hre_diff).1, hMre]
    · right
      push Not at hs2
      have hMim_abs : 4 / 5 ≤ |M.im| := by
        rw [(cm1_mobius_posI_props (s := s) hε).2, abs_div,
          abs_of_pos (by positivity : 0 < s ^ 2 + ε ^ 2), le_div_iff₀ (by positivity)]
        have h1 : |2 * ε * s| = 2 * ε * |s| := by rw [abs_mul, abs_of_pos (by positivity)]
        rw [h1]
        have hprod : (|s| - ε / 2) * (2 * ε - |s|) ≥ 0 :=
          mul_nonneg (by linarith only [hs_ge]) (by linarith only [hs2])
        have hsq : |s| ^ 2 = s ^ 2 := sq_abs s
        nlinarith only [hprod, hsq, hε]
      intro h0
      rw [h0, zero_sub, abs_neg] at him_diff
      linarith only [him_diff, hMim_abs]

/-! ### 3. Main loop minimum-principle single-crossing contradiction -/

/-- **Loop harmonic minimum-principle single-crossing contradiction (zero Jordan curves!).**
For ANY continuous `1`-periodic loop `γ : ℝ → ℂ` inside `ball (0 : ℂ) 1` with `m ≤ f (γ t)`,
if `γ` crosses a local `C¹` diffeomorphism `ξ` cleanly once along `s ↦ ξ (s * I)` (`s ∈ [-δ₀, δ₀]`)
and for every small `ε ∈ (0, δ₀ / 4]` both side points `ξ (±ε)` escape inside `ball 0 1 \ range γ`
to points where `f < m`, then `False`. -/
theorem cm1_loop_minp_single_crossing_contradiction
    {f : ℂ → ℝ} (hf : HarmonicOnNhd f (ball (0 : ℂ) 1))
    {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1) (hnc : fderiv ℝ f z₀ ≠ 0)
    {γ : ℝ → ℂ} (hγ_cont : Continuous γ) (hγ_per : ∀ t, γ (t + 1) = γ t)
    (hγ_ball : ∀ t, γ t ∈ ball (0 : ℂ) 1)
    {m : ℝ} (hγ_ge : ∀ t, m ≤ f (γ t))
    {ξ : ℂ → ℂ} {L_ξ : ℂ ≃L[ℝ] ℂ}
    (hξ_deriv : HasFDerivAt ξ (L_ξ : ℂ →L[ℝ] ℂ) 0)
    {δ₀ t_mid α_s : ℝ} (hδ₀ : 0 < δ₀) (hα_s : 0 < α_s)
    (ht_lo : 0 < t_mid - α_s * δ₀) (ht_hi : t_mid + α_s * δ₀ < 1)
    (hγ_cross : ∀ s ∈ Icc (-δ₀) δ₀, γ (t_mid + α_s * s) = ξ ((s : ℂ) * I))
    (hξ_inj : ∀ s ∈ Icc (-δ₀) δ₀, s ≠ 0 → ξ ((s : ℂ) * I) ≠ ξ 0)
    (hγ_away : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ Ioo (t_mid - α_s * δ₀) (t_mid + α_s * δ₀) → γ t ≠ ξ 0)
    (hesc_pos : ∀ ε ∈ Ioc (0 : ℝ) (δ₀ / 4),
      ∃ w ∈ ball (0 : ℂ) 1, f w < m ∧ JoinedIn (ball (0 : ℂ) 1 \ range γ) (ξ (ε : ℂ)) w)
    (hesc_neg : ∀ ε ∈ Ioc (0 : ℝ) (δ₀ / 4),
      ∃ w ∈ ball (0 : ℂ) 1, f w < m ∧ JoinedIn (ball (0 : ℂ) 1 \ range γ) (ξ (-(ε : ℂ))) w) :
    False := by
  -- Straighten the local crossing to the identity via `T(z) = L_ξ.symm (z - ξ 0)`.
  let T : ℂ → ℂ := fun z => L_ξ.symm (z - ξ 0)
  have hT_cont : Continuous T := L_ξ.symm.continuous.comp (continuous_id.sub continuous_const)
  have hT_inj : Injective T := fun a b hab => by
    have h := L_ξ.symm.injective hab; exact sub_left_inj.mp h
  have hT_ξ0 : T (ξ 0) = 0 := by simp [T]
  have hTξ_deriv : HasFDerivAt (T ∘ ξ) (ContinuousLinearMap.id ℝ ℂ) 0 := by
    have h1 : HasFDerivAt T (L_ξ.symm : ℂ →L[ℝ] ℂ) (ξ 0) :=
      L_ξ.symm.hasFDerivAt.comp (ξ 0) ((hasFDerivAt_id (ξ 0)).sub_const (ξ 0))
    have h2 := h1.comp 0 hξ_deriv
    simpa [ContinuousLinearEquiv.symm_comp_self] using h2
  -- Pick `r₁ ∈ (0, δ₀]` so `‖T (ξ w) - w‖ ≤ (1 / 200) * ‖w‖` on `‖w‖ ≤ r₁`.
  have hlittle := hTξ_deriv.isLittleO.bound (by norm_num : (0 : ℝ) < 1 / 200)
  rw [Metric.eventually_nhds_iff] at hlittle
  obtain ⟨r_lit, hr_lit_pos, hr_lit⟩ := hlittle
  let r₁ : ℝ := min δ₀ (r_lit / 2)
  have hr₁_pos : 0 < r₁ := lt_min hδ₀ (half_pos hr_lit_pos)
  have hr₁_le : r₁ ≤ δ₀ := min_le_left _ _
  have hr₁_approx : ∀ w : ℂ, ‖w‖ ≤ r₁ → ‖T (ξ w) - w‖ ≤ (1 / 200 : ℝ) * ‖w‖ := by
    intro w hw
    have hlt : dist w 0 < r_lit := by
      rw [dist_zero_right]; exact hw.trans_lt (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr_lit_pos))
    simpa [Function.comp_def, hT_ξ0, sub_zero] using hr_lit hlt
  -- Compact outer parameter set `I_out = [0, t_mid - α_s r₁] ∪ [t_mid + α_s r₁, 1]`.
  let t_a : ℝ := t_mid - α_s * r₁
  let t_b : ℝ := t_mid + α_s * r₁
  have hta_pos : 0 < t_a := by dsimp [t_a]; nlinarith only [ht_lo, hα_s, hr₁_le]
  have htb_lt1 : t_b < 1 := by dsimp [t_b]; nlinarith only [ht_hi, hα_s, hr₁_le]
  let I_out : Set ℝ := Icc 0 t_a ∪ Icc t_b 1
  have hIout_comp : IsCompact I_out := isCompact_Icc.union isCompact_Icc
  have hIout_ne : I_out.Nonempty := ⟨0, Or.inl ⟨le_rfl, hta_pos.le⟩⟩
  let γ_T : ℝ → ℂ := fun t => T (γ t)
  have hγT_cont : Continuous γ_T := hT_cont.comp hγ_cont
  have hγT_per : ∀ t, γ_T (t + 1) = γ_T t := fun t => by dsimp [γ_T]; rw [hγ_per t]
  have hIout_ne0 : ∀ t ∈ I_out, γ_T t ≠ 0 := by
    intro t ht h0
    have hγeq : γ t = ξ 0 := hT_inj (by rwa [hT_ξ0])
    have ht01 : t ∈ Icc (0 : ℝ) 1 := by
      rcases ht with h | h
      · exact ⟨h.1, by dsimp only [t_a, t_b] at h htb_lt1; nlinarith only [h.2, htb_lt1, hα_s, hr₁_pos]⟩
      · exact ⟨by dsimp only [t_a, t_b] at h hta_pos; nlinarith only [h.1, hta_pos, hα_s, hr₁_pos], h.2⟩
    by_cases hin : t ∈ Ioo (t_mid - α_s * δ₀) (t_mid + α_s * δ₀)
    · let s : ℝ := (t - t_mid) / α_s
      have ht_eq : t = t_mid + α_s * s := by dsimp [s]; field_simp [hα_s.ne']; ring
      have hs_Icc : s ∈ Icc (-δ₀) δ₀ := by
        dsimp [s]; constructor
        · rw [le_div_iff₀ hα_s]; linarith only [hin.1]
        · rw [div_le_iff₀ hα_s]; linarith only [hin.2]
      have hs_ne0 : s ≠ 0 := by
        intro hs0
        have htm : t = t_mid := by rw [ht_eq, hs0, mul_zero, add_zero]
        rcases ht with h | h
        · dsimp [t_a] at h; nlinarith only [h.2, htm, hα_s, hr₁_pos]
        · dsimp [t_b] at h; nlinarith only [h.1, htm, hα_s, hr₁_pos]
      rw [ht_eq, hγ_cross s hs_Icc] at hγeq
      exact hξ_inj s hs_Icc hs_ne0 hγeq
    · exact hγ_away t ht01 hin hγeq
  obtain ⟨t_min, ht_min_mem, hmin_out⟩ :=
    hIout_comp.exists_isMinOn hIout_ne hγT_cont.norm.continuousOn
  set r_out : ℝ := ‖γ_T t_min‖
  have hr_out_pos : 0 < r_out := norm_pos_iff.mpr (hIout_ne0 t_min ht_min_mem)
  -- Choose `ε > 0` small enough for BOTH the near Möbius approximation AND the outer bound.
  let ε : ℝ := min (r₁ / 4) (r_out / 20)
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  have hε_le_r1 : ε ≤ r₁ / 4 := min_le_left _ _
  have hε_le_d0 : ε ≤ δ₀ / 4 := hε_le_r1.trans (by linarith only [hr₁_le])
  have hε_le_out : ε ≤ r_out / 20 := min_le_right _ _
  -- Step 1: Both `ξ ε` and `ξ (-ε)` escape to `2` in `(range γ)ᶜ`, so `p_pos` and `p_neg` are joined in `(range γ_T)ᶜ`!
  obtain ⟨w_pos, -, hfwpos, hjoin_pos⟩ := hesc_pos ε ⟨hε_pos, hε_le_d0⟩
  obtain ⟨w_neg, -, hfwneg, hjoin_neg⟩ := hesc_neg ε ⟨hε_pos, hε_le_d0⟩
  have hesc2_pos : JoinedIn (range γ)ᶜ (ξ (ε : ℂ)) (2 : ℂ) :=
    cm1_loop_minp_escape_to_two hf hz₀ hnc hγ_cont hγ_per hγ_ball hγ_ge hfwpos hjoin_pos
  have hesc2_neg : JoinedIn (range γ)ᶜ (ξ (-(ε : ℂ))) (2 : ℂ) :=
    cm1_loop_minp_escape_to_two hf hz₀ hnc hγ_cont hγ_per hγ_ball hγ_ge hfwneg hjoin_neg
  have hjoin_pn : JoinedIn (range γ)ᶜ (ξ (ε : ℂ)) (ξ (-(ε : ℂ))) := hesc2_pos.trans hesc2_neg.symm
  let p_pos : ℂ := T (ξ (ε : ℂ))
  let p_neg : ℂ := T (ξ (-(ε : ℂ)))
  have hjoin_T : JoinedIn (range γ_T)ᶜ p_pos p_neg := by
    obtain ⟨μ, hμ⟩ := hjoin_pn
    refine ⟨μ.map hT_cont, fun t hmem => ?_⟩
    obtain ⟨u, hu⟩ := hmem
    exact hμ t ⟨u, hT_inj hu⟩
  -- Define the Möbius quotient loop `h_loop : OrientationCircle → ℂ`, `a ↦ (γ_T a - p_pos) / (γ_T a - p_neg)`.
  let g_T : OrientationCircle → ℂ := Quotient.lift γ_T (fun a b hab => by
    have hdiff : ∃ k : ℤ, b = a + (k : ℝ) := by
      have h1 := (QuotientAddGroup.eq).mp (Quotient.sound hab)
      rcases AddSubgroup.mem_zmultiples_iff.mp h1 with ⟨k, hk⟩
      rw [zsmul_eq_mul] at hk
      exact ⟨k, by linarith⟩
    obtain ⟨k, rfl⟩ := hdiff
    have hp : Function.Periodic γ_T 1 := hγT_per
    simpa only [mul_one] using (hp.int_mul k a).symm)
  have hgT_val : ∀ t : ℝ, g_T (t : OrientationCircle) = γ_T t := fun _ => rfl
  have hgT_cont : Continuous g_T := hγT_cont.quotient_lift _
  let h_loop : OrientationCircle → ℂ := fun a => (g_T a - p_pos) / (g_T a - p_neg)
  -- Homotopy along `μ_T : Path p_pos p_neg` in `(range γ_T)ᶜ` gives `deg(h_loop) = 0`!
  have hdeg_zero : HasOrientationCircleDegree (fun a => planeOrientationDirection (h_loop a)) 0 := by
    obtain ⟨μ, hμ⟩ := hjoin_T
    let K : ℝ × OrientationCircle → ℂ := fun p =>
      (g_T p.2 - μ (projIcc 0 1 zero_le_one (orientationBlend p.1))) / (g_T p.2 - p_neg)
    have hK_cont : Continuous K := by
      have hnum : Continuous (fun p : ℝ × OrientationCircle =>
          g_T p.2 - μ (projIcc 0 1 zero_le_one (orientationBlend p.1))) :=
        (hgT_cont.comp continuous_snd).sub
          (μ.continuous.comp (continuous_projIcc.comp (orientationBlend_continuous.comp continuous_fst)))
      have hden : Continuous (fun p : ℝ × OrientationCircle => g_T p.2 - p_neg) :=
        (hgT_cont.comp continuous_snd).sub continuous_const
      refine hnum.div hden fun p h0 => ?_
      obtain ⟨t, ht⟩ := Quotient.mk_surjective p.2
      rw [← ht, hgT_val t, sub_eq_zero] at h0
      exact hμ 1 ⟨t, by rw [μ.target]; exact h0⟩
    have hK_ne : ∀ p : ℝ × OrientationCircle, K p ≠ 0 := by
      intro p
      obtain ⟨t, ht⟩ := Quotient.mk_surjective p.2
      refine div_ne_zero (fun h0 => ?_) (fun h0 => ?_)
      · rw [← ht, hgT_val t, sub_eq_zero] at h0
        exact hμ (projIcc 0 1 zero_le_one (orientationBlend p.1)) ⟨t, h0⟩
      · rw [← ht, hgT_val t, sub_eq_zero] at h0
        exact hμ 1 ⟨t, by rw [μ.target]; exact h0⟩
    have hK_dir : Continuous (fun p => planeOrientationDirection (K p)) :=
      continuous_iff_continuousAt.mpr fun p =>
        (planeOrientationDirection_continuousAt (hK_ne p)).comp hK_cont.continuousAt
    have hdeg1 : HasOrientationCircleDegree (fun a => planeOrientationDirection (K (1, a))) 0 := by
      have hEq : (fun a => planeOrientationDirection (K (1, a))) =
          fun _ => planeOrientationDirection 1 := by
        funext a
        have h1 : K (1, a) = 1 := by
          dsimp only [K]; rw [orientationBlend_one]
          have hproj : projIcc 0 1 zero_le_one (1 : ℝ) = (1 : unitInterval) := projIcc_right zero_le_one
          rw [hproj, μ.target]
          refine div_self fun h0 => ?_
          obtain ⟨t, ht⟩ := Quotient.mk_surjective a
          rw [← ht, hgT_val t, sub_eq_zero] at h0
          exact hμ 1 ⟨t, by rw [μ.target]; exact h0⟩
        rw [h1]
      rw [hEq]; exact orientationCircle_degree_const _
    have hdeg0 := hdeg1.family (t := 0) hK_dir
    have hEq0 : (fun a => planeOrientationDirection (K (0, a))) =
        fun a => planeOrientationDirection (h_loop a) := by
      funext a; dsimp only [K, h_loop]; rw [orientationBlend_zero]
      have hproj : projIcc 0 1 zero_le_one (0 : ℝ) = (0 : unitInterval) := projIcc_left zero_le_one
      rw [hproj, μ.source]
    rwa [hEq0] at hdeg0
  -- Step 2: Near-crossing Möbius approximation + outer slitPlane gives `deg(h_loop) = -1`!
  let γ_h : ℝ → ℂ := fun t => (γ_T t - p_pos) / (γ_T t - p_neg)
  have hγh_per : ∀ t, γ_h (t + 1) = γ_h t := fun t => by dsimp [γ_h]; rw [hγT_per t]
  have hγh_cont : Continuous γ_h := by
    have hden_ne : ∀ t, γ_T t - p_neg ≠ 0 := fun t h0 =>
      hjoin_T.target_mem ⟨t, sub_eq_zero.mp h0⟩
    exact (hγT_cont.sub continuous_const).div (hγT_cont.sub continuous_const) hden_ne
  have hp_pos_app : ‖p_pos - (ε : ℂ)‖ ≤ (1 / 200 : ℝ) * ε := by
    have h := hr₁_approx (ε : ℂ) (by rw [Complex.norm_real, Real.norm_of_nonneg hε_pos.le]; linarith)
    simpa [p_pos, Complex.norm_real, Real.norm_of_nonneg hε_pos.le] using h
  have hp_neg_app : ‖p_neg - (-(ε : ℂ))‖ ≤ (1 / 200 : ℝ) * ε := by
    have h := hr₁_approx (-(ε : ℂ)) (by rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hε_pos.le]; linarith)
    simpa [p_neg, norm_neg, Complex.norm_real, Real.norm_of_nonneg hε_pos.le] using h
  have hnear_M : ∀ t ∈ Icc t_a t_b,
      let s := (t - t_mid) / α_s
      ‖γ_h t - (-(ε : ℂ) + (s : ℂ) * I) / ((ε : ℂ) + (s : ℂ) * I)‖ < 1 / 10 := by
    intro t ht; dsimp only
    set s : ℝ := (t - t_mid) / α_s
    have ht_eq : t = t_mid + α_s * s := by dsimp [s]; field_simp [hα_s.ne']; ring
    have hs_abs : |s| ≤ r₁ := by
      rw [abs_le]; dsimp [s, t_a, t_b] at ht ⊢
      exact ⟨(le_div_iff₀ hα_s).mpr (by linarith only [ht.1]), (div_le_iff₀ hα_s).mpr (by linarith only [ht.2])⟩
    have hs_d0 : s ∈ Icc (-δ₀) δ₀ := ⟨by linarith [(abs_le.mp hs_abs).1, hr₁_le], by linarith [(abs_le.mp hs_abs).2, hr₁_le]⟩
    have hγT_eq : γ_T t = T (ξ ((s : ℂ) * I)) := by dsimp [γ_T]; rw [ht_eq, hγ_cross s hs_d0]
    have hξs_app : ‖γ_T t - (s : ℂ) * I‖ ≤ (1 / 200 : ℝ) * |s| := by
      rw [hγT_eq]
      have h := hr₁_approx ((s : ℂ) * I) (by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]; exact hs_abs)
      simpa [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] using h
    have hnorm_a0 : ‖-(ε : ℂ) + (s : ℂ) * I‖ = Real.sqrt (ε ^ 2 + s ^ 2) := by
      rw [Complex.norm_eq_sqrt_sq_add_sq]; simp
    have hnorm_b0 : ‖(ε : ℂ) + (s : ℂ) * I‖ = Real.sqrt (ε ^ 2 + s ^ 2) := by
      rw [Complex.norm_eq_sqrt_sq_add_sq]; simp
    have hsum_le : |s| + ε ≤ 2 * Real.sqrt (ε ^ 2 + s ^ 2) := by
      have h1 : |s| ≤ Real.sqrt (ε ^ 2 + s ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ε])
      have h2 : ε ≤ Real.sqrt (ε ^ 2 + s ^ 2) := by
        conv_lhs => rw [← Real.sqrt_sq hε_pos.le]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg s])
      linarith
    have herr_a : ‖(γ_T t - p_pos) - (-(ε : ℂ) + (s : ℂ) * I)‖ ≤ (1 / 50 : ℝ) * ‖-(ε : ℂ) + (s : ℂ) * I‖ := by
      have heq : (γ_T t - p_pos) - (-(ε : ℂ) + (s : ℂ) * I) = (γ_T t - (s : ℂ) * I) - (p_pos - (ε : ℂ)) := by ring
      rw [heq, hnorm_a0]
      exact (norm_sub_le _ _).trans
        (by linarith only [hξs_app, hp_pos_app, hsum_le, Real.sqrt_nonneg (ε ^ 2 + s ^ 2)])
    have herr_b : ‖(γ_T t - p_neg) - ((ε : ℂ) + (s : ℂ) * I)‖ ≤ (1 / 50 : ℝ) * ‖(ε : ℂ) + (s : ℂ) * I‖ := by
      have heq : (γ_T t - p_neg) - ((ε : ℂ) + (s : ℂ) * I) = (γ_T t - (s : ℂ) * I) - (p_neg - (-(ε : ℂ))) := by ring
      rw [heq, hnorm_b0]
      exact (norm_sub_le _ _).trans
        (by linarith only [hξs_app, hp_neg_app, hsum_le, Real.sqrt_nonneg (ε ^ 2 + s ^ 2)])
    exact cm1_quotient_perturbation (by rw [hnorm_b0]; exact Real.sqrt_pos.mpr (by positivity))
      (hnorm_a0.trans hnorm_b0.symm) herr_a herr_b
  let t₀ : ℝ := t_mid - α_s * (ε / 2)
  let t₁ : ℝ := t_mid + α_s * (ε / 2)
  have ht01 : t₀ < t₁ := by dsimp [t₀, t₁]; nlinarith only [hα_s, hε_pos]
  have ht0_ge : t_a ≤ t₀ := by dsimp [t_a, t₀]; nlinarith only [hα_s, hε_le_r1, hr₁_pos]
  have ht1_le : t₁ ≤ t_b := by dsimp [t_b, t₁]; nlinarith only [hα_s, hε_le_r1, hr₁_pos]
  have ht10 : t₁ < t₀ + 1 := by linarith only [ht0_ge, ht1_le, hta_pos, htb_lt1]
  have hleft : ∀ t ∈ Icc t₀ t₁, (γ_h t).re ≤ 0 ∧ γ_h t ≠ 0 := by
    intro t ht
    have hM := hnear_M t ⟨ht0_ge.trans ht.1, ht.2.trans ht1_le⟩
    have hs_le : |(t - t_mid) / α_s| ≤ ε / 2 := by
      rw [abs_le]; dsimp [t₀, t₁] at ht
      exact ⟨(le_div_iff₀ hα_s).mpr (by linarith only [ht.1]), (div_le_iff₀ hα_s).mpr (by linarith only [ht.2])⟩
    exact (cm1_mobius_posI_signs hε_pos hM).1 hs_le
  have hdown : (γ_h t₀).im < 0 :=
    (cm1_mobius_posI_signs hε_pos (hnear_M t₀ ⟨ht0_ge, ht01.le.trans ht1_le⟩)).2.1
      (by dsimp [t₀]; field_simp [hα_s.ne']; ring)
  have hup : 0 < (γ_h t₁).im :=
    (cm1_mobius_posI_signs hε_pos (hnear_M t₁ ⟨ht0_ge.trans ht01.le, ht1_le⟩)).2.2.1
      (by dsimp [t₁]; field_simp [hα_s.ne']; ring)
  have hslit : ∀ t ∈ Icc t₁ (t₀ + 1), γ_h t ∈ Complex.slitPlane := by
    intro t ht
    let u : ℝ := if t ≤ 1 then t else t - 1
    have hu_eq : γ_h t = γ_h u := by
      dsimp only [u]; split_ifs with h1
      · rfl
      · conv_lhs => rw [show t = (t - 1) + 1 by ring]
        exact hγh_per (t - 1)
    rw [hu_eq]
    have hu_01 : u ∈ Icc (0 : ℝ) 1 := by
      dsimp only [u]; split_ifs with h1
      · exact ⟨by linarith only [ht.1, ht0_ge, hta_pos, ht01], h1⟩
      · push Not at h1
        exact ⟨by linarith only [h1], by linarith only [ht.2, ht1_le, htb_lt1, ht01]⟩
    have hu_out : u ≤ t₀ ∨ t₁ ≤ u := by
      dsimp only [u]; split_ifs with h1
      · exact Or.inr ht.1
      · exact Or.inl (by linarith only [ht.2])
    by_cases hnear : u ∈ Icc t_a t_b
    · have hs_ge : ε / 2 ≤ |(u - t_mid) / α_s| := by
        rcases hu_out with hle | hge
        · dsimp [t₀] at hle
          have h1 : (u - t_mid) / α_s ≤ -(ε / 2) := (div_le_iff₀ hα_s).mpr (by linarith only [hle])
          rw [abs_of_nonpos (by linarith only [h1, hε_pos])]; linarith only [h1]
        · dsimp [t₁] at hge
          have h1 : ε / 2 ≤ (u - t_mid) / α_s := (le_div_iff₀ hα_s).mpr (by linarith only [hge])
          rw [abs_of_nonneg (by linarith only [h1, hε_pos])]; exact h1
      exact (cm1_mobius_posI_signs hε_pos (hnear_M u hnear)).2.2.2 hs_ge
    · have hu_Iout : u ∈ I_out := by
        by_cases h1 : u ≤ t_a
        · exact Or.inl ⟨hu_01.1, h1⟩
        · push Not at h1
          have h2 : t_b ≤ u := by by_contra hlt; push Not at hlt; exact hnear ⟨h1.le, hlt.le⟩
          exact Or.inr ⟨h2, hu_01.2⟩
      have hdist_u : r_out ≤ ‖γ_T u‖ := isMinOn_iff.mp hmin_out u hu_Iout
      have hp_pos_norm : ‖p_pos‖ ≤ 2 * ε := by
        have htri := norm_add_le (p_pos - (ε : ℂ)) (ε : ℂ)
        rw [sub_add_cancel, Complex.norm_real, Real.norm_of_nonneg hε_pos.le] at htri
        linarith only [htri, hp_pos_app, hε_pos]
      have hp_neg_norm : ‖p_neg‖ ≤ 2 * ε := by
        have htri := norm_add_le (p_neg - (-(ε : ℂ))) (-(ε : ℂ))
        rw [sub_add_cancel, norm_neg, Complex.norm_real, Real.norm_of_nonneg hε_pos.le] at htri
        linarith only [htri, hp_neg_app, hε_pos]
      have hden_ge : 4 * r_out / 5 < ‖γ_T u - p_neg‖ := by
        have htri := norm_add_le (γ_T u - p_neg) p_neg
        rw [sub_add_cancel] at htri
        linarith only [htri, hdist_u, hp_neg_norm, hε_le_out, hr_out_pos]
      have hnum_lt : ‖p_neg - p_pos‖ < 2 * r_out / 5 := by
        have htri := norm_sub_le p_neg p_pos
        linarith only [htri, hp_neg_norm, hp_pos_norm, hε_le_out, hr_out_pos]
      have hsub1 : γ_h u - 1 = (p_neg - p_pos) / (γ_T u - p_neg) := by
        dsimp only [γ_h]
        have hne : γ_T u - p_neg ≠ 0 := norm_pos_iff.mp (by linarith only [hden_ge, hr_out_pos])
        field_simp [hne]; ring
      have hnorm_lt : ‖γ_h u - 1‖ < 1 / 2 := by
        rw [hsub1, norm_div, div_lt_iff₀ (by linarith only [hden_ge, hr_out_pos])]
        linarith only [hnum_lt, hden_ge]
      rw [Complex.mem_slitPlane_iff]; left
      have h1 := (Complex.abs_re_le_norm (γ_h u - 1)).trans_lt hnorm_lt
      have hre_diff : |(γ_h u).re - 1| < 1 / 2 := by simpa using h1
      linarith only [(abs_lt.mp hre_diff).1]
  have hdeg_neg_one : HasOrientationCircleDegree (fun a => planeOrientationDirection (h_loop a)) (-1) :=
    cm1_slit_halfplane_loop_degree_neg_one hγh_cont hγh_per ht01 ht10 hleft hslit hup hdown
      h_loop (fun _ => rfl)
  have h01 := hdeg_zero.unique hdeg_neg_one
  omega

/-! ### 4. Nodal-component thickening to an interior path in `U` -/

/-- **Interior path thickening of a nodal component**:
if `a, b ∈ U` lie in the same connected component of `{m ∈ closure U | Y m 0 = x_P}` on a closed
topological disk `closure U ≃ₜ closedBall (0 : ℂ) 1`, then for every `δ > 0` there is a genuine
continuous path `σ : Path a b` staying completely inside the open disk `U` with
`x_P - δ < Y (σ t) 0 < x_P + δ` for all `t`. -/
theorem cm1_nodal_component_path_in_interior
    {M : Type*} [TopologicalSpace M] [T2Space M]
    {Y : M → Fin 3 → ℝ} (continuousY : Continuous Y)
    {U : Set M} (hUdisk : ∃ D_U : closedBall (0 : ℂ) 1 ≃ₜ closure U,
      ∀ z, z.1 ∈ ball (0 : ℂ) 1 ↔ (D_U z).1 ∈ U)
    {x_P δ : ℝ} (hδ : 0 < δ)
    {a b : M} (haU : a ∈ U) (hbU : b ∈ U)
    (hb_conn : b ∈ connectedComponentIn {m ∈ closure U | Y m 0 = x_P} a) :
    ∃ σ : Path a b, ∀ t, σ t ∈ U ∧ x_P - δ < Y (σ t) 0 ∧ Y (σ t) 0 < x_P + δ := by
  obtain ⟨D_U, hDU⟩ := hUdisk
  let fD : closedBall (0 : ℂ) 1 → ℝ := fun z => Y (D_U z).1 0
  have hfD_cont : Continuous fD := (continuous_apply 0).comp (continuousY.comp (continuous_subtype_val.comp D_U.continuous))
  let W : Set (closedBall (0 : ℂ) 1) := {z | x_P - δ / 2 < fD z ∧ fD z < x_P + δ / 2}
  have hW_open : IsOpen W :=
    (isOpen_lt continuous_const hfD_cont).inter (isOpen_lt hfD_cont continuous_const)
  let za : closedBall (0 : ℂ) 1 := D_U.symm ⟨a, subset_closure haU⟩
  let zb : closedBall (0 : ℂ) 1 := D_U.symm ⟨b, subset_closure hbU⟩
  have hza_ball : za.1 ∈ ball (0 : ℂ) 1 := (hDU za).mpr (by
    have h := congrArg Subtype.val (D_U.apply_symm_apply ⟨a, subset_closure haU⟩)
    simpa only [za, h] using haU)
  have hzb_ball : zb.1 ∈ ball (0 : ℂ) 1 := (hDU zb).mpr (by
    have h := congrArg Subtype.val (D_U.apply_symm_apply ⟨b, subset_closure hbU⟩)
    simpa only [zb, h] using hbU)
  -- Transport `connectedComponentIn N_x a` into `W` via `D_U.symm`, obtaining `JoinedIn W za zb`.
  have hjoin_W : JoinedIn W za zb := by
    let N_x : Set M := {m ∈ closure U | Y m 0 = x_P}
    have hC_sub : connectedComponentIn N_x a ⊆ closure U :=
      (connectedComponentIn_subset N_x a).trans fun _ h => h.1
    let C_D : Set (closedBall (0 : ℂ) 1) := D_U.symm '' {m : closure U | m.1 ∈ connectedComponentIn N_x a}
    have hCD_sub_W : C_D ⊆ W := by
      rintro _ ⟨⟨m, hm_cl⟩, hm_C, rfl⟩
      have hm_Nx : m ∈ N_x := connectedComponentIn_subset N_x a hm_C
      have hval : fD (D_U.symm ⟨m, hm_cl⟩) = x_P := by
        dsimp only [fD]; rw [D_U.apply_symm_apply]; exact hm_Nx.2
      exact ⟨by linarith only [hval, hδ], by linarith only [hval, hδ]⟩
    have hCD_pre : IsPreconnected C_D := by
      have hsub_pre : IsPreconnected {m : closure U | m.1 ∈ connectedComponentIn N_x a} := by
        have hEq : (Subtype.val : closure U → M) '' {m : closure U | m.1 ∈ connectedComponentIn N_x a} =
            connectedComponentIn N_x a := by
          ext m; constructor
          · rintro ⟨⟨_, _⟩, hm, rfl⟩; exact hm
          · intro hm; exact ⟨⟨m, hC_sub hm⟩, hm, rfl⟩
        exact (Topology.IsInducing.subtypeVal.isPreconnected_image (s := {m : closure U | m.1 ∈ connectedComponentIn N_x a})).mp
          (hEq.symm ▸ isPreconnected_connectedComponentIn)
      exact hsub_pre.image D_U.symm D_U.symm.continuous.continuousOn
    have hza_CD : za ∈ C_D := ⟨⟨a, subset_closure haU⟩,
      mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨b, hb_conn⟩), rfl⟩
    have hzb_CD : zb ∈ C_D := ⟨⟨b, subset_closure hbU⟩, hb_conn, rfl⟩
    -- Every metric ball `ball x r` in `closedBall (0 : ℂ) 1` is path-connected (convex in `ℂ`).
    have hball_pc : ∀ (x : closedBall (0 : ℂ) 1) {r : ℝ}, 0 < r →
        ∀ y ∈ ball x r, JoinedIn (ball x r) x y := by
      intro x r hr y hy
      have hconv : Convex ℝ ((Subtype.val : closedBall (0 : ℂ) 1 → ℂ) '' ball x r) := by
        have hEq : (Subtype.val : closedBall (0 : ℂ) 1 → ℂ) '' ball x r =
            closedBall (0 : ℂ) 1 ∩ ball x.1 r := by
          ext u; constructor
          · rintro ⟨⟨v, hv⟩, hvr, rfl⟩; exact ⟨hv, hvr⟩
          · rintro ⟨hu1, hur⟩; exact ⟨⟨u, hu1⟩, hur, rfl⟩
        rw [hEq]; exact (convex_closedBall (0 : ℂ) 1).inter (convex_ball x.1 r)
      have hpc_img : IsPathConnected ((Subtype.val : closedBall (0 : ℂ) 1 → ℂ) '' ball x r) :=
        hconv.isPathConnected ⟨x.1, x, mem_ball_self hr, rfl⟩
      obtain ⟨γ, hγ⟩ := hpc_img.joinedIn x.1 ⟨x, mem_ball_self hr, rfl⟩ y.1 ⟨y, hy, rfl⟩
      refine ⟨{ toFun := fun t => ⟨γ t, (by
                    have h := hγ t; rcases h with ⟨u, -, hu⟩; rw [← hu]; exact u.2)⟩
                continuous_toFun := by refine Continuous.subtype_mk γ.continuous _
                source' := Subtype.ext γ.source
                target' := Subtype.ext γ.target }, fun t => ?_⟩
      obtain ⟨u, hu, hγu⟩ := hγ t
      change dist (γ t) x.1 < r
      rw [← hγu]
      exact hu
    -- Both `P := {y ∈ W | JoinedIn W za y}` and `Q := {y ∈ W | ¬ JoinedIn W za y}` are open!
    let P : Set (closedBall (0 : ℂ) 1) := {y ∈ W | JoinedIn W za y}
    let Q : Set (closedBall (0 : ℂ) 1) := {y ∈ W | ¬ JoinedIn W za y}
    have hP_open : IsOpen P := Metric.isOpen_iff.mpr fun x ⟨hxW, hxJ⟩ => by
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hW_open x hxW
      exact ⟨r, hr, fun y hy => ⟨hsub hy, hxJ.trans ((hball_pc x hr y hy).mono hsub)⟩⟩
    have hQ_open : IsOpen Q := Metric.isOpen_iff.mpr fun x ⟨hxW, hxNJ⟩ => by
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hW_open x hxW
      exact ⟨r, hr, fun y hy => ⟨hsub hy, fun hyJ => hxNJ (hyJ.trans ((hball_pc x hr y hy).mono hsub).symm)⟩⟩
    have hCD_sub_PQ : C_D ⊆ P ∪ Q := fun y hy => by
      by_cases hJ : JoinedIn W za y
      · exact Or.inl ⟨hCD_sub_W hy, hJ⟩
      · exact Or.inr ⟨hCD_sub_W hy, hJ⟩
    have hza_P : za ∈ P := ⟨hCD_sub_W hza_CD, JoinedIn.refl (hCD_sub_W hza_CD)⟩
    have hzb_P : zb ∈ P := by
      by_contra hnotP
      have hzb_Q : zb ∈ Q := (hCD_sub_PQ hzb_CD).resolve_left hnotP
      obtain ⟨u, _, huP, huQ⟩ := hCD_pre P Q hP_open hQ_open hCD_sub_PQ ⟨za, hza_CD, hza_P⟩ ⟨zb, hzb_CD, hzb_Q⟩
      exact huQ.2 huP.2
    exact hzb_P.2
  obtain ⟨γ, hγW⟩ := hjoin_W
  -- Pull `γ` radially inward by `s_rad ∈ (0, 1)` close enough to `1` via uniform continuity of `fD`!
  have huniv_comp : IsCompact (univ : Set (closedBall (0 : ℂ) 1)) :=
    isCompact_iff_isCompact_univ.mp (isCompact_closedBall 0 1)
  have huc : UniformContinuous fD :=
    uniformContinuousOn_univ.mp (huniv_comp.uniformContinuousOn_of_continuous hfD_cont.continuousOn)
  rw [Metric.uniformContinuous_iff] at huc
  obtain ⟨η, hη_pos, hη⟩ := huc (δ / 2) (half_pos hδ)
  let s_rad : ℝ := max (1 - η / 2) (1 / 2)
  have hs_pos : 0 < s_rad := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hs_lt1 : s_rad < 1 := max_lt (by linarith only [hη_pos]) (by norm_num)
  have h1ms_lt : 1 - s_rad < η := by
    have h1 : 1 - η / 2 ≤ s_rad := le_max_left _ _
    linarith only [h1, hη_pos]
  -- Build 3-segment path in `ball 0 1`: `za → s_rad • za`, `s_rad • γ`, `s_rad • zb → zb`!
  have p_in : ∀ (lam : ℝ), lam ∈ Icc s_rad 1 → ∀ (z : closedBall (0 : ℂ) 1)
      (hz' : lam • z.1 ∈ closedBall (0 : ℂ) 1), |fD ⟨lam • z.1, hz'⟩ - fD z| < δ / 2 := by
    intro lam hlam z hz'
    rw [← Real.dist_eq]
    refine hη ?_
    change dist (lam • z.1) z.1 < η
    rw [dist_eq_norm]
    have hsub : lam • z.1 - z.1 = (lam - 1) • z.1 := by rw [sub_smul, one_smul]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith [hlam.2])]
    have h1 : (1 - lam) * ‖z.1‖ ≤ 1 - lam :=
      (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp z.2) (by linarith [hlam.2])).trans (by linarith)
    linarith only [h1, hlam.1, h1ms_lt]
  let z_a' : closedBall (0 : ℂ) 1 := ⟨s_rad • za.1, by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hs_pos.le]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp za.2) hs_pos.le).trans (by linarith)⟩
  let z_b' : closedBall (0 : ℂ) 1 := ⟨s_rad • zb.1, by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hs_pos.le]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp zb.2) hs_pos.le).trans (by linarith)⟩
  let seg1 : Path za z_a' :=
    { toFun := fun t => ⟨((1 - (t : ℝ)) + (t : ℝ) * s_rad) • za.1, by
        have hlam0 : 0 ≤ (1 - (t : ℝ)) + (t : ℝ) * s_rad := by nlinarith only [t.2.1, t.2.2, hs_pos]
        have hlam1 : (1 - (t : ℝ)) + (t : ℝ) * s_rad ≤ 1 := by nlinarith only [t.2.1, t.2.2, hs_lt1]
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hlam0]
        exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp za.2) hlam0).trans (by linarith)⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact ((continuous_const.sub continuous_subtype_val).add
          (continuous_subtype_val.mul continuous_const)).smul continuous_const
      source' := Subtype.ext (by simp)
      target' := Subtype.ext (by simp [z_a']) }
  let seg2 : Path z_a' z_b' :=
    { toFun := fun t => ⟨s_rad • (γ t).1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hs_pos.le]
        exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp (γ t).2) hs_pos.le).trans (by linarith)⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact (continuous_const : Continuous fun _ : unitInterval => s_rad).smul
          (continuous_subtype_val.comp γ.continuous)
      source' := Subtype.ext (by simp [z_a'])
      target' := Subtype.ext (by simp [z_b']) }
  let seg3 : Path z_b' zb :=
    { toFun := fun t => ⟨((1 - (t : ℝ)) * s_rad + (t : ℝ)) • zb.1, by
        have hlam0 : 0 ≤ (1 - (t : ℝ)) * s_rad + (t : ℝ) := by nlinarith only [t.2.1, t.2.2, hs_pos]
        have hlam1 : (1 - (t : ℝ)) * s_rad + (t : ℝ) ≤ 1 := by nlinarith only [t.2.1, t.2.2, hs_lt1]
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hlam0]
        exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp zb.2) hlam0).trans (by linarith)⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
          continuous_subtype_val).smul continuous_const
      source' := Subtype.ext (by simp [z_b'])
      target' := Subtype.ext (by simp) }
  let γ_in : Path za zb := seg1.trans (seg2.trans seg3)
  have hγ_in_ok : ∀ t, (γ_in t).1 ∈ ball (0 : ℂ) 1 ∧ x_P - δ < fD (γ_in t) ∧ fD (γ_in t) < x_P + δ := by
    have hseg1 : ∀ t, (seg1 t).1 ∈ ball (0 : ℂ) 1 ∧ x_P - δ < fD (seg1 t) ∧ fD (seg1 t) < x_P + δ := fun t => by
      have hlam_mem : (1 - (t : ℝ)) + (t : ℝ) * s_rad ∈ Icc s_rad 1 :=
        ⟨by nlinarith only [t.2.1, t.2.2, hs_lt1], by nlinarith only [t.2.1, t.2.2, hs_lt1]⟩
      have hdiff : |fD (seg1 t) - fD za| < δ / 2 := p_in _ hlam_mem za (seg1 t).2
      have hza_W : za ∈ W := by simpa only [γ.source] using hγW 0
      refine ⟨?_, by linarith only [(abs_lt.mp hdiff).1, hza_W.1], by linarith only [(abs_lt.mp hdiff).2, hza_W.2]⟩
      rw [mem_ball_zero_iff]; show ‖((1 - (t : ℝ)) + (t : ℝ) * s_rad) • za.1‖ < 1
      rw [norm_smul, Real.norm_of_nonneg (by linarith [hs_pos, hlam_mem.1])]
      have h1 : ‖za.1‖ < 1 := mem_ball_zero_iff.mp hza_ball
      nlinarith only [h1, hlam_mem.2, norm_nonneg za.1, hs_pos, hlam_mem.1]
    have hseg2 : ∀ t, (seg2 t).1 ∈ ball (0 : ℂ) 1 ∧ x_P - δ < fD (seg2 t) ∧ fD (seg2 t) < x_P + δ := fun t => by
      have hdiff : |fD (seg2 t) - fD (γ t)| < δ / 2 := p_in s_rad ⟨le_rfl, hs_lt1.le⟩ (γ t) (seg2 t).2
      have hγt_W := hγW t
      refine ⟨?_, by linarith only [(abs_lt.mp hdiff).1, hγt_W.1], by linarith only [(abs_lt.mp hdiff).2, hγt_W.2]⟩
      rw [mem_ball_zero_iff]; show ‖s_rad • (γ t).1‖ < 1
      rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
      exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp (γ t).2) hs_pos.le).trans_lt (by linarith)
    have hseg3 : ∀ t, (seg3 t).1 ∈ ball (0 : ℂ) 1 ∧ x_P - δ < fD (seg3 t) ∧ fD (seg3 t) < x_P + δ := fun t => by
      have hlam_mem : (1 - (t : ℝ)) * s_rad + (t : ℝ) ∈ Icc s_rad 1 :=
        ⟨by nlinarith only [t.2.1, t.2.2, hs_lt1], by nlinarith only [t.2.1, t.2.2, hs_lt1]⟩
      have hdiff : |fD (seg3 t) - fD zb| < δ / 2 := p_in _ hlam_mem zb (seg3 t).2
      have hzb_W : zb ∈ W := by simpa only [γ.target] using hγW 1
      refine ⟨?_, by linarith only [(abs_lt.mp hdiff).1, hzb_W.1], by linarith only [(abs_lt.mp hdiff).2, hzb_W.2]⟩
      rw [mem_ball_zero_iff]; show ‖((1 - (t : ℝ)) * s_rad + (t : ℝ)) • zb.1‖ < 1
      rw [norm_smul, Real.norm_of_nonneg (by linarith [hs_pos, hlam_mem.1])]
      have h1 : ‖zb.1‖ < 1 := mem_ball_zero_iff.mp hzb_ball
      nlinarith only [h1, hlam_mem.2, norm_nonneg zb.1, hs_pos, hlam_mem.1]
    intro t
    dsimp only [γ_in]
    rw [Path.trans_apply]
    split_ifs
    · exact hseg1 _
    · rw [Path.trans_apply]; split_ifs
      · exact hseg2 _
      · exact hseg3 _
  refine ⟨(γ_in.map (continuous_subtype_val.comp D_U.continuous)).cast
    (congrArg Subtype.val (D_U.apply_symm_apply ⟨a, subset_closure haU⟩)).symm
    (congrArg Subtype.val (D_U.apply_symm_apply ⟨b, subset_closure hbU⟩)).symm, fun t => ?_⟩
  have h := hγ_in_ok t
  exact ⟨(hDU (γ_in t)).mp h.1, h.2.1, h.2.2⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_loop_minp_single_crossing_contradiction
#print axioms TwoAxisHelicoid.cm1_nodal_component_path_in_interior
