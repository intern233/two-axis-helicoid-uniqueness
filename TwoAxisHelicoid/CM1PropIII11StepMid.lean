import TwoAxisHelicoid.CM1PropIII11StepSign

/-!
# CM I Proposition III.1.1 — Stage 4B-2b1: Middle Index Identification (`CM1PropIII11StepMid`)
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Function Topology Metric InnerProductSpace Manifold
open scoped Topology ContDiff Manifold RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-- Identifies `i_mid = 1` at the test radius `r_test = 1.05 * (1200 * r_k)` using the barrier
sandwich and `cm1_propIII11_mid_index_eq_one`. -/
theorem cm1_propIII11_stepadv_mid_index_eq_one
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (contY : Continuous Y)
    {U_loc : Set M} {pstar : M} {s_k r_k r_hi h_slab θ_k : ℝ}
    (hrk_pos : 0 < r_k) (hr_2next : 2 * (1200 * r_k) < r_hi)
    (st : CM1PropIII11SectorState Y U_loc pstar s_k r_k r_hi h_slab θ_k)
    {p_arr : Fin 3 → M} {Γ_arr : Fin 3 → Set M}
    {i_bot i_mid i_top : Fin 3} (hbm : i_bot ≠ i_mid) (hbt : i_bot ≠ i_top) (hmt : i_mid ≠ i_top)
    {Ψ' : ℂ → M} {u' : ℂ → ℝ}
    (hΨ'_c : ContinuousOn Ψ' (cm1PropIII11FullSector (1200 * r_k) r_hi (θ_k + Real.pi / 8)))
    (hΨ'_p : ∀ w ∈ cm1PropIII11FullSector (1200 * r_k) r_hi (θ_k + Real.pi / 8),
      Ψ' w ∈ U_loc ∧ Y (Ψ' w) = logarithmicGraph u' w ∧ ContDiffAt ℝ ∞ u' w ∧ |u' w| ≤ h_slab ∧
      Injective (fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y) ∘ (chartAt ℂ (Ψ' w)).symm) ((chartAt ℂ (Ψ' w)) (Ψ' w))))
    (hΨ'_mid : ∀ r ∈ Icc (1200 * r_k) r_hi, ∀ a ∈ Γ_arr i_mid,
      a ∈ connectedComponentIn {q ∈ U_loc | 6 * r_k < (Complex.exp (-(((θ_k + Real.pi / 8 : ℝ) : ℂ) * I)) * spatialGraphProjection 0 1 (Y q)).re} (p_arr i_mid) →
      ‖spatialGraphProjection 0 1 (Y a) - (r : ℂ) * Complex.exp (((θ_k + Real.pi / 8 : ℝ) : ℂ) * I)‖ ≤ 1.5 * (6 * r_k) →
      cm1PropIII11SectorLog (θ_k + Real.pi / 8) (spatialGraphProjection 0 1 (Y a)) ∈ cm1PropIII11FullSector (1200 * r_k) r_hi (θ_k + Real.pi / 8) →
      Ψ' (cm1PropIII11SectorLog (θ_k + Real.pi / 8) (spatialGraphProjection 0 1 (Y a))) = a)
    {v_lo_t v_hi_t : ℂ → ℝ}
    (hvlo_t_sm : ContDiffOn ℝ ∞ v_lo_t (ball (((1.05 * (1200 * r_k) : ℝ) : ℂ) * Complex.exp (((θ_k + Real.pi / 8 : ℝ) : ℂ) * I)) (0.85 * (0.95 * (1.05 * (1200 * r_k))))))
    (hvhi_t_sm : ContDiffOn ℝ ∞ v_hi_t (ball (((1.05 * (1200 * r_k) : ℝ) : ℂ) * Complex.exp (((θ_k + Real.pi / 8 : ℝ) : ℂ) * I)) (0.85 * (0.95 * (1.05 * (1200 * r_k))))))
    (hv_t_miss : ∀ q ∈ U_loc,
      spatialGraphProjection 0 1 (Y q) ∈ ball (((1.05 * (1200 * r_k) : ℝ) : ℂ) * Complex.exp (((θ_k + Real.pi / 8 : ℝ) : ℂ) * I)) (0.85 * (0.95 * (1.05 * (1200 * r_k)))) →
      Y q 2 ≠ v_lo_t (spatialGraphProjection 0 1 (Y q)) ∧ Y q 2 ≠ v_hi_t (spatialGraphProjection 0 1 (Y q)))
    (hbot_t : ∀ a ∈ Γ_arr i_bot,
      a ∈ connectedComponentIn {q ∈ U_loc | 6 * r_k < (Complex.exp (-(((θ_k + Real.pi / 8 : ℝ) : ℂ) * I)) * spatialGraphProjection 0 1 (Y q)).re} (p_arr i_bot) →
      ‖spatialGraphProjection 0 1 (Y a) - ((1.05 * (1200 * r_k) : ℝ) : ℂ) * Complex.exp (((θ_k + Real.pi / 8 : ℝ) : ℂ) * I)‖ ≤ 1.5 * (6 * r_k) →
      Y a 2 < v_lo_t (spatialGraphProjection 0 1 (Y a)))
    (hmid_t : v_lo_t (((1.05 * (1200 * r_k) : ℝ) : ℂ) * Complex.exp (((θ_k + Real.pi / 8 : ℝ) : ℂ) * I)) <
        u' ((Real.log (1.05 * (1200 * r_k)) : ℂ) + ((θ_k + Real.pi / 8 : ℝ) : ℂ) * I) ∧
      u' ((Real.log (1.05 * (1200 * r_k)) : ℂ) + ((θ_k + Real.pi / 8 : ℝ) : ℂ) * I) <
        v_hi_t (((1.05 * (1200 * r_k) : ℝ) : ℂ) * Complex.exp (((θ_k + Real.pi / 8 : ℝ) : ℂ) * I)))
    (htop_t : ∀ a ∈ Γ_arr i_top,
      a ∈ connectedComponentIn {q ∈ U_loc | 6 * r_k < (Complex.exp (-(((θ_k + Real.pi / 8 : ℝ) : ℂ) * I)) * spatialGraphProjection 0 1 (Y q)).re} (p_arr i_top) →
      ‖spatialGraphProjection 0 1 (Y a) - ((1.05 * (1200 * r_k) : ℝ) : ℂ) * Complex.exp (((θ_k + Real.pi / 8 : ℝ) : ℂ) * I)‖ ≤ 1.5 * (6 * r_k) →
      v_hi_t (spatialGraphProjection 0 1 (Y a)) < Y a 2)
    {a0_t a1_t a2_t : M}
    (ha0_Γ : a0_t ∈ Γ_arr 0) (ha1_Γ : a1_t ∈ Γ_arr 1) (ha2_Γ : a2_t ∈ Γ_arr 2)
    (ha0_H : a0_t ∈ connectedComponentIn {q ∈ U_loc | 6 * r_k < (Complex.exp (-(((θ_k + Real.pi / 8 : ℝ) : ℂ) * I)) * spatialGraphProjection 0 1 (Y q)).re} (p_arr 0))
    (ha1_H : a1_t ∈ connectedComponentIn {q ∈ U_loc | 6 * r_k < (Complex.exp (-(((θ_k + Real.pi / 8 : ℝ) : ℂ) * I)) * spatialGraphProjection 0 1 (Y q)).re} (p_arr 1))
    (ha2_H : a2_t ∈ connectedComponentIn {q ∈ U_loc | 6 * r_k < (Complex.exp (-(((θ_k + Real.pi / 8 : ℝ) : ℂ) * I)) * spatialGraphProjection 0 1 (Y q)).re} (p_arr 2))
    (ha0_near : ‖spatialGraphProjection 0 1 (Y a0_t) - ((1.05 * (1200 * r_k) : ℝ) : ℂ) * Complex.exp (((θ_k + Real.pi / 8 : ℝ) : ℂ) * I)‖ ≤ 1.5 * (6 * r_k))
    (ha1_π : spatialGraphProjection 0 1 (Y a1_t) = ((1.05 * (1200 * r_k) : ℝ) : ℂ) * Complex.exp (((θ_k + Real.pi / 8 : ℝ) : ℂ) * I))
    (ha2_near : ‖spatialGraphProjection 0 1 (Y a2_t) - ((1.05 * (1200 * r_k) : ℝ) : ℂ) * Complex.exp (((θ_k + Real.pi / 8 : ℝ) : ℂ) * I)‖ ≤ 1.5 * (6 * r_k))
    (ha0_lt : Y a0_t 2 < st.u (cm1PropIII11SectorLog (θ_k + Real.pi / 8) (spatialGraphProjection 0 1 (Y a0_t))))
    (ha1_eq : Y a1_t 2 = st.u (cm1PropIII11SectorLog (θ_k + Real.pi / 8) (spatialGraphProjection 0 1 (Y a1_t))))
    (ha2_gt : st.u (cm1PropIII11SectorLog (θ_k + Real.pi / 8) (spatialGraphProjection 0 1 (Y a2_t))) < Y a2_t 2) :
    i_mid = 1 := by
  let θ_n : ℝ := θ_k + Real.pi / 8
  let s_n : ℝ := 6 * r_k
  let r_n : ℝ := 1200 * r_k
  let r_test : ℝ := 1.05 * r_n
  let H_next : Set M := {q ∈ U_loc | s_n < (Complex.exp (-((θ_n : ℂ) * I)) * spatialGraphProjection 0 1 (Y q)).re}
  let w_test : ℂ := (Real.log r_test : ℂ) + (θ_n : ℂ) * I
  let c_t : ℂ := (r_test : ℂ) * Complex.exp ((θ_n : ℂ) * I)
  let ρ_t : ℝ := 0.08 * r_test
  have hrn_pos : 0 < r_n := by dsimp only [r_n]; positivity
  have hrtest_pos : 0 < r_test := by dsimp only [r_test]; positivity
  have hwtest_in_next : w_test ∈ cm1PropIII11FullSector r_n r_hi θ_n :=
    ⟨by simp [w_test]; exact Real.log_lt_log hrn_pos (by dsimp only [r_test]; linarith only [hrn_pos]),
     by simp [w_test]; exact Real.log_lt_log hrtest_pos (by dsimp only [r_test, r_n]; linarith only [hr_2next, hrk_pos]),
     by simp [w_test]; linarith only [Real.pi_pos], by simp [w_test]; linarith only [Real.pi_pos]⟩
  have hball_sub : ball c_t ρ_t ⊆ ball c_t (0.85 * (0.95 * r_test)) :=
    ball_subset_ball (by dsimp only [ρ_t]; linarith only [hrtest_pos])
  have hball_log : ∀ z ∈ ball c_t ρ_t,
      cm1PropIII11SectorLog θ_n z ∈ cm1PropIII11FullSector r_k r_hi θ_k ∧ Complex.exp (cm1PropIII11SectorLog θ_n z) = z := fun z hz => by
    have hz' : ‖z - (r_test : ℂ) * Complex.exp ((θ_n : ℂ) * I)‖ ≤ 0.08 * r_test := by
      simpa [c_t, ρ_t, dist_eq_norm] using (mem_ball.mp hz).le
    have hsp := cm1_propIII11_sector_log_spec (θ_c := θ_n) (ρ := r_test) (δ := 0.08 * r_test) hrtest_pos (by positivity) le_rfl hz'
    have hre_in : Real.log r_k < (cm1PropIII11SectorLog θ_n z).re ∧ (cm1PropIII11SectorLog θ_n z).re < Real.log r_hi := by
      have hre_eq : (cm1PropIII11SectorLog θ_n z).re = Real.log ‖z‖ := by simp [cm1PropIII11SectorLog]
      have hhi : ‖z‖ ≤ 1.08 * r_test := by
        have := norm_sub_norm_le z ((r_test : ℂ) * Complex.exp ((θ_n : ℂ) * I))
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrtest_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one] at this
        linarith only [this, hz']
      exact ⟨by rw [hre_eq]; exact Real.log_lt_log hrk_pos (by dsimp only [r_test, r_n] at hsp ⊢; linarith only [hsp.1, hrk_pos]),
        by rw [hre_eq]; exact Real.log_lt_log (by linarith only [hsp.1, hrtest_pos]) (by dsimp only [r_test, r_n] at hhi ⊢; linarith only [hhi, hr_2next, hrk_pos])⟩
    let u : ℂ := z * Complex.exp (-((θ_n : ℂ) * I))
    have hdiff : ‖u - (r_test : ℂ)‖ ≤ 0.08 * r_test := by
      have h1 : u - (r_test : ℂ) = (z - (r_test : ℂ) * Complex.exp ((θ_n : ℂ) * I)) * Complex.exp (-((θ_n : ℂ) * I)) := by
        dsimp only [u]; rw [sub_mul, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
      rw [h1, norm_mul, show -((θ_n : ℂ) * I) = ((-θ_n : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]; exact hz'
    have hure : 0.92 * r_test ≤ u.re := by
      have := (Complex.abs_re_le_norm _).trans hdiff; simp only [Complex.sub_re, Complex.ofReal_re] at this
      linarith only [(abs_le.mp this).1]
    have huim : |u.im| ≤ 0.08 * r_test := by
      have := (Complex.abs_im_le_norm _).trans hdiff; simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using this
    have hun_lo : 0.92 * r_test ≤ ‖u‖ := hure.trans (Complex.re_le_norm u)
    have hupos : 0 < ‖u‖ := by linarith only [hun_lo, hrtest_pos]
    have harg_half : |Complex.arg u| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by linarith only [hure, hrtest_pos]))
    have harg_le : |Complex.arg u| ≤ 0.15 := by
      have hsin_le : |Real.sin (Complex.arg u)| ≤ 0.09 := by
        rw [Complex.sin_arg, abs_div, abs_of_pos hupos, div_le_iff₀ hupos]; nlinarith only [huim, hun_lo, hrtest_pos]
      have hmul : (2 / Real.pi) * |Complex.arg u| ≤ |Real.sin (Complex.arg u)| := by
        rcases le_total 0 (Complex.arg u) with h0 | h0
        · rw [abs_of_nonneg h0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith only [(abs_lt.mp harg_half).2, Real.pi_pos]))]
          exact Real.mul_le_sin h0 (by linarith only [(abs_lt.mp harg_half).2])
        · rw [abs_of_nonpos h0, ← abs_neg (Real.sin (Complex.arg u)), ← Real.sin_neg,
            abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr h0)
              (by linarith only [(abs_lt.mp harg_half).1, Real.pi_pos]))]
          exact Real.mul_le_sin (neg_nonneg.mpr h0) (by linarith only [(abs_lt.mp harg_half).1])
      have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
      have hpi_pos : 0 < Real.pi := Real.pi_pos
      have h2 : 2 * |Complex.arg u| ≤ 0.09 * Real.pi := by
        have h4 := mul_le_mul_of_nonneg_right (hmul.trans hsin_le) hpi_pos.le
        have h5 : 2 / Real.pi * |Complex.arg u| * Real.pi = 2 * |Complex.arg u| := by field_simp [hpi_pos.ne']
        linarith only [h4, h5]
      nlinarith only [h2, hpi_lt]
    have him_eq : (cm1PropIII11SectorLog θ_n z).im = θ_n + Complex.arg u := by simp [cm1PropIII11SectorLog, u]
    refine ⟨⟨hre_in.1, hre_in.2, ?_, ?_⟩, hsp.2.2.1⟩
    · rw [him_eq]; dsimp only [θ_n]; linarith only [(abs_le.mp harg_le).1, Real.pi_gt_three]
    · rw [him_eq]; dsimp only [θ_n]; linarith only [(abs_le.mp harg_le).2, Real.pi_gt_three]
  let u_k_cart : ℂ → ℝ := fun z => st.u (cm1PropIII11SectorLog θ_n z)
  have huk_c : ContinuousOn u_k_cart (ball c_t ρ_t) := by
    have hu_c : ContinuousOn st.u (cm1PropIII11FullSector r_k r_hi θ_k) :=
      fun w hw => (st.hΨ_prop w hw).2.2.1.continuousAt.continuousWithinAt
    have hlog_c : ContinuousOn (cm1PropIII11SectorLog θ_n) (ball c_t ρ_t) := by
      intro z hz
      have hz' : ‖z - (r_test : ℂ) * Complex.exp ((θ_n : ℂ) * I)‖ ≤ 0.08 * r_test := by
        simpa [c_t, ρ_t, dist_eq_norm] using (mem_ball.mp hz).le
      have hsp := cm1_propIII11_sector_log_spec (θ_c := θ_n) (ρ := r_test) (δ := 0.08 * r_test) hrtest_pos (by positivity) le_rfl hz'
      have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by linarith only [hsp.1, hrtest_pos])
      let u_f : ℂ → ℂ := fun x => x * Complex.exp (-((θ_n : ℂ) * I))
      have huz_re : 0 < (u_f z).re := by
        have h1 : u_f z - (r_test : ℂ) = (z - (r_test : ℂ) * Complex.exp ((θ_n : ℂ) * I)) * Complex.exp (-((θ_n : ℂ) * I)) := by
          dsimp only [u_f]; rw [sub_mul, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
        have hdiff : ‖u_f z - (r_test : ℂ)‖ ≤ 0.08 * r_test := by
          rw [h1, norm_mul, show -((θ_n : ℂ) * I) = ((-θ_n : ℝ) : ℂ) * I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, mul_one]; exact hz'
        have := (Complex.abs_re_le_norm _).trans hdiff; simp only [Complex.sub_re, Complex.ofReal_re] at this
        linarith only [(abs_le.mp this).1, hrtest_pos]
      have hre_c : ContinuousAt (fun x : ℂ => (Real.log ‖x‖ : ℂ)) z :=
        Complex.continuous_ofReal.continuousAt.comp (continuous_norm.continuousAt.log (norm_ne_zero_iff.mpr hz_ne))
      have him_c : ContinuousAt (fun x : ℂ => ((θ_n + Complex.arg (u_f x) : ℝ) : ℂ) * I) z :=
        (Complex.continuous_ofReal.continuousAt.comp (continuousAt_const.add
          ((Complex.continuousAt_arg (Complex.mem_slitPlane_iff.mpr (Or.inl huz_re))).comp (continuous_id.mul continuous_const).continuousAt))).mul
          continuousAt_const
      exact (hre_c.add him_c).continuousWithinAt
    exact hu_c.comp hlog_c fun z hz => (hball_log z hz).1
  have hmiss_k : ∀ z ∈ ball c_t ρ_t, u_k_cart z ≠ v_lo_t z ∧ u_k_cart z ≠ v_hi_t z := fun z hz => by
    obtain ⟨hw_in, hw_exp⟩ := hball_log z hz
    have hΨU := (st.hΨ_prop _ hw_in).1
    have hπ : spatialGraphProjection 0 1 (Y (st.Ψ (cm1PropIII11SectorLog θ_n z))) = z := by
      rw [(st.hΨ_prop _ hw_in).2.1]
      apply Complex.ext
      · have := congrArg Complex.re hw_exp; simpa [spatialGraphProjection, Complex.equivRealProdCLM_symm_apply, logarithmicGraph] using this
      · have := congrArg Complex.im hw_exp; simpa [spatialGraphProjection, Complex.equivRealProdCLM_symm_apply, logarithmicGraph] using this
    have hY2 : Y (st.Ψ (cm1PropIII11SectorLog θ_n z)) 2 = u_k_cart z := by
      rw [(st.hΨ_prop _ hw_in).2.1]; rfl
    have h := hv_t_miss _ hΨU (by rw [hπ]; exact hball_sub hz)
    rwa [hπ, hY2] at h
  let a_test : Fin 3 → M := ![a0_t, a1_t, a2_t]
  have ha_t_Γ : ∀ i : Fin 3, a_test i ∈ Γ_arr i := fun i => by fin_cases i <;> assumption
  have ha_t_H : ∀ i : Fin 3, a_test i ∈ connectedComponentIn H_next (p_arr i) := fun i => by fin_cases i <;> assumption
  have ha_t_near : ∀ i : Fin 3, ‖spatialGraphProjection 0 1 (Y (a_test i)) - c_t‖ ≤ 1.5 * s_n := fun i => by
    fin_cases i
    · exact ha0_near
    · change ‖spatialGraphProjection 0 1 (Y a1_t) - c_t‖ ≤ 1.5 * s_n; rw [ha1_π]; simp [c_t, r_test, r_n, θ_n, s_n]; positivity
    · exact ha2_near
  have hz_in_ball : ∀ i : Fin 3, spatialGraphProjection 0 1 (Y (a_test i)) ∈ ball c_t ρ_t := fun i => by
    rw [mem_ball, dist_eq_norm]
    exact (ha_t_near i).trans_lt (by dsimp only [ρ_t, r_test, r_n, s_n]; linarith only [hrk_pos])
  have hmid_sand : v_lo_t (spatialGraphProjection 0 1 (Y (a_test i_mid))) < Y (a_test i_mid) 2 ∧
      Y (a_test i_mid) 2 < v_hi_t (spatialGraphProjection 0 1 (Y (a_test i_mid))) := by
    have hw_im_n : cm1PropIII11SectorLog θ_n (spatialGraphProjection 0 1 (Y (a_test i_mid))) ∈ cm1PropIII11FullSector r_n r_hi θ_n := by
      have hsp := cm1_propIII11_sector_log_spec (θ_c := θ_n) (ρ := r_test) (δ := 1.5 * s_n) hrtest_pos (by positivity)
        (by dsimp only [r_test, r_n, s_n]; linarith only [hrk_pos]) (ha_t_near i_mid)
      have hre_eq : (cm1PropIII11SectorLog θ_n (spatialGraphProjection 0 1 (Y (a_test i_mid)))).re =
          Real.log ‖spatialGraphProjection 0 1 (Y (a_test i_mid))‖ := by simp [cm1PropIII11SectorLog]
      have hnorm_ct : ‖c_t‖ = r_test := by
        dsimp only [c_t]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrtest_pos.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have hlo : r_test - 1.5 * s_n ≤ ‖spatialGraphProjection 0 1 (Y (a_test i_mid))‖ := by
        have := norm_sub_norm_le c_t (spatialGraphProjection 0 1 (Y (a_test i_mid)))
        rw [norm_sub_rev, hnorm_ct] at this
        linarith only [this, ha_t_near i_mid]
      have hhi : ‖spatialGraphProjection 0 1 (Y (a_test i_mid))‖ ≤ r_test + 1.5 * s_n := by
        have := norm_sub_norm_le (spatialGraphProjection 0 1 (Y (a_test i_mid))) c_t
        rw [hnorm_ct] at this
        linarith only [this, ha_t_near i_mid]
      have him := hsp.2.2.2.2.2; have harg := abs_lt.mp hsp.2.2.2.1
      exact ⟨by rw [hre_eq]; exact Real.log_lt_log hrn_pos (by dsimp only [r_test, r_n, s_n] at hlo ⊢; linarith only [hlo, hrk_pos]),
        by rw [hre_eq]; exact Real.log_lt_log (by linarith only [hsp.1, hrtest_pos]) (by dsimp only [r_test, r_n, s_n] at hhi ⊢; linarith only [hhi, hr_2next, hrk_pos]),
        by linarith only [him, harg.1, Real.pi_pos], by linarith only [him, harg.2, Real.pi_pos]⟩
    have hΨ_eq_a := hΨ'_mid r_test ⟨by dsimp only [r_test]; linarith only [hrn_pos], by dsimp only [r_test, r_n]; linarith only [hr_2next, hrk_pos]⟩
      (a_test i_mid) (ha_t_Γ i_mid) (ha_t_H i_mid) (ha_t_near i_mid) hw_im_n
    let w_m := cm1PropIII11SectorLog θ_n (spatialGraphProjection 0 1 (Y (a_test i_mid)))
    let seg : ℝ → ℂ := fun s => ((1 - s : ℝ) : ℂ) * w_test + (s : ℂ) * w_m
    have hseg_c : Continuous seg :=
      ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul continuous_const).add
        (Complex.continuous_ofReal.mul continuous_const)
    have hseg_in : ∀ s ∈ Icc (0 : ℝ) 1, seg s ∈ cm1PropIII11FullSector r_n r_hi θ_n := fun s hs => by
      have heq : seg s = (1 - s) • w_test + s • w_m := by simp [seg, Complex.real_smul]
      rw [heq]; exact cm1_propIII11_fullSector_convex r_n r_hi θ_n hwtest_in_next hw_im_n (by linarith only [hs.2]) hs.1 (by ring)
    have hseg_ball : ∀ s ∈ Icc (0 : ℝ) 1,
        spatialGraphProjection 0 1 (Y (Ψ' (seg s))) ∈ ball c_t (0.85 * (0.95 * r_test)) := fun s hs => by
      have hgr := (hΨ'_p (seg s) (hseg_in s hs)).2.1
      have hπ : spatialGraphProjection 0 1 (Y (Ψ' (seg s))) = Complex.exp (seg s) := by
        rw [hgr]; apply Complex.ext
        · simp [spatialGraphProjection, Complex.equivRealProdCLM_symm_apply, logarithmicGraph]
        · simp [spatialGraphProjection, Complex.equivRealProdCLM_symm_apply, logarithmicGraph]
      rw [hπ, mem_ball, dist_eq_norm]
      have hsp := cm1_propIII11_sector_log_spec (θ_c := θ_n) (ρ := r_test) (δ := 1.5 * s_n) hrtest_pos (by positivity)
        (by dsimp only [r_test, r_n, s_n]; linarith only [hrk_pos]) (ha_t_near i_mid)
      have hre_lo : 0.90 * r_test ≤ Real.exp (seg s).re := by
        have h1 : Real.log (0.90 * r_test) ≤ w_test.re := by simp [w_test]; exact Real.log_le_log (by positivity) (by linarith only [hrtest_pos])
        have h2 : Real.log (0.90 * r_test) ≤ w_m.re := by
          simp only [w_m, cm1PropIII11SectorLog, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
            Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
          exact Real.log_le_log (by positivity) (by dsimp only [r_test, r_n, s_n] at hsp ⊢; linarith only [hsp.1, hrk_pos])
        have hre_eq : (seg s).re = (1 - s) * w_test.re + s * w_m.re := by simp [seg]
        rw [← Real.exp_log (by positivity : (0 : ℝ) < 0.90 * r_test)]; exact Real.exp_le_exp.mpr (by rw [hre_eq]; nlinarith only [h1, h2, hs.1, hs.2])
      have hre_hi : Real.exp (seg s).re ≤ 1.10 * r_test := by
        have hhi : ‖spatialGraphProjection 0 1 (Y (a_test i_mid))‖ ≤ r_test + 1.5 * s_n := by
          have := norm_sub_norm_le (spatialGraphProjection 0 1 (Y (a_test i_mid))) c_t
          rw [show ‖c_t‖ = r_test from by dsimp only [c_t]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrtest_pos.le,
            Complex.norm_exp_ofReal_mul_I, mul_one]] at this
          linarith only [this, ha_t_near i_mid]
        have h1 : w_test.re ≤ Real.log (1.10 * r_test) := by simp [w_test]; exact Real.log_le_log hrtest_pos (by linarith only [hrtest_pos])
        have h2 : w_m.re ≤ Real.log (1.10 * r_test) := by
          simp only [w_m, cm1PropIII11SectorLog, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
            Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
          exact Real.log_le_log (by linarith only [hsp.1, hrtest_pos]) (by dsimp only [r_test, r_n, s_n] at hhi ⊢; linarith only [hhi, hrk_pos])
        have hre_eq : (seg s).re = (1 - s) * w_test.re + s * w_m.re := by simp [seg]
        rw [← Real.exp_log (by positivity : (0 : ℝ) < 1.10 * r_test)]; exact Real.exp_le_exp.mpr (by rw [hre_eq]; nlinarith only [h1, h2, hs.1, hs.2])
      have hang : |(seg s).im - θ_n| ≤ Real.pi / 5 := abs_le.mpr ⟨by linarith only [(hseg_in s hs).2.2.1], by linarith only [(hseg_in s hs).2.2.2]⟩
      have hcos := cm1_propIII11_cos_ge_080 hang
      have hsq : ‖Complex.exp (seg s) - c_t‖ ^ 2 ≤ (0.68 * r_test) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        have hre : (Complex.exp (seg s) - c_t).re = Real.exp (seg s).re * Real.cos (seg s).im - r_test * Real.cos θ_n := by
          simp [c_t, Complex.exp_re, Complex.exp_ofReal_mul_I_im]
        have him : (Complex.exp (seg s) - c_t).im = Real.exp (seg s).re * Real.sin (seg s).im - r_test * Real.sin θ_n := by
          simp [c_t, Complex.exp_im, Complex.exp_ofReal_mul_I_re]
        rw [hre, him]
        have htr : (Real.exp (seg s).re * Real.cos (seg s).im - r_test * Real.cos θ_n) *
              (Real.exp (seg s).re * Real.cos (seg s).im - r_test * Real.cos θ_n) +
            (Real.exp (seg s).re * Real.sin (seg s).im - r_test * Real.sin θ_n) *
              (Real.exp (seg s).re * Real.sin (seg s).im - r_test * Real.sin θ_n) =
            Real.exp (seg s).re ^ 2 + r_test ^ 2 - 2 * Real.exp (seg s).re * r_test * Real.cos ((seg s).im - θ_n) := by
          rw [Real.cos_sub]
          linear_combination Real.exp (seg s).re ^ 2 * Real.cos_sq_add_sin_sq (seg s).im + r_test ^ 2 * Real.cos_sq_add_sin_sq θ_n
        rw [htr]
        have hprod : 2 * Real.exp (seg s).re * r_test * 0.80 ≤ 2 * Real.exp (seg s).re * r_test * Real.cos ((seg s).im - θ_n) :=
          mul_le_mul_of_nonneg_left hcos (by positivity)
        have hsq_e : (Real.exp (seg s).re - 0.80 * r_test) ^ 2 ≤ (0.30 * r_test) ^ 2 := by nlinarith only [hre_lo, hre_hi, hrtest_pos]
        nlinarith only [hprod, hsq_e, hrtest_pos]
      nlinarith only [hsq, norm_nonneg (Complex.exp (seg s) - c_t), hrtest_pos]
    have hpc : IsPreconnected ((Ψ' ∘ seg) '' Icc (0 : ℝ) 1) :=
      isPreconnected_Icc.image _ (hΨ'_c.comp hseg_c.continuousOn hseg_in)
    have hπ0 : spatialGraphProjection 0 1 (Y (Ψ' w_test)) = c_t := by
      rw [(hΨ'_p w_test hwtest_in_next).2.1]
      have h1 : spatialGraphProjection 0 1 (logarithmicGraph u' w_test) = Complex.exp w_test := by
        apply Complex.ext <;> simp [spatialGraphProjection, Complex.equivRealProdCLM_symm_apply, logarithmicGraph]
      rw [h1]; dsimp only [w_test, c_t]; rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hrtest_pos]
    have hY0 : Y (Ψ' w_test) 2 = u' w_test := by rw [(hΨ'_p w_test hwtest_in_next).2.1]; rfl
    have hlo := cm1_propIII11_barrier_ivt contY hvlo_t_sm.continuousOn (fun q hq hB => (hv_t_miss q hq hB).1)
      (a := Ψ' w_test) (b := a_test i_mid) hpc
      ⟨0, left_mem_Icc.mpr zero_le_one, by simp [seg]⟩ ⟨1, right_mem_Icc.mpr zero_le_one, by simp [seg]; exact hΨ_eq_a⟩
      (by rintro _ ⟨s, hs, rfl⟩; exact ⟨(hΨ'_p _ (hseg_in s hs)).1, hseg_ball s hs⟩)
      (Or.inr rfl) (by rw [hπ0, hY0]; dsimp only [c_t, w_test, r_test, r_n, θ_n]; linarith only [hmid_t.1])
    have hhi := cm1_propIII11_barrier_ivt contY hvhi_t_sm.continuousOn (fun q hq hB => (hv_t_miss q hq hB).2)
      (a := Ψ' w_test) (b := a_test i_mid) hpc
      ⟨0, left_mem_Icc.mpr zero_le_one, by simp [seg]⟩ ⟨1, right_mem_Icc.mpr zero_le_one, by simp [seg]; exact hΨ_eq_a⟩
      (by rintro _ ⟨s, hs, rfl⟩; exact ⟨(hΨ'_p _ (hseg_in s hs)).1, hseg_ball s hs⟩)
      (Or.inl rfl) (by rw [hπ0, hY0]; dsimp only [c_t, w_test, r_test, r_n, θ_n]; linarith only [hmid_t.2])
    exact ⟨by linarith only [hlo], by linarith only [hhi]⟩
  exact cm1_propIII11_mid_index_eq_one (y := fun i => Y (a_test i) 2) huk_c (hvlo_t_sm.continuousOn.mono hball_sub)
    (hvhi_t_sm.continuousOn.mono hball_sub)
    hmiss_k hz_in_ball (by simpa [a_test, u_k_cart] using ha0_lt) (by simpa [a_test, u_k_cart] using ha1_eq)
    (by simpa [a_test, u_k_cart] using ha2_gt)
    hbm hbt hmt (hbot_t (a_test i_bot) (ha_t_Γ i_bot) (ha_t_H i_bot) (ha_t_near i_bot))
    hmid_sand.1 hmid_sand.2 (htop_t (a_test i_top) (ha_t_Γ i_top) (ha_t_H i_top) (ha_t_near i_top))

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_propIII11_stepadv_mid_index_eq_one
