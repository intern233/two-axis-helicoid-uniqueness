import TwoAxisHelicoid.CM1PropIII11StepBase

/-!
# CM I Proposition III.1.1 — Stage 4B-1: Step Seeds & O_38 Separation (`CM1PropIII11StepSeed`)
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Function Topology Metric InnerProductSpace Manifold
open scoped Topology ContDiff Manifold RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

private lemma cm1_stepseed_between_near_p0
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (contY : Continuous Y)
    {U_loc : Set M} {pstar : M} {s_k r_k r_hi h_slab θ_k : ℝ}
    (hrk_pos : 0 < r_k) (hr_next_lt : 1200 * r_k < r_hi)
    (st : CM1PropIII11SectorState Y U_loc pstar s_k r_k r_hi h_slab θ_k)
    {v_lo v_hi : ℂ → ℝ}
    (hvlo_c : ContinuousOn v_lo (ball (((5 * r_k : ℝ) : ℂ) * Complex.exp ((θ_k : ℂ) * I)) (0.85 * (0.95 * (5 * r_k)))))
    (hvhi_c : ContinuousOn v_hi (ball (((5 * r_k : ℝ) : ℂ) * Complex.exp ((θ_k : ℂ) * I)) (0.85 * (0.95 * (5 * r_k)))))
    (hv_miss : ∀ q ∈ U_loc,
      spatialGraphProjection 0 1 (Y q) ∈ ball (((5 * r_k : ℝ) : ℂ) * Complex.exp ((θ_k : ℂ) * I)) (0.85 * (0.95 * (5 * r_k))) →
      Y q 2 ≠ v_lo (spatialGraphProjection 0 1 (Y q)) ∧ Y q 2 ≠ v_hi (spatialGraphProjection 0 1 (Y q)))
    (hwmn_in : ((Real.log (5 * r_k) : ℂ) + ((θ_k + Real.pi / 8 : ℝ) : ℂ) * I) ∈ cm1PropIII11FullSector r_k r_hi θ_k)
    (ham'_lo : v_lo (spatialGraphProjection 0 1 (Y (st.Ψ ((Real.log (5 * r_k) : ℂ) + ((θ_k + Real.pi / 8 : ℝ) : ℂ) * I)))) <
      Y (st.Ψ ((Real.log (5 * r_k) : ℂ) + ((θ_k + Real.pi / 8 : ℝ) : ℂ) * I)) 2)
    (ham'_hi : Y (st.Ψ ((Real.log (5 * r_k) : ℂ) + ((θ_k + Real.pi / 8 : ℝ) : ℂ) * I)) 2 <
      v_hi (spatialGraphProjection 0 1 (Y (st.Ψ ((Real.log (5 * r_k) : ℂ) + ((θ_k + Real.pi / 8 : ℝ) : ℂ) * I))))) :
    ∀ z : ℂ, ‖z - ((5 * r_k : ℝ) : ℂ) * Complex.exp (((θ_k + Real.pi / 8 : ℝ) : ℂ) * I)‖ ≤ 0.01 * (5 * r_k) →
      v_lo z < st.u (cm1PropIII11SectorLog (θ_k + Real.pi / 8) z) ∧
      st.u (cm1PropIII11SectorLog (θ_k + Real.pi / 8) z) < v_hi z := by
  intro z hz
  let r_a : ℝ := 5 * r_k
  let θ_n : ℝ := θ_k + Real.pi / 8
  have hra_pos : 0 < r_a := by dsimp only [r_a]; positivity
  let w_mn : ℂ := (Real.log r_a : ℂ) + (θ_n : ℂ) * I
  let w_z : ℂ := cm1PropIII11SectorLog θ_n z
  have hwz_in : w_z ∈ cm1PropIII11FullSector r_k r_hi θ_k :=
    cm1_propIII11_step_seed_near_p0_log_in_prev hrk_pos hr_next_lt hz
  have hsp_z := cm1_propIII11_sector_log_spec (θ_c := θ_n) (ρ := r_a) (δ := 0.01 * r_a)
    hra_pos (by positivity) (by linarith only [hra_pos]) hz
  let seg : ℝ → ℂ := fun s => ((1 - s : ℝ) : ℂ) * w_mn + (s : ℂ) * w_z
  have hseg_cont : Continuous seg :=
    ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul continuous_const).add
      (Complex.continuous_ofReal.mul continuous_const)
  have hseg_in : ∀ s ∈ Icc (0 : ℝ) 1, seg s ∈ cm1PropIII11FullSector r_k r_hi θ_k := fun s hs => by
    have heq : seg s = (1 - s) • w_mn + s • w_z := by simp [seg, Complex.real_smul]
    rw [heq]; exact cm1_propIII11_fullSector_convex r_k r_hi θ_k hwmn_in hwz_in (by linarith only [hs.2]) hs.1 (by ring)
  have hseg_ball : ∀ s ∈ Icc (0 : ℝ) 1,
      spatialGraphProjection 0 1 (Y (st.Ψ (seg s))) ∈ ball ((r_a : ℂ) * Complex.exp ((θ_k : ℂ) * I)) (0.85 * (0.95 * r_a)) := fun s hs => by
    have hgr := (st.hΨ_prop (seg s) (hseg_in s hs)).2.1
    have hπ : spatialGraphProjection 0 1 (Y (st.Ψ (seg s))) = Complex.exp (seg s) := by
      rw [hgr]; apply Complex.ext
      · simp [spatialGraphProjection, Complex.equivRealProdCLM_symm_apply, logarithmicGraph]
      · simp [spatialGraphProjection, Complex.equivRealProdCLM_symm_apply, logarithmicGraph]
    rw [hπ, mem_ball, dist_eq_norm]
    have hre_lo : 0.99 * r_a ≤ Real.exp (seg s).re := by
      have hw1 : Real.log (0.99 * r_a) ≤ w_mn.re := by
        simp only [w_mn, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
        exact Real.log_le_log (by positivity) (by linarith only [hra_pos])
      have hw2 : Real.log (0.99 * r_a) ≤ w_z.re := by
        have hz_lo : 0.99 * r_a ≤ ‖z‖ := by
          have h1 := norm_sub_norm_le ((r_a : ℂ) * Complex.exp ((θ_n : ℂ) * I)) z
          rw [norm_sub_rev, norm_mul, Complex.norm_real, Real.norm_of_nonneg hra_pos.le,
            Complex.norm_exp_ofReal_mul_I, mul_one] at h1
          linarith only [h1, hz]
        simp only [w_z, cm1PropIII11SectorLog, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
        exact Real.log_le_log (by positivity) hz_lo
      have hre_eq : (seg s).re = (1 - s) * w_mn.re + s * w_z.re := by simp [seg]
      rw [← Real.exp_log (by positivity : (0 : ℝ) < 0.99 * r_a)]; exact Real.exp_le_exp.mpr (by rw [hre_eq]; nlinarith only [hw1, hw2, hs.1, hs.2])
    have hre_hi : Real.exp (seg s).re ≤ 1.01 * r_a := by
      have hz_hi : ‖z‖ ≤ 1.01 * r_a := by
        have := norm_sub_norm_le z ((r_a : ℂ) * Complex.exp ((θ_n : ℂ) * I))
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hra_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one] at this
        linarith only [this, hz]
      have hw1 : w_mn.re ≤ Real.log (1.01 * r_a) := by
        simp only [w_mn, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
        exact Real.log_le_log hra_pos (by linarith only [hra_pos])
      have hw2 : w_z.re ≤ Real.log (1.01 * r_a) := by
        simp only [w_z, cm1PropIII11SectorLog, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
        exact Real.log_le_log (by linarith only [hsp_z.1, hra_pos]) hz_hi
      have hre_eq : (seg s).re = (1 - s) * w_mn.re + s * w_z.re := by simp [seg]
      rw [← Real.exp_log (by positivity : (0 : ℝ) < 1.01 * r_a)]; exact Real.exp_le_exp.mpr (by rw [hre_eq]; nlinarith only [hw1, hw2, hs.1, hs.2])
    have hang : |(seg s).im - θ_k| ≤ Real.pi / 5 := abs_le.mpr ⟨by linarith only [(hseg_in s hs).2.2.1], by linarith only [(hseg_in s hs).2.2.2]⟩
    have hcos : (0.80 : ℝ) ≤ Real.cos ((seg s).im - θ_k) := cm1_propIII11_cos_ge_080 hang
    have hsq : ‖Complex.exp (seg s) - (r_a : ℂ) * Complex.exp ((θ_k : ℂ) * I)‖ ^ 2 ≤ (0.68 * r_a) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hre : (Complex.exp (seg s) - (r_a : ℂ) * Complex.exp ((θ_k : ℂ) * I)).re =
          Real.exp (seg s).re * Real.cos (seg s).im - r_a * Real.cos θ_k := by
        simp [Complex.exp_re, Complex.exp_ofReal_mul_I_im]
      have him : (Complex.exp (seg s) - (r_a : ℂ) * Complex.exp ((θ_k : ℂ) * I)).im =
          Real.exp (seg s).re * Real.sin (seg s).im - r_a * Real.sin θ_k := by
        simp [Complex.exp_im, Complex.exp_ofReal_mul_I_re]
      rw [hre, him]
      have htr : (Real.exp (seg s).re * Real.cos (seg s).im - r_a * Real.cos θ_k) *
            (Real.exp (seg s).re * Real.cos (seg s).im - r_a * Real.cos θ_k) +
          (Real.exp (seg s).re * Real.sin (seg s).im - r_a * Real.sin θ_k) *
            (Real.exp (seg s).re * Real.sin (seg s).im - r_a * Real.sin θ_k) =
          Real.exp (seg s).re ^ 2 + r_a ^ 2 - 2 * Real.exp (seg s).re * r_a * Real.cos ((seg s).im - θ_k) := by
        rw [Real.cos_sub]
        linear_combination Real.exp (seg s).re ^ 2 * Real.cos_sq_add_sin_sq (seg s).im + r_a ^ 2 * Real.cos_sq_add_sin_sq θ_k
      rw [htr]
      have hprod : 2 * Real.exp (seg s).re * r_a * 0.80 ≤ 2 * Real.exp (seg s).re * r_a * Real.cos ((seg s).im - θ_k) :=
        mul_le_mul_of_nonneg_left hcos (by positivity)
      have hsq_e : (Real.exp (seg s).re - 0.80 * r_a) ^ 2 ≤ (0.30 * r_a) ^ 2 := by
        nlinarith only [hre_lo, hre_hi, hra_pos]
      nlinarith only [hprod, hsq_e, hra_pos]
    nlinarith only [hsq, norm_nonneg (Complex.exp (seg s) - (r_a : ℂ) * Complex.exp ((θ_k : ℂ) * I)), hra_pos]
  have hpc : IsPreconnected ((st.Ψ ∘ seg) '' Icc (0 : ℝ) 1) :=
    isPreconnected_Icc.image _ (st.hΨ_cont.comp hseg_cont.continuousOn hseg_in)
  have hπ_wz : spatialGraphProjection 0 1 (Y (st.Ψ w_z)) = z := by
    rw [(st.hΨ_prop w_z hwz_in).2.1]
    have hexp : Complex.exp w_z = z := hsp_z.2.2.1
    apply Complex.ext
    · have := congrArg Complex.re hexp; simpa [spatialGraphProjection, Complex.equivRealProdCLM_symm_apply, logarithmicGraph] using this
    · have := congrArg Complex.im hexp; simpa [spatialGraphProjection, Complex.equivRealProdCLM_symm_apply, logarithmicGraph] using this
  have hY2_wz : Y (st.Ψ w_z) 2 = st.u w_z := by rw [(st.hΨ_prop w_z hwz_in).2.1]; rfl
  have h0_mem : st.Ψ w_mn ∈ (st.Ψ ∘ seg) '' Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.mpr zero_le_one, by simp [seg]⟩
  have h1_mem : st.Ψ w_z ∈ (st.Ψ ∘ seg) '' Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.mpr zero_le_one, by simp [seg]⟩
  have hlo := cm1_propIII11_barrier_ivt contY hvlo_c (fun q hq hB => (hv_miss q hq hB).1) hpc
    h0_mem h1_mem (by rintro _ ⟨s, hs, rfl⟩; exact ⟨(st.hΨ_prop _ (hseg_in s hs)).1, hseg_ball s hs⟩)
    (Or.inr rfl) (by linarith only [ham'_lo])
  have hhi := cm1_propIII11_barrier_ivt contY hvhi_c (fun q hq hB => (hv_miss q hq hB).2) hpc
    h0_mem h1_mem (by rintro _ ⟨s, hs, rfl⟩; exact ⟨(st.hΨ_prop _ (hseg_in s hs)).1, hseg_ball s hs⟩)
    (Or.inl rfl) (by linarith only [ham'_hi])
  rw [hπ_wz, hY2_wz] at hlo hhi
  exact ⟨by linarith only [hlo], by linarith only [hhi]⟩

private lemma cm1_stepseed_gamma_to_ps
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} {U_loc : Set M} {pstar : M}
    {s_k r_k r_hi h_slab θ_k : ℝ} (hs_pos : 0 < s_k) (hr_k_eq : r_k = 200 * s_k)
    (hh_tiny : h_slab ≤ s_k / (4 * 10 ^ 9))
    (hUloc_slab : ∀ q ∈ closure U_loc, |Y q 2| ≤ h_slab)
    (st : CM1PropIII11SectorState Y U_loc pstar s_k r_k r_hi h_slab θ_k)
    {Γ : Set M} (hΓU : Γ ⊆ U_loc) (hΓall : Γ ⊆ st.Γ_bot ∪ st.Γ_mid ∪ st.Γ_top)
    (hΓt : catenoid_monotone_tight (coordinateToEuclidean ∘ Y) Γ (s_k / 4))
    (hΓc : ∃ b ∈ Γ, b ∈ connectedComponentIn (U_loc ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (0 : 𝔼) (2.5 * s_k)) pstar)
    {a : M} (haΓ : a ∈ Γ)
    (ha_near : ‖spatialGraphProjection 0 1 (Y a) - ((5 * r_k : ℝ) : ℂ) * Complex.exp ((θ_k : ℂ) * I)‖ ≤ 1.5 * s_k) :
    let r_a : ℝ := 5 * r_k
    let θ_n : ℝ := θ_k + Real.pi / 8
    let p₀ : Fin 3 → ℝ := ![r_a * Real.cos θ_n, r_a * Real.sin θ_n, 0]
    let e_n : Fin 3 → ℝ := ![Real.cos θ_n, Real.sin θ_n, 0]
    let B_step : ℝ := 0.25 * r_a
    let O_behind : Set M := {q ∈ U_loc | ⟪coordinateToEuclidean (Y q - p₀), coordinateToEuclidean e_n⟫ < B_step / 5}
    let O_core : Set M := U_loc ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (0 : 𝔼) (2.5 * (6 * r_k))
    a ∈ connectedComponentIn O_behind pstar ∧ a ∈ connectedComponentIn O_core pstar := by
  intro r_a θ_n p₀ e_n B_step O_behind O_core
  let X : M → 𝔼 := fun q => coordinateToEuclidean (Y q)
  have hrk_pos : 0 < r_k := by linarith only [hs_pos, hr_k_eq]
  have hra_pos : 0 < r_a := by dsimp only [r_a]; positivity
  have hcos8 := cm1_propIII11_cos_pi_div_eight_bounds
  have hen_unit : ‖coordinateToEuclidean e_n‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    change √(((Real.cos θ_n) ^ 2 + (Real.sin θ_n) ^ 2) + 0 ^ 2) = 1
    have h1 : (Real.cos θ_n) ^ 2 + (Real.sin θ_n) ^ 2 + 0 ^ 2 = 1 := by
      linear_combination Real.cos_sq_add_sin_sq θ_n
    rw [h1, Real.sqrt_one]
  have hinner_en : ∀ q : M,
      ⟪coordinateToEuclidean (Y q - p₀), coordinateToEuclidean e_n⟫ =
        Y q 0 * Real.cos θ_n + Y q 1 * Real.sin θ_n - r_a := fun q => by
    rw [PiLp.inner_apply]; simp only [Fin.sum_univ_three, coordinateToEuclidean_apply, RCLike.inner_apply, conj_trivial]
    change Real.cos θ_n * (Y q 0 - r_a * Real.cos θ_n) + Real.sin θ_n * (Y q 1 - r_a * Real.sin θ_n) +
      0 * (Y q 2 - 0) = Y q 0 * Real.cos θ_n + Y q 1 * Real.sin θ_n - r_a
    linear_combination -r_a * Real.cos_sq_add_sin_sq θ_n
  have hnorm_le_proj_z : ∀ q : M, ‖X q‖ ≤ ‖spatialGraphProjection 0 1 (Y q)‖ + |Y q 2| := fun q => by
    have hsq : ‖X q‖ ^ 2 = ‖spatialGraphProjection 0 1 (Y q)‖ ^ 2 + |Y q 2| ^ 2 := by
      dsimp only [X]; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      change ‖Y q 0‖ ^ 2 + ‖Y q 1‖ ^ 2 + ‖Y q 2‖ ^ 2 = Y q 0 * Y q 0 + Y q 1 * Y q 1 + |Y q 2| ^ 2
      simp only [Real.norm_eq_abs, sq_abs]; ring
    nlinarith only [hsq, norm_nonneg (X q), norm_nonneg (spatialGraphProjection 0 1 (Y q)), abs_nonneg (Y q 2)]
  have hcore_to_Ob : ∀ q ∈ U_loc ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (0 : 𝔼) (2.5 * s_k),
      q ∈ O_behind ∧ q ∈ O_core := fun q hq => by
    have hqn : ‖X q‖ < 2.5 * s_k := by simpa [X, mem_ball_zero_iff] using hq.2
    have hcs := (abs_le.mp (abs_real_inner_le_norm (X q) (coordinateToEuclidean e_n))).2
    rw [hen_unit, mul_one] at hcs
    have hdot_q : ⟪coordinateToEuclidean (Y q - p₀), coordinateToEuclidean e_n⟫ =
        ⟪X q, coordinateToEuclidean e_n⟫ - r_a := by
      rw [map_sub, inner_sub_left]
      have hp0_dot : ⟪coordinateToEuclidean p₀, coordinateToEuclidean e_n⟫ = r_a := by
        rw [PiLp.inner_apply]; simp only [Fin.sum_univ_three, coordinateToEuclidean_apply, RCLike.inner_apply, conj_trivial]
        change Real.cos θ_n * (r_a * Real.cos θ_n) + Real.sin θ_n * (r_a * Real.sin θ_n) + 0 * 0 = r_a
        linear_combination r_a * Real.cos_sq_add_sin_sq θ_n
      rw [hp0_dot]
    refine ⟨⟨hq.1, ?_⟩, ⟨hq.1, mem_ball_zero_iff.mpr ?_⟩⟩
    · rw [hdot_q]; dsimp only [B_step, r_a] at hqn ⊢; linarith only [hcs, hqn, hr_k_eq, hs_pos]
    · show ‖X q‖ < 2.5 * (6 * r_k); linarith only [hqn, hr_k_eq, hs_pos]
  obtain ⟨b, hbΓ, hb_core⟩ := hΓc
  have hb_norm : ‖X b‖ < 2.5 * s_k := by
    have h1 := (connectedComponentIn_subset _ _ hb_core).2; simpa [X, mem_ball_zero_iff] using h1
  have ha_norm : ‖X a‖ < 1.002 * r_a := by
    have hπ : ‖spatialGraphProjection 0 1 (Y a)‖ ≤ r_a + 1.5 * s_k := by
      have := norm_sub_norm_le (spatialGraphProjection 0 1 (Y a)) ((r_a : ℂ) * Complex.exp ((θ_k : ℂ) * I))
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hra_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one] at this
      linarith only [this, ha_near]
    have hz := hUloc_slab a (subset_closure (hΓU haΓ))
    have hle := hnorm_le_proj_z a
    dsimp only [r_a] at hπ ⊢; linarith only [hle, hπ, hz, hh_tiny, hr_k_eq, hs_pos]
  have hdab : dist (X a) (X b) < 1.005 * r_a := by
    have htri : dist (X a) (X b) ≤ ‖X a‖ + ‖X b‖ := by
      rw [dist_eq_norm]; exact norm_sub_le (X a) (X b)
    dsimp only [r_a] at ha_norm ⊢; linarith only [htri, ha_norm, hb_norm, hr_k_eq, hs_pos]
  have hball_sub : Γ ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (X b) (2 * (s_k / 4) + dist (X a) (X b)) ⊆
      O_behind ∩ O_core := by
    intro q hq
    have hqd : dist (X q) (X b) < 2 * (s_k / 4) + dist (X a) (X b) := mem_ball.mp hq.2
    have hqn : ‖X q‖ < 1.008 * r_a := by
      have htri : ‖X q‖ ≤ dist (X q) (X b) + ‖X b‖ := by
        rw [dist_eq_norm]; conv_lhs => rw [show X q = (X q - X b) + X b by abel]
        exact norm_add_le _ _
      dsimp only [r_a] at hdab ⊢; linarith only [htri, hqd, hdab, hb_norm, hr_k_eq, hs_pos]
    obtain ⟨ρ, hρ_in, hρ_near⟩ := st.hΓ_near q (hΓall hq.1)
    have hπq_le : ‖spatialGraphProjection 0 1 (Y q)‖ ≤ ‖X q‖ := by
      have h := cm1_propIII11_proj_dist_le (Y q) 0
      simpa [X, dist_zero_right] using h
    have hρ_le : ρ ≤ 1.010 * r_a := by
      have htri := norm_sub_norm_le ((ρ : ℂ) * Complex.exp ((θ_k : ℂ) * I)) (spatialGraphProjection 0 1 (Y q))
      rw [norm_sub_rev, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_in.1, Complex.norm_exp_ofReal_mul_I, mul_one] at htri
      dsimp only [r_a] at hqn ⊢; linarith only [htri, hρ_near, hπq_le, hqn, hr_k_eq, hs_pos]
    have hOb_q : q ∈ O_behind := by
      refine ⟨hΓU hq.1, ?_⟩
      rw [hinner_en]
      let ζ : ℂ := spatialGraphProjection 0 1 (Y q) - (ρ : ℂ) * Complex.exp ((θ_k : ℂ) * I)
      have hY0 : Y q 0 = ρ * Real.cos θ_k + ζ.re := by
        have h := congrArg Complex.re (show spatialGraphProjection 0 1 (Y q) = (ρ : ℂ) * Complex.exp ((θ_k : ℂ) * I) + ζ by dsimp only [ζ]; ring)
        simp only [spatialGraphProjection, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          ContinuousLinearMap.prod_apply, ContinuousLinearMap.proj_apply, Complex.equivRealProdCLM_symm_apply,
          Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
          Complex.exp_ofReal_mul_I_re, mul_zero, zero_mul, add_zero, sub_zero] at h
        exact h
      have hY1 : Y q 1 = ρ * Real.sin θ_k + ζ.im := by
        have h := congrArg Complex.im (show spatialGraphProjection 0 1 (Y q) = (ρ : ℂ) * Complex.exp ((θ_k : ℂ) * I) + ζ by dsimp only [ζ]; ring)
        simp only [spatialGraphProjection, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          ContinuousLinearMap.prod_apply, ContinuousLinearMap.proj_apply, Complex.equivRealProdCLM_symm_apply,
          Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_im,
          Complex.exp_ofReal_mul_I_im, mul_one, zero_mul, zero_add, add_zero] at h
        exact h
      rw [hY0, hY1]
      have htr : (ρ * Real.cos θ_k + ζ.re) * Real.cos θ_n + (ρ * Real.sin θ_k + ζ.im) * Real.sin θ_n =
          ρ * Real.cos (Real.pi / 8) + (ζ.re * Real.cos θ_n + ζ.im * Real.sin θ_n) := by
        have hsub : θ_n - θ_k = Real.pi / 8 := by dsimp only [θ_n]; ring
        rw [← hsub, Real.cos_sub]; ring
      rw [htr]
      have hζ_dot : ζ.re * Real.cos θ_n + ζ.im * Real.sin θ_n ≤ 1.5 * s_k := by
        have h1 := Complex.re_le_norm (ζ * Complex.exp (((-θ_n : ℝ) : ℂ) * I))
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one] at h1
        have hre_z : (ζ * Complex.exp (((-θ_n : ℝ) : ℂ) * I)).re = ζ.re * Real.cos θ_n + ζ.im * Real.sin θ_n := by
          rw [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]; ring
        rw [hre_z] at h1; exact h1.trans hρ_near
      have hρ_prod : ρ * Real.cos (Real.pi / 8) ≤ (1.010 * r_a) * 0.93 := by nlinarith only [hρ_le, hρ_in.1, hcos8.1, hcos8.2, hra_pos]
      dsimp only [B_step, r_a] at hρ_prod ⊢; linarith only [hρ_prod, hζ_dot, hr_k_eq, hs_pos]
    have hOc_q : q ∈ O_core := ⟨hΓU hq.1, mem_ball_zero_iff.mpr (by show ‖X q‖ < 2.5 * (6 * r_k); dsimp only [r_a] at hqn; linarith only [hqn, hrk_pos])⟩
    exact ⟨hOb_q, hOc_q⟩
  have ha_b := hΓt b hbΓ a haΓ
  have ha_Ob : a ∈ connectedComponentIn O_behind b :=
    connectedComponentIn_mono b (hball_sub.trans inter_subset_left) ha_b
  have ha_Oc : a ∈ connectedComponentIn O_core b :=
    connectedComponentIn_mono b (hball_sub.trans inter_subset_right) ha_b
  have hb_Ob : b ∈ connectedComponentIn O_behind pstar :=
    connectedComponentIn_mono pstar (fun q hq => (hcore_to_Ob q hq).1) hb_core
  have hb_Oc : b ∈ connectedComponentIn O_core pstar :=
    connectedComponentIn_mono pstar (fun q hq => (hcore_to_Ob q hq).2) hb_core
  exact ⟨by rwa [← connectedComponentIn_eq hb_Ob] at ha_Ob, by rwa [← connectedComponentIn_eq hb_Oc] at ha_Oc⟩

/-- **Stage 4B-1 (Step Seeds & Separation in `O_38`)**:
advances `(a_b, a_m, a_t)` from `c_k = r_a e^{i θ_k}` to `(a_b', a_m', a_t')` near `p₀ = r_a e^{i θ_n}`
(`r_a = 5 r_k`, `θ_n = θ_k + π / 8`), builds connecting paths inside
`{⟪X (Y q - p₀), e_n⟫ ≤ B_step / 5}`, separates `a_b', a_m', a_t'` pairwise in `O_38`, and proves
`Y a_b' 2 < st.u (log_n (π (Y a_b')))` and `st.u (log_n (π (Y a_t'))) < Y a_t' 2`. -/
theorem cm1_propIII11_step_seeds
    {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (embedded : IsClosedEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {R_loc : ℝ} (_hR_loc : 0 < R_loc)
    {U_loc : Set M} {pstar : M} (hUloc_open : IsOpen U_loc) (hps_mem : pstar ∈ U_loc)
    (D_loc : closedBall (0 : ℂ) 1 ≃ₜ closure U_loc)
    (hDloc : ∀ z : closedBall (0 : ℂ) 1, z.1 ∈ ball (0 : ℂ) 1 ↔ (D_loc z).1 ∈ U_loc)
    (hUloc_maps : MapsTo (coordinateToEuclidean ∘ Y) U_loc (ball (0 : 𝔼) R_loc))
    (hUloc_fr : ∀ q ∈ frontier U_loc, coordinateToEuclidean (Y q) ∈ sphere (0 : 𝔼) R_loc)
    (htransv_loc : ∀ q : M, dist (coordinateToEuclidean (Y q)) (0 : 𝔼) = R_loc → ∃ a : M,
      q ∈ (chartAt ℂ a).source ∧ ∃ v : ℂ,
        ⟪coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ a).symm) ((chartAt ℂ a) q) v),
          (0 : 𝔼) - coordinateToEuclidean (Y q)⟫ ≠ 0)
    {s_k r_k r_hi h_slab θ_k : ℝ} (hs_pos : 0 < s_k) (hr_k_eq : r_k = 200 * s_k)
    (hr_next_lt : 1200 * r_k < r_hi) (hr_hi_le : r_hi ≤ 0.17 * R_loc)
    (hh_le : h_slab ≤ cm1PropIII11InitSlabRatio * s_k)
    (hUloc_slab : ∀ q ∈ closure U_loc, |Y q 2| ≤ h_slab)
    (st : CM1PropIII11SectorState Y U_loc pstar s_k r_k r_hi h_slab θ_k) :
    let V : TopologicalSpace.Opens M := ⟨U_loc, hUloc_open⟩
    let r_a : ℝ := 5 * r_k
    let θ_n : ℝ := θ_k + Real.pi / 8
    let p₀ : Fin 3 → ℝ := ![r_a * Real.cos θ_n, r_a * Real.sin θ_n, 0]
    let e_n : Fin 3 → ℝ := ![Real.cos θ_n, Real.sin θ_n, 0]
    let B_step : ℝ := 0.25 * r_a
    let O_38 : Set V := {q : V | ‖coordinateToEuclidean (Y q.1 - p₀)‖ < 0.38 * r_a}
    let O_core : Set M := U_loc ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (0 : 𝔼) (2.5 * (6 * r_k))
    ∃ (a_b' a_m' a_t' : V) (γ_bm : Path a_b' a_m') (γ_mt : Path a_m' a_t') (γ_bt : Path a_b' a_t'),
      a_m'.1 = st.Ψ ((Real.log r_a : ℂ) + (θ_n : ℂ) * I) ∧
      ‖coordinateToEuclidean (Y a_b'.1 - p₀)‖ < 0.0025 * r_a ∧
      ‖coordinateToEuclidean (Y a_m'.1 - p₀)‖ < 0.003 * r_a ∧
      ‖coordinateToEuclidean (Y a_t'.1 - p₀)‖ < 0.0025 * r_a ∧
      a_b'.1 ∈ connectedComponentIn O_core pstar ∧
      a_m'.1 ∈ connectedComponentIn O_core pstar ∧
      a_t'.1 ∈ connectedComponentIn O_core pstar ∧
      (∀ t, ⟪coordinateToEuclidean (Y (γ_bm t).1 - p₀), coordinateToEuclidean e_n⟫ ≤ B_step / 5) ∧
      (∀ t, ⟪coordinateToEuclidean (Y (γ_mt t).1 - p₀), coordinateToEuclidean e_n⟫ ≤ B_step / 5) ∧
      (∀ t, ⟪coordinateToEuclidean (Y (γ_bt t).1 - p₀), coordinateToEuclidean e_n⟫ ≤ B_step / 5) ∧
      connectedComponentIn O_38 a_b' ≠ connectedComponentIn O_38 a_m' ∧
      connectedComponentIn O_38 a_m' ≠ connectedComponentIn O_38 a_t' ∧
      connectedComponentIn O_38 a_b' ≠ connectedComponentIn O_38 a_t' ∧
      Y a_b'.1 2 < st.u (cm1PropIII11SectorLog θ_n (spatialGraphProjection 0 1 (Y a_b'.1))) ∧
      st.u (cm1PropIII11SectorLog θ_n (spatialGraphProjection 0 1 (Y a_t'.1))) < Y a_t'.1 2 := by
  classical
  intro V r_a θ_n p₀ e_n B_step O_38 O_core
  have contY : Continuous Y := embedded.continuous
  let X : M → 𝔼 := fun q => coordinateToEuclidean (Y q)
  have hrk_pos : 0 < r_k := by linarith only [hs_pos, hr_k_eq]
  have hrhi_pos : 0 < r_hi := by linarith only [hr_next_lt, hrk_pos]
  have hra_pos : 0 < r_a := by dsimp only [r_a]; positivity
  have hBstep_pos : 0 < B_step := by dsimp only [B_step]; positivity
  let B_arc : ℝ := 0.20 * r_a
  let r_arc : ℝ := 0.0025 * r_a
  have hBarc_pos : 0 < B_arc := by dsimp only [B_arc]; positivity
  have hrarc_pos : 0 < r_arc := by dsimp only [r_arc]; positivity
  have hh0 : 0 ≤ h_slab := (abs_nonneg _).trans (hUloc_slab pstar (subset_closure hps_mem))
  have hh_tiny : h_slab ≤ s_k / (4 * 10 ^ 9) := by
    have h1 : cm1PropIII11InitSlabRatio ≤ 1 / (4 * 10 ^ 9 : ℝ) := min_le_left _ _
    have h2 := hh_le.trans (mul_le_mul_of_nonneg_right h1 hs_pos.le); linarith only [h2]
  obtain ⟨hclU_comp, hintU, hfr_cl, -, ⟨χ, hχ_emb, hχ_range⟩, -⟩ :=
    cm1_disk_interior_closure_eq embedded regular hUloc_open ⟨D_loc, hDloc⟩ hUloc_maps hUloc_fr htransv_loc
  have hra_in_slice : r_a ∈ Icc (1.02 * r_k) (0.98 * r_hi) :=
    ⟨by dsimp only [r_a]; linarith only [hrk_pos], by dsimp only [r_a]; linarith only [hr_next_lt, hrk_pos]⟩
  obtain ⟨⟨a_mM, hamΓ, ham_near, ham_Ψ⟩, a_bM, a_tM, v_lo, v_hi, habΓ, hatΓ, hab_near, hat_near,
      hvlo_s, hvhi_s, hv_miss, hab_lt, hvk_lo, hvk_hi, hat_gt⟩ := st.hslice r_a hra_in_slice
  let c_k : Fin 3 → ℝ := ![r_a * Real.cos θ_k, r_a * Real.sin θ_k, 0]
  have hπc : ∀ (ρ θ : ℝ), spatialGraphProjection 0 1 ![ρ * Real.cos θ, ρ * Real.sin θ, 0] = (ρ : ℂ) * Complex.exp ((θ : ℂ) * I) := fun ρ θ => by
    apply Complex.ext
    · change ρ * Real.cos θ = _; simp [Complex.exp_ofReal_mul_I_re]
    · change ρ * Real.sin θ = _; simp [Complex.exp_ofReal_mul_I_im]
  have hnorm_c : ∀ (ρ θ : ℝ), 0 ≤ ρ → ‖coordinateToEuclidean ![ρ * Real.cos θ, ρ * Real.sin θ, 0]‖ = ρ := fun ρ θ hρ => by
    rw [EuclideanSpace.norm_eq]; simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    change √(((ρ * Real.cos θ) ^ 2 + (ρ * Real.sin θ) ^ 2) + 0 ^ 2) = ρ
    have h1 : (ρ * Real.cos θ) ^ 2 + (ρ * Real.sin θ) ^ 2 + 0 ^ 2 = ρ ^ 2 := by
      linear_combination ρ ^ 2 * Real.cos_sq_add_sin_sq θ
    rw [h1, Real.sqrt_sq hρ]
  have hen_unit : ‖coordinateToEuclidean e_n‖ = 1 := by
    have := hnorm_c 1 θ_n zero_le_one; simpa [e_n] using this
  have hcos8 := cm1_propIII11_cos_pi_div_eight_bounds
  have hdist_ck_p0 : ‖spatialGraphProjection 0 1 p₀ - spatialGraphProjection 0 1 c_k‖ ≤ 0.40 * r_a := by
    have hsq : ‖spatialGraphProjection 0 1 p₀ - spatialGraphProjection 0 1 c_k‖ ^ 2 ≤ (0.40 * r_a) ^ 2 := by
      rw [hπc r_a θ_n, hπc r_a θ_k, ← mul_sub, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg hra_pos.le,
        Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      have htr : (Real.cos θ_n - Real.cos θ_k) * (Real.cos θ_n - Real.cos θ_k) +
          (Real.sin θ_n - Real.sin θ_k) * (Real.sin θ_n - Real.sin θ_k) = 2 - 2 * Real.cos (Real.pi / 8) := by
        have hsub : θ_n - θ_k = Real.pi / 8 := by dsimp only [θ_n]; ring
        rw [← hsub, Real.cos_sub]
        linear_combination Real.cos_sq_add_sin_sq θ_n + Real.cos_sq_add_sin_sq θ_k
      rw [htr]; nlinarith only [hcos8.1, hra_pos]
    nlinarith only [hsq, norm_nonneg (spatialGraphProjection 0 1 p₀ - spatialGraphProjection 0 1 c_k), hra_pos]
  -- Distance of `a_bM, a_tM` from `c_k` and edge hull for `[c_k, p₀]`.
  have hdist_ck_of : ∀ (q : M), q ∈ U_loc →
      ‖spatialGraphProjection 0 1 (Y q) - (r_a : ℂ) * Complex.exp ((θ_k : ℂ) * I)‖ ≤ 1.5 * s_k →
      ‖coordinateToEuclidean (Y q - c_k)‖ < r_arc := fun q hqU hnear => by
    have hsq : ‖coordinateToEuclidean (Y q - c_k)‖ ^ 2 =
        ‖spatialGraphProjection 0 1 (Y q) - (r_a : ℂ) * Complex.exp ((θ_k : ℂ) * I)‖ ^ 2 + (Y q 2) ^ 2 := by
      rw [← hπc r_a θ_k, ← map_sub, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      change ‖Y q 0 - r_a * Real.cos θ_k‖ ^ 2 + ‖Y q 1 - r_a * Real.sin θ_k‖ ^ 2 + ‖Y q 2 - 0‖ ^ 2 =
        (Y q 0 - r_a * Real.cos θ_k) * (Y q 0 - r_a * Real.cos θ_k) +
        (Y q 1 - r_a * Real.sin θ_k) * (Y q 1 - r_a * Real.sin θ_k) + (Y q 2) ^ 2
      simp only [sub_zero, Real.norm_eq_abs, sq_abs]; ring
    have h1 : ‖spatialGraphProjection 0 1 (Y q) - (r_a : ℂ) * Complex.exp ((θ_k : ℂ) * I)‖ ^ 2 ≤ (1.5 * s_k) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnear 2
    have h2 : (Y q 2) ^ 2 ≤ h_slab ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hUloc_slab q (subset_closure hqU)) 2
    dsimp only [r_arc, r_a] at hsq ⊢
    nlinarith only [hsq, h1, h2, hh_tiny, hr_k_eq, hs_pos, hh0, norm_nonneg (coordinateToEuclidean (Y q - c_k))]
  have hedge_arc : ∀ u ∈ segment ℝ c_k p₀, ∀ q ∈ frontier (closure U_loc), B_arc / 8 < ‖coordinateToEuclidean (Y q - u)‖ := by
    rintro u ⟨s, t, hs, ht, hst, rfl⟩ q hqfr
    rw [hfr_cl] at hqfr
    have hqR : ‖X q‖ = R_loc := by
      have hs := mem_sphere.mp (hUloc_fr q hqfr); simpa only [X, dist_zero_right] using hs
    have hck_le : ‖coordinateToEuclidean c_k‖ ≤ 0.20 * R_loc := by
      rw [hnorm_c r_a θ_k hra_pos.le]; dsimp only [r_a]; linarith only [hr_next_lt, hr_hi_le, hrk_pos]
    have hp0_le : ‖coordinateToEuclidean p₀‖ ≤ 0.20 * R_loc := by
      rw [hnorm_c r_a θ_n hra_pos.le]; dsimp only [r_a]; linarith only [hr_next_lt, hr_hi_le, hrk_pos]
    have hu : ‖coordinateToEuclidean (s • c_k + t • p₀)‖ ≤ 0.20 * R_loc := by
      rw [map_add, map_smul, map_smul]; refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht]
      have h1 := mul_le_mul_of_nonneg_left hck_le hs; have h2 := mul_le_mul_of_nonneg_left hp0_le ht
      have h3 : s * (0.20 * R_loc) + t * (0.20 * R_loc) = 0.20 * R_loc := by rw [← add_mul, hst, one_mul]
      linarith only [h1, h2, h3]
    have htri : ‖X q‖ ≤ ‖coordinateToEuclidean (Y q - (s • c_k + t • p₀))‖ + ‖coordinateToEuclidean (s • c_k + t • p₀)‖ := by
      conv_lhs => rw [show X q = coordinateToEuclidean ((Y q - (s • c_k + t • p₀)) + (s • c_k + t • p₀)) by simp [X], map_add]
      exact norm_add_le _ _
    dsimp only [B_arc, r_a]; linarith only [htri, hqR, hu, hr_next_lt, hr_hi_le, hrk_pos]
  have hthin_arc : ∀ q ∈ U_loc, |Y q 2| ≤ r_arc / 200 := fun q hq =>
    (hUloc_slab q (subset_closure hq)).trans (by dsimp only [r_arc, r_a]; linarith only [hh_tiny, hr_k_eq, hs_pos])
  let a_b : V := ⟨a_bM, st.hΓ_bot_sub habΓ⟩
  let a_m : V := ⟨a_mM, st.hΓ_mid_sub hamΓ⟩
  let a_t : V := ⟨a_tM, st.hΓ_top_sub hatΓ⟩
  obtain ⟨a_b', arc_b, hab'_near, harcb_t, _⟩ :=
    cm1_catenoid_segment_in_V contY regular minimal hUloc_open hclU_comp hintU hχ_emb hχ_range
      hrarc_pos (by dsimp only [r_arc, B_arc]; linarith only [hra_pos]) hthin_arc rfl rfl hedge_arc
      (a := a_b) (hdist_ck_of a_bM (st.hΓ_bot_sub habΓ) hab_near)
  obtain ⟨a_t', arc_t, hat'_near, harct_t, _⟩ :=
    cm1_catenoid_segment_in_V contY regular minimal hUloc_open hclU_comp hintU hχ_emb hχ_range
      hrarc_pos (by dsimp only [r_arc, B_arc]; linarith only [hra_pos]) hthin_arc rfl rfl hedge_arc
      (a := a_t) (hdist_ck_of a_tM (st.hΓ_top_sub hatΓ) hat_near)
  -- Middle seed `a_m' := st.Ψ (log r_a + i θ_n)` and full graph path `arc_m` from `a_m` → `a_mk` → `a_m'`!
  let w_mk : ℂ := (Real.log r_a : ℂ) + (θ_k : ℂ) * I
  let w_mn : ℂ := (Real.log r_a : ℂ) + (θ_n : ℂ) * I
  have hlog_arc_in : ∀ s ∈ Icc (0 : ℝ) 1,
      ((Real.log r_a : ℂ) + ((θ_k + s * (Real.pi / 8) : ℝ) : ℂ) * I) ∈ cm1PropIII11FullSector r_k r_hi θ_k := fun s hs =>
    ⟨by simp; exact Real.log_lt_log hrk_pos (by dsimp only [r_a]; linarith only [hrk_pos]),
     by simp; exact Real.log_lt_log hra_pos (by dsimp only [r_a]; linarith only [hr_next_lt, hrk_pos]),
     by simp; nlinarith only [hs.1, Real.pi_pos],
     by simp; nlinarith only [hs.2, Real.pi_pos]⟩
  have hwmk_in : w_mk ∈ cm1PropIII11FullSector r_k r_hi θ_k := by simpa [w_mk] using hlog_arc_in 0 (left_mem_Icc.mpr zero_le_one)
  have hwmn_in : w_mn ∈ cm1PropIII11FullSector r_k r_hi θ_k := by
    have := hlog_arc_in 1 (right_mem_Icc.mpr zero_le_one); simpa [w_mn, θ_n] using this
  let w_am : ℂ := cm1PropIII11SectorLog θ_k (spatialGraphProjection 0 1 (Y a_mM))
  have hwam_sp := cm1_propIII11_sector_log_spec (θ_c := θ_k) (ρ := r_a) (δ := 1.5 * s_k)
    hra_pos (by positivity) (by dsimp only [r_a]; linarith only [hr_k_eq, hs_pos]) ham_near
  have hwam_in : w_am ∈ cm1PropIII11FullSector r_k r_hi θ_k := by
    have hre : w_am.re = Real.log ‖spatialGraphProjection 0 1 (Y a_mM)‖ := by simp [w_am, cm1PropIII11SectorLog]
    have hhi : ‖spatialGraphProjection 0 1 (Y a_mM)‖ ≤ r_a + 1.5 * s_k := by
      have := norm_sub_norm_le (spatialGraphProjection 0 1 (Y a_mM)) ((r_a : ℂ) * Complex.exp ((θ_k : ℂ) * I))
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hra_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one] at this
      linarith only [this, ham_near]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hre]; exact Real.log_lt_log hrk_pos (by dsimp only [r_a] at hwam_sp ⊢; linarith only [hwam_sp.1, hr_k_eq, hs_pos])
    · rw [hre]; exact Real.log_lt_log (by dsimp only [r_a] at hwam_sp ⊢; linarith only [hwam_sp.1, hr_k_eq, hs_pos])
        (by dsimp only [r_a] at hhi ⊢; linarith only [hhi, hr_next_lt, hr_k_eq, hs_pos])
    · have him := hwam_sp.2.2.2.2.2; have harg := abs_lt.mp hwam_sp.2.2.2.1; linarith only [him, harg.1, Real.pi_pos]
    · have him := hwam_sp.2.2.2.2.2; have harg := abs_lt.mp hwam_sp.2.2.2.1; linarith only [him, harg.2, Real.pi_pos]
  let a_mk : V := ⟨st.Ψ w_mk, (st.hΨ_prop w_mk hwmk_in).1⟩
  let a_m' : V := ⟨st.Ψ w_mn, (st.hΨ_prop w_mn hwmn_in).1⟩
  have hseg_am_in : ∀ s ∈ Icc (0 : ℝ) 1, ((1 - s : ℝ) : ℂ) * w_am + (s : ℂ) * w_mk ∈ cm1PropIII11FullSector r_k r_hi θ_k := fun s hs => by
    have heq : ((1 - s : ℝ) : ℂ) * w_am + (s : ℂ) * w_mk = (1 - s) • w_am + s • w_mk := by simp [Complex.real_smul]
    rw [heq]; exact cm1_propIII11_fullSector_convex r_k r_hi θ_k hwam_in hwmk_in (by linarith only [hs.2]) hs.1 (by ring)
  let arc_m0 : Path a_m a_mk :=
    { toFun := fun t => ⟨st.Ψ (((1 - t.1 : ℝ) : ℂ) * w_am + (t.1 : ℂ) * w_mk), (st.hΨ_prop _ (hseg_am_in t.1 t.2)).1⟩
      continuous_toFun := by
        have hc : Continuous (fun t : Icc (0 : ℝ) 1 => ((1 - t.1 : ℝ) : ℂ) * w_am + (t.1 : ℂ) * w_mk) :=
          ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_subtype_val)).mul continuous_const).add
            ((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const)
        exact (st.hΨ_cont.comp_continuous hc fun t => hseg_am_in t.1 t.2).subtype_mk _
      source' := by apply Subtype.ext; simpa [a_m, w_am] using ham_Ψ
      target' := by apply Subtype.ext; simp [a_mk] }
  let arc_m1 : Path a_mk a_m' :=
    { toFun := fun t => ⟨st.Ψ ((Real.log r_a : ℂ) + ((θ_k + t.1 * (Real.pi / 8) : ℝ) : ℂ) * I),
        (st.hΨ_prop _ (hlog_arc_in t.1 t.2)).1⟩
      continuous_toFun := by
        have hpath_c : Continuous (fun t : Icc (0 : ℝ) 1 =>
            (Real.log r_a : ℂ) + ((θ_k + t.1 * (Real.pi / 8) : ℝ) : ℂ) * I) :=
          continuous_const.add ((Complex.continuous_ofReal.comp
            (continuous_const.add (continuous_subtype_val.mul continuous_const))).mul continuous_const)
        exact (st.hΨ_cont.comp_continuous hpath_c fun t => hlog_arc_in t.1 t.2).subtype_mk _
      source' := by apply Subtype.ext; simp [a_mk, w_mk]
      target' := by apply Subtype.ext; simp [a_m', w_mn, θ_n] }
  let arc_m : Path a_m a_m' := arc_m0.trans arc_m1
  have ham'_near : ‖coordinateToEuclidean (Y a_m'.1 - p₀)‖ < 0.003 * r_a := by
    have hgr := (st.hΨ_prop w_mn hwmn_in).2.1
    have hY0 : Y a_m'.1 0 = r_a * Real.cos θ_n := by
      change Y (st.Ψ w_mn) 0 = _; rw [hgr]; simp [logarithmicGraph, w_mn, Complex.exp_re, Real.exp_log hra_pos]
    have hY1 : Y a_m'.1 1 = r_a * Real.sin θ_n := by
      change Y (st.Ψ w_mn) 1 = _; rw [hgr]; simp [logarithmicGraph, w_mn, Complex.exp_im, Real.exp_log hra_pos]
    have hY2 : |Y a_m'.1 2| ≤ h_slab := hUloc_slab a_m'.1 (subset_closure a_m'.2)
    rw [EuclideanSpace.norm_eq]; simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    change √(((Y a_m'.1 0 - r_a * Real.cos θ_n) ^ 2 + (Y a_m'.1 1 - r_a * Real.sin θ_n) ^ 2) + (Y a_m'.1 2 - 0) ^ 2) < 0.003 * r_a
    rw [hY0, hY1]; simp only [sub_self, sub_zero, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs]
    dsimp only [r_a]; linarith only [hY2, hh_tiny, hr_k_eq, hs_pos]
  -- Behind-halfspace bounds for `arc_b, arc_t, arc_m`: `⟪X (Y q - p₀), X e_n⟫ ≤ B_step / 5`!
  have hinner_en : ∀ q : M,
      ⟪coordinateToEuclidean (Y q - p₀), coordinateToEuclidean e_n⟫ =
        Y q 0 * Real.cos θ_n + Y q 1 * Real.sin θ_n - r_a := fun q => by
    rw [PiLp.inner_apply]; simp only [Fin.sum_univ_three, coordinateToEuclidean_apply, RCLike.inner_apply, conj_trivial]
    change Real.cos θ_n * (Y q 0 - r_a * Real.cos θ_n) + Real.sin θ_n * (Y q 1 - r_a * Real.sin θ_n) +
      0 * (Y q 2 - 0) = Y q 0 * Real.cos θ_n + Y q 1 * Real.sin θ_n - r_a
    linear_combination -r_a * Real.cos_sq_add_sin_sq θ_n
  have hinner_tube_le : ∀ q : M, (∃ u ∈ segment ℝ c_k p₀, ‖coordinateToEuclidean (Y q - u)‖ < B_arc / 8) →
      ⟪coordinateToEuclidean (Y q - p₀), coordinateToEuclidean e_n⟫ ≤ B_step / 5 := by
    rintro q ⟨u, ⟨s, t, hs, _ht, hst, rfl⟩, hlt⟩
    have hdot_u : ⟪coordinateToEuclidean ((s • c_k + t • p₀) - p₀), coordinateToEuclidean e_n⟫ ≤ 0 := by
      have hsub : (s • c_k + t • p₀) - p₀ = s • (c_k - p₀) := by
        ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination p₀ i * hst
      rw [hsub, map_smul, real_inner_smul_left]
      have hck_en : ⟪coordinateToEuclidean (c_k - p₀), coordinateToEuclidean e_n⟫ = r_a * (Real.cos (Real.pi / 8) - 1) := by
        rw [PiLp.inner_apply]; simp only [Fin.sum_univ_three, coordinateToEuclidean_apply, RCLike.inner_apply, conj_trivial]
        change Real.cos θ_n * (r_a * Real.cos θ_k - r_a * Real.cos θ_n) +
          Real.sin θ_n * (r_a * Real.sin θ_k - r_a * Real.sin θ_n) + 0 * (0 - 0) = r_a * (Real.cos (Real.pi / 8) - 1)
        have hsub : θ_n - θ_k = Real.pi / 8 := by dsimp only [θ_n]; ring
        rw [← hsub, Real.cos_sub]
        linear_combination -r_a * Real.cos_sq_add_sin_sq θ_n
      rw [hck_en]; exact mul_nonpos_of_nonneg_of_nonpos hs (mul_nonpos_of_nonneg_of_nonpos hra_pos.le (by linarith only [hcos8.2]))
    have hsplit : Y q - p₀ = (Y q - (s • c_k + t • p₀)) + ((s • c_k + t • p₀) - p₀) := by abel
    rw [hsplit, map_add, inner_add_left]
    have hcs := (abs_le.mp (abs_real_inner_le_norm (coordinateToEuclidean (Y q - (s • c_k + t • p₀)))
      (coordinateToEuclidean e_n))).2
    rw [hen_unit, mul_one] at hcs
    dsimp only [B_arc, B_step] at hlt ⊢; linarith only [hcs, hlt, hdot_u, hra_pos]
  have hpath_trans_mem : ∀ {x y z : V} (p₁ : Path x y) (p₂ : Path y z) (t : unitInterval),
      (p₁.trans p₂) t ∈ range p₁ ∨ (p₁.trans p₂) t ∈ range p₂ := fun p₁ p₂ t => by
    rw [Path.trans_apply]; split_ifs
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr ⟨_, rfl⟩
  have harc_m_half : ∀ t, ⟪coordinateToEuclidean (Y (arc_m t).1 - p₀), coordinateToEuclidean e_n⟫ ≤ B_step / 5 := by
    intro t
    have hmem_or : (arc_m t) ∈ range arc_m0 ∨ (arc_m t) ∈ range arc_m1 := hpath_trans_mem arc_m0 arc_m1 t
    rcases hmem_or with ⟨s, hs⟩ | ⟨s, hs⟩
    · rw [← hs]
      have hw := hseg_am_in s.1 s.2
      have hgr := (st.hΨ_prop _ hw).2.1
      have hre_le : (((1 - s.1 : ℝ) : ℂ) * w_am + (s.1 : ℂ) * w_mk).re ≤ Real.log (r_a + 1.5 * s_k) := by
        have hw1 : w_am.re ≤ Real.log (r_a + 1.5 * s_k) := by
          have hhi : ‖spatialGraphProjection 0 1 (Y a_mM)‖ ≤ r_a + 1.5 * s_k := by
            have := norm_sub_norm_le (spatialGraphProjection 0 1 (Y a_mM)) ((r_a : ℂ) * Complex.exp ((θ_k : ℂ) * I))
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hra_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one] at this
            linarith only [this, ham_near]
          simp only [w_am, cm1PropIII11SectorLog, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
            Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
          exact Real.log_le_log (by linarith only [hwam_sp.1, hra_pos, hr_k_eq, hs_pos]) hhi
        have hw2 : w_mk.re ≤ Real.log (r_a + 1.5 * s_k) := by
          simp only [w_mk, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
            Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
          exact Real.log_le_log hra_pos (by linarith only [hs_pos])
        have hre_eq : (((1 - s.1 : ℝ) : ℂ) * w_am + (s.1 : ℂ) * w_mk).re = (1 - s.1) * w_am.re + s.1 * w_mk.re := by simp
        rw [hre_eq]; nlinarith only [hw1, hw2, s.2.1, s.2.2]
      have h01 : Y (arc_m0 s).1 0 * Real.cos θ_n + Y (arc_m0 s).1 1 * Real.sin θ_n ≤ r_a + 1.5 * s_k := by
        let w_s : ℂ := ((1 - s.1 : ℝ) : ℂ) * w_am + (s.1 : ℂ) * w_mk
        change Y (st.Ψ w_s) 0 * Real.cos θ_n + Y (st.Ψ w_s) 1 * Real.sin θ_n ≤ _
        rw [hgr]; simp only [logarithmicGraph, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.exp_re, Complex.exp_im]
        have htr : Real.exp w_s.re * Real.cos w_s.im * Real.cos θ_n + Real.exp w_s.re * Real.sin w_s.im * Real.sin θ_n =
            Real.exp w_s.re * Real.cos (w_s.im - θ_n) := by
          rw [Real.cos_sub]; ring
        rw [htr]
        have hexp : Real.exp w_s.re ≤ r_a + 1.5 * s_k := by
          rw [← Real.exp_log (by positivity : (0 : ℝ) < r_a + 1.5 * s_k)]; exact Real.exp_le_exp.mpr hre_le
        have hcos1 := Real.cos_le_one (w_s.im - θ_n)
        nlinarith only [hexp, hcos1, Real.exp_pos w_s.re]
      rw [hinner_en]; dsimp only [B_step, r_a] at h01 ⊢; linarith only [h01, hr_k_eq, hs_pos]
    · rw [← hs, hinner_en]
      have hgr := (st.hΨ_prop _ (hlog_arc_in s.1 s.2)).2.1
      change Y (st.Ψ _) 0 * Real.cos θ_n + Y (st.Ψ _) 1 * Real.sin θ_n - r_a ≤ B_step / 5
      rw [hgr]; simp only [logarithmicGraph, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.exp_re, Complex.exp_im,
        Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im,
        mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im, zero_add, Real.exp_log hra_pos]
      have htr : r_a * Real.cos (θ_k + s.1 * (Real.pi / 8)) * Real.cos θ_n +
          r_a * Real.sin (θ_k + s.1 * (Real.pi / 8)) * Real.sin θ_n =
          r_a * Real.cos (θ_k + s.1 * (Real.pi / 8) - θ_n) := by rw [Real.cos_sub]; ring
      rw [htr]; nlinarith only [Real.cos_le_one (θ_k + s.1 * (Real.pi / 8) - θ_n), hra_pos, hBstep_pos]
  -- 1D IVT along `arc_b, arc_m1, arc_t` inside `ball (π c_k) (0.85 * 0.95 * r_a)`!
  have harc_in_ball : ∀ q : M, (∃ u ∈ segment ℝ c_k p₀, ‖coordinateToEuclidean (Y q - u)‖ < B_arc / 8) →
      spatialGraphProjection 0 1 (Y q) ∈ ball ((r_a : ℂ) * Complex.exp ((θ_k : ℂ) * I)) (0.85 * (0.95 * r_a)) := by
    rintro q ⟨u, ⟨s, t, hs, ht, hst, rfl⟩, hlt⟩
    rw [mem_ball, ← hπc r_a θ_k]
    have htri := dist_triangle (spatialGraphProjection 0 1 (Y q))
      (spatialGraphProjection 0 1 (s • c_k + t • p₀)) (spatialGraphProjection 0 1 c_k)
    have h1 := (cm1_propIII11_proj_dist_le _ _).trans_lt (by rw [dist_eq_norm, ← map_sub]; exact hlt)
    have h2 : dist (spatialGraphProjection 0 1 (s • c_k + t • p₀)) (spatialGraphProjection 0 1 c_k) ≤ 0.40 * r_a := by
      rw [dist_eq_norm, map_add, map_smul, map_smul]
      have hsub : s • spatialGraphProjection 0 1 c_k + t • spatialGraphProjection 0 1 p₀ - spatialGraphProjection 0 1 c_k =
          t • (spatialGraphProjection 0 1 p₀ - spatialGraphProjection 0 1 c_k) := by
        rw [smul_sub]; apply Complex.ext
        · simp only [Complex.sub_re, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          linear_combination (spatialGraphProjection 0 1 c_k).re * hst
        · simp only [Complex.sub_im, Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
          linear_combination (spatialGraphProjection 0 1 c_k).im * hst
      rw [hsub, norm_smul, Real.norm_of_nonneg ht]
      have ht1 : t ≤ 1 := by linarith only [hs, hst]
      nlinarith only [ht, ht1, hdist_ck_p0, hra_pos]
    dsimp only [B_arc] at h1; linarith only [htri, h1, h2, hra_pos]
  have hab'_lt : Y a_b'.1 2 < v_lo (spatialGraphProjection 0 1 (Y a_b'.1)) := by
    have h := cm1_propIII11_barrier_ivt contY hvlo_s.continuousOn (fun q hq hqB => (hv_miss q hq hqB).1)
      (a := a_b.1) (b := a_b'.1)
      (isPreconnected_univ.image _ (continuous_subtype_val.comp arc_b.continuous).continuousOn)
      ⟨0, mem_univ _, congrArg Subtype.val arc_b.source⟩ ⟨1, mem_univ _, congrArg Subtype.val arc_b.target⟩
      (by rintro _ ⟨t, _, rfl⟩; exact ⟨(arc_b t).2, harc_in_ball (arc_b t).1 (harcb_t t)⟩)
      (Or.inl rfl) (by linarith only [hab_lt])
    linarith only [h]
  have hat'_gt : v_hi (spatialGraphProjection 0 1 (Y a_t'.1)) < Y a_t'.1 2 := by
    have h := cm1_propIII11_barrier_ivt contY hvhi_s.continuousOn (fun q hq hqB => (hv_miss q hq hqB).2)
      (a := a_t.1) (b := a_t'.1)
      (isPreconnected_univ.image _ (continuous_subtype_val.comp arc_t.continuous).continuousOn)
      ⟨0, mem_univ _, congrArg Subtype.val arc_t.source⟩ ⟨1, mem_univ _, congrArg Subtype.val arc_t.target⟩
      (by rintro _ ⟨t, _, rfl⟩; exact ⟨(arc_t t).2, harc_in_ball (arc_t t).1 (harct_t t)⟩)
      (Or.inr rfl) (by linarith only [hat_gt])
    linarith only [h]
  have harcm1_in_ball : ∀ t : Icc (0 : ℝ) 1,
      spatialGraphProjection 0 1 (Y (arc_m1 t).1) ∈ ball ((r_a : ℂ) * Complex.exp ((θ_k : ℂ) * I)) (0.85 * (0.95 * r_a)) := by
    intro t
    have hgr := (st.hΨ_prop _ (hlog_arc_in t.1 t.2)).2.1
    have hπ : spatialGraphProjection 0 1 (Y (arc_m1 t).1) = (r_a : ℂ) * Complex.exp (((θ_k + t.1 * (Real.pi / 8) : ℝ) : ℂ) * I) := by
      let w_t : ℂ := (Real.log r_a : ℂ) + ((θ_k + t.1 * (Real.pi / 8) : ℝ) : ℂ) * I
      have h1 : spatialGraphProjection 0 1 (logarithmicGraph st.u w_t) = Complex.exp w_t := by
        apply Complex.ext <;> simp [spatialGraphProjection, Complex.equivRealProdCLM_symm_apply, logarithmicGraph]
      change spatialGraphProjection 0 1 (Y (st.Ψ w_t)) = _
      rw [hgr, h1]; dsimp only [w_t]; rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hra_pos]
    rw [mem_ball, dist_eq_norm, hπ, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hra_pos.le]
    have hsq : ‖Complex.exp (((θ_k + t.1 * (Real.pi / 8) : ℝ) : ℂ) * I) - Complex.exp ((θ_k : ℂ) * I)‖ ^ 2 ≤ (0.40 : ℝ) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      have htr : (Real.cos (θ_k + t.1 * (Real.pi / 8)) - Real.cos θ_k) * (Real.cos (θ_k + t.1 * (Real.pi / 8)) - Real.cos θ_k) +
          (Real.sin (θ_k + t.1 * (Real.pi / 8)) - Real.sin θ_k) * (Real.sin (θ_k + t.1 * (Real.pi / 8)) - Real.sin θ_k) =
          2 - 2 * Real.cos (t.1 * (Real.pi / 8)) := by
        have hsub : (θ_k + t.1 * (Real.pi / 8)) - θ_k = t.1 * (Real.pi / 8) := by ring
        conv_rhs => rw [← hsub, Real.cos_sub]
        linear_combination Real.cos_sq_add_sin_sq (θ_k + t.1 * (Real.pi / 8)) + Real.cos_sq_add_sin_sq θ_k
      rw [htr]
      have hcos_ge : Real.cos (Real.pi / 8) ≤ Real.cos (t.1 * (Real.pi / 8)) :=
        Real.strictAntiOn_cos.antitoneOn ⟨by nlinarith only [t.2.1, Real.pi_pos], by nlinarith only [t.2.2, Real.pi_pos]⟩
          ⟨by positivity, by linarith only [Real.pi_pos]⟩ (by nlinarith only [t.2.2, Real.pi_pos])
      linarith only [hcos_ge, hcos8.1]
    have hle : ‖Complex.exp (((θ_k + t.1 * (Real.pi / 8) : ℝ) : ℂ) * I) - Complex.exp ((θ_k : ℂ) * I)‖ ≤ 0.40 := by
      nlinarith only [hsq, norm_nonneg (Complex.exp (((θ_k + t.1 * (Real.pi / 8) : ℝ) : ℂ) * I) - Complex.exp ((θ_k : ℂ) * I))]
    nlinarith only [hle, hra_pos]
  have hamk_Y2 : Y a_mk.1 2 = st.u w_mk := by change Y (st.Ψ w_mk) 2 = _; rw [(st.hΨ_prop w_mk hwmk_in).2.1]; rfl
  have hamk_π : spatialGraphProjection 0 1 (Y a_mk.1) = (r_a : ℂ) * Complex.exp ((θ_k : ℂ) * I) := by
    change spatialGraphProjection 0 1 (Y (st.Ψ w_mk)) = _; rw [(st.hΨ_prop w_mk hwmk_in).2.1]
    have h1 : spatialGraphProjection 0 1 (logarithmicGraph st.u w_mk) = Complex.exp w_mk := by
      apply Complex.ext <;> simp [spatialGraphProjection, Complex.equivRealProdCLM_symm_apply, logarithmicGraph]
    rw [h1]; dsimp only [w_mk]; rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hra_pos]
  have ham'_lo : v_lo (spatialGraphProjection 0 1 (Y a_m'.1)) < Y a_m'.1 2 := by
    have h := cm1_propIII11_barrier_ivt contY hvlo_s.continuousOn (fun q hq hqB => (hv_miss q hq hqB).1)
      (a := a_mk.1) (b := a_m'.1)
      (isPreconnected_univ.image _ (continuous_subtype_val.comp arc_m1.continuous).continuousOn)
      ⟨0, mem_univ _, congrArg Subtype.val arc_m1.source⟩ ⟨1, mem_univ _, congrArg Subtype.val arc_m1.target⟩
      (by rintro _ ⟨t, _, rfl⟩; exact ⟨(arc_m1 t).2, harcm1_in_ball t⟩)
      (Or.inr rfl) (by rw [hamk_Y2, hamk_π]; linarith only [hvk_lo])
    linarith only [h]
  have ham'_hi : Y a_m'.1 2 < v_hi (spatialGraphProjection 0 1 (Y a_m'.1)) := by
    have h := cm1_propIII11_barrier_ivt contY hvhi_s.continuousOn (fun q hq hqB => (hv_miss q hq hqB).2)
      (a := a_mk.1) (b := a_m'.1)
      (isPreconnected_univ.image _ (continuous_subtype_val.comp arc_m1.continuous).continuousOn)
      ⟨0, mem_univ _, congrArg Subtype.val arc_m1.source⟩ ⟨1, mem_univ _, congrArg Subtype.val arc_m1.target⟩
      (by rintro _ ⟨t, _, rfl⟩; exact ⟨(arc_m1 t).2, harcm1_in_ball t⟩)
      (Or.inl rfl) (by rw [hamk_Y2, hamk_π]; linarith only [hvk_hi])
    linarith only [h]
  -- Key sandwich on `ball (π p₀) (0.01 * r_a)`: `v_lo z < st.u (log_n z) < v_hi z`!
  have hst_between_near_p0 : ∀ z : ℂ, ‖z - (r_a : ℂ) * Complex.exp ((θ_n : ℂ) * I)‖ ≤ 0.01 * r_a →
      v_lo z < st.u (cm1PropIII11SectorLog θ_n z) ∧ st.u (cm1PropIII11SectorLog θ_n z) < v_hi z :=
    cm1_stepseed_between_near_p0 contY hrk_pos hr_next_lt st hvlo_s.continuousOn hvhi_s.continuousOn
      hv_miss hwmn_in ham'_lo ham'_hi
  -- Pairwise separation of `a_b', a_m', a_t'` in `O_38` + strict height inequalities against `st.u`!
  have hOp0_in_ball : ∀ q ∈ O_38, spatialGraphProjection 0 1 (Y q.1) ∈ ball ((r_a : ℂ) * Complex.exp ((θ_k : ℂ) * I)) (0.85 * (0.95 * r_a)) := fun q hq => by
    rw [mem_ball, ← hπc r_a θ_k]
    have htri := dist_triangle (spatialGraphProjection 0 1 (Y q.1)) (spatialGraphProjection 0 1 p₀) (spatialGraphProjection 0 1 c_k)
    have h1 := (cm1_propIII11_proj_dist_le (Y q.1) p₀).trans_lt (by rw [dist_eq_norm, ← map_sub]; exact hq)
    have h2 : dist (spatialGraphProjection 0 1 p₀) (spatialGraphProjection 0 1 c_k) ≤ 0.40 * r_a := by
      rw [dist_eq_norm]; exact hdist_ck_p0
    linarith only [htri, h1, h2, hra_pos]
  have hsep_p0 : ∀ (x y : V) (v : ℂ → ℝ), ContinuousOn v (ball ((r_a : ℂ) * Complex.exp ((θ_k : ℂ) * I)) (0.85 * (0.95 * r_a))) →
      (∀ q ∈ U_loc, spatialGraphProjection 0 1 (Y q) ∈ ball ((r_a : ℂ) * Complex.exp ((θ_k : ℂ) * I)) (0.85 * (0.95 * r_a)) →
        Y q 2 ≠ v (spatialGraphProjection 0 1 (Y q))) →
      x ∈ O_38 → y ∈ O_38 → Y x.1 2 < v (spatialGraphProjection 0 1 (Y x.1)) →
      v (spatialGraphProjection 0 1 (Y y.1)) < Y y.1 2 →
      connectedComponentIn O_38 x ≠ connectedComponentIn O_38 y := by
    intro x y v hvc hvm hx hy hlt hgt hEq
    have hyx : y ∈ connectedComponentIn O_38 x := by rw [hEq]; exact mem_connectedComponentIn hy
    have h1 := cm1_propIII11_barrier_ivt contY hvc hvm
      (isPreconnected_connectedComponentIn.image Subtype.val continuous_subtype_val.continuousOn)
      ⟨x, mem_connectedComponentIn hx, rfl⟩ ⟨y, hyx, rfl⟩
      (by rintro _ ⟨q, hq, rfl⟩; exact ⟨q.2, hOp0_in_ball q (connectedComponentIn_subset _ _ hq)⟩)
      (Or.inl rfl) (by linarith only [hlt])
    linarith only [h1, hgt]
  have hab'_O : a_b' ∈ O_38 := hab'_near.trans (by dsimp only [r_arc]; linarith only [hra_pos])
  have ham'_O : a_m' ∈ O_38 := ham'_near.trans (by linarith only [hra_pos])
  have hat'_O : a_t' ∈ O_38 := hat'_near.trans (by dsimp only [r_arc]; linarith only [hra_pos])
  have hab'_π : ‖spatialGraphProjection 0 1 (Y a_b'.1) - (r_a : ℂ) * Complex.exp ((θ_n : ℂ) * I)‖ ≤ 0.01 * r_a := by
    rw [← hπc r_a θ_n, ← dist_eq_norm]
    exact (cm1_propIII11_proj_dist_le (Y a_b'.1) p₀).trans (by
      have h := hab'_near.le; rw [dist_eq_norm, ← map_sub]; dsimp only [r_arc] at h; linarith only [h, hra_pos])
  have hat'_π : ‖spatialGraphProjection 0 1 (Y a_t'.1) - (r_a : ℂ) * Complex.exp ((θ_n : ℂ) * I)‖ ≤ 0.01 * r_a := by
    rw [← hπc r_a θ_n, ← dist_eq_norm]
    exact (cm1_propIII11_proj_dist_le (Y a_t'.1) p₀).trans (by
      have h := hat'_near.le; rw [dist_eq_norm, ← map_sub]; dsimp only [r_arc] at h; linarith only [h, hra_pos])
  have hst_ab' := hst_between_near_p0 (spatialGraphProjection 0 1 (Y a_b'.1)) hab'_π
  have hst_at' := hst_between_near_p0 (spatialGraphProjection 0 1 (Y a_t'.1)) hat'_π
  have hsep_bm : connectedComponentIn O_38 a_b' ≠ connectedComponentIn O_38 a_m' :=
    hsep_p0 a_b' a_m' v_lo hvlo_s.continuousOn (fun q hq hB => (hv_miss q hq hB).1) hab'_O ham'_O hab'_lt ham'_lo
  have hsep_mt : connectedComponentIn O_38 a_m' ≠ connectedComponentIn O_38 a_t' :=
    hsep_p0 a_m' a_t' v_hi hvhi_s.continuousOn (fun q hq hB => (hv_miss q hq hB).2) ham'_O hat'_O ham'_hi hat'_gt
  have hsep_bt : connectedComponentIn O_38 a_b' ≠ connectedComponentIn O_38 a_t' :=
    hsep_p0 a_b' a_t' v_lo hvlo_s.continuousOn (fun q hq hB => (hv_miss q hq hB).1) hab'_O hat'_O hab'_lt
      (hst_at'.1.trans (hst_at'.2.trans hat'_gt))
  -- Connect `a_b, a_m, a_t` to `pstar` inside BOTH `O_behind` and `O_core`, then stitch `γ_bm, γ_mt, γ_bt`!
  let O_behind : Set M := {q ∈ U_loc | ⟪coordinateToEuclidean (Y q - p₀), coordinateToEuclidean e_n⟫ < B_step / 5}
  have hdot_cont : Continuous (fun q : M => ⟪coordinateToEuclidean (Y q - p₀), coordinateToEuclidean e_n⟫) :=
    (coordinateToEuclidean.continuous.comp (contY.sub continuous_const)).inner continuous_const
  have hOb_open : IsOpen O_behind := hUloc_open.inter (isOpen_lt hdot_cont continuous_const)
  have hnorm_le_proj_z : ∀ q : M, ‖X q‖ ≤ ‖spatialGraphProjection 0 1 (Y q)‖ + |Y q 2| := fun q => by
    have hsq : ‖X q‖ ^ 2 = ‖spatialGraphProjection 0 1 (Y q)‖ ^ 2 + |Y q 2| ^ 2 := by
      dsimp only [X]; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      change ‖Y q 0‖ ^ 2 + ‖Y q 1‖ ^ 2 + ‖Y q 2‖ ^ 2 = Y q 0 * Y q 0 + Y q 1 * Y q 1 + |Y q 2| ^ 2
      simp only [Real.norm_eq_abs, sq_abs]; ring
    nlinarith only [hsq, norm_nonneg (X q), norm_nonneg (spatialGraphProjection 0 1 (Y q)), abs_nonneg (Y q 2)]
  obtain ⟨hab_Ob, hab_Oc⟩ := cm1_stepseed_gamma_to_ps hs_pos hr_k_eq hh_tiny hUloc_slab st
    st.hΓ_bot_sub (fun _ h => Or.inl (Or.inl h)) st.hΓ_bot_tight st.hΓ_bot_core habΓ hab_near
  obtain ⟨ham_Ob, ham_Oc⟩ := cm1_stepseed_gamma_to_ps hs_pos hr_k_eq hh_tiny hUloc_slab st
    st.hΓ_mid_sub (fun _ h => Or.inl (Or.inr h)) st.hΓ_mid_tight st.hΓ_mid_core hamΓ ham_near
  obtain ⟨hat_Ob, hat_Oc⟩ := cm1_stepseed_gamma_to_ps hs_pos hr_k_eq hh_tiny hUloc_slab st
    st.hΓ_top_sub (fun _ h => Or.inr h) st.hΓ_top_tight st.hΓ_top_core hatΓ hat_near
  -- Lift `JoinedIn O_behind a_* pstar` to `Path` in `V`!
  have hpath_Ob : ∀ x : V, x.1 ∈ connectedComponentIn O_behind pstar →
      ∃ γ : Path x ⟨pstar, hps_mem⟩, ∀ t, ⟪coordinateToEuclidean (Y (γ t).1 - p₀), coordinateToEuclidean e_n⟫ ≤ B_step / 5 := by
    intro x hx
    obtain ⟨γM, hγM⟩ := (cm1_propIII11_step_joined_of_connectedComponentIn_open hOb_open hx).symm
    exact ⟨{ toFun := fun t => ⟨γM t, (hγM t).1⟩
             continuous_toFun := γM.continuous.subtype_mk _
             source' := Subtype.ext γM.source
             target' := Subtype.ext γM.target }, fun t => (hγM t).2.le⟩
  obtain ⟨γ_b_ps, hγb_ps⟩ := hpath_Ob a_b hab_Ob
  obtain ⟨γ_m_ps, hγm_ps⟩ := hpath_Ob a_m ham_Ob
  obtain ⟨γ_t_ps, hγt_ps⟩ := hpath_Ob a_t hat_Ob
  let γ_bm : Path a_b' a_m' := arc_b.symm.trans (γ_b_ps.trans (γ_m_ps.symm.trans arc_m))
  let γ_mt : Path a_m' a_t' := arc_m.symm.trans (γ_m_ps.trans (γ_t_ps.symm.trans arc_t))
  let γ_bt : Path a_b' a_t' := arc_b.symm.trans (γ_b_ps.trans (γ_t_ps.symm.trans arc_t))
  have htrans_le : ∀ {x y z : V} (p₁ : Path x y) (p₂ : Path y z),
      (∀ t, ⟪coordinateToEuclidean (Y (p₁ t).1 - p₀), coordinateToEuclidean e_n⟫ ≤ B_step / 5) →
      (∀ t, ⟪coordinateToEuclidean (Y (p₂ t).1 - p₀), coordinateToEuclidean e_n⟫ ≤ B_step / 5) →
      ∀ t, ⟪coordinateToEuclidean (Y ((p₁.trans p₂) t).1 - p₀), coordinateToEuclidean e_n⟫ ≤ B_step / 5 := by
    intro x y z p₁ p₂ h1 h2 t
    rcases hpath_trans_mem p₁ p₂ t with ⟨s, hs⟩ | ⟨s, hs⟩ <;> rw [← hs]
    · exact h1 s
    · exact h2 s
  have hsymm_le : ∀ {x y : V} (p₁ : Path x y),
      (∀ t, ⟪coordinateToEuclidean (Y (p₁ t).1 - p₀), coordinateToEuclidean e_n⟫ ≤ B_step / 5) →
      ∀ t, ⟪coordinateToEuclidean (Y (p₁.symm t).1 - p₀), coordinateToEuclidean e_n⟫ ≤ B_step / 5 :=
    fun _ h1 t => h1 (unitInterval.symm t)
  have harcb_half : ∀ t, ⟪coordinateToEuclidean (Y (arc_b t).1 - p₀), coordinateToEuclidean e_n⟫ ≤ B_step / 5 :=
    fun t => hinner_tube_le (arc_b t).1 (harcb_t t)
  have harct_half : ∀ t, ⟪coordinateToEuclidean (Y (arc_t t).1 - p₀), coordinateToEuclidean e_n⟫ ≤ B_step / 5 :=
    fun t => hinner_tube_le (arc_t t).1 (harct_t t)
  have hγbm_half : ∀ t, ⟪coordinateToEuclidean (Y (γ_bm t).1 - p₀), coordinateToEuclidean e_n⟫ ≤ B_step / 5 :=
    htrans_le _ _ (hsymm_le _ harcb_half) (htrans_le _ _ hγb_ps (htrans_le _ _ (hsymm_le _ hγm_ps) harc_m_half))
  have hγmt_half : ∀ t, ⟪coordinateToEuclidean (Y (γ_mt t).1 - p₀), coordinateToEuclidean e_n⟫ ≤ B_step / 5 :=
    htrans_le _ _ (hsymm_le _ harc_m_half) (htrans_le _ _ hγm_ps (htrans_le _ _ (hsymm_le _ hγt_ps) harct_half))
  have hγbt_half : ∀ t, ⟪coordinateToEuclidean (Y (γ_bt t).1 - p₀), coordinateToEuclidean e_n⟫ ≤ B_step / 5 :=
    htrans_le _ _ (hsymm_le _ harcb_half) (htrans_le _ _ hγb_ps (htrans_le _ _ (hsymm_le _ hγt_ps) harct_half))
  -- Core connectedness of `a_b', a_m', a_t'` inside `O_core` along `arc_b, arc_m, arc_t`!
  have htube_in_core : ∀ q : M, q ∈ U_loc → (∃ u ∈ segment ℝ c_k p₀, ‖coordinateToEuclidean (Y q - u)‖ < B_arc / 8) → q ∈ O_core := by
    rintro q hqU ⟨u, ⟨s, t, hs, ht, hst, rfl⟩, hlt⟩
    refine ⟨hqU, mem_ball_zero_iff.mpr ?_⟩
    have hu : ‖coordinateToEuclidean (s • c_k + t • p₀)‖ ≤ r_a := by
      rw [map_add, map_smul, map_smul]; refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht,
        hnorm_c r_a θ_k hra_pos.le, hnorm_c r_a θ_n hra_pos.le]
      have : s * r_a + t * r_a = r_a := by rw [← add_mul, hst, one_mul]
      linarith only [this]
    have htri : ‖X q‖ ≤ ‖coordinateToEuclidean (Y q - (s • c_k + t • p₀))‖ + ‖coordinateToEuclidean (s • c_k + t • p₀)‖ := by
      conv_lhs => rw [show X q = coordinateToEuclidean ((Y q - (s • c_k + t • p₀)) + (s • c_k + t • p₀)) by simp [X], map_add]
      exact norm_add_le _ _
    show ‖X q‖ < 2.5 * (6 * r_k); dsimp only [B_arc, r_a] at hlt hu htri ⊢; linarith only [htri, hlt, hu, hrk_pos]
  have harc_to_core : ∀ {x y : V} (p₁ : Path x y), (∀ t, (p₁ t).1 ∈ O_core) →
      x.1 ∈ connectedComponentIn O_core pstar → y.1 ∈ connectedComponentIn O_core pstar := by
    intro x y p₁ hp₁ hx
    have hpc : IsPreconnected ((fun t : Icc (0 : ℝ) 1 => (p₁ t).1) '' univ) :=
      isPreconnected_univ.image _ (continuous_subtype_val.comp p₁.continuous).continuousOn
    have hyx : y.1 ∈ connectedComponentIn O_core x.1 :=
      hpc.subset_connectedComponentIn ⟨0, mem_univ _, by simp [p₁.source]⟩
        (by rintro _ ⟨t, _, rfl⟩; exact hp₁ t) ⟨1, mem_univ _, by simp [p₁.target]⟩
    rwa [← connectedComponentIn_eq hx] at hyx
  have hab'_Oc : a_b'.1 ∈ connectedComponentIn O_core pstar :=
    harc_to_core arc_b (fun t => htube_in_core (arc_b t).1 (arc_b t).2 (harcb_t t)) hab_Oc
  have hat'_Oc : a_t'.1 ∈ connectedComponentIn O_core pstar :=
    harc_to_core arc_t (fun t => htube_in_core (arc_t t).1 (arc_t t).2 (harct_t t)) hat_Oc
  have ham'_Oc : a_m'.1 ∈ connectedComponentIn O_core pstar := by
    refine harc_to_core arc_m (fun t => ?_) ham_Oc
    refine ⟨(arc_m t).2, mem_ball_zero_iff.mpr ?_⟩
    have hmem_or : (arc_m t) ∈ range arc_m0 ∨ (arc_m t) ∈ range arc_m1 := hpath_trans_mem arc_m0 arc_m1 t
    have hπ_le : ‖spatialGraphProjection 0 1 (Y (arc_m t).1)‖ ≤ r_a + 1.5 * s_k := by
      rcases hmem_or with ⟨s, hs⟩ | ⟨s, hs⟩
      · rw [← hs]
        have hgr := (st.hΨ_prop _ (hseg_am_in s.1 s.2)).2.1
        have hπ_eq : spatialGraphProjection 0 1 (Y (arc_m0 s).1) = Complex.exp (((1 - s.1 : ℝ) : ℂ) * w_am + (s.1 : ℂ) * w_mk) := by
          change spatialGraphProjection 0 1 (Y (st.Ψ _)) = _; rw [hgr]
          apply Complex.ext
          · simp [spatialGraphProjection, Complex.equivRealProdCLM_symm_apply, logarithmicGraph]
          · simp [spatialGraphProjection, Complex.equivRealProdCLM_symm_apply, logarithmicGraph]
        rw [hπ_eq, Complex.norm_exp]
        have hw1 : w_am.re ≤ Real.log (r_a + 1.5 * s_k) := by
          have hhi : ‖spatialGraphProjection 0 1 (Y a_mM)‖ ≤ r_a + 1.5 * s_k := by
            have := norm_sub_norm_le (spatialGraphProjection 0 1 (Y a_mM)) ((r_a : ℂ) * Complex.exp ((θ_k : ℂ) * I))
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hra_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one] at this
            linarith only [this, ham_near]
          simp only [w_am, cm1PropIII11SectorLog, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
            Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
          exact Real.log_le_log (by linarith only [hwam_sp.1, hra_pos, hr_k_eq, hs_pos]) hhi
        have hw2 : w_mk.re ≤ Real.log (r_a + 1.5 * s_k) := by
          simp only [w_mk, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
            Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
          exact Real.log_le_log hra_pos (by linarith only [hs_pos])
        have hre_eq : (((1 - s.1 : ℝ) : ℂ) * w_am + (s.1 : ℂ) * w_mk).re = (1 - s.1) * w_am.re + s.1 * w_mk.re := by simp
        rw [← Real.exp_log (by positivity : (0 : ℝ) < r_a + 1.5 * s_k)]
        exact Real.exp_le_exp.mpr (by rw [hre_eq]; nlinarith only [hw1, hw2, s.2.1, s.2.2])
      · rw [← hs]
        have hgr := (st.hΨ_prop _ (hlog_arc_in s.1 s.2)).2.1
        have hπ_eq : spatialGraphProjection 0 1 (Y (arc_m1 s).1) = (r_a : ℂ) * Complex.exp (((θ_k + s.1 * (Real.pi / 8) : ℝ) : ℂ) * I) := by
          let w_s : ℂ := (Real.log r_a : ℂ) + ((θ_k + s.1 * (Real.pi / 8) : ℝ) : ℂ) * I
          have h1 : spatialGraphProjection 0 1 (logarithmicGraph st.u w_s) = Complex.exp w_s := by
            apply Complex.ext <;> simp [spatialGraphProjection, Complex.equivRealProdCLM_symm_apply, logarithmicGraph]
          change spatialGraphProjection 0 1 (Y (st.Ψ w_s)) = _
          rw [hgr, h1]; dsimp only [w_s]; rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hra_pos]
        rw [hπ_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hra_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
        linarith only [hs_pos]
    have hle := hnorm_le_proj_z (arc_m t).1
    have hz := hUloc_slab (arc_m t).1 (subset_closure (arc_m t).2)
    show ‖X (arc_m t).1‖ < 2.5 * (6 * r_k); dsimp only [r_a] at hπ_le ⊢; linarith only [hle, hπ_le, hz, hh_tiny, hr_k_eq, hs_pos]
  exact ⟨a_b', a_m', a_t', γ_bm, γ_mt, γ_bt, rfl, hab'_near, ham'_near, hat'_near,
    hab'_Oc, ham'_Oc, hat'_Oc, hγbm_half, hγmt_half, hγbt_half,
    hsep_bm, hsep_mt, hsep_bt, hab'_lt.trans hst_ab'.1, hst_at'.2.trans hat'_gt⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_propIII11_step_seeds
