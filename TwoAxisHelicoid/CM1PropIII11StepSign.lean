import TwoAxisHelicoid.CM1PropIII11StepSeed

/-!
# CM I Proposition III.1.1 — Stage 4B-2a: Sector Lift Uniqueness & Sign Propagation (`CM1PropIII11StepSign`)
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Function Topology Metric InnerProductSpace Manifold
open scoped Topology ContDiff Manifold RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

theorem cm1_propIII11_sector_lifts_agree
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    {S : Set ℂ} (hSc : IsPreconnected S) {Ψ₁ Ψ₂ : ℂ → M} {u₁ u₂ : ℂ → ℝ}
    (hΨ₁_c : ContinuousOn Ψ₁ S) (hΨ₂_c : ContinuousOn Ψ₂ S)
    (hΨ₁_p : ∀ w ∈ S, Y (Ψ₁ w) = logarithmicGraph u₁ w ∧
      Injective (fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y) ∘ (chartAt ℂ (Ψ₁ w)).symm) ((chartAt ℂ (Ψ₁ w)) (Ψ₁ w))))
    (hΨ₂_p : ∀ w ∈ S, Y (Ψ₂ w) = logarithmicGraph u₂ w)
    {w₀ : ℂ} (hw₀ : w₀ ∈ S) (h0 : Ψ₁ w₀ = Ψ₂ w₀) :
    EqOn Ψ₁ Ψ₂ S := by
  let _instPC : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hSc
  let f₁ : S → M := fun w => Ψ₁ w.1
  let f₂ : S → M := fun w => Ψ₂ w.1
  have hf₁_c : Continuous f₁ := continuousOn_iff_continuous_domRestrict.mp hΨ₁_c
  have hf₂_c : Continuous f₂ := continuousOn_iff_continuous_domRestrict.mp hΨ₂_c
  let T : Set S := {w | f₁ w = f₂ w}
  have hT_open : IsOpen T := by
    rw [isOpen_iff_mem_nhds]; intro w hw
    have hfeq : Ψ₁ w.1 = Ψ₂ w.1 := hw
    obtain ⟨O, hO_nhd, hO_inj⟩ := cm1_propIII11_local_proj_injOn regular (hΨ₁_p w.1 w.2).2
    filter_upwards [hf₁_c.continuousAt.preimage_mem_nhds hO_nhd,
      hf₂_c.continuousAt.preimage_mem_nhds (hfeq ▸ hO_nhd)] with z hz1 hz2
    refine hO_inj hz1 hz2 ?_
    change spatialGraphProjection 0 1 (Y (Ψ₁ z.1)) = spatialGraphProjection 0 1 (Y (Ψ₂ z.1))
    rw [(hΨ₁_p z.1 z.2).1, hΨ₂_p z.1 z.2]
    apply Complex.ext
    · simp [spatialGraphProjection, Complex.equivRealProdCLM_symm_apply, logarithmicGraph]
    · simp [spatialGraphProjection, Complex.equivRealProdCLM_symm_apply, logarithmicGraph]
  have hwhole : T = univ := IsClopen.eq_univ ⟨isClosed_eq hf₁_c hf₂_c, hT_open⟩ ⟨⟨w₀, hw₀⟩, h0⟩
  intro w hw
  have hmem : (⟨w, hw⟩ : S) ∈ T := by rw [hwhole]; trivial
  exact hmem

/-- Helper: along a `(B_step / 8)`-tight `(B_step / 8)`-tube path `ν : Path a₀ z₁` from `p₀ = r_a e^{i θ_n}`
to `p₁ = 1.09 * r_hi e^{i θ_n}`, separated from `a_m'` in `O_38` and from `z_mid'` in `H_e`,
the strict sign `σ * Y a₀ 2 < σ * st.u (log_n (π a₀))` propagates to a point `a_test ∈ range ν`
at radius `r_test := 1.05 * r_n` inside `connectedComponentIn H_next z₁`! -/
theorem cm1_propIII11_step_propagate_sign_to_test
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (embedded : IsClosedEmbedding Y)
    {U_loc : Set M} {hUloc_open : IsOpen U_loc} {pstar : M}
    {s_k r_k r_hi h_slab θ_k : ℝ} (hs_pos : 0 < s_k) (hr_k_eq : r_k = 200 * s_k)
    (hr_2next : 2 * (1200 * r_k) < r_hi)
    (hh_tiny : h_slab ≤ s_k / (4 * 10 ^ 9))
    (hUloc_slab : ∀ q ∈ closure U_loc, |Y q 2| ≤ h_slab)
    (st : CM1PropIII11SectorState Y U_loc pstar s_k r_k r_hi h_slab θ_k)
    {a₀ a_m' m_j z₁ z_mid' : (⟨U_loc, hUloc_open⟩ : TopologicalSpace.Opens M)}
    (ha_m'_eq : a_m'.1 = st.Ψ ((Real.log (5 * r_k) : ℂ) + ((θ_k + Real.pi / 8 : ℝ) : ℂ) * I))
    (hm_j_eq : m_j.1 = st.Ψ ((Real.log (0.98 * r_hi) : ℂ) + ((θ_k + Real.pi / 8 : ℝ) : ℂ) * I))
    (ha₀_near : ‖coordinateToEuclidean (Y a₀.1 - ![5 * r_k * Real.cos (θ_k + Real.pi / 8), 5 * r_k * Real.sin (θ_k + Real.pi / 8), 0])‖ < 0.0025 * (5 * r_k))
    (hz₁_near : ‖coordinateToEuclidean (Y z₁.1 - ![1.09 * r_hi * Real.cos (θ_k + Real.pi / 8), 1.09 * r_hi * Real.sin (θ_k + Real.pi / 8), 0])‖ < (0.25 * (5 * r_k)) / 4)
    (hsep_O38 : connectedComponentIn {q : (⟨U_loc, hUloc_open⟩ : TopologicalSpace.Opens M) |
        ‖coordinateToEuclidean (Y q.1 - ![5 * r_k * Real.cos (θ_k + Real.pi / 8), 5 * r_k * Real.sin (θ_k + Real.pi / 8), 0])‖ < 0.38 * (5 * r_k)} a₀ ≠
      connectedComponentIn {q : (⟨U_loc, hUloc_open⟩ : TopologicalSpace.Opens M) |
        ‖coordinateToEuclidean (Y q.1 - ![5 * r_k * Real.cos (θ_k + Real.pi / 8), 5 * r_k * Real.sin (θ_k + Real.pi / 8), 0])‖ < 0.38 * (5 * r_k)} a_m')
    (hsep_He : connectedComponentIn {q : (⟨U_loc, hUloc_open⟩ : TopologicalSpace.Opens M) |
        3 * (0.25 * (5 * r_k)) / 5 < ⟪coordinateToEuclidean (Y q.1 - ![5 * r_k * Real.cos (θ_k + Real.pi / 8), 5 * r_k * Real.sin (θ_k + Real.pi / 8), 0]),
          coordinateToEuclidean ![Real.cos (θ_k + Real.pi / 8), Real.sin (θ_k + Real.pi / 8), 0]⟫} z₁ ≠
      connectedComponentIn {q : (⟨U_loc, hUloc_open⟩ : TopologicalSpace.Opens M) |
        3 * (0.25 * (5 * r_k)) / 5 < ⟪coordinateToEuclidean (Y q.1 - ![5 * r_k * Real.cos (θ_k + Real.pi / 8), 5 * r_k * Real.sin (θ_k + Real.pi / 8), 0]),
          coordinateToEuclidean ![Real.cos (θ_k + Real.pi / 8), Real.sin (θ_k + Real.pi / 8), 0]⟫} z_mid')
    (ν : Path a₀ z₁)
    (hν_tube : ∀ t, ∃ u ∈ segment ℝ ![5 * r_k * Real.cos (θ_k + Real.pi / 8), 5 * r_k * Real.sin (θ_k + Real.pi / 8), 0]
        ![1.09 * r_hi * Real.cos (θ_k + Real.pi / 8), 1.09 * r_hi * Real.sin (θ_k + Real.pi / 8), 0],
      ‖coordinateToEuclidean (Y (ν t).1 - u)‖ < (0.25 * (5 * r_k)) / 8)
    (hν_tight : catenoid_monotone_tight (fun x : (⟨U_loc, hUloc_open⟩ : TopologicalSpace.Opens M) =>
      coordinateToEuclidean (Y x.1)) (range ν) ((0.25 * (5 * r_k)) / 8))
    (ν_tail : Path m_j z_mid')
    (hνt_tube : ∀ t, ∃ u ∈ segment ℝ ![0.98 * r_hi * Real.cos (θ_k + Real.pi / 8), 0.98 * r_hi * Real.sin (θ_k + Real.pi / 8), 0]
        ![1.09 * r_hi * Real.cos (θ_k + Real.pi / 8), 1.09 * r_hi * Real.sin (θ_k + Real.pi / 8), 0],
      ‖coordinateToEuclidean (Y (ν_tail t).1 - u)‖ < (0.25 * (5 * r_k)) / 32)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hstart : σ * Y a₀.1 2 < σ * st.u (cm1PropIII11SectorLog (θ_k + Real.pi / 8) (spatialGraphProjection 0 1 (Y a₀.1)))) :
    let θ_n := θ_k + Real.pi / 8
    let s_n := 6 * r_k
    let r_n := 1200 * r_k
    let r_test := 1.05 * r_n
    let H_next := {q ∈ U_loc | s_n < (Complex.exp (-((θ_n : ℂ) * I)) * spatialGraphProjection 0 1 (Y q)).re}
    ∃ a_t ∈ (fun q : (⟨U_loc, hUloc_open⟩ : TopologicalSpace.Opens M) => q.1) '' range ν,
      a_t ∈ connectedComponentIn H_next z₁.1 ∧
      ‖spatialGraphProjection 0 1 (Y a_t) - (r_test : ℂ) * Complex.exp ((θ_n : ℂ) * I)‖ ≤ 1.5 * s_n ∧
      σ * Y a_t 2 < σ * st.u (cm1PropIII11SectorLog θ_n (spatialGraphProjection 0 1 (Y a_t))) := by
  intro θ_n s_n r_n r_test H_next
  let V : TopologicalSpace.Opens M := ⟨U_loc, hUloc_open⟩
  let r_a : ℝ := 5 * r_k
  let B_step : ℝ := 0.25 * r_a
  let p₀ : Fin 3 → ℝ := ![r_a * Real.cos θ_n, r_a * Real.sin θ_n, 0]
  let p₁ : Fin 3 → ℝ := ![1.09 * r_hi * Real.cos θ_n, 1.09 * r_hi * Real.sin θ_n, 0]
  let e_n : Fin 3 → ℝ := ![Real.cos θ_n, Real.sin θ_n, 0]
  let O_38 : Set V := {q : V | ‖coordinateToEuclidean (Y q.1 - p₀)‖ < 0.38 * r_a}
  let H_e : Set V := {q : V | 3 * B_step / 5 < ⟪coordinateToEuclidean (Y q.1 - p₀), coordinateToEuclidean e_n⟫}
  have contY : Continuous Y := embedded.continuous
  have hrk_pos : 0 < r_k := by linarith only [hs_pos, hr_k_eq]
  have hra_pos : 0 < r_a := by dsimp only [r_a]; positivity
  have hrhi_pos : 0 < r_hi := by linarith only [hr_2next, hrk_pos]
  have hBstep_pos : 0 < B_step := by dsimp only [B_step]; positivity
  have hπc : ∀ ρ : ℝ, spatialGraphProjection 0 1 ![ρ * Real.cos θ_n, ρ * Real.sin θ_n, 0] = (ρ : ℂ) * Complex.exp ((θ_n : ℂ) * I) := fun ρ => by
    apply Complex.ext
    · change ρ * Real.cos θ_n = _; simp [Complex.exp_ofReal_mul_I_re]
    · change ρ * Real.sin θ_n = _; simp [Complex.exp_ofReal_mul_I_im]
  have hrot_c : ∀ ρ : ℝ, Complex.exp (-((θ_n : ℂ) * I)) * spatialGraphProjection 0 1 ![ρ * Real.cos θ_n, ρ * Real.sin θ_n, 0] = (ρ : ℂ) := fun ρ => by
    rw [hπc ρ, mul_comm (ρ : ℂ), ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  have hrot_re_eq : ∀ q : M,
      (Complex.exp (-((θ_n : ℂ) * I)) * spatialGraphProjection 0 1 (Y q)).re =
        ⟪coordinateToEuclidean (Y q - p₀), coordinateToEuclidean e_n⟫ + r_a := fun q => by
    rw [PiLp.inner_apply]; simp only [Fin.sum_univ_three, coordinateToEuclidean_apply, RCLike.inner_apply, conj_trivial]
    have h1 : (Complex.exp (-((θ_n : ℂ) * I)) * spatialGraphProjection 0 1 (Y q)).re =
        Y q 0 * Real.cos θ_n + Y q 1 * Real.sin θ_n := by
      rw [show -((θ_n : ℂ) * I) = ((-θ_n : ℝ) : ℂ) * I by push_cast; ring, Complex.mul_re,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]
      simp only [spatialGraphProjection, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.proj_apply, Complex.equivRealProdCLM_symm_apply,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add, sub_zero]
      ring
    rw [h1]
    change Y q 0 * Real.cos θ_n + Y q 1 * Real.sin θ_n =
      (Real.cos θ_n * (Y q 0 - r_a * Real.cos θ_n) + Real.sin θ_n * (Y q 1 - r_a * Real.sin θ_n) + 0 * (Y q 2 - 0)) + r_a
    linear_combination r_a * Real.cos_sq_add_sin_sq θ_n
  -- Tube coordinate bounds for any point `q ∈ range ν`:
  have htube_coords : ∀ q ∈ range ν,
      let ζ := Complex.exp (-((θ_n : ℂ) * I)) * spatialGraphProjection 0 1 (Y q.1)
      0.96 * r_a ≤ ζ.re ∧ |ζ.im| < B_step / 8 := by
    rintro q ⟨t, rfl⟩
    obtain ⟨u, ⟨s, s', _hs, hs', hss', rfl⟩, hlt⟩ := hν_tube t
    have hrot : ‖Complex.exp (-((θ_n : ℂ) * I)) * spatialGraphProjection 0 1 (Y (ν t).1) -
        ((s * r_a + s' * (1.09 * r_hi) : ℝ) : ℂ)‖ < B_step / 8 := by
      have hu_rot : Complex.exp (-((θ_n : ℂ) * I)) * spatialGraphProjection 0 1 (s • p₀ + s' • p₁) =
          ((s * r_a + s' * (1.09 * r_hi) : ℝ) : ℂ) := by
        rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul, mul_add,
          mul_left_comm, hrot_c r_a, mul_left_comm, hrot_c (1.09 * r_hi)]; push_cast; ring
      rw [← hu_rot, ← mul_sub, norm_mul, show -((θ_n : ℂ) * I) = ((-θ_n : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul, ← dist_eq_norm]
      exact (cm1_propIII11_proj_dist_le _ _).trans_lt (by rw [dist_eq_norm, ← map_sub]; exact hlt)
    have hre := (Complex.abs_re_le_norm _).trans_lt hrot
    have him := (Complex.abs_im_le_norm _).trans_lt hrot
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero] at hre him
    have hcomb : r_a ≤ s * r_a + s' * (1.09 * r_hi) := by
      have h1 : r_a ≤ 1.09 * r_hi := by dsimp only [r_a]; linarith only [hr_2next, hrk_pos]
      have h2 := mul_le_mul_of_nonneg_left h1 hs'
      have h3 : s * r_a + s' * r_a = r_a := by rw [← add_mul, hss', one_mul]
      linarith only [h2, h3]
    exact ⟨by dsimp only [B_step] at hre; linarith only [(abs_lt.mp hre).1, hcomb, hra_pos], him⟩
  -- For any `q ∈ range ν` with `Re(e^{-i θ_n} π (Y q)) ≤ 0.90 * r_hi`, `w_q := log_n (π (Y q))` lies in `FullSector r_k r_hi θ_k`
  -- with `|w_q.im - θ_n| ≤ 0.06` and `exp w_q = π (Y q)`!
  have hlog_in : ∀ q ∈ range ν,
      (Complex.exp (-((θ_n : ℂ) * I)) * spatialGraphProjection 0 1 (Y q.1)).re ≤ 0.90 * r_hi →
      let w_q := cm1PropIII11SectorLog θ_n (spatialGraphProjection 0 1 (Y q.1))
      w_q ∈ cm1PropIII11FullSector r_k r_hi θ_k ∧ Complex.exp w_q = spatialGraphProjection 0 1 (Y q.1) ∧
      |w_q.im - θ_n| ≤ 0.06 := by
    intro q hq hre_hi
    obtain ⟨hre_lo, him_lt⟩ := htube_coords q hq
    let u : ℂ := spatialGraphProjection 0 1 (Y q.1) * Complex.exp (-((θ_n : ℂ) * I))
    have hu_eq : u = Complex.exp (-((θ_n : ℂ) * I)) * spatialGraphProjection 0 1 (Y q.1) := mul_comm _ _
    have hure_lo : 0.96 * r_a ≤ u.re := by rw [hu_eq]; exact hre_lo
    have hure_hi : u.re ≤ 0.90 * r_hi := by rw [hu_eq]; exact hre_hi
    have huim_lt : |u.im| < B_step / 8 := by rw [hu_eq]; exact him_lt
    have hun_eq : ‖u‖ = ‖spatialGraphProjection 0 1 (Y q.1)‖ := by
      dsimp only [u]; rw [norm_mul, show -((θ_n : ℂ) * I) = ((-θ_n : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hun_lo : 0.96 * r_a ≤ ‖u‖ := hure_lo.trans (Complex.re_le_norm u)
    have hupos : 0 < ‖u‖ := by linarith only [hun_lo, hra_pos]
    have hun_hi : ‖u‖ < 0.95 * r_hi := by
      have hsq : ‖u‖ ^ 2 = u.re ^ 2 + |u.im| ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, sq_abs]; ring
      have h1 : u.re ^ 2 ≤ (0.90 * r_hi) ^ 2 := pow_le_pow_left₀ (by linarith only [hure_lo, hra_pos]) hure_hi 2
      have h2 : |u.im| ^ 2 ≤ (B_step / 8) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) huim_lt.le 2
      have hB_sm : B_step / 8 < 0.01 * r_hi := by dsimp only [B_step, r_a]; linarith only [hr_2next, hrk_pos]
      nlinarith only [hsq, h1, h2, hB_sm, hBstep_pos, hrhi_pos, hupos]
    have harg_half : |Complex.arg u| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by linarith only [hure_lo, hra_pos]))
    have hsin_le : |Real.sin (Complex.arg u)| ≤ 0.035 := by
      rw [Complex.sin_arg, abs_div, abs_of_pos hupos, div_le_iff₀ hupos]
      dsimp only [B_step] at huim_lt
      nlinarith only [huim_lt, hun_lo, hra_pos]
    have harg_le : |Complex.arg u| ≤ 0.06 := by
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
      have h2 : 2 * |Complex.arg u| ≤ 0.035 * Real.pi := by
        have h3 := hmul.trans hsin_le
        have h4 := mul_le_mul_of_nonneg_right h3 hpi_pos.le
        have h5 : 2 / Real.pi * |Complex.arg u| * Real.pi = 2 * |Complex.arg u| := by field_simp [hpi_pos.ne']
        linarith only [h4, h5]
      nlinarith only [h2, hpi_lt]
    have hw_re : (cm1PropIII11SectorLog θ_n (spatialGraphProjection 0 1 (Y q.1))).re = Real.log ‖u‖ := by
      simp [cm1PropIII11SectorLog, hun_eq]
    have hw_im : (cm1PropIII11SectorLog θ_n (spatialGraphProjection 0 1 (Y q.1))).im = θ_n + Complex.arg u := by
      simp [cm1PropIII11SectorLog, u]
    have hexp : Complex.exp (cm1PropIII11SectorLog θ_n (spatialGraphProjection 0 1 (Y q.1))) =
        spatialGraphProjection 0 1 (Y q.1) := by
      unfold cm1PropIII11SectorLog
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (hun_eq ▸ hupos),
        show ((θ_n + Complex.arg u : ℝ) : ℂ) * I = (θ_n : ℂ) * I + (Complex.arg u : ℂ) * I by push_cast; ring,
        Complex.exp_add, mul_left_comm, ← hun_eq, Complex.norm_mul_exp_arg_mul_I]
      dsimp only [u]; rw [mul_left_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, hexp, by rw [hw_im]; simpa using harg_le⟩
    · rw [hw_re]; exact Real.log_lt_log hrk_pos (by dsimp only [r_a] at hun_lo; linarith only [hun_lo, hrk_pos])
    · rw [hw_re]; exact Real.log_lt_log hupos (by linarith only [hun_hi, hrhi_pos])
    · rw [hw_im]; dsimp only [θ_n]; linarith only [(abs_le.mp harg_le).1, Real.pi_gt_three]
    · rw [hw_im]; dsimp only [θ_n]; linarith only [(abs_le.mp harg_le).2, Real.pi_gt_three]
  -- Continuity of `q ↦ st.u (log_n (π (Y q)))` on `{q ∈ range ν | Re ≤ 0.90 * r_hi}`!
  have hlog_cont_sub : ∀ S_sub : Set V, S_sub ⊆ range ν →
      (∀ q ∈ S_sub, (Complex.exp (-((θ_n : ℂ) * I)) * spatialGraphProjection 0 1 (Y q.1)).re ≤ 0.90 * r_hi) →
      ContinuousOn (fun q : V => st.u (cm1PropIII11SectorLog θ_n (spatialGraphProjection 0 1 (Y q.1)))) S_sub := by
    intro S_sub hsub hre_sub
    have hu_cont : ContinuousOn st.u (cm1PropIII11FullSector r_k r_hi θ_k) :=
      fun w hw => (st.hΨ_prop w hw).2.2.1.continuousAt.continuousWithinAt
    have hlog_c : ContinuousOn (fun q : V => cm1PropIII11SectorLog θ_n (spatialGraphProjection 0 1 (Y q.1))) S_sub := by
      intro q hq
      have hre_lo := (htube_coords q (hsub hq)).1
      let u_f : V → ℂ := fun x => spatialGraphProjection 0 1 (Y x.1) * Complex.exp (-((θ_n : ℂ) * I))
      have huf_c : Continuous u_f :=
        ((spatialGraphProjection 0 1).continuous.comp (contY.comp continuous_subtype_val)).mul continuous_const
      have huq_re : 0 < (u_f q).re := by
        have : u_f q = Complex.exp (-((θ_n : ℂ) * I)) * spatialGraphProjection 0 1 (Y q.1) := mul_comm _ _
        rw [this]; linarith only [hre_lo, hra_pos]
      have hπq_ne : spatialGraphProjection 0 1 (Y q.1) ≠ 0 := fun h0 => by
        have : u_f q = 0 := by simp [u_f, h0]
        rw [this, Complex.zero_re] at huq_re; exact lt_irrefl 0 huq_re
      have hnorm_c : Continuous (fun x : V => ‖spatialGraphProjection 0 1 (Y x.1)‖) :=
        ((spatialGraphProjection 0 1).continuous.comp (contY.comp continuous_subtype_val)).norm
      have hre_c : ContinuousAt (fun x : V => (Real.log ‖spatialGraphProjection 0 1 (Y x.1)‖ : ℂ)) q :=
        Complex.continuous_ofReal.continuousAt.comp (hnorm_c.continuousAt.log (norm_ne_zero_iff.mpr hπq_ne))
      have him_c : ContinuousAt (fun x : V => ((θ_n + Complex.arg (u_f x) : ℝ) : ℂ) * I) q :=
        (Complex.continuous_ofReal.continuousAt.comp
          (continuousAt_const.add ((Complex.continuousAt_arg (Complex.mem_slitPlane_iff.mpr (Or.inl huq_re))).comp huf_c.continuousAt))).mul
          continuousAt_const
      exact (hre_c.add him_c).continuousWithinAt
    exact hu_cont.comp hlog_c fun q hq => (hlog_in q (hsub hq) (hre_sub q hq)).1
  -- Find `t_last := sSup {t ∈ [0, 1] | Re(ν t) ≤ s_n}` and `t_test := sInf {t ∈ [t_last, 1] | r_test ≤ Re(ν t)}`!
  let f : ℝ → ℝ := fun t =>
    (Complex.exp (-((θ_n : ℂ) * I)) * spatialGraphProjection 0 1 (Y (ν (projIcc 0 1 zero_le_one t)).1)).re
  have hf_cont : Continuous f := Complex.continuous_re.comp (continuous_const.mul
    ((spatialGraphProjection 0 1).continuous.comp (contY.comp (continuous_subtype_val.comp (ν.continuous.comp continuous_projIcc)))))
  have hf0 : f 0 < s_n := by
    have hrot : ‖Complex.exp (-((θ_n : ℂ) * I)) * spatialGraphProjection 0 1 (Y a₀.1) - (r_a : ℂ)‖ < 0.0025 * r_a := by
      rw [← hrot_c r_a, ← mul_sub, norm_mul, show -((θ_n : ℂ) * I) = ((-θ_n : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul, ← dist_eq_norm]
      exact (cm1_propIII11_proj_dist_le _ _).trans_lt (by rw [dist_eq_norm, ← map_sub]; exact ha₀_near)
    have hre := (Complex.abs_re_le_norm _).trans_lt hrot
    simp only [Complex.sub_re, Complex.ofReal_re] at hre
    have h0 : f 0 = (Complex.exp (-((θ_n : ℂ) * I)) * spatialGraphProjection 0 1 (Y a₀.1)).re := by
      dsimp only [f]; rw [projIcc_left]
      exact congrArg (fun q : V => (Complex.exp (-((θ_n : ℂ) * I)) * spatialGraphProjection 0 1 (Y q.1)).re) ν.source
    rw [h0]; dsimp only [s_n, r_a] at hre ⊢; linarith only [(abs_lt.mp hre).2, hrk_pos]
  have hf1 : r_test < f 1 := by
    have hrot : ‖Complex.exp (-((θ_n : ℂ) * I)) * spatialGraphProjection 0 1 (Y z₁.1) - ((1.09 * r_hi : ℝ) : ℂ)‖ < B_step / 4 := by
      rw [← hrot_c (1.09 * r_hi), ← mul_sub, norm_mul, show -((θ_n : ℂ) * I) = ((-θ_n : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul, ← dist_eq_norm]
      exact (cm1_propIII11_proj_dist_le _ _).trans_lt (by rw [dist_eq_norm, ← map_sub]; exact hz₁_near)
    have hre := (Complex.abs_re_le_norm _).trans_lt hrot
    simp only [Complex.sub_re, Complex.ofReal_re] at hre
    have h1 : f 1 = (Complex.exp (-((θ_n : ℂ) * I)) * spatialGraphProjection 0 1 (Y z₁.1)).re := by
      dsimp only [f]; rw [projIcc_right]
      exact congrArg (fun q : V => (Complex.exp (-((θ_n : ℂ) * I)) * spatialGraphProjection 0 1 (Y q.1)).re) ν.target
    rw [h1]; dsimp only [r_test, r_n, B_step, r_a] at hre ⊢; linarith only [(abs_lt.mp hre).1, hr_2next, hrk_pos]
  let S_le : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | f t ≤ s_n}
  have hSle_ne : S_le.Nonempty := ⟨0, ⟨left_mem_Icc.mpr zero_le_one, hf0.le⟩⟩
  have hSle_bdd : BddAbove S_le := ⟨1, fun _ h => h.1.2⟩
  let t_last : ℝ := sSup S_le
  have htlast_mem : t_last ∈ S_le := (isClosed_Icc.inter (isClosed_le hf_cont continuous_const)).csSup_mem hSle_ne hSle_bdd
  have htlast_lt1 : t_last < 1 := lt_of_le_of_ne htlast_mem.1.2 fun h1 => by
    have := htlast_mem.2; rw [h1] at this; dsimp only [r_test, r_n, s_n] at hf1 this; linarith only [this, hf1, hrk_pos]
  have hf_gt_sn : ∀ t ∈ Ioc t_last 1, s_n < f t := fun t ht => by
    by_contra hle; push Not at hle
    exact not_le_of_gt ht.1 (le_csSup hSle_bdd ⟨⟨htlast_mem.1.1.trans ht.1.le, ht.2⟩, hle⟩)
  have hf_tlast : f t_last = s_n := by
    refine le_antisymm htlast_mem.2 ?_
    by_contra hlt; push Not at hlt
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hf_cont.continuousAt (s_n - f t_last) (by linarith only [hlt])
    let t' := min 1 (t_last + δ / 2)
    have ht'_gt : t_last < t' := lt_min htlast_lt1 (by linarith only [hδ])
    have ht'_le1 : t' ≤ 1 := min_le_left _ _
    have ht'_d : dist t' t_last < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht'_gt)]; linarith only [min_le_right (1 : ℝ) (t_last + δ / 2), hδ]
    have hft' : f t' < s_n := by
      have := hball ht'_d; rw [Real.dist_eq] at this; linarith only [(abs_lt.mp this).2]
    linarith only [hf_gt_sn t' ⟨ht'_gt, ht'_le1⟩, hft']
  -- Phase 1 (inside `O_38`): propagate strict sign from `a₀` to `ν τ_last` via `hν_tight a₀ (ν τ_last)`!
  let τ_last : Icc (0 : ℝ) 1 := projIcc 0 1 zero_le_one t_last
  let S_0 : Set V := connectedComponentIn
    (range ν ∩ (fun x : V => coordinateToEuclidean (Y x.1)) ⁻¹'
      ball (coordinateToEuclidean (Y a₀.1)) (2 * (B_step / 8) + dist (coordinateToEuclidean (Y (ν τ_last).1)) (coordinateToEuclidean (Y a₀.1)))) a₀
  have hτlast_S0 : ν τ_last ∈ S_0 := hν_tight a₀ ⟨0, ν.source⟩ (ν τ_last) (mem_range_self τ_last)
  have ha0_S0 : a₀ ∈ S_0 := mem_connectedComponentIn ⟨⟨0, ν.source⟩, mem_ball_self (by
    have := dist_nonneg (x := coordinateToEuclidean (Y (ν τ_last).1)) (y := coordinateToEuclidean (Y a₀.1))
    linarith only [this, hBstep_pos])⟩
  have hS0_norm315 : ∀ q ∈ S_0, ‖coordinateToEuclidean (Y q.1 - p₀)‖ < 0.315 * r_a := by
    have hlast_p0 : ‖coordinateToEuclidean (Y (ν τ_last).1 - p₀)‖ < 0.24 * r_a := by
      have him := (htube_coords (ν τ_last) (mem_range_self τ_last)).2
      have hre : (Complex.exp (-((θ_n : ℂ) * I)) * spatialGraphProjection 0 1 (Y (ν τ_last).1)).re = s_n := hf_tlast
      have hπ_diff : ‖spatialGraphProjection 0 1 (Y (ν τ_last).1) - (r_a : ℂ) * Complex.exp ((θ_n : ℂ) * I)‖ < 0.235 * r_a := by
        have hrot_eq : ‖spatialGraphProjection 0 1 (Y (ν τ_last).1) - (r_a : ℂ) * Complex.exp ((θ_n : ℂ) * I)‖ =
            ‖Complex.exp (-((θ_n : ℂ) * I)) * spatialGraphProjection 0 1 (Y (ν τ_last).1) - (r_a : ℂ)‖ := by
          have h1 : Complex.exp (-((θ_n : ℂ) * I)) * spatialGraphProjection 0 1 (Y (ν τ_last).1) - (r_a : ℂ) =
              Complex.exp (-((θ_n : ℂ) * I)) * (spatialGraphProjection 0 1 (Y (ν τ_last).1) - (r_a : ℂ) * Complex.exp ((θ_n : ℂ) * I)) := by
            rw [mul_sub, mul_comm (r_a : ℂ), ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
          rw [h1, norm_mul, show -((θ_n : ℂ) * I) = ((-θ_n : ℝ) : ℂ) * I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, one_mul]
        rw [hrot_eq]
        set ζ := Complex.exp (-((θ_n : ℂ) * I)) * spatialGraphProjection 0 1 (Y (ν τ_last).1) - (r_a : ℂ)
        have hsq : ‖ζ‖ ^ 2 = (s_n - r_a) ^ 2 + |(Complex.exp (-((θ_n : ℂ) * I)) * spatialGraphProjection 0 1 (Y (ν τ_last).1)).im| ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply, sq_abs]; simp [ζ, hre]; ring
        have h1 : |(Complex.exp (-((θ_n : ℂ) * I)) * spatialGraphProjection 0 1 (Y (ν τ_last).1)).im| ^ 2 ≤ (B_step / 8) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) him.le 2
        dsimp only [s_n, B_step, r_a] at hsq h1 ⊢
        nlinarith only [hsq, h1, hrk_pos, norm_nonneg ζ]
      have hsq : ‖coordinateToEuclidean (Y (ν τ_last).1 - p₀)‖ ^ 2 =
          ‖spatialGraphProjection 0 1 (Y (ν τ_last).1) - (r_a : ℂ) * Complex.exp ((θ_n : ℂ) * I)‖ ^ 2 + (Y (ν τ_last).1 2) ^ 2 := by
        rw [← hπc r_a, ← map_sub, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        change ‖Y (ν τ_last).1 0 - r_a * Real.cos θ_n‖ ^ 2 + ‖Y (ν τ_last).1 1 - r_a * Real.sin θ_n‖ ^ 2 + ‖Y (ν τ_last).1 2 - 0‖ ^ 2 =
          (Y (ν τ_last).1 0 - r_a * Real.cos θ_n) * (Y (ν τ_last).1 0 - r_a * Real.cos θ_n) +
          (Y (ν τ_last).1 1 - r_a * Real.sin θ_n) * (Y (ν τ_last).1 1 - r_a * Real.sin θ_n) + (Y (ν τ_last).1 2) ^ 2
        simp only [sub_zero, Real.norm_eq_abs, sq_abs]; ring
      have hz := hUloc_slab (ν τ_last).1 (subset_closure (ν τ_last).2)
      have hz_sq : (Y (ν τ_last).1 2) ^ 2 ≤ (s_k / (4 * 10 ^ 9)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hz.trans hh_tiny) 2
      have hπ_sq : ‖spatialGraphProjection 0 1 (Y (ν τ_last).1) - (r_a : ℂ) * Complex.exp ((θ_n : ℂ) * I)‖ ^ 2 ≤ (0.235 * r_a) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hπ_diff.le 2
      dsimp only [r_a] at hsq hπ_sq ⊢
      nlinarith only [hsq, hπ_sq, hz_sq, hr_k_eq, hs_pos, norm_nonneg (coordinateToEuclidean (Y (ν τ_last).1 - p₀))]
    intro q hq
    have hm := connectedComponentIn_subset _ _ hq
    have hqd : dist (coordinateToEuclidean (Y q.1)) (coordinateToEuclidean (Y a₀.1)) <
        2 * (B_step / 8) + dist (coordinateToEuclidean (Y (ν τ_last).1)) (coordinateToEuclidean (Y a₀.1)) := mem_ball.mp hm.2
    have hd_la : dist (coordinateToEuclidean (Y (ν τ_last).1)) (coordinateToEuclidean (Y a₀.1)) < 0.245 * r_a := by
      have htri := dist_triangle (coordinateToEuclidean (Y (ν τ_last).1)) (coordinateToEuclidean p₀) (coordinateToEuclidean (Y a₀.1))
      rw [dist_comm (coordinateToEuclidean p₀) (coordinateToEuclidean (Y a₀.1))] at htri
      rw [dist_eq_norm (coordinateToEuclidean (Y (ν τ_last).1)) (coordinateToEuclidean p₀),
        dist_eq_norm (coordinateToEuclidean (Y a₀.1)) (coordinateToEuclidean p₀), ← map_sub, ← map_sub] at htri
      linarith only [htri, hlast_p0, ha₀_near, hra_pos]
    have htri := dist_triangle (coordinateToEuclidean (Y q.1)) (coordinateToEuclidean (Y a₀.1)) (coordinateToEuclidean p₀)
    rw [dist_eq_norm (coordinateToEuclidean (Y q.1)), ← map_sub,
      dist_eq_norm (coordinateToEuclidean (Y a₀.1)), ← map_sub] at htri
    dsimp only [B_step] at hqd; linarith only [htri, hqd, hd_la, ha₀_near, hra_pos]
  have hS0_sub_O38 : S_0 ⊆ range ν ∩ O_38 := fun q hq =>
    ⟨(connectedComponentIn_subset _ _ hq).1, (hS0_norm315 q hq).trans (by linarith only [hra_pos])⟩
  have hS0_re_le : ∀ q ∈ S_0, (Complex.exp (-((θ_n : ℂ) * I)) * spatialGraphProjection 0 1 (Y q.1)).re ≤ 0.90 * r_hi := fun q hq => by
    have hO : ‖coordinateToEuclidean (Y q.1 - p₀)‖ < 0.38 * r_a := (hS0_sub_O38 hq).2
    have hcs := (abs_le.mp (abs_real_inner_le_norm (coordinateToEuclidean (Y q.1 - p₀)) (coordinateToEuclidean e_n))).2
    have hen1 : ‖coordinateToEuclidean e_n‖ = 1 := by
      rw [EuclideanSpace.norm_eq]; simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      change √((Real.cos θ_n ^ 2 + Real.sin θ_n ^ 2) + 0 ^ 2) = 1
      have : Real.cos θ_n ^ 2 + Real.sin θ_n ^ 2 + 0 ^ 2 = 1 := by linear_combination Real.cos_sq_add_sin_sq θ_n
      rw [this, Real.sqrt_one]
    rw [hen1, mul_one] at hcs
    rw [hrot_re_eq]; dsimp only [r_a] at hO ⊢; linarith only [hcs, hO, hr_2next, hrk_pos]
  have hS0_ne : ∀ q ∈ S_0, Y q.1 2 ≠ st.u (cm1PropIII11SectorLog θ_n (spatialGraphProjection 0 1 (Y q.1))) := by
    intro q hq hEq
    obtain ⟨hw_in, hw_exp, hw_ang⟩ := hlog_in q (hS0_sub_O38 hq).1 (hS0_re_le q hq)
    let w_q := cm1PropIII11SectorLog θ_n (spatialGraphProjection 0 1 (Y q.1))
    have hq_eq : q.1 = st.Ψ w_q := by
      apply embedded.injective
      rw [(st.hΨ_prop w_q hw_in).2.1]
      ext j; fin_cases j
      · have h := congrArg Complex.re hw_exp
        simpa [w_q, spatialGraphProjection, Complex.equivRealProdCLM_symm_apply, logarithmicGraph] using h.symm
      · have h := congrArg Complex.im hw_exp
        simpa [w_q, spatialGraphProjection, Complex.equivRealProdCLM_symm_apply, logarithmicGraph] using h.symm
      · exact hEq
    -- `q ∈ connectedComponentIn O_38 a₀`, while `st.Ψ w_q ∈ connectedComponentIn O_38 a_m'`!
    have hq_conn : q ∈ connectedComponentIn O_38 a₀ :=
      isPreconnected_connectedComponentIn.subset_connectedComponentIn ha0_S0 (fun x hx => (hS0_sub_O38 hx).2) hq
    let w_mn : ℂ := (Real.log r_a : ℂ) + (θ_n : ℂ) * I
    have hwmn_in : w_mn ∈ cm1PropIII11FullSector r_k r_hi θ_k :=
      ⟨by simp [w_mn]; exact Real.log_lt_log hrk_pos (by dsimp only [r_a]; linarith only [hrk_pos]),
       by simp [w_mn]; exact Real.log_lt_log hra_pos (by dsimp only [r_a]; linarith only [hr_2next, hrk_pos]),
       by simp [w_mn, θ_n]; linarith only [Real.pi_pos], by simp [w_mn, θ_n]; linarith only [Real.pi_pos]⟩
    let seg : ℝ → ℂ := fun s => ((1 - s : ℝ) : ℂ) * w_mn + (s : ℂ) * w_q
    have hseg_c : Continuous seg :=
      ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul continuous_const).add
        (Complex.continuous_ofReal.mul continuous_const)
    have hseg_in : ∀ s ∈ Icc (0 : ℝ) 1, seg s ∈ cm1PropIII11FullSector r_k r_hi θ_k := fun s hs => by
      have heq : seg s = (1 - s) • w_mn + s • w_q := by simp [seg, Complex.real_smul]
      rw [heq]; exact cm1_propIII11_fullSector_convex r_k r_hi θ_k hwmn_in hw_in (by linarith only [hs.2]) hs.1 (by ring)
    have hq_norm315 : ‖coordinateToEuclidean (Y q.1 - p₀)‖ < 0.315 * r_a := hS0_norm315 q hq
    have hseg_O38 : ∀ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1),
        (⟨st.Ψ (seg s), (st.hΨ_prop _ (hseg_in s hs)).1⟩ : V) ∈ O_38 := fun s hs => by
      have hgr := (st.hΨ_prop _ (hseg_in s hs)).2.1
      have hπ_lo : 0.96 * r_a ≤ Real.exp w_q.re := by
        rw [← Complex.norm_exp, hw_exp]
        have hre := (htube_coords q (hS0_sub_O38 hq).1).1
        have h1 := Complex.re_le_norm (Complex.exp (-((θ_n : ℂ) * I)) * spatialGraphProjection 0 1 (Y q.1))
        have hn : ‖Complex.exp (-((θ_n : ℂ) * I)) * spatialGraphProjection 0 1 (Y q.1)‖ = ‖spatialGraphProjection 0 1 (Y q.1)‖ := by
          rw [norm_mul, show -((θ_n : ℂ) * I) = ((-θ_n : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
        rw [hn] at h1
        exact hre.trans h1
      have hπ_hi : Real.exp w_q.re ≤ 1.32 * r_a := by
        rw [← Complex.norm_exp, hw_exp]
        have h1 := (cm1_propIII11_proj_dist_le (Y q.1) p₀).trans_lt (by rw [dist_eq_norm, ← map_sub]; exact hq_norm315)
        rw [dist_eq_norm, hπc r_a] at h1
        have htri := norm_sub_norm_le (spatialGraphProjection 0 1 (Y q.1)) ((r_a : ℂ) * Complex.exp ((θ_n : ℂ) * I))
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hra_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one] at htri
        linarith only [h1, htri, hra_pos]
      have hs_re_lo : 0.96 * r_a ≤ Real.exp (seg s).re := by
        have h1 : Real.log (0.96 * r_a) ≤ w_mn.re := by
          simp only [w_mn, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
            Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
          exact Real.log_le_log (by positivity) (by linarith only [hra_pos])
        have h2 : Real.log (0.96 * r_a) ≤ w_q.re := by
          rw [← Real.log_exp w_q.re]; exact Real.log_le_log (by positivity) hπ_lo
        have hre_eq : (seg s).re = (1 - s) * w_mn.re + s * w_q.re := by simp [seg]
        rw [← Real.exp_log (by positivity : (0 : ℝ) < 0.96 * r_a)]
        exact Real.exp_le_exp.mpr (by rw [hre_eq]; nlinarith only [h1, h2, hs.1, hs.2])
      have hs_re_hi : Real.exp (seg s).re ≤ 1.32 * r_a := by
        have h1 : w_mn.re ≤ Real.log (1.32 * r_a) := by
          simp only [w_mn, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
            Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
          exact Real.log_le_log hra_pos (by linarith only [hra_pos])
        have h2 : w_q.re ≤ Real.log (1.32 * r_a) := by
          rw [← Real.log_exp w_q.re]; exact Real.log_le_log (Real.exp_pos _) hπ_hi
        have hre_eq : (seg s).re = (1 - s) * w_mn.re + s * w_q.re := by simp [seg]
        rw [← Real.exp_log (by positivity : (0 : ℝ) < 1.32 * r_a)]
        exact Real.exp_le_exp.mpr (by rw [hre_eq]; nlinarith only [h1, h2, hs.1, hs.2])
      have hs_ang : |(seg s).im - θ_n| ≤ 0.06 := by
        have him : (seg s).im - θ_n = s * (w_q.im - θ_n) := by simp [seg, w_mn]; ring
        rw [him, abs_mul, abs_of_nonneg hs.1]; nlinarith only [hw_ang, hs.1, hs.2]
      have hsq : ‖coordinateToEuclidean (Y (st.Ψ (seg s)) - p₀)‖ ^ 2 < (0.38 * r_a) ^ 2 := by
        rw [hgr, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [coordinateToEuclidean_apply, Pi.sub_apply, logarithmicGraph, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Complex.exp_re, Complex.exp_im,
          p₀, sub_zero, Real.norm_eq_abs, sq_abs]
        have htr : (Real.exp (seg s).re * Real.cos (seg s).im - r_a * Real.cos θ_n) ^ 2 +
            (Real.exp (seg s).re * Real.sin (seg s).im - r_a * Real.sin θ_n) ^ 2 =
            Real.exp (seg s).re ^ 2 + r_a ^ 2 - 2 * Real.exp (seg s).re * r_a * Real.cos ((seg s).im - θ_n) := by
          rw [Real.cos_sub]
          linear_combination Real.exp (seg s).re ^ 2 * Real.cos_sq_add_sin_sq (seg s).im + r_a ^ 2 * Real.cos_sq_add_sin_sq θ_n
        have h1 : (Real.exp (seg s).re * Real.cos (seg s).im - r_a * Real.cos θ_n) ^ 2 +
            (Real.exp (seg s).re * Real.sin (seg s).im - r_a * Real.sin θ_n) ^ 2 + (st.u (seg s)) ^ 2 =
            Real.exp (seg s).re ^ 2 + r_a ^ 2 - 2 * Real.exp (seg s).re * r_a * Real.cos ((seg s).im - θ_n) + (st.u (seg s)) ^ 2 := by
          linarith only [htr]
        have hu_sq : (st.u (seg s)) ^ 2 ≤ (s_k / (4 * 10 ^ 9)) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ((st.hΨ_prop _ (hseg_in s hs)).2.2.2.1.trans hh_tiny) 2
        have hcos_99 : 0.99 ≤ Real.cos ((seg s).im - θ_n) := by
          have hsin_le : |Real.sin ((seg s).im - θ_n)| ≤ 0.06 := (Real.abs_sin_le_abs).trans hs_ang
          have hcos_nn : 0 ≤ Real.cos ((seg s).im - θ_n) :=
            Real.cos_nonneg_of_mem_Icc ⟨by linarith only [(abs_le.mp hs_ang).1, Real.pi_gt_three],
              by linarith only [(abs_le.mp hs_ang).2, Real.pi_gt_three]⟩
          have hsqc : Real.cos ((seg s).im - θ_n) ^ 2 = 1 - Real.sin ((seg s).im - θ_n) ^ 2 := by
            linear_combination Real.cos_sq_add_sin_sq ((seg s).im - θ_n)
          have hsin_sq : Real.sin ((seg s).im - θ_n) ^ 2 ≤ (0.06 : ℝ) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hsin_le 2
          nlinarith only [hsqc, hsin_sq, hcos_nn]
        have hprod : 2 * Real.exp (seg s).re * r_a * 0.99 ≤ 2 * Real.exp (seg s).re * r_a * Real.cos ((seg s).im - θ_n) :=
          mul_le_mul_of_nonneg_left hcos_99 (by positivity)
        have hsq_e : (Real.exp (seg s).re - 0.99 * r_a) ^ 2 ≤ (0.33 * r_a) ^ 2 := by
          nlinarith only [hs_re_lo, hs_re_hi, hra_pos]
        dsimp only [r_a] at h1 hprod hsq_e ⊢
        nlinarith only [h1, hprod, hsq_e, hu_sq, hr_k_eq, hs_pos]
      show ‖coordinateToEuclidean (Y (st.Ψ (seg s)) - p₀)‖ < 0.38 * r_a
      nlinarith only [hsq, norm_nonneg (coordinateToEuclidean (Y (st.Ψ (seg s)) - p₀)), hra_pos]
    let g_V : Icc (0 : ℝ) 1 → V := fun s => ⟨st.Ψ (seg s.1), (st.hΨ_prop _ (hseg_in s.1 s.2)).1⟩
    have hgV_c : Continuous g_V :=
      (st.hΨ_cont.comp_continuous (hseg_c.comp continuous_subtype_val) fun s => hseg_in s.1 s.2).subtype_mk _
    have hq_conn_m : q ∈ connectedComponentIn O_38 a_m' := by
      have hpc : IsPreconnected (g_V '' univ) := isPreconnected_univ.image g_V hgV_c.continuousOn
      exact hpc.subset_connectedComponentIn
        ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩, mem_univ _, Subtype.ext (by simp [g_V, seg, ha_m'_eq, w_mn, r_a, θ_n])⟩
        (by rintro _ ⟨s, _, rfl⟩; exact hseg_O38 s.1 s.2)
        ⟨⟨1, right_mem_Icc.mpr zero_le_one⟩, mem_univ _, Subtype.ext (by simp [g_V, seg, hq_eq])⟩
    exact hsep_O38 ((connectedComponentIn_eq hq_conn).trans (connectedComponentIn_eq hq_conn_m).symm)
  have htlast_sign : σ * Y (ν τ_last).1 2 < σ * st.u (cm1PropIII11SectorLog θ_n (spatialGraphProjection 0 1 (Y (ν τ_last).1))) := by
    let g : V → ℝ := fun q => σ * (st.u (cm1PropIII11SectorLog θ_n (spatialGraphProjection 0 1 (Y q.1))) - Y q.1 2)
    have hg_c : ContinuousOn g S_0 := continuousOn_const.mul
      ((hlog_cont_sub S_0 (fun q hq => (hS0_sub_O38 hq).1) hS0_re_le).sub
        ((continuous_apply 2).comp (contY.comp continuous_subtype_val)).continuousOn)
    by_contra hle; push Not at hle
    obtain ⟨m, hmS, hm0⟩ := (isPreconnected_connectedComponentIn.image g hg_c).Icc_subset
      (mem_image_of_mem g hτlast_S0) (mem_image_of_mem g ha0_S0)
      (show (0 : ℝ) ∈ Icc (g (ν τ_last)) (g a₀) from
        ⟨by dsimp only [g]; linarith only [hle], by dsimp only [g]; linarith only [hstart]⟩)
    have hσ_ne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
    exact hS0_ne m hmS (by linarith only [(mul_eq_zero.mp hm0).resolve_left hσ_ne])
  -- Phase 2 (inside `H_e`): pick `t_test := sInf {t ∈ [t_last, 1] | r_test ≤ f t}` and run 1D IVT on `[t_last, t_test]`!
  let S_ge : Set ℝ := {t ∈ Icc t_last 1 | r_test ≤ f t}
  have hSge_ne : S_ge.Nonempty := ⟨1, ⟨right_mem_Icc.mpr htlast_lt1.le, hf1.le⟩⟩
  have hSge_bdd : BddBelow S_ge := ⟨t_last, fun _ h => h.1.1⟩
  let t_test : ℝ := sInf S_ge
  have httest_mem : t_test ∈ S_ge := (isClosed_Icc.inter (isClosed_le continuous_const hf_cont)).csInf_mem hSge_ne hSge_bdd
  have httest_gt : t_last < t_test := lt_of_le_of_ne httest_mem.1.1 fun h => by
    have := httest_mem.2; rw [← h, hf_tlast] at this; dsimp only [r_test, r_n, s_n] at this; linarith only [this, hrk_pos]
  have hf_le_rtest : ∀ t ∈ Icc t_last t_test, f t ≤ r_test := fun t ht => by
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · by_contra hgt; push Not at hgt
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hf_cont.continuousAt (f t_test - r_test) (by linarith only [hgt])
      let t' := max t_last (t_test - δ / 2)
      have ht'_lt : t' < t_test := max_lt httest_gt (by linarith only [hδ])
      have ht'_ge : t_last ≤ t' := le_max_left _ _
      have ht'_d : dist t' t_test < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht'_lt)]; linarith only [le_max_right t_last (t_test - δ / 2), hδ]
      have hft' : r_test < f t' := by
        have := hball ht'_d; rw [Real.dist_eq] at this; linarith only [(abs_lt.mp this).1]
      exact not_lt_of_ge (csInf_le hSge_bdd ⟨⟨ht'_ge, ht'_lt.le.trans httest_mem.1.2⟩, hft'.le⟩) ht'_lt
    · by_contra hgt; push Not at hgt
      exact not_lt_of_ge (csInf_le hSge_bdd ⟨⟨ht.1, hlt.le.trans httest_mem.1.2⟩, hgt.le⟩) hlt
  have hf_ttest : f t_test = r_test := le_antisymm (hf_le_rtest t_test (right_mem_Icc.mpr httest_gt.le)) httest_mem.2
  -- Show `m_j ∈ connectedComponentIn H_e z_mid'` along `ν_tail`!
  have hmj_He : m_j ∈ connectedComponentIn H_e z_mid' := by
    have hpc : IsPreconnected (range ν_tail) := by rw [← image_univ]; exact isPreconnected_univ.image ν_tail ν_tail.continuous.continuousOn
    refine hpc.subset_connectedComponentIn ν_tail.target_mem_range ?_ ν_tail.source_mem_range
    rintro _ ⟨t, rfl⟩
    obtain ⟨u, ⟨s, s', _hs, hs', hss', rfl⟩, hlt⟩ := hνt_tube t
    have hrot : ‖Complex.exp (-((θ_n : ℂ) * I)) * spatialGraphProjection 0 1 (Y (ν_tail t).1) -
        ((s * (0.98 * r_hi) + s' * (1.09 * r_hi) : ℝ) : ℂ)‖ < B_step / 32 := by
      have hu_rot : Complex.exp (-((θ_n : ℂ) * I)) * spatialGraphProjection 0 1
          (s • ![0.98 * r_hi * Real.cos θ_n, 0.98 * r_hi * Real.sin θ_n, 0] + s' • p₁) =
          ((s * (0.98 * r_hi) + s' * (1.09 * r_hi) : ℝ) : ℂ) := by
        rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul, mul_add,
          mul_left_comm, hrot_c (0.98 * r_hi), mul_left_comm, hrot_c (1.09 * r_hi)]; push_cast; ring
      rw [← hu_rot, ← mul_sub, norm_mul, show -((θ_n : ℂ) * I) = ((-θ_n : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul, ← dist_eq_norm]
      exact (cm1_propIII11_proj_dist_le _ _).trans_lt (by rw [dist_eq_norm, ← map_sub]; exact hlt)
    have hre := (Complex.abs_re_le_norm _).trans_lt hrot
    simp only [Complex.sub_re, Complex.ofReal_re] at hre
    have hcomb : 0.98 * r_hi ≤ s * (0.98 * r_hi) + s' * (1.09 * r_hi) := by
      have h1 := mul_le_mul_of_nonneg_left (show 0.98 * r_hi ≤ 1.09 * r_hi by linarith only [hrhi_pos]) hs'
      have h2 : s * (0.98 * r_hi) + s' * (0.98 * r_hi) = 0.98 * r_hi := by rw [← add_mul, hss', one_mul]
      linarith only [h1, h2]
    show 3 * B_step / 5 < ⟪coordinateToEuclidean (Y (ν_tail t).1 - p₀), coordinateToEuclidean e_n⟫
    have hreq := hrot_re_eq (ν_tail t).1
    dsimp only [B_step, r_a] at hre hreq ⊢; linarith only [(abs_lt.mp hre).1, hcomb, hreq, hr_2next, hrk_pos]
  -- On `Ioc t_last t_test`: `ν t ≠ st.Ψ w_t` because `ν t ∈ cc(H_e, z₁)` while `st.Ψ w_t ∈ cc(H_e, z_mid')`!
  have hIoc_ne : ∀ t ∈ Ioc t_last t_test,
      let q := ν (projIcc 0 1 zero_le_one t)
      Y q.1 2 ≠ st.u (cm1PropIII11SectorLog θ_n (spatialGraphProjection 0 1 (Y q.1))) := by
    intro t ht q hEq
    have hre_hi : (Complex.exp (-((θ_n : ℂ) * I)) * spatialGraphProjection 0 1 (Y q.1)).re ≤ 0.90 * r_hi := by
      have h1 := hf_le_rtest t ⟨ht.1.le, ht.2⟩
      dsimp only [r_test, r_n] at h1; linarith only [h1, hr_2next, hrk_pos]
    obtain ⟨hw_in, hw_exp, hw_ang⟩ := hlog_in q (mem_range_self _) hre_hi
    let w_q := cm1PropIII11SectorLog θ_n (spatialGraphProjection 0 1 (Y q.1))
    have hq_eq : q.1 = st.Ψ w_q := by
      apply embedded.injective
      rw [(st.hΨ_prop w_q hw_in).2.1]
      ext j; fin_cases j
      · have h := congrArg Complex.re hw_exp
        simpa [w_q, spatialGraphProjection, Complex.equivRealProdCLM_symm_apply, logarithmicGraph] using h.symm
      · have h := congrArg Complex.im hw_exp
        simpa [w_q, spatialGraphProjection, Complex.equivRealProdCLM_symm_apply, logarithmicGraph] using h.symm
      · exact hEq
    -- `q ∈ connectedComponentIn H_e z₁` via `ν '' Ioc t_last 1 ⊆ H_e`!
    have hq_He : q ∈ connectedComponentIn H_e z₁ := by
      have hpc : IsPreconnected ((fun s : ℝ => ν (projIcc 0 1 zero_le_one s)) '' Ioc t_last 1) :=
        isPreconnected_Ioc.image _ (ν.continuous.comp continuous_projIcc).continuousOn
      refine hpc.subset_connectedComponentIn ⟨1, right_mem_Ioc.mpr htlast_lt1, by
          show ν (projIcc 0 1 zero_le_one 1) = z₁; rw [projIcc_right]; exact ν.target⟩
        ?_ ⟨t, ⟨ht.1, ht.2.trans httest_mem.1.2⟩, rfl⟩
      rintro _ ⟨s, hs, rfl⟩
      have hfs := hf_gt_sn s hs
      show 3 * B_step / 5 < ⟪coordinateToEuclidean (Y (ν (projIcc 0 1 zero_le_one s)).1 - p₀), coordinateToEuclidean e_n⟫
      have hreq := hrot_re_eq (ν (projIcc 0 1 zero_le_one s)).1
      dsimp only [f] at hfs; dsimp only [B_step, s_n, r_a] at hfs hreq ⊢; linarith only [hfs, hreq, hrk_pos]
    -- `q = st.Ψ w_q ∈ connectedComponentIn H_e m_j = connectedComponentIn H_e z_mid'` along `[w_q, w_mj]`!
    let w_mj : ℂ := (Real.log (0.98 * r_hi) : ℂ) + (θ_n : ℂ) * I
    have hwmj_in : w_mj ∈ cm1PropIII11FullSector r_k r_hi θ_k :=
      ⟨by simp [w_mj]; exact Real.log_lt_log hrk_pos (by linarith only [hr_2next, hrk_pos]),
       by simp [w_mj]; exact Real.log_lt_log (by positivity) (by linarith only [hrhi_pos]),
       by simp [w_mj, θ_n]; linarith only [Real.pi_pos], by simp [w_mj, θ_n]; linarith only [Real.pi_pos]⟩
    let seg : ℝ → ℂ := fun s => ((1 - s : ℝ) : ℂ) * w_q + (s : ℂ) * w_mj
    have hseg_c : Continuous seg :=
      ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul continuous_const).add
        (Complex.continuous_ofReal.mul continuous_const)
    have hseg_in : ∀ s ∈ Icc (0 : ℝ) 1, seg s ∈ cm1PropIII11FullSector r_k r_hi θ_k := fun s hs => by
      have heq : seg s = (1 - s) • w_q + s • w_mj := by simp [seg, Complex.real_smul]
      rw [heq]; exact cm1_propIII11_fullSector_convex r_k r_hi θ_k hw_in hwmj_in (by linarith only [hs.2]) hs.1 (by ring)
    have hseg_He : ∀ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1),
        (⟨st.Ψ (seg s), (st.hΨ_prop _ (hseg_in s hs)).1⟩ : V) ∈ H_e := fun s hs => by
      have hre_q : s_n < Real.exp w_q.re := by
        rw [← Complex.norm_exp, hw_exp]
        have h1 := Complex.re_le_norm (Complex.exp (-((θ_n : ℂ) * I)) * spatialGraphProjection 0 1 (Y q.1))
        have hn : ‖Complex.exp (-((θ_n : ℂ) * I)) * spatialGraphProjection 0 1 (Y q.1)‖ = ‖spatialGraphProjection 0 1 (Y q.1)‖ := by
          rw [norm_mul, show -((θ_n : ℂ) * I) = ((-θ_n : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
        rw [hn] at h1
        exact (hf_gt_sn t ⟨ht.1, ht.2.trans httest_mem.1.2⟩).trans_le h1
      have hs_re : s_n ≤ Real.exp (seg s).re := by
        have hsn_pos : 0 < s_n := by dsimp only [s_n]; positivity
        have h1 : Real.log s_n ≤ w_q.re := by rw [← Real.log_exp w_q.re]; exact Real.log_le_log hsn_pos hre_q.le
        have h2 : Real.log s_n ≤ w_mj.re := by
          simp only [w_mj, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
            Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
          exact Real.log_le_log hsn_pos (by dsimp only [s_n]; linarith only [hr_2next, hrk_pos])
        have hre_eq : (seg s).re = (1 - s) * w_q.re + s * w_mj.re := by simp [seg]
        rw [← Real.exp_log hsn_pos]
        exact Real.exp_le_exp.mpr (by rw [hre_eq]; nlinarith only [h1, h2, hs.1, hs.2])
      have hs_ang : |(seg s).im - θ_n| ≤ 0.06 := by
        have him : (seg s).im - θ_n = (1 - s) * (w_q.im - θ_n) := by simp [seg, w_mj]; ring
        rw [him, abs_mul, abs_of_nonneg (by linarith only [hs.2])]; nlinarith only [hw_ang, hs.1, hs.2]
      have hcos_99 : 0.99 ≤ Real.cos ((seg s).im - θ_n) := by
        have hsin_le : |Real.sin ((seg s).im - θ_n)| ≤ 0.06 := (Real.abs_sin_le_abs).trans hs_ang
        have hcos_nn : 0 ≤ Real.cos ((seg s).im - θ_n) :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith only [(abs_le.mp hs_ang).1, Real.pi_gt_three],
            by linarith only [(abs_le.mp hs_ang).2, Real.pi_gt_three]⟩
        have hsqc : Real.cos ((seg s).im - θ_n) ^ 2 = 1 - Real.sin ((seg s).im - θ_n) ^ 2 := by
          linear_combination Real.cos_sq_add_sin_sq ((seg s).im - θ_n)
        have hsin_sq : Real.sin ((seg s).im - θ_n) ^ 2 ≤ (0.06 : ℝ) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hsin_le 2
        nlinarith only [hsqc, hsin_sq, hcos_nn]
      have hgr := (st.hΨ_prop _ (hseg_in s hs)).2.1
      have hrot_s : (Complex.exp (-((θ_n : ℂ) * I)) * spatialGraphProjection 0 1 (Y (st.Ψ (seg s)))).re =
          Real.exp (seg s).re * Real.cos ((seg s).im - θ_n) := by
        rw [hgr, show -((θ_n : ℂ) * I) = ((-θ_n : ℝ) : ℂ) * I by push_cast; ring, Complex.mul_re,
          Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]
        simp only [spatialGraphProjection, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          ContinuousLinearMap.prod_apply, ContinuousLinearMap.proj_apply, Complex.equivRealProdCLM_symm_apply,
          logarithmicGraph, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.exp_re, Complex.exp_im,
          Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add, sub_zero]
        rw [Real.cos_sub]; ring
      show 3 * B_step / 5 < ⟪coordinateToEuclidean (Y (st.Ψ (seg s)) - p₀), coordinateToEuclidean e_n⟫
      have hreq := hrot_re_eq (st.Ψ (seg s))
      rw [hrot_s] at hreq
      have hprod : s_n * 0.99 ≤ Real.exp (seg s).re * Real.cos ((seg s).im - θ_n) :=
        mul_le_mul hs_re hcos_99 (by norm_num) (Real.exp_pos _).le
      dsimp only [B_step, s_n, r_a] at hprod hreq ⊢; linarith only [hprod, hreq, hrk_pos]
    let g_V : Icc (0 : ℝ) 1 → V := fun s => ⟨st.Ψ (seg s.1), (st.hΨ_prop _ (hseg_in s.1 s.2)).1⟩
    have hgV_c : Continuous g_V :=
      (st.hΨ_cont.comp_continuous (hseg_c.comp continuous_subtype_val) fun s => hseg_in s.1 s.2).subtype_mk _
    have hq_mj : q ∈ connectedComponentIn H_e m_j := by
      have hpc : IsPreconnected (g_V '' univ) := isPreconnected_univ.image g_V hgV_c.continuousOn
      exact hpc.subset_connectedComponentIn
        ⟨⟨1, right_mem_Icc.mpr zero_le_one⟩, mem_univ _, Subtype.ext (by simp [g_V, seg, hm_j_eq, w_mj, θ_n])⟩
        (by rintro _ ⟨s, _, rfl⟩; exact hseg_He s.1 s.2)
        ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩, mem_univ _, Subtype.ext (by simp [g_V, seg, hq_eq])⟩
    have hq_zmid : q ∈ connectedComponentIn H_e z_mid' := by rwa [← connectedComponentIn_eq hmj_He] at hq_mj
    exact hsep_He ((connectedComponentIn_eq hq_He).trans (connectedComponentIn_eq hq_zmid).symm)
  -- Run 1D IVT on `Icc t_last t_test`!
  let τ_test : Icc (0 : ℝ) 1 := projIcc 0 1 zero_le_one t_test
  have httest_sign : σ * Y (ν τ_test).1 2 < σ * st.u (cm1PropIII11SectorLog θ_n (spatialGraphProjection 0 1 (Y (ν τ_test).1))) := by
    let path_v : ℝ → V := fun s => ν (projIcc 0 1 zero_le_one s)
    let g : ℝ → ℝ := fun s => σ * (st.u (cm1PropIII11SectorLog θ_n (spatialGraphProjection 0 1 (Y (path_v s).1))) - Y (path_v s).1 2)
    have hS_sub : path_v '' Icc t_last t_test ⊆ range ν := by rintro _ ⟨s, _, rfl⟩; exact mem_range_self _
    have hS_re : ∀ q ∈ path_v '' Icc t_last t_test,
        (Complex.exp (-((θ_n : ℂ) * I)) * spatialGraphProjection 0 1 (Y q.1)).re ≤ 0.90 * r_hi := by
      rintro _ ⟨s, hs, rfl⟩
      have h1 := hf_le_rtest s hs; dsimp only [r_test, r_n] at h1; linarith only [h1, hr_2next, hrk_pos]
    have hg_c : ContinuousOn g (Icc t_last t_test) := continuousOn_const.mul
      (((hlog_cont_sub (path_v '' Icc t_last t_test) hS_sub hS_re).comp
        (ν.continuous.comp continuous_projIcc).continuousOn (mapsTo_image path_v _)).sub
        ((continuous_apply 2).comp (contY.comp (continuous_subtype_val.comp (ν.continuous.comp continuous_projIcc)))).continuousOn)
    by_contra hle; push Not at hle
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' httest_gt.le hg_c
      (show (0 : ℝ) ∈ Icc (g t_test) (g t_last) from
        ⟨by dsimp only [g, path_v]; linarith only [hle], by dsimp only [g, path_v]; linarith only [htlast_sign]⟩)
    have hσ_ne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
    have hEq : Y (path_v s).1 2 = st.u (cm1PropIII11SectorLog θ_n (spatialGraphProjection 0 1 (Y (path_v s).1))) := by
      linarith only [(mul_eq_zero.mp hs0).resolve_left hσ_ne]
    rcases eq_or_lt_of_le hs.1 with rfl | hgt
    · dsimp only [path_v] at hEq; rw [hEq] at htlast_sign; exact lt_irrefl _ htlast_sign
    · exact hIoc_ne s ⟨hgt, hs.2⟩ hEq
  -- Package `a_t := (ν τ_test).1`!
  refine ⟨(ν τ_test).1, ⟨ν τ_test, mem_range_self τ_test, rfl⟩, ?_, ?_, httest_sign⟩
  · have hpc : IsPreconnected ((fun s : ℝ => (ν (projIcc 0 1 zero_le_one s)).1) '' Ioc t_last 1) :=
      isPreconnected_Ioc.image _ (continuous_subtype_val.comp (ν.continuous.comp continuous_projIcc)).continuousOn
    exact hpc.subset_connectedComponentIn ⟨1, right_mem_Ioc.mpr htlast_lt1, by
        show (ν (projIcc 0 1 zero_le_one 1)).1 = z₁.1; rw [projIcc_right]; exact congrArg Subtype.val ν.target⟩
      (by rintro _ ⟨s, hs, rfl⟩; exact ⟨(ν _).2, hf_gt_sn s hs⟩)
      ⟨t_test, ⟨httest_gt, httest_mem.1.2⟩, rfl⟩
  · have him := (htube_coords (ν τ_test) (mem_range_self τ_test)).2
    have hnorm_eq : ‖spatialGraphProjection 0 1 (Y (ν τ_test).1) - (r_test : ℂ) * Complex.exp ((θ_n : ℂ) * I)‖ =
        |(Complex.exp (-((θ_n : ℂ) * I)) * spatialGraphProjection 0 1 (Y (ν τ_test).1)).im| := by
      have h1 : ‖spatialGraphProjection 0 1 (Y (ν τ_test).1) - (r_test : ℂ) * Complex.exp ((θ_n : ℂ) * I)‖ =
          ‖Complex.exp (-((θ_n : ℂ) * I)) * spatialGraphProjection 0 1 (Y (ν τ_test).1) - (r_test : ℂ)‖ := by
        have hEq : Complex.exp (-((θ_n : ℂ) * I)) * spatialGraphProjection 0 1 (Y (ν τ_test).1) - (r_test : ℂ) =
            Complex.exp (-((θ_n : ℂ) * I)) * (spatialGraphProjection 0 1 (Y (ν τ_test).1) - (r_test : ℂ) * Complex.exp ((θ_n : ℂ) * I)) := by
          rw [mul_sub, mul_comm (r_test : ℂ), ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
        rw [hEq, norm_mul, show -((θ_n : ℂ) * I) = ((-θ_n : ℝ) : ℂ) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul]
      rw [h1]
      set ζ := Complex.exp (-((θ_n : ℂ) * I)) * spatialGraphProjection 0 1 (Y (ν τ_test).1) - (r_test : ℂ)
      have hζre : ζ.re = 0 := by simp [ζ]; exact sub_eq_zero.mpr hf_ttest
      have hζim : ζ.im = (Complex.exp (-((θ_n : ℂ) * I)) * spatialGraphProjection 0 1 (Y (ν τ_test).1)).im := by simp [ζ]
      rw [← Real.sqrt_sq (norm_nonneg ζ), Complex.sq_norm, Complex.normSq_apply, hζre, hζim]
      simp [Real.sqrt_mul_self_eq_abs]
    rw [hnorm_eq]; dsimp only [B_step, s_n, r_a] at him ⊢; linarith only [him, hrk_pos]


end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_propIII11_sector_lifts_agree
#print axioms TwoAxisHelicoid.cm1_propIII11_step_propagate_sign_to_test
