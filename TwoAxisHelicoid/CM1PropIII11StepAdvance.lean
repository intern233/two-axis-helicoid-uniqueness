import TwoAxisHelicoid.CM1PropIII11StepMid

/-!
# CM I Proposition III.1.1 — Stage 4B-2b: Single Sector Advance (`CM1PropIII11StepAdvance`)
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Function Topology Metric InnerProductSpace Manifold
open scoped Topology ContDiff Manifold RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

private lemma cm1_stepadv_tube_near
    {M : Type*} {Y : M → Fin 3 → ℝ} {r_k r_hi θ_n : ℝ}
    (hrk_pos : 0 < r_k) (hr_2next : 2 * (1200 * r_k) < r_hi)
    {q : M}
    (hxt : ∃ u ∈ segment ℝ ![5 * r_k * Real.cos θ_n, 5 * r_k * Real.sin θ_n, 0]
        ![1.09 * r_hi * Real.cos θ_n, 1.09 * r_hi * Real.sin θ_n, 0],
      ‖coordinateToEuclidean (Y q - u)‖ < 0.25 * (5 * r_k) / 8) :
    ∃ ρ ∈ Icc (0 : ℝ) (1.09 * r_hi),
      ‖spatialGraphProjection 0 1 (Y q) - (ρ : ℂ) * Complex.exp ((θ_n : ℂ) * I)‖ ≤ 1.5 * (6 * r_k) := by
  let r_a : ℝ := 5 * r_k
  let p₀ : Fin 3 → ℝ := ![r_a * Real.cos θ_n, r_a * Real.sin θ_n, 0]
  let p₁ : Fin 3 → ℝ := ![1.09 * r_hi * Real.cos θ_n, 1.09 * r_hi * Real.sin θ_n, 0]
  obtain ⟨u, ⟨s, s', hs, hs', hss', rfl⟩, hlt⟩ := hxt
  have hra_pos : 0 < r_a := by dsimp only [r_a]; positivity
  have hrhi_pos : 0 < r_hi := by linarith only [hr_2next, hrk_pos]
  refine ⟨s * r_a + s' * (1.09 * r_hi), ⟨add_nonneg (mul_nonneg hs hra_pos.le) (mul_nonneg hs' (by linarith only [hrhi_pos])), ?_⟩, ?_⟩
  · have h1 : r_a ≤ 1.09 * r_hi := by dsimp only [r_a]; linarith only [hr_2next, hrk_pos]
    have h2 := mul_le_mul_of_nonneg_left h1 hs
    have h3 : s * (1.09 * r_hi) + s' * (1.09 * r_hi) = 1.09 * r_hi := by rw [← add_mul, hss', one_mul]
    linarith only [h2, h3]
  · have hπu : spatialGraphProjection 0 1 (s • p₀ + s' • p₁) = ((s * r_a + s' * (1.09 * r_hi) : ℝ) : ℂ) * Complex.exp ((θ_n : ℂ) * I) := by
      apply Complex.ext
      · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
        change s * (r_a * Real.cos θ_n) + s' * (1.09 * r_hi * Real.cos θ_n) = (s * r_a + s' * (1.09 * r_hi)) * Real.cos θ_n
        ring
      · rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im, zero_mul, add_zero]
        change s * (r_a * Real.sin θ_n) + s' * (1.09 * r_hi * Real.sin θ_n) = (s * r_a + s' * (1.09 * r_hi)) * Real.sin θ_n
        ring
    have hdist : dist (spatialGraphProjection 0 1 (Y q)) (spatialGraphProjection 0 1 (s • p₀ + s' • p₁)) < 0.25 * (5 * r_k) / 8 :=
      (cm1_propIII11_proj_dist_le (Y q) (s • p₀ + s' • p₁)).trans_lt (by rw [dist_eq_norm, ← map_sub]; exact hlt)
    rw [← hπu, ← dist_eq_norm]
    exact hdist.le.trans (by linarith only [hrk_pos])

private lemma cm1_stepadv_hslice
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} {U_loc : Set M} {r_k r_hi θ_n : ℝ}
    (hrk_pos : 0 < r_k) (hr_2next : 2 * (1200 * r_k) < r_hi)
    {p_arr : Fin 3 → M} {Γ_arr : Fin 3 → Set M} {i_bot i_mid i_top : Fin 3}
    {Ψ' : ℂ → M} {u' : ℂ → ℝ}
    (hΓ_span : ∀ i : Fin 3, ∀ ρ ∈ Icc (0.25 * (1200 * r_k)) (1.08 * r_hi),
      ∃ a ∈ Γ_arr i,
        a ∈ connectedComponentIn {q ∈ U_loc | 6 * r_k < (Complex.exp (-((θ_n : ℂ) * I)) * spatialGraphProjection 0 1 (Y q)).re} (p_arr i) ∧
        ‖spatialGraphProjection 0 1 (Y a) - (ρ : ℂ) * Complex.exp ((θ_n : ℂ) * I)‖ ≤ 1.5 * (6 * r_k))
    (hΨ'_mid : ∀ r ∈ Icc (1200 * r_k) r_hi, ∀ a ∈ Γ_arr i_mid,
      a ∈ connectedComponentIn {q ∈ U_loc | 6 * r_k < (Complex.exp (-((θ_n : ℂ) * I)) * spatialGraphProjection 0 1 (Y q)).re} (p_arr i_mid) →
      ‖spatialGraphProjection 0 1 (Y a) - (r : ℂ) * Complex.exp ((θ_n : ℂ) * I)‖ ≤ 1.5 * (6 * r_k) →
      cm1PropIII11SectorLog θ_n (spatialGraphProjection 0 1 (Y a)) ∈ cm1PropIII11FullSector (1200 * r_k) r_hi θ_n →
      Ψ' (cm1PropIII11SectorLog θ_n (spatialGraphProjection 0 1 (Y a))) = a)
    (hslice' : ∀ r ∈ Icc (1.02 * (1200 * r_k)) (0.98 * r_hi),
      ∃ v_lo v_hi : ℂ → ℝ,
        ContDiffOn ℝ ∞ v_lo (ball ((r : ℂ) * Complex.exp ((θ_n : ℂ) * I)) (0.85 * (0.95 * r))) ∧
        ContDiffOn ℝ ∞ v_hi (ball ((r : ℂ) * Complex.exp ((θ_n : ℂ) * I)) (0.85 * (0.95 * r))) ∧
        (∀ q ∈ U_loc, spatialGraphProjection 0 1 (Y q) ∈ ball ((r : ℂ) * Complex.exp ((θ_n : ℂ) * I)) (0.85 * (0.95 * r)) →
          Y q 2 ≠ v_lo (spatialGraphProjection 0 1 (Y q)) ∧ Y q 2 ≠ v_hi (spatialGraphProjection 0 1 (Y q))) ∧
        (∀ a ∈ Γ_arr i_bot,
          a ∈ connectedComponentIn {q ∈ U_loc | 6 * r_k < (Complex.exp (-((θ_n : ℂ) * I)) * spatialGraphProjection 0 1 (Y q)).re} (p_arr i_bot) →
          ‖spatialGraphProjection 0 1 (Y a) - (r : ℂ) * Complex.exp ((θ_n : ℂ) * I)‖ ≤ 1.5 * (6 * r_k) →
          Y a 2 < v_lo (spatialGraphProjection 0 1 (Y a))) ∧
        (v_lo ((r : ℂ) * Complex.exp ((θ_n : ℂ) * I)) < u' ((Real.log r : ℂ) + (θ_n : ℂ) * I) ∧
          u' ((Real.log r : ℂ) + (θ_n : ℂ) * I) < v_hi ((r : ℂ) * Complex.exp ((θ_n : ℂ) * I))) ∧
        (∀ a ∈ Γ_arr i_top,
          a ∈ connectedComponentIn {q ∈ U_loc | 6 * r_k < (Complex.exp (-((θ_n : ℂ) * I)) * spatialGraphProjection 0 1 (Y q)).re} (p_arr i_top) →
          ‖spatialGraphProjection 0 1 (Y a) - (r : ℂ) * Complex.exp ((θ_n : ℂ) * I)‖ ≤ 1.5 * (6 * r_k) →
          v_hi (spatialGraphProjection 0 1 (Y a)) < Y a 2)) :
    ∀ r ∈ Icc (1.02 * (1200 * r_k)) (0.98 * r_hi),
      (∃ a_m ∈ Γ_arr i_mid, ‖spatialGraphProjection 0 1 (Y a_m) - (r : ℂ) * Complex.exp ((θ_n : ℂ) * I)‖ ≤ 1.5 * (6 * r_k) ∧
        Ψ' (cm1PropIII11SectorLog θ_n (spatialGraphProjection 0 1 (Y a_m))) = a_m) ∧
      ∃ (a_b a_t : M) (v_lo v_hi : ℂ → ℝ),
        a_b ∈ Γ_arr i_bot ∧ a_t ∈ Γ_arr i_top ∧
        ‖spatialGraphProjection 0 1 (Y a_b) - (r : ℂ) * Complex.exp ((θ_n : ℂ) * I)‖ ≤ 1.5 * (6 * r_k) ∧
        ‖spatialGraphProjection 0 1 (Y a_t) - (r : ℂ) * Complex.exp ((θ_n : ℂ) * I)‖ ≤ 1.5 * (6 * r_k) ∧
        ContDiffOn ℝ ∞ v_lo (ball ((r : ℂ) * Complex.exp ((θ_n : ℂ) * I)) (0.85 * (0.95 * r))) ∧
        ContDiffOn ℝ ∞ v_hi (ball ((r : ℂ) * Complex.exp ((θ_n : ℂ) * I)) (0.85 * (0.95 * r))) ∧
        (∀ q ∈ U_loc, spatialGraphProjection 0 1 (Y q) ∈ ball ((r : ℂ) * Complex.exp ((θ_n : ℂ) * I)) (0.85 * (0.95 * r)) →
          Y q 2 ≠ v_lo (spatialGraphProjection 0 1 (Y q)) ∧ Y q 2 ≠ v_hi (spatialGraphProjection 0 1 (Y q))) ∧
        Y a_b 2 < v_lo (spatialGraphProjection 0 1 (Y a_b)) ∧
        v_lo ((r : ℂ) * Complex.exp ((θ_n : ℂ) * I)) < u' ((Real.log r : ℂ) + (θ_n : ℂ) * I) ∧
        u' ((Real.log r : ℂ) + (θ_n : ℂ) * I) < v_hi ((r : ℂ) * Complex.exp ((θ_n : ℂ) * I)) ∧
        v_hi (spatialGraphProjection 0 1 (Y a_t)) < Y a_t 2 := by
  intro r hr
  let s_n : ℝ := 6 * r_k
  let r_n : ℝ := 1200 * r_k
  have hrn_pos : 0 < r_n := by dsimp only [r_n]; positivity
  have hrhi_pos : 0 < r_hi := by linarith only [hr_2next, hrk_pos]
  have hr_span : r ∈ Icc (0.25 * r_n) (1.08 * r_hi) :=
    ⟨by dsimp only [r_n]; linarith only [hr.1, hrk_pos], by linarith only [hr.2, hrhi_pos]⟩
  obtain ⟨am, hamΓ, hamH, ham_near⟩ := hΓ_span i_mid r hr_span
  obtain ⟨ab, habΓ, habH, hab_near⟩ := hΓ_span i_bot r hr_span
  obtain ⟨at_, hatΓ, hatH, hat_near⟩ := hΓ_span i_top r hr_span
  obtain ⟨vlo, vhi, hvlo_s, hvhi_s, hv_m, hbot, hmid, htop⟩ := hslice' r hr
  have ham_log_in : cm1PropIII11SectorLog θ_n (spatialGraphProjection 0 1 (Y am)) ∈ cm1PropIII11FullSector r_n r_hi θ_n := by
    have hr_pos : 0 < r := by linarith only [hr.1, hrk_pos]
    have hsp := cm1_propIII11_sector_log_spec (θ_c := θ_n) (ρ := r) (δ := 1.5 * s_n) hr_pos (by dsimp only [s_n]; positivity)
      (by dsimp only [s_n]; linarith only [hr.1, hrk_pos]) ham_near
    have hre_eq : (cm1PropIII11SectorLog θ_n (spatialGraphProjection 0 1 (Y am))).re =
        Real.log ‖spatialGraphProjection 0 1 (Y am)‖ := by simp [cm1PropIII11SectorLog]
    have hnorm_rc : ‖(r : ℂ) * Complex.exp ((θ_n : ℂ) * I)‖ = r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hlo : r - 1.5 * s_n ≤ ‖spatialGraphProjection 0 1 (Y am)‖ := by
      have := norm_sub_norm_le ((r : ℂ) * Complex.exp ((θ_n : ℂ) * I)) (spatialGraphProjection 0 1 (Y am))
      rw [norm_sub_rev, hnorm_rc] at this
      linarith only [this, ham_near]
    have hhi : ‖spatialGraphProjection 0 1 (Y am)‖ ≤ r + 1.5 * s_n := by
      have := norm_sub_norm_le (spatialGraphProjection 0 1 (Y am)) ((r : ℂ) * Complex.exp ((θ_n : ℂ) * I))
      rw [hnorm_rc] at this
      linarith only [this, ham_near]
    have him := hsp.2.2.2.2.2; have harg := abs_lt.mp hsp.2.2.2.1
    exact ⟨by rw [hre_eq]; exact Real.log_lt_log hrn_pos (by dsimp only [s_n] at hlo; dsimp only [r_n]; linarith only [hlo, hr.1, hrk_pos]),
      by rw [hre_eq]; exact Real.log_lt_log (by linarith only [hsp.1, hr_pos]) (by dsimp only [s_n] at hhi; linarith only [hhi, hr.2, hr_2next, hrk_pos]),
      by linarith only [him, harg.1, Real.pi_pos], by linarith only [him, harg.2, Real.pi_pos]⟩
  exact ⟨⟨am, hamΓ, ham_near, hΨ'_mid r ⟨by linarith only [hr.1, hrn_pos], by linarith only [hr.2, hrhi_pos]⟩ am hamΓ hamH ham_near ham_log_in⟩,
    ab, at_, vlo, vhi, habΓ, hatΓ, hab_near, hat_near, hvlo_s, hvhi_s, hv_m,
    hbot ab habΓ habH hab_near, hmid.1, hmid.2, htop at_ hatΓ hatH hat_near⟩

/-- **Stage 4B (Single Sector Advance `θ_k → θ_k + π / 8`)**: advances `CM1PropIII11SectorState`
from `(s_k, r_k, r_hi, θ_k)` to `(6 * r_k, 1200 * r_k, r_hi, θ_k + π / 8)` with ZERO outer
radius shrinkage and exact overlap agreement `EqOn st'.Ψ st.Ψ`! -/
theorem cm1_propIII11_sector_advance
    {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (embedded : IsClosedEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {R_loc : ℝ} (hR_loc : 0 < R_loc)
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
    (hr_2next : 2 * (1200 * r_k) < r_hi) (hr_hi_le : r_hi ≤ 0.17 * R_loc)
    (hh_le : h_slab ≤ cm1PropIII11InitSlabRatio * s_k)
    (hUloc_slab : ∀ q ∈ closure U_loc, |Y q 2| ≤ h_slab)
    (st : CM1PropIII11SectorState Y U_loc pstar s_k r_k r_hi h_slab θ_k) :
    ∃ st' : CM1PropIII11SectorState Y U_loc pstar (6 * r_k) (1200 * r_k) r_hi h_slab (θ_k + Real.pi / 8),
      EqOn st'.Ψ st.Ψ
        (cm1PropIII11FullSector (1200 * r_k) r_hi θ_k ∩
         cm1PropIII11FullSector (1200 * r_k) r_hi (θ_k + Real.pi / 8)) := by
  classical
  have contY : Continuous Y := embedded.continuous
  let X : M → 𝔼 := fun q => coordinateToEuclidean (Y q)
  have hrk_pos : 0 < r_k := by linarith only [hs_pos, hr_k_eq]
  have hrhi_pos : 0 < r_hi := by linarith only [hr_2next, hrk_pos]
  let r_a : ℝ := 5 * r_k
  let θ_n : ℝ := θ_k + Real.pi / 8
  let s_n : ℝ := 6 * r_k
  let r_n : ℝ := 1200 * r_k
  let B_step : ℝ := 0.25 * r_a
  let r_step : ℝ := 0.003 * r_a
  let V : TopologicalSpace.Opens M := ⟨U_loc, hUloc_open⟩
  have hra_pos : 0 < r_a := by dsimp only [r_a]; positivity
  have hsn_pos : 0 < s_n := by dsimp only [s_n]; positivity
  have hrn_pos : 0 < r_n := by dsimp only [r_n]; positivity
  have hBstep_pos : 0 < B_step := by dsimp only [B_step]; positivity
  have hrstep_pos : 0 < r_step := by dsimp only [r_step]; positivity
  have hh0 : 0 ≤ h_slab := (abs_nonneg _).trans (hUloc_slab pstar (subset_closure hps_mem))
  have hh_tiny : h_slab ≤ s_k / (4 * 10 ^ 9) := by
    have h1 : cm1PropIII11InitSlabRatio ≤ 1 / (4 * 10 ^ 9 : ℝ) := min_le_left _ _
    have h2 := hh_le.trans (mul_le_mul_of_nonneg_right h1 hs_pos.le); linarith only [h2]
  have hh_sep_n : h_slab ≤ cm1PropIII11SepSlabRatio * (0.42 * r_n) := by
    have h1 : cm1PropIII11InitSlabRatio ≤ cm1PropIII11SepSlabRatio * 84 := min_le_right _ _
    have h2 := hh_le.trans (mul_le_mul_of_nonneg_right h1 hs_pos.le)
    have hpos := cm1PropIII11SepSlabRatio_pos
    exact h2.trans (by dsimp only [r_n]; nlinarith only [hpos, hr_k_eq, hs_pos])
  obtain ⟨hclU_comp, hintU, hfr_cl, -, ⟨χ, hχ_emb, hχ_range⟩, ⟨Φ⟩⟩ :=
    cm1_disk_interior_closure_eq embedded regular hUloc_open ⟨D_loc, hDloc⟩ hUloc_maps hUloc_fr htransv_loc
  -- 1. Advance seeds from `c_k` to `p₀ = r_a e^{i θ_n}` via `cm1_propIII11_step_seeds`!
  obtain ⟨a_b', a_m', a_t', γ_bm, γ_mt, γ_bt, ham'_eq, hab'_near, ham'_near, hat'_near,
      hab'_Oc, ham'_Oc, hat'_Oc, hγbm_half, hγmt_half, hγbt_half,
      hsep_bm38, hsep_mt38, hsep_bt38, hab'_lt_u, hat'_gt_u⟩ :=
    cm1_propIII11_step_seeds embedded regular minimal hR_loc hUloc_open hps_mem D_loc hDloc
      hUloc_maps hUloc_fr htransv_loc hs_pos hr_k_eq (by linarith only [hr_2next, hrk_pos])
      hr_hi_le hh_le hUloc_slab st
  -- 2. Construct the three radial paths `ν_bot', ν_mid', ν_top'` from `p₀` to `p₁ = 1.09 * r_hi e^{i θ_n}`!
  let p₀ : Fin 3 → ℝ := ![r_a * Real.cos θ_n, r_a * Real.sin θ_n, 0]
  let p_j : Fin 3 → ℝ := ![0.98 * r_hi * Real.cos θ_n, 0.98 * r_hi * Real.sin θ_n, 0]
  let p₁ : Fin 3 → ℝ := ![1.09 * r_hi * Real.cos θ_n, 1.09 * r_hi * Real.sin θ_n, 0]
  let e_n : Fin 3 → ℝ := ![Real.cos θ_n, Real.sin θ_n, 0]
  let L_rad : ℝ := 1.09 * r_hi - r_a
  have hp1_eq : p₁ = p₀ + L_rad • e_n := by
    ext j; fin_cases j <;> simp [p₀, p₁, e_n, L_rad] <;> ring
  have hnorm_c : ∀ ρ : ℝ, 0 ≤ ρ → ‖coordinateToEuclidean ![ρ * Real.cos θ_n, ρ * Real.sin θ_n, 0]‖ = ρ := fun ρ hρ => by
    rw [EuclideanSpace.norm_eq]; simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    change √(((ρ * Real.cos θ_n) ^ 2 + (ρ * Real.sin θ_n) ^ 2) + 0 ^ 2) = ρ
    have : (ρ * Real.cos θ_n) ^ 2 + (ρ * Real.sin θ_n) ^ 2 + 0 ^ 2 = ρ ^ 2 := by
      linear_combination ρ ^ 2 * Real.cos_sq_add_sin_sq θ_n
    rw [this, Real.sqrt_sq hρ]
  have hen_unit : ‖coordinateToEuclidean e_n‖ = 1 := by simpa [e_n] using hnorm_c 1 zero_le_one
  have hedge_seg : ∀ a₁ a₂ : Fin 3 → ℝ, ‖coordinateToEuclidean a₁‖ ≤ 0.20 * R_loc → ‖coordinateToEuclidean a₂‖ ≤ 0.20 * R_loc →
      ∀ δ : ℝ, δ ≤ 0.10 * R_loc → ∀ u ∈ segment ℝ a₁ a₂, ∀ q ∈ frontier (closure U_loc),
        δ < ‖coordinateToEuclidean (Y q - u)‖ := by
    rintro a₁ a₂ ha₁ ha₂ δ hδ u ⟨s, t, hs, ht, hst, rfl⟩ q hqfr
    rw [hfr_cl] at hqfr
    have hqR : ‖X q‖ = R_loc := by
      have hs := mem_sphere.mp (hUloc_fr q hqfr); simpa only [X, dist_zero_right] using hs
    have hu : ‖coordinateToEuclidean (s • a₁ + t • a₂)‖ ≤ 0.20 * R_loc := by
      rw [map_add, map_smul, map_smul]; refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht]
      have h1 := mul_le_mul_of_nonneg_left ha₁ hs; have h2 := mul_le_mul_of_nonneg_left ha₂ ht
      have h3 : s * (0.20 * R_loc) + t * (0.20 * R_loc) = 0.20 * R_loc := by rw [← add_mul, hst, one_mul]
      linarith only [h1, h2, h3]
    have htri : ‖X q‖ ≤ ‖coordinateToEuclidean (Y q - (s • a₁ + t • a₂))‖ + ‖coordinateToEuclidean (s • a₁ + t • a₂)‖ := by
      conv_lhs => rw [show X q = coordinateToEuclidean ((Y q - (s • a₁ + t • a₂)) + (s • a₁ + t • a₂)) by simp [X], map_add]
      exact norm_add_le _ _
    linarith only [htri, hqR, hu, hδ, hR_loc]
  have hp0_le : ‖coordinateToEuclidean p₀‖ ≤ 0.20 * R_loc := by
    rw [hnorm_c r_a hra_pos.le]; dsimp only [r_a]; linarith only [hr_2next, hr_hi_le, hrk_pos, hR_loc]
  have hpj_le : ‖coordinateToEuclidean p_j‖ ≤ 0.20 * R_loc := by
    rw [hnorm_c (0.98 * r_hi) (by positivity)]; linarith only [hr_hi_le, hrhi_pos, hR_loc]
  have hp1_le : ‖coordinateToEuclidean p₁‖ ≤ 0.20 * R_loc := by
    rw [hnorm_c (1.09 * r_hi) (by positivity)]; linarith only [hr_hi_le, hrhi_pos, hR_loc]
  have hthin_step : ∀ q ∈ U_loc, |Y q 2| ≤ r_step / 200 := fun q hq =>
    (hUloc_slab q (subset_closure hq)).trans (by dsimp only [r_step, r_a]; linarith only [hh_tiny, hr_k_eq, hs_pos])
  have hthin_tail : ∀ q ∈ U_loc, |Y q 2| ≤ (r_step / 4) / 200 := fun q hq =>
    (hUloc_slab q (subset_closure hq)).trans (by dsimp only [r_step, r_a]; linarith only [hh_tiny, hr_k_eq, hs_pos])
  obtain ⟨z_bot', ν_bot', hzbot'_near, hνb_tube, hνb_tight⟩ :=
    cm1_catenoid_segment_in_V contY regular minimal hUloc_open hclU_comp hintU hχ_emb hχ_range
      hrstep_pos (by dsimp only [r_step, B_step]; linarith only [hra_pos]) hthin_step rfl rfl
      (hedge_seg p₀ p₁ hp0_le hp1_le (B_step / 8) (by dsimp only [B_step, r_a]; linarith only [hr_2next, hr_hi_le, hrk_pos, hR_loc]))
      (a := a_b') (hab'_near.trans (by dsimp only [r_step, r_a]; linarith only [hra_pos]))
  obtain ⟨z_top', ν_top', hztop'_near, hνt_tube, hνt_tight⟩ :=
    cm1_catenoid_segment_in_V contY regular minimal hUloc_open hclU_comp hintU hχ_emb hχ_range
      hrstep_pos (by dsimp only [r_step, B_step]; linarith only [hra_pos]) hthin_step rfl rfl
      (hedge_seg p₀ p₁ hp0_le hp1_le (B_step / 8) (by dsimp only [B_step, r_a]; linarith only [hr_2next, hr_hi_le, hrk_pos, hR_loc]))
      (a := a_t') (hat'_near.trans (by dsimp only [r_step, r_a]; linarith only [hra_pos]))
  -- Middle path `ν_mid' := γ_ray.trans ν_tail`!
  have hray_in : ∀ t : Icc (0 : ℝ) 1,
      ((Real.log ((1 - t.1) * r_a + t.1 * (0.98 * r_hi)) : ℂ) + (θ_n : ℂ) * I) ∈ cm1PropIII11FullSector r_k r_hi θ_k := fun t => by
    have hρ_lo : r_a ≤ (1 - t.1) * r_a + t.1 * (0.98 * r_hi) := by
      have h1 : r_a ≤ 0.98 * r_hi := by dsimp only [r_a]; linarith only [hr_2next, hrk_pos]
      nlinarith only [h1, t.2.1, t.2.2]
    have hρ_hi : (1 - t.1) * r_a + t.1 * (0.98 * r_hi) ≤ 0.98 * r_hi := by
      have h1 : r_a ≤ 0.98 * r_hi := by dsimp only [r_a]; linarith only [hr_2next, hrk_pos]
      nlinarith only [h1, t.2.1, t.2.2]
    refine ⟨by simp; exact Real.log_lt_log hrk_pos (by dsimp only [r_a] at hρ_lo; linarith only [hρ_lo, hrk_pos]),
      by simp; exact Real.log_lt_log (by linarith only [hρ_lo, hra_pos]) (by linarith only [hρ_hi, hrhi_pos]),
      by simp [θ_n]; linarith only [Real.pi_pos], by simp [θ_n]; linarith only [Real.pi_pos]⟩
  let w_mj : ℂ := (Real.log (0.98 * r_hi) : ℂ) + (θ_n : ℂ) * I
  have hwmj_in : w_mj ∈ cm1PropIII11FullSector r_k r_hi θ_k := by
    have := hray_in ⟨1, right_mem_Icc.mpr zero_le_one⟩; simpa [w_mj] using this
  let m_j : V := ⟨st.Ψ w_mj, (st.hΨ_prop w_mj hwmj_in).1⟩
  let γ_ray : Path a_m' m_j :=
    { toFun := fun t => ⟨st.Ψ ((Real.log ((1 - t.1) * r_a + t.1 * (0.98 * r_hi)) : ℂ) + (θ_n : ℂ) * I),
        (st.hΨ_prop _ (hray_in t)).1⟩
      continuous_toFun := by
        have hc : Continuous (fun t : Icc (0 : ℝ) 1 =>
            (Real.log ((1 - t.1) * r_a + t.1 * (0.98 * r_hi)) : ℂ) + (θ_n : ℂ) * I) := by
          refine (Complex.continuous_ofReal.comp ?_).add continuous_const
          refine Continuous.log (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
            (continuous_subtype_val.mul continuous_const)) fun t => ne_of_gt ?_
          have h1 : r_a ≤ 0.98 * r_hi := by dsimp only [r_a]; linarith only [hr_2next, hrk_pos]
          nlinarith only [h1, t.2.1, t.2.2, hra_pos]
        exact (st.hΨ_cont.comp_continuous hc hray_in).subtype_mk _
      source' := by apply Subtype.ext; simp [ham'_eq, r_a, θ_n]
      target' := by apply Subtype.ext; simp [m_j, w_mj] }
  have hmj_near : ‖coordinateToEuclidean (Y m_j.1 - p_j)‖ < r_step / 4 := by
    have hgr := (st.hΨ_prop w_mj hwmj_in).2.1
    have h0 : Y m_j.1 0 = 0.98 * r_hi * Real.cos θ_n := by
      change Y (st.Ψ w_mj) 0 = _; rw [hgr]; simp [logarithmicGraph, w_mj, Complex.exp_re, Real.exp_log (by positivity : (0 : ℝ) < 0.98 * r_hi)]
    have h1 : Y m_j.1 1 = 0.98 * r_hi * Real.sin θ_n := by
      change Y (st.Ψ w_mj) 1 = _; rw [hgr]; simp [logarithmicGraph, w_mj, Complex.exp_im, Real.exp_log (by positivity : (0 : ℝ) < 0.98 * r_hi)]
    have h2 : |Y m_j.1 2| ≤ h_slab := hUloc_slab m_j.1 (subset_closure m_j.2)
    rw [EuclideanSpace.norm_eq]; simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    change √(((Y m_j.1 0 - 0.98 * r_hi * Real.cos θ_n) ^ 2 + (Y m_j.1 1 - 0.98 * r_hi * Real.sin θ_n) ^ 2) + (Y m_j.1 2 - 0) ^ 2) < r_step / 4
    rw [h0, h1]; simp only [sub_self, sub_zero, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs]
    dsimp only [r_step, r_a]; linarith only [h2, hh_tiny, hr_k_eq, hs_pos]
  obtain ⟨z_mid', ν_tail, hzmid'_near, hνtail_tube, hνtail_tight⟩ :=
    cm1_catenoid_segment_in_V contY regular minimal hUloc_open hclU_comp hintU hχ_emb hχ_range
      (by positivity : 0 < r_step / 4) (by dsimp only [r_step, B_step]; linarith only [hra_pos]) hthin_tail rfl rfl
      (hedge_seg p_j p₁ hpj_le hp1_le ((B_step / 4) / 8) (by dsimp only [B_step, r_a]; linarith only [hr_2next, hr_hi_le, hrk_pos, hR_loc]))
      (a := m_j) hmj_near
  let ν_mid' : Path a_m' z_mid' := γ_ray.trans ν_tail
  have hγray_spec : ∀ t : Icc (0 : ℝ) 1,
      let ρ := (1 - t.1) * r_a + t.1 * (0.98 * r_hi)
      spatialGraphProjection 0 1 (Y (γ_ray t).1) = (ρ : ℂ) * Complex.exp ((θ_n : ℂ) * I) ∧ |Y (γ_ray t).1 2| ≤ h_slab := fun t => by
    intro ρ
    have hρ_pos : 0 < ρ := by
      have h1 : r_a ≤ 0.98 * r_hi := by dsimp only [r_a]; linarith only [hr_2next, hrk_pos]
      dsimp only [ρ]; nlinarith only [h1, t.2.1, t.2.2, hra_pos]
    have hgr := (st.hΨ_prop _ (hray_in t)).2.1
    refine ⟨?_, hUloc_slab _ (subset_closure (γ_ray t).2)⟩
    let w_t : ℂ := (Real.log ρ : ℂ) + (θ_n : ℂ) * I
    have h1 : spatialGraphProjection 0 1 (logarithmicGraph st.u w_t) = Complex.exp w_t := by
      apply Complex.ext <;> simp [spatialGraphProjection, Complex.equivRealProdCLM_symm_apply, logarithmicGraph]
    change spatialGraphProjection 0 1 (Y (st.Ψ w_t)) = _
    rw [hgr, h1]; dsimp only [w_t]; rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρ_pos]
  obtain ⟨hνm_tube, hνm_tight⟩ := cm1_propIII11_graph_plus_tail_tight (r_end := 1.09 * r_hi) hra_pos
    (by dsimp only [r_a]; linarith only [hr_2next, hrk_pos]) (by linarith only [hrhi_pos]) hBstep_pos hh0
    (by dsimp only [B_step, r_a]; linarith only [hh_tiny, hr_k_eq, hs_pos]) γ_ray ν_tail hγray_spec
    (by simpa [show (B_step / 4) / 8 = B_step / 32 by ring] using hνtail_tube)
    (by simpa [show (B_step / 4) / 8 = B_step / 32 by ring] using hνtail_tight)
  -- 3. Separate `z_bot', z_mid', z_top'` pairwise in `H_e` (hence in `H_next`) via `cm1_propIII11_tube_pair_separated`!
  have hsep_B : ∀ {x y : V}, ‖coordinateToEuclidean (Y y.1 - p₀)‖ < B_step →
      connectedComponentIn {q : V | ‖coordinateToEuclidean (Y q.1 - p₀)‖ < 0.38 * r_a} x ≠
      connectedComponentIn {q : V | ‖coordinateToEuclidean (Y q.1 - p₀)‖ < 0.38 * r_a} y →
      connectedComponentIn {q : V | ‖coordinateToEuclidean (Y q.1 - p₀)‖ < B_step} x ≠
      connectedComponentIn {q : V | ‖coordinateToEuclidean (Y q.1 - p₀)‖ < B_step} y := by
    intro x y hy hne hEq
    have hsub : {q : V | ‖coordinateToEuclidean (Y q.1 - p₀)‖ < B_step} ⊆
        {q : V | ‖coordinateToEuclidean (Y q.1 - p₀)‖ < 0.38 * r_a} := fun q hq => by
      change ‖coordinateToEuclidean (Y q.1 - p₀)‖ < B_step at hq
      show ‖coordinateToEuclidean (Y q.1 - p₀)‖ < 0.38 * r_a
      dsimp only [B_step] at hq; linarith only [hq, hra_pos]
    have hyx : y ∈ connectedComponentIn {q : V | ‖coordinateToEuclidean (Y q.1 - p₀)‖ < B_step} x := by
      rw [hEq]; exact mem_connectedComponentIn hy
    exact hne (connectedComponentIn_eq (connectedComponentIn_mono x hsub hyx))
  have hL_ge : 2 * B_step ≤ L_rad := by dsimp only [B_step, L_rad, r_a]; linarith only [hr_2next, hrk_pos]
  have hsep_bm_He := cm1_propIII11_tube_pair_separated contY regular minimal hUloc_open Φ
    hrstep_pos (by dsimp only [r_step, B_step]; linarith only [hra_pos]) hthin_step rfl rfl hen_unit hL_ge
    (hab'_near.trans (by dsimp only [r_step, r_a]; linarith only [hra_pos])) ham'_near
    (by rw [← hp1_eq]; exact hzbot'_near.trans (by dsimp only [r_step, B_step]; linarith only [hra_pos]))
    (by rw [← hp1_eq]; exact hzmid'_near.trans (by dsimp only [r_step, B_step]; linarith only [hra_pos]))
    (hsep_B (ham'_near.trans (by dsimp only [B_step]; linarith only [hra_pos])) hsep_bm38)
    γ_bm hγbm_half ν_bot' ν_mid' (by rw [← hp1_eq]; exact hνb_tube) (by rw [← hp1_eq]; exact hνm_tube) hνb_tight hνm_tight
  have hsep_mt_He := cm1_propIII11_tube_pair_separated contY regular minimal hUloc_open Φ
    hrstep_pos (by dsimp only [r_step, B_step]; linarith only [hra_pos]) hthin_step rfl rfl hen_unit hL_ge
    ham'_near (hat'_near.trans (by dsimp only [r_step, r_a]; linarith only [hra_pos]))
    (by rw [← hp1_eq]; exact hzmid'_near.trans (by dsimp only [r_step, B_step]; linarith only [hra_pos]))
    (by rw [← hp1_eq]; exact hztop'_near.trans (by dsimp only [r_step, B_step]; linarith only [hra_pos]))
    (hsep_B (hat'_near.trans (by dsimp only [B_step]; linarith only [hra_pos])) hsep_mt38)
    γ_mt hγmt_half ν_mid' ν_top' (by rw [← hp1_eq]; exact hνm_tube) (by rw [← hp1_eq]; exact hνt_tube) hνm_tight hνt_tight
  have hsep_bt_He := cm1_propIII11_tube_pair_separated contY regular minimal hUloc_open Φ
    hrstep_pos (by dsimp only [r_step, B_step]; linarith only [hra_pos]) hthin_step rfl rfl hen_unit hL_ge
    (hab'_near.trans (by dsimp only [r_step, r_a]; linarith only [hra_pos]))
    (hat'_near.trans (by dsimp only [r_step, r_a]; linarith only [hra_pos]))
    (by rw [← hp1_eq]; exact hzbot'_near.trans (by dsimp only [r_step, B_step]; linarith only [hra_pos]))
    (by rw [← hp1_eq]; exact hztop'_near.trans (by dsimp only [r_step, B_step]; linarith only [hra_pos]))
    (hsep_B (hat'_near.trans (by dsimp only [B_step]; linarith only [hra_pos])) hsep_bt38)
    γ_bt hγbt_half ν_bot' ν_top' (by rw [← hp1_eq]; exact hνb_tube) (by rw [← hp1_eq]; exact hνt_tube) hνb_tight hνt_tight
  -- 4. Package `(p_arr, Γ_arr)` and invoke `cm1_propIII11_sector_graph_extension`!
  let p_arr : Fin 3 → M := ![z_bot'.1, z_mid'.1, z_top'.1]
  let ν_arr : Fin 3 → Set V := ![range ν_bot', range ν_mid', range ν_top']
  let Γ_arr : Fin 3 → Set M := fun i => (fun q : V => q.1) '' ν_arr i
  let H_next : Set M := {q ∈ U_loc | s_n < (Complex.exp (-((θ_n : ℂ) * I)) * spatialGraphProjection 0 1 (Y q)).re}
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
  have hz_in_Hnext : ∀ z : V, ‖coordinateToEuclidean (Y z.1 - p₁)‖ < B_step / 4 → z.1 ∈ H_next := fun z hz => by
    refine ⟨z.2, ?_⟩
    have hrot : ‖Complex.exp (-((θ_n : ℂ) * I)) * spatialGraphProjection 0 1 (Y z.1) - ((1.09 * r_hi : ℝ) : ℂ)‖ < B_step / 4 := by
      have hp1_rot : Complex.exp (-((θ_n : ℂ) * I)) * spatialGraphProjection 0 1 p₁ = ((1.09 * r_hi : ℝ) : ℂ) := by
        have hπ1 : spatialGraphProjection 0 1 p₁ = ((1.09 * r_hi : ℝ) : ℂ) * Complex.exp ((θ_n : ℂ) * I) := by
          apply Complex.ext
          · change 1.09 * r_hi * Real.cos θ_n = _; simp [Complex.exp_ofReal_mul_I_re]
          · change 1.09 * r_hi * Real.sin θ_n = _; simp [Complex.exp_ofReal_mul_I_im]
        rw [hπ1, mul_comm ((1.09 * r_hi : ℝ) : ℂ), ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
      rw [← hp1_rot, ← mul_sub, norm_mul, show -((θ_n : ℂ) * I) = ((-θ_n : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul, ← dist_eq_norm]
      exact (cm1_propIII11_proj_dist_le _ _).trans_lt (by rw [dist_eq_norm, ← map_sub]; exact hz)
    have hre := (Complex.abs_re_le_norm _).trans_lt hrot
    simp only [Complex.sub_re, Complex.ofReal_re] at hre
    dsimp only [B_step, s_n, r_a] at hre ⊢; linarith only [(abs_lt.mp hre).1, hr_2next, hrk_pos]
  have hp_H : ∀ i : Fin 3, p_arr i ∈ H_next := fun i => by
    fin_cases i
    · exact hz_in_Hnext z_bot' (hzbot'_near.trans (by dsimp only [r_step, B_step]; linarith only [hra_pos]))
    · exact hz_in_Hnext z_mid' (hzmid'_near.trans (by dsimp only [r_step, B_step]; linarith only [hra_pos]))
    · exact hz_in_Hnext z_top' (hztop'_near.trans (by dsimp only [r_step, B_step]; linarith only [hra_pos]))
  have hsep_Hnext_of_He : ∀ {z₁ z₂ : V},
      connectedComponentIn {q : V | 3 * B_step / 5 < ⟪coordinateToEuclidean (Y q.1 - p₀), coordinateToEuclidean e_n⟫} z₁ ≠
      connectedComponentIn {q : V | 3 * B_step / 5 < ⟪coordinateToEuclidean (Y q.1 - p₀), coordinateToEuclidean e_n⟫} z₂ →
      z₂.1 ∉ connectedComponentIn H_next z₁.1 := by
    intro z₁ z₂ hne hz2
    apply hne
    let S_h := connectedComponentIn H_next z₁.1
    let toV : S_h → V := fun x => ⟨x.1, (connectedComponentIn_subset _ _ x.2).1⟩
    let _instPC : PreconnectedSpace S_h := isPreconnected_iff_preconnectedSpace.mp isPreconnected_connectedComponentIn
    have hpcV : IsPreconnected (toV '' univ) := isPreconnected_univ.image toV (continuous_subtype_val.subtype_mk _).continuousOn
    have hz1_S : z₁.1 ∈ S_h := mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨z₂.1, hz2⟩)
    have hz2_He : z₂ ∈ connectedComponentIn {q : V | 3 * B_step / 5 < ⟪coordinateToEuclidean (Y q.1 - p₀), coordinateToEuclidean e_n⟫} z₁ :=
      hpcV.subset_connectedComponentIn ⟨⟨z₁.1, hz1_S⟩, mem_univ _, Subtype.ext rfl⟩
        (by
          rintro _ ⟨x, -, rfl⟩
          have hx := (connectedComponentIn_subset _ _ x.2).2
          show 3 * B_step / 5 < ⟪coordinateToEuclidean (Y x.1 - p₀), coordinateToEuclidean e_n⟫
          have hreq := hrot_re_eq x.1
          dsimp only [B_step, s_n, r_a] at hx hreq ⊢; linarith only [hx, hreq, hrk_pos])
        ⟨⟨z₂.1, hz2⟩, mem_univ _, Subtype.ext rfl⟩
    exact connectedComponentIn_eq hz2_He
  have hp_sep : ∀ i j : Fin 3, i ≠ j → p_arr j ∉ connectedComponentIn H_next (p_arr i) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hsep_Hnext_of_He hsep_bm_He
    · exact hsep_Hnext_of_He hsep_bt_He
    · exact hsep_Hnext_of_He hsep_bm_He.symm
    · exact absurd rfl hij
    · exact hsep_Hnext_of_He hsep_mt_He
    · exact hsep_Hnext_of_He hsep_bt_He.symm
    · exact hsep_Hnext_of_He hsep_mt_He.symm
    · exact absurd rfl hij
  have htight_push : ∀ (S : Set V),
      catenoid_monotone_tight (fun x : V => coordinateToEuclidean (Y x.1)) S (B_step / 8) →
      catenoid_monotone_tight (coordinateToEuclidean ∘ Y) ((fun q : V => q.1) '' S) (s_n / 4) := by
    rintro S hS _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    have h1 := hS a ha b hb
    let g : V → M := fun q => q.1
    have hpc : IsPreconnected (g '' connectedComponentIn (S ∩ (fun x : V => coordinateToEuclidean (Y x.1)) ⁻¹'
        ball (coordinateToEuclidean (Y a.1)) (2 * (B_step / 8) + dist (coordinateToEuclidean (Y b.1)) (coordinateToEuclidean (Y a.1)))) a) :=
      isPreconnected_connectedComponentIn.image g continuous_subtype_val.continuousOn
    refine hpc.subset_connectedComponentIn ⟨a, mem_connectedComponentIn ⟨ha, mem_ball_self (by
        have := dist_nonneg (x := coordinateToEuclidean (Y b.1)) (y := coordinateToEuclidean (Y a.1))
        linarith only [this, hBstep_pos])⟩, rfl⟩ ?_ ⟨b, h1, rfl⟩
    rintro _ ⟨q, hq, rfl⟩
    have hm := connectedComponentIn_subset _ _ hq
    have hrad : 2 * (B_step / 8) < 2 * (s_n / 4) := by dsimp only [B_step, s_n, r_a]; linarith only [hrk_pos]
    exact ⟨⟨q, hm.1, rfl⟩, mem_ball.mpr (lt_trans (mem_ball.mp hm.2) (by dsimp only [Function.comp_apply]; linarith only [hrad]))⟩
  have hΓ_tight : ∀ i : Fin 3, catenoid_monotone_tight (coordinateToEuclidean ∘ Y) (Γ_arr i) (s_n / 4) := fun i => by
    fin_cases i
    · exact htight_push _ hνb_tight
    · exact htight_push _ hνm_tight
    · exact htight_push _ hνt_tight
  have hΓ_sub : ∀ i : Fin 3, Γ_arr i ⊆ U_loc := by rintro i _ ⟨q, _, rfl⟩; exact q.2
  have hΓ_span : ∀ i : Fin 3, ∀ ρ ∈ Icc (0.25 * r_n) (1.08 * r_hi),
      ∃ a ∈ Γ_arr i, a ∈ connectedComponentIn H_next (p_arr i) ∧
        ‖spatialGraphProjection 0 1 (Y a) - (ρ : ℂ) * Complex.exp ((θ_n : ℂ) * I)‖ ≤ 1.5 * s_n := by
    intro i ρ hρ
    have hρ_lo : 2 * s_n ≤ ρ := by dsimp only [s_n, r_n] at hρ ⊢; linarith only [hρ.1, hrk_pos]
    fin_cases i
    · exact cm1_propIII11_step_ray_span_in_V contY hra_pos hBstep_pos (by dsimp only [s_n, r_a]; ring) rfl
        (by dsimp only [r_a]; linarith only [hr_2next, hrk_pos]) ν_bot'
        (hab'_near.trans (by linarith only [hra_pos]))
        (hzbot'_near.trans (by dsimp only [r_step, B_step]; linarith only [hra_pos])) hνb_tube hρ_lo hρ.2
    · exact cm1_propIII11_step_ray_span_in_V contY hra_pos hBstep_pos (by dsimp only [s_n, r_a]; ring) rfl
        (by dsimp only [r_a]; linarith only [hr_2next, hrk_pos]) ν_mid'
        (ham'_near.trans (by linarith only [hra_pos]))
        (hzmid'_near.trans (by dsimp only [r_step, B_step]; linarith only [hra_pos])) hνm_tube hρ_lo hρ.2
    · exact cm1_propIII11_step_ray_span_in_V contY hra_pos hBstep_pos (by dsimp only [s_n, r_a]; ring) rfl
        (by dsimp only [r_a]; linarith only [hr_2next, hrk_pos]) ν_top'
        (hat'_near.trans (by linarith only [hra_pos]))
        (hztop'_near.trans (by dsimp only [r_step, B_step]; linarith only [hra_pos])) hνt_tube hρ_lo hρ.2
  have hΓ_core : ∃ p_core ∈ U_loc, ∀ i : Fin 3, ∃ b ∈ Γ_arr i,
      b ∈ connectedComponentIn (U_loc ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (0 : 𝔼) (2.5 * s_n)) p_core := by
    refine ⟨pstar, hps_mem, fun i => ?_⟩
    fin_cases i
    · exact ⟨a_b'.1, ⟨a_b', ⟨0, ν_bot'.source⟩, rfl⟩, hab'_Oc⟩
    · exact ⟨a_m'.1, ⟨a_m', ⟨0, ν_mid'.source⟩, rfl⟩, ham'_Oc⟩
    · exact ⟨a_t'.1, ⟨a_t', ⟨0, ν_top'.source⟩, rfl⟩, hat'_Oc⟩
  obtain ⟨i_bot, i_mid, i_top, Ψ', u', hbm, hbt, hmt, hΨ'_c, hΨ'_p, hΨ'_mid, hslice'⟩ :=
    cm1_propIII11_sector_graph_extension embedded regular minimal hR_loc hUloc_open hps_mem
      D_loc hDloc hUloc_maps hUloc_fr htransv_loc hsn_pos (by dsimp only [s_n, r_n]; linarith only [hrk_pos])
      (by dsimp only [r_n]; linarith only [hr_2next, hrk_pos]) (hr_hi_le.trans (by linarith only [hR_loc]))
      hh_sep_n hUloc_slab p_arr Γ_arr hp_H hp_sep hΓ_sub hΓ_tight hΓ_span hΓ_core
  -- 5. Identify `i_mid = 1` via `cm1_propIII11_step_propagate_sign_to_test` + `cm1_propIII11_mid_index_eq_one`!
  let r_test : ℝ := 1.05 * r_n
  have hrtest_in : r_test ∈ Icc (1.02 * r_n) (0.98 * r_hi) :=
    ⟨by dsimp only [r_test]; linarith only [hrn_pos], by dsimp only [r_test, r_n]; linarith only [hr_2next, hrk_pos]⟩
  obtain ⟨v_lo_t, v_hi_t, hvlo_t_sm, hvhi_t_sm, hv_t_miss, hbot_t, hmid_t, htop_t⟩ := hslice' r_test hrtest_in
  obtain ⟨a0_t, ha0_Γ, ha0_H, ha0_near, ha0_lt⟩ := cm1_propIII11_step_propagate_sign_to_test embedded hs_pos hr_k_eq
    hr_2next hh_tiny hUloc_slab st ham'_eq rfl hab'_near
    (hzbot'_near.trans (by dsimp only [r_step, B_step]; linarith only [hra_pos]))
    hsep_bm38 hsep_bm_He ν_bot' hνb_tube hνb_tight ν_tail
    (by simpa [show (B_step / 4) / 8 = B_step / 32 by ring] using hνtail_tube)
    (σ := 1) (Or.inl rfl) (by linarith only [hab'_lt_u])
  obtain ⟨a2_t, ha2_Γ, ha2_H, ha2_near, ha2_gt⟩ := cm1_propIII11_step_propagate_sign_to_test embedded hs_pos hr_k_eq
    hr_2next hh_tiny hUloc_slab st ham'_eq rfl hat'_near
    (hztop'_near.trans (by dsimp only [r_step, B_step]; linarith only [hra_pos]))
    hsep_mt38.symm hsep_mt_He.symm ν_top' hνt_tube hνt_tight ν_tail
    (by simpa [show (B_step / 4) / 8 = B_step / 32 by ring] using hνtail_tube)
    (σ := -1) (Or.inr rfl) (by linarith only [hat'_gt_u])
  -- Construct `a1_t := st.Ψ (log r_test + i θ_n) ∈ Γ_arr 1 ∩ connectedComponentIn H_next z_mid'.1`!
  let s_test : ℝ := (r_test - r_a) / (0.98 * r_hi - r_a)
  have hstest_in : s_test ∈ Icc (0 : ℝ) 1 := by
    have hden : 0 < 0.98 * r_hi - r_a := by dsimp only [r_a]; linarith only [hr_2next, hrk_pos]
    exact ⟨div_nonneg (by dsimp only [r_test, r_n, r_a]; linarith only [hrk_pos]) hden.le,
      (div_le_one hden).mpr (by dsimp only [r_test, r_n]; linarith only [hr_2next, hrk_pos])⟩
  have hρ_stest : (1 - s_test) * r_a + s_test * (0.98 * r_hi) = r_test := by
    have hden : (0.98 * r_hi - r_a) ≠ 0 := ne_of_gt (by dsimp only [r_a]; linarith only [hr_2next, hrk_pos])
    dsimp only [s_test]; field_simp [hden]; ring
  let w_test : ℂ := (Real.log r_test : ℂ) + (θ_n : ℂ) * I
  have hwtest_in_prev : w_test ∈ cm1PropIII11FullSector r_k r_hi θ_k := by
    have h := hray_in ⟨s_test, hstest_in⟩; simpa [hρ_stest, w_test] using h
  have hwtest_in_next : w_test ∈ cm1PropIII11FullSector r_n r_hi θ_n :=
    ⟨by simp [w_test]; exact Real.log_lt_log hrn_pos (by dsimp only [r_test]; linarith only [hrn_pos]),
     by simp [w_test]; exact Real.log_lt_log (by dsimp only [r_test]; positivity) (by dsimp only [r_test, r_n]; linarith only [hr_2next, hrk_pos]),
     by simp [w_test]; linarith only [Real.pi_pos], by simp [w_test]; linarith only [Real.pi_pos]⟩
  let a1_t : M := st.Ψ w_test
  have ha1_Γ : a1_t ∈ Γ_arr 1 := by
    have h1 : γ_ray ⟨s_test, hstest_in⟩ ∈ range ν_mid' := by
      rw [Path.trans_range]; exact Or.inl (mem_range_self _)
    refine ⟨γ_ray ⟨s_test, hstest_in⟩, h1, ?_⟩
    change st.Ψ _ = st.Ψ w_test; simp [hρ_stest, w_test]
  have ha1_H : a1_t ∈ connectedComponentIn H_next z_mid'.1 := by
    have hpc_ray : IsPreconnected ((fun s : ℝ => (γ_ray (projIcc 0 1 zero_le_one s)).1) '' Icc s_test 1) :=
      isPreconnected_Icc.image _ (continuous_subtype_val.comp (γ_ray.continuous.comp continuous_projIcc)).continuousOn
    have ha1_mj : a1_t ∈ connectedComponentIn H_next m_j.1 := by
      refine hpc_ray.subset_connectedComponentIn ⟨1, right_mem_Icc.mpr hstest_in.2, by
          show (γ_ray (projIcc 0 1 zero_le_one 1)).1 = m_j.1; rw [projIcc_right]; exact congrArg Subtype.val γ_ray.target⟩
        ?_ ⟨s_test, left_mem_Icc.mpr hstest_in.2, by
          change st.Ψ _ = st.Ψ w_test
          rw [show (projIcc 0 1 zero_le_one s_test).1 = s_test from congrArg Subtype.val (projIcc_of_mem zero_le_one hstest_in), hρ_stest]⟩
      rintro _ ⟨s, hs, rfl⟩
      have hsp := (hγray_spec (projIcc 0 1 zero_le_one s)).1
      refine ⟨(γ_ray _).2, ?_⟩
      rw [hsp, mul_left_comm, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one, Complex.ofReal_re]
      have hsval : (projIcc 0 1 zero_le_one s).1 = s := congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨hstest_in.1.trans hs.1, hs.2⟩)
      rw [hsval]
      have hmono : r_test ≤ (1 - s) * r_a + s * (0.98 * r_hi) := by
        rw [← hρ_stest]; have h1 : r_a ≤ 0.98 * r_hi := by dsimp only [r_a]; linarith only [hr_2next, hrk_pos]
        nlinarith only [h1, hs.1]
      dsimp only [r_test, r_n, s_n] at hmono ⊢; linarith only [hmono, hrk_pos]
    have hmj_zmid : m_j.1 ∈ connectedComponentIn H_next z_mid'.1 := by
      have hpc_tail : IsPreconnected ((fun t : Icc (0 : ℝ) 1 => (ν_tail t).1) '' univ) :=
        isPreconnected_univ.image _ (continuous_subtype_val.comp ν_tail.continuous).continuousOn
      refine hpc_tail.subset_connectedComponentIn ⟨1, mem_univ _, by simp [ν_tail.target]⟩ ?_ ⟨0, mem_univ _, by simp [ν_tail.source]⟩
      rintro _ ⟨t, _, rfl⟩
      obtain ⟨u, ⟨s, s', _hs, hs', hss', rfl⟩, hlt⟩ := hνtail_tube t
      refine ⟨(ν_tail t).2, ?_⟩
      have hrot : ‖Complex.exp (-((θ_n : ℂ) * I)) * spatialGraphProjection 0 1 (Y (ν_tail t).1) -
          ((s * (0.98 * r_hi) + s' * (1.09 * r_hi) : ℝ) : ℂ)‖ < (B_step / 4) / 8 := by
        have hπc : ∀ ρ : ℝ, Complex.exp (-((θ_n : ℂ) * I)) * spatialGraphProjection 0 1 ![ρ * Real.cos θ_n, ρ * Real.sin θ_n, 0] = (ρ : ℂ) := fun ρ => by
          have h1 : spatialGraphProjection 0 1 ![ρ * Real.cos θ_n, ρ * Real.sin θ_n, 0] = (ρ : ℂ) * Complex.exp ((θ_n : ℂ) * I) := by
            apply Complex.ext
            · change ρ * Real.cos θ_n = _; simp [Complex.exp_ofReal_mul_I_re]
            · change ρ * Real.sin θ_n = _; simp [Complex.exp_ofReal_mul_I_im]
          rw [h1, mul_comm (ρ : ℂ), ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
        have hu_rot : Complex.exp (-((θ_n : ℂ) * I)) * spatialGraphProjection 0 1 (s • p_j + s' • p₁) =
            ((s * (0.98 * r_hi) + s' * (1.09 * r_hi) : ℝ) : ℂ) := by
          rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul, mul_add,
            mul_left_comm, hπc (0.98 * r_hi), mul_left_comm, hπc (1.09 * r_hi)]; push_cast; ring
        rw [← hu_rot, ← mul_sub, norm_mul, show -((θ_n : ℂ) * I) = ((-θ_n : ℝ) : ℂ) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul, ← dist_eq_norm]
        exact (cm1_propIII11_proj_dist_le _ _).trans_lt (by rw [dist_eq_norm, ← map_sub]; exact hlt)
      have hre := (Complex.abs_re_le_norm _).trans_lt hrot
      simp only [Complex.sub_re, Complex.ofReal_re] at hre
      have hcomb : 0.98 * r_hi ≤ s * (0.98 * r_hi) + s' * (1.09 * r_hi) := by
        have h1 := mul_le_mul_of_nonneg_left (show 0.98 * r_hi ≤ 1.09 * r_hi by linarith only [hrhi_pos]) hs'
        have h2 : s * (0.98 * r_hi) + s' * (0.98 * r_hi) = 0.98 * r_hi := by rw [← add_mul, hss', one_mul]
        linarith only [h1, h2]
      dsimp only [B_step, s_n, r_a] at hre ⊢; linarith only [(abs_lt.mp hre).1, hcomb, hr_2next, hrk_pos]
    rwa [← connectedComponentIn_eq hmj_zmid] at ha1_mj
  have ha1_π : spatialGraphProjection 0 1 (Y a1_t) = (r_test : ℂ) * Complex.exp ((θ_n : ℂ) * I) := by
    dsimp only [a1_t]; rw [(st.hΨ_prop w_test hwtest_in_prev).2.1]
    have h1 : spatialGraphProjection 0 1 (logarithmicGraph st.u w_test) = Complex.exp w_test := by
      apply Complex.ext <;> simp [spatialGraphProjection, Complex.equivRealProdCLM_symm_apply, logarithmicGraph]
    rw [h1]; dsimp only [w_test]; rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (by dsimp only [r_test]; positivity)]
  have ha1_log : cm1PropIII11SectorLog θ_n (spatialGraphProjection 0 1 (Y a1_t)) = w_test := by
    rw [ha1_π]; unfold cm1PropIII11SectorLog
    have hrtest_pos : 0 < r_test := by dsimp only [r_test]; positivity
    have hnorm : ‖(r_test : ℂ) * Complex.exp ((θ_n : ℂ) * I)‖ = r_test := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrtest_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hrot : (r_test : ℂ) * Complex.exp ((θ_n : ℂ) * I) * Complex.exp (-((θ_n : ℂ) * I)) = (r_test : ℂ) := by
      rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
    rw [hnorm, hrot, Complex.arg_ofReal_of_nonneg hrtest_pos.le, add_zero]
  have ha1_eq : Y a1_t 2 = st.u (cm1PropIII11SectorLog θ_n (spatialGraphProjection 0 1 (Y a1_t))) := by
    rw [ha1_log]; dsimp only [a1_t]; rw [(st.hΨ_prop w_test hwtest_in_prev).2.1]; rfl
  have hi_mid_eq_one : i_mid = 1 :=
    cm1_propIII11_stepadv_mid_index_eq_one contY hrk_pos hr_2next st hbm hbt hmt hΨ'_c hΨ'_p hΨ'_mid
      hvlo_t_sm hvhi_t_sm hv_t_miss hbot_t hmid_t htop_t ha0_Γ ha1_Γ ha2_Γ ha0_H ha1_H ha2_H
      ha0_near ha1_π ha2_near (by linarith only [ha0_lt]) ha1_eq (by linarith only [ha2_gt])
  -- 6. Overlap agreement `EqOn Ψ' st.Ψ` on `FullSector r_n r_hi θ_k ∩ FullSector r_n r_hi θ_n`!
  have hΨ'_agree_test : Ψ' w_test = st.Ψ w_test := by
    have h1 := hΨ'_mid r_test ⟨by dsimp only [r_test]; linarith only [hrn_pos], by dsimp only [r_test, r_n]; linarith only [hr_2next, hrk_pos]⟩
      a1_t (by rw [hi_mid_eq_one]; exact ha1_Γ) (by rw [hi_mid_eq_one]; exact ha1_H)
      (by rw [ha1_π]; simp; positivity) (by rw [ha1_log]; exact hwtest_in_next)
    rwa [ha1_log] at h1
  have hov_agree : EqOn Ψ' st.Ψ (cm1PropIII11FullSector r_n r_hi θ_k ∩ cm1PropIII11FullSector r_n r_hi θ_n) := by
    have hconv := (cm1_propIII11_fullSector_convex r_n r_hi θ_k).inter (cm1_propIII11_fullSector_convex r_n r_hi θ_n)
    have hsub_prev : cm1PropIII11FullSector r_n r_hi θ_k ∩ cm1PropIII11FullSector r_n r_hi θ_n ⊆
        cm1PropIII11FullSector r_k r_hi θ_k := fun w hw =>
      ⟨(Real.log_lt_log hrk_pos (by dsimp only [r_n]; linarith only [hrk_pos])).trans hw.1.1, hw.1.2.1, hw.1.2.2.1, hw.1.2.2.2⟩
    have hwtest_ov : w_test ∈ cm1PropIII11FullSector r_n r_hi θ_k ∩ cm1PropIII11FullSector r_n r_hi θ_n :=
      ⟨⟨hwtest_in_next.1, hwtest_in_next.2.1, hwtest_in_prev.2.2.1, hwtest_in_prev.2.2.2⟩, hwtest_in_next⟩
    exact cm1_propIII11_sector_lifts_agree regular hconv.isPreconnected
      (hΨ'_c.mono inter_subset_right) (st.hΨ_cont.mono hsub_prev)
      (fun w hw => ⟨(hΨ'_p w hw.2).2.1, (hΨ'_p w hw.2).2.2.2.2⟩)
      (fun w hw => (st.hΨ_prop w (hsub_prev hw)).2.1) hwtest_ov hΨ'_agree_test
  -- 7. Package the next `CM1PropIII11SectorState`!
  have hΓ_near' : ∀ q ∈ Γ_arr i_bot ∪ Γ_arr i_mid ∪ Γ_arr i_top,
      ∃ ρ ∈ Icc (0 : ℝ) (1.09 * r_hi), ‖spatialGraphProjection 0 1 (Y q) - (ρ : ℂ) * Complex.exp ((θ_n : ℂ) * I)‖ ≤ 1.5 * s_n := by
    have htube_near : ∀ (i : Fin 3), ∀ q ∈ Γ_arr i,
        ∃ ρ ∈ Icc (0 : ℝ) (1.09 * r_hi), ‖spatialGraphProjection 0 1 (Y q) - (ρ : ℂ) * Complex.exp ((θ_n : ℂ) * I)‖ ≤ 1.5 * s_n := by
      rintro i _ ⟨x, hx, rfl⟩
      refine cm1_stepadv_tube_near hrk_pos hr_2next ?_
      fin_cases i
      · obtain ⟨t, rfl⟩ := hx; exact hνb_tube t
      · obtain ⟨t, rfl⟩ := hx; exact hνm_tube t
      · obtain ⟨t, rfl⟩ := hx; exact hνt_tube t
    intro q hq
    rcases hq with (h | h) | h
    · exact htube_near i_bot q h
    · exact htube_near i_mid q h
    · exact htube_near i_top q h
  have hcore_of : ∀ i : Fin 3, ∃ b ∈ Γ_arr i,
      b ∈ connectedComponentIn (U_loc ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (0 : 𝔼) (2.5 * s_n)) pstar := fun i => by
    fin_cases i
    · exact ⟨a_b'.1, ⟨a_b', ⟨0, ν_bot'.source⟩, rfl⟩, hab'_Oc⟩
    · exact ⟨a_m'.1, ⟨a_m', ⟨0, ν_mid'.source⟩, rfl⟩, ham'_Oc⟩
    · exact ⟨a_t'.1, ⟨a_t', ⟨0, ν_top'.source⟩, rfl⟩, hat'_Oc⟩
  exact ⟨{
    Ψ := Ψ', u := u', Γ_bot := Γ_arr i_bot, Γ_mid := Γ_arr i_mid, Γ_top := Γ_arr i_top
    hΓ_bot_sub := hΓ_sub i_bot, hΓ_mid_sub := hΓ_sub i_mid, hΓ_top_sub := hΓ_sub i_top
    hΓ_bot_tight := hΓ_tight i_bot, hΓ_mid_tight := hΓ_tight i_mid, hΓ_top_tight := hΓ_tight i_top
    hΓ_bot_core := hcore_of i_bot, hΓ_mid_core := hcore_of i_mid, hΓ_top_core := hcore_of i_top
    hΓ_near := hΓ_near', hΨ_cont := hΨ'_c, hΨ_prop := hΨ'_p
    hslice := cm1_stepadv_hslice hrk_pos hr_2next hΓ_span hΨ'_mid hslice' }, hov_agree⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_propIII11_sector_advance
