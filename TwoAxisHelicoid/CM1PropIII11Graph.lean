import TwoAxisHelicoid.CM1PropIII11GraphGlue

/-!
# CM I Proposition III.1.1 — Stage 3B-3: Full Sector Graph Extension

Chains `cm1_propIII11_sector_local_data` and `cm1_propIII11_sector_step_glue`
(`TwoAxisHelicoid.CM1PropIII11GraphGlue`) across `r_j = (1.04)^j * r_lo` (`r_lo = 200 * s_in`) to produce
a single smooth minimal graph `(Ψ, u)` on `cm1PropIII11FullSector r_lo r_hi θ_c` anchored on the
middle curve `Γ i_mid` with canonical barrier sandwiches at every radius `r ∈ [1.02 r_lo, 0.98 r_hi]`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Function Topology Metric InnerProductSpace Manifold
open scoped Topology ContDiff Manifold RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-- **Full sector graph extension**: given three `s_in / 4`-tight curves `Γ : Fin 3 → Set M` in
pairwise distinct components of `H_c = {q ∈ U_loc | s_in < Re(e^{-i θ_c} π(Y q))}` spanning
`[0.25 * r_lo, 1.08 * r_hi]` within `1.5 * s_in` of the ray `θ_c` (`r_lo = 200 * s_in`,
`r_hi ≤ 0.18 * R_loc`) and connecting to a common core point inside `ball 0 (2.5 * s_in)`,
canonically orders the three curves as `(i_bot, i_mid, i_top)` and produces a smooth minimal graph
`(Ψ, u)` on `cm1PropIII11FullSector r_lo r_hi θ_c` anchored on `Γ i_mid`. -/
theorem cm1_propIII11_sector_graph_extension
    {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (embedded : IsClosedEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {R_loc : ℝ} (hR_loc : 0 < R_loc)
    {U_loc : Set M} {p_loc : M} (hUloc_open : IsOpen U_loc) (hploc_mem : p_loc ∈ U_loc)
    (D_loc : closedBall (0 : ℂ) 1 ≃ₜ closure U_loc)
    (hDloc : ∀ z : closedBall (0 : ℂ) 1, z.1 ∈ ball (0 : ℂ) 1 ↔ (D_loc z).1 ∈ U_loc)
    (hUloc_maps : MapsTo (coordinateToEuclidean ∘ Y) U_loc (ball (0 : 𝔼) R_loc))
    (hUloc_fr : ∀ q ∈ frontier U_loc, coordinateToEuclidean (Y q) ∈ sphere (0 : 𝔼) R_loc)
    (htransv_loc : ∀ q : M, dist (coordinateToEuclidean (Y q)) (0 : 𝔼) = R_loc → ∃ a : M,
      q ∈ (chartAt ℂ a).source ∧ ∃ v : ℂ,
        ⟪coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ a).symm) ((chartAt ℂ a) q) v),
          (0 : 𝔼) - coordinateToEuclidean (Y q)⟫ ≠ 0)
    {s_in r_lo r_hi h_slab θ_c : ℝ} (hs_pos : 0 < s_in)
    (hr_lo_ge : 200 * s_in ≤ r_lo) (hr_lt : r_lo < r_hi) (hr_hi_le : r_hi ≤ 0.18 * R_loc)
    (hh_le : h_slab ≤ cm1PropIII11SepSlabRatio * (0.42 * r_lo))
    (hUloc_slab : ∀ q ∈ closure U_loc, |Y q 2| ≤ h_slab)
    (p : Fin 3 → M) (Γ : Fin 3 → Set M)
    (hp_H : ∀ i : Fin 3, p i ∈ {q ∈ U_loc | s_in < (Complex.exp (-((θ_c : ℂ) * I)) * spatialGraphProjection 0 1 (Y q)).re})
    (hp_sep : ∀ i j : Fin 3, i ≠ j →
      p j ∉ connectedComponentIn {q ∈ U_loc | s_in < (Complex.exp (-((θ_c : ℂ) * I)) * spatialGraphProjection 0 1 (Y q)).re} (p i))
    (hΓ_sub : ∀ i : Fin 3, Γ i ⊆ U_loc)
    (hΓ_tight : ∀ i : Fin 3, catenoid_monotone_tight (coordinateToEuclidean ∘ Y) (Γ i) (s_in / 4))
    (hΓ_span : ∀ i : Fin 3, ∀ ρ ∈ Icc (0.25 * r_lo) (1.08 * r_hi),
      ∃ a ∈ Γ i, a ∈ connectedComponentIn {q ∈ U_loc | s_in < (Complex.exp (-((θ_c : ℂ) * I)) * spatialGraphProjection 0 1 (Y q)).re} (p i) ∧
        ‖spatialGraphProjection 0 1 (Y a) - (ρ : ℂ) * Complex.exp ((θ_c : ℂ) * I)‖ ≤ 1.5 * s_in)
    (hΓ_core : ∃ p_core ∈ U_loc, ∀ i : Fin 3, ∃ b ∈ Γ i,
      b ∈ connectedComponentIn (U_loc ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (0 : 𝔼) (2.5 * s_in)) p_core) :
    let H_c := {q ∈ U_loc | s_in < (Complex.exp (-((θ_c : ℂ) * I)) * spatialGraphProjection 0 1 (Y q)).re}
    ∃ (i_bot i_mid i_top : Fin 3) (Ψ : ℂ → M) (u : ℂ → ℝ),
      i_bot ≠ i_mid ∧ i_bot ≠ i_top ∧ i_mid ≠ i_top ∧
      ContinuousOn Ψ (cm1PropIII11FullSector r_lo r_hi θ_c) ∧
      (∀ w ∈ cm1PropIII11FullSector r_lo r_hi θ_c,
        Ψ w ∈ U_loc ∧ Y (Ψ w) = logarithmicGraph u w ∧ ContDiffAt ℝ ∞ u w ∧ |u w| ≤ h_slab ∧
        Injective (fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y) ∘ (chartAt ℂ (Ψ w)).symm) ((chartAt ℂ (Ψ w)) (Ψ w)))) ∧
      (∀ r ∈ Icc r_lo r_hi, ∀ a ∈ Γ i_mid, a ∈ connectedComponentIn H_c (p i_mid) →
        ‖spatialGraphProjection 0 1 (Y a) - (r : ℂ) * Complex.exp ((θ_c : ℂ) * I)‖ ≤ 1.5 * s_in →
        cm1PropIII11SectorLog θ_c (spatialGraphProjection 0 1 (Y a)) ∈ cm1PropIII11FullSector r_lo r_hi θ_c →
        Ψ (cm1PropIII11SectorLog θ_c (spatialGraphProjection 0 1 (Y a))) = a) ∧
      (∀ r ∈ Icc (1.02 * r_lo) (0.98 * r_hi),
        ∃ v_lo v_hi : ℂ → ℝ,
          ContDiffOn ℝ ∞ v_lo (ball ((r : ℂ) * Complex.exp ((θ_c : ℂ) * I)) (0.85 * (0.95 * r))) ∧
          ContDiffOn ℝ ∞ v_hi (ball ((r : ℂ) * Complex.exp ((θ_c : ℂ) * I)) (0.85 * (0.95 * r))) ∧
          (∀ q ∈ U_loc, spatialGraphProjection 0 1 (Y q) ∈ ball ((r : ℂ) * Complex.exp ((θ_c : ℂ) * I)) (0.85 * (0.95 * r)) →
            Y q 2 ≠ v_lo (spatialGraphProjection 0 1 (Y q)) ∧ Y q 2 ≠ v_hi (spatialGraphProjection 0 1 (Y q))) ∧
          (∀ a ∈ Γ i_bot, a ∈ connectedComponentIn H_c (p i_bot) →
            ‖spatialGraphProjection 0 1 (Y a) - (r : ℂ) * Complex.exp ((θ_c : ℂ) * I)‖ ≤ 1.5 * s_in →
            Y a 2 < v_lo (spatialGraphProjection 0 1 (Y a))) ∧
          (v_lo ((r : ℂ) * Complex.exp ((θ_c : ℂ) * I)) < u ((Real.log r : ℂ) + (θ_c : ℂ) * I) ∧
           u ((Real.log r : ℂ) + (θ_c : ℂ) * I) < v_hi ((r : ℂ) * Complex.exp ((θ_c : ℂ) * I))) ∧
          (∀ a ∈ Γ i_top, a ∈ connectedComponentIn H_c (p i_top) →
            ‖spatialGraphProjection 0 1 (Y a) - (r : ℂ) * Complex.exp ((θ_c : ℂ) * I)‖ ≤ 1.5 * s_in →
            v_hi (spatialGraphProjection 0 1 (Y a)) < Y a 2)) := by
  classical
  intro H_c
  have hr_lo_pos : 0 < r_lo := by linarith only [hs_pos, hr_lo_ge]
  have hr_hi_pos : 0 < r_hi := hr_lo_pos.trans hr_lt
  have contY : Continuous Y := embedded.continuous
  let X : M → 𝔼 := coordinateToEuclidean ∘ Y
  have hclU_comp : IsCompact (closure U_loc) := by
    have h1 : IsCompact (univ : Set (closedBall (0 : ℂ) 1)) :=
      (isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)).isCompact_univ
    have hEq : closure U_loc = (Subtype.val : closure U_loc → M) '' (D_loc '' univ) := by
      rw [Set.image_univ, D_loc.surjective.range_eq]; simp
    rw [hEq]; exact (h1.image D_loc.continuous).image continuous_subtype_val
  have hCge1 : (1 : ℝ) ≤ universalStableCurvatureConstant := universalStableCurvatureConstant_ge_one
  have hh_tiny : h_slab ≤ r_lo / 10 ^ 13 := by
    have hrat : cm1PropIII11SepSlabRatio ≤ 1 / 10 ^ 13 := by
      unfold cm1PropIII11SepSlabRatio
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith only [hCge1])
    have h1 : h_slab ≤ (1 / 10 ^ 13) * (0.42 * r_lo) := hh_le.trans (mul_le_mul_of_nonneg_right hrat (by positivity))
    linarith only [h1, hr_lo_pos]
  let cRay : ℝ → Fin 3 → ℝ := fun ρ => ![ρ * Real.cos θ_c, ρ * Real.sin θ_c, 0]
  have hπcRay : ∀ ρ : ℝ, spatialGraphProjection 0 1 (cRay ρ) = (ρ : ℂ) * Complex.exp ((θ_c : ℂ) * I) := fun ρ => by
    apply Complex.ext
    · change ρ * Real.cos θ_c = _; simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    · change ρ * Real.sin θ_c = _; simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hdist_X_le : ∀ (q : M) (ρ : ℝ), q ∈ U_loc →
      dist (X q) (coordinateToEuclidean (cRay ρ)) ≤
        ‖spatialGraphProjection 0 1 (Y q) - (ρ : ℂ) * Complex.exp ((θ_c : ℂ) * I)‖ + h_slab := fun q ρ hqU => by
    have hsq : dist (X q) (coordinateToEuclidean (cRay ρ)) ^ 2 =
        ‖spatialGraphProjection 0 1 (Y q) - (ρ : ℂ) * Complex.exp ((θ_c : ℂ) * I)‖ ^ 2 + (Y q 2) ^ 2 := by
      dsimp only [X, Function.comp_apply]
      rw [← hπcRay ρ, ← map_sub, dist_eq_norm, ← map_sub, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      change ‖Y q 0 - ρ * Real.cos θ_c‖ ^ 2 + ‖Y q 1 - ρ * Real.sin θ_c‖ ^ 2 + ‖Y q 2 - 0‖ ^ 2 =
        (Y q 0 - ρ * Real.cos θ_c) * (Y q 0 - ρ * Real.cos θ_c) +
        (Y q 1 - ρ * Real.sin θ_c) * (Y q 1 - ρ * Real.sin θ_c) + (Y q 2) ^ 2
      simp only [sub_zero, Real.norm_eq_abs, sq_abs]; ring
    have hz : (Y q 2) ^ 2 ≤ h_slab ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hUloc_slab q (subset_closure hqU)) 2
    have hh0 : 0 ≤ h_slab := (abs_nonneg _).trans (hUloc_slab q (subset_closure hqU))
    nlinarith only [hsq, hz, hh0, dist_nonneg (x := X q) (y := coordinateToEuclidean (cRay ρ)),
      norm_nonneg (spatialGraphProjection 0 1 (Y q) - (ρ : ℂ) * Complex.exp ((θ_c : ℂ) * I))]
  let pt : Fin 3 → ℝ → M := fun i ρ =>
    if h : ρ ∈ Icc (0.25 * r_lo) (1.08 * r_hi) then Classical.choose (hΓ_span i ρ h) else p i
  have hpt_spec : ∀ i : Fin 3, ∀ ρ ∈ Icc (0.25 * r_lo) (1.08 * r_hi),
      pt i ρ ∈ Γ i ∧ pt i ρ ∈ connectedComponentIn H_c (p i) ∧
      ‖spatialGraphProjection 0 1 (Y (pt i ρ)) - (ρ : ℂ) * Complex.exp ((θ_c : ℂ) * I)‖ ≤ 1.5 * s_in := fun i ρ hρ => by
    simpa only [pt, dite_eq_left hρ] using Classical.choose_spec (hΓ_span i ρ hρ)
  have hlocal_data := fun (r : ℝ) (hrI : r ∈ Icc r_lo (1.05 * r_hi)) =>
    cm1_propIII11_sector_local_data embedded regular minimal hR_loc hUloc_open hploc_mem
      D_loc hDloc hUloc_maps hUloc_fr htransv_loc hs_pos hr_lo_ge hr_lt hr_hi_le hh_le hUloc_slab
      p Γ pt hp_H hp_sep hΓ_sub hΓ_tight hpt_spec hΓ_core (r := r) hrI
  let rSeq : ℕ → ℝ := fun k => min ((1.04 : ℝ) ^ k * r_lo) r_hi
  have hrSeq_0 : rSeq 0 = r_lo := by simp [rSeq, min_eq_left hr_lt.le]
  have hrSeq_in : ∀ k : ℕ, rSeq k ∈ Icc r_lo (1.05 * r_hi) := fun k => by
    have h1 : (1 : ℝ) ≤ (1.04 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    exact ⟨le_min (by nlinarith only [h1, hr_lo_pos]) hr_lt.le, (min_le_right _ _).trans (by linarith only [hr_hi_pos])⟩
  have hrSeq_mono : ∀ k : ℕ, rSeq k ≤ rSeq (k + 1) ∧ rSeq (k + 1) ≤ 1.04 * rSeq k := fun k => by
    have hp : 0 < (1.04 : ℝ) ^ k * r_lo := by positivity
    refine ⟨le_min (le_trans (min_le_left _ _) (by rw [pow_succ]; nlinarith only [hp])) (min_le_right _ _), ?_⟩
    rcases le_total ((1.04 : ℝ) ^ k * r_lo) r_hi with h | h
    · dsimp only [rSeq]; rw [min_eq_left h]; exact (min_le_left _ _).trans (by rw [pow_succ]; linarith)
    · dsimp only [rSeq]; rw [min_eq_right h]; exact (min_le_right _ _).trans (by linarith only [hr_hi_pos])
  obtain ⟨i_bot, i_mid, i_top, v0_lo, v0_hi, Ψ₀, u₀, hi_bm, hi_bt, hi_mt, hv0l_s, hv0h_s, hv0l_g, hv0h_g, hv0_m,
      h0b, h0m1, h0m2, h0t, hΨ0_c, hΨ0_s, hΨ0_p⟩ := hlocal_data (rSeq 0) (hrSeq_in 0)
  have hchain : ∀ k : ℕ, ∃ (Ψ_k : ℂ → M) (u_k : ℂ → ℝ),
      ContinuousOn Ψ_k (cm1PropIII11FullSector r_lo (1.09 * rSeq k) θ_c) ∧
      (∀ w ∈ cm1PropIII11FullSector r_lo (1.09 * rSeq k) θ_c,
        Ψ_k w ∈ U_loc ∧ Y (Ψ_k w) = logarithmicGraph u_k w ∧ ContDiffAt ℝ ∞ u_k w ∧ |u_k w| ≤ h_slab ∧
        Injective (fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y) ∘ (chartAt ℂ (Ψ_k w)).symm) ((chartAt ℂ (Ψ_k w)) (Ψ_k w)))) ∧
      (∀ j ≤ k, ∃ (v_lo v_hi : ℂ → ℝ) (Ψ_j : ℂ → M) (u_j : ℂ → ℝ),
        ContDiffOn ℝ ∞ v_lo (ball (spatialGraphProjection 0 1 (cRay (rSeq j))) (0.85 * (0.95 * rSeq j))) ∧
        ContDiffOn ℝ ∞ v_hi (ball (spatialGraphProjection 0 1 (cRay (rSeq j))) (0.85 * (0.95 * rSeq j))) ∧
        (∀ w ∈ ball (spatialGraphProjection 0 1 (cRay (rSeq j))) (0.85 * (0.95 * rSeq j)), ∀ u : ℂ, |fderiv ℝ v_lo w u| ≤ (1 / 1000 : ℝ) * ‖u‖) ∧
        (∀ w ∈ ball (spatialGraphProjection 0 1 (cRay (rSeq j))) (0.85 * (0.95 * rSeq j)), ∀ u : ℂ, |fderiv ℝ v_hi w u| ≤ (1 / 1000 : ℝ) * ‖u‖) ∧
        (∀ q ∈ U_loc, spatialGraphProjection 0 1 (Y q) ∈ ball (spatialGraphProjection 0 1 (cRay (rSeq j))) (0.85 * (0.95 * rSeq j)) →
          Y q 2 ≠ v_lo (spatialGraphProjection 0 1 (Y q)) ∧ Y q 2 ≠ v_hi (spatialGraphProjection 0 1 (Y q))) ∧
        Y (pt i_bot (rSeq j)) 2 < v_lo (spatialGraphProjection 0 1 (Y (pt i_bot (rSeq j)))) ∧
        v_lo (spatialGraphProjection 0 1 (Y (pt i_mid (rSeq j)))) < Y (pt i_mid (rSeq j)) 2 ∧
        Y (pt i_mid (rSeq j)) 2 < v_hi (spatialGraphProjection 0 1 (Y (pt i_mid (rSeq j)))) ∧
        v_hi (spatialGraphProjection 0 1 (Y (pt i_top (rSeq j)))) < Y (pt i_top (rSeq j)) 2 ∧
        ContinuousOn Ψ_j (cm1PropIII11LocalSector (rSeq j) θ_c) ∧
        Ψ_j (cm1PropIII11SectorLog θ_c (spatialGraphProjection 0 1 (Y (pt i_mid (rSeq j))))) = pt i_mid (rSeq j) ∧
        (∀ w ∈ cm1PropIII11LocalSector (rSeq j) θ_c, Ψ_j w ∈ U_loc ∧ Y (Ψ_j w) = logarithmicGraph u_j w ∧
          Injective (fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y) ∘ (chartAt ℂ (Ψ_j w)).symm) ((chartAt ℂ (Ψ_j w)) (Ψ_j w)))) ∧
        EqOn Ψ_k Ψ_j (cm1PropIII11FullSector r_lo (1.09 * rSeq k) θ_c ∩ cm1PropIII11LocalSector (rSeq j) θ_c)) := by
    intro k
    induction k with
    | zero =>
      have hsub0 : cm1PropIII11FullSector r_lo (1.09 * rSeq 0) θ_c ⊆ cm1PropIII11LocalSector (rSeq 0) θ_c := fun w hw => by
        rw [hrSeq_0] at hw ⊢
        exact ⟨lt_trans (Real.log_lt_log (by positivity) (by linarith only [hr_lo_pos])) hw.1,
          lt_trans hw.2.1 (Real.log_lt_log (by positivity) (by linarith only [hr_lo_pos])), hw.2.2.1, hw.2.2.2⟩
      refine ⟨Ψ₀, u₀, hΨ0_c.mono hsub0, fun w hw => ?_, fun j hj => ?_⟩
      · have hp := hΨ0_p w (hsub0 hw)
        have hu_le : |u₀ w| ≤ h_slab := by
          have hY2 : Y (Ψ₀ w) 2 = u₀ w := by rw [hp.2.1]; rfl
          rw [← hY2]; exact hUloc_slab (Ψ₀ w) (subset_closure hp.1)
        exact ⟨hp.1, hp.2.1, hp.2.2.1, hu_le, hp.2.2.2.2.2⟩
      · have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj; subst hj0
        exact ⟨v0_lo, v0_hi, Ψ₀, u₀, hv0l_s, hv0h_s, hv0l_g, hv0h_g, hv0_m, h0b, h0m1, h0m2, h0t, hΨ0_c, hΨ0_s,
          fun w hw => ⟨(hΨ0_p w hw).1, (hΨ0_p w hw).2.1, (hΨ0_p w hw).2.2.2.2.2⟩, fun _ _ => rfl⟩
    | succ k ih =>
      obtain ⟨Ψ_k, u_k, hΨk_c, hΨk_p, hloc_le⟩ := ih
      obtain ⟨vk_lo, vk_hi, Ψ_rk, u_rk, hvkl_s, hvkh_s, hvkl_g, hvkh_g, hvk_m, hkb, hkm1, hkm2, hkt,
          hΨrk_c, hΨrk_s, hΨrk_p, hΨk_eq_rk⟩ := hloc_le k le_rfl
      obtain ⟨j_b, j_m, j_t, vn_lo, vn_hi, Ψ_n, u_n, hj_bm, hj_bt, hj_mt, hvnl_s, hvnh_s, hvnl_g, hvnh_g, hvn_m,
          hnb, hnm1, hnm2, hnt, hΨn_c, hΨn_s, hΨn_p⟩ := hlocal_data (rSeq (k + 1)) (hrSeq_in (k + 1))
      obtain ⟨rfl, rfl, rfl, hrk_eq_n⟩ :=
        cm1_propIII11_sector_step_glue embedded regular minimal hR_loc hUloc_open hclU_comp hUloc_fr
          hs_pos hr_lo_ge hr_lt hr_hi_le hh_le hUloc_slab Γ pt hΓ_sub hΓ_tight
          (fun i ρ hρ => ⟨(hpt_spec i ρ hρ).1, (hpt_spec i ρ hρ).2.2⟩)
          (hrSeq_in k) (hrSeq_in (k + 1)) (hrSeq_mono k).1 (hrSeq_mono k).2
          hi_bm hi_bt hi_mt hj_bm hj_bt hj_mt hvkl_s hvkh_s hvkl_g hvkh_g hvk_m hvnl_s hvnh_s hvnl_g hvnh_g hvn_m
          hkb hkm1 hkm2 hkt hnb hnm1 hnm2 hnt hΨrk_c hΨrk_s hΨrk_p hΨn_c hΨn_s
          (fun w hw => ⟨(hΨn_p w hw).1, (hΨn_p w hw).2.1⟩)
      let S_k := cm1PropIII11FullSector r_lo (1.09 * rSeq k) θ_c
      let S_n := cm1PropIII11FullSector r_lo (1.09 * rSeq (k + 1)) θ_c
      let A_n := cm1PropIII11LocalSector (rSeq (k + 1)) θ_c
      have hrk_pos : 0 < rSeq k := lt_of_lt_of_le hr_lo_pos (hrSeq_in k).1
      have hrn_pos : 0 < rSeq (k + 1) := lt_of_lt_of_le hr_lo_pos (hrSeq_in (k + 1)).1
      have hSn_sub : S_n ⊆ S_k ∪ A_n := fun w hw => by
        by_cases hlt : w.re < Real.log (1.09 * rSeq k)
        · exact Or.inl ⟨hw.1, hlt, hw.2.2.1, hw.2.2.2⟩
        · push Not at hlt
          exact Or.inr ⟨lt_of_lt_of_le (Real.log_lt_log (by positivity) (by linarith only [(hrSeq_mono k).2, hrk_pos])) hlt,
            lt_trans hw.2.1 (Real.log_lt_log (by positivity) (by linarith only [hrn_pos])), hw.2.2.1, hw.2.2.2⟩
      have hSk_inter_An : S_k ∩ A_n ⊆ cm1PropIII11LocalSector (rSeq k) θ_c := fun w hw =>
        ⟨lt_of_le_of_lt (Real.log_le_log (by positivity) (by linarith only [(hrSeq_mono k).1])) hw.2.1,
         lt_trans hw.1.2.1 (Real.log_lt_log (by positivity) (by linarith only [hrk_pos])), hw.1.2.2.1, hw.1.2.2.2⟩
      have hagree : EqOn Ψ_k Ψ_n (S_k ∩ A_n) := fun w hw =>
        (hΨk_eq_rk ⟨hw.1, hSk_inter_An hw⟩).trans (hrk_eq_n ⟨hSk_inter_An hw, hw.2⟩)
      let Ψ_next : ℂ → M := fun w => if w ∈ S_k then Ψ_k w else Ψ_n w
      let u_next : ℂ → ℝ := fun w => Y (Ψ_next w) 2
      have hΨnext_Sk : EqOn Ψ_next Ψ_k S_k := fun w hw => by dsimp only [Ψ_next]; split_ifs; rfl
      have hΨnext_An : EqOn Ψ_next Ψ_n A_n := fun w hw => by
        dsimp only [Ψ_next]; split_ifs with h1
        · exact hagree ⟨h1, hw⟩
        · rfl
      have hSk_open : IsOpen S_k := cm1_propIII11_fullSector_open r_lo (1.09 * rSeq k) θ_c
      have hAn_open : IsOpen A_n := cm1_propIII11_localSector_open (rSeq (k + 1)) θ_c
      have hΨnext_c : ContinuousOn Ψ_next S_n := fun w hw => by
        rcases hSn_sub hw with h1 | h2
        · exact ((hΨk_c.continuousAt (hSk_open.mem_nhds h1)).congr
            (Filter.eventually_of_mem (hSk_open.mem_nhds h1) fun z hz => (hΨnext_Sk hz).symm)).continuousWithinAt
        · exact ((hΨn_c.continuousAt (hAn_open.mem_nhds h2)).congr
            (Filter.eventually_of_mem (hAn_open.mem_nhds h2) fun z hz => (hΨnext_An hz).symm)).continuousWithinAt
      have hΨnext_p : ∀ w ∈ S_n, Ψ_next w ∈ U_loc ∧ Y (Ψ_next w) = logarithmicGraph u_next w ∧
          ContDiffAt ℝ ∞ u_next w ∧ |u_next w| ≤ h_slab ∧
          Injective (fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y) ∘ (chartAt ℂ (Ψ_next w)).symm) ((chartAt ℂ (Ψ_next w)) (Ψ_next w))) := by
        intro w hw
        rcases hSn_sub hw with h1 | h2
        · have hp := hΨk_p w h1
          have heq : Ψ_next w = Ψ_k w := hΨnext_Sk h1
          have huev : u_next =ᶠ[𝓝 w] u_k := Filter.eventually_of_mem (hSk_open.mem_nhds h1) fun z hz => by
            dsimp only [u_next]; rw [hΨnext_Sk hz, (hΨk_p z hz).2.1]; rfl
          have hu_eq : u_next w = u_k w := huev.self_of_nhds
          refine ⟨heq ▸ hp.1, ?_, hp.2.2.1.congr_of_eventuallyEq huev, hu_eq ▸ hp.2.2.2.1, heq ▸ hp.2.2.2.2⟩
          rw [heq, hp.2.1]; simp only [logarithmicGraph, hu_eq]
        · have hp := hΨn_p w h2
          have heq : Ψ_next w = Ψ_n w := hΨnext_An h2
          have huev : u_next =ᶠ[𝓝 w] u_n := Filter.eventually_of_mem (hAn_open.mem_nhds h2) fun z hz => by
            dsimp only [u_next]; rw [hΨnext_An hz, (hΨn_p z hz).2.1]; rfl
          have hu_eq : u_next w = u_n w := huev.self_of_nhds
          have hule : |u_next w| ≤ h_slab := hUloc_slab (Ψ_next w) (subset_closure (heq ▸ hp.1))
          refine ⟨heq ▸ hp.1, ?_, hp.2.2.1.congr_of_eventuallyEq huev, hule, heq ▸ hp.2.2.2.2.2⟩
          rw [heq, hp.2.1]; simp only [logarithmicGraph, hu_eq]
      refine ⟨Ψ_next, u_next, hΨnext_c, hΨnext_p, fun j hj => ?_⟩
      rcases Nat.of_le_succ hj with hjk | rfl
      · obtain ⟨vj_lo, vj_hi, Ψ_j, u_j, hvjl_s, hvjh_s, hvjl_g, hvjh_g, hvj_m, hjb, hjm1, hjm2, hjt,
            hΨj_c, hΨj_s, hΨj_p, hΨk_eq_j⟩ := hloc_le j hjk
        refine ⟨vj_lo, vj_hi, Ψ_j, u_j, hvjl_s, hvjh_s, hvjl_g, hvjh_g, hvj_m, hjb, hjm1, hjm2, hjt,
          hΨj_c, hΨj_s, hΨj_p, fun w hw => ?_⟩
        have hrj_pos : 0 < rSeq j := lt_of_lt_of_le hr_lo_pos (hrSeq_in j).1
        have hrj_le_k : rSeq j ≤ rSeq k := by
          have hmono_all : ∀ a b : ℕ, a ≤ b → rSeq a ≤ rSeq b := fun a b hab => by
            induction hab with
            | refl => exact le_rfl
            | @step m _ ih' => exact ih'.trans (hrSeq_mono m).1
          exact hmono_all j k hjk
        let w₀ : ℂ := (Real.log (1.05 * rSeq j) : ℂ) + (θ_c : ℂ) * I
        have hw0_Sk : w₀ ∈ S_k := ⟨by simp [w₀]; exact Real.log_lt_log hr_lo_pos (by linarith only [(hrSeq_in j).1, hrj_pos]),
          by simp [w₀]; exact Real.log_lt_log (by positivity) (by linarith only [hrj_le_k, hrj_pos]),
          by simp [w₀]; linarith only [Real.pi_pos], by simp [w₀]; linarith only [Real.pi_pos]⟩
        have hw0_Sn : w₀ ∈ S_n := ⟨hw0_Sk.1, lt_of_lt_of_le hw0_Sk.2.1 (Real.log_le_log (by positivity) (by linarith only [(hrSeq_mono k).1])),
          hw0_Sk.2.2.1, hw0_Sk.2.2.2⟩
        have hw0_Aj : w₀ ∈ cm1PropIII11LocalSector (rSeq j) θ_c :=
          ⟨by simp [w₀]; exact Real.log_lt_log (by positivity) (by linarith only [hrj_pos]),
           by simp [w₀]; exact Real.log_lt_log (by positivity) (by linarith only [hrj_pos]),
           by simp [w₀]; linarith only [Real.pi_pos], by simp [w₀]; linarith only [Real.pi_pos]⟩
        have hEq : EqOn Ψ_next Ψ_j (cm1PropIII11FullSector r_lo (1.09 * rSeq (k + 1)) θ_c ∩
            cm1PropIII11LocalSector (rSeq j) θ_c) :=
          @lift_eqOn_of_isPreconnected _ _ _ _ _ (spatialGraphProjection 0 1 ∘ Y) _
            ((cm1_propIII11_fullSector_convex r_lo (1.09 * rSeq (k + 1)) θ_c).inter
              (cm1_propIII11_localSector_convex (rSeq j) θ_c)).isPreconnected Ψ_next Ψ_j
            (hΨnext_c.mono inter_subset_left) (hΨj_c.mono inter_subset_right)
            (fun z hz => by
              have h1 := (hΨnext_p z hz.1).2.1; have h2 := (hΨj_p z hz.2).2.1
              change spatialGraphProjection 0 1 (Y (Ψ_next z)) = spatialGraphProjection 0 1 (Y (Ψ_j z))
              rw [h1, h2]; apply Complex.ext <;> simp [spatialGraphProjection, Complex.equivRealProdCLM_symm_apply, logarithmicGraph])
            (fun z hz => cm1_propIII11_local_proj_injOn regular (hΨnext_p z hz.1).2.2.2.2)
            w₀ ⟨hw0_Sn, hw0_Aj⟩ ((hΨnext_Sk hw0_Sk).trans (hΨk_eq_j ⟨hw0_Sk, hw0_Aj⟩))
        exact hEq hw
      · exact ⟨vn_lo, vn_hi, Ψ_n, u_n, hvnl_s, hvnh_s, hvnl_g, hvnh_g, hvn_m, hnb, hnm1, hnm2, hnt,
          hΨn_c, hΨn_s, fun w hw => ⟨(hΨn_p w hw).1, (hΨn_p w hw).2.1, (hΨn_p w hw).2.2.2.2.2⟩,
          fun w hw => hΨnext_An hw.2⟩
  have hpow_ge : ∀ n : ℕ, 1 + (n : ℝ) * 0.04 ≤ (1.04 : ℝ) ^ n := fun n => by
    induction n with
    | zero => norm_num
    | succ n ih => rw [pow_succ, Nat.cast_succ]; nlinarith only [ih]
  obtain ⟨N, hN_nat⟩ := exists_nat_gt ((r_hi / r_lo) / 0.04)
  have hN : r_hi / r_lo < (1.04 : ℝ) ^ N := by
    have h1 := hpow_ge N
    have h2 : r_hi / r_lo < (N : ℝ) * 0.04 := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 0.04)).mp hN_nat
    linarith only [h1, h2]
  have hrN_eq : rSeq N = r_hi := min_eq_right ((div_lt_iff₀ hr_lo_pos).mp hN).le
  obtain ⟨Ψ_fin, u_fin, hΨfin_c, hΨfin_p, hloc_all⟩ := hchain N
  have hFull_sub : cm1PropIII11FullSector r_lo r_hi θ_c ⊆ cm1PropIII11FullSector r_lo (1.09 * rSeq N) θ_c := fun w hw => by
    rw [hrN_eq]
    exact ⟨hw.1, lt_trans hw.2.1 (Real.log_lt_log hr_hi_pos (by linarith only [hr_hi_pos])), hw.2.2.1, hw.2.2.2⟩
  have hmatch_r : ∀ r ∈ Icc r_lo r_hi,
      ∃ (v_lo v_hi : ℂ → ℝ) (Ψ_r : ℂ → M) (u_r : ℂ → ℝ),
        ContDiffOn ℝ ∞ v_lo (ball (spatialGraphProjection 0 1 (cRay r)) (0.85 * (0.95 * r))) ∧
        ContDiffOn ℝ ∞ v_hi (ball (spatialGraphProjection 0 1 (cRay r)) (0.85 * (0.95 * r))) ∧
        (∀ q ∈ U_loc, spatialGraphProjection 0 1 (Y q) ∈ ball (spatialGraphProjection 0 1 (cRay r)) (0.85 * (0.95 * r)) →
          Y q 2 ≠ v_lo (spatialGraphProjection 0 1 (Y q)) ∧ Y q 2 ≠ v_hi (spatialGraphProjection 0 1 (Y q))) ∧
        Y (pt i_bot r) 2 < v_lo (spatialGraphProjection 0 1 (Y (pt i_bot r))) ∧
        v_lo (spatialGraphProjection 0 1 (Y (pt i_mid r))) < Y (pt i_mid r) 2 ∧
        Y (pt i_mid r) 2 < v_hi (spatialGraphProjection 0 1 (Y (pt i_mid r))) ∧
        v_hi (spatialGraphProjection 0 1 (Y (pt i_top r))) < Y (pt i_top r) 2 ∧
        ContinuousOn Ψ_r (cm1PropIII11LocalSector r θ_c) ∧
        Ψ_r (cm1PropIII11SectorLog θ_c (spatialGraphProjection 0 1 (Y (pt i_mid r)))) = pt i_mid r ∧
        (∀ w ∈ cm1PropIII11LocalSector r θ_c, Ψ_r w ∈ U_loc ∧ Y (Ψ_r w) = logarithmicGraph u_r w ∧
          v_lo (Complex.exp w) < u_r w ∧ u_r w < v_hi (Complex.exp w) ∧
          Injective (fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y) ∘ (chartAt ℂ (Ψ_r w)).symm) ((chartAt ℂ (Ψ_r w)) (Ψ_r w)))) ∧
        EqOn Ψ_fin Ψ_r (cm1PropIII11FullSector r_lo r_hi θ_c ∩ cm1PropIII11LocalSector r θ_c) := by
    intro r ⟨hr_ge, hr_le⟩
    have hex_m : ∃ m ≤ N, rSeq m ≤ r ∧ r ≤ 1.04 * rSeq m := by
      let S_m : Finset ℕ := (Finset.range (N + 1)).filter (fun k => rSeq k ≤ r)
      have hne : S_m.Nonempty :=
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ N), hrSeq_0.symm ▸ hr_ge⟩⟩
      let m := S_m.max' hne
      have hm_mem := Finset.mem_filter.mp (Finset.max'_mem S_m hne)
      have hm_le : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm_mem.1)
      refine ⟨m, hm_le, hm_mem.2, ?_⟩
      by_cases hlt : m < N
      · have hgt : r < rSeq (m + 1) := by
          by_contra hle; push Not at hle
          have hmem' : m + 1 ∈ S_m :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_lt_succ hlt), hle⟩
          have := Finset.le_max' S_m (m + 1) hmem'; omega
        exact hgt.le.trans (hrSeq_mono m).2
      · have hEq : m = N := le_antisymm hm_le (not_lt.mp hlt)
        rw [hEq, hrN_eq]; linarith only [hr_le, hr_hi_pos]
    obtain ⟨m, hmN, hrm_le, hr_le_104⟩ := hex_m
    obtain ⟨vm_lo, vm_hi, Ψ_m, u_m, hvml_s, hvmh_s, hvml_g, hvmh_g, hvm_m, hmb, hmm1, hmm2, hmt,
        hΨm_c, hΨm_s, hΨm_p, hΨfin_eq_m⟩ := hloc_all m hmN
    have hrI : r ∈ Icc r_lo (1.05 * r_hi) := ⟨hr_ge, hr_le.trans (by linarith only [hr_hi_pos])⟩
    obtain ⟨j_b, j_m, j_t, v_lo, v_hi, Ψ_r, u_r, hj_bm, hj_bt, hj_mt, hvlo_s, hvhi_s, hvlo_g, hvhi_g, hv_m,
        hjb, hjm1, hjm2, hjt, hΨr_c, hΨr_s, hΨr_p⟩ := hlocal_data r hrI
    obtain ⟨rfl, rfl, rfl, hm_eq_r⟩ :=
      cm1_propIII11_sector_step_glue embedded regular minimal hR_loc hUloc_open hclU_comp hUloc_fr
        hs_pos hr_lo_ge hr_lt hr_hi_le hh_le hUloc_slab Γ pt hΓ_sub hΓ_tight
        (fun i ρ hρ => ⟨(hpt_spec i ρ hρ).1, (hpt_spec i ρ hρ).2.2⟩)
        (hrSeq_in m) hrI hrm_le hr_le_104
        hi_bm hi_bt hi_mt hj_bm hj_bt hj_mt hvml_s hvmh_s hvml_g hvmh_g hvm_m hvlo_s hvhi_s hvlo_g hvhi_g hv_m
        hmb hmm1 hmm2 hmt hjb hjm1 hjm2 hjt hΨm_c hΨm_s hΨm_p hΨr_c hΨr_s
        (fun w hw => ⟨(hΨr_p w hw).1, (hΨr_p w hw).2.1⟩)
    refine ⟨v_lo, v_hi, Ψ_r, u_r, hvlo_s, hvhi_s, hv_m, hjb, hjm1, hjm2, hjt, hΨr_c, hΨr_s,
      fun w hw => ⟨(hΨr_p w hw).1, (hΨr_p w hw).2.1, (hΨr_p w hw).2.2.2.1, (hΨr_p w hw).2.2.2.2.1, (hΨr_p w hw).2.2.2.2.2⟩,
      fun w hw => ?_⟩
    have hr_pos : 0 < r := lt_of_lt_of_le hr_lo_pos hr_ge
    have hrm_pos : 0 < rSeq m := lt_of_lt_of_le hr_lo_pos (hrSeq_in m).1
    let ρ₀ : ℝ := max (r_lo + 0.01 * min (r_hi - r_lo) r_lo) (min (0.99 * r) (r_hi - 0.01 * min (r_hi - r_lo) r_lo))
    have hδ_pos : 0 < 0.01 * min (r_hi - r_lo) r_lo := by
      have : 0 < min (r_hi - r_lo) r_lo := lt_min (sub_pos.mpr hr_lt) hr_lo_pos; positivity
    have hδ_le1 : 0.01 * min (r_hi - r_lo) r_lo ≤ 0.01 * (r_hi - r_lo) :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
    have hδ_le2 : 0.01 * min (r_hi - r_lo) r_lo ≤ 0.01 * r_lo :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
    have hρ0_lo : r_lo < ρ₀ := lt_of_lt_of_le (by linarith only [hδ_pos]) (le_max_left _ _)
    have hρ0_hi : ρ₀ < r_hi := max_lt (by linarith only [hδ_le1, hr_lt]) (lt_of_le_of_lt (min_le_right _ _) (by linarith only [hδ_pos]))
    have hρ0_in_r : 0.90 * r < ρ₀ ∧ ρ₀ < 1.10 * r := by
      constructor
      · have hmin_le : min (0.99 * r) (r_hi - 0.01 * min (r_hi - r_lo) r_lo) ≤ ρ₀ := le_max_right _ _
        rcases le_or_gt (0.99 * r) (r_hi - 0.01 * min (r_hi - r_lo) r_lo) with h | h
        · rw [min_eq_left h] at hmin_le; linarith only [hmin_le, hr_pos]
        · rw [min_eq_right h.le] at hmin_le; linarith only [hmin_le, hr_le, hδ_le2, hr_lo_pos, hr_ge]
      · exact max_lt (by linarith only [hr_ge, hδ_le2, hr_lo_pos]) (lt_of_le_of_lt (min_le_left _ _) (by linarith only [hr_pos]))
    have hρ0_in_m : 0.90 * rSeq m < ρ₀ ∧ ρ₀ < 1.10 * rSeq m :=
      ⟨by linarith only [hρ0_in_r.1, hrm_le],
       max_lt (by linarith only [(hrSeq_in m).1, hδ_le2, hr_lo_pos]) (lt_of_le_of_lt (min_le_left _ _) (by linarith only [hr_le_104, hrm_pos]))⟩
    let w₀ : ℂ := (Real.log ρ₀ : ℂ) + (θ_c : ℂ) * I
    have hρ0_pos : 0 < ρ₀ := hr_lo_pos.trans hρ0_lo
    have hw0_F : w₀ ∈ cm1PropIII11FullSector r_lo r_hi θ_c :=
      ⟨by simp [w₀]; exact Real.log_lt_log hr_lo_pos hρ0_lo, by simp [w₀]; exact Real.log_lt_log hρ0_pos hρ0_hi,
       by simp [w₀]; linarith only [Real.pi_pos], by simp [w₀]; linarith only [Real.pi_pos]⟩
    have hw0_Ar : w₀ ∈ cm1PropIII11LocalSector r θ_c :=
      ⟨by simp [w₀]; exact Real.log_lt_log (by positivity) hρ0_in_r.1, by simp [w₀]; exact Real.log_lt_log hρ0_pos hρ0_in_r.2,
       by simp [w₀]; linarith only [Real.pi_pos], by simp [w₀]; linarith only [Real.pi_pos]⟩
    have hw0_Am : w₀ ∈ cm1PropIII11LocalSector (rSeq m) θ_c :=
      ⟨by simp [w₀]; exact Real.log_lt_log (by positivity) hρ0_in_m.1, by simp [w₀]; exact Real.log_lt_log hρ0_pos hρ0_in_m.2,
       by simp [w₀]; linarith only [Real.pi_pos], by simp [w₀]; linarith only [Real.pi_pos]⟩
    have hEq : EqOn Ψ_fin Ψ_r (cm1PropIII11FullSector r_lo r_hi θ_c ∩ cm1PropIII11LocalSector r θ_c) :=
      @lift_eqOn_of_isPreconnected _ _ _ _ _ (spatialGraphProjection 0 1 ∘ Y) _
        ((cm1_propIII11_fullSector_convex r_lo r_hi θ_c).inter (cm1_propIII11_localSector_convex r θ_c)).isPreconnected
        Ψ_fin Ψ_r ((hΨfin_c.mono hFull_sub).mono inter_subset_left) (hΨr_c.mono inter_subset_right)
        (fun z hz => by
          have h1 := (hΨfin_p z (hFull_sub hz.1)).2.1; have h2 := (hΨr_p z hz.2).2.1
          change spatialGraphProjection 0 1 (Y (Ψ_fin z)) = spatialGraphProjection 0 1 (Y (Ψ_r z))
          rw [h1, h2]; apply Complex.ext <;> simp [spatialGraphProjection, Complex.equivRealProdCLM_symm_apply, logarithmicGraph])
        (fun z hz => cm1_propIII11_local_proj_injOn regular (hΨfin_p z (hFull_sub hz.1)).2.2.2.2)
        w₀ ⟨hw0_F, hw0_Ar⟩ ((hΨfin_eq_m ⟨hFull_sub hw0_F, hw0_Am⟩).trans (hm_eq_r ⟨hw0_Am, hw0_Ar⟩))
    exact hEq hw
  refine ⟨i_bot, i_mid, i_top, Ψ_fin, u_fin, hi_bm, hi_bt, hi_mt, hΨfin_c.mono hFull_sub,
    fun w hw => hΨfin_p w (hFull_sub hw), ?_, ?_⟩
  · intro r hr a haΓ _ ha_near hwa_in
    obtain ⟨_, _, Ψ_r, u_r, _, _, _, _, _, _, _, hΨr_c, hΨr_s, hΨr_p, hΨfin_eq_r⟩ := hmatch_r r hr
    have hr_pos : 0 < r := lt_of_lt_of_le hr_lo_pos hr.1
    have hr_sp : r ∈ Icc (0.25 * r_lo) (1.08 * r_hi) := ⟨by linarith only [hr.1, hr_lo_pos], by linarith only [hr.2, hr_hi_pos]⟩
    have ha_dist_pt : dist (X a) (X (pt i_mid r)) < 0.02 * r := by
      have htri := dist_triangle (X a) (coordinateToEuclidean (cRay r)) (X (pt i_mid r))
      rw [dist_comm (coordinateToEuclidean (cRay r)) (X (pt i_mid r))] at htri
      have h1 := hdist_X_le a r (hΓ_sub i_mid haΓ)
      have h2 := hdist_X_le (pt i_mid r) r (hΓ_sub i_mid (hpt_spec i_mid r hr_sp).1)
      linarith only [htri, h1, h2, ha_near, (hpt_spec i_mid r hr_sp).2.2, hh_tiny, hr.1, hr_lo_ge, hs_pos]
    let C_a : Set M := connectedComponentIn (Γ i_mid ∩ X ⁻¹' ball (X (pt i_mid r)) (0.04 * r)) (pt i_mid r)
    have ha_Ca : a ∈ C_a := connectedComponentIn_mono _
      (inter_subset_inter_right _ (preimage_mono (ball_subset_ball (by linarith only [ha_dist_pt, hr.1, hr_lo_ge, hs_pos]))))
      (hΓ_tight i_mid (pt i_mid r) (hpt_spec i_mid r hr_sp).1 a haΓ)
    have hCa_near : ∀ q ∈ C_a, ‖spatialGraphProjection 0 1 (Y q) - (r : ℂ) * Complex.exp ((θ_c : ℂ) * I)‖ ≤ 0.08 * r := fun q hq => by
      rw [← hπcRay r, ← dist_eq_norm]
      have htri := dist_triangle (spatialGraphProjection 0 1 (Y q))
        (spatialGraphProjection 0 1 (Y (pt i_mid r))) (spatialGraphProjection 0 1 (cRay r))
      have h1 := (cm1_propIII11_proj_dist_le (Y q) (Y (pt i_mid r))).trans_lt (mem_ball.mp (connectedComponentIn_subset _ _ hq).2)
      have h2 : dist (spatialGraphProjection 0 1 (Y (pt i_mid r))) (spatialGraphProjection 0 1 (cRay r)) ≤ 1.5 * s_in := by
        rw [dist_eq_norm, hπcRay r]; exact (hpt_spec i_mid r hr_sp).2.2
      linarith only [htri, h1, h2, hr.1, hr_lo_ge, hs_pos]
    have hsp_a := cm1_propIII11_sector_log_spec hr_pos (by positivity) le_rfl (hCa_near a ha_Ca)
    have ha_in_Ar : cm1PropIII11SectorLog θ_c (spatialGraphProjection 0 1 (Y a)) ∈ cm1PropIII11LocalSector r θ_c :=
      ⟨by rw [hsp_a.2.2.2.2.1]; exact Real.log_lt_log (by positivity) (by linarith only [hsp_a.1, hr_pos]),
       by rw [hsp_a.2.2.2.2.1]; exact Real.log_lt_log (by linarith only [hsp_a.1, hr_pos]) (by linarith only [hsp_a.2.1, hr_pos]),
       by rw [hsp_a.2.2.2.2.2]; linarith only [(abs_lt.mp hsp_a.2.2.2.1).1, Real.pi_pos],
       by rw [hsp_a.2.2.2.2.2]; linarith only [(abs_lt.mp hsp_a.2.2.2.1).2, Real.pi_pos]⟩
    have hmem_Ca : pt i_mid r ∈ C_a :=
      mem_connectedComponentIn ⟨(hpt_spec i_mid r hr_sp).1, mem_ball_self (by positivity)⟩
    have hΨr_a : Ψ_r (cm1PropIII11SectorLog θ_c (spatialGraphProjection 0 1 (Y a))) = a :=
      cm1_propIII11_clopen_lift_agree contY regular hr_pos hΨr_c (fun w hw => ⟨(hΨr_p w hw).2.1, (hΨr_p w hw).2.2.2.2⟩)
        (C := C_a) isPreconnected_connectedComponentIn hmem_Ca
        ha_Ca hCa_near hΨr_s
    exact (hΨfin_eq_r ⟨hwa_in, ha_in_Ar⟩).trans hΨr_a
  · intro r ⟨hr1, hr2⟩
    have hrI : r ∈ Icc r_lo r_hi := ⟨by linarith only [hr1, hr_lo_pos], by linarith only [hr2, hr_hi_pos]⟩
    have hr_pos : 0 < r := lt_of_lt_of_le hr_lo_pos hrI.1
    have hr_sp : r ∈ Icc (0.25 * r_lo) (1.08 * r_hi) := ⟨by linarith only [hrI.1, hr_lo_pos], by linarith only [hrI.2, hr_hi_pos]⟩
    obtain ⟨v_lo, v_hi, Ψ_r, u_r, hvlo_s, hvhi_s, hv_m, hbot_pt, _, _, htop_pt, _, _, hΨr_p, hΨfin_eq_r⟩ := hmatch_r r hrI
    rw [hπcRay r] at hvlo_s hvhi_s hv_m
    let w_r : ℂ := (Real.log r : ℂ) + (θ_c : ℂ) * I
    have hwr_F : w_r ∈ cm1PropIII11FullSector r_lo r_hi θ_c :=
      ⟨by simp [w_r]; exact Real.log_lt_log hr_lo_pos (by linarith only [hr1, hr_lo_pos]),
       by simp [w_r]; exact Real.log_lt_log hr_pos (by linarith only [hr2, hr_hi_pos]),
       by simp [w_r]; linarith only [Real.pi_pos], by simp [w_r]; linarith only [Real.pi_pos]⟩
    have hwr_Ar : w_r ∈ cm1PropIII11LocalSector r θ_c :=
      ⟨by simp [w_r]; exact Real.log_lt_log (by positivity) (by linarith only [hr_pos]),
       by simp [w_r]; exact Real.log_lt_log hr_pos (by linarith only [hr_pos]),
       by simp [w_r]; linarith only [Real.pi_pos], by simp [w_r]; linarith only [Real.pi_pos]⟩
    have hexp_wr : Complex.exp w_r = (r : ℂ) * Complex.exp ((θ_c : ℂ) * I) := by
      dsimp only [w_r]; rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr_pos]
    have hur_eq : u_fin w_r = u_r w_r := by
      have h1 : Y (Ψ_fin w_r) 2 = u_fin w_r := by rw [(hΨfin_p w_r (hFull_sub hwr_F)).2.1]; rfl
      have h2 : Y (Ψ_r w_r) 2 = u_r w_r := by rw [(hΨr_p w_r hwr_Ar).2.1]; rfl
      rw [← h1, hΨfin_eq_r ⟨hwr_F, hwr_Ar⟩, h2]
    have hbar_near : ∀ (i : Fin 3) (v : ℂ → ℝ) (σ : ℝ),
        ContinuousOn v (ball ((r : ℂ) * Complex.exp ((θ_c : ℂ) * I)) (0.85 * (0.95 * r))) →
        (∀ q ∈ U_loc, spatialGraphProjection 0 1 (Y q) ∈ ball ((r : ℂ) * Complex.exp ((θ_c : ℂ) * I)) (0.85 * (0.95 * r)) →
          Y q 2 ≠ v (spatialGraphProjection 0 1 (Y q))) →
        (σ = 1 ∨ σ = -1) → σ * Y (pt i r) 2 < σ * v (spatialGraphProjection 0 1 (Y (pt i r))) →
        ∀ a ∈ Γ i, ‖spatialGraphProjection 0 1 (Y a) - (r : ℂ) * Complex.exp ((θ_c : ℂ) * I)‖ ≤ 1.5 * s_in →
        σ * Y a 2 < σ * v (spatialGraphProjection 0 1 (Y a)) := by
      intro i v σ hvc hvm hσ hlt a haΓ ha_near
      have hd : dist (X a) (X (pt i r)) < 0.02 * r := by
        have htri := dist_triangle (X a) (coordinateToEuclidean (cRay r)) (X (pt i r))
        rw [dist_comm (coordinateToEuclidean (cRay r)) (X (pt i r))] at htri
        have h1 := hdist_X_le a r (hΓ_sub i haΓ)
        have h2 := hdist_X_le (pt i r) r (hΓ_sub i (hpt_spec i r hr_sp).1)
        linarith only [htri, h1, h2, ha_near, (hpt_spec i r hr_sp).2.2, hh_tiny, hrI.1, hr_lo_ge, hs_pos]
      let C_bar : Set M := connectedComponentIn (Γ i ∩ X ⁻¹' ball (X (pt i r)) (0.04 * r)) (pt i r)
      have ha_C : a ∈ C_bar :=
        connectedComponentIn_mono _
          (inter_subset_inter_right _ (preimage_mono (ball_subset_ball (by linarith only [hd, hrI.1, hr_lo_ge, hs_pos]))))
          (hΓ_tight i (pt i r) (hpt_spec i r hr_sp).1 a haΓ)
      have hmem_bar : pt i r ∈ C_bar :=
        mem_connectedComponentIn ⟨(hpt_spec i r hr_sp).1, mem_ball_self (by positivity)⟩
      exact cm1_propIII11_barrier_ivt contY hvc hvm (S := C_bar) isPreconnected_connectedComponentIn
        hmem_bar ha_C
        (fun q hq => ⟨hΓ_sub i (connectedComponentIn_subset _ _ hq).1, mem_ball.mpr (by
          have htri := dist_triangle (spatialGraphProjection 0 1 (Y q))
            (spatialGraphProjection 0 1 (Y (pt i r))) ((r : ℂ) * Complex.exp ((θ_c : ℂ) * I))
          have h1 := (cm1_propIII11_proj_dist_le (Y q) (Y (pt i r))).trans_lt (mem_ball.mp (connectedComponentIn_subset _ _ hq).2)
          have h2 : dist (spatialGraphProjection 0 1 (Y (pt i r))) ((r : ℂ) * Complex.exp ((θ_c : ℂ) * I)) ≤ 1.5 * s_in := by
            rw [dist_eq_norm]; exact (hpt_spec i r hr_sp).2.2
          linarith only [htri, h1, h2, hrI.1, hr_lo_ge, hs_pos])⟩) hσ hlt
    refine ⟨v_lo, v_hi, hvlo_s, hvhi_s, hv_m,
      fun a haΓ _ ha_near => by simpa using hbar_near i_bot v_lo 1 hvlo_s.continuousOn (fun q hq hqB => (hv_m q hq hqB).1) (Or.inl rfl) (by linarith only [hbot_pt]) a haΓ ha_near,
      ⟨by rw [← hexp_wr, hur_eq]; exact (hΨr_p w_r hwr_Ar).2.2.1,
       by rw [← hexp_wr, hur_eq]; exact (hΨr_p w_r hwr_Ar).2.2.2.1⟩,
      fun a haΓ _ ha_near => by
        have h := hbar_near i_top v_hi (-1) hvhi_s.continuousOn (fun q hq hqB => (hv_m q hq hqB).2) (Or.inr rfl) (by linarith only [htop_pt]) a haΓ ha_near
        linarith only [h]⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_propIII11_sector_graph_extension
