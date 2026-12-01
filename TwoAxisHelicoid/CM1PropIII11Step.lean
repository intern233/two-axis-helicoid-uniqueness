import TwoAxisHelicoid.CM1PropIII11StepAdvance

/-!
# CM I Proposition III.1.1 — Stage 4B-3: K-Step Glued Spiral Multigraph (`CM1PropIII11Step`)
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Function Topology Metric InnerProductSpace Manifold
open scoped Topology ContDiff Manifold RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

private def cm1_step_cast_state
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} {U_loc : Set M} {pstar : M} {r_hi h_slab : ℝ}
    {s₁ s₂ r₁ r₂ θ₁ θ₂ : ℝ} (hs : s₁ = s₂) (hr : r₁ = r₂) (hθ : θ₁ = θ₂)
    (st : CM1PropIII11SectorState Y U_loc pstar s₁ r₁ r_hi h_slab θ₁) :
    CM1PropIII11SectorState Y U_loc pstar s₂ r₂ r_hi h_slab θ₂ :=
  hs ▸ hr ▸ hθ ▸ st

private lemma cm1_step_cast_state_Ψ
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} {U_loc : Set M} {pstar : M} {r_hi h_slab : ℝ}
    {s₁ s₂ r₁ r₂ θ₁ θ₂ : ℝ} (hs : s₁ = s₂) (hr : r₁ = r₂) (hθ : θ₁ = θ₂)
    (st : CM1PropIII11SectorState Y U_loc pstar s₁ r₁ r_hi h_slab θ₁) :
    (cm1_step_cast_state hs hr hθ st).Ψ = st.Ψ := by
  subst hs; subst hr; subst hθ; rfl

theorem cm1_propIII11_spiral_sectors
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
    {s₀ r_hi h_slab θ₀ : ℝ} (K : ℕ) (hs₀ : 0 < s₀)
    (hrK_lt : 2 * ((1200 : ℝ) ^ K * (200 * s₀)) < r_hi) (hr_hi_le : r_hi ≤ 0.17 * R_loc)
    (hh_le : h_slab ≤ cm1PropIII11InitSlabRatio * s₀)
    (hUloc_slab : ∀ q ∈ closure U_loc, |Y q 2| ≤ h_slab)
    (st₀ : CM1PropIII11SectorState Y U_loc pstar s₀ (200 * s₀) r_hi h_slab θ₀) :
    let r_K : ℝ := (1200 : ℝ) ^ K * (200 * s₀)
    let θ_K : ℝ := θ₀ + (K : ℝ) * (Real.pi / 8)
    let S_K : Set ℂ := {w : ℂ | Real.log r_K < w.re ∧ w.re < Real.log r_hi ∧ θ₀ - Real.pi / 5 < w.im ∧ w.im < θ_K + Real.pi / 5}
    ∃ (Ψ_raw : ℂ → M) (u_raw : ℂ → ℝ),
      ContinuousOn Ψ_raw S_K ∧
      (∀ w ∈ S_K,
        Ψ_raw w ∈ U_loc ∧ Y (Ψ_raw w) = logarithmicGraph u_raw w ∧ ContDiffAt ℝ ∞ u_raw w ∧ |u_raw w| ≤ h_slab ∧
        Injective (fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y) ∘ (chartAt ℂ (Ψ_raw w)).symm) ((chartAt ℂ (Ψ_raw w)) (Ψ_raw w)))) ∧
      JoinedIn (U_loc ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (0 : 𝔼) (4 * r_K))
        pstar (Ψ_raw ((Real.log (1.5 * r_K) : ℂ) + (θ_K : ℂ) * I)) := by
  classical
  -- Inductively build `(st_k, Ψ_k, u_k)` for every `k : ℕ` with `2 * (1200^k * 200 * s₀) < r_hi`!
  have hind : ∀ k : ℕ, 2 * ((1200 : ℝ) ^ k * (200 * s₀)) < r_hi →
      let s_k : ℝ := (1200 : ℝ) ^ k * s₀
      let r_k : ℝ := (1200 : ℝ) ^ k * (200 * s₀)
      let θ_k : ℝ := θ₀ + (k : ℝ) * (Real.pi / 8)
      let S_k : Set ℂ := {w : ℂ | Real.log r_k < w.re ∧ w.re < Real.log r_hi ∧ θ₀ - Real.pi / 5 < w.im ∧ w.im < θ_k + Real.pi / 5}
      ∃ (st_k : CM1PropIII11SectorState Y U_loc pstar s_k r_k r_hi h_slab θ_k) (Ψ_k : ℂ → M) (u_k : ℂ → ℝ),
        ContinuousOn Ψ_k S_k ∧
        (∀ w ∈ S_k,
          Ψ_k w ∈ U_loc ∧ Y (Ψ_k w) = logarithmicGraph u_k w ∧ ContDiffAt ℝ ∞ u_k w ∧ |u_k w| ≤ h_slab ∧
          Injective (fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y) ∘ (chartAt ℂ (Ψ_k w)).symm) ((chartAt ℂ (Ψ_k w)) (Ψ_k w)))) ∧
        EqOn Ψ_k st_k.Ψ (cm1PropIII11FullSector r_k r_hi θ_k) := by
    intro k
    induction k with
    | zero =>
      intro _
      let st0_c := cm1_step_cast_state (by simp : s₀ = (1200 : ℝ) ^ 0 * s₀)
        (by simp : 200 * s₀ = (1200 : ℝ) ^ 0 * (200 * s₀))
        (by simp : θ₀ = θ₀ + ((0 : ℕ) : ℝ) * (Real.pi / 8)) st₀
      have hst0_Ψ : st0_c.Ψ = st₀.Ψ := cm1_step_cast_state_Ψ _ _ _ st₀
      refine ⟨st0_c, st₀.Ψ, st₀.u, ?_, ?_, ?_⟩
      · simpa [cm1PropIII11FullSector] using st₀.hΨ_cont
      · intro w hw; exact st₀.hΨ_prop w (by simpa [cm1PropIII11FullSector] using hw)
      · intro w _; rw [hst0_Ψ]
    | succ k ih =>
      intro hr_succ
      have hpow_ge : (1 : ℝ) ≤ (1200 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      have hrk_lt : 2 * ((1200 : ℝ) ^ k * (200 * s₀)) < r_hi := by
        have h1 : (1200 : ℝ) ^ k * (200 * s₀) ≤ (1200 : ℝ) ^ (k + 1) * (200 * s₀) := by
          rw [pow_succ]; nlinarith only [hpow_ge, hs₀]
        linarith only [h1, hr_succ]
      obtain ⟨st_k, Ψ_k, u_k, hΨk_c, hΨk_p, hΨk_eq⟩ := ih hrk_lt
      let s_k : ℝ := (1200 : ℝ) ^ k * s₀
      let r_k : ℝ := (1200 : ℝ) ^ k * (200 * s₀)
      let θ_k : ℝ := θ₀ + (k : ℝ) * (Real.pi / 8)
      let s_n : ℝ := (1200 : ℝ) ^ (k + 1) * s₀
      let r_n : ℝ := (1200 : ℝ) ^ (k + 1) * (200 * s₀)
      let θ_n : ℝ := θ₀ + ((k + 1 : ℕ) : ℝ) * (Real.pi / 8)
      have hsn_eq : s_n = 6 * r_k := by dsimp only [s_n, r_k]; rw [pow_succ]; ring
      have hrn_eq : r_n = 1200 * r_k := by dsimp only [r_n, r_k]; rw [pow_succ]; ring
      have hθn_eq : θ_n = θ_k + Real.pi / 8 := by dsimp only [θ_n, θ_k]; push_cast; ring
      have hsk_pos : 0 < s_k := by dsimp only [s_k]; positivity
      have hrk_pos : 0 < r_k := by dsimp only [r_k]; positivity
      have hh_sk : h_slab ≤ cm1PropIII11InitSlabRatio * s_k :=
        hh_le.trans (mul_le_mul_of_nonneg_left (by dsimp only [s_k]; nlinarith only [hpow_ge, hs₀]) cm1PropIII11InitSlabRatio_pos.le)
      obtain ⟨st_n_raw, hov⟩ := cm1_propIII11_sector_advance embedded regular minimal hR_loc hUloc_open hps_mem
        D_loc hDloc hUloc_maps hUloc_fr htransv_loc hsk_pos (by dsimp only [s_k, r_k]; ring)
        (by rw [← hrn_eq]; exact hr_succ) hr_hi_le hh_sk hUloc_slab st_k
      let st_n : CM1PropIII11SectorState Y U_loc pstar s_n r_n r_hi h_slab θ_n :=
        cm1_step_cast_state hsn_eq.symm hrn_eq.symm hθn_eq.symm st_n_raw
      have hst_n_Ψ : st_n.Ψ = st_n_raw.Ψ := cm1_step_cast_state_Ψ _ _ _ st_n_raw
      let S_old : Set ℂ := {w : ℂ | Real.log r_n < w.re ∧ w.re < Real.log r_hi ∧ θ₀ - Real.pi / 5 < w.im ∧ w.im < θ_k + Real.pi / 5}
      let S_new : Set ℂ := cm1PropIII11FullSector r_n r_hi θ_n
      let S_all : Set ℂ := {w : ℂ | Real.log r_n < w.re ∧ w.re < Real.log r_hi ∧ θ₀ - Real.pi / 5 < w.im ∧ w.im < θ_n + Real.pi / 5}
      have hSold_open : IsOpen S_old :=
        (isOpen_lt continuous_const Complex.continuous_re).inter
          ((isOpen_lt Complex.continuous_re continuous_const).inter
            ((isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const)))
      have hSnew_open : IsOpen S_new := cm1_propIII11_fullSector_open r_n r_hi θ_n
      have hSold_sub_k : S_old ⊆ {w : ℂ | Real.log r_k < w.re ∧ w.re < Real.log r_hi ∧ θ₀ - Real.pi / 5 < w.im ∧ w.im < θ_k + Real.pi / 5} :=
        fun w hw => ⟨(Real.log_lt_log hrk_pos (by rw [hrn_eq]; linarith only [hrk_pos])).trans hw.1, hw.2.1, hw.2.2.1, hw.2.2.2⟩
      have hSall_eq : S_all = S_old ∪ S_new := by
        ext w; constructor
        · intro hw
          rcases lt_or_ge w.im (θ_k + Real.pi / 5) with hlt | hge
          · exact Or.inl ⟨hw.1, hw.2.1, hw.2.2.1, hlt⟩
          · exact Or.inr ⟨hw.1, hw.2.1, by rw [hθn_eq]; linarith only [hge, Real.pi_pos], hw.2.2.2⟩
        · rintro (hw | hw)
          · exact ⟨hw.1, hw.2.1, hw.2.2.1, by rw [hθn_eq]; linarith only [hw.2.2.2, Real.pi_pos]⟩
          · have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
            have h3 := hw.2.2.1; dsimp only [θ_n] at h3
            exact ⟨hw.1, hw.2.1, by nlinarith only [h3, hk0, Real.pi_pos], hw.2.2.2⟩
      have hagree : ∀ w ∈ S_old ∩ S_new, st_n.Ψ w = Ψ_k w ∧ st_n.u w = u_k w := by
        intro w ⟨ho, hn⟩
        have hn3 := hn.2.2.1; rw [hθn_eq] at hn3
        have hw_k : w ∈ cm1PropIII11FullSector r_k r_hi θ_k :=
          ⟨(Real.log_lt_log hrk_pos (by rw [hrn_eq]; linarith only [hrk_pos])).trans ho.1, ho.2.1,
           by linarith only [hn3, Real.pi_pos], ho.2.2.2⟩
        have hw_ov : w ∈ cm1PropIII11FullSector (1200 * r_k) r_hi θ_k ∩ cm1PropIII11FullSector (1200 * r_k) r_hi (θ_k + Real.pi / 8) :=
          ⟨⟨hrn_eq ▸ ho.1, ho.2.1, by linarith only [hn3, Real.pi_pos], ho.2.2.2⟩,
           hrn_eq ▸ hθn_eq ▸ hn⟩
        have hΨ_eq : st_n.Ψ w = Ψ_k w := by
          rw [hst_n_Ψ, hov hw_ov, hΨk_eq hw_k]
        have hu_eq : st_n.u w = u_k w := by
          have h1 := (st_n.hΨ_prop w hn).2.1
          have h2 := (hΨk_p w (hSold_sub_k ho)).2.1
          rw [hΨ_eq] at h1
          have h3 := congrFun (h1.symm.trans h2) 2
          simpa [logarithmicGraph] using h3
        exact ⟨hΨ_eq, hu_eq⟩
      let Ψ_n : ℂ → M := fun w => if w ∈ S_new then st_n.Ψ w else Ψ_k w
      let u_n : ℂ → ℝ := fun w => if w ∈ S_new then st_n.u w else u_k w
      have hΨn_on_new : EqOn Ψ_n st_n.Ψ S_new := fun w hw => by dsimp only [Ψ_n]; split_ifs; rfl
      have hΨn_on_old : EqOn Ψ_n Ψ_k S_old := fun w hw => by
        dsimp only [Ψ_n]; split_ifs with h
        · exact (hagree w ⟨hw, h⟩).1
        · rfl
      have hun_on_new : EqOn u_n st_n.u S_new := fun w hw => by dsimp only [u_n]; split_ifs; rfl
      have hun_on_old : EqOn u_n u_k S_old := fun w hw => by
        dsimp only [u_n]; split_ifs with h
        · exact (hagree w ⟨hw, h⟩).2
        · rfl
      refine ⟨st_n, Ψ_n, u_n, ?_, ?_, hΨn_on_new⟩
      · intro w hw
        change w ∈ S_all at hw
        rw [hSall_eq] at hw
        rcases hw with ho | hn
        · exact (((hΨk_c.mono hSold_sub_k).congr hΨn_on_old).continuousAt (hSold_open.mem_nhds ho)).continuousWithinAt
        · exact ((st_n.hΨ_cont.congr hΨn_on_new).continuousAt (hSnew_open.mem_nhds hn)).continuousWithinAt
      · intro w hw
        change w ∈ S_all at hw
        rw [hSall_eq] at hw
        rcases hw with ho | hn
        · have hp := hΨk_p w (hSold_sub_k ho)
          have hger : u_n =ᶠ[𝓝 w] u_k := Filter.eventuallyEq_iff_exists_mem.mpr ⟨S_old, hSold_open.mem_nhds ho, hun_on_old⟩
          have hlg : logarithmicGraph u_n w = logarithmicGraph u_k w := by simp [logarithmicGraph, hun_on_old ho]
          rw [hΨn_on_old ho, hlg, hun_on_old ho]
          exact ⟨hp.1, hp.2.1, hp.2.2.1.congr_of_eventuallyEq hger, hp.2.2.2.1, hp.2.2.2.2⟩
        · have hp := st_n.hΨ_prop w hn
          have hger : u_n =ᶠ[𝓝 w] st_n.u := Filter.eventuallyEq_iff_exists_mem.mpr ⟨S_new, hSnew_open.mem_nhds hn, hun_on_new⟩
          have hlg : logarithmicGraph u_n w = logarithmicGraph st_n.u w := by simp [logarithmicGraph, hun_on_new hn]
          rw [hΨn_on_new hn, hlg, hun_on_new hn]
          exact ⟨hp.1, hp.2.1, hp.2.2.1.congr_of_eventuallyEq hger, hp.2.2.2.1, hp.2.2.2.2⟩
  -- Extract final `(st_K, Ψ_raw, u_raw)` and connect `Ψ_raw (log (1.5 * r_K) + i θ_K)` to `pstar` inside `ball 0 (4 * r_K)`!
  obtain ⟨st_K, Ψ_raw, u_raw, hΨ_c, hΨ_p, hΨ_eqK⟩ := hind K hrK_lt
  intro r_K θ_K S_K
  let s_K : ℝ := (1200 : ℝ) ^ K * s₀
  have hsK_pos : 0 < s_K := by dsimp only [s_K]; positivity
  have hrK_pos : 0 < r_K := by dsimp only [r_K]; positivity
  have hrK_eq : r_K = 200 * s_K := by dsimp only [r_K, s_K]; ring
  have h15_in : 1.5 * r_K ∈ Icc (1.02 * r_K) (0.98 * r_hi) :=
    ⟨by linarith only [hrK_pos], by linarith only [hrK_lt, hrK_pos]⟩
  obtain ⟨⟨a_m, hamΓ, ham_near, ham_Ψ⟩, _⟩ := st_K.hslice (1.5 * r_K) h15_in
  obtain ⟨b_m, hbmΓ, hbm_core⟩ := st_K.hΓ_mid_core
  have hO4_open : IsOpen (U_loc ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (0 : 𝔼) (4 * r_K)) :=
    hUloc_open.inter (isOpen_ball.preimage (coordinateToEuclidean.continuous.comp embedded.continuous))
  have hh_tiny_K : h_slab ≤ s_K / (4 * 10 ^ 9) := by
    have hpow_ge : (1 : ℝ) ≤ (1200 : ℝ) ^ K := one_le_pow₀ (by norm_num)
    have h1 : cm1PropIII11InitSlabRatio ≤ 1 / (4 * 10 ^ 9 : ℝ) := min_le_left _ _
    have h2 := hh_le.trans (mul_le_mul_of_nonneg_right h1 hs₀.le)
    dsimp only [s_K]; nlinarith only [h2, hpow_ge, hs₀]
  have hbm_O4 : b_m ∈ connectedComponentIn (U_loc ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (0 : 𝔼) (4 * r_K)) pstar := by
    refine connectedComponentIn_mono pstar ?_ hbm_core
    intro q hq
    exact ⟨hq.1, ball_subset_ball (by linarith only [hrK_eq, hsK_pos]) hq.2⟩
  have ham_O4 : a_m ∈ connectedComponentIn (U_loc ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (0 : 𝔼) (4 * r_K)) pstar := by
    have hbm_n : ‖coordinateToEuclidean (Y b_m)‖ < 2.5 * s_K := by
      simpa [mem_ball_zero_iff] using (connectedComponentIn_subset _ _ hbm_core).2
    have ham_n : ‖coordinateToEuclidean (Y a_m)‖ < 1.6 * r_K := by
      have hπ : ‖spatialGraphProjection 0 1 (Y a_m)‖ ≤ 1.5 * r_K + 1.5 * s_K := by
        have := norm_sub_norm_le (spatialGraphProjection 0 1 (Y a_m)) (((1.5 * r_K : ℝ) : ℂ) * Complex.exp ((θ_K : ℂ) * I))
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), Complex.norm_exp_ofReal_mul_I, mul_one] at this
        linarith only [this, ham_near]
      have hsq : ‖coordinateToEuclidean (Y a_m)‖ ^ 2 = ‖spatialGraphProjection 0 1 (Y a_m)‖ ^ 2 + (Y a_m 2) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        change ‖Y a_m 0‖ ^ 2 + ‖Y a_m 1‖ ^ 2 + ‖Y a_m 2‖ ^ 2 = Y a_m 0 * Y a_m 0 + Y a_m 1 * Y a_m 1 + (Y a_m 2) ^ 2
        simp only [Real.norm_eq_abs, sq_abs]; ring
      have hz := hUloc_slab a_m (subset_closure (st_K.hΓ_mid_sub hamΓ))
      nlinarith only [hsq, hπ, hz, hh_tiny_K, hrK_eq, hsK_pos, norm_nonneg (coordinateToEuclidean (Y a_m)),
        norm_nonneg (spatialGraphProjection 0 1 (Y a_m)), sq_abs (Y a_m 2), abs_nonneg (Y a_m 2)]
    have hdam : dist (coordinateToEuclidean (Y a_m)) (coordinateToEuclidean (Y b_m)) < 1.7 * r_K := by
      have htri : dist (coordinateToEuclidean (Y a_m)) (coordinateToEuclidean (Y b_m)) ≤
          ‖coordinateToEuclidean (Y a_m)‖ + ‖coordinateToEuclidean (Y b_m)‖ := by
        rw [dist_eq_norm]; exact norm_sub_le _ _
      linarith only [htri, ham_n, hbm_n, hrK_eq, hsK_pos]
    have ham_bm : a_m ∈ connectedComponentIn (U_loc ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (0 : 𝔼) (4 * r_K)) b_m := by
      refine connectedComponentIn_mono b_m ?_ (st_K.hΓ_mid_tight b_m hbmΓ a_m hamΓ)
      intro q hq
      refine ⟨st_K.hΓ_mid_sub hq.1, mem_ball_zero_iff.mpr ?_⟩
      have hqd : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y b_m)) <
          2 * (s_K / 4) + dist (coordinateToEuclidean (Y a_m)) (coordinateToEuclidean (Y b_m)) := mem_ball.mp hq.2
      have htri : ‖coordinateToEuclidean (Y q)‖ ≤ dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y b_m)) +
          ‖coordinateToEuclidean (Y b_m)‖ := by
        rw [dist_eq_norm]; conv_lhs => rw [show coordinateToEuclidean (Y q) = (coordinateToEuclidean (Y q) - coordinateToEuclidean (Y b_m)) + coordinateToEuclidean (Y b_m) by abel]
        exact norm_add_le _ _
      show ‖coordinateToEuclidean (Y q)‖ < 4 * r_K
      linarith only [htri, hqd, hdam, hbm_n, hrK_eq, hsK_pos]
    rwa [← connectedComponentIn_eq hbm_O4] at ham_bm
  let w_am : ℂ := cm1PropIII11SectorLog θ_K (spatialGraphProjection 0 1 (Y a_m))
  let w_conn : ℂ := (Real.log (1.5 * r_K) : ℂ) + (θ_K : ℂ) * I
  have hwconn_in : w_conn ∈ cm1PropIII11FullSector r_K r_hi θ_K :=
    ⟨by simp [w_conn]; exact Real.log_lt_log hrK_pos (by linarith only [hrK_pos]),
     by simp [w_conn]; exact Real.log_lt_log (by positivity) (by linarith only [hrK_lt, hrK_pos]),
     by simp [w_conn]; linarith only [Real.pi_pos], by simp [w_conn]; linarith only [Real.pi_pos]⟩
  have hwam_sp := cm1_propIII11_sector_log_spec (θ_c := θ_K) (ρ := 1.5 * r_K) (δ := 1.5 * s_K)
    (by positivity) (by positivity) (by linarith only [hrK_eq, hsK_pos]) ham_near
  have hwam_hi : ‖spatialGraphProjection 0 1 (Y a_m)‖ ≤ 1.5 * r_K + 1.5 * s_K := by
    have := norm_sub_norm_le (spatialGraphProjection 0 1 (Y a_m)) (((1.5 * r_K : ℝ) : ℂ) * Complex.exp ((θ_K : ℂ) * I))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), Complex.norm_exp_ofReal_mul_I, mul_one] at this
    linarith only [this, ham_near]
  have hwam_in : w_am ∈ cm1PropIII11FullSector r_K r_hi θ_K := by
    have hre : w_am.re = Real.log ‖spatialGraphProjection 0 1 (Y a_m)‖ := by simp [w_am, cm1PropIII11SectorLog]
    have him := hwam_sp.2.2.2.2.2; have harg := abs_lt.mp hwam_sp.2.2.2.1
    exact ⟨by rw [hre]; exact Real.log_lt_log hrK_pos (by linarith only [hwam_sp.1, hrK_eq, hsK_pos]),
      by rw [hre]; exact Real.log_lt_log (by linarith only [hwam_sp.1, hrK_eq, hsK_pos]) (by linarith only [hwam_hi, hrK_lt, hrK_eq, hsK_pos]),
      by linarith only [him, harg.1, Real.pi_pos], by linarith only [him, harg.2, Real.pi_pos]⟩
  let seg : ℝ → ℂ := fun s => ((1 - s : ℝ) : ℂ) * w_am + (s : ℂ) * w_conn
  have hseg_c : Continuous seg :=
    ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul continuous_const).add
      (Complex.continuous_ofReal.mul continuous_const)
  have hseg_in : ∀ s ∈ Icc (0 : ℝ) 1, seg s ∈ cm1PropIII11FullSector r_K r_hi θ_K := fun s hs => by
    have heq : seg s = (1 - s) • w_am + s • w_conn := by simp [seg, Complex.real_smul]
    rw [heq]; exact cm1_propIII11_fullSector_convex r_K r_hi θ_K hwam_in hwconn_in (by linarith only [hs.2]) hs.1 (by ring)
  have hconn_O4 : Ψ_raw w_conn ∈ connectedComponentIn (U_loc ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (0 : 𝔼) (4 * r_K)) pstar := by
    have hpc : IsPreconnected ((st_K.Ψ ∘ seg) '' Icc (0 : ℝ) 1) :=
      isPreconnected_Icc.image _ (st_K.hΨ_cont.comp hseg_c.continuousOn hseg_in)
    have h1 : st_K.Ψ w_conn ∈ connectedComponentIn (U_loc ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (0 : 𝔼) (4 * r_K)) a_m := by
      refine hpc.subset_connectedComponentIn ⟨0, left_mem_Icc.mpr zero_le_one, by simp only [Function.comp_apply, seg, w_am, sub_zero, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, add_zero]; exact ham_Ψ⟩ ?_
        ⟨1, right_mem_Icc.mpr zero_le_one, by simp [seg]⟩
      rintro _ ⟨s, hs, rfl⟩
      have hp := st_K.hΨ_prop (seg s) (hseg_in s hs)
      refine ⟨hp.1, mem_ball_zero_iff.mpr ?_⟩
      have hre_hi : Real.exp (seg s).re ≤ 1.6 * r_K := by
        have h1 : w_am.re ≤ Real.log (1.6 * r_K) := by
          simp only [w_am, cm1PropIII11SectorLog, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
            Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
          exact Real.log_le_log (by linarith only [hwam_sp.1, hrK_eq, hsK_pos]) (by linarith only [hwam_hi, hrK_eq, hsK_pos])
        have h2 : w_conn.re ≤ Real.log (1.6 * r_K) := by
          simp [w_conn]; exact Real.log_le_log (by positivity) (by linarith only [hrK_pos])
        have hre_eq : (seg s).re = (1 - s) * w_am.re + s * w_conn.re := by simp [seg]
        rw [← Real.exp_log (by positivity : (0 : ℝ) < 1.6 * r_K)]
        exact Real.exp_le_exp.mpr (by rw [hre_eq]; nlinarith only [h1, h2, hs.1, hs.2])
      have hsq : ‖coordinateToEuclidean (Y (st_K.Ψ (seg s)))‖ ^ 2 = Real.exp (seg s).re ^ 2 + (st_K.u (seg s)) ^ 2 := by
        rw [hp.2.1, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [coordinateToEuclidean_apply, logarithmicGraph, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Complex.exp_re, Complex.exp_im,
          Real.norm_eq_abs, sq_abs]
        linear_combination Real.exp (seg s).re ^ 2 * Real.cos_sq_add_sin_sq (seg s).im
      show ‖coordinateToEuclidean (Y (st_K.Ψ (seg s)))‖ < 4 * r_K
      have hu_sq : (st_K.u (seg s)) ^ 2 ≤ (s_K / (4 * 10 ^ 9)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hp.2.2.2.1.trans hh_tiny_K) 2
      have he_sq : Real.exp (seg s).re ^ 2 ≤ (1.6 * r_K) ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le hre_hi 2
      nlinarith only [hsq, he_sq, hu_sq, hrK_eq, hsK_pos, norm_nonneg (coordinateToEuclidean (Y (st_K.Ψ (seg s))))]
    rw [hΨ_eqK hwconn_in]
    rwa [← connectedComponentIn_eq ham_O4] at h1
  exact ⟨Ψ_raw, u_raw, hΨ_c, hΨ_p, cm1_propIII11_step_joined_of_connectedComponentIn_open hO4_open hconn_O4⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_propIII11_spiral_sectors
