import TwoAxisHelicoid.CM1PropIII11Init
import TwoAxisHelicoid.CM1PropIII11StepAux

/-!
# CM I Proposition III.1.1 — Stage 4B-0: Sector State & Path Helpers (`CM1PropIII11StepBase`)
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Function Topology Metric InnerProductSpace Manifold
open scoped Topology ContDiff Manifold RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

structure CM1PropIII11SectorState
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    (Y : M → Fin 3 → ℝ) (U_loc : Set M) (pstar : M) (s_k r_k r_hi h_slab θ_k : ℝ) where
  Ψ : ℂ → M
  u : ℂ → ℝ
  Γ_bot : Set M
  Γ_mid : Set M
  Γ_top : Set M
  hΓ_bot_sub : Γ_bot ⊆ U_loc
  hΓ_mid_sub : Γ_mid ⊆ U_loc
  hΓ_top_sub : Γ_top ⊆ U_loc
  hΓ_bot_tight : catenoid_monotone_tight (coordinateToEuclidean ∘ Y) Γ_bot (s_k / 4)
  hΓ_mid_tight : catenoid_monotone_tight (coordinateToEuclidean ∘ Y) Γ_mid (s_k / 4)
  hΓ_top_tight : catenoid_monotone_tight (coordinateToEuclidean ∘ Y) Γ_top (s_k / 4)
  hΓ_bot_core : ∃ b ∈ Γ_bot, b ∈ connectedComponentIn (U_loc ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (0 : 𝔼) (2.5 * s_k)) pstar
  hΓ_mid_core : ∃ b ∈ Γ_mid, b ∈ connectedComponentIn (U_loc ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (0 : 𝔼) (2.5 * s_k)) pstar
  hΓ_top_core : ∃ b ∈ Γ_top, b ∈ connectedComponentIn (U_loc ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (0 : 𝔼) (2.5 * s_k)) pstar
  hΓ_near : ∀ q ∈ Γ_bot ∪ Γ_mid ∪ Γ_top,
    ∃ ρ ∈ Icc (0 : ℝ) (1.09 * r_hi), ‖spatialGraphProjection 0 1 (Y q) - (ρ : ℂ) * Complex.exp ((θ_k : ℂ) * I)‖ ≤ 1.5 * s_k
  hΨ_cont : ContinuousOn Ψ (cm1PropIII11FullSector r_k r_hi θ_k)
  hΨ_prop : ∀ w ∈ cm1PropIII11FullSector r_k r_hi θ_k,
    Ψ w ∈ U_loc ∧ Y (Ψ w) = logarithmicGraph u w ∧ ContDiffAt ℝ ∞ u w ∧ |u w| ≤ h_slab ∧
    Injective (fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y) ∘ (chartAt ℂ (Ψ w)).symm) ((chartAt ℂ (Ψ w)) (Ψ w)))
  hslice : ∀ r ∈ Icc (1.02 * r_k) (0.98 * r_hi),
    (∃ a_m ∈ Γ_mid, ‖spatialGraphProjection 0 1 (Y a_m) - (r : ℂ) * Complex.exp ((θ_k : ℂ) * I)‖ ≤ 1.5 * s_k ∧
      Ψ (cm1PropIII11SectorLog θ_k (spatialGraphProjection 0 1 (Y a_m))) = a_m) ∧
    ∃ (a_b a_t : M) (v_lo v_hi : ℂ → ℝ),
      a_b ∈ Γ_bot ∧ a_t ∈ Γ_top ∧
      ‖spatialGraphProjection 0 1 (Y a_b) - (r : ℂ) * Complex.exp ((θ_k : ℂ) * I)‖ ≤ 1.5 * s_k ∧
      ‖spatialGraphProjection 0 1 (Y a_t) - (r : ℂ) * Complex.exp ((θ_k : ℂ) * I)‖ ≤ 1.5 * s_k ∧
      ContDiffOn ℝ ∞ v_lo (ball ((r : ℂ) * Complex.exp ((θ_k : ℂ) * I)) (0.85 * (0.95 * r))) ∧
      ContDiffOn ℝ ∞ v_hi (ball ((r : ℂ) * Complex.exp ((θ_k : ℂ) * I)) (0.85 * (0.95 * r))) ∧
      (∀ q ∈ U_loc, spatialGraphProjection 0 1 (Y q) ∈ ball ((r : ℂ) * Complex.exp ((θ_k : ℂ) * I)) (0.85 * (0.95 * r)) →
        Y q 2 ≠ v_lo (spatialGraphProjection 0 1 (Y q)) ∧ Y q 2 ≠ v_hi (spatialGraphProjection 0 1 (Y q))) ∧
      Y a_b 2 < v_lo (spatialGraphProjection 0 1 (Y a_b)) ∧
      v_lo ((r : ℂ) * Complex.exp ((θ_k : ℂ) * I)) < u ((Real.log r : ℂ) + (θ_k : ℂ) * I) ∧
      u ((Real.log r : ℂ) + (θ_k : ℂ) * I) < v_hi ((r : ℂ) * Complex.exp ((θ_k : ℂ) * I)) ∧
      v_hi (spatialGraphProjection 0 1 (Y a_t)) < Y a_t 2

/-- Connected components of open sets in a complex manifold are path-connected. -/
theorem cm1_propIII11_step_joined_of_connectedComponentIn_open
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] {O : Set M} (hO : IsOpen O)
    {a b : M} (hb : b ∈ connectedComponentIn O a) : JoinedIn O a b := by
  let _instLC : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace ℂ M
  let _instLPC : LocallyPathConnectedSpace M := by
    refine ⟨fun x => ?_⟩
    let c := chartAt ℂ x
    have hxc : x ∈ c.source := mem_chart_source ℂ x
    have hxt : c x ∈ c.target := c.map_source hxc
    refine Filter.hasBasis_iff.mpr fun s => ⟨fun hs => ?_, fun ⟨t, ht, hts⟩ => Filter.mem_of_superset ht.1 hts⟩
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp
      ((c.continuousAt_symm hxt).preimage_mem_nhds (by rwa [c.left_inv hxc] : s ∈ 𝓝 (c.symm (c x))))
    obtain ⟨δ₁, hδ₁, hδ₁_tgt⟩ := Metric.isOpen_iff.mp c.open_target (c x) hxt
    let ρ := min δ δ₁
    have hρ : 0 < ρ := lt_min hδ hδ₁
    have hsub_t : ball (c x) ρ ⊆ c.target := (ball_subset_ball (min_le_right _ _)).trans hδ₁_tgt
    have hsub_s : c.symm '' ball (c x) ρ ⊆ s := by
      rintro _ ⟨z, hz, rfl⟩; exact hδ_sub (ball_subset_ball (min_le_left _ _) hz)
    let U_x : Set M := c.source ∩ c ⁻¹' ball (c x) ρ
    have hUx_eq : U_x = c.symm '' ball (c x) ρ := by
      ext m; constructor
      · intro hm; exact ⟨c m, hm.2, c.left_inv hm.1⟩
      · rintro ⟨z, hz, rfl⟩; exact ⟨c.map_target (hsub_t hz), by show c (c.symm z) ∈ ball (c x) ρ; rwa [c.right_inv (hsub_t hz)]⟩
    refine ⟨U_x, ⟨(c.continuousOn.isOpen_inter_preimage c.open_source isOpen_ball).mem_nhds ⟨hxc, mem_ball_self hρ⟩, ?_⟩,
      hUx_eq.symm ▸ hsub_s⟩
    rw [hUx_eq]
    exact ((convex_ball (c x) ρ).isPathConnected ⟨c x, mem_ball_self hρ⟩).image'
      (c.continuousOn_symm.mono hsub_t)
  have hC_open : IsOpen (connectedComponentIn O a) := hO.connectedComponentIn
  have hC_ne : (connectedComponentIn O a).Nonempty := ⟨b, hb⟩
  have ha_C : a ∈ connectedComponentIn O a :=
    mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp hC_ne)
  have hpc : IsPathConnected (connectedComponentIn O a) :=
    hC_open.isConnected_iff_isPathConnected.mp ⟨hC_ne, isPreconnected_connectedComponentIn⟩
  exact (hpc.joinedIn a ha_C b hb).mono (connectedComponentIn_subset O a)

/-- Extracts a point on a `(B / 8)`-tube path `ν` at any target radius `ρ ∈ [2 s_next, 1.08 r_hi]`,
staying inside `connectedComponentIn H_next z₁` and within `1.5 * s_next` of `ρ e^{i θ}`. -/
theorem cm1_propIII11_step_ray_span_in_V
    {M : Type*} [TopologicalSpace M] {Y : M → Fin 3 → ℝ} (contY : Continuous Y)
    {U_loc : Set M} {hUloc_open : IsOpen U_loc}
    {θ r_a r_hi s_next B : ℝ} (hra_pos : 0 < r_a) (_hB : 0 < B) (hs_def : s_next = 1.2 * r_a)
    (hB_eq : B = 0.25 * r_a) (hra_lt : 1200 * (r_a / 5) < r_hi)
    {x₀ z₁ : (⟨U_loc, hUloc_open⟩ : TopologicalSpace.Opens M)}
    (ν : Path x₀ z₁)
    (hx₀_near : ‖coordinateToEuclidean (Y x₀.1 - ![r_a * Real.cos θ, r_a * Real.sin θ, 0])‖ < 0.01 * r_a)
    (hz₁_near : ‖coordinateToEuclidean (Y z₁.1 - ![1.09 * r_hi * Real.cos θ, 1.09 * r_hi * Real.sin θ, 0])‖ < B / 4)
    (hν_tube : ∀ t, ∃ u ∈ segment ℝ ![r_a * Real.cos θ, r_a * Real.sin θ, 0] ![1.09 * r_hi * Real.cos θ, 1.09 * r_hi * Real.sin θ, 0],
      ‖coordinateToEuclidean (Y (ν t).1 - u)‖ < B / 8)
    {ρ : ℝ} (hρ_lo : 2 * s_next ≤ ρ) (hρ_hi : ρ ≤ 1.08 * r_hi) :
    let H_next := {q ∈ U_loc | s_next < (Complex.exp (-((θ : ℂ) * I)) * spatialGraphProjection 0 1 (Y q)).re}
    ∃ a ∈ (fun q : (⟨U_loc, hUloc_open⟩ : TopologicalSpace.Opens M) => q.1) '' range ν,
      a ∈ connectedComponentIn H_next z₁.1 ∧
      ‖spatialGraphProjection 0 1 (Y a) - (ρ : ℂ) * Complex.exp ((θ : ℂ) * I)‖ ≤ 1.5 * s_next := by
  intro H_next
  let p₀ : Fin 3 → ℝ := ![r_a * Real.cos θ, r_a * Real.sin θ, 0]
  let p₁ : Fin 3 → ℝ := ![1.09 * r_hi * Real.cos θ, 1.09 * r_hi * Real.sin θ, 0]
  have hπp : ∀ c : ℝ, spatialGraphProjection 0 1 ![c * Real.cos θ, c * Real.sin θ, 0] = (c : ℂ) * Complex.exp ((θ : ℂ) * I) := fun c => by
    apply Complex.ext
    · change c * Real.cos θ = _; simp [Complex.exp_ofReal_mul_I_re]
    · change c * Real.sin θ = _; simp [Complex.exp_ofReal_mul_I_im]
  have hrot_c : ∀ c : ℝ, Complex.exp (-((θ : ℂ) * I)) * spatialGraphProjection 0 1 ![c * Real.cos θ, c * Real.sin θ, 0] = (c : ℂ) := fun c => by
    rw [hπp c, mul_comm (c : ℂ), ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  let f : ℝ → ℝ := fun t =>
    (Complex.exp (-((θ : ℂ) * I)) * spatialGraphProjection 0 1 (Y (ν (projIcc 0 1 zero_le_one t)).1)).re
  have hf_cont : Continuous f := by
    have h1 : Continuous (fun t : ℝ => (ν (projIcc 0 1 zero_le_one t)).1) :=
      continuous_subtype_val.comp (ν.continuous.comp continuous_projIcc)
    exact Complex.continuous_re.comp (continuous_const.mul ((spatialGraphProjection 0 1).continuous.comp (contY.comp h1)))
  have hf0 : f 0 < s_next := by
    have hrot : ‖Complex.exp (-((θ : ℂ) * I)) * spatialGraphProjection 0 1 (Y x₀.1) - (r_a : ℂ)‖ < 0.01 * r_a := by
      rw [← hrot_c r_a, ← mul_sub, norm_mul, show -((θ : ℂ) * I) = ((-θ : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul, ← dist_eq_norm]
      exact (cm1_propIII11_proj_dist_le _ _).trans_lt (by rw [dist_eq_norm, ← map_sub]; exact hx₀_near)
    have hre := (Complex.abs_re_le_norm _).trans_lt hrot
    simp only [Complex.sub_re, Complex.ofReal_re] at hre
    have h0 : f 0 = (Complex.exp (-((θ : ℂ) * I)) * spatialGraphProjection 0 1 (Y x₀.1)).re := by
      dsimp only [f]; rw [projIcc_left]
      exact congrArg (fun q : (⟨U_loc, hUloc_open⟩ : TopologicalSpace.Opens M) =>
        (Complex.exp (-((θ : ℂ) * I)) * spatialGraphProjection 0 1 (Y q.1)).re) ν.source
    rw [h0]; linarith only [(abs_lt.mp hre).2, hs_def, hra_pos]
  have hfz : ρ < f 1 := by
    have hrot : ‖Complex.exp (-((θ : ℂ) * I)) * spatialGraphProjection 0 1 (Y z₁.1) - ((1.09 * r_hi : ℝ) : ℂ)‖ < B / 4 := by
      rw [← hrot_c (1.09 * r_hi), ← mul_sub, norm_mul, show -((θ : ℂ) * I) = ((-θ : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul, ← dist_eq_norm]
      exact (cm1_propIII11_proj_dist_le _ _).trans_lt (by rw [dist_eq_norm, ← map_sub]; exact hz₁_near)
    have hre := (Complex.abs_re_le_norm _).trans_lt hrot
    simp only [Complex.sub_re, Complex.ofReal_re] at hre
    have h1 : f 1 = (Complex.exp (-((θ : ℂ) * I)) * spatialGraphProjection 0 1 (Y z₁.1)).re := by
      dsimp only [f]; rw [projIcc_right]
      exact congrArg (fun q : (⟨U_loc, hUloc_open⟩ : TopologicalSpace.Opens M) =>
        (Complex.exp (-((θ : ℂ) * I)) * spatialGraphProjection 0 1 (Y q.1)).re) ν.target
    rw [h1]; linarith only [(abs_lt.mp hre).1, hρ_hi, hB_eq, hra_lt, hra_pos]
  let S_le : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | f t ≤ s_next}
  have hSle_ne : S_le.Nonempty := ⟨0, ⟨left_mem_Icc.mpr zero_le_one, hf0.le⟩⟩
  have hSle_bdd : BddAbove S_le := ⟨1, fun _ h => h.1.2⟩
  let t₀ : ℝ := sSup S_le
  have ht0_mem : t₀ ∈ S_le := (isClosed_Icc.inter (isClosed_le hf_cont continuous_const)).csSup_mem hSle_ne hSle_bdd
  have ht0_lt1 : t₀ < 1 := lt_of_le_of_ne ht0_mem.1.2 fun h1 => by
    have := ht0_mem.2; rw [h1] at this; linarith only [this, hfz, hρ_lo, hs_def, hra_pos]
  have hf_gt : ∀ t ∈ Ioc t₀ 1, s_next < f t := fun t ht => by
    by_contra hle; push Not at hle
    exact not_le_of_gt ht.1 (le_csSup hSle_bdd ⟨⟨ht0_mem.1.1.trans ht.1.le, ht.2⟩, hle⟩)
  obtain ⟨t_ρ, htρ_mem, hf_tρ⟩ := intermediate_value_Icc ht0_lt1.le hf_cont.continuousOn
    ⟨by linarith only [ht0_mem.2, hρ_lo, hs_def, hra_pos], hfz.le⟩
  have htρ_gt : t₀ < t_ρ := lt_of_le_of_ne htρ_mem.1 fun h => by
    rw [← h] at hf_tρ; linarith only [ht0_mem.2, hf_tρ, hρ_lo, hs_def, hra_pos]
  let τ : Icc (0 : ℝ) 1 := projIcc 0 1 zero_le_one t_ρ
  refine ⟨(ν τ).1, ⟨ν τ, mem_range_self τ, rfl⟩, ?_, ?_⟩
  · have himg_sub : (fun t : ℝ => (ν (projIcc 0 1 zero_le_one t)).1) '' Ioc t₀ 1 ⊆ H_next := by
      rintro _ ⟨t, ht, rfl⟩; exact ⟨(ν _).2, hf_gt t ht⟩
    have hconn : IsPreconnected ((fun t : ℝ => (ν (projIcc 0 1 zero_le_one t)).1) '' Ioc t₀ 1) :=
      isPreconnected_Ioc.image _ (continuous_subtype_val.comp (ν.continuous.comp continuous_projIcc)).continuousOn
    exact hconn.subset_connectedComponentIn ⟨1, right_mem_Ioc.mpr ht0_lt1, by
        show (ν (projIcc 0 1 zero_le_one 1)).1 = z₁.1; rw [projIcc_right]; exact congrArg Subtype.val ν.target⟩
      himg_sub ⟨t_ρ, ⟨htρ_gt, htρ_mem.2⟩, rfl⟩
  · obtain ⟨u, ⟨s, t, _hs, _ht, _hst, rfl⟩, hlt⟩ := hν_tube τ
    have hrot : ‖Complex.exp (-((θ : ℂ) * I)) * spatialGraphProjection 0 1 (Y (ν τ).1) -
        Complex.exp (-((θ : ℂ) * I)) * spatialGraphProjection 0 1 (s • p₀ + t • p₁)‖ < B / 8 := by
      rw [← mul_sub, norm_mul, show -((θ : ℂ) * I) = ((-θ : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul, ← dist_eq_norm]
      exact (cm1_propIII11_proj_dist_le _ _).trans_lt (by rw [dist_eq_norm, ← map_sub]; exact hlt)
    have him_u : (Complex.exp (-((θ : ℂ) * I)) * spatialGraphProjection 0 1 (s • p₀ + t • p₁)).im = 0 := by
      rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul, mul_add]
      have h1 : Complex.exp (-((θ : ℂ) * I)) * ((s : ℂ) * spatialGraphProjection 0 1 p₀) = (s : ℂ) * (r_a : ℂ) := by
        rw [mul_left_comm, hrot_c r_a]
      have h2 : Complex.exp (-((θ : ℂ) * I)) * ((t : ℂ) * spatialGraphProjection 0 1 p₁) = (t : ℂ) * ((1.09 * r_hi : ℝ) : ℂ) := by
        rw [mul_left_comm, hrot_c (1.09 * r_hi)]
      rw [h1, h2]; simp
    have him_a : |(Complex.exp (-((θ : ℂ) * I)) * spatialGraphProjection 0 1 (Y (ν τ).1)).im| < B / 8 := by
      have h1 := (Complex.abs_im_le_norm _).trans_lt hrot
      simp only [Complex.sub_im, him_u, sub_zero] at h1; exact h1
    have hnorm_eq : ‖spatialGraphProjection 0 1 (Y (ν τ).1) - (ρ : ℂ) * Complex.exp ((θ : ℂ) * I)‖ =
        |(Complex.exp (-((θ : ℂ) * I)) * spatialGraphProjection 0 1 (Y (ν τ).1)).im| := by
      have h1 : ‖spatialGraphProjection 0 1 (Y (ν τ).1) - (ρ : ℂ) * Complex.exp ((θ : ℂ) * I)‖ =
          ‖Complex.exp (-((θ : ℂ) * I)) * spatialGraphProjection 0 1 (Y (ν τ).1) - (ρ : ℂ)‖ := by
        have hEq : Complex.exp (-((θ : ℂ) * I)) * spatialGraphProjection 0 1 (Y (ν τ).1) - (ρ : ℂ) =
            Complex.exp (-((θ : ℂ) * I)) * (spatialGraphProjection 0 1 (Y (ν τ).1) - (ρ : ℂ) * Complex.exp ((θ : ℂ) * I)) := by
          rw [mul_sub, mul_comm (ρ : ℂ), ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
        rw [hEq, norm_mul, show -((θ : ℂ) * I) = ((-θ : ℝ) : ℂ) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul]
      rw [h1]
      set ζ := Complex.exp (-((θ : ℂ) * I)) * spatialGraphProjection 0 1 (Y (ν τ).1) - (ρ : ℂ)
      have hζre : ζ.re = 0 := by simp [ζ]; exact sub_eq_zero.mpr hf_tρ
      have hζim : ζ.im = (Complex.exp (-((θ : ℂ) * I)) * spatialGraphProjection 0 1 (Y (ν τ).1)).im := by simp [ζ]
      rw [← Real.sqrt_sq (norm_nonneg ζ), Complex.sq_norm, Complex.normSq_apply, hζre, hζim]
      simp [Real.sqrt_mul_self_eq_abs]
    rw [hnorm_eq]; linarith only [him_a, hB_eq, hs_def, hra_pos]

/-- Helper: if `‖z - r_a e^{i θ_n}‖ ≤ 0.01 * r_a`, then `cm1PropIII11SectorLog θ_n z` lies inside
`cm1PropIII11FullSector r_k r_hi θ_k` (where `r_a = 5 * r_k`, `θ_n = θ_k + π / 8`). -/
theorem cm1_propIII11_step_seed_near_p0_log_in_prev
    {r_k r_hi θ_k : ℝ} (hrk_pos : 0 < r_k) (hr_next_lt : 1200 * r_k < r_hi)
    {z : ℂ} (hz : ‖z - ((5 * r_k : ℝ) : ℂ) * Complex.exp (((θ_k + Real.pi / 8 : ℝ) : ℂ) * I)‖ ≤ 0.01 * (5 * r_k)) :
    cm1PropIII11SectorLog (θ_k + Real.pi / 8) z ∈ cm1PropIII11FullSector r_k r_hi θ_k := by
  let r_a : ℝ := 5 * r_k
  let θ_n : ℝ := θ_k + Real.pi / 8
  have hra_pos : 0 < r_a := by dsimp only [r_a]; positivity
  have hsp := cm1_propIII11_sector_log_spec (θ_c := θ_n) (ρ := r_a) (δ := 0.01 * r_a)
    hra_pos (by positivity) (by linarith only [hra_pos]) hz
  let u : ℂ := z * Complex.exp (-((θ_n : ℂ) * I))
  have hdiff : ‖u - (r_a : ℂ)‖ ≤ 0.01 * r_a := by
    have h1 : u - (r_a : ℂ) = (z - (r_a : ℂ) * Complex.exp ((θ_n : ℂ) * I)) * Complex.exp (-((θ_n : ℂ) * I)) := by
      dsimp only [u]; rw [sub_mul, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
    rw [h1, norm_mul, show -((θ_n : ℂ) * I) = ((-θ_n : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]; exact hz
  have hure : 0.99 * r_a ≤ u.re := by
    have := (Complex.abs_re_le_norm _).trans hdiff
    simp only [Complex.sub_re, Complex.ofReal_re] at this
    linarith only [(abs_le.mp this).1]
  have huim : |u.im| ≤ 0.01 * r_a := by
    have := (Complex.abs_im_le_norm _).trans hdiff
    simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using this
  have hun_ge : 0.99 * r_a ≤ ‖u‖ := hure.trans (Complex.re_le_norm u)
  have hupos : 0 < ‖u‖ := by linarith only [hun_ge, hra_pos]
  have harg_half : |Complex.arg u| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by linarith only [hure, hra_pos]))
  have hsin_le : |Real.sin (Complex.arg u)| ≤ 0.01 / 0.99 := by
    rw [Complex.sin_arg, abs_div, abs_of_pos hupos, div_le_iff₀ hupos]
    have h1 : (0.01 / 0.99 : ℝ) * (0.99 * r_a) ≤ (0.01 / 0.99 : ℝ) * ‖u‖ :=
      mul_le_mul_of_nonneg_left hun_ge (by norm_num)
    linarith only [huim, h1]
  have harg_le : |Complex.arg u| ≤ 0.05 := by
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
    have h2 : 2 * |Complex.arg u| ≤ (0.01 / 0.99 : ℝ) * Real.pi := by
      have h3 := hmul.trans hsin_le
      have h4 := mul_le_mul_of_nonneg_right h3 hpi_pos.le
      have h5 : 2 / Real.pi * |Complex.arg u| * Real.pi = 2 * |Complex.arg u| := by field_simp [hpi_pos.ne']
      linarith only [h4, h5]
    nlinarith only [h2, hpi_lt]
  have hre_eq : (cm1PropIII11SectorLog θ_n z).re = Real.log ‖z‖ := by simp [cm1PropIII11SectorLog]
  have him_eq : (cm1PropIII11SectorLog θ_n z).im = θ_n + Complex.arg u := by simp [cm1PropIII11SectorLog, u]
  have hz_hi : ‖z‖ ≤ 1.01 * r_a := by
    have := norm_sub_norm_le z ((r_a : ℂ) * Complex.exp ((θ_n : ℂ) * I))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hra_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one] at this
    linarith only [this, hz]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hre_eq]; exact Real.log_lt_log hrk_pos (by dsimp only [r_a] at hsp ⊢; linarith only [hsp.1, hrk_pos])
  · rw [hre_eq]; exact Real.log_lt_log (by linarith only [hsp.1, hra_pos]) (by dsimp only [r_a] at hz_hi ⊢; linarith only [hz_hi, hr_next_lt, hrk_pos])
  · rw [him_eq]; dsimp only [θ_n]; linarith only [(abs_le.mp harg_le).1, Real.pi_gt_three]
  · rw [him_eq]; dsimp only [θ_n]; linarith only [(abs_le.mp harg_le).2, Real.pi_gt_three]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_propIII11_step_joined_of_connectedComponentIn_open
#print axioms TwoAxisHelicoid.cm1_propIII11_step_ray_span_in_V
#print axioms TwoAxisHelicoid.cm1_propIII11_step_seed_near_p0_log_in_prev
