import TwoAxisHelicoid.CM1PropIII11InitAux

/-!
# CM I Proposition III.1.1 — Stage 4A: Initial Three-Component Sector (`CM1PropIII11Init`)

Given a transverse closed minimal disk `U_loc ⊆ ball 0 R_loc` in a razor-thin slab with a vertical
point `pstar ∈ U_loc` (`Y pstar = 0`), constructs the initial smooth minimal graph `(Ψ₀, u₀)` over
`cm1PropIII11FullSector r_lo r_hi θ₀` (`r_lo = 200 * s_in`, `0.10 * R_loc ≤ r_hi ≤ 0.17 * R_loc`)
together with the initial three curves `Γ` (ordered `i_bot, i_mid, i_top`) and canonical barrier
sandwiches, delegating modular helpers to `TwoAxisHelicoid.CM1PropIII11InitAux`.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Function Topology Metric InnerProductSpace Manifold
open scoped Topology ContDiff Manifold RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-- Universal slab ratio `h_slab / s_in` sufficient for `cm1_propIII11_initial_sector`. -/
def cm1PropIII11InitSlabRatio : ℝ :=
  min (1 / (4 * 10 ^ 9 : ℝ)) (cm1PropIII11SepSlabRatio * 84)

theorem cm1PropIII11InitSlabRatio_pos : 0 < cm1PropIII11InitSlabRatio := by
  unfold cm1PropIII11InitSlabRatio
  exact lt_min (by positivity) (mul_pos cm1PropIII11SepSlabRatio_pos (by norm_num))

/-- **Stage 4A (Initial Sector Graph)**: builds the initial smooth minimal graph `(Ψ₀, u₀)` over
`cm1PropIII11FullSector r_lo r_hi θ₀` (`θ₀ ∈ (-π, π]`) from a single vertical point `pstar` at `0`,
together with its canonical bottom/top curves and barrier sandwiches and explicit core connection
to `pstar` inside `U_loc ∩ X⁻¹ ball 0 (2.5 * s_in)`. -/
theorem cm1_propIII11_initial_sector
    {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (embedded : IsClosedEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {R_loc : ℝ} (hR_loc : 0 < R_loc)
    {U_loc : Set M} {pstar : M} (hUloc_open : IsOpen U_loc) (hps_mem : pstar ∈ U_loc) (hps_zero : Y pstar = 0)
    (D_loc : closedBall (0 : ℂ) 1 ≃ₜ closure U_loc)
    (hDloc : ∀ z : closedBall (0 : ℂ) 1, z.1 ∈ ball (0 : ℂ) 1 ↔ (D_loc z).1 ∈ U_loc)
    (hUloc_maps : MapsTo (coordinateToEuclidean ∘ Y) U_loc (ball (0 : 𝔼) R_loc))
    (hUloc_fr : ∀ q ∈ frontier U_loc, coordinateToEuclidean (Y q) ∈ sphere (0 : 𝔼) R_loc)
    (htransv_loc : ∀ q : M, dist (coordinateToEuclidean (Y q)) (0 : 𝔼) = R_loc → ∃ a : M,
      q ∈ (chartAt ℂ a).source ∧ ∃ v : ℂ,
        ⟪coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ a).symm) ((chartAt ℂ a) q) v),
          (0 : 𝔼) - coordinateToEuclidean (Y q)⟫ ≠ 0)
    (hps_vert : ¬ Injective
      (fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y) ∘ (chartAt ℂ pstar).symm) ((chartAt ℂ pstar) pstar)))
    {s_in r_lo r_hi h_slab : ℝ} (hs_pos : 0 < s_in)
    (hr_lo_ge : 200 * s_in ≤ r_lo) (hr_lt : r_lo < r_hi)
    (hr_hi_lo : 0.10 * R_loc ≤ r_hi) (hr_hi_hi : r_hi ≤ 0.17 * R_loc)
    (hh_le : h_slab ≤ cm1PropIII11InitSlabRatio * s_in)
    (hUloc_slab : ∀ q ∈ closure U_loc, |Y q 2| ≤ h_slab) :
    ∃ (θ₀ : ℝ) (Ψ₀ : ℂ → M) (u₀ : ℂ → ℝ) (Γ_bot Γ_mid Γ_top : Set M),
      -Real.pi < θ₀ ∧ θ₀ ≤ Real.pi ∧
      Γ_bot ⊆ U_loc ∧ Γ_mid ⊆ U_loc ∧ Γ_top ⊆ U_loc ∧
      catenoid_monotone_tight (coordinateToEuclidean ∘ Y) Γ_bot (s_in / 4) ∧
      catenoid_monotone_tight (coordinateToEuclidean ∘ Y) Γ_mid (s_in / 4) ∧
      catenoid_monotone_tight (coordinateToEuclidean ∘ Y) Γ_top (s_in / 4) ∧
      (∃ b ∈ Γ_bot, b ∈ connectedComponentIn (U_loc ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (0 : 𝔼) (2.5 * s_in)) pstar) ∧
      (∃ b ∈ Γ_mid, b ∈ connectedComponentIn (U_loc ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (0 : 𝔼) (2.5 * s_in)) pstar) ∧
      (∃ b ∈ Γ_top, b ∈ connectedComponentIn (U_loc ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (0 : 𝔼) (2.5 * s_in)) pstar) ∧
      (∀ q ∈ Γ_bot ∪ Γ_mid ∪ Γ_top,
        ∃ ρ ∈ Icc (0 : ℝ) (1.09 * r_hi), ‖spatialGraphProjection 0 1 (Y q) - (ρ : ℂ) * Complex.exp ((θ₀ : ℂ) * I)‖ ≤ 1.5 * s_in) ∧
      ContinuousOn Ψ₀ (cm1PropIII11FullSector r_lo r_hi θ₀) ∧
      (∀ w ∈ cm1PropIII11FullSector r_lo r_hi θ₀,
        Ψ₀ w ∈ U_loc ∧ Y (Ψ₀ w) = logarithmicGraph u₀ w ∧ ContDiffAt ℝ ∞ u₀ w ∧ |u₀ w| ≤ h_slab ∧
        Injective (fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y) ∘ (chartAt ℂ (Ψ₀ w)).symm) ((chartAt ℂ (Ψ₀ w)) (Ψ₀ w)))) ∧
      (∀ r ∈ Icc (1.02 * r_lo) (0.98 * r_hi),
        (∃ a_m ∈ Γ_mid, ‖spatialGraphProjection 0 1 (Y a_m) - (r : ℂ) * Complex.exp ((θ₀ : ℂ) * I)‖ ≤ 1.5 * s_in ∧
          Ψ₀ (cm1PropIII11SectorLog θ₀ (spatialGraphProjection 0 1 (Y a_m))) = a_m) ∧
        ∃ (a_b a_t : M) (v_lo v_hi : ℂ → ℝ),
          a_b ∈ Γ_bot ∧ a_t ∈ Γ_top ∧
          ‖spatialGraphProjection 0 1 (Y a_b) - (r : ℂ) * Complex.exp ((θ₀ : ℂ) * I)‖ ≤ 1.5 * s_in ∧
          ‖spatialGraphProjection 0 1 (Y a_t) - (r : ℂ) * Complex.exp ((θ₀ : ℂ) * I)‖ ≤ 1.5 * s_in ∧
          ContDiffOn ℝ ∞ v_lo (ball ((r : ℂ) * Complex.exp ((θ₀ : ℂ) * I)) (0.85 * (0.95 * r))) ∧
          ContDiffOn ℝ ∞ v_hi (ball ((r : ℂ) * Complex.exp ((θ₀ : ℂ) * I)) (0.85 * (0.95 * r))) ∧
          (∀ q ∈ U_loc, spatialGraphProjection 0 1 (Y q) ∈ ball ((r : ℂ) * Complex.exp ((θ₀ : ℂ) * I)) (0.85 * (0.95 * r)) →
            Y q 2 ≠ v_lo (spatialGraphProjection 0 1 (Y q)) ∧ Y q 2 ≠ v_hi (spatialGraphProjection 0 1 (Y q))) ∧
          Y a_b 2 < v_lo (spatialGraphProjection 0 1 (Y a_b)) ∧
          v_lo ((r : ℂ) * Complex.exp ((θ₀ : ℂ) * I)) < u₀ ((Real.log r : ℂ) + (θ₀ : ℂ) * I) ∧
          u₀ ((Real.log r : ℂ) + (θ₀ : ℂ) * I) < v_hi ((r : ℂ) * Complex.exp ((θ₀ : ℂ) * I)) ∧
          v_hi (spatialGraphProjection 0 1 (Y a_t)) < Y a_t 2) := by
  classical
  have contY : Continuous Y := embedded.continuous
  let X : M → 𝔼 := coordinateToEuclidean ∘ Y
  have hr_lo_pos : 0 < r_lo := by linarith only [hs_pos, hr_lo_ge]
  have hr_hi_pos : 0 < r_hi := hr_lo_pos.trans hr_lt
  have hs_le_R : s_in ≤ 0.0009 * R_loc := by linarith only [hr_lo_ge, hr_lt, hr_hi_hi, hR_loc]
  have hh_le_tiny : h_slab ≤ s_in / (4 * 10 ^ 9) := by
    have h1 : cm1PropIII11InitSlabRatio ≤ 1 / (4 * 10 ^ 9 : ℝ) := min_le_left _ _
    have h2 := hh_le.trans (mul_le_mul_of_nonneg_right h1 hs_pos.le)
    linarith only [h2]
  have hh_le_sep : h_slab ≤ cm1PropIII11SepSlabRatio * (0.42 * r_lo) := by
    have h1 : cm1PropIII11InitSlabRatio ≤ cm1PropIII11SepSlabRatio * 84 := min_le_right _ _
    have h2 := hh_le.trans (mul_le_mul_of_nonneg_right h1 hs_pos.le)
    have h3 : cm1PropIII11SepSlabRatio * 84 * s_in ≤ cm1PropIII11SepSlabRatio * (0.42 * r_lo) := by
      have hpos := cm1PropIII11SepSlabRatio_pos; nlinarith only [hpos, hr_lo_ge]
    exact h2.trans h3
  have hh0 : 0 ≤ h_slab := (abs_nonneg _).trans (hUloc_slab pstar (subset_closure hps_mem))
  have hclU_comp : IsCompact (closure U_loc) := by
    have h1 : IsCompact (univ : Set (closedBall (0 : ℂ) 1)) :=
      (isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)).isCompact_univ
    have hEq : closure U_loc = (Subtype.val : closure U_loc → M) '' (D_loc '' univ) := by
      rw [Set.image_univ, D_loc.surjective.range_eq]; simp
    rw [hEq]; exact (h1.image D_loc.continuous).image continuous_subtype_val
  have hintU : interior (closure U_loc) = U_loc :=
    cm1_init_interior_closure_eq contY regular hUloc_open hUloc_maps hUloc_fr htransv_loc
  -- Step 1: Second vertical point `p₂` on circle `‖π(Y q)‖ = s_in / 2`!
  obtain ⟨p₂, hp₂U, hp₂_norm, hp₂_vert, hp₂_conn⟩ :=
    cm1_init_second_vertical_point embedded regular minimal hR_loc hUloc_open hps_mem hps_zero
      D_loc hDloc hclU_comp hUloc_fr hps_vert hs_pos hs_le_R hh_le_tiny hUloc_slab
  -- Step 2: Ray angle `θ₀ := arg (π (Y p₂))`, target `w_target = (1.09 * r_hi) e^{i θ₀}`, scale `B = s_in / 100000`!
  let s₂ : ℝ := s_in / 2
  have hs2_eq : s₂ = s_in / 2 := rfl
  let θ₀ : ℝ := Complex.arg (spatialGraphProjection 0 1 (Y p₂))
  have hθ₀_lo : -Real.pi < θ₀ := Complex.neg_pi_lt_arg _
  have hθ₀_hi : θ₀ ≤ Real.pi := Complex.arg_le_pi _
  have hp₂_ray : spatialGraphProjection 0 1 (Y p₂) = (s₂ : ℂ) * Complex.exp ((θ₀ : ℂ) * I) := by
    have := Complex.norm_mul_exp_arg_mul_I (spatialGraphProjection 0 1 (Y p₂))
    rw [hp₂_norm] at this; exact this.symm
  let w_target : Fin 3 → ℝ := ![1.09 * r_hi * Real.cos θ₀, 1.09 * r_hi * Real.sin θ₀, 0]
  have hπw : spatialGraphProjection 0 1 w_target = ((1.09 * r_hi : ℝ) : ℂ) * Complex.exp ((θ₀ : ℂ) * I) := by
    apply Complex.ext
    · change 1.09 * r_hi * Real.cos θ₀ = _; simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    · change 1.09 * r_hi * Real.sin θ₀ = _; simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hnorm_w : ‖coordinateToEuclidean w_target‖ = 1.09 * r_hi := by
    rw [EuclideanSpace.norm_eq]; simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    change √((1.09 * r_hi * Real.cos θ₀) ^ 2 + (1.09 * r_hi * Real.sin θ₀) ^ 2 + 0 ^ 2) = 1.09 * r_hi
    have h1 : (1.09 * r_hi * Real.cos θ₀) ^ 2 + (1.09 * r_hi * Real.sin θ₀) ^ 2 + 0 ^ 2 = (1.09 * r_hi) ^ 2 := by
      linear_combination (1.09 * r_hi) ^ 2 * Real.cos_sq_add_sin_sq θ₀
    rw [h1, Real.sqrt_sq (by positivity)]
  let B : ℝ := s_in / 100000
  let r_cat : ℝ := B / 100
  have hB_pos : 0 < B := by positivity
  have hrcat_pos : 0 < r_cat := by positivity
  have hgap : 64 * r_cat < B := by dsimp only [r_cat]; linarith only [hB_pos]
  have hthin : ∀ q ∈ closure U_loc, |Y q 2| ≤ r_cat / 400 := fun q hq =>
    (hUloc_slab q hq).trans (by dsimp only [r_cat, B]; linarith only [hh_le_tiny, hs_pos])
  obtain ⟨T_U⟩ := cm1_propIII11_open_disk_homeomorph_complex hUloc_open D_loc hDloc
  let V : TopologicalSpace.Opens M := ⟨U_loc, hUloc_open⟩
  let Φ : ℂ ≃ₜ V := T_U.symm
  let e_pl : ℂ ≃ₜ Schoenflies.Plane := Complex.orthonormalBasisOneI.repr.toHomeomorph
  let χ : Schoenflies.Plane → M := fun z => (Φ (e_pl.symm z)).1
  have hχ_emb : IsOpenEmbedding χ :=
    hUloc_open.isOpenEmbedding_subtypeVal.comp (Φ.isOpenEmbedding.comp e_pl.symm.isOpenEmbedding)
  have hχ_range : range χ = U_loc := by
    ext m; constructor
    · rintro ⟨z, rfl⟩; exact (Φ _).2
    · intro hm; exact ⟨e_pl (Φ.symm ⟨m, hm⟩), by simp [χ]⟩
  have hfr_cl : frontier (closure U_loc) = frontier U_loc := by
    rw [frontier, frontier, closure_closure, hintU, hUloc_open.interior_eq]
  have hfr_ne : (frontier (closure U_loc)).Nonempty := by
    rw [hfr_cl]
    exact ⟨(D_loc ⟨1, by simp [mem_closedBall]⟩).1, (D_loc ⟨1, by simp [mem_closedBall]⟩).2,
      by rw [hUloc_open.interior_eq]; intro h; have := (hDloc ⟨1, by simp [mem_closedBall]⟩).mpr h; simp at this⟩
  have hYp_norm_le : ∀ q : M, q = pstar ∨ q = p₂ → ‖X q‖ ≤ 0.51 * s_in := fun q hq => by
    rcases hq with hq | hq
    · rw [hq]; simp [X, hps_zero]; linarith only [hs_pos]
    · rw [hq]
      have hsq : ‖X p₂‖ ^ 2 = ‖spatialGraphProjection 0 1 (Y p₂)‖ ^ 2 + (Y p₂ 2) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        change ‖Y p₂ 0‖ ^ 2 + ‖Y p₂ 1‖ ^ 2 + ‖Y p₂ 2‖ ^ 2 = Y p₂ 0 * Y p₂ 0 + Y p₂ 1 * Y p₂ 1 + (Y p₂ 2) ^ 2
        simp only [Real.norm_eq_abs, sq_abs]; ring
      have h2 : (Y p₂ 2) ^ 2 ≤ h_slab ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hUloc_slab p₂ (subset_closure hp₂U)) 2
      nlinarith only [hsq, hp₂_norm, h2, hs2_eq, hh_le_tiny, hs_pos, hh0, norm_nonneg (X p₂)]
  have hcall : ∀ (q_v : M), q_v ∈ U_loc → (q_v = pstar ∨ q_v = p₂) →
      ¬ Injective (fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y) ∘ (chartAt ℂ q_v).symm) ((chartAt ℂ q_v) q_v)) →
      ∃ (p_c e_dir : Fin 3 → ℝ) (z₁ z₂ x_c y_c : V) (γ_in : Path x_c y_c) (ν₁ : Path x_c z₁) (ν₂ : Path y_c z₂),
        p_c 2 = 0 ∧ e_dir 2 = 0 ∧ ‖coordinateToEuclidean e_dir‖ = 1 ∧
        ‖coordinateToEuclidean (p_c - Y q_v)‖ ≤ 390 * B ∧
        w_target = p_c + ‖coordinateToEuclidean (w_target - p_c)‖ • e_dir ∧
        ‖coordinateToEuclidean (Y x_c.1 - p_c)‖ < 2 * r_cat ∧
        ‖coordinateToEuclidean (Y y_c.1 - p_c)‖ < 2 * r_cat ∧
        ‖coordinateToEuclidean (Y z₁.1 - w_target)‖ < 2 * r_cat ∧
        ‖coordinateToEuclidean (Y z₂.1 - w_target)‖ < 2 * r_cat ∧
        JoinedIn {q : M | q ∈ U_loc ∧ ‖coordinateToEuclidean (Y q - Y q_v)‖ < 400 * B} q_v x_c.1 ∧
        (∀ t, ‖coordinateToEuclidean (Y (γ_in t).1 - Y q_v)‖ < 400 * B) ∧
        (∀ t, ∃ u ∈ segment ℝ p_c w_target, ‖coordinateToEuclidean (Y (ν₁ t).1 - u)‖ < B / 7) ∧
        (∀ t, ∃ u ∈ segment ℝ p_c w_target, ‖coordinateToEuclidean (Y (ν₂ t).1 - u)‖ < B / 7) ∧
        catenoid_monotone_tight (fun x : V => coordinateToEuclidean (Y x.1)) (range ν₁) (B / 8) ∧
        catenoid_monotone_tight (fun x : V => coordinateToEuclidean (Y x.1)) (range ν₂) (B / 8) ∧
        connectedComponentIn {q : V | 3 * B / 5 < ⟪coordinateToEuclidean (Y q.1 - p_c), coordinateToEuclidean e_dir⟫} z₁ ≠
          connectedComponentIn {q : V | 3 * B / 5 < ⟪coordinateToEuclidean (Y q.1 - p_c), coordinateToEuclidean e_dir⟫} z₂ := by
    intro q_v hqvU hqv_or hqv_vert
    have hqv_norm := hYp_norm_le q_v hqv_or
    refine cm1_propIII11_exact_target_attached contY regular minimal hUloc_open Φ hclU_comp rfl hintU hfr_ne
      hχ_emb hχ_range hrcat_pos hgap hthin hqvU (cm1_init_vert_to_orthProj (regular q_v) hqv_vert) rfl ?_ ?_
    · have htri : ‖coordinateToEuclidean w_target‖ ≤ ‖coordinateToEuclidean (w_target - Y q_v)‖ + ‖X q_v‖ := by
        conv_lhs => rw [show w_target = (w_target - Y q_v) + Y q_v by abel, map_add]
        exact norm_add_le _ _
      rw [hnorm_w] at htri; dsimp only [B]; linarith only [htri, hqv_norm, hr_lo_ge, hr_lt, hs_pos]
    · intro u hu q hqfr
      rw [hfr_cl] at hqfr
      have hqR : ‖X q‖ = R_loc := by simpa only [X, Function.comp_apply, dist_zero_right] using mem_sphere.mp (hUloc_fr q hqfr)
      have hu_norm : ‖coordinateToEuclidean u‖ ≤ 0.25 * R_loc := by
        rcases hu with h1 | ⟨v, ⟨s, t, hs, ht, hst, rfl⟩, h2⟩
        · have htri : ‖coordinateToEuclidean u‖ ≤ ‖coordinateToEuclidean (u - Y q_v)‖ + ‖X q_v‖ := by
            conv_lhs => rw [show u = (u - Y q_v) + Y q_v by abel, map_add]
            exact norm_add_le _ _
          dsimp only [B] at h1; linarith only [htri, h1, hqv_norm, hs_le_R, hs_pos, hR_loc]
        · have hv_norm : ‖coordinateToEuclidean (s • Y q_v + t • w_target)‖ ≤ 1.09 * r_hi := by
            rw [map_add, map_smul, map_smul]
            refine (norm_add_le _ _).trans ?_
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht, hnorm_w]
            have ha := mul_le_mul_of_nonneg_left (hqv_norm.trans (show 0.51 * s_in ≤ 1.09 * r_hi by linarith only [hr_lo_ge, hr_lt, hs_pos])) hs
            dsimp only [X, Function.comp_apply] at ha
            have hb := mul_le_mul_of_nonneg_left (le_refl (1.09 * r_hi)) ht
            have hc : s * (1.09 * r_hi) + t * (1.09 * r_hi) = 1.09 * r_hi := by rw [← add_mul, hst, one_mul]
            linarith only [ha, hb, hc]
          have htri : ‖coordinateToEuclidean u‖ ≤ ‖coordinateToEuclidean (u - (s • Y q_v + t • w_target))‖ +
              ‖coordinateToEuclidean (s • Y q_v + t • w_target)‖ := by
            conv_lhs => rw [show u = (u - (s • Y q_v + t • w_target)) + (s • Y q_v + t • w_target) by abel, map_add]
            exact norm_add_le _ _
          dsimp only [B] at h2; linarith only [htri, h2, hv_norm, hr_hi_hi, hs_le_R, hs_pos, hR_loc]
      have htri : ‖X q‖ ≤ ‖coordinateToEuclidean (Y q - u)‖ + ‖coordinateToEuclidean u‖ := by
        conv_lhs => rw [show X q = coordinateToEuclidean ((Y q - u) + u) by simp [X], map_add]
        exact norm_add_le _ _
      dsimp only [B]; linarith only [htri, hqR, hu_norm, hs_le_R, hs_pos, hR_loc]
  -- Call 1 (at `pstar`) and Call 2 (at `p₂`)!
  obtain ⟨pc₁, e₁, z₁₁, z₁₂, xc₁, yc₁, γin₁, ν₁₁, ν₁₂, hpc1_2, he1_2, he1_u, hpc1_n, hw1_eq,
      hxc1_n, hyc1_n, hz11_n, hz12_n, hjoin1, hγin1, hν11_t, hν12_t, hν11_ti, hν12_ti, hz1_sep⟩ :=
    hcall pstar hps_mem (Or.inl rfl) hps_vert
  obtain ⟨pc₂, e₂, z₂₁, z₂₂, xc₂, yc₂, γin₂, ν₂₁, ν₂₂, hpc2_2, he2_2, he2_u, hpc2_n, hw2_eq,
      hxc2_n, hyc2_n, hz21_n, hz22_n, hjoin2, hγin2, hν21_t, hν22_t, hν21_ti, hν22_ti, hz2_sep⟩ :=
    hcall p₂ hp₂U (Or.inr rfl) hp₂_vert
  have hp2_rot : Complex.exp (-((θ₀ : ℂ) * I)) * spatialGraphProjection 0 1 (Y p₂) = (s₂ : ℂ) := by
    rw [hp₂_ray, mul_comm (s₂ : ℂ), ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  obtain ⟨hH1_est, hpc1_im, hpc1_re⟩ :=
    cm1_init_halfspace_est hR_loc hs_pos hr_lo_ge hr_lt hr_hi_lo hs_le_R hUloc_maps hπw hnorm_w
      (hYp_norm_le pstar (Or.inl rfl)) (by simp [hps_zero]) (by simp [hps_zero]; linarith only [hs_pos])
      hpc1_2 he1_2 he1_u hpc1_n hw1_eq
  obtain ⟨hH2_est, hpc2_im, hpc2_re⟩ :=
    cm1_init_halfspace_est hR_loc hs_pos hr_lo_ge hr_lt hr_hi_lo hs_le_R hUloc_maps hπw hnorm_w
      (hYp_norm_le p₂ (Or.inr rfl)) (by rw [hp2_rot]; simp) (by rw [hp2_rot]; simp [s₂])
      hpc2_2 he2_2 he2_u hpc2_n hw2_eq
  have hpc1_re_le : (Complex.exp (-((θ₀ : ℂ) * I)) * spatialGraphProjection 0 1 pc₁).re ≤ 0.01 * s_in := by
    simp only [hps_zero, map_zero, mul_zero, Complex.zero_re, zero_add] at hpc1_re
    linarith only [hpc1_re, hs_pos]
  have hpc2_re_le : (Complex.exp (-((θ₀ : ℂ) * I)) * spatialGraphProjection 0 1 pc₂).re ≤ 0.51 * s_in := by
    rw [hp2_rot] at hpc2_re; simp only [Complex.ofReal_re] at hpc2_re
    dsimp only [s₂] at hpc2_re; linarith only [hpc2_re, hs_pos]
  have hpc2_re_ge : 0.49 * s_in ≤ (Complex.exp (-((θ₀ : ℂ) * I)) * spatialGraphProjection 0 1 pc₂).re := by
    have hrot : ‖Complex.exp (-((θ₀ : ℂ) * I)) * spatialGraphProjection 0 1 pc₂ - (s₂ : ℂ)‖ ≤ 390 * B := by
      rw [← hp2_rot, ← mul_sub, norm_mul, show -((θ₀ : ℂ) * I) = ((-θ₀ : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul, ← dist_eq_norm]
      exact (cm1_propIII11_proj_dist_le pc₂ (Y p₂)).trans (by simpa [dist_eq_norm, ← map_sub] using hpc2_n)
    have hre := (Complex.abs_re_le_norm _).trans hrot
    simp only [Complex.sub_re, Complex.ofReal_re] at hre
    dsimp only [B, s₂] at hre; linarith only [(abs_le.mp hre).1, hs_pos]
  -- Step 3: `H_0 ⊆ H₁`, `H_0 ⊆ H₂`, AND `z₂₁ ~_{H₁} z₂₂` via `ν₂₁⁻¹ ⬝ γin₂ ⬝ ν₂₂ ⊆ H₁`!
  let H₀V : Set V := {q : V | s_in < (Complex.exp (-((θ₀ : ℂ) * I)) * spatialGraphProjection 0 1 (Y q.1)).re}
  let H₁V : Set V := {q : V | 3 * B / 5 < ⟪coordinateToEuclidean (Y q.1 - pc₁), coordinateToEuclidean e₁⟫}
  let H₂V : Set V := {q : V | 3 * B / 5 < ⟪coordinateToEuclidean (Y q.1 - pc₂), coordinateToEuclidean e₂⟫}
  have hH0_sub_H1 : H₀V ⊆ H₁V := fun q hq => by
    have h1 := hH1_est q.1 q.2
    have hq' : s_in < (Complex.exp (-((θ₀ : ℂ) * I)) * spatialGraphProjection 0 1 (Y q.1)).re := hq
    show 3 * B / 5 < ⟪coordinateToEuclidean (Y q.1 - pc₁), coordinateToEuclidean e₁⟫
    dsimp only [B]; linarith only [h1, hq', hpc1_re_le, hs_pos]
  have hH0_sub_H2 : H₀V ⊆ H₂V := fun q hq => by
    have h1 := hH2_est q.1 q.2
    have hq' : s_in < (Complex.exp (-((θ₀ : ℂ) * I)) * spatialGraphProjection 0 1 (Y q.1)).re := hq
    show 3 * B / 5 < ⟪coordinateToEuclidean (Y q.1 - pc₂), coordinateToEuclidean e₂⟫
    dsimp only [B]; linarith only [h1, hq', hpc2_re_le, hs_pos]
  have hz_in_H0 : ∀ z : V, ‖coordinateToEuclidean (Y z.1 - w_target)‖ < 2 * r_cat → z ∈ H₀V := fun z hz => by
    have hrot : ‖Complex.exp (-((θ₀ : ℂ) * I)) * spatialGraphProjection 0 1 (Y z.1) - ((1.09 * r_hi : ℝ) : ℂ)‖ < 2 * r_cat := by
      have h1 : ((1.09 * r_hi : ℝ) : ℂ) = Complex.exp (-((θ₀ : ℂ) * I)) * spatialGraphProjection 0 1 w_target := by
        rw [hπw, mul_comm ((1.09 * r_hi : ℝ) : ℂ), ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
      rw [h1, ← mul_sub, norm_mul, show -((θ₀ : ℂ) * I) = ((-θ₀ : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul, ← dist_eq_norm]
      exact (cm1_propIII11_proj_dist_le (Y z.1) w_target).trans_lt (by simpa [dist_eq_norm, ← map_sub] using hz)
    have hre := (Complex.abs_re_le_norm _).trans_lt hrot
    simp only [Complex.sub_re, Complex.ofReal_re] at hre
    show s_in < (Complex.exp (-((θ₀ : ℂ) * I)) * spatialGraphProjection 0 1 (Y z.1)).re
    dsimp only [r_cat, B] at hre; linarith only [(abs_lt.mp hre).1, hr_lo_ge, hr_lt, hs_pos]
  have hγ2_in_H1 : connectedComponentIn H₁V z₂₁ = connectedComponentIn H₁V z₂₂ := by
    let γ₂ : Path z₂₁ z₂₂ := ν₂₁.symm.trans (γin₂.trans ν₂₂)
    have hγ₂_H1 : ∀ t, γ₂ t ∈ H₁V := fun t => by
      have hmem : ∀ q : V, (‖coordinateToEuclidean (Y q.1 - Y p₂)‖ < 400 * B ∨
          ∃ u ∈ segment ℝ pc₂ w_target, ‖coordinateToEuclidean (Y q.1 - u)‖ < B / 7) → q ∈ H₁V := by
        intro q hq
        have hre_q : 0.45 * s_in ≤ (Complex.exp (-((θ₀ : ℂ) * I)) * spatialGraphProjection 0 1 (Y q.1)).re := by
          rcases hq with hball | ⟨u, ⟨s, t', hs, ht', hst, rfl⟩, hlt⟩
          · have hrot : ‖Complex.exp (-((θ₀ : ℂ) * I)) * spatialGraphProjection 0 1 (Y q.1) - (s₂ : ℂ)‖ < 400 * B := by
              rw [← hp2_rot, ← mul_sub, norm_mul, show -((θ₀ : ℂ) * I) = ((-θ₀ : ℝ) : ℂ) * I by push_cast; ring,
                Complex.norm_exp_ofReal_mul_I, one_mul, ← dist_eq_norm]
              exact (cm1_propIII11_proj_dist_le (Y q.1) (Y p₂)).trans_lt (by simpa [dist_eq_norm, ← map_sub] using hball)
            have hre := (Complex.abs_re_le_norm _).trans_lt hrot
            simp only [Complex.sub_re, Complex.ofReal_re] at hre
            dsimp only [B, s₂] at hre; linarith only [(abs_lt.mp hre).1, hs_pos]
          · have hrot : ‖Complex.exp (-((θ₀ : ℂ) * I)) * spatialGraphProjection 0 1 (Y q.1) -
                Complex.exp (-((θ₀ : ℂ) * I)) * spatialGraphProjection 0 1 (s • pc₂ + t' • w_target)‖ < B / 7 := by
              rw [← mul_sub, norm_mul, show -((θ₀ : ℂ) * I) = ((-θ₀ : ℝ) : ℂ) * I by push_cast; ring,
                Complex.norm_exp_ofReal_mul_I, one_mul, ← dist_eq_norm]
              exact (cm1_propIII11_proj_dist_le _ _).trans_lt (by simpa [dist_eq_norm, ← map_sub] using hlt)
            have hre := (Complex.abs_re_le_norm _).trans_lt hrot
            simp only [Complex.sub_re] at hre
            have hu_re : 0.49 * s_in ≤ (Complex.exp (-((θ₀ : ℂ) * I)) * spatialGraphProjection 0 1 (s • pc₂ + t' • w_target)).re := by
              set α : ℂ := Complex.exp (-((θ₀ : ℂ) * I)) * spatialGraphProjection 0 1 pc₂
              have hlin : Complex.exp (-((θ₀ : ℂ) * I)) * spatialGraphProjection 0 1 (s • pc₂ + t' • w_target) =
                  (s : ℂ) * α + (t' : ℂ) * ((1.09 * r_hi : ℝ) : ℂ) := by
                dsimp only [α]
                rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul, hπw, mul_add]
                congr 1
                · ring
                · rw [show Complex.exp (-((θ₀ : ℂ) * I)) * ((t' : ℂ) * (((1.09 * r_hi : ℝ) : ℂ) * Complex.exp ((θ₀ : ℂ) * I))) =
                    ((t' : ℂ) * ((1.09 * r_hi : ℝ) : ℂ)) * (Complex.exp (-((θ₀ : ℂ) * I)) * Complex.exp ((θ₀ : ℂ) * I)) by ring,
                    ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
              rw [hlin]; simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
              have ha := mul_le_mul_of_nonneg_left hpc2_re_ge hs
              have hb := mul_le_mul_of_nonneg_left (by linarith only [hr_lo_ge, hr_lt, hs_pos] : 0.49 * s_in ≤ 1.09 * r_hi) ht'
              have hc : s * (0.49 * s_in) + t' * (0.49 * s_in) = 0.49 * s_in := by rw [← add_mul, hst, one_mul]
              linarith only [ha, hb, hc]
            dsimp only [B] at hre; linarith only [(abs_lt.mp hre).1, hu_re, hs_pos]
        have h1 := hH1_est q.1 q.2
        show 3 * B / 5 < ⟪coordinateToEuclidean (Y q.1 - pc₁), coordinateToEuclidean e₁⟫
        dsimp only [B]; linarith only [h1, hre_q, hpc1_re_le, hs_pos]
      have htr : ∀ {u v w : V} (p : Path u v) (q : Path v w) (s : Icc (0 : ℝ) 1),
          (p.trans q) s ∈ range p ∪ range q := fun p q s => by
        show (if (s : ℝ) ≤ 1 / 2 then p (projIcc 0 1 zero_le_one (2 * s.1))
          else q (projIcc 0 1 zero_le_one (2 * s.1 - 1))) ∈ range p ∪ range q
        split_ifs
        · exact Or.inl (mem_range_self _)
        · exact Or.inr (mem_range_self _)
      rcases htr ν₂₁.symm (γin₂.trans ν₂₂) t with ⟨s, hs⟩ | ⟨s, hs⟩
      · rw [← hs]; exact hmem _ (Or.inr (hν21_t (unitInterval.symm s)))
      · rw [← hs]; rcases htr γin₂ ν₂₂ s with ⟨u, hu⟩ | ⟨u, hu⟩
        · rw [← hu]; exact hmem _ (Or.inl (hγin2 u))
        · rw [← hu]; exact hmem _ (Or.inr (hν22_t u))
    have hconn : IsPreconnected (range γ₂) := by
      rw [← image_univ]; exact isPreconnected_univ.image _ γ₂.continuous.continuousOn
    exact connectedComponentIn_eq (hconn.subset_connectedComponentIn ⟨0, γ₂.source⟩
      (by rintro _ ⟨t, rfl⟩; exact hγ₂_H1 t) ⟨1, γ₂.target⟩)
  -- Step 4: Pure 4-point pigeonhole picks 3 distinct `H₀V`-components among `{z₁₁, z₁₂, z₂₁, z₂₂}`!
  let zCand : Fin 4 → V := ![z₁₁, z₁₂, z₂₁, z₂₂]
  let ΓCand : Fin 4 → Set M :=
    ![(Subtype.val : V → M) '' range ν₁₁, (Subtype.val : V → M) '' range ν₁₂,
      (Subtype.val : V → M) '' range ν₂₁, (Subtype.val : V → M) '' range ν₂₂]
  have hzCand_H0 : ∀ k : Fin 4, zCand k ∈ H₀V := fun k => by
    fin_cases k
    · exact hz_in_H0 z₁₁ hz11_n
    · exact hz_in_H0 z₁₂ hz12_n
    · exact hz_in_H0 z₂₁ hz21_n
    · exact hz_in_H0 z₂₂ hz22_n
  have hCD : ∀ x y : V, x ∈ H₀V → y ∈ H₀V → connectedComponentIn H₀V x = connectedComponentIn H₀V y →
      connectedComponentIn H₁V x = connectedComponentIn H₁V y := fun x y _ hy hEq => by
    have hyx : y ∈ connectedComponentIn H₀V x := by rw [hEq]; exact mem_connectedComponentIn hy
    exact connectedComponentIn_eq (connectedComponentIn_mono x hH0_sub_H1 hyx)
  have hz2_H0_sep : connectedComponentIn H₀V z₂₁ ≠ connectedComponentIn H₀V z₂₂ := fun hEq => by
    have h2 : z₂₂ ∈ connectedComponentIn H₀V z₂₁ := by rw [hEq]; exact mem_connectedComponentIn (hz_in_H0 z₂₂ hz22_n)
    exact hz2_sep (connectedComponentIn_eq (connectedComponentIn_mono z₂₁ hH0_sub_H2 h2))
  obtain ⟨idx, hidx_sep⟩ := cm1_init_three_of_four (P := fun z : V => z ∈ H₀V)
    (C := fun z : V => connectedComponentIn H₀V z) (D := fun z : V => connectedComponentIn H₁V z)
    (a := zCand) hzCand_H0 hCD hz1_sep hγ2_in_H1 hz2_H0_sep
  let H_0 : Set M := {q ∈ U_loc | s_in < (Complex.exp (-((θ₀ : ℂ) * I)) * spatialGraphProjection 0 1 (Y q)).re}
  let p3 : Fin 3 → M := fun i => (zCand (idx i)).1
  let Γ3 : Fin 3 → Set M := fun i => ΓCand (idx i)
  have hpush_tight : ∀ {S : Set V}, catenoid_monotone_tight (fun x : V => X x.1) S (B / 8) →
      catenoid_monotone_tight X ((Subtype.val : V → M) '' S) (s_in / 4) := fun {S} hS => by
    refine cm1_init_tight_mono (δ₁ := B / 8) (δ₂ := s_in / 4) (by dsimp only [B]; linarith only [hs_pos]) ?_
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    let C_ab : Set V := connectedComponentIn (S ∩ (fun x : V => X x.1) ⁻¹' ball (X a.1) (2 * (B / 8) + dist (X b.1) (X a.1))) a
    have h1 : b ∈ C_ab := hS a ha b hb
    have ha_C : a ∈ C_ab := mem_connectedComponentIn ⟨ha, mem_ball_self (by positivity)⟩
    refine (isPreconnected_connectedComponentIn.image Subtype.val continuous_subtype_val.continuousOn).subset_connectedComponentIn
      ⟨a, ha_C, rfl⟩ ?_ ⟨b, h1, rfl⟩
    rintro _ ⟨x, hx, rfl⟩
    have hxS := connectedComponentIn_subset _ _ hx
    exact ⟨⟨x, hxS.1, rfl⟩, hxS.2⟩
  have hCand_sub : ∀ k : Fin 4, ΓCand k ⊆ U_loc := fun k => by
    fin_cases k <;> rintro _ ⟨q, _, rfl⟩ <;> exact q.2
  have hCand_tight : ∀ k : Fin 4, catenoid_monotone_tight X (ΓCand k) (s_in / 4) := fun k => by
    fin_cases k
    · exact hpush_tight hν11_ti
    · exact hpush_tight hν12_ti
    · exact hpush_tight hν21_ti
    · exact hpush_tight hν22_ti
  have hCand_core : ∀ k : Fin 4, ∃ b ∈ ΓCand k,
      b ∈ connectedComponentIn (U_loc ∩ X ⁻¹' ball (0 : 𝔼) (2.5 * s_in)) pstar := by
    have hball_in : ∀ (q_v : M), (q_v = pstar ∨ q_v = p₂) →
        {q : M | q ∈ U_loc ∧ ‖coordinateToEuclidean (Y q - Y q_v)‖ < 400 * B} ⊆
          U_loc ∩ X ⁻¹' ball (0 : 𝔼) (2.5 * s_in) := fun q_v hqv q hq => by
      refine ⟨hq.1, mem_ball_zero_iff.mpr ?_⟩
      have htri : ‖X q‖ ≤ ‖coordinateToEuclidean (Y q - Y q_v)‖ + ‖X q_v‖ := by
        conv_lhs => rw [show X q = coordinateToEuclidean ((Y q - Y q_v) + Y q_v) by simp [X], map_add]
        exact norm_add_le _ _
      have hqn := hYp_norm_le q_v hqv
      dsimp only [B] at hq; linarith only [htri, hq.2, hqn, hs_pos]
    have hjoin_to_comp : ∀ (q_v : M) (a : M),
        q_v ∈ connectedComponentIn (U_loc ∩ X ⁻¹' ball (0 : 𝔼) (2.5 * s_in)) pstar →
        JoinedIn (U_loc ∩ X ⁻¹' ball (0 : 𝔼) (2.5 * s_in)) q_v a →
        a ∈ connectedComponentIn (U_loc ∩ X ⁻¹' ball (0 : 𝔼) (2.5 * s_in)) pstar := fun q_v a hqv ⟨γ, hγ⟩ => by
      have hconn : IsPreconnected (range γ) := by
        rw [← image_univ]; exact isPreconnected_univ.image _ γ.continuous.continuousOn
      have ha_qv : a ∈ connectedComponentIn (U_loc ∩ X ⁻¹' ball (0 : 𝔼) (2.5 * s_in)) q_v :=
        hconn.subset_connectedComponentIn ⟨0, γ.source⟩ (by rintro _ ⟨t, rfl⟩; exact hγ t) ⟨1, γ.target⟩
      rw [connectedComponentIn_eq hqv]; exact ha_qv
    have hps_comp : pstar ∈ connectedComponentIn (U_loc ∩ X ⁻¹' ball (0 : 𝔼) (2.5 * s_in)) pstar :=
      mem_connectedComponentIn ⟨hps_mem, by simp [X, hps_zero]; positivity⟩
    have hxc1_c : xc₁.1 ∈ connectedComponentIn (U_loc ∩ X ⁻¹' ball (0 : 𝔼) (2.5 * s_in)) pstar :=
      hjoin_to_comp pstar xc₁.1 hps_comp (hjoin1.mono (hball_in pstar (Or.inl rfl)))
    have hyc1_c : yc₁.1 ∈ connectedComponentIn (U_loc ∩ X ⁻¹' ball (0 : 𝔼) (2.5 * s_in)) pstar :=
      hjoin_to_comp xc₁.1 yc₁.1 hxc1_c
        ⟨γin₁.map continuous_subtype_val, fun t => hball_in pstar (Or.inl rfl) ⟨(γin₁ t).2, hγin1 t⟩⟩
    have hxc2_c : xc₂.1 ∈ connectedComponentIn (U_loc ∩ X ⁻¹' ball (0 : 𝔼) (2.5 * s_in)) pstar :=
      hjoin_to_comp p₂ xc₂.1 hp₂_conn (hjoin2.mono (hball_in p₂ (Or.inr rfl)))
    have hyc2_c : yc₂.1 ∈ connectedComponentIn (U_loc ∩ X ⁻¹' ball (0 : 𝔼) (2.5 * s_in)) pstar :=
      hjoin_to_comp xc₂.1 yc₂.1 hxc2_c
        ⟨γin₂.map continuous_subtype_val, fun t => hball_in p₂ (Or.inr rfl) ⟨(γin₂ t).2, hγin2 t⟩⟩
    intro k; fin_cases k
    · exact ⟨xc₁.1, ⟨xc₁, ⟨0, ν₁₁.source⟩, rfl⟩, hxc1_c⟩
    · exact ⟨yc₁.1, ⟨yc₁, ⟨0, ν₁₂.source⟩, rfl⟩, hyc1_c⟩
    · exact ⟨xc₂.1, ⟨xc₂, ⟨0, ν₂₁.source⟩, rfl⟩, hxc2_c⟩
    · exact ⟨yc₂.1, ⟨yc₂, ⟨0, ν₂₂.source⟩, rfl⟩, hyc2_c⟩
  have hpc1_re_ge : -0.05 * s_in ≤ (Complex.exp (-((θ₀ : ℂ) * I)) * spatialGraphProjection 0 1 pc₁).re := by
    have hrot : ‖Complex.exp (-((θ₀ : ℂ) * I)) * spatialGraphProjection 0 1 pc₁‖ ≤ 390 * B := by
      rw [norm_mul, show -((θ₀ : ℂ) * I) = ((-θ₀ : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
      have h1 := cm1_propIII11_proj_dist_le pc₁ (Y pstar)
      rw [hps_zero, map_zero, map_zero, dist_zero_right, dist_zero_right] at h1
      simpa [hps_zero] using h1.trans (by simpa [hps_zero] using hpc1_n)
    have hre := (Complex.abs_re_le_norm _).trans hrot
    dsimp only [B] at hre; linarith only [(abs_le.mp hre).1, hs_pos]
  have hxc_re_le : ∀ (pc : Fin 3 → ℝ) (x : V),
      (Complex.exp (-((θ₀ : ℂ) * I)) * spatialGraphProjection 0 1 pc).re ≤ 0.51 * s_in →
      ‖coordinateToEuclidean (Y x.1 - pc)‖ < 2 * r_cat →
      (Complex.exp (-((θ₀ : ℂ) * I)) * spatialGraphProjection 0 1 (Y x.1)).re ≤ 0.7 * s_in := fun pc x hpc hx => by
    have hrot : ‖Complex.exp (-((θ₀ : ℂ) * I)) * spatialGraphProjection 0 1 (Y x.1) -
        Complex.exp (-((θ₀ : ℂ) * I)) * spatialGraphProjection 0 1 pc‖ < 2 * r_cat := by
      rw [← mul_sub, norm_mul, show -((θ₀ : ℂ) * I) = ((-θ₀ : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul, ← dist_eq_norm]
      exact (cm1_propIII11_proj_dist_le _ _).trans_lt (by simpa [dist_eq_norm, ← map_sub] using hx)
    have hre := (Complex.abs_re_le_norm _).trans_lt hrot
    simp only [Complex.sub_re] at hre; dsimp only [r_cat, B] at hre; linarith only [(abs_lt.mp hre).2, hpc, hs_pos]
  have hw_rot_eq : Complex.exp (-((θ₀ : ℂ) * I)) * spatialGraphProjection 0 1 w_target = ((1.09 * r_hi : ℝ) : ℂ) := by
    rw [hπw, mul_comm ((1.09 * r_hi : ℝ) : ℂ), ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  have hCand_span : ∀ k : Fin 4, ∀ ρ ∈ Icc (0.25 * r_lo) (1.08 * r_hi),
      ∃ a ∈ ΓCand k, a ∈ connectedComponentIn H_0 (zCand k).1 ∧
        ‖spatialGraphProjection 0 1 (Y a) - (ρ : ℂ) * Complex.exp ((θ₀ : ℂ) * I)‖ ≤ 1.5 * s_in := by
    have h108_eq : 1.08 * (1.09 * r_hi) / 1.09 = 1.08 * r_hi := by ring
    have hw_re_cond : ∀ ρ : ℝ, ρ ≤ 1.08 * (Complex.exp (-((θ₀ : ℂ) * I)) * spatialGraphProjection 0 1 w_target).re / 1.09 →
        ρ < (Complex.exp (-((θ₀ : ℂ) * I)) * spatialGraphProjection 0 1 w_target).re - 0.01 * s_in := fun ρ hρ => by
      rw [hw_rot_eq] at hρ ⊢; simp only [Complex.ofReal_re] at hρ ⊢; rw [h108_eq] at hρ
      linarith only [hρ, hr_lo_ge, hr_lt, hs_pos]
    have hw_im0 : (Complex.exp (-((θ₀ : ℂ) * I)) * spatialGraphProjection 0 1 w_target).im = 0 := by rw [hw_rot_eq]; simp
    have hB_sm : 400 * B < 0.1 * s_in := by dsimp only [B]; linarith only [hs_pos]
    intro k ρ hρ
    have hρ1 : 2 * s_in ≤ ρ := by linarith only [hρ.1, hr_lo_ge, hs_pos]
    have hρ2 : ρ ≤ 1.08 * (Complex.exp (-((θ₀ : ℂ) * I)) * spatialGraphProjection 0 1 w_target).re / 1.09 := by
      rw [hw_rot_eq]; simp only [Complex.ofReal_re]; rw [h108_eq]; exact hρ.2
    fin_cases k
    · exact cm1_init_ray_span contY hs_pos hB_pos hB_sm (by linarith only [hpc1_re_le, hs_pos]) hpc1_im hw_re_cond hw_im0
        ν₁₁ (hxc_re_le pc₁ xc₁ (by linarith only [hpc1_re_le, hs_pos]) hxc1_n)
        (hz11_n.trans (by dsimp only [r_cat]; linarith only [hB_pos])) hν11_t hρ1 hρ2
    · exact cm1_init_ray_span contY hs_pos hB_pos hB_sm (by linarith only [hpc1_re_le, hs_pos]) hpc1_im hw_re_cond hw_im0
        ν₁₂ (hxc_re_le pc₁ yc₁ (by linarith only [hpc1_re_le, hs_pos]) hyc1_n)
        (hz12_n.trans (by dsimp only [r_cat]; linarith only [hB_pos])) hν12_t hρ1 hρ2
    · exact cm1_init_ray_span contY hs_pos hB_pos hB_sm (by linarith only [hpc2_re_le, hs_pos]) hpc2_im hw_re_cond hw_im0
        ν₂₁ (hxc_re_le pc₂ xc₂ hpc2_re_le hxc2_n)
        (hz21_n.trans (by dsimp only [r_cat]; linarith only [hB_pos])) hν21_t hρ1 hρ2
    · exact cm1_init_ray_span contY hs_pos hB_pos hB_sm (by linarith only [hpc2_re_le, hs_pos]) hpc2_im hw_re_cond hw_im0
        ν₂₂ (hxc_re_le pc₂ yc₂ hpc2_re_le hyc2_n)
        (hz22_n.trans (by dsimp only [r_cat]; linarith only [hB_pos])) hν22_t hρ1 hρ2
  have hp3_sep : ∀ i j : Fin 3, i ≠ j → p3 j ∉ connectedComponentIn H_0 (p3 i) := by
    intro i j hij hmem
    have hV_sub : (Subtype.val : V → M) ⁻¹' H_0 = H₀V := by ext q; simp [H_0, H₀V]
    have hpre_conn : IsPreconnected ((Subtype.val : V → M) ⁻¹' connectedComponentIn H_0 (p3 i)) := by
      have hsub_U : connectedComponentIn H_0 (p3 i) ⊆ U_loc := (connectedComponentIn_subset _ _).trans fun _ h => h.1
      have hEq : (Subtype.val : V → M) '' ((Subtype.val : V → M) ⁻¹' connectedComponentIn H_0 (p3 i)) = connectedComponentIn H_0 (p3 i) :=
        image_preimage_eq_iff.mpr (by rw [Subtype.range_coe]; exact hsub_U)
      exact (Topology.IsInducing.subtypeVal.isPreconnected_image).mp (hEq.symm ▸ isPreconnected_connectedComponentIn)
    have hj_in_V : zCand (idx j) ∈ connectedComponentIn H₀V (zCand (idx i)) :=
      hpre_conn.subset_connectedComponentIn (mem_connectedComponentIn ⟨(zCand (idx i)).2, hzCand_H0 (idx i)⟩)
        (fun q hq => by rw [← hV_sub]; exact connectedComponentIn_subset H_0 (p3 i) hq) hmem
    exact hidx_sep i j hij (connectedComponentIn_eq hj_in_V)
  -- Step 5: Invoke `cm1_propIII11_sector_graph_extension`!
  obtain ⟨i_bot, i_mid, i_top, Ψ₀, u₀, _, _, _, hΨ₀_c, hΨ₀_p, hΨ₀_anch, hΨ₀_bar⟩ :=
    cm1_propIII11_sector_graph_extension embedded regular minimal hR_loc hUloc_open hps_mem D_loc hDloc
      hUloc_maps hUloc_fr htransv_loc hs_pos hr_lo_ge hr_lt (hr_hi_hi.trans (by linarith only [hR_loc]))
      hh_le_sep hUloc_slab p3 Γ3 (fun i => ⟨(zCand (idx i)).2, hzCand_H0 (idx i)⟩) hp3_sep
      (fun i => hCand_sub (idx i)) (fun i => hCand_tight (idx i)) (fun i => hCand_span (idx i))
      ⟨pstar, hps_mem, fun i => hCand_core (idx i)⟩
  have hCand_near_all : ∀ k : Fin 4, ∀ q ∈ ΓCand k,
      ∃ ρ ∈ Icc (0 : ℝ) (1.09 * r_hi), ‖spatialGraphProjection 0 1 (Y q) - (ρ : ℂ) * Complex.exp ((θ₀ : ℂ) * I)‖ ≤ 1.5 * s_in := by
    intro k; fin_cases k
    · exact fun q hq => cm1_init_cand_ray_near hs_pos hr_lo_ge hr_lt hπw (by linarith only [hpc1_re_le, hs_pos]) (by linarith only [hpc1_re_ge]) hpc1_im ν₁₁ hν11_t hq
    · exact fun q hq => cm1_init_cand_ray_near hs_pos hr_lo_ge hr_lt hπw (by linarith only [hpc1_re_le, hs_pos]) (by linarith only [hpc1_re_ge]) hpc1_im ν₁₂ hν12_t hq
    · exact fun q hq => cm1_init_cand_ray_near hs_pos hr_lo_ge hr_lt hπw (by linarith only [hpc2_re_le, hs_pos]) (by linarith only [hpc2_re_ge, hs_pos]) hpc2_im ν₂₁ hν21_t hq
    · exact fun q hq => cm1_init_cand_ray_near hs_pos hr_lo_ge hr_lt hπw (by linarith only [hpc2_re_le, hs_pos]) (by linarith only [hpc2_re_ge, hs_pos]) hpc2_im ν₂₂ hν22_t hq
  refine ⟨θ₀, Ψ₀, u₀, Γ3 i_bot, Γ3 i_mid, Γ3 i_top, hθ₀_lo, hθ₀_hi,
    hCand_sub (idx i_bot), hCand_sub (idx i_mid), hCand_sub (idx i_top),
    hCand_tight (idx i_bot), hCand_tight (idx i_mid), hCand_tight (idx i_top),
    hCand_core (idx i_bot), hCand_core (idx i_mid), hCand_core (idx i_top),
    fun q hq => by
      rcases hq with (h | h) | h
      · exact hCand_near_all (idx i_bot) q h
      · exact hCand_near_all (idx i_mid) q h
      · exact hCand_near_all (idx i_top) q h,
    hΨ₀_c, hΨ₀_p, fun r hr => ?_⟩
  have hrI : r ∈ Icc r_lo r_hi := ⟨by linarith only [hr.1, hr_lo_pos], by linarith only [hr.2, hr_hi_pos]⟩
  have hr_sp : r ∈ Icc (0.25 * r_lo) (1.08 * r_hi) := ⟨by linarith only [hrI.1, hr_lo_pos], by linarith only [hrI.2, hr_hi_pos]⟩
  obtain ⟨a_m, hamΓ, ham_H, ham_near⟩ := hCand_span (idx i_mid) r hr_sp
  obtain ⟨a_b, habΓ, hab_H, hab_near⟩ := hCand_span (idx i_bot) r hr_sp
  obtain ⟨a_t, hatΓ, hat_H, hat_near⟩ := hCand_span (idx i_top) r hr_sp
  obtain ⟨v_lo, v_hi, hvlo_s, hvhi_s, hv_m, hv_bot, hv_u, hv_top⟩ := hΨ₀_bar r hr
  have hr_pos : 0 < r := lt_of_lt_of_le hr_lo_pos hrI.1
  have ham_sp := cm1_propIII11_sector_log_spec (θ_c := θ₀) (ρ := r) (δ := 1.5 * s_in) hr_pos (by positivity)
    (by linarith only [hrI.1, hr_lo_ge, hs_pos]) ham_near
  have ham_in_F : cm1PropIII11SectorLog θ₀ (spatialGraphProjection 0 1 (Y a_m)) ∈ cm1PropIII11FullSector r_lo r_hi θ₀ := by
    have hnorm_lo : r_lo < ‖spatialGraphProjection 0 1 (Y a_m)‖ := by
      have htri := norm_sub_norm_le ((r : ℂ) * Complex.exp ((θ₀ : ℂ) * I)) (spatialGraphProjection 0 1 (Y a_m))
      rw [norm_sub_rev, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one] at htri
      linarith only [htri, ham_near, hr.1, hr_lo_ge, hs_pos]
    have hnorm_hi : ‖spatialGraphProjection 0 1 (Y a_m)‖ < r_hi := by
      have htri := norm_sub_norm_le (spatialGraphProjection 0 1 (Y a_m)) ((r : ℂ) * Complex.exp ((θ₀ : ℂ) * I))
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one] at htri
      linarith only [htri, ham_near, hr.2, hr_lo_ge, hr_lt, hs_pos]
    exact ⟨by rw [ham_sp.2.2.2.2.1]; exact Real.log_lt_log hr_lo_pos hnorm_lo,
      by rw [ham_sp.2.2.2.2.1]; exact Real.log_lt_log (hr_lo_pos.trans hnorm_lo) hnorm_hi,
      by rw [ham_sp.2.2.2.2.2]; linarith only [(abs_lt.mp ham_sp.2.2.2.1).1, Real.pi_pos],
      by rw [ham_sp.2.2.2.2.2]; linarith only [(abs_lt.mp ham_sp.2.2.2.1).2, Real.pi_pos]⟩
  exact ⟨⟨a_m, hamΓ, ham_near, hΨ₀_anch r hrI a_m hamΓ ham_H ham_near ham_in_F⟩,
    a_b, a_t, v_lo, v_hi, habΓ, hatΓ, hab_near, hat_near, hvlo_s, hvhi_s, hv_m,
    hv_bot a_b habΓ hab_H hab_near, hv_u.1, hv_u.2, hv_top a_t hatΓ hat_H hat_near⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_propIII11_initial_sector
