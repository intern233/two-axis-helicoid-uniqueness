import TwoAxisHelicoid.CM1PropIII11Rado
import TwoAxisHelicoid.CM1PropIII11Graph

/-!
# CM I Proposition III.1.1 — Stage 4A Helpers (`CM1PropIII11InitAux`)

Modular helper lemmas factored out of `TwoAxisHelicoid.CM1PropIII11Init` so both modules stay compact,
compile fast well under budget, and expose clean reusable steps:
1. `cm1_init_vert_to_orthProj`: verticality translation to `normalReferencePlane` orthogonal projection.
2. `cm1_init_tight_mono`: monotonicity of `catenoid_monotone_tight` in the tightness parameter.
3. `cm1_init_three_of_four`: 4-point pigeonhole producing 3 distinct fine components.
4. `cm1_init_ray_span`: radial-span point extraction along a tight curve inside `H_0`.
5. `cm1_init_interior_closure_eq`: transversality on `frontier U_loc` implies `interior (closure U_loc) = U_loc`.
6. `cm1_init_second_vertical_point`: constructs the second vertical point `p₂` on circle `s_in / 2`
   and connects it to `pstar` inside `U_loc ∩ X⁻¹ ball 0 (2.5 * s_in)`.
7. `cm1_init_halfspace_est`: compares the rotated coordinate halfspace `Re(e^{-i θ₀} π(Y q))` with
   the catenoid-route halfspace `⟪Y q - p_c, e_dir⟫`.
8. `cm1_init_cand_ray_near`: uniform proximity of every point on a tight curve in `segment pc w_target`
   to the ray `[0, 1.09 * r_hi] e^{i θ₀}`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Function Topology Metric InnerProductSpace Manifold
open scoped Topology ContDiff Manifold RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

theorem cm1_init_vert_to_orthProj
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ}
    {q : M} (hreg : RegularImmersionChart Y (chartAt ℂ q))
    (hvert : ¬ Injective (fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y) ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q))) :
    ¬ Injective
      ((normalReferencePlane (coordinateToEuclidean (![0, 0, 1] : Fin 3 → ℝ))).orthogonalProjectionOnto.comp
        (coordinateToEuclidean.comp
          (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q)))) := by
  intro hinj; apply hvert
  let c := chartAt ℂ q; let z₀ := c q
  have hz₀ : z₀ ∈ c.target := c.map_source (mem_chart_source ℂ q)
  have hfd_comp : fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y) ∘ c.symm) z₀ =
      (spatialGraphProjection 0 1).comp (fderiv ℝ (Y ∘ c.symm) z₀) :=
    ((spatialGraphProjection 0 1).hasFDerivAt.comp z₀
      ((hreg z₀ hz₀).1.differentiableAt (by simp)).hasFDerivAt).fderiv
  rw [hfd_comp]
  intro u₁ u₂ hu; apply hinj
  change (normalReferencePlane (coordinateToEuclidean (![0, 0, 1] : Fin 3 → ℝ))).orthogonalProjectionOnto
      (coordinateToEuclidean (fderiv ℝ (Y ∘ c.symm) z₀ u₁)) =
    (normalReferencePlane (coordinateToEuclidean (![0, 0, 1] : Fin 3 → ℝ))).orthogonalProjectionOnto
      (coordinateToEuclidean (fderiv ℝ (Y ∘ c.symm) z₀ u₂))
  rw [← sub_eq_zero, ← map_sub, ← map_sub, ← map_sub]
  set w : Fin 3 → ℝ := fderiv ℝ (Y ∘ c.symm) z₀ (u₁ - u₂)
  have hπ0 : spatialGraphProjection 0 1 w = 0 := by
    dsimp only [w]; rw [map_sub, map_sub]; exact sub_eq_zero.mpr hu
  have hw0 : w 0 = 0 := by simpa [spatialGraphProjection, Complex.equivRealProdCLM_symm_apply] using congrArg Complex.re hπ0
  have hw1 : w 1 = 0 := by simpa [spatialGraphProjection, Complex.equivRealProdCLM_symm_apply] using congrArg Complex.im hπ0
  apply Subtype.ext
  change ((normalReferencePlane (coordinateToEuclidean (![0, 0, 1] : Fin 3 → ℝ))).orthogonalProjectionOnto
    (coordinateToEuclidean w) : 𝔼) = 0
  have horth : coordinateToEuclidean w ∈ (normalReferencePlane (coordinateToEuclidean (![0, 0, 1] : Fin 3 → ℝ)))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    have hv2 : v 2 = 0 := by
      have h0 : ⟪v, coordinateToEuclidean (![0, 0, 1] : Fin 3 → ℝ)⟫ = 0 :=
        (normalReferencePlane_mem _ v).mp hv
      rw [PiLp.inner_apply] at h0; simp [Fin.sum_univ_three] at h0; exact h0
    rw [PiLp.inner_apply]; simp [Fin.sum_univ_three, hw0, hw1, hv2]
  exact congrArg Subtype.val (Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal horth)

theorem cm1_init_tight_mono {M : Type*} [TopologicalSpace M] {X : M → 𝔼} {S : Set M}
    {δ₁ δ₂ : ℝ} (hle : δ₁ ≤ δ₂) (h : catenoid_monotone_tight X S δ₁) :
    catenoid_monotone_tight X S δ₂ := fun a ha b hb =>
  connectedComponentIn_mono a
    (inter_subset_inter_right S (preimage_mono (ball_subset_ball (by linarith only [hle]))))
    (h a ha b hb)

theorem cm1_init_three_of_four {α : Type*} {P : α → Prop} {C D : α → Set α}
    {a : Fin 4 → α} (haP : ∀ k : Fin 4, P (a k))
    (hCD : ∀ x y, P x → P y → C x = C y → D x = D y)
    (hDa : D (a 0) ≠ D (a 1)) (hDb : D (a 2) = D (a 3)) (hCb : C (a 2) ≠ C (a 3)) :
    ∃ idx : Fin 3 → Fin 4, ∀ i j : Fin 3, i ≠ j → C (a (idx i)) ≠ C (a (idx j)) := by
  have hCa : C (a 0) ≠ C (a 1) := fun h => hDa (hCD _ _ (haP 0) (haP 1) h)
  by_cases h1 : D (a 2) = D (a 0)
  · refine ⟨![1, 2, 3], fun i j hij => ?_⟩
    have hD21 : D (a 2) ≠ D (a 1) := by rw [h1]; exact hDa
    have hD31 : D (a 3) ≠ D (a 1) := by rw [← hDb, h1]; exact hDa
    have hC21 : C (a 2) ≠ C (a 1) := fun h => hD21 (hCD _ _ (haP 2) (haP 1) h)
    have hC31 : C (a 3) ≠ C (a 1) := fun h => hD31 (hCD _ _ (haP 3) (haP 1) h)
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]
  · by_cases h2 : D (a 2) = D (a 1)
    · refine ⟨![0, 2, 3], fun i j hij => ?_⟩
      have hD30 : D (a 3) ≠ D (a 0) := by rw [← hDb]; exact h1
      have hC20 : C (a 2) ≠ C (a 0) := fun h => h1 (hCD _ _ (haP 2) (haP 0) h)
      have hC30 : C (a 3) ≠ C (a 0) := fun h => hD30 (hCD _ _ (haP 3) (haP 0) h)
      fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]
    · refine ⟨![0, 1, 2], fun i j hij => ?_⟩
      have hC20 : C (a 2) ≠ C (a 0) := fun h => h1 (hCD _ _ (haP 2) (haP 0) h)
      have hC21 : C (a 2) ≠ C (a 1) := fun h => h2 (hCD _ _ (haP 2) (haP 1) h)
      fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]

theorem cm1_init_ray_span
    {M : Type*} [TopologicalSpace M] {Y : M → Fin 3 → ℝ} (contY : Continuous Y)
    {U_loc : Set M} {hUloc_open : IsOpen U_loc}
    {s_in θ₀ B : ℝ} (hs_pos : 0 < s_in) (hB : 0 < B) (hB_small : 400 * B < 0.1 * s_in)
    {p_c w_target : Fin 3 → ℝ}
    (_hp_c_le : (Complex.exp (-((θ₀ : ℂ) * I)) * spatialGraphProjection 0 1 p_c).re ≤ 0.6 * s_in)
    (hp_c_im : |(Complex.exp (-((θ₀ : ℂ) * I)) * spatialGraphProjection 0 1 p_c).im| ≤ 395 * B)
    (hw_re : ∀ ρ : ℝ, ρ ≤ 1.08 * (Complex.exp (-((θ₀ : ℂ) * I)) * spatialGraphProjection 0 1 w_target).re / 1.09 →
      ρ < (Complex.exp (-((θ₀ : ℂ) * I)) * spatialGraphProjection 0 1 w_target).re - 0.01 * s_in)
    (hw_im : (Complex.exp (-((θ₀ : ℂ) * I)) * spatialGraphProjection 0 1 w_target).im = 0)
    {x_c z_end : (⟨U_loc, hUloc_open⟩ : TopologicalSpace.Opens M)}
    (ν : Path x_c z_end)
    (hx_re : (Complex.exp (-((θ₀ : ℂ) * I)) * spatialGraphProjection 0 1 (Y x_c.1)).re ≤ 0.7 * s_in)
    (hz_near : ‖coordinateToEuclidean (Y z_end.1 - w_target)‖ < B)
    (hν_tube : ∀ t, ∃ u ∈ segment ℝ p_c w_target, ‖coordinateToEuclidean (Y (ν t).1 - u)‖ < B / 7)
    {ρ : ℝ} (hρ_lo : 2 * s_in ≤ ρ)
    (hρ_hi : ρ ≤ 1.08 * (Complex.exp (-((θ₀ : ℂ) * I)) * spatialGraphProjection 0 1 w_target).re / 1.09) :
    let H_0 := {q ∈ U_loc | s_in < (Complex.exp (-((θ₀ : ℂ) * I)) * spatialGraphProjection 0 1 (Y q)).re}
    ∃ a ∈ (fun q : (⟨U_loc, hUloc_open⟩ : TopologicalSpace.Opens M) => q.1) '' range ν,
      a ∈ connectedComponentIn H_0 z_end.1 ∧
      ‖spatialGraphProjection 0 1 (Y a) - (ρ : ℂ) * Complex.exp ((θ₀ : ℂ) * I)‖ ≤ 1.5 * s_in := by
  intro H_0
  let f : ℝ → ℝ := fun t =>
    (Complex.exp (-((θ₀ : ℂ) * I)) * spatialGraphProjection 0 1 (Y (ν (projIcc 0 1 zero_le_one t)).1)).re
  have hf_cont : Continuous f := by
    have h1 : Continuous (fun t : ℝ => (ν (projIcc 0 1 zero_le_one t)).1) :=
      continuous_subtype_val.comp (ν.continuous.comp continuous_projIcc)
    exact Complex.continuous_re.comp (continuous_const.mul ((spatialGraphProjection 0 1).continuous.comp (contY.comp h1)))
  have hproj0 : projIcc 0 1 zero_le_one 0 = (0 : unitInterval) := by rw [projIcc_left]; rfl
  have hproj1 : projIcc 0 1 zero_le_one 1 = (1 : unitInterval) := by rw [projIcc_right]; rfl
  have hf0 : f 0 ≤ 0.7 * s_in := by
    dsimp only [f]; rw [hproj0, ν.source]; exact hx_re
  have hfz : ρ < f 1 := by
    have hdiff_π : ‖spatialGraphProjection 0 1 (Y z_end.1) - spatialGraphProjection 0 1 w_target‖ < B := by
      rw [← dist_eq_norm]; exact (cm1_propIII11_proj_dist_le (Y z_end.1) w_target).trans_lt (by simpa [dist_eq_norm, ← map_sub] using hz_near)
    have hrot : ‖Complex.exp (-((θ₀ : ℂ) * I)) * spatialGraphProjection 0 1 (Y z_end.1) -
        Complex.exp (-((θ₀ : ℂ) * I)) * spatialGraphProjection 0 1 w_target‖ < B := by
      rw [← mul_sub, norm_mul, show -((θ₀ : ℂ) * I) = ((-θ₀ : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]; exact hdiff_π
    have hre := (Complex.abs_re_le_norm _).trans_lt hrot
    simp only [Complex.sub_re] at hre
    have h1 : f 1 = (Complex.exp (-((θ₀ : ℂ) * I)) * spatialGraphProjection 0 1 (Y z_end.1)).re := by
      dsimp only [f]; rw [hproj1, ν.target]
    rw [h1]; linarith only [(abs_lt.mp hre).1, hw_re ρ hρ_hi, hB_small, hs_pos]
  let S_le : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | f t ≤ s_in}
  have hSle_ne : S_le.Nonempty := ⟨0, ⟨left_mem_Icc.mpr zero_le_one, by linarith only [hf0, hs_pos]⟩⟩
  have hSle_bdd : BddAbove S_le := ⟨1, fun _ h => h.1.2⟩
  let t₀ : ℝ := sSup S_le
  have ht0_mem : t₀ ∈ S_le := by
    have hcl : IsClosed S_le := isClosed_Icc.inter (isClosed_le hf_cont continuous_const)
    exact hcl.csSup_mem hSle_ne hSle_bdd
  have ht0_lt1 : t₀ < 1 := lt_of_le_of_ne ht0_mem.1.2 fun h1 => by
    have := ht0_mem.2; rw [h1] at this; linarith only [this, hfz, hρ_lo, hs_pos]
  have hf_gt : ∀ t ∈ Ioc t₀ 1, s_in < f t := fun t ht => by
    by_contra hle; push Not at hle
    have hmem : t ∈ S_le := ⟨⟨ht0_mem.1.1.trans ht.1.le, ht.2⟩, hle⟩
    exact not_le_of_gt ht.1 (le_csSup hSle_bdd hmem)
  obtain ⟨t_ρ, htρ_mem, hf_tρ⟩ := intermediate_value_Icc ht0_lt1.le hf_cont.continuousOn
    ⟨by linarith only [ht0_mem.2, hρ_lo, hs_pos], hfz.le⟩
  have htρ_gt : t₀ < t_ρ := lt_of_le_of_ne htρ_mem.1 fun h => by
    rw [← h] at hf_tρ; linarith only [ht0_mem.2, hf_tρ, hρ_lo, hs_pos]
  let τ : Icc (0 : ℝ) 1 := projIcc 0 1 zero_le_one t_ρ
  refine ⟨(ν τ).1, ⟨ν τ, mem_range_self τ, rfl⟩, ?_, ?_⟩
  · have himg_sub : (fun t : ℝ => (ν (projIcc 0 1 zero_le_one t)).1) '' Ioc t₀ 1 ⊆ H_0 := by
      rintro _ ⟨t, ht, rfl⟩; exact ⟨(ν _).2, hf_gt t ht⟩
    have hconn : IsPreconnected ((fun t : ℝ => (ν (projIcc 0 1 zero_le_one t)).1) '' Ioc t₀ 1) :=
      isPreconnected_Ioc.image _ (continuous_subtype_val.comp (ν.continuous.comp continuous_projIcc)).continuousOn
    exact hconn.subset_connectedComponentIn
      ⟨1, right_mem_Ioc.mpr ht0_lt1, by dsimp only; rw [hproj1, ν.target]⟩ himg_sub
      ⟨t_ρ, ⟨htρ_gt, htρ_mem.2⟩, rfl⟩
  · obtain ⟨u, ⟨s, t, hs, ht, hst, rfl⟩, hlt⟩ := hν_tube τ
    have hdiff_π : ‖spatialGraphProjection 0 1 (Y (ν τ).1) - spatialGraphProjection 0 1 (s • p_c + t • w_target)‖ < B / 7 := by
      rw [← dist_eq_norm]; exact (cm1_propIII11_proj_dist_le _ _).trans_lt (by simpa [dist_eq_norm, ← map_sub] using hlt)
    have hrot : ‖Complex.exp (-((θ₀ : ℂ) * I)) * spatialGraphProjection 0 1 (Y (ν τ).1) -
        Complex.exp (-((θ₀ : ℂ) * I)) * spatialGraphProjection 0 1 (s • p_c + t • w_target)‖ < B / 7 := by
      rw [← mul_sub, norm_mul, show -((θ₀ : ℂ) * I) = ((-θ₀ : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]; exact hdiff_π
    have him_u : |(Complex.exp (-((θ₀ : ℂ) * I)) * spatialGraphProjection 0 1 (s • p_c + t • w_target)).im| ≤ 395 * B := by
      set α : ℂ := Complex.exp (-((θ₀ : ℂ) * I)) * spatialGraphProjection 0 1 p_c
      set β : ℂ := Complex.exp (-((θ₀ : ℂ) * I)) * spatialGraphProjection 0 1 w_target
      have hlin : Complex.exp (-((θ₀ : ℂ) * I)) * spatialGraphProjection 0 1 (s • p_c + t • w_target) =
          (s : ℂ) * α + (t : ℂ) * β := by
        dsimp only [α, β]
        rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]; ring
      rw [hlin]; simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, hw_im, mul_zero]
      rw [abs_mul, abs_of_nonneg hs]
      have hs1 : s ≤ 1 := by linarith only [ht, hst]
      exact (mul_le_of_le_one_left (abs_nonneg _) hs1).trans hp_c_im
    have him_diff := (Complex.abs_im_le_norm _).trans_lt hrot
    simp only [Complex.sub_im] at him_diff
    have him_a : |(Complex.exp (-((θ₀ : ℂ) * I)) * spatialGraphProjection 0 1 (Y (ν τ).1)).im| < 396 * B :=
      abs_lt.mpr ⟨by linarith only [(abs_lt.mp him_diff).1, (abs_le.mp him_u).1, hB],
        by linarith only [(abs_lt.mp him_diff).2, (abs_le.mp him_u).2, hB]⟩
    have hre_a : (Complex.exp (-((θ₀ : ℂ) * I)) * spatialGraphProjection 0 1 (Y (ν τ).1)).re = ρ := hf_tρ
    have hnorm_eq : ‖spatialGraphProjection 0 1 (Y (ν τ).1) - (ρ : ℂ) * Complex.exp ((θ₀ : ℂ) * I)‖ =
        |(Complex.exp (-((θ₀ : ℂ) * I)) * spatialGraphProjection 0 1 (Y (ν τ).1)).im| := by
      have h1 : ‖spatialGraphProjection 0 1 (Y (ν τ).1) - (ρ : ℂ) * Complex.exp ((θ₀ : ℂ) * I)‖ =
          ‖Complex.exp (-((θ₀ : ℂ) * I)) * spatialGraphProjection 0 1 (Y (ν τ).1) - (ρ : ℂ)‖ := by
        have hEq : Complex.exp (-((θ₀ : ℂ) * I)) * spatialGraphProjection 0 1 (Y (ν τ).1) - (ρ : ℂ) =
            Complex.exp (-((θ₀ : ℂ) * I)) * (spatialGraphProjection 0 1 (Y (ν τ).1) - (ρ : ℂ) * Complex.exp ((θ₀ : ℂ) * I)) := by
          rw [mul_sub, mul_comm (ρ : ℂ), ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
        rw [hEq, norm_mul, show -((θ₀ : ℂ) * I) = ((-θ₀ : ℝ) : ℂ) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul]
      rw [h1]
      set ζ := Complex.exp (-((θ₀ : ℂ) * I)) * spatialGraphProjection 0 1 (Y (ν τ).1) - (ρ : ℂ)
      have hζre : ζ.re = 0 := by simp [ζ, hre_a]
      have hζim : ζ.im = (Complex.exp (-((θ₀ : ℂ) * I)) * spatialGraphProjection 0 1 (Y (ν τ).1)).im := by simp [ζ]
      rw [← Real.sqrt_sq (norm_nonneg ζ), Complex.sq_norm, Complex.normSq_apply, hζre, hζim]
      simp [Real.sqrt_mul_self_eq_abs]
    rw [hnorm_eq]; linarith only [him_a, hB_small, hs_pos]

theorem cm1_init_interior_closure_eq
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (contY : Continuous Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    {R_loc : ℝ} {U_loc : Set M} (hUloc_open : IsOpen U_loc)
    (hUloc_maps : MapsTo (coordinateToEuclidean ∘ Y) U_loc (ball (0 : 𝔼) R_loc))
    (hUloc_fr : ∀ q ∈ frontier U_loc, coordinateToEuclidean (Y q) ∈ sphere (0 : 𝔼) R_loc)
    (htransv_loc : ∀ q : M, dist (coordinateToEuclidean (Y q)) (0 : 𝔼) = R_loc → ∃ a : M,
      q ∈ (chartAt ℂ a).source ∧ ∃ v : ℂ,
        ⟪coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ a).symm) ((chartAt ℂ a) q) v),
          (0 : 𝔼) - coordinateToEuclidean (Y q)⟫ ≠ 0) :
    interior (closure U_loc) = U_loc := by
  let X : M → 𝔼 := coordinateToEuclidean ∘ Y
  refine Subset.antisymm ?_ (interior_maximal subset_closure hUloc_open)
  intro q hq
  by_contra hnot
  have hfr : q ∈ frontier U_loc := ⟨interior_subset hq, by rwa [hUloc_open.interior_eq]⟩
  have hqR : dist (X q) (0 : 𝔼) = R_loc := mem_sphere.mp (hUloc_fr q hfr)
  obtain ⟨a, hqa, v, hv⟩ := htransv_loc q hqR
  let γ : ℝ → M := fun t => (chartAt ℂ a).symm ((chartAt ℂ a) q + t • v)
  let g : ℝ → ℝ := fun t => ‖X (γ t)‖ ^ 2
  have hq_tgt : (chartAt ℂ a) q ∈ (chartAt ℂ a).target := (chartAt ℂ a).map_source hqa
  have hγ0 : γ 0 = q := by simp [γ, (chartAt ℂ a).left_inv hqa]
  have hγ_cont : ContinuousAt γ 0 := by
    have hlin : ContinuousAt (fun t : ℝ => (chartAt ℂ a) q + t • v) 0 :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    exact ContinuousAt.comp (g := (chartAt ℂ a).symm) (by simpa using (chartAt ℂ a).continuousAt_symm hq_tgt) hlin
  have hfd_γ : HasFDerivAt (fun t : ℝ => X (γ t))
      ((ContinuousLinearMap.id ℝ ℝ).smulRight
        (coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ a).symm) ((chartAt ℂ a) q) v))) 0 := by
    have h1 : HasFDerivAt (fun t : ℝ => (chartAt ℂ a) q + t • v)
        ((ContinuousLinearMap.id ℝ ℝ).smulRight v) (0 : ℝ) :=
      ((hasFDerivAt_id (0 : ℝ)).smul_const v).const_add ((chartAt ℂ a) q)
    have h2 : HasFDerivAt (X ∘ (chartAt ℂ a).symm)
        (coordinateToEuclidean.toContinuousLinearMap.comp (fderiv ℝ (Y ∘ (chartAt ℂ a).symm) ((chartAt ℂ a) q)))
        ((chartAt ℂ a) q + (0 : ℝ) • v) := by
      rw [zero_smul, add_zero]
      exact coordinateToEuclidean.hasFDerivAt.comp _ ((regular a _ hq_tgt).1.differentiableAt (by simp)).hasFDerivAt
    have h3 := h2.comp (0 : ℝ) h1
    have hder :
        ((coordinateToEuclidean.toContinuousLinearMap.comp
          (fderiv ℝ (Y ∘ (chartAt ℂ a).symm) ((chartAt ℂ a) q))).comp
          ((ContinuousLinearMap.id ℝ ℝ).smulRight v)) =
        (ContinuousLinearMap.id ℝ ℝ).smulRight
          (coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ a).symm) ((chartAt ℂ a) q) v)) := by
      ext t; simp
    rw [hder] at h3; exact h3
  have hg_d : HasDerivAt g (2 * ⟪X q, coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ a).symm) ((chartAt ℂ a) q) v)⟫) 0 := by
    have h1 := (hfd_γ.hasDerivAt).norm_sq
    simpa [g, hγ0, real_inner_comm] using h1
  have hderiv_ne : 2 * ⟪X q, coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ a).symm) ((chartAt ℂ a) q) v)⟫ ≠ 0 := by
    intro h0; apply hv
    rw [zero_sub, inner_neg_right, neg_eq_zero, real_inner_comm]
    dsimp only [X, Function.comp_apply] at h0; linarith only [h0]
  have hnhd : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ closure U_loc :=
    hγ_cont.preimage_mem_nhds (by rw [hγ0]; exact mem_nhds_iff.mpr ⟨interior (closure U_loc), interior_subset, isOpen_interior, hq⟩)
  have hmax : ∀ᶠ t in 𝓝 (0 : ℝ), g t ≤ g 0 := by
    filter_upwards [hnhd] with t ht
    have hle : ‖X (γ t)‖ ≤ R_loc := by
      have h1 : closure U_loc ⊆ X ⁻¹' closedBall (0 : 𝔼) R_loc :=
        closure_minimal (hUloc_maps.mono_right ball_subset_closedBall) (isClosed_closedBall.preimage (coordinateToEuclidean.continuous.comp contY))
      simpa [mem_closedBall, dist_zero_right] using h1 ht
    have h0eq : ‖X (γ 0)‖ = R_loc := by rw [hγ0]; simpa only [X, Function.comp_apply, dist_zero_right] using hqR
    dsimp only [g]; rw [h0eq]; exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  exact hderiv_ne ((IsLocalMax.hasDerivAt_eq_zero hmax hg_d))

theorem cm1_init_second_vertical_point
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (embedded : IsClosedEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {R_loc : ℝ} (_hR_loc : 0 < R_loc)
    {U_loc : Set M} {pstar : M} (hUloc_open : IsOpen U_loc) (hps_mem : pstar ∈ U_loc) (hps_zero : Y pstar = 0)
    (D_loc : closedBall (0 : ℂ) 1 ≃ₜ closure U_loc)
    (hDloc : ∀ z : closedBall (0 : ℂ) 1, z.1 ∈ ball (0 : ℂ) 1 ↔ (D_loc z).1 ∈ U_loc)
    (hclU_comp : IsCompact (closure U_loc))
    (hUloc_fr : ∀ q ∈ frontier U_loc, coordinateToEuclidean (Y q) ∈ sphere (0 : 𝔼) R_loc)
    (hps_vert : ¬ Injective
      (fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y) ∘ (chartAt ℂ pstar).symm) ((chartAt ℂ pstar) pstar)))
    {s_in h_slab : ℝ} (hs_pos : 0 < s_in) (hs_le_R : s_in ≤ 0.0009 * R_loc)
    (hh_le_tiny : h_slab ≤ s_in / (4 * 10 ^ 9))
    (hUloc_slab : ∀ q ∈ closure U_loc, |Y q 2| ≤ h_slab) :
    ∃ p₂ : M, p₂ ∈ U_loc ∧ ‖spatialGraphProjection 0 1 (Y p₂)‖ = s_in / 2 ∧
      ¬ Injective (fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y) ∘ (chartAt ℂ p₂).symm) ((chartAt ℂ p₂) p₂)) ∧
      p₂ ∈ connectedComponentIn (U_loc ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (0 : 𝔼) (2.5 * s_in)) pstar := by
  have contY : Continuous Y := embedded.continuous
  let X : M → 𝔼 := coordinateToEuclidean ∘ Y
  have hh0 : 0 ≤ h_slab := (abs_nonneg _).trans (hUloc_slab pstar (subset_closure hps_mem))
  let s₂ : ℝ := s_in / 2
  have hs2_eq : s₂ = s_in / 2 := rfl
  have hs2_pos : 0 < s₂ := half_pos hs_pos
  let W₀ : Set M := connectedComponentIn (U_loc ∩ {m | ‖spatialGraphProjection 0 1 (Y m)‖ < s₂}) pstar
  have hclW₀_sub : closure W₀ ⊆ U_loc := by
    intro q hq
    have hqcl : q ∈ closure U_loc := closure_mono ((connectedComponentIn_subset _ _).trans inter_subset_left) hq
    have hqπ : ‖spatialGraphProjection 0 1 (Y q)‖ ≤ s₂ :=
      closure_minimal ((connectedComponentIn_subset _ _).trans fun m hm => le_of_lt hm.2)
        (isClosed_le ((spatialGraphProjection 0 1).continuous.comp contY).norm continuous_const) hq
    by_contra hnot
    have hfr : q ∈ frontier U_loc := ⟨hqcl, by rwa [hUloc_open.interior_eq]⟩
    have hqR : ‖X q‖ = R_loc := by simpa only [X, Function.comp_apply, dist_zero_right] using mem_sphere.mp (hUloc_fr q hfr)
    have hsq : ‖X q‖ ^ 2 = ‖spatialGraphProjection 0 1 (Y q)‖ ^ 2 + (Y q 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      change ‖Y q 0‖ ^ 2 + ‖Y q 1‖ ^ 2 + ‖Y q 2‖ ^ 2 = Y q 0 * Y q 0 + Y q 1 * Y q 1 + (Y q 2) ^ 2
      simp only [Real.norm_eq_abs, sq_abs]; ring
    have h1 : ‖spatialGraphProjection 0 1 (Y q)‖ ^ 2 ≤ s₂ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hqπ 2
    have h2 : (Y q 2) ^ 2 ≤ h_slab ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hUloc_slab q hqcl) 2
    nlinarith only [hqR, hsq, h1, h2, hs2_eq, hs_le_R, hh_le_tiny, hs_pos, hh0]
  have hclW₀_comp : IsCompact (closure W₀) :=
    hclU_comp.of_isClosed_subset isClosed_closure (closure_mono ((connectedComponentIn_subset _ _).trans inter_subset_left))
  have hU_out : ∃ m ∈ U_loc, s₂ < ‖spatialGraphProjection 0 1 (Y m)‖ := by
    let m_fr : M := (D_loc ⟨1, by simp [mem_closedBall]⟩).1
    have hmfr_notU : m_fr ∉ U_loc := fun h => by
      have := (hDloc ⟨1, by simp [mem_closedBall]⟩).mpr h; simp at this
    have hmfr_fr : m_fr ∈ frontier U_loc := ⟨(D_loc ⟨1, by simp [mem_closedBall]⟩).2, by rwa [hUloc_open.interior_eq]⟩
    have hmfr_R : ‖X m_fr‖ = R_loc := by simpa only [X, Function.comp_apply, dist_zero_right] using mem_sphere.mp (hUloc_fr m_fr hmfr_fr)
    have hmfr_π : s₂ < ‖spatialGraphProjection 0 1 (Y m_fr)‖ := by
      have hsq : ‖X m_fr‖ ^ 2 = ‖spatialGraphProjection 0 1 (Y m_fr)‖ ^ 2 + (Y m_fr 2) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        change ‖Y m_fr 0‖ ^ 2 + ‖Y m_fr 1‖ ^ 2 + ‖Y m_fr 2‖ ^ 2 = Y m_fr 0 * Y m_fr 0 + Y m_fr 1 * Y m_fr 1 + (Y m_fr 2) ^ 2
        simp only [Real.norm_eq_abs, sq_abs]; ring
      have h2 : (Y m_fr 2) ^ 2 ≤ h_slab ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hUloc_slab m_fr hmfr_fr.1) 2
      nlinarith only [hmfr_R, hsq, h2, hs2_eq, hs_le_R, hh_le_tiny, hs_pos, hh0, norm_nonneg (spatialGraphProjection 0 1 (Y m_fr))]
    have hopen_gt : IsOpen {m : M | s₂ < ‖spatialGraphProjection 0 1 (Y m)‖} :=
      isOpen_lt continuous_const ((spatialGraphProjection 0 1).continuous.comp contY).norm
    obtain ⟨m, hm_gt, hmU⟩ := _root_.mem_closure_iff.mp hmfr_fr.1 _ hopen_gt hmfr_π
    exact ⟨m, hmU, hm_gt⟩
  obtain ⟨p₂, hp₂_fr, hp₂U, hp₂_norm, hp₂_vert⟩ :=
    cm1_propIII11_vertical_point_on_circle embedded regular minimal hUloc_open D_loc hDloc
      hps_mem hps_vert hs2_pos (by simp [hps_zero, hs2_pos]) hclW₀_sub hclW₀_comp hU_out
  refine ⟨p₂, hp₂U, hp₂_norm, hp₂_vert, ?_⟩
  let _instLC : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace ℂ M
  have hW₀_sub_B : W₀ ⊆ U_loc ∩ X ⁻¹' ball (0 : 𝔼) (2.5 * s_in) := fun q hq => by
    have hqS := connectedComponentIn_subset _ _ hq
    refine ⟨hqS.1, mem_ball_zero_iff.mpr ?_⟩
    have hsq : ‖X q‖ ^ 2 = ‖spatialGraphProjection 0 1 (Y q)‖ ^ 2 + (Y q 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      change ‖Y q 0‖ ^ 2 + ‖Y q 1‖ ^ 2 + ‖Y q 2‖ ^ 2 = Y q 0 * Y q 0 + Y q 1 * Y q 1 + (Y q 2) ^ 2
      simp only [Real.norm_eq_abs, sq_abs]; ring
    have h1 : ‖spatialGraphProjection 0 1 (Y q)‖ ^ 2 ≤ s₂ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hqS.2.le 2
    have h2 : (Y q 2) ^ 2 ≤ h_slab ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hUloc_slab q (subset_closure hqS.1)) 2
    nlinarith only [hsq, h1, h2, hs2_eq, hh_le_tiny, hs_pos, hh0, norm_nonneg (X q)]
  have hp₂_in_B : p₂ ∈ U_loc ∩ X ⁻¹' ball (0 : 𝔼) (2.5 * s_in) := by
    refine ⟨hp₂U, mem_ball_zero_iff.mpr ?_⟩
    have hsq : ‖X p₂‖ ^ 2 = ‖spatialGraphProjection 0 1 (Y p₂)‖ ^ 2 + (Y p₂ 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      change ‖Y p₂ 0‖ ^ 2 + ‖Y p₂ 1‖ ^ 2 + ‖Y p₂ 2‖ ^ 2 = Y p₂ 0 * Y p₂ 0 + Y p₂ 1 * Y p₂ 1 + (Y p₂ 2) ^ 2
      simp only [Real.norm_eq_abs, sq_abs]; ring
    have h2 : (Y p₂ 2) ^ 2 ≤ h_slab ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hUloc_slab p₂ (subset_closure hp₂U)) 2
    nlinarith only [hsq, hp₂_norm, h2, hs2_eq, hh_le_tiny, hs_pos, hh0, norm_nonneg (X p₂)]
  have hB_open : IsOpen (U_loc ∩ X ⁻¹' ball (0 : 𝔼) (2.5 * s_in)) :=
    hUloc_open.inter (isOpen_ball.preimage (coordinateToEuclidean.continuous.comp contY))
  have hcomp_open : IsOpen (connectedComponentIn (U_loc ∩ X ⁻¹' ball (0 : 𝔼) (2.5 * s_in)) p₂) :=
    hB_open.connectedComponentIn
  obtain ⟨y, hy_comp, hy_W₀⟩ := _root_.mem_closure_iff.mp hp₂_fr.1 _ hcomp_open (mem_connectedComponentIn hp₂_in_B)
  have hps_W₀ : pstar ∈ W₀ := mem_connectedComponentIn ⟨hps_mem, by simp [hps_zero, hs2_pos]⟩
  have hy_in_ps : y ∈ connectedComponentIn (U_loc ∩ X ⁻¹' ball (0 : 𝔼) (2.5 * s_in)) pstar :=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn hps_W₀ hW₀_sub_B hy_W₀
  have hEq := (connectedComponentIn_eq hy_comp).trans (connectedComponentIn_eq hy_in_ps).symm
  rw [← hEq]; exact mem_connectedComponentIn hp₂_in_B

theorem cm1_init_halfspace_est
    {M : Type*} {Y : M → Fin 3 → ℝ} {U_loc : Set M}
    {R_loc s_in r_lo r_hi θ₀ : ℝ} (hR_loc : 0 < R_loc) (hs_pos : 0 < s_in)
    (hr_lo_ge : 200 * s_in ≤ r_lo) (hr_lt : r_lo < r_hi) (hr_hi_lo : 0.10 * R_loc ≤ r_hi)
    (hs_le_R : s_in ≤ 0.0009 * R_loc)
    (hUloc_maps : MapsTo (coordinateToEuclidean ∘ Y) U_loc (ball (0 : 𝔼) R_loc))
    {w_target : Fin 3 → ℝ}
    (hπw : spatialGraphProjection 0 1 w_target = ((1.09 * r_hi : ℝ) : ℂ) * Complex.exp ((θ₀ : ℂ) * I))
    (hnorm_w : ‖coordinateToEuclidean w_target‖ = 1.09 * r_hi)
    {q_v : M} {p_c e_dir : Fin 3 → ℝ}
    (hqv_norm : ‖coordinateToEuclidean (Y q_v)‖ ≤ 0.51 * s_in)
    (hqv_im0 : (Complex.exp (-((θ₀ : ℂ) * I)) * spatialGraphProjection 0 1 (Y q_v)).im = 0)
    (hqv_re : (Complex.exp (-((θ₀ : ℂ) * I)) * spatialGraphProjection 0 1 (Y q_v)).re ≤ s_in / 2)
    (_hpc2 : p_c 2 = 0) (hed2 : e_dir 2 = 0) (hed_u : ‖coordinateToEuclidean e_dir‖ = 1)
    (hpc_n : ‖coordinateToEuclidean (p_c - Y q_v)‖ ≤ 390 * (s_in / 100000))
    (hw_eq : w_target = p_c + ‖coordinateToEuclidean (w_target - p_c)‖ • e_dir) :
    let B : ℝ := s_in / 100000
    (∀ q ∈ U_loc,
      (Complex.exp (-((θ₀ : ℂ) * I)) * spatialGraphProjection 0 1 (Y q)).re -
        (Complex.exp (-((θ₀ : ℂ) * I)) * spatialGraphProjection 0 1 p_c).re - 0.08 * s_in ≤
        ⟪coordinateToEuclidean (Y q - p_c), coordinateToEuclidean e_dir⟫) ∧
    |(Complex.exp (-((θ₀ : ℂ) * I)) * spatialGraphProjection 0 1 p_c).im| ≤ 395 * B ∧
    (Complex.exp (-((θ₀ : ℂ) * I)) * spatialGraphProjection 0 1 p_c).re ≤
      (Complex.exp (-((θ₀ : ℂ) * I)) * spatialGraphProjection 0 1 (Y q_v)).re + 395 * B := by
  intro B
  have hB_pos : 0 < B := by positivity
  have hr_hi_pos : 0 < r_hi := by linarith only [hs_pos, hr_lo_ge, hr_lt]
  have hrot_pc_qv : ‖Complex.exp (-((θ₀ : ℂ) * I)) * spatialGraphProjection 0 1 p_c -
      Complex.exp (-((θ₀ : ℂ) * I)) * spatialGraphProjection 0 1 (Y q_v)‖ ≤ 390 * B := by
    rw [← mul_sub, norm_mul, show -((θ₀ : ℂ) * I) = ((-θ₀ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul, ← dist_eq_norm]
    exact (cm1_propIII11_proj_dist_le p_c (Y q_v)).trans (by simpa [dist_eq_norm, ← map_sub] using hpc_n)
  have hpc_im : |(Complex.exp (-((θ₀ : ℂ) * I)) * spatialGraphProjection 0 1 p_c).im| ≤ 395 * B := by
    have h1 := (Complex.abs_im_le_norm _).trans hrot_pc_qv
    simp only [Complex.sub_im, hqv_im0, sub_zero] at h1; linarith only [h1, hB_pos]
  have hpc_re_hi : (Complex.exp (-((θ₀ : ℂ) * I)) * spatialGraphProjection 0 1 p_c).re ≤
      (Complex.exp (-((θ₀ : ℂ) * I)) * spatialGraphProjection 0 1 (Y q_v)).re + 395 * B := by
    have h1 := (Complex.abs_re_le_norm _).trans hrot_pc_qv
    simp only [Complex.sub_re] at h1; linarith only [(abs_le.mp h1).2, hB_pos]
  let L : ℝ := ‖coordinateToEuclidean (w_target - p_c)‖
  have hpc_norm : ‖coordinateToEuclidean p_c‖ ≤ 0.55 * s_in := by
    have htri : ‖coordinateToEuclidean p_c‖ ≤ ‖coordinateToEuclidean (p_c - Y q_v)‖ + ‖coordinateToEuclidean (Y q_v)‖ := by
      conv_lhs => rw [show p_c = (p_c - Y q_v) + Y q_v by abel, map_add]
      exact norm_add_le _ _
    linarith only [htri, hpc_n, hqv_norm, hs_pos]
  have hL_ge : 1.08 * r_hi ≤ L := by
    have htri : ‖coordinateToEuclidean w_target‖ ≤ L + ‖coordinateToEuclidean p_c‖ := by
      conv_lhs => rw [show w_target = (w_target - p_c) + p_c by abel, map_add]
      exact norm_add_le _ _
    rw [hnorm_w] at htri; linarith only [htri, hpc_norm, hr_lo_ge, hr_lt, hs_pos]
  have hL_pos : 0 < L := by linarith only [hL_ge, hr_hi_pos]
  let e_c : ℂ := Complex.exp (-((θ₀ : ℂ) * I)) * spatialGraphProjection 0 1 e_dir
  have hec_norm : ‖e_c‖ = 1 := by
    dsimp only [e_c]; rw [norm_mul, show -((θ₀ : ℂ) * I) = ((-θ₀ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
    have hsq : ‖spatialGraphProjection 0 1 e_dir‖ ^ 2 = 1 := by
      have h := congrArg (· ^ 2) hed_u
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      change e_dir 0 * e_dir 0 + e_dir 1 * e_dir 1 = 1
      simp only [coordinateToEuclidean_apply, Real.norm_eq_abs, sq_abs, hed2] at h; linarith only [h]
    nlinarith only [hsq, norm_nonneg (spatialGraphProjection 0 1 e_dir)]
  have hec_eq : (L : ℂ) * e_c =
      ((1.09 * r_hi : ℝ) : ℂ) - Complex.exp (-((θ₀ : ℂ) * I)) * spatialGraphProjection 0 1 p_c := by
    have h1 : spatialGraphProjection 0 1 w_target = spatialGraphProjection 0 1 p_c + (L : ℂ) * spatialGraphProjection 0 1 e_dir := by
      have h2 := congrArg (spatialGraphProjection 0 1) hw_eq
      simpa only [map_add, map_smul, Complex.real_smul] using h2
    have h3 := congrArg (fun z : ℂ => Complex.exp (-((θ₀ : ℂ) * I)) * z) h1
    rw [hπw, mul_comm ((1.09 * r_hi : ℝ) : ℂ), ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul] at h3
    rw [mul_add] at h3
    dsimp only [e_c]; linear_combination -h3
  have hec_im : |e_c.im| ≤ 395 * B / (0.10 * R_loc) := by
    have him := congrArg Complex.im hec_eq
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.sub_im, zero_sub] at him
    have h1 : |e_c.im| * L ≤ 395 * B := by
      rw [← abs_of_pos hL_pos, ← abs_mul, mul_comm, him, abs_neg]; exact hpc_im
    rw [le_div_iff₀ (by positivity)]
    have hL2 : 0.10 * R_loc ≤ L := by linarith only [hL_ge, hr_hi_lo, hr_hi_pos]
    nlinarith only [h1, hL2, abs_nonneg e_c.im]
  have hec_re_pos : 0 < e_c.re := by
    set β : ℂ := Complex.exp (-((θ₀ : ℂ) * I)) * spatialGraphProjection 0 1 p_c
    have hre : L * e_c.re = 1.09 * r_hi - β.re := by
      have h1 := congrArg Complex.re hec_eq
      change ((L : ℂ) * e_c).re = (((1.09 * r_hi : ℝ) : ℂ) - β).re at h1
      simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_re] using h1
    have hgt : 0 < L * e_c.re := by
      rw [hre]; dsimp only [B] at hpc_re_hi; linarith only [hpc_re_hi, hqv_re, hr_lo_ge, hr_lt, hs_pos]
    exact pos_of_mul_pos_right hgt hL_pos.le
  have hec_re_ge : 1 - 395 * B / (0.10 * R_loc) ≤ e_c.re := by
    have hsq : e_c.re ^ 2 + e_c.im ^ 2 = 1 := by
      have := congrArg (· ^ 2) hec_norm; rw [Complex.sq_norm, Complex.normSq_apply] at this; linarith only [this]
    have hsmall : 395 * B / (0.10 * R_loc) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; dsimp only [B]; linarith only [hs_le_R, hs_pos, hR_loc]
    have him2 : e_c.im ^ 2 ≤ (395 * B / (0.10 * R_loc)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hec_im 2
    nlinarith only [hsq, him2, hsmall, hec_re_pos, div_nonneg (by positivity : (0 : ℝ) ≤ 395 * B) (by positivity : (0 : ℝ) ≤ 0.10 * R_loc)]
  refine ⟨fun q hqU => ?_, hpc_im, hpc_re_hi⟩
  let d_c : ℂ := Complex.exp (-((θ₀ : ℂ) * I)) * spatialGraphProjection 0 1 (Y q - p_c)
  have hinner_dc : ⟪coordinateToEuclidean (Y q - p_c), coordinateToEuclidean e_dir⟫ = d_c.re * e_c.re + d_c.im * e_c.im := by
    have h1 : ⟪coordinateToEuclidean (Y q - p_c), coordinateToEuclidean e_dir⟫ =
        (spatialGraphProjection 0 1 (Y q - p_c)).re * (spatialGraphProjection 0 1 e_dir).re +
        (spatialGraphProjection 0 1 (Y q - p_c)).im * (spatialGraphProjection 0 1 e_dir).im := by
      rw [PiLp.inner_apply]; simp [Fin.sum_univ_three, hed2, spatialGraphProjection, Complex.equivRealProdCLM_symm_apply]; ring
    rw [h1]
    dsimp only [d_c, e_c]
    simp only [Complex.mul_re, Complex.mul_im, show -((θ₀ : ℂ) * I) = ((-θ₀ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]
    linear_combination
      -(((spatialGraphProjection 0 1 (Y q - p_c)).re * (spatialGraphProjection 0 1 e_dir).re +
        (spatialGraphProjection 0 1 (Y q - p_c)).im * (spatialGraphProjection 0 1 e_dir).im) *
        (Real.cos_sq_add_sin_sq θ₀))
  have hdc_norm : ‖d_c‖ ≤ 1.01 * R_loc := by
    dsimp only [d_c]; rw [norm_mul, show -((θ₀ : ℂ) * I) = ((-θ₀ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul, map_sub, ← dist_eq_norm]
    have htri := dist_triangle (spatialGraphProjection 0 1 (Y q)) 0 (spatialGraphProjection 0 1 p_c)
    have hqR : dist (spatialGraphProjection 0 1 (Y q)) 0 < R_loc := by
      have := cm1_propIII11_proj_dist_le (Y q) 0; rw [map_zero, map_zero] at this
      exact this.trans_lt (mem_ball.mp (hUloc_maps hqU))
    have hpc_n' : dist (0 : ℂ) (spatialGraphProjection 0 1 p_c) ≤ 0.55 * s_in := by
      rw [dist_zero_left]
      have h1 := cm1_propIII11_proj_dist_le p_c 0; rw [map_zero, map_zero, dist_zero_right, dist_zero_right] at h1
      exact h1.trans hpc_norm
    linarith only [htri, hqR, hpc_n', hs_le_R, hs_pos]
  have hdc_re : |d_c.re| ≤ 1.01 * R_loc := (Complex.abs_re_le_norm d_c).trans hdc_norm
  have hdc_im : |d_c.im| ≤ 1.01 * R_loc := (Complex.abs_im_le_norm d_c).trans hdc_norm
  have h1 : |d_c.re * (e_c.re - 1)| ≤ 1.01 * R_loc * (395 * B / (0.10 * R_loc)) := by
    rw [abs_mul]
    have he1 : |e_c.re - 1| ≤ 395 * B / (0.10 * R_loc) := by
      have hre_le1 : e_c.re ≤ 1 := (Complex.re_le_norm e_c).trans hec_norm.le
      exact abs_le.mpr ⟨by linarith only [hec_re_ge], by linarith only [hre_le1, div_nonneg (by positivity : (0 : ℝ) ≤ 395 * B) (by positivity : (0 : ℝ) ≤ 0.10 * R_loc)]⟩
    exact mul_le_mul hdc_re he1 (abs_nonneg _) (by positivity)
  have h2 : |d_c.im * e_c.im| ≤ 1.01 * R_loc * (395 * B / (0.10 * R_loc)) := by
    rw [abs_mul]; exact mul_le_mul hdc_im hec_im (abs_nonneg _) (by positivity)
  have hcancel : 1.01 * R_loc * (395 * B / (0.10 * R_loc)) = 10.1 * 395 * B := by field_simp [hR_loc.ne']; ring
  have hd_split : d_c.re = (Complex.exp (-((θ₀ : ℂ) * I)) * spatialGraphProjection 0 1 (Y q)).re -
      (Complex.exp (-((θ₀ : ℂ) * I)) * spatialGraphProjection 0 1 p_c).re := by
    dsimp only [d_c]; rw [map_sub, mul_sub, Complex.sub_re]
  rw [hcancel] at h1 h2
  have hB_est : 10.1 * 395 * B ≤ 0.04 * s_in := by dsimp only [B]; linarith only [hs_pos]
  have hlin_eq : d_c.re * e_c.re + d_c.im * e_c.im = d_c.re + d_c.re * (e_c.re - 1) + d_c.im * e_c.im := by ring
  rw [hinner_dc, hlin_eq]
  linarith only [(abs_le.mp h1).1, (abs_le.mp h2).1, hB_est, hd_split]

theorem cm1_init_cand_ray_near
    {M : Type*} [TopologicalSpace M] {Y : M → Fin 3 → ℝ}
    {U_loc : Set M} {hUloc_open : IsOpen U_loc}
    {s_in r_lo r_hi θ₀ : ℝ} (hs_pos : 0 < s_in) (hr_lo_ge : 200 * s_in ≤ r_lo) (hr_lt : r_lo < r_hi)
    {w_target pc : Fin 3 → ℝ}
    (hπw : spatialGraphProjection 0 1 w_target = ((1.09 * r_hi : ℝ) : ℂ) * Complex.exp ((θ₀ : ℂ) * I))
    (hpc_hi : (Complex.exp (-((θ₀ : ℂ) * I)) * spatialGraphProjection 0 1 pc).re ≤ 0.6 * s_in)
    (hpc_lo : 0 - 0.05 * s_in ≤ (Complex.exp (-((θ₀ : ℂ) * I)) * spatialGraphProjection 0 1 pc).re)
    (hpc_im : |(Complex.exp (-((θ₀ : ℂ) * I)) * spatialGraphProjection 0 1 pc).im| ≤ 395 * (s_in / 100000))
    {x z : (⟨U_loc, hUloc_open⟩ : TopologicalSpace.Opens M)} (ν : Path x z)
    (hν_t : ∀ t, ∃ u ∈ segment ℝ pc w_target, ‖coordinateToEuclidean (Y (ν t).1 - u)‖ < (s_in / 100000) / 7)
    {q : M} (hq : q ∈ (Subtype.val : (⟨U_loc, hUloc_open⟩ : TopologicalSpace.Opens M) → M) '' range ν) :
    ∃ ρ ∈ Icc (0 : ℝ) (1.09 * r_hi),
      ‖spatialGraphProjection 0 1 (Y q) - (ρ : ℂ) * Complex.exp ((θ₀ : ℂ) * I)‖ ≤ 1.5 * s_in := by
  let B : ℝ := s_in / 100000
  have hB_pos : 0 < B := by positivity
  have hr_hi_pos : 0 < r_hi := by linarith only [hs_pos, hr_lo_ge, hr_lt]
  rcases hq with ⟨_, ⟨τ, rfl⟩, rfl⟩
  obtain ⟨u, ⟨s, t, hs, ht, hst, rfl⟩, hlt⟩ := hν_t τ
  let ζ : ℂ := Complex.exp (-((θ₀ : ℂ) * I)) * spatialGraphProjection 0 1 (Y (ν τ).1)
  let ζu : ℂ := Complex.exp (-((θ₀ : ℂ) * I)) * spatialGraphProjection 0 1 (s • pc + t • w_target)
  have hdiff : ‖ζ - ζu‖ < B / 7 := by
    dsimp only [ζ, ζu]; rw [← mul_sub, norm_mul, show -((θ₀ : ℂ) * I) = ((-θ₀ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul, ← dist_eq_norm]
    exact (cm1_propIII11_proj_dist_le _ _).trans_lt (by simpa [dist_eq_norm, ← map_sub] using hlt)
  set α_pc : ℂ := Complex.exp (-((θ₀ : ℂ) * I)) * spatialGraphProjection 0 1 pc
  have hζu_eq : ζu = (s : ℂ) * α_pc + (t : ℂ) * ((1.09 * r_hi : ℝ) : ℂ) := by
    dsimp only [ζu, α_pc]; rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul, hπw, mul_add]
    congr 1
    · ring
    · rw [show Complex.exp (-((θ₀ : ℂ) * I)) * ((t : ℂ) * (((1.09 * r_hi : ℝ) : ℂ) * Complex.exp ((θ₀ : ℂ) * I))) =
        ((t : ℂ) * ((1.09 * r_hi : ℝ) : ℂ)) * (Complex.exp (-((θ₀ : ℂ) * I)) * Complex.exp ((θ₀ : ℂ) * I)) by ring,
        ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  have hζu_re_lo : -0.05 * s_in ≤ ζu.re := by
    rw [hζu_eq]; simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have ha := mul_le_mul_of_nonneg_left (by linarith only [hpc_lo] : -0.05 * s_in ≤ α_pc.re) hs
    have hb := mul_le_mul_of_nonneg_left (by linarith only [hr_hi_pos, hs_pos] : -0.05 * s_in ≤ 1.09 * r_hi) ht
    have hc : s * (-0.05 * s_in) + t * (-0.05 * s_in) = -0.05 * s_in := by rw [← add_mul, hst, one_mul]
    linarith only [ha, hb, hc]
  have hζu_re_hi : ζu.re ≤ 1.09 * r_hi := by
    rw [hζu_eq]; simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have ha := mul_le_mul_of_nonneg_left (hpc_hi.trans (show 0.6 * s_in ≤ 1.09 * r_hi by linarith only [hr_lo_ge, hr_lt, hs_pos])) hs
    have hb := mul_le_mul_of_nonneg_left (le_refl (1.09 * r_hi)) ht
    have hc : s * (1.09 * r_hi) + t * (1.09 * r_hi) = 1.09 * r_hi := by rw [← add_mul, hst, one_mul]
    linarith only [ha, hb, hc]
  have hζu_im : |ζu.im| ≤ 395 * B := by
    rw [hζu_eq]; simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, mul_zero]
    rw [abs_mul, abs_of_nonneg hs]
    have hs1 : s ≤ 1 := by linarith only [ht, hst]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs1).trans hpc_im
  let ρ : ℝ := max 0 (min (1.09 * r_hi) ζu.re)
  refine ⟨ρ, ⟨le_max_left _ _, max_le (by positivity) (min_le_left _ _)⟩, ?_⟩
  have hrot_eq : ‖spatialGraphProjection 0 1 (Y (ν τ).1) - (ρ : ℂ) * Complex.exp ((θ₀ : ℂ) * I)‖ = ‖ζ - (ρ : ℂ)‖ := by
    dsimp only [ζ]
    have hEq : Complex.exp (-((θ₀ : ℂ) * I)) * spatialGraphProjection 0 1 (Y (ν τ).1) - (ρ : ℂ) =
        Complex.exp (-((θ₀ : ℂ) * I)) * (spatialGraphProjection 0 1 (Y (ν τ).1) - (ρ : ℂ) * Complex.exp ((θ₀ : ℂ) * I)) := by
      rw [mul_sub, mul_comm (ρ : ℂ), ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
    rw [hEq, norm_mul, show -((θ₀ : ℂ) * I) = ((-θ₀ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [hrot_eq]
  have htri : ‖ζ - (ρ : ℂ)‖ ≤ ‖ζ - ζu‖ + ‖ζu - (ρ : ℂ)‖ := by
    conv_lhs => rw [show ζ - (ρ : ℂ) = (ζ - ζu) + (ζu - (ρ : ℂ)) by ring]
    exact norm_add_le _ _
  have hρ_diff : |ζu.re - ρ| ≤ 0.05 * s_in := by
    dsimp only [ρ]; rw [min_eq_right hζu_re_hi]
    rcases le_total 0 ζu.re with h0 | h0
    · rw [max_eq_right h0, sub_self, abs_zero]; linarith only [hs_pos]
    · rw [max_eq_left h0, sub_zero, abs_of_nonpos h0]; linarith only [hζu_re_lo]
  have hζu_ρ : ‖ζu - (ρ : ℂ)‖ ≤ 0.05 * s_in + 395 * B := by
    have hsq : ‖ζu - (ρ : ℂ)‖ ^ 2 ≤ (0.05 * s_in + 395 * B) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
      have h1 : (ζu.re - ρ) ^ 2 ≤ (0.05 * s_in) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hρ_diff 2
      have h2 : ζu.im ^ 2 ≤ (395 * B) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hζu_im 2
      nlinarith only [h1, h2, hs_pos, hB_pos]
    nlinarith only [hsq, norm_nonneg (ζu - (ρ : ℂ)), hs_pos, hB_pos]
  dsimp only [B] at hdiff hζu_ρ; linarith only [htri, hdiff, hζu_ρ, hs_pos]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_init_ray_span
#print axioms TwoAxisHelicoid.cm1_init_interior_closure_eq
#print axioms TwoAxisHelicoid.cm1_init_second_vertical_point
#print axioms TwoAxisHelicoid.cm1_init_halfspace_est
#print axioms TwoAxisHelicoid.cm1_init_cand_ray_near
