import TwoAxisHelicoid.CM1PropIII11LocalLift
import TwoAxisHelicoid.CatenoidMonotoneChain

/-!
# CM I Proposition III.1.1 — Stage 3B-2: Sector Local Data & Radial Overlap Gluing

Factors the radial-slice data construction (`cm1_propIII11_sector_local_data`) and canonical
vertical-ordering + overlap gluing (`cm1_propIII11_sector_step_glue`) out of
`TwoAxisHelicoid.CM1PropIII11Graph` so every module stays compact and compiles cleanly well within budget.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Function Topology Metric InnerProductSpace Manifold
open scoped Topology ContDiff Manifold RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Reusable geometry, continuity, IVT, and local-injectivity helpers -/

theorem cm1_propIII11_localSector_convex (r θ_c : ℝ) : Convex ℝ (cm1PropIII11LocalSector r θ_c) := by
  have hEq : cm1PropIII11LocalSector r θ_c = Complex.equivRealProdCLM.symm ''
      (Ioo (Real.log (0.90 * r)) (Real.log (1.10 * r)) ×ˢ Ioo (θ_c - Real.pi / 5) (θ_c + Real.pi / 5)) := by
    ext z; constructor
    · intro hz; exact ⟨(z.re, z.im), ⟨⟨hz.1, hz.2.1⟩, ⟨hz.2.2.1, hz.2.2.2⟩⟩, Complex.ext rfl rfl⟩
    · rintro ⟨⟨a, b⟩, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl⟩; exact ⟨h1, h2, h3, h4⟩
  rw [hEq]; exact ((convex_Ioo _ _).prod (convex_Ioo _ _)).linear_image Complex.equivRealProdCLM.symm.toLinearMap

theorem cm1_propIII11_fullSector_convex (r_lo r_hi θ_c : ℝ) :
    Convex ℝ (cm1PropIII11FullSector r_lo r_hi θ_c) := by
  have hEq : cm1PropIII11FullSector r_lo r_hi θ_c = Complex.equivRealProdCLM.symm ''
      (Ioo (Real.log r_lo) (Real.log r_hi) ×ˢ Ioo (θ_c - Real.pi / 5) (θ_c + Real.pi / 5)) := by
    ext z; constructor
    · intro hz; exact ⟨(z.re, z.im), ⟨⟨hz.1, hz.2.1⟩, ⟨hz.2.2.1, hz.2.2.2⟩⟩, Complex.ext rfl rfl⟩
    · rintro ⟨⟨a, b⟩, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl⟩; exact ⟨h1, h2, h3, h4⟩
  rw [hEq]; exact ((convex_Ioo _ _).prod (convex_Ioo _ _)).linear_image Complex.equivRealProdCLM.symm.toLinearMap

theorem cm1_propIII11_proj_dist_le (a b : Fin 3 → ℝ) :
    dist (spatialGraphProjection 0 1 a) (spatialGraphProjection 0 1 b) ≤
      dist (coordinateToEuclidean a) (coordinateToEuclidean b) := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, ← map_sub]
  have hsq : ‖coordinateToEuclidean (a - b)‖ ^ 2 = ‖spatialGraphProjection 0 1 (a - b)‖ ^ 2 + (a 2 - b 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    change ‖a 0 - b 0‖ ^ 2 + ‖a 1 - b 1‖ ^ 2 + ‖a 2 - b 2‖ ^ 2 =
      (a 0 - b 0) * (a 0 - b 0) + (a 1 - b 1) * (a 1 - b 1) + (a 2 - b 2) ^ 2
    simp only [Real.norm_eq_abs, sq_abs]; ring
  nlinarith only [hsq, norm_nonneg (coordinateToEuclidean (a - b)),
    norm_nonneg (spatialGraphProjection 0 1 (a - b)), sq_nonneg (a 2 - b 2)]

theorem cm1_propIII11_local_proj_injOn
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ}
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q)) {q : M}
    (hnv : Injective (fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y) ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q))) :
    LocallyInjectiveAt (spatialGraphProjection 0 1 ∘ Y) q := by
  let c := chartAt ℂ q; let z₀ := c q
  have hqc : q ∈ c.source := mem_chart_source ℂ q
  have hz₀ : z₀ ∈ c.target := c.map_source hqc
  let P : ℂ → ℂ := (spatialGraphProjection 0 1 ∘ Y) ∘ c.symm
  have hP_sm : ContDiffAt ℝ ∞ P z₀ := (spatialGraphProjection 0 1).contDiff.contDiffAt.comp z₀ (regular q z₀ hz₀).1
  have hP_bij : Bijective (fderiv ℝ P z₀) :=
    ⟨hnv, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl (f := (fderiv ℝ P z₀).toLinearMap)).mp hnv⟩
  let A : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofBijective (fderiv ℝ P z₀).toLinearMap hP_bij).toContinuousLinearEquiv
  have hP_strict : HasStrictFDerivAt P A.toContinuousLinearMap z₀ := hP_sm.hasStrictFDerivAt (by simp)
  let e := hP_strict.toOpenPartialHomeomorph P
  refine ⟨c.source ∩ c ⁻¹' e.source,
    (c.continuousOn.isOpen_inter_preimage c.open_source e.open_source).mem_nhds
      ⟨hqc, hP_strict.mem_toOpenPartialHomeomorph_source⟩, fun m₁ hm₁ m₂ hm₂ hEq => ?_⟩
  have heq : e (c m₁) = e (c m₂) := by
    change spatialGraphProjection 0 1 (Y (c.symm (c m₁))) = spatialGraphProjection 0 1 (Y (c.symm (c m₂)))
    rw [c.left_inv hm₁.1, c.left_inv hm₂.1]; exact hEq
  have hcm : c m₁ = c m₂ := e.injOn hm₁.2 hm₂.2 heq
  calc m₁ = c.symm (c m₁) := (c.left_inv hm₁.1).symm
    _ = c.symm (c m₂) := congrArg c.symm hcm
    _ = m₂ := c.left_inv hm₂.1

theorem cm1_propIII11_sector_log_continuousOn
    {M : Type*} [TopologicalSpace M] {Y : M → Fin 3 → ℝ} (contY : Continuous Y)
    {S : Set M} {r θ_c : ℝ} (hr : 0 < r)
    (hS_near : ∀ q ∈ S, ‖spatialGraphProjection 0 1 (Y q) - (r : ℂ) * Complex.exp ((θ_c : ℂ) * I)‖ ≤ 0.08 * r) :
    ContinuousOn (fun q : M => cm1PropIII11SectorLog θ_c (spatialGraphProjection 0 1 (Y q))) S := by
  intro q hq
  have hsp := cm1_propIII11_sector_log_spec hr (by positivity) le_rfl (hS_near q hq)
  have hz_ne : spatialGraphProjection 0 1 (Y q) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hsp; linarith only [hsp.1, hr]
  have hu_slit : spatialGraphProjection 0 1 (Y q) * Complex.exp (-((θ_c : ℂ) * I)) ∈ Complex.slitPlane := by
    left
    have hcos : 0 < Real.cos (Complex.arg (spatialGraphProjection 0 1 (Y q) * Complex.exp (-((θ_c : ℂ) * I)))) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith only [(abs_lt.mp hsp.2.2.2.1).1, Real.pi_pos],
        by linarith only [(abs_lt.mp hsp.2.2.2.1).2, Real.pi_pos]⟩
    have hnu : 0 < ‖spatialGraphProjection 0 1 (Y q) * Complex.exp (-((θ_c : ℂ) * I))‖ := by
      rw [norm_mul, show -((θ_c : ℂ) * I) = ((-θ_c : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]; linarith only [hsp.1, hr]
    have hre : (spatialGraphProjection 0 1 (Y q) * Complex.exp (-((θ_c : ℂ) * I))).re =
        ‖spatialGraphProjection 0 1 (Y q) * Complex.exp (-((θ_c : ℂ) * I))‖ *
          Real.cos (Complex.arg (spatialGraphProjection 0 1 (Y q) * Complex.exp (-((θ_c : ℂ) * I)))) := by
      rw [Complex.cos_arg (norm_ne_zero_iff.mp hnu.ne')]; field_simp [hnu.ne']
    rw [hre]; exact mul_pos hnu hcos
  have hπY_at : ContinuousAt (fun m : M => spatialGraphProjection 0 1 (Y m)) q :=
    ((spatialGraphProjection 0 1).continuous.comp contY).continuousAt
  have h1 : ContinuousAt (fun m : M => Real.log ‖spatialGraphProjection 0 1 (Y m)‖) q :=
    ContinuousAt.comp (g := Real.log) (f := fun m : M => ‖spatialGraphProjection 0 1 (Y m)‖)
      (Real.continuousAt_log (norm_ne_zero_iff.mpr hz_ne)) hπY_at.norm
  have h2 : ContinuousAt (fun m : M =>
      Complex.arg (spatialGraphProjection 0 1 (Y m) * Complex.exp (-((θ_c : ℂ) * I)))) q :=
    ContinuousAt.comp (g := Complex.arg)
      (f := fun m : M => spatialGraphProjection 0 1 (Y m) * Complex.exp (-((θ_c : ℂ) * I)))
      (Complex.continuousAt_arg hu_slit) (hπY_at.mul continuousAt_const)
  show ContinuousWithinAt (fun m : M => (Real.log ‖spatialGraphProjection 0 1 (Y m)‖ : ℂ) +
    ((θ_c + Complex.arg (spatialGraphProjection 0 1 (Y m) * Complex.exp (-((θ_c : ℂ) * I))) : ℝ) : ℂ) * I) S q
  exact ((Complex.continuous_ofReal.continuousAt.comp h1).add
    ((Complex.continuous_ofReal.continuousAt.comp (continuousAt_const.add h2)).mul
      continuousAt_const)).continuousWithinAt

theorem cm1_propIII11_barrier_ivt
    {M : Type*} [TopologicalSpace M] {Y : M → Fin 3 → ℝ} (contY : Continuous Y)
    {U_loc : Set M} {v : ℂ → ℝ} {c : ℂ} {ρ : ℝ}
    (hvc : ContinuousOn v (ball c ρ))
    (hvmiss : ∀ q ∈ U_loc, spatialGraphProjection 0 1 (Y q) ∈ ball c ρ → Y q 2 ≠ v (spatialGraphProjection 0 1 (Y q)))
    {S : Set M} {a b : M} {σ : ℝ} (hSc : IsPreconnected S) (ha : a ∈ S) (hb : b ∈ S)
    (hSin : ∀ q ∈ S, q ∈ U_loc ∧ spatialGraphProjection 0 1 (Y q) ∈ ball c ρ)
    (hσ : σ = 1 ∨ σ = -1) (hlt : σ * Y a 2 < σ * v (spatialGraphProjection 0 1 (Y a))) :
    σ * Y b 2 < σ * v (spatialGraphProjection 0 1 (Y b)) := by
  let g : M → ℝ := fun q => σ * (v (spatialGraphProjection 0 1 (Y q)) - Y q 2)
  have hg_cont : ContinuousOn g S := continuousOn_const.mul
    ((hvc.comp ((spatialGraphProjection 0 1).continuous.comp contY).continuousOn fun q hq => (hSin q hq).2).sub
      ((continuous_apply 2).comp contY).continuousOn)
  by_contra hle; push Not at hle
  have h0_mem : (0 : ℝ) ∈ Icc (g b) (g a) :=
    ⟨by dsimp only [g]; linarith only [hle], by dsimp only [g]; linarith only [hlt]⟩
  obtain ⟨m, hmS, hm0⟩ := (hSc.image g hg_cont).Icc_subset (mem_image_of_mem g hb) (mem_image_of_mem g ha) h0_mem
  have hσ_ne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  exact hvmiss m (hSin m hmS).1 (hSin m hmS).2 (by linarith only [(mul_eq_zero.mp hm0).resolve_left hσ_ne])

theorem cm1_propIII11_clopen_lift_agree
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (contY : Continuous Y) (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    {Ψ_r : ℂ → M} {u_r : ℂ → ℝ} {r θ_c : ℝ} (hr : 0 < r)
    (hΨr_c : ContinuousOn Ψ_r (cm1PropIII11LocalSector r θ_c))
    (hΨr_p : ∀ w ∈ cm1PropIII11LocalSector r θ_c, Y (Ψ_r w) = logarithmicGraph u_r w ∧
      Injective (fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y) ∘ (chartAt ℂ (Ψ_r w)).symm) ((chartAt ℂ (Ψ_r w)) (Ψ_r w))))
    {C : Set M} (hCc : IsPreconnected C) {a₀ a₁ : M} (ha₀ : a₀ ∈ C) (ha₁ : a₁ ∈ C)
    (hC_near : ∀ q ∈ C, ‖spatialGraphProjection 0 1 (Y q) - (r : ℂ) * Complex.exp ((θ_c : ℂ) * I)‖ ≤ 0.08 * r)
    (hΨ_a₀ : Ψ_r (cm1PropIII11SectorLog θ_c (spatialGraphProjection 0 1 (Y a₀))) = a₀) :
    Ψ_r (cm1PropIII11SectorLog θ_c (spatialGraphProjection 0 1 (Y a₁))) = a₁ := by
  let _instPC : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.mp hCc
  have hC_in_Ar : ∀ q ∈ C, cm1PropIII11SectorLog θ_c (spatialGraphProjection 0 1 (Y q)) ∈ cm1PropIII11LocalSector r θ_c := fun q hq => by
    have hsp := cm1_propIII11_sector_log_spec hr (by positivity) le_rfl (hC_near q hq)
    exact ⟨by rw [hsp.2.2.2.2.1]; exact Real.log_lt_log (by positivity) (by linarith only [hsp.1, hr]),
      by rw [hsp.2.2.2.2.1]; exact Real.log_lt_log (by linarith only [hsp.1, hr]) (by linarith only [hsp.2.1, hr]),
      by rw [hsp.2.2.2.2.2]; linarith only [(abs_lt.mp hsp.2.2.2.1).1, Real.pi_pos],
      by rw [hsp.2.2.2.2.2]; linarith only [(abs_lt.mp hsp.2.2.2.1).2, Real.pi_pos]⟩
  have hlog_c := cm1_propIII11_sector_log_continuousOn contY hr hC_near
  let f_C : C → M := fun x => Ψ_r (cm1PropIII11SectorLog θ_c (spatialGraphProjection 0 1 (Y x.1)))
  have hfC_cont : Continuous f_C :=
    continuousOn_iff_continuous_domRestrict.mp (hΨr_c.comp hlog_c fun q hq => hC_in_Ar q hq)
  let T_C : Set C := {x | f_C x = x.1}
  have hT_open : IsOpen T_C := by
    rw [isOpen_iff_mem_nhds]; intro x hx
    have hfx : f_C x = x.1 := hx
    have hnv : Injective (fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y) ∘ (chartAt ℂ x.1).symm) ((chartAt ℂ x.1) x.1)) := by
      have := (hΨr_p _ (hC_in_Ar x.1 x.2)).2
      rwa [show Ψ_r (cm1PropIII11SectorLog θ_c (spatialGraphProjection 0 1 (Y x.1))) = x.1 from hfx] at this
    obtain ⟨O_x, hOx_nhd, hOx_inj⟩ := cm1_propIII11_local_proj_injOn regular hnv
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds hOx_nhd,
      hfC_cont.continuousAt.preimage_mem_nhds (hfx.symm ▸ hOx_nhd)] with y hy1 hy2
    refine hOx_inj hy2 hy1 ?_
    change spatialGraphProjection 0 1 (Y (Ψ_r (cm1PropIII11SectorLog θ_c (spatialGraphProjection 0 1 (Y y.1))))) = _
    rw [(hΨr_p _ (hC_in_Ar y.1 y.2)).1]
    have hexp := (cm1_propIII11_sector_log_spec hr (by positivity) le_rfl (hC_near y.1 y.2)).2.2.1
    calc spatialGraphProjection 0 1 (logarithmicGraph u_r (cm1PropIII11SectorLog θ_c (spatialGraphProjection 0 1 (Y y.1))))
        = Complex.exp (cm1PropIII11SectorLog θ_c (spatialGraphProjection 0 1 (Y y.1))) := by
          apply Complex.ext <;> simp [spatialGraphProjection, Complex.equivRealProdCLM_symm_apply, logarithmicGraph]
      _ = spatialGraphProjection 0 1 (Y y.1) := hexp
  have hwhole : T_C = univ := IsClopen.eq_univ ⟨isClosed_eq hfC_cont continuous_subtype_val, hT_open⟩ ⟨⟨a₀, ha₀⟩, hΨ_a₀⟩
  have hmem : (⟨a₁, ha₁⟩ : C) ∈ T_C := by rw [hwhole]; trivial
  exact hmem

private lemma cm1_propIII11_dist_ray_le
    {M : Type*} [TopologicalSpace M] {Y : M → Fin 3 → ℝ} {U_loc : Set M} {h_slab θ_c : ℝ}
    (hUloc_slab : ∀ q ∈ closure U_loc, |Y q 2| ≤ h_slab)
    {q : M} {ρ : ℝ} (hqU : q ∈ U_loc) :
    dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean ![ρ * Real.cos θ_c, ρ * Real.sin θ_c, 0]) ≤
      ‖spatialGraphProjection 0 1 (Y q) - (ρ : ℂ) * Complex.exp ((θ_c : ℂ) * I)‖ + h_slab := by
  have hπ : spatialGraphProjection 0 1 ![ρ * Real.cos θ_c, ρ * Real.sin θ_c, 0] = (ρ : ℂ) * Complex.exp ((θ_c : ℂ) * I) := by
    apply Complex.ext
    · change ρ * Real.cos θ_c = _; simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    · change ρ * Real.sin θ_c = _; simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hsq : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean ![ρ * Real.cos θ_c, ρ * Real.sin θ_c, 0]) ^ 2 =
      ‖spatialGraphProjection 0 1 (Y q) - (ρ : ℂ) * Complex.exp ((θ_c : ℂ) * I)‖ ^ 2 + (Y q 2) ^ 2 := by
    rw [← hπ, ← map_sub, dist_eq_norm, ← map_sub, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    change ‖Y q 0 - ρ * Real.cos θ_c‖ ^ 2 + ‖Y q 1 - ρ * Real.sin θ_c‖ ^ 2 + ‖Y q 2 - 0‖ ^ 2 =
      (Y q 0 - ρ * Real.cos θ_c) * (Y q 0 - ρ * Real.cos θ_c) +
      (Y q 1 - ρ * Real.sin θ_c) * (Y q 1 - ρ * Real.sin θ_c) + (Y q 2) ^ 2
    simp only [sub_zero, Real.norm_eq_abs, sq_abs]; ring
  have hz : (Y q 2) ^ 2 ≤ h_slab ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hUloc_slab q (subset_closure hqU)) 2
  have hh0 : 0 ≤ h_slab := (abs_nonneg _).trans (hUloc_slab q (subset_closure hqU))
  nlinarith only [hsq, hz, hh0, dist_nonneg (x := coordinateToEuclidean (Y q))
    (y := coordinateToEuclidean ![ρ * Real.cos θ_c, ρ * Real.sin θ_c, 0]),
    norm_nonneg (spatialGraphProjection 0 1 (Y q) - (ρ : ℂ) * Complex.exp ((θ_c : ℂ) * I))]

private lemma cm1_propIII11_norm_cRay {ρ θ_c : ℝ} (hρ : 0 ≤ ρ) :
    ‖coordinateToEuclidean ![ρ * Real.cos θ_c, ρ * Real.sin θ_c, 0]‖ = ρ := by
  rw [EuclideanSpace.norm_eq]; simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  change √((ρ * Real.cos θ_c) ^ 2 + (ρ * Real.sin θ_c) ^ 2 + 0 ^ 2) = ρ
  have h1 : (ρ * Real.cos θ_c) ^ 2 + (ρ * Real.sin θ_c) ^ 2 + 0 ^ 2 = ρ ^ 2 := by
    linear_combination ρ ^ 2 * Real.cos_sq_add_sin_sq θ_c
  rw [h1, Real.sqrt_sq hρ]

/-! ### 2. Single-radius local data extraction -/

theorem cm1_propIII11_sector_local_data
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
    {s_in r_lo r_hi h_slab θ_c r : ℝ} (hs_pos : 0 < s_in)
    (hr_lo_ge : 200 * s_in ≤ r_lo) (hr_lt : r_lo < r_hi) (hr_hi_le : r_hi ≤ 0.18 * R_loc)
    (hh_le : h_slab ≤ cm1PropIII11SepSlabRatio * (0.42 * r_lo))
    (hUloc_slab : ∀ q ∈ closure U_loc, |Y q 2| ≤ h_slab)
    (p : Fin 3 → M) (Γ : Fin 3 → Set M) (pt : Fin 3 → ℝ → M)
    (hp_H : ∀ i : Fin 3, p i ∈ {q ∈ U_loc | s_in < (Complex.exp (-((θ_c : ℂ) * I)) * spatialGraphProjection 0 1 (Y q)).re})
    (hp_sep : ∀ i j : Fin 3, i ≠ j →
      p j ∉ connectedComponentIn {q ∈ U_loc | s_in < (Complex.exp (-((θ_c : ℂ) * I)) * spatialGraphProjection 0 1 (Y q)).re} (p i))
    (hΓ_sub : ∀ i : Fin 3, Γ i ⊆ U_loc)
    (hΓ_tight : ∀ i : Fin 3, catenoid_monotone_tight (coordinateToEuclidean ∘ Y) (Γ i) (s_in / 4))
    (hpt_spec : ∀ i : Fin 3, ∀ ρ ∈ Icc (0.25 * r_lo) (1.08 * r_hi),
      pt i ρ ∈ Γ i ∧ pt i ρ ∈ connectedComponentIn {q ∈ U_loc | s_in < (Complex.exp (-((θ_c : ℂ) * I)) * spatialGraphProjection 0 1 (Y q)).re} (p i) ∧
      ‖spatialGraphProjection 0 1 (Y (pt i ρ)) - (ρ : ℂ) * Complex.exp ((θ_c : ℂ) * I)‖ ≤ 1.5 * s_in)
    (hΓ_core : ∃ p_core ∈ U_loc, ∀ i : Fin 3, ∃ b ∈ Γ i,
      b ∈ connectedComponentIn (U_loc ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (0 : 𝔼) (2.5 * s_in)) p_core)
    (hrI : r ∈ Icc r_lo (1.05 * r_hi)) :
    let cRay : ℝ → Fin 3 → ℝ := fun ρ => ![ρ * Real.cos θ_c, ρ * Real.sin θ_c, 0]
    ∃ (i_b i_m i_t : Fin 3) (v_lo v_hi : ℂ → ℝ) (Ψ_r : ℂ → M) (u_r : ℂ → ℝ),
      i_b ≠ i_m ∧ i_b ≠ i_t ∧ i_m ≠ i_t ∧
      ContDiffOn ℝ ∞ v_lo (ball (spatialGraphProjection 0 1 (cRay r)) (0.85 * (0.95 * r))) ∧
      ContDiffOn ℝ ∞ v_hi (ball (spatialGraphProjection 0 1 (cRay r)) (0.85 * (0.95 * r))) ∧
      (∀ w ∈ ball (spatialGraphProjection 0 1 (cRay r)) (0.85 * (0.95 * r)),
        ∀ u : ℂ, |fderiv ℝ v_lo w u| ≤ (1 / 1000 : ℝ) * ‖u‖) ∧
      (∀ w ∈ ball (spatialGraphProjection 0 1 (cRay r)) (0.85 * (0.95 * r)),
        ∀ u : ℂ, |fderiv ℝ v_hi w u| ≤ (1 / 1000 : ℝ) * ‖u‖) ∧
      (∀ q ∈ U_loc, spatialGraphProjection 0 1 (Y q) ∈ ball (spatialGraphProjection 0 1 (cRay r)) (0.85 * (0.95 * r)) →
        Y q 2 ≠ v_lo (spatialGraphProjection 0 1 (Y q)) ∧ Y q 2 ≠ v_hi (spatialGraphProjection 0 1 (Y q))) ∧
      Y (pt i_b r) 2 < v_lo (spatialGraphProjection 0 1 (Y (pt i_b r))) ∧
      v_lo (spatialGraphProjection 0 1 (Y (pt i_m r))) < Y (pt i_m r) 2 ∧
      Y (pt i_m r) 2 < v_hi (spatialGraphProjection 0 1 (Y (pt i_m r))) ∧
      v_hi (spatialGraphProjection 0 1 (Y (pt i_t r))) < Y (pt i_t r) 2 ∧
      ContinuousOn Ψ_r (cm1PropIII11LocalSector r θ_c) ∧
      Ψ_r (cm1PropIII11SectorLog θ_c (spatialGraphProjection 0 1 (Y (pt i_m r)))) = pt i_m r ∧
      (∀ w ∈ cm1PropIII11LocalSector r θ_c,
        Ψ_r w ∈ U_loc ∧ Y (Ψ_r w) = logarithmicGraph u_r w ∧ ContDiffAt ℝ ∞ u_r w ∧
        v_lo (Complex.exp w) < u_r w ∧ u_r w < v_hi (Complex.exp w) ∧
        Injective (fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y) ∘ (chartAt ℂ (Ψ_r w)).symm) ((chartAt ℂ (Ψ_r w)) (Ψ_r w)))) := by
  intro cRay
  have hr_lo_pos : 0 < r_lo := by linarith only [hs_pos, hr_lo_ge]
  have hr_hi_pos : 0 < r_hi := hr_lo_pos.trans hr_lt
  have hr_pos : 0 < r := lt_of_lt_of_le hr_lo_pos hrI.1
  have contY : Continuous Y := embedded.continuous
  let X : M → 𝔼 := coordinateToEuclidean ∘ Y
  let H_c := {q ∈ U_loc | s_in < (Complex.exp (-((θ_c : ℂ) * I)) * spatialGraphProjection 0 1 (Y q)).re}
  have hCge1 : (1 : ℝ) ≤ universalStableCurvatureConstant := universalStableCurvatureConstant_ge_one
  have hh_tiny : h_slab ≤ r_lo / 10 ^ 13 := by
    have hrat : cm1PropIII11SepSlabRatio ≤ 1 / 10 ^ 13 := by
      unfold cm1PropIII11SepSlabRatio
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith only [hCge1])
    have h1 : h_slab ≤ (1 / 10 ^ 13) * (0.42 * r_lo) := hh_le.trans (mul_le_mul_of_nonneg_right hrat (by positivity))
    linarith only [h1, hr_lo_pos]
  have hπcRay : ∀ ρ : ℝ, spatialGraphProjection 0 1 (cRay ρ) = (ρ : ℂ) * Complex.exp ((θ_c : ℂ) * I) := fun ρ => by
    apply Complex.ext
    · change ρ * Real.cos θ_c = _; simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    · change ρ * Real.sin θ_c = _; simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hball_sub_Hc : U_loc ∩ X ⁻¹' ball (coordinateToEuclidean (cRay r)) (0.95 * r) ⊆ H_c := by
    intro q ⟨hqU, hqB⟩
    refine ⟨hqU, ?_⟩
    have h1 : ‖spatialGraphProjection 0 1 (Y q) - (r : ℂ) * Complex.exp ((θ_c : ℂ) * I)‖ < 0.95 * r := by
      rw [← hπcRay r, ← dist_eq_norm]
      exact (cm1_propIII11_proj_dist_le (Y q) (cRay r)).trans_lt (mem_ball.mp hqB)
    have h2 : ‖Complex.exp (-((θ_c : ℂ) * I)) * spatialGraphProjection 0 1 (Y q) - (r : ℂ)‖ < 0.95 * r := by
      have hEq : Complex.exp (-((θ_c : ℂ) * I)) * spatialGraphProjection 0 1 (Y q) - (r : ℂ) =
          Complex.exp (-((θ_c : ℂ) * I)) * (spatialGraphProjection 0 1 (Y q) - (r : ℂ) * Complex.exp ((θ_c : ℂ) * I)) := by
        rw [mul_sub, mul_comm (r : ℂ), ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
      rw [hEq, norm_mul, show -((θ_c : ℂ) * I) = ((-θ_c : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
      exact h1
    have hre := (Complex.abs_re_le_norm _).trans_lt h2
    simp only [Complex.sub_re, Complex.ofReal_re] at hre
    linarith only [(abs_lt.mp hre).1, hrI.1, hr_lo_ge, hs_pos]
  have hr_span : r ∈ Icc (0.25 * r_lo) (1.08 * r_hi) := ⟨by linarith only [hrI.1, hr_lo_pos], by linarith only [hrI.2, hr_hi_pos]⟩
  have hkill_span : 0.30 * r ∈ Icc (0.25 * r_lo) (1.08 * r_hi) := ⟨by linarith only [hrI.1, hr_lo_pos], by linarith only [hrI.2, hr_hi_pos]⟩
  have hpt_near : ∀ i : Fin 3, dist (X (pt i r)) (coordinateToEuclidean (cRay r)) < (0.95 * r) / 17 := fun i => by
    have hsp := hpt_spec i r hr_span
    have hd := cm1_propIII11_dist_ray_le (θ_c := θ_c) hUloc_slab (hΓ_sub i hsp.1) (ρ := r)
    dsimp only [X, cRay, Function.comp_apply]
    linarith only [hd, hsp.2.2, hh_tiny, hrI.1, hr_lo_ge, hs_pos]
  have hpt_sep : ∀ i j : Fin 3, i ≠ j →
      pt j r ∉ connectedComponentIn (U_loc ∩ X ⁻¹' ball (coordinateToEuclidean (cRay r)) (0.95 * r)) (pt i r) := by
    intro i j hij hmem
    have hsp_i := hpt_spec i r hr_span; have hsp_j := hpt_spec j r hr_span
    have h1 : pt j r ∈ connectedComponentIn H_c (pt i r) := connectedComponentIn_mono _ hball_sub_Hc hmem
    have h2 : connectedComponentIn H_c (p j) = connectedComponentIn H_c (p i) :=
      (connectedComponentIn_eq (show pt j r ∈ connectedComponentIn H_c (p j) from hsp_j.2.1)).trans
        ((connectedComponentIn_eq h1).symm.trans
          (connectedComponentIn_eq (show pt i r ∈ connectedComponentIn H_c (p i) from hsp_i.2.1)).symm)
    exact hp_sep i j hij (h2 ▸ mem_connectedComponentIn (hp_H j))
  obtain ⟨q_b, q_m, q_t, v_lo, v_hi, hqb_or, hqm_or, hqt_or, hbm_ne, hbt_ne, hmt_ne,
      hvlo_sm, hvhi_sm, hvlo_bd, hvhi_bd, hv_miss, hqb_lt, hqm_lo, hqm_hi, hqt_gt⟩ :=
    cm1_propIII11_three_components_middle_sandwich embedded regular minimal hR_loc hUloc_open hploc_mem
      D_loc hDloc hUloc_maps hUloc_fr htransv_loc (c := cRay r) (R := 0.95 * r) (h_slab := h_slab)
      (by positivity) (hh_le.trans (mul_le_mul_of_nonneg_left (by linarith only [hrI.1, hr_lo_pos]) cm1PropIII11SepSlabRatio_pos.le))
      (by rw [dist_zero_right, cm1_propIII11_norm_cRay hr_pos.le]; linarith only [hrI.2, hr_hi_le, hr_hi_pos, hR_loc])
      (fun q hq => by simpa [cRay] using hUloc_slab q hq)
      (hΓ_sub 0 (hpt_spec 0 r hr_span).1) (hΓ_sub 1 (hpt_spec 1 r hr_span).1) (hΓ_sub 2 (hpt_spec 2 r hr_span).1)
      (hpt_near 0) (hpt_near 1) (hpt_near 2)
      (hpt_sep 0 1 (by decide)) (hpt_sep 0 2 (by decide)) (hpt_sep 1 2 (by decide))
  have hidx_of : ∀ q : M, (q = pt 0 r ∨ q = pt 1 r ∨ q = pt 2 r) → ∃ i : Fin 3, q = pt i r := fun q h => by
    rcases h with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  obtain ⟨i_b, rfl⟩ := hidx_of q_b hqb_or
  obtain ⟨i_m, rfl⟩ := hidx_of q_m hqm_or
  obtain ⟨i_t, rfl⟩ := hidx_of q_t hqt_or
  have hi_bm : i_b ≠ i_m := fun h => hbm_ne (congrArg (fun k => pt k r) h)
  have hi_bt : i_b ≠ i_t := fun h => hbt_ne (congrArg (fun k => pt k r) h)
  have hi_mt : i_m ≠ i_t := fun h => hmt_ne (congrArg (fun k => pt k r) h)
  let a_bot : M := pt i_b (0.30 * r); let a_top : M := pt i_t (0.30 * r)
  have hab_sp := hpt_spec i_b (0.30 * r) hkill_span
  have hat_sp := hpt_spec i_t (0.30 * r) hkill_span
  have hab_near : dist (X a_bot) (coordinateToEuclidean (cRay (0.30 * r))) < 0.012 * r := by
    have hd := cm1_propIII11_dist_ray_le (θ_c := θ_c) hUloc_slab (hΓ_sub i_b hab_sp.1) (ρ := 0.30 * r)
    dsimp only [X, cRay, a_bot, Function.comp_apply]
    linarith only [hd, hab_sp.2.2, hh_tiny, hrI.1, hr_lo_ge, hs_pos]
  have hat_near : dist (X a_top) (coordinateToEuclidean (cRay (0.30 * r))) < 0.012 * r := by
    have hd := cm1_propIII11_dist_ray_le (θ_c := θ_c) hUloc_slab (hΓ_sub i_t hat_sp.1) (ρ := 0.30 * r)
    dsimp only [X, cRay, a_top, Function.comp_apply]
    linarith only [hd, hat_sp.2.2, hh_tiny, hrI.1, hr_lo_ge, hs_pos]
  have htight_to_kill : ∀ i : Fin 3,
      pt i (0.30 * r) ∈ connectedComponentIn
        (U_loc ∩ (spatialGraphProjection 0 1 ∘ Y) ⁻¹' ball (spatialGraphProjection 0 1 (cRay r)) (0.85 * (0.95 * r)))
        (pt i r) := fun i => by
    have h1 := hΓ_tight i (pt i r) (hpt_spec i r hr_span).1 (pt i (0.30 * r)) (hpt_spec i (0.30 * r) hkill_span).1
    have hsub_tk : Γ i ∩ X ⁻¹' ball (X (pt i r)) (2 * (s_in / 4) + dist (X (pt i (0.30 * r))) (X (pt i r))) ⊆
        U_loc ∩ (spatialGraphProjection 0 1 ∘ Y) ⁻¹' ball (spatialGraphProjection 0 1 (cRay r)) (0.85 * (0.95 * r)) := by
      intro q hq
      refine ⟨hΓ_sub i hq.1, ?_⟩
      rw [mem_preimage, mem_ball]
      have hd_rk : dist (X (pt i (0.30 * r))) (X (pt i r)) ≤ 0.72 * r := by
        have htri1 := dist_triangle (X (pt i (0.30 * r))) (coordinateToEuclidean (cRay (0.30 * r))) (coordinateToEuclidean (cRay r))
        have htri2 := dist_triangle (X (pt i (0.30 * r))) (coordinateToEuclidean (cRay r)) (X (pt i r))
        rw [dist_comm (coordinateToEuclidean (cRay r)) (X (pt i r))] at htri2
        have hd_cc : dist (coordinateToEuclidean (cRay (0.30 * r))) (coordinateToEuclidean (cRay r)) = 0.70 * r := by
          rw [dist_eq_norm, ← map_sub]
          have hsub : cRay (0.30 * r) - cRay r = (-0.70 : ℝ) • cRay r := by ext j; fin_cases j <;> simp [cRay] <;> ring
          rw [hsub, map_smul, norm_smul, Real.norm_of_nonpos (by norm_num), cm1_propIII11_norm_cRay hr_pos.le]; ring
        have hdk : dist (X (pt i (0.30 * r))) (coordinateToEuclidean (cRay (0.30 * r))) < 0.008 * r := by
          have hd := cm1_propIII11_dist_ray_le (θ_c := θ_c) hUloc_slab (hΓ_sub i (hpt_spec i (0.30 * r) hkill_span).1) (ρ := 0.30 * r)
          dsimp only [X, cRay, Function.comp_apply]
          linarith only [hd, (hpt_spec i (0.30 * r) hkill_span).2.2, hh_tiny, hrI.1, hr_lo_ge, hs_pos]
        have hdr : dist (X (pt i r)) (coordinateToEuclidean (cRay r)) < 0.008 * r := by
          have hd := cm1_propIII11_dist_ray_le (θ_c := θ_c) hUloc_slab (hΓ_sub i (hpt_spec i r hr_span).1) (ρ := r)
          dsimp only [X, cRay, Function.comp_apply]
          linarith only [hd, (hpt_spec i r hr_span).2.2, hh_tiny, hrI.1, hr_lo_ge, hs_pos]
        linarith only [htri1, htri2, hd_cc, hdk, hdr, hr_pos]
      have hq_dist : dist (X q) (X (pt i r)) < 2 * (s_in / 4) + dist (X (pt i (0.30 * r))) (X (pt i r)) := mem_ball.mp hq.2
      have htri := dist_triangle (spatialGraphProjection 0 1 (Y q))
        (spatialGraphProjection 0 1 (Y (pt i r))) (spatialGraphProjection 0 1 (cRay r))
      have hqp := (cm1_propIII11_proj_dist_le (Y q) (Y (pt i r))).trans_lt hq_dist
      have hpr := (hpt_spec i r hr_span).2.2
      rw [← hπcRay r, ← dist_eq_norm] at hpr
      change dist (spatialGraphProjection 0 1 (Y q)) (spatialGraphProjection 0 1 (cRay r)) < 0.85 * (0.95 * r)
      linarith only [htri, hqp, hpr, hd_rk, hrI.1, hr_lo_ge, hs_pos]
    exact connectedComponentIn_mono (pt i r) hsub_tk h1
  let S_bar_r : Set M := U_loc ∩ (spatialGraphProjection 0 1 ∘ Y) ⁻¹' ball (spatialGraphProjection 0 1 (cRay r)) (0.85 * (0.95 * r))
  have hab_lo : Y a_bot 2 < v_lo (spatialGraphProjection 0 1 (Y a_bot)) := by
    have hmem_b : pt i_b r ∈ connectedComponentIn S_bar_r (pt i_b r) :=
      mem_connectedComponentIn ⟨hΓ_sub i_b (hpt_spec i_b r hr_span).1,
        mem_ball.mpr (by change dist (spatialGraphProjection 0 1 (Y (pt i_b r))) _ < _; rw [dist_eq_norm, hπcRay r]; linarith only [(hpt_spec i_b r hr_span).2.2, hrI.1, hr_lo_ge, hs_pos])⟩
    have h := cm1_propIII11_barrier_ivt contY hvlo_sm.continuousOn (fun q hq hqB => (hv_miss q hq hqB).1)
      (S := connectedComponentIn S_bar_r (pt i_b r)) isPreconnected_connectedComponentIn hmem_b
      (htight_to_kill i_b) (fun q hq => connectedComponentIn_subset S_bar_r (pt i_b r) hq) (Or.inl rfl) (by linarith only [hqb_lt])
    dsimp only [a_bot]; linarith only [h]
  have hat_hi : v_hi (spatialGraphProjection 0 1 (Y a_top)) < Y a_top 2 := by
    have hmem_t : pt i_t r ∈ connectedComponentIn S_bar_r (pt i_t r) :=
      mem_connectedComponentIn ⟨hΓ_sub i_t (hpt_spec i_t r hr_span).1,
        mem_ball.mpr (by change dist (spatialGraphProjection 0 1 (Y (pt i_t r))) _ < _; rw [dist_eq_norm, hπcRay r]; linarith only [(hpt_spec i_t r hr_span).2.2, hrI.1, hr_lo_ge, hs_pos])⟩
    have h := cm1_propIII11_barrier_ivt contY hvhi_sm.continuousOn (fun q hq hqB => (hv_miss q hq hqB).2)
      (S := connectedComponentIn S_bar_r (pt i_t r)) isPreconnected_connectedComponentIn hmem_t
      (htight_to_kill i_t) (fun q hq => connectedComponentIn_subset S_bar_r (pt i_t r) hq) (Or.inr rfl) (by linarith only [hqt_gt])
    dsimp only [a_top]; linarith only [h]
  obtain ⟨p_core, _, hcore_conn⟩ := hΓ_core
  let S_kill_band : Set M := U_loc ∩ (spatialGraphProjection 0 1 ∘ Y) ⁻¹'
    ball (spatialGraphProjection 0 1 (cRay (0.30 * r))) (0.85 * (0.42 * r))
  have hcore_to_kill : ∀ i : Fin 3, pt i (0.30 * r) ∈ connectedComponentIn S_kill_band p_core := by
    intro i
    obtain ⟨b, hbΓ, hb_core⟩ := hcore_conn i
    have hball_sub_kb : U_loc ∩ X ⁻¹' ball (0 : 𝔼) (2.5 * s_in) ⊆ S_kill_band := fun q hq => by
      refine ⟨hq.1, mem_ball.mpr ?_⟩
      have htri := dist_triangle (spatialGraphProjection 0 1 (Y q)) 0 (spatialGraphProjection 0 1 (cRay (0.30 * r)))
      have h1 : dist (spatialGraphProjection 0 1 (Y q)) 0 < 2.5 * s_in := by
        have := cm1_propIII11_proj_dist_le (Y q) 0
        rw [map_zero, map_zero] at this; exact this.trans_lt (mem_ball.mp hq.2)
      have h2 : dist (0 : ℂ) (spatialGraphProjection 0 1 (cRay (0.30 * r))) = 0.30 * r := by
        rw [dist_zero_left, hπcRay (0.30 * r), norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          Complex.norm_exp_ofReal_mul_I, mul_one]
      change dist (spatialGraphProjection 0 1 (Y q)) (spatialGraphProjection 0 1 (cRay (0.30 * r))) < 0.85 * (0.42 * r)
      linarith only [htri, h1, h2, hrI.1, hr_lo_ge, hs_pos]
    have hb_in_kb : b ∈ connectedComponentIn S_kill_band p_core := connectedComponentIn_mono _ hball_sub_kb hb_core
    have hkb_near : dist (X (pt i (0.30 * r))) (X b) ≤ 0.321 * r := by
      have htri1 := dist_triangle (X (pt i (0.30 * r))) (coordinateToEuclidean (cRay (0.30 * r))) (0 : 𝔼)
      have htri2 := dist_triangle (X (pt i (0.30 * r))) (0 : 𝔼) (X b)
      rw [dist_comm (0 : 𝔼) (X b)] at htri2
      have h1 : dist (X (pt i (0.30 * r))) (coordinateToEuclidean (cRay (0.30 * r))) < 0.008 * r := by
        have hd := cm1_propIII11_dist_ray_le (θ_c := θ_c) hUloc_slab (hΓ_sub i (hpt_spec i (0.30 * r) hkill_span).1) (ρ := 0.30 * r)
        dsimp only [X, cRay, Function.comp_apply]
        linarith only [hd, (hpt_spec i (0.30 * r) hkill_span).2.2, hh_tiny, hrI.1, hr_lo_ge, hs_pos]
      have h2 : dist (coordinateToEuclidean (cRay (0.30 * r))) (0 : 𝔼) = 0.30 * r := by
        rw [dist_zero_right]; exact cm1_propIII11_norm_cRay (by positivity)
      have h3 : dist (X b) (0 : 𝔼) < 2.5 * s_in := mem_ball.mp (connectedComponentIn_subset _ _ hb_core).2
      linarith only [htri1, htri2, h1, h2, h3, hrI.1, hr_lo_ge, hs_pos]
    have htight_b := hΓ_tight i (pt i (0.30 * r)) (hpt_spec i (0.30 * r) hkill_span).1 b hbΓ
    have hsub_kb : Γ i ∩ X ⁻¹' ball (X (pt i (0.30 * r))) (2 * (s_in / 4) + dist (X b) (X (pt i (0.30 * r)))) ⊆ S_kill_band := by
      intro q hq
      refine ⟨hΓ_sub i hq.1, mem_ball.mpr ?_⟩
      have htri := dist_triangle (spatialGraphProjection 0 1 (Y q))
        (spatialGraphProjection 0 1 (Y (pt i (0.30 * r)))) (spatialGraphProjection 0 1 (cRay (0.30 * r)))
      have h1 := (cm1_propIII11_proj_dist_le (Y q) (Y (pt i (0.30 * r)))).trans_lt (mem_ball.mp hq.2)
      have h2 : dist (spatialGraphProjection 0 1 (Y (pt i (0.30 * r)))) (spatialGraphProjection 0 1 (cRay (0.30 * r))) ≤ 1.5 * s_in := by
        rw [dist_eq_norm, hπcRay (0.30 * r)]; exact (hpt_spec i (0.30 * r) hkill_span).2.2
      rw [dist_comm (X b) (X (pt i (0.30 * r)))] at h1
      change dist (spatialGraphProjection 0 1 (Y q)) (spatialGraphProjection 0 1 (cRay (0.30 * r))) < 0.85 * (0.42 * r)
      linarith only [htri, h1, h2, hkb_near, hrI.1, hr_lo_ge, hs_pos]
    have hb_to_pt : b ∈ connectedComponentIn S_kill_band (pt i (0.30 * r)) :=
      connectedComponentIn_mono (pt i (0.30 * r)) hsub_kb htight_b
    have hEq := (connectedComponentIn_eq hb_to_pt).trans (connectedComponentIn_eq hb_in_kb).symm
    rw [← hEq]
    exact mem_connectedComponentIn ⟨hΓ_sub i (hpt_spec i (0.30 * r) hkill_span).1,
      mem_ball.mpr (by change dist (spatialGraphProjection 0 1 (Y (pt i (0.30 * r)))) _ < _; rw [dist_eq_norm, hπcRay (0.30 * r)]; linarith only [(hpt_spec i (0.30 * r) hkill_span).2.2, hrI.1, hr_lo_ge, hs_pos])⟩
  have hjoin_bt : a_top ∈ connectedComponentIn S_kill_band a_bot := by
    rw [← connectedComponentIn_eq (hcore_to_kill i_b)]; exact hcore_to_kill i_t
  let w_m : ℂ := cm1PropIII11SectorLog θ_c (spatialGraphProjection 0 1 (Y (pt i_m r)))
  have hwm_sp := cm1_propIII11_sector_log_spec (θ_c := θ_c) (ρ := r) (δ := 1.5 * s_in)
    hr_pos (by positivity) (by linarith only [hrI.1, hr_lo_ge, hs_pos]) (hpt_spec i_m r hr_span).2.2
  have hwm_in : w_m ∈ cm1PropIII11LocalSector r θ_c :=
    ⟨by rw [hwm_sp.2.2.2.2.1]; exact Real.log_lt_log (by positivity) (by linarith only [hwm_sp.1, hr_pos]),
     by rw [hwm_sp.2.2.2.2.1]; exact Real.log_lt_log (by linarith only [hwm_sp.1, hr_pos]) (by linarith only [hwm_sp.2.1, hr_pos]),
     by rw [hwm_sp.2.2.2.2.2]; linarith only [(abs_lt.mp hwm_sp.2.2.2.1).1, Real.pi_pos],
     by rw [hwm_sp.2.2.2.2.2]; linarith only [(abs_lt.mp hwm_sp.2.2.2.1).2, Real.pi_pos]⟩
  obtain ⟨Ψ_r, u_r, hΨr_cont, hΨr_seed, hΨr_prop⟩ := cm1_propIII11_local_annular_lift embedded regular minimal
    hR_loc hUloc_open hploc_mem D_loc hDloc hUloc_maps hUloc_fr htransv_loc hr_pos
    (by linarith only [hrI.2, hr_hi_le, hR_loc])
    (hh_le.trans (mul_le_mul_of_nonneg_left (by linarith only [hrI.1, hr_lo_pos]) cm1PropIII11SepSlabRatio_pos.le))
    hUloc_slab hvlo_sm hvhi_sm (fun w hw => (hvlo_bd w hw).2) (fun w hw => (hvhi_bd w hw).2) hv_miss
    (hΓ_sub i_b hab_sp.1) (hΓ_sub i_t hat_sp.1) hab_near hat_near hab_lo hat_hi hjoin_bt
    (hΓ_sub i_m (hpt_spec i_m r hr_span).1) hwm_in hwm_sp.2.2.1.symm
    (by rw [hwm_sp.2.2.1]; exact hqm_lo) (by rw [hwm_sp.2.2.1]; exact hqm_hi)
  exact ⟨i_b, i_m, i_t, v_lo, v_hi, Ψ_r, u_r, hi_bm, hi_bt, hi_mt, hvlo_sm, hvhi_sm,
    fun w hw => (hvlo_bd w hw).2, fun w hw => (hvhi_bd w hw).2, hv_miss, hqb_lt, hqm_lo, hqm_hi, hqt_gt,
    hΨr_cont, hΨr_seed, hΨr_prop⟩

/-! ### 3. Canonical vertical-ordering invariance & local-sector overlap gluing -/

theorem cm1_propIII11_sector_step_glue
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (embedded : IsClosedEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {R_loc : ℝ} (_hR_loc : 0 < R_loc)
    {U_loc : Set M} (hUloc_open : IsOpen U_loc) (hclU_comp : IsCompact (closure U_loc))
    (hUloc_fr : ∀ q ∈ frontier U_loc, coordinateToEuclidean (Y q) ∈ sphere (0 : 𝔼) R_loc)
    {s_in r_lo r_hi h_slab θ_c r r' : ℝ} (hs_pos : 0 < s_in)
    (hr_lo_ge : 200 * s_in ≤ r_lo) (hr_lt : r_lo < r_hi) (hr_hi_le : r_hi ≤ 0.18 * R_loc)
    (hh_le : h_slab ≤ cm1PropIII11SepSlabRatio * (0.42 * r_lo))
    (hUloc_slab : ∀ q ∈ closure U_loc, |Y q 2| ≤ h_slab)
    (Γ : Fin 3 → Set M) (pt : Fin 3 → ℝ → M)
    (hΓ_sub : ∀ i : Fin 3, Γ i ⊆ U_loc)
    (hΓ_tight : ∀ i : Fin 3, catenoid_monotone_tight (coordinateToEuclidean ∘ Y) (Γ i) (s_in / 4))
    (hpt_spec : ∀ i : Fin 3, ∀ ρ ∈ Icc (0.25 * r_lo) (1.08 * r_hi),
      pt i ρ ∈ Γ i ∧ ‖spatialGraphProjection 0 1 (Y (pt i ρ)) - (ρ : ℂ) * Complex.exp ((θ_c : ℂ) * I)‖ ≤ 1.5 * s_in)
    (hrI : r ∈ Icc r_lo (1.05 * r_hi)) (hr'I : r' ∈ Icc r_lo (1.05 * r_hi))
    (hrr' : r ≤ r') (hr'_le : r' ≤ 1.04 * r)
    {i_b i_m i_t j_b j_m j_t : Fin 3} {v_lo v_hi v'_lo v'_hi : ℂ → ℝ} {Ψ_r Ψ_r' : ℂ → M} {u_r u_r' : ℂ → ℝ}
    (hi_bm : i_b ≠ i_m) (hi_bt : i_b ≠ i_t) (hi_mt : i_m ≠ i_t)
    (hj_bm : j_b ≠ j_m) (hj_bt : j_b ≠ j_t) (hj_mt : j_m ≠ j_t)
    (hvlo_sm : ContDiffOn ℝ ∞ v_lo (ball (spatialGraphProjection 0 1 ![r * Real.cos θ_c, r * Real.sin θ_c, 0]) (0.85 * (0.95 * r))))
    (hvhi_sm : ContDiffOn ℝ ∞ v_hi (ball (spatialGraphProjection 0 1 ![r * Real.cos θ_c, r * Real.sin θ_c, 0]) (0.85 * (0.95 * r))))
    (hvlo_gr : ∀ w ∈ ball (spatialGraphProjection 0 1 ![r * Real.cos θ_c, r * Real.sin θ_c, 0]) (0.85 * (0.95 * r)), ∀ u : ℂ, |fderiv ℝ v_lo w u| ≤ (1 / 1000 : ℝ) * ‖u‖)
    (hvhi_gr : ∀ w ∈ ball (spatialGraphProjection 0 1 ![r * Real.cos θ_c, r * Real.sin θ_c, 0]) (0.85 * (0.95 * r)), ∀ u : ℂ, |fderiv ℝ v_hi w u| ≤ (1 / 1000 : ℝ) * ‖u‖)
    (hv_miss : ∀ q ∈ U_loc, spatialGraphProjection 0 1 (Y q) ∈ ball (spatialGraphProjection 0 1 ![r * Real.cos θ_c, r * Real.sin θ_c, 0]) (0.85 * (0.95 * r)) →
      Y q 2 ≠ v_lo (spatialGraphProjection 0 1 (Y q)) ∧ Y q 2 ≠ v_hi (spatialGraphProjection 0 1 (Y q)))
    (hv'lo_sm : ContDiffOn ℝ ∞ v'_lo (ball (spatialGraphProjection 0 1 ![r' * Real.cos θ_c, r' * Real.sin θ_c, 0]) (0.85 * (0.95 * r'))))
    (hv'hi_sm : ContDiffOn ℝ ∞ v'_hi (ball (spatialGraphProjection 0 1 ![r' * Real.cos θ_c, r' * Real.sin θ_c, 0]) (0.85 * (0.95 * r'))))
    (hv'lo_gr : ∀ w ∈ ball (spatialGraphProjection 0 1 ![r' * Real.cos θ_c, r' * Real.sin θ_c, 0]) (0.85 * (0.95 * r')), ∀ u : ℂ, |fderiv ℝ v'_lo w u| ≤ (1 / 1000 : ℝ) * ‖u‖)
    (hv'hi_gr : ∀ w ∈ ball (spatialGraphProjection 0 1 ![r' * Real.cos θ_c, r' * Real.sin θ_c, 0]) (0.85 * (0.95 * r')), ∀ u : ℂ, |fderiv ℝ v'_hi w u| ≤ (1 / 1000 : ℝ) * ‖u‖)
    (hv'_miss : ∀ q ∈ U_loc, spatialGraphProjection 0 1 (Y q) ∈ ball (spatialGraphProjection 0 1 ![r' * Real.cos θ_c, r' * Real.sin θ_c, 0]) (0.85 * (0.95 * r')) →
      Y q 2 ≠ v'_lo (spatialGraphProjection 0 1 (Y q)) ∧ Y q 2 ≠ v'_hi (spatialGraphProjection 0 1 (Y q)))
    (hib_lt : Y (pt i_b r) 2 < v_lo (spatialGraphProjection 0 1 (Y (pt i_b r))))
    (him_lo : v_lo (spatialGraphProjection 0 1 (Y (pt i_m r))) < Y (pt i_m r) 2)
    (him_hi : Y (pt i_m r) 2 < v_hi (spatialGraphProjection 0 1 (Y (pt i_m r))))
    (hit_gt : v_hi (spatialGraphProjection 0 1 (Y (pt i_t r))) < Y (pt i_t r) 2)
    (hjb_lt : Y (pt j_b r') 2 < v'_lo (spatialGraphProjection 0 1 (Y (pt j_b r'))))
    (hjm_lo : v'_lo (spatialGraphProjection 0 1 (Y (pt j_m r'))) < Y (pt j_m r') 2)
    (hjm_hi : Y (pt j_m r') 2 < v'_hi (spatialGraphProjection 0 1 (Y (pt j_m r'))))
    (hjt_gt : v'_hi (spatialGraphProjection 0 1 (Y (pt j_t r'))) < Y (pt j_t r') 2)
    (hΨr_c : ContinuousOn Ψ_r (cm1PropIII11LocalSector r θ_c))
    (hΨr_s : Ψ_r (cm1PropIII11SectorLog θ_c (spatialGraphProjection 0 1 (Y (pt i_m r)))) = pt i_m r)
    (hΨr_p : ∀ w ∈ cm1PropIII11LocalSector r θ_c, Ψ_r w ∈ U_loc ∧ Y (Ψ_r w) = logarithmicGraph u_r w ∧
      Injective (fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y) ∘ (chartAt ℂ (Ψ_r w)).symm) ((chartAt ℂ (Ψ_r w)) (Ψ_r w))))
    (hΨr'_c : ContinuousOn Ψ_r' (cm1PropIII11LocalSector r' θ_c))
    (hΨr'_s : Ψ_r' (cm1PropIII11SectorLog θ_c (spatialGraphProjection 0 1 (Y (pt j_m r')))) = pt j_m r')
    (hΨr'_p : ∀ w ∈ cm1PropIII11LocalSector r' θ_c, Ψ_r' w ∈ U_loc ∧ Y (Ψ_r' w) = logarithmicGraph u_r' w) :
    i_b = j_b ∧ i_m = j_m ∧ i_t = j_t ∧
    EqOn Ψ_r Ψ_r' (cm1PropIII11LocalSector r θ_c ∩ cm1PropIII11LocalSector r' θ_c) := by
  have hr_lo_pos : 0 < r_lo := by linarith only [hs_pos, hr_lo_ge]
  have hr_hi_pos : 0 < r_hi := hr_lo_pos.trans hr_lt
  have hr_pos : 0 < r := lt_of_lt_of_le hr_lo_pos hrI.1
  have hr'_pos : 0 < r' := lt_of_lt_of_le hr_pos hrr'
  have contY : Continuous Y := embedded.continuous
  let X : M → 𝔼 := coordinateToEuclidean ∘ Y
  let cRay : ℝ → Fin 3 → ℝ := fun ρ => ![ρ * Real.cos θ_c, ρ * Real.sin θ_c, 0]
  have hπcRay : ∀ ρ : ℝ, spatialGraphProjection 0 1 (cRay ρ) = (ρ : ℂ) * Complex.exp ((θ_c : ℂ) * I) := fun ρ => by
    apply Complex.ext
    · change ρ * Real.cos θ_c = _; simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    · change ρ * Real.sin θ_c = _; simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hCge1 : (1 : ℝ) ≤ universalStableCurvatureConstant := universalStableCurvatureConstant_ge_one
  have hh_tiny : h_slab ≤ r_lo / 10 ^ 13 := by
    have hrat : cm1PropIII11SepSlabRatio ≤ 1 / 10 ^ 13 := by
      unfold cm1PropIII11SepSlabRatio
      exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith only [hCge1])
    have h1 : h_slab ≤ (1 / 10 ^ 13) * (0.42 * r_lo) := hh_le.trans (mul_le_mul_of_nonneg_right hrat (by positivity))
    linarith only [h1, hr_lo_pos]
  have hr_sp : r ∈ Icc (0.25 * r_lo) (1.08 * r_hi) := ⟨by linarith only [hrI.1, hr_lo_pos], by linarith only [hrI.2, hr_hi_pos]⟩
  have hr'_sp : r' ∈ Icc (0.25 * r_lo) (1.08 * r_hi) := ⟨by linarith only [hr'I.1, hr_lo_pos], by linarith only [hr'I.2, hr_hi_pos]⟩
  have htight_step : ∀ i : Fin 3,
      pt i r' ∈ connectedComponentIn (Γ i ∩ X ⁻¹' ball (X (pt i r)) (0.06 * r)) (pt i r) := fun i => by
    have hd : dist (X (pt i r')) (X (pt i r)) ≤ 0.056 * r := by
      have htri1 := dist_triangle (X (pt i r')) (coordinateToEuclidean (cRay r')) (coordinateToEuclidean (cRay r))
      have htri2 := dist_triangle (X (pt i r')) (coordinateToEuclidean (cRay r)) (X (pt i r))
      rw [dist_comm (coordinateToEuclidean (cRay r)) (X (pt i r))] at htri2
      have hd_cc : dist (coordinateToEuclidean (cRay r')) (coordinateToEuclidean (cRay r)) = r' - r := by
        rw [dist_eq_norm, ← map_sub]
        have hsub : cRay r' - cRay r = (r' - r) • cRay 1 := by ext j; fin_cases j <;> simp [cRay] <;> ring
        rw [hsub, map_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hrr'), cm1_propIII11_norm_cRay zero_le_one, mul_one]
      have hd1 : dist (X (pt i r')) (coordinateToEuclidean (cRay r')) < 0.008 * r := by
        have := cm1_propIII11_dist_ray_le (θ_c := θ_c) hUloc_slab (hΓ_sub i (hpt_spec i r' hr'_sp).1) (ρ := r')
        dsimp only [X, cRay, Function.comp_apply]
        linarith only [this, (hpt_spec i r' hr'_sp).2, hh_tiny, hrI.1, hr_lo_ge, hs_pos]
      have hd2 : dist (X (pt i r)) (coordinateToEuclidean (cRay r)) < 0.008 * r := by
        have := cm1_propIII11_dist_ray_le (θ_c := θ_c) hUloc_slab (hΓ_sub i (hpt_spec i r hr_sp).1) (ρ := r)
        dsimp only [X, cRay, Function.comp_apply]
        linarith only [this, (hpt_spec i r hr_sp).2, hh_tiny, hrI.1, hr_lo_ge, hs_pos]
      linarith only [htri1, htri2, hd_cc, hd1, hd2, hr'_le]
    exact connectedComponentIn_mono _ (inter_subset_inter_right _ (preimage_mono (ball_subset_ball (by
      linarith only [hd, hrI.1, hr_lo_ge, hs_pos]))))
      (hΓ_tight i (pt i r) (hpt_spec i r hr_sp).1 (pt i r') (hpt_spec i r' hr'_sp).1)
  have hball06_in_r : ∀ i : Fin 3, ∀ q ∈ Γ i ∩ X ⁻¹' ball (X (pt i r)) (0.06 * r),
      q ∈ U_loc ∧ spatialGraphProjection 0 1 (Y q) ∈ ball (spatialGraphProjection 0 1 (cRay r)) (0.85 * (0.95 * r)) := fun i q hq => by
    refine ⟨hΓ_sub i hq.1, mem_ball.mpr ?_⟩
    have htri := dist_triangle (spatialGraphProjection 0 1 (Y q))
      (spatialGraphProjection 0 1 (Y (pt i r))) (spatialGraphProjection 0 1 (cRay r))
    have h1 := (cm1_propIII11_proj_dist_le (Y q) (Y (pt i r))).trans_lt (mem_ball.mp hq.2)
    have h2 : dist (spatialGraphProjection 0 1 (Y (pt i r))) (spatialGraphProjection 0 1 (cRay r)) ≤ 1.5 * s_in := by
      rw [dist_eq_norm, hπcRay r]; exact (hpt_spec i r hr_sp).2
    linarith only [htri, h1, h2, hrI.1, hr_lo_ge, hs_pos]
  have hpt_r'_ord : Y (pt i_b r') 2 < v_lo (spatialGraphProjection 0 1 (Y (pt i_b r'))) ∧
      v_lo (spatialGraphProjection 0 1 (Y (pt i_m r'))) < Y (pt i_m r') 2 ∧
      Y (pt i_m r') 2 < v_hi (spatialGraphProjection 0 1 (Y (pt i_m r'))) ∧
      v_hi (spatialGraphProjection 0 1 (Y (pt i_t r'))) < Y (pt i_t r') 2 := by
    have htr : ∀ (i : Fin 3) (v : ℂ → ℝ) (σ : ℝ),
        ContinuousOn v (ball (spatialGraphProjection 0 1 (cRay r)) (0.85 * (0.95 * r))) →
        (∀ q ∈ U_loc, spatialGraphProjection 0 1 (Y q) ∈ ball (spatialGraphProjection 0 1 (cRay r)) (0.85 * (0.95 * r)) →
          Y q 2 ≠ v (spatialGraphProjection 0 1 (Y q))) →
        (σ = 1 ∨ σ = -1) → σ * Y (pt i r) 2 < σ * v (spatialGraphProjection 0 1 (Y (pt i r))) →
        σ * Y (pt i r') 2 < σ * v (spatialGraphProjection 0 1 (Y (pt i r'))) := fun i v σ hvc hvm hσ hlt => by
      have hmem_i : pt i r ∈ connectedComponentIn (Γ i ∩ X ⁻¹' ball (X (pt i r)) (0.06 * r)) (pt i r) :=
        mem_connectedComponentIn ⟨(hpt_spec i r hr_sp).1, mem_ball_self (by positivity)⟩
      exact cm1_propIII11_barrier_ivt contY hvc hvm
        (S := connectedComponentIn (Γ i ∩ X ⁻¹' ball (X (pt i r)) (0.06 * r)) (pt i r))
        isPreconnected_connectedComponentIn hmem_i
        (htight_step i) (fun q hq => hball06_in_r i q (connectedComponentIn_subset _ _ hq)) hσ hlt
    exact ⟨by simpa using htr i_b v_lo 1 hvlo_sm.continuousOn (fun q hq hqB => (hv_miss q hq hqB).1) (Or.inl rfl) (by linarith only [hib_lt]),
      by have h := htr i_m v_lo (-1) hvlo_sm.continuousOn (fun q hq hqB => (hv_miss q hq hqB).1) (Or.inr rfl) (by linarith only [him_lo]); linarith only [h],
      by simpa using htr i_m v_hi 1 hvhi_sm.continuousOn (fun q hq hqB => (hv_miss q hq hqB).2) (Or.inl rfl) (by linarith only [him_hi]),
      by have h := htr i_t v_hi (-1) hvhi_sm.continuousOn (fun q hq hqB => (hv_miss q hq hqB).2) (Or.inr rfl) (by linarith only [hit_gt]); linarith only [h]⟩
  -- Unified steep-sign no-flip contradiction on `ball (cRay r') (0.10 * r)`!
  let R_c : ℝ := 0.10 * r
  have hRc_pos : 0 < R_c := by dsimp only [R_c]; positivity
  have hsub_r : ball (spatialGraphProjection 0 1 (cRay r')) R_c ⊆
      ball (spatialGraphProjection 0 1 (cRay r)) (0.85 * (0.95 * r)) := fun w hw => by
    rw [mem_ball] at hw ⊢
    have htri := dist_triangle w (spatialGraphProjection 0 1 (cRay r')) (spatialGraphProjection 0 1 (cRay r))
    have hcc : dist (spatialGraphProjection 0 1 (cRay r')) (spatialGraphProjection 0 1 (cRay r)) = r' - r := by
      rw [dist_eq_norm, hπcRay r', hπcRay r, ← sub_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hrr')]
    dsimp only [R_c] at hw; linarith only [htri, hw, hcc, hr'_le, hr_pos]
  have hsub_r' : ball (spatialGraphProjection 0 1 (cRay r')) R_c ⊆
      ball (spatialGraphProjection 0 1 (cRay r')) (0.85 * (0.95 * r')) :=
    ball_subset_ball (by dsimp only [R_c]; linarith only [hrr', hr_pos])
  have hfr_out : ∀ q ∈ frontier U_loc, R_c < dist (X q) (coordinateToEuclidean (cRay r')) := fun q hq => by
    have hqR : dist (X q) (0 : 𝔼) = R_loc := mem_sphere.mp (hUloc_fr q hq)
    have htri := dist_triangle (X q) (coordinateToEuclidean (cRay r')) (0 : 𝔼)
    rw [dist_zero_right] at hqR
    rw [dist_zero_right, dist_zero_right, cm1_propIII11_norm_cRay hr'_pos.le] at htri
    dsimp only [R_c]; linarith only [hqR, htri, hr'I.2, hr_hi_le, hrr', hr_pos]
  have hd_near : ∀ k : Fin 3, dist (X (pt k r')) (coordinateToEuclidean (cRay r')) < R_c / 8 := fun k => by
    have := cm1_propIII11_dist_ray_le (θ_c := θ_c) hUloc_slab (hΓ_sub k (hpt_spec k r' hr'_sp).1) (ρ := r')
    dsimp only [R_c, X, cRay, Function.comp_apply]; linarith only [this, (hpt_spec k r' hr'_sp).2, hh_tiny, hrI.1, hr_lo_ge, hs_pos]
  have hno_flip : ∀ (i j : Fin 3) (v₁ v₂ : ℂ → ℝ) (σ : ℝ), (σ = 1 ∨ σ = -1) →
      ContDiffOn ℝ ∞ v₁ (ball (spatialGraphProjection 0 1 (cRay r')) R_c) →
      (∀ w ∈ ball (spatialGraphProjection 0 1 (cRay r')) R_c, ∀ u : ℂ, |fderiv ℝ v₁ w u| ≤ (1 / 1000 : ℝ) * ‖u‖) →
      (∀ q ∈ U_loc, spatialGraphProjection 0 1 (Y q) ∈ ball (spatialGraphProjection 0 1 (cRay r')) R_c →
        Y q 2 ≠ v₁ (spatialGraphProjection 0 1 (Y q))) →
      ContDiffOn ℝ ∞ v₂ (ball (spatialGraphProjection 0 1 (cRay r')) R_c) →
      (∀ w ∈ ball (spatialGraphProjection 0 1 (cRay r')) R_c, ∀ u : ℂ, |fderiv ℝ v₂ w u| ≤ (1 / 1000 : ℝ) * ‖u‖) →
      (∀ q ∈ U_loc, spatialGraphProjection 0 1 (Y q) ∈ ball (spatialGraphProjection 0 1 (cRay r')) R_c →
        Y q 2 ≠ v₂ (spatialGraphProjection 0 1 (Y q))) →
      σ * Y (pt i r') 2 < σ * v₁ (spatialGraphProjection 0 1 (Y (pt i r'))) →
      σ * v₁ (spatialGraphProjection 0 1 (Y (pt j r'))) < σ * Y (pt j r') 2 →
      σ * Y (pt j r') 2 < σ * v₂ (spatialGraphProjection 0 1 (Y (pt j r'))) →
      σ * v₂ (spatialGraphProjection 0 1 (Y (pt i r'))) < σ * Y (pt i r') 2 → False := by
    intro i j v₁ v₂ σ hσ hv1s hv1g hv1m hv2s hv2g hv2m h1 h2 h3 h4
    obtain ⟨b', hb'_S, hb'_lt⟩ := cm1_propIII11_steep_sign_transfer embedded regular minimal
      hUloc_open hclU_comp (h_slab := h_slab) hRc_pos (by dsimp only [R_c]; linarith only [hh_tiny, hrI.1, hr_pos]) hfr_out
      (fun q hq => by simpa [cRay] using hUloc_slab q hq)
      hv1s.continuousOn (fun w₁ hw₁ w₂ hw₂ => cm1_propIII11_barrier_lip hv1s hv1g hw₁ hw₂) hv1m
      (fun w₁ hw₁ w₂ hw₂ => cm1_propIII11_barrier_lip hv2s hv2g hw₁ hw₂) hσ
      (hΓ_sub i (hpt_spec i r' hr'_sp).1) (hΓ_sub j (hpt_spec j r' hr'_sp).1)
      (hd_near i) (hd_near j) h1 h2 h3
    have hneg_σ : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl | rfl <;> simp
    let S_rc : Set M := U_loc ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (coordinateToEuclidean (cRay r')) R_c
    have hmem_rc : pt i r' ∈ connectedComponentIn S_rc (pt i r') :=
      mem_connectedComponentIn ⟨hΓ_sub i (hpt_spec i r' hr'_sp).1, mem_ball.mpr (by linarith only [hd_near i, hRc_pos])⟩
    have hb'_gt := cm1_propIII11_barrier_ivt contY hv2s.continuousOn hv2m
      (S := connectedComponentIn S_rc (pt i r')) isPreconnected_connectedComponentIn hmem_rc
      hb'_S (fun q hq => ⟨(connectedComponentIn_subset _ _ hq).1, mem_ball.mpr
        ((cm1_propIII11_proj_dist_le (Y q) (cRay r')).trans_lt (mem_ball.mp (connectedComponentIn_subset _ _ hq).2))⟩)
      hneg_σ (by linarith only [h4])
    linarith only [hb'_lt, hb'_gt]
  have hpt_in_Rc : ∀ k : Fin 3, spatialGraphProjection 0 1 (Y (pt k r')) ∈ ball (spatialGraphProjection 0 1 (cRay r')) R_c := fun k =>
    mem_ball.mpr (by rw [dist_eq_norm, hπcRay r']; dsimp only [R_c]; linarith only [(hpt_spec k r' hr'_sp).2, hrI.1, hr_lo_ge, hs_pos])
  have hit_gt_vlo : v_lo (spatialGraphProjection 0 1 (Y (pt i_t r'))) < Y (pt i_t r') 2 := by
    rcases lt_or_gt_of_ne (hv_miss (pt i_t r') (hΓ_sub i_t (hpt_spec i_t r' hr'_sp).1) (hsub_r (hpt_in_Rc i_t))).1 with hlt | hgt
    · exact False.elim (hno_flip i_t i_m v_hi v_lo (-1) (Or.inr rfl)
        (hvhi_sm.mono hsub_r) (fun w hw => hvhi_gr w (hsub_r hw)) (fun q hq hqB => (hv_miss q hq (hsub_r hqB)).2)
        (hvlo_sm.mono hsub_r) (fun w hw => hvlo_gr w (hsub_r hw)) (fun q hq hqB => (hv_miss q hq (hsub_r hqB)).1)
        (by linarith only [hpt_r'_ord.2.2.2]) (by linarith only [hpt_r'_ord.2.2.1])
        (by linarith only [hpt_r'_ord.2.1]) (by linarith only [hlt]))
    · exact hgt
  have hjt_gt_v'lo : v'_lo (spatialGraphProjection 0 1 (Y (pt j_t r'))) < Y (pt j_t r') 2 := by
    rcases lt_or_gt_of_ne (hv'_miss (pt j_t r') (hΓ_sub j_t (hpt_spec j_t r' hr'_sp).1) (hsub_r' (hpt_in_Rc j_t))).1 with hlt | hgt
    · exact False.elim (hno_flip j_t j_m v'_hi v'_lo (-1) (Or.inr rfl)
        (hv'hi_sm.mono hsub_r') (fun w hw => hv'hi_gr w (hsub_r' hw)) (fun q hq hqB => (hv'_miss q hq (hsub_r' hqB)).2)
        (hv'lo_sm.mono hsub_r') (fun w hw => hv'lo_gr w (hsub_r' hw)) (fun q hq hqB => (hv'_miss q hq (hsub_r' hqB)).1)
        (by linarith only [hjt_gt]) (by linarith only [hjm_hi]) (by linarith only [hjm_lo]) (by linarith only [hlt]))
    · exact hgt
  have hfin3 : ∀ k : Fin 3, k = i_b ∨ k = i_m ∨ k = i_t := fun k => by omega
  have hib_eq : i_b = j_b := by
    rcases hfin3 j_b with h | h | h
    · exact h.symm
    · exfalso; subst h
      exact hno_flip i_b j_b v_lo v'_lo 1 (Or.inl rfl)
        (hvlo_sm.mono hsub_r) (fun w hw => hvlo_gr w (hsub_r hw)) (fun q hq hqB => (hv_miss q hq (hsub_r hqB)).1)
        (hv'lo_sm.mono hsub_r') (fun w hw => hv'lo_gr w (hsub_r' hw)) (fun q hq hqB => (hv'_miss q hq (hsub_r' hqB)).1)
        (by linarith only [hpt_r'_ord.1]) (by linarith only [hpt_r'_ord.2.1]) (by linarith only [hjb_lt])
        (by rcases (show i_b = j_m ∨ i_b = j_t by omega) with rfl | rfl <;> linarith only [hjm_lo, hjt_gt_v'lo])
    · exfalso; subst h
      exact hno_flip i_b j_b v_lo v'_lo 1 (Or.inl rfl)
        (hvlo_sm.mono hsub_r) (fun w hw => hvlo_gr w (hsub_r hw)) (fun q hq hqB => (hv_miss q hq (hsub_r hqB)).1)
        (hv'lo_sm.mono hsub_r') (fun w hw => hv'lo_gr w (hsub_r' hw)) (fun q hq hqB => (hv'_miss q hq (hsub_r' hqB)).1)
        (by linarith only [hpt_r'_ord.1]) (by linarith only [hit_gt_vlo]) (by linarith only [hjb_lt])
        (by rcases (show i_b = j_m ∨ i_b = j_t by omega) with rfl | rfl <;> linarith only [hjm_lo, hjt_gt_v'lo])
  have hit_eq : i_t = j_t := by
    rcases hfin3 j_t with h | h | h
    · exfalso; exact hj_bt (hib_eq.symm.trans h.symm)
    · exfalso; subst h
      have h_jm_eq : j_m = i_t := by omega
      exact hno_flip j_t i_t v_hi v'_hi 1 (Or.inl rfl)
        (hvhi_sm.mono hsub_r) (fun w hw => hvhi_gr w (hsub_r hw)) (fun q hq hqB => (hv_miss q hq (hsub_r hqB)).2)
        (hv'hi_sm.mono hsub_r') (fun w hw => hv'hi_gr w (hsub_r' hw)) (fun q hq hqB => (hv'_miss q hq (hsub_r' hqB)).2)
        (by linarith only [hpt_r'_ord.2.2.1]) (by linarith only [hpt_r'_ord.2.2.2])
        (by linarith only [h_jm_eq ▸ hjm_hi]) (by linarith only [hjt_gt])
    · exact h.symm
  have him_eq : i_m = j_m := by omega
  subst hib_eq; subst hit_eq; subst him_eq
  let C_step : Set M := connectedComponentIn (Γ i_m ∩ X ⁻¹' ball (X (pt i_m r)) (0.06 * r)) (pt i_m r)
  have hC_near : ∀ q ∈ C_step, ‖spatialGraphProjection 0 1 (Y q) - (r : ℂ) * Complex.exp ((θ_c : ℂ) * I)‖ ≤ 0.08 * r := fun q hq => by
    rw [← hπcRay r, ← dist_eq_norm]
    have htri := dist_triangle (spatialGraphProjection 0 1 (Y q))
      (spatialGraphProjection 0 1 (Y (pt i_m r))) (spatialGraphProjection 0 1 (cRay r))
    have h1 := (cm1_propIII11_proj_dist_le (Y q) (Y (pt i_m r))).trans_lt (mem_ball.mp (connectedComponentIn_subset _ _ hq).2)
    have h2 : dist (spatialGraphProjection 0 1 (Y (pt i_m r))) (spatialGraphProjection 0 1 (cRay r)) ≤ 1.5 * s_in := by
      rw [dist_eq_norm, hπcRay r]; exact (hpt_spec i_m r hr_sp).2
    linarith only [htri, h1, h2, hrI.1, hr_lo_ge, hs_pos]
  have hmem_step : pt i_m r ∈ C_step :=
    mem_connectedComponentIn ⟨(hpt_spec i_m r hr_sp).1, mem_ball_self (by positivity)⟩
  have hΨr_at_r' : Ψ_r (cm1PropIII11SectorLog θ_c (spatialGraphProjection 0 1 (Y (pt i_m r')))) = pt i_m r' :=
    cm1_propIII11_clopen_lift_agree contY regular hr_pos hΨr_c (fun w hw => ⟨(hΨr_p w hw).2.1, (hΨr_p w hw).2.2⟩)
      (C := C_step) isPreconnected_connectedComponentIn hmem_step
      (htight_step i_m) hC_near hΨr_s
  let w_m' : ℂ := cm1PropIII11SectorLog θ_c (spatialGraphProjection 0 1 (Y (pt i_m r')))
  have hwm'_sp_r := cm1_propIII11_sector_log_spec hr_pos (by positivity) le_rfl (hC_near (pt i_m r') (htight_step i_m))
  have hwm'_in_r : w_m' ∈ cm1PropIII11LocalSector r θ_c :=
    ⟨by rw [hwm'_sp_r.2.2.2.2.1]; exact Real.log_lt_log (by positivity) (by linarith only [hwm'_sp_r.1, hr_pos]),
     by rw [hwm'_sp_r.2.2.2.2.1]; exact Real.log_lt_log (by linarith only [hwm'_sp_r.1, hr_pos]) (by linarith only [hwm'_sp_r.2.1, hr_pos]),
     by rw [hwm'_sp_r.2.2.2.2.2]; linarith only [(abs_lt.mp hwm'_sp_r.2.2.2.1).1, Real.pi_pos],
     by rw [hwm'_sp_r.2.2.2.2.2]; linarith only [(abs_lt.mp hwm'_sp_r.2.2.2.1).2, Real.pi_pos]⟩
  have hwm'_sp := cm1_propIII11_sector_log_spec (θ_c := θ_c) (ρ := r') (δ := 1.5 * s_in)
    hr'_pos (by positivity) (by linarith only [hr'I.1, hr_lo_ge, hs_pos]) (hpt_spec i_m r' hr'_sp).2
  have hwm'_in_r' : w_m' ∈ cm1PropIII11LocalSector r' θ_c :=
    ⟨by rw [hwm'_sp.2.2.2.2.1]; exact Real.log_lt_log (by positivity) (by linarith only [hwm'_sp.1, hr'_pos]),
     by rw [hwm'_sp.2.2.2.2.1]; exact Real.log_lt_log (by linarith only [hwm'_sp.1, hr'_pos]) (by linarith only [hwm'_sp.2.1, hr'_pos]),
     by rw [hwm'_sp.2.2.2.2.2]; linarith only [(abs_lt.mp hwm'_sp.2.2.2.1).1, Real.pi_pos],
     by rw [hwm'_sp.2.2.2.2.2]; linarith only [(abs_lt.mp hwm'_sp.2.2.2.1).2, Real.pi_pos]⟩
  refine ⟨rfl, rfl, rfl, @lift_eqOn_of_isPreconnected _ _ _ _ _ (spatialGraphProjection 0 1 ∘ Y) _
    ((cm1_propIII11_localSector_convex r θ_c).inter (cm1_propIII11_localSector_convex r' θ_c)).isPreconnected
    Ψ_r Ψ_r' (hΨr_c.mono inter_subset_left) (hΨr'_c.mono inter_subset_right)
    (fun w hw => by
      have h1 := (hΨr_p w hw.1).2.1; have h2 := (hΨr'_p w hw.2).2
      change spatialGraphProjection 0 1 (Y (Ψ_r w)) = spatialGraphProjection 0 1 (Y (Ψ_r' w))
      rw [h1, h2]; apply Complex.ext <;> simp [spatialGraphProjection, Complex.equivRealProdCLM_symm_apply, logarithmicGraph])
    (fun w hw => cm1_propIII11_local_proj_injOn regular (hΨr_p w hw.1).2.2)
    w_m' ⟨hwm'_in_r, hwm'_in_r'⟩ (hΨr_at_r'.trans hΨr'_s.symm)⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_propIII11_sector_local_data
#print axioms TwoAxisHelicoid.cm1_propIII11_sector_step_glue
