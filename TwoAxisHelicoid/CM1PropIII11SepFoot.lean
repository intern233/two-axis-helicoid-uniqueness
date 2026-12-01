import TwoAxisHelicoid.CompactCatenoidMaximum
import TwoAxisHelicoid.CompactMinimalSlabReach
import TwoAxisHelicoid.RegularMinimalIsothermal
import TwoAxisHelicoid.AnalyticSurfaceContinuation
import TwoAxisHelicoid.MinimalSurfaceGenericRadii
import TwoAxisHelicoid.TubeFalseBranchTwinCount
import TwoAxisHelicoid.TubePushOffDistance

/-!
# CM I Proposition III.1.1 — Stage 2A: Catenoid Steep Point, Minimal-Cone Lemma, and 2D Sard Steep Transverse Foot

Non-circular F6-only geometry building blocks for separating two disjoint thin-slab minimal disk
components `Sa, Sb ⊆ U ∩ ball c R` (no imports of `CM1PropI016NBA*` or `ThinSlabPropII13CM1Bridge`):

* `cm1_propIII11_catenoid_steep_point`: given a thin-slab minimal patch `Sb` in `ball c R`
  meeting `ball c (R / 8)` and any point `x_a ∈ ball c (R / 8) \ Y '' Sb` in the slab, there is
  `b' ∈ Sb` outside the `CatenoidThinCone` around `x_a`, i.e., `‖π(Y b' - x_a)‖ ≤ 10 |Y b' 2 - x_a 2|`
  with `Y b' 2 ≠ x_a 2`.
* `cm1_propIII11_minimal_cone_not_steep_slab`: in isothermal coordinates, a regular minimal surface
  whose tangent planes all pass through a fixed vertex `p_b` is locally flat (hence globally flat on
  connected `Sa` by real-analytic unique continuation), which contradicts `compact_minimal_slab_reaches_inner_ball`
  when `Y a₀ - p_b` is steep inside a thin horizontal slab.
* `cm1_propIII11_steep_transverse_foot`: radial projection `Ψ_rad` from `Y b' ∈ Sb` + 2D Sard
  (`addHaar_image_eq_zero_of_det_fderivWithin_eq_zero`) produces a steep ray segment
  `[Y m_a, Y m_b] ⊆ [Y m_a, Y b']` (`m_a ∈ Sa`, `m_b ∈ K_all \ Sa`) whose open segment misses
  all of `Y '' K_all`, meets `Y '' closure Sa` only at `m_a`, has slope `> 1 / 11`, and leaves
  `Sa` transversely (`⟪n_a, coordinateToEuclidean (Y m_b - Y m_a)⟫ ≠ 0`).
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Matrix Set Filter Function Topology Metric MeasureTheory InnerProductSpace Laplacian
open scoped Topology ContDiff Manifold RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Elementary `Fin 3` dot-product, distance, and Lagrange cross-basis identities -/

private lemma cm1_propIII11_dist_sq_eq_dot (a b : Fin 3 → ℝ) :
    dist (coordinateToEuclidean a) (coordinateToEuclidean b) ^ 2 = (a - b) ⬝ᵥ (a - b) := by
  rw [dist_eq_norm, ← map_sub, EuclideanSpace.norm_sq_eq, dotProduct, Fin.sum_univ_three, Fin.sum_univ_three]
  change ‖a 0 - b 0‖ ^ 2 + ‖a 1 - b 1‖ ^ 2 + ‖a 2 - b 2‖ ^ 2 =
    (a 0 - b 0) * (a 0 - b 0) + (a 1 - b 1) * (a 1 - b 1) + (a 2 - b 2) * (a 2 - b 2)
  simp only [Real.norm_eq_abs, sq_abs]; ring

private lemma cm1_propIII11_dot_eq_inner (a b : Fin 3 → ℝ) :
    ⟪coordinateToEuclidean a, coordinateToEuclidean b⟫ = a ⬝ᵥ b := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Fin.sum_univ_three]
  change b 0 * a 0 + b 1 * a 1 + b 2 * a 2 = a 0 * b 0 + a 1 * b 1 + a 2 * b 2
  ring

private lemma cm1_propIII11_dot_eq_rad_sq_add_z_sq (v : Fin 3 → ℝ) :
    v ⬝ᵥ v = catenoidSpatialRadius v ^ 2 + (v 2) ^ 2 := by
  rw [catenoidSpatialRadius_squared, dotProduct, Fin.sum_univ_three]
  ring

private lemma cm1_propIII11_cross_basis_expansion (A B W : Fin 3 → ℝ) :
    let C := A ⨯₃ B
    (C ⬝ᵥ C) • W = ((B ⨯₃ C) ⬝ᵥ W) • A + ((C ⨯₃ A) ⬝ᵥ W) • B + (C ⬝ᵥ W) • C := by
  intro C
  ext j
  fin_cases j <;>
    simp [C, cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

private lemma cm1_propIII11_e3_dot (v : Fin 3 → ℝ) : (![0, 0, 1] : Fin 3 → ℝ) ⬝ᵥ v = v 2 := by
  simp [dotProduct, Fin.sum_univ_three]

private lemma cm1_propIII11_e3_unit : (![0, 0, 1] : Fin 3 → ℝ) ⬝ᵥ (![0, 0, 1] : Fin 3 → ℝ) = 1 := by
  simp [dotProduct, Fin.sum_univ_three]

private lemma cm1_propIII11_cauchy_schwarz (u v : Fin 3 → ℝ) :
    (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
  simp only [dotProduct, Fin.sum_univ_three]
  nlinarith [sq_nonneg (u 0 * v 1 - u 1 * v 0), sq_nonneg (u 0 * v 2 - u 2 * v 0),
    sq_nonneg (u 1 * v 2 - u 2 * v 1)]

/-! ### 2. Catenoid steep point lemma -/

/-- **Catenoid steep point**: given a thin-slab minimal patch `Sb` in `ball c R` meeting
`ball c (R / 8)` and any slab point `x_a ∈ ball c (R / 8) \ Y '' Sb`, there exists `b' ∈ Sb`
outside the `CatenoidThinCone` around `x_a`, hence `‖π(Y b' - x_a)‖ ≤ 10 |Y b' 2 - x_a 2|` with
`Y b' 2 ≠ x_a 2`. -/
theorem cm1_propIII11_catenoid_steep_point
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (contY : Continuous Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {c : Fin 3 → ℝ} {R h_slab : ℝ} (hR : 0 < R) (hhR : h_slab ≤ R / 400)
    {Sb : Set M} (hSb_open : IsOpen Sb) (hSb_comp : IsCompact (closure Sb))
    (hSb_fr : ∀ q ∈ frontier Sb, dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean c) = R)
    (hSb_slab : ∀ q ∈ closure Sb, |Y q 2 - c 2| ≤ h_slab)
    (hSb_meet : ∃ b₀ ∈ Sb, dist (coordinateToEuclidean (Y b₀)) (coordinateToEuclidean c) < R / 8)
    {x_a : Fin 3 → ℝ}
    (hxa_near : dist (coordinateToEuclidean x_a) (coordinateToEuclidean c) < R / 8)
    (hxa_slab : |x_a 2 - c 2| ≤ h_slab)
    (hxa_miss : x_a ∉ Y '' Sb) :
    ∃ b' ∈ Sb, ‖spatialGraphProjection 0 1 (Y b' - x_a)‖ ≤ 10 * |Y b' 2 - x_a 2| ∧
      Y b' 2 ≠ x_a 2 := by
  let X : M → 𝔼 := coordinateToEuclidean ∘ Y
  let xc : 𝔼 := coordinateToEuclidean c
  let xaE : 𝔼 := coordinateToEuclidean x_a
  obtain ⟨b₀, hb₀_mem, hb₀_near⟩ := hSb_meet
  have hfr_sub : ∀ q ∈ closure Sb, q ∉ interior (closure Sb) → q ∈ frontier Sb := fun q hcl hni =>
    ⟨hcl, fun hi => hni (interior_mono subset_closure hi)⟩
  have hfr_dist_lo : ∀ q ∈ frontier Sb, 7 * R / 8 < dist (X q) xaE := fun q hq => by
    have hqR : dist (X q) xc = R := hSb_fr q hq
    have hxa : dist xaE xc < R / 8 := hxa_near
    have htri := dist_triangle (X q) xaE xc
    linarith only [hqR, hxa, htri]
  have hfr_dist_hi : ∀ q ∈ frontier Sb, dist (X q) xaE < 9 * R / 8 := fun q hq => by
    have hqR : dist (X q) xc = R := hSb_fr q hq
    have hxa : dist xaE xc < R / 8 := hxa_near
    have htri := dist_triangle (X q) xc xaE
    rw [dist_comm xc xaE] at htri
    linarith only [hqR, hxa, htri]
  have hslab_diff : ∀ q ∈ closure Sb, |Y q 2 - x_a 2| ≤ 2 * h_slab := fun q hq => by
    have h1 := hSb_slab q hq
    have h2 := hxa_slab
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]
  -- Step 1: `compact_minimal_slab_reaches_inner_ball` finds `b₁ ∈ closure Sb` with `dist (X b₁) xaE < 3 R / 16`.
  have hr_pos : 0 < 3 * R / 4 := by linarith only [hR]
  have hreach := compact_minimal_slab_reaches_inner_ball regular minimal hSb_comp contY.continuousOn
    (V := ![0, 0, 1]) (c := x_a) hr_pos cm1_propIII11_e3_unit
    (fun q hq => by
      rw [cm1_propIII11_e3_dot]
      have hd : |Y q 2 - x_a 2| ≤ 2 * h_slab := hslab_diff q hq
      have hsq : (Y q 2 - x_a 2) ^ 2 ≤ (2 * h_slab) ^ 2 := by
        rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (Y q 2 - x_a 2)]) hd
      have hnn : 0 ≤ h_slab := le_trans (abs_nonneg _) hxa_slab
      change (Y q 2 - x_a 2) ^ 2 ≤ (3 * R / 4) ^ 2 / 10000
      nlinarith only [hsq, hhR, hnn, hR])
    (fun q hq hni => by
      rw [← cm1_propIII11_dist_sq_eq_dot]
      have hlo : 7 * R / 8 < dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean x_a) :=
        hfr_dist_lo q (hfr_sub q hq hni)
      nlinarith only [hlo, hR])
    (subset_closure hb₀_mem)
    (by
      rw [← cm1_propIII11_dist_sq_eq_dot]
      have hb0 : dist (X b₀) xc < R / 8 := hb₀_near
      have hxa : dist xaE xc < R / 8 := hxa_near
      have htri : dist (coordinateToEuclidean (Y b₀)) (coordinateToEuclidean x_a) < R / 4 := by
        have h1 := dist_triangle (X b₀) xc xaE
        rw [dist_comm xc xaE] at h1
        change dist (X b₀) xaE < R / 4
        linarith only [hb0, hxa, h1]
      have hnn : 0 ≤ dist (coordinateToEuclidean (Y b₀)) (coordinateToEuclidean x_a) := dist_nonneg
      nlinarith only [htri, hnn, hR])
  obtain ⟨b₁, hb₁_int, hb₁_lt⟩ := hreach
  have hb₁_cl : b₁ ∈ closure Sb := interior_subset hb₁_int
  have hb₁_rad : catenoidSpatialRadius (Y b₁ - x_a) < 3 * R / 16 := by
    rw [cm1_propIII11_dot_eq_rad_sq_add_z_sq] at hb₁_lt
    have hnn : 0 ≤ catenoidSpatialRadius (Y b₁ - x_a) := norm_nonneg _
    nlinarith only [hb₁_lt, hnn, sq_nonneg ((Y b₁ - x_a) 2), hR]
  -- Step 2: Every boundary point lies in `CatenoidThinCone` with `catenoidLeafScale ∈ [R / 4, 2 R]`.
  have hfr_cone : ∀ q ∈ frontier Sb, Y q - x_a ∈ CatenoidThinCone ∧
      catenoidLeafScale (Y q - x_a) ∈ Icc (R / 4) (2 * R) := by
    intro q hq
    have hlo := hfr_dist_lo q hq
    have hhi := hfr_dist_hi q hq
    have hdz : |(Y q - x_a) 2| ≤ R / 200 := by
      have h1 := hslab_diff q hq.1
      change |Y q 2 - x_a 2| ≤ R / 200
      linarith only [h1, hhR]
    have hrad_sq : catenoidSpatialRadius (Y q - x_a) ^ 2 + ((Y q - x_a) 2) ^ 2 = dist (X q) xaE ^ 2 := by
      dsimp only [X, xaE, Function.comp_apply]
      rw [← cm1_propIII11_dot_eq_rad_sq_add_z_sq, ← cm1_propIII11_dist_sq_eq_dot]
    have hdz_sq : ((Y q - x_a) 2) ^ 2 ≤ (R / 200) ^ 2 := by
      rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg ((Y q - x_a) 2), hR]) hdz
    have hrad_nn : 0 ≤ catenoidSpatialRadius (Y q - x_a) := norm_nonneg _
    have hrad_gt : 3 * R / 4 < catenoidSpatialRadius (Y q - x_a) := by
      nlinarith only [hrad_sq, hlo, hdz_sq, hrad_nn, hR]
    have hrad_lt : catenoidSpatialRadius (Y q - x_a) < 9 * R / 8 := by
      have hdn : 0 ≤ dist (X q) xaE := dist_nonneg
      nlinarith only [hrad_sq, hhi, hdn, sq_nonneg ((Y q - x_a) 2), hrad_nn, hR]
    have hcone : Y q - x_a ∈ CatenoidThinCone :=
      ⟨by linarith only [hrad_gt, hR], by linarith only [hdz, hrad_gt, hR]⟩
    have hdata := catenoidScale_data hcone.1 hcone.2
    refine ⟨hcone, ?_, ?_⟩
    · change R / 4 ≤ catenoidScale (catenoidSpatialRadius (Y q - x_a)) ((Y q - x_a) 2)
      linarith only [hdata.1, hrad_gt]
    · change catenoidScale (catenoidSpatialRadius (Y q - x_a)) ((Y q - x_a) 2) ≤ 2 * R
      linarith only [hdata.2.1, hrad_lt, hR]
  -- Step 3: Not all of `closure Sb` can lie in `CatenoidThinCone` (contradicts `compact_minimal_patch_catenoid_boundary_interval`).
  have hex_out : ∃ b' ∈ closure Sb, Y b' - x_a ∉ CatenoidThinCone := by
    by_contra hall; push Not at hall
    have hbd := compact_minimal_patch_catenoid_boundary_interval contY regular minimal hSb_comp hall
      (fun q hq => (hfr_cone q (hfr_sub q (closure_closure (s := Sb) ▸ hq.1) hq.2)).2) b₁ hb₁_cl
    have h1 := (catenoidScale_data (hall b₁ hb₁_cl).1 (hall b₁ hb₁_cl).2).2.1
    change catenoidLeafScale (Y b₁ - x_a) ≤ catenoidSpatialRadius (Y b₁ - x_a) at h1
    linarith only [hbd.1, h1, hb₁_rad, hR]
  obtain ⟨b', hb'_cl, hb'_out⟩ := hex_out
  have hb'_mem : b' ∈ Sb := by
    by_contra hnot
    have hfr : b' ∈ frontier Sb := ⟨hb'_cl, by rwa [hSb_open.interior_eq]⟩
    exact hb'_out (hfr_cone b' hfr).1
  have hsteep : ‖spatialGraphProjection 0 1 (Y b' - x_a)‖ ≤ 10 * |Y b' 2 - x_a 2| := by
    change catenoidSpatialRadius (Y b' - x_a) ≤ 10 * |(Y b' - x_a) 2|
    by_cases hr0 : 0 < catenoidSpatialRadius (Y b' - x_a)
    · have hge : ¬ |(Y b' - x_a) 2| < catenoidSpatialRadius (Y b' - x_a) / 10 :=
        fun hlt => hb'_out ⟨hr0, hlt⟩
      linarith
    · have h0 : catenoidSpatialRadius (Y b' - x_a) = 0 := le_antisymm (not_lt.mp hr0) (norm_nonneg _)
      rw [h0]; positivity
  have hz_ne : Y b' 2 ≠ x_a 2 := by
    intro hEq
    have h0 : ‖spatialGraphProjection 0 1 (Y b' - x_a)‖ ≤ 0 := by
      simpa [hEq] using hsteep
    have hp0 : spatialGraphProjection 0 1 (Y b' - x_a) = 0 := norm_le_zero_iff.mp h0
    have hYeq : Y b' = x_a := by
      ext j; fin_cases j
      · have h0' := congrArg Complex.re hp0
        simp [spatialGraphProjection] at h0'
        change Y b' 0 = x_a 0; linarith only [h0']
      · have h1' := congrArg Complex.im hp0
        simp [spatialGraphProjection] at h1'
        change Y b' 1 = x_a 1; linarith only [h1']
      · exact hEq
    exact hxa_miss ⟨b', hb'_mem, hYeq⟩
  exact ⟨b', hb'_mem, hsteep, hz_ne⟩

/-! ### 3. Minimal-cone lemma: a thin-slab minimal patch cannot have all tangent planes through a steep vertex -/

private lemma cm1_propIII11_dot_fderiv {f g : ℂ → Fin 3 → ℝ} {w : ℂ}
    (hf : DifferentiableAt ℝ f w) (hg : DifferentiableAt ℝ g w) (v : ℂ) :
    fderiv ℝ (fun y => f y ⬝ᵥ g y) w v = fderiv ℝ f w v ⬝ᵥ g w + f w ⬝ᵥ fderiv ℝ g w v := by
  have h1 := (spatialDotBilinear.hasFDerivAt.comp w hf.hasFDerivAt).clm_apply hg.hasFDerivAt
  have hfd : fderiv ℝ (fun y => f y ⬝ᵥ g y) w = _ := h1.fderiv
  have := congrArg (fun L : ℂ →L[ℝ] ℝ => L v) hfd
  rw [this]
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  exact add_comm _ _

/-- **Local conformal minimal-cone lemma**: if a harmonic conformal immersion `Z : ℂ → ℝ³` has
`Z w₀ ≠ p_b` and `(Z w - p_b) ⬝ᵥ unitCrossNormal (∂_1 Z w) (∂_I Z w) = 0` near `w₀`, then the unit
normal is locally constant near `w₀`, so `Z` lies in a fixed plane through `p_b` near `w₀`. -/
private theorem cm1_propIII11_conformal_cone_is_flat_local
    {Z : ℂ → Fin 3 → ℝ} {w₀ : ℂ} {p_b : Fin 3 → ℝ}
    (hH : HarmonicAt Z w₀)
    (hconf : ∀ᶠ w in 𝓝 w₀, ∃ g : ℝ, 0 < g ∧ ∀ v : ℂ, fderiv ℝ Z w v ⬝ᵥ fderiv ℝ Z w v = g * normSq v)
    (hne : Z w₀ ≠ p_b)
    (hcone : ∀ᶠ w in 𝓝 w₀, (Z w - p_b) ⬝ᵥ unitCrossNormal (fderiv ℝ Z w 1) (fderiv ℝ Z w I) = 0) :
    ∃ N₀ : Fin 3 → ℝ, N₀ ⬝ᵥ N₀ = 1 ∧ ∀ᶠ w in 𝓝 w₀, (Z w - p_b) ⬝ᵥ N₀ = 0 := by
  have hZA : AnalyticAt ℝ Z w₀ := analyticAt_pi_iff.mpr fun j =>
    _root_.HarmonicAt.analyticAt (hH.comp_CLM (ContinuousLinearMap.proj j))
  have hZsm : ∀ᶠ w in 𝓝 w₀, ContDiffAt ℝ ∞ Z w :=
    Filter.Eventually.mono ((isOpen_analyticAt ℝ Z).mem_nhds hZA) fun w hw => hw.contDiffAt
  have hZne : ∀ᶠ w in 𝓝 w₀, Z w ≠ p_b :=
    hZA.continuousAt.eventually (isOpen_ne.mem_nhds hne)
  have hlap0 : ∀ᶠ w in 𝓝 w₀, Δ Z w = 0 := hH.2
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp
    (hZsm.and (hconf.and (hZne.and (hcone.and hlap0))))
  let A : ℂ → Fin 3 → ℝ := fun w => fderiv ℝ Z w 1
  let B : ℂ → Fin 3 → ℝ := fun w => fderiv ℝ Z w I
  let N : ℂ → Fin 3 → ℝ := fun w => unitCrossNormal (A w) (B w)
  have hAB_sm : ∀ w ∈ ball w₀ r, ContDiffAt ℝ ∞ A w ∧ ContDiffAt ℝ ∞ B w := fun w hw => by
    have hfd := (hr_sub hw).1.fderiv_right (m := ∞) (by simp)
    exact ⟨hfd.clm_apply contDiffAt_const, hfd.clm_apply contDiffAt_const⟩
  have hconf_w : ∀ w ∈ ball w₀ r, ∃ g > 0, A w ⬝ᵥ A w = g ∧ B w ⬝ᵥ B w = g ∧ A w ⬝ᵥ B w = 0 := by
    intro w hw
    obtain ⟨g, hg, hgv⟩ := (hr_sub hw).2.1
    obtain ⟨h1, h2, _⟩ := conformal_immersion_of_metric_factor _ hg hgv
    have hA : A w ⬝ᵥ A w = g := by simpa [A] using hgv 1
    exact ⟨g, hg, hA, h1.symm.trans hA, h2⟩
  have hN_eq : ∀ w ∈ ball w₀ r, N w = (A w ⬝ᵥ A w)⁻¹ • (A w ⨯₃ B w) := fun w hw => by
    obtain ⟨g, hg, hA, hB, hAB⟩ := hconf_w w hw
    have hcr : (A w ⨯₃ B w) ⬝ᵥ (A w ⨯₃ B w) = g ^ 2 := by
      rw [cross_dot_cross, hA, hB, hAB, zero_mul, sub_zero, pow_two]
    dsimp only [N, unitCrossNormal]
    rw [hcr, Real.sqrt_sq hg.le, hA]
  have hN_diff : ∀ w ∈ ball w₀ r, DifferentiableAt ℝ N w := fun w hw => by
    have hev : N =ᶠ[𝓝 w] fun y => (A y ⬝ᵥ A y)⁻¹ • (A y ⨯₃ B y) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) hN_eq
    have ⟨hAs, hBs⟩ := hAB_sm w hw
    have hAd := hAs.differentiableAt (by simp)
    have hBd := hBs.differentiableAt (by simp)
    obtain ⟨g, hg, hA, -, -⟩ := hconf_w w hw
    have hdot_d : DifferentiableAt ℝ (fun y => A y ⬝ᵥ A y) w :=
      (spatialDotBilinear.differentiableAt.comp w hAd).clm_apply hAd
    have hcross_d : DifferentiableAt ℝ (fun y => A y ⨯₃ B y) w := by
      rw [differentiableAt_pi]
      intro j
      have hc (f : ℂ → Fin 3 → ℝ) (hf : DifferentiableAt ℝ f w) (i : Fin 3) :
          DifferentiableAt ℝ (fun y => f y i) w :=
        (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ).differentiableAt.comp w hf
      fin_cases j <;> simp only [cross_apply, Fin.isValue] <;>
        exact ((hc A hAd _).mul (hc B hBd _)).sub ((hc A hAd _).mul (hc B hBd _))
    exact ((hdot_d.inv (hA.symm ▸ hg.ne')).smul hcross_d).congr_of_eventuallyEq hev
  have hN_fd_zero : ∀ w ∈ ball w₀ r, fderiv ℝ N w = 0 := by
    intro w hw
    obtain ⟨g, hg, hA, hB, hAB⟩ := hconf_w w hw
    have hNunit := conformal_unitCrossNormal hg hA hB hAB
    have hAd := (hAB_sm w hw).1.differentiableAt (by simp)
    have hBd := (hAB_sm w hw).2.differentiableAt (by simp)
    have hNd := hN_diff w hw
    have hZd := (hr_sub hw).1.differentiableAt (by simp)
    have hnhd := isOpen_ball.mem_nhds hw
    -- Symmetry `∂_I A = ∂_1 B` and harmonicity `∂_1 A + ∂_I B = 0`!
    have hsymm : fderiv ℝ A w I = fderiv ℝ B w 1 := by
      have hfd2 := (hr_sub hw).1.fderiv_right (m := 1) (by simp) |>.differentiableAt one_ne_zero
      have h1 : fderiv ℝ A w I = fderiv ℝ (fderiv ℝ Z) w I 1 := by
        have := ((ContinuousLinearMap.apply ℝ (Fin 3 → ℝ) (1 : ℂ)).hasFDerivAt.comp w hfd2.hasFDerivAt).fderiv
        exact congrArg (fun L : ℂ →L[ℝ] (Fin 3 → ℝ) => L I) this
      have h2 : fderiv ℝ B w 1 = fderiv ℝ (fderiv ℝ Z) w 1 I := by
        have := ((ContinuousLinearMap.apply ℝ (Fin 3 → ℝ) I).hasFDerivAt.comp w hfd2.hasFDerivAt).fderiv
        exact congrArg (fun L : ℂ →L[ℝ] (Fin 3 → ℝ) => L 1) this
      rw [h1, h2]
      exact (hr_sub hw).1.isSymmSndFDerivAt (by simp) I 1
    have hharm : fderiv ℝ A w 1 + fderiv ℝ B w I = 0 := by
      have hlap := (hr_sub hw).2.2.2.2
      rw [laplacian_eq_iteratedFDeriv_complexPlane] at hlap
      have hfd2 := (hr_sub hw).1.fderiv_right (m := 1) (by simp) |>.differentiableAt one_ne_zero
      have h1 : iteratedFDeriv ℝ 2 Z w ![1, 1] = fderiv ℝ A w 1 := by
        rw [iteratedFDeriv_two_apply]
        have := ((ContinuousLinearMap.apply ℝ (Fin 3 → ℝ) (1 : ℂ)).hasFDerivAt.comp w hfd2.hasFDerivAt).fderiv
        exact (congrArg (fun L : ℂ →L[ℝ] (Fin 3 → ℝ) => L 1) this).symm
      have h2 : iteratedFDeriv ℝ 2 Z w ![I, I] = fderiv ℝ B w I := by
        rw [iteratedFDeriv_two_apply]
        have := ((ContinuousLinearMap.apply ℝ (Fin 3 → ℝ) I).hasFDerivAt.comp w hfd2.hasFDerivAt).fderiv
        exact (congrArg (fun L : ℂ →L[ℝ] (Fin 3 → ℝ) => L I) this).symm
      dsimp only at hlap
      rwa [h1, h2] at hlap
    -- Differentiate `N ⬝ N = 1`, `N ⬝ A = 0`, `N ⬝ B = 0`, `N ⬝ (Z - p_b) = 0` at `w`.
    have hNN : ∀ v : ℂ, fderiv ℝ N w v ⬝ᵥ N w = 0 := fun v => by
      have hev : (fun y => N y ⬝ᵥ N y) =ᶠ[𝓝 w] fun _ => (1 : ℝ) :=
        Filter.eventually_of_mem hnhd fun y hy => by
          obtain ⟨gy, hgy, hAy, hBy, hABy⟩ := hconf_w y hy
          exact (conformal_unitCrossNormal hgy hAy hBy hABy).1
      have h0 : fderiv ℝ (fun y => N y ⬝ᵥ N y) w v = 0 := by
        rw [hev.fderiv_eq, fderiv_const_apply]; simp
      rw [cm1_propIII11_dot_fderiv hNd hNd v, dotProduct_comm (N w)] at h0
      linarith only [h0]
    have hNA : ∀ v : ℂ, fderiv ℝ N w v ⬝ᵥ A w + N w ⬝ᵥ fderiv ℝ A w v = 0 := fun v => by
      have hev : (fun y => N y ⬝ᵥ A y) =ᶠ[𝓝 w] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem hnhd fun y hy => by
          obtain ⟨gy, hgy, hAy, hBy, hABy⟩ := hconf_w y hy
          exact (conformal_unitCrossNormal hgy hAy hBy hABy).2.1
      have h0 : fderiv ℝ (fun y => N y ⬝ᵥ A y) w v = 0 := by
        rw [hev.fderiv_eq, fderiv_const_apply]; simp
      rwa [cm1_propIII11_dot_fderiv hNd hAd v] at h0
    have hNB : ∀ v : ℂ, fderiv ℝ N w v ⬝ᵥ B w + N w ⬝ᵥ fderiv ℝ B w v = 0 := fun v => by
      have hev : (fun y => N y ⬝ᵥ B y) =ᶠ[𝓝 w] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem hnhd fun y hy => by
          obtain ⟨gy, hgy, hAy, hBy, hABy⟩ := hconf_w y hy
          exact (conformal_unitCrossNormal hgy hAy hBy hABy).2.2
      have h0 : fderiv ℝ (fun y => N y ⬝ᵥ B y) w v = 0 := by
        rw [hev.fderiv_eq, fderiv_const_apply]; simp
      rwa [cm1_propIII11_dot_fderiv hNd hBd v] at h0
    have hNZ : ∀ v : ℂ, fderiv ℝ N w v ⬝ᵥ (Z w - p_b) = 0 := fun v => by
      have hev : (fun y => N y ⬝ᵥ (Z y - p_b)) =ᶠ[𝓝 w] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem hnhd fun y hy => by
          change N y ⬝ᵥ (Z y - p_b) = 0
          rw [dotProduct_comm]; exact (hr_sub hy).2.2.2.1
      have h0 : fderiv ℝ (fun y => N y ⬝ᵥ (Z y - p_b)) w v = 0 := by
        rw [hev.fderiv_eq, fderiv_const_apply]; simp
      have hZsub : DifferentiableAt ℝ (fun y => Z y - p_b) w := hZd.sub (differentiableAt_const p_b)
      have hfd_sub : fderiv ℝ (fun y => Z y - p_b) w = fderiv ℝ Z w :=
        (hZd.hasFDerivAt.sub_const p_b).fderiv
      rw [cm1_propIII11_dot_fderiv hNd hZsub v, hfd_sub] at h0
      have hNv : N w ⬝ᵥ fderiv ℝ Z w v = 0 := by
        have hdecomp : v = (v.re : ℝ) • (1 : ℂ) + (v.im : ℝ) • I := by
          apply Complex.ext <;> simp
        conv_lhs => rw [hdecomp]
        rw [map_add, map_smul, map_smul, dotProduct_add, dotProduct_smul, dotProduct_smul]
        change v.re • (N w ⬝ᵥ A w) + v.im • (N w ⬝ᵥ B w) = 0
        rw [hNunit.2.1, hNunit.2.2]; simp
      linarith only [h0, hNv]
    -- Decompose `Z w - p_b = α • A w + β • B w` in the conformal orthogonal frame!
    let α : ℝ := ((Z w - p_b) ⬝ᵥ A w) / g
    let β : ℝ := ((Z w - p_b) ⬝ᵥ B w) / g
    have hdecomp : Z w - p_b = α • A w + β • B w := by
      have hV0 : (Z w - p_b) - (α • A w + β • B w) = 0 := by
        apply conformal_frame_orthogonal_eq_zero hg hA hB hAB
        · rw [sub_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, hA,
            dotProduct_comm (B w) (A w), hAB, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
          dsimp only [α]; rw [div_mul_cancel₀ _ hg.ne', sub_self]
        · rw [sub_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct,
            hAB, hB, smul_eq_mul, smul_eq_mul, mul_zero, zero_add]
          dsimp only [β]; rw [div_mul_cancel₀ _ hg.ne', sub_self]
        · rw [sub_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct,
            dotProduct_comm (A w), dotProduct_comm (B w), hNunit.2.1, hNunit.2.2,
            (hr_sub hw).2.2.2.1]
          simp
      exact sub_eq_zero.mp hV0
    have hαβ_pos : 0 < α ^ 2 + β ^ 2 := by
      by_contra hle; push Not at hle
      have hα0 : α = 0 := by nlinarith only [hle, sq_nonneg α, sq_nonneg β]
      have hβ0 : β = 0 := by nlinarith only [hle, sq_nonneg α, sq_nonneg β]
      rw [hα0, hβ0, zero_smul, zero_smul, add_zero] at hdecomp
      exact (hr_sub hw).2.2.1 (sub_eq_zero.mp hdecomp)
    -- Second fundamental form `a = N ⬝ ∂_1 A`, `b = N ⬝ ∂_I A`: `α a + β b = 0` and `α b - β a = 0`!
    let a : ℝ := N w ⬝ᵥ fderiv ℝ A w 1
    let b : ℝ := N w ⬝ᵥ fderiv ℝ A w I
    have hN1A : fderiv ℝ N w 1 ⬝ᵥ A w = -a := by linarith only [hNA 1]
    have hN1B : fderiv ℝ N w 1 ⬝ᵥ B w = -b := by
      have h1 := hNB 1; rw [← hsymm] at h1; linarith only [h1]
    have hN2A : fderiv ℝ N w I ⬝ᵥ A w = -b := by linarith only [hNA I]
    have hN2B : fderiv ℝ N w I ⬝ᵥ B w = a := by
      have h1 := hNB I
      have hB2 : fderiv ℝ B w I = -fderiv ℝ A w 1 := eq_neg_of_add_eq_zero_right hharm
      rw [hB2, dotProduct_neg] at h1
      linarith only [h1]
    have heq1 : α * a + β * b = 0 := by
      have h0 := hNZ 1
      rw [hdecomp, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        hN1A, hN1B] at h0
      linarith only [h0]
    have heq2 : α * b - β * a = 0 := by
      have h0 := hNZ I
      rw [hdecomp, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        hN2A, hN2B] at h0
      linarith only [h0]
    have hab0 : a = 0 ∧ b = 0 := by
      have hprod : (α ^ 2 + β ^ 2) * (a ^ 2 + b ^ 2) = 0 := by
        nlinarith only [heq1, heq2]
      have hsum0 : a ^ 2 + b ^ 2 = 0 := (mul_eq_zero.mp hprod).resolve_left hαβ_pos.ne'
      exact ⟨by nlinarith only [hsum0, sq_nonneg a, sq_nonneg b],
        by nlinarith only [hsum0, sq_nonneg a, sq_nonneg b]⟩
    have hN1_0 : fderiv ℝ N w 1 = 0 :=
      conformal_frame_orthogonal_eq_zero hg hA hB hAB
        (by rw [hN1A, hab0.1, neg_zero]) (by rw [hN1B, hab0.2, neg_zero]) (hNN 1)
    have hN2_0 : fderiv ℝ N w I = 0 :=
      conformal_frame_orthogonal_eq_zero hg hA hB hAB
        (by rw [hN2A, hab0.2, neg_zero]) (by rw [hN2B, hab0.1]) (hNN I)
    ext v
    have hdecomp_v : v = (v.re : ℝ) • (1 : ℂ) + (v.im : ℝ) • I := by apply Complex.ext <;> simp
    conv_lhs => rw [hdecomp_v]
    rw [map_add, map_smul, map_smul, hN1_0, hN2_0]; simp
  have hN_const : ∀ w ∈ ball w₀ r, N w = N w₀ := fun w hw =>
    (convex_ball w₀ r).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (fun y hy => (hN_diff y hy).differentiableWithinAt)
      (fun y hy => by
        rw [fderivWithin_of_isOpen isOpen_ball hy]
        exact hN_fd_zero y hy)
      hw (mem_ball_self hr_pos)
  obtain ⟨g₀, hg₀, hA₀, hB₀, hAB₀⟩ := hconf_w w₀ (mem_ball_self hr_pos)
  refine ⟨N w₀, (conformal_unitCrossNormal hg₀ hA₀ hB₀ hAB₀).1,
    Filter.eventually_of_mem (ball_mem_nhds w₀ hr_pos) fun w hw => ?_⟩
  rw [← hN_const w hw]
  exact (hr_sub hw).2.2.2.1

/-- Real-analytic unique continuation of a planar equation `(Y m - p_b) ⬝ᵥ N₀ = 0` across a
connected open minimal patch `Sa`. -/
private theorem cm1_propIII11_minimal_patch_plane_continuation
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ}
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {Sa : Set M} (hSa_open : IsOpen Sa) (hSa_conn : IsPreconnected Sa)
    {p_b N₀ : Fin 3 → ℝ} {a₀ : M} (ha₀ : a₀ ∈ Sa)
    (hpatch : ∀ᶠ m in 𝓝 a₀, (Y m - p_b) ⬝ᵥ N₀ = 0) :
    ∀ m ∈ Sa, (Y m - p_b) ⬝ᵥ N₀ = 0 := by
  let P : Set M := {m | (Y m - p_b) ⬝ᵥ N₀ = 0}
  let R_set : Set M := Sa ∩ interior P
  let S_set : Set M := Sa \ interior P
  have hR_open : IsOpen R_set := hSa_open.inter isOpen_interior
  have hS_open : IsOpen S_set := by
    rw [isOpen_iff_mem_nhds]
    intro q hq
    let e := chartAt ℂ q
    have hq_src : q ∈ e.source := mem_chart_source ℂ q
    have hq_tgt : e q ∈ e.target := e.map_source hq_src
    have hX2 : ContDiffAt ℝ 2 (Y ∘ e.symm) (e q) :=
      ((regular q (e q) hq_tgt).1).of_le (by simp)
    have hXinj : Injective (fderiv ℝ (Y ∘ e.symm) (e q)) := (regular q (e q) hq_tgt).2
    have hXmin : ∀ᶠ w in 𝓝 (e q), coordinateMeanCurvature (Y ∘ e.symm) w = 0 := by
      filter_upwards [e.open_target.mem_nhds hq_tgt] with w hw
      exact minimal_surface_chart_meanCurvature_zero regular minimal (regular q) hw
    obtain ⟨k, hk_src, _, hk_symm, _, hH, -, -, -, -⟩ :=
      regular_minimal_chart_actual_complex_data hX2 hXinj hXmin
    let Z : ℂ → Fin 3 → ℝ := (Y ∘ e.symm) ∘ k.symm
    let f : ℂ → ℝ := fun w => (Z w - p_b) ⬝ᵥ N₀
    have hfA : AnalyticAt ℝ f (k (e q)) := by
      have hZA : AnalyticAt ℝ Z (k (e q)) := analyticAt_pi_iff.mpr fun j =>
        _root_.HarmonicAt.analyticAt (hH.comp_CLM (ContinuousLinearMap.proj j))
      exact ((spatialDotBilinear.flip N₀).analyticAt (Z (k (e q)) - p_b)).comp
        (f := fun w => Z w - p_b) (hZA.sub analyticAt_const)
    have hke_src : q ∈ (e.trans k).source := ⟨hq_src, hk_src⟩
    have hke_open : IsOpen ((e.trans k).source ∩ Sa) := (e.trans k).open_source.inter hSa_open
    have hke_nhd : (e.trans k).target ∩ {w | (e.trans k).symm w ∈ Sa} ∈ 𝓝 (k (e q)) := by
      refine Filter.inter_mem ((e.trans k).open_target.mem_nhds ((e.trans k).map_source hke_src)) ?_
      have h1 : ContinuousAt (e.trans k).symm (k (e q)) :=
        (e.trans k).continuousAt_symm ((e.trans k).map_source hke_src)
      exact h1.preimage_mem_nhds (by
        have hEq : (e.trans k).symm (k (e q)) = q := (e.trans k).left_inv hke_src
        rw [hEq]; exact hSa_open.mem_nhds hq.1)
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem hke_nhd ((isOpen_analyticAt ℝ f).mem_nhds hfA))
    let W_q : Set M := (e.trans k).source ∩ (e.trans k) ⁻¹' ball (k (e q)) r
    have hWq_nhd : W_q ∈ 𝓝 q := by
      refine Filter.inter_mem ((e.trans k).open_source.mem_nhds hke_src) ?_
      exact ((e.trans k).continuousAt hke_src).preimage_mem_nhds (ball_mem_nhds _ hr_pos)
    refine Filter.mem_of_superset hWq_nhd fun m hm => ?_
    have hm_tgt := (hr_sub hm.2).1
    have hm_Sa : m ∈ Sa := by
      have hEq : (e.trans k).symm ((e.trans k) m) = m := (e.trans k).left_inv hm.1
      have hmem : (e.trans k).symm ((e.trans k) m) ∈ Sa := hm_tgt.2
      rwa [hEq] at hmem
    refine ⟨hm_Sa, fun hm_int => ?_⟩
    have hf0_near : f =ᶠ[𝓝 ((e.trans k) m)] 0 := by
      have h1 : ContinuousAt (e.trans k).symm ((e.trans k) m) :=
        (e.trans k).continuousAt_symm ((e.trans k).map_source hm.1)
      have hmemP : (e.trans k).symm ⁻¹' P ∈ 𝓝 ((e.trans k) m) :=
        h1.preimage_mem_nhds (by rw [(e.trans k).left_inv hm.1]; exact mem_interior_iff_mem_nhds.mp hm_int)
      filter_upwards [hmemP] with w hw
      exact hw
    have hf_an : AnalyticOnNhd ℝ f (ball (k (e q)) r) := fun w hw => (hr_sub hw).2
    have hf0_ball : EqOn f 0 (ball (k (e q)) r) :=
      hf_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball _ _).isPreconnected hm.2 hf0_near
    apply hq.2
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [hWq_nhd] with x hx
    have h0 := hf0_ball hx.2
    change (Y (e.symm (k.symm (k (e x)))) - p_b) ⬝ᵥ N₀ = 0 at h0
    have hEq : e.symm (k.symm (k (e x))) = x := (e.trans k).left_inv hx.1
    rwa [hEq] at h0
  have hdisj : Disjoint R_set S_set := disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2
  have hcov : Sa ⊆ R_set ∪ S_set := fun x hx => by
    by_cases h : x ∈ interior P
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, h⟩
  rcases hSa_conn.subset_or_subset hR_open hS_open hdisj hcov with hsub | hsub
  · exact fun m hm => interior_subset (s := P) (hsub hm).2
  · exact absurd (mem_interior_iff_mem_nhds.mpr hpatch) (hsub ha₀).2

/-- **Minimal-cone obstruction in a thin horizontal slab**: for a connected thin-slab minimal patch
`Sa` in `ball c R` containing `a₀ ∈ ball c (R / 8)` and a steep vertex `p_b` (`‖π(Y a₀ - p_b)‖ ≤
10 |Y a₀ 2 - p_b 2|`, `Y a₀ 2 ≠ p_b 2`, `|p_b 2 - c 2| ≤ h_slab`), every neighborhood `O` of `a₀`
contains a point `a₁ ∈ Sa ∩ O` where the tangent plane to `Sa` does NOT pass through `p_b`. -/
theorem cm1_propIII11_minimal_cone_not_steep_slab
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (contY : Continuous Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {c : Fin 3 → ℝ} {R h_slab : ℝ} (hR : 0 < R) (hhR : h_slab ≤ R / 400)
    {Sa : Set M} (hSa_open : IsOpen Sa) (hSa_conn : IsPreconnected Sa)
    (hSa_comp : IsCompact (closure Sa))
    (hSa_fr : ∀ q ∈ frontier Sa, dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean c) = R)
    (hSa_slab : ∀ q ∈ closure Sa, |Y q 2 - c 2| ≤ h_slab)
    {a₀ : M} (ha₀_mem : a₀ ∈ Sa)
    (ha₀_near : dist (coordinateToEuclidean (Y a₀)) (coordinateToEuclidean c) < R / 8)
    {p_b : Fin 3 → ℝ} (hpb_slab : |p_b 2 - c 2| ≤ h_slab)
    (hsteep : ‖spatialGraphProjection 0 1 (Y a₀ - p_b)‖ ≤ 10 * |Y a₀ 2 - p_b 2|)
    (hz_ne : Y a₀ 2 ≠ p_b 2)
    {O : Set M} (hO_open : IsOpen O) (ha₀_O : a₀ ∈ O) :
    ∃ a₁ ∈ Sa ∩ O, ∀ n_a : 𝔼, TubeUnitNormalAt Y a₁ n_a →
      ⟪n_a, coordinateToEuclidean (Y a₁ - p_b)⟫ ≠ 0 := by
  by_contra hno; push Not at hno
  -- Step 1: Build local isothermal chart around `a₀` and deduce `(Z w - p_b) ⬝ᵥ N w = 0` near `w₀`.
  let e := chartAt ℂ a₀
  have ha₀_src : a₀ ∈ e.source := mem_chart_source ℂ a₀
  have ha₀_tgt : e a₀ ∈ e.target := e.map_source ha₀_src
  have hX2 : ContDiffAt ℝ 2 (Y ∘ e.symm) (e a₀) := ((regular a₀ (e a₀) ha₀_tgt).1).of_le (by simp)
  have hXinj : Injective (fderiv ℝ (Y ∘ e.symm) (e a₀)) := (regular a₀ (e a₀) ha₀_tgt).2
  have hXmin : ∀ᶠ w in 𝓝 (e a₀), coordinateMeanCurvature (Y ∘ e.symm) w = 0 := by
    filter_upwards [e.open_target.mem_nhds ha₀_tgt] with w hw
    exact minimal_surface_chart_meanCurvature_zero regular minimal (regular a₀) hw
  obtain ⟨k, hk_src, _, hk_symm, hconf, hH, -, -, -, -⟩ :=
    regular_minimal_chart_actual_complex_data hX2 hXinj hXmin
  let Z : ℂ → Fin 3 → ℝ := (Y ∘ e.symm) ∘ k.symm
  let w₀ : ℂ := k (e a₀)
  have hZw₀ : Z w₀ = Y a₀ := by
    dsimp only [Z, w₀, Function.comp_apply]
    rw [k.left_inv hk_src, e.left_inv ha₀_src]
  have hZne : Z w₀ ≠ p_b := by
    rw [hZw₀]; intro hEq; exact hz_ne (congrFun hEq 2)
  have hcone_near : ∀ᶠ w in 𝓝 w₀, (Z w - p_b) ⬝ᵥ unitCrossNormal (fderiv ℝ Z w 1) (fderiv ℝ Z w I) = 0 := by
    have hke_src : a₀ ∈ (e.trans k).source := ⟨ha₀_src, hk_src⟩
    have hsymm_cont : ContinuousAt (e.trans k).symm w₀ :=
      (e.trans k).continuousAt_symm ((e.trans k).map_source hke_src)
    have hsymm_w₀ : (e.trans k).symm w₀ = a₀ := (e.trans k).left_inv hke_src
    have hZA : AnalyticAt ℝ Z w₀ := analyticAt_pi_iff.mpr fun j =>
      _root_.HarmonicAt.analyticAt (hH.comp_CLM (ContinuousLinearMap.proj j))
    have hZsm : ∀ᶠ w in 𝓝 w₀, ContDiffAt ℝ ∞ Z w :=
      Filter.Eventually.mono ((isOpen_analyticAt ℝ Z).mem_nhds hZA) fun w hw => hw.contDiffAt
    filter_upwards [hconf, hZsm, hk_symm.eventually (by norm_num),
      (e.trans k).open_target.mem_nhds ((e.trans k).map_source hke_src),
      hsymm_cont.preimage_mem_nhds (by rw [hsymm_w₀]; exact (hSa_open.inter hO_open).mem_nhds ⟨ha₀_mem, ha₀_O⟩)]
      with w hw_conf hw_sm hks_c2 hw_tgt hw_mem
    obtain ⟨g, hg, hgv⟩ := hw_conf
    obtain ⟨h1, h2, _⟩ := conformal_immersion_of_metric_factor _ hg hgv
    have hA : fderiv ℝ Z w 1 ⬝ᵥ fderiv ℝ Z w 1 = g := by simpa using hgv 1
    have hB : fderiv ℝ Z w I ⬝ᵥ fderiv ℝ Z w I = g := h1.symm.trans hA
    have hNunit := conformal_unitCrossNormal hg hA hB h2
    let m := (e.trans k).symm w
    have hZm : Z w = Y m := rfl
    obtain ⟨n_a, hn_a, hinner0⟩ := hno m hw_mem
    have hm_e : m ∈ e.source := ((e.trans k).map_target hw_tgt).1
    have hkw_eq : k.symm w = e m := by
      have hk_tgt : w ∈ k.target := hw_tgt.1
      have hk_esrc : k.symm w ∈ e.target := hw_tgt.2
      change k.symm w = e (e.symm (k.symm w))
      exact (e.right_inv hk_esrc).symm
    have hna_orth : ∀ v : ℂ, ⟪n_a, coordinateToEuclidean (fderiv ℝ Z w v)⟫ = 0 := by
      intro v
      have hfd_Z : fderiv ℝ Z w v = fderiv ℝ (Y ∘ e.symm) (e m) (fderiv ℝ k.symm w v) := by
        have hY_diff : DifferentiableAt ℝ (Y ∘ e.symm) (k.symm w) :=
          ((regular a₀ (k.symm w) hw_tgt.2).1).differentiableAt (by simp)
        have hks_diff : DifferentiableAt ℝ k.symm w := hks_c2.differentiableAt two_ne_zero
        have hcomp := fderiv_comp w hY_diff hks_diff
        have := congrArg (fun L : ℂ →L[ℝ] (Fin 3 → ℝ) => L v) hcomp
        simpa only [Z, ContinuousLinearMap.comp_apply, hkw_eq] using this
      have hE_eq : coordinateToEuclidean (fderiv ℝ (Y ∘ e.symm) (e m) (fderiv ℝ k.symm w v)) =
          fderiv ℝ (coordinateToEuclidean ∘ (Y ∘ e.symm)) (e m) (fderiv ℝ k.symm w v) := by
        have hY_diff : DifferentiableAt ℝ (Y ∘ e.symm) (e m) :=
          ((regular a₀ (e m) (e.map_source hm_e)).1).differentiableAt (by simp)
        have hcomp := (coordinateToEuclidean.hasFDerivAt.comp (e m) hY_diff.hasFDerivAt).fderiv
        exact (congrArg (fun L : ℂ →L[ℝ] 𝔼 => L (fderiv ℝ k.symm w v)) hcomp).symm
      rw [hfd_Z, hE_eq]
      rcases tubeUnitNormalAt_eq (regular a₀) hm_e hn_a with rfl | rfl
      · exact tube_chart_normal_tangent (regular a₀) (e.map_source hm_e) _
      · rw [inner_neg_left, tube_chart_normal_tangent (regular a₀) (e.map_source hm_e) _, neg_zero]
    let n_c : Fin 3 → ℝ := fun j => n_a.ofLp j
    have hnc_E : coordinateToEuclidean n_c = n_a := by ext j; rfl
    have hnc_unit : n_c ⬝ᵥ n_c = 1 := by
      have h1' : ‖n_a‖ ^ 2 = 1 := by rw [hn_a.1, one_pow]
      rw [← hnc_E] at h1'
      have h2' : n_c ⬝ᵥ n_c = ‖coordinateToEuclidean n_c‖ ^ 2 := by
        rw [← cm1_propIII11_dot_eq_inner, real_inner_self_eq_norm_sq]
      linarith only [h1', h2']
    let Nw : Fin 3 → ℝ := unitCrossNormal (fderiv ℝ Z w 1) (fderiv ℝ Z w I)
    have hnc_A : n_c ⬝ᵥ fderiv ℝ Z w 1 = 0 := by
      rw [← cm1_propIII11_dot_eq_inner, hnc_E]; exact hna_orth 1
    have hnc_B : n_c ⬝ᵥ fderiv ℝ Z w I = 0 := by
      rw [← cm1_propIII11_dot_eq_inner, hnc_E]; exact hna_orth I
    have hnc_eq : n_c = (n_c ⬝ᵥ Nw) • Nw := by
      have h0 : n_c - (n_c ⬝ᵥ Nw) • Nw = 0 := by
        apply conformal_frame_orthogonal_eq_zero hg hA hB h2
        · rw [sub_dotProduct, smul_dotProduct, hnc_A, hNunit.2.1]; simp
        · rw [sub_dotProduct, smul_dotProduct, hnc_B, hNunit.2.2]; simp
        · rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, hNunit.1, mul_one, sub_self]
      exact sub_eq_zero.mp h0
    have hc_ne : n_c ⬝ᵥ Nw ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hnc_eq
      rw [hnc_eq, zero_dotProduct] at hnc_unit
      norm_num at hnc_unit
    have hdot0 : n_c ⬝ᵥ (Z w - p_b) = 0 := by
      rw [← cm1_propIII11_dot_eq_inner, hnc_E, hZm]; exact hinner0
    rw [hnc_eq, smul_dotProduct, smul_eq_mul] at hdot0
    rw [dotProduct_comm]
    exact (mul_eq_zero.mp hdot0).resolve_left hc_ne
  -- Step 2: Conformal minimal-cone lemma + real-analytic unique continuation puts all of `closure Sa` into one plane!
  obtain ⟨N₀, hN₀_unit, hplane_Z⟩ := cm1_propIII11_conformal_cone_is_flat_local hH hconf hZne hcone_near
  have hplane_near : ∀ᶠ m in 𝓝 a₀, (Y m - p_b) ⬝ᵥ N₀ = 0 := by
    have hke_src : a₀ ∈ (e.trans k).source := ⟨ha₀_src, hk_src⟩
    have hcont : ContinuousAt (e.trans k) a₀ := (e.trans k).continuousAt hke_src
    filter_upwards [(e.trans k).open_source.mem_nhds hke_src, hcont.preimage_mem_nhds hplane_Z] with m hm_src hm_Z
    have hEq : Z ((e.trans k) m) = Y m := by
      change Y ((e.trans k).symm ((e.trans k) m)) = Y m
      rw [(e.trans k).left_inv hm_src]
    change (Z ((e.trans k) m) - p_b) ⬝ᵥ N₀ = 0 at hm_Z
    rwa [hEq] at hm_Z
  have hplane_Sa : ∀ m ∈ Sa, (Y m - p_b) ⬝ᵥ N₀ = 0 :=
    cm1_propIII11_minimal_patch_plane_continuation regular minimal hSa_open hSa_conn ha₀_mem hplane_near
  have hplane_cl : ∀ m ∈ closure Sa, (Y m - p_b) ⬝ᵥ N₀ = 0 := by
    have hclosed : IsClosed {m : M | (Y m - p_b) ⬝ᵥ N₀ = 0} :=
      isClosed_eq ((spatialDotBilinear.flip N₀).continuous.comp (contY.sub continuous_const)) continuous_const
    exact closure_minimal hplane_Sa hclosed
  -- Step 3: Because `Y a₀ - p_b` is steep, the plane normal `N₀` has large horizontal part `r_N = ‖π N₀‖ > 0`!
  let r_N : ℝ := catenoidSpatialRadius N₀
  have hrN_sq : r_N ^ 2 = (N₀ 0) ^ 2 + (N₀ 1) ^ 2 := catenoidSpatialRadius_squared N₀
  have hN0_sum : r_N ^ 2 + (N₀ 2) ^ 2 = 1 := by
    rw [← cm1_propIII11_dot_eq_rad_sq_add_z_sq]; exact hN₀_unit
  have hN2_le : |N₀ 2| ≤ 10 * r_N := by
    have h0 := hplane_Sa a₀ ha₀_mem
    have hdot_exp : (Y a₀ 0 - p_b 0) * N₀ 0 + (Y a₀ 1 - p_b 1) * N₀ 1 = -(Y a₀ 2 - p_b 2) * N₀ 2 := by
      simp only [dotProduct, Fin.sum_univ_three, Pi.sub_apply] at h0
      linarith only [h0]
    have hcs2 : ((Y a₀ 0 - p_b 0) * N₀ 0 + (Y a₀ 1 - p_b 1) * N₀ 1) ^ 2 ≤
        catenoidSpatialRadius (Y a₀ - p_b) ^ 2 * r_N ^ 2 := by
      rw [catenoidSpatialRadius_squared, hrN_sq]
      change ((Y a₀ 0 - p_b 0) * N₀ 0 + (Y a₀ 1 - p_b 1) * N₀ 1) ^ 2 ≤
        ((Y a₀ 0 - p_b 0) ^ 2 + (Y a₀ 1 - p_b 1) ^ 2) * ((N₀ 0) ^ 2 + (N₀ 1) ^ 2)
      nlinarith [sq_nonneg ((Y a₀ 0 - p_b 0) * N₀ 1 - (Y a₀ 1 - p_b 1) * N₀ 0)]
    have hdz_pos : 0 < |Y a₀ 2 - p_b 2| := abs_pos.mpr (sub_ne_zero.mpr hz_ne)
    have hrad_le : catenoidSpatialRadius (Y a₀ - p_b) ≤ 10 * |Y a₀ 2 - p_b 2| := hsteep
    have hrN_nn : 0 ≤ r_N := norm_nonneg _
    have hprod_sq : (|Y a₀ 2 - p_b 2| * |N₀ 2|) ^ 2 ≤ (10 * |Y a₀ 2 - p_b 2| * r_N) ^ 2 := by
      have h1 : (|Y a₀ 2 - p_b 2| * |N₀ 2|) ^ 2 = (-(Y a₀ 2 - p_b 2) * N₀ 2) ^ 2 := by
        rw [mul_pow, sq_abs, sq_abs]; ring
      rw [h1, ← hdot_exp]
      refine hcs2.trans ?_
      have hsq_r : catenoidSpatialRadius (Y a₀ - p_b) ^ 2 ≤ (10 * |Y a₀ 2 - p_b 2|) ^ 2 :=
        sq_le_sq' (by linarith [show 0 ≤ catenoidSpatialRadius (Y a₀ - p_b) from norm_nonneg _, hdz_pos]) hrad_le
      nlinarith only [hsq_r, sq_nonneg r_N]
    have hprod_le : |Y a₀ 2 - p_b 2| * |N₀ 2| ≤ 10 * |Y a₀ 2 - p_b 2| * r_N := by
      have hL_nn : 0 ≤ |Y a₀ 2 - p_b 2| * |N₀ 2| := mul_nonneg hdz_pos.le (abs_nonneg _)
      have hR_nn : 0 ≤ 10 * |Y a₀ 2 - p_b 2| * r_N := mul_nonneg (mul_nonneg (by norm_num) hdz_pos.le) hrN_nn
      nlinarith only [hprod_sq, hL_nn, hR_nn]
    exact le_of_mul_le_mul_left (by linarith only [hprod_le]) hdz_pos
  have hrN_pos : 0 < r_N := by
    by_contra hle; push Not at hle
    have h0 : r_N = 0 := le_antisymm hle (norm_nonneg _)
    rw [h0, mul_zero] at hN2_le
    have h20 : N₀ 2 = 0 := abs_nonpos_iff.mp hN2_le
    rw [h0, h20] at hN0_sum; norm_num at hN0_sum
  -- Step 4: Horizontal strip `|u_h ⬝ (Y m - Y a₀)| ≤ 40 h_slab ≤ R / 10` contradicts `compact_minimal_slab_reaches_inner_ball`!
  let u_h : Fin 3 → ℝ := r_N⁻¹ • ![N₀ 0, N₀ 1, 0]
  have huh_unit : u_h ⬝ᵥ u_h = 1 := by
    simp only [u_h, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, add_zero]
    have hsq : N₀ 0 * N₀ 0 + N₀ 1 * N₀ 1 = r_N ^ 2 := by rw [hrN_sq]; ring
    field_simp [hrN_pos.ne']
    nlinarith only [hsq]
  have huh_2 : u_h 2 = 0 := by simp [u_h]
  have hstrip : ∀ m ∈ closure Sa, |u_h ⬝ᵥ (Y m - Y a₀)| ≤ R / 10 := by
    intro m hm
    have h1 := hplane_cl m hm
    have h2 := hplane_Sa a₀ ha₀_mem
    have hsub : (Y m - Y a₀) ⬝ᵥ N₀ = 0 := by
      have : Y m - Y a₀ = (Y m - p_b) - (Y a₀ - p_b) := by ext j; simp
      rw [this, sub_dotProduct, h1, h2, sub_self]
    have hdot_u : u_h ⬝ᵥ (Y m - Y a₀) = -((Y m 2 - Y a₀ 2) * (N₀ 2 / r_N)) := by
      simp only [u_h, dotProduct, Fin.sum_univ_three, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, zero_mul, add_zero]
      simp only [dotProduct, Fin.sum_univ_three, Pi.sub_apply] at hsub
      field_simp [hrN_pos.ne']
      linarith only [hsub]
    rw [hdot_u, abs_neg, abs_mul, abs_div, abs_of_pos hrN_pos]
    have hratio : |N₀ 2| / r_N ≤ 10 := (div_le_iff₀ hrN_pos).mpr hN2_le
    have hdz : |Y m 2 - Y a₀ 2| ≤ 2 * h_slab := by
      have hm_s := hSa_slab m hm
      have ha_s := hSa_slab a₀ (subset_closure ha₀_mem)
      rw [abs_le] at hm_s ha_s ⊢
      constructor <;> linarith only [hm_s.1, hm_s.2, ha_s.1, ha_s.2]
    have hprod : |Y m 2 - Y a₀ 2| * (|N₀ 2| / r_N) ≤ (2 * h_slab) * 10 :=
      mul_le_mul hdz hratio (by positivity) (by linarith [abs_nonneg (Y m 2 - Y a₀ 2)])
    linarith only [hprod, hhR, hR]
  let c_off : Fin 3 → ℝ := Y a₀ + (R / 4) • u_h
  have hcoff_dist : dist (coordinateToEuclidean c_off) (coordinateToEuclidean (Y a₀)) = R / 4 := by
    have hsq : dist (coordinateToEuclidean c_off) (coordinateToEuclidean (Y a₀)) ^ 2 = (R / 4) ^ 2 := by
      rw [cm1_propIII11_dist_sq_eq_dot]
      have hdiff : c_off - Y a₀ = (R / 4) • u_h := by simp [c_off]
      rw [hdiff, smul_dotProduct, dotProduct_smul, huh_unit, smul_eq_mul, smul_eq_mul, mul_one, pow_two]
    exact (sq_eq_sq₀ dist_nonneg (by positivity)).mp hsq
  have hfr_sub : ∀ q ∈ closure Sa, q ∉ interior (closure Sa) → q ∈ frontier Sa := fun q hcl hni =>
    ⟨hcl, fun hi => hni (interior_mono subset_closure hi)⟩
  have hreach := compact_minimal_slab_reaches_inner_ball regular minimal hSa_comp contY.continuousOn
    (V := ![0, 0, 1]) (c := c_off) (r := R / 2) (by linarith only [hR]) cm1_propIII11_e3_unit
    (fun q hq => by
      rw [cm1_propIII11_e3_dot]
      have hcq2 : c_off 2 = Y a₀ 2 := by simp [c_off, huh_2]
      have hdz : |Y q 2 - c_off 2| ≤ 2 * h_slab := by
        rw [hcq2]
        have hq_s := hSa_slab q hq
        have ha_s := hSa_slab a₀ (subset_closure ha₀_mem)
        rw [abs_le] at hq_s ha_s ⊢
        constructor <;> linarith only [hq_s.1, hq_s.2, ha_s.1, ha_s.2]
      have hsq : (Y q 2 - c_off 2) ^ 2 ≤ (2 * h_slab) ^ 2 := by
        rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (Y q 2 - c_off 2)]) hdz
      have hnn : 0 ≤ h_slab := le_trans (abs_nonneg _) hpb_slab
      change (Y q 2 - c_off 2) ^ 2 ≤ (R / 2) ^ 2 / 10000
      nlinarith only [hsq, hhR, hnn, hR])
    (fun q hq hni => by
      rw [← cm1_propIII11_dist_sq_eq_dot]
      have hqR := hSa_fr q (hfr_sub q hq hni)
      have h1 := dist_triangle (coordinateToEuclidean (Y q)) (coordinateToEuclidean c_off) (coordinateToEuclidean c)
      have h2 := dist_triangle (coordinateToEuclidean c_off) (coordinateToEuclidean (Y a₀)) (coordinateToEuclidean c)
      have hlo : 5 * R / 8 < dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean c_off) := by
        linarith only [hqR, ha₀_near, hcoff_dist, h1, h2]
      nlinarith only [hlo, hR])
    (subset_closure ha₀_mem)
    (by
      rw [← cm1_propIII11_dist_sq_eq_dot, dist_comm, hcoff_dist]
      nlinarith only [hR])
  obtain ⟨q, hq_int, hq_lt⟩ := hreach
  have hq_cl : q ∈ closure Sa := interior_subset hq_int
  have hq_u : u_h ⬝ᵥ (Y q - c_off) = u_h ⬝ᵥ (Y q - Y a₀) - R / 4 := by
    have hdiff : Y q - c_off = (Y q - Y a₀) - (R / 4) • u_h := by ext j; simp [c_off]; ring
    rw [hdiff, dotProduct_sub, dotProduct_smul, huh_unit, smul_eq_mul, mul_one]
  have hstrip_q := hstrip q hq_cl
  rw [abs_le] at hstrip_q
  have hge : 3 * R / 20 ≤ -(u_h ⬝ᵥ (Y q - c_off)) := by linarith only [hq_u, hstrip_q.2]
  have hcs := cm1_propIII11_cauchy_schwarz u_h (Y q - c_off)
  rw [huh_unit, one_mul] at hcs
  nlinarith only [hcs, hq_lt, hge, hR]

/-! ### 4. Radial projection and 2D Sard steep transverse foot -/

/-- Radial projection from `p_b` in vertical direction `σ ∈ {1, -1}` onto the horizontal plane. -/
private noncomputable def cm1_propIII11_radProj (p_b : Fin 3 → ℝ) (σ : ℝ) (x : Fin 3 → ℝ) : ℂ :=
  ((σ * (p_b 2 - x 2))⁻¹ : ℝ) • spatialGraphProjection 0 1 (x - p_b)

private lemma cm1_propIII11_radProj_contDiffAt {p_b : Fin 3 → ℝ} {σ : ℝ} {x : Fin 3 → ℝ}
    (hpos : 0 < σ * (p_b 2 - x 2)) :
    ContDiffAt ℝ ∞ (cm1_propIII11_radProj p_b σ) x := by
  have hden : ContDiffAt ℝ ∞ (fun y : Fin 3 → ℝ => σ * (p_b 2 - y 2)) x :=
    contDiffAt_const.mul (contDiffAt_const.sub
      ((ContinuousLinearMap.proj (2 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ).contDiff.contDiffAt))
  have hinv : ContDiffAt ℝ ∞ (fun y : Fin 3 → ℝ => (σ * (p_b 2 - y 2))⁻¹) x :=
    hden.inv hpos.ne'
  have hnum : ContDiffAt ℝ ∞ (fun y : Fin 3 → ℝ => spatialGraphProjection 0 1 (y - p_b)) x :=
    (spatialGraphProjection 0 1).contDiff.contDiffAt.comp x (contDiffAt_id.sub contDiffAt_const)
  exact hinv.smul hnum

private lemma cm1_propIII11_radProj_fderiv_apply {p_b : Fin 3 → ℝ} {σ : ℝ} {x : Fin 3 → ℝ}
    (hpos : 0 < σ * (p_b 2 - x 2)) (v : Fin 3 → ℝ) :
    fderiv ℝ (cm1_propIII11_radProj p_b σ) x v =
      ((σ * (p_b 2 - x 2))⁻¹ : ℝ) • spatialGraphProjection 0 1 v +
        ((σ * v 2 / (σ * (p_b 2 - x 2)) ^ 2) : ℝ) • spatialGraphProjection 0 1 (x - p_b) := by
  let p2 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)
  let h : (Fin 3 → ℝ) → ℝ := fun y => σ * (p_b 2 - y 2)
  have hh : HasFDerivAt h ((-σ) • p2) x := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hzero : ∀ u : Fin 3 → ℝ, h (x + u) - h x - ((-σ) • p2) u = 0 := fun u => by
      simp only [h, p2, _root_.smul_apply, ContinuousLinearMap.proj_apply, Pi.add_apply, smul_eq_mul]
      ring
    simp only [hzero]
    exact Asymptotics.isLittleO_zero _ _
  have hinv : HasFDerivAt (fun y => (h y)⁻¹) ((-(h x ^ 2)⁻¹) • ((-σ) • p2)) x :=
    (hasDerivAt_inv hpos.ne').comp_hasFDerivAt x hh
  have hnum : HasFDerivAt (fun y : Fin 3 → ℝ => spatialGraphProjection 0 1 (y - p_b))
      (spatialGraphProjection 0 1) x := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hzero : ∀ u : Fin 3 → ℝ, spatialGraphProjection 0 1 (x + u - p_b) -
        spatialGraphProjection 0 1 (x - p_b) - spatialGraphProjection 0 1 u = 0 := fun u => by
      rw [show x + u - p_b = (x - p_b) + u by ext j; simp; ring, map_add, add_sub_cancel_left, sub_self]
    simp only [hzero]
    exact Asymptotics.isLittleO_zero _ _
  have hprod := hinv.smul hnum
  have hfd : fderiv ℝ (cm1_propIII11_radProj p_b σ) x = _ := hprod.fderiv
  have := congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℂ => L v) hfd
  rw [this]
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
    p2, ContinuousLinearMap.proj_apply, smul_eq_mul, h]
  congr 1
  congr 1
  ring

private lemma cm1_propIII11_radProj_fderiv_ker {p_b : Fin 3 → ℝ} {σ : ℝ} {x : Fin 3 → ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hpos : 0 < σ * (p_b 2 - x 2)) (v : Fin 3 → ℝ) :
    fderiv ℝ (cm1_propIII11_radProj p_b σ) x v = 0 ↔ ∃ t : ℝ, v = t • (x - p_b) := by
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> ring
  have hdz_ne : x 2 - p_b 2 ≠ 0 := by
    intro h0
    have h1 : p_b 2 - x 2 = 0 := by linarith
    rw [h1, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  have hdz'_ne : p_b 2 - x 2 ≠ 0 := by intro h0; apply hdz_ne; linarith
  rw [cm1_propIII11_radProj_fderiv_apply hpos]
  constructor
  · intro h0
    refine ⟨v 2 / (x 2 - p_b 2), ?_⟩
    have hmul : (σ * (p_b 2 - x 2)) • (((σ * (p_b 2 - x 2))⁻¹ : ℝ) • spatialGraphProjection 0 1 v +
        ((σ * v 2 / (σ * (p_b 2 - x 2)) ^ 2) : ℝ) • spatialGraphProjection 0 1 (x - p_b)) = 0 := by
      rw [h0, smul_zero]
    rw [smul_add, smul_smul, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul] at hmul
    have hcoeff : (σ * (p_b 2 - x 2)) * (σ * v 2 / (σ * (p_b 2 - x 2)) ^ 2) = -(v 2 / (x 2 - p_b 2)) := by
      have hσ_ne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
      field_simp [hpos.ne', hdz_ne, hdz'_ne, hσ_ne]
      nlinarith only [hσ2]
    rw [hcoeff, neg_smul, add_neg_eq_zero] at hmul
    ext j; fin_cases j
    · have hre := congrArg Complex.re hmul
      simp only [spatialGraphProjection, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, sub_zero, zero_mul] at hre
      exact hre
    · have him := congrArg Complex.im hmul
      simp only [spatialGraphProjection, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, add_zero, zero_mul] at him
      exact him
    · change v 2 = (v 2 / (x 2 - p_b 2)) * (x 2 - p_b 2)
      rw [div_mul_cancel₀ _ hdz_ne]
  · rintro ⟨t, rfl⟩
    rw [map_smul, smul_smul]
    change ((σ * (p_b 2 - x 2))⁻¹ * t) • spatialGraphProjection 0 1 (x - p_b) +
      (σ * (t * (x 2 - p_b 2)) / (σ * (p_b 2 - x 2)) ^ 2) • spatialGraphProjection 0 1 (x - p_b) = 0
    rw [← add_smul]
    have hzero : (σ * (p_b 2 - x 2))⁻¹ * t + σ * (t * (x 2 - p_b 2)) / (σ * (p_b 2 - x 2)) ^ 2 = 0 := by
      have hσ_ne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
      field_simp [hpos.ne', hσ_ne]
      ring
    rw [hzero, zero_smul]

private lemma cm1_propIII11_radProj_comp_inj_iff {p_b : Fin 3 → ℝ} {σ : ℝ} {x : Fin 3 → ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hpos : 0 < σ * (p_b 2 - x 2))
    {L : ℂ →L[ℝ] (Fin 3 → ℝ)} (hLinj : Injective L) :
    Injective ((fderiv ℝ (cm1_propIII11_radProj p_b σ) x).comp L) ↔
      (L 1 ⨯₃ L I) ⬝ᵥ (x - p_b) ≠ 0 := by
  let A := L 1
  let B := L I
  let C := A ⨯₃ B
  have hC_ne : C ≠ 0 := by
    intro h0
    have hcr : C ⬝ᵥ C = A ⬝ᵥ A * B ⬝ᵥ B - A ⬝ᵥ B * A ⬝ᵥ B := by
      simpa only [dotProduct_comm B A] using cross_dot_cross A B A B
    rw [h0, zero_dotProduct] at hcr
    have hA_ne : A ≠ 0 := fun hA => one_ne_zero (hLinj (hA.trans (map_zero L).symm))
    have hA_pos : 0 < A ⬝ᵥ A := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
      (fun h => hA_ne (dotProduct_self_eq_zero.mp h.symm))
    let V : Fin 3 → ℝ := (A ⬝ᵥ A) • B - (A ⬝ᵥ B) • A
    have hVdot : V ⬝ᵥ V = (A ⬝ᵥ A) * ((A ⬝ᵥ A) * (B ⬝ᵥ B) - (A ⬝ᵥ B) * (A ⬝ᵥ B)) := by
      simp only [V, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, dotProduct_comm B A]
      ring
    rw [← hcr, mul_zero] at hVdot
    have hV0 : V = 0 := dotProduct_self_eq_zero.mp hVdot
    have hL0 : L (((A ⬝ᵥ A : ℝ) : ℂ) * I - ((A ⬝ᵥ B : ℝ) : ℂ)) = 0 := by
      have hdecomp : ((A ⬝ᵥ A : ℝ) : ℂ) * I - ((A ⬝ᵥ B : ℝ) : ℂ) =
          (A ⬝ᵥ A) • I - (A ⬝ᵥ B) • (1 : ℂ) := by simp [Complex.real_smul]
      rw [hdecomp, map_sub, map_smul, map_smul]; exact hV0
    have hz0 : ((A ⬝ᵥ A : ℝ) : ℂ) * I - ((A ⬝ᵥ B : ℝ) : ℂ) = 0 := hLinj (hL0.trans (map_zero L).symm)
    have him : A ⬝ᵥ A = 0 := by
      have h := congrArg Complex.im hz0
      simpa only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, sub_zero, Complex.zero_im] using h
    linarith only [hA_pos, him]
  have hC_pos : 0 < C ⬝ᵥ C := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    (fun h => hC_ne (dotProduct_self_eq_zero.mp h.symm))
  have hCL : ∀ u : ℂ, C ⬝ᵥ L u = 0 := fun u => by
    have hdecomp : u = u.re • (1 : ℂ) + u.im • I := by apply Complex.ext <;> simp
    conv_lhs => rw [hdecomp]
    rw [map_add, map_smul, map_smul, dotProduct_add, dotProduct_smul, dotProduct_smul]
    have h1 : C ⬝ᵥ A = 0 := (dotProduct_comm _ _).trans (dot_self_cross A B)
    have h2 : C ⬝ᵥ B = 0 := (dotProduct_comm _ _).trans (dot_cross_self A B)
    rw [h1, h2]; simp
  constructor
  · intro hinj hCdot
    have hexp := cm1_propIII11_cross_basis_expansion A B (x - p_b)
    dsimp only at hexp
    rw [hCdot, zero_smul, add_zero] at hexp
    let α : ℝ := (C ⬝ᵥ C)⁻¹ * ((B ⨯₃ C) ⬝ᵥ (x - p_b))
    let β : ℝ := (C ⬝ᵥ C)⁻¹ * ((C ⬝ᵥ A |> fun _ => (C ⨯₃ A) ⬝ᵥ (x - p_b)))
    have hW_eq : L ((α : ℂ) + (β : ℂ) * I) = x - p_b := by
      have hu : (α : ℂ) + (β : ℂ) * I = α • (1 : ℂ) + β • I := by simp [Complex.real_smul]
      rw [hu, map_add, map_smul, map_smul]
      change α • A + β • B = x - p_b
      have hmul : (C ⬝ᵥ C) • (α • A + β • B) = (C ⬝ᵥ C) • (x - p_b) := by
        rw [smul_add, smul_smul, smul_smul]
        dsimp only [α, β]
        rw [← mul_assoc, mul_inv_cancel₀ hC_pos.ne', one_mul, ← mul_assoc, mul_inv_cancel₀ hC_pos.ne', one_mul]
        exact hexp.symm
      exact smul_right_injective (Fin 3 → ℝ) hC_pos.ne' hmul
    have hker : ((fderiv ℝ (cm1_propIII11_radProj p_b σ) x).comp L) ((α : ℂ) + (β : ℂ) * I) = 0 := by
      rw [ContinuousLinearMap.comp_apply, hW_eq, cm1_propIII11_radProj_fderiv_ker hσ hpos]
      exact ⟨1, (one_smul ℝ _).symm⟩
    have hu0 : (α : ℂ) + (β : ℂ) * I = 0 := hinj (hker.trans (map_zero _).symm)
    rw [hu0, map_zero] at hW_eq
    have h20 : x 2 - p_b 2 = 0 := (congrFun hW_eq 2).symm
    have : p_b 2 - x 2 = 0 := by linarith
    rw [this, mul_zero] at hpos; exact lt_irrefl 0 hpos
  · intro hCne
    rw [injective_iff_map_eq_zero]
    intro u hu
    rw [ContinuousLinearMap.comp_apply, cm1_propIII11_radProj_fderiv_ker hσ hpos] at hu
    obtain ⟨t, ht⟩ := hu
    have h0 := hCL u
    rw [ht, dotProduct_smul, smul_eq_mul] at h0
    have ht0 : t = 0 := (mul_eq_zero.mp h0).resolve_right hCne
    rw [ht0, zero_smul] at ht
    exact hLinj (ht.trans (map_zero L).symm)

/-- **2D Sard steep transverse foot**: given two disjoint open thin-slab minimal patches `Sa, Sb`
inside a compact subset `K_all ⊆ M` (`Sa` preconnected, both inside `ball c R` with boundaries on
`sphere c R` and both meeting `ball c (R / 8)`), there exist `m_a ∈ Sa`, `m_b ∈ K_all \ Sa`,
`b' ∈ Sb`, and sign `σ ∈ {1, -1}` such that the steep segment `[Y m_a, Y m_b] ⊆ [Y m_a, Y b']`
stays inside `ball c (R / 2)`, has open segment completely disjoint from `Y '' K_all`, meets
`Y '' closure Sa` only at `m_a`, has slope `> 1 / 11`, and leaves `Sa` transversely at `m_a`. -/
theorem cm1_propIII11_steep_transverse_foot
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (embedded : IsClosedEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {c : Fin 3 → ℝ} {R h_slab : ℝ} (hR : 0 < R) (hhR : h_slab ≤ R / 800)
    {K_all Sa Sb : Set M} (hK_comp : IsCompact K_all)
    (hSa_open : IsOpen Sa) (hSa_conn : IsPreconnected Sa) (hSa_sub : closure Sa ⊆ K_all)
    (hSa_fr : ∀ q ∈ frontier Sa, dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean c) = R)
    (hSa_slab : ∀ q ∈ closure Sa, |Y q 2 - c 2| ≤ h_slab)
    {a₀ : M} (ha₀_mem : a₀ ∈ Sa)
    (ha₀_near : dist (coordinateToEuclidean (Y a₀)) (coordinateToEuclidean c) < R / 16)
    (hSb_open : IsOpen Sb) (hSb_sub : closure Sb ⊆ K_all)
    (hSb_fr : ∀ q ∈ frontier Sb, dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean c) = R)
    (hSb_slab : ∀ q ∈ closure Sb, |Y q 2 - c 2| ≤ h_slab)
    {b₀ : M} (hb₀_mem : b₀ ∈ Sb)
    (hb₀_near : dist (coordinateToEuclidean (Y b₀)) (coordinateToEuclidean c) < R / 16)
    (hdisj : Disjoint Sa Sb) :
    ∃ (a_star m_a m_b b' : M) (σ : ℝ),
      (σ = 1 ∨ σ = -1) ∧
      a_star ∈ connectedComponentIn (Sa ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (coordinateToEuclidean c) (R / 2)) a₀ ∧
      m_a ∈ Sa ∧ m_b ∈ K_all \ Sa ∧
      b' ∈ connectedComponentIn (Sb ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (coordinateToEuclidean c) (R / 2)) b₀ ∧
      dist (coordinateToEuclidean (Y a_star)) (coordinateToEuclidean c) < R / 2 ∧
      dist (coordinateToEuclidean (Y m_a)) (coordinateToEuclidean c) < R / 2 ∧
      dist (coordinateToEuclidean (Y m_b)) (coordinateToEuclidean c) < R / 2 ∧
      dist (coordinateToEuclidean (Y b')) (coordinateToEuclidean c) < R / 2 ∧
      openSegment ℝ (Y m_a) (Y m_b) ⊆ openSegment ℝ (Y a_star) (Y b') ∧
      0 < σ * (Y b' 2 - Y a_star 2) ∧
      ‖spatialGraphProjection 0 1 (Y b' - Y a_star)‖ < 11 * (σ * (Y b' 2 - Y a_star 2)) ∧
      (∀ x ∈ openSegment ℝ (Y m_a) (Y m_b), x ∉ Y '' K_all) ∧
      (∀ m ∈ closure Sa, ∀ t ∈ Icc (0 : ℝ) 1,
        Y m = Y m_a + t • (Y m_b - Y m_a) → m = m_a ∧ t = 0) ∧
      (∀ n_a : 𝔼, TubeUnitNormalAt Y m_a n_a →
        ⟪n_a, coordinateToEuclidean (Y m_b - Y m_a)⟫ ≠ 0) := by
  classical
  let _instLocConn : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace ℂ M
  have contY : Continuous Y := embedded.continuous
  let X : M → 𝔼 := coordinateToEuclidean ∘ Y
  let xc : 𝔼 := coordinateToEuclidean c
  have hXcont : Continuous X := coordinateToEuclidean.continuous.comp contY
  have hSa_comp : IsCompact (closure Sa) := hK_comp.of_isClosed_subset isClosed_closure hSa_sub
  have hSb_comp : IsCompact (closure Sb) := hK_comp.of_isClosed_subset isClosed_closure hSb_sub
  -- Inner connected components `Sa0 ⊆ Sa ∩ ball c (R / 2)` and `Sb0 ⊆ Sb ∩ ball c (R / 2)`.
  let Sa0 : Set M := connectedComponentIn (Sa ∩ X ⁻¹' ball xc (R / 2)) a₀
  let Sb0 : Set M := connectedComponentIn (Sb ∩ X ⁻¹' ball xc (R / 2)) b₀
  have hSa0_open : IsOpen Sa0 := (hSa_open.inter (isOpen_ball.preimage hXcont)).connectedComponentIn
  have hSb0_open : IsOpen Sb0 := (hSb_open.inter (isOpen_ball.preimage hXcont)).connectedComponentIn
  have ha₀_Sa0 : a₀ ∈ Sa0 := mem_connectedComponentIn ⟨ha₀_mem, by
    rw [mem_preimage, mem_ball]; dsimp only [X, xc, Function.comp_apply]; linarith only [ha₀_near, hR]⟩
  have hb₀_Sb0 : b₀ ∈ Sb0 := mem_connectedComponentIn ⟨hb₀_mem, by
    rw [mem_preimage, mem_ball]; dsimp only [X, xc, Function.comp_apply]; linarith only [hb₀_near, hR]⟩
  have hSb0_sub_Sb : Sb0 ⊆ Sb := (connectedComponentIn_subset _ _).trans inter_subset_left
  have hSb0_comp : IsCompact (closure Sb0) := hSb_comp.of_isClosed_subset isClosed_closure (closure_mono hSb0_sub_Sb)
  have hSb0_fr : ∀ q ∈ frontier Sb0, dist (X q) xc = R / 2 := by
    intro q hq
    have hle : dist (X q) xc ≤ R / 2 :=
      closure_minimal ((connectedComponentIn_subset _ _).trans fun m hm =>
        show dist (X m) xc ≤ R / 2 from le_of_lt (mem_ball.mp hm.2))
        (isClosed_le (hXcont.dist continuous_const) continuous_const) hq.1
    refine le_antisymm hle ?_
    by_contra hlt; push Not at hlt
    have hq_clSb : q ∈ closure Sb := closure_mono hSb0_sub_Sb hq.1
    have hq_Sb : q ∈ Sb := by
      by_contra hnot
      have hfr : q ∈ frontier Sb := ⟨hq_clSb, by rwa [hSb_open.interior_eq]⟩
      have hR_eq : dist (X q) xc = R := hSb_fr q hfr
      linarith only [hR_eq, hlt, hR]
    have hq_S : q ∈ Sb ∩ X ⁻¹' ball xc (R / 2) := ⟨hq_Sb, mem_ball.mpr hlt⟩
    have hq_open : IsOpen (connectedComponentIn (Sb ∩ X ⁻¹' ball xc (R / 2)) q) :=
      (hSb_open.inter (isOpen_ball.preimage hXcont)).connectedComponentIn (x := q)
    obtain ⟨y, hy1, hy2⟩ := _root_.mem_closure_iff.mp hq.1 _ hq_open (mem_connectedComponentIn hq_S)
    have hq_Sb0 : q ∈ Sb0 := by
      have h1 := connectedComponentIn_eq hy1
      have h2 := connectedComponentIn_eq hy2
      change q ∈ connectedComponentIn (Sb ∩ X ⁻¹' ball xc (R / 2)) b₀
      rw [← h1.trans h2.symm]; exact mem_connectedComponentIn hq_S
    exact hq.2 (hSb0_open.interior_eq.symm ▸ hq_Sb0)
  -- Step 1: Catenoid steep point `b' ∈ Sb0` from `a₀` (at scale `R / 2`)!
  have ha₀_miss : Y a₀ ∉ Y '' Sb0 := by
    rintro ⟨b, hb, hEq⟩
    exact Set.disjoint_left.mp hdisj ha₀_mem ((embedded.injective hEq) ▸ hSb0_sub_Sb hb)
  obtain ⟨b', hb'_Sb0, hsteep, hz_ne⟩ := cm1_propIII11_catenoid_steep_point contY regular minimal
    (R := R / 2) (by linarith only [hR]) (by linarith only [hhR])
    hSb0_open hSb0_comp hSb0_fr (fun q hq => hSb_slab q (closure_mono hSb0_sub_Sb hq))
    ⟨b₀, hb₀_Sb0, by linarith only [hb₀_near]⟩
    (by linarith only [ha₀_near])
    (hSa_slab a₀ (subset_closure ha₀_mem)) ha₀_miss
  have hb'_mem : b' ∈ Sb := hSb0_sub_Sb hb'_Sb0
  let p_b : Fin 3 → ℝ := Y b'
  have hpb_near : dist (X b') xc < 3 * R / 16 := by
    have hdz : |Y b' 2 - Y a₀ 2| ≤ 2 * h_slab := by
      have h1 := hSb_slab b' (subset_closure hb'_mem)
      have h2 := hSa_slab a₀ (subset_closure ha₀_mem)
      rw [abs_le] at h1 h2 ⊢; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]
    have hsq : dist (X b') (X a₀) ^ 2 = catenoidSpatialRadius (Y b' - Y a₀) ^ 2 + (Y b' 2 - Y a₀ 2) ^ 2 := by
      dsimp only [X, Function.comp_apply]
      rw [cm1_propIII11_dist_sq_eq_dot, cm1_propIII11_dot_eq_rad_sq_add_z_sq]; rfl
    have hrad_sq : catenoidSpatialRadius (Y b' - Y a₀) ^ 2 ≤ (10 * |Y b' 2 - Y a₀ 2|) ^ 2 :=
      sq_le_sq' (by linarith [show 0 ≤ catenoidSpatialRadius (Y b' - Y a₀) from norm_nonneg _, abs_nonneg (Y b' 2 - Y a₀ 2)]) hsteep
    have hba : dist (X b') (X a₀) ≤ 11 * |Y b' 2 - Y a₀ 2| := by
      have h1 : dist (X b') (X a₀) ^ 2 ≤ (11 * |Y b' 2 - Y a₀ 2|) ^ 2 := by
        rw [hsq, ← sq_abs (Y b' 2 - Y a₀ 2)]; nlinarith only [hrad_sq, sq_nonneg (|Y b' 2 - Y a₀ 2|)]
      have hnn1 : 0 ≤ dist (X b') (X a₀) := dist_nonneg
      have hnn2 : 0 ≤ 11 * |Y b' 2 - Y a₀ 2| := by positivity
      nlinarith only [h1, hnn1, hnn2]
    have ha0' : dist (X a₀) xc < R / 16 := ha₀_near
    have htri := dist_triangle (X b') (X a₀) xc
    linarith only [htri, hba, hdz, hhR, ha0', hR]
  -- Step 2: Steep open cone `Cone_steep` and radial projection `Ψ_rad`.
  let σ : ℝ := if Y a₀ 2 < p_b 2 then 1 else -1
  have hσ : σ = 1 ∨ σ = -1 := by dsimp only [σ]; split_ifs <;> simp
  let Cone_steep : Set (Fin 3 → ℝ) :=
    {x | 0 < σ * (p_b 2 - x 2) ∧ ‖spatialGraphProjection 0 1 (p_b - x)‖ < 11 * (σ * (p_b 2 - x 2))}
  have hCone_open : IsOpen Cone_steep := by
    have h1 : Continuous (fun x : Fin 3 → ℝ => σ * (p_b 2 - x 2)) :=
      continuous_const.mul (continuous_const.sub (continuous_apply 2))
    have h2 : Continuous (fun x : Fin 3 → ℝ => ‖spatialGraphProjection 0 1 (p_b - x)‖) :=
      ((spatialGraphProjection 0 1).continuous.comp (continuous_const.sub continuous_id)).norm
    exact (isOpen_lt continuous_const h1).inter (isOpen_lt h2 (continuous_const.mul h1))
  have ha₀_Cone : Y a₀ ∈ Cone_steep := by
    have hpos : 0 < σ * (p_b 2 - Y a₀ 2) := by
      dsimp only [σ]; split_ifs with hlt
      · linarith only [hlt]
      · have hgt : p_b 2 < Y a₀ 2 := lt_of_le_of_ne (not_lt.mp hlt) hz_ne
        linarith only [hgt]
    have habs : |p_b 2 - Y a₀ 2| = σ * (p_b 2 - Y a₀ 2) := by
      dsimp only [σ]; split_ifs with hlt
      · rw [abs_of_pos (by linarith only [hlt])]; ring
      · rw [abs_of_neg (by have hgt := lt_of_le_of_ne (not_lt.mp hlt) hz_ne; linarith only [hgt])]; ring
    exact ⟨hpos, by rw [← habs]; linarith only [hsteep, hpos, habs]⟩
  let O_cone : Set M := (Y ⁻¹' Cone_steep ∩ X ⁻¹' ball xc (R / 4)) ∩ Sa0
  have hOcone_open : IsOpen O_cone :=
    ((hCone_open.preimage contY).inter (isOpen_ball.preimage hXcont)).inter hSa0_open
  have ha₀_Ocone : a₀ ∈ O_cone := ⟨⟨ha₀_Cone, by
    rw [mem_preimage, mem_ball]; have ha0' : dist (X a₀) xc < R / 16 := ha₀_near; linarith only [ha0', hR]⟩, ha₀_Sa0⟩
  -- Step 3: Minimal-cone lemma gives a transverse point `a₁ ∈ Sa ∩ O_cone`, hence an open ball in `Ψ_rad '' (Sa ∩ O_cone)`!
  have hsteep_rev : ‖spatialGraphProjection 0 1 (Y a₀ - p_b)‖ ≤ 10 * |Y a₀ 2 - p_b 2| := by
    rw [show Y a₀ - p_b = -(p_b - Y a₀) by simp, map_neg, norm_neg, abs_sub_comm]
    exact hsteep
  obtain ⟨a₁, ha₁_mem, ha₁_transv⟩ := cm1_propIII11_minimal_cone_not_steep_slab contY regular minimal hR (by linarith only [hhR, hR])
    hSa_open hSa_conn hSa_comp hSa_fr hSa_slab ha₀_mem (by linarith only [ha₀_near, hR])
    (hSb_slab b' (subset_closure hb'_mem))
    hsteep_rev hz_ne.symm hOcone_open ha₀_Ocone
  let Ψ_rad : (Fin 3 → ℝ) → ℂ := cm1_propIII11_radProj p_b σ
  let e₁ := chartAt ℂ a₁
  have ha₁_src : a₁ ∈ e₁.source := mem_chart_source ℂ a₁
  have ha₁_tgt : e₁ a₁ ∈ e₁.target := e₁.map_source ha₁_src
  let Φ₁ : ℂ → ℂ := Ψ_rad ∘ (Y ∘ e₁.symm)
  have hΦ₁_sm : ContDiffAt ℝ ∞ Φ₁ (e₁ a₁) := by
    have hY_sm := (regular a₁ (e₁ a₁) ha₁_tgt).1
    have hrad_sm : ContDiffAt ℝ ∞ Ψ_rad ((Y ∘ e₁.symm) (e₁ a₁)) := by
      have hEq : (Y ∘ e₁.symm) (e₁ a₁) = Y a₁ := congrArg Y (e₁.left_inv ha₁_src)
      rw [hEq]; exact cm1_propIII11_radProj_contDiffAt ha₁_mem.2.1.1.1
    exact hrad_sm.comp (e₁ a₁) hY_sm
  have hΦ₁_inj : Injective (fderiv ℝ Φ₁ (e₁ a₁)) := by
    have hY_sm := (regular a₁ (e₁ a₁) ha₁_tgt).1
    have hY_inj := (regular a₁ (e₁ a₁) ha₁_tgt).2
    have hEq : (Y ∘ e₁.symm) (e₁ a₁) = Y a₁ := congrArg Y (e₁.left_inv ha₁_src)
    have hrad_d : DifferentiableAt ℝ Ψ_rad ((Y ∘ e₁.symm) (e₁ a₁)) :=
      (cm1_propIII11_radProj_contDiffAt (hEq.symm ▸ ha₁_mem.2.1.1.1)).differentiableAt (by simp)
    rw [show fderiv ℝ Φ₁ (e₁ a₁) = (fderiv ℝ Ψ_rad (Y a₁)).comp (fderiv ℝ (Y ∘ e₁.symm) (e₁ a₁)) from by
      rw [← hEq]; exact fderiv_comp (e₁ a₁) hrad_d (hY_sm.differentiableAt (by simp))]
    rw [cm1_propIII11_radProj_comp_inj_iff hσ ha₁_mem.2.1.1.1 hY_inj]
    intro hCdot
    have hn_t := tubeUnitNormalAt_chart (regular a₁) ha₁_src
    have hne := ha₁_transv _ hn_t
    apply hne
    dsimp only [euclideanUnitChartNormal]
    rw [inner_smul_left, RCLike.conj_to_real, cm1_propIII11_dot_eq_inner]
    change _ * ((fderiv ℝ (Y ∘ e₁.symm) (e₁ a₁) 1 ⨯₃ fderiv ℝ (Y ∘ e₁.symm) (e₁ a₁) I) ⬝ᵥ (Y a₁ - p_b)) = 0
    rw [hCdot, mul_zero]
  have hΦ₁_bij : Bijective (fderiv ℝ Φ₁ (e₁ a₁)) :=
    ⟨hΦ₁_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl
      (f := (fderiv ℝ Φ₁ (e₁ a₁)).toLinearMap)).mp hΦ₁_inj⟩
  let A₁ : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofBijective (fderiv ℝ Φ₁ (e₁ a₁)).toLinearMap hΦ₁_bij).toContinuousLinearEquiv
  have hΦ₁_strict : HasStrictFDerivAt Φ₁ A₁.toContinuousLinearMap (e₁ a₁) := hΦ₁_sm.hasStrictFDerivAt (by simp)
  let hloc₁ := hΦ₁_strict.toOpenPartialHomeomorph Φ₁
  have hloc₁_src : e₁ a₁ ∈ hloc₁.source := hΦ₁_strict.mem_toOpenPartialHomeomorph_source
  let V₁ : Set ℂ := hloc₁.source ∩ e₁.target ∩ e₁.symm ⁻¹' (Sa ∩ O_cone)
  have hV₁_open : IsOpen V₁ := by
    have hpre := e₁.continuousOn_symm.isOpen_inter_preimage e₁.open_target (hSa_open.inter hOcone_open)
    have hEq : V₁ = hloc₁.source ∩ (e₁.target ∩ e₁.symm ⁻¹' (Sa ∩ O_cone)) := by ext z; simp [V₁, and_assoc]
    rw [hEq]; exact hloc₁.open_source.inter hpre
  have ha₁_V₁ : e₁ a₁ ∈ V₁ := ⟨⟨hloc₁_src, ha₁_tgt⟩, by show e₁.symm (e₁ a₁) ∈ Sa ∩ O_cone; rw [e₁.left_inv ha₁_src]; exact ha₁_mem⟩
  let W₁ : Set ℂ := hloc₁.target ∩ hloc₁.symm ⁻¹' V₁
  have hW₁_open : IsOpen W₁ := hloc₁.continuousOn_symm.isOpen_inter_preimage hloc₁.open_target hV₁_open
  let w₁ : ℂ := Ψ_rad (Y a₁)
  have hw₁_eq : hloc₁ (e₁ a₁) = w₁ := by
    change Ψ_rad (Y (e₁.symm (e₁ a₁))) = Ψ_rad (Y a₁); rw [e₁.left_inv ha₁_src]
  have hw₁_W₁ : w₁ ∈ W₁ := ⟨hw₁_eq ▸ hloc₁.map_source hloc₁_src, by
    show hloc₁.symm w₁ ∈ V₁; rw [← hw₁_eq, hloc₁.left_inv hloc₁_src]; exact ha₁_V₁⟩
  obtain ⟨ρ₁, hρ₁_pos, hρ₁_sub⟩ := Metric.isOpen_iff.mp hW₁_open w₁ hw₁_W₁
  have hball_img : ∀ w ∈ ball w₁ ρ₁, ∃ m ∈ Sa ∩ O_cone, Ψ_rad (Y m) = w := fun w hw => by
    have hwW := hρ₁_sub hw
    let z := hloc₁.symm w
    refine ⟨e₁.symm z, hwW.2.2, ?_⟩
    change hloc₁ (hloc₁.symm w) = w
    exact hloc₁.right_inv hwW.1
  -- Step 4: 2D Sard over a finite chart cover of compact `closure Sa` → regular value `w_star ∈ ball w₁ ρ₁`!
  obtain ⟨F_cov, hF_cov⟩ := hSa_comp.elim_finite_subcover (fun q : M => (chartAt ℂ q).source)
    (fun q => (chartAt ℂ q).open_source) (fun q _ => mem_iUnion.mpr ⟨q, mem_chart_source ℂ q⟩)
  let CritSet : M → Set ℂ := fun q =>
    {z ∈ (chartAt ℂ q).target | (chartAt ℂ q).symm z ∈ Sa ∧ Y ((chartAt ℂ q).symm z) ∈ Cone_steep ∧
      planeRealJacobian (fderiv ℝ (Ψ_rad ∘ (Y ∘ (chartAt ℂ q).symm)) z) = 0}
  let CritVal : Set ℂ := ⋃ q ∈ F_cov, (Ψ_rad ∘ (Y ∘ (chartAt ℂ q).symm)) '' CritSet q
  have hCrit_null : volume CritVal = 0 := by
    refine measure_biUnion_null_iff (Finset.countable_toSet F_cov) |>.mpr fun q _ => ?_
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f' := fun z => fderiv ℝ (Ψ_rad ∘ (Y ∘ (chartAt ℂ q).symm)) z)
    · intro z hz
      have hY_d := ((regular q z hz.1).1).differentiableAt (by simp)
      have hrad_d := (cm1_propIII11_radProj_contDiffAt hz.2.2.1.1).differentiableAt (by simp)
      exact (hrad_d.comp z hY_d).hasFDerivAt.hasFDerivWithinAt
    · intro z hz
      rw [complex_real_det_eq]
      exact hz.2.2.2
  have hex_reg : ∃ w_star ∈ ball w₁ ρ₁, w_star ∉ CritVal := by
    by_contra hno; push Not at hno
    exact (measure_ball_pos volume w₁ hρ₁_pos).ne' (measure_mono_null hno hCrit_null)
  obtain ⟨w_star, hw_star_ball, hw_star_reg⟩ := hex_reg
  obtain ⟨a_star, ha_star_mem, ha_star_val⟩ := hball_img w_star hw_star_ball
  -- Step 5: Walk along steep segment `L(t) = (1 - t) • Y a_star + t • p_b` (`t ∈ [0, 1]`)!
  let L : ℝ → Fin 3 → ℝ := fun t => (1 - t) • Y a_star + t • p_b
  have hL_cont : Continuous L :=
    ((continuous_const.sub continuous_id).smul continuous_const).add (continuous_id.smul continuous_const)
  have hL_sub_pb : ∀ t : ℝ, L t - p_b = (1 - t) • (Y a_star - p_b) := fun t => by
    ext j; simp only [L, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hL_cone : ∀ t ∈ Ico (0 : ℝ) 1, L t ∈ Cone_steep ∧ Ψ_rad (L t) = w_star := by
    intro t ht
    have h1mt : 0 < 1 - t := sub_pos.mpr ht.2
    have hdz : σ * (p_b 2 - L t 2) = (1 - t) * (σ * (p_b 2 - Y a_star 2)) := by
      have hsub := congrFun (hL_sub_pb t) 2
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hsub
      have h1 : p_b 2 - L t 2 = (1 - t) * (p_b 2 - Y a_star 2) := by linarith only [hsub]
      rw [h1]; ring
    have hrad : ‖spatialGraphProjection 0 1 (p_b - L t)‖ =
        (1 - t) * ‖spatialGraphProjection 0 1 (p_b - Y a_star)‖ := by
      have h1 : p_b - L t = (1 - t) • (p_b - Y a_star) := by
        rw [← neg_sub (L t) p_b, hL_sub_pb t, ← smul_neg, neg_sub]
      rw [h1, map_smul, norm_smul, Real.norm_of_nonneg h1mt.le]
    refine ⟨⟨by rw [hdz]; exact mul_pos h1mt ha_star_mem.2.1.1.1,
      by rw [hrad, hdz]; nlinarith only [h1mt, ha_star_mem.2.1.1.2]⟩, ?_⟩
    dsimp only [Ψ_rad, cm1_propIII11_radProj]
    rw [hdz, hL_sub_pb t, map_smul, smul_smul, mul_inv, mul_comm (1 - t)⁻¹, mul_assoc,
      inv_mul_cancel₀ h1mt.ne', mul_one]
    exact ha_star_val
  have hL_ball : ∀ t ∈ Icc (0 : ℝ) 1, dist (coordinateToEuclidean (L t)) xc < R / 4 := fun t ht => by
    have hmem : coordinateToEuclidean (L t) ∈ ball xc (R / 4) := by
      have hconv := (convex_ball xc (R / 4))
      have h1 : coordinateToEuclidean (Y a_star) ∈ ball xc (R / 4) := ha_star_mem.2.1.2
      have h2 : coordinateToEuclidean p_b ∈ ball xc (R / 4) := by
        rw [mem_ball]; change dist (X b') xc < R / 4; linarith only [hpb_near, hR]
      have hEq : coordinateToEuclidean (L t) = (1 - t) • coordinateToEuclidean (Y a_star) + t • coordinateToEuclidean p_b := by
        dsimp only [L]; rw [map_add, map_smul, map_smul]
      rw [hEq]
      exact hconv h1 h2 (sub_nonneg.mpr ht.2) ht.1 (by ring)
    exact mem_ball.mp hmem
  -- Last hit `t_a = sSup {t ∈ [0, 1] | L t ∈ Y '' closure Sa}`!
  let T_a : Set ℝ := Icc (0 : ℝ) 1 ∩ L ⁻¹' (Y '' closure Sa)
  have hTa_cl : IsClosed T_a := isClosed_Icc.inter ((hSa_comp.image contY).isClosed.preimage hL_cont)
  have hTa_ne : T_a.Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩, ⟨a_star, subset_closure ha_star_mem.1, by simp [L]⟩⟩
  have hTa_bdd : BddAbove T_a := ⟨1, fun _ ht => ht.1.2⟩
  let t_a : ℝ := sSup T_a
  have hta_mem : t_a ∈ T_a := hTa_cl.csSup_mem hTa_ne hTa_bdd
  have hta_lt1 : t_a < 1 := by
    refine lt_of_le_of_ne hta_mem.1.2 fun hEq => ?_
    obtain ⟨m, hm_cl, hm_eq⟩ := hta_mem.2
    rw [hEq] at hm_eq
    have hL1 : L 1 = Y b' := by simp [L, p_b]
    rw [hL1] at hm_eq
    have hmb : m = b' := embedded.injective hm_eq
    rw [hmb] at hm_cl
    have hnot_Sa : b' ∉ Sa := fun h => Set.disjoint_left.mp hdisj h hb'_mem
    have hfr : b' ∈ frontier Sa := ⟨hm_cl, by rwa [hSa_open.interior_eq]⟩
    have hR_eq : dist (X b') xc = R := hSa_fr b' hfr
    linarith only [hR_eq, hpb_near, hR]
  obtain ⟨m_a, hma_cl, hma_eq⟩ := hta_mem.2
  have hma_mem : m_a ∈ Sa := by
    by_contra hnot
    have hfr : m_a ∈ frontier Sa := ⟨hma_cl, by rwa [hSa_open.interior_eq]⟩
    have hR_eq : dist (X m_a) xc = R := hSa_fr m_a hfr
    have hlt := hL_ball t_a hta_mem.1
    rw [← hma_eq] at hlt
    change dist (X m_a) xc < R / 4 at hlt
    linarith only [hR_eq, hlt, hR]
  -- First hit after `t_a` on `K_all \ Sa`!
  have hKdiff_comp : IsCompact (K_all \ Sa) := hK_comp.diff hSa_open
  let T_other : Set ℝ := Icc t_a 1 ∩ L ⁻¹' (Y '' (K_all \ Sa))
  have hToth_cl : IsClosed T_other := isClosed_Icc.inter ((hKdiff_comp.image contY).isClosed.preimage hL_cont)
  have hToth_ne : T_other.Nonempty := ⟨1, ⟨hta_mem.1.2, le_rfl⟩,
    ⟨b', ⟨hSb_sub (subset_closure hb'_mem), fun h => Set.disjoint_left.mp hdisj h hb'_mem⟩, by simp [L, p_b]⟩⟩
  have hToth_bdd : BddBelow T_other := ⟨t_a, fun _ ht => ht.1.1⟩
  let t_b : ℝ := sInf T_other
  have htb_mem : t_b ∈ T_other := hToth_cl.csInf_mem hToth_ne hToth_bdd
  have hta_lt_tb : t_a < t_b := by
    refine lt_of_le_of_ne htb_mem.1.1 fun hEq => ?_
    obtain ⟨m, hm_diff, hm_eq⟩ := htb_mem.2
    rw [← hEq, ← hma_eq] at hm_eq
    exact hm_diff.2 ((embedded.injective hm_eq) ▸ hma_mem)
  obtain ⟨m_b, hmb_diff, hmb_eq⟩ := htb_mem.2
  have htb_Icc : t_b ∈ Icc (0 : ℝ) 1 := ⟨hta_mem.1.1.trans hta_lt_tb.le, htb_mem.1.2⟩
  -- Key proportionality `Y m_b - Y m_a = μ • (p_b - Y m_a)` with `μ = (t_b - t_a) / (1 - t_a) ∈ (0, 1]`!
  let μ : ℝ := (t_b - t_a) / (1 - t_a)
  have hμ_pos : 0 < μ := div_pos (sub_pos.mpr hta_lt_tb) (sub_pos.mpr hta_lt1)
  have hμ_le1 : μ ≤ 1 := (div_le_one (sub_pos.mpr hta_lt1)).mpr (by linarith only [htb_mem.1.2])
  have hL_diff : ∀ s : ℝ, L (t_a + s * (t_b - t_a)) = Y m_a + s • (Y m_b - Y m_a) := fun s => by
    rw [hma_eq, hmb_eq]
    ext j; simp only [L, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hmb_prop : Y m_b - Y m_a = μ • (p_b - Y m_a) := by
    rw [hma_eq, hmb_eq]
    ext j; simp only [L, μ, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hne : 1 - t_a ≠ 0 := (sub_pos.mpr hta_lt1).ne'
    field_simp [hne]; ring
  have hma_cone := hL_cone t_a ⟨hta_mem.1.1, hta_lt1⟩
  rw [← hma_eq] at hma_cone
  -- Transversality at `m_a` from `w_star ∉ CritVal`!
  have htransv_pb : ∀ n_a : 𝔼, TubeUnitNormalAt Y m_a n_a → ⟪n_a, coordinateToEuclidean (Y m_a - p_b)⟫ ≠ 0 := by
    obtain ⟨q, hqF, hma_qsrc⟩ := mem_iUnion₂.mp (hF_cov (subset_closure hma_mem))
    let eq := chartAt ℂ q
    have hma_qtgt : eq m_a ∈ eq.target := eq.map_source hma_qsrc
    have hJ_ne : planeRealJacobian (fderiv ℝ (Ψ_rad ∘ (Y ∘ eq.symm)) (eq m_a)) ≠ 0 := by
      intro hJ0
      apply hw_star_reg
      refine mem_iUnion₂.mpr ⟨q, hqF, eq m_a, ⟨hma_qtgt, ?_, ?_, hJ0⟩, ?_⟩
      · dsimp only [eq]; rw [(chartAt ℂ q).left_inv hma_qsrc]; exact hma_mem
      · dsimp only [eq]; rw [(chartAt ℂ q).left_inv hma_qsrc]; exact hma_cone.1
      · change Ψ_rad (Y (eq.symm (eq m_a))) = w_star
        rw [eq.left_inv hma_qsrc]; exact hma_cone.2
    have hcomp_inj : Injective (fderiv ℝ (Ψ_rad ∘ (Y ∘ eq.symm)) (eq m_a)) :=
      tube_twin_injective_of_jacobian hJ_ne
    have hY_sm := (regular q (eq m_a) hma_qtgt).1
    have hY_inj := (regular q (eq m_a) hma_qtgt).2
    have hYeq : (Y ∘ eq.symm) (eq m_a) = Y m_a := congrArg Y (eq.left_inv hma_qsrc)
    have hrad_d : DifferentiableAt ℝ Ψ_rad ((Y ∘ eq.symm) (eq m_a)) :=
      (cm1_propIII11_radProj_contDiffAt (hYeq.symm ▸ hma_cone.1.1)).differentiableAt (by simp)
    rw [show fderiv ℝ (Ψ_rad ∘ (Y ∘ eq.symm)) (eq m_a) =
        (fderiv ℝ Ψ_rad (Y m_a)).comp (fderiv ℝ (Y ∘ eq.symm) (eq m_a)) from by
      rw [← hYeq]; exact fderiv_comp (eq m_a) hrad_d (hY_sm.differentiableAt (by simp))] at hcomp_inj
    have hCne := (cm1_propIII11_radProj_comp_inj_iff hσ hma_cone.1.1 hY_inj).mp hcomp_inj
    intro n_a hn_a h0
    apply hCne
    rcases tubeUnitNormalAt_eq (regular q) hma_qsrc hn_a with rfl | rfl
    · dsimp only [euclideanUnitChartNormal] at h0
      rw [inner_smul_left, RCLike.conj_to_real, cm1_propIII11_dot_eq_inner] at h0
      have hcn : ‖coordinateToEuclidean (surfaceTangentCross (Y ∘ eq.symm) (eq m_a))‖ ≠ 0 := by
        intro hz
        have hcr0 : surfaceTangentCross (Y ∘ eq.symm) (eq m_a) = 0 :=
          tube_coordinate_injective (by rw [map_zero]; exact norm_eq_zero.mp hz)
        exact surfaceTangentCross_ne_zero_of_injective hY_inj hcr0
      exact (mul_eq_zero.mp h0).resolve_left (inv_ne_zero hcn)
    · rw [inner_neg_left, neg_eq_zero] at h0
      dsimp only [euclideanUnitChartNormal] at h0
      rw [inner_smul_left, RCLike.conj_to_real, cm1_propIII11_dot_eq_inner] at h0
      have hcn : ‖coordinateToEuclidean (surfaceTangentCross (Y ∘ eq.symm) (eq m_a))‖ ≠ 0 := by
        intro hz
        have hcr0 : surfaceTangentCross (Y ∘ eq.symm) (eq m_a) = 0 :=
          tube_coordinate_injective (by rw [map_zero]; exact norm_eq_zero.mp hz)
        exact surfaceTangentCross_ne_zero_of_injective hY_inj hcr0
      exact (mul_eq_zero.mp h0).resolve_left (inv_ne_zero hcn)
  -- Assemble ALL conclusions cleanly!
  have hopen_miss : ∀ t ∈ Ioo t_a t_b, L t ∉ Y '' K_all := by
    intro t ht ⟨m, hmK, hmEq⟩
    by_cases hmA : m ∈ Sa
    · have htTa : t ∈ T_a := ⟨⟨hta_mem.1.1.trans ht.1.le, ht.2.le.trans htb_mem.1.2⟩,
        ⟨m, subset_closure hmA, hmEq⟩⟩
      exact (not_le_of_gt ht.1) (le_csSup hTa_bdd htTa)
    · have htTo : t ∈ T_other := ⟨⟨ht.1.le, ht.2.le.trans htb_mem.1.2⟩, ⟨m, ⟨hmK, hmA⟩, hmEq⟩⟩
      exact (not_le_of_gt ht.2) (csInf_le hToth_bdd htTo)
  refine ⟨a_star, m_a, m_b, b', σ, hσ, ha_star_mem.2.2, hma_mem, hmb_diff, hb'_Sb0,
    (by have h : dist (coordinateToEuclidean (Y a_star)) (coordinateToEuclidean c) < R / 4 := mem_ball.mp ha_star_mem.2.1.2
        linarith only [h, hR]),
    (by have h := hL_ball t_a hta_mem.1; rw [← hma_eq] at h; dsimp only [xc] at h; linarith only [h, hR]),
    (by have h := hL_ball t_b htb_Icc; rw [← hmb_eq] at h; dsimp only [xc] at h; linarith only [h, hR]),
    (by have h : dist (coordinateToEuclidean (Y b')) (coordinateToEuclidean c) < 3 * R / 16 := hpb_near
        linarith only [h, hR]),
    ?_, ha_star_mem.2.1.1.1, ha_star_mem.2.1.1.2, ?_, ?_, ?_⟩
  · -- `openSegment ℝ (Y m_a) (Y m_b) ⊆ openSegment ℝ (Y a_star) (Y b')`
    intro x hx
    rw [openSegment_eq_image'] at hx
    obtain ⟨s, hs, rfl⟩ := hx
    dsimp only
    rw [← hL_diff s, openSegment_eq_image]
    let u : ℝ := t_a + s * (t_b - t_a)
    refine ⟨u, ⟨by nlinarith only [hta_mem.1.1, hs.1, hta_lt_tb],
      by nlinarith only [htb_mem.1.2, hs.2, hta_lt_tb]⟩, rfl⟩
  · -- `∀ x ∈ openSegment ℝ (Y m_a) (Y m_b), x ∉ Y '' K_all`
    intro x hx
    rw [openSegment_eq_image'] at hx
    obtain ⟨s, hs, rfl⟩ := hx
    dsimp only
    rw [← hL_diff s]
    exact hopen_miss (t_a + s * (t_b - t_a)) ⟨by nlinarith only [hs.1, hta_lt_tb], by nlinarith only [hs.2, hta_lt_tb]⟩
  · -- `only` on `closure Sa`
    intro m hm_cl s hs hEq
    rw [← hL_diff s] at hEq
    rcases hs.1.eq_or_lt with rfl | hs_pos
    · rw [zero_mul, add_zero, ← hma_eq] at hEq
      exact ⟨embedded.injective hEq, rfl⟩
    · rcases hs.2.eq_or_lt with rfl | hs_lt1
      · rw [one_mul, add_sub_cancel, ← hmb_eq] at hEq
        have hmb_eq_m : m = m_b := embedded.injective hEq
        rw [hmb_eq_m] at hm_cl
        have hfr : m_b ∈ frontier Sa := ⟨hm_cl, by rw [hSa_open.interior_eq]; exact hmb_diff.2⟩
        have hR_eq : dist (X m_b) xc = R := hSa_fr m_b hfr
        have hlt := hL_ball t_b htb_Icc; rw [← hmb_eq] at hlt
        change dist (X m_b) xc < R / 4 at hlt
        linarith only [hR_eq, hlt, hR]
      · exfalso
        exact hopen_miss (t_a + s * (t_b - t_a))
          ⟨by nlinarith only [hs_pos, hta_lt_tb], by nlinarith only [hs_lt1, hta_lt_tb]⟩
          ⟨m, hSa_sub hm_cl, hEq⟩
  · -- Transversality `⟪n_a, coordinateToEuclidean (Y m_b - Y m_a)⟫ ≠ 0`
    intro n_a hn_a h0
    apply htransv_pb n_a hn_a
    have hvec : Y m_b - Y m_a = (-μ) • (Y m_a - p_b) := by
      rw [hmb_prop, ← neg_sub (Y m_a) p_b, smul_neg, neg_smul]
    rw [hvec, map_smul, inner_smul_right] at h0
    exact (mul_eq_zero.mp h0).resolve_left (neg_ne_zero.mpr hμ_pos.ne')

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_propIII11_catenoid_steep_point
#print axioms TwoAxisHelicoid.cm1_propIII11_minimal_cone_not_steep_slab
#print axioms TwoAxisHelicoid.cm1_propIII11_steep_transverse_foot
