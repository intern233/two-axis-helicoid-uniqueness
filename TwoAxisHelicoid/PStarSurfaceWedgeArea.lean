import TwoAxisHelicoid.PStarSurfaceWedgeChi
import TwoAxisHelicoid.PStarSurfaceWedgeEdge

/-!
# Surface Bridge Module 3B-5: Polar Wedge Upper Area Bound (`pstar_surface_wedge_area_upper_bound`)

Chains:
1. `pstar_surface_two_radial_rays` (`TwoAxisHelicoid.PStarSurfaceWedgeRays`),
2. `pstar_surface_wedge_open_containment` (`TwoAxisHelicoid.PStarSurfaceWedgeCutoff`),
3. `pstar_polar_core_in_bounds` (`TwoAxisHelicoid.PStarSurfacePolarWedge`),
4. `pstar_surface_wedge_lateral_cutoff` (`TwoAxisHelicoid.PStarSurfaceWedgeChi`),
5. `pstar_surface_wedge_edge_setup` (`TwoAxisHelicoid.PStarSurfaceWedgeEdge`),
6. `pstar_surface_lemma_D` (`TwoAxisHelicoid.PStarSurfaceLemmaD`),
7. `pstar_polar_wedge_area_bound` (`TwoAxisHelicoid.PStarSurfacePolarWedge`),

to prove the uniform logarithmic polar-wedge upper area bound
```
Area_{V₀}(G_SC) ≤ ENNReal.ofReal (t ^ 2 * (pstarWedgeAreaConst N ε C₁ C₁bar +
    pstarWedgeAreaSlope N ε C₁ C₁bar * Real.log (t / s)))
```
with constants strictly independent of `s`, `t`, `M`, `Y`, `V`, `g`, `oh`, and `G_SC`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
section PStarSurfaceWedgeArea

open Set Function Bundle Manifold Complex Filter Metric MeasureTheory Topology Matrix
  InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
  DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis
open scoped Manifold ContDiff Topology ENNReal Matrix RealInnerProductSpace Classical

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- Uniform constant term `C_UB_const(N, ε, C₁, C₁bar)` in the polar wedge area upper bound. -/
def pstarWedgeAreaConst (N : ℕ) (ε C₁ C₁bar : ℝ) : ℝ :=
  let R_core := pstarWedgeRin N ε C₁ + 3
  let C_st := pstarPolarSturmConst (2 * C₁ * R_core)
  let C_A_in := C_st * R_core ^ 2
  let K_in := 4 * C₁ ^ 2 * R_core ^ 2 * C_st
  let N_cov := pstarWedgeEdgeCoverCount N ε C₁ C₁bar
  2 * Real.pi + 1 + 2 * pstarPolarRadialGradConst ^ 2 * C_A_in + K_in +
    4 * pstarLemmaDEnergyConst C₁bar N_cov + 8 * pstarSmoothTransBound ^ 2 * C_A_in +
    pstarLemmaDCurvConst C₁bar N_cov

/-- Uniform logarithmic slope `C_UB_slope(N, ε, C₁, C₁bar)` in the polar wedge area upper bound. -/
def pstarWedgeAreaSlope (N : ℕ) (ε C₁ C₁bar : ℝ) : ℝ :=
  let N_cov := pstarWedgeEdgeCoverCount N ε C₁ C₁bar
  4 * pstarLemmaDEnergySlope C₁bar N_cov + 4 * pstarWedgeChiEnergySlope +
    pstarLemmaDCurvSlope C₁bar N_cov + pstarWedgeChiCurvSlope N

theorem pstarWedgeAreaSlope_nonneg (N : ℕ) (ε C₁ C₁bar : ℝ) :
    0 ≤ pstarWedgeAreaSlope N ε C₁ C₁bar := by
  unfold pstarWedgeAreaSlope pstarLemmaDEnergySlope pstarLemmaDCurvSlope
  have h1 := pstarWedgeChiEnergySlope_nonneg
  have h2 := pstarWedgeChiCurvSlope_nonneg N
  have h3 := pstarSingleBumpEnergyConst_pos
  have h4 := pstarUnitSturmConst_pos
  positivity

/-- **Polar Wedge Upper Area Bound (`pstar_surface_wedge_area_upper_bound`):**
Every connected nonempty `G_SC ⊆ (oh.SigmaMinus \ oh.Ehat) ∩ {R_in * s < d(yV, ·) < t / 2}`
satisfies
`Area_{V₀}(G_SC) ≤ ENNReal.ofReal (t ^ 2 * (pstarWedgeAreaConst N ε C₁ C₁bar + pstarWedgeAreaSlope N ε C₁ C₁bar * Real.log (t / s)))`. -/
theorem pstar_surface_wedge_area_upper_bound
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀)
    {y : M} {s R_loc t : ℝ} {N : ℕ} {ε C₁ C₂ C₃ C₁bar : ℝ}
    (hN : 2 * utsGrowthSheets + 24 ≤ (N : ℝ))
    (hε0 : 0 < ε) (hε1000 : ε ≤ 1 / 1000)
    (htiny : ε ^ 2 * utsMgTinyConstant ≤ 1 / 2)
    (hNε : 2 * Real.pi * (N : ℝ) * ε ≤ 1 / 100)
    (hC₁ : 1 ≤ C₁) (hC₂ : 8 ≤ C₂) (hC₁bar : 1 ≤ C₁bar)
    (hC₁bar_core : (pstarWedgeRin N ε C₁ + 1) * C₁ ≤ C₁bar)
    (hp : ThinSlabPairIII11 d C₁ (pstarWedgeR1 N ε C₁) y s)
    (hRloc_ball : dist (coordinateToEuclidean (Y y)) 0 + R_loc < 2 * r)
    (ht_lo : pstarWedgeTMin N ε C₁ * s ≤ t)
    (hRloc_hi : pstarWedgeRlocFac N ε * C₂ * t < R_loc)
    (g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃)
    (oh : ThinSlabOtherHalfData d g)
    {V₀ : Type} [TopologicalSpace V₀] [T2Space V₀] [ChartedSpace ℂ V₀]
    [IsManifold 𝓘(ℝ,ℂ) ∞ V₀] [IsManifold 𝓘(ℂ,ℂ) ω V₀]
    [SigmaCompactSpace V₀] [PreconnectedSpace V₀]
    [T2Space (TangentBundle 𝓘(ℝ,ℂ) V₀)]
    (V₀_homeo : V₀ ≃ₜ ℂ)
    (g_m : SmoothRiemannianMetric 𝓘(ℝ,ℂ) V₀)
    (ιV : V₀ → M) (yV : V₀) (hιV_y : ιV yV = y)
    (hιV_surjV : ∀ q ∈ V, ∃ v : V₀, ιV v = q)
    (hEmbV : IsEmbedding (Y ∘ ιV))
    (hSmV : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ (Y ∘ ιV))
    (hIsoV : ∀ (q : V₀) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ (Y ∘ ιV)) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ (Y ∘ ιV)) q w⟫ =
      g_m.inner q v w)
    (hRegV : ∀ q : V₀, RegularImmersionChart (Y ∘ ιV) (chartAt ℂ q))
    (hMinV : ∀ q : V₀, coordinateMeanCurvature ((Y ∘ ιV) ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (hConfV : ∀ x : V₀, ∀ z ∈ (chartAt ℂ x).target,
      ConformalCoordinateDerivatives ((Y ∘ ιV) ∘ (chartAt ℂ x).symm) z)
    {N_V : V₀ → SurfaceEuclideanSpace} (hN_cont : Continuous N_V) (hN_unit : ∀ q, ‖N_V q‖ = 1)
    (hN_perp : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ ((Y ∘ ιV) ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N_V q⟫ = 0)
    (hCurvV : ∀ q : V₀, surfaceCurvatureScale (Y ∘ ιV) q = surfaceCurvatureScale Y (ιV q))
    (hPropV : ∀ (p : V₀) {ρ : ℝ}, 0 ≤ ρ →
      dist (coordinateToEuclidean (Y (ιV p))) 0 + 2 * ρ < 2 * r →
      IsClosed (range (Y ∘ ιV) ∩ closedBall ((Y ∘ ιV) p) ρ))
    (hCompV : ∀ (p : V₀) {ρ : ℝ}, 0 ≤ ρ →
      dist (coordinateToEuclidean (Y (ιV p))) 0 + ρ < 2 * r →
      IsCompact {q : V₀ | riemannianEDistOf g_m p q ≤ ENNReal.ofReal ρ})
    (hEdistV : ∀ (p : V₀) {ρ : ℝ}, 0 < ρ →
      dist (coordinateToEuclidean (Y (ιV p))) 0 + ρ < 2 * r →
      ∀ q : V₀, riemannianEDistOf g_m p q < ENNReal.ofReal ρ ↔
        thinSlabIntrinsicEDist d (ιV p) (ιV q) < ENNReal.ofReal ρ)
    (hcore4 : ∀ q : V₀, ιV q ∈ thinSlabExtrinsicBallComponent Y V y (4 * s) →
      riemannianEDistOf g_m yV q ≤ ENNReal.ofReal (pstarSurfaceCoreRadius C₁ * s))
    (hcurv_core : ∀ q : V₀, riemannianEDistOf g_m yV q ≤ ENNReal.ofReal ((pstarWedgeRin N ε C₁ + 3) * s) →
      surfaceCurvatureScale Y (ιV q) ≤ 2 * C₁ / s)
    (hcurv_global : ∀ q : V₀, ιV q ∈ oh.SigmaMinus ∪ oh.Ehat →
      dist (coordinateToEuclidean (Y (ιV q))) (coordinateToEuclidean (Y y)) < 12 * t →
      (dist (coordinateToEuclidean (Y (ιV q))) (coordinateToEuclidean (Y y)) + s) *
        surfaceCurvatureScale Y (ιV q) ≤ 2 * C₁bar)
    {G_SC : Set V₀}
    (hG_ne : G_SC.Nonempty) (hG_conn : IsPreconnected G_SC)
    (hG_sub : ∀ q ∈ G_SC, ιV q ∈ oh.SigmaMinus ∧ ιV q ∉ oh.Ehat ∧
      ENNReal.ofReal (pstarWedgeRin N ε C₁ * s) < riemannianEDistOf g_m yV q ∧
      riemannianEDistOf g_m yV q < ENNReal.ofReal (t / 2)) :
    riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := V₀) g_m G_SC ≤
      ENNReal.ofReal (t ^ 2 * (pstarWedgeAreaConst N ε C₁ C₁bar +
        pstarWedgeAreaSlope N ε C₁ C₁bar * Real.log (t / s))) := by
  have hs : 0 < s := hp.s_pos
  have hC₁_pos : 0 < C₁ := by linarith only [hC₁]
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have hlam32 : 32 ≤ pstarWedgeLam N ε := pstarWedgeLam_ge_32 N ε
  have hR₀Fac_gt : 1 < pstarWedgeR0Fac := pstarWedgeR0Fac_gt_one
  have hRin_ge := pstarWedgeRin_ge_core N ε C₁
  have hRca_ge8 := pstarSurfaceCoreRadius_ge_8 C₁
  have hChs_ge := cm4HalfStableFactor_gt_288048
  set r_in := pstarWedgeRin N ε C₁ * s
  set r_in_pw := r_in + 2 * s
  have hRin_pos : 0 < r_in := by dsimp only [r_in]; nlinarith only [hRin_ge, hRca_ge8, hChs_ge, hs]
  have h8rin_le_t : 8 * r_in ≤ t := by simpa only [pstarWedgeTMin, r_in, mul_assoc] using ht_lo
  have ht_pos : 0 < t := by linarith only [h8rin_le_t, hRin_pos]
  have h16s_le_t : 16 * s ≤ t := by dsimp only [r_in] at h8rin_le_t; nlinarith only [h8rin_le_t, hRin_ge, hRca_ge8, hChs_ge, hs]
  have h4s_le_rin : 4 * s ≤ r_in := by dsimp only [r_in]; nlinarith only [hRin_ge, hRca_ge8, hChs_ge, hs]
  have h512_Rloc : 512 * C₂ * t < R_loc := by
    have hgt : 512 < pstarWedgeRlocFac N ε := by
      unfold pstarWedgeRlocFac; have h1 : 1 < Real.exp (utsGrowthSheets + 2) := hR₀Fac_gt
      have h2 : 32 ≤ pstarWedgeLam N ε := hlam32; nlinarith only [h1, h2]
    linarith only [mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hgt hC₂_pos) ht_pos, hRloc_hi]
  have h9t_lt_Rloc : 9 * t < R_loc := by nlinarith only [h512_Rloc, hC₂, ht_pos]
  have hlog_nn : 0 ≤ Real.log (t / s) := Real.log_nonneg (by rw [one_le_div hs]; linarith only [h16s_le_t, hs])
  -- Step 1: Two radial minimizing geodesics & polar wedge side selection (`θ₁, θ₂`).
  have hG_sub2t : ∀ q ∈ G_SC, ιV q ∈ oh.SigmaMinus ∧ ιV q ∉ oh.Ehat ∧
      ENNReal.ofReal r_in < riemannianEDistOf g_m yV q ∧
      riemannianEDistOf g_m yV q < ENNReal.ofReal (2 * t) := fun q hq => by
    obtain ⟨h1, h2, h3, h4⟩ := hG_sub q hq
    exact ⟨h1, h2, h3, h4.trans ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith only [ht_pos]))⟩
  obtain ⟨θ₁, θ₂, u₁, u₂, L₁, L₂, a₄_1, a₄_2, φ₁, φ₂, hθlt, hθ2pi, hu₁, hu₂, _,
    hL₁_ge, hL₁_hi, hL₂_ge, hL₂_hi, ha₄_1_pos, ha₄_1_lt, ha₄_2_pos, ha₄_2_lt,
    hnot_rays, hcover_raw, hφ₁_cont, hφ₂_cont, hφ₁_im, hφ₂_im, hw₁_out, hw₂_out, hG_side⟩ :=
    pstar_surface_two_radial_rays d hN hε0 hε1000 htiny hNε hC₁ hC₂ hp hRloc_ball ht_lo hRloc_hi g oh
      V₀_homeo g_m ιV yV hιV_y hιV_surjV hEmbV hSmV hIsoV hRegV hMinV hCurvV hCompV hEdistV hG_conn hG_sub2t
  -- Step 2: Clopen containment `W_{2 t} ∩ {r_in < d < 2 t} ⊆ U_good`.
  obtain ⟨q₀, hq₀G⟩ := hG_ne
  obtain ⟨hdich_bot₁, hdich_top₁, hdich_bot₂, hdich_top₂, hcontain⟩ :=
    pstar_surface_wedge_open_containment d hN hε0 hε1000 hNε hC₁ hC₂ hp hRloc_ball ht_lo hRloc_hi g oh
      V₀_homeo g_m ιV yV hιV_y hιV_surjV hEmbV hSmV hIsoV hRegV hMinV hCompV hEdistV
      hθlt hθ2pi hu₁ hu₂ hL₁_hi hL₂_hi ha₄_1_pos ha₄_2_pos hnot_rays hφ₁_cont hφ₂_cont hφ₁_im hφ₂_im
      (hG_side hq₀G) (hG_sub q₀ hq₀G).1 (hG_sub q₀ hq₀G).2.2.1 (hG_sub2t q₀ hq₀G).2.2.2
  -- Step 3: Inner core ball area & curvature bounds at radius `R_core * s = r_in_pw + s`.
  set R_core := pstarWedgeRin N ε C₁ + 3
  set C_st := pstarPolarSturmConst (2 * C₁ * R_core)
  set C_A_in := C_st * R_core ^ 2
  set K_in := 4 * C₁ ^ 2 * R_core ^ 2 * C_st
  have hRcore_pos : 0 < R_core := by dsimp only [R_core]; linarith only [hRin_ge, hRca_ge8, hChs_ge]
  have hCst_pos : 0 < C_st := pstarPolarSturmConst_pos (by positivity)
  have hCA_nn : 0 ≤ C_A_in := by dsimp only [C_A_in]; positivity
  have hKin_nn : 0 ≤ K_in := by dsimp only [K_in]; positivity
  have h6Rcore_lt : 6 * (R_core * s) < 9 * t := by
    dsimp only [R_core]; dsimp only [r_in] at h8rin_le_t h4s_le_rin; nlinarith only [h8rin_le_t, h4s_le_rin, hs]
  obtain ⟨hA_core, hK_core⟩ := pstar_polar_core_in_bounds g_m hSmV hIsoV hRegV hMinV V₀_homeo yV
    hC₁_pos hRcore_pos hs
    (hCompV yV (by positivity) (by rw [hιV_y]; linarith only [h6Rcore_lt, h9t_lt_Rloc, hRloc_ball]))
    (fun q hq => by rw [hCurvV q]; exact hcurv_core q hq)
  have hRcore_eq : R_core * s = r_in + 3 * s := by dsimp only [R_core, r_in]; ring
  have hRcore_eq2 : R_core * s = r_in_pw + s := by dsimp only [R_core, r_in_pw, r_in]; ring
  have hCA_eq : C_st * (R_core * s) ^ 2 = C_A_in * s ^ 2 := by dsimp only [C_A_in]; ring
  have hA_in_chi : riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := V₀) g_m
      {q : V₀ | riemannianEDistOf g_m yV q < ENNReal.ofReal (r_in + 3 * s)} ≤ ENNReal.ofReal (C_A_in * s ^ 2) := by
    rw [← hRcore_eq, ← hCA_eq]; exact hA_core
  -- Step 4: Smooth lateral cutoff `χ` and open wedge domain `T_open`.
  have hcover_rays : ∀ z ∈ ball (0 : ℂ) (2 * t), z ≠ 0 →
      (∀ τ : ℝ, 0 < τ → z ≠ τ • u₁) → (∀ τ : ℝ, 0 < τ → z ≠ τ • u₂) →
      z ∈ pstarPolarWedgePlane θ₁ θ₂ (2 * t) ∨ z ∈ pstarPolarWedgePlane θ₂ (θ₁ + 2 * Real.pi) (2 * t) := by
    intro z hz hz0 hne1 hne2
    by_contra hneither; push Not at hneither
    rcases hcover_raw z hz hz0 hneither.1 hneither.2 with ⟨τ, hτ, heq⟩ | ⟨τ, hτ, heq⟩
    · exact hne1 τ hτ heq
    · exact hne2 τ hτ heq
  obtain ⟨T_open, χ, hT_open, hT_spec, hχ_sm, hχ_bd, hχ_supp, hχ_int, hχ_en, hχ_curv⟩ :=
    pstar_surface_wedge_lateral_cutoff d hN hs hε0 hε1000 hC₁ hC₂ hCA_nn hRloc_ball ht_lo hRloc_hi g oh
      V₀_homeo g_m ιV yV hιV_y hιV_surjV hEmbV hSmV hIsoV hRegV hMinV hCurvV hCompV
      hθlt hθ2pi hu₁ hu₂ hL₁_ge hL₂_ge ha₄_1_lt ha₄_2_lt hcover_rays hw₁_out hw₂_out
      (fun x hx => (hφ₁_im x hx).1) (fun x hx => (hφ₂_im x hx).1)
      hdich_bot₁ hdich_top₁ hdich_bot₂ hdich_top₂ hcontain hA_in_chi
  -- Step 5: Edge collar setup + `pstar_surface_lemma_D` → `ψ` and `½`-stable `Ω_M`.
  obtain ⟨S_cl, S_int, K_edge, K_comp, hSint_open, hSint_sub, hT_sub_Sint, hT_sub_comp, hK_comp,
    hT_rad, hcomp_ball, hproper_S, hcurv_T, hcurv_int, hT_disj_Kedge, hK_cover⟩ :=
    pstar_surface_wedge_edge_setup d hN hs hε0 hε1000 hNε hC₁ hC₂ hC₁bar hC₁bar_core
      hRloc_ball ht_lo hRloc_hi g oh V₀_homeo g_m ιV yV hιV_y hιV_surjV hEmbV hSmV hIsoV hRegV hMinV
      hCurvV hPropV hCompV hEdistV hcore4
      (fun q hq => hcurv_core q (hq.trans (ENNReal.ofReal_le_ofReal (by
        linarith only [hs, show (pstarWedgeRin N ε C₁ + 3) * s = pstarWedgeRin N ε C₁ * s + 3 * s by ring]))))
      hcurv_global hdich_bot₁ hdich_top₁ hdich_bot₂ hdich_top₂ hT_spec
  set N_cov := pstarWedgeEdgeCoverCount N ε C₁ C₁bar
  obtain ⟨ψ, Ω_M, hψ_sm, hψ_bd, _, _, hψ_supp, _, hψ_curv, hψ_int, hψ_en, hStab⟩ :=
    pstar_surface_lemma_D g_m hEmbV hSmV hIsoV hRegV hMinV hConfV V₀_homeo hN_cont hN_unit hN_perp
      yV hs h16s_le_t hC₁bar hT_open hSint_open hSint_sub hT_sub_Sint hT_sub_comp hK_comp
      hT_rad hcomp_ball hproper_S hcurv_T hcurv_int hT_disj_Kedge hK_cover
  -- Step 6: Polar wedge stability-to-area bound `Area(W_{t/2}) ≤ t² * (C_const + C_slope * log(t/s))`.
  have hKψ_nn : 0 ≤ pstarLemmaDCurvSlope C₁bar N_cov * Real.log (t / s) + pstarLemmaDCurvConst C₁bar N_cov := by
    unfold pstarLemmaDCurvSlope pstarLemmaDCurvConst
    have := pstarUnitSturmConst_pos; positivity
  have hKχ_nn : 0 ≤ pstarWedgeChiCurvSlope N * Real.log (t / s) :=
    mul_nonneg (pstarWedgeChiCurvSlope_nonneg N) hlog_nn
  have hW_half := pstar_polar_wedge_area_bound (r_in := r_in_pw) (A_in := C_A_in * s ^ 2)
    g_m hSmV hIsoV hRegV hMinV V₀_homeo yV
    hθlt hθ2pi (by dsimp only [r_in_pw]; linarith only [hRin_pos, hs]) hs
    (by dsimp only [r_in_pw]; linarith only [h8rin_le_t, h4s_le_rin, hs])
    (by positivity) hKin_nn hKψ_nn hKχ_nn
    (hCompV yV (by positivity) (by rw [hιV_y]; linarith only [h9t_lt_Rloc, hRloc_ball, ht_pos]))
    hT_open hψ_sm hψ_bd hψ_supp hψ_int hψ_en hψ_curv hχ_sm hχ_bd hχ_supp hχ_int hχ_en hχ_curv
    (by rw [← hRcore_eq2, ← hCA_eq]; exact hA_core)
    (by rw [← hRcore_eq2]; exact hK_core) hStab
  -- Step 7: `G_SC ⊆ pstarPolarWedge g_m yV θ₁ θ₂ (t / 2)` and algebraic simplification.
  have hcomp3 : IsCompact {q : V₀ | riemannianEDistOf g_m yV q ≤ ENNReal.ofReal (3 * t)} :=
    hCompV yV (by positivity) (by rw [hιV_y]; linarith only [h9t_lt_Rloc, hRloc_ball, ht_pos])
  have hnorm3 : IsNormalIntrinsicBall g_m yV (3 * t) :=
    minimal_nonpos_curv_disk_normal_ball_of_plane g_m hSmV hIsoV hRegV hMinV yV le_rfl
      hcomp3 isOpen_univ ((Homeomorph.Set.univ V₀).trans V₀_homeo) (subset_univ _)
  have hG_half : G_SC ⊆ pstarPolarWedge g_m yV θ₁ θ₂ (t / 2) := by
    intro q hq
    obtain ⟨z, hzW, hzeq⟩ := hG_side hq
    have hz3 : z ∈ ball (0 : ℂ) (3 * t) := ball_subset_ball (by linarith only [ht_pos]) (pstarPolarWedgePlane_subset_ball _ _ _ hzW)
    have hz_lt : ‖z‖ < t / 2 := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp (by rw [← hnorm3.distance z hz3, hzeq]; exact (hG_sub q hq).2.2.2)
    obtain ⟨ρ, ⟨hρ0, _⟩, a, ha, rfl⟩ := hzW
    rw [polarCartesian_parameter_norm hρ0.le a] at hz_lt
    exact ⟨polarCartesian (polarParameterCLM (ρ, a)), ⟨ρ, ⟨hρ0, hz_lt⟩, a, ha, rfl⟩, hzeq⟩
  refine (measure_mono hG_half).trans (hW_half.trans (ENNReal.ofReal_le_ofReal ?_))
  have hcancel : 2 * (pstarPolarRadialGradConst / s) ^ 2 * (C_A_in * s ^ 2) =
      2 * pstarPolarRadialGradConst ^ 2 * C_A_in := by field_simp [hs.ne']
  rw [hcancel]
  dsimp only [pstarWedgeAreaConst, pstarWedgeAreaSlope, R_core, C_st, C_A_in, K_in, N_cov]
  exact le_of_eq (by ring)

end PStarSurfaceWedgeArea
end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.pstar_surface_wedge_area_upper_bound
