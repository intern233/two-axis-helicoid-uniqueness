import TwoAxisHelicoid.PStarSurfaceWedgeArea
import TwoAxisHelicoid.PStarSurfaceSheetCount
import TwoAxisHelicoid.PStarSurfaceWedgeRestrict
import TwoAxisHelicoid.PStarSurfaceBridgeCurv
import TwoAxisHelicoid.ThinSlabConformalDisk

/-!
# Surface Bridge Module 5B (FINAL): Unconditional Proof of `TwoAxisHelicoid.ThinSlabPStarData`

Assembles:
1. `thin_slab_conformal_disk_structure` (`TwoAxisHelicoid.ThinSlabConformalDisk`),
2. `pstar_restrict_pair_and_other_half` & `pstar_bridge_global_curv_of_not_alts`
   (`TwoAxisHelicoid.PStarSurfaceWedgeRestrict`),
3. `pstar_surface_lemma_AL` (`TwoAxisHelicoid.PStarSurfaceSheetCount`, logarithmic area lower bound
   `Area_{V₀}(G_SC) ≥ (M_sh / 100) * t² * log(t / s)`),
4. `pstar_surface_wedge_area_upper_bound` (`TwoAxisHelicoid.PStarSurfaceWedgeArea`, uniform polar-wedge
   logarithmic area upper bound `Area_{V₀}(G_SC) ≤ t² * (C_UB_const + C_UB_slope * log(t / s))`),

to prove **`TwoAxisHelicoid.thin_slab_pstar_data : ThinSlabPStarData`** unconditionally with ZERO `sorry`
and pure axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
section PStarSurfaceBridge

open Set Function Bundle Manifold Complex Filter Metric MeasureTheory Topology Matrix
  InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis
open scoped Manifold ContDiff Topology ENNReal Matrix RealInnerProductSpace Classical

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- **Node E0 (`(P★)` / CM IV Proposition I.0.11, Direct T5 Bypass form):**
unconditional surface-level proof of `ThinSlabPStarData`. -/
theorem thin_slab_pstar_data : ThinSlabPStarData := by
  intro N ε C₁ C₂ C₃ _hN3 hε0 hε1000 hN htiny hNε hC₁ hC₂ _hC₃
  refine ⟨pstarWedgeR1 N ε C₁, pstarWedgeR1_ge_8 N ε C₁, fun C_target _hC_tgt => ?_⟩
  -- Non-circular uniform constant chain:
  -- `C₁bar` → `(C_UB_const, C_UB_slope)` → `M_sh` → `(C_AL_t, C_AL_loc)` → `t_fac` → `C_jump`.
  set C₁bar : ℝ := max ((pstarWedgeRin N ε C₁ + 1) * C₁) (max C_target 1)
  have hC₁bar_1 : 1 ≤ C₁bar := (le_max_right C_target 1).trans (le_max_right _ _)
  have hC₁bar_core : (pstarWedgeRin N ε C₁ + 1) * C₁ ≤ C₁bar := le_max_left _ _
  have hC₁bar_tgt : C_target ≤ C₁bar := (le_max_left C_target 1).trans (le_max_right _ _)
  set C_UB_const : ℝ := pstarWedgeAreaConst N ε C₁ C₁bar
  set C_UB_slope : ℝ := pstarWedgeAreaSlope N ε C₁ C₁bar
  set M_sh : ℝ := max 1 (200 * (C_UB_slope + 1))
  have hM_ge1 : 1 ≤ M_sh := le_max_left _ _
  have hM_pos : 0 < M_sh := by linarith only [hM_ge1]
  have hM_slope : 200 * (C_UB_slope + 1) ≤ M_sh := le_max_right _ _
  obtain ⟨C_AL_t, C_AL_loc, _, _, hAL⟩ :=
    pstar_surface_lemma_AL (C₂ := C₂) (C₃ := C₃) hN hε0 hε1000 htiny hNε hC₁ hC₂ hC₁bar_1 hM_ge1
  set t_fac : ℝ := max (max C_AL_t (pstarWedgeTMin N ε C₁)) (Real.exp (200 * max C_UB_const 0 / M_sh) + 2)
  have htfac_AL : C_AL_t ≤ t_fac := (le_max_left _ _).trans (le_max_left _ _)
  have htfac_tmin : pstarWedgeTMin N ε C₁ ≤ t_fac := (le_max_right _ _).trans (le_max_left _ _)
  have htfac_exp : Real.exp (200 * max C_UB_const 0 / M_sh) + 2 ≤ t_fac := le_max_right _ _
  have htfac_gt1 : 1 < t_fac := by linarith only [Real.exp_pos (200 * max C_UB_const 0 / M_sh), htfac_exp]
  have htfac_pos : 0 < t_fac := by linarith only [htfac_gt1]
  set C_jump : ℝ := max 1000 (max (C_AL_loc * t_fac + 1) (pstarWedgeRlocFac N ε * t_fac + 1))
  have hCj_1000 : 1000 ≤ C_jump := le_max_left _ _
  have hCj_AL : C_AL_loc * t_fac + 1 ≤ C_jump := (le_max_left _ _).trans (le_max_right _ _)
  have hCj_loc : pstarWedgeRlocFac N ε * t_fac + 1 ≤ C_jump := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C_jump, by linarith only [hCj_1000], ?_⟩
  intro M _ _ _ _ Y V r β₀ d y s R_loc hp _hRloc_pos hRloc_ball hRloc_jump g oh
  by_contra hnot
  rw [not_or] at hnot
  obtain ⟨hnot_alt1, hnot_alt2⟩ := hnot
  have hs : 0 < s := hp.s_pos
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  -- Step 1: Conformal minimal disk structure on `V₀ = ⟨V, d.openV⟩`.
  obtain ⟨V₀_homeo, S, N_V, hManC, hManR, hSigma, hPreconn, hT2TB, g_m, hEmbV, hSmV, hIsoV, hRegV, hMinV, hConfV,
    hN_cont, hN_unit, hN_perp, hCurvV, hPropV, hCompV, hEdistV_raw⟩ :=
    thin_slab_conformal_disk_structure d
  let V₀ : Type := (⟨V, d.openV⟩ : TopologicalSpace.Opens M)
  let _ : ChartedSpace ℂ V₀ := S
  let _ : IsManifold 𝓘(ℂ,ℂ) ω V₀ := hManC
  let _ : IsManifold 𝓘(ℝ,ℂ) ∞ V₀ := hManR
  let _ : SigmaCompactSpace V₀ := hSigma
  let _ : PreconnectedSpace V₀ := hPreconn
  let _ : T2Space (TangentBundle 𝓘(ℝ,ℂ) V₀) := hT2TB
  let ιV : V₀ → M := Subtype.val
  let yV : V₀ := ⟨y, hp.memV⟩
  have hιV_y : ιV yV = y := rfl
  have hιV_inV : ∀ v : V₀, ιV v ∈ V := fun v => v.2
  have hιV_surjV : ∀ q ∈ V, ∃ v : V₀, ιV v = q := fun q hq => ⟨⟨q, hq⟩, rfl⟩
  have hEdistV : ∀ (p : V₀) {ρ : ℝ}, 0 < ρ →
      dist (coordinateToEuclidean (Y (ιV p))) 0 + ρ < 2 * r →
      ∀ q : V₀, riemannianEDistOf g_m p q < ENNReal.ofReal ρ ↔
        thinSlabIntrinsicEDist d (ιV p) (ιV q) < ENNReal.ofReal ρ :=
    fun p ρ hρ hball q => hEdistV_raw p hρ hball q
  -- Step 2: Restrict `(g, oh)` to `R_loc' = 2 * C_jump * C₂ * s` so `oh'.SigmaMinus = oh.SigmaMinus ∩ Σ_{y, C_jump * s / 2}`.
  set R_loc' : ℝ := 2 * C_jump * C₂ * s
  set t : ℝ := t_fac * s
  have ht_pos : 0 < t := mul_pos htfac_pos hs
  have hC₂s : 0 < C₂ * s := mul_pos hC₂_pos hs
  have hR'_lt : R_loc' < R_loc := by
    have h4 : 4 * C_jump * (C₂ * s) < R_loc := by linarith only [hRloc_jump, show 4 * C_jump * (C₂ * s) = 4 * C_jump * C₂ * s by ring]
    have h2 : R_loc' = 2 * C_jump * (C₂ * s) := by dsimp only [R_loc']; ring
    nlinarith only [h2, h4, hCj_1000, hC₂s]
  have hR'_ball : dist (coordinateToEuclidean (Y y)) 0 + R_loc' < 2 * r := by linarith only [hR'_lt, hRloc_ball]
  have ht_lo_AL : C_AL_t * s ≤ t := mul_le_mul_of_nonneg_right htfac_AL hs.le
  have ht_lo_w : pstarWedgeTMin N ε C₁ * s ≤ t := mul_le_mul_of_nonneg_right htfac_tmin hs.le
  have hR'_AL : C_AL_loc * C₂ * t < R_loc' := by
    have h1 : C_AL_loc * t_fac < C_jump := by linarith only [hCj_AL]
    have h2 : C_AL_loc * C₂ * t = (C_AL_loc * t_fac) * (C₂ * s) := by dsimp only [t]; ring
    have h3 : R_loc' = (2 * C_jump) * (C₂ * s) := by dsimp only [R_loc']; ring
    have hC₂s : 0 < C₂ * s := mul_pos hC₂_pos hs
    rw [h2, h3]; nlinarith only [h1, hC₂s, hCj_1000]
  have hR'_w : pstarWedgeRlocFac N ε * C₂ * t < R_loc' := by
    have h1 : pstarWedgeRlocFac N ε * t_fac < C_jump := by linarith only [hCj_loc]
    have h2 : pstarWedgeRlocFac N ε * C₂ * t = (pstarWedgeRlocFac N ε * t_fac) * (C₂ * s) := by dsimp only [t]; ring
    have h3 : R_loc' = (2 * C_jump) * (C₂ * s) := by dsimp only [R_loc']; ring
    have hC₂s : 0 < C₂ * s := mul_pos hC₂_pos hs
    rw [h2, h3]; nlinarith only [h1, hC₂s, hCj_1000]
  have hN4 : 4 ≤ N := by
    have h1 : (4 : ℝ) ≤ (N : ℝ) := by linarith only [hN, utsGrowthSheets_gt_ten]
    exact_mod_cast h1
  obtain ⟨g', oh', hSm_eq, hE_eq, _⟩ := pstar_restrict_pair_and_other_half d hN4 hs hε0 hε1000 hNε hC₂ hCj_1000
    hRloc_ball hRloc_jump g oh V₀_homeo g_m ιV yV hιV_y hιV_inV hιV_surjV hEmbV hSmV hIsoV hRegV hMinV hCompV hEdistV
  -- Step 3: Derive core + global curvature bounds on `(g', oh')` from `¬ (Alt 1 ∨ Alt 2)`.
  obtain ⟨hcore4, hcurv_core, hcurv_AL, hcurv_global⟩ := pstar_bridge_global_curv_of_not_alts d hN hε0 hε1000 hNε
    hC₁ hC₂ hC₁bar_1 hC₁bar_core hC₁bar_tgt hp hR'_ball ht_lo_w hR'_w g' oh'
    hSm_eq hE_eq hnot_alt1 hnot_alt2 V₀_homeo g_m ιV yV hιV_y hιV_inV hιV_surjV hEmbV hSmV hIsoV hRegV hMinV hCompV hEdistV
  -- Step 4: Lower area bound on `G_SC` via `pstar_surface_lemma_AL`.
  obtain ⟨G_SC, hG_ne, hG_conn, hG_sub, hArea_lo⟩ := hAL d hs hR'_ball ht_lo_AL hR'_AL g' oh'
    g_m ιV yV hιV_y hιV_surjV hEmbV hSmV hIsoV hRegV hMinV hN_cont hN_unit hN_perp hCurvV hPropV hCompV hEdistV hcurv_AL
  -- Step 5: Upper area bound on `G_SC` via `pstar_surface_wedge_area_upper_bound`.
  have hArea_hi := pstar_surface_wedge_area_upper_bound d hN hε0 hε1000 htiny hNε hC₁ hC₂ hC₁bar_1 hC₁bar_core
    hp hR'_ball ht_lo_w hR'_w g' oh' V₀_homeo g_m ιV yV hιV_y hιV_surjV hEmbV hSmV hIsoV hRegV hMinV hConfV
    hN_cont hN_unit hN_perp hCurvV hPropV hCompV hEdistV hcore4 hcurv_core hcurv_global hG_ne hG_conn hG_sub
  -- Step 6: Compare logarithmic lower and upper bounds → contradiction!
  have hts_eq : t / s = t_fac := by dsimp only [t]; field_simp [hs.ne']
  have hlog_pos : 0 < Real.log (t / s) := by rw [hts_eq]; exact Real.log_pos htfac_gt1
  have hlog_gt : 200 * max C_UB_const 0 / M_sh < Real.log (t / s) := by
    rw [hts_eq]
    have hlt : Real.exp (200 * max C_UB_const 0 / M_sh) < t_fac := by linarith only [htfac_exp]
    rw [← Real.log_exp (200 * max C_UB_const 0 / M_sh)]
    exact Real.log_lt_log (Real.exp_pos _) hlt
  have hconst_lt : C_UB_const < (M_sh / 200) * Real.log (t / s) := by
    have h1 := (div_lt_iff₀ hM_pos).mp hlog_gt
    have h2 : C_UB_const ≤ max C_UB_const 0 := le_max_left _ _
    linarith only [h1, h2]
  have hslope_lt : C_UB_slope < M_sh / 200 := by linarith only [hM_slope]
  have hinner_lt : C_UB_const + C_UB_slope * Real.log (t / s) < (M_sh / 100) * Real.log (t / s) := by
    nlinarith only [hconst_lt, hslope_lt, hlog_pos]
  have hle_enn : ENNReal.ofReal ((M_sh / 100) * t ^ 2 * Real.log (t / s)) ≤
      ENNReal.ofReal (t ^ 2 * (C_UB_const + C_UB_slope * Real.log (t / s))) :=
    hArea_lo.trans hArea_hi
  have hrhs_nn : 0 ≤ t ^ 2 * (C_UB_const + C_UB_slope * Real.log (t / s)) := by
    by_contra hneg; push Not at hneg
    rw [ENNReal.ofReal_of_nonpos hneg.le] at hle_enn
    have hpos : (0 : ℝ) < (M_sh / 100) * t ^ 2 * Real.log (t / s) := by positivity
    exact not_lt_of_ge hle_enn (ENNReal.ofReal_pos.mpr hpos)
  have hle_real := (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp hle_enn
  nlinarith only [hle_real, hinner_lt, sq_pos_of_pos ht_pos]

end PStarSurfaceBridge
end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.thin_slab_pstar_data
