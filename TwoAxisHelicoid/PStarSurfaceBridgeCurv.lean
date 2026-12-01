import TwoAxisHelicoid.PStarSurfaceWedgeCover
import TwoAxisHelicoid.PStarSurfaceWedgeEdgeHelpers

/-!
# Surface Bridge Module 5A-2: Global Curvature from `¬ (Alt 1 ∨ Alt 2)`

Exports `pstar_bridge_global_curv_of_not_alts`: from `¬ (Alt 1 ∨ Alt 2)` of `ThinSlabPStarData`
and `ThinSlabPairIII11 d C₁ (pstarWedgeR1 N ε C₁) y s`, derives on the restricted `(g', oh')`:
- `hcore4`: `ιV q ∈ Σ_{y, 4 s} → d(yV, q) ≤ pstarSurfaceCoreRadius C₁ * s`,
- `hcurv_core`: `d(yV, q) ≤ (pstarWedgeRin + 3) * s → κ(ιV q) ≤ 2 * C₁ / s`,
- `hcurv_AL`: `q ∈ oh'.SigmaMinus ∪ oh'.Ehat → 8 s < |q - y| < 12 t → κ(q) ≤ C₁bar / |q - y|`,
- `hcurv_global`: `ιV q ∈ oh'.SigmaMinus ∪ oh'.Ehat → |ιV q - y| < 12 t → (|ιV q - y| + s) * κ(ιV q) ≤ 2 * C₁bar`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
section PStarSurfaceBridgeCurv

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

/-- Any open intrinsic ball on `V₀` centered at `qV ∈ ιV⁻¹(Σ_{y, R})` whose radius stays inside
`B_R(y)` maps into `Σ_{y, R}`. -/
private theorem pstar_curv_intrinsic_ball_in_ext_comp
    {M V₀ : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    [TopologicalSpace V₀] [T2Space V₀] [ChartedSpace ℂ V₀] [IsManifold 𝓘(ℝ,ℂ) ∞ V₀]
    [SigmaCompactSpace V₀] [PreconnectedSpace V₀] [T2Space (TangentBundle 𝓘(ℝ,ℂ) V₀)]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀)
    (V₀_homeo : V₀ ≃ₜ ℂ) (g_m : SmoothRiemannianMetric 𝓘(ℝ,ℂ) V₀)
    (ιV : V₀ → M) (hιV_inV : ∀ v : V₀, ιV v ∈ V)
    (hEmbV : IsEmbedding (Y ∘ ιV))
    (hSmV : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ (Y ∘ ιV))
    (hIsoV : ∀ (q : V₀) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ (Y ∘ ιV)) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ (Y ∘ ιV)) q w⟫ =
      g_m.inner q v w)
    (hRegV : ∀ q : V₀, RegularImmersionChart (Y ∘ ιV) (chartAt ℂ q))
    (hMinV : ∀ q : V₀, coordinateMeanCurvature ((Y ∘ ιV) ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (hCompV : ∀ (p : V₀) {ρ : ℝ}, 0 ≤ ρ →
      dist (coordinateToEuclidean (Y (ιV p))) 0 + ρ < 2 * r →
      IsCompact {q : V₀ | riemannianEDistOf g_m p q ≤ ENNReal.ofReal ρ})
    {y : M} {R ρ : ℝ} {qV xV : V₀}
    (hρ : 0 < ρ)
    (hq_comp : ιV qV ∈ thinSlabExtrinsicBallComponent Y V y R)
    (hsum_lt : dist (coordinateToEuclidean (Y (ιV qV))) (coordinateToEuclidean (Y y)) + ρ < R)
    (hR_ball : dist (coordinateToEuclidean (Y (ιV qV))) 0 + 4 * ρ < 2 * r)
    (hd : riemannianEDistOf g_m qV xV < ENNReal.ofReal ρ) :
    ιV xV ∈ thinSlabExtrinsicBallComponent Y V y R := by
  have hιV_cont : Continuous ιV := d.closedEmbedding.isEmbedding.isInducing.continuous_iff.mpr hEmbV.continuous
  let B : Set V₀ := {v : V₀ | riemannianEDistOf g_m qV v < ENNReal.ofReal ρ}
  have hB_conn : IsPreconnected B :=
    pstar_intrinsic_ball_preconnected g_m hSmV hIsoV hRegV hMinV V₀_homeo qV hρ (by linarith only [hρ] : ρ < 4 * ρ / 3)
      (hCompV qV (by positivity) (by linarith only [hR_ball]))
  have hB_img_conn : IsPreconnected (ιV '' B) := hB_conn.image ιV hιV_cont.continuousOn
  have hB_sub : ιV '' B ⊆ V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' Metric.ball (coordinateToEuclidean (Y y)) R := by
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨hιV_inV v, ?_⟩
    have hdv := pstar_surface_dist_le_riemannianEDist g_m hSmV hIsoV hρ.le hv.le
    simp only [Function.comp_apply] at hdv; rw [dist_comm] at hdv
    have htri := dist_triangle (coordinateToEuclidean (Y (ιV v))) (coordinateToEuclidean (Y (ιV qV))) (coordinateToEuclidean (Y y))
    exact Metric.mem_ball.mpr (show dist (coordinateToEuclidean (Y (ιV v))) (coordinateToEuclidean (Y y)) < R by linarith only [htri, hdv, hsum_lt])
  have hqB : ιV qV ∈ ιV '' B := ⟨qV, show riemannianEDistOf g_m qV qV < ENNReal.ofReal ρ by rw [riemannianEDistOf_self]; exact ENNReal.ofReal_pos.mpr hρ, rfl⟩
  have hsub := hB_img_conn.subset_connectedComponentIn hqB hB_sub
  rw [← connectedComponentIn_eq hq_comp] at hsub
  exact hsub ⟨xV, hd, rfl⟩

/-- Derives `hcore4`, `hcurv_core`, `hcurv_AL`, and `hcurv_global` on the restricted pair `(g', oh')`
from `¬ (Alt 1 ∨ Alt 2)` of `ThinSlabPStarData`. -/
theorem pstar_bridge_global_curv_of_not_alts
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀)
    {y : M} {s R_loc' t C_target C_jump : ℝ} {N : ℕ} {ε C₁ C₂ C₃ C₁bar : ℝ}
    (hN : 2 * utsGrowthSheets + 24 ≤ (N : ℝ))
    (hε0 : 0 < ε) (hε1000 : ε ≤ 1 / 1000)
    (hNε : 2 * Real.pi * (N : ℝ) * ε ≤ 1 / 100)
    (hC₁ : 1 ≤ C₁) (hC₂ : 8 ≤ C₂) (hC₁bar : 1 ≤ C₁bar)
    (hC₁bar_core : (pstarWedgeRin N ε C₁ + 1) * C₁ ≤ C₁bar)
    (hC₁bar_tgt : C_target ≤ C₁bar)
    (hp : ThinSlabPairIII11 d C₁ (pstarWedgeR1 N ε C₁) y s)
    (hRloc'_ball : dist (coordinateToEuclidean (Y y)) 0 + R_loc' < 2 * r)
    (ht_lo : pstarWedgeTMin N ε C₁ * s ≤ t)
    (hRloc'_hi : pstarWedgeRlocFac N ε * C₂ * t < R_loc')
    (g' : ThinSlabPairGraph d y s R_loc' N ε C₂ C₃)
    (oh' : ThinSlabOtherHalfData d g')
    {SigmaMinus_orig E_orig : Set M}
    (hSm_eq : oh'.SigmaMinus = SigmaMinus_orig ∩ thinSlabExtrinsicBallComponent Y V y (C_jump * s / 2))
    (hE_eq : oh'.E = E_orig)
    (hnot_alt1 : ¬ ∃ z ∈ SigmaMinus_orig,
      z ∈ thinSlabExtrinsicBallComponent Y V y (C_jump * s / 2) ∧
      8 * s < dist (coordinateToEuclidean (Y z)) (coordinateToEuclidean (Y y)) ∧
      C_target ≤ dist (coordinateToEuclidean (Y z)) (coordinateToEuclidean (Y y)) *
        surfaceCurvatureScale Y z)
    (hnot_alt2 : ¬ ∃ z ∈ SigmaMinus_orig,
      z ∈ thinSlabExtrinsicBallComponent Y V y (C_jump * s / 2) ∧
      dist (coordinateToEuclidean (Y z)) (coordinateToEuclidean (Y y)) ≤ 8 * s ∧
      z ∉ thinSlabExtrinsicBallComponent Y V y (8 * s) ∧
      thinSlabIntrinsicClosedBall d z (2 * s) ⊆
        SigmaMinus_orig \ (E_orig ∪ thinSlabExtrinsicBallComponent Y V y (4 * s)) ∧
      C_target ≤ (8 * s) * surfaceCurvatureScale Y z)
    {V₀ : Type} [TopologicalSpace V₀] [T2Space V₀] [ChartedSpace ℂ V₀]
    [IsManifold 𝓘(ℝ,ℂ) ∞ V₀] [SigmaCompactSpace V₀] [PreconnectedSpace V₀]
    [T2Space (TangentBundle 𝓘(ℝ,ℂ) V₀)]
    (V₀_homeo : V₀ ≃ₜ ℂ)
    (g_m : SmoothRiemannianMetric 𝓘(ℝ,ℂ) V₀)
    (ιV : V₀ → M) (yV : V₀) (hιV_y : ιV yV = y)
    (hιV_inV : ∀ v : V₀, ιV v ∈ V)
    (hιV_surjV : ∀ q ∈ V, ∃ v : V₀, ιV v = q)
    (hEmbV : IsEmbedding (Y ∘ ιV))
    (hSmV : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ (Y ∘ ιV))
    (hIsoV : ∀ (q : V₀) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ (Y ∘ ιV)) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ (Y ∘ ιV)) q w⟫ =
      g_m.inner q v w)
    (hRegV : ∀ q : V₀, RegularImmersionChart (Y ∘ ιV) (chartAt ℂ q))
    (hMinV : ∀ q : V₀, coordinateMeanCurvature ((Y ∘ ιV) ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (hCompV : ∀ (p : V₀) {ρ : ℝ}, 0 ≤ ρ →
      dist (coordinateToEuclidean (Y (ιV p))) 0 + ρ < 2 * r →
      IsCompact {q : V₀ | riemannianEDistOf g_m p q ≤ ENNReal.ofReal ρ})
    (hEdistV : ∀ (p : V₀) {ρ : ℝ}, 0 < ρ →
      dist (coordinateToEuclidean (Y (ιV p))) 0 + ρ < 2 * r →
      ∀ q : V₀, riemannianEDistOf g_m p q < ENNReal.ofReal ρ ↔
        thinSlabIntrinsicEDist d (ιV p) (ιV q) < ENNReal.ofReal ρ) :
    (∀ q : V₀, ιV q ∈ thinSlabExtrinsicBallComponent Y V y (4 * s) →
      riemannianEDistOf g_m yV q ≤ ENNReal.ofReal (pstarSurfaceCoreRadius C₁ * s)) ∧
    (∀ q : V₀, riemannianEDistOf g_m yV q ≤ ENNReal.ofReal ((pstarWedgeRin N ε C₁ + 3) * s) →
      surfaceCurvatureScale Y (ιV q) ≤ 2 * C₁ / s) ∧
    (∀ q : M, q ∈ oh'.SigmaMinus ∪ oh'.Ehat →
      8 * s < dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) →
      dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) < 12 * t →
      surfaceCurvatureScale Y q ≤
        C₁bar / dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y))) ∧
    (∀ q : V₀, ιV q ∈ oh'.SigmaMinus ∪ oh'.Ehat →
      dist (coordinateToEuclidean (Y (ιV q))) (coordinateToEuclidean (Y y)) < 12 * t →
      (dist (coordinateToEuclidean (Y (ιV q))) (coordinateToEuclidean (Y y)) + s) *
        surfaceCurvatureScale Y (ιV q) ≤ 2 * C₁bar) := by
  have hs : 0 < s := hp.s_pos
  have hpi := Real.pi_pos
  have hC₁_pos : 0 < C₁ := by linarith only [hC₁]
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have hlam32 : 32 ≤ pstarWedgeLam N ε := pstarWedgeLam_ge_32 N ε
  have hR₀Fac_gt : 1 < pstarWedgeR0Fac := pstarWedgeR0Fac_gt_one
  have hRin_ge := pstarWedgeRin_ge_core N ε C₁
  have hRca_ge8 := pstarSurfaceCoreRadius_ge_8 C₁
  have hChs_ge := cm4HalfStableFactor_gt_288048
  set r_in := pstarWedgeRin N ε C₁ * s
  have hRin_pos : 0 < r_in := by dsimp only [r_in]; nlinarith only [hRin_ge, hRca_ge8, hChs_ge, hs]
  have h8rin_le_t : 8 * r_in ≤ t := by simpa only [pstarWedgeTMin, r_in, mul_assoc] using ht_lo
  have ht_pos : 0 < t := by linarith only [h8rin_le_t, hRin_pos]
  have h512_Rloc : 512 * C₂ * t < R_loc' := by
    have hgt : 512 < pstarWedgeRlocFac N ε := by
      unfold pstarWedgeRlocFac; have h1 : 1 < Real.exp (utsGrowthSheets + 2) := hR₀Fac_gt
      have h2 : 32 ≤ pstarWedgeLam N ε := hlam32; nlinarith only [h1, h2]
    linarith only [mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hgt hC₂_pos) ht_pos, hRloc'_hi]
  have h12t_lt_R5 : 12 * t < R_loc' / (5 * C₂) := by
    rw [lt_div_iff₀ (by positivity : 0 < 5 * C₂)]; nlinarith only [h512_Rloc, hC₂_pos, ht_pos]
  have hRloc_100 : 100 * C₂ * s < R_loc' := by
    have h1 : 100 * s < t := by dsimp only [r_in] at h8rin_le_t; nlinarith only [h8rin_le_t, hRin_ge, hRca_ge8, hChs_ge, hs]
    nlinarith only [h1, h512_Rloc, hC₂_pos, ht_pos]
  have h9t_lt_Rloc : 9 * t < R_loc' := by nlinarith only [h512_Rloc, hC₂, ht_pos]
  have h100s_lt_Rloc : 100 * s < R_loc' := by nlinarith only [hRloc_100, hC₂, hs]
  have hR1_pos : 0 < pstarWedgeR1 N ε C₁ * s := by
    unfold pstarWedgeR1; nlinarith only [hRin_ge, hRca_ge8, hChs_ge, hs]
  have hcore8_ed : ∀ m : M, m ∈ thinSlabExtrinsicBallComponent Y V y (8 * s) →
      thinSlabIntrinsicEDist d y m < ENNReal.ofReal ((pstarSurfaceCoreRadius C₁ - 1) * s) := by
    have hR1_le : pstarSurfaceCoreRadius C₁ ≤ pstarWedgeR1 N ε C₁ := by
      unfold pstarWedgeR1; linarith only [hRin_ge, hRca_ge8, hChs_ge]
    have hca_lt : (pstarSurfaceCoreRadius C₁ + 16 * cm4HalfStableFactor + 1) * s < R_loc' := by
      have h2 : pstarSurfaceCoreRadius C₁ + 16 * cm4HalfStableFactor + 1 ≤ pstarWedgeRin N ε C₁ := by
        linarith only [hRin_ge, hRca_ge8, hChs_ge]
      linarith only [h8rin_le_t, mul_le_mul_of_nonneg_right h2 hs.le, h9t_lt_Rloc, hRin_pos, ht_pos]
    exact (pstar_surface_chord_arc_core d hC₁_pos (hp.mono hR1_le) (by linarith only [hRloc'_ball, hca_lt])).1
  have hcore4 : ∀ q : V₀, ιV q ∈ thinSlabExtrinsicBallComponent Y V y (4 * s) →
      riemannianEDistOf g_m yV q ≤ ENNReal.ofReal (pstarSurfaceCoreRadius C₁ * s) := by
    intro q hq
    have hq8 : ιV q ∈ thinSlabExtrinsicBallComponent Y V y (8 * s) :=
      connectedComponentIn_mono y
        (F := V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' Metric.ball (coordinateToEuclidean (Y y)) (4 * s))
        (G := V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' Metric.ball (coordinateToEuclidean (Y y)) (8 * s))
        (fun p hp => ⟨hp.1, Metric.ball_subset_ball (by linarith only [hs]) hp.2⟩) hq
    have hed := hcore8_ed (ιV q) hq8
    have hca_r : dist (coordinateToEuclidean (Y (ιV yV))) 0 + (pstarSurfaceCoreRadius C₁ - 1) * s < 2 * r := by
      rw [hιV_y]; have hlt : (pstarSurfaceCoreRadius C₁ - 1) * s < R_loc' := by
        have h1 : pstarSurfaceCoreRadius C₁ - 1 ≤ pstarWedgeRin N ε C₁ := by linarith only [hRin_ge, hRca_ge8, hChs_ge]
        have h2 := mul_le_mul_of_nonneg_right h1 hs.le
        dsimp only [r_in] at h8rin_le_t; linarith only [h2, h8rin_le_t, h9t_lt_Rloc, hRin_pos, ht_pos]
      linarith only [hRloc'_ball, hlt]
    have h1 := (hEdistV yV (by nlinarith only [hRca_ge8, hs]) hca_r q).mpr (by rw [hιV_y]; exact hed)
    exact (h1.trans ((ENNReal.ofReal_lt_ofReal_iff (by nlinarith only [hRca_ge8, hs])).mpr (by linarith only [hs]))).le
  have hcurv_core : ∀ q : V₀, riemannianEDistOf g_m yV q ≤ ENNReal.ofReal ((pstarWedgeRin N ε C₁ + 3) * s) →
      surfaceCurvatureScale Y (ιV q) ≤ 2 * C₁ / s := by
    intro q hq
    have hlt_R1 : (pstarWedgeRin N ε C₁ + 3) * s < pstarWedgeR1 N ε C₁ * s := by
      unfold pstarWedgeR1; linarith only [hs]
    have hR1_lt_Rloc : pstarWedgeR1 N ε C₁ * s < R_loc' := by
      have h1 : pstarWedgeR1 N ε C₁ * s = r_in + 4 * s := by unfold pstarWedgeR1; dsimp only [r_in]; ring
      linarith only [h1, h8rin_le_t, h9t_lt_Rloc, h100s_lt_Rloc, hRin_pos, ht_pos, hs]
    have hq_lt : riemannianEDistOf g_m yV q < ENNReal.ofReal (pstarWedgeR1 N ε C₁ * s) :=
      hq.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hR1_pos).mpr hlt_R1)
    have hed := (hEdistV yV hR1_pos (by rw [hιV_y]; linarith only [hRloc'_ball, hR1_lt_Rloc]) q).mp hq_lt
    rw [hιV_y] at hed
    have hc := hp.intrinsic_controlled (ιV q) hed.le
    rw [hp.scale_eq, ← mul_div_assoc] at hc; exact hc
  have hcurv_Ehat_ann : ∀ m : M, m ∈ oh'.Ehat →
      8 * s ≤ dist (coordinateToEuclidean (Y m)) (coordinateToEuclidean (Y y)) →
      dist (coordinateToEuclidean (Y m)) (coordinateToEuclidean (Y y)) < 12 * t →
      (dist (coordinateToEuclidean (Y m)) (coordinateToEuclidean (Y y)) + s) * surfaceCurvatureScale Y m ≤ 2 * C₁bar ∧
      surfaceCurvatureScale Y m ≤ C₁bar / dist (coordinateToEuclidean (Y m)) (coordinateToEuclidean (Y y)) := by
    intro m hm hlo hhi
    obtain ⟨hu1_bd, hu2_bd⟩ := pstar_wedge_graphs_height_le d g' oh' hs hε0 hNε
      (by rw [lt_div_iff₀ (by positivity : 0 < 2 * C₂)]; nlinarith only [hRloc_100, hC₂_pos, hs])
    have hbound : ∀ {Ψ' : ℂ → M} {u' : ℂ → ℝ} {w : ℂ} {ε_g : ℝ},
        0 ≤ ε_g → ε_g ≤ 1 / 1000 → g'.T (Y (Ψ' w) - Y y) = logarithmicGraph u' w →
        |u' w| ≤ 3 * s + ε * Real.exp w.re →
        Real.sqrt 2 * surfaceCurvatureScale Y (Ψ' w) * Real.exp w.re ≤ ε_g →
        Ψ' w = m →
        (dist (coordinateToEuclidean (Y m)) (coordinateToEuclidean (Y y)) + s) * surfaceCurvatureScale Y m ≤ 2 * C₁bar ∧
        surfaceCurvatureScale Y m ≤ C₁bar / dist (coordinateToEuclidean (Y m)) (coordinateToEuclidean (Y y)) := by
      intro Ψ' u' w ε_g hεg0 hεg hgr hu hcurv rfl
      have h4s_le : 4 * s ≤ Real.exp w.re := by
        by_contra hlt; push Not at hlt
        have hu_lt : |u' w| < 4 * s := by nlinarith only [hu, hlt, hε1000, hs, Real.exp_pos w.re]
        have hnsq : dist (coordinateToEuclidean (Y (Ψ' w))) (coordinateToEuclidean (Y y)) ^ 2 =
            Real.exp w.re ^ 2 + (u' w) ^ 2 := by
          rw [dist_eq_norm, ← map_sub, ← pstar_orth_norm_eq g'.T g'.mg.orthogonal, hgr,
            coordinateToEuclidean_apply, EuclideanSpace.norm_sq_eq]
          simp only [Fin.sum_univ_three, logarithmicGraph, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          have hxy : (Complex.exp w).re ^ 2 + (Complex.exp w).im ^ 2 = Real.exp w.re ^ 2 := by
            have h1 : (Complex.exp w).re ^ 2 + (Complex.exp w).im ^ 2 = ‖Complex.exp w‖ ^ 2 := by
              rw [Complex.sq_norm, Complex.normSq_apply]; ring
            rw [h1, Complex.norm_exp]
          linarith only [hxy]
        have hu2 : (u' w) ^ 2 < (4 * s) ^ 2 := by rw [← sq_abs]; exact sq_lt_sq' (by linarith only [abs_nonneg (u' w), hu_lt, hs]) hu_lt
        have he2 : Real.exp w.re ^ 2 < (4 * s) ^ 2 := pow_lt_pow_left₀ hlt (Real.exp_pos _).le (by norm_num)
        have hsq : (8 * s) ^ 2 ≤ dist (coordinateToEuclidean (Y (Ψ' w))) (coordinateToEuclidean (Y y)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hlo 2
        nlinarith only [hnsq, hu2, he2, hsq, hs]
      have hu45 : |u' w| ≤ (4 / 5 : ℝ) * Real.exp w.re := by nlinarith only [hu, h4s_le, hε1000, Real.exp_pos w.re]
      have hrad := (pstar_wedge_log_graph_dist_bounds g'.mg.orthogonal hgr hu45).2
      have hκ : surfaceCurvatureScale Y (Ψ' w) ≤ ε_g / Real.exp w.re := by
        have hsq2 : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
        have hprod_nn : 0 ≤ surfaceCurvatureScale Y (Ψ' w) * Real.exp w.re :=
          mul_nonneg (surfaceCurvatureScale_nonnegative _ _) (Real.exp_pos _).le
        have h2 : surfaceCurvatureScale Y (Ψ' w) * Real.exp w.re ≤
            Real.sqrt 2 * surfaceCurvatureScale Y (Ψ' w) * Real.exp w.re := by rw [mul_assoc]; nlinarith only [hsq2, hprod_nn]
        exact (le_div_iff₀ (Real.exp_pos w.re)).mpr (h2.trans hcurv)
      have hd_pos : 0 < dist (coordinateToEuclidean (Y (Ψ' w))) (coordinateToEuclidean (Y y)) := by linarith only [hlo, hs]
      constructor
      · have hmul := mul_le_mul (show dist (coordinateToEuclidean (Y (Ψ' w))) (coordinateToEuclidean (Y y)) + s ≤ 2 * Real.exp w.re by
            linarith only [hrad, h4s_le, hs]) hκ (surfaceCurvatureScale_nonnegative _ _) (by positivity)
        have heq : 2 * Real.exp w.re * (ε_g / Real.exp w.re) = 2 * ε_g := by field_simp [(Real.exp_pos w.re).ne']
        linarith only [hmul, heq, hεg, hC₁bar]
      · rw [le_div_iff₀ hd_pos]
        have hmul := mul_le_mul hκ hrad hd_pos.le (by positivity)
        have heq : ε_g / Real.exp w.re * (3 / 2 * Real.exp w.re) = 3 / 2 * ε_g := by field_simp [(Real.exp_pos w.re).ne']
        linarith only [hmul, heq, hεg, hC₁bar]
    rcases oh'.Ehat_annulus_sub_graphs m hm (by linarith only [hlo, hs]) (hhi.trans h12t_lt_R5) with ⟨w, hw, heq⟩ | ⟨w, hw, heq⟩
    · exact hbound hε0.le hε1000 (g'.mg.graph w hw) (hu1_bd w hw) (g'.mg.curvature w hw) heq
    · exact hbound (by norm_num) le_rfl (oh'.mg₂.graph w hw) (hu2_bd w hw) (oh'.mg₂.curvature w hw) heq
  have hcurv_AL : ∀ m : M, m ∈ oh'.SigmaMinus ∪ oh'.Ehat →
      8 * s < dist (coordinateToEuclidean (Y m)) (coordinateToEuclidean (Y y)) →
      dist (coordinateToEuclidean (Y m)) (coordinateToEuclidean (Y y)) < 12 * t →
      surfaceCurvatureScale Y m ≤ C₁bar / dist (coordinateToEuclidean (Y m)) (coordinateToEuclidean (Y y)) := by
    intro m hm hlo hhi
    rcases hm with hS | hEh
    · have hS' : m ∈ SigmaMinus_orig ∧ m ∈ thinSlabExtrinsicBallComponent Y V y (C_jump * s / 2) := by rwa [hSm_eq] at hS
      have hlt : dist (coordinateToEuclidean (Y m)) (coordinateToEuclidean (Y y)) * surfaceCurvatureScale Y m < C_target := by
        by_contra hge; push Not at hge; exact hnot_alt1 ⟨m, hS'.1, hS'.2, hlo, hge⟩
      rw [le_div_iff₀ (by linarith only [hlo, hs]), mul_comm]; linarith only [hlt, hC₁bar_tgt]
    · exact (hcurv_Ehat_ann m hEh hlo.le hhi).2
  refine ⟨hcore4, hcurv_core, hcurv_AL, ?_⟩
  -- `hcurv_global` on `(oh'.SigmaMinus ∪ oh'.Ehat) ∩ {|· - y| < 12 * t}`.
  have hcurv_from_core8 : ∀ m : M, m ∈ thinSlabExtrinsicBallComponent Y V y (8 * s) →
      dist (coordinateToEuclidean (Y m)) (coordinateToEuclidean (Y y)) ≤ 8 * s →
      (dist (coordinateToEuclidean (Y m)) (coordinateToEuclidean (Y y)) + s) * surfaceCurvatureScale Y m ≤ 2 * C₁bar := by
    intro m hm8 hle8
    have hed : thinSlabIntrinsicEDist d y m ≤ ENNReal.ofReal (pstarWedgeR1 N ε C₁ * s) :=
      (hcore8_ed m hm8).le.trans (ENNReal.ofReal_le_ofReal (by
        unfold pstarWedgeR1; nlinarith only [hRin_ge, hRca_ge8, hChs_ge, hs]))
    have hκ : surfaceCurvatureScale Y m ≤ 2 * C₁ / s := by
      have := hp.intrinsic_controlled m hed; rw [hp.scale_eq, ← mul_div_assoc] at this; exact this
    have hmul := mul_le_mul (add_le_add_right hle8 s) hκ (surfaceCurvatureScale_nonnegative _ _) (by positivity)
    have heq : (8 * s + s) * (2 * C₁ / s) = 18 * C₁ := by field_simp [hs.ne']; ring
    have h18 : 18 * C₁ ≤ 2 * ((pstarWedgeRin N ε C₁ + 1) * C₁) := by nlinarith only [hRin_ge, hRca_ge8, hChs_ge, hC₁]
    linarith only [hmul, heq, h18, hC₁bar_core]
  intro q hq hrad
  rcases lt_or_ge (8 * s) (dist (coordinateToEuclidean (Y (ιV q))) (coordinateToEuclidean (Y y))) with hgt8 | hle8
  · rcases hq with hS | hEh
    · have hκ := hcurv_AL (ιV q) (Or.inl hS) hgt8 hrad
      have hd_pos : 0 < dist (coordinateToEuclidean (Y (ιV q))) (coordinateToEuclidean (Y y)) := by linarith only [hgt8, hs]
      have hmul := mul_le_mul (show dist (coordinateToEuclidean (Y (ιV q))) (coordinateToEuclidean (Y y)) + s ≤
          2 * dist (coordinateToEuclidean (Y (ιV q))) (coordinateToEuclidean (Y y)) by linarith only [hgt8, hs])
        hκ (surfaceCurvatureScale_nonnegative _ _) (by positivity)
      have heq : 2 * dist (coordinateToEuclidean (Y (ιV q))) (coordinateToEuclidean (Y y)) *
          (C₁bar / dist (coordinateToEuclidean (Y (ιV q))) (coordinateToEuclidean (Y y))) = 2 * C₁bar := by field_simp [hd_pos.ne']
      linarith only [hmul, heq]
    · exact (hcurv_Ehat_ann (ιV q) hEh hgt8.le hrad).1
  · rcases hq with hS | hEh
    · by_cases hq8 : ιV q ∈ thinSlabExtrinsicBallComponent Y V y (8 * s)
      · exact hcurv_from_core8 (ιV q) hq8 hle8
      · by_cases hball : thinSlabIntrinsicClosedBall d (ιV q) (2 * s) ⊆
            SigmaMinus_orig \ (E_orig ∪ thinSlabExtrinsicBallComponent Y V y (4 * s))
        · have hS' : ιV q ∈ SigmaMinus_orig ∧ ιV q ∈ thinSlabExtrinsicBallComponent Y V y (C_jump * s / 2) := by rwa [hSm_eq] at hS
          have hlt : (8 * s) * surfaceCurvatureScale Y (ιV q) < C_target := by
            by_contra hge; push Not at hge; exact hnot_alt2 ⟨ιV q, hS'.1, hS'.2, hle8, hq8, hball, hge⟩
          have hκ_nn := surfaceCurvatureScale_nonnegative Y (ιV q)
          have hstep := mul_le_mul_of_nonneg_right
            (show dist (coordinateToEuclidean (Y (ιV q))) (coordinateToEuclidean (Y y)) + s ≤ 2 * (8 * s) by linarith only [hle8, hs]) hκ_nn
          linarith only [hstep, hlt, hC₁bar_tgt, show 2 * (8 * s) * surfaceCurvatureScale Y (ιV q) = 2 * ((8 * s) * surfaceCurvatureScale Y (ιV q)) by ring]
        · -- `ℬ̄_{2s}(q)` exits `oh'.SigmaMinus` → hits `frontier oh'.SigmaMinus` near `y` → `q` is inside the `R₁ * s` controlled core!
          obtain ⟨x, hx_b, hx_bad⟩ := not_subset.mp hball
          have hq_tri : dist (coordinateToEuclidean (Y (ιV q))) 0 + 16 * s < 2 * r := by
            have htri := dist_triangle (coordinateToEuclidean (Y (ιV q))) (coordinateToEuclidean (Y y)) 0
            linarith only [htri, hle8, h100s_lt_Rloc, hRloc'_ball, hs]
          have hx_inV : x ∈ V :=
            (thinSlabIntrinsicClosedBall_subset_V_and_compact d (hιV_inV q) (by positivity) (by linarith only [hq_tri, hs])).1 hx_b
          obtain ⟨xV, hxV_eq⟩ := hιV_surjV x hx_inV
          have hqx_lt : riemannianEDistOf g_m q xV < ENNReal.ofReal (21 / 10 * s) := by
            rw [hEdistV q (by positivity) (by linarith only [hq_tri, hs]), hxV_eq]
            exact hx_b.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith only [hs]))
          have hx_notS : x ∉ oh'.SigmaMinus := by
            intro hxS
            have hxS' : x ∈ SigmaMinus_orig := (hSm_eq ▸ hxS).1
            have hx_notE : x ∉ E_orig := hE_eq ▸ Set.disjoint_right.mp oh'.disjoint_E_SigmaMinus hxS
            have hx_not4 : x ∉ thinSlabExtrinsicBallComponent Y V y (4 * s) := by
              intro hx4
              have hx4_d : dist (coordinateToEuclidean (Y x)) (coordinateToEuclidean (Y y)) < 4 * s :=
                Metric.mem_ball.mp (connectedComponentIn_subset _ _ hx4).2
              have hq_in8 : ιV q ∈ thinSlabExtrinsicBallComponent Y V y (8 * s) :=
                pstar_curv_intrinsic_ball_in_ext_comp d V₀_homeo g_m ιV hιV_inV hEmbV hSmV hIsoV hRegV hMinV hCompV
                  (by positivity : (0 : ℝ) < 21 / 10 * s)
                  (connectedComponentIn_mono y
                    (F := V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' Metric.ball (coordinateToEuclidean (Y y)) (4 * s))
                    (G := V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' Metric.ball (coordinateToEuclidean (Y y)) (8 * s))
                    (fun p hp => ⟨hp.1, Metric.ball_subset_ball (by linarith only [hs]) hp.2⟩) (hxV_eq.symm ▸ hx4))
                  (by rw [hxV_eq]; linarith only [hx4_d, hs])
                  (by rw [hxV_eq]; have htri := dist_triangle (coordinateToEuclidean (Y x)) (coordinateToEuclidean (Y y)) 0
                      linarith only [htri, hx4_d, h100s_lt_Rloc, hRloc'_ball, hs])
                  (by rw [riemannianEDistOf_comm]; exact hqx_lt)
              exact hq8 hq_in8
            exact hx_bad ⟨hxS', fun h => h.elim hx_notE hx_not4⟩
          have hιV_cont : Continuous ιV := d.closedEmbedding.isEmbedding.isInducing.continuous_iff.mpr hEmbV.continuous
          have hιV_ind : IsInducing ιV := (d.closedEmbedding.isEmbedding.isInducing.of_comp_iff).mp hEmbV.isInducing
          obtain ⟨pV, hp_frV, hqp_lt⟩ : ∃ pV : V₀, pV ∈ frontier (ιV ⁻¹' oh'.SigmaMinus) ∧
              riemannianEDistOf g_m q pV < ENNReal.ofReal (21 / 10 * s) := by
            by_cases hx_cl : xV ∈ closure (ιV ⁻¹' oh'.SigmaMinus)
            · exact ⟨xV, ⟨hx_cl, by rw [(oh'.open_SigmaMinus.preimage hιV_cont).interior_eq]; exact fun h => hx_notS (hxV_eq ▸ h)⟩, hqx_lt⟩
            · obtain ⟨pV, -, hp_frV, hqp_lt, -, -⟩ := pstar_curve_exit_and_midpoint g_m
                (oh'.open_SigmaMinus.preimage hιV_cont) hS hx_cl (by positivity) hqx_lt
              exact ⟨pV, hp_frV, hqp_lt⟩
          have hp_fr : ιV pV ∈ frontier oh'.SigmaMinus := by
            refine ⟨closure_mono (image_preimage_subset ιV oh'.SigmaMinus)
              (image_closure_subset_closure_image hιV_cont ⟨pV, hp_frV.1, rfl⟩), ?_⟩
            rw [oh'.open_SigmaMinus.interior_eq]
            intro h; exact hp_frV.2 (by rw [(oh'.open_SigmaMinus.preimage hιV_cont).interior_eq]; exact h)
          have hqp_euc := pstar_surface_dist_le_riemannianEDist g_m hSmV hIsoV (by positivity) hqp_lt.le
          have hp_rad : dist (coordinateToEuclidean (Y (ιV pV))) (coordinateToEuclidean (Y y)) < 11 * s := by
            have htri := dist_triangle (coordinateToEuclidean (Y (ιV pV))) (coordinateToEuclidean (Y (ιV q))) (coordinateToEuclidean (Y y))
            simp only [Function.comp_apply] at hqp_euc; rw [dist_comm] at hqp_euc
            linarith only [htri, hqp_euc, hle8, hs]
          have h11s_lt_R5 : 11 * s < R_loc' / (5 * C₂) := by
            rw [lt_div_iff₀ (by positivity : 0 < 5 * C₂)]; nlinarith only [hRloc_100, hC₂_pos, hs]
          -- Show `d(yV, pV) ≤ r_in / 2`, hence `d(yV, q) ≤ r_in` → `hcurv_core`!
          have hp_dist : riemannianEDistOf g_m yV pV ≤ ENNReal.ofReal (r_in / 2) := by
            have hrin2_big : pstarSurfaceCoreRadius C₁ * s + 4 * Real.pi * (N : ℝ) * s + 2 * (32 * s) < r_in / 2 := by
              dsimp only [r_in, pstarWedgeRin]
              have h1 := pstarSurfaceCoreRadius_pos C₁; have h2 : 0 ≤ 16 * Real.pi * (N : ℝ) := by positivity
              have h3 : 0 ≤ 16 * pstarWedgeLam N ε * pstarWedgeR0Fac := by positivity
              have h4 : 2 * (pstarSurfaceCoreRadius C₁ + 4 * Real.pi * (N : ℝ) + 64) <
                  2 * pstarSurfaceCoreRadius C₁ + 32 * cm4HalfStableFactor + 16 * Real.pi * (N : ℝ) +
                  16 * pstarWedgeLam N ε * pstarWedgeR0Fac + 200 := by linarith only [h1, h2, h3, hChs_ge]
              nlinarith only [h4, hs]
            rcases oh'.frontier_sub_core (ιV pV) hp_fr (hp_rad.trans h11s_lt_R5) with hcl12 | hcl4
            · let liftV : M → V₀ := fun m => if hm : m ∈ V then (hιV_surjV m hm).choose else yV
              have hlift_eq : ∀ m ∈ V, ιV (liftV m) = m := fun m hm => by simp only [liftV, hm, ↓reduceDIte]; exact (hιV_surjV m hm).choose_spec
              let Ω₁_full := almostFlatLogRegion (s / 4) (R_loc' / (2 * C₂)) g'.α N
              let Ω₂_full := almostFlatLogRegion (3 * s / 4) (R_loc' / (4 * C₂)) oh'.α₂ (N - 2)
              have hΨ₁V_eq : ∀ w ∈ Ω₁_full, ιV ((liftV ∘ g'.Ψ) w) = g'.Ψ w := fun w hw =>
                hlift_eq _ (connectedComponentIn_subset _ _ (g'.mapsTo_comp w hw)).1
              have hΨ₂V_eq : ∀ w ∈ Ω₂_full, ιV ((liftV ∘ oh'.Ψ₂) w) = oh'.Ψ₂ w := fun w hw =>
                hlift_eq _ (connectedComponentIn_subset _ _ (oh'.mapsTo_comp₂ w hw)).1
              obtain ⟨hu1_bd, hu2_bd⟩ := pstar_wedge_graphs_height_le d g' oh' hs hε0 hNε
                (by rw [lt_div_iff₀ (by positivity : 0 < 2 * C₂)]; nlinarith only [hRloc_100, hC₂_pos, hs])
              have hN4 : 4 ≤ N := by
                have h1 : (4 : ℝ) ≤ (N : ℝ) := by linarith only [hN, utsGrowthSheets_gt_ten]
                exact_mod_cast h1
              have hN1_eq : g'.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ) + 2 * Real.pi = g'.α + 2 * Real.pi * (N : ℝ) := by
                have : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast (by omega : N - 1 + 1 = N)
                nlinarith only [this, hpi]
              have hN2_eq : g'.α + 2 * Real.pi + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) = g'.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ) := by
                have : ((N - 2 : ℕ) : ℝ) + 1 = ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N - 2 + 1 = N - 1)
                nlinarith only [this, hpi]
              have hN3_eq : oh'.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ) + 2 * Real.pi = oh'.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) := by
                have : ((N - 3 : ℕ) : ℝ) + 1 = ((N - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : N - 3 + 1 = N - 2)
                nlinarith only [this, hpi]
              have hN4_eq : oh'.α₂ + 2 * Real.pi + 2 * Real.pi * ((N - 4 : ℕ) : ℝ) = oh'.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ) := by
                have : ((N - 4 : ℕ) : ℝ) + 1 = ((N - 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : N - 4 + 1 = N - 3)
                nlinarith only [this, hpi]
              have hp_clB : pV ∈ closure {v : V₀ | riemannianEDistOf g_m yV v ≤ ENNReal.ofReal (r_in / 2)} := by
                rw [_root_.mem_closure_iff]; intro OV hOVo hpOV
                have hOV_rad : IsOpen (OV ∩ {v : V₀ | dist (coordinateToEuclidean (Y (ιV v))) (coordinateToEuclidean (Y y)) < 32 * s}) :=
                  hOVo.inter (isOpen_lt ((coordinateToEuclidean.continuous.comp hEmbV.continuous).dist continuous_const) continuous_const)
                rw [hιV_ind.isOpen_iff] at hOV_rad; obtain ⟨OM, hOMo, hOMeq⟩ := hOV_rad
                have hpOM : ιV pV ∈ OM := by
                  have : pV ∈ ιV ⁻¹' OM := by rw [hOMeq]; exact ⟨hpOV, show dist _ _ < 32 * s by linarith only [hp_rad, hs]⟩
                  exact this
                obtain ⟨m, hmOM, hm12⟩ := _root_.mem_closure_iff.mp hcl12 OM hOMo hpOM
                rcases hm12 with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
                · have hw1 : w ∈ Ω₁_full := ⟨hw.1, hw.2.1, by linarith only [hw.2.2.1, hpi], by linarith only [hw.2.2.2, hN1_eq, hN2_eq, hpi]⟩
                  have hv_mem : (liftV ∘ g'.Ψ) w ∈ OV ∩ {v : V₀ | dist (coordinateToEuclidean (Y (ιV v))) (coordinateToEuclidean (Y y)) < 32 * s} := by
                    rw [← hOMeq, mem_preimage, hΨ₁V_eq w hw1]; exact hmOM
                  have hw_re : w.re ≤ Real.log (32 * s) := by
                    by_contra hgt; push Not at hgt
                    have hexp : 32 * s < Real.exp w.re := by rw [← Real.exp_log (by positivity : 0 < 32 * s)]; exact Real.exp_lt_exp.mpr hgt
                    have hu45 : |g'.u w| ≤ (4 / 5 : ℝ) * Real.exp w.re := by have := hu1_bd w hw1; nlinarith only [this, hexp, hε1000, Real.exp_pos w.re]
                    have hge := (pstar_wedge_log_graph_dist_bounds g'.mg.orthogonal (g'.mg.graph w hw1) hu45).1
                    have hv2 : dist (coordinateToEuclidean (Y (ιV ((liftV ∘ g'.Ψ) w)))) (coordinateToEuclidean (Y y)) < 32 * s := hv_mem.2
                    rw [hΨ₁V_eq w hw1] at hv2; linarith only [hv2, hge, hexp]
                  obtain ⟨θ₀, hθ₀_lo, hθ₀_hi, hθ₀_ed⟩ := g'.near_center
                  have hw0 : (Real.log s : ℂ) + (θ₀ : ℂ) * I ∈ Ω₁_full :=
                    ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [hs]),
                     by simp; exact Real.log_lt_log hs (by rw [lt_div_iff₀ (by positivity)]; nlinarith only [hRloc_100, hC₂_pos, hs]),
                     by simpa using hθ₀_lo, by simpa using hθ₀_hi⟩
                  have hd0 : riemannianEDistOf g_m yV ((liftV ∘ g'.Ψ) ((Real.log s : ℂ) + (θ₀ : ℂ) * I)) ≤ ENNReal.ofReal (3 * s) := by
                    have hlt : riemannianEDistOf g_m yV ((liftV ∘ g'.Ψ) ((Real.log s : ℂ) + (θ₀ : ℂ) * I)) < ENNReal.ofReal (3 * s) := by
                      rw [hEdistV yV (by positivity) (by rw [hιV_y]; nlinarith only [hRloc_100, hC₂, hRloc'_ball, hs]), hιV_y, hΨ₁V_eq _ hw0]
                      exact hθ₀_ed.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith only [hs]))
                    exact hlt.le
                  have hbd := pstar_wedge_graph_dist_le_any g_m hEmbV hSmV hIsoV hRegV yV g'.mg.orthogonal
                    g'.mg.smooth (fun z hz => by
                      change g'.T (Y (ιV ((liftV ∘ g'.Ψ) z)) - Y (ιV yV)) = logarithmicGraph g'.u z
                      rw [hιV_y, hΨ₁V_eq z hz]; exact g'.mg.graph z hz)
                    g'.mg.gradient hs (by norm_num : (0 : ℝ) ≤ 3) hε0.le hε1000 (by positivity) (by linarith only [hs])
                    (by rw [lt_div_iff₀ (by positivity)]; nlinarith only [hRloc_100, hC₂_pos, hs])
                    (by linarith only [hs] : s ≤ 32 * s) hθ₀_lo hθ₀_hi hd0 hw1
                    (by rw [← Real.exp_log (by positivity : 0 < 32 * s)]; exact Real.exp_le_exp.mpr hw_re)
                  exact ⟨(liftV ∘ g'.Ψ) w, hv_mem.1, hbd.trans (ENNReal.ofReal_le_ofReal (by nlinarith only [hrin2_big, hRca_ge8, hs]))⟩
                · have hw2 : w ∈ Ω₂_full := ⟨hw.1, hw.2.1, by linarith only [hw.2.2.1, hpi], by linarith only [hw.2.2.2, hN3_eq, hN4_eq, hpi]⟩
                  have hv_mem : (liftV ∘ oh'.Ψ₂) w ∈ OV ∩ {v : V₀ | dist (coordinateToEuclidean (Y (ιV v))) (coordinateToEuclidean (Y y)) < 32 * s} := by
                    rw [← hOMeq, mem_preimage, hΨ₂V_eq w hw2]; exact hmOM
                  have hw_re : w.re ≤ Real.log (32 * s) := by
                    by_contra hgt; push Not at hgt
                    have hexp : 32 * s < Real.exp w.re := by rw [← Real.exp_log (by positivity : 0 < 32 * s)]; exact Real.exp_lt_exp.mpr hgt
                    have hu45 : |oh'.u₂ w| ≤ (4 / 5 : ℝ) * Real.exp w.re := by have := hu2_bd w hw2; nlinarith only [this, hexp, hε1000, Real.exp_pos w.re]
                    have hge := (pstar_wedge_log_graph_dist_bounds oh'.mg₂.orthogonal (oh'.mg₂.graph w hw2) hu45).1
                    have hv2 : dist (coordinateToEuclidean (Y (ιV ((liftV ∘ oh'.Ψ₂) w)))) (coordinateToEuclidean (Y y)) < 32 * s := hv_mem.2
                    rw [hΨ₂V_eq w hw2] at hv2; linarith only [hv2, hge, hexp]
                  obtain ⟨θ₀, hθ₀_lo, hθ₀_hi, hθ₀_comp⟩ := oh'.near_center₂
                  have hw0 : (Real.log s : ℂ) + (θ₀ : ℂ) * I ∈ Ω₂_full :=
                    ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [hs]),
                     by simp; exact Real.log_lt_log hs (by rw [lt_div_iff₀ (by positivity)]; nlinarith only [hRloc_100, hC₂_pos, hs]),
                     by simpa using hθ₀_lo, by simpa using hθ₀_hi⟩
                  have hd0 : riemannianEDistOf g_m yV ((liftV ∘ oh'.Ψ₂) ((Real.log s : ℂ) + (θ₀ : ℂ) * I)) ≤
                      ENNReal.ofReal (pstarSurfaceCoreRadius C₁ * s) := hcore4 _ (by rw [hΨ₂V_eq _ hw0]; exact hθ₀_comp)
                  have hbd := pstar_wedge_graph_dist_le_any g_m hEmbV hSmV hIsoV hRegV yV oh'.mg₂.orthogonal
                    oh'.mg₂.smooth (fun z hz => by
                      change g'.T (Y (ιV ((liftV ∘ oh'.Ψ₂) z)) - Y (ιV yV)) = logarithmicGraph oh'.u₂ z
                      rw [hιV_y, hΨ₂V_eq z hz]; exact oh'.mg₂.graph z hz)
                    oh'.mg₂.gradient hs (pstarSurfaceCoreRadius_pos C₁).le (by norm_num) le_rfl (by positivity) (by linarith only [hs])
                    (by rw [lt_div_iff₀ (by positivity)]; nlinarith only [hRloc_100, hC₂_pos, hs])
                    (by linarith only [hs] : s ≤ 32 * s) hθ₀_lo hθ₀_hi hd0 hw2
                    (by rw [← Real.exp_log (by positivity : 0 < 32 * s)]; exact Real.exp_le_exp.mpr hw_re)
                  have hN2_le : ((N - 2 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 2
                  have hmul_N : 4 * Real.pi * ((N - 2 : ℕ) : ℝ) * s ≤ 4 * Real.pi * (N : ℝ) * s := by
                    have : 0 ≤ 4 * Real.pi * s := by positivity
                    nlinarith only [hN2_le, this]
                  exact ⟨(liftV ∘ oh'.Ψ₂) w, hv_mem.1, hbd.trans (ENNReal.ofReal_le_ofReal (by linarith only [hrin2_big, hmul_N]))⟩
              rwa [(intrinsic_surface_closed_ball_isClosed g_m yV (by positivity)).closure_eq] at hp_clB
            · have hp_clV : pV ∈ closure (ιV ⁻¹' thinSlabExtrinsicBallComponent Y V y (4 * s)) := by
                rw [_root_.mem_closure_iff]; intro OV hOVo hpOV
                rw [hιV_ind.isOpen_iff] at hOVo; obtain ⟨OM, hOMo, rfl⟩ := hOVo
                obtain ⟨m, hmOM, hm4⟩ := _root_.mem_closure_iff.mp hcl4 OM hOMo hpOV
                obtain ⟨v, hv_eq⟩ := hιV_surjV m (connectedComponentIn_subset _ _ hm4).1
                exact ⟨v, by rw [mem_preimage, hv_eq]; exact hmOM, by rw [mem_preimage, hv_eq]; exact hm4⟩
              have hle : riemannianEDistOf g_m yV pV ≤ ENNReal.ofReal (pstarSurfaceCoreRadius C₁ * s) :=
                closure_minimal (fun v hv => hcore4 v hv)
                  (intrinsic_surface_closed_ball_isClosed g_m yV (by positivity)) hp_clV
              have hNnn : 0 ≤ 4 * Real.pi * (N : ℝ) * s := by positivity
              exact hle.trans (ENNReal.ofReal_le_ofReal (by linarith only [hrin2_big, hNnn, hs]))
          have hq_dist : riemannianEDistOf g_m yV q ≤ ENNReal.ofReal ((pstarWedgeRin N ε C₁ + 3) * s) := by
            have htri := riemannianEDistOf_triangle g_m yV pV q
            rw [riemannianEDistOf_comm g_m pV q] at htri
            have hsum := htri.trans (add_le_add hp_dist hqp_lt.le)
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at hsum
            exact hsum.trans (ENNReal.ofReal_le_ofReal (by dsimp only [r_in]; linarith only [hRin_pos, hs]))
          have hκ := hcurv_core q hq_dist
          have hmul := mul_le_mul (add_le_add_right hle8 s) hκ (surfaceCurvatureScale_nonnegative _ _) (by positivity)
          have heq : (8 * s + s) * (2 * C₁ / s) = 18 * C₁ := by field_simp [hs.ne']; ring
          have h18 : 18 * C₁ ≤ 2 * ((pstarWedgeRin N ε C₁ + 1) * C₁) := by nlinarith only [hRin_ge, hRca_ge8, hChs_ge, hC₁]
          linarith only [hmul, heq, h18, hC₁bar_core]
    · rcases eq_or_lt_of_le hle8 with heq8 | hlt8
      · exact (hcurv_Ehat_ann (ιV q) hEh heq8.symm.le hrad).1
      · exact hcurv_from_core8 (ιV q) (oh'.Ehat_inner_sub_comp (ιV q) hEh hlt8) hle8

end PStarSurfaceBridgeCurv
end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.pstar_bridge_global_curv_of_not_alts
