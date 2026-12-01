import TwoAxisHelicoid.PStarSurfaceWedgeCover
import TwoAxisHelicoid.PStarSurfaceWedgeEdgeHelpers

/-!
# Surface Bridge Module 5A: Scale Restriction & Global Curvature from `¬ (Alt 1 ∨ Alt 2)`

Exports two foundational theorems for `PStarSurfaceBridge`:
1. `pstar_restrict_pair_and_other_half`: restricts any `(g, oh)` at `R_loc > 4 * C_jump * C₂ * s`
   (`1000 ≤ C_jump`) to `(g', oh')` at `R_loc' := 2 * C_jump * C₂ * s` with
   `oh'.SigmaMinus = oh.SigmaMinus ∩ thinSlabExtrinsicBallComponent Y V y (C_jump * s / 2)`.
2. `pstar_bridge_global_curv_of_not_alts`: from `¬ (Alt 1 ∨ Alt 2)` of `ThinSlabPStarData` and
   `ThinSlabPairIII11 d C₁ (pstarWedgeR1 N ε C₁) y s`, derives:
   - `hcore4`: `ιV q ∈ Σ_{y, 4 s} → d(yV, q) ≤ pstarSurfaceCoreRadius C₁ * s`,
   - `hcurv_core`: `d(yV, q) ≤ (pstarWedgeRin + 3) * s → κ(ιV q) ≤ 2 * C₁ / s`,
   - `hcurv_AL`: `q ∈ oh'.SigmaMinus ∪ oh'.Ehat → 8 s < |q - y| < 12 t → κ(q) ≤ C₁bar / |q - y|`,
   - `hcurv_global`: `ιV q ∈ oh'.SigmaMinus ∪ oh'.Ehat → |ιV q - y| < 12 t → (|ιV q - y| + s) * κ(ιV q) ≤ 2 * C₁bar`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
section PStarSurfaceWedgeRestrict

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

/-- Every `x` in an open set `U` of a `ℂ`-charted manifold has an open preconnected neighborhood
inside `U`, so `connectedComponentIn U y` is open and relatively closed in `U`. -/
private theorem pstar_connectedComponentIn_open_and_relClosed
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] {U : Set M} (hU : IsOpen U) (y : M) :
    IsOpen (connectedComponentIn U y) ∧
    closure (connectedComponentIn U y) ∩ U ⊆ connectedComponentIn U y := by
  have hnb : ∀ x ∈ U, ∃ W : Set M, IsOpen W ∧ IsPreconnected W ∧ x ∈ W ∧ W ⊆ U := by
    intro x hxU
    let e := chartAt ℂ x
    have hx_src : x ∈ e.source := mem_chart_source ℂ x
    have hV_open : IsOpen (e.target ∩ e.symm ⁻¹' U) :=
      e.continuousOn_symm.isOpen_inter_preimage e.open_target hU
    have hx_mem : e x ∈ e.target ∩ e.symm ⁻¹' U :=
      ⟨e.map_source hx_src, by rw [mem_preimage, e.left_inv hx_src]; exact hxU⟩
    obtain ⟨δ, hδ0, hδ⟩ := Metric.isOpen_iff.mp hV_open (e x) hx_mem
    refine ⟨e.symm '' ball (e x) δ,
      e.symm.isOpen_image_of_subset_source isOpen_ball (hδ.trans inter_subset_left),
      (convex_ball (e x) δ).isPreconnected.image e.symm
        (e.continuousOn_symm.mono (hδ.trans inter_subset_left)),
      ⟨e x, mem_ball_self hδ0, e.left_inv hx_src⟩,
      by rintro _ ⟨w, hw, rfl⟩; exact (hδ hw).2⟩
  constructor
  · rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨W, hWo, hWc, hxW, hWU⟩ := hnb x (connectedComponentIn_subset U y hx)
    refine Filter.mem_of_superset (hWo.mem_nhds hxW) ?_
    have hsub : W ⊆ connectedComponentIn U x := hWc.subset_connectedComponentIn hxW hWU
    rwa [← connectedComponentIn_eq hx] at hsub
  · rintro x ⟨hxcl, hxU⟩
    obtain ⟨W, hWo, hWc, hxW, hWU⟩ := hnb x hxU
    obtain ⟨p, hpW, hpC⟩ := _root_.mem_closure_iff.mp hxcl W hWo hxW
    have hsub : W ⊆ connectedComponentIn U p := hWc.subset_connectedComponentIn hpW hWU
    rw [← connectedComponentIn_eq hpC] at hsub
    exact hsub hxW

/-- Any open intrinsic ball on `V₀` centered at `qV ∈ ιV⁻¹(Σ_{y, R})` whose radius stays inside
`B_R(y)` maps into `Σ_{y, R}`. -/
private theorem pstar_intrinsic_ball_in_ext_comp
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

/-- Restricts `(g, oh)` from `R_loc > 4 * C_jump * C₂ * s` (`1000 ≤ C_jump`) to
`R_loc' := 2 * C_jump * C₂ * s` so that `oh'.SigmaMinus = oh.SigmaMinus ∩ Σ_{y, C_jump * s / 2}`. -/
theorem pstar_restrict_pair_and_other_half
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀)
    {y : M} {s R_loc C_jump : ℝ} {N : ℕ} {ε C₂ C₃ : ℝ}
    (hN4 : 4 ≤ N) (hs : 0 < s) (hε0 : 0 < ε) (hε1000 : ε ≤ 1 / 1000)
    (hNε : 2 * Real.pi * (N : ℝ) * ε ≤ 1 / 100)
    (hC₂ : 8 ≤ C₂) (hCj : 1000 ≤ C_jump)
    (hRloc_ball : dist (coordinateToEuclidean (Y y)) 0 + R_loc < 2 * r)
    (hRloc_jump : 4 * C_jump * C₂ * s < R_loc)
    (g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃)
    (oh : ThinSlabOtherHalfData d g)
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
    let R_loc' := 2 * C_jump * C₂ * s
    ∃ (g' : ThinSlabPairGraph d y s R_loc' N ε C₂ C₃) (oh' : ThinSlabOtherHalfData d g'),
      oh'.SigmaMinus = oh.SigmaMinus ∩ thinSlabExtrinsicBallComponent Y V y (C_jump * s / 2) ∧
      oh'.E = oh.E ∧ oh'.Ehat = oh.Ehat := by
  intro R_loc'
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have hCj_pos : 0 < C_jump := by linarith only [hCj]
  have hC₂s : 0 < C₂ * s := mul_pos hC₂_pos hs
  have hR'_eq : R_loc' = 2 * C_jump * (C₂ * s) := by dsimp only [R_loc']; ring
  have hR'_pos : 0 < R_loc' := by rw [hR'_eq]; positivity
  have hR'_lt : R_loc' < R_loc := by
    have h4 : 4 * C_jump * (C₂ * s) < R_loc := by linarith only [hRloc_jump, show 4 * C_jump * (C₂ * s) = 4 * C_jump * C₂ * s by ring]
    nlinarith only [hR'_eq, h4, hCj_pos, hC₂s]
  have hR'_eq4 : R_loc' / (4 * C₂) = C_jump * s / 2 := by dsimp only [R_loc']; field_simp [hC₂_pos.ne']; ring
  have h12s_lt_R' : 12 * s < R_loc' := by
    have h1 : 8 * s ≤ C₂ * s := by nlinarith only [hC₂, hs]
    nlinarith only [hR'_eq, hCj, h1, hC₂s]
  have h4s_lt_R2 : 4 * s < R_loc / (2 * C₂) := by
    rw [lt_div_iff₀ (by positivity : 0 < 2 * C₂)]
    have h4 : 4 * C_jump * (C₂ * s) < R_loc := by linarith only [hRloc_jump, show 4 * C_jump * (C₂ * s) = 4 * C_jump * C₂ * s by ring]
    nlinarith only [h4, hCj, hC₂s, show 4 * s * (2 * C₂) = 8 * (C₂ * s) by ring]
  obtain ⟨hu1_bd, hu2_bd⟩ := pstar_wedge_graphs_height_le d g oh hs hε0 hNε h4s_lt_R2
  have hsub1 : ∀ α' K, almostFlatLogRegion (s / 4) (R_loc' / (2 * C₂)) α' K ⊆
      almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) α' K := fun α' K w hw =>
    ⟨hw.1, hw.2.1.trans (Real.log_lt_log (by positivity) (div_lt_div_of_pos_right hR'_lt (by positivity))), hw.2.2.1, hw.2.2.2⟩
  have hsub2 : ∀ α' K, almostFlatLogRegion (3 * s / 4) (R_loc' / (4 * C₂)) α' K ⊆
      almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) α' K := fun α' K w hw =>
    ⟨hw.1, hw.2.1.trans (Real.log_lt_log (by positivity) (div_lt_div_of_pos_right hR'_lt (by positivity))), hw.2.2.1, hw.2.2.2⟩
  have hgraph_rad : ∀ {Ψ' : ℂ → M} {u' : ℂ → ℝ} {w : ℂ},
      g.T (Y (Ψ' w) - Y y) = logarithmicGraph u' w →
      |u' w| ≤ 3 * s + ε * Real.exp w.re →
      Real.exp w.re ≤ dist (coordinateToEuclidean (Y (Ψ' w))) (coordinateToEuclidean (Y y)) ∧
      dist (coordinateToEuclidean (Y (Ψ' w))) (coordinateToEuclidean (Y y)) ≤ Real.exp w.re + 3 * s + ε * Real.exp w.re := by
    intro Ψ' u' w hgr hu
    have hnsq : dist (coordinateToEuclidean (Y (Ψ' w))) (coordinateToEuclidean (Y y)) ^ 2 =
        Real.exp w.re ^ 2 + (u' w) ^ 2 := by
      rw [dist_eq_norm, ← map_sub, ← pstar_orth_norm_eq g.T g.mg.orthogonal, hgr,
        coordinateToEuclidean_apply, EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_three, logarithmicGraph, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have hxy : (Complex.exp w).re ^ 2 + (Complex.exp w).im ^ 2 = Real.exp w.re ^ 2 := by
        have h1 : (Complex.exp w).re ^ 2 + (Complex.exp w).im ^ 2 = ‖Complex.exp w‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; ring
        rw [h1, Complex.norm_exp]
      linarith only [hxy]
    constructor
    · exact (sq_le_sq₀ (Real.exp_pos _).le dist_nonneg).mp (by nlinarith only [hnsq, sq_nonneg (u' w)])
    · have h1 : (u' w) ^ 2 ≤ (3 * s + ε * Real.exp w.re) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu 2
      have h2 : dist (coordinateToEuclidean (Y (Ψ' w))) (coordinateToEuclidean (Y y)) ^ 2 ≤
          (Real.exp w.re + (3 * s + ε * Real.exp w.re)) ^ 2 := by
        nlinarith only [hnsq, h1, Real.exp_pos w.re, hs, hε0]
      exact (sq_le_sq₀ dist_nonneg (by positivity)).mp (by linarith only [h2])
  have hy_inV : y ∈ V := by rw [← hιV_y]; exact hιV_inV yV
  have hcomp_open_cl : ∀ R : ℝ, 0 < R →
      IsOpen (thinSlabExtrinsicBallComponent Y V y R) ∧
      closure (thinSlabExtrinsicBallComponent Y V y R) ∩
        (V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' Metric.ball (coordinateToEuclidean (Y y)) R) ⊆
        thinSlabExtrinsicBallComponent Y V y R := fun R _ =>
    pstar_connectedComponentIn_open_and_relClosed
      (d.openV.inter (Metric.isOpen_ball.preimage (coordinateToEuclidean.continuous.comp d.closedEmbedding.continuous))) y
  have hR_open_cl := hcomp_open_cl (R_loc' / (4 * C₂)) (by positivity)
  have hΨ1_comp : ∀ R_u R_b : ℝ, s < R_u → R_u ≤ R_loc' / (2 * C₂) → R_u + 3 * s + ε * R_u ≤ R_b → 3 * s < R_b → R_b ≤ R_loc' →
      ∀ w ∈ almostFlatLogRegion (s / 4) R_u g.α N, g.Ψ w ∈ thinSlabExtrinsicBallComponent Y V y R_b := by
    intro R_u R_b hs_Ru hRu_le hRu_Rb h3s_Rb hRb_le w hw
    have hRu_pos : 0 < R_u := by linarith only [hs, hs_Ru]
    have hRb_pos : 0 < R_b := by linarith only [hs, h3s_Rb]
    have hW_sub : almostFlatLogRegion (s / 4) R_u g.α N ⊆ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N :=
      fun z hz => hsub1 g.α N ⟨hz.1, hz.2.1.trans_le (Real.log_le_log hRu_pos hRu_le), hz.2.2.1, hz.2.2.2⟩
    have hW_conn : IsPreconnected (g.Ψ '' almostFlatLogRegion (s / 4) R_u g.α N) :=
      (pstar_convex_rect _ _ _ _).isPreconnected.image g.Ψ (g.mg.continuous.mono hW_sub)
    have hW_in : g.Ψ '' almostFlatLogRegion (s / 4) R_u g.α N ⊆
        V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' Metric.ball (coordinateToEuclidean (Y y)) R_b := by
      rintro _ ⟨z, hz, rfl⟩
      have hz_f := hW_sub hz
      refine ⟨(connectedComponentIn_subset _ _ (g.mapsTo_comp z hz_f)).1, Metric.mem_ball.mpr ?_⟩
      have hexp : Real.exp z.re < R_u := by rw [← Real.exp_log hRu_pos]; exact Real.exp_lt_exp.mpr hz.2.1
      have hrad := (hgraph_rad (g.mg.graph z hz_f) (hu1_bd z hz_f)).2
      show dist (coordinateToEuclidean (Y (g.Ψ z))) (coordinateToEuclidean (Y y)) < R_b
      nlinarith only [hrad, hexp, hRu_Rb, hε0]
    obtain ⟨θ₀, hθ₀_lo, hθ₀_hi, hθ₀_ed⟩ := g.near_center
    have hw0 : (Real.log s : ℂ) + (θ₀ : ℂ) * I ∈ almostFlatLogRegion (s / 4) R_u g.α N :=
      ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [hs]),
       by simp; exact Real.log_lt_log hs hs_Ru, by simpa using hθ₀_lo, by simpa using hθ₀_hi⟩
    have hq0_in : g.Ψ ((Real.log s : ℂ) + (θ₀ : ℂ) * I) ∈ thinSlabExtrinsicBallComponent Y V y R_b := by
      have hv0_V := (connectedComponentIn_subset _ _ (g.mapsTo_comp _ (hW_sub hw0))).1
      obtain ⟨v0, hv0_eq⟩ := hιV_surjV _ hv0_V
      have hed : riemannianEDistOf g_m yV v0 < ENNReal.ofReal (3 * s) := by
        rw [hEdistV yV (by positivity) (by rw [hιV_y]; linarith only [hRloc_ball, hR'_lt, h12s_lt_R', hs]), hιV_y, hv0_eq]
        exact hθ₀_ed.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith only [hs]))
      rw [← hv0_eq]
      exact pstar_intrinsic_ball_in_ext_comp d V₀_homeo g_m ιV hιV_inV hEmbV hSmV hIsoV hRegV hMinV hCompV
        (by positivity) (by rw [hιV_y]; exact mem_connectedComponentIn ⟨hy_inV, Metric.mem_ball_self hRb_pos⟩)
        (by rw [hιV_y, dist_self, zero_add]; exact h3s_Rb)
        (by rw [hιV_y]; linarith only [hRloc_ball, hR'_lt, h12s_lt_R']) hed
    have hsub_c := hW_conn.subset_connectedComponentIn ⟨_, hw0, rfl⟩ hW_in
    rw [← connectedComponentIn_eq hq0_in] at hsub_c
    exact hsub_c ⟨w, hw, rfl⟩
  have hΨ2_comp : ∀ R_u R_b : ℝ, s < R_u → R_u ≤ R_loc' / (4 * C₂) → R_u + 3 * s + ε * R_u ≤ R_b → 4 * s ≤ R_b →
      ∀ w ∈ almostFlatLogRegion (3 * s / 4) R_u oh.α₂ (N - 2), oh.Ψ₂ w ∈ thinSlabExtrinsicBallComponent Y V y R_b := by
    intro R_u R_b hs_Ru hRu_le hRu_Rb h4s_Rb w hw
    have hRu_pos : 0 < R_u := by linarith only [hs, hs_Ru]
    have hW_sub : almostFlatLogRegion (3 * s / 4) R_u oh.α₂ (N - 2) ⊆ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) oh.α₂ (N - 2) :=
      fun z hz => hsub2 oh.α₂ (N - 2) ⟨hz.1, hz.2.1.trans_le (Real.log_le_log hRu_pos hRu_le), hz.2.2.1, hz.2.2.2⟩
    have hW_conn : IsPreconnected (oh.Ψ₂ '' almostFlatLogRegion (3 * s / 4) R_u oh.α₂ (N - 2)) :=
      (pstar_convex_rect _ _ _ _).isPreconnected.image oh.Ψ₂ (oh.mg₂.continuous.mono hW_sub)
    have hW_in : oh.Ψ₂ '' almostFlatLogRegion (3 * s / 4) R_u oh.α₂ (N - 2) ⊆
        V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' Metric.ball (coordinateToEuclidean (Y y)) R_b := by
      rintro _ ⟨z, hz, rfl⟩
      have hz_f := hW_sub hz
      refine ⟨(connectedComponentIn_subset _ _ (oh.mapsTo_comp₂ z hz_f)).1, Metric.mem_ball.mpr ?_⟩
      have hexp : Real.exp z.re < R_u := by rw [← Real.exp_log hRu_pos]; exact Real.exp_lt_exp.mpr hz.2.1
      have hrad := (hgraph_rad (oh.mg₂.graph z hz_f) (hu2_bd z hz_f)).2
      show dist (coordinateToEuclidean (Y (oh.Ψ₂ z))) (coordinateToEuclidean (Y y)) < R_b
      nlinarith only [hrad, hexp, hRu_Rb, hε0]
    obtain ⟨θ₂, hθ₂_lo, hθ₂_hi, hθ₂_comp⟩ := oh.near_center₂
    have hw0 : (Real.log s : ℂ) + (θ₂ : ℂ) * I ∈ almostFlatLogRegion (3 * s / 4) R_u oh.α₂ (N - 2) :=
      ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [hs]),
       by simp; exact Real.log_lt_log hs hs_Ru, by simpa using hθ₂_lo, by simpa using hθ₂_hi⟩
    have hq0_in : oh.Ψ₂ ((Real.log s : ℂ) + (θ₂ : ℂ) * I) ∈ thinSlabExtrinsicBallComponent Y V y R_b :=
      connectedComponentIn_mono y
        (F := V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' Metric.ball (coordinateToEuclidean (Y y)) (4 * s))
        (G := V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' Metric.ball (coordinateToEuclidean (Y y)) R_b)
        (fun p hp => ⟨hp.1, Metric.ball_subset_ball h4s_Rb hp.2⟩) hθ₂_comp
    have hsub_c := hW_conn.subset_connectedComponentIn ⟨_, hw0, rfl⟩ hW_in
    rw [← connectedComponentIn_eq hq0_in] at hsub_c
    exact hsub_c ⟨w, hw, rfl⟩
  have h128s_le_R' : 128 * s ≤ R_loc' := by
    have h1 : 8 * s ≤ C₂ * s := by nlinarith only [hC₂, hs]
    nlinarith only [hR'_eq, hCj, h1, hC₂s]
  let g' : ThinSlabPairGraph d y s R_loc' N ε C₂ C₃ :=
    { T := g.T, Ψ := g.Ψ, u := g.u, α := g.α
      mg :=
        { orthogonal := g.mg.orthogonal
          continuous := g.mg.continuous.mono (hsub1 g.α N)
          graph := fun w hw => g.mg.graph w (hsub1 g.α N hw)
          smooth := fun w hw => g.mg.smooth w (hsub1 g.α N hw)
          minimal := fun w hw => g.mg.minimal w (hsub1 g.α N hw)
          gradient := fun w hw => g.mg.gradient w (hsub1 g.α N hw)
          curvature := fun w hw => g.mg.curvature w (hsub1 g.α N hw) }
      mapsTo_comp := hΨ1_comp (R_loc' / (2 * C₂)) R_loc'
        (by rw [lt_div_iff₀ (by positivity : 0 < 2 * C₂)]; nlinarith only [hR'_eq, hCj, hC₂s, show s * (2 * C₂) = 2 * (C₂ * s) by ring])
        le_rfl
        (by have h1 : R_loc' / (2 * C₂) ≤ R_loc' / 16 := div_le_div_of_nonneg_left hR'_pos.le (by norm_num) (by linarith only [hC₂])
            have h2 : 0 ≤ R_loc' / (2 * C₂) := by positivity
            nlinarith only [h1, h2, h128s_le_R', hε1000, hR'_pos])
        (by linarith only [h128s_le_R', hs]) le_rfl
      injOn := g.injOn.mono (hsub1 g.α N)
      sep_inner := fun w hw hw' hre => g.sep_inner w (hsub1 g.α N hw) (hsub1 g.α N hw') hre
      near_center := g.near_center }
  let Ω_cut : Set M := thinSlabExtrinsicBallComponent Y V y (R_loc' / (4 * C₂))
  have hfr_to_oh : ∀ q ∈ frontier (oh.SigmaMinus ∩ Ω_cut),
      dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) < R_loc' / (5 * C₂) →
      q ∈ frontier oh.SigmaMinus := by
    intro q hq_fr hq_rad
    have hq_clS : q ∈ closure oh.SigmaMinus := closure_mono inter_subset_left hq_fr.1
    have hq_clΩ : q ∈ closure Ω_cut := closure_mono inter_subset_right hq_fr.1
    have hq_lt4 : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) < R_loc' / (4 * C₂) :=
      hq_rad.trans (div_lt_div_of_pos_left hR'_pos (by positivity) (by linarith only [hC₂]))
    have hq_inV : q ∈ V := by
      have hq_clV : q ∈ closure V := closure_mono (fun p hp => (connectedComponentIn_subset _ _ hp).1) hq_clΩ
      by_contra hnotV
      have hsph := Metric.mem_sphere.mp (d.frontierOnSphere q ⟨hq_clV, by rw [d.openV.interior_eq]; exact hnotV⟩)
      simp only [Function.comp_apply] at hsph
      have htri := dist_triangle (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) 0
      have hlt_R : R_loc' / (4 * C₂) < R_loc := (div_lt_self hR'_pos (by linarith only [hC₂])).trans hR'_lt
      linarith only [hsph, htri, hq_lt4, hlt_R, hRloc_ball]
    have hq_inΩ : q ∈ Ω_cut := hR_open_cl.2 ⟨hq_clΩ, hq_inV, Metric.mem_ball.mpr hq_lt4⟩
    have hq_notS : q ∉ oh.SigmaMinus := fun hS =>
      hq_fr.2 (by rw [(oh.open_SigmaMinus.inter hR_open_cl.1).interior_eq]; exact ⟨hS, hq_inΩ⟩)
    exact ⟨hq_clS, by rw [oh.open_SigmaMinus.interior_eq]; exact hq_notS⟩
  have hEhat_ann' : ∀ q ∈ oh.Ehat,
      2 * s < dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) →
      dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) < R_loc' / (5 * C₂) →
      q ∈ g.Ψ '' almostFlatLogRegion (s / 4) (R_loc' / (2 * C₂)) g.α N ∨
      q ∈ oh.Ψ₂ '' almostFlatLogRegion (3 * s / 4) (R_loc' / (4 * C₂)) oh.α₂ (N - 2) := by
    intro q hq hlo hhi
    rcases oh.Ehat_annulus_sub_graphs q hq hlo (hhi.trans (div_lt_div_of_pos_right hR'_lt (by positivity))) with
      ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
    · have hexp_lt : Real.exp w.re < R_loc' / (2 * C₂) :=
        ((hgraph_rad (g.mg.graph w hw) (hu1_bd w hw)).1.trans_lt hhi).trans
          (div_lt_div_of_pos_left hR'_pos (by positivity) (by linarith only [hC₂]))
      exact Or.inl ⟨w, ⟨hw.1, by rw [← Real.log_exp w.re]; exact Real.log_lt_log (Real.exp_pos _) hexp_lt, hw.2.2.1, hw.2.2.2⟩, rfl⟩
    · have hexp_lt : Real.exp w.re < R_loc' / (4 * C₂) :=
        ((hgraph_rad (oh.mg₂.graph w hw) (hu2_bd w hw)).1.trans_lt hhi).trans
          (div_lt_div_of_pos_left hR'_pos (by positivity) (by linarith only [hC₂]))
      exact Or.inr ⟨w, ⟨hw.1, by rw [← Real.log_exp w.re]; exact Real.log_lt_log (Real.exp_pos _) hexp_lt, hw.2.2.1, hw.2.2.2⟩, rfl⟩
  let oh' : ThinSlabOtherHalfData d g' :=
    { E := oh.E, Ehat := oh.Ehat, SigmaMinus := oh.SigmaMinus ∩ Ω_cut
      open_E := oh.open_E, open_Ehat := oh.open_Ehat
      open_SigmaMinus := oh.open_SigmaMinus.inter hR_open_cl.1
      E_sub_Ehat := oh.E_sub_Ehat
      SigmaMinus_sub_comp := inter_subset_right
      disjoint_E_SigmaMinus := oh.disjoint_E_SigmaMinus.mono_right inter_subset_left
      graph_sub_E := fun w hw => oh.graph_sub_E w (hsub1 _ _ hw)
      graph_sub_Ehat := fun w hw => oh.graph_sub_Ehat w (hsub1 _ _ hw)
      other_half_graph := ⟨g.T, oh.Ψ₂, oh.u₂, oh.α₂,
        { orthogonal := oh.mg₂.orthogonal
          continuous := oh.mg₂.continuous.mono (hsub2 oh.α₂ (N - 2))
          graph := fun w hw => oh.mg₂.graph w (hsub2 oh.α₂ (N - 2) hw)
          smooth := fun w hw => oh.mg₂.smooth w (hsub2 oh.α₂ (N - 2) hw)
          minimal := fun w hw => oh.mg₂.minimal w (hsub2 oh.α₂ (N - 2) hw)
          gradient := fun w hw => oh.mg₂.gradient w (hsub2 oh.α₂ (N - 2) hw)
          curvature := fun w hw => oh.mg₂.curvature w (hsub2 oh.α₂ (N - 2) hw) },
        fun w hw => oh.height₂ w (hsub2 oh.α₂ (N - 2) hw),
        fun q hq hlo hhi => hEhat_ann' q hq hlo hhi⟩
      intrinsic_ball_in_SigmaMinus := by
        intro q ⟨hqS, hqΩ⟩ hqE hlo hhi x hx
        refine ⟨oh.intrinsic_ball_in_SigmaMinus q hqS hqE hlo
          (hhi.trans (div_lt_div_of_pos_right hR'_lt (by positivity))) hx, ?_⟩
        set ρ₀ := dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) / 2
        set δ := (R_loc' / (4 * C₂) - dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) * 3 / 2) / 2
        have hδ_pos : 0 < δ := by
          have hlt : R_loc' / (5 * C₂) < R_loc' / (4 * C₂) := div_lt_div_of_pos_left hR'_pos (by positivity) (by linarith only [hC₂])
          dsimp only [δ]; linarith only [hhi, hlt]
        have hρ_pos : 0 < ρ₀ + δ := by dsimp only [ρ₀]; linarith only [hlo, hs, hδ_pos]
        have hq_inV := (connectedComponentIn_subset _ _ hqΩ).1
        obtain ⟨qV, hqV_eq⟩ := hιV_surjV q hq_inV
        have hsum_ball : dist (coordinateToEuclidean (Y q)) 0 + 4 * (ρ₀ + δ) < 2 * r := by
          have htri := dist_triangle (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) 0
          have h5 : R_loc' / (4 * C₂) ≤ R_loc' / 32 := div_le_div_of_nonneg_left hR'_pos.le (by norm_num) (by linarith only [hC₂])
          dsimp only [ρ₀, δ]; linarith only [htri, hhi, h5, hR'_lt, hRloc_ball, hR'_pos]
        have hx_inV : x ∈ V :=
          (thinSlabIntrinsicClosedBall_subset_V_and_compact d hq_inV (by dsimp only [ρ₀]; linarith only [hlo, hs])
            (by linarith only [hsum_ball, hρ_pos, hδ_pos])).1 hx
        obtain ⟨xV, hxV_eq⟩ := hιV_surjV x hx_inV
        have hdx : riemannianEDistOf g_m qV xV < ENNReal.ofReal (ρ₀ + δ) := by
          rw [hEdistV qV hρ_pos (by rw [hqV_eq]; linarith only [hsum_ball, hρ_pos]), hqV_eq, hxV_eq]
          exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hρ_pos).mpr (by linarith only [hδ_pos]))
        rw [← hxV_eq]
        exact pstar_intrinsic_ball_in_ext_comp d V₀_homeo g_m ιV hιV_inV hEmbV hSmV hIsoV hRegV hMinV hCompV
          hρ_pos (hqV_eq.symm ▸ hqΩ)
          (by rw [hqV_eq]; have hsum_eq : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y)) + (ρ₀ + δ) = R_loc' / (4 * C₂) - δ := by dsimp only [ρ₀, δ]; ring
              linarith only [hsum_eq, hδ_pos])
          (by rw [hqV_eq]; exact hsum_ball) hdx
      frontier_sub := fun q hq_fr hq_rad =>
        oh.frontier_sub q (hfr_to_oh q hq_fr hq_rad) (hq_rad.trans (div_lt_div_of_pos_right hR'_lt (by positivity)))
      below_graph := fun hT q hq hlo w hw hproj => oh.below_graph hT q hq.1 hlo w (hsub1 _ _ hw) hproj
      Ψ₂ := oh.Ψ₂, u₂ := oh.u₂, α₂ := oh.α₂
      mg₂ :=
        { orthogonal := oh.mg₂.orthogonal
          continuous := oh.mg₂.continuous.mono (hsub2 oh.α₂ (N - 2))
          graph := fun w hw => oh.mg₂.graph w (hsub2 oh.α₂ (N - 2) hw)
          smooth := fun w hw => oh.mg₂.smooth w (hsub2 oh.α₂ (N - 2) hw)
          minimal := fun w hw => oh.mg₂.minimal w (hsub2 oh.α₂ (N - 2) hw)
          gradient := fun w hw => oh.mg₂.gradient w (hsub2 oh.α₂ (N - 2) hw)
          curvature := fun w hw => oh.mg₂.curvature w (hsub2 oh.α₂ (N - 2) hw) }
      mapsTo_comp₂ := hΨ2_comp (R_loc' / (4 * C₂)) R_loc'
        (by rw [hR'_eq4]; nlinarith only [hCj, hs]) le_rfl
        (by have h1 : R_loc' / (4 * C₂) ≤ R_loc' / 32 := div_le_div_of_nonneg_left hR'_pos.le (by norm_num) (by linarith only [hC₂])
            have h2 : 0 ≤ R_loc' / (4 * C₂) := by positivity
            nlinarith only [h1, h2, h128s_le_R', hε1000, hR'_pos])
        (by linarith only [h128s_le_R', hs])
      injOn₂ := oh.injOn₂.mono (hsub2 oh.α₂ (N - 2))
      height₂ := fun w hw => oh.height₂ w (hsub2 oh.α₂ (N - 2) hw)
      disjoint_graphs := oh.disjoint_graphs.mono (image_mono (hsub1 g.α N)) (image_mono (hsub2 oh.α₂ (N - 2)))
      graph₂_sub_E := fun w hw => oh.graph₂_sub_E w (hsub2 _ _ hw)
      graph₂_sub_Ehat := fun w hw => oh.graph₂_sub_Ehat w (hsub2 _ _ hw)
      near_center₂ := oh.near_center₂
      interleaved := fun w₂ hw₂ => by
        obtain ⟨w_lo, hlo, w_hi, hhi, heq1, heq2, hu1, hu2⟩ := oh.interleaved w₂ (hsub2 _ _ hw₂)
        have hre1 : w_lo.re = w₂.re := Real.exp_injective (by rw [← Complex.norm_exp, ← Complex.norm_exp, heq1])
        have hre2 : w_hi.re = w₂.re := Real.exp_injective (by rw [← Complex.norm_exp, ← Complex.norm_exp, heq2])
        have hlog_lt : Real.log (R_loc' / (4 * C₂)) < Real.log (R_loc' / (2 * C₂)) :=
          Real.log_lt_log (by positivity) (div_lt_div_of_pos_left hR'_pos (by positivity) (by linarith only [hC₂]))
        exact ⟨w_lo, ⟨hlo.1, by rw [hre1]; exact hw₂.2.1.trans hlog_lt, hlo.2.2.1, hlo.2.2.2⟩,
          w_hi, ⟨hhi.1, by rw [hre2]; exact hw₂.2.1.trans hlog_lt, hhi.2.2.1, hhi.2.2.2⟩, heq1, heq2, hu1, hu2⟩
      interleaved_inner := fun w₂ hw₂ => by
        obtain ⟨w_lo, hlo, w_hi, hhi, heq1, heq2, hu1, hu2⟩ := oh.interleaved_inner w₂ (hsub2 _ _ hw₂)
        have hre1 : w_lo.re = w₂.re := Real.exp_injective (by rw [← Complex.norm_exp, ← Complex.norm_exp, heq1])
        have hre2 : w_hi.re = w₂.re := Real.exp_injective (by rw [← Complex.norm_exp, ← Complex.norm_exp, heq2])
        have hlog_lt : Real.log (R_loc' / (4 * C₂)) < Real.log (R_loc' / (2 * C₂)) :=
          Real.log_lt_log (by positivity) (div_lt_div_of_pos_left hR'_pos (by positivity) (by linarith only [hC₂]))
        exact ⟨w_lo, ⟨hlo.1, by rw [hre1]; exact hw₂.2.1.trans hlog_lt, hlo.2.2.1, hlo.2.2.2⟩,
          w_hi, ⟨hhi.1, by rw [hre2]; exact hw₂.2.1.trans hlog_lt, hhi.2.2.1, hhi.2.2.2⟩, heq1, heq2, hu1, hu2⟩
      Ehat_inner_sub_comp := oh.Ehat_inner_sub_comp
      Ehat_annulus_sub_graphs := hEhat_ann'
      frontier_sub_core := fun q hq_fr hq_rad => by
        rcases oh.frontier_sub_core q (hfr_to_oh q hq_fr hq_rad)
            (hq_rad.trans (div_lt_div_of_pos_right hR'_lt (by positivity))) with hcl12 | hcl4
        · left
          rw [_root_.mem_closure_iff]; intro O hOo hqO
          have hO' : IsOpen (O ∩ {m : M | dist (coordinateToEuclidean (Y m)) (coordinateToEuclidean (Y y)) < R_loc' / (5 * C₂)}) :=
            hOo.inter (isOpen_lt ((coordinateToEuclidean.continuous.comp d.closedEmbedding.continuous).dist continuous_const) continuous_const)
          obtain ⟨m, ⟨hmO, hm_rad⟩, hm12⟩ := _root_.mem_closure_iff.mp hcl12 _ hO' ⟨hqO, hq_rad⟩
          rcases hm12 with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
          · have hw_f : w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N := by
              have hpi := Real.pi_pos
              have : 1 + ((N - 2 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 + (N - 2) ≤ N)
              exact ⟨hw.1, hw.2.1, by linarith only [hw.2.2.1, hpi], by nlinarith only [hw.2.2.2, this, hpi]⟩
            have hexp_lt : Real.exp w.re < R_loc' / (2 * C₂) :=
              ((hgraph_rad (g.mg.graph w hw_f) (hu1_bd w hw_f)).1.trans_lt hm_rad).trans
                (div_lt_div_of_pos_left hR'_pos (by positivity) (by linarith only [hC₂]))
            exact ⟨g.Ψ w, hmO, Or.inl ⟨w, ⟨hw.1, by rw [← Real.log_exp w.re]; exact Real.log_lt_log (Real.exp_pos _) hexp_lt, hw.2.2.1, hw.2.2.2⟩, rfl⟩⟩
          · have hw_f : w ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) oh.α₂ (N - 2) := by
              have hpi := Real.pi_pos
              have : 1 + ((N - 4 : ℕ) : ℝ) ≤ ((N - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 + (N - 4) ≤ N - 2)
              exact ⟨hw.1, hw.2.1, by linarith only [hw.2.2.1, hpi], by nlinarith only [hw.2.2.2, this, hpi]⟩
            have hexp_lt : Real.exp w.re < R_loc' / (4 * C₂) :=
              ((hgraph_rad (oh.mg₂.graph w hw_f) (hu2_bd w hw_f)).1.trans_lt hm_rad).trans
                (div_lt_div_of_pos_left hR'_pos (by positivity) (by linarith only [hC₂]))
            exact ⟨oh.Ψ₂ w, hmO, Or.inr ⟨w, ⟨hw.1, by rw [← Real.log_exp w.re]; exact Real.log_lt_log (Real.exp_pos _) hexp_lt, hw.2.2.1, hw.2.2.2⟩, rfl⟩⟩
        · exact Or.inr hcl4
      bottom_seam_in_SigmaMinus := fun ρ hρ1 hρ2 η hη => by
        have hR5_gap : R_loc' / (5 * C₂) + 3 * s + ε * (R_loc' / (5 * C₂)) < R_loc' / (4 * C₂) := by
          have h1 : 3 * s ≤ (1 / 100 : ℝ) * (R_loc' / (4 * C₂)) := by rw [hR'_eq4]; nlinarith only [hCj, hs]
          have h2 : R_loc' / (5 * C₂) = (4 / 5 : ℝ) * (R_loc' / (4 * C₂)) := by field_simp [hC₂_pos.ne']
          have h3 : 0 < R_loc' / (4 * C₂) := by positivity
          nlinarith only [h1, h2, h3, hε1000]
        set η' : ℝ := min η (min s ((R_loc' / (4 * C₂) - (R_loc' / (5 * C₂) + 3 * s + ε * (R_loc' / (5 * C₂)))) / 2))
        have hη'_pos : 0 < η' := lt_min hη (lt_min hs (by linarith only [hR5_gap]))
        have hη'_le : η' ≤ η := min_le_left _ _
        obtain ⟨⟨w₁, hw₁, hre₁, ⟨h1a, h1b, h1c⟩, q₁, ⟨hq1S, hq1ncl⟩, hq1d⟩,
                ⟨w₂, hw₂, hre₂, ⟨h2a, h2b, h2c⟩, q₂, ⟨hq2S, hq2ncl⟩, hq2d⟩⟩ :=
          oh.bottom_seam_in_SigmaMinus ρ hρ1 (hρ2.trans (div_lt_div_of_pos_right hR'_lt (by positivity))) η' hη'_pos
        have hw1_in : w₁ ∈ almostFlatLogRegion (s / 4) (R_loc' / (5 * C₂)) g.α N :=
          ⟨hw₁.1, by rw [hre₁]; exact Real.log_lt_log (by linarith only [hρ1, hs]) hρ2, hw₁.2.2.1, hw₁.2.2.2⟩
        have hw2_in : w₂ ∈ almostFlatLogRegion (3 * s / 4) (R_loc' / (5 * C₂)) oh.α₂ (N - 2) :=
          ⟨hw₂.1, by rw [hre₂]; exact Real.log_lt_log (by linarith only [hρ1, hs]) hρ2, hw₂.2.2.1, hw₂.2.2.2⟩
        have hΨ1_Ω : g.Ψ w₁ ∈ Ω_cut := hΨ1_comp (R_loc' / (5 * C₂)) (R_loc' / (4 * C₂))
          (by linarith only [hρ1, hρ2, hs])
          (div_le_div_of_nonneg_left hR'_pos.le (by positivity) (by linarith only [hC₂]))
          hR5_gap.le (by rw [hR'_eq4]; nlinarith only [hCj, hs])
          (div_le_self hR'_pos.le (by linarith only [hC₂])) w₁ hw1_in
        have hΨ2_Ω : oh.Ψ₂ w₂ ∈ Ω_cut := hΨ2_comp (R_loc' / (5 * C₂)) (R_loc' / (4 * C₂))
          (by linarith only [hρ1, hρ2, hs])
          (div_le_div_of_nonneg_left hR'_pos.le (by positivity) (by linarith only [hC₂]))
          hR5_gap.le (by rw [hR'_eq4]; nlinarith only [hCj, hs]) w₂ hw2_in
        have hlift_close : ∀ (p q : M), p ∈ Ω_cut →
            dist (coordinateToEuclidean (Y p)) (coordinateToEuclidean (Y y)) ≤ R_loc' / (5 * C₂) + 3 * s + ε * (R_loc' / (5 * C₂)) →
            q ∈ oh.SigmaMinus → thinSlabIntrinsicEDist d p q < ENNReal.ofReal η' → q ∈ Ω_cut := by
          intro p q hpΩ hp_rad hqS hpqd
          obtain ⟨pV, hpV⟩ := hιV_surjV p (connectedComponentIn_subset _ _ hpΩ).1
          obtain ⟨qV, hqV⟩ := hιV_surjV q (connectedComponentIn_subset _ _ (oh.SigmaMinus_sub_comp hqS)).1
          have hη'_s : η' ≤ s := (min_le_right _ _).trans (min_le_left _ _)
          have hη'_gap : η' ≤ (R_loc' / (4 * C₂) - (R_loc' / (5 * C₂) + 3 * s + ε * (R_loc' / (5 * C₂)))) / 2 :=
            (min_le_right _ _).trans (min_le_right _ _)
          have hp_ball : dist (coordinateToEuclidean (Y p)) 0 + 4 * η' < 2 * r := by
            have htri := dist_triangle (coordinateToEuclidean (Y p)) (coordinateToEuclidean (Y y)) 0
            have h4 : R_loc' / (4 * C₂) ≤ R_loc' / 32 := div_le_div_of_nonneg_left hR'_pos.le (by norm_num) (by linarith only [hC₂])
            linarith only [htri, hp_rad, hR5_gap, h4, h128s_le_R', hη'_s, hR'_lt, hRloc_ball, hR'_pos]
          have hdV : riemannianEDistOf g_m pV qV < ENNReal.ofReal η' := by
            rw [hEdistV pV hη'_pos (by rw [hpV]; linarith only [hp_ball, hη'_pos]), hpV, hqV]; exact hpqd
          rw [← hqV]
          exact pstar_intrinsic_ball_in_ext_comp d V₀_homeo g_m ιV hιV_inV hEmbV hSmV hIsoV hRegV hMinV hCompV
            hη'_pos (hpV.symm ▸ hpΩ) (by rw [hpV]; linarith only [hp_rad, hη'_gap, hR5_gap])
            (by rw [hpV]; exact hp_ball) hdV
        have hq1Ω : q₁ ∈ Ω_cut := hlift_close (g.Ψ w₁) q₁ hΨ1_Ω (by
          have h1 := (hgraph_rad (g.mg.graph w₁ hw₁) (hu1_bd w₁ hw₁)).2
          have h2 : Real.exp w₁.re = ρ := by rw [hre₁, Real.exp_log (by linarith only [hρ1, hs])]
          rw [h2] at h1; nlinarith only [h1, hρ2, hε0]) hq1S hq1d
        have hq2Ω : q₂ ∈ Ω_cut := hlift_close (oh.Ψ₂ w₂) q₂ hΨ2_Ω (by
          have h1 := (hgraph_rad (oh.mg₂.graph w₂ hw₂) (hu2_bd w₂ hw₂)).2
          have h2 : Real.exp w₂.re = ρ := by rw [hre₂, Real.exp_log (by linarith only [hρ1, hs])]
          rw [h2] at h1; nlinarith only [h1, hρ2, hε0]) hq2S hq2d
        have hcl_mono : closure (g.Ψ '' almostFlatLogRegion (s / 4) (R_loc' / (2 * C₂)) g.α N ∪
              oh.Ψ₂ '' almostFlatLogRegion (3 * s / 4) (R_loc' / (4 * C₂)) oh.α₂ (N - 2)) ⊆
            closure (g.Ψ '' almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N ∪
              oh.Ψ₂ '' almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) oh.α₂ (N - 2)) :=
          closure_mono (union_subset_union (image_mono (hsub1 _ _)) (image_mono (hsub2 _ _)))
        have hw1_re' : w₁.re < Real.log (R_loc' / (2 * C₂)) := by
          rw [hre₁]; exact Real.log_lt_log (by linarith only [hρ1, hs])
            (hρ2.trans (div_lt_div_of_pos_left hR'_pos (by positivity) (by linarith only [hC₂])))
        have hw2_re' : w₂.re < Real.log (R_loc' / (4 * C₂)) := by
          rw [hre₂]; exact Real.log_lt_log (by linarith only [hρ1, hs])
            (hρ2.trans (div_lt_div_of_pos_left hR'_pos (by positivity) (by linarith only [hC₂])))
        refine ⟨⟨w₁, ⟨hw₁.1, hw1_re', hw₁.2.2.1, hw₁.2.2.2⟩,
          hre₁, ⟨fun z hz hz' hpos => (h1a z (hsub1 _ _ hz) (hsub1 _ _ hz') hpos).trans_le hη'_le,
                 fun z hz hz' hneg => (h1b z (hsub1 _ _ hz) (hsub1 _ _ hz') hneg).trans_le hη'_le,
                 h1c.imp (fun h => h.trans_le hη'_le) (fun h => h.trans_le hη'_le)⟩,
          q₁, ⟨⟨hq1S, hq1Ω⟩, fun h => hq1ncl (hcl_mono h)⟩, hq1d.trans_le (ENNReal.ofReal_le_ofReal hη'_le)⟩,
          ⟨w₂, ⟨hw₂.1, hw2_re', hw₂.2.2.1, hw₂.2.2.2⟩,
          hre₂, ⟨fun z hz hz' hpos => (h2a z (hsub2 _ _ hz) (hsub2 _ _ hz') hpos).trans_le hη'_le,
                 fun z hz hz' hneg => (h2b z (hsub2 _ _ hz) (hsub2 _ _ hz') hneg).trans_le hη'_le,
                 h2c.imp (fun h => h.trans_le hη'_le) (fun h => h.trans_le hη'_le)⟩,
          q₂, ⟨⟨hq2S, hq2Ω⟩, fun h => hq2ncl (hcl_mono h)⟩, hq2d.trans_le (ENNReal.ofReal_le_ofReal hη'_le)⟩⟩ }
  exact ⟨g', oh', by dsimp only [oh', Ω_cut]; rw [hR'_eq4], rfl, rfl⟩

end PStarSurfaceWedgeRestrict
end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.pstar_restrict_pair_and_other_half
