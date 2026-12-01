import TwoAxisHelicoid.PStarSurfaceWedgeGeom

/-!
# Surface Bridge Module 3B-3B2: Wedge Open Containment (`pstar_surface_wedge_open_containment`)
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
section PStarSurfaceWedgeCutoff

open Set Function Bundle Manifold Complex Filter Metric MeasureTheory Topology Matrix
  InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
  DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis
open scoped Manifold ContDiff Topology ENNReal Matrix RealInnerProductSpace

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

private def pstarWedgeBotStrip (x₁ x₂ lo : ℝ) (φ : ℝ → ℝ) : Set ℂ :=
  {w : ℂ | x₁ < w.re ∧ w.re < x₂ ∧ lo < w.im ∧ w.im < φ w.re}

private def pstarWedgeTopStrip (x₁ x₂ hi : ℝ) (φ : ℝ → ℝ) : Set ℂ :=
  {w : ℂ | x₁ < w.re ∧ w.re < x₂ ∧ φ w.re < w.im ∧ w.im < hi}

private theorem pstar_wedge_re_strict_ann
    {M V₀ : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    [TopologicalSpace V₀] [T2Space V₀] [ChartedSpace ℂ V₀] [IsManifold 𝓘(ℝ,ℂ) ∞ V₀]
    [T2Space (TangentBundle 𝓘(ℝ,ℂ) V₀)] [PreconnectedSpace V₀]
    {Y : M → Fin 3 → ℝ} (g_m : SmoothRiemannianMetric 𝓘(ℝ,ℂ) V₀)
    (ιV : V₀ → M) (yV : V₀) {y : M} (hιV_y : ιV yV = y)
    (hSmV : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ (Y ∘ ιV))
    (hIsoV : ∀ (q : V₀) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ (Y ∘ ιV)) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ (Y ∘ ιV)) q w⟫ =
      g_m.inner q v w)
    {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} (hT : ∀ a b : Fin 3 → ℝ, T a ⬝ᵥ T b = a ⬝ᵥ b)
    {r_in t a₀ : ℝ} (ha₀ : 0 < a₀) (ht : 0 < t)
    {q : V₀} (hq1 : ENNReal.ofReal r_in < riemannianEDistOf g_m yV q)
    (hq2 : riemannianEDistOf g_m yV q < ENNReal.ofReal (2 * t))
    {Ψ' : ℂ → M} {u' : ℂ → ℝ} {w : ℂ}
    (hgr : T (Y (Ψ' w) - Y y) = logarithmicGraph u' w)
    (hanc : Real.exp w.re ≤ a₀ → riemannianEDistOf g_m yV q < ENNReal.ofReal r_in)
    (heq : ιV q = Ψ' w) :
    Real.log a₀ < w.re ∧ w.re < Real.log (2 * t) := by
  constructor
  · by_contra hle; push Not at hle
    exact not_lt_of_ge (hanc (by rw [← Real.exp_log ha₀]; exact Real.exp_le_exp.mpr hle)).le hq1
  · by_contra hge; push Not at hge
    have hexp : 2 * t ≤ Real.exp w.re := by
      rw [← Real.exp_log (by positivity : 0 < 2 * t)]; exact Real.exp_le_exp.mpr hge
    have hfin : riemannianEDistOf g_m yV q ≠ ⊤ := ne_top_of_lt hq2
    have hlt_r : (riemannianEDistOf g_m yV q).toReal < 2 * t := by
      have h := hq2; rw [← ENNReal.ofReal_toReal hfin] at h
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp h
    have hd_str := pstar_surface_dist_le_riemannianEDist g_m hSmV hIsoV ENNReal.toReal_nonneg
      (by rw [ENNReal.ofReal_toReal hfin])
    simp only [Function.comp_apply, hιV_y] at hd_str; rw [dist_comm, heq] at hd_str
    have hnsq : dist (coordinateToEuclidean (Y (Ψ' w))) (coordinateToEuclidean (Y y)) ^ 2 =
        Real.exp w.re ^ 2 + (u' w) ^ 2 := by
      rw [dist_eq_norm, ← map_sub, ← pstar_orth_norm_eq T hT, hgr,
        coordinateToEuclidean_apply, EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_three, logarithmicGraph, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have hxy : (Complex.exp w).re ^ 2 + (Complex.exp w).im ^ 2 = Real.exp w.re ^ 2 := by
        have h1 : (Complex.exp w).re ^ 2 + (Complex.exp w).im ^ 2 = ‖Complex.exp w‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; ring
        rw [h1, Complex.norm_exp]
      linarith only [hxy]
    have hge_d : Real.exp w.re ≤ dist (coordinateToEuclidean (Y (Ψ' w))) (coordinateToEuclidean (Y y)) :=
      (sq_le_sq₀ (Real.exp_pos _).le dist_nonneg).mp (by nlinarith only [hnsq, sq_nonneg (u' w)])
    linarith only [hd_str, hlt_r, hge_d, hexp]

private theorem pstar_wedge_anchor_bounds
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀)
    {y : M} {s R_loc t : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hε0 : 0 < ε) (hε1000 : ε ≤ 1 / 1000) (hC₁ : 1 ≤ C₁) (hC₂ : 8 ≤ C₂)
    (hp : ThinSlabPairIII11 d C₁ (pstarWedgeR1 N ε C₁) y s)
    (hRloc_ball : dist (coordinateToEuclidean (Y y)) 0 + R_loc < 2 * r)
    (ht_lo : pstarWedgeTMin N ε C₁ * s ≤ t)
    (hRloc_hi : pstarWedgeRlocFac N ε * C₂ * t < R_loc)
    (g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃)
    (oh : ThinSlabOtherHalfData d g)
    {V₀ : Type} [TopologicalSpace V₀] [T2Space V₀] [ChartedSpace ℂ V₀]
    [IsManifold 𝓘(ℝ,ℂ) ∞ V₀] [PreconnectedSpace V₀] [T2Space (TangentBundle 𝓘(ℝ,ℂ) V₀)]
    (g_m : SmoothRiemannianMetric 𝓘(ℝ,ℂ) V₀)
    (ιV : V₀ → M) (yV : V₀) (hιV_y : ιV yV = y)
    (hEmbV : IsEmbedding (Y ∘ ιV))
    (hSmV : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ (Y ∘ ιV))
    (hIsoV : ∀ (q : V₀) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ (Y ∘ ιV)) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ (Y ∘ ιV)) q w⟫ =
      g_m.inner q v w)
    (hRegV : ∀ q : V₀, RegularImmersionChart (Y ∘ ιV) (chartAt ℂ q))
    (hEdistV : ∀ (p : V₀) {ρ : ℝ}, 0 < ρ →
      dist (coordinateToEuclidean (Y (ιV p))) 0 + ρ < 2 * r →
      ∀ q : V₀, riemannianEDistOf g_m p q < ENNReal.ofReal ρ ↔
        thinSlabIntrinsicEDist d (ιV p) (ιV q) < ENNReal.ofReal ρ)
    (liftV : M → V₀) (hlift_eq : ∀ q ∈ V, ιV (liftV q) = q) :
    let lam := pstarWedgeLam N ε
    let R₀ := pstarWedgeR0Fac * s
    let r_in := pstarWedgeRin N ε C₁ * s
    (∀ q : V₀, ιV q ∈ thinSlabExtrinsicBallComponent Y V y (4 * s) →
      riemannianEDistOf g_m yV q ≤ ENNReal.ofReal (pstarSurfaceCoreRadius C₁ * s)) ∧
    (∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N,
      Real.exp w.re ≤ 4 * lam * R₀ → riemannianEDistOf g_m yV (liftV (g.Ψ w)) < ENNReal.ofReal r_in) ∧
    (∀ w ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) oh.α₂ (N - 2),
      Real.exp w.re ≤ 4 * lam * R₀ → riemannianEDistOf g_m yV (liftV (oh.Ψ₂ w)) < ENNReal.ofReal r_in) := by
  intro lam R₀ r_in
  have hs : 0 < s := hp.s_pos
  have hC₁_pos : 0 < C₁ := by linarith only [hC₁]
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have hlam32 : 32 ≤ lam := pstarWedgeLam_ge_32 N ε
  have hR₀Fac_gt : 1 < pstarWedgeR0Fac := pstarWedgeR0Fac_gt_one
  have hRin_ge := pstarWedgeRin_ge_core N ε C₁
  have hRca_ge8 := pstarSurfaceCoreRadius_ge_8 C₁
  have hChs_ge := cm4HalfStableFactor_gt_288048
  have hRin_pos : 0 < r_in := by dsimp only [r_in]; nlinarith only [hRin_ge, hRca_ge8, hChs_ge, hs]
  have h8rin_le_t : 8 * r_in ≤ t := by simpa only [pstarWedgeTMin, r_in, mul_assoc] using ht_lo
  have ht_pos : 0 < t := by linarith only [h8rin_le_t, hRin_pos]
  have h512_Rloc : 512 * C₂ * t < R_loc := by
    have hgt : 512 < pstarWedgeRlocFac N ε := by
      unfold pstarWedgeRlocFac; have h1 : 1 < Real.exp (utsGrowthSheets + 2) := hR₀Fac_gt
      have h2 : 32 ≤ pstarWedgeLam N ε := hlam32; nlinarith only [h1, h2]
    linarith only [mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hgt hC₂_pos) ht_pos, hRloc_hi]
  have h9t_lt_Rloc : 9 * t < R_loc := by nlinarith only [h512_Rloc, hC₂, ht_pos]
  have hRloc_100 : 100 * C₂ * s < R_loc := by
    have h1 : 100 * s < t := by dsimp only [r_in] at h8rin_le_t; nlinarith only [h8rin_le_t, hRin_ge, hRca_ge8, hChs_ge, hs]
    nlinarith only [h1, h512_Rloc, hC₂_pos, ht_pos]
  have h4s_lt : 4 * s < R_loc / (2 * C₂) := by
    rw [lt_div_iff₀ (by positivity : 0 < 2 * C₂)]; nlinarith only [hRloc_100, hC₂_pos, hs]
  have h4lamR0_ge : 128 * s ≤ 4 * lam * R₀ := by
    have h1 : 128 ≤ 4 * lam * pstarWedgeR0Fac := by nlinarith only [hlam32, hR₀Fac_gt]
    dsimp only [R₀]; nlinarith only [h1, hs]
  have hs_le_4lam : s ≤ 4 * lam * R₀ := by linarith only [h4lamR0_ge, hs]
  have hV1 : ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N, g.Ψ w ∈ V :=
    fun w hw => (connectedComponentIn_subset _ _ (g.mapsTo_comp w hw)).1
  have hV2 : ∀ w ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) oh.α₂ (N - 2), oh.Ψ₂ w ∈ V :=
    fun w hw => (connectedComponentIn_subset _ _ (oh.mapsTo_comp₂ w hw)).1
  have hcore_dist : ∀ q : V₀, ιV q ∈ thinSlabExtrinsicBallComponent Y V y (4 * s) →
      riemannianEDistOf g_m yV q ≤ ENNReal.ofReal (pstarSurfaceCoreRadius C₁ * s) := by
    intro q hq
    have hR1_le : pstarSurfaceCoreRadius C₁ ≤ pstarWedgeR1 N ε C₁ := by
      unfold pstarWedgeR1; linarith only [hRin_ge, hRca_ge8, hChs_ge]
    have hca_lt : (pstarSurfaceCoreRadius C₁ + 16 * cm4HalfStableFactor + 1) * s < R_loc := by
      have h2 : pstarSurfaceCoreRadius C₁ + 16 * cm4HalfStableFactor + 1 ≤ pstarWedgeRin N ε C₁ := by
        linarith only [hRin_ge, hRca_ge8, hChs_ge]
      linarith only [h8rin_le_t, mul_le_mul_of_nonneg_right h2 hs.le, h9t_lt_Rloc, hRin_pos, ht_pos]
    have hq8 : ιV q ∈ thinSlabExtrinsicBallComponent Y V y (8 * s) :=
      connectedComponentIn_mono y
        (F := V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' Metric.ball (coordinateToEuclidean (Y y)) (4 * s))
        (G := V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' Metric.ball (coordinateToEuclidean (Y y)) (8 * s))
        (fun p hp => ⟨hp.1, Metric.ball_subset_ball (by linarith only [hs]) hp.2⟩) hq
    have hca_ed := (pstar_surface_chord_arc_core d hC₁_pos (hp.mono hR1_le) (by linarith only [hRloc_ball, hca_lt])).1
      (ιV q) hq8
    have hca_r : dist (coordinateToEuclidean (Y (ιV yV))) 0 + (pstarSurfaceCoreRadius C₁ - 1) * s < 2 * r := by
      rw [hιV_y]; nlinarith only [hRloc_ball, hca_lt, hChs_ge, hs]
    have h1 := (hEdistV yV (by nlinarith only [hRca_ge8, hs]) hca_r q).mpr (by rw [hιV_y]; exact hca_ed)
    exact (h1.trans ((ENNReal.ofReal_lt_ofReal_iff (by nlinarith only [hRca_ge8, hs])).mpr (by linarith only [hs]))).le
  have hrin_big : pstarSurfaceCoreRadius C₁ * s + 4 * Real.pi * (N : ℝ) * s + 2 * (4 * lam * R₀) < r_in := by
    dsimp only [r_in, R₀, pstarWedgeRin]
    have h1 := pstarSurfaceCoreRadius_pos C₁
    have h2 : 0 ≤ 16 * Real.pi * (N : ℝ) := by positivity
    have h3 : 8 * lam * pstarWedgeR0Fac ≤ 16 * lam * pstarWedgeR0Fac := by nlinarith only [hlam32, hR₀Fac_gt]
    have h4 : pstarSurfaceCoreRadius C₁ + 4 * Real.pi * (N : ℝ) + 8 * lam * pstarWedgeR0Fac <
        2 * pstarSurfaceCoreRadius C₁ + 32 * cm4HalfStableFactor + 16 * Real.pi * (N : ℝ) +
        16 * pstarWedgeLam N ε * pstarWedgeR0Fac + 200 := by
      dsimp only [lam] at h3; linarith only [h1, h2, h3, hChs_ge]
    nlinarith only [h4, hs]
  refine ⟨hcore_dist, ?_, ?_⟩
  · intro w hw hw_hi
    obtain ⟨θ₀, hθ₀_lo, hθ₀_hi, hθ₀_ed⟩ := g.near_center
    have hw0_in : (Real.log s : ℂ) + (θ₀ : ℂ) * I ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N :=
      ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [hs]),
       by simp; exact Real.log_lt_log hs (by linarith only [h4s_lt, hs]),
       by simpa using hθ₀_lo, by simpa using hθ₀_hi⟩
    have hanc : riemannianEDistOf g_m yV (liftV (g.Ψ ((Real.log s : ℂ) + (θ₀ : ℂ) * I))) ≤
        ENNReal.ofReal (pstarSurfaceCoreRadius C₁ * s) := by
      have hinside : dist (coordinateToEuclidean (Y (ιV yV))) 0 + pstarSurfaceCoreRadius C₁ * s < 2 * r := by
        rw [hιV_y]; have h1 : pstarSurfaceCoreRadius C₁ * s < r_in := by dsimp only [r_in]; nlinarith only [hRin_ge, hRca_ge8, hChs_ge, hs]
        linarith only [h1, h8rin_le_t, h9t_lt_Rloc, hRloc_ball, hRin_pos, ht_pos]
      exact ((hEdistV yV (by nlinarith only [hRca_ge8, hs]) hinside _).mpr (by
        rw [hιV_y, hlift_eq _ (hV1 _ hw0_in)]
        exact hθ₀_ed.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by nlinarith only [hRca_ge8, hs])).mpr (by nlinarith only [hRca_ge8, hs])))).le
    have hbd := pstar_wedge_graph_dist_le_any g_m hEmbV hSmV hIsoV hRegV yV g.mg.orthogonal
      g.mg.smooth (fun z hz => by
        change g.T (Y (ιV (liftV (g.Ψ z))) - Y (ιV yV)) = _; rw [hlift_eq _ (hV1 z hz), hιV_y]; exact g.mg.graph z hz)
      g.mg.gradient hs (by linarith only [hRca_ge8]) hε0.le hε1000 (by positivity) (by linarith only [hs])
      (by linarith only [h4s_lt, hs]) hs_le_4lam hθ₀_lo hθ₀_hi hanc hw hw_hi
    exact hbd.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hRin_pos).mpr hrin_big)
  · intro w hw hw_hi
    obtain ⟨θ₂, hθ₂_lo, hθ₂_hi, hθ₂_comp⟩ := oh.near_center₂
    have hw0_in : (Real.log s : ℂ) + (θ₂ : ℂ) * I ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) oh.α₂ (N - 2) :=
      ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [hs]),
       by simp; exact Real.log_lt_log hs (by
         rw [lt_div_iff₀ (by positivity : 0 < 4 * C₂)]; nlinarith only [hRloc_100, hC₂_pos, hs]),
       by simpa using hθ₂_lo, by simpa using hθ₂_hi⟩
    have hanc : riemannianEDistOf g_m yV (liftV (oh.Ψ₂ ((Real.log s : ℂ) + (θ₂ : ℂ) * I))) ≤
        ENNReal.ofReal (pstarSurfaceCoreRadius C₁ * s) :=
      hcore_dist _ (by rw [hlift_eq _ (hV2 _ hw0_in)]; exact hθ₂_comp)
    have hbd := pstar_wedge_graph_dist_le_any g_m hEmbV hSmV hIsoV hRegV yV oh.mg₂.orthogonal
      oh.mg₂.smooth (fun z hz => by
        change g.T (Y (ιV (liftV (oh.Ψ₂ z))) - Y (ιV yV)) = _; rw [hlift_eq _ (hV2 z hz), hιV_y]; exact oh.mg₂.graph z hz)
      oh.mg₂.gradient hs (by linarith only [hRca_ge8]) (by norm_num) le_rfl (by positivity) (by linarith only [hs])
      (by rw [lt_div_iff₀ (by positivity : 0 < 4 * C₂)]; nlinarith only [hRloc_100, hC₂_pos, hs])
      hs_le_4lam hθ₂_lo hθ₂_hi hanc hw hw_hi
    refine hbd.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hRin_pos).mpr ?_)
    have hN2_le : ((N - 2 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 2
    have h4pis : 0 < 4 * Real.pi * s := by positivity
    have hle_pi : 4 * Real.pi * ((N - 2 : ℕ) : ℝ) * s ≤ 4 * Real.pi * (N : ℝ) * s := by nlinarith only [hN2_le, h4pis]
    linarith only [hrin_big, hle_pi]

private theorem pstar_wedge_containment_clopen
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀)
    {y : M} {s R_loc t : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hN : 2 * utsGrowthSheets + 24 ≤ (N : ℝ))
    (hs : 0 < s) (hC₂ : 8 ≤ C₂)
    (g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃)
    (oh : ThinSlabOtherHalfData d g)
    {V₀ : Type} [TopologicalSpace V₀] [T2Space V₀] [ChartedSpace ℂ V₀]
    [IsManifold 𝓘(ℝ,ℂ) ∞ V₀] [PreconnectedSpace V₀] [T2Space (TangentBundle 𝓘(ℝ,ℂ) V₀)]
    (g_m : SmoothRiemannianMetric 𝓘(ℝ,ℂ) V₀)
    (ιV : V₀ → M) (yV : V₀) (hιV_y : ιV yV = y)
    (hιV_cont : Continuous ιV) (hιV_inj : Function.Injective ιV) (hInd : IsInducing ιV)
    (hSmV : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ (Y ∘ ιV))
    (hIsoV : ∀ (q : V₀) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ (Y ∘ ιV)) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ (Y ∘ ιV)) q w⟫ =
      g_m.inner q v w)
    (liftV : M → V₀) (hlift_eq : ∀ q ∈ V, ιV (liftV q) = q)
    {a₀ r_in : ℝ} (ha₀_ge : 128 * s ≤ a₀) (_hrin_pos : 0 < r_in) (ht_pos : 0 < t)
    (h512_Rloc : 512 * C₂ * t < R_loc) (hcore_lt_rin : pstarSurfaceCoreRadius C₁ * s < r_in)
    {U_w Ann : Set V₀} (hUw_conn : IsPreconnected U_w)
    (hUw_sub_Ann : U_w ⊆ Ann) (hAnn_open : IsOpen Ann)
    (hAnn_spec : ∀ q ∈ Ann, ENNReal.ofReal r_in < riemannianEDistOf g_m yV q ∧
      riemannianEDistOf g_m yV q < ENNReal.ofReal (2 * t))
    (hopen_img1 : ∀ W : Set ℂ, IsOpen W → W ⊆ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N → IsOpen (g.Ψ '' W))
    (hopen_img2 : ∀ W : Set ℂ, IsOpen W → W ⊆ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) oh.α₂ (N - 2) → IsOpen (oh.Ψ₂ '' W))
    (hdich_bot₁ : (∀ w ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) g.α 1, g.Ψ w ∈ oh.SigmaMinus) ∨
      Disjoint (g.Ψ '' almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) g.α 1) oh.SigmaMinus)
    (hdich_top₁ : (∀ w ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) (g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ)) 1, g.Ψ w ∈ oh.SigmaMinus) ∨
      Disjoint (g.Ψ '' almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) (g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ)) 1) oh.SigmaMinus)
    (hdich_bot₂ : (∀ w ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) oh.α₂ 1, oh.Ψ₂ w ∈ oh.SigmaMinus) ∨
      Disjoint (oh.Ψ₂ '' almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) oh.α₂ 1) oh.SigmaMinus)
    (hdich_top₂ : (∀ w ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) (oh.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ)) 1, oh.Ψ₂ w ∈ oh.SigmaMinus) ∨
      Disjoint (oh.Ψ₂ '' almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) (oh.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ)) 1) oh.SigmaMinus)
    (hcore_dist : ∀ q : V₀, ιV q ∈ thinSlabExtrinsicBallComponent Y V y (4 * s) →
      riemannianEDistOf g_m yV q ≤ ENNReal.ofReal (pstarSurfaceCoreRadius C₁ * s))
    (hanchor1 : ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N,
      Real.exp w.re ≤ a₀ → riemannianEDistOf g_m yV (liftV (g.Ψ w)) < ENNReal.ofReal r_in)
    (hanchor2 : ∀ w ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) oh.α₂ (N - 2),
      Real.exp w.re ≤ a₀ → riemannianEDistOf g_m yV (liftV (oh.Ψ₂ w)) < ENNReal.ofReal r_in)
    {φ₁ φ₂ : ℝ → ℝ}
    (hφ₁_cont : ContinuousOn φ₁ (Icc (Real.log a₀) (Real.log (2 * t))))
    (hφ₂_cont : ContinuousOn φ₂ (Icc (Real.log a₀) (Real.log (2 * t))))
    (hφ₁_abs : ∀ x ∈ Icc (Real.log a₀) (Real.log (2 * t)), |φ₁ x - pstarMidAngle g.α N| < Real.pi + 1 / 10)
    (hφ₂_abs : ∀ x ∈ Icc (Real.log a₀) (Real.log (2 * t)), |φ₂ x - pstarMidAngle oh.α₂ (N - 2)| < Real.pi + 1 / 10)
    (hnot_on_ray1 : ∀ q ∈ U_w, ∀ x ∈ Icc (Real.log a₀) (Real.log (2 * t)), ιV q ≠ g.Ψ ((x : ℂ) + (φ₁ x : ℂ) * I))
    (hnot_on_ray2 : ∀ q ∈ U_w, ∀ x ∈ Icc (Real.log a₀) (Real.log (2 * t)), ιV q ≠ oh.Ψ₂ ((x : ℂ) + (φ₂ x : ℂ) * I))
    {q₀ : V₀} (hq₀_U : q₀ ∈ U_w) (hq₀_S : ιV q₀ ∈ oh.SigmaMinus) :
    let P_bot₁ : Prop := ∀ w ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) g.α 1, g.Ψ w ∈ oh.SigmaMinus
    let P_top₁ : Prop := ∀ w ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) (g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ)) 1, g.Ψ w ∈ oh.SigmaMinus
    let P_bot₂ : Prop := ∀ w ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) oh.α₂ 1, oh.Ψ₂ w ∈ oh.SigmaMinus
    let P_top₂ : Prop := ∀ w ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) (oh.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ)) 1, oh.Ψ₂ w ∈ oh.SigmaMinus
    ∀ q ∈ U_w,
      ιV q ∈ oh.SigmaMinus ∨
      (P_bot₁ ∧ ∃ w : ℂ, Real.log a₀ < w.re ∧ w.re < Real.log (2 * t) ∧ g.α + Real.pi < w.im ∧ w.im < φ₁ w.re ∧ ιV q = g.Ψ w) ∨
      (P_top₁ ∧ ∃ w : ℂ, Real.log a₀ < w.re ∧ w.re < Real.log (2 * t) ∧ φ₁ w.re < w.im ∧ w.im < g.α + 2 * Real.pi * (N : ℝ) - Real.pi ∧ ιV q = g.Ψ w) ∨
      (P_bot₂ ∧ ∃ w : ℂ, Real.log a₀ < w.re ∧ w.re < Real.log (2 * t) ∧ oh.α₂ + Real.pi < w.im ∧ w.im < φ₂ w.re ∧ ιV q = oh.Ψ₂ w) ∨
      (P_top₂ ∧ ∃ w : ℂ, Real.log a₀ < w.re ∧ w.re < Real.log (2 * t) ∧ φ₂ w.re < w.im ∧ w.im < oh.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi ∧ ιV q = oh.Ψ₂ w) := by
  classical
  intro P_bot₁ P_top₁ P_bot₂ P_top₂
  have hpi := Real.pi_pos
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have ha₀_pos : 0 < a₀ := by linarith only [ha₀_ge, hs]
  have hRloc_pos : 0 < R_loc := by nlinarith only [h512_Rloc, hC₂_pos, ht_pos]
  have hN4 : 4 ≤ N := by
    have : (4 : ℝ) ≤ (N : ℝ) := by linarith only [hN, utsGrowthSheets_gt_ten]
    exact_mod_cast this
  have hN20 : (20 : ℝ) ≤ ((N - 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; linarith only [hN, utsGrowthSheets_gt_ten]
  have hN1_eq : g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ) + 2 * Real.pi = g.α + 2 * Real.pi * (N : ℝ) := by
    have : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast (by omega : N - 1 + 1 = N)
    nlinarith only [this, hpi]
  have hN2_eq : g.α + 2 * Real.pi + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) = g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ) := by
    have : ((N - 2 : ℕ) : ℝ) + 1 = ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N - 2 + 1 = N - 1)
    nlinarith only [this, hpi]
  have hN3_eq : oh.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ) + 2 * Real.pi = oh.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) := by
    have : ((N - 3 : ℕ) : ℝ) + 1 = ((N - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : N - 3 + 1 = N - 2)
    nlinarith only [this, hpi]
  have hN4_eq : oh.α₂ + 2 * Real.pi + 2 * Real.pi * ((N - 4 : ℕ) : ℝ) = oh.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ) := by
    have : ((N - 4 : ℕ) : ℝ) + 1 = ((N - 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : N - 4 + 1 = N - 3)
    nlinarith only [this, hpi]
  have hmid₁_m : g.α + 8 * Real.pi ≤ pstarMidAngle g.α N ∧
      pstarMidAngle g.α N + 8 * Real.pi ≤ g.α + 2 * Real.pi * (N : ℝ) := by
    have hm := pstar_midAngle_margins (α := g.α) (N := N) hN
    exact ⟨by nlinarith only [hm.2.2.1, utsGrowthSheets_gt_ten, hpi],
           by nlinarith only [hm.2.2.2, utsGrowthSheets_gt_ten, hpi]⟩
  have hmid₂_m : oh.α₂ + 8 * Real.pi ≤ pstarMidAngle oh.α₂ (N - 2) ∧
      pstarMidAngle oh.α₂ (N - 2) + 8 * Real.pi ≤ oh.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) := by
    have h2pi : 0 < 2 * Real.pi := by positivity
    set m : ℤ := Int.floor ((oh.α₂ + Real.pi * ((N - 2 : ℕ) : ℝ)) / (2 * Real.pi))
    have hm_le : (m : ℝ) * (2 * Real.pi) ≤ oh.α₂ + Real.pi * ((N - 2 : ℕ) : ℝ) := (le_div_iff₀ h2pi).mp (Int.floor_le _)
    have hm_gt : oh.α₂ + Real.pi * ((N - 2 : ℕ) : ℝ) < ((m : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one _)
    have heq : pstarMidAngle oh.α₂ (N - 2) = (m : ℝ) * (2 * Real.pi) := by unfold pstarMidAngle pstarMidTurnIndex; push_cast; ring
    rw [heq]; exact ⟨by nlinarith only [hm_gt, hN20, hpi], by nlinarith only [hm_le, hN20, hpi]⟩
  have hV1 : ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N, g.Ψ w ∈ V :=
    fun w hw => (connectedComponentIn_subset _ _ (g.mapsTo_comp w hw)).1
  have hV2 : ∀ w ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) oh.α₂ (N - 2), oh.Ψ₂ w ∈ V :=
    fun w hw => (connectedComponentIn_subset _ _ (oh.mapsTo_comp₂ w hw)).1
  have hrect_sub1 : ∀ {w : ℂ}, Real.log a₀ ≤ w.re → w.re ≤ Real.log (2 * t) →
      g.α + Real.pi ≤ w.im → w.im ≤ g.α + 2 * Real.pi * (N : ℝ) - Real.pi →
      w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N := fun h1 h2 h3 h4 =>
    ⟨(Real.log_lt_log (by positivity) (by linarith only [ha₀_ge, hs])).trans_le h1,
     h2.trans_lt (Real.log_lt_log (by positivity) (by rw [lt_div_iff₀ (by positivity : 0 < 2 * C₂)]; nlinarith only [h512_Rloc, hC₂_pos, ht_pos])),
     by linarith only [h3, hpi], by linarith only [h4, hpi]⟩
  have hrect_sub2 : ∀ {w : ℂ}, Real.log a₀ ≤ w.re → w.re ≤ Real.log (2 * t) →
      oh.α₂ + Real.pi ≤ w.im → w.im ≤ oh.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi →
      w ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) oh.α₂ (N - 2) := fun h1 h2 h3 h4 =>
    ⟨(Real.log_lt_log (by positivity) (by linarith only [ha₀_ge, hs])).trans_le h1,
     h2.trans_lt (Real.log_lt_log (by positivity) (by rw [lt_div_iff₀ (by positivity : 0 < 4 * C₂)]; nlinarith only [h512_Rloc, hC₂_pos, ht_pos])),
     by linarith only [h3, hpi], by linarith only [h4, hpi]⟩
  have hφ1_bd : ∀ x ∈ Icc (Real.log a₀) (Real.log (2 * t)),
      g.α + Real.pi ≤ φ₁ x ∧ φ₁ x ≤ g.α + 2 * Real.pi * (N : ℝ) - Real.pi := fun x hx =>
    ⟨by linarith only [(abs_lt.mp (hφ₁_abs x hx)).1, hmid₁_m.1, Real.pi_gt_three],
     by linarith only [(abs_lt.mp (hφ₁_abs x hx)).2, hmid₁_m.2, Real.pi_gt_three]⟩
  have hφ2_bd : ∀ x ∈ Icc (Real.log a₀) (Real.log (2 * t)),
      oh.α₂ + Real.pi ≤ φ₂ x ∧ φ₂ x ≤ oh.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi := fun x hx =>
    ⟨by linarith only [(abs_lt.mp (hφ₂_abs x hx)).1, hmid₂_m.1, Real.pi_gt_three],
     by linarith only [(abs_lt.mp (hφ₂_abs x hx)).2, hmid₂_m.2, Real.pi_gt_three]⟩
  have hlog_buf_lo : Real.log (5 * s) < Real.log a₀ := Real.log_lt_log (by positivity) (by linarith only [ha₀_ge, hs])
  have hlog_buf_hi : Real.log (2 * t) < Real.log (R_loc / (6 * C₂)) :=
    Real.log_lt_log (by positivity) (by rw [lt_div_iff₀ (by positivity : 0 < 6 * C₂)]; nlinarith only [h512_Rloc, hC₂_pos, ht_pos])
  set P1b : Set M := if P_bot₁ then g.Ψ '' pstarWedgeBotStrip (Real.log a₀) (Real.log (2 * t)) (g.α + Real.pi) φ₁ else ∅
  set P1t : Set M := if P_top₁ then g.Ψ '' pstarWedgeTopStrip (Real.log a₀) (Real.log (2 * t)) (g.α + 2 * Real.pi * (N : ℝ) - Real.pi) φ₁ else ∅
  set P2b : Set M := if P_bot₂ then oh.Ψ₂ '' pstarWedgeBotStrip (Real.log a₀) (Real.log (2 * t)) (oh.α₂ + Real.pi) φ₂ else ∅
  set P2t : Set M := if P_top₂ then oh.Ψ₂ '' pstarWedgeTopStrip (Real.log a₀) (Real.log (2 * t)) (oh.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi) φ₂ else ∅
  set U_good : Set M := oh.SigmaMinus ∪ P1b ∪ P1t ∪ P2b ∪ P2t
  have hUgood_open : IsOpen U_good := by
    refine (((oh.open_SigmaMinus.union ?_).union ?_).union ?_).union ?_
    · dsimp only [P1b]; split_ifs
      · exact hopen_img1 _ (pstar_open_half_strips (lo := g.α + Real.pi) (hi := g.α + 2 * Real.pi * (N : ℝ) - Real.pi) hφ₁_cont).1
          fun w hw => hrect_sub1 hw.1.le hw.2.1.le hw.2.2.1.le (hw.2.2.2.le.trans (hφ1_bd w.re ⟨hw.1.le, hw.2.1.le⟩).2)
      · exact isOpen_empty
    · dsimp only [P1t]; split_ifs
      · exact hopen_img1 _ (pstar_open_half_strips (lo := g.α + Real.pi) (hi := g.α + 2 * Real.pi * (N : ℝ) - Real.pi) hφ₁_cont).2
          fun w hw => hrect_sub1 hw.1.le hw.2.1.le ((hφ1_bd w.re ⟨hw.1.le, hw.2.1.le⟩).1.trans hw.2.2.1.le) hw.2.2.2.le
      · exact isOpen_empty
    · dsimp only [P2b]; split_ifs
      · exact hopen_img2 _ (pstar_open_half_strips (lo := oh.α₂ + Real.pi) (hi := oh.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi) hφ₂_cont).1
          fun w hw => hrect_sub2 hw.1.le hw.2.1.le hw.2.2.1.le (hw.2.2.2.le.trans (hφ2_bd w.re ⟨hw.1.le, hw.2.1.le⟩).2)
      · exact isOpen_empty
    · dsimp only [P2t]; split_ifs
      · exact hopen_img2 _ (pstar_open_half_strips (lo := oh.α₂ + Real.pi) (hi := oh.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi) hφ₂_cont).2
          fun w hw => hrect_sub2 hw.1.le hw.2.1.le ((hφ2_bd w.re ⟨hw.1.le, hw.2.1.le⟩).1.trans hw.2.2.1.le) hw.2.2.2.le
      · exact isOpen_empty
  have hre1 : ∀ v ∈ Ann, ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N,
      ιV v = g.Ψ w → Real.log a₀ < w.re ∧ w.re < Real.log (2 * t) := fun v hv w hw heq =>
    pstar_wedge_re_strict_ann g_m ιV yV hιV_y hSmV hIsoV g.mg.orthogonal ha₀_pos ht_pos
      (hAnn_spec v hv).1 (hAnn_spec v hv).2 (g.mg.graph w hw)
      (fun hle => by have hv_eq := hιV_inj ((hlift_eq _ (hV1 w hw)).trans heq.symm); rw [← hv_eq]; exact hanchor1 w hw hle) heq
  have hre2 : ∀ v ∈ Ann, ∀ w ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) oh.α₂ (N - 2),
      ιV v = oh.Ψ₂ w → Real.log a₀ < w.re ∧ w.re < Real.log (2 * t) := fun v hv w hw heq =>
    pstar_wedge_re_strict_ann g_m ιV yV hιV_y hSmV hIsoV oh.mg₂.orthogonal ha₀_pos ht_pos
      (hAnn_spec v hv).1 (hAnn_spec v hv).2 (oh.mg₂.graph w hw)
      (fun hle => by have hv_eq := hιV_inj ((hlift_eq _ (hV2 w hw)).trans heq.symm); rw [← hv_eq]; exact hanchor2 w hw hle) heq
  let S : Set U_w := {p : U_w | ιV p.1 ∈ U_good}
  have hS_open : IsOpen S := hUgood_open.preimage (hιV_cont.comp continuous_subtype_val)
  have hS_closed : IsClosed S := by
    rw [← closure_subset_iff_isClosed]; intro p hp_cl; by_contra hp_not
    have hp_ann : p.1 ∈ Ann := hUw_sub_Ann p.2
    have hp_clM : ιV p.1 ∈ closure U_good := by
      rw [_root_.mem_closure_iff] at hp_cl ⊢; intro O hOo hpO
      obtain ⟨z, hzO, hzS⟩ := hp_cl ((fun x : U_w => ιV x.1) ⁻¹' O)
        (hOo.preimage (hιV_cont.comp continuous_subtype_val)) hpO
      exact ⟨ιV z.1, hzO, hzS⟩
    have hp_nS : ιV p.1 ∉ oh.SigmaMinus := fun h => hp_not (Or.inl (Or.inl (Or.inl (Or.inl h))))
    have hp_rad : dist (coordinateToEuclidean (Y (ιV p.1))) (coordinateToEuclidean (Y y)) < R_loc / (5 * C₂) := by
      have hd := pstar_surface_dist_le_riemannianEDist g_m hSmV hIsoV (by positivity) (hAnn_spec p.1 hp_ann).2.le
      simp only [Function.comp_apply, hιV_y] at hd; rw [dist_comm] at hd
      have hlt : 2 * t < R_loc / (5 * C₂) := by rw [lt_div_iff₀ (by positivity : 0 < 5 * C₂)]; nlinarith only [h512_Rloc, hC₂_pos, ht_pos]
      linarith only [hd, hlt]
    simp only [U_good, closure_union] at hp_clM
    rcases hp_clM with (((hS_cl | h1b_cl) | h1t_cl) | h2b_cl) | h2t_cl
    · have hfr : ιV p.1 ∈ frontier oh.SigmaMinus := ⟨hS_cl, by rwa [oh.open_SigmaMinus.interior_eq]⟩
      rcases oh.frontier_sub_core (ιV p.1) hfr hp_rad with hin_cl | hcore_cl
      · rw [closure_union] at hin_cl
        rcases hin_cl with hcl1 | hcl2
        · have hN_sub : N - 2 + 1 = N - 1 := by omega
          have hN_sub2 : N - 2 + 2 = N := by omega
          have hcl1' : ιV p.1 ∈ closure (g.Ψ '' {w : ℂ | w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N ∧
              g.α + 2 * Real.pi < w.im ∧ w.im < g.α + 2 * Real.pi * (((N - 2) + 1 : ℕ) : ℝ)}) :=
            closure_mono (image_mono (show almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) (g.α + 2 * Real.pi) (N - 2) ⊆
              {w : ℂ | w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N ∧
                g.α + 2 * Real.pi < w.im ∧ w.im < g.α + 2 * Real.pi * (((N - 2) + 1 : ℕ) : ℝ)} from
              fun w hw => ⟨⟨hw.1, hw.2.1, by linarith only [hw.2.2.1, hpi],
                by linarith only [hw.2.2.2, hN2_eq, hN1_eq, hpi]⟩, hw.2.2.1, by rw [hN_sub]; linarith only [hw.2.2.2, hN2_eq]⟩)) hcl1
          obtain ⟨w, hre_lo, hre_hi, hw_eq, ⟨hPb, hbot⟩ | ⟨hPt, htop⟩⟩ :=
            pstar_wedge_inner_seam_case oh.open_SigmaMinus oh.open_E oh.disjoint_E_SigmaMinus
              hιV_cont hInd (K_in := N - 2) (α' := g.α) (by linarith only [hN20]) hlog_buf_lo hlog_buf_hi
              (fun w h1 h2 h3 h4 => hrect_sub1 h1 h2 (by linarith only [h3, hpi]) (by rw [hN_sub] at h4; linarith only [h4, hN1_eq, hpi]))
              (fun w h1 h2 h3 h4 => ⟨(Real.log_lt_log (by positivity) (by linarith only [hs])).trans h1,
                h2.trans (Real.log_lt_log (by positivity) (div_lt_div_of_pos_left hRloc_pos (by positivity) (by linarith only [hC₂]))),
                h3, by rwa [hN_sub2] at h4⟩)
              g.mg.continuous hopen_img1
              (fun w hw h1 h2 => oh.graph_sub_E w ⟨hw.1, hw.2.1, h1, by rw [hN_sub] at h2; linarith only [h2, hN2_eq]⟩)
              Ann hAnn_open (fun w hw => ⟨liftV (g.Ψ w), hlift_eq _ (hV1 w hw)⟩)
              hre1
              (by simpa only [almostFlatLogRegion, Nat.cast_one, mul_one] using hdich_bot₁)
              (by simpa only [almostFlatLogRegion, Nat.cast_one, mul_one, hN_sub, hN_sub2, hN1_eq] using hdich_top₁)
              hp_ann hS_cl hcl1'
          · have hPb' : P_bot₁ := by simpa only [P_bot₁, almostFlatLogRegion, Nat.cast_one, mul_one] using hPb
            have hm := hφ₁_abs w.re ⟨hre_lo.le, hre_hi.le⟩
            exact hp_not (Or.inl (Or.inl (Or.inl (Or.inr (by
              dsimp only [P1b]; simp only [hPb', ↓reduceIte]
              exact ⟨w, ⟨hre_lo, hre_hi, by linarith only [hbot, hpi], by linarith only [hbot, (abs_lt.mp hm).1, hmid₁_m.1, Real.pi_gt_three]⟩, hw_eq.symm⟩)))))
          · have hPt' : P_top₁ := by simpa only [P_top₁, almostFlatLogRegion, Nat.cast_one, mul_one, hN_sub, hN_sub2, hN1_eq] using hPt
            have hm := hφ₁_abs w.re ⟨hre_lo.le, hre_hi.le⟩
            rw [hN_sub] at htop
            exact hp_not (Or.inl (Or.inl (Or.inr (by
              dsimp only [P1t]; simp only [hPt', ↓reduceIte]
              exact ⟨w, ⟨hre_lo, hre_hi, by linarith only [htop, (abs_lt.mp hm).2, hmid₁_m.2, hN1_eq, Real.pi_gt_three],
                by linarith only [htop, hN1_eq, hpi]⟩, hw_eq.symm⟩))))
        · have hN_sub : N - 4 + 1 = N - 3 := by omega
          have hN_sub2 : N - 4 + 2 = N - 2 := by omega
          have hN4_ge2 : (2 : ℝ) ≤ ((N - 4 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega)]; push_cast; linarith only [hN, utsGrowthSheets_gt_ten]
          have hcl2' : ιV p.1 ∈ closure (oh.Ψ₂ '' {w : ℂ | w ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) oh.α₂ (N - 2) ∧
              oh.α₂ + 2 * Real.pi < w.im ∧ w.im < oh.α₂ + 2 * Real.pi * (((N - 4) + 1 : ℕ) : ℝ)}) :=
            closure_mono (image_mono (show almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) (oh.α₂ + 2 * Real.pi) (N - 4) ⊆
              {w : ℂ | w ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) oh.α₂ (N - 2) ∧
                oh.α₂ + 2 * Real.pi < w.im ∧ w.im < oh.α₂ + 2 * Real.pi * (((N - 4) + 1 : ℕ) : ℝ)} from
              fun w hw => ⟨⟨hw.1, hw.2.1, by linarith only [hw.2.2.1, hpi],
                by linarith only [hw.2.2.2, hN4_eq, hN3_eq, hpi]⟩, hw.2.2.1, by rw [hN_sub]; linarith only [hw.2.2.2, hN4_eq]⟩)) hcl2
          obtain ⟨w, hre_lo, hre_hi, hw_eq, ⟨hPb, hbot⟩ | ⟨hPt, htop⟩⟩ :=
            pstar_wedge_inner_seam_case oh.open_SigmaMinus oh.open_E oh.disjoint_E_SigmaMinus
              hιV_cont hInd (K_in := N - 4) (α' := oh.α₂) hN4_ge2 hlog_buf_lo hlog_buf_hi
              (fun w h1 h2 h3 h4 => hrect_sub2 h1 h2 (by linarith only [h3, hpi]) (by rw [hN_sub] at h4; linarith only [h4, hN3_eq, hpi]))
              (fun w h1 h2 h3 h4 => ⟨(Real.log_lt_log (by positivity) (by linarith only [hs])).trans h1,
                h2.trans (Real.log_lt_log (by positivity) (div_lt_div_of_pos_left hRloc_pos (by positivity) (by linarith only [hC₂]))),
                h3, by rwa [hN_sub2] at h4⟩)
              oh.mg₂.continuous hopen_img2
              (fun w hw h1 h2 => oh.graph₂_sub_E w ⟨hw.1, hw.2.1, h1, by rw [hN_sub] at h2; linarith only [h2, hN4_eq]⟩)
              Ann hAnn_open (fun w hw => ⟨liftV (oh.Ψ₂ w), hlift_eq _ (hV2 w hw)⟩)
              hre2
              (by simpa only [almostFlatLogRegion, Nat.cast_one, mul_one] using hdich_bot₂)
              (by simpa only [almostFlatLogRegion, Nat.cast_one, mul_one, hN_sub, hN_sub2, hN3_eq] using hdich_top₂)
              hp_ann hS_cl hcl2'
          · have hPb' : P_bot₂ := by simpa only [P_bot₂, almostFlatLogRegion, Nat.cast_one, mul_one] using hPb
            have hm := hφ₂_abs w.re ⟨hre_lo.le, hre_hi.le⟩
            exact hp_not (Or.inl (Or.inr (by
              dsimp only [P2b]; simp only [hPb', ↓reduceIte]
              exact ⟨w, ⟨hre_lo, hre_hi, by linarith only [hbot, hpi], by linarith only [hbot, (abs_lt.mp hm).1, hmid₂_m.1, Real.pi_gt_three]⟩, hw_eq.symm⟩)))
          · have hPt' : P_top₂ := by simpa only [P_top₂, almostFlatLogRegion, Nat.cast_one, mul_one, hN_sub, hN_sub2, hN3_eq] using hPt
            have hm := hφ₂_abs w.re ⟨hre_lo.le, hre_hi.le⟩
            rw [hN_sub] at htop
            exact hp_not (Or.inr (by
              dsimp only [P2t]; simp only [hPt', ↓reduceIte]
              exact ⟨w, ⟨hre_lo, hre_hi, by linarith only [htop, (abs_lt.mp hm).2, hmid₂_m.2, hN3_eq, Real.pi_gt_three],
                by linarith only [htop, hN3_eq, hpi]⟩, hw_eq.symm⟩))
      · have hp_clV : p.1 ∈ closure (ιV ⁻¹' thinSlabExtrinsicBallComponent Y V y (4 * s)) := by
          rw [_root_.mem_closure_iff]; intro OV hOVo hpOV
          rw [hInd.isOpen_iff] at hOVo; obtain ⟨OM, hOMo, rfl⟩ := hOVo
          obtain ⟨m, hmOM, hmC⟩ := _root_.mem_closure_iff.mp hcore_cl OM hOMo hpOV
          have hmV : m ∈ V := (connectedComponentIn_subset _ _ hmC).1
          exact ⟨liftV m, by rw [mem_preimage, hlift_eq _ hmV]; exact hmOM,
            by rw [mem_preimage, hlift_eq _ hmV]; exact hmC⟩
        have hle_core : riemannianEDistOf g_m yV p.1 ≤ ENNReal.ofReal (pstarSurfaceCoreRadius C₁ * s) :=
          closure_minimal hcore_dist
            (intrinsic_surface_closed_ball_isClosed g_m yV (by have := pstarSurfaceCoreRadius_pos C₁; positivity)) hp_clV
        exact not_lt_of_ge (hle_core.trans (ENNReal.ofReal_le_ofReal hcore_lt_rin.le)) (hAnn_spec p.1 hp_ann).1
    · obtain ⟨hPb, w, hre_lo, hre_hi, hpi_eq | ⟨hpi_lt, hφ_lt⟩, hw_eq⟩ :=
        (pstar_wedge_halfstrip_closure_mem (m := ιV p.1) hφ₁_cont hφ1_bd g.mg.continuous
          (fun w h1 h2 h3 h4 => hrect_sub1 h1 h2 h3 h4) (hre1 p.1 hp_ann) (hnot_on_ray1 p.1 p.2)).1 h1b_cl
      · exact hp_nS (hw_eq ▸ hPb w ⟨hlog_buf_lo.trans hre_lo, hre_hi.trans hlog_buf_hi,
          by linarith only [hpi_eq, hpi], by simp only [Nat.cast_one, mul_one]; linarith only [hpi_eq, hpi]⟩)
      · exact hp_not (Or.inl (Or.inl (Or.inl (Or.inr (by dsimp only [P1b]; simp only [hPb, ↓reduceIte]; exact ⟨w, ⟨hre_lo, hre_hi, hpi_lt, hφ_lt⟩, hw_eq.symm⟩)))))
    · obtain ⟨hPt, w, hre_lo, hre_hi, hpi_eq | ⟨hφ_lt, hpi_lt⟩, hw_eq⟩ :=
        (pstar_wedge_halfstrip_closure_mem (m := ιV p.1) hφ₁_cont hφ1_bd g.mg.continuous
          (fun w h1 h2 h3 h4 => hrect_sub1 h1 h2 h3 h4) (hre1 p.1 hp_ann) (hnot_on_ray1 p.1 p.2)).2 h1t_cl
      · exact hp_nS (hw_eq ▸ hPt w ⟨hlog_buf_lo.trans hre_lo, hre_hi.trans hlog_buf_hi,
          by linarith only [hpi_eq, hN1_eq, hpi], by simp only [Nat.cast_one, mul_one]; linarith only [hpi_eq, hN1_eq, hpi]⟩)
      · exact hp_not (Or.inl (Or.inl (Or.inr (by dsimp only [P1t]; simp only [hPt, ↓reduceIte]; exact ⟨w, ⟨hre_lo, hre_hi, hφ_lt, hpi_lt⟩, hw_eq.symm⟩))))
    · obtain ⟨hPb, w, hre_lo, hre_hi, hpi_eq | ⟨hpi_lt, hφ_lt⟩, hw_eq⟩ :=
        (pstar_wedge_halfstrip_closure_mem (m := ιV p.1) hφ₂_cont hφ2_bd oh.mg₂.continuous
          (fun w h1 h2 h3 h4 => hrect_sub2 h1 h2 h3 h4) (hre2 p.1 hp_ann) (hnot_on_ray2 p.1 p.2)).1 h2b_cl
      · exact hp_nS (hw_eq ▸ hPb w ⟨hlog_buf_lo.trans hre_lo, hre_hi.trans hlog_buf_hi,
          by linarith only [hpi_eq, hpi], by simp only [Nat.cast_one, mul_one]; linarith only [hpi_eq, hpi]⟩)
      · exact hp_not (Or.inl (Or.inr (by dsimp only [P2b]; simp only [hPb, ↓reduceIte]; exact ⟨w, ⟨hre_lo, hre_hi, hpi_lt, hφ_lt⟩, hw_eq.symm⟩)))
    · obtain ⟨hPt, w, hre_lo, hre_hi, hpi_eq | ⟨hφ_lt, hpi_lt⟩, hw_eq⟩ :=
        (pstar_wedge_halfstrip_closure_mem (m := ιV p.1) hφ₂_cont hφ2_bd oh.mg₂.continuous
          (fun w h1 h2 h3 h4 => hrect_sub2 h1 h2 h3 h4) (hre2 p.1 hp_ann) (hnot_on_ray2 p.1 p.2)).2 h2t_cl
      · exact hp_nS (hw_eq ▸ hPt w ⟨hlog_buf_lo.trans hre_lo, hre_hi.trans hlog_buf_hi,
          by linarith only [hpi_eq, hN3_eq, hpi], by simp only [Nat.cast_one, mul_one]; linarith only [hpi_eq, hN3_eq, hpi]⟩)
      · exact hp_not (Or.inr (by dsimp only [P2t]; simp only [hPt, ↓reduceIte]; exact ⟨w, ⟨hre_lo, hre_hi, hφ_lt, hpi_lt⟩, hw_eq.symm⟩))
  have : PreconnectedSpace U_w := isPreconnected_iff_preconnectedSpace.mp hUw_conn
  have hall : S = univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨⟨q₀, hq₀_U⟩, Or.inl (Or.inl (Or.inl (Or.inl hq₀_S)))⟩
  intro q hqU
  have hmem : ιV q ∈ U_good := by have : (⟨q, hqU⟩ : U_w) ∈ S := hall ▸ mem_univ _; exact this
  rcases hmem with (((hS | h1b) | h1t) | h2b) | h2t
  · exact Or.inl hS
  · dsimp only [P1b] at h1b; split_ifs at h1b with hPb
    · obtain ⟨w, hw, hw_eq⟩ := h1b; exact Or.inr (Or.inl ⟨hPb, w, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2, hw_eq.symm⟩)
    · exact False.elim h1b
  · dsimp only [P1t] at h1t; split_ifs at h1t with hPt
    · obtain ⟨w, hw, hw_eq⟩ := h1t; exact Or.inr (Or.inr (Or.inl ⟨hPt, w, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2, hw_eq.symm⟩))
    · exact False.elim h1t
  · dsimp only [P2b] at h2b; split_ifs at h2b with hPb
    · obtain ⟨w, hw, hw_eq⟩ := h2b; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hPb, w, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2, hw_eq.symm⟩)))
    · exact False.elim h2b
  · dsimp only [P2t] at h2t; split_ifs at h2t with hPt
    · obtain ⟨w, hw, hw_eq⟩ := h2t; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hPt, w, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2, hw_eq.symm⟩)))
    · exact False.elim h2t

theorem pstar_surface_wedge_open_containment
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀)
    {y : M} {s R_loc t : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hN : 2 * utsGrowthSheets + 24 ≤ (N : ℝ))
    (hε0 : 0 < ε) (hε1000 : ε ≤ 1 / 1000)
    (hNε : 2 * Real.pi * (N : ℝ) * ε ≤ 1 / 100)
    (hC₁ : 1 ≤ C₁) (hC₂ : 8 ≤ C₂)
    (hp : ThinSlabPairIII11 d C₁ (pstarWedgeR1 N ε C₁) y s)
    (hRloc_ball : dist (coordinateToEuclidean (Y y)) 0 + R_loc < 2 * r)
    (ht_lo : pstarWedgeTMin N ε C₁ * s ≤ t)
    (hRloc_hi : pstarWedgeRlocFac N ε * C₂ * t < R_loc)
    (g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃)
    (oh : ThinSlabOtherHalfData d g)
    {V₀ : Type} [TopologicalSpace V₀] [T2Space V₀] [ChartedSpace ℂ V₀]
    [IsManifold 𝓘(ℝ,ℂ) ∞ V₀] [SigmaCompactSpace V₀] [PreconnectedSpace V₀]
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
    (hCompV : ∀ (p : V₀) {ρ : ℝ}, 0 ≤ ρ →
      dist (coordinateToEuclidean (Y (ιV p))) 0 + ρ < 2 * r →
      IsCompact {q : V₀ | riemannianEDistOf g_m p q ≤ ENNReal.ofReal ρ})
    (hEdistV : ∀ (p : V₀) {ρ : ℝ}, 0 < ρ →
      dist (coordinateToEuclidean (Y (ιV p))) 0 + ρ < 2 * r →
      ∀ q : V₀, riemannianEDistOf g_m p q < ENNReal.ofReal ρ ↔
        thinSlabIntrinsicEDist d (ιV p) (ιV q) < ENNReal.ofReal ρ)
    {θ₁ θ₂ : ℝ} {u₁ u₂ : ℂ} {L₁ L₂ a₄_1 a₄_2 : ℝ} {φ₁ φ₂ : ℝ → ℝ}
    (_hθlt : θ₁ < θ₂) (_hθ2pi : θ₂ < θ₁ + 2 * Real.pi)
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1)
    (hL₁_hi : L₁ < 5 * t / 2) (hL₂_hi : L₂ < 5 * t / 2)
    (ha₄_1_pos : 0 < a₄_1) (ha₄_2_pos : 0 < a₄_2)
    (hnot_rays : ∀ τ : ℝ, 0 < τ →
      τ • u₁ ∉ pstarPolarWedgePlane θ₁ θ₂ (2 * t) ∧
      τ • u₂ ∉ pstarPolarWedgePlane θ₁ θ₂ (2 * t))
    (hφ₁_cont : ContinuousOn φ₁ (Icc (Real.log (4 * pstarWedgeLam N ε * (pstarWedgeR0Fac * s))) (Real.log (2 * t))))
    (hφ₂_cont : ContinuousOn φ₂ (Icc (Real.log (4 * pstarWedgeLam N ε * (pstarWedgeR0Fac * s))) (Real.log (2 * t))))
    (hφ₁_im : ∀ x ∈ Icc (Real.log (4 * pstarWedgeLam N ε * (pstarWedgeR0Fac * s))) (Real.log (2 * t)),
      |φ₁ x - pstarMidAngle g.α N| < Real.pi + 1 / 10 ∧
      ∃ τ ∈ Icc a₄_1 L₁, ιV (framedExpMap g_m yV (τ • u₁)) = g.Ψ ((x : ℂ) + (φ₁ x : ℂ) * I))
    (hφ₂_im : ∀ x ∈ Icc (Real.log (4 * pstarWedgeLam N ε * (pstarWedgeR0Fac * s))) (Real.log (2 * t)),
      |φ₂ x - pstarMidAngle oh.α₂ (N - 2)| < Real.pi + 1 / 10 ∧
      ∃ τ ∈ Icc a₄_2 L₂, ιV (framedExpMap g_m yV (τ • u₂)) = oh.Ψ₂ ((x : ℂ) + (φ₂ x : ℂ) * I))
    {q₀ : V₀} (hq₀_W : q₀ ∈ pstarPolarWedge g_m yV θ₁ θ₂ (2 * t))
    (hq₀_S : ιV q₀ ∈ oh.SigmaMinus)
    (hq₀_lo : ENNReal.ofReal (pstarWedgeRin N ε C₁ * s) < riemannianEDistOf g_m yV q₀)
    (hq₀_hi : riemannianEDistOf g_m yV q₀ < ENNReal.ofReal (2 * t)) :
    let lam := pstarWedgeLam N ε
    let R₀ := pstarWedgeR0Fac * s
    let r_in := pstarWedgeRin N ε C₁ * s
    let P_bot₁ : Prop := ∀ w ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) g.α 1, g.Ψ w ∈ oh.SigmaMinus
    let P_top₁ : Prop := ∀ w ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) (g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ)) 1, g.Ψ w ∈ oh.SigmaMinus
    let P_bot₂ : Prop := ∀ w ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) oh.α₂ 1, oh.Ψ₂ w ∈ oh.SigmaMinus
    let P_top₂ : Prop := ∀ w ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) (oh.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ)) 1, oh.Ψ₂ w ∈ oh.SigmaMinus
    (P_bot₁ ∨ Disjoint (g.Ψ '' almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) g.α 1) oh.SigmaMinus) ∧
    (P_top₁ ∨ Disjoint (g.Ψ '' almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) (g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ)) 1) oh.SigmaMinus) ∧
    (P_bot₂ ∨ Disjoint (oh.Ψ₂ '' almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) oh.α₂ 1) oh.SigmaMinus) ∧
    (P_top₂ ∨ Disjoint (oh.Ψ₂ '' almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) (oh.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ)) 1) oh.SigmaMinus) ∧
    ∀ q ∈ pstarPolarWedge g_m yV θ₁ θ₂ (2 * t),
      ENNReal.ofReal r_in < riemannianEDistOf g_m yV q →
      riemannianEDistOf g_m yV q < ENNReal.ofReal (2 * t) →
      ιV q ∈ oh.SigmaMinus ∨
      (P_bot₁ ∧ ∃ w : ℂ, Real.log (4 * lam * R₀) < w.re ∧ w.re < Real.log (2 * t) ∧
        g.α + Real.pi < w.im ∧ w.im < φ₁ w.re ∧ ιV q = g.Ψ w) ∨
      (P_top₁ ∧ ∃ w : ℂ, Real.log (4 * lam * R₀) < w.re ∧ w.re < Real.log (2 * t) ∧
        φ₁ w.re < w.im ∧ w.im < g.α + 2 * Real.pi * (N : ℝ) - Real.pi ∧ ιV q = g.Ψ w) ∨
      (P_bot₂ ∧ ∃ w : ℂ, Real.log (4 * lam * R₀) < w.re ∧ w.re < Real.log (2 * t) ∧
        oh.α₂ + Real.pi < w.im ∧ w.im < φ₂ w.re ∧ ιV q = oh.Ψ₂ w) ∨
      (P_top₂ ∧ ∃ w : ℂ, Real.log (4 * lam * R₀) < w.re ∧ w.re < Real.log (2 * t) ∧
        φ₂ w.re < w.im ∧ w.im < oh.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi ∧ ιV q = oh.Ψ₂ w) := by
  classical
  intro lam R₀ r_in P_bot₁ P_top₁ P_bot₂ P_top₂
  have hs : 0 < s := hp.s_pos
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have hlam32 : 32 ≤ lam := pstarWedgeLam_ge_32 N ε
  have hR₀Fac_gt : 1 < pstarWedgeR0Fac := pstarWedgeR0Fac_gt_one
  have hRin_ge := pstarWedgeRin_ge_core N ε C₁
  have hRca_ge8 := pstarSurfaceCoreRadius_ge_8 C₁
  have hChs_ge := cm4HalfStableFactor_gt_288048
  have hRin_pos : 0 < r_in := by dsimp only [r_in]; nlinarith only [hRin_ge, hRca_ge8, hChs_ge, hs]
  have h8rin_le_t : 8 * r_in ≤ t := by simpa only [pstarWedgeTMin, r_in, mul_assoc] using ht_lo
  have ht_pos : 0 < t := by linarith only [h8rin_le_t, hRin_pos]
  have h512_Rloc : 512 * C₂ * t < R_loc := by
    have hgt : 512 < pstarWedgeRlocFac N ε := by
      unfold pstarWedgeRlocFac; have h1 : 1 < Real.exp (utsGrowthSheets + 2) := hR₀Fac_gt
      have h2 : 32 ≤ pstarWedgeLam N ε := hlam32; nlinarith only [h1, h2]
    linarith only [mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hgt hC₂_pos) ht_pos, hRloc_hi]
  have h9t_lt_Rloc : 9 * t < R_loc := by nlinarith only [h512_Rloc, hC₂, ht_pos]
  have hRloc_100 : 100 * C₂ * s < R_loc := by
    have h1 : 100 * s < t := by dsimp only [r_in] at h8rin_le_t; nlinarith only [h8rin_le_t, hRin_ge, hRca_ge8, hChs_ge, hs]
    nlinarith only [h1, h512_Rloc, hC₂_pos, ht_pos]
  obtain ⟨hopen_img1, hopen_img2, hdich_bot₁, hdich_top₁, hdich_bot₂, hdich_top₂⟩ :=
    pstar_wedge_four_dichotomies d hN hs hε0 hε1000 hNε hC₂ hRloc_100 g oh
  refine ⟨hdich_bot₁, hdich_top₁, hdich_bot₂, hdich_top₂, ?_⟩
  have hcomp3 : IsCompact {q : V₀ | riemannianEDistOf g_m yV q ≤ ENNReal.ofReal (3 * t)} :=
    hCompV yV (by positivity) (by rw [hιV_y]; linarith only [h9t_lt_Rloc, hRloc_ball, ht_pos])
  have hcomp9 : IsCompact {q : V₀ | riemannianEDistOf g_m yV q ≤ ENNReal.ofReal (3 * (3 * t))} :=
    hCompV yV (by positivity) (by rw [hιV_y]; linarith only [h9t_lt_Rloc, hRloc_ball])
  have hnorm3 : IsNormalIntrinsicBall g_m yV (3 * t) :=
    minimal_nonpos_curv_disk_normal_ball_of_plane g_m hSmV hIsoV hRegV hMinV yV le_rfl
      hcomp3 isOpen_univ ((Homeomorph.Set.univ V₀).trans V₀_homeo) (subset_univ _)
  let U_w : Set V₀ := {q : V₀ | q ∈ pstarPolarWedge g_m yV θ₁ θ₂ (2 * t) ∧
      ENNReal.ofReal r_in < riemannianEDistOf g_m yV q ∧ riemannianEDistOf g_m yV q < ENNReal.ofReal (2 * t)}
  let Ann : Set V₀ := {q : V₀ | ENNReal.ofReal r_in < riemannianEDistOf g_m yV q ∧
      riemannianEDistOf g_m yV q < ENNReal.ofReal (2 * t)}
  have hUw_conn : IsPreconnected U_w :=
    pstar_wedge_uw_preconnected g_m hSmV hIsoV hRegV hMinV yV hRin_pos ht_pos hcomp3 hnorm3
  have hAnn_open : IsOpen Ann := by
    have h1 : IsOpen {q : V₀ | ENNReal.ofReal r_in < riemannianEDistOf g_m yV q} := by
      have heq : {q : V₀ | ENNReal.ofReal r_in < riemannianEDistOf g_m yV q} =
          {q : V₀ | riemannianEDistOf g_m yV q ≤ ENNReal.ofReal r_in}ᶜ := by ext q; simp [not_le]
      rw [heq]; exact (intrinsic_surface_closed_ball_isClosed g_m yV hRin_pos.le).isOpen_compl
    exact h1.inter (pstar_open_intrinsic_ball_isOpen g_m hSmV hIsoV hRegV hMinV V₀_homeo yV
      (by positivity) (by linarith only [ht_pos] : 2 * t < 3 * t) hcomp9)
  let liftV : M → V₀ := fun q => if hq : q ∈ V then (hιV_surjV q hq).choose else yV
  have hlift_eq : ∀ q ∈ V, ιV (liftV q) = q := fun q hq => by
    simp only [liftV, hq, ↓reduceDIte]; exact (hιV_surjV q hq).choose_spec
  have hιV_inj : Function.Injective ιV := fun a b hab => hEmbV.injective (by simp [Function.comp_apply, hab])
  have hιV_cont : Continuous ιV := d.closedEmbedding.isEmbedding.isInducing.continuous_iff.mpr hEmbV.continuous
  have hInd : IsInducing ιV := by
    rw [isInducing_iff, d.closedEmbedding.isEmbedding.isInducing.eq_induced, induced_compose]
    exact hEmbV.isInducing.eq_induced
  obtain ⟨hcore_dist, hanchor1, hanchor2⟩ := pstar_wedge_anchor_bounds d hε0 hε1000 hC₁ hC₂ hp
    hRloc_ball ht_lo hRloc_hi g oh g_m ιV yV hιV_y hEmbV hSmV hIsoV hRegV hEdistV liftV hlift_eq
  have h4lamR0_ge : 128 * s ≤ 4 * lam * R₀ := by
    have h1 : 128 ≤ 4 * lam * pstarWedgeR0Fac := by nlinarith only [hlam32, hR₀Fac_gt]
    dsimp only [R₀]; nlinarith only [h1, hs]
  have hnot_on_ray1 : ∀ q ∈ U_w, ∀ x ∈ Icc (Real.log (4 * lam * R₀)) (Real.log (2 * t)),
      ιV q ≠ g.Ψ ((x : ℂ) + (φ₁ x : ℂ) * I) := by
    intro q hq x hx heq
    obtain ⟨-, τ, hτ, hτ_eq⟩ := hφ₁_im x hx
    have hq_eq : framedExpMap g_m yV (τ • u₁) = q := hιV_inj (hτ_eq.trans heq.symm)
    obtain ⟨z, hz_W, hz_eq⟩ := hq.1
    have hτ3 : τ • u₁ ∈ ball (0 : ℂ) (3 * t) := by
      rw [mem_ball_zero_iff, norm_smul, hu₁, mul_one, Real.norm_of_nonneg (lt_of_lt_of_le ha₄_1_pos hτ.1).le]
      linarith only [hτ.2, hL₁_hi, ht_pos]
    have hz3 : z ∈ ball (0 : ℂ) (3 * t) := ball_subset_ball (by linarith only [ht_pos]) (pstarPolarWedgePlane_subset_ball _ _ _ hz_W)
    exact (hnot_rays τ (lt_of_lt_of_le ha₄_1_pos hτ.1)).1 (hnorm3.injective hτ3 hz3 (hq_eq.trans hz_eq.symm) ▸ hz_W)
  have hnot_on_ray2 : ∀ q ∈ U_w, ∀ x ∈ Icc (Real.log (4 * lam * R₀)) (Real.log (2 * t)),
      ιV q ≠ oh.Ψ₂ ((x : ℂ) + (φ₂ x : ℂ) * I) := by
    intro q hq x hx heq
    obtain ⟨-, τ, hτ, hτ_eq⟩ := hφ₂_im x hx
    have hq_eq : framedExpMap g_m yV (τ • u₂) = q := hιV_inj (hτ_eq.trans heq.symm)
    obtain ⟨z, hz_W, hz_eq⟩ := hq.1
    have hτ3 : τ • u₂ ∈ ball (0 : ℂ) (3 * t) := by
      rw [mem_ball_zero_iff, norm_smul, hu₂, mul_one, Real.norm_of_nonneg (lt_of_lt_of_le ha₄_2_pos hτ.1).le]
      linarith only [hτ.2, hL₂_hi, ht_pos]
    have hz3 : z ∈ ball (0 : ℂ) (3 * t) := ball_subset_ball (by linarith only [ht_pos]) (pstarPolarWedgePlane_subset_ball _ _ _ hz_W)
    exact (hnot_rays τ (lt_of_lt_of_le ha₄_2_pos hτ.1)).2 (hnorm3.injective hτ3 hz3 (hq_eq.trans hz_eq.symm) ▸ hz_W)
  have hmain := pstar_wedge_containment_clopen d hN hs hC₂ g oh g_m ιV yV hιV_y hιV_cont hιV_inj hInd
    hSmV hIsoV liftV hlift_eq h4lamR0_ge hRin_pos ht_pos h512_Rloc
    (by dsimp only [r_in]; nlinarith only [hRin_ge, hRca_ge8, hChs_ge, hs])
    hUw_conn (fun _ h => h.2) hAnn_open (fun _ h => h)
    hopen_img1 hopen_img2 hdich_bot₁ hdich_top₁ hdich_bot₂ hdich_top₂
    hcore_dist hanchor1 hanchor2 hφ₁_cont hφ₂_cont (fun x hx => (hφ₁_im x hx).1) (fun x hx => (hφ₂_im x hx).1)
    hnot_on_ray1 hnot_on_ray2 ⟨hq₀_W, hq₀_lo, hq₀_hi⟩ hq₀_S
  exact fun q hqW hq1 hq2 => hmain q ⟨hqW, hq1, hq2⟩

end PStarSurfaceWedgeCutoff
end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.pstar_surface_wedge_open_containment
