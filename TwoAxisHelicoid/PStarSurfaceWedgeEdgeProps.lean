import TwoAxisHelicoid.PStarSurfaceWedgeHops

/-!
# Surface Bridge Module 3B-4B1: Edge-Collar Curvature & Disjointness Properties

Factors the three exit-hop curvature and collar-disjointness proofs (`hcurv_T`, `hcurv_int`,
`hT_disj_Kedge`) out of `PStarSurfaceWedgeEdge` so both modules elaborate quickly and cleanly.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
section PStarSurfaceWedgeEdgeProps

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

/-- `hcurv_T`: every point `x` within intrinsic distance `max (s / 2) (r_q / 4)` of `q ∈ T_open`
lies in `closure S_int` and obeys the global curvature bound `(r_x + s) * κ(x) ≤ 2 * C₁bar`. -/
theorem pstar_wedge_edge_curv_T
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀)
    {y : M} {s R_loc t r_in : ℝ} {N : ℕ} {ε C₂ C₃ C₁bar : ℝ}
    (hN : 2 * utsGrowthSheets + 24 ≤ (N : ℝ)) (hN20 : (20 : ℝ) ≤ ((N - 2 : ℕ) : ℝ))
    (hs : 0 < s) (ht_pos : 0 < t) (hε1000 : ε ≤ 1 / 1000)
    (h16s_le_t : 16 * s ≤ t) (h4s_le_rin : 4 * s ≤ r_in)
    (g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃)
    (oh : ThinSlabOtherHalfData d g)
    {V₀ : Type} [TopologicalSpace V₀] [T2Space V₀] [ChartedSpace ℂ V₀]
    [IsManifold 𝓘(ℝ,ℂ) ∞ V₀]
    (g_m : SmoothRiemannianMetric 𝓘(ℝ,ℂ) V₀)
    (ιV : V₀ → M) (yV : V₀) (hιV_y : ιV yV = y)
    (hEmbV : IsEmbedding (Y ∘ ιV))
    (hSmV : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ (Y ∘ ιV))
    (hIsoV : ∀ (q : V₀) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ (Y ∘ ιV)) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ (Y ∘ ιV)) q w⟫ =
      g_m.inner q v w)
    (hRegV : ∀ q : V₀, RegularImmersionChart (Y ∘ ιV) (chartAt ℂ q))
    (hCurvV : ∀ q : V₀, surfaceCurvatureScale (Y ∘ ιV) q = surfaceCurvatureScale Y (ιV q))
    (Ψ₁V Ψ₂V : ℂ → V₀)
    (hΨ₁V_inj : InjOn Ψ₁V (almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N))
    (hΨ₂V_inj : InjOn Ψ₂V (almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) oh.α₂ (N - 2)))
    (hΨ₁V_gr : ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N,
      g.T ((Y ∘ ιV) (Ψ₁V w) - (Y ∘ ιV) yV) = logarithmicGraph g.u w)
    (hΨ₂V_gr : ∀ w ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) oh.α₂ (N - 2),
      g.T ((Y ∘ ιV) (Ψ₂V w) - (Y ∘ ιV) yV) = logarithmicGraph oh.u₂ w)
    (hu1_bd : ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N, |g.u w| ≤ 3 * s + ε * Real.exp w.re)
    (hu2_bd : ∀ w ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) oh.α₂ (N - 2), |oh.u₂ w| ≤ 3 * s + ε * Real.exp w.re)
    (hball1_in : ∀ w_p : ℂ, Real.log (4 * s) ≤ w_p.re → w_p.re ≤ Real.log (6 * t) →
      g.α + 5 * Real.pi ≤ w_p.im → w_p.im ≤ g.α + 2 * Real.pi * (N : ℝ) - 5 * Real.pi →
      ∀ w : ℂ, ‖w - w_p‖ < 3 / 2 → w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N)
    (hball2_in : ∀ w_p : ℂ, Real.log (4 * s) ≤ w_p.re → w_p.re ≤ Real.log (6 * t) →
      oh.α₂ + 5 * Real.pi ≤ w_p.im → w_p.im ≤ oh.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - 5 * Real.pi →
      ∀ w : ℂ, ‖w - w_p‖ < 3 / 2 → w ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) oh.α₂ (N - 2))
    {P_bot₁ P_top₁ P_bot₂ P_top₂ : Prop}
    {S_int T_open : Set V₀} (hSint_open : IsOpen S_int) (hT_sub_Sint : T_open ⊆ S_int)
    (hT_bounds : ∀ q ∈ T_open, ENNReal.ofReal r_in < riemannianEDistOf g_m yV q ∧ riemannianEDistOf g_m yV q < ENNReal.ofReal t)
    (hcurv_cl : ∀ x ∈ closure S_int,
      dist (coordinateToEuclidean (Y (ιV x))) (coordinateToEuclidean (Y y)) < 12 * t →
      (dist (coordinateToEuclidean (Y (ιV x))) (coordinateToEuclidean (Y y)) + s) * surfaceCurvatureScale Y (ιV x) ≤ 2 * C₁bar)
    (hfrontier : ∀ p ∈ frontier S_int,
      dist (coordinateToEuclidean (Y (ιV p))) (coordinateToEuclidean (Y y)) < 5 * t →
      riemannianEDistOf g_m yV p = ENNReal.ofReal (r_in / 2) ∨
      (P_bot₁ ∧ ∃ w : ℂ, Real.log (32 * s) ≤ w.re ∧ w.re ≤ Real.log (6 * t) ∧ w.im = g.α + 6 * Real.pi ∧ p = Ψ₁V w) ∨
      (P_top₁ ∧ ∃ w : ℂ, Real.log (32 * s) ≤ w.re ∧ w.re ≤ Real.log (6 * t) ∧ w.im = g.α + 2 * Real.pi * (N : ℝ) - 6 * Real.pi ∧ p = Ψ₁V w) ∨
      (P_bot₂ ∧ ∃ w : ℂ, Real.log (32 * s) ≤ w.re ∧ w.re ≤ Real.log (6 * t) ∧ w.im = oh.α₂ + 6 * Real.pi ∧ p = Ψ₂V w) ∨
      (P_top₂ ∧ ∃ w : ℂ, Real.log (32 * s) ≤ w.re ∧ w.re ≤ Real.log (6 * t) ∧ w.im = oh.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - 6 * Real.pi ∧ p = Ψ₂V w))
    (hT_no_band1 : ∀ q ∈ T_open, ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N, q = Ψ₁V w →
      ¬(g.α + 3 * Real.pi + 2 < w.im ∧ w.im < g.α + 2 * Real.pi * (N : ℝ) - 3 * Real.pi - 2))
    (hT_no_band2 : ∀ q ∈ T_open, ∀ w ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) oh.α₂ (N - 2), q = Ψ₂V w →
      ¬(oh.α₂ + 3 * Real.pi + 2 < w.im ∧ w.im < oh.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - 3 * Real.pi - 2)) :
    ∀ q ∈ T_open, ∀ x : V₀,
      riemannianEDistOf g_m q x ≤ ENNReal.ofReal
        (max (s / 2) (dist (coordinateToEuclidean ((Y ∘ ιV) q)) (coordinateToEuclidean ((Y ∘ ιV) yV)) / 4)) →
      x ∈ closure S_int ∧
      (dist (coordinateToEuclidean ((Y ∘ ιV) x)) (coordinateToEuclidean ((Y ∘ ιV) yV)) + s) *
        surfaceCurvatureScale (Y ∘ ιV) x ≤ 2 * C₁bar := by
  have hpi := Real.pi_pos
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hRin_pos : 0 < r_in := by linarith only [h4s_le_rin, hs]
  intro q hqT x hdx
  set r_q := dist (coordinateToEuclidean ((Y ∘ ιV) q)) (coordinateToEuclidean ((Y ∘ ιV) yV))
  have hrq_eq : r_q = dist (coordinateToEuclidean (Y (ιV q))) (coordinateToEuclidean (Y y)) := by simp only [r_q, Function.comp_apply, hιV_y]
  have hq_lo := (hT_bounds q hqT).1; have hq_hi := (hT_bounds q hqT).2
  have hrq_le_t : r_q ≤ t := by
    have h1 := pstar_surface_dist_le_riemannianEDist g_m hSmV hIsoV ht_pos.le hq_hi.le
    rw [dist_comm] at h1; exact h1
  have hx_cl : x ∈ closure S_int := by
    by_contra hx_not
    set L := max ((6 / 10 : ℝ) * s) ((3 / 10 : ℝ) * r_q)
    have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    have hmax_lt : max (s / 2) (r_q / 4) < L :=
      max_lt (lt_of_lt_of_le (by linarith only [hs]) (le_max_left _ _))
        (by rcases le_or_gt r_q (2 * s) with hle | hgt
            · exact lt_of_lt_of_le (by linarith only [hle, hs]) (le_max_left _ _)
            · exact lt_of_lt_of_le (by linarith only [hgt, hs]) (le_max_right _ _))
    obtain ⟨p, m_mid, hp_fr, hqp, hqm, hmp⟩ := pstar_curve_exit_and_midpoint g_m hSint_open
      (hT_sub_Sint hqT) hx_not hL_pos (hdx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hL_pos).mpr hmax_lt))
    have hqp_euc := pstar_surface_dist_le_riemannianEDist g_m hSmV hIsoV hL_pos.le hqp.le
    have hL_le : L ≤ (3 / 10 : ℝ) * t := max_le (by linarith only [h16s_le_t, hs]) (by linarith only [hrq_le_t])
    have hp_rad : dist (coordinateToEuclidean (Y (ιV p))) (coordinateToEuclidean (Y y)) < 5 * t := by
      have htri := dist_triangle (coordinateToEuclidean (Y (ιV p))) (coordinateToEuclidean (Y (ιV q))) (coordinateToEuclidean (Y y))
      simp only [Function.comp_apply] at hqp_euc; rw [dist_comm] at hqp_euc
      linarith only [htri, hqp_euc, hrq_eq, hrq_le_t, hL_le, ht_pos]
    have hlog4_le : Real.log (4 * s) ≤ Real.log (32 * s) := Real.log_le_log (by positivity) (by linarith only [hs])
    rcases hfrontier p hp_fr hp_rad with hp_core | ⟨-, w_p, h1, h2, h3, rfl⟩ | ⟨-, w_p, h1, h2, h3, rfl⟩ |
        ⟨-, w_p, h1, h2, h3, rfl⟩ | ⟨-, w_p, h1, h2, h3, rfl⟩
    · have htri := riemannianEDistOf_triangle g_m yV p q
      rw [riemannianEDistOf_comm g_m p q, hp_core] at htri
      have hfin : riemannianEDistOf g_m yV q ≠ ⊤ := ne_top_of_lt (hq_hi.trans ENNReal.ofReal_lt_top)
      have hq_le_d : r_q ≤ (riemannianEDistOf g_m yV q).toReal := by
        have h1 := pstar_surface_dist_le_riemannianEDist g_m hSmV hIsoV ENNReal.toReal_nonneg (by rw [ENNReal.ofReal_toReal hfin])
        rw [dist_comm] at h1; exact h1
      have hsum : riemannianEDistOf g_m yV q < ENNReal.ofReal (r_in / 2 + L) := by
        rw [ENNReal.ofReal_add (by positivity) hL_pos.le]
        exact htri.trans_lt (ENNReal.add_lt_add_of_le_of_lt ENNReal.ofReal_ne_top le_rfl hqp)
      have hlt_real : (riemannianEDistOf g_m yV q).toReal < r_in / 2 + L := by
        rw [← ENNReal.ofReal_toReal hfin] at hsum; exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hsum
      have hgt_real : r_in < (riemannianEDistOf g_m yV q).toReal := by
        have hd_pos : 0 < (riemannianEDistOf g_m yV q).toReal :=
          ENNReal.toReal_pos (ne_of_gt ((ENNReal.ofReal_pos.mpr hRin_pos).trans hq_lo)) hfin
        rw [← ENNReal.ofReal_toReal hfin] at hq_lo; exact (ENNReal.ofReal_lt_ofReal_iff hd_pos).mp hq_lo
      rcases max_cases ((6 / 10 : ℝ) * s) ((3 / 10 : ℝ) * r_q) with ⟨hL_eq, _⟩ | ⟨hL_eq, _⟩
      · change L = _ at hL_eq; linarith only [hlt_real, hgt_real, hL_eq, h4s_le_rin, hs]
      · change L = _ at hL_eq; linarith only [hlt_real, hgt_real, hL_eq, hq_le_d, hRin_pos]
    · obtain ⟨w_q, hwq, hq_eq, him⟩ := pstar_edge_exit_two_hop g_m hEmbV hSmV hIsoV hRegV yV g.mg.orthogonal
        (pstar_open_rect _ _ _ _) hΨ₁V_inj g.mg.smooth hΨ₁V_gr hs hε1000 hu1_bd h1
        (hball1_in w_p (hlog4_le.trans h1) h2 (by linarith only [h3, hpi]) (by nlinarith only [h3, hN, utsGrowthSheets_gt_ten, hpi3])) hqp hqm hmp
      exact hT_no_band1 q hqT w_q hwq hq_eq ⟨by linarith only [(abs_lt.mp him).1, h3, hpi3], by nlinarith only [(abs_lt.mp him).2, h3, hN, utsGrowthSheets_gt_ten, hpi3]⟩
    · obtain ⟨w_q, hwq, hq_eq, him⟩ := pstar_edge_exit_two_hop g_m hEmbV hSmV hIsoV hRegV yV g.mg.orthogonal
        (pstar_open_rect _ _ _ _) hΨ₁V_inj g.mg.smooth hΨ₁V_gr hs hε1000 hu1_bd h1
        (hball1_in w_p (hlog4_le.trans h1) h2 (by nlinarith only [h3, hN, utsGrowthSheets_gt_ten, hpi3]) (by linarith only [h3, hpi])) hqp hqm hmp
      exact hT_no_band1 q hqT w_q hwq hq_eq ⟨by nlinarith only [(abs_lt.mp him).1, h3, hN, utsGrowthSheets_gt_ten, hpi3], by linarith only [(abs_lt.mp him).2, h3, hpi3]⟩
    · obtain ⟨w_q, hwq, hq_eq, him⟩ := pstar_edge_exit_two_hop g_m hEmbV hSmV hIsoV hRegV yV oh.mg₂.orthogonal
        (pstar_open_rect _ _ _ _) hΨ₂V_inj oh.mg₂.smooth hΨ₂V_gr hs hε1000 hu2_bd h1
        (hball2_in w_p (hlog4_le.trans h1) h2 (by linarith only [h3, hpi]) (by nlinarith only [h3, hN20, hpi3])) hqp hqm hmp
      exact hT_no_band2 q hqT w_q hwq hq_eq ⟨by linarith only [(abs_lt.mp him).1, h3, hpi3], by nlinarith only [(abs_lt.mp him).2, h3, hN20, hpi3]⟩
    · obtain ⟨w_q, hwq, hq_eq, him⟩ := pstar_edge_exit_two_hop g_m hEmbV hSmV hIsoV hRegV yV oh.mg₂.orthogonal
        (pstar_open_rect _ _ _ _) hΨ₂V_inj oh.mg₂.smooth hΨ₂V_gr hs hε1000 hu2_bd h1
        (hball2_in w_p (hlog4_le.trans h1) h2 (by nlinarith only [h3, hN20, hpi3]) (by linarith only [h3, hpi])) hqp hqm hmp
      exact hT_no_band2 q hqT w_q hwq hq_eq ⟨by nlinarith only [(abs_lt.mp him).1, h3, hN20, hpi3], by linarith only [(abs_lt.mp him).2, h3, hpi3]⟩
  refine ⟨hx_cl, ?_⟩
  have hqx_euc := pstar_surface_dist_le_riemannianEDist g_m hSmV hIsoV (le_trans (by positivity) (le_max_left _ _)) hdx
  have hmax_le : max (s / 2) (r_q / 4) ≤ t / 2 := max_le (by linarith only [h16s_le_t, hs]) (by linarith only [hrq_le_t, ht_pos])
  have hx_rad : dist (coordinateToEuclidean (Y (ιV x))) (coordinateToEuclidean (Y y)) < 12 * t := by
    have htri := dist_triangle (coordinateToEuclidean (Y (ιV x))) (coordinateToEuclidean (Y (ιV q))) (coordinateToEuclidean (Y y))
    simp only [Function.comp_apply] at hqx_euc; rw [dist_comm] at hqx_euc
    linarith only [htri, hqx_euc, hrq_eq, hrq_le_t, hmax_le, ht_pos]
  simp only [Function.comp_apply, hιV_y, hCurvV x]; exact hcurv_cl x hx_cl hx_rad

/-- `hcurv_int`: every `m ∈ closure S_int \ K_edge` with `|m - y| ≤ 4 t` lies in `S_int`, and every
`x` within distance `max (s / 10) (r_m / 10)` lies in `closure S_int` with `(r_x + s) * κ(x) ≤ 2 * C₁bar`. -/
theorem pstar_wedge_edge_curv_int
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀)
    {y : M} {s R_loc t r_in : ℝ} {N : ℕ} {ε C₂ C₃ C₁bar : ℝ}
    (hN : 2 * utsGrowthSheets + 24 ≤ (N : ℝ)) (hN20 : (20 : ℝ) ≤ ((N - 2 : ℕ) : ℝ))
    (hs : 0 < s) (ht_pos : 0 < t) (hε1000 : ε ≤ 1 / 1000)
    (h16s_le_t : 16 * s ≤ t) (h4s_le_rin : 4 * s ≤ r_in)
    (g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃)
    (oh : ThinSlabOtherHalfData d g)
    {V₀ : Type} [TopologicalSpace V₀] [T2Space V₀] [ChartedSpace ℂ V₀]
    [IsManifold 𝓘(ℝ,ℂ) ∞ V₀]
    (g_m : SmoothRiemannianMetric 𝓘(ℝ,ℂ) V₀)
    (ιV : V₀ → M) (yV : V₀) (hιV_y : ιV yV = y)
    (hEmbV : IsEmbedding (Y ∘ ιV))
    (hSmV : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ (Y ∘ ιV))
    (hIsoV : ∀ (q : V₀) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ (Y ∘ ιV)) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ (Y ∘ ιV)) q w⟫ =
      g_m.inner q v w)
    (hRegV : ∀ q : V₀, RegularImmersionChart (Y ∘ ιV) (chartAt ℂ q))
    (hCurvV : ∀ q : V₀, surfaceCurvatureScale (Y ∘ ιV) q = surfaceCurvatureScale Y (ιV q))
    (Ψ₁V Ψ₂V : ℂ → V₀)
    (hΨ₁V_inj : InjOn Ψ₁V (almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N))
    (hΨ₂V_inj : InjOn Ψ₂V (almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) oh.α₂ (N - 2)))
    (hΨ₁V_gr : ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N,
      g.T ((Y ∘ ιV) (Ψ₁V w) - (Y ∘ ιV) yV) = logarithmicGraph g.u w)
    (hΨ₂V_gr : ∀ w ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) oh.α₂ (N - 2),
      g.T ((Y ∘ ιV) (Ψ₂V w) - (Y ∘ ιV) yV) = logarithmicGraph oh.u₂ w)
    (hu1_bd : ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N, |g.u w| ≤ 3 * s + ε * Real.exp w.re)
    (hu2_bd : ∀ w ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) oh.α₂ (N - 2), |oh.u₂ w| ≤ 3 * s + ε * Real.exp w.re)
    (hball1_in : ∀ w_p : ℂ, Real.log (4 * s) ≤ w_p.re → w_p.re ≤ Real.log (6 * t) →
      g.α + 5 * Real.pi ≤ w_p.im → w_p.im ≤ g.α + 2 * Real.pi * (N : ℝ) - 5 * Real.pi →
      ∀ w : ℂ, ‖w - w_p‖ < 3 / 2 → w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N)
    (hball2_in : ∀ w_p : ℂ, Real.log (4 * s) ≤ w_p.re → w_p.re ≤ Real.log (6 * t) →
      oh.α₂ + 5 * Real.pi ≤ w_p.im → w_p.im ≤ oh.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - 5 * Real.pi →
      ∀ w : ℂ, ‖w - w_p‖ < 3 / 2 → w ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) oh.α₂ (N - 2))
    (P_bot₁ P_top₁ P_bot₂ P_top₂ : Prop)
    {S_int K_core_cov : Set V₀} (hSint_open : IsOpen S_int)
    (hKcore_sup : {q : V₀ | ENNReal.ofReal (3 * r_in / 8) ≤ riemannianEDistOf g_m yV q ∧
      riemannianEDistOf g_m yV q ≤ ENNReal.ofReal (5 * r_in / 8)} ⊆ K_core_cov)
    (hcurv_cl : ∀ x ∈ closure S_int,
      dist (coordinateToEuclidean (Y (ιV x))) (coordinateToEuclidean (Y y)) < 12 * t →
      (dist (coordinateToEuclidean (Y (ιV x))) (coordinateToEuclidean (Y y)) + s) * surfaceCurvatureScale Y (ιV x) ≤ 2 * C₁bar)
    (hfrontier : ∀ p ∈ frontier S_int,
      dist (coordinateToEuclidean (Y (ιV p))) (coordinateToEuclidean (Y y)) < 5 * t →
      riemannianEDistOf g_m yV p = ENNReal.ofReal (r_in / 2) ∨
      (P_bot₁ ∧ ∃ w : ℂ, Real.log (32 * s) ≤ w.re ∧ w.re ≤ Real.log (6 * t) ∧ w.im = g.α + 6 * Real.pi ∧ p = Ψ₁V w) ∨
      (P_top₁ ∧ ∃ w : ℂ, Real.log (32 * s) ≤ w.re ∧ w.re ≤ Real.log (6 * t) ∧ w.im = g.α + 2 * Real.pi * (N : ℝ) - 6 * Real.pi ∧ p = Ψ₁V w) ∨
      (P_bot₂ ∧ ∃ w : ℂ, Real.log (32 * s) ≤ w.re ∧ w.re ≤ Real.log (6 * t) ∧ w.im = oh.α₂ + 6 * Real.pi ∧ p = Ψ₂V w) ∨
      (P_top₂ ∧ ∃ w : ℂ, Real.log (32 * s) ≤ w.re ∧ w.re ≤ Real.log (6 * t) ∧ w.im = oh.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - 6 * Real.pi ∧ p = Ψ₂V w)) :
    let K1b : Set V₀ := if P_bot₁ then Ψ₁V '' {w : ℂ | Real.log (4 * s) ≤ w.re ∧ w.re ≤ Real.log (6 * t) ∧ g.α + 5 * Real.pi ≤ w.im ∧ w.im ≤ g.α + 7 * Real.pi} else ∅
    let K1t : Set V₀ := if P_top₁ then Ψ₁V '' {w : ℂ | Real.log (4 * s) ≤ w.re ∧ w.re ≤ Real.log (6 * t) ∧ g.α + 2 * Real.pi * (N : ℝ) - 7 * Real.pi ≤ w.im ∧ w.im ≤ g.α + 2 * Real.pi * (N : ℝ) - 5 * Real.pi} else ∅
    let K2b : Set V₀ := if P_bot₂ then Ψ₂V '' {w : ℂ | Real.log (4 * s) ≤ w.re ∧ w.re ≤ Real.log (6 * t) ∧ oh.α₂ + 5 * Real.pi ≤ w.im ∧ w.im ≤ oh.α₂ + 7 * Real.pi} else ∅
    let K2t : Set V₀ := if P_top₂ then Ψ₂V '' {w : ℂ | Real.log (4 * s) ≤ w.re ∧ w.re ≤ Real.log (6 * t) ∧ oh.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - 7 * Real.pi ≤ w.im ∧ w.im ≤ oh.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - 5 * Real.pi} else ∅
    let K_edge : Set V₀ := K_core_cov ∪ (K1b ∪ (K1t ∪ (K2b ∪ K2t)))
    ∀ m ∈ closure S_int \ K_edge,
      dist (coordinateToEuclidean ((Y ∘ ιV) m)) (coordinateToEuclidean ((Y ∘ ιV) yV)) ≤ 4 * t →
      m ∈ S_int ∧
      ∀ x : V₀,
        riemannianEDistOf g_m m x ≤ ENNReal.ofReal
          (max (s / 10) (dist (coordinateToEuclidean ((Y ∘ ιV) m)) (coordinateToEuclidean ((Y ∘ ιV) yV)) / 10)) →
        x ∈ closure S_int ∧
        (dist (coordinateToEuclidean ((Y ∘ ιV) x)) (coordinateToEuclidean ((Y ∘ ιV) yV)) + s) *
          surfaceCurvatureScale (Y ∘ ιV) x ≤ 2 * C₁bar := by
  intro K1b K1t K2b K2t K_edge m ⟨hm_cl, hm_notK⟩ hm_rad
  have hpi := Real.pi_pos
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hRin_pos : 0 < r_in := by linarith only [h4s_le_rin, hs]
  set r_m := dist (coordinateToEuclidean ((Y ∘ ιV) m)) (coordinateToEuclidean ((Y ∘ ιV) yV))
  have hrm_eq : r_m = dist (coordinateToEuclidean (Y (ιV m))) (coordinateToEuclidean (Y y)) := by simp only [r_m, Function.comp_apply, hιV_y]
  have hlog4_le : Real.log (4 * s) ≤ Real.log (32 * s) := Real.log_le_log (by positivity) (by linarith only [hs])
  have hm_int : m ∈ S_int := by
    by_contra hm_not
    have hm_fr : m ∈ frontier S_int := ⟨hm_cl, by rw [hSint_open.interior_eq]; exact hm_not⟩
    rcases hfrontier m hm_fr (by rw [← hrm_eq]; linarith only [hm_rad, ht_pos]) with hcore |
        ⟨hPb, w, h1, h2, h3, rfl⟩ | ⟨hPt, w, h1, h2, h3, rfl⟩ | ⟨hPb, w, h1, h2, h3, rfl⟩ | ⟨hPt, w, h1, h2, h3, rfl⟩
    · exact hm_notK (Or.inl (hKcore_sup ⟨by rw [hcore]; exact ENNReal.ofReal_le_ofReal (by linarith only [hRin_pos]),
        by rw [hcore]; exact ENNReal.ofReal_le_ofReal (by linarith only [hRin_pos])⟩))
    · exact hm_notK (Or.inr (Or.inl (by dsimp only [K1b]; simp only [hPb, ↓reduceIte]; exact ⟨w, ⟨hlog4_le.trans h1, h2, by linarith only [h3, hpi], by linarith only [h3, hpi]⟩, rfl⟩)))
    · exact hm_notK (Or.inr (Or.inr (Or.inl (by dsimp only [K1t]; simp only [hPt, ↓reduceIte]; exact ⟨w, ⟨hlog4_le.trans h1, h2, by linarith only [h3, hpi], by linarith only [h3, hpi]⟩, rfl⟩))))
    · exact hm_notK (Or.inr (Or.inr (Or.inr (Or.inl (by dsimp only [K2b]; simp only [hPb, ↓reduceIte]; exact ⟨w, ⟨hlog4_le.trans h1, h2, by linarith only [h3, hpi], by linarith only [h3, hpi]⟩, rfl⟩)))))
    · exact hm_notK (Or.inr (Or.inr (Or.inr (Or.inr (by dsimp only [K2t]; simp only [hPt, ↓reduceIte]; exact ⟨w, ⟨hlog4_le.trans h1, h2, by linarith only [h3, hpi], by linarith only [h3, hpi]⟩, rfl⟩)))))
  refine ⟨hm_int, fun x hdx => ?_⟩
  have hx_cl : x ∈ closure S_int := by
    by_contra hx_not
    set L := max (s / 9) (r_m / 9)
    have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    have hmax_lt : max (s / 10) (r_m / 10) < L :=
      max_lt (lt_of_lt_of_le (by linarith only [hs]) (le_max_left _ _))
        (by rcases le_or_gt r_m s with hle | hgt
            · exact lt_of_lt_of_le (by linarith only [hle, hs]) (le_max_left _ _)
            · exact lt_of_lt_of_le (by linarith only [hgt, hs]) (le_max_right _ _))
    obtain ⟨p, -, hp_fr, hmp, -, -⟩ := pstar_curve_exit_and_midpoint g_m hSint_open hm_int hx_not hL_pos
      (hdx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hL_pos).mpr hmax_lt))
    have hmp_euc := pstar_surface_dist_le_riemannianEDist g_m hSmV hIsoV hL_pos.le hmp.le
    have hL_le : L ≤ 4 * t / 9 := max_le (by linarith only [h16s_le_t, hs]) (by linarith only [hm_rad])
    have hp_rad : dist (coordinateToEuclidean (Y (ιV p))) (coordinateToEuclidean (Y y)) < 5 * t := by
      have htri := dist_triangle (coordinateToEuclidean (Y (ιV p))) (coordinateToEuclidean (Y (ιV m))) (coordinateToEuclidean (Y y))
      simp only [Function.comp_apply] at hmp_euc; rw [dist_comm] at hmp_euc
      linarith only [htri, hmp_euc, hrm_eq, hm_rad, hL_le, ht_pos]
    rcases hfrontier p hp_fr hp_rad with hp_core | ⟨hPb, w_p, h1, h2, h3, rfl⟩ | ⟨hPt, w_p, h1, h2, h3, rfl⟩ |
        ⟨hPb, w_p, h1, h2, h3, rfl⟩ | ⟨hPt, w_p, h1, h2, h3, rfl⟩
    · have hL_lt_rin8 : L < r_in / 8 := by
        have htri := riemannianEDistOf_triangle g_m yV p m
        rw [hp_core, riemannianEDistOf_comm g_m p m] at htri
        have hdm_lt : riemannianEDistOf g_m yV m < ENNReal.ofReal (r_in / 2 + L) := by
          rw [ENNReal.ofReal_add (by positivity) hL_pos.le]
          exact htri.trans_lt (ENNReal.add_lt_add_of_le_of_lt ENNReal.ofReal_ne_top le_rfl hmp)
        have hrm_le : r_m ≤ r_in / 2 + L := by
          have h1 := pstar_surface_dist_le_riemannianEDist g_m hSmV hIsoV (by positivity) hdm_lt.le
          rw [dist_comm] at h1; exact h1
        rcases max_cases (s / 9) (r_m / 9) with ⟨hL_eq, _⟩ | ⟨hL_eq, _⟩
        · change L = _ at hL_eq; linarith only [hL_eq, h4s_le_rin, hs]
        · change L = _ at hL_eq; linarith only [hrm_le, hL_eq, hRin_pos]
      have hdm_hi : riemannianEDistOf g_m yV m ≤ ENNReal.ofReal (5 * r_in / 8) := by
        have htri := riemannianEDistOf_triangle g_m yV p m
        rw [hp_core, riemannianEDistOf_comm g_m p m] at htri
        have h1 : riemannianEDistOf g_m yV m < ENNReal.ofReal (r_in / 2 + L) := by
          rw [ENNReal.ofReal_add (by positivity) hL_pos.le]
          exact htri.trans_lt (ENNReal.add_lt_add_of_le_of_lt ENNReal.ofReal_ne_top le_rfl hmp)
        exact h1.le.trans (ENNReal.ofReal_le_ofReal (by linarith only [hL_lt_rin8]))
      have hdm_lo : ENNReal.ofReal (3 * r_in / 8) ≤ riemannianEDistOf g_m yV m := by
        by_contra hlt; push Not at hlt
        have htri := riemannianEDistOf_triangle g_m yV m p; rw [hp_core] at htri
        have h1 : ENNReal.ofReal (r_in / 2) < ENNReal.ofReal (3 * r_in / 8 + L) := by
          rw [ENNReal.ofReal_add (by positivity) hL_pos.le]; exact htri.trans_lt (ENNReal.add_lt_add hlt hmp)
        exact not_lt_of_ge (ENNReal.ofReal_le_ofReal (by linarith only [hL_lt_rin8])) h1
      exact hm_notK (Or.inl (hKcore_sup ⟨hdm_lo, hdm_hi⟩))
    · obtain ⟨w_m, hlo, hhi, him, heq⟩ := pstar_edge_one_hop_int g_m hEmbV hSmV hIsoV hRegV yV g.mg.orthogonal
        (pstar_open_rect _ _ _ _) hΨ₁V_inj g.mg.smooth hΨ₁V_gr hs ht_pos hε1000 hu1_bd h1
        (fun w hw => hball1_in w_p (hlog4_le.trans h1) h2 (by linarith only [h3, hpi]) (by nlinarith only [h3, hN, utsGrowthSheets_gt_ten, hpi3]) w ((mem_ball_iff_norm.mp hw).trans (by norm_num)))
        hm_rad hmp
      exact hm_notK (Or.inr (Or.inl (by dsimp only [K1b]; simp only [hPb, ↓reduceIte]; exact ⟨w_m, ⟨hlo, hhi, by linarith only [(abs_lt.mp him).1, h3, hpi3], by linarith only [(abs_lt.mp him).2, h3, hpi3]⟩, heq⟩)))
    · obtain ⟨w_m, hlo, hhi, him, heq⟩ := pstar_edge_one_hop_int g_m hEmbV hSmV hIsoV hRegV yV g.mg.orthogonal
        (pstar_open_rect _ _ _ _) hΨ₁V_inj g.mg.smooth hΨ₁V_gr hs ht_pos hε1000 hu1_bd h1
        (fun w hw => hball1_in w_p (hlog4_le.trans h1) h2 (by nlinarith only [h3, hN, utsGrowthSheets_gt_ten, hpi3]) (by linarith only [h3, hpi]) w ((mem_ball_iff_norm.mp hw).trans (by norm_num)))
        hm_rad hmp
      exact hm_notK (Or.inr (Or.inr (Or.inl (by dsimp only [K1t]; simp only [hPt, ↓reduceIte]; exact ⟨w_m, ⟨hlo, hhi, by linarith only [(abs_lt.mp him).1, h3, hpi3], by linarith only [(abs_lt.mp him).2, h3, hpi3]⟩, heq⟩))))
    · obtain ⟨w_m, hlo, hhi, him, heq⟩ := pstar_edge_one_hop_int g_m hEmbV hSmV hIsoV hRegV yV oh.mg₂.orthogonal
        (pstar_open_rect _ _ _ _) hΨ₂V_inj oh.mg₂.smooth hΨ₂V_gr hs ht_pos hε1000 hu2_bd h1
        (fun w hw => hball2_in w_p (hlog4_le.trans h1) h2 (by linarith only [h3, hpi]) (by nlinarith only [h3, hN20, hpi3]) w ((mem_ball_iff_norm.mp hw).trans (by norm_num)))
        hm_rad hmp
      exact hm_notK (Or.inr (Or.inr (Or.inr (Or.inl (by dsimp only [K2b]; simp only [hPb, ↓reduceIte]; exact ⟨w_m, ⟨hlo, hhi, by linarith only [(abs_lt.mp him).1, h3, hpi3], by linarith only [(abs_lt.mp him).2, h3, hpi3]⟩, heq⟩)))))
    · obtain ⟨w_m, hlo, hhi, him, heq⟩ := pstar_edge_one_hop_int g_m hEmbV hSmV hIsoV hRegV yV oh.mg₂.orthogonal
        (pstar_open_rect _ _ _ _) hΨ₂V_inj oh.mg₂.smooth hΨ₂V_gr hs ht_pos hε1000 hu2_bd h1
        (fun w hw => hball2_in w_p (hlog4_le.trans h1) h2 (by nlinarith only [h3, hN20, hpi3]) (by linarith only [h3, hpi]) w ((mem_ball_iff_norm.mp hw).trans (by norm_num)))
        hm_rad hmp
      exact hm_notK (Or.inr (Or.inr (Or.inr (Or.inr (by dsimp only [K2t]; simp only [hPt, ↓reduceIte]; exact ⟨w_m, ⟨hlo, hhi, by linarith only [(abs_lt.mp him).1, h3, hpi3], by linarith only [(abs_lt.mp him).2, h3, hpi3]⟩, heq⟩)))))
  refine ⟨hx_cl, ?_⟩
  have hmx_euc := pstar_surface_dist_le_riemannianEDist g_m hSmV hIsoV (le_trans (by positivity) (le_max_left _ _)) hdx
  have hmax_le : max (s / 10) (r_m / 10) ≤ t := max_le (by linarith only [h16s_le_t, hs]) (by linarith only [hm_rad, ht_pos])
  have hx_rad : dist (coordinateToEuclidean (Y (ιV x))) (coordinateToEuclidean (Y y)) < 12 * t := by
    have htri := dist_triangle (coordinateToEuclidean (Y (ιV x))) (coordinateToEuclidean (Y (ιV m))) (coordinateToEuclidean (Y y))
    simp only [Function.comp_apply] at hmx_euc; rw [dist_comm] at hmx_euc
    linarith only [htri, hmx_euc, hrm_eq, hm_rad, hmax_le, ht_pos]
  simp only [Function.comp_apply, hιV_y, hCurvV x]; exact hcurv_cl x hx_cl hx_rad

/-- `hT_disj_Kedge`: `K_edge` is separated from `T_open` by intrinsic distance `> max (s / 10) (r_q / 10)`. -/
theorem pstar_wedge_edge_T_disj_Kedge
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀)
    {y : M} {s R_loc t r_in : ℝ} {N : ℕ} {ε C₂ C₃ : ℝ}
    (hN : 2 * utsGrowthSheets + 24 ≤ (N : ℝ)) (hN20 : (20 : ℝ) ≤ ((N - 2 : ℕ) : ℝ))
    (hs : 0 < s) (hε1000 : ε ≤ 1 / 1000) (h4s_le_rin : 4 * s ≤ r_in)
    (g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃)
    (oh : ThinSlabOtherHalfData d g)
    {V₀ : Type} [TopologicalSpace V₀] [T2Space V₀] [ChartedSpace ℂ V₀]
    [IsManifold 𝓘(ℝ,ℂ) ∞ V₀]
    (g_m : SmoothRiemannianMetric 𝓘(ℝ,ℂ) V₀)
    (ιV : V₀ → M) (yV : V₀)
    (hEmbV : IsEmbedding (Y ∘ ιV))
    (hSmV : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ (Y ∘ ιV))
    (hIsoV : ∀ (q : V₀) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ (Y ∘ ιV)) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ (Y ∘ ιV)) q w⟫ =
      g_m.inner q v w)
    (hRegV : ∀ q : V₀, RegularImmersionChart (Y ∘ ιV) (chartAt ℂ q))
    (Ψ₁V Ψ₂V : ℂ → V₀)
    (hΨ₁V_inj : InjOn Ψ₁V (almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N))
    (hΨ₂V_inj : InjOn Ψ₂V (almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) oh.α₂ (N - 2)))
    (hΨ₁V_gr : ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N,
      g.T ((Y ∘ ιV) (Ψ₁V w) - (Y ∘ ιV) yV) = logarithmicGraph g.u w)
    (hΨ₂V_gr : ∀ w ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) oh.α₂ (N - 2),
      g.T ((Y ∘ ιV) (Ψ₂V w) - (Y ∘ ιV) yV) = logarithmicGraph oh.u₂ w)
    (hu1_bd : ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N, |g.u w| ≤ 3 * s + ε * Real.exp w.re)
    (hu2_bd : ∀ w ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) oh.α₂ (N - 2), |oh.u₂ w| ≤ 3 * s + ε * Real.exp w.re)
    (hball1_in : ∀ w_p : ℂ, Real.log (4 * s) ≤ w_p.re → w_p.re ≤ Real.log (6 * t) →
      g.α + 5 * Real.pi ≤ w_p.im → w_p.im ≤ g.α + 2 * Real.pi * (N : ℝ) - 5 * Real.pi →
      ∀ w : ℂ, ‖w - w_p‖ < 3 / 2 → w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N)
    (hball2_in : ∀ w_p : ℂ, Real.log (4 * s) ≤ w_p.re → w_p.re ≤ Real.log (6 * t) →
      oh.α₂ + 5 * Real.pi ≤ w_p.im → w_p.im ≤ oh.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - 5 * Real.pi →
      ∀ w : ℂ, ‖w - w_p‖ < 3 / 2 → w ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) oh.α₂ (N - 2))
    (P_bot₁ P_top₁ P_bot₂ P_top₂ : Prop)
    {K_core_cov T_open : Set V₀}
    (hKcore_sub : K_core_cov ⊆ {q : V₀ | ENNReal.ofReal (r_in / 4) ≤ riemannianEDistOf g_m yV q ∧
      riemannianEDistOf g_m yV q ≤ ENNReal.ofReal (3 * r_in / 4)})
    (hT_bounds : ∀ q ∈ T_open, ENNReal.ofReal r_in < riemannianEDistOf g_m yV q ∧ riemannianEDistOf g_m yV q < ENNReal.ofReal t)
    (hT_no_band1 : ∀ q ∈ T_open, ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N, q = Ψ₁V w →
      ¬(g.α + 3 * Real.pi + 2 < w.im ∧ w.im < g.α + 2 * Real.pi * (N : ℝ) - 3 * Real.pi - 2))
    (hT_no_band2 : ∀ q ∈ T_open, ∀ w ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) oh.α₂ (N - 2), q = Ψ₂V w →
      ¬(oh.α₂ + 3 * Real.pi + 2 < w.im ∧ w.im < oh.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - 3 * Real.pi - 2)) :
    let K1b : Set V₀ := if P_bot₁ then Ψ₁V '' {w : ℂ | Real.log (4 * s) ≤ w.re ∧ w.re ≤ Real.log (6 * t) ∧ g.α + 5 * Real.pi ≤ w.im ∧ w.im ≤ g.α + 7 * Real.pi} else ∅
    let K1t : Set V₀ := if P_top₁ then Ψ₁V '' {w : ℂ | Real.log (4 * s) ≤ w.re ∧ w.re ≤ Real.log (6 * t) ∧ g.α + 2 * Real.pi * (N : ℝ) - 7 * Real.pi ≤ w.im ∧ w.im ≤ g.α + 2 * Real.pi * (N : ℝ) - 5 * Real.pi} else ∅
    let K2b : Set V₀ := if P_bot₂ then Ψ₂V '' {w : ℂ | Real.log (4 * s) ≤ w.re ∧ w.re ≤ Real.log (6 * t) ∧ oh.α₂ + 5 * Real.pi ≤ w.im ∧ w.im ≤ oh.α₂ + 7 * Real.pi} else ∅
    let K2t : Set V₀ := if P_top₂ then Ψ₂V '' {w : ℂ | Real.log (4 * s) ≤ w.re ∧ w.re ≤ Real.log (6 * t) ∧ oh.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - 7 * Real.pi ≤ w.im ∧ w.im ≤ oh.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - 5 * Real.pi} else ∅
    let K_edge : Set V₀ := K_core_cov ∪ (K1b ∪ (K1t ∪ (K2b ∪ K2t)))
    ∀ q ∈ T_open, ∀ x : V₀,
      riemannianEDistOf g_m q x ≤ ENNReal.ofReal
        (max (s / 10) (dist (coordinateToEuclidean ((Y ∘ ιV) q)) (coordinateToEuclidean ((Y ∘ ιV) yV)) / 10)) →
      x ∉ K_edge := by
  intro K1b K1t K2b K2t K_edge q hqT x hdx hxK
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hRin_pos : 0 < r_in := by linarith only [h4s_le_rin, hs]
  set r_q := dist (coordinateToEuclidean ((Y ∘ ιV) q)) (coordinateToEuclidean ((Y ∘ ιV) yV))
  have hq_lo := (hT_bounds q hqT).1; have hq_hi := (hT_bounds q hqT).2
  rcases hxK with hxCore | hx1b | hx1t | hx2b | hx2t
  · have hx_le := (hKcore_sub hxCore).2
    have hfin : riemannianEDistOf g_m yV q ≠ ⊤ := ne_top_of_lt (hq_hi.trans ENNReal.ofReal_lt_top)
    have hq_real_gt : r_in < (riemannianEDistOf g_m yV q).toReal := by
      have hd_pos : 0 < (riemannianEDistOf g_m yV q).toReal :=
        ENNReal.toReal_pos (ne_of_gt ((ENNReal.ofReal_pos.mpr hRin_pos).trans hq_lo)) hfin
      rw [← ENNReal.ofReal_toReal hfin] at hq_lo; exact (ENNReal.ofReal_lt_ofReal_iff hd_pos).mp hq_lo
    have hrq_le_d : r_q ≤ (riemannianEDistOf g_m yV q).toReal := by
      have h1 := pstar_surface_dist_le_riemannianEDist g_m hSmV hIsoV ENNReal.toReal_nonneg (by rw [ENNReal.ofReal_toReal hfin])
      rw [dist_comm] at h1; exact h1
    have htri := riemannianEDistOf_triangle g_m yV x q; rw [riemannianEDistOf_comm g_m x q] at htri
    have hsum : riemannianEDistOf g_m yV q ≤ ENNReal.ofReal (3 * r_in / 4 + max (s / 10) (r_q / 10)) := by
      rw [ENNReal.ofReal_add (by positivity) (le_trans (by positivity) (le_max_left _ _))]
      exact htri.trans (add_le_add hx_le hdx)
    have hle_real : (riemannianEDistOf g_m yV q).toReal ≤ 3 * r_in / 4 + max (s / 10) (r_q / 10) :=
      ENNReal.toReal_le_of_le_ofReal (by linarith only [hRin_pos, le_trans (by positivity : (0 : ℝ) ≤ s / 10) (le_max_left (s / 10) (r_q / 10))]) hsum
    rcases max_cases (s / 10) (r_q / 10) with ⟨hM, _⟩ | ⟨hM, _⟩
    · linarith only [hq_real_gt, hle_real, hM, h4s_le_rin, hs]
    · linarith only [hq_real_gt, hle_real, hM, hrq_le_d, hRin_pos]
  · dsimp only [K1b] at hx1b; split_ifs at hx1b with hPb
    · obtain ⟨w_x, ⟨h1, h2, h3, h4⟩, rfl⟩ := hx1b
      obtain ⟨w_q, hwq, hq_eq, him⟩ := pstar_edge_one_hop_disj g_m hEmbV hSmV hIsoV hRegV yV g.mg.orthogonal
        (pstar_open_rect _ _ _ _) hΨ₁V_inj g.mg.smooth hΨ₁V_gr hs hε1000 hu1_bd h1
        (fun w hw => hball1_in w_x h1 h2 h3 (by nlinarith only [h4, hN, utsGrowthSheets_gt_ten, hpi3]) w ((mem_ball_iff_norm.mp hw).trans (by norm_num))) hdx
      exact hT_no_band1 q hqT w_q hwq hq_eq ⟨by linarith only [(abs_lt.mp him).1, h3, hpi3], by nlinarith only [(abs_lt.mp him).2, h4, hN, utsGrowthSheets_gt_ten, hpi3]⟩
    · exact hx1b.elim
  · dsimp only [K1t] at hx1t; split_ifs at hx1t with hPt
    · obtain ⟨w_x, ⟨h1, h2, h3, h4⟩, rfl⟩ := hx1t
      obtain ⟨w_q, hwq, hq_eq, him⟩ := pstar_edge_one_hop_disj g_m hEmbV hSmV hIsoV hRegV yV g.mg.orthogonal
        (pstar_open_rect _ _ _ _) hΨ₁V_inj g.mg.smooth hΨ₁V_gr hs hε1000 hu1_bd h1
        (fun w hw => hball1_in w_x h1 h2 (by nlinarith only [h3, hN, utsGrowthSheets_gt_ten, hpi3]) h4 w ((mem_ball_iff_norm.mp hw).trans (by norm_num))) hdx
      exact hT_no_band1 q hqT w_q hwq hq_eq ⟨by nlinarith only [(abs_lt.mp him).1, h3, hN, utsGrowthSheets_gt_ten, hpi3], by linarith only [(abs_lt.mp him).2, h4, hpi3]⟩
    · exact hx1t.elim
  · dsimp only [K2b] at hx2b; split_ifs at hx2b with hPb
    · obtain ⟨w_x, ⟨h1, h2, h3, h4⟩, rfl⟩ := hx2b
      obtain ⟨w_q, hwq, hq_eq, him⟩ := pstar_edge_one_hop_disj g_m hEmbV hSmV hIsoV hRegV yV oh.mg₂.orthogonal
        (pstar_open_rect _ _ _ _) hΨ₂V_inj oh.mg₂.smooth hΨ₂V_gr hs hε1000 hu2_bd h1
        (fun w hw => hball2_in w_x h1 h2 h3 (by nlinarith only [h4, hN20, hpi3]) w ((mem_ball_iff_norm.mp hw).trans (by norm_num))) hdx
      exact hT_no_band2 q hqT w_q hwq hq_eq ⟨by linarith only [(abs_lt.mp him).1, h3, hpi3], by nlinarith only [(abs_lt.mp him).2, h4, hN20, hpi3]⟩
    · exact hx2b.elim
  · dsimp only [K2t] at hx2t; split_ifs at hx2t with hPt
    · obtain ⟨w_x, ⟨h1, h2, h3, h4⟩, rfl⟩ := hx2t
      obtain ⟨w_q, hwq, hq_eq, him⟩ := pstar_edge_one_hop_disj g_m hEmbV hSmV hIsoV hRegV yV oh.mg₂.orthogonal
        (pstar_open_rect _ _ _ _) hΨ₂V_inj oh.mg₂.smooth hΨ₂V_gr hs hε1000 hu2_bd h1
        (fun w hw => hball2_in w_x h1 h2 (by nlinarith only [h3, hN20, hpi3]) h4 w ((mem_ball_iff_norm.mp hw).trans (by norm_num))) hdx
      exact hT_no_band2 q hqT w_q hwq hq_eq ⟨by nlinarith only [(abs_lt.mp him).1, h3, hN20, hpi3], by linarith only [(abs_lt.mp him).2, h4, hpi3]⟩
    · exact hx2t.elim

end PStarSurfaceWedgeEdgeProps
end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.pstar_wedge_edge_curv_T
#print axioms TwoAxisHelicoid.pstar_wedge_edge_curv_int
#print axioms TwoAxisHelicoid.pstar_wedge_edge_T_disj_Kedge
