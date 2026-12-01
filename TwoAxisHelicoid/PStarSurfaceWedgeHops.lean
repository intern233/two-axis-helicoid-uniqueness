import TwoAxisHelicoid.PStarSurfaceWedgeCover
import TwoAxisHelicoid.PStarSurfaceWedgeEdgeHelpers

/-!
# Surface Bridge Module 3B-4B0: Shared Log-Graph Pullback Hops & Edge-Collar Cover

Exports for `PStarSurfaceWedgeEdge`:
1. `pstarWedgeEdgeCoverCount`: uniform dyadic-band cover patch count `N_cov(N, ε, C₁, C₁bar)`.
2. `pstar_edge_exit_two_hop`: two-hop pullback for `hcurv_T`.
3. `pstar_edge_one_hop_int`: one-hop pullback for `hcurv_int`.
4. `pstar_edge_one_hop_disj`: one-hop pullback for `hT_disj_Kedge`.
5. `pstar_wedge_edge_cover_build`: builds the dyadic-band cover on `K_edge = K_core ∪ K1b ∪ K1t ∪ K2b ∪ K2t`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
section PStarSurfaceWedgeHops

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

/-- Uniform total dyadic-band edge-cover patch count `N_cov(N, ε, C₁, C₁bar)` for `pstar_surface_lemma_D`. -/
def pstarWedgeEdgeCoverCount (N : ℕ) (ε C₁ C₁bar : ℝ) : ℕ :=
  pstarWedgeCoreCoverCount N ε C₁ C₁bar +
    (pstarWedgeStripCoverCount C₁bar +
      (pstarWedgeStripCoverCount C₁bar +
        (pstarWedgeStripCoverCount C₁bar + pstarWedgeStripCoverCount C₁bar)))

/-- Shared two-hop exit pullback helper for all four outer flap seams in `hcurv_T`. -/
theorem pstar_edge_exit_two_hop
    {V₀ : Type*} [TopologicalSpace V₀] [T2Space V₀] [ChartedSpace ℂ V₀] [IsManifold 𝓘(ℝ,ℂ) ∞ V₀]
    (g_m : SmoothRiemannianMetric 𝓘(ℝ,ℂ) V₀) {Y : V₀ → Fin 3 → ℝ}
    (hEmbV : IsEmbedding Y) (hSmV : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (hIsoV : ∀ (q : V₀) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q w⟫ = g_m.inner q v w)
    (hRegV : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (yV : V₀) {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} (horth : ∀ a b, T a ⬝ᵥ T b = a ⬝ᵥ b)
    {ΨV : ℂ → V₀} {u : ℂ → ℝ} {Ω : Set ℂ} (hΩo : IsOpen Ω) (hinj : InjOn ΨV Ω)
    (hsm : ∀ w ∈ Ω, ContDiffAt ℝ ∞ u w) (hgr : ∀ w ∈ Ω, T (Y (ΨV w) - Y yV) = logarithmicGraph u w)
    {s ε : ℝ} (hs : 0 < s) (hε1000 : ε ≤ 1 / 1000)
    (hu_bd : ∀ w ∈ Ω, |u w| ≤ 3 * s + ε * Real.exp w.re)
    {w_p : ℂ} (hw_lo : Real.log (32 * s) ≤ w_p.re)
    (hball32 : ∀ w : ℂ, ‖w - w_p‖ < 3 / 2 → w ∈ Ω)
    {q m_mid : V₀}
    (hqp : riemannianEDistOf g_m q (ΨV w_p) < ENNReal.ofReal (max ((6 / 10 : ℝ) * s)
      ((3 / 10 : ℝ) * dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y yV)))))
    (hqm : riemannianEDistOf g_m q m_mid < ENNReal.ofReal (max ((6 / 10 : ℝ) * s)
      ((3 / 10 : ℝ) * dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y yV))) / 2))
    (hmp : riemannianEDistOf g_m m_mid (ΨV w_p) < ENNReal.ofReal (max ((6 / 10 : ℝ) * s)
      ((3 / 10 : ℝ) * dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y yV))) / 2)) :
    ∃ w_q ∈ Ω, q = ΨV w_q ∧ |w_q.im - w_p.im| < 1 := by
  set r_q := dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y yV))
  set L := max ((6 / 10 : ℝ) * s) ((3 / 10 : ℝ) * r_q)
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hqp_euc := pstar_surface_dist_le_riemannianEDist g_m hSmV hIsoV hL_pos.le hqp.le
  have hwp_in : w_p ∈ Ω := hball32 w_p (by simp)
  have hexp_ge : 32 * s ≤ Real.exp w_p.re := by rw [← Real.exp_log (by positivity : 0 < 32 * s)]; exact Real.exp_le_exp.mpr hw_lo
  have hwp_rad : 32 * s ≤ dist (coordinateToEuclidean (Y (ΨV w_p))) (coordinateToEuclidean (Y yV)) := by
    have hu : |u w_p| ≤ (4 / 5 : ℝ) * Real.exp w_p.re := by have := hu_bd w_p hwp_in; nlinarith only [this, hexp_ge, hε1000, Real.exp_pos w_p.re]
    exact hexp_ge.trans (pstar_wedge_log_graph_dist_bounds horth (hgr w_p hwp_in) hu).1
  have hrq_gt : 2 * s < r_q := by
    by_contra hle; push Not at hle
    have hL_eq : L = (6 / 10 : ℝ) * s := max_eq_left (by linarith only [hle, hs])
    have htri := dist_triangle (coordinateToEuclidean (Y (ΨV w_p))) (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y yV))
    rw [dist_comm] at hqp_euc; linarith only [hwp_rad, htri, hqp_euc, hle, hL_eq, hs]
  have hL_eq : L = (3 / 10 : ℝ) * r_q := max_eq_right (by linarith only [hrq_gt, hs])
  have hL2 : L / 2 = (3 / 20 : ℝ) * r_q := by rw [hL_eq]; ring
  have hexp_half_lt2 : Real.exp (1 / 2 : ℝ) < 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num; linarith only [Real.exp_one_lt_d9]
    nlinarith only [hsq, Real.exp_pos (1 / 2 : ℝ)]
  obtain ⟨w_q, hwq_in, hq_eq, hdist_wq⟩ := pstar_wedge_two_hop_log_ball g_m hEmbV hSmV hIsoV hRegV yV
    horth hΩo hinj hsm hgr
    (fun w hw => hball32 w ((mem_ball_iff_norm.mp hw).trans (by norm_num)))
    (fun w₁ hw₁ w hw => hball32 w (by
      calc ‖w - w_p‖ = ‖(w - w₁) + (w₁ - w_p)‖ := by congr 1; ring
        _ ≤ ‖w - w₁‖ + ‖w₁ - w_p‖ := norm_add_le _ _
        _ < 1 + 1 / 2 := add_lt_add (mem_ball_iff_norm.mp hw) (mem_ball_iff_norm.mp hw₁)
        _ = 3 / 2 := by norm_num))
    (fun w hw hcl => by
      have hre_abs : |w.re - w_p.re| < 1 / 2 := (Complex.abs_re_le_norm (w - w_p)).trans_lt hcl
      have h16 : 16 * s < Real.exp w.re := by
        have hlo : Real.log (16 * s) < w.re := by
          have : Real.log (16 * s) + 1 / 2 < Real.log (32 * s) := by
            rw [← Real.log_exp (1 / 2 : ℝ), ← Real.log_mul (by positivity) (Real.exp_pos _).ne']
            exact Real.log_lt_log (by positivity) (by nlinarith only [hexp_half_lt2, hs])
          linarith only [(abs_lt.mp hre_abs).1, hw_lo, this]
        rw [← Real.exp_log (by positivity : 0 < 16 * s)]; exact Real.exp_lt_exp.mpr hlo
      have := hu_bd w hw; nlinarith only [this, h16, hε1000, Real.exp_pos w.re])
    (by linarith only [hrq_gt, hs]) le_rfl (hL2 ▸ hqm) (hL2 ▸ hmp)
  exact ⟨w_q, hwq_in, hq_eq, (Complex.abs_im_le_norm (w_q - w_p)).trans_lt hdist_wq⟩

/-- Shared one-hop pullback helper for `hcurv_int` (`d(m, ΨV w_p) < max(s/9, r_m/9)` with `w_p.re ≥ log(32 s)`). -/
theorem pstar_edge_one_hop_int
    {V₀ : Type*} [TopologicalSpace V₀] [T2Space V₀] [ChartedSpace ℂ V₀] [IsManifold 𝓘(ℝ,ℂ) ∞ V₀]
    (g_m : SmoothRiemannianMetric 𝓘(ℝ,ℂ) V₀) {Y : V₀ → Fin 3 → ℝ}
    (hEmbV : IsEmbedding Y) (hSmV : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (hIsoV : ∀ (q : V₀) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q w⟫ = g_m.inner q v w)
    (hRegV : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (yV : V₀) {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} (horth : ∀ a b, T a ⬝ᵥ T b = a ⬝ᵥ b)
    {ΨV : ℂ → V₀} {u : ℂ → ℝ} {Ω : Set ℂ} (hΩo : IsOpen Ω) (hinj : InjOn ΨV Ω)
    (hsm : ∀ w ∈ Ω, ContDiffAt ℝ ∞ u w) (hgr : ∀ w ∈ Ω, T (Y (ΨV w) - Y yV) = logarithmicGraph u w)
    {s t ε : ℝ} (hs : 0 < s) (ht : 0 < t) (hε1000 : ε ≤ 1 / 1000)
    (hu_bd : ∀ w ∈ Ω, |u w| ≤ 3 * s + ε * Real.exp w.re)
    {w_p : ℂ} (hw_lo : Real.log (32 * s) ≤ w_p.re)
    (hball1 : ball w_p 1 ⊆ Ω)
    {m : V₀} (hm_rad : dist (coordinateToEuclidean (Y m)) (coordinateToEuclidean (Y yV)) ≤ 4 * t)
    (hmp : riemannianEDistOf g_m m (ΨV w_p) < ENNReal.ofReal (max (s / 9)
      (dist (coordinateToEuclidean (Y m)) (coordinateToEuclidean (Y yV)) / 9))) :
    ∃ w_m : ℂ, Real.log (4 * s) ≤ w_m.re ∧ w_m.re ≤ Real.log (6 * t) ∧
      |w_m.im - w_p.im| < 1 / 2 ∧ ΨV w_m = m := by
  set r_m := dist (coordinateToEuclidean (Y m)) (coordinateToEuclidean (Y yV))
  set L := max (s / 9) (r_m / 9)
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hmp_euc := pstar_surface_dist_le_riemannianEDist g_m hSmV hIsoV hL_pos.le hmp.le
  have hwp_in : w_p ∈ Ω := hball1 (mem_ball_self one_pos)
  have hexp_ge : 32 * s ≤ Real.exp w_p.re := by rw [← Real.exp_log (by positivity : 0 < 32 * s)]; exact Real.exp_le_exp.mpr hw_lo
  have hu_p : |u w_p| ≤ (4 / 5 : ℝ) * Real.exp w_p.re := by have := hu_bd w_p hwp_in; nlinarith only [this, hexp_ge, hε1000, Real.exp_pos w_p.re]
  have hwp_rad := pstar_wedge_log_graph_dist_bounds horth (hgr w_p hwp_in) hu_p
  have hrm_gt : s < r_m := by
    by_contra hle; push Not at hle
    have hL_eq : L = s / 9 := max_eq_left (by linarith only [hle])
    have htri := dist_triangle (coordinateToEuclidean (Y (ΨV w_p))) (coordinateToEuclidean (Y m)) (coordinateToEuclidean (Y yV))
    rw [dist_comm] at hmp_euc; linarith only [hwp_rad.1, hexp_ge, htri, hmp_euc, hle, hL_eq, hs]
  have hL_eq : L = r_m / 9 := max_eq_right (by linarith only [hrm_gt])
  have hL_lt : L < Real.exp w_p.re / 4 := by
    have htri := dist_triangle (coordinateToEuclidean (Y m)) (coordinateToEuclidean (Y (ΨV w_p))) (coordinateToEuclidean (Y yV))
    linarith only [htri, hmp_euc, hwp_rad.2, hL_eq, Real.exp_pos w_p.re]
  obtain ⟨w_m, hwm_b, hwm_eq⟩ := pstar_surface_log_graph_intrinsic_ball g_m hEmbV hSmV hIsoV hRegV yV
    horth hΩo hinj hsm hgr hball1
    (by rw [riemannianEDistOf_comm]; exact hmp.trans ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hL_lt))
  have hre_abs : |w_m.re - w_p.re| < 1 / 2 := (Complex.abs_re_le_norm (w_m - w_p)).trans_lt (mem_ball_iff_norm.mp hwm_b)
  have him_abs : |w_m.im - w_p.im| < 1 / 2 := (Complex.abs_im_le_norm (w_m - w_p)).trans_lt (mem_ball_iff_norm.mp hwm_b)
  have hexp_half_lt2 : Real.exp (1 / 2 : ℝ) < 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num; linarith only [Real.exp_one_lt_d9]
    nlinarith only [hsq, Real.exp_pos (1 / 2 : ℝ)]
  have hwm_lo : Real.log (4 * s) ≤ w_m.re := by
    have : Real.log (4 * s) + 1 / 2 < Real.log (32 * s) := by
      rw [← Real.log_exp (1 / 2 : ℝ), ← Real.log_mul (by positivity) (Real.exp_pos _).ne']
      exact Real.log_lt_log (by positivity) (by nlinarith only [hexp_half_lt2, hs])
    linarith only [(abs_lt.mp hre_abs).1, hw_lo, this]
  have hwm_in : w_m ∈ Ω := hball1 (ball_subset_ball (by norm_num) hwm_b)
  have hwm_hi : w_m.re ≤ Real.log (6 * t) := by
    have hexp_m : 4 * s ≤ Real.exp w_m.re := by rw [← Real.exp_log (by positivity : 0 < 4 * s)]; exact Real.exp_le_exp.mpr hwm_lo
    have hu_m : |u w_m| ≤ (4 / 5 : ℝ) * Real.exp w_m.re := by have := hu_bd w_m hwm_in; nlinarith only [this, hexp_m, hε1000, Real.exp_pos w_m.re]
    have hrad_m := (pstar_wedge_log_graph_dist_bounds horth (hgr w_m hwm_in) hu_m).1
    rw [hwm_eq] at hrad_m
    rw [← Real.log_exp w_m.re]; exact Real.log_le_log (Real.exp_pos _) (by linarith only [hrad_m, hm_rad, ht])
  exact ⟨w_m, hwm_lo, hwm_hi, him_abs, hwm_eq⟩

/-- Shared one-hop pullback helper for `hT_disj_Kedge` (`d(q, ΨV w_x) ≤ max(s/10, r_q/10)` with `w_x.re ≥ log(4 s)`). -/
theorem pstar_edge_one_hop_disj
    {V₀ : Type*} [TopologicalSpace V₀] [T2Space V₀] [ChartedSpace ℂ V₀] [IsManifold 𝓘(ℝ,ℂ) ∞ V₀]
    (g_m : SmoothRiemannianMetric 𝓘(ℝ,ℂ) V₀) {Y : V₀ → Fin 3 → ℝ}
    (hEmbV : IsEmbedding Y) (hSmV : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (hIsoV : ∀ (q : V₀) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q w⟫ = g_m.inner q v w)
    (hRegV : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (yV : V₀) {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} (horth : ∀ a b, T a ⬝ᵥ T b = a ⬝ᵥ b)
    {ΨV : ℂ → V₀} {u : ℂ → ℝ} {Ω : Set ℂ} (hΩo : IsOpen Ω) (hinj : InjOn ΨV Ω)
    (hsm : ∀ w ∈ Ω, ContDiffAt ℝ ∞ u w) (hgr : ∀ w ∈ Ω, T (Y (ΨV w) - Y yV) = logarithmicGraph u w)
    {s ε : ℝ} (hs : 0 < s) (hε1000 : ε ≤ 1 / 1000)
    (hu_bd : ∀ w ∈ Ω, |u w| ≤ 3 * s + ε * Real.exp w.re)
    {w_x : ℂ} (hw_lo : Real.log (4 * s) ≤ w_x.re) (hball1 : ball w_x 1 ⊆ Ω)
    {q : V₀} (hdx : riemannianEDistOf g_m q (ΨV w_x) ≤ ENNReal.ofReal (max (s / 10)
      (dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y yV)) / 10))) :
    ∃ w_q ∈ Ω, q = ΨV w_q ∧ |w_q.im - w_x.im| < 1 / 2 := by
  set r_q := dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y yV))
  have hqx_euc := pstar_surface_dist_le_riemannianEDist g_m hSmV hIsoV (le_trans (by positivity) (le_max_left _ _)) hdx
  have hwx_in : w_x ∈ Ω := hball1 (mem_ball_self one_pos)
  have hexp_ge : 4 * s ≤ Real.exp w_x.re := by rw [← Real.exp_log (by positivity : 0 < 4 * s)]; exact Real.exp_le_exp.mpr hw_lo
  have hu_x : |u w_x| ≤ (4 / 5 : ℝ) * Real.exp w_x.re := by have := hu_bd w_x hwx_in; nlinarith only [this, hexp_ge, hε1000, Real.exp_pos w_x.re]
  have hwx_rad := pstar_wedge_log_graph_dist_bounds horth (hgr w_x hwx_in) hu_x
  have hrq_gt : s < r_q := by
    by_contra hle; push Not at hle
    have hM : max (s / 10) (r_q / 10) = s / 10 := max_eq_left (by linarith only [hle])
    have htri := dist_triangle (coordinateToEuclidean (Y (ΨV w_x))) (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y yV))
    rw [dist_comm] at hqx_euc; linarith only [hwx_rad.1, hexp_ge, htri, hqx_euc, hle, hM, hs]
  have hM : max (s / 10) (r_q / 10) = r_q / 10 := max_eq_right (by linarith only [hrq_gt])
  have hlt : r_q / 10 < Real.exp w_x.re / 4 := by
    have htri := dist_triangle (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y (ΨV w_x))) (coordinateToEuclidean (Y yV))
    linarith only [htri, hqx_euc, hwx_rad.2, hM, Real.exp_pos w_x.re]
  obtain ⟨w_q, hwq_b, hwq_eq⟩ := pstar_surface_log_graph_intrinsic_ball g_m hEmbV hSmV hIsoV hRegV yV
    horth hΩo hinj hsm hgr hball1
    (by rw [riemannianEDistOf_comm]; exact (hM ▸ hdx).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hlt))
  exact ⟨w_q, hball1 (ball_subset_ball (by norm_num) hwq_b), hwq_eq.symm,
    (Complex.abs_im_le_norm (w_q - w_x)).trans_lt (mem_ball_iff_norm.mp hwq_b)⟩

/-- Builds the combined dyadic-band edge-collar cover on `K_edge = K_core_cov ∪ (K1b ∪ (K1t ∪ (K2b ∪ K2t)))`. -/
theorem pstar_wedge_edge_cover_build
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀)
    {y : M} {s R_loc t : ℝ} {N : ℕ} {ε C₁ C₂ C₃ C₁bar : ℝ}
    (hN : 2 * utsGrowthSheets + 24 ≤ (N : ℝ))
    (hs : 0 < s) (hε0 : 0 < ε) (hε1000 : ε ≤ 1 / 1000) (hC₁ : 1 ≤ C₁) (_hC₂ : 8 ≤ C₂) (hC₁bar : 1 ≤ C₁bar)
    (h16s_le_t : 16 * s ≤ t) (h6t_lt_R4 : 6 * t < R_loc / (4 * C₂)) (h6t_lt_R2 : 6 * t < R_loc / (2 * C₂))
    (g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃)
    (oh : ThinSlabOtherHalfData d g)
    {V₀ : Type} [TopologicalSpace V₀] [T2Space V₀] [ChartedSpace ℂ V₀]
    [IsManifold 𝓘(ℝ,ℂ) ∞ V₀] [SigmaCompactSpace V₀] [PreconnectedSpace V₀]
    [T2Space (TangentBundle 𝓘(ℝ,ℂ) V₀)]
    (V₀_homeo : V₀ ≃ₜ ℂ)
    (g_m : SmoothRiemannianMetric 𝓘(ℝ,ℂ) V₀)
    (ιV : V₀ → M) (yV : V₀)
    (hEmbV : IsEmbedding (Y ∘ ιV))
    (hSmV : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ (Y ∘ ιV))
    (hIsoV : ∀ (q : V₀) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ (Y ∘ ιV)) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ (Y ∘ ιV)) q w⟫ =
      g_m.inner q v w)
    (hRegV : ∀ q : V₀, RegularImmersionChart (Y ∘ ιV) (chartAt ℂ q))
    (hMinV : ∀ q : V₀, coordinateMeanCurvature ((Y ∘ ιV) ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (hCurvV : ∀ q : V₀, surfaceCurvatureScale (Y ∘ ιV) q = surfaceCurvatureScale Y (ιV q))
    (hcomp_y : IsCompact {q : V₀ | riemannianEDistOf g_m yV q ≤ ENNReal.ofReal (6 * (pstarWedgeRin N ε C₁ * s))})
    (hcomp_z : ∀ z : V₀, riemannianEDistOf g_m yV z ≤ ENNReal.ofReal (5 * (pstarWedgeRin N ε C₁ * s) / 8) →
      IsCompact {q : V₀ | riemannianEDistOf g_m z q ≤ ENNReal.ofReal (6 * s)})
    (hcurv_core : ∀ q : V₀, riemannianEDistOf g_m yV q ≤ ENNReal.ofReal (pstarWedgeRin N ε C₁ * s) →
      surfaceCurvatureScale Y (ιV q) ≤ 2 * C₁ / s)
    (Ψ₁V Ψ₂V : ℂ → V₀)
    (hΨ₁V_gr : ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N,
      g.T ((Y ∘ ιV) (Ψ₁V w) - (Y ∘ ιV) yV) = logarithmicGraph g.u w)
    (hΨ₂V_gr : ∀ w ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) oh.α₂ (N - 2),
      g.T ((Y ∘ ιV) (Ψ₂V w) - (Y ∘ ιV) yV) = logarithmicGraph oh.u₂ w)
    (hu1_bd : ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N, |g.u w| ≤ 3 * s + ε * Real.exp w.re)
    (hu2_bd : ∀ w ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) oh.α₂ (N - 2), |oh.u₂ w| ≤ 3 * s + ε * Real.exp w.re)
    (P_bot₁ P_top₁ P_bot₂ P_top₂ : Prop) :
    let r_in := pstarWedgeRin N ε C₁ * s
    let K1b : Set V₀ := if P_bot₁ then Ψ₁V '' {w : ℂ | Real.log (4 * s) ≤ w.re ∧ w.re ≤ Real.log (6 * t) ∧ g.α + 5 * Real.pi ≤ w.im ∧ w.im ≤ g.α + 7 * Real.pi} else ∅
    let K1t : Set V₀ := if P_top₁ then Ψ₁V '' {w : ℂ | Real.log (4 * s) ≤ w.re ∧ w.re ≤ Real.log (6 * t) ∧ g.α + 2 * Real.pi * (N : ℝ) - 7 * Real.pi ≤ w.im ∧ w.im ≤ g.α + 2 * Real.pi * (N : ℝ) - 5 * Real.pi} else ∅
    let K2b : Set V₀ := if P_bot₂ then Ψ₂V '' {w : ℂ | Real.log (4 * s) ≤ w.re ∧ w.re ≤ Real.log (6 * t) ∧ oh.α₂ + 5 * Real.pi ≤ w.im ∧ w.im ≤ oh.α₂ + 7 * Real.pi} else ∅
    let K2t : Set V₀ := if P_top₂ then Ψ₂V '' {w : ℂ | Real.log (4 * s) ≤ w.re ∧ w.re ≤ Real.log (6 * t) ∧ oh.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - 7 * Real.pi ≤ w.im ∧ w.im ≤ oh.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - 5 * Real.pi} else ∅
    ∃ K_core_cov : Set V₀,
      {q : V₀ | ENNReal.ofReal (3 * r_in / 8) ≤ riemannianEDistOf g_m yV q ∧
        riemannianEDistOf g_m yV q ≤ ENNReal.ofReal (5 * r_in / 8)} ⊆ K_core_cov ∧
      K_core_cov ⊆ {q : V₀ | ENNReal.ofReal (r_in / 4) ≤ riemannianEDistOf g_m yV q ∧
        riemannianEDistOf g_m yV q ≤ ENNReal.ofReal (3 * r_in / 4)} ∧
      (∀ k : Fin (pstarShellCount s t + 1),
        ∃ (P_cov : Fin (pstarWedgeEdgeCoverCount N ε C₁ C₁bar) → Set SurfaceEuclideanSpace)
          (c_cov : Fin (pstarWedgeEdgeCoverCount N ε C₁ C₁bar) → SurfaceEuclideanSpace),
          (∀ j, IsPreconnected (P_cov j)) ∧
          (∀ j, ∀ q ∈ P_cov j, ‖q - c_cov j‖ < pstarBandRho C₁bar s k.1) ∧
          (∀ m ∈ K_core_cov ∪ (K1b ∪ (K1t ∪ (K2b ∪ K2t))),
            (k.1 = 0 ∨ pstarBandR s k.1 / 2 ≤ dist (coordinateToEuclidean ((Y ∘ ιV) m)) (coordinateToEuclidean ((Y ∘ ιV) yV))) →
            dist (coordinateToEuclidean ((Y ∘ ιV) m)) (coordinateToEuclidean ((Y ∘ ιV) yV)) ≤ 4 * pstarBandR s k.1 →
            ∃ j, coordinateToEuclidean ((Y ∘ ιV) m) ∈ P_cov j) ∧
          (∀ j, P_cov j ⊆ coordinateToEuclidean '' ((Y ∘ ιV) '' (K_core_cov ∪ (K1b ∪ (K1t ∪ (K2b ∪ K2t))))))) := by
  intro r_in K1b K1t K2b K2t
  have hpi := Real.pi_pos
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have ht_pos : 0 < t := by linarith only [hs, h16s_le_t]
  have hN4 : 4 ≤ N := by
    have h1 : (4 : ℝ) ≤ (N : ℝ) := by linarith only [hN, utsGrowthSheets_gt_ten]
    exact_mod_cast h1
  have hN20 : (20 : ℝ) ≤ ((N - 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; linarith only [hN, utsGrowthSheets_gt_ten]
  obtain ⟨K_core_cov, hKcore_sup, hKcore_sub, hKcore_cov⟩ := pstar_wedge_core_collar_cover (t := t)
    g_m hSmV hIsoV hRegV hMinV V₀_homeo yV hC₁ hC₁bar hs h16s_le_t hcomp_y hcomp_z
    (fun q hq => by rw [hCurvV q]; exact hcurv_core q hq)
  let U₁_cov := almostFlatLogRegion (7 * s / 2) (R_loc / (2 * C₂)) g.α N
  let U₂_cov := almostFlatLogRegion (7 * s / 2) (R_loc / (4 * C₂)) oh.α₂ (N - 2)
  have hU₁_sub : U₁_cov ⊆ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N :=
    fun w hw => ⟨(Real.log_lt_log (by positivity) (by linarith only [hs])).trans hw.1, hw.2.1, hw.2.2.1, hw.2.2.2⟩
  have hU₂_sub : U₂_cov ⊆ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) oh.α₂ (N - 2) :=
    fun w hw => ⟨(Real.log_lt_log (by positivity) (by linarith only [hs])).trans hw.1, hw.2.1, hw.2.2.1, hw.2.2.2⟩
  have hslope1 : ∀ w ∈ U₁_cov, ‖utsMgSlope g.u w‖ ≤ 1 := fun w hw => by
    rw [uts_mg_slope_norm]
    have hsq : ‖utsMgGrad g.u w‖ ^ 2 ≤ (ε * Real.exp w.re) ^ 2 := by
      rw [uts_mg_grad_norm_sq, mul_pow, ← Real.exp_nat_mul]
      simpa [show (2 : ℕ) * w.re = 2 * w.re by ring] using g.mg.gradient w (hU₁_sub hw)
    have hgn := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    calc Real.exp (-w.re) * ‖utsMgGrad g.u w‖ ≤ Real.exp (-w.re) * (ε * Real.exp w.re) := mul_le_mul_of_nonneg_left hgn (Real.exp_pos _).le
      _ = ε * (Real.exp (-w.re) * Real.exp w.re) := by ring
      _ = ε := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ 1 := by linarith only [hε1000]
  have hslope2 : ∀ w ∈ U₂_cov, ‖utsMgSlope oh.u₂ w‖ ≤ 1 := fun w hw => by
    rw [uts_mg_slope_norm]
    have hsq : ‖utsMgGrad oh.u₂ w‖ ^ 2 ≤ ((1 / 1000 : ℝ) * Real.exp w.re) ^ 2 := by
      rw [uts_mg_grad_norm_sq, mul_pow, ← Real.exp_nat_mul]
      simpa [show (2 : ℕ) * w.re = 2 * w.re by ring] using oh.mg₂.gradient w (hU₂_sub hw)
    have hgn := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    calc Real.exp (-w.re) * ‖utsMgGrad oh.u₂ w‖ ≤ Real.exp (-w.re) * ((1 / 1000 : ℝ) * Real.exp w.re) := mul_le_mul_of_nonneg_left hgn (Real.exp_pos _).le
      _ = (1 / 1000 : ℝ) * (Real.exp (-w.re) * Real.exp w.re) := by ring
      _ = 1 / 1000 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ 1 := by norm_num
  have hu1_le_cov : ∀ w ∈ U₁_cov, |g.u w| ≤ Real.exp w.re := fun w hw => by
    have hexp : 7 * s / 2 < Real.exp w.re := by rw [← Real.exp_log (by positivity : 0 < 7 * s / 2)]; exact Real.exp_lt_exp.mpr hw.1
    have h1 := hu1_bd w (hU₁_sub hw); nlinarith only [h1, hexp, hε1000, Real.exp_pos w.re]
  have hu2_le_cov : ∀ w ∈ U₂_cov, |oh.u₂ w| ≤ Real.exp w.re := fun w hw => by
    have hexp : 7 * s / 2 < Real.exp w.re := by rw [← Real.exp_log (by positivity : 0 < 7 * s / 2)]; exact Real.exp_lt_exp.mpr hw.1
    have h1 := hu2_bd w (hU₂_sub hw); nlinarith only [h1, hexp, hε1000, Real.exp_pos w.re]
  have hcov_1b := pstar_wedge_strip_band_cover g_m hEmbV hSmV hIsoV hRegV yV g.mg.orthogonal (pstar_open_rect _ _ _ _)
    (fun w hw => g.mg.smooth w (hU₁_sub hw)) (fun w hw => hΨ₁V_gr w (hU₁_sub hw)) hslope1 hu1_le_cov
    hs h16s_le_t hC₁bar (by ring : g.α + 7 * Real.pi - (g.α + 5 * Real.pi) = 2 * Real.pi)
    (fun w hw => ⟨(Real.log_lt_log (by positivity) (by linarith only [hs])).trans_le hw.1,
      hw.2.1.trans_lt (Real.log_lt_log (by positivity) h6t_lt_R2),
      by linarith only [hw.2.2.1, hpi], by nlinarith only [hw.2.2.2, hN, utsGrowthSheets_gt_ten, hpi3]⟩) P_bot₁
  have hcov_1t := pstar_wedge_strip_band_cover g_m hEmbV hSmV hIsoV hRegV yV g.mg.orthogonal (pstar_open_rect _ _ _ _)
    (fun w hw => g.mg.smooth w (hU₁_sub hw)) (fun w hw => hΨ₁V_gr w (hU₁_sub hw)) hslope1 hu1_le_cov
    hs h16s_le_t hC₁bar (by ring : g.α + 2 * Real.pi * (N : ℝ) - 5 * Real.pi - (g.α + 2 * Real.pi * (N : ℝ) - 7 * Real.pi) = 2 * Real.pi)
    (fun w hw => ⟨(Real.log_lt_log (by positivity) (by linarith only [hs])).trans_le hw.1,
      hw.2.1.trans_lt (Real.log_lt_log (by positivity) h6t_lt_R2),
      by nlinarith only [hw.2.2.1, hN, utsGrowthSheets_gt_ten, hpi3], by linarith only [hw.2.2.2, hpi]⟩) P_top₁
  have hcov_2b := pstar_wedge_strip_band_cover g_m hEmbV hSmV hIsoV hRegV yV oh.mg₂.orthogonal (pstar_open_rect _ _ _ _)
    (fun w hw => oh.mg₂.smooth w (hU₂_sub hw)) (fun w hw => hΨ₂V_gr w (hU₂_sub hw)) hslope2 hu2_le_cov
    hs h16s_le_t hC₁bar (by ring : oh.α₂ + 7 * Real.pi - (oh.α₂ + 5 * Real.pi) = 2 * Real.pi)
    (fun w hw => ⟨(Real.log_lt_log (by positivity) (by linarith only [hs])).trans_le hw.1,
      hw.2.1.trans_lt (Real.log_lt_log (by positivity) h6t_lt_R4),
      by linarith only [hw.2.2.1, hpi], by nlinarith only [hw.2.2.2, hN20, hpi3]⟩) P_bot₂
  have hcov_2t := pstar_wedge_strip_band_cover g_m hEmbV hSmV hIsoV hRegV yV oh.mg₂.orthogonal (pstar_open_rect _ _ _ _)
    (fun w hw => oh.mg₂.smooth w (hU₂_sub hw)) (fun w hw => hΨ₂V_gr w (hU₂_sub hw)) hslope2 hu2_le_cov
    hs h16s_le_t hC₁bar (by ring : oh.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - 5 * Real.pi - (oh.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - 7 * Real.pi) = 2 * Real.pi)
    (fun w hw => ⟨(Real.log_lt_log (by positivity) (by linarith only [hs])).trans_le hw.1,
      hw.2.1.trans_lt (Real.log_lt_log (by positivity) h6t_lt_R4),
      by nlinarith only [hw.2.2.1, hN20, hpi3], by linarith only [hw.2.2.2, hpi]⟩) P_top₂
  have hKcore_cov' : ∀ k : Fin (pstarShellCount s t + 1),
      ∃ (P_cov : Fin (pstarWedgeCoreCoverCount N ε C₁ C₁bar) → Set SurfaceEuclideanSpace)
        (c_cov : Fin (pstarWedgeCoreCoverCount N ε C₁ C₁bar) → SurfaceEuclideanSpace),
        (∀ j, IsPreconnected (P_cov j)) ∧ (∀ j, ∀ q ∈ P_cov j, ‖q - c_cov j‖ < pstarBandRho C₁bar s k.1) ∧
        (∀ m ∈ K_core_cov, (k.1 = 0 ∨ pstarBandR s k.1 / 2 ≤ dist (coordinateToEuclidean ((Y ∘ ιV) m)) (coordinateToEuclidean ((Y ∘ ιV) yV))) →
          dist (coordinateToEuclidean ((Y ∘ ιV) m)) (coordinateToEuclidean ((Y ∘ ιV) yV)) ≤ 4 * pstarBandR s k.1 →
          ∃ j, coordinateToEuclidean ((Y ∘ ιV) m) ∈ P_cov j) ∧
        (∀ j, P_cov j ⊆ coordinateToEuclidean '' ((Y ∘ ιV) '' K_core_cov)) := fun k => by
    obtain ⟨P, c, h1, h2, h3, h4⟩ := hKcore_cov k
    exact ⟨P, c, h1, h2, fun m hm _ _ => h3 m hm, h4⟩
  exact ⟨K_core_cov, hKcore_sup, hKcore_sub, pstar_wedge_combine_covers hKcore_cov'
    (pstar_wedge_combine_covers hcov_1b (pstar_wedge_combine_covers hcov_1t (pstar_wedge_combine_covers hcov_2b hcov_2t)))⟩

end PStarSurfaceWedgeHops
end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.pstar_edge_exit_two_hop
#print axioms TwoAxisHelicoid.pstar_edge_one_hop_int
#print axioms TwoAxisHelicoid.pstar_edge_one_hop_disj
#print axioms TwoAxisHelicoid.pstar_wedge_edge_cover_build
