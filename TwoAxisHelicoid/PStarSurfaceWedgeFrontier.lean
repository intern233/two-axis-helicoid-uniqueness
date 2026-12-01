import TwoAxisHelicoid.PStarSurfaceWedgeAnchors

/-!
# Surface Bridge Module 3B-4A½b: Frontier Classification for `S_int`

Imports `TwoAxisHelicoid.PStarSurfaceWedgeAnchors` and exports `pstar_wedge_edge_frontier_and_curv`,
combining the closure curvature bound on `closure S_int ∩ {|· - y| < 12 * t}` with the exact
classification of `frontier S_int ∩ {|· - y| < 5 * t}` into the inner core sphere
`d(yV, p) = r_in / 2` and the four outer flap seams (`im = α + 6π` / `α + 2πN - 6π`).
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
section PStarSurfaceWedgeFrontier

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

/-- Shared helper for eliminating a frontier point of `U_S` lying on `closure (Ψ_i '' inner_i)`:
via `pstar_wedge_inner_seam_case` it lands in either the bottom or top open flap `F_ib`/`F_it`. -/
private theorem pstar_wedge_US_seam_elim
    {M V₀ : Type} [TopologicalSpace M] [T2Space M] [TopologicalSpace V₀] [T2Space V₀]
    [ChartedSpace ℂ V₀] [IsManifold 𝓘(ℝ,ℂ) ∞ V₀]
    {Y : M → Fin 3 → ℝ} (g_m : SmoothRiemannianMetric 𝓘(ℝ,ℂ) V₀)
    (ιV : V₀ → M) (hιV_inj : Function.Injective ιV) (hιV_cont : Continuous ιV) (hιV_ind : IsInducing ιV)
    (y : M) (yV : V₀) {Sm E : Set M} (hSm_open : IsOpen Sm) (hdisj_ES : Disjoint E Sm)
    {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} (horth : ∀ a b, T a ⬝ᵥ T b = a ⬝ᵥ b)
    {ΨM : ℂ → M} {ΨV : ℂ → V₀} {u : ℂ → ℝ} {a_f R_f α' s R_loc t r_in C₂ : ℝ} {K : ℕ}
    (hs : 0 < s) (hC₂ : 8 ≤ C₂) (ht_pos : 0 < t) (hRloc_pos : 0 < R_loc)
    (h32s_le_6t : 32 * s ≤ 6 * t)
    (ha_f : 0 < a_f) (ha_f_lt : a_f < 5 * s)
    (h6t_lt_R6 : 6 * t < R_loc / (6 * C₂)) (hR6_lt_Rf : R_loc / (6 * C₂) < R_f)
    (hK_ge : (20 : ℝ) ≤ (K : ℝ)) (hK4 : 4 ≤ K)
    (hΨV_eq : ∀ w ∈ almostFlatLogRegion a_f R_f α' K, ιV (ΨV w) = ΨM w)
    (hΨV_cont : ContinuousOn ΨV (almostFlatLogRegion a_f R_f α' K))
    (hopen_M : ∀ W : Set ℂ, IsOpen W → W ⊆ almostFlatLogRegion a_f R_f α' K → IsOpen (ΨM '' W))
    (hgr : ∀ w ∈ almostFlatLogRegion a_f R_f α' K, T (Y (ΨM w) - Y y) = logarithmicGraph u w)
    (hu_45 : ∀ w ∈ almostFlatLogRegion a_f R_f α' K, Real.log (32 * s) ≤ w.re → |u w| ≤ (4 / 5 : ℝ) * Real.exp w.re)
    (hanc : ∀ w ∈ almostFlatLogRegion a_f R_f α' K, w.re ≤ Real.log (32 * s) →
      riemannianEDistOf g_m yV (ΨV w) < ENNReal.ofReal (r_in / 2))
    (hgraph_E : ∀ w ∈ almostFlatLogRegion a_f R_f (α' + 2 * Real.pi) (K - 2), ΨM w ∈ E)
    (hAnn : Set V₀) (hAnn_open : IsOpen hAnn)
    (hAnn_spec : ∀ v ∈ hAnn, ENNReal.ofReal (r_in / 2) < riemannianEDistOf g_m yV v ∧
      dist (coordinateToEuclidean (Y (ιV v))) (coordinateToEuclidean (Y y)) < 6 * t)
    (hdich_b : (∀ w ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) α' 1, ΨM w ∈ Sm) ∨
      Disjoint (ΨM '' almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) α' 1) Sm)
    (hdich_t : (∀ w ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) (α' + 2 * Real.pi * ((K - 1 : ℕ) : ℝ)) 1, ΨM w ∈ Sm) ∨
      Disjoint (ΨM '' almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) (α' + 2 * Real.pi * ((K - 1 : ℕ) : ℝ)) 1) Sm)
    {p : V₀} (hpAnn : p ∈ hAnn) (hp_clSm : ιV p ∈ closure Sm)
    (hp_cl_in : ιV p ∈ closure (ΨM '' almostFlatLogRegion a_f R_f (α' + 2 * Real.pi) (K - 2))) :
    ((∀ w ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) α' 1, ΨM w ∈ Sm) ∧
      p ∈ ΨV '' {w : ℂ | Real.log (32 * s) < w.re ∧ w.re < Real.log (6 * t) ∧ α' + Real.pi < w.im ∧ w.im < α' + 6 * Real.pi}) ∨
    ((∀ w ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) (α' + 2 * Real.pi * ((K - 1 : ℕ) : ℝ)) 1, ΨM w ∈ Sm) ∧
      p ∈ ΨV '' {w : ℂ | Real.log (32 * s) < w.re ∧ w.re < Real.log (6 * t) ∧
        α' + 2 * Real.pi * (K : ℝ) - 6 * Real.pi < w.im ∧ w.im < α' + 2 * Real.pi * (K : ℝ) - Real.pi}) := by
  have hpi := Real.pi_pos
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have h6t_lt_Rf : 6 * t < R_f := h6t_lt_R6.trans hR6_lt_Rf
  have hK1_eq : α' + 2 * Real.pi * ((K - 1 : ℕ) : ℝ) + 2 * Real.pi = α' + 2 * Real.pi * (K : ℝ) := by
    have : ((K - 1 : ℕ) : ℝ) + 1 = (K : ℝ) := by exact_mod_cast (by omega : K - 1 + 1 = K)
    nlinarith only [this, hpi]
  have hK2_eq : α' + 2 * Real.pi + 2 * Real.pi * ((K - 2 : ℕ) : ℝ) = α' + 2 * Real.pi * ((K - 1 : ℕ) : ℝ) := by
    have : ((K - 2 : ℕ) : ℝ) + 1 = ((K - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : K - 2 + 1 = K - 1)
    nlinarith only [this, hpi]
  have hcast1 : (((K - 2) + 1 : ℕ) : ℝ) = ((K - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : K - 2 + 1 = K - 1)
  have hcast2 : (((K - 2) + 2 : ℕ) : ℝ) = (K : ℝ) := by exact_mod_cast (by omega : K - 2 + 2 = K)
  let Ω' := almostFlatLogRegion a_f R_f α' K
  have hE_open : IsOpen (ΨM '' almostFlatLogRegion a_f R_f (α' + 2 * Real.pi) (K - 2)) :=
    hopen_M _ (pstar_open_rect _ _ _ _) fun w hw => ⟨hw.1, hw.2.1, by linarith only [hw.2.2.1, hpi], by linarith only [hw.2.2.2, hK1_eq, hK2_eq, hpi]⟩
  have hre_ann : ∀ v ∈ hAnn, ∀ w ∈ Ω', ιV v = ΨM w → Real.log (32 * s) < w.re ∧ w.re < Real.log (6 * t) := by
    intro v hv w hw hveq; obtain ⟨hv1, hv2⟩ := hAnn_spec v hv; constructor
    · by_contra hle; push Not at hle
      exact not_lt_of_ge ((hιV_inj (hveq.trans (hΨV_eq w hw).symm)) ▸ hanc w hw hle).le hv1
    · by_contra hge; push Not at hge
      have hexp : 6 * t ≤ Real.exp w.re := by rw [← Real.exp_log (by positivity : 0 < 6 * t)]; exact Real.exp_le_exp.mpr hge
      have hge_d := (pstar_wedge_log_graph_dist_bounds horth (hgr w hw) (hu_45 w hw ((Real.log_le_log (by positivity) h32s_le_6t).trans hge))).1
      rw [← hveq] at hge_d; linarith only [hv2, hge_d, hexp]
  have hcl_in : ιV p ∈ closure (ΨM '' {w : ℂ | w ∈ Ω' ∧ α' + 2 * Real.pi < w.im ∧ w.im < α' + 2 * Real.pi * (((K - 2) + 1 : ℕ) : ℝ)}) :=
    closure_mono (image_mono (show almostFlatLogRegion a_f R_f (α' + 2 * Real.pi) (K - 2) ⊆
      {w : ℂ | w ∈ Ω' ∧ α' + 2 * Real.pi < w.im ∧ w.im < α' + 2 * Real.pi * (((K - 2) + 1 : ℕ) : ℝ)} from
      fun w hw => ⟨⟨hw.1, hw.2.1, by linarith only [hw.2.2.1, hpi], by linarith only [hw.2.2.2, hK1_eq, hK2_eq, hpi]⟩,
        hw.2.2.1, by rw [hcast1]; linarith only [hw.2.2.2, hK2_eq]⟩)) hp_cl_in
  obtain ⟨w, hw1, hw2, hweq, ⟨hPb, hwim⟩ | ⟨hPt, hwim⟩⟩ := pstar_wedge_inner_seam_case
    (a := Real.log (32 * s)) (b := Real.log (6 * t)) (a_buf := Real.log (5 * s)) (b_buf := Real.log (R_loc / (6 * C₂)))
    (α' := α') (K_in := K - 2) (Ω' := Ω')
    hSm_open hE_open (hdisj_ES.mono_left (by rintro _ ⟨w, hw, rfl⟩; exact hgraph_E w hw))
    hιV_cont hιV_ind (by rw [Nat.cast_sub (by omega)]; push_cast; linarith only [hK_ge])
    (Real.log_lt_log (by positivity) (by linarith only [hs])) (Real.log_lt_log (by positivity) h6t_lt_R6)
    (fun w h1 h2 h3 h4 => ⟨(Real.log_lt_log ha_f (by linarith only [ha_f_lt, hs])).trans_le h1,
      h2.trans_lt (Real.log_lt_log (by positivity) h6t_lt_Rf), by linarith only [h3, hpi],
      by rw [hcast1] at h4; linarith only [h4, hK1_eq, hpi]⟩)
    (fun w h1 h2 h3 h4 => ⟨(Real.log_lt_log ha_f ha_f_lt).trans h1,
      h2.trans (Real.log_lt_log (by positivity) hR6_lt_Rf), h3, by rw [hcast2] at h4; exact h4⟩)
    (fun w hw => (hιV_cont.continuousOn.comp hΨV_cont (mapsTo_univ _ _)).congr (fun z hz => (hΨV_eq z hz).symm) w hw)
    hopen_M (fun w hw ha hb => ⟨w, ⟨hw.1, hw.2.1, ha, by rw [hcast1] at hb; linarith only [hb, hK2_eq]⟩, rfl⟩)
    hAnn hAnn_open (fun w hw => ⟨ΨV w, hΨV_eq w hw⟩) hre_ann
    (hdich_b.imp id (fun hdisj => hdisj.mono_left (image_mono (show
      {w : ℂ | Real.log (5 * s) < w.re ∧ w.re < Real.log (R_loc / (6 * C₂)) ∧ α' < w.im ∧ w.im < α' + 2 * Real.pi} ⊆
      almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) α' 1 from
      fun w hw => ⟨hw.1, hw.2.1, hw.2.2.1, by simp only [Nat.cast_one, mul_one]; exact hw.2.2.2⟩))))
    (hdich_t.imp id (fun hdisj => hdisj.mono_left (image_mono (show
      {w : ℂ | Real.log (5 * s) < w.re ∧ w.re < Real.log (R_loc / (6 * C₂)) ∧
        α' + 2 * Real.pi * (((K - 2) + 1 : ℕ) : ℝ) < w.im ∧ w.im < α' + 2 * Real.pi * (((K - 2) + 2 : ℕ) : ℝ)} ⊆
      almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) (α' + 2 * Real.pi * ((K - 1 : ℕ) : ℝ)) 1 from
      fun w hw => ⟨hw.1, hw.2.1, by rw [← hcast1]; exact hw.2.2.1,
        by simp only [Nat.cast_one, mul_one]; rw [hK1_eq, ← hcast2]; exact hw.2.2.2⟩))))
    hpAnn hp_clSm hcl_in
  · have hw_in : w ∈ Ω' := ⟨(Real.log_lt_log ha_f (by linarith only [ha_f_lt, hs])).trans hw1,
      hw2.trans (Real.log_lt_log (by positivity) h6t_lt_Rf), by linarith only [hwim, hpi], by nlinarith only [hwim, hK_ge, hpi]⟩
    exact Or.inl ⟨hPb, w, ⟨hw1, hw2, by linarith only [hwim, hpi], by linarith only [hwim, hpi]⟩, (hιV_inj (hweq.trans (hΨV_eq w hw_in).symm)).symm⟩
  · rw [hcast1] at hwim
    have hw_in : w ∈ Ω' := ⟨(Real.log_lt_log ha_f (by linarith only [ha_f_lt, hs])).trans hw1,
      hw2.trans (Real.log_lt_log (by positivity) h6t_lt_Rf), by nlinarith only [hwim, hK1_eq, hK_ge, hpi], by linarith only [hwim, hK1_eq, hpi]⟩
    exact Or.inr ⟨hPt, w, ⟨hw1, hw2, by linarith only [hwim, hK1_eq, hpi], by linarith only [hwim, hK1_eq, hpi]⟩, (hιV_inj (hweq.trans (hΨV_eq w hw_in).symm)).symm⟩

theorem pstar_wedge_edge_frontier_and_curv
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀)
    {y : M} {s R_loc t : ℝ} {N : ℕ} {ε C₁ C₂ C₃ C₁bar : ℝ}
    (hN : 2 * utsGrowthSheets + 24 ≤ (N : ℝ))
    (hs : 0 < s) (hε0 : 0 < ε) (hε1000 : ε ≤ 1 / 1000)
    (hNε : 2 * Real.pi * (N : ℝ) * ε ≤ 1 / 100)
    (_hC₁ : 1 ≤ C₁) (hC₂ : 8 ≤ C₂) (hC₁bar : 1 ≤ C₁bar)
    (hC₁bar_core : (pstarWedgeRin N ε C₁ + 1) * C₁ ≤ C₁bar)
    (hRloc_ball : dist (coordinateToEuclidean (Y y)) 0 + R_loc < 2 * r)
    (ht_lo : pstarWedgeTMin N ε C₁ * s ≤ t)
    (hRloc_hi : pstarWedgeRlocFac N ε * C₂ * t < R_loc)
    (g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃)
    (oh : ThinSlabOtherHalfData d g)
    {V₀ : Type} [TopologicalSpace V₀] [T2Space V₀] [ChartedSpace ℂ V₀]
    [IsManifold 𝓘(ℝ,ℂ) ∞ V₀] [PreconnectedSpace V₀] [T2Space (TangentBundle 𝓘(ℝ,ℂ) V₀)]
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
    (hEdistV : ∀ (p : V₀) {ρ : ℝ}, 0 < ρ →
      dist (coordinateToEuclidean (Y (ιV p))) 0 + ρ < 2 * r →
      ∀ q : V₀, riemannianEDistOf g_m p q < ENNReal.ofReal ρ ↔
        thinSlabIntrinsicEDist d (ιV p) (ιV q) < ENNReal.ofReal ρ)
    (hcore4 : ∀ q : V₀, ιV q ∈ thinSlabExtrinsicBallComponent Y V y (4 * s) →
      riemannianEDistOf g_m yV q ≤ ENNReal.ofReal (pstarSurfaceCoreRadius C₁ * s))
    (hcurv_core : ∀ q : V₀, riemannianEDistOf g_m yV q ≤ ENNReal.ofReal (pstarWedgeRin N ε C₁ * s) →
      surfaceCurvatureScale Y (ιV q) ≤ 2 * C₁ / s)
    (hcurv_global : ∀ q : V₀, ιV q ∈ oh.SigmaMinus ∪ oh.Ehat →
      dist (coordinateToEuclidean (Y (ιV q))) (coordinateToEuclidean (Y y)) < 12 * t →
      (dist (coordinateToEuclidean (Y (ιV q))) (coordinateToEuclidean (Y y)) + s) *
        surfaceCurvatureScale Y (ιV q) ≤ 2 * C₁bar)
    (hdich_bot₁ : (∀ w ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) g.α 1, g.Ψ w ∈ oh.SigmaMinus) ∨
      Disjoint (g.Ψ '' almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) g.α 1) oh.SigmaMinus)
    (hdich_top₁ : (∀ w ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) (g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ)) 1, g.Ψ w ∈ oh.SigmaMinus) ∨
      Disjoint (g.Ψ '' almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) (g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ)) 1) oh.SigmaMinus)
    (hdich_bot₂ : (∀ w ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) oh.α₂ 1, oh.Ψ₂ w ∈ oh.SigmaMinus) ∨
      Disjoint (oh.Ψ₂ '' almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) oh.α₂ 1) oh.SigmaMinus)
    (hdich_top₂ : (∀ w ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) (oh.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ)) 1, oh.Ψ₂ w ∈ oh.SigmaMinus) ∨
      Disjoint (oh.Ψ₂ '' almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) (oh.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ)) 1) oh.SigmaMinus)
    (Ψ₁V Ψ₂V : ℂ → V₀)
    (hΨ₁V_eq : ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N, ιV (Ψ₁V w) = g.Ψ w)
    (hΨ₂V_eq : ∀ w ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) oh.α₂ (N - 2), ιV (Ψ₂V w) = oh.Ψ₂ w)
    (hΨ₁V_cont : ContinuousOn Ψ₁V (almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N))
    (hΨ₂V_cont : ContinuousOn Ψ₂V (almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) oh.α₂ (N - 2)))
    (hopen_M1 : ∀ W : Set ℂ, IsOpen W → W ⊆ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N → IsOpen (g.Ψ '' W))
    (hopen_M2 : ∀ W : Set ℂ, IsOpen W → W ⊆ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) oh.α₂ (N - 2) → IsOpen (oh.Ψ₂ '' W)) :
    let r_in := pstarWedgeRin N ε C₁ * s
    let P_bot₁ : Prop := ∀ w ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) g.α 1, g.Ψ w ∈ oh.SigmaMinus
    let P_top₁ : Prop := ∀ w ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) (g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ)) 1, g.Ψ w ∈ oh.SigmaMinus
    let P_bot₂ : Prop := ∀ w ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) oh.α₂ 1, oh.Ψ₂ w ∈ oh.SigmaMinus
    let P_top₂ : Prop := ∀ w ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) (oh.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ)) 1, oh.Ψ₂ w ∈ oh.SigmaMinus
    let B_core : Set V₀ := {q : V₀ | riemannianEDistOf g_m yV q < ENNReal.ofReal (r_in / 2)}
    let U_S : Set V₀ := {q : V₀ | ιV q ∈ oh.SigmaMinus ∧
      dist (coordinateToEuclidean (Y (ιV q))) (coordinateToEuclidean (Y y)) < 6 * t}
    let F1b : Set V₀ := if P_bot₁ then Ψ₁V '' {w : ℂ | Real.log (32 * s) < w.re ∧ w.re < Real.log (6 * t) ∧
      g.α + Real.pi < w.im ∧ w.im < g.α + 6 * Real.pi} else ∅
    let F1t : Set V₀ := if P_top₁ then Ψ₁V '' {w : ℂ | Real.log (32 * s) < w.re ∧ w.re < Real.log (6 * t) ∧
      g.α + 2 * Real.pi * (N : ℝ) - 6 * Real.pi < w.im ∧ w.im < g.α + 2 * Real.pi * (N : ℝ) - Real.pi} else ∅
    let F2b : Set V₀ := if P_bot₂ then Ψ₂V '' {w : ℂ | Real.log (32 * s) < w.re ∧ w.re < Real.log (6 * t) ∧
      oh.α₂ + Real.pi < w.im ∧ w.im < oh.α₂ + 6 * Real.pi} else ∅
    let F2t : Set V₀ := if P_top₂ then Ψ₂V '' {w : ℂ | Real.log (32 * s) < w.re ∧ w.re < Real.log (6 * t) ∧
      oh.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - 6 * Real.pi < w.im ∧
      w.im < oh.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi} else ∅
    let S_int : Set V₀ := B_core ∪ U_S ∪ F1b ∪ F1t ∪ F2b ∪ F2t
    IsOpen S_int →
    (∀ x ∈ closure S_int, dist (coordinateToEuclidean (Y (ιV x))) (coordinateToEuclidean (Y y)) < 12 * t →
      (dist (coordinateToEuclidean (Y (ιV x))) (coordinateToEuclidean (Y y)) + s) *
        surfaceCurvatureScale Y (ιV x) ≤ 2 * C₁bar) ∧
    (∀ p ∈ frontier S_int, dist (coordinateToEuclidean (Y (ιV p))) (coordinateToEuclidean (Y y)) < 5 * t →
      riemannianEDistOf g_m yV p = ENNReal.ofReal (r_in / 2) ∨
      (P_bot₁ ∧ ∃ w : ℂ, Real.log (32 * s) ≤ w.re ∧ w.re ≤ Real.log (6 * t) ∧ w.im = g.α + 6 * Real.pi ∧ p = Ψ₁V w) ∨
      (P_top₁ ∧ ∃ w : ℂ, Real.log (32 * s) ≤ w.re ∧ w.re ≤ Real.log (6 * t) ∧ w.im = g.α + 2 * Real.pi * (N : ℝ) - 6 * Real.pi ∧ p = Ψ₁V w) ∨
      (P_bot₂ ∧ ∃ w : ℂ, Real.log (32 * s) ≤ w.re ∧ w.re ≤ Real.log (6 * t) ∧ w.im = oh.α₂ + 6 * Real.pi ∧ p = Ψ₂V w) ∨
      (P_top₂ ∧ ∃ w : ℂ, Real.log (32 * s) ≤ w.re ∧ w.re ≤ Real.log (6 * t) ∧ w.im = oh.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - 6 * Real.pi ∧ p = Ψ₂V w)) := by
  intro r_in P_bot₁ P_top₁ P_bot₂ P_top₂ B_core U_S F1b F1t F2b F2t S_int hSint_open
  obtain ⟨hanc1, hanc2, hcl_core4_le, hcurv_cl⟩ := pstar_wedge_edge_anchors_and_curv d hN hs hε0 hε1000 hNε
    hC₂ hC₁bar hC₁bar_core hRloc_ball ht_lo hRloc_hi g oh g_m ιV yV hιV_y hιV_surjV hEmbV hSmV hIsoV hRegV
    hEdistV hcore4 hcurv_core hcurv_global Ψ₁V Ψ₂V hΨ₁V_eq hΨ₂V_eq hΨ₁V_cont hΨ₂V_cont
  refine ⟨hcurv_cl, ?_⟩
  have hpi := Real.pi_pos
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have hlam32 : 32 ≤ pstarWedgeLam N ε := pstarWedgeLam_ge_32 N ε
  have hR₀Fac_gt : 1 < pstarWedgeR0Fac := pstarWedgeR0Fac_gt_one
  have hRin_ge := pstarWedgeRin_ge_core N ε C₁
  have hRca_ge8 := pstarSurfaceCoreRadius_ge_8 C₁
  have hChs_ge := cm4HalfStableFactor_gt_288048
  have hRin_pos : 0 < r_in := by dsimp only [r_in]; nlinarith only [hRin_ge, hRca_ge8, hChs_ge, hs]
  have h8rin_le_t : 8 * r_in ≤ t := by simpa only [pstarWedgeTMin, r_in, mul_assoc] using ht_lo
  have ht_pos : 0 < t := by linarith only [h8rin_le_t, hRin_pos]
  have h32s_le_6t : 32 * s ≤ 6 * t := by dsimp only [r_in] at h8rin_le_t; nlinarith only [h8rin_le_t, hRin_ge, hRca_ge8, hChs_ge, hs]
  have h512_Rloc : 512 * C₂ * t < R_loc := by
    have hgt : 512 < pstarWedgeRlocFac N ε := by
      unfold pstarWedgeRlocFac; have h1 : 1 < Real.exp (utsGrowthSheets + 2) := hR₀Fac_gt
      have h2 : 32 ≤ pstarWedgeLam N ε := hlam32; nlinarith only [h1, h2]
    linarith only [mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hgt hC₂_pos) ht_pos, hRloc_hi]
  have hRloc_pos : 0 < R_loc := by nlinarith only [h512_Rloc, hC₂_pos, ht_pos]
  have hN4 : 4 ≤ N := by
    have h1 : (4 : ℝ) ≤ (N : ℝ) := by linarith only [hN, utsGrowthSheets_gt_ten]
    exact_mod_cast h1
  have hN20 : (20 : ℝ) ≤ ((N - 2 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega)]; push_cast; linarith only [hN, utsGrowthSheets_gt_ten]
  have hN2_ge4 : 4 ≤ N - 2 := by
    have h1 : (4 : ℝ) ≤ ((N - 2 : ℕ) : ℝ) := by linarith only [hN20]
    exact_mod_cast h1
  have hN1_eq : g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ) + 2 * Real.pi = g.α + 2 * Real.pi * (N : ℝ) := by
    have : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast (by omega : N - 1 + 1 = N)
    nlinarith only [this, hpi]
  have hN3_eq : oh.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ) + 2 * Real.pi = oh.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) := by
    have : ((N - 3 : ℕ) : ℝ) + 1 = ((N - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : N - 3 + 1 = N - 2)
    nlinarith only [this, hpi]
  have hιV_inj : Function.Injective ιV := fun a b hab => hEmbV.injective (by simp [Function.comp_apply, hab])
  have hιV_cont : Continuous ιV := d.closedEmbedding.isEmbedding.isInducing.continuous_iff.mpr hEmbV.continuous
  have hιV_ind : IsInducing ιV := (d.closedEmbedding.isEmbedding.isInducing.of_comp_iff).mp hEmbV.isInducing
  have h6t_lt_R6 : 6 * t < R_loc / (6 * C₂) := by rw [lt_div_iff₀ (by positivity : 0 < 6 * C₂)]; nlinarith only [h512_Rloc, hC₂_pos, ht_pos]
  have h6t_lt_R5 : 6 * t < R_loc / (5 * C₂) := h6t_lt_R6.trans (div_lt_div_of_pos_left hRloc_pos (by positivity) (by linarith only [hC₂]))
  have hR6_lt_R4 : R_loc / (6 * C₂) < R_loc / (4 * C₂) := div_lt_div_of_pos_left hRloc_pos (by positivity) (by linarith only [hC₂])
  have hR6_lt_R2 : R_loc / (6 * C₂) < R_loc / (2 * C₂) := div_lt_div_of_pos_left hRloc_pos (by positivity) (by linarith only [hC₂])
  have h6t_lt_R4 : 6 * t < R_loc / (4 * C₂) := h6t_lt_R6.trans hR6_lt_R4
  have h6t_lt_R2 : 6 * t < R_loc / (2 * C₂) := h6t_lt_R6.trans hR6_lt_R2
  obtain ⟨hu1_bd, hu2_bd⟩ := pstar_wedge_graphs_height_le d g oh hs hε0 hNε
    (by rw [lt_div_iff₀ (by positivity : 0 < 2 * C₂)]; nlinarith only [h32s_le_6t, h512_Rloc, hC₂_pos, hs])
  have hu1_45 : ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N, Real.log (32 * s) ≤ w.re → |g.u w| ≤ (4 / 5 : ℝ) * Real.exp w.re := fun w hw hre => by
    have hexp : 32 * s ≤ Real.exp w.re := by rw [← Real.exp_log (by positivity : 0 < 32 * s)]; exact Real.exp_le_exp.mpr hre
    have h1 := hu1_bd w hw; nlinarith only [h1, hexp, hε1000, Real.exp_pos w.re]
  have hu2_45 : ∀ w ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) oh.α₂ (N - 2), Real.log (32 * s) ≤ w.re → |oh.u₂ w| ≤ (4 / 5 : ℝ) * Real.exp w.re := fun w hw hre => by
    have hexp : 32 * s ≤ Real.exp w.re := by rw [← Real.exp_log (by positivity : 0 < 32 * s)]; exact Real.exp_le_exp.mpr hre
    have h1 := hu2_bd w hw; nlinarith only [h1, hexp, hε1000, Real.exp_pos w.re]
  have hcore_lt_rin2 : pstarSurfaceCoreRadius C₁ * s < r_in / 2 := by
    dsimp only [r_in, pstarWedgeRin]
    have h1 := pstarSurfaceCoreRadius_pos C₁
    have h2 : 0 ≤ 16 * Real.pi * (N : ℝ) := by positivity
    have h3 : 0 ≤ 16 * pstarWedgeLam N ε * pstarWedgeR0Fac := by positivity
    nlinarith only [h1, h2, h3, hChs_ge, hs]
  have hrect1b : {w : ℂ | Real.log (32 * s) ≤ w.re ∧ w.re ≤ Real.log (6 * t) ∧ g.α + Real.pi ≤ w.im ∧ w.im ≤ g.α + 6 * Real.pi} ⊆
      almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N :=
    fun w hw => ⟨(Real.log_lt_log (by positivity) (by linarith only [hs])).trans_le hw.1,
      hw.2.1.trans_lt (Real.log_lt_log (by positivity) h6t_lt_R2), by linarith only [hw.2.2.1, hpi], by nlinarith only [hw.2.2.2, hN, utsGrowthSheets_gt_ten, hpi3]⟩
  have hrect1t : {w : ℂ | Real.log (32 * s) ≤ w.re ∧ w.re ≤ Real.log (6 * t) ∧
      g.α + 2 * Real.pi * (N : ℝ) - 6 * Real.pi ≤ w.im ∧ w.im ≤ g.α + 2 * Real.pi * (N : ℝ) - Real.pi} ⊆
      almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N :=
    fun w hw => ⟨(Real.log_lt_log (by positivity) (by linarith only [hs])).trans_le hw.1,
      hw.2.1.trans_lt (Real.log_lt_log (by positivity) h6t_lt_R2), by nlinarith only [hw.2.2.1, hN, utsGrowthSheets_gt_ten, hpi3], by linarith only [hw.2.2.2, hpi]⟩
  have hrect2b : {w : ℂ | Real.log (32 * s) ≤ w.re ∧ w.re ≤ Real.log (6 * t) ∧ oh.α₂ + Real.pi ≤ w.im ∧ w.im ≤ oh.α₂ + 6 * Real.pi} ⊆
      almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) oh.α₂ (N - 2) :=
    fun w hw => ⟨(Real.log_lt_log (by positivity) (by linarith only [hs])).trans_le hw.1,
      hw.2.1.trans_lt (Real.log_lt_log (by positivity) h6t_lt_R4), by linarith only [hw.2.2.1, hpi], by nlinarith only [hw.2.2.2, hN20, hpi3]⟩
  have hrect2t : {w : ℂ | Real.log (32 * s) ≤ w.re ∧ w.re ≤ Real.log (6 * t) ∧
      oh.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - 6 * Real.pi ≤ w.im ∧
      w.im ≤ oh.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi} ⊆
      almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) oh.α₂ (N - 2) :=
    fun w hw => ⟨(Real.log_lt_log (by positivity) (by linarith only [hs])).trans_le hw.1,
      hw.2.1.trans_lt (Real.log_lt_log (by positivity) h6t_lt_R4), by nlinarith only [hw.2.2.1, hN20, hpi3], by linarith only [hw.2.2.2, hpi]⟩
  intro p hp_fr hp_rad
  have hp_notS : p ∉ S_int := by rw [← hSint_open.interior_eq]; exact hp_fr.2
  have hp_ge : ENNReal.ofReal (r_in / 2) ≤ riemannianEDistOf g_m yV p := by
    by_contra hlt; push Not at hlt; exact hp_notS (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hlt)))))
  rcases eq_or_lt_of_le hp_ge with heq | hgt
  · exact Or.inl heq.symm
  · have hcl : p ∈ closure S_int := hp_fr.1
    simp only [S_int, closure_union, mem_union] at hcl
    rcases hcl with (((((hB | hU) | h1b) | h1t) | h2b) | h2t)
    · have hle : riemannianEDistOf g_m yV p ≤ ENNReal.ofReal (r_in / 2) :=
        closure_minimal (fun _ (h : riemannianEDistOf g_m yV _ < ENNReal.ofReal (r_in / 2)) => h.le)
          (intrinsic_surface_closed_ball_isClosed g_m yV (by positivity)) hB
      exact absurd hgt (not_lt_of_ge hle)
    · exfalso
      have hpS : ιV p ∉ oh.SigmaMinus := fun hS =>
        hp_notS (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hS, by linarith only [hp_rad, ht_pos]⟩)))))
      have hp_clSm : ιV p ∈ closure oh.SigmaMinus :=
        closure_mono (show ιV '' U_S ⊆ oh.SigmaMinus from fun _ ⟨_, h, heq⟩ => heq ▸ h.1)
          (image_closure_subset_closure_image hιV_cont ⟨p, hU, rfl⟩)
      have hp_frSm : ιV p ∈ frontier oh.SigmaMinus := ⟨hp_clSm, by rw [oh.open_SigmaMinus.interior_eq]; exact hpS⟩
      let hAnn : Set V₀ := {q : V₀ | ENNReal.ofReal (r_in / 2) < riemannianEDistOf g_m yV q ∧
        dist (coordinateToEuclidean (Y (ιV q))) (coordinateToEuclidean (Y y)) < 6 * t}
      have hAnn_open : IsOpen hAnn := by
        have heq : hAnn = {q : V₀ | riemannianEDistOf g_m yV q ≤ ENNReal.ofReal (r_in / 2)}ᶜ ∩
            {q : V₀ | dist (coordinateToEuclidean (Y (ιV q))) (coordinateToEuclidean (Y y)) < 6 * t} := by
          ext q; simp [hAnn, not_le]
        rw [heq]
        exact (intrinsic_surface_closed_ball_isClosed g_m yV (by positivity)).isOpen_compl.inter
          (isOpen_lt ((coordinateToEuclidean.continuous.comp hEmbV.continuous).dist continuous_const) continuous_const)
      rcases oh.frontier_sub_core (ιV p) hp_frSm ((by linarith only [hp_rad, ht_pos] : _ < 6 * t).trans h6t_lt_R5) with hcl12 | hcl4
      · rw [closure_union] at hcl12; rcases hcl12 with hcl1 | hcl2
        · rcases pstar_wedge_US_seam_elim g_m ιV hιV_inj hιV_cont hιV_ind y yV oh.open_SigmaMinus oh.disjoint_E_SigmaMinus
            g.mg.orthogonal hs hC₂ ht_pos hRloc_pos h32s_le_6t (by positivity) (by linarith only [hs])
            h6t_lt_R6 hR6_lt_R2 (by linarith only [hN, utsGrowthSheets_gt_ten]) hN4 hΨ₁V_eq hΨ₁V_cont hopen_M1
            g.mg.graph hu1_45 hanc1 oh.graph_sub_E hAnn hAnn_open (fun _ hv => hv) hdich_bot₁ hdich_top₁
            ⟨hgt, by linarith only [hp_rad, ht_pos]⟩ hp_clSm hcl1 with ⟨hPb, hpF⟩ | ⟨hPt, hpF⟩
          · exact hp_notS (Or.inl (Or.inl (Or.inl (Or.inr (by dsimp only [F1b]; simp only [show P_bot₁ from hPb, ↓reduceIte]; exact hpF)))))
          · exact hp_notS (Or.inl (Or.inl (Or.inr (by dsimp only [F1t]; simp only [show P_top₁ from hPt, ↓reduceIte]; exact hpF))))
        · have hN3_sub : N - 2 - 1 = N - 3 := by omega
          have hN4_sub : N - 2 - 2 = N - 4 := by omega
          rcases pstar_wedge_US_seam_elim g_m ιV hιV_inj hιV_cont hιV_ind y yV oh.open_SigmaMinus oh.disjoint_E_SigmaMinus
            oh.mg₂.orthogonal hs hC₂ ht_pos hRloc_pos h32s_le_6t (by positivity) (by linarith only [hs])
            h6t_lt_R6 hR6_lt_R4 hN20 hN2_ge4 hΨ₂V_eq hΨ₂V_cont hopen_M2
            oh.mg₂.graph hu2_45 hanc2 (by rw [hN4_sub]; exact oh.graph₂_sub_E) hAnn hAnn_open (fun _ hv => hv)
            hdich_bot₂ (by rwa [hN3_sub]) ⟨hgt, by linarith only [hp_rad, ht_pos]⟩ hp_clSm (by rw [hN4_sub]; exact hcl2) with ⟨hPb, hpF⟩ | ⟨hPt, hpF⟩
          · exact hp_notS (Or.inl (Or.inr (by dsimp only [F2b]; simp only [show P_bot₂ from hPb, ↓reduceIte]; exact hpF)))
          · rw [hN3_sub] at hPt
            exact hp_notS (Or.inr (by dsimp only [F2t]; simp only [show P_top₂ from hPt, ↓reduceIte]; exact hpF))
      · exact not_lt_of_ge (hcl_core4_le p hcl4) (((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hcore_lt_rin2).trans hgt)
    · obtain ⟨hPb, w, h1, h2, h3 | h4, rfl⟩ := pstar_wedge_flap_frontier_elim g_m ιV y yV g.mg.orthogonal
        hs ht_pos hΨ₁V_eq hΨ₁V_cont g.mg.graph hu1_45 hanc1 hrect1b (fun _ h => Or.inl (Or.inl (Or.inl (Or.inr h)))) hp_notS hp_ge hp_rad h1b
      · exfalso; apply hp_notS
        have hw_in := hrect1b ⟨h1.le, h2.le, by linarith only [h3, hpi], by linarith only [h3, hpi]⟩
        have hw_buf : w ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) g.α 1 :=
          ⟨(Real.log_lt_log (by positivity) (by linarith only [hs])).trans h1, h2.trans (Real.log_lt_log (by positivity) h6t_lt_R6),
           by linarith only [h3, hpi], by simp only [Nat.cast_one, mul_one]; linarith only [h3, hpi]⟩
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨by rw [hΨ₁V_eq w hw_in]; exact hPb w hw_buf, by linarith only [hp_rad, ht_pos]⟩))))
      · exact Or.inr (Or.inl ⟨hPb, w, h1.le, h2.le, h4, rfl⟩)
    · obtain ⟨hPt, w, h1, h2, h3 | h4, rfl⟩ := pstar_wedge_flap_frontier_elim g_m ιV y yV g.mg.orthogonal
        hs ht_pos hΨ₁V_eq hΨ₁V_cont g.mg.graph hu1_45 hanc1 hrect1t (fun _ h => Or.inl (Or.inl (Or.inr h))) hp_notS hp_ge hp_rad h1t
      · exact Or.inr (Or.inr (Or.inl ⟨hPt, w, h1.le, h2.le, h3, rfl⟩))
      · exfalso; apply hp_notS
        have hw_in := hrect1t ⟨h1.le, h2.le, by linarith only [h4, hpi], by linarith only [h4, hpi]⟩
        have hw_buf : w ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) (g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ)) 1 :=
          ⟨(Real.log_lt_log (by positivity) (by linarith only [hs])).trans h1, h2.trans (Real.log_lt_log (by positivity) h6t_lt_R6),
           by linarith only [h4, hN1_eq, hpi], by simp only [Nat.cast_one, mul_one]; linarith only [h4, hN1_eq, hpi]⟩
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨by rw [hΨ₁V_eq w hw_in]; exact hPt w hw_buf, by linarith only [hp_rad, ht_pos]⟩))))
    · obtain ⟨hPb, w, h1, h2, h3 | h4, rfl⟩ := pstar_wedge_flap_frontier_elim g_m ιV y yV oh.mg₂.orthogonal
        hs ht_pos hΨ₂V_eq hΨ₂V_cont oh.mg₂.graph hu2_45 hanc2 hrect2b (fun _ h => Or.inl (Or.inr h)) hp_notS hp_ge hp_rad h2b
      · exfalso; apply hp_notS
        have hw_in := hrect2b ⟨h1.le, h2.le, by linarith only [h3, hpi], by linarith only [h3, hpi]⟩
        have hw_buf : w ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) oh.α₂ 1 :=
          ⟨(Real.log_lt_log (by positivity) (by linarith only [hs])).trans h1, h2.trans (Real.log_lt_log (by positivity) h6t_lt_R6),
           by linarith only [h3, hpi], by simp only [Nat.cast_one, mul_one]; linarith only [h3, hpi]⟩
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨by rw [hΨ₂V_eq w hw_in]; exact hPb w hw_buf, by linarith only [hp_rad, ht_pos]⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hPb, w, h1.le, h2.le, h4, rfl⟩)))
    · obtain ⟨hPt, w, h1, h2, h3 | h4, rfl⟩ := pstar_wedge_flap_frontier_elim g_m ιV y yV oh.mg₂.orthogonal
        hs ht_pos hΨ₂V_eq hΨ₂V_cont oh.mg₂.graph hu2_45 hanc2 hrect2t (fun _ h => Or.inr h) hp_notS hp_ge hp_rad h2t
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hPt, w, h1.le, h2.le, h3, rfl⟩)))
      · exfalso; apply hp_notS
        have hw_in := hrect2t ⟨h1.le, h2.le, by linarith only [h4, hpi], by linarith only [h4, hpi]⟩
        have hw_buf : w ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) (oh.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ)) 1 :=
          ⟨(Real.log_lt_log (by positivity) (by linarith only [hs])).trans h1, h2.trans (Real.log_lt_log (by positivity) h6t_lt_R6),
           by linarith only [h4, hN3_eq, hpi], by simp only [Nat.cast_one, mul_one]; linarith only [h4, hN3_eq, hpi]⟩
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨by rw [hΨ₂V_eq w hw_in]; exact hPt w hw_buf, by linarith only [hp_rad, ht_pos]⟩))))

end PStarSurfaceWedgeFrontier
end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.pstar_wedge_edge_frontier_and_curv
