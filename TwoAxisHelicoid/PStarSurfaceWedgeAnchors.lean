import TwoAxisHelicoid.PStarSurfaceWedgeEdgeHelpers

/-!
# Surface Bridge Module 3B-4A½a: Anchor Bounds, Flap Elimination & Closure Curvature

Exports:
1. `pstar_wedge_flap_frontier_elim`: eliminates the 3 non-seam boundary edges on any open flap.
2. `pstar_wedge_graph_curv_2C1`: `(|Ψ w - y| + s) * κ(Ψ w) ≤ 2 * C₁bar` on `w.re ≥ log(32 s)`.
3. `pstar_wedge_edge_anchors_and_curv`: proves the anchor bounds `hanc1`/`hanc2` (`d(yV, Ψ_i w) < r_in / 2`
   for `w.re ≤ log(32 s)`), core closure bound `hcl_core4_le`, and closure curvature bound
   `(|x - y| + s) * κ(x) ≤ 2 * C₁bar` on `closure S_int ∩ {|· - y| < 12 * t}`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
section PStarSurfaceWedgeAnchors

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

/-- Shared helper for eliminating the 3 non-seam edges (`re = log(32 s)`, `re = log(6 t)`,
and the inner buffer-turn edge) on any one of the four open flaps `F1b, F1t, F2b, F2t`. -/
theorem pstar_wedge_flap_frontier_elim
    {M V₀ : Type*} [TopologicalSpace V₀] [T2Space V₀] [ChartedSpace ℂ V₀] [IsManifold 𝓘(ℝ,ℂ) ∞ V₀]
    {Y : M → Fin 3 → ℝ} (g_m : SmoothRiemannianMetric 𝓘(ℝ,ℂ) V₀)
    (ιV : V₀ → M) (y : M) (yV : V₀)
    {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} (horth : ∀ a b, T a ⬝ᵥ T b = a ⬝ᵥ b)
    {ΨM : ℂ → M} {ΨV : ℂ → V₀} {u : ℂ → ℝ} {Ω : Set ℂ}
    {s t r_in a_im b_im : ℝ} {P : Prop} {S_int : Set V₀} {p : V₀}
    (_hs : 0 < s) (ht : 0 < t)
    (hΨV_eq : ∀ w ∈ Ω, ιV (ΨV w) = ΨM w) (hΨV_cont : ContinuousOn ΨV Ω)
    (hgr : ∀ w ∈ Ω, T (Y (ΨM w) - Y y) = logarithmicGraph u w)
    (hu_bd : ∀ w ∈ Ω, Real.log (32 * s) ≤ w.re → |u w| ≤ (4 / 5 : ℝ) * Real.exp w.re)
    (hanc : ∀ w ∈ Ω, w.re ≤ Real.log (32 * s) → riemannianEDistOf g_m yV (ΨV w) < ENNReal.ofReal (r_in / 2))
    (hrect : {w : ℂ | Real.log (32 * s) ≤ w.re ∧ w.re ≤ Real.log (6 * t) ∧ a_im ≤ w.im ∧ w.im ≤ b_im} ⊆ Ω)
    (hF_sub : (if P then ΨV '' {w : ℂ | Real.log (32 * s) < w.re ∧ w.re < Real.log (6 * t) ∧ a_im < w.im ∧ w.im < b_im} else ∅) ⊆ S_int)
    (hp_notS : p ∉ S_int) (hp_ge : ENNReal.ofReal (r_in / 2) ≤ riemannianEDistOf g_m yV p)
    (hp_rad : dist (coordinateToEuclidean (Y (ιV p))) (coordinateToEuclidean (Y y)) < 5 * t)
    (hp_cl : p ∈ closure (if P then ΨV '' {w : ℂ | Real.log (32 * s) < w.re ∧ w.re < Real.log (6 * t) ∧ a_im < w.im ∧ w.im < b_im} else ∅)) :
    P ∧ ∃ w : ℂ, Real.log (32 * s) < w.re ∧ w.re < Real.log (6 * t) ∧ (w.im = a_im ∨ w.im = b_im) ∧ p = ΨV w := by
  obtain ⟨hP, w, h1, h2, h3, h4, rfl⟩ := pstar_wedge_flap_closure hΨV_cont hrect hp_cl
  have hw_in : w ∈ Ω := hrect ⟨h1, h2, h3, h4⟩
  have h1_lt : Real.log (32 * s) < w.re := by
    rcases eq_or_lt_of_le h1 with heq | hlt
    · exact absurd (hanc w hw_in heq.symm.le) (not_lt_of_ge hp_ge)
    · exact hlt
  have h2_lt : w.re < Real.log (6 * t) := by
    rcases eq_or_lt_of_le h2 with heq | hlt
    · exfalso
      have hexp : 6 * t = Real.exp w.re := by rw [heq, Real.exp_log (by positivity)]
      have hge_d := (pstar_wedge_log_graph_dist_bounds horth (hgr w hw_in) (hu_bd w hw_in h1)).1
      rw [hΨV_eq w hw_in] at hp_rad; linarith only [hp_rad, hge_d, hexp, ht]
    · exact hlt
  rcases eq_or_lt_of_le h3 with h3eq | h3lt
  · exact ⟨hP, w, h1_lt, h2_lt, Or.inl h3eq.symm, rfl⟩
  · rcases eq_or_lt_of_le h4 with h4eq | h4lt
    · exact ⟨hP, w, h1_lt, h2_lt, Or.inr h4eq, rfl⟩
    · exfalso; exact hp_notS (hF_sub (by simp only [hP, ↓reduceIte]; exact ⟨w, ⟨h1_lt, h2_lt, h3lt, h4lt⟩, rfl⟩))

theorem pstar_wedge_graph_curv_2C1
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ} {y : M}
    {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} (horth : ∀ a b, T a ⬝ᵥ T b = a ⬝ᵥ b)
    {ΨM : ℂ → M} {u : ℂ → ℝ} {Ω : Set ℂ} {s ε_g C₁bar : ℝ}
    (hs : 0 < s) (hε_le : ε_g ≤ 1 / 1000) (hC₁bar : 1 ≤ C₁bar)
    {w : ℂ} (_hw : w ∈ Ω) (hre : Real.log (32 * s) ≤ w.re)
    (hgr : T (Y (ΨM w) - Y y) = logarithmicGraph u w)
    (hu : |u w| ≤ (4 / 5 : ℝ) * Real.exp w.re)
    (hcurv : Real.sqrt 2 * surfaceCurvatureScale Y (ΨM w) * Real.exp w.re ≤ ε_g) :
    (dist (coordinateToEuclidean (Y (ΨM w))) (coordinateToEuclidean (Y y)) + s) *
      surfaceCurvatureScale Y (ΨM w) ≤ 2 * C₁bar := by
  have hexp_ge : 32 * s ≤ Real.exp w.re := by rw [← Real.exp_log (by positivity : 0 < 32 * s)]; exact Real.exp_le_exp.mpr hre
  have hrad := (pstar_wedge_log_graph_dist_bounds horth hgr hu).2
  have hκ : surfaceCurvatureScale Y (ΨM w) ≤ ε_g / Real.exp w.re := by
    have hsq2 : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
    have hprod_nn : 0 ≤ surfaceCurvatureScale Y (ΨM w) * Real.exp w.re :=
      mul_nonneg (surfaceCurvatureScale_nonnegative _ _) (Real.exp_pos _).le
    have h2 : surfaceCurvatureScale Y (ΨM w) * Real.exp w.re ≤
        Real.sqrt 2 * surfaceCurvatureScale Y (ΨM w) * Real.exp w.re := by
      rw [mul_assoc]; nlinarith only [hsq2, hprod_nn]
    exact (le_div_iff₀ (Real.exp_pos w.re)).mpr (h2.trans hcurv)
  have hmul := mul_le_mul (show dist (coordinateToEuclidean (Y (ΨM w))) (coordinateToEuclidean (Y y)) + s ≤
      2 * Real.exp w.re by linarith only [hrad, hexp_ge, hs])
    hκ (surfaceCurvatureScale_nonnegative _ _) (by positivity)
  have heq : 2 * Real.exp w.re * (ε_g / Real.exp w.re) = 2 * ε_g := by field_simp [(Real.exp_pos w.re).ne']
  linarith only [hmul, heq, hε_le, hC₁bar]

theorem pstar_wedge_edge_anchors_and_curv
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀)
    {y : M} {s R_loc t : ℝ} {N : ℕ} {ε C₁ C₂ C₃ C₁bar : ℝ}
    (hN : 2 * utsGrowthSheets + 24 ≤ (N : ℝ))
    (hs : 0 < s) (hε0 : 0 < ε) (hε1000 : ε ≤ 1 / 1000)
    (hNε : 2 * Real.pi * (N : ℝ) * ε ≤ 1 / 100)
    (hC₂ : 8 ≤ C₂) (hC₁bar : 1 ≤ C₁bar)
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
    (Ψ₁V Ψ₂V : ℂ → V₀)
    (hΨ₁V_eq : ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N, ιV (Ψ₁V w) = g.Ψ w)
    (hΨ₂V_eq : ∀ w ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) oh.α₂ (N - 2), ιV (Ψ₂V w) = oh.Ψ₂ w)
    (hΨ₁V_cont : ContinuousOn Ψ₁V (almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N))
    (hΨ₂V_cont : ContinuousOn Ψ₂V (almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) oh.α₂ (N - 2))) :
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
    (∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N, w.re ≤ Real.log (32 * s) →
      riemannianEDistOf g_m yV (Ψ₁V w) < ENNReal.ofReal (r_in / 2)) ∧
    (∀ w ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) oh.α₂ (N - 2), w.re ≤ Real.log (32 * s) →
      riemannianEDistOf g_m yV (Ψ₂V w) < ENNReal.ofReal (r_in / 2)) ∧
    (∀ x : V₀, ιV x ∈ closure (thinSlabExtrinsicBallComponent Y V y (4 * s)) →
      riemannianEDistOf g_m yV x ≤ ENNReal.ofReal (pstarSurfaceCoreRadius C₁ * s)) ∧
    (∀ x ∈ closure S_int, dist (coordinateToEuclidean (Y (ιV x))) (coordinateToEuclidean (Y y)) < 12 * t →
      (dist (coordinateToEuclidean (Y (ιV x))) (coordinateToEuclidean (Y y)) + s) *
        surfaceCurvatureScale Y (ιV x) ≤ 2 * C₁bar) := by
  intro r_in P_bot₁ P_top₁ P_bot₂ P_top₂ B_core U_S F1b F1t F2b F2t S_int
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
  have h512_Rloc : 512 * C₂ * t < R_loc := by
    have hgt : 512 < pstarWedgeRlocFac N ε := by
      unfold pstarWedgeRlocFac; have h1 : 1 < Real.exp (utsGrowthSheets + 2) := hR₀Fac_gt
      have h2 : 32 ≤ pstarWedgeLam N ε := hlam32; nlinarith only [h1, h2]
    linarith only [mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hgt hC₂_pos) ht_pos, hRloc_hi]
  have hRloc_pos : 0 < R_loc := by nlinarith only [h512_Rloc, hC₂_pos, ht_pos]
  have hRloc_100 : 100 * C₂ * s < R_loc := by
    have h1 : 100 * s < t := by dsimp only [r_in] at h8rin_le_t; nlinarith only [h8rin_le_t, hRin_ge, hRca_ge8, hChs_ge, hs]
    nlinarith only [h1, h512_Rloc, hC₂_pos, ht_pos]
  have hN4 : 4 ≤ N := by
    have h1 : (4 : ℝ) ≤ (N : ℝ) := by linarith only [hN, utsGrowthSheets_gt_ten]
    exact_mod_cast h1
  have hN20 : (20 : ℝ) ≤ ((N - 2 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega)]; push_cast; linarith only [hN, utsGrowthSheets_gt_ten]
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
  have hιV_cont : Continuous ιV := d.closedEmbedding.isEmbedding.isInducing.continuous_iff.mpr hEmbV.continuous
  have hιV_ind : IsInducing ιV := (d.closedEmbedding.isEmbedding.isInducing.of_comp_iff).mp hEmbV.isInducing
  let Ω₁_full := almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N
  let Ω₂_full := almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) oh.α₂ (N - 2)
  have h12t_lt_R5 : 12 * t < R_loc / (5 * C₂) := by
    rw [lt_div_iff₀ (by positivity : 0 < 5 * C₂)]; nlinarith only [h512_Rloc, hC₂_pos, ht_pos]
  have h6t_lt_R4 : 6 * t < R_loc / (4 * C₂) := by
    rw [lt_div_iff₀ (by positivity : 0 < 4 * C₂)]; nlinarith only [h512_Rloc, hC₂_pos, ht_pos]
  have h6t_lt_R2 : 6 * t < R_loc / (2 * C₂) :=
    h6t_lt_R4.trans (div_lt_div_of_pos_left hRloc_pos (by positivity) (by linarith only [hC₂]))
  obtain ⟨hu1_bd, hu2_bd⟩ := pstar_wedge_graphs_height_le d g oh hs hε0 hNε
    (by rw [lt_div_iff₀ (by positivity : 0 < 2 * C₂)]; nlinarith only [hRloc_100, hC₂_pos, hs])
  have hu1_45 : ∀ w ∈ Ω₁_full, Real.log (32 * s) ≤ w.re → |g.u w| ≤ (4 / 5 : ℝ) * Real.exp w.re := fun w hw hre => by
    have hexp : 32 * s ≤ Real.exp w.re := by rw [← Real.exp_log (by positivity : 0 < 32 * s)]; exact Real.exp_le_exp.mpr hre
    have h1 := hu1_bd w hw; nlinarith only [h1, hexp, hε1000, Real.exp_pos w.re]
  have hu2_45 : ∀ w ∈ Ω₂_full, Real.log (32 * s) ≤ w.re → |oh.u₂ w| ≤ (4 / 5 : ℝ) * Real.exp w.re := fun w hw hre => by
    have hexp : 32 * s ≤ Real.exp w.re := by rw [← Real.exp_log (by positivity : 0 < 32 * s)]; exact Real.exp_le_exp.mpr hre
    have h1 := hu2_bd w hw; nlinarith only [h1, hexp, hε1000, Real.exp_pos w.re]
  have hrin2_big : pstarSurfaceCoreRadius C₁ * s + 4 * Real.pi * (N : ℝ) * s + 2 * (32 * s) < r_in / 2 := by
    dsimp only [r_in, pstarWedgeRin]
    have h1 := pstarSurfaceCoreRadius_pos C₁
    have h2 : 0 ≤ 16 * Real.pi * (N : ℝ) := by positivity
    have h3 : 0 ≤ 16 * pstarWedgeLam N ε * pstarWedgeR0Fac := by positivity
    have h4 : 2 * (pstarSurfaceCoreRadius C₁ + 4 * Real.pi * (N : ℝ) + 64) <
        2 * pstarSurfaceCoreRadius C₁ + 32 * cm4HalfStableFactor + 16 * Real.pi * (N : ℝ) +
        16 * pstarWedgeLam N ε * pstarWedgeR0Fac + 200 := by linarith only [h1, h2, h3, hChs_ge]
    nlinarith only [h4, hs]
  have hanc1 : ∀ w ∈ Ω₁_full, w.re ≤ Real.log (32 * s) →
      riemannianEDistOf g_m yV (Ψ₁V w) < ENNReal.ofReal (r_in / 2) := by
    intro w hw hle
    obtain ⟨θ₀, hθ₀_lo, hθ₀_hi, hθ₀_ed⟩ := g.near_center
    have hw0 : (Real.log s : ℂ) + (θ₀ : ℂ) * I ∈ Ω₁_full :=
      ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [hs]),
       by simp; exact Real.log_lt_log hs (by rw [lt_div_iff₀ (by positivity)]; nlinarith only [hRloc_100, hC₂_pos, hs]),
       by simpa using hθ₀_lo, by simpa using hθ₀_hi⟩
    have hd0 : riemannianEDistOf g_m yV (Ψ₁V ((Real.log s : ℂ) + (θ₀ : ℂ) * I)) ≤ ENNReal.ofReal (3 * s) := by
      have hlt : riemannianEDistOf g_m yV (Ψ₁V ((Real.log s : ℂ) + (θ₀ : ℂ) * I)) < ENNReal.ofReal (3 * s) := by
        rw [hEdistV yV (by positivity) (by rw [hιV_y]; nlinarith only [hRloc_100, hC₂, hRloc_ball, hs]),
          hιV_y, hΨ₁V_eq _ hw0]
        exact hθ₀_ed.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith only [hs]))
      exact hlt.le
    have hbd := pstar_wedge_graph_dist_le_any g_m hEmbV hSmV hIsoV hRegV yV g.mg.orthogonal
      g.mg.smooth (fun z hz => by simp only [Function.comp_apply, hιV_y]; rw [hΨ₁V_eq z hz]; exact g.mg.graph z hz)
      g.mg.gradient hs (by norm_num : (0 : ℝ) ≤ 3) hε0.le hε1000 (by positivity) (by linarith only [hs])
      (by rw [lt_div_iff₀ (by positivity)]; nlinarith only [hRloc_100, hC₂_pos, hs])
      (by linarith only [hs] : s ≤ 32 * s) hθ₀_lo hθ₀_hi hd0 hw
      (by rw [← Real.exp_log (by positivity : 0 < 32 * s)]; exact Real.exp_le_exp.mpr hle)
    exact hbd.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by nlinarith only [hrin2_big, hRca_ge8, hs]))
  have hanc2 : ∀ w ∈ Ω₂_full, w.re ≤ Real.log (32 * s) →
      riemannianEDistOf g_m yV (Ψ₂V w) < ENNReal.ofReal (r_in / 2) := by
    intro w hw hle
    obtain ⟨θ₀, hθ₀_lo, hθ₀_hi, hθ₀_comp⟩ := oh.near_center₂
    have hw0 : (Real.log s : ℂ) + (θ₀ : ℂ) * I ∈ Ω₂_full :=
      ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [hs]),
       by simp; exact Real.log_lt_log hs (by rw [lt_div_iff₀ (by positivity)]; nlinarith only [hRloc_100, hC₂_pos, hs]),
       by simpa using hθ₀_lo, by simpa using hθ₀_hi⟩
    have hd0 : riemannianEDistOf g_m yV (Ψ₂V ((Real.log s : ℂ) + (θ₀ : ℂ) * I)) ≤
        ENNReal.ofReal (pstarSurfaceCoreRadius C₁ * s) :=
      hcore4 _ (by rw [hΨ₂V_eq _ hw0]; exact hθ₀_comp)
    have hbd := pstar_wedge_graph_dist_le_any g_m hEmbV hSmV hIsoV hRegV yV oh.mg₂.orthogonal
      oh.mg₂.smooth (fun z hz => by simp only [Function.comp_apply, hιV_y]; rw [hΨ₂V_eq z hz]; exact oh.mg₂.graph z hz)
      oh.mg₂.gradient hs (pstarSurfaceCoreRadius_pos C₁).le (by norm_num) le_rfl (by positivity) (by linarith only [hs])
      (by rw [lt_div_iff₀ (by positivity)]; nlinarith only [hRloc_100, hC₂_pos, hs])
      (by linarith only [hs] : s ≤ 32 * s) hθ₀_lo hθ₀_hi hd0 hw
      (by rw [← Real.exp_log (by positivity : 0 < 32 * s)]; exact Real.exp_le_exp.mpr hle)
    have hN2_le : ((N - 2 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 2
    have hmul_N : 4 * Real.pi * ((N - 2 : ℕ) : ℝ) * s ≤ 4 * Real.pi * (N : ℝ) * s := by
      have : 0 ≤ 4 * Real.pi * s := by positivity
      nlinarith only [hN2_le, this]
    exact hbd.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith only [hrin2_big, hmul_N]))
  have hcl_core4_le : ∀ x : V₀, ιV x ∈ closure (thinSlabExtrinsicBallComponent Y V y (4 * s)) →
      riemannianEDistOf g_m yV x ≤ ENNReal.ofReal (pstarSurfaceCoreRadius C₁ * s) := fun x hcl4 => by
    have hx_clV : x ∈ closure (ιV ⁻¹' thinSlabExtrinsicBallComponent Y V y (4 * s)) := by
      rw [_root_.mem_closure_iff]; intro OV hOVo hxOV
      rw [hιV_ind.isOpen_iff] at hOVo; obtain ⟨OM, hOMo, rfl⟩ := hOVo
      obtain ⟨m, hmOM, hm4⟩ := _root_.mem_closure_iff.mp hcl4 OM hOMo hxOV
      obtain ⟨v, hv_eq⟩ := hιV_surjV m (connectedComponentIn_subset _ _ hm4).1
      exact ⟨v, by rw [mem_preimage, hv_eq]; exact hmOM, by rw [mem_preimage, hv_eq]; exact hm4⟩
    exact closure_minimal (fun v hv => hcore4 v hv)
      (intrinsic_surface_closed_ball_isClosed g_m yV (by positivity)) hx_clV
  refine ⟨hanc1, hanc2, hcl_core4_le, ?_⟩
  have hcurv_ball : ∀ x : V₀, riemannianEDistOf g_m yV x ≤ ENNReal.ofReal r_in →
      (dist (coordinateToEuclidean (Y (ιV x))) (coordinateToEuclidean (Y y)) + s) *
        surfaceCurvatureScale Y (ιV x) ≤ 2 * C₁bar := fun x hx => by
    have hd := pstar_surface_dist_le_riemannianEDist g_m hSmV hIsoV hRin_pos.le hx
    simp only [Function.comp_apply, hιV_y] at hd; rw [dist_comm] at hd
    have hmul := mul_le_mul (add_le_add_right hd s) (hcurv_core x hx) (surfaceCurvatureScale_nonnegative _ _) (by positivity)
    have heq : (r_in + s) * (2 * C₁ / s) = 2 * ((pstarWedgeRin N ε C₁ + 1) * C₁) := by
      dsimp only [r_in]; field_simp [hs.ne']
    linarith only [hmul, heq, hC₁bar_core]
  have hrect1b : {w : ℂ | Real.log (32 * s) ≤ w.re ∧ w.re ≤ Real.log (6 * t) ∧ g.α + Real.pi ≤ w.im ∧ w.im ≤ g.α + 6 * Real.pi} ⊆ Ω₁_full :=
    fun w hw => ⟨(Real.log_lt_log (by positivity) (by linarith only [hs])).trans_le hw.1,
      hw.2.1.trans_lt (Real.log_lt_log (by positivity) h6t_lt_R2),
      by linarith only [hw.2.2.1, hpi], by nlinarith only [hw.2.2.2, hN, utsGrowthSheets_gt_ten, hpi3]⟩
  have hrect1t : {w : ℂ | Real.log (32 * s) ≤ w.re ∧ w.re ≤ Real.log (6 * t) ∧
      g.α + 2 * Real.pi * (N : ℝ) - 6 * Real.pi ≤ w.im ∧ w.im ≤ g.α + 2 * Real.pi * (N : ℝ) - Real.pi} ⊆ Ω₁_full :=
    fun w hw => ⟨(Real.log_lt_log (by positivity) (by linarith only [hs])).trans_le hw.1,
      hw.2.1.trans_lt (Real.log_lt_log (by positivity) h6t_lt_R2),
      by nlinarith only [hw.2.2.1, hN, utsGrowthSheets_gt_ten, hpi3], by linarith only [hw.2.2.2, hpi]⟩
  have hrect2b : {w : ℂ | Real.log (32 * s) ≤ w.re ∧ w.re ≤ Real.log (6 * t) ∧ oh.α₂ + Real.pi ≤ w.im ∧ w.im ≤ oh.α₂ + 6 * Real.pi} ⊆ Ω₂_full :=
    fun w hw => ⟨(Real.log_lt_log (by positivity) (by linarith only [hs])).trans_le hw.1,
      hw.2.1.trans_lt (Real.log_lt_log (by positivity) h6t_lt_R4),
      by linarith only [hw.2.2.1, hpi], by nlinarith only [hw.2.2.2, hN20, hpi3]⟩
  have hrect2t : {w : ℂ | Real.log (32 * s) ≤ w.re ∧ w.re ≤ Real.log (6 * t) ∧
      oh.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - 6 * Real.pi ≤ w.im ∧
      w.im ≤ oh.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi} ⊆ Ω₂_full :=
    fun w hw => ⟨(Real.log_lt_log (by positivity) (by linarith only [hs])).trans_le hw.1,
      hw.2.1.trans_lt (Real.log_lt_log (by positivity) h6t_lt_R4),
      by nlinarith only [hw.2.2.1, hN20, hpi3], by linarith only [hw.2.2.2, hpi]⟩
  intro x hx hrad
  simp only [S_int, closure_union, mem_union] at hx
  rcases hx with (((((hB | hU) | h1b) | h1t) | h2b) | h2t)
  · have hle : riemannianEDistOf g_m yV x ≤ ENNReal.ofReal (r_in / 2) :=
      closure_minimal (fun _ (h : riemannianEDistOf g_m yV _ < ENNReal.ofReal (r_in / 2)) => h.le)
        (intrinsic_surface_closed_ball_isClosed g_m yV (by positivity)) hB
    exact hcurv_ball x (hle.trans (ENNReal.ofReal_le_ofReal (by linarith only [hRin_pos])))
  · by_cases hcore_x : riemannianEDistOf g_m yV x ≤ ENNReal.ofReal r_in
    · exact hcurv_ball x hcore_x
    · by_cases hxS : ιV x ∈ oh.SigmaMinus
      · exact hcurv_global x (Or.inl hxS) hrad
      · have hx_clSm : ιV x ∈ closure oh.SigmaMinus :=
          closure_mono (show ιV '' U_S ⊆ oh.SigmaMinus from fun _ ⟨_, h, heq⟩ => heq ▸ h.1)
            (image_closure_subset_closure_image hιV_cont ⟨x, hU, rfl⟩)
        have hx_frSm : ιV x ∈ frontier oh.SigmaMinus := ⟨hx_clSm, by rw [oh.open_SigmaMinus.interior_eq]; exact hxS⟩
        rcases oh.frontier_sub (ιV x) hx_frSm (hrad.trans h12t_lt_R5) with hxEh | hx_le4
        · exact hcurv_global x (Or.inr hxEh) hrad
        · rcases oh.frontier_sub_core (ιV x) hx_frSm (hrad.trans h12t_lt_R5) with hcl12 | hcl4
          · have hx_clB : x ∈ closure {v : V₀ | riemannianEDistOf g_m yV v ≤ ENNReal.ofReal (r_in / 2)} := by
              rw [_root_.mem_closure_iff]; intro OV hOVo hxOV
              have hOV_rad : IsOpen (OV ∩ {v : V₀ | dist (coordinateToEuclidean (Y (ιV v))) (coordinateToEuclidean (Y y)) < 32 * s}) :=
                hOVo.inter (isOpen_lt ((coordinateToEuclidean.continuous.comp hEmbV.continuous).dist continuous_const) continuous_const)
              rw [hιV_ind.isOpen_iff] at hOV_rad; obtain ⟨OM, hOMo, hOMeq⟩ := hOV_rad
              have hxOM : ιV x ∈ OM := by
                have : x ∈ ιV ⁻¹' OM := by
                  rw [hOMeq]; exact ⟨hxOV, show dist (coordinateToEuclidean (Y (ιV x))) (coordinateToEuclidean (Y y)) < 32 * s by linarith only [hx_le4, hs]⟩
                exact this
              obtain ⟨m, hmOM, hm12⟩ := _root_.mem_closure_iff.mp hcl12 OM hOMo hxOM
              rcases hm12 with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
              · have hw1 : w ∈ Ω₁_full := ⟨hw.1, hw.2.1, by linarith only [hw.2.2.1, hpi], by linarith only [hw.2.2.2, hN1_eq, hN2_eq, hpi]⟩
                have hv_mem : Ψ₁V w ∈ OV ∩ {v : V₀ | dist (coordinateToEuclidean (Y (ιV v))) (coordinateToEuclidean (Y y)) < 32 * s} := by
                  rw [← hOMeq, mem_preimage, hΨ₁V_eq w hw1]; exact hmOM
                have hw_re : w.re ≤ Real.log (32 * s) := by
                  by_contra hgt; push Not at hgt
                  have hexp : 32 * s < Real.exp w.re := by rw [← Real.exp_log (by positivity : 0 < 32 * s)]; exact Real.exp_lt_exp.mpr hgt
                  have hge := (pstar_wedge_log_graph_dist_bounds g.mg.orthogonal (g.mg.graph w hw1) (hu1_45 w hw1 hgt.le)).1
                  have hv2 : dist (coordinateToEuclidean (Y (ιV (Ψ₁V w)))) (coordinateToEuclidean (Y y)) < 32 * s := hv_mem.2
                  rw [hΨ₁V_eq w hw1] at hv2; linarith only [hv2, hge, hexp]
                exact ⟨Ψ₁V w, hv_mem.1, (hanc1 w hw1 hw_re).le⟩
              · have hw2 : w ∈ Ω₂_full := ⟨hw.1, hw.2.1, by linarith only [hw.2.2.1, hpi], by linarith only [hw.2.2.2, hN3_eq, hN4_eq, hpi]⟩
                have hv_mem : Ψ₂V w ∈ OV ∩ {v : V₀ | dist (coordinateToEuclidean (Y (ιV v))) (coordinateToEuclidean (Y y)) < 32 * s} := by
                  rw [← hOMeq, mem_preimage, hΨ₂V_eq w hw2]; exact hmOM
                have hw_re : w.re ≤ Real.log (32 * s) := by
                  by_contra hgt; push Not at hgt
                  have hexp : 32 * s < Real.exp w.re := by rw [← Real.exp_log (by positivity : 0 < 32 * s)]; exact Real.exp_lt_exp.mpr hgt
                  have hge := (pstar_wedge_log_graph_dist_bounds oh.mg₂.orthogonal (oh.mg₂.graph w hw2) (hu2_45 w hw2 hgt.le)).1
                  have hv2 : dist (coordinateToEuclidean (Y (ιV (Ψ₂V w)))) (coordinateToEuclidean (Y y)) < 32 * s := hv_mem.2
                  rw [hΨ₂V_eq w hw2] at hv2; linarith only [hv2, hge, hexp]
                exact ⟨Ψ₂V w, hv_mem.1, (hanc2 w hw2 hw_re).le⟩
            rw [(intrinsic_surface_closed_ball_isClosed g_m yV (by positivity)).closure_eq] at hx_clB
            exact hcurv_ball x (hx_clB.trans (ENNReal.ofReal_le_ofReal (by linarith only [hRin_pos])))
          · have hcore_le : pstarSurfaceCoreRadius C₁ * s ≤ r_in := by
              have hNnn : 0 ≤ 4 * Real.pi * (N : ℝ) * s := by positivity
              linarith only [hrin2_big, hNnn, hRin_pos, hs]
            exact hcurv_ball x ((hcl_core4_le x hcl4).trans (ENNReal.ofReal_le_ofReal hcore_le))
  · obtain ⟨-, w, h1, h2, h3, h4, rfl⟩ := pstar_wedge_flap_closure hΨ₁V_cont hrect1b h1b
    have hw := hrect1b ⟨h1, h2, h3, h4⟩; rw [hΨ₁V_eq w hw]
    exact pstar_wedge_graph_curv_2C1 g.mg.orthogonal hs hε1000 hC₁bar hw h1 (g.mg.graph w hw) (hu1_45 w hw h1) (g.mg.curvature w hw)
  · obtain ⟨-, w, h1, h2, h3, h4, rfl⟩ := pstar_wedge_flap_closure hΨ₁V_cont hrect1t h1t
    have hw := hrect1t ⟨h1, h2, h3, h4⟩; rw [hΨ₁V_eq w hw]
    exact pstar_wedge_graph_curv_2C1 g.mg.orthogonal hs hε1000 hC₁bar hw h1 (g.mg.graph w hw) (hu1_45 w hw h1) (g.mg.curvature w hw)
  · obtain ⟨-, w, h1, h2, h3, h4, rfl⟩ := pstar_wedge_flap_closure hΨ₂V_cont hrect2b h2b
    have hw := hrect2b ⟨h1, h2, h3, h4⟩; rw [hΨ₂V_eq w hw]
    exact pstar_wedge_graph_curv_2C1 oh.mg₂.orthogonal hs le_rfl hC₁bar hw h1 (oh.mg₂.graph w hw) (hu2_45 w hw h1) (oh.mg₂.curvature w hw)
  · obtain ⟨-, w, h1, h2, h3, h4, rfl⟩ := pstar_wedge_flap_closure hΨ₂V_cont hrect2t h2t
    have hw := hrect2t ⟨h1, h2, h3, h4⟩; rw [hΨ₂V_eq w hw]
    exact pstar_wedge_graph_curv_2C1 oh.mg₂.orthogonal hs le_rfl hC₁bar hw h1 (oh.mg₂.graph w hw) (hu2_45 w hw h1) (oh.mg₂.curvature w hw)

end PStarSurfaceWedgeAnchors
end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.pstar_wedge_flap_frontier_elim
#print axioms TwoAxisHelicoid.pstar_wedge_graph_curv_2C1
#print axioms TwoAxisHelicoid.pstar_wedge_edge_anchors_and_curv
