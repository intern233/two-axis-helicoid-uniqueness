import TwoAxisHelicoid.PStarSurfaceWedgeCutoff
import TwoAxisHelicoid.PStarSurfaceWedgeChiEnergy
import TwoAxisHelicoid.PStarSurfaceWedgeChiCurv

/-!
# Surface Bridge Module 3B-3B3c: Global `C^∞` Lateral Cutoff `χ` & Log Energy/Curvature Bounds

Constructs the global `C^∞` lateral cutoff `χ = η_rad * χ_raw : V₀ → [0, 1]` and explicit open
wedge domain `T_open ⊆ V₀` satisfying all `χ` hypotheses of `pstar_polar_wedge_area_bound` with
uniform constants depending ONLY on `(N, ε, C₁)`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
section PStarSurfaceWedgeChi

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

theorem pstar_surface_wedge_lateral_cutoff
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀)
    {y : M} {s R_loc t : ℝ} {N : ℕ} {ε C₁ C₂ C₃ C_A_in : ℝ}
    (hN : 2 * utsGrowthSheets + 24 ≤ (N : ℝ))
    (hs : 0 < s) (hε0 : 0 < ε) (hε1000 : ε ≤ 1 / 1000)
    (_hC₁ : 1 ≤ C₁) (hC₂ : 8 ≤ C₂) (hCA_nn : 0 ≤ C_A_in)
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
    (hCurvV : ∀ q : V₀, surfaceCurvatureScale (Y ∘ ιV) q = surfaceCurvatureScale Y (ιV q))
    (hCompV : ∀ (p : V₀) {ρ : ℝ}, 0 ≤ ρ →
      dist (coordinateToEuclidean (Y (ιV p))) 0 + ρ < 2 * r →
      IsCompact {q : V₀ | riemannianEDistOf g_m p q ≤ ENNReal.ofReal ρ})
    -- Outputs from `pstar_surface_two_radial_rays`
    {θ₁ θ₂ : ℝ} {u₁ u₂ : ℂ} {L₁ L₂ a₄_1 a₄_2 : ℝ} {φ₁ φ₂ : ℝ → ℝ}
    (hθlt : θ₁ < θ₂) (hθ2pi : θ₂ < θ₁ + 2 * Real.pi)
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1)
    (hL₁_ge : 2 * t ≤ L₁) (hL₂_ge : 2 * t ≤ L₂)
    (ha₄_1_lt : a₄_1 < pstarWedgeRin N ε C₁ * s) (ha₄_2_lt : a₄_2 < pstarWedgeRin N ε C₁ * s)
    (hcover_rays : ∀ z ∈ ball (0 : ℂ) (2 * t), z ≠ 0 →
      (∀ τ : ℝ, 0 < τ → z ≠ τ • u₁) → (∀ τ : ℝ, 0 < τ → z ≠ τ • u₂) →
      z ∈ pstarPolarWedgePlane θ₁ θ₂ (2 * t) ∨
      z ∈ pstarPolarWedgePlane θ₂ (θ₁ + 2 * Real.pi) (2 * t))
    (hw₁_out : ∀ τ ∈ Icc a₄_1 L₁, ∃ w : ℂ,
      Real.log (4 * pstarWedgeLam N ε * (pstarWedgeR0Fac * s)) ≤ w.re ∧ w.re ≤ Real.log (2 * t) ∧
      w.im = φ₁ w.re ∧ |w.im - pstarMidAngle g.α N| < Real.pi + 1 / 10 ∧
      ιV (framedExpMap g_m yV (τ • u₁)) = g.Ψ w)
    (hw₂_out : ∀ τ ∈ Icc a₄_2 L₂, ∃ w : ℂ,
      Real.log (4 * pstarWedgeLam N ε * (pstarWedgeR0Fac * s)) ≤ w.re ∧ w.re ≤ Real.log (2 * t) ∧
      w.im = φ₂ w.re ∧ |w.im - pstarMidAngle oh.α₂ (N - 2)| < Real.pi + 1 / 10 ∧
      ιV (framedExpMap g_m yV (τ • u₂)) = oh.Ψ₂ w)
    (hφ₁_bd : ∀ x ∈ Icc (Real.log (4 * pstarWedgeLam N ε * (pstarWedgeR0Fac * s))) (Real.log (2 * t)),
      |φ₁ x - pstarMidAngle g.α N| < Real.pi + 1 / 10)
    (hφ₂_bd : ∀ x ∈ Icc (Real.log (4 * pstarWedgeLam N ε * (pstarWedgeR0Fac * s))) (Real.log (2 * t)),
      |φ₂ x - pstarMidAngle oh.α₂ (N - 2)| < Real.pi + 1 / 10)
    -- Outputs from `pstar_surface_wedge_open_containment`
    (hdich_bot₁ : (∀ w ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) g.α 1, g.Ψ w ∈ oh.SigmaMinus) ∨
      Disjoint (g.Ψ '' almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) g.α 1) oh.SigmaMinus)
    (hdich_top₁ : (∀ w ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) (g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ)) 1, g.Ψ w ∈ oh.SigmaMinus) ∨
      Disjoint (g.Ψ '' almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) (g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ)) 1) oh.SigmaMinus)
    (hdich_bot₂ : (∀ w ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) oh.α₂ 1, oh.Ψ₂ w ∈ oh.SigmaMinus) ∨
      Disjoint (oh.Ψ₂ '' almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) oh.α₂ 1) oh.SigmaMinus)
    (hdich_top₂ : (∀ w ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) (oh.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ)) 1, oh.Ψ₂ w ∈ oh.SigmaMinus) ∨
      Disjoint (oh.Ψ₂ '' almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) (oh.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ)) 1) oh.SigmaMinus)
    (hcontain : ∀ q ∈ pstarPolarWedge g_m yV θ₁ θ₂ (2 * t),
      ENNReal.ofReal (pstarWedgeRin N ε C₁ * s) < riemannianEDistOf g_m yV q →
      riemannianEDistOf g_m yV q < ENNReal.ofReal (2 * t) →
      ιV q ∈ oh.SigmaMinus ∨
      ((∀ w ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) g.α 1, g.Ψ w ∈ oh.SigmaMinus) ∧
        ∃ w : ℂ, Real.log (4 * pstarWedgeLam N ε * (pstarWedgeR0Fac * s)) < w.re ∧ w.re < Real.log (2 * t) ∧
          g.α + Real.pi < w.im ∧ w.im < φ₁ w.re ∧ ιV q = g.Ψ w) ∨
      ((∀ w ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) (g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ)) 1, g.Ψ w ∈ oh.SigmaMinus) ∧
        ∃ w : ℂ, Real.log (4 * pstarWedgeLam N ε * (pstarWedgeR0Fac * s)) < w.re ∧ w.re < Real.log (2 * t) ∧
          φ₁ w.re < w.im ∧ w.im < g.α + 2 * Real.pi * (N : ℝ) - Real.pi ∧ ιV q = g.Ψ w) ∨
      ((∀ w ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) oh.α₂ 1, oh.Ψ₂ w ∈ oh.SigmaMinus) ∧
        ∃ w : ℂ, Real.log (4 * pstarWedgeLam N ε * (pstarWedgeR0Fac * s)) < w.re ∧ w.re < Real.log (2 * t) ∧
          oh.α₂ + Real.pi < w.im ∧ w.im < φ₂ w.re ∧ ιV q = oh.Ψ₂ w) ∨
      ((∀ w ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) (oh.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ)) 1, oh.Ψ₂ w ∈ oh.SigmaMinus) ∧
        ∃ w : ℂ, Real.log (4 * pstarWedgeLam N ε * (pstarWedgeR0Fac * s)) < w.re ∧ w.re < Real.log (2 * t) ∧
          φ₂ w.re < w.im ∧ w.im < oh.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi ∧ ιV q = oh.Ψ₂ w))
    (hA_in : riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := V₀) g_m
      {q : V₀ | riemannianEDistOf g_m yV q < ENNReal.ofReal (pstarWedgeRin N ε C₁ * s + 3 * s)} ≤
      ENNReal.ofReal (C_A_in * s ^ 2)) :
    let lam := pstarWedgeLam N ε
    let R₀ := pstarWedgeR0Fac * s
    let r_in := pstarWedgeRin N ε C₁ * s
    let r_in_pw := r_in + 2 * s
    let P_bot₁ : Prop := ∀ w ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) g.α 1, g.Ψ w ∈ oh.SigmaMinus
    let P_top₁ : Prop := ∀ w ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) (g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ)) 1, g.Ψ w ∈ oh.SigmaMinus
    let P_bot₂ : Prop := ∀ w ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) oh.α₂ 1, oh.Ψ₂ w ∈ oh.SigmaMinus
    let P_top₂ : Prop := ∀ w ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) (oh.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ)) 1, oh.Ψ₂ w ∈ oh.SigmaMinus
    let μ := riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := V₀) g_m
    ∃ (T_open : Set V₀) (χ : V₀ → ℝ),
      IsOpen T_open ∧
      (∀ q ∈ T_open, ENNReal.ofReal r_in < riemannianEDistOf g_m yV q ∧
        riemannianEDistOf g_m yV q < ENNReal.ofReal t ∧
        (ιV q ∈ oh.SigmaMinus ∨
          (P_bot₁ ∧ ∃ w : ℂ, Real.log (4 * lam * R₀) < w.re ∧ w.re < Real.log (2 * t) ∧
            g.α + 2 * Real.pi - 1 < w.im ∧ w.im < g.α + 3 * Real.pi + 2 ∧ ιV q = g.Ψ w) ∨
          (P_top₁ ∧ ∃ w : ℂ, Real.log (4 * lam * R₀) < w.re ∧ w.re < Real.log (2 * t) ∧
            g.α + 2 * Real.pi * (N : ℝ) - 3 * Real.pi - 2 < w.im ∧ w.im < g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ) + 1 ∧ ιV q = g.Ψ w) ∨
          (P_bot₂ ∧ ∃ w : ℂ, Real.log (4 * lam * R₀) < w.re ∧ w.re < Real.log (2 * t) ∧
            oh.α₂ + 2 * Real.pi - 1 < w.im ∧ w.im < oh.α₂ + 3 * Real.pi + 2 ∧ ιV q = oh.Ψ₂ w) ∨
          (P_top₂ ∧ ∃ w : ℂ, Real.log (4 * lam * R₀) < w.re ∧ w.re < Real.log (2 * t) ∧
            oh.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - 3 * Real.pi - 2 < w.im ∧
            w.im < oh.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ) + 1 ∧ ιV q = oh.Ψ₂ w))) ∧
      ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ χ ∧
      (∀ q, 0 ≤ χ q ∧ χ q ≤ 1) ∧
      ({q : V₀ | ENNReal.ofReal r_in_pw < riemannianEDistOf g_m yV q ∧
          riemannianEDistOf g_m yV q < ENNReal.ofReal t} ∩ tsupport χ ⊆
        pstarPolarWedge g_m yV θ₁ θ₂ t ∩ T_open) ∧
      IntegrableOn (normGradSqFun (I := 𝓘(ℝ,ℂ)) g_m χ)
        {q : V₀ | riemannianEDistOf g_m yV q < ENNReal.ofReal t} μ ∧
      (∫ q in {q : V₀ | riemannianEDistOf g_m yV q < ENNReal.ofReal t},
          normGradSqFun (I := 𝓘(ℝ,ℂ)) g_m χ q ∂μ ≤
        2 * pstarSmoothTransBound ^ 2 * C_A_in + pstarWedgeChiEnergySlope * Real.log (t / s)) ∧
      (∫⁻ q in {q ∈ pstarPolarWedge g_m yV θ₁ θ₂ t |
            ENNReal.ofReal r_in_pw < riemannianEDistOf g_m yV q ∧ χ q < 1},
          ENNReal.ofReal (-surfaceGaussianCurvature g_m q) ∂μ ≤
        ENNReal.ofReal (pstarWedgeChiCurvSlope N * Real.log (t / s))) := by
  intro lam R₀ r_in r_in_pw P_bot₁ P_top₁ P_bot₂ P_top₂ μ
  have hpi := Real.pi_pos
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have hlam32 : 32 ≤ lam := pstarWedgeLam_ge_32 N ε
  have hR₀Fac_gt : 1 < pstarWedgeR0Fac := pstarWedgeR0Fac_gt_one
  have hRin_ge := pstarWedgeRin_ge_core N ε C₁
  have hRca_ge8 := pstarSurfaceCoreRadius_ge_8 C₁
  have hChs_ge := cm4HalfStableFactor_gt_288048
  have hrin_4s : 4 * s ≤ r_in := by dsimp only [r_in]; nlinarith only [hRin_ge, hRca_ge8, hChs_ge, hs]
  have hRin_pos : 0 < r_in := by linarith only [hs, hrin_4s]
  have h8rin_le_t : 8 * r_in ≤ t := by simpa only [pstarWedgeTMin, r_in, mul_assoc] using ht_lo
  have ht_pos : 0 < t := by linarith only [h8rin_le_t, hRin_pos]
  have h512_Rloc : 512 * C₂ * t < R_loc := by
    have hgt : 512 < pstarWedgeRlocFac N ε := by
      unfold pstarWedgeRlocFac; have h1 : 1 < Real.exp (utsGrowthSheets + 2) := hR₀Fac_gt
      have h2 : 32 ≤ pstarWedgeLam N ε := hlam32; nlinarith only [h1, h2]
    linarith only [mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hgt hC₂_pos) ht_pos, hRloc_hi]
  have hRloc_pos : 0 < R_loc := by nlinarith only [h512_Rloc, hC₂_pos, ht_pos]
  have h9t_lt_Rloc : 9 * t < R_loc := by nlinarith only [h512_Rloc, hC₂, ht_pos]
  have h4lamR0_ge : 128 * s ≤ 4 * lam * R₀ := by
    have h1 : 128 ≤ 4 * lam * pstarWedgeR0Fac := by nlinarith only [hlam32, hR₀Fac_gt]
    dsimp only [R₀]; nlinarith only [h1, hs]
  have h4lamR0_lt_2t : 4 * lam * R₀ < 2 * t := by
    have h1 : 4 * lam * R₀ < r_in := by
      dsimp only [r_in, R₀, pstarWedgeRin]
      have h2 := pstarSurfaceCoreRadius_pos C₁
      have h3 : 0 ≤ 16 * Real.pi * (N : ℝ) := by positivity
      have h4 : 4 * lam * pstarWedgeR0Fac ≤ 16 * lam * pstarWedgeR0Fac := by nlinarith only [hlam32, hR₀Fac_gt]
      have h5 : 4 * lam * pstarWedgeR0Fac < 2 * pstarSurfaceCoreRadius C₁ + 32 * cm4HalfStableFactor +
          16 * Real.pi * (N : ℝ) + 16 * pstarWedgeLam N ε * pstarWedgeR0Fac + 200 := by
        dsimp only [lam] at h4; linarith only [h2, h3, h4, hChs_ge]
      nlinarith only [h5, hs]
    linarith only [h1, h8rin_le_t, hRin_pos]
  have hlog_span_le : Real.log (2 * t) - Real.log (4 * lam * R₀) ≤ Real.log (t / s) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    apply Real.log_le_log (by positivity); rw [div_le_div_iff₀ (by positivity) hs]; nlinarith only [h4lamR0_ge, ht_pos, hs]
  have hlog_lo_lt : Real.log (5 * s) < Real.log (4 * lam * R₀) := Real.log_lt_log (by positivity) (by linarith only [h4lamR0_ge, hs])
  have hlog_hi_lt : Real.log (2 * t) < Real.log (R_loc / (6 * C₂)) :=
    Real.log_lt_log (by positivity) (by rw [lt_div_iff₀ (by positivity : 0 < 6 * C₂)]; nlinarith only [h512_Rloc, hC₂_pos, ht_pos])
  have hlog_order : Real.log (4 * lam * R₀) ≤ Real.log (2 * t) := Real.log_le_log (by positivity) h4lamR0_lt_2t.le
  have hlog_pad_lo : Real.log (5 * s) + 2 * (1 / 4 : ℝ) < Real.log (4 * lam * R₀) := by
    have h1 : Real.log (4 * lam * R₀) - Real.log (5 * s) = Real.log (4 * lam * R₀ / (5 * s)) := (Real.log_div (by positivity) (by positivity)).symm
    have h2 : Real.exp 1 ≤ 4 * lam * R₀ / (5 * s) := by
      rw [le_div_iff₀ (by positivity : 0 < 5 * s)]; nlinarith only [Real.exp_one_lt_d9, h4lamR0_ge, hs]
    have h3 : 1 ≤ Real.log (4 * lam * R₀ / (5 * s)) := by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) h2
    linarith only [h1, h3]
  have hlog_pad_hi : Real.log (2 * t) + 2 * (1 / 4 : ℝ) < Real.log (R_loc / (6 * C₂)) := by
    have h1 : Real.log (R_loc / (6 * C₂)) - Real.log (2 * t) = Real.log (R_loc / (6 * C₂) / (2 * t)) := (Real.log_div (by positivity) (by positivity)).symm
    have h2 : Real.exp 1 ≤ R_loc / (6 * C₂) / (2 * t) := by
      rw [le_div_iff₀ (by positivity), le_div_iff₀ (by positivity)]
      have hCt : 0 < C₂ * t := by positivity
      have hR : 12 * Real.exp 1 * (C₂ * t) ≤ 512 * (C₂ * t) := by nlinarith only [Real.exp_one_lt_d9, hCt]
      linarith only [hR, h512_Rloc, show Real.exp 1 * (2 * t) * (6 * C₂) = 12 * Real.exp 1 * (C₂ * t) by ring,
        show 512 * C₂ * t = 512 * (C₂ * t) by ring]
    have h3 : 1 ≤ Real.log (R_loc / (6 * C₂) / (2 * t)) := by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) h2
    linarith only [h1, h3]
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
  have hN2_eq : g.α + 2 * Real.pi + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) = g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ) := by
    have : ((N - 2 : ℕ) : ℝ) + 1 = ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N - 2 + 1 = N - 1)
    nlinarith only [this, hpi]
  have hN3_eq : oh.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ) + 2 * Real.pi = oh.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) := by
    have : ((N - 3 : ℕ) : ℝ) + 1 = ((N - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : N - 3 + 1 = N - 2)
    nlinarith only [this, hpi]
  have hN4_eq : oh.α₂ + 2 * Real.pi + 2 * Real.pi * ((N - 4 : ℕ) : ℝ) = oh.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ) := by
    have : ((N - 4 : ℕ) : ℝ) + 1 = ((N - 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : N - 4 + 1 = N - 3)
    nlinarith only [this, hpi]
  have hmid₁_m : g.α + 8 * Real.pi ≤ pstarMidAngle g.α N ∧ pstarMidAngle g.α N + 8 * Real.pi ≤ g.α + 2 * Real.pi * (N : ℝ) := by
    have hm := pstar_midAngle_margins (α := g.α) (N := N) hN
    exact ⟨by nlinarith only [hm.2.2.1, utsGrowthSheets_gt_ten, hpi], by nlinarith only [hm.2.2.2, utsGrowthSheets_gt_ten, hpi]⟩
  have hmid₂_m : oh.α₂ + 8 * Real.pi ≤ pstarMidAngle oh.α₂ (N - 2) ∧ pstarMidAngle oh.α₂ (N - 2) + 8 * Real.pi ≤ oh.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) := by
    have h2pi : 0 < 2 * Real.pi := by positivity
    set m : ℤ := Int.floor ((oh.α₂ + Real.pi * ((N - 2 : ℕ) : ℝ)) / (2 * Real.pi))
    have hm_le : (m : ℝ) * (2 * Real.pi) ≤ oh.α₂ + Real.pi * ((N - 2 : ℕ) : ℝ) := (le_div_iff₀ h2pi).mp (Int.floor_le _)
    have hm_gt : oh.α₂ + Real.pi * ((N - 2 : ℕ) : ℝ) < ((m : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one _)
    have heq : pstarMidAngle oh.α₂ (N - 2) = (m : ℝ) * (2 * Real.pi) := by unfold pstarMidAngle pstarMidTurnIndex; push_cast; ring
    rw [heq]; exact ⟨by nlinarith only [hm_gt, hN20, hpi], by nlinarith only [hm_le, hN20, hpi]⟩
  -- Step 1: Normal chart `Φ3`, radial bump `η_rad`, and lifted charts `Φ₁V, Φ₂V`.
  have hcomp3 : IsCompact {q : V₀ | riemannianEDistOf g_m yV q ≤ ENNReal.ofReal (3 * t)} :=
    hCompV yV (by positivity) (by rw [hιV_y]; linarith only [h9t_lt_Rloc, hRloc_ball, ht_pos])
  have hcomp9 : IsCompact {q : V₀ | riemannianEDistOf g_m yV q ≤ ENNReal.ofReal (3 * (3 * t))} :=
    hCompV yV (by positivity) (by rw [hιV_y]; linarith only [h9t_lt_Rloc, hRloc_ball])
  have hopen_ball : ∀ ρ : ℝ, 0 < ρ → ρ < 3 * t → IsOpen {q : V₀ | riemannianEDistOf g_m yV q < ENNReal.ofReal ρ} :=
    fun ρ hρ0 hρ3 => pstar_open_intrinsic_ball_isOpen g_m hSmV hIsoV hRegV hMinV V₀_homeo yV hρ0 hρ3 hcomp9
  have hopen_out : ∀ ρ : ℝ, 0 ≤ ρ → IsOpen {q : V₀ | ENNReal.ofReal ρ < riemannianEDistOf g_m yV q} := by
    intro ρ hρ
    have heq : {q : V₀ | ENNReal.ofReal ρ < riemannianEDistOf g_m yV q} =
        {q : V₀ | riemannianEDistOf g_m yV q ≤ ENNReal.ofReal ρ}ᶜ := by ext q; simp [not_le]
    rw [heq]; exact (intrinsic_surface_closed_ball_isClosed g_m yV hρ).isOpen_compl
  have hnorm3 : IsNormalIntrinsicBall g_m yV (3 * t) :=
    minimal_nonpos_curv_disk_normal_ball_of_plane g_m hSmV hIsoV hRegV hMinV yV le_rfl
      hcomp3 isOpen_univ ((Homeomorph.Set.univ V₀).trans V₀_homeo) (subset_univ _)
  have hdom3 : ∀ z ∈ ball (0 : ℂ) (3 * t), normalFrame g_m yV z ∈ expDomain g_m yV :=
    fun z hz => framed_exp_domain_of_compact_distance_ball g_m yV hcomp3 hz
  let Uexp3 : TopologicalSpace.Opens ℂ := ⟨ball (0 : ℂ) (3 * t), isOpen_ball⟩
  have hloc3 : IsLocalDiffeomorphOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (framedExpMap g_m yV) Uexp3 :=
    (finite_exponential_metric_data g_m yV isOpen_ball hdom3 (minimal_nonpos_curv_sectional g_m hSmV hIsoV hRegV hMinV)).2.2.2.2
  let Φ3 := injectiveLocalPartialChart Uexp3 hloc3 hnorm3.injective
  have hΦ3coe : (Φ3 : ℂ → V₀) = framedExpMap g_m yV := injectiveLocalPartialChart_coe Uexp3 hloc3 hnorm3.injective
  have hΦ3src : Φ3.source = ball (0 : ℂ) (3 * t) := injectiveLocalPartialChart_source Uexp3 hloc3 hnorm3.injective
  have hΦ3tgt : Φ3.target = {q : V₀ | riemannianEDistOf g_m yV q < ENNReal.ofReal (3 * t)} := by
    rw [← Φ3.toPartialEquiv.image_source_eq_target, hΦ3coe, hΦ3src]
    ext q; constructor
    · rintro ⟨w, hw, rfl⟩
      show riemannianEDistOf g_m yV (framedExpMap g_m yV w) < ENNReal.ofReal (3 * t)
      rw [hnorm3.distance w hw]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (mem_ball_zero_iff.mp hw)
    · intro hq; obtain ⟨w, hw, hwq⟩ := hnorm3.surjective q hq; exact ⟨w, hw, hwq⟩
  let η_rad : V₀ → ℝ := pstarWedgeRadCutoff Φ3 r_in s t
  obtain ⟨hη_sm, hη_bd, hη_zero_lo, hη_zero_hi, hη_one, hη_grad_le, hη_grad_zero⟩ :=
    pstar_wedge_rad_cutoff_props g_m yV hs hrin_4s h8rin_le_t hdom3 hnorm3 Φ3 hΦ3coe hΦ3src hΦ3tgt
  obtain ⟨hW2t_open, hW2t_opp_open, hW2t_disj_opp⟩ :=
    pstar_wedge_disjoint_opp g_m yV hθlt hθ2pi ht_pos hnorm3 Φ3 hΦ3coe hΦ3src
  let liftV : M → V₀ := fun q => if hq : q ∈ V then (hιV_surjV q hq).choose else yV
  have hlift_eq : ∀ q ∈ V, ιV (liftV q) = q := fun q hq => by simp only [liftV, hq, ↓reduceDIte]; exact (hιV_surjV q hq).choose_spec
  have hιV_inj : Function.Injective ιV := fun a b hab => hEmbV.injective (by simp [Function.comp_apply, hab])
  have hιV_cont : Continuous ιV := d.closedEmbedding.isEmbedding.isInducing.continuous_iff.mpr hEmbV.continuous
  let Ω₁_full := almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N
  let Ω₂_full := almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) oh.α₂ (N - 2)
  let Ω₁ := almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) g.α N
  let Ω₂ := almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) oh.α₂ (N - 2)
  have hΩ₁_sub : Ω₁ ⊆ Ω₁_full := fun w hw =>
    ⟨(Real.log_lt_log (by positivity) (by linarith only [hs])).trans hw.1,
     hw.2.1.trans (Real.log_lt_log (by positivity) (div_lt_div_of_pos_left hRloc_pos (by positivity) (by linarith only [hC₂]))),
     hw.2.2.1, hw.2.2.2⟩
  have hΩ₂_sub : Ω₂ ⊆ Ω₂_full := fun w hw =>
    ⟨(Real.log_lt_log (by positivity) (by linarith only [hs])).trans hw.1,
     hw.2.1.trans (Real.log_lt_log (by positivity) (div_lt_div_of_pos_left hRloc_pos (by positivity) (by linarith only [hC₂]))),
     hw.2.2.1, hw.2.2.2⟩
  have hV1 : ∀ w ∈ Ω₁, g.Ψ w ∈ V := fun w hw => (connectedComponentIn_subset _ _ (g.mapsTo_comp w (hΩ₁_sub hw))).1
  have hV2 : ∀ w ∈ Ω₂, oh.Ψ₂ w ∈ V := fun w hw => (connectedComponentIn_subset _ _ (oh.mapsTo_comp₂ w (hΩ₂_sub hw))).1
  let Ψ₁V : ℂ → V₀ := liftV ∘ g.Ψ
  let Ψ₂V : ℂ → V₀ := liftV ∘ oh.Ψ₂
  have hΨ₁V_eq : ∀ w ∈ Ω₁, ιV (Ψ₁V w) = g.Ψ w := fun w hw => hlift_eq _ (hV1 w hw)
  have hΨ₂V_eq : ∀ w ∈ Ω₂, ιV (Ψ₂V w) = oh.Ψ₂ w := fun w hw => hlift_eq _ (hV2 w hw)
  obtain ⟨Φ₁V, hΦ₁coe, hΦ₁src, -, hΦ₁pb, hΦ₁dens⟩ := pstar_surface_log_graph_partialDiffeomorph
    (Ψ := Ψ₁V) (u := g.u) g_m hEmbV hSmV hIsoV hRegV yV g.mg.orthogonal (pstar_open_rect _ _ _ _)
    (fun w₁ hw₁ w₂ hw₂ heq => g.injOn (hΩ₁_sub hw₁) (hΩ₁_sub hw₂) (by rw [← hΨ₁V_eq w₁ hw₁, ← hΨ₁V_eq w₂ hw₂, heq]))
    (fun z hz => g.mg.smooth z (hΩ₁_sub hz))
    (fun w hw => by simp only [Function.comp_apply, hιV_y]; rw [hΨ₁V_eq w hw]; exact g.mg.graph w (hΩ₁_sub hw))
  obtain ⟨Φ₂V, hΦ₂coe, hΦ₂src, -, hΦ₂pb, hΦ₂dens⟩ := pstar_surface_log_graph_partialDiffeomorph
    (Ψ := Ψ₂V) (u := oh.u₂) g_m hEmbV hSmV hIsoV hRegV yV oh.mg₂.orthogonal (pstar_open_rect _ _ _ _)
    (fun w₁ hw₁ w₂ hw₂ heq => oh.injOn₂ (hΩ₂_sub hw₁) (hΩ₂_sub hw₂) (by rw [← hΨ₂V_eq w₁ hw₁, ← hΨ₂V_eq w₂ hw₂, heq]))
    (fun z hz => oh.mg₂.smooth z (hΩ₂_sub hz))
    (fun w hw => by simp only [Function.comp_apply, hιV_y]; rw [hΨ₂V_eq w hw]; exact oh.mg₂.graph w (hΩ₂_sub hw))
  have hΦ₁src' : Φ₁V.source = Ω₁ := hΦ₁src
  have hΦ₂src' : Φ₂V.source = Ω₂ := hΦ₂src
  have hΦ₁pb' : ∀ w ∈ Ω₁, ∀ a b : ℂ,
      pullbackMetricCoefficients g_m (Φ₁V : ℂ → V₀) w a b =
        Real.exp (2 * w.re) * ⟪a, b⟫ + (fderiv ℝ g.u w a) * (fderiv ℝ g.u w b) := hΦ₁pb
  have hΦ₂pb' : ∀ w ∈ Ω₂, ∀ a b : ℂ,
      pullbackMetricCoefficients g_m (Φ₂V : ℂ → V₀) w a b =
        Real.exp (2 * w.re) * ⟪a, b⟫ + (fderiv ℝ oh.u₂ w a) * (fderiv ℝ oh.u₂ w b) := hΦ₂pb
  have hΦ₁dens' : ∀ w ∈ Ω₁,
      metricCartesianAreaDensity (pullbackMetricCoefficients g_m (Φ₁V : ℂ → V₀)) w =
        Real.exp (2 * w.re) * Real.sqrt (1 + ‖utsMgSlope g.u w‖ ^ 2) := hΦ₁dens
  have hΦ₂dens' : ∀ w ∈ Ω₂,
      metricCartesianAreaDensity (pullbackMetricCoefficients g_m (Φ₂V : ℂ → V₀)) w =
        Real.exp (2 * w.re) * Real.sqrt (1 + ‖utsMgSlope oh.u₂ w‖ ^ 2) := hΦ₂dens
  have hΦ₁eq : ∀ w ∈ Ω₁, ιV (Φ₁V w) = g.Ψ w := fun w hw => by rw [hΦ₁coe]; exact hΨ₁V_eq w hw
  have hΦ₂eq : ∀ w ∈ Ω₂, ιV (Φ₂V w) = oh.Ψ₂ w := fun w hw => by rw [hΦ₂coe]; exact hΨ₂V_eq w hw
  have hdisj_tgt : Disjoint Φ₁V.target Φ₂V.target := by
    rw [Set.disjoint_left]; intro q hq1 hq2
    have hw1 : Φ₁V.symm q ∈ Ω₁ := hΦ₁src' ▸ Φ₁V.toPartialEquiv.map_target hq1
    have hw2 : Φ₂V.symm q ∈ Ω₂ := hΦ₂src' ▸ Φ₂V.toPartialEquiv.map_target hq2
    exact Set.disjoint_left.mp oh.disjoint_graphs
      (show ιV q ∈ g.Ψ '' Ω₁_full from ⟨Φ₁V.symm q, hΩ₁_sub hw1, by rw [← hΦ₁eq _ hw1]; exact congrArg ιV (Φ₁V.toPartialEquiv.right_inv hq1)⟩)
      (show ιV q ∈ oh.Ψ₂ '' Ω₂_full from ⟨Φ₂V.symm q, hΩ₂_sub hw2, by rw [← hΦ₂eq _ hw2]; exact congrArg ιV (Φ₂V.toPartialEquiv.right_inv hq2)⟩)
  have hdisj_graphs' : Disjoint (g.Ψ '' Ω₁) (oh.Ψ₂ '' Ω₂) :=
    oh.disjoint_graphs.mono (image_mono hΩ₁_sub) (image_mono hΩ₂_sub)
  have hopen_img1 : ∀ W : Set ℂ, IsOpen W → W ⊆ Ω₁ → IsOpen (Φ₁V '' W) :=
    fun W hWo hWsub => Φ₁V.toOpenPartialHomeomorph.isOpen_image_of_subset_source hWo (hΦ₁src ▸ hWsub)
  have hopen_img2 : ∀ W : Set ℂ, IsOpen W → W ⊆ Ω₂ → IsOpen (Φ₂V '' W) :=
    fun W hWo hWsub => Φ₂V.toOpenPartialHomeomorph.isOpen_image_of_subset_source hWo (hΦ₂src ▸ hWsub)
  have hslope1 : ∀ z ∈ Ω₁, ‖utsMgSlope g.u z‖ ≤ 1 := fun z hz => by
    rw [uts_mg_slope_norm]
    have hsq : ‖utsMgGrad g.u z‖ ^ 2 ≤ (ε * Real.exp z.re) ^ 2 := by
      rw [uts_mg_grad_norm_sq, mul_pow, ← Real.exp_nat_mul]
      simpa [show (2 : ℕ) * z.re = 2 * z.re by ring] using g.mg.gradient z (hΩ₁_sub hz)
    have hgn := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    calc Real.exp (-z.re) * ‖utsMgGrad g.u z‖
        ≤ Real.exp (-z.re) * (ε * Real.exp z.re) := mul_le_mul_of_nonneg_left hgn (Real.exp_pos _).le
      _ = ε * (Real.exp (-z.re) * Real.exp z.re) := by ring
      _ = ε := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ 1 := by linarith only [hε1000]
  have hslope2 : ∀ z ∈ Ω₂, ‖utsMgSlope oh.u₂ z‖ ≤ 1 := fun z hz => by
    rw [uts_mg_slope_norm]
    have hsq : ‖utsMgGrad oh.u₂ z‖ ^ 2 ≤ ((1 / 1000 : ℝ) * Real.exp z.re) ^ 2 := by
      rw [uts_mg_grad_norm_sq, mul_pow, ← Real.exp_nat_mul]
      simpa [show (2 : ℕ) * z.re = 2 * z.re by ring] using oh.mg₂.gradient z (hΩ₂_sub hz)
    have hgn := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    calc Real.exp (-z.re) * ‖utsMgGrad oh.u₂ z‖
        ≤ Real.exp (-z.re) * ((1 / 1000 : ℝ) * Real.exp z.re) := mul_le_mul_of_nonneg_left hgn (Real.exp_pos _).le
      _ = (1 / 1000 : ℝ) * (Real.exp (-z.re) * Real.exp z.re) := by ring
      _ = 1 / 1000 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ 1 := by norm_num
  -- Step 2: `Ann`, `U_w`, `χ_raw`, `χ`, `T_open`.
  let Ann : Set V₀ := {q : V₀ | ENNReal.ofReal r_in < riemannianEDistOf g_m yV q ∧
      riemannianEDistOf g_m yV q < ENNReal.ofReal (2 * t)}
  have hAnn_open : IsOpen Ann := (hopen_out r_in hRin_pos.le).inter (hopen_ball (2 * t) (by positivity) (by linarith only [ht_pos]))
  let U_w : Set V₀ := pstarPolarWedge g_m yV θ₁ θ₂ (2 * t) ∩ Ann
  have hUw_open : IsOpen U_w := hW2t_open.inter hAnn_open
  let χ_raw : V₀ → ℝ := pstarWedgeChiRaw U_w Φ₁V Φ₂V g.α oh.α₂ N P_bot₁ P_top₁ P_bot₂ P_top₂
  let χ : V₀ → ℝ := fun q => η_rad q * χ_raw q
  have hχraw_bd : ∀ q, 0 ≤ χ_raw q ∧ χ_raw q ≤ 1 := fun q => by
    dsimp only [χ_raw, pstarWedgeChiRaw]; split_ifs
    all_goals first | (norm_num; done) | exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hχ_bd : ∀ q, 0 ≤ χ q ∧ χ q ≤ 1 := fun q =>
    ⟨mul_nonneg (hη_bd q).1 (hχraw_bd q).1, by nlinarith only [hη_bd q, hχraw_bd q]⟩
  let Q1b_T : Set ℂ := {w : ℂ | Real.log (4 * lam * R₀) < w.re ∧ w.re < Real.log (2 * t) ∧ g.α + 2 * Real.pi - 1 < w.im ∧ w.im < g.α + 3 * Real.pi + 2}
  let Q1t_T : Set ℂ := {w : ℂ | Real.log (4 * lam * R₀) < w.re ∧ w.re < Real.log (2 * t) ∧ g.α + 2 * Real.pi * (N : ℝ) - 3 * Real.pi - 2 < w.im ∧ w.im < g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ) + 1}
  let Q2b_T : Set ℂ := {w : ℂ | Real.log (4 * lam * R₀) < w.re ∧ w.re < Real.log (2 * t) ∧ oh.α₂ + 2 * Real.pi - 1 < w.im ∧ w.im < oh.α₂ + 3 * Real.pi + 2}
  let Q2t_T : Set ℂ := {w : ℂ | Real.log (4 * lam * R₀) < w.re ∧ w.re < Real.log (2 * t) ∧ oh.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - 3 * Real.pi - 2 < w.im ∧ w.im < oh.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ) + 1}
  have hQ1b_sub : Q1b_T ⊆ Ω₁ := fun w hw => ⟨hlog_lo_lt.trans hw.1, hw.2.1.trans hlog_hi_lt, by linarith only [hw.2.2.1, hpi3], by nlinarith only [hw.2.2.2, hN, utsGrowthSheets_gt_ten, hpi3]⟩
  have hQ1t_sub : Q1t_T ⊆ Ω₁ := fun w hw => ⟨hlog_lo_lt.trans hw.1, hw.2.1.trans hlog_hi_lt, by nlinarith only [hw.2.2.1, hN, utsGrowthSheets_gt_ten, hpi3], by linarith only [hw.2.2.2, hN1_eq, hpi3]⟩
  have hQ2b_sub : Q2b_T ⊆ Ω₂ := fun w hw => ⟨hlog_lo_lt.trans hw.1, hw.2.1.trans hlog_hi_lt, by linarith only [hw.2.2.1, hpi3], by nlinarith only [hw.2.2.2, hN20, hpi3]⟩
  have hQ2t_sub : Q2t_T ⊆ Ω₂ := fun w hw => ⟨hlog_lo_lt.trans hw.1, hw.2.1.trans hlog_hi_lt, by nlinarith only [hw.2.2.1, hN20, hpi3], by linarith only [hw.2.2.2, hN3_eq, hpi3]⟩
  let Ann_t : Set V₀ := {q : V₀ | ENNReal.ofReal r_in < riemannianEDistOf g_m yV q ∧
      riemannianEDistOf g_m yV q < ENNReal.ofReal t}
  have hAnnt_open : IsOpen Ann_t := (hopen_out r_in hRin_pos.le).inter (hopen_ball t ht_pos (by linarith only [ht_pos]))
  let T_open : Set V₀ := Ann_t ∩ (ιV ⁻¹' oh.SigmaMinus ∪
    (if P_bot₁ then Φ₁V '' Q1b_T else ∅) ∪ (if P_top₁ then Φ₁V '' Q1t_T else ∅) ∪
    (if P_bot₂ then Φ₂V '' Q2b_T else ∅) ∪ (if P_top₂ then Φ₂V '' Q2t_T else ∅))
  have hT_open : IsOpen T_open := by
    refine hAnnt_open.inter ((((oh.open_SigmaMinus.preimage hιV_cont).union ?_).union ?_).union ?_ |>.union ?_)
    · split_ifs; exact hopen_img1 Q1b_T (pstar_open_rect _ _ _ _) hQ1b_sub; exact isOpen_empty
    · split_ifs; exact hopen_img1 Q1t_T (pstar_open_rect _ _ _ _) hQ1t_sub; exact isOpen_empty
    · split_ifs; exact hopen_img2 Q2b_T (pstar_open_rect _ _ _ _) hQ2b_sub; exact isOpen_empty
    · split_ifs; exact hopen_img2 Q2t_T (pstar_open_rect _ _ _ _) hQ2t_sub; exact isOpen_empty
  have hT_spec : ∀ q ∈ T_open, ENNReal.ofReal r_in < riemannianEDistOf g_m yV q ∧
      riemannianEDistOf g_m yV q < ENNReal.ofReal t ∧
      (ιV q ∈ oh.SigmaMinus ∨
        (P_bot₁ ∧ ∃ w : ℂ, Real.log (4 * lam * R₀) < w.re ∧ w.re < Real.log (2 * t) ∧ g.α + 2 * Real.pi - 1 < w.im ∧ w.im < g.α + 3 * Real.pi + 2 ∧ ιV q = g.Ψ w) ∨
        (P_top₁ ∧ ∃ w : ℂ, Real.log (4 * lam * R₀) < w.re ∧ w.re < Real.log (2 * t) ∧ g.α + 2 * Real.pi * (N : ℝ) - 3 * Real.pi - 2 < w.im ∧ w.im < g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ) + 1 ∧ ιV q = g.Ψ w) ∨
        (P_bot₂ ∧ ∃ w : ℂ, Real.log (4 * lam * R₀) < w.re ∧ w.re < Real.log (2 * t) ∧ oh.α₂ + 2 * Real.pi - 1 < w.im ∧ w.im < oh.α₂ + 3 * Real.pi + 2 ∧ ιV q = oh.Ψ₂ w) ∨
        (P_top₂ ∧ ∃ w : ℂ, Real.log (4 * lam * R₀) < w.re ∧ w.re < Real.log (2 * t) ∧ oh.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - 3 * Real.pi - 2 < w.im ∧ w.im < oh.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ) + 1 ∧ ιV q = oh.Ψ₂ w)) := by
    rintro q ⟨hqAnn, (((hS | h1b) | h1t) | h2b) | h2t⟩
    · exact ⟨hqAnn.1, hqAnn.2, Or.inl hS⟩
    · split_ifs at h1b with hP
      · obtain ⟨w, hw, rfl⟩ := h1b; exact ⟨hqAnn.1, hqAnn.2, Or.inr (Or.inl ⟨hP, w, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2, hΦ₁eq w (hQ1b_sub hw)⟩)⟩
      · exact False.elim h1b
    · split_ifs at h1t with hP
      · obtain ⟨w, hw, rfl⟩ := h1t; exact ⟨hqAnn.1, hqAnn.2, Or.inr (Or.inr (Or.inl ⟨hP, w, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2, hΦ₁eq w (hQ1t_sub hw)⟩))⟩
      · exact False.elim h1t
    · split_ifs at h2b with hP
      · obtain ⟨w, hw, rfl⟩ := h2b; exact ⟨hqAnn.1, hqAnn.2, Or.inr (Or.inr (Or.inr (Or.inl ⟨hP, w, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2, hΦ₂eq w (hQ2b_sub hw)⟩)))⟩
      · exact False.elim h2b
    · split_ifs at h2t with hP
      · obtain ⟨w, hw, rfl⟩ := h2t; exact ⟨hqAnn.1, hqAnn.2, Or.inr (Or.inr (Or.inr (Or.inr ⟨hP, w, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2, hΦ₂eq w (hQ2t_sub hw)⟩)))⟩
      · exact False.elim h2t
  -- Step 3: Key properties of `χ_raw`.
  have hχraw_one_on_S : ∀ q ∈ U_w, ιV q ∈ oh.SigmaMinus → χ_raw q = 1 := by
    intro q hq hqS
    dsimp only [χ_raw, pstarWedgeChiRaw]; simp only [not_not.mpr hq, ↓reduceIte]
    by_cases h1 : q ∈ Φ₁V.target
    · simp only [h1, ↓reduceIte]
      exact pstar_wedge_sheet_one_on_S oh.open_SigmaMinus oh.disjoint_E_SigmaMinus ιV hN4 hmid₁_m.1 hmid₁_m.2
        Φ₁V hΦ₁src hΦ₁eq (g.mg.continuous.mono hΩ₁_sub)
        (fun w hw ha hb => oh.graph_sub_E w ⟨(hΩ₁_sub hw).1, (hΩ₁_sub hw).2.1, ha, by linarith only [hb, hN2_eq]⟩)
        hdich_bot₁ hdich_top₁ h1 hqS
    · simp only [h1, ↓reduceIte]
      by_cases h2 : q ∈ Φ₂V.target
      · simp only [h2, ↓reduceIte]
        have hN3_sub : N - 2 - 1 = N - 3 := by omega
        exact pstar_wedge_sheet_one_on_S oh.open_SigmaMinus oh.disjoint_E_SigmaMinus ιV hN2_ge4 hmid₂_m.1 hmid₂_m.2
          Φ₂V hΦ₂src hΦ₂eq (oh.mg₂.continuous.mono hΩ₂_sub)
          (fun w hw ha hb => oh.graph₂_sub_E w ⟨(hΩ₂_sub hw).1, (hΩ₂_sub hw).2.1, ha, by rw [hN3_sub] at hb; linarith only [hb, hN4_eq]⟩)
          hdich_bot₂ (by rwa [hN3_sub]) h2 hqS
      · simp only [h2, ↓reduceIte]
  obtain ⟨hχraw_zero_outside, hnot_tgt_S, hre_of_notS1, hre_of_notS2⟩ :=
    pstar_wedge_chi_zero_and_re g_m ιV hιV_inj yV hRin_pos ht_pos hlog_lo_lt hlog_hi_lt hmid₁_m hmid₂_m
      hnorm3 hW2t_opp_open hW2t_disj_opp hu₁ hu₂ hL₁_ge hL₂_ge ha₄_1_lt ha₄_2_lt hcover_rays
      hw₁_out hw₂_out hφ₁_bd hφ₂_bd Φ₁V Φ₂V hΦ₁src' hΦ₂src' hΦ₁eq hΦ₂eq hdisj_tgt hdisj_graphs'
      (g.injOn.mono hΩ₁_sub) (oh.injOn₂.mono hΩ₂_sub) hcontain
  have hsheet1 := fun (q : V₀) (hqU : q ∈ U_w) (h1 : q ∈ Φ₁V.target) =>
    pstar_wedge_chi_raw_sheet_props g_m hUw_open Φ₁V hΦ₁src' hΦ₁pb' hslope1 hmid₁_m.1 hmid₁_m.2
      (χ_raw := χ_raw) (P_bot := P_bot₁) (P_top := P_top₁)
      (fun x hxU hx1 => by
        dsimp only [χ_raw, pstarWedgeChiRaw]
        simp only [hxU, not_true_eq_false, ↓reduceIte, hx1]) hqU h1
  have hsheet2 := fun (q : V₀) (hqU : q ∈ U_w) (h2 : q ∈ Φ₂V.target) =>
    pstar_wedge_chi_raw_sheet_props g_m hUw_open Φ₂V hΦ₂src' hΦ₂pb' hslope2 hmid₂_m.1 hmid₂_m.2
      (χ_raw := χ_raw) (P_bot := P_bot₂) (P_top := P_top₂)
      (fun x hxU hx2 => by
        dsimp only [χ_raw, pstarWedgeChiRaw]
        have hx1 : x ∉ Φ₁V.target := Set.disjoint_right.mp hdisj_tgt hx2
        simp only [hxU, not_true_eq_false, ↓reduceIte, hx1, hx2]) hqU h2
  -- Step 4: Smoothness of `χ_raw` on `Ann` → global `ContMDiff ∞ χ`.
  have hχraw_sm_Ann : ∀ q ∈ Ann, ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ χ_raw q := by
    intro q hqAnn
    by_cases hqU : q ∈ U_w
    · by_cases h1 : q ∈ Φ₁V.target
      · exact (hsheet1 q hqU h1).1
      · by_cases h2 : q ∈ Φ₂V.target
        · exact (hsheet2 q hqU h2).1
        · have hev : χ_raw =ᶠ[𝓝 q] fun _ => (1 : ℝ) :=
            Filter.eventually_of_mem ((hUw_open.inter (oh.open_SigmaMinus.preimage hιV_cont)).mem_nhds
              ⟨hqU, hnot_tgt_S q hqU h1 h2⟩) fun x hx => hχraw_one_on_S x hx.1 hx.2
          exact contMDiffAt_const.congr_of_eventuallyEq hev
    · exact contMDiffAt_const.congr_of_eventuallyEq (hχraw_zero_outside q hqAnn hqU)
  have hχ_sm : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ χ := by
    intro q
    by_cases hqAnn : q ∈ Ann
    · exact (((hη_sm q).contMDiffAt Filter.univ_mem).mul (hχraw_sm_Ann q hqAnn)).contMDiffWithinAt
    · have hcase : riemannianEDistOf g_m yV q < ENNReal.ofReal (r_in + s) ∨
          ENNReal.ofReal (3 * t / 2 + s) < riemannianEDistOf g_m yV q := by
        rcases lt_or_ge (riemannianEDistOf g_m yV q) (ENNReal.ofReal (r_in + s)) with hlo | hge
        · exact Or.inl hlo
        · right
          have hhi : ENNReal.ofReal (2 * t) ≤ riemannianEDistOf g_m yV q := by
            by_contra hlt; push Not at hlt
            exact hqAnn ⟨((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith only [hs])).trans_le hge, hlt⟩
          exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith only [h8rin_le_t, hrin_4s, hs])).trans_le hhi
      have hev0 : χ =ᶠ[𝓝 q] fun _ => (0 : ℝ) := by
        rcases hcase with hlo | hhi
        · filter_upwards [(hopen_ball (r_in + s) (by positivity) (by linarith only [h8rin_le_t, hrin_4s, hs])).mem_nhds hlo] with x hx
          dsimp only [χ, η_rad]; rw [hη_zero_lo x hx.le, zero_mul]
        · filter_upwards [(hopen_out (3 * t / 2 + s) (by positivity)).mem_nhds hhi] with x hx
          dsimp only [χ, η_rad]; rw [hη_zero_hi x hx.le, zero_mul]
      exact (contMDiffAt_const.congr_of_eventuallyEq hev0).contMDiffWithinAt
  -- Step 5: `tsupport χ` containment in `W_t ∩ T_open`.
  have htsupp_sub : {q : V₀ | ENNReal.ofReal r_in_pw < riemannianEDistOf g_m yV q ∧
        riemannianEDistOf g_m yV q < ENNReal.ofReal t} ∩ tsupport χ ⊆
      pstarPolarWedge g_m yV θ₁ θ₂ t ∩ T_open := by
    rintro q ⟨⟨hq1, hq2⟩, hts⟩
    have hqAnn : q ∈ Ann := ⟨((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith only [hs])).trans hq1,
      hq2.trans ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith only [ht_pos]))⟩
    have hts_raw : q ∈ tsupport χ_raw := by
      by_contra hnot
      exact (notMem_tsupport_iff_eventuallyEq.mpr (by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnot] with x hx
        simp only [χ, Pi.zero_apply] at hx ⊢; rw [hx, mul_zero])) hts
    have hqU : q ∈ U_w := by
      by_contra hnotU; exact (notMem_tsupport_iff_eventuallyEq.mpr (hχraw_zero_outside q hqAnn hnotU)) hts_raw
    have hqWt : q ∈ pstarPolarWedge g_m yV θ₁ θ₂ t := by
      obtain ⟨z, hzW, hzeq⟩ := hqU.1
      have hz3 : z ∈ ball (0 : ℂ) (3 * t) := ball_subset_ball (by linarith only [ht_pos]) (pstarPolarWedgePlane_subset_ball _ _ _ hzW)
      have hz_lt : ‖z‖ < t := (ENNReal.ofReal_lt_ofReal_iff ht_pos).mp (by rw [← hnorm3.distance z hz3, hzeq]; exact hq2)
      obtain ⟨ρ, ⟨hρ0, _⟩, a, ha, rfl⟩ := hzW
      rw [polarCartesian_parameter_norm hρ0.le a] at hz_lt
      exact ⟨polarCartesian (polarParameterCLM (ρ, a)), ⟨ρ, ⟨hρ0, hz_lt⟩, a, ha, rfl⟩, hzeq⟩
    refine ⟨hqWt, ⟨hqAnn.1, hq2⟩, ?_⟩
    by_cases hqS : ιV q ∈ oh.SigmaMinus
    · exact Or.inl (Or.inl (Or.inl (Or.inl hqS)))
    · by_cases h1 : q ∈ Φ₁V.target
      · have hre := hre_of_notS1 q hqU h1 hqS
        have hprops := (hsheet1 q hqU h1).2.1 hts_raw
        set w := Φ₁V.symm q
        have hw1 : w ∈ Ω₁ := hΦ₁src' ▸ Φ₁V.toPartialEquiv.map_target h1
        have hq_eq : ιV q = g.Ψ w := by rw [← hΦ₁eq w hw1]; exact congrArg ιV (Φ₁V.toPartialEquiv.right_inv h1).symm
        rcases hprops with ⟨hPb, hlt⟩ | ⟨hPt, hgt⟩
        · have hge : g.α + 2 * Real.pi ≤ w.im := by
            by_contra hlt2; push Not at hlt2
            exact hqS (hq_eq ▸ hPb w ⟨hw1.1, hw1.2.1, hw1.2.2.1, by simp only [Nat.cast_one, mul_one]; exact hlt2⟩)
          exact Or.inl (Or.inl (Or.inl (Or.inr (by simp only [hPb, ↓reduceIte]; exact ⟨w, ⟨hre.1, hre.2, by linarith only [hge], hlt⟩, Φ₁V.toPartialEquiv.right_inv h1⟩))))
        · have hle : w.im ≤ g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ) := by
            by_contra hgt2; push Not at hgt2
            exact hqS (hq_eq ▸ hPt w ⟨hw1.1, hw1.2.1, hgt2, by simp only [Nat.cast_one, mul_one]; linarith only [hw1.2.2.2, hN1_eq]⟩)
          exact Or.inl (Or.inl (Or.inr (by simp only [hPt, ↓reduceIte]; exact ⟨w, ⟨hre.1, hre.2, hgt, by linarith only [hle]⟩, Φ₁V.toPartialEquiv.right_inv h1⟩)))
      · by_cases h2 : q ∈ Φ₂V.target
        · have hre := hre_of_notS2 q hqU h2 hqS
          have hprops := (hsheet2 q hqU h2).2.1 hts_raw
          set w := Φ₂V.symm q
          have hw2 : w ∈ Ω₂ := hΦ₂src' ▸ Φ₂V.toPartialEquiv.map_target h2
          have hq_eq : ιV q = oh.Ψ₂ w := by rw [← hΦ₂eq w hw2]; exact congrArg ιV (Φ₂V.toPartialEquiv.right_inv h2).symm
          rcases hprops with ⟨hPb, hlt⟩ | ⟨hPt, hgt⟩
          · have hge : oh.α₂ + 2 * Real.pi ≤ w.im := by
              by_contra hlt2; push Not at hlt2
              exact hqS (hq_eq ▸ hPb w ⟨hw2.1, hw2.2.1, hw2.2.2.1, by simp only [Nat.cast_one, mul_one]; exact hlt2⟩)
            exact Or.inl (Or.inr (by simp only [hPb, ↓reduceIte]; exact ⟨w, ⟨hre.1, hre.2, by linarith only [hge], hlt⟩, Φ₂V.toPartialEquiv.right_inv h2⟩))
          · have hle : w.im ≤ oh.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ) := by
              by_contra hgt2; push Not at hgt2
              exact hqS (hq_eq ▸ hPt w ⟨hw2.1, hw2.2.1, hgt2, by simp only [Nat.cast_one, mul_one]; linarith only [hw2.2.2.2, hN3_eq]⟩)
            exact Or.inr (by simp only [hPt, ↓reduceIte]; exact ⟨w, ⟨hre.1, hre.2, hgt, by linarith only [hle]⟩, Φ₂V.toPartialEquiv.right_inv h2⟩)
        · exact absurd (hnot_tgt_S q hqU h1 h2) hqS
  -- Step 6: Energy integral bound via `pstar_wedge_chi_energy_bound`.
  obtain ⟨hint_Bt, henergy⟩ := pstar_wedge_chi_energy_bound V₀_homeo g_m ιV yV hιV_cont hSmV hIsoV hRegV hMinV
    hs hrin_4s h8rin_le_t hN hN20 hCA_nn hlog_order hlog_span_le hlog_pad_lo hlog_pad_hi
    (hCompV yV ht_pos.le (by rw [hιV_y]; linarith only [h9t_lt_Rloc, hRloc_ball, ht_pos])) hcomp9 hA_in
    oh.open_SigmaMinus oh.disjoint_E_SigmaMinus hUw_open Φ₁V Φ₂V hΦ₁src' hΦ₂src' hΦ₁eq hΦ₂eq
    hdisj_tgt (fun z hz => g.mg.smooth z (hΩ₁_sub hz)) (fun z hz => oh.mg₂.smooth z (hΩ₂_sub hz))
    hslope1 hslope2 hΦ₁pb' hΦ₂pb' hΦ₁dens' hΦ₂dens'
    (fun w hw ha hb => oh.graph_sub_E w ⟨(hΩ₁_sub hw).1, (hΩ₁_sub hw).2.1, ha, by linarith only [hb, hN1_eq, hN2_eq]⟩)
    (fun w hw ha hb => oh.graph₂_sub_E w ⟨(hΩ₂_sub hw).1, (hΩ₂_sub hw).2.1, ha, by linarith only [hb, hN3_eq, hN4_eq]⟩)
    hmid₁_m hmid₂_m hη_sm hη_bd hη_zero_lo hη_grad_le hη_grad_zero hχ_sm
    (fun q h1 h2 => hχraw_sm_Ann q ⟨h1, h2⟩) hχraw_one_on_S (fun q h1 h2 hU => hχraw_zero_outside q ⟨h1, h2⟩ hU)
    hnot_tgt_S hre_of_notS1 hre_of_notS2
  -- Step 7: Curvature `lintegral` bound via `pstar_wedge_chi_curv_bound`.
  have hcurv_bd := pstar_wedge_chi_curv_bound g_m ιV hιV_inj yV hSmV hIsoV hRegV hMinV hCurvV
    hs hRin_pos ht_pos hN hN20 hlog_order hlog_span_le hlog_lo_lt hlog_hi_lt hlog_pad_lo hlog_pad_hi
    hmid₁_m hmid₂_m hnorm3 hφ₁_bd hφ₂_bd Φ₁V Φ₂V hΦ₁src' hΦ₂src' hΦ₁eq hΦ₂eq
    (fun z hz => g.mg.smooth z (hΩ₁_sub hz)) (fun z hz => oh.mg₂.smooth z (hΩ₂_sub hz))
    hslope1 hslope2 hΦ₁dens' hΦ₂dens'
    (fun w hw => (g.mg.curvature w (hΩ₁_sub hw)).trans (by linarith only [hε1000]))
    (fun w hw => (oh.mg₂.curvature w (hΩ₂_sub hw)).trans (by norm_num))
    hη_one hχraw_one_on_S hcontain
  exact ⟨T_open, χ, hT_open, hT_spec, hχ_sm, hχ_bd, htsupp_sub, hint_Bt, henergy, hcurv_bd⟩

end PStarSurfaceWedgeChi
end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.pstar_surface_wedge_lateral_cutoff
