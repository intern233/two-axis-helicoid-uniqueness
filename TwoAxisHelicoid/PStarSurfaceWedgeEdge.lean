import TwoAxisHelicoid.PStarSurfaceWedgeEdgeProps
import TwoAxisHelicoid.PStarSurfaceWedgeFrontier

/-!
# Surface Bridge Module 3B-4B: Edge Collar & `pstar_surface_lemma_D` Hypothesis Assembly

Given the open wedge domain `T_open ⊆ V₀` from `pstar_surface_wedge_lateral_cutoff`, constructs
`(S_cl, S_int, K_edge, K_comp)` on `V₀` and proves EVERY geometric, topological, properness,
curvature, and dyadic-band edge-cover hypothesis required by `pstar_surface_lemma_D`, with
uniform patch count `pstarWedgeEdgeCoverCount N ε C₁ C₁bar` depending ONLY on `(N, ε, C₁, C₁bar)`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
section PStarSurfaceWedgeEdge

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

/-- Single shared wrapper around `pstar_surface_log_graph_partialDiffeomorph` returning
`ContinuousOn Ψ Ω` and `∀ W, IsOpen W → W ⊆ Ω → IsOpen (Ψ '' W)`. -/
private theorem pstar_log_graph_cont_and_open
    {N₀ : Type*} [TopologicalSpace N₀] [T2Space N₀] [ChartedSpace ℂ N₀] [IsManifold 𝓘(ℝ,ℂ) ∞ N₀]
    (g_N : SmoothRiemannianMetric 𝓘(ℝ,ℂ) N₀) {Y_N : N₀ → Fin 3 → ℝ}
    (hEmb : IsEmbedding Y_N) (hSm : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y_N)
    (hIso : ∀ (q : N₀) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y_N) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y_N) q w⟫ = g_N.inner q v w)
    (hReg : ∀ q : N₀, RegularImmersionChart Y_N (chartAt ℂ q))
    (y₀ : N₀) {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} (horth : ∀ a b, T a ⬝ᵥ T b = a ⬝ᵥ b)
    {Ψ : ℂ → N₀} {u : ℂ → ℝ} {Ω : Set ℂ} (hΩo : IsOpen Ω) (hinj : InjOn Ψ Ω)
    (hsm : ∀ w ∈ Ω, ContDiffAt ℝ ∞ u w)
    (hgr : ∀ w ∈ Ω, T (Y_N (Ψ w) - Y_N y₀) = logarithmicGraph u w) :
    ContinuousOn Ψ Ω ∧ ∀ W : Set ℂ, IsOpen W → W ⊆ Ω → IsOpen (Ψ '' W) := by
  obtain ⟨Φ, hcoe, hsrc, -, -, -⟩ := pstar_surface_log_graph_partialDiffeomorph
    g_N hEmb hSm hIso hReg y₀ horth hΩo hinj hsm hgr
  refine ⟨by rw [← hcoe, ← hsrc]; exact Φ.contMDiffOn_toFun.continuousOn, fun W hWo hWsub => ?_⟩
  rw [← hcoe]; exact Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source hWo (hsrc ▸ hWsub)

/-- Proves `hball1_in`, `hball2_in`, `hT_no_band1`, `hT_no_band2`, and `hT_sub_Sint` in a small
local context free of `PartialDiffeomorph` and cover bindings. -/
private theorem pstar_edge_T_bands_and_sub
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀)
    {y : M} {s R_loc t : ℝ} {N : ℕ} {ε C₁ C₂ C₃ : ℝ}
    (hN : 2 * utsGrowthSheets + 24 ≤ (N : ℝ)) (hN4 : 4 ≤ N) (hN20 : (20 : ℝ) ≤ ((N - 2 : ℕ) : ℝ))
    (hs : 0 < s) (ht_pos : 0 < t) (hC₂ : 8 ≤ C₂)
    (hRloc_pos : 0 < R_loc) (h512_Rloc : 512 * C₂ * t < R_loc)
    (g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃)
    (oh : ThinSlabOtherHalfData d g)
    {V₀ : Type} [TopologicalSpace V₀] [T2Space V₀] [ChartedSpace ℂ V₀] [IsManifold 𝓘(ℝ,ℂ) ∞ V₀]
    (g_m : SmoothRiemannianMetric 𝓘(ℝ,ℂ) V₀)
    (ιV : V₀ → M) (yV : V₀) (hιV_y : ιV yV = y) (hιV_inj : Function.Injective ιV)
    (hSmV : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ (Y ∘ ιV))
    (hIsoV : ∀ (q : V₀) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ (Y ∘ ιV)) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ (Y ∘ ιV)) q w⟫ =
      g_m.inner q v w)
    (Ψ₁V Ψ₂V : ℂ → V₀)
    (hΨ₁V_eq : ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N, ιV (Ψ₁V w) = g.Ψ w)
    (hΨ₂V_eq : ∀ w ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) oh.α₂ (N - 2), ιV (Ψ₂V w) = oh.Ψ₂ w)
    {T_open : Set V₀}
    (hT_spec : ∀ q ∈ T_open,
      ENNReal.ofReal (pstarWedgeRin N ε C₁ * s) < riemannianEDistOf g_m yV q ∧
      riemannianEDistOf g_m yV q < ENNReal.ofReal t ∧
      (ιV q ∈ oh.SigmaMinus ∨
        ((∀ w ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) g.α 1, g.Ψ w ∈ oh.SigmaMinus) ∧
          ∃ w : ℂ, Real.log (4 * pstarWedgeLam N ε * (pstarWedgeR0Fac * s)) < w.re ∧ w.re < Real.log (2 * t) ∧
            g.α + 2 * Real.pi - 1 < w.im ∧ w.im < g.α + 3 * Real.pi + 2 ∧ ιV q = g.Ψ w) ∨
        ((∀ w ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) (g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ)) 1, g.Ψ w ∈ oh.SigmaMinus) ∧
          ∃ w : ℂ, Real.log (4 * pstarWedgeLam N ε * (pstarWedgeR0Fac * s)) < w.re ∧ w.re < Real.log (2 * t) ∧
            g.α + 2 * Real.pi * (N : ℝ) - 3 * Real.pi - 2 < w.im ∧ w.im < g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ) + 1 ∧ ιV q = g.Ψ w) ∨
        ((∀ w ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) oh.α₂ 1, oh.Ψ₂ w ∈ oh.SigmaMinus) ∧
          ∃ w : ℂ, Real.log (4 * pstarWedgeLam N ε * (pstarWedgeR0Fac * s)) < w.re ∧ w.re < Real.log (2 * t) ∧
            oh.α₂ + 2 * Real.pi - 1 < w.im ∧ w.im < oh.α₂ + 3 * Real.pi + 2 ∧ ιV q = oh.Ψ₂ w) ∨
        ((∀ w ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) (oh.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ)) 1, oh.Ψ₂ w ∈ oh.SigmaMinus) ∧
          ∃ w : ℂ, Real.log (4 * pstarWedgeLam N ε * (pstarWedgeR0Fac * s)) < w.re ∧ w.re < Real.log (2 * t) ∧
            oh.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - 3 * Real.pi - 2 < w.im ∧
            w.im < oh.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ) + 1 ∧ ιV q = oh.Ψ₂ w))) :
    let r_in := pstarWedgeRin N ε C₁ * s
    let P_bot₁ : Prop := ∀ w ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) g.α 1, g.Ψ w ∈ oh.SigmaMinus
    let P_top₁ : Prop := ∀ w ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) (g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ)) 1, g.Ψ w ∈ oh.SigmaMinus
    let P_bot₂ : Prop := ∀ w ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) oh.α₂ 1, oh.Ψ₂ w ∈ oh.SigmaMinus
    let P_top₂ : Prop := ∀ w ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) (oh.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ)) 1, oh.Ψ₂ w ∈ oh.SigmaMinus
    let B_core : Set V₀ := {q : V₀ | riemannianEDistOf g_m yV q < ENNReal.ofReal (r_in / 2)}
    let U_S : Set V₀ := {q : V₀ | ιV q ∈ oh.SigmaMinus ∧ dist (coordinateToEuclidean (Y (ιV q))) (coordinateToEuclidean (Y y)) < 6 * t}
    let F1b : Set V₀ := if P_bot₁ then Ψ₁V '' {w : ℂ | Real.log (32 * s) < w.re ∧ w.re < Real.log (6 * t) ∧ g.α + Real.pi < w.im ∧ w.im < g.α + 6 * Real.pi} else ∅
    let F1t : Set V₀ := if P_top₁ then Ψ₁V '' {w : ℂ | Real.log (32 * s) < w.re ∧ w.re < Real.log (6 * t) ∧ g.α + 2 * Real.pi * (N : ℝ) - 6 * Real.pi < w.im ∧ w.im < g.α + 2 * Real.pi * (N : ℝ) - Real.pi} else ∅
    let F2b : Set V₀ := if P_bot₂ then Ψ₂V '' {w : ℂ | Real.log (32 * s) < w.re ∧ w.re < Real.log (6 * t) ∧ oh.α₂ + Real.pi < w.im ∧ w.im < oh.α₂ + 6 * Real.pi} else ∅
    let F2t : Set V₀ := if P_top₂ then Ψ₂V '' {w : ℂ | Real.log (32 * s) < w.re ∧ w.re < Real.log (6 * t) ∧ oh.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - 6 * Real.pi < w.im ∧ w.im < oh.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi} else ∅
    let S_int : Set V₀ := B_core ∪ U_S ∪ F1b ∪ F1t ∪ F2b ∪ F2t
    (∀ w_p : ℂ, Real.log (4 * s) ≤ w_p.re → w_p.re ≤ Real.log (6 * t) →
      g.α + 5 * Real.pi ≤ w_p.im → w_p.im ≤ g.α + 2 * Real.pi * (N : ℝ) - 5 * Real.pi →
      ∀ w : ℂ, ‖w - w_p‖ < 3 / 2 → w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N) ∧
    (∀ w_p : ℂ, Real.log (4 * s) ≤ w_p.re → w_p.re ≤ Real.log (6 * t) →
      oh.α₂ + 5 * Real.pi ≤ w_p.im → w_p.im ≤ oh.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - 5 * Real.pi →
      ∀ w : ℂ, ‖w - w_p‖ < 3 / 2 → w ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) oh.α₂ (N - 2)) ∧
    (∀ q ∈ T_open, ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N, q = Ψ₁V w →
      ¬(g.α + 3 * Real.pi + 2 < w.im ∧ w.im < g.α + 2 * Real.pi * (N : ℝ) - 3 * Real.pi - 2)) ∧
    (∀ q ∈ T_open, ∀ w ∈ almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) oh.α₂ (N - 2), q = Ψ₂V w →
      ¬(oh.α₂ + 3 * Real.pi + 2 < w.im ∧ w.im < oh.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - 3 * Real.pi - 2)) ∧
    T_open ⊆ S_int := by
  intro r_in P_bot₁ P_top₁ P_bot₂ P_top₂ B_core U_S F1b F1t F2b F2t S_int
  have hpi := Real.pi_pos
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have hlam32 : 32 ≤ pstarWedgeLam N ε := pstarWedgeLam_ge_32 N ε
  have hR₀Fac_gt : 1 < pstarWedgeR0Fac := pstarWedgeR0Fac_gt_one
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
  have hexp_32_lt5 : Real.exp (3 / 2 : ℝ) < 5 := by
    have h1 : Real.exp 1 < 2.72 := by linarith only [Real.exp_one_lt_d9]
    have hsq1 : Real.exp 1 ^ 2 < 2.72 ^ 2 := by nlinarith only [h1, Real.exp_pos (1 : ℝ)]
    have hcu : Real.exp 1 ^ 3 = Real.exp 1 ^ 2 * Real.exp 1 := by ring
    have hsq : Real.exp (3 / 2 : ℝ) ^ 2 < 5 ^ 2 := by
      rw [← Real.exp_nat_mul, show (2 : ℕ) * (3 / 2 : ℝ) = (3 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
      nlinarith only [h1, hsq1, hcu, Real.exp_pos (1 : ℝ)]
    nlinarith only [hsq, Real.exp_pos (3 / 2 : ℝ)]
  have h6t_exp_lt_R4 : 6 * t * Real.exp (3 / 2 : ℝ) < R_loc / (4 * C₂) := by
    rw [lt_div_iff₀ (by positivity : 0 < 4 * C₂)]
    have h1 : 6 * t * Real.exp (3 / 2 : ℝ) < 30 * t := by nlinarith only [hexp_32_lt5, ht_pos]
    have h2 : 30 * t * (4 * C₂) = 120 * C₂ * t := by ring
    nlinarith only [h1, h2, h512_Rloc, hC₂_pos, ht_pos]
  have h6t_lt_R4 : 6 * t < R_loc / (4 * C₂) := by
    have h1 : (1 : ℝ) < Real.exp (3 / 2 : ℝ) := Real.one_lt_exp_iff.mpr (by norm_num)
    nlinarith only [h6t_exp_lt_R4, h1, ht_pos]
  have h6t_lt_R2 : 6 * t < R_loc / (2 * C₂) :=
    h6t_lt_R4.trans (div_lt_div_of_pos_left hRloc_pos (by positivity) (by linarith only [hC₂]))
  have h128 : 128 * s ≤ 4 * pstarWedgeLam N ε * (pstarWedgeR0Fac * s) := by
    have h128' : 128 ≤ 4 * pstarWedgeLam N ε * pstarWedgeR0Fac := by nlinarith only [hlam32, hR₀Fac_gt]
    nlinarith only [h128', hs]
  have h4lam_gt : 32 * s < 4 * pstarWedgeLam N ε * (pstarWedgeR0Fac * s) := by linarith only [h128, hs]
  let Ω₁_full := almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N
  let Ω₂_full := almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) oh.α₂ (N - 2)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro w_p h1 h2 h3 h4 w hdist
    have hre_abs : |w.re - w_p.re| < 3 / 2 := (Complex.abs_re_le_norm (w - w_p)).trans_lt hdist
    have him_abs : |w.im - w_p.im| < 3 / 2 := (Complex.abs_im_le_norm (w - w_p)).trans_lt hdist
    refine ⟨?_, ?_, by linarith only [(abs_lt.mp him_abs).1, h3, hpi3], by linarith only [(abs_lt.mp him_abs).2, h4, hpi3]⟩
    · have h6 : Real.log (s / 4) + 3 / 2 < Real.log (4 * s) := by
        rw [← Real.log_exp (3 / 2 : ℝ), ← Real.log_mul (by positivity) (Real.exp_pos _).ne']
        exact Real.log_lt_log (by positivity) (by nlinarith only [hexp_32_lt5, hs])
      linarith only [(abs_lt.mp hre_abs).1, h1, h6]
    · have h6 : Real.log (6 * t) + 3 / 2 < Real.log (R_loc / (2 * C₂)) := by
        rw [← Real.log_exp (3 / 2 : ℝ), ← Real.log_mul (by positivity) (Real.exp_pos _).ne']
        exact Real.log_lt_log (by positivity) (h6t_exp_lt_R4.trans (div_lt_div_of_pos_left hRloc_pos (by positivity) (by linarith only [hC₂])))
      linarith only [(abs_lt.mp hre_abs).2, h2, h6]
  · intro w_p h1 h2 h3 h4 w hdist
    have hre_abs : |w.re - w_p.re| < 3 / 2 := (Complex.abs_re_le_norm (w - w_p)).trans_lt hdist
    have him_abs : |w.im - w_p.im| < 3 / 2 := (Complex.abs_im_le_norm (w - w_p)).trans_lt hdist
    refine ⟨?_, ?_, by linarith only [(abs_lt.mp him_abs).1, h3, hpi3], by linarith only [(abs_lt.mp him_abs).2, h4, hpi3]⟩
    · have h6 : Real.log (3 * s / 4) + 3 / 2 < Real.log (4 * s) := by
        rw [← Real.log_exp (3 / 2 : ℝ), ← Real.log_mul (by positivity) (Real.exp_pos _).ne']
        exact Real.log_lt_log (by positivity) (by nlinarith only [hexp_32_lt5, hs])
      linarith only [(abs_lt.mp hre_abs).1, h1, h6]
    · have h6 : Real.log (6 * t) + 3 / 2 < Real.log (R_loc / (4 * C₂)) := by
        rw [← Real.log_exp (3 / 2 : ℝ), ← Real.log_mul (by positivity) (Real.exp_pos _).ne']
        exact Real.log_lt_log (by positivity) h6t_exp_lt_R4
      linarith only [(abs_lt.mp hre_abs).2, h2, h6]
  · intro q hqT w hw hq_eq ⟨hlo, hhi⟩
    have hqE : ιV q ∈ oh.E := by
      rw [hq_eq, hΨ₁V_eq w hw]
      exact oh.graph_sub_E w ⟨hw.1, hw.2.1, by linarith only [hlo, hpi3], by linarith only [hhi, hN1_eq, hN2_eq, hpi3]⟩
    rcases (hT_spec q hqT).2.2 with hS | ⟨-, w', h1, h2, h3, h4, heq⟩ | ⟨-, w', h1, h2, h3, h4, heq⟩ |
        ⟨-, w', h1, h2, h3, h4, heq⟩ | ⟨-, w', h1, h2, h3, h4, heq⟩
    · exact Set.disjoint_left.mp oh.disjoint_E_SigmaMinus hqE hS
    · have hw' : w' ∈ Ω₁_full := ⟨(Real.log_lt_log (by positivity) (by linarith only [h128, hs])).trans h1,
        h2.trans (Real.log_lt_log (by positivity) (by linarith only [h6t_lt_R2, ht_pos])), by linarith only [h3, hpi3], by nlinarith only [h4, hN, utsGrowthSheets_gt_ten, hpi3]⟩
      have heq_w := g.injOn hw hw' (by rw [← hΨ₁V_eq w hw, ← hq_eq, heq]); subst heq_w; linarith only [hlo, h4]
    · have hw' : w' ∈ Ω₁_full := ⟨(Real.log_lt_log (by positivity) (by linarith only [h128, hs])).trans h1,
        h2.trans (Real.log_lt_log (by positivity) (by linarith only [h6t_lt_R2, ht_pos])), by nlinarith only [h3, hN, utsGrowthSheets_gt_ten, hpi3], by linarith only [h4, hN1_eq, hpi3]⟩
      have heq_w := g.injOn hw hw' (by rw [← hΨ₁V_eq w hw, ← hq_eq, heq]); subst heq_w; linarith only [hhi, h3]
    · have hw' : w' ∈ Ω₂_full := ⟨(Real.log_lt_log (by positivity) (by linarith only [h128, hs])).trans h1,
        h2.trans (Real.log_lt_log (by positivity) (by linarith only [h6t_lt_R4, ht_pos])), by linarith only [h3, hpi3], by nlinarith only [h4, hN20, hpi3]⟩
      exact Set.disjoint_left.mp oh.disjoint_graphs
        (show ιV q ∈ g.Ψ '' Ω₁_full from ⟨w, hw, by rw [← hΨ₁V_eq w hw, ← hq_eq]⟩)
        (show ιV q ∈ oh.Ψ₂ '' Ω₂_full from ⟨w', hw', heq.symm⟩)
    · have hw' : w' ∈ Ω₂_full := ⟨(Real.log_lt_log (by positivity) (by linarith only [h128, hs])).trans h1,
        h2.trans (Real.log_lt_log (by positivity) (by linarith only [h6t_lt_R4, ht_pos])), by nlinarith only [h3, hN20, hpi3], by linarith only [h4, hN3_eq, hpi3]⟩
      exact Set.disjoint_left.mp oh.disjoint_graphs
        (show ιV q ∈ g.Ψ '' Ω₁_full from ⟨w, hw, by rw [← hΨ₁V_eq w hw, ← hq_eq]⟩)
        (show ιV q ∈ oh.Ψ₂ '' Ω₂_full from ⟨w', hw', heq.symm⟩)
  · intro q hqT w hw hq_eq ⟨hlo, hhi⟩
    have hqE : ιV q ∈ oh.E := by
      rw [hq_eq, hΨ₂V_eq w hw]
      exact oh.graph₂_sub_E w ⟨hw.1, hw.2.1, by linarith only [hlo, hpi3], by linarith only [hhi, hN3_eq, hN4_eq, hpi3]⟩
    rcases (hT_spec q hqT).2.2 with hS | ⟨-, w', h1, h2, h3, h4, heq⟩ | ⟨-, w', h1, h2, h3, h4, heq⟩ |
        ⟨-, w', h1, h2, h3, h4, heq⟩ | ⟨-, w', h1, h2, h3, h4, heq⟩
    · exact Set.disjoint_left.mp oh.disjoint_E_SigmaMinus hqE hS
    · have hw' : w' ∈ Ω₁_full := ⟨(Real.log_lt_log (by positivity) (by linarith only [h128, hs])).trans h1,
        h2.trans (Real.log_lt_log (by positivity) (by linarith only [h6t_lt_R2, ht_pos])), by linarith only [h3, hpi3], by nlinarith only [h4, hN, utsGrowthSheets_gt_ten, hpi3]⟩
      exact Set.disjoint_left.mp oh.disjoint_graphs
        (show ιV q ∈ g.Ψ '' Ω₁_full from ⟨w', hw', heq.symm⟩)
        (show ιV q ∈ oh.Ψ₂ '' Ω₂_full from ⟨w, hw, by rw [← hΨ₂V_eq w hw, ← hq_eq]⟩)
    · have hw' : w' ∈ Ω₁_full := ⟨(Real.log_lt_log (by positivity) (by linarith only [h128, hs])).trans h1,
        h2.trans (Real.log_lt_log (by positivity) (by linarith only [h6t_lt_R2, ht_pos])), by nlinarith only [h3, hN, utsGrowthSheets_gt_ten, hpi3], by linarith only [h4, hN1_eq, hpi3]⟩
      exact Set.disjoint_left.mp oh.disjoint_graphs
        (show ιV q ∈ g.Ψ '' Ω₁_full from ⟨w', hw', heq.symm⟩)
        (show ιV q ∈ oh.Ψ₂ '' Ω₂_full from ⟨w, hw, by rw [← hΨ₂V_eq w hw, ← hq_eq]⟩)
    · have hw' : w' ∈ Ω₂_full := ⟨(Real.log_lt_log (by positivity) (by linarith only [h128, hs])).trans h1,
        h2.trans (Real.log_lt_log (by positivity) (by linarith only [h6t_lt_R4, ht_pos])), by linarith only [h3, hpi3], by nlinarith only [h4, hN20, hpi3]⟩
      have heq_w := oh.injOn₂ hw hw' (by rw [← hΨ₂V_eq w hw, ← hq_eq, heq]); subst heq_w; linarith only [hlo, h4]
    · have hw' : w' ∈ Ω₂_full := ⟨(Real.log_lt_log (by positivity) (by linarith only [h128, hs])).trans h1,
        h2.trans (Real.log_lt_log (by positivity) (by linarith only [h6t_lt_R4, ht_pos])), by nlinarith only [h3, hN20, hpi3], by linarith only [h4, hN3_eq, hpi3]⟩
      have heq_w := oh.injOn₂ hw hw' (by rw [← hΨ₂V_eq w hw, ← hq_eq, heq]); subst heq_w; linarith only [hhi, h3]
  · intro q hq
    obtain ⟨-, hdt, hcase⟩ := hT_spec q hq
    have hrad_t : dist (coordinateToEuclidean (Y (ιV q))) (coordinateToEuclidean (Y y)) ≤ t := by
      have h1 := pstar_surface_dist_le_riemannianEDist g_m hSmV hIsoV ht_pos.le hdt.le
      simp only [Function.comp_apply, hιV_y] at h1; rwa [dist_comm] at h1
    rcases hcase with hS | ⟨hPb, w, h1, h2, h3, h4, heq⟩ | ⟨hPt, w, h1, h2, h3, h4, heq⟩ |
        ⟨hPb, w, h1, h2, h3, h4, heq⟩ | ⟨hPt, w, h1, h2, h3, h4, heq⟩
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hS, by linarith only [hrad_t, ht_pos]⟩))))
    · have hw1 : w ∈ Ω₁_full := ⟨(Real.log_lt_log (by positivity) (by linarith only [h4lam_gt, hs])).trans h1,
        h2.trans (Real.log_lt_log (by positivity) (by linarith only [h6t_lt_R2, ht_pos])), by linarith only [h3, hpi3], by nlinarith only [h4, hN, utsGrowthSheets_gt_ten, hpi3]⟩
      refine Or.inl (Or.inl (Or.inl (Or.inr ?_))); dsimp only [F1b]; simp only [show P_bot₁ from hPb, ↓reduceIte]
      exact ⟨w, ⟨(Real.log_lt_log (by positivity) h4lam_gt).trans h1, h2.trans (Real.log_lt_log (by positivity) (by linarith only [ht_pos])),
        by linarith only [h3, hpi3], by linarith only [h4, hpi3]⟩, hιV_inj ((hΨ₁V_eq w hw1).trans heq.symm)⟩
    · have hw1 : w ∈ Ω₁_full := ⟨(Real.log_lt_log (by positivity) (by linarith only [h4lam_gt, hs])).trans h1,
        h2.trans (Real.log_lt_log (by positivity) (by linarith only [h6t_lt_R2, ht_pos])), by nlinarith only [h3, hN, utsGrowthSheets_gt_ten, hpi3], by linarith only [h4, hN1_eq, hpi3]⟩
      refine Or.inl (Or.inl (Or.inr ?_)); dsimp only [F1t]; simp only [show P_top₁ from hPt, ↓reduceIte]
      exact ⟨w, ⟨(Real.log_lt_log (by positivity) h4lam_gt).trans h1, h2.trans (Real.log_lt_log (by positivity) (by linarith only [ht_pos])),
        by linarith only [h3, hpi3], by linarith only [h4, hN1_eq, hpi3]⟩, hιV_inj ((hΨ₁V_eq w hw1).trans heq.symm)⟩
    · have hw2 : w ∈ Ω₂_full := ⟨(Real.log_lt_log (by positivity) (by linarith only [h4lam_gt, hs])).trans h1,
        h2.trans (Real.log_lt_log (by positivity) (by linarith only [h6t_lt_R4, ht_pos])), by linarith only [h3, hpi3], by nlinarith only [h4, hN20, hpi3]⟩
      refine Or.inl (Or.inr ?_); dsimp only [F2b]; simp only [show P_bot₂ from hPb, ↓reduceIte]
      exact ⟨w, ⟨(Real.log_lt_log (by positivity) h4lam_gt).trans h1, h2.trans (Real.log_lt_log (by positivity) (by linarith only [ht_pos])),
        by linarith only [h3, hpi3], by linarith only [h4, hpi3]⟩, hιV_inj ((hΨ₂V_eq w hw2).trans heq.symm)⟩
    · have hw2 : w ∈ Ω₂_full := ⟨(Real.log_lt_log (by positivity) (by linarith only [h4lam_gt, hs])).trans h1,
        h2.trans (Real.log_lt_log (by positivity) (by linarith only [h6t_lt_R4, ht_pos])), by nlinarith only [h3, hN20, hpi3], by linarith only [h4, hN3_eq, hpi3]⟩
      refine Or.inr ?_; dsimp only [F2t]; simp only [show P_top₂ from hPt, ↓reduceIte]
      exact ⟨w, ⟨(Real.log_lt_log (by positivity) h4lam_gt).trans h1, h2.trans (Real.log_lt_log (by positivity) (by linarith only [ht_pos])),
        by linarith only [h3, hpi3], by linarith only [h4, hN3_eq, hpi3]⟩, hιV_inj ((hΨ₂V_eq w hw2).trans heq.symm)⟩

theorem pstar_surface_wedge_edge_setup
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀)
    {y : M} {s R_loc t : ℝ} {N : ℕ} {ε C₁ C₂ C₃ C₁bar : ℝ}
    (hN : 2 * utsGrowthSheets + 24 ≤ (N : ℝ))
    (hs : 0 < s) (hε0 : 0 < ε) (hε1000 : ε ≤ 1 / 1000)
    (hNε : 2 * Real.pi * (N : ℝ) * ε ≤ 1 / 100)
    (hC₁ : 1 ≤ C₁) (hC₂ : 8 ≤ C₂) (hC₁bar : 1 ≤ C₁bar)
    (hC₁bar_core : (pstarWedgeRin N ε C₁ + 1) * C₁ ≤ C₁bar)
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
    {T_open : Set V₀}
    (hT_spec : ∀ q ∈ T_open,
      ENNReal.ofReal (pstarWedgeRin N ε C₁ * s) < riemannianEDistOf g_m yV q ∧
      riemannianEDistOf g_m yV q < ENNReal.ofReal t ∧
      (ιV q ∈ oh.SigmaMinus ∨
        ((∀ w ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) g.α 1, g.Ψ w ∈ oh.SigmaMinus) ∧
          ∃ w : ℂ, Real.log (4 * pstarWedgeLam N ε * (pstarWedgeR0Fac * s)) < w.re ∧ w.re < Real.log (2 * t) ∧
            g.α + 2 * Real.pi - 1 < w.im ∧ w.im < g.α + 3 * Real.pi + 2 ∧ ιV q = g.Ψ w) ∨
        ((∀ w ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) (g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ)) 1, g.Ψ w ∈ oh.SigmaMinus) ∧
          ∃ w : ℂ, Real.log (4 * pstarWedgeLam N ε * (pstarWedgeR0Fac * s)) < w.re ∧ w.re < Real.log (2 * t) ∧
            g.α + 2 * Real.pi * (N : ℝ) - 3 * Real.pi - 2 < w.im ∧ w.im < g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ) + 1 ∧ ιV q = g.Ψ w) ∨
        ((∀ w ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) oh.α₂ 1, oh.Ψ₂ w ∈ oh.SigmaMinus) ∧
          ∃ w : ℂ, Real.log (4 * pstarWedgeLam N ε * (pstarWedgeR0Fac * s)) < w.re ∧ w.re < Real.log (2 * t) ∧
            oh.α₂ + 2 * Real.pi - 1 < w.im ∧ w.im < oh.α₂ + 3 * Real.pi + 2 ∧ ιV q = oh.Ψ₂ w) ∨
        ((∀ w ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) (oh.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ)) 1, oh.Ψ₂ w ∈ oh.SigmaMinus) ∧
          ∃ w : ℂ, Real.log (4 * pstarWedgeLam N ε * (pstarWedgeR0Fac * s)) < w.re ∧ w.re < Real.log (2 * t) ∧
            oh.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - 3 * Real.pi - 2 < w.im ∧
            w.im < oh.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ) + 1 ∧ ιV q = oh.Ψ₂ w))) :
    ∃ (S_cl S_int K_edge K_comp : Set V₀),
      IsOpen S_int ∧ S_int ⊆ S_cl ∧ T_open ⊆ S_int ∧ T_open ⊆ K_comp ∧ IsCompact K_comp ∧
      (∀ q ∈ T_open, dist (coordinateToEuclidean ((Y ∘ ιV) q)) (coordinateToEuclidean ((Y ∘ ιV) yV)) ≤ t) ∧
      (∀ q ∈ K_comp, IsCompact {x : V₀ | riemannianEDistOf g_m q x ≤ ENNReal.ofReal (4 * t)}) ∧
      (∀ q ∈ S_cl, dist (coordinateToEuclidean ((Y ∘ ιV) q)) (coordinateToEuclidean ((Y ∘ ιV) yV)) ≤ 4 * t →
        IsClosed (range (Y ∘ ιV) ∩ closedBall ((Y ∘ ιV) q) (2 * t)) ∧
        IsCompact (((Y ∘ ιV) '' S_cl) ∩ closedBall ((Y ∘ ιV) q) (2 * t))) ∧
      (∀ q ∈ T_open, ∀ x : V₀,
        riemannianEDistOf g_m q x ≤ ENNReal.ofReal
          (max (s / 2) (dist (coordinateToEuclidean ((Y ∘ ιV) q)) (coordinateToEuclidean ((Y ∘ ιV) yV)) / 4)) →
        x ∈ S_cl ∧
        (dist (coordinateToEuclidean ((Y ∘ ιV) x)) (coordinateToEuclidean ((Y ∘ ιV) yV)) + s) *
          surfaceCurvatureScale (Y ∘ ιV) x ≤ 2 * C₁bar) ∧
      (∀ m ∈ S_cl \ K_edge,
        dist (coordinateToEuclidean ((Y ∘ ιV) m)) (coordinateToEuclidean ((Y ∘ ιV) yV)) ≤ 4 * t →
        m ∈ S_int ∧
        ∀ x : V₀,
          riemannianEDistOf g_m m x ≤ ENNReal.ofReal
            (max (s / 10) (dist (coordinateToEuclidean ((Y ∘ ιV) m)) (coordinateToEuclidean ((Y ∘ ιV) yV)) / 10)) →
          x ∈ S_cl ∧
          (dist (coordinateToEuclidean ((Y ∘ ιV) x)) (coordinateToEuclidean ((Y ∘ ιV) yV)) + s) *
            surfaceCurvatureScale (Y ∘ ιV) x ≤ 2 * C₁bar) ∧
      (∀ q ∈ T_open, ∀ x : V₀,
        riemannianEDistOf g_m q x ≤ ENNReal.ofReal
          (max (s / 10) (dist (coordinateToEuclidean ((Y ∘ ιV) q)) (coordinateToEuclidean ((Y ∘ ιV) yV)) / 10)) →
        x ∉ K_edge) ∧
      (∀ k : Fin (pstarShellCount s t + 1),
        ∃ (P_cov : Fin (pstarWedgeEdgeCoverCount N ε C₁ C₁bar) → Set SurfaceEuclideanSpace)
          (c_cov : Fin (pstarWedgeEdgeCoverCount N ε C₁ C₁bar) → SurfaceEuclideanSpace),
          (∀ j, IsPreconnected (P_cov j)) ∧
          (∀ j, ∀ q ∈ P_cov j, ‖q - c_cov j‖ < pstarBandRho C₁bar s k.1) ∧
          (∀ m ∈ K_edge,
            (k.1 = 0 ∨ pstarBandR s k.1 / 2 ≤ dist (coordinateToEuclidean ((Y ∘ ιV) m)) (coordinateToEuclidean ((Y ∘ ιV) yV))) →
            dist (coordinateToEuclidean ((Y ∘ ιV) m)) (coordinateToEuclidean ((Y ∘ ιV) yV)) ≤ 4 * pstarBandR s k.1 →
            ∃ j, coordinateToEuclidean ((Y ∘ ιV) m) ∈ P_cov j) ∧
          (∀ j, P_cov j ⊆ coordinateToEuclidean '' ((Y ∘ ιV) '' K_edge))) := by
  have hpi := Real.pi_pos
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have hRin_ge := pstarWedgeRin_ge_core N ε C₁
  have hRca_ge8 := pstarSurfaceCoreRadius_ge_8 C₁
  have hChs_ge := cm4HalfStableFactor_gt_288048
  set r_in := pstarWedgeRin N ε C₁ * s
  have hRin_pos : 0 < r_in := by dsimp only [r_in]; nlinarith only [hRin_ge, hRca_ge8, hChs_ge, hs]
  have h8rin_le_t : 8 * r_in ≤ t := by simpa only [pstarWedgeTMin, r_in, mul_assoc] using ht_lo
  have ht_pos : 0 < t := by linarith only [h8rin_le_t, hRin_pos]
  have h16s_le_t : 16 * s ≤ t := by dsimp only [r_in] at h8rin_le_t; nlinarith only [h8rin_le_t, hRin_ge, hRca_ge8, hChs_ge, hs]
  have h4s_le_rin : 4 * s ≤ r_in := by dsimp only [r_in]; nlinarith only [hRin_ge, hRca_ge8, hChs_ge, hs]
  have h512_Rloc : 512 * C₂ * t < R_loc := by
    have hgt : 512 < pstarWedgeRlocFac N ε := by
      unfold pstarWedgeRlocFac; have h1 : 1 < Real.exp (utsGrowthSheets + 2) := pstarWedgeR0Fac_gt_one
      have h2 : 32 ≤ pstarWedgeLam N ε := pstarWedgeLam_ge_32 N ε; nlinarith only [h1, h2]
    linarith only [mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hgt hC₂_pos) ht_pos, hRloc_hi]
  have hRloc_pos : 0 < R_loc := by nlinarith only [h512_Rloc, hC₂_pos, ht_pos]
  have hRloc_100 : 100 * C₂ * s < R_loc := by nlinarith only [h16s_le_t, h512_Rloc, hC₂_pos, hs]
  have h9t_lt_Rloc : 9 * t < R_loc := by nlinarith only [h512_Rloc, hC₂, ht_pos]
  have h6t_lt_R4 : 6 * t < R_loc / (4 * C₂) := by rw [lt_div_iff₀ (by positivity)]; nlinarith only [h512_Rloc, hC₂_pos, ht_pos]
  have h6t_lt_R2 : 6 * t < R_loc / (2 * C₂) := h6t_lt_R4.trans (div_lt_div_of_pos_left hRloc_pos (by positivity) (by linarith only [hC₂]))
  have hN4 : 4 ≤ N := by
    have h1 : (4 : ℝ) ≤ (N : ℝ) := by linarith only [hN, utsGrowthSheets_gt_ten]
    exact_mod_cast h1
  have hN20 : (20 : ℝ) ≤ ((N - 2 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega)]; push_cast; linarith only [hN, utsGrowthSheets_gt_ten]
  have hιV_inj : Function.Injective ιV := fun a b hab => hEmbV.injective (by simp [Function.comp_apply, hab])
  have hιV_cont : Continuous ιV := d.closedEmbedding.isEmbedding.isInducing.continuous_iff.mpr hEmbV.continuous
  let liftV : M → V₀ := fun q => if hq : q ∈ V then (hιV_surjV q hq).choose else yV
  have hlift_eq : ∀ q ∈ V, ιV (liftV q) = q := fun q hq => by simp only [liftV, hq, ↓reduceDIte]; exact (hιV_surjV q hq).choose_spec
  let Ω₁_full := almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N
  let Ω₂_full := almostFlatLogRegion (3 * s / 4) (R_loc / (4 * C₂)) oh.α₂ (N - 2)
  let Ψ₁V : ℂ → V₀ := liftV ∘ g.Ψ
  let Ψ₂V : ℂ → V₀ := liftV ∘ oh.Ψ₂
  have hΨ₁V_eq : ∀ w ∈ Ω₁_full, ιV (Ψ₁V w) = g.Ψ w := fun w hw => hlift_eq _ (connectedComponentIn_subset _ _ (g.mapsTo_comp w hw)).1
  have hΨ₂V_eq : ∀ w ∈ Ω₂_full, ιV (Ψ₂V w) = oh.Ψ₂ w := fun w hw => hlift_eq _ (connectedComponentIn_subset _ _ (oh.mapsTo_comp₂ w hw)).1
  have hΨ₁V_inj : InjOn Ψ₁V Ω₁_full := fun w₁ hw₁ w₂ hw₂ heq => g.injOn hw₁ hw₂ (by rw [← hΨ₁V_eq w₁ hw₁, ← hΨ₁V_eq w₂ hw₂, heq])
  have hΨ₂V_inj : InjOn Ψ₂V Ω₂_full := fun w₁ hw₁ w₂ hw₂ heq => oh.injOn₂ hw₁ hw₂ (by rw [← hΨ₂V_eq w₁ hw₁, ← hΨ₂V_eq w₂ hw₂, heq])
  have hΨ₁V_gr : ∀ w ∈ Ω₁_full, g.T ((Y ∘ ιV) (Ψ₁V w) - (Y ∘ ιV) yV) = logarithmicGraph g.u w := fun w hw => by
    simp only [Function.comp_apply, hιV_y]; rw [hΨ₁V_eq w hw]; exact g.mg.graph w hw
  have hΨ₂V_gr : ∀ w ∈ Ω₂_full, g.T ((Y ∘ ιV) (Ψ₂V w) - (Y ∘ ιV) yV) = logarithmicGraph oh.u₂ w := fun w hw => by
    simp only [Function.comp_apply, hιV_y]; rw [hΨ₂V_eq w hw]; exact oh.mg₂.graph w hw
  obtain ⟨hΨ₁V_cont, hopen_V1⟩ := pstar_log_graph_cont_and_open g_m hEmbV hSmV hIsoV hRegV yV
    g.mg.orthogonal (pstar_open_rect _ _ _ _) hΨ₁V_inj g.mg.smooth hΨ₁V_gr
  obtain ⟨hΨ₂V_cont, hopen_V2⟩ := pstar_log_graph_cont_and_open g_m hEmbV hSmV hIsoV hRegV yV
    oh.mg₂.orthogonal (pstar_open_rect _ _ _ _) hΨ₂V_inj oh.mg₂.smooth hΨ₂V_gr
  obtain ⟨_, hopen_M1⟩ := pstar_log_graph_cont_and_open (pstarThinSlabSmoothMetric d) d.closedEmbedding.isEmbedding
    (pstar_thinSlab_smoothY d) (pstar_thinSlab_isometric d) d.regular y
    g.mg.orthogonal (pstar_open_rect _ _ _ _) g.injOn g.mg.smooth g.mg.graph
  obtain ⟨_, hopen_M2⟩ := pstar_log_graph_cont_and_open (pstarThinSlabSmoothMetric d) d.closedEmbedding.isEmbedding
    (pstar_thinSlab_smoothY d) (pstar_thinSlab_isometric d) d.regular y
    oh.mg₂.orthogonal (pstar_open_rect _ _ _ _) oh.injOn₂ oh.mg₂.smooth oh.mg₂.graph
  obtain ⟨hu1_bd, hu2_bd⟩ := pstar_wedge_graphs_height_le d g oh hs hε0 hNε
    (by rw [lt_div_iff₀ (by positivity : 0 < 2 * C₂)]; nlinarith only [hRloc_100, hC₂_pos, hs])
  let P_bot₁ : Prop := ∀ w ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) g.α 1, g.Ψ w ∈ oh.SigmaMinus
  let P_top₁ : Prop := ∀ w ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) (g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ)) 1, g.Ψ w ∈ oh.SigmaMinus
  let P_bot₂ : Prop := ∀ w ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) oh.α₂ 1, oh.Ψ₂ w ∈ oh.SigmaMinus
  let P_top₂ : Prop := ∀ w ∈ almostFlatLogRegion (5 * s) (R_loc / (6 * C₂)) (oh.α₂ + 2 * Real.pi * ((N - 3 : ℕ) : ℝ)) 1, oh.Ψ₂ w ∈ oh.SigmaMinus
  let B_core : Set V₀ := {q : V₀ | riemannianEDistOf g_m yV q < ENNReal.ofReal (r_in / 2)}
  let U_S : Set V₀ := {q : V₀ | ιV q ∈ oh.SigmaMinus ∧
    dist (coordinateToEuclidean (Y (ιV q))) (coordinateToEuclidean (Y y)) < 6 * t}
  let F1b : Set V₀ := if P_bot₁ then Ψ₁V '' {w : ℂ | Real.log (32 * s) < w.re ∧ w.re < Real.log (6 * t) ∧ g.α + Real.pi < w.im ∧ w.im < g.α + 6 * Real.pi} else ∅
  let F1t : Set V₀ := if P_top₁ then Ψ₁V '' {w : ℂ | Real.log (32 * s) < w.re ∧ w.re < Real.log (6 * t) ∧ g.α + 2 * Real.pi * (N : ℝ) - 6 * Real.pi < w.im ∧ w.im < g.α + 2 * Real.pi * (N : ℝ) - Real.pi} else ∅
  let F2b : Set V₀ := if P_bot₂ then Ψ₂V '' {w : ℂ | Real.log (32 * s) < w.re ∧ w.re < Real.log (6 * t) ∧ oh.α₂ + Real.pi < w.im ∧ w.im < oh.α₂ + 6 * Real.pi} else ∅
  let F2t : Set V₀ := if P_top₂ then Ψ₂V '' {w : ℂ | Real.log (32 * s) < w.re ∧ w.re < Real.log (6 * t) ∧ oh.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - 6 * Real.pi < w.im ∧ w.im < oh.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - Real.pi} else ∅
  let S_int : Set V₀ := B_core ∪ U_S ∪ F1b ∪ F1t ∪ F2b ∪ F2t
  let S_cl : Set V₀ := closure S_int
  let K_comp : Set V₀ := {q : V₀ | riemannianEDistOf g_m yV q ≤ ENNReal.ofReal t}
  have hBcore_open : IsOpen B_core :=
    pstar_open_intrinsic_ball_isOpen g_m hSmV hIsoV hRegV hMinV V₀_homeo yV (by positivity)
      (by linarith only [h8rin_le_t, hRin_pos] : r_in / 2 < t)
      (hCompV yV (by positivity) (by rw [hιV_y]; linarith only [h9t_lt_Rloc, hRloc_ball, ht_pos]))
  have hSint_open : IsOpen S_int := by
    refine ((((hBcore_open.union ((oh.open_SigmaMinus.preimage hιV_cont).inter
      (isOpen_lt ((coordinateToEuclidean.continuous.comp hEmbV.continuous).dist continuous_const) continuous_const))).union ?_).union ?_).union ?_).union ?_
    · dsimp only [F1b]; split_ifs
      · exact hopen_V1 _ (pstar_open_rect _ _ _ _) fun w hw => ⟨(Real.log_lt_log (by positivity) (by linarith only [hs])).trans hw.1,
          hw.2.1.trans (Real.log_lt_log (by positivity) h6t_lt_R2), by linarith only [hw.2.2.1, hpi], by nlinarith only [hw.2.2.2, hN, utsGrowthSheets_gt_ten, hpi3]⟩
      · exact isOpen_empty
    · dsimp only [F1t]; split_ifs
      · exact hopen_V1 _ (pstar_open_rect _ _ _ _) fun w hw => ⟨(Real.log_lt_log (by positivity) (by linarith only [hs])).trans hw.1,
          hw.2.1.trans (Real.log_lt_log (by positivity) h6t_lt_R2), by nlinarith only [hw.2.2.1, hN, utsGrowthSheets_gt_ten, hpi3], by linarith only [hw.2.2.2, hpi]⟩
      · exact isOpen_empty
    · dsimp only [F2b]; split_ifs
      · exact hopen_V2 _ (pstar_open_rect _ _ _ _) fun w hw => ⟨(Real.log_lt_log (by positivity) (by linarith only [hs])).trans hw.1,
          hw.2.1.trans (Real.log_lt_log (by positivity) h6t_lt_R4), by linarith only [hw.2.2.1, hpi], by nlinarith only [hw.2.2.2, hN20, hpi3]⟩
      · exact isOpen_empty
    · dsimp only [F2t]; split_ifs
      · exact hopen_V2 _ (pstar_open_rect _ _ _ _) fun w hw => ⟨(Real.log_lt_log (by positivity) (by linarith only [hs])).trans hw.1,
          hw.2.1.trans (Real.log_lt_log (by positivity) h6t_lt_R4), by nlinarith only [hw.2.2.1, hN20, hpi3], by linarith only [hw.2.2.2, hpi]⟩
      · exact isOpen_empty
  obtain ⟨hball1_in, hball2_in, hT_no_band1, hT_no_band2, hT_sub_Sint⟩ :=
    pstar_edge_T_bands_and_sub d hN hN4 hN20 hs ht_pos hC₂ hRloc_pos h512_Rloc g oh g_m ιV yV hιV_y hιV_inj
      hSmV hIsoV Ψ₁V Ψ₂V hΨ₁V_eq hΨ₂V_eq hT_spec
  obtain ⟨hcurv_cl, hfrontier⟩ := pstar_wedge_edge_frontier_and_curv d hN hs hε0 hε1000 hNε hC₁ hC₂ hC₁bar
    hC₁bar_core hRloc_ball ht_lo hRloc_hi g oh g_m ιV yV hιV_y hιV_surjV hEmbV hSmV hIsoV hRegV
    hEdistV hcore4 hcurv_core hcurv_global hdich_bot₁ hdich_top₁ hdich_bot₂ hdich_top₂
    Ψ₁V Ψ₂V hΨ₁V_eq hΨ₂V_eq hΨ₁V_cont hΨ₂V_cont hopen_M1 hopen_M2 hSint_open
  obtain ⟨K_core_cov, hKcore_sup, hKcore_sub, hK_cover⟩ := pstar_wedge_edge_cover_build d hN hs hε0 hε1000 hC₁ hC₂
    hC₁bar h16s_le_t h6t_lt_R4 h6t_lt_R2 g oh V₀_homeo g_m ιV yV hEmbV hSmV hIsoV hRegV hMinV hCurvV
    (hCompV yV (by positivity) (by change dist _ _ + 6 * r_in < 2 * r; rw [hιV_y]; linarith only [h8rin_le_t, h9t_lt_Rloc, hRloc_ball, hRin_pos]))
    (fun z hz => hCompV z (by positivity) (by
      have hdz := pstar_surface_dist_le_riemannianEDist g_m hSmV hIsoV (by positivity) hz
      change dist (coordinateToEuclidean (Y (ιV yV))) (coordinateToEuclidean (Y (ιV z))) ≤ 5 * r_in / 8 at hdz
      rw [hιV_y, dist_comm] at hdz
      have htri := dist_triangle (coordinateToEuclidean (Y (ιV z))) (coordinateToEuclidean (Y y)) 0
      linarith only [htri, hdz, h8rin_le_t, h16s_le_t, h9t_lt_Rloc, hRloc_ball, hRin_pos, hs]))
    hcurv_core Ψ₁V Ψ₂V hΨ₁V_gr hΨ₂V_gr hu1_bd hu2_bd P_bot₁ P_top₁ P_bot₂ P_top₂
  let K1b : Set V₀ := if P_bot₁ then Ψ₁V '' {w : ℂ | Real.log (4 * s) ≤ w.re ∧ w.re ≤ Real.log (6 * t) ∧ g.α + 5 * Real.pi ≤ w.im ∧ w.im ≤ g.α + 7 * Real.pi} else ∅
  let K1t : Set V₀ := if P_top₁ then Ψ₁V '' {w : ℂ | Real.log (4 * s) ≤ w.re ∧ w.re ≤ Real.log (6 * t) ∧ g.α + 2 * Real.pi * (N : ℝ) - 7 * Real.pi ≤ w.im ∧ w.im ≤ g.α + 2 * Real.pi * (N : ℝ) - 5 * Real.pi} else ∅
  let K2b : Set V₀ := if P_bot₂ then Ψ₂V '' {w : ℂ | Real.log (4 * s) ≤ w.re ∧ w.re ≤ Real.log (6 * t) ∧ oh.α₂ + 5 * Real.pi ≤ w.im ∧ w.im ≤ oh.α₂ + 7 * Real.pi} else ∅
  let K2t : Set V₀ := if P_top₂ then Ψ₂V '' {w : ℂ | Real.log (4 * s) ≤ w.re ∧ w.re ≤ Real.log (6 * t) ∧ oh.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - 7 * Real.pi ≤ w.im ∧ w.im ≤ oh.α₂ + 2 * Real.pi * ((N - 2 : ℕ) : ℝ) - 5 * Real.pi} else ∅
  let K_edge : Set V₀ := K_core_cov ∪ (K1b ∪ (K1t ∪ (K2b ∪ K2t)))
  refine ⟨S_cl, S_int, K_edge, K_comp, hSint_open, subset_closure, hT_sub_Sint,
    fun q hq => (hT_spec q hq).2.1.le,
    hCompV yV ht_pos.le (by rw [hιV_y]; linarith only [h9t_lt_Rloc, hRloc_ball, ht_pos]), ?_, ?_, ?_, ?_, ?_, ?_, hK_cover⟩
  · intro q hq
    have h1 := pstar_surface_dist_le_riemannianEDist g_m hSmV hIsoV ht_pos.le (hT_spec q hq).2.1.le
    rw [dist_comm] at h1; exact h1
  · intro q hq
    have h1 := pstar_surface_dist_le_riemannianEDist g_m hSmV hIsoV ht_pos.le hq
    simp only [Function.comp_apply, hιV_y] at h1; rw [dist_comm] at h1
    have htri := dist_triangle (coordinateToEuclidean (Y (ιV q))) (coordinateToEuclidean (Y y)) 0
    exact hCompV q (by positivity) (by linarith only [htri, h1, h9t_lt_Rloc, hRloc_ball, ht_pos])
  · intro q _ hq_rad
    simp only [Function.comp_apply, hιV_y] at hq_rad
    have htri := dist_triangle (coordinateToEuclidean (Y (ιV q))) (coordinateToEuclidean (Y y)) 0
    have hcl_rg : IsClosed (range (Y ∘ ιV) ∩ closedBall ((Y ∘ ιV) q) (2 * t)) :=
      hPropV q (by positivity) (by linarith only [htri, hq_rad, h9t_lt_Rloc, hRloc_ball, ht_pos])
    refine ⟨hcl_rg, ?_⟩
    obtain ⟨F, hF_cl, hFeq⟩ := hEmbV.isInducing.isClosed_iff.mp (isClosed_closure (s := S_int))
    have himg : (Y ∘ ιV) '' S_cl = range (Y ∘ ιV) ∩ F := by
      ext z; constructor
      · rintro ⟨x, hx, rfl⟩
        change x ∈ closure S_int at hx
        rw [← hFeq] at hx
        exact ⟨⟨x, rfl⟩, hx⟩
      · rintro ⟨⟨x, rfl⟩, hxF⟩
        exact ⟨x, show x ∈ closure S_int by rw [← hFeq]; exact hxF, rfl⟩
    have heq_set : ((Y ∘ ιV) '' S_cl) ∩ closedBall ((Y ∘ ιV) q) (2 * t) =
        (range (Y ∘ ιV) ∩ closedBall ((Y ∘ ιV) q) (2 * t)) ∩ F := by
      rw [himg, Set.inter_right_comm]
    rw [heq_set]
    exact (isCompact_closedBall ((Y ∘ ιV) q) (2 * t)).of_isClosed_subset (hcl_rg.inter hF_cl) fun _ h => h.1.2
  · exact pstar_wedge_edge_curv_T d hN hN20 hs ht_pos hε1000 h16s_le_t h4s_le_rin g oh
      g_m ιV yV hιV_y hEmbV hSmV hIsoV hRegV hCurvV Ψ₁V Ψ₂V hΨ₁V_inj hΨ₂V_inj hΨ₁V_gr hΨ₂V_gr
      hu1_bd hu2_bd hball1_in hball2_in hSint_open hT_sub_Sint
      (fun q hq => ⟨(hT_spec q hq).1, (hT_spec q hq).2.1⟩) hcurv_cl hfrontier hT_no_band1 hT_no_band2
  · exact pstar_wedge_edge_curv_int d hN hN20 hs ht_pos hε1000 h16s_le_t h4s_le_rin g oh
      g_m ιV yV hιV_y hEmbV hSmV hIsoV hRegV hCurvV Ψ₁V Ψ₂V hΨ₁V_inj hΨ₂V_inj hΨ₁V_gr hΨ₂V_gr
      hu1_bd hu2_bd hball1_in hball2_in P_bot₁ P_top₁ P_bot₂ P_top₂ hSint_open hKcore_sup hcurv_cl hfrontier
  · exact pstar_wedge_edge_T_disj_Kedge d hN hN20 hs hε1000 h4s_le_rin g oh
      g_m ιV yV hEmbV hSmV hIsoV hRegV Ψ₁V Ψ₂V hΨ₁V_inj hΨ₂V_inj hΨ₁V_gr hΨ₂V_gr
      hu1_bd hu2_bd hball1_in hball2_in P_bot₁ P_top₁ P_bot₂ P_top₂ hKcore_sub
      (fun q hq => ⟨(hT_spec q hq).1, (hT_spec q hq).2.1⟩) hT_no_band1 hT_no_band2

end PStarSurfaceWedgeEdge
end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.pstar_surface_wedge_edge_setup
