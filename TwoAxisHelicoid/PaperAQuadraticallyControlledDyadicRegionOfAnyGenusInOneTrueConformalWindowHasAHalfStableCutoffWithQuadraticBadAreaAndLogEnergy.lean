import TwoAxisHelicoid.PaperEverySmoothMinimalSurfaceHasIntrinsicSeparatedNetsAndLocalScaleInvariantCutoffsOnItsRealPlanarBallPatches
import TwoAxisHelicoid.PaperTheDyadicFirstHitHalfStabilityArgumentWorksOnAnySinglePhysicalConformalWindowOfAnArbitraryGenusSurface
set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
section PStarSurfaceLemmaD

open Set Function Bundle Manifold Complex Filter Metric MeasureTheory Topology InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Geometry.Operator
  DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis
open scoped Manifold ContDiff Topology ENNReal TwoAxisHelicoid.PlateauOperators RealInnerProductSpace Classical

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

section MainTheorem

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M] [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]

private local instance pstarLemmaDBorelMeas : MeasurableSpace M := borel M
private local instance pstarLemmaDBorelSpace : BorelSpace M := ⟨rfl⟩

set_option maxHeartbeats 800000 in
/-- An oriented conformal parameter covering the target and true small disk
neighborhoods at the dyadic centers suffice for the full bad-area,
curvature, Dirichlet and half-stability estimates. The target may wind
around a conformal annulus. -/
theorem arbitrary_genus_dyadic_region_in_one_oriented_conformal_window_has_a_half_stable_cutoff_with_quadratic_bad_area_and_log_energy
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ} {N : M → SurfaceEuclideanSpace}
    (embedded : IsEmbedding Y)
    (smoothY : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (q : M) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q w⟫ =
        g.inner q v w)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (continuousN : Continuous N) (unit : ∀ q, ‖N q‖ = 1)
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (y₀ : M) {s t C₁bar : ℝ} {N_cov : ℕ}
    (hs : 0 < s) (ht : 16 * s ≤ t) (hC₁ : 1 ≤ C₁bar)
    {S_cl S_int K_edge T_open K_comp : Set M}
    (openT : IsOpen T_open) (openSint : IsOpen S_int) (hSint_sub : S_int ⊆ S_cl)
    (hT_sub_Sint : T_open ⊆ S_int) (hT_sub_comp : T_open ⊆ K_comp) (hK_comp : IsCompact K_comp)
    {X':ℂ→Fin 3→ℝ}(D:TopologicalSpace.Opens ℂ)
    (onY:∀z∈D,X' z∈range Y) (analytic:∀z∈D,AnalyticAt ℝ X' z)
    (conformal:∀z∈D,ConformalCoordinateDerivatives X' z) (immersed:∀z∈D,Injective (fderiv ℝ X' z))
    (injective:InjOn X' D) (aligned:∀z∈D,∀m,X' z=Y m→coordinateToEuclidean (harmonicChartNormal X' z)=N m)
    (covers:∀m∈T_open,∃z∈D,X' z=Y m)
    (localDisks:∀(k:Fin (pstarShellCount s t+1)) (q:M),q∈materialFirstHitBand Y y₀ T_open s k.1→
      ∃V:Set M,IsOpen V ∧ Nonempty (V≃ₜℂ) ∧ {x:M|riemannianEDistOf g q x<ENNReal.ofReal (4*(8*pstarBandRho C₁bar s k.1))}⊆V)
    (hT_rad : ∀ q ∈ T_open, dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y₀)) ≤ t)
    (hcomp_ball : ∀ q ∈ K_comp,
      IsCompact {x : M | riemannianEDistOf g q x ≤ ENNReal.ofReal (4 * t)})
    (hproper_S : ∀ q ∈ S_cl,
      dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y₀)) ≤ 4 * t →
      IsClosed (range Y ∩ closedBall (Y q) (2 * t)) ∧
      IsCompact ((Y '' S_cl) ∩ closedBall (Y q) (2 * t)))
    (hcurv_T : ∀ q ∈ T_open, ∀ x : M,
      riemannianEDistOf g q x ≤ ENNReal.ofReal
        (max (s / 2) (dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y₀)) / 4)) →
      x ∈ S_cl ∧
      (dist (coordinateToEuclidean (Y x)) (coordinateToEuclidean (Y y₀)) + s) *
        surfaceCurvatureScale Y x ≤ 2 * C₁bar)
    (hcurv_int : ∀ m ∈ S_cl \ K_edge,
      dist (coordinateToEuclidean (Y m)) (coordinateToEuclidean (Y y₀)) ≤ 4 * t →
      m ∈ S_int ∧
      ∀ x : M,
        riemannianEDistOf g m x ≤ ENNReal.ofReal
          (max (s / 10) (dist (coordinateToEuclidean (Y m)) (coordinateToEuclidean (Y y₀)) / 10)) →
        x ∈ S_cl ∧
        (dist (coordinateToEuclidean (Y x)) (coordinateToEuclidean (Y y₀)) + s) *
          surfaceCurvatureScale Y x ≤ 2 * C₁bar)
    (hT_disj_Kedge : ∀ q ∈ T_open, ∀ x : M,
      riemannianEDistOf g q x ≤ ENNReal.ofReal
        (max (s / 10) (dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y₀)) / 10)) →
      x ∉ K_edge)
    (hK_cover : ∀ k : Fin (pstarShellCount s t + 1),
      ∃ (P_cov : Fin N_cov → Set SurfaceEuclideanSpace) (c_cov : Fin N_cov → SurfaceEuclideanSpace),
        (∀ j, IsPreconnected (P_cov j)) ∧
        (∀ j, ∀ q ∈ P_cov j, ‖q - c_cov j‖ < pstarBandRho C₁bar s k.1) ∧
        (∀ m ∈ K_edge,
          (k.1 = 0 ∨ pstarBandR s k.1 / 2 ≤ dist (coordinateToEuclidean (Y m)) (coordinateToEuclidean (Y y₀))) →
          dist (coordinateToEuclidean (Y m)) (coordinateToEuclidean (Y y₀)) ≤ 4 * pstarBandR s k.1 →
          ∃ j : Fin N_cov, coordinateToEuclidean (Y m) ∈ P_cov j) ∧
        (∀ j, P_cov j ⊆ coordinateToEuclidean '' (Y '' K_edge))) :
    let μ := riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g
    ∃ (ψ : M → ℝ) (Ω_M : Set M),
      ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ ψ ∧
      (∀ q, 0 ≤ ψ q ∧ ψ q ≤ 1) ∧
      IsOpen Ω_M ∧
      Ω_M ⊆ T_open ∧
      T_open ∩ tsupport ψ ⊆ Ω_M ∧
      μ {q ∈ T_open | ψ q < 1} ≤ ENNReal.ofReal (pstarLemmaDAreaConst C₁bar N_cov * t ^ 2) ∧
      ∫⁻ q in {q ∈ T_open | ψ q < 1}, ENNReal.ofReal (-surfaceGaussianCurvature g q) ∂μ ≤
        ENNReal.ofReal (pstarLemmaDCurvSlope C₁bar N_cov * Real.log (t / s) +
          pstarLemmaDCurvConst C₁bar N_cov) ∧
      Integrable (normGradSqFun (I := 𝓘(ℝ,ℂ)) g ψ) μ ∧
      ∫ q, normGradSqFun (I := 𝓘(ℝ,ℂ)) g ψ q ∂μ ≤
        pstarLemmaDEnergySlope C₁bar N_cov * Real.log (t / s) +
        pstarLemmaDEnergyConst C₁bar N_cov ∧
      ∀ f : M → ℝ, ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f →
        tsupport f ⊆ Ω_M →
        0 ≤ intrinsicJacobiEnergy g (fun x => -surfaceGaussianCurvature g x) f := by
  intro μ
  have hC₁_pos : 0 < C₁bar := by linarith only [hC₁]
  have ht_pos : 0 < t := by linarith only [hs, ht]
  obtain ⟨_, hK_log, hK_geom⟩ := pstar_shellCount_bounds hs ht
  set K := pstarShellCount s t
  -- Step 1: Local `UniformTangentGraph` on every `q ∈ materialFirstHitBand Y y₀ T_open s k.1`.
  have hG_band : ∀ (k : Fin (K + 1)) (q : M), q ∈ materialFirstHitBand Y y₀ T_open s k.1 →
      Nonempty (UniformTangentGraph Y N q (pstarBandB C₁bar s k.1)
        (pstarPackSheetR1 (pstarBandB C₁bar s k.1))) := by
    intro k q hq
    have hrk := pstarBandR_pos hs k.1
    have hB := pstarBandB_pos hC₁_pos hs k.1
    have hr1 : 0 < pstarPackSheetR1 (pstarBandB C₁bar s k.1) := by
      unfold pstarPackSheetR1; exact div_pos (by norm_num) hB
    have h4r1_le : 4 * pstarPackSheetR1 (pstarBandB C₁bar s k.1) ≤ pstarBandR s k.1 / 32 := by
      unfold pstarPackSheetR1 pstarBandB
      have heq : 4 * ((1 / 40 : ℝ) / (32 * C₁bar / pstarBandR s k.1)) = pstarBandR s k.1 / (320 * C₁bar) := by
        rw [div_div_eq_mul_div]; ring
      rw [heq]
      exact div_le_div_of_nonneg_left hrk.le (by norm_num) (by linarith only [hC₁])
    have h8r1_lt : 8 * pstarPackSheetR1 (pstarBandB C₁bar s k.1) < 2 * t := by
      have h1 := pstarBandR_le hs ht k; linarith only [h4r1_le, h1, ht_pos]
    have hangle : 4 * pstarBandB C₁bar s k.1 * pstarPackSheetR1 (pstarBandB C₁bar s k.1) ≤ 1 / 4 := by
      unfold pstarPackSheetR1
      calc 4 * pstarBandB C₁bar s k.1 * ((1 / 40 : ℝ) / pstarBandB C₁bar s k.1)
          = (4 * (1 / 40)) * (pstarBandB C₁bar s k.1 / pstarBandB C₁bar s k.1) := by ring
        _ = 1 / 10 := by rw [div_self hB.ne']; norm_num
        _ ≤ 1 / 4 := by norm_num
    have hprop := (hproper_S q (hSint_sub (hT_sub_Sint hq.1)) (by linarith only [hT_rad q hq.1, ht_pos])).1
    exact cm2_intrinsic_ball_uniform_tangent_graph g embedded smoothY isometric regular minimal
      continuousN unit perpendicular q hB.le hr1 h4r1_le hangle
      (fun x hx => (material_first_hit_band_bounds_curvature g smoothY isometric hs hC₁ hcurv_T hq hx).2) hprop h8r1_lt
  let G_band : (k : Fin (K + 1)) → (q : M) → q ∈ materialFirstHitBand Y y₀ T_open s k.1 →
      UniformTangentGraph Y N q (pstarBandB C₁bar s k.1) (pstarPackSheetR1 (pstarBandB C₁bar s k.1)) :=
    fun k q hq => Classical.choice (hG_band k q hq)
  have hG_band_dist : ∀ (k : Fin (K + 1)) (q : M) (hq : q ∈ materialFirstHitBand Y y₀ T_open s k.1)
      (b : normalReferencePlane (N q)),
      b ∈ ball (0 : normalReferencePlane (N q)) (pstarPackSheetR (pstarBandB C₁bar s k.1)) →
      riemannianEDistOf g q ((G_band k q hq).parameter b) ≤ ENNReal.ofReal (pstarBandR s k.1 / 160) := by
    intro k q hq b hb
    have hB := pstarBandB_pos hC₁_pos hs k.1
    have hrk := pstarBandR_pos hs k.1
    have hsmall : 200 * pstarBandB C₁bar s k.1 * pstarPackSheetR (pstarBandB C₁bar s k.1) ≤ 1 := by
      unfold pstarPackSheetR
      calc 200 * pstarBandB C₁bar s k.1 * ((1 / 200 : ℝ) / pstarBandB C₁bar s k.1)
          = (200 * (1 / 200)) * (pstarBandB C₁bar s k.1 / pstarBandB C₁bar s k.1) := by ring
        _ = 1 := by rw [div_self hB.ne']; norm_num
        _ ≤ 1 := le_rfl
    have hrad : pstarPackSheetR (pstarBandB C₁bar s k.1) ≤ pstarPackSheetR1 (pstarBandB C₁bar s k.1) := by
      unfold pstarPackSheetR pstarPackSheetR1
      exact div_le_div_of_nonneg_right (by norm_num) hB.le
    have hd := cm2_uniformTangentGraph_riemannianEDist_tight g embedded smoothY isometric regular
      perpendicular ((G_band k q hq).restrict hrad) (unit q) hB.le hsmall hb
    have hb_norm : ‖b‖ ≤ pstarPackSheetR (pstarBandB C₁bar s k.1) := (mem_ball_zero_iff.mp hb).le
    have h11_le : (11 / 10 : ℝ) * ‖b‖ ≤ pstarBandR s k.1 / 160 := by
      have h2r_le : 2 * pstarPackSheetR (pstarBandB C₁bar s k.1) ≤ pstarBandR s k.1 / 160 := by
        unfold pstarPackSheetR pstarBandB
        have heq : 2 * ((1 / 200 : ℝ) / (32 * C₁bar / pstarBandR s k.1)) = pstarBandR s k.1 / (3200 * C₁bar) := by
          rw [div_div_eq_mul_div]; ring
        rw [heq]
        exact div_le_div_of_nonneg_left hrk.le (by norm_num) (by linarith only [hC₁])
      have hrp : 0 < pstarPackSheetR (pstarBandB C₁bar s k.1) := by
        unfold pstarPackSheetR; exact div_pos (by norm_num) hB
      nlinarith only [hb_norm, h2r_le, hrp]
    exact hd.trans (ENNReal.ofReal_le_ofReal h11_le)
  -- Step 2: Partition bad points on each band into `VB1 k`, `VB2 k` and extract separated nets `F1 k`, `F2 k`.
  let VB1 : Fin (K + 1) → Set M := fun k =>
    {q : M | ∃ hq : q ∈ materialFirstHitBand Y y₀ T_open s k.1,
      ∀ m ∈ S_cl, coordinateToEuclidean (Y m) ∉ pstarUpperHalfBall (G_band k q hq) (pstarBandRho C₁bar s k.1)}
  let VB2 : Fin (K + 1) → Set M := fun k =>
    {q : M | ∃ hq : q ∈ materialFirstHitBand Y y₀ T_open s k.1, q ∉ VB1 k ∧
      ((∃ m ∈ K_edge, m ∈ S_cl ∧
          coordinateToEuclidean (Y m) ∈ pstarUpperHalfBall (G_band k q hq) (pstarBandRho C₁bar s k.1) ∧
          ∀ m' ∈ S_cl, coordinateToEuclidean (Y m') ∈ pstarUpperHalfBall (G_band k q hq) (pstarBandRho C₁bar s k.1) →
            ‖coordinateToEuclidean (Y m) - coordinateToEuclidean (Y q)‖ ≤
              ‖coordinateToEuclidean (Y m') - coordinateToEuclidean (Y q)‖) ∨
       (∃ m ∈ K_edge, m ∈ S_cl ∧ ∃ τ ∈ Ioo (0 : ℝ) (4 * pstarBandRho C₁bar s k.1),
          coordinateToEuclidean (Y m) = coordinateToEuclidean (Y q) + τ • N q ∧
          ∀ σ ∈ Ioo (0 : ℝ) τ, ∀ m' ∈ S_cl,
            coordinateToEuclidean (Y m') ≠ coordinateToEuclidean (Y q) + σ • N q))}
  have hnet1 : ∀ k : Fin (K + 1), ∃ F₁ : Finset M,
      (F₁ : Set M) ⊆ VB1 k ∧
      (∀ x₁ ∈ F₁, ∀ x₂ ∈ F₁, x₁ ≠ x₂ → ENNReal.ofReal (8 * pstarBandRho C₁bar s k.1) ≤ riemannianEDistOf g x₁ x₂) ∧
      (∀ x ∈ VB1 k, ∃ z ∈ F₁, riemannianEDistOf g x z < ENNReal.ofReal (8 * pstarBandRho C₁bar s k.1)) := by
    intro k
    have hρk := pstarBandRho_pos hC₁_pos hs k.1
    exact every_subset_of_a_compact_surface_region_has_a_maximal_finite_intrinsic_net g hK_comp
      (fun q hq => hT_sub_comp hq.choose.1) (by linarith only [hρk])
  choose F1 hF1_sub hF1_sep hF1_cov using hnet1
  have hnet2 : ∀ k : Fin (K + 1), ∃ F₂ : Finset M,
      (F₂ : Set M) ⊆ VB2 k ∧
      (∀ x₁ ∈ F₂, ∀ x₂ ∈ F₂, x₁ ≠ x₂ → ENNReal.ofReal (16 * pstarBandRho C₁bar s k.1) ≤ riemannianEDistOf g x₁ x₂) ∧
      (∀ x ∈ VB2 k, ∃ z ∈ F₂, riemannianEDistOf g x z < ENNReal.ofReal (16 * pstarBandRho C₁bar s k.1)) := by
    intro k
    have hρk := pstarBandRho_pos hC₁_pos hs k.1
    exact every_subset_of_a_compact_surface_region_has_a_maximal_finite_intrinsic_net g hK_comp
      (fun q hq => hT_sub_comp hq.choose.1) (by linarith only [hρk])
  choose F2 hF2_sub hF2_sep hF2_cov using hnet2
  have hF1_card : ∀ k : Fin (K + 1), (F1 k).card ≤ pstarVB1BandMax C₁bar := by
    intro k
    have hrk := pstarBandR_pos hs k.1
    have hρk := pstarBandRho_pos hC₁_pos hs k.1
    have hpack := pstar_vb1_shell_packing g embedded smoothY isometric regular unit perpendicular
      (by linarith only [hrk] : 0 < 2 * pstarBandR s k.1) (pstarBandB_pos hC₁_pos hs k.1) (F1 k)
      (fun p hp => hSint_sub (hT_sub_Sint (hF1_sub k hp).choose.1))
      (fun p hp => G_band k p (hF1_sub k hp).choose)
      (fun p hp => (hF1_sub k hp).choose.2.2)
      (hF1_sep k)
      (fun p hp => (hF1_sub k hp).choose_spec)
    have hρ_le_r : pstarBandRho C₁bar s k.1 ≤ pstarBandR s k.1 := by
      rw [pstarBandRho_eq C₁bar s k.1]
      have h1 : (5 / 10000000000 : ℝ) / (32 * C₁bar) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by linarith only [hC₁])
      nlinarith only [h1, hrk]
    have hcube : (2 * pstarBandR s k.1 + pstarBandRho C₁bar s k.1) ^ 3 ≤ (3 * pstarBandR s k.1) ^ 3 :=
      pow_le_pow_left₀ (by linarith only [hrk, hρk]) (by linarith only [hρ_le_r]) 3
    have h1 : ((F1 k).card : ℝ) * (pstarBandRho C₁bar s k.1 / 16) ^ 3 ≤ (3 * pstarBandR s k.1) ^ 3 :=
      hpack.trans hcube
    have hratio : (3 * pstarBandR s k.1) / (pstarBandRho C₁bar s k.1 / 16) =
        48 * (32 * C₁bar / (5 / 10000000000 : ℝ)) := by
      rw [pstarBandRho_eq C₁bar s k.1]
      field_simp [hrk.ne', hC₁_pos.ne']
      ring
    have hdiv : ((F1 k).card : ℝ) ≤ (48 * (32 * C₁bar / (5 / 10000000000 : ℝ))) ^ 3 := by
      rw [← hratio, div_pow, le_div_iff₀ (pow_pos (by linarith only [hρk] : 0 < pstarBandRho C₁bar s k.1 / 16) 3)]
      exact h1
    exact Nat.le_floor hdiv
  have hF2_card : ∀ k : Fin (K + 1), (F2 k).card ≤ 250 * N_cov := by
    intro k
    have hrk := pstarBandR_pos hs k.1
    have hρk := pstarBandRho_pos hC₁_pos hs k.1
    obtain ⟨P_cov, c_cov, hP_conn, hP_rad, hP_cov, hP_sub_K⟩ := hK_cover k
    refine pstar_vb2_shell_card_le g embedded smoothY isometric regular minimal unit perpendicular
      (pstarBandB_pos hC₁_pos hs k.1) P_cov c_cov hP_conn hP_rad (F2 k)
      (fun x hx => G_band k x (hF2_sub k hx).choose)
      (fun x hx b hb => (material_first_hit_band_bounds_curvature g smoothY isometric hs hC₁ hcurv_T (hF2_sub k hx).choose
        ((hG_band_dist k x (hF2_sub k hx).choose b hb).trans
          (ENNReal.ofReal_le_ofReal (by linarith only [hrk])))).1)
      (fun j x hx b hb hmem => by
        obtain ⟨_, ⟨m, hmK, rfl⟩, hmEq⟩ := hP_sub_K j hmem
        have hpeq : (G_band k x (hF2_sub k hx).choose).parameter b = m :=
          embedded.injective (pstarPack_toEuclidean_injective hmEq.symm)
        have h160 : pstarBandR s k.1 / 160 ≤
            max (s / 10) (dist (coordinateToEuclidean (Y x)) (coordinateToEuclidean (Y y₀)) / 10) := by
          rcases (hF2_sub k hx).choose.2.1 with hk0 | hge
          · have hr0 : pstarBandR s k.1 = 16 * s := by unfold pstarBandR; simp [hk0]
            rw [hr0]; exact (by linarith only [hs] : 16 * s / 160 ≤ s / 10).trans (le_max_left _ _)
          · exact (by linarith only [hge, hrk] :
              pstarBandR s k.1 / 160 ≤ dist (coordinateToEuclidean (Y x)) (coordinateToEuclidean (Y y₀)) / 10).trans
              (le_max_right _ _)
        exact hT_disj_Kedge x (hF2_sub k hx).choose.1 m
          (hpeq ▸ (hG_band_dist k x (hF2_sub k hx).choose b hb).trans
            (ENNReal.ofReal_le_ofReal h160)) hmK)
      (hF2_sep k) (fun x hx => by
        have hspec := (hF2_sub k hx).choose_spec.2
        have h4ρ_lt : 4 * pstarBandRho C₁bar s k.1 ≤ pstarBandR s k.1 / 2 := by
          rw [pstarBandRho_eq C₁bar s k.1]
          have h1 : (5 / 10000000000 : ℝ) / (32 * C₁bar) ≤ 5 / 10000000000 :=
            div_le_self (by norm_num) (by linarith only [hC₁])
          nlinarith only [h1, hrk]
        rcases hspec with ⟨m, hmK, hmS, hmhb, hmmin⟩ | ⟨m, hmK, hmS, τ, hτ, hmeq, hmfirst⟩
        · have hmq : dist (coordinateToEuclidean (Y m)) (coordinateToEuclidean (Y x)) < pstarBandRho C₁bar s k.1 := by
            rw [dist_eq_norm]; exact hmhb.1
          have htri1 := dist_triangle (coordinateToEuclidean (Y x)) (coordinateToEuclidean (Y m))
            (coordinateToEuclidean (Y y₀))
          have htri2 := dist_triangle (coordinateToEuclidean (Y m)) (coordinateToEuclidean (Y x))
            (coordinateToEuclidean (Y y₀))
          rw [dist_comm (coordinateToEuclidean (Y x)) (coordinateToEuclidean (Y m))] at htri1
          have hlo : k.1 = 0 ∨ pstarBandR s k.1 / 2 ≤ dist (coordinateToEuclidean (Y m)) (coordinateToEuclidean (Y y₀)) := by
            rcases (hF2_sub k hx).choose.2.1 with hk0 | hge
            · exact Or.inl hk0
            · exact Or.inr (by linarith only [htri1, hmq, hge, h4ρ_lt, hρk, hrk])
          have hhi : dist (coordinateToEuclidean (Y m)) (coordinateToEuclidean (Y y₀)) ≤ 4 * pstarBandR s k.1 := by
            linarith only [htri2, hmq, (hF2_sub k hx).choose.2.2, h4ρ_lt, hρk, hrk]
          obtain ⟨j, hj⟩ := hP_cov m hmK hlo hhi
          exact ⟨j, coordinateToEuclidean (Y m), hj, Or.inl ⟨hmhb, hmmin⟩⟩
        · have hmq : dist (coordinateToEuclidean (Y m)) (coordinateToEuclidean (Y x)) < 4 * pstarBandRho C₁bar s k.1 := by
            rw [dist_eq_norm, hmeq, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hτ.1.le,
              unit x, mul_one]
            exact hτ.2
          have htri1 := dist_triangle (coordinateToEuclidean (Y x)) (coordinateToEuclidean (Y m))
            (coordinateToEuclidean (Y y₀))
          have htri2 := dist_triangle (coordinateToEuclidean (Y m)) (coordinateToEuclidean (Y x))
            (coordinateToEuclidean (Y y₀))
          rw [dist_comm (coordinateToEuclidean (Y x)) (coordinateToEuclidean (Y m))] at htri1
          have hlo : k.1 = 0 ∨ pstarBandR s k.1 / 2 ≤ dist (coordinateToEuclidean (Y m)) (coordinateToEuclidean (Y y₀)) := by
            rcases (hF2_sub k hx).choose.2.1 with hk0 | hge
            · exact Or.inl hk0
            · exact Or.inr (by linarith only [htri1, hmq, hge, h4ρ_lt, hρk, hrk])
          have hhi : dist (coordinateToEuclidean (Y m)) (coordinateToEuclidean (Y y₀)) ≤ 4 * pstarBandR s k.1 := by
            linarith only [htri2, hmq, (hF2_sub k hx).choose.2.2, h4ρ_lt, hρk, hrk]
          obtain ⟨j, hj⟩ := hP_cov m hmK hlo hhi
          exact ⟨j, coordinateToEuclidean (Y m), hj, Or.inr ⟨τ, hτ, hmeq, hmfirst⟩⟩)
  -- Step 3: Build smooth bumps `η i`, product cutoff `ψ`, and open `½`-stable domain `Ω_M`.
  let ι := Σ k : Fin (K + 1), {z : M // z ∈ F1 k ∪ F2 k}
  let centerOf : ι → M := fun i => i.2.1
  let scaleOf : ι → ℝ := fun i => 8 * pstarBandRho C₁bar s i.1.1
  let curvOf : ι → ℝ := fun i => pstarBandB C₁bar s i.1.1
  have hcurv_ball : ∀ (i : ι) (x : M),
      riemannianEDistOf g (centerOf i) x ≤ ENNReal.ofReal (3 * scaleOf i) →
      surfaceCurvatureScale Y x ≤ curvOf i := by
    rintro ⟨k, ⟨z, hz⟩⟩ x hx
    have hzT : z ∈ materialFirstHitBand Y y₀ T_open s k.1 := by
      rcases Finset.mem_union.mp hz with h1 | h2
      · exact (hF1_sub k h1).choose
      · exact (hF2_sub k h2).choose
    have hrk := pstarBandR_pos hs k.1
    have h24_le : 3 * (8 * pstarBandRho C₁bar s k.1) ≤ pstarBandR s k.1 / 32 := by
      rw [pstarBandRho_eq C₁bar s k.1]
      have h1 : (5 / 10000000000 : ℝ) / (32 * C₁bar) ≤ 5 / 10000000000 :=
        div_le_self (by norm_num) (by linarith only [hC₁])
      nlinarith only [h1, hrk]
    exact (material_first_hit_band_bounds_curvature g smoothY isometric hs hC₁ hcurv_T hzT
      (hx.trans (ENNReal.ofReal_le_ofReal h24_le))).2
  have hBρ_all : ∀ i : ι, curvOf i * (3 * scaleOf i) ≤ 1 := by
    rintro ⟨k, _⟩
    have hB := pstarBandB_pos hC₁_pos hs k.1
    dsimp only [curvOf, scaleOf]; unfold pstarBandRho pstarPackRho
    calc pstarBandB C₁bar s k.1 * (3 * (8 * ((5 / 10000000000 : ℝ) / pstarBandB C₁bar s k.1)))
        = (3 * 8 * (5 / 10000000000 : ℝ)) * (pstarBandB C₁bar s k.1 / pstarBandB C₁bar s k.1) := by ring
      _ = 3 * 8 * (5 / 10000000000 : ℝ) := by rw [div_self hB.ne', mul_one]
      _ ≤ 1 := by norm_num
  have hbump_exists : ∀ i : ι, ∃ η : M → ℝ,
      ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ η ∧
      (∀ q, 0 ≤ η q ∧ η q ≤ 1) ∧
      (∀ q, riemannianEDistOf g (centerOf i) q < ENNReal.ofReal (9 / 4 * scaleOf i) → η q = 1) ∧
      (∀ q, ENNReal.ofReal (11 / 4 * scaleOf i) < riemannianEDistOf g (centerOf i) q → η q = 0) ∧
      tsupport η ⊆ {q | riemannianEDistOf g (centerOf i) q < ENNReal.ofReal (3 * scaleOf i)} ∧
      (∀ q, normGradSqFun (I := 𝓘(ℝ,ℂ)) g η q ≤ (pstarSmoothBumpGradConst / scaleOf i) ^ 2) ∧
      μ {q | riemannianEDistOf g (centerOf i) q < ENNReal.ofReal (3 * scaleOf i)} ≤
        ENNReal.ofReal (9 * pstarUnitSturmConst * (scaleOf i) ^ 2) ∧
      ∫⁻ q, ENNReal.ofReal (normGradSqFun (I := 𝓘(ℝ,ℂ)) g η q) ∂μ ≤
        ENNReal.ofReal pstarSingleBumpEnergyConst := by
    rintro ⟨k, ⟨z, hz⟩⟩
    have hzT : z ∈ materialFirstHitBand Y y₀ T_open s k.1 := by
      rcases Finset.mem_union.mp hz with h1 | h2
      · exact (hF1_sub k h1).choose
      · exact (hF2_sub k h2).choose
    have hrk := pstarBandR_pos hs k.1
    have hρk := pstarBandRho_pos hC₁_pos hs k.1
    have h12_le : 12 * (8 * pstarBandRho C₁bar s k.1) ≤ 4 * t := by
      rw [pstarBandRho_eq C₁bar s k.1]
      have h1 : (5 / 10000000000 : ℝ) / (32 * C₁bar) ≤ 5 / 10000000000 :=
        div_le_self (by norm_num) (by linarith only [hC₁])
      nlinarith only [h1, hrk, pstarBandR_le hs ht k]
    obtain ⟨V,op,⟨disk⟩,fit⟩:=localDisks k z hzT
    exact scale_invariant_intrinsic_bumps_on_local_true_planar_patches_of_any_minimal_surface g smoothY isometric regular minimal z
      (by linarith only [hρk]) (hBρ_all ⟨k, ⟨z, hz⟩⟩)
      ((hcomp_ball z (hT_sub_comp hzT.1)).of_isClosed_subset
        (intrinsic_surface_closed_ball_isClosed g z (by linarith only [hρk]))
        fun x hx => hx.trans (ENNReal.ofReal_le_ofReal h12_le))
      op disk fit (fun x hx => hcurv_ball ⟨k, ⟨z, hz⟩⟩ x hx)
  choose η hη_sm hη_bd hη_1 hη_0 hη_tsupp hη_grad hη_area hη_en using hbump_exists
  let ψ : M → ℝ := pstarSmoothProductCutoff η
  let Ω_M : Set M := T_open ∩
    ⋂ i : ι, {q : M | ENNReal.ofReal (17 / 8 * scaleOf i) < riemannianEDistOf g (centerOf i) q}
  -- Step 4: Openness of `Ω_M` and `T_open ∩ tsupport ψ ⊆ Ω_M`.
  have hΩ_open : IsOpen Ω_M := by
    refine openT.inter (isOpen_iInter_of_finite fun i => ?_)
    have hsc_pos : 0 < scaleOf i := by dsimp only [scaleOf]; have := pstarBandRho_pos hC₁_pos hs i.1.1; linarith
    have hcl : IsClosed {q : M | riemannianEDistOf g (centerOf i) q ≤ ENNReal.ofReal (17 / 8 * scaleOf i)} :=
      intrinsic_surface_closed_ball_isClosed g (centerOf i) (by linarith only [hsc_pos])
    have heq : {q : M | ENNReal.ofReal (17 / 8 * scaleOf i) < riemannianEDistOf g (centerOf i) q} =
        {q : M | riemannianEDistOf g (centerOf i) q ≤ ENNReal.ofReal (17 / 8 * scaleOf i)}ᶜ := by
      ext q; simp only [mem_compl_iff, mem_ofPred_eq, not_le]
    rw [heq]; exact hcl.isOpen_compl
  have htsupp_sub : T_open ∩ tsupport ψ ⊆ Ω_M := by
    intro q ⟨hqT, hqsupp⟩
    refine ⟨hqT, mem_iInter.mpr fun i => ?_⟩
    change ENNReal.ofReal (17 / 8 * scaleOf i) < riemannianEDistOf g (centerOf i) q
    by_contra hle; push Not at hle
    have hsc_pos : 0 < scaleOf i := by dsimp only [scaleOf]; have := pstarBandRho_pos hC₁_pos hs i.1.1; linarith
    have hlt94 : riemannianEDistOf g (centerOf i) q < ENNReal.ofReal (9 / 4 * scaleOf i) :=
      hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith only [hsc_pos])).mpr (by linarith only [hsc_pos]))
    have hopen94 : IsOpen {x : M | riemannianEDistOf g (centerOf i) x < ENNReal.ofReal (9 / 4 * scaleOf i)} := by
      exact intrinsic_length_balls_on_every_connected_smooth_surface_are_open g (centerOf i) (by linarith only [hsc_pos])
    have hone : η i =ᶠ[𝓝 q] fun _ => 1 :=
      Filter.eventually_of_mem (hopen94.mem_nhds hlt94) fun x hx => hη_1 i x hx
    exact pstarSmoothProductCutoff_not_mem_tsupport hone hqsupp
  -- Step 5: Overlap multiplicity `≤ 3 * pstarBandPackMax C₁bar N_cov` and total `Fintype.card ι`.
  have hmult : ∀ q : M,
      (Finset.univ.filter (fun i : ι => q ∈ tsupport (η i))).card ≤
        pstarOverlapMultMax C₁bar N_cov := by
    intro q
    let S := Finset.univ.filter (fun i : ι => q ∈ tsupport (η i))
    let activeK : Finset (Fin (K + 1)) :=
      Finset.univ.filter fun k => ∃ z : {z : M // z ∈ F1 k ∪ F2 k}, (⟨k, z⟩ : ι) ∈ S
    let activePos : Finset (Fin (K + 1)) := activeK.filter fun k => 0 < k.1
    have hact_band : ∀ k ∈ activePos,
        (3 / 4) * pstarBandR s k.1 < dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y₀)) ∧
        dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y y₀)) < (9 / 4) * pstarBandR s k.1 := by
      intro k hk
      have hρk := pstarBandRho_pos hC₁_pos hs k.1
      have hrk := pstarBandR_pos hs k.1
      have hk_pos : 0 < k.1 := (Finset.mem_filter.mp hk).2
      obtain ⟨z, hzS⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2
      have hqsupp : q ∈ tsupport (η ⟨k, z⟩) := (Finset.mem_filter.mp hzS).2
      have hqball : riemannianEDistOf g z.1 q < ENNReal.ofReal (24 * pstarBandRho C₁bar s k.1) := by
        have h0 : riemannianEDistOf g (centerOf ⟨k, z⟩) q < ENNReal.ofReal (3 * scaleOf ⟨k, z⟩) :=
          hη_tsupp ⟨k, z⟩ hqsupp
        dsimp only [centerOf, scaleOf] at h0
        rwa [show (3 : ℝ) * (8 * pstarBandRho C₁bar s k.1) = 24 * pstarBandRho C₁bar s k.1 by ring] at h0
      have hdist_qz : dist (coordinateToEuclidean (Y z.1)) (coordinateToEuclidean (Y q)) ≤
          24 * pstarBandRho C₁bar s k.1 :=
        ambient_distance_le_marked_intrinsic_radius g smoothY isometric (by linarith only [hρk]) (le_of_lt hqball)
      have h24_lt : 24 * pstarBandRho C₁bar s k.1 < pstarBandR s k.1 / 4 := by
        rw [pstarBandRho_eq C₁bar s k.1]
        have h1 : (5 / 10000000000 : ℝ) / (32 * C₁bar) ≤ 5 / 10000000000 :=
          div_le_self (by norm_num) (by linarith only [hC₁])
        nlinarith only [h1, hrk]
      have hz_band : z.1 ∈ materialFirstHitBand Y y₀ T_open s k.1 := by
        rcases Finset.mem_union.mp z.2 with h1 | h2
        · exact (hF1_sub k h1).choose
        · exact (hF2_sub k h2).choose
      have hz_ge : pstarBandR s k.1 ≤ dist (coordinateToEuclidean (Y z.1)) (coordinateToEuclidean (Y y₀)) :=
        hz_band.2.1.resolve_left (Nat.ne_of_gt hk_pos)
      have htri1 := dist_triangle (coordinateToEuclidean (Y z.1)) (coordinateToEuclidean (Y q))
        (coordinateToEuclidean (Y y₀))
      have htri2 := dist_triangle (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y z.1))
        (coordinateToEuclidean (Y y₀))
      rw [dist_comm (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y z.1))] at htri2
      constructor <;> linarith only [htri1, htri2, hdist_qz, h24_lt, hz_ge, hz_band.2.2]
    have hactPos_card : activePos.card ≤ 2 := by
      by_cases hemp : activePos.Nonempty
      · let kMin := activePos.min' hemp
        have hkMin_mem : kMin ∈ activePos := Finset.min'_mem activePos hemp
        have hkMin_pos : 0 < kMin.1 := (Finset.mem_filter.mp hkMin_mem).2
        have hsub2 : activePos ⊆ Finset.univ.filter (fun k : Fin (K + 1) => k.1 = kMin.1 ∨ k.1 = kMin.1 + 1) := by
          intro k hk
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_⟩
          have hge : kMin.1 ≤ k.1 := Finset.min'_le activePos k hk
          have hk_pos : 0 < k.1 := (Finset.mem_filter.mp hk).2
          have hlt2 : k.1 < kMin.1 + 2 := by
            by_contra hge2; push Not at hge2
            have hpow : (4 : ℝ) * (2 : ℝ) ^ (kMin.1 - 1) ≤ (2 : ℝ) ^ (k.1 - 1) := by
              calc (4 : ℝ) * (2 : ℝ) ^ (kMin.1 - 1) = (2 : ℝ) ^ ((kMin.1 - 1) + 2) := by rw [pow_add]; ring
                _ ≤ (2 : ℝ) ^ (k.1 - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
            have hr4 : 4 * pstarBandR s kMin.1 ≤ pstarBandR s k.1 := by
              unfold pstarBandR
              simp only [Nat.ne_of_gt hkMin_pos, Nat.ne_of_gt hk_pos, ↓reduceIte]
              unfold pstarShellR; nlinarith only [hpow, hs]
            have hb1 := (hact_band k hk).1
            have hb2 := (hact_band kMin hkMin_mem).2
            linarith only [hr4, hb1, hb2, pstarBandR_pos hs kMin.1]
          omega
        have hcard_pair : (Finset.univ.filter (fun k : Fin (K + 1) => k.1 = kMin.1 ∨ k.1 = kMin.1 + 1)).card ≤ 2 := by
          have hinj : (Finset.univ.filter (fun k : Fin (K + 1) => k.1 = kMin.1 ∨ k.1 = kMin.1 + 1)).card ≤
              ({kMin.1, kMin.1 + 1} : Finset ℕ).card :=
            Finset.card_le_card_of_injOn Fin.val
              (fun k hk => by rcases (Finset.mem_filter.mp hk).2 with h | h <;> simp [h])
              (fun _ _ _ _ h => Fin.ext h)
          exact hinj.trans Finset.card_le_two
        exact (Finset.card_le_card hsub2).trans hcard_pair
      · rw [Finset.not_nonempty_iff_eq_empty.mp hemp]; simp
    have hact_card : activeK.card ≤ 3 := by
      have hsub : activeK ⊆ insert ⟨0, Nat.zero_lt_succ K⟩ activePos := by
        intro k hk
        by_cases hk0 : k.1 = 0
        · exact Finset.mem_insert.mpr (Or.inl (Fin.ext hk0))
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hk, Nat.pos_of_ne_zero hk0⟩)
      exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by omega))
    have hS_sub : S ⊆ activeK.biUnion fun k =>
        Finset.univ.image fun z : {z : M // z ∈ F1 k ∪ F2 k} => (⟨k, z⟩ : ι) := by
      rintro ⟨k, z⟩ hi
      exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, z, hi⟩,
        Finset.mem_image.mpr ⟨z, Finset.mem_univ z, rfl⟩⟩
    change S.card ≤ pstarOverlapMultMax C₁bar N_cov
    unfold pstarOverlapMultMax
    calc S.card
        ≤ (activeK.biUnion fun k =>
            Finset.univ.image fun z : {z : M // z ∈ F1 k ∪ F2 k} => (⟨k, z⟩ : ι)).card :=
          Finset.card_le_card hS_sub
      _ ≤ ∑ k ∈ activeK, (Finset.univ.image fun z : {z : M // z ∈ F1 k ∪ F2 k} => (⟨k, z⟩ : ι)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _k ∈ activeK, pstarBandPackMax C₁bar N_cov := Finset.sum_le_sum fun k _ => by
          calc (Finset.univ.image fun z : {z : M // z ∈ F1 k ∪ F2 k} => (⟨k, z⟩ : ι)).card
              ≤ (Finset.univ : Finset {z : M // z ∈ F1 k ∪ F2 k}).card := Finset.card_image_le
            _ = (F1 k ∪ F2 k).card := Fintype.card_coe _
            _ ≤ (F1 k).card + (F2 k).card := Finset.card_union_le _ _
            _ ≤ pstarBandPackMax C₁bar N_cov := Nat.add_le_add (hF1_card k) (hF2_card k)
      _ = activeK.card * pstarBandPackMax C₁bar N_cov := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 3 * pstarBandPackMax C₁bar N_cov := Nat.mul_le_mul_right _ hact_card
  have hcard_ι_log : (Fintype.card ι : ℝ) ≤
      (2 * Real.log (t / s) + 2) * (pstarBandPackMax C₁bar N_cov : ℝ) := by
    have hnat : Fintype.card ι ≤ (K + 1) * pstarBandPackMax C₁bar N_cov := by
      dsimp only [ι]; rw [Fintype.card_sigma]
      calc ∑ k : Fin (K + 1), Fintype.card {z : M // z ∈ F1 k ∪ F2 k}
          ≤ ∑ _k : Fin (K + 1), pstarBandPackMax C₁bar N_cov := Finset.sum_le_sum fun k _ => by
            rw [Fintype.card_coe]
            exact (Finset.card_union_le _ _).trans (Nat.add_le_add (hF1_card k) (hF2_card k))
        _ = (K + 1) * pstarBandPackMax C₁bar N_cov := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hcast : (Fintype.card ι : ℝ) ≤ ((K + 1 : ℕ) : ℝ) * (pstarBandPackMax C₁bar N_cov : ℝ) := by
      exact_mod_cast hnat
    have hKp1 : ((K + 1 : ℕ) : ℝ) ≤ 2 * Real.log (t / s) + 2 := by push_cast; linarith only [hK_log]
    exact hcast.trans (mul_le_mul_of_nonneg_right hKp1 (Nat.cast_nonneg _))
  -- Step 6: Bad-set area bound & bad-set Gaussian curvature bound.
  have hsub_bad : {q ∈ T_open | ψ q < 1} ⊆
      ⋃ i : ι, {q : M | riemannianEDistOf g (centerOf i) q < ENNReal.ofReal (3 * scaleOf i)} := by
    intro q ⟨_, hlt⟩
    obtain ⟨i, hne⟩ := pstarSmoothProductCutoff_lt_one hlt
    exact mem_iUnion.mpr ⟨i, hη_tsupp i (subset_tsupport (η i) hne)⟩
  have hArea_bad : μ {q ∈ T_open | ψ q < 1} ≤
      ENNReal.ofReal (pstarLemmaDAreaConst C₁bar N_cov * t ^ 2) := by
    have hsum_le : μ {q ∈ T_open | ψ q < 1} ≤
        ∑ i : ι, ENNReal.ofReal (9 * pstarUnitSturmConst * (scaleOf i) ^ 2) := by
      calc μ {q ∈ T_open | ψ q < 1}
          ≤ μ (⋃ i : ι, {q : M | riemannianEDistOf g (centerOf i) q < ENNReal.ofReal (3 * scaleOf i)}) :=
            measure_mono hsub_bad
        _ ≤ ∑ i : ι, μ {q : M | riemannianEDistOf g (centerOf i) q < ENNReal.ofReal (3 * scaleOf i)} :=
            measure_iUnion_fintype_le _ _
        _ ≤ ∑ i : ι, ENNReal.ofReal (9 * pstarUnitSturmConst * (scaleOf i) ^ 2) :=
            Finset.sum_le_sum fun i _ => hη_area i
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity [pstarUnitSturmConst_pos]] at hsum_le
    refine hsum_le.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [Fintype.sum_sigma]
    have h1 : ∀ k : Fin (K + 1),
        ∑ _z : {z : M // z ∈ F1 k ∪ F2 k}, 9 * pstarUnitSturmConst * (8 * pstarBandRho C₁bar s k.1) ^ 2 ≤
          ((pstarBandPackMax C₁bar N_cov : ℝ) *
            (9 * pstarUnitSturmConst * (8 * (5 / 10000000000 : ℝ)) ^ 2)) * (pstarBandR s k.1) ^ 2 := by
      intro k
      have hρk := pstarBandRho_pos hC₁_pos hs k.1
      have hrk := pstarBandR_pos hs k.1
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      have hρk_le : pstarBandRho C₁bar s k.1 ≤ (5 / 10000000000 : ℝ) * pstarBandR s k.1 := by
        rw [pstarBandRho_eq C₁bar s k.1]
        have ha : (5 / 10000000000 : ℝ) / (32 * C₁bar) ≤ 5 / 10000000000 :=
          div_le_self (by norm_num) (by linarith only [hC₁])
        nlinarith only [ha, hrk]
      have hsq : (8 * pstarBandRho C₁bar s k.1) ^ 2 ≤ (8 * (5 / 10000000000 : ℝ)) ^ 2 * (pstarBandR s k.1) ^ 2 := by
        have hb := pow_le_pow_left₀ (by linarith only [hρk])
          (show 8 * pstarBandRho C₁bar s k.1 ≤ (8 * (5 / 10000000000 : ℝ)) * pstarBandR s k.1 by linarith only [hρk_le]) 2
        linarith only [hb, show ((8 * (5 / 10000000000 : ℝ)) * pstarBandR s k.1) ^ 2 =
          (8 * (5 / 10000000000 : ℝ)) ^ 2 * (pstarBandR s k.1) ^ 2 by ring]
      have hcard : ((F1 k ∪ F2 k).card : ℝ) ≤ (pstarBandPackMax C₁bar N_cov : ℝ) := by
        exact_mod_cast (Finset.card_union_le _ _).trans (Nat.add_le_add (hF1_card k) (hF2_card k))
      have hst := pstarUnitSturmConst_pos
      calc ((F1 k ∪ F2 k).card : ℝ) * (9 * pstarUnitSturmConst * (8 * pstarBandRho C₁bar s k.1) ^ 2)
          ≤ (pstarBandPackMax C₁bar N_cov : ℝ) *
              (9 * pstarUnitSturmConst * ((8 * (5 / 10000000000 : ℝ)) ^ 2 * (pstarBandR s k.1) ^ 2)) :=
            mul_le_mul hcard (mul_le_mul_of_nonneg_left hsq (by positivity))
              (by positivity) (Nat.cast_nonneg _)
        _ = ((pstarBandPackMax C₁bar N_cov : ℝ) *
              (9 * pstarUnitSturmConst * (8 * (5 / 10000000000 : ℝ)) ^ 2)) * (pstarBandR s k.1) ^ 2 := by ring
    have hsum_r2 : ∑ k : Fin (K + 1), (pstarBandR s k.1) ^ 2 ≤ (7 / 3) * t ^ 2 := by
      rw [Fin.sum_univ_succ]
      have h0 : (pstarBandR s 0) ^ 2 ≤ t ^ 2 := by
        have h0eq : pstarBandR s 0 = 16 * s := rfl
        rw [h0eq]; exact pow_le_pow_left₀ (by positivity) ht 2
      have htail : ∑ j : Fin K, (pstarBandR s j.succ.1) ^ 2 = ∑ j ∈ Finset.range K, (pstarShellR s j) ^ 2 := by
        have hcongr : ∑ j : Fin K, (pstarBandR s j.succ.1) ^ 2 = ∑ j : Fin K, (pstarShellR s j.1) ^ 2 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          unfold pstarBandR; simp
        rw [hcongr]
        exact Fin.sum_univ_eq_sum_range (fun j => (pstarShellR s j) ^ 2) K
      rw [htail, Fin.val_zero]; linarith only [h0, hK_geom]
    dsimp only [scaleOf]
    unfold pstarLemmaDAreaConst
    calc ∑ k : Fin (K + 1), ∑ _z : {z : M // z ∈ F1 k ∪ F2 k}, 9 * pstarUnitSturmConst * (8 * pstarBandRho C₁bar s k.1) ^ 2
        ≤ ∑ k : Fin (K + 1), ((pstarBandPackMax C₁bar N_cov : ℝ) *
            (9 * pstarUnitSturmConst * (8 * (5 / 10000000000 : ℝ)) ^ 2)) * (pstarBandR s k.1) ^ 2 :=
          Finset.sum_le_sum fun k _ => h1 k
      _ = ((pstarBandPackMax C₁bar N_cov : ℝ) *
            (9 * pstarUnitSturmConst * (8 * (5 / 10000000000 : ℝ)) ^ 2)) *
            ∑ k : Fin (K + 1), (pstarBandR s k.1) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ ((pstarBandPackMax C₁bar N_cov : ℝ) *
            (9 * pstarUnitSturmConst * (8 * (5 / 10000000000 : ℝ)) ^ 2)) * ((7 / 3) * t ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_r2 (by positivity [pstarUnitSturmConst_pos])
      _ = (pstarBandPackMax C₁bar N_cov : ℝ) *
            (21 * pstarUnitSturmConst * (8 * (5 / 10000000000 : ℝ)) ^ 2) * t ^ 2 := by ring
  have hCurv_bad : ∫⁻ q in {q ∈ T_open | ψ q < 1}, ENNReal.ofReal (-surfaceGaussianCurvature g q) ∂μ ≤
      ENNReal.ofReal (pstarLemmaDCurvSlope C₁bar N_cov * Real.log (t / s) +
        pstarLemmaDCurvConst C₁bar N_cov) := by
    let Bi : ι → Set M := fun i => {q : M | riemannianEDistOf g (centerOf i) q < ENNReal.ofReal (3 * scaleOf i)}
    have hball_curv : ∀ i : ι, ∫⁻ q in Bi i, ENNReal.ofReal (-surfaceGaussianCurvature g q) ∂μ ≤
        ENNReal.ofReal pstarUnitSturmConst := by
      intro i
      have hsc_pos : 0 < scaleOf i := by dsimp only [scaleOf]; have := pstarBandRho_pos hC₁_pos hs i.1.1; linarith
      have hBi_meas : MeasurableSet (Bi i) := by
        exact (intrinsic_length_balls_on_every_connected_smooth_surface_are_open g (centerOf i) (by linarith only [hsc_pos])).measurableSet
      calc ∫⁻ q in Bi i, ENNReal.ofReal (-surfaceGaussianCurvature g q) ∂μ
          ≤ ∫⁻ _q in Bi i, ENNReal.ofReal ((curvOf i) ^ 2) ∂μ :=
            setLIntegral_mono' hBi_meas fun q hq => by
              refine ENNReal.ofReal_le_ofReal ?_
              have hK := minimal_nonpos_curv_scale_sq g smoothY isometric regular minimal q
              have hκ := hcurv_ball i q (le_of_lt hq)
              have hsq : surfaceCurvatureScale Y q ^ 2 ≤ (curvOf i) ^ 2 :=
                pow_le_pow_left₀ (surfaceCurvatureScale_nonnegative _ _) hκ 2
              linarith only [hK, hsq]
        _ = ENNReal.ofReal ((curvOf i) ^ 2) * μ (Bi i) := setLIntegral_const _ _
        _ ≤ ENNReal.ofReal ((curvOf i) ^ 2) * ENNReal.ofReal (9 * pstarUnitSturmConst * (scaleOf i) ^ 2) :=
            mul_le_mul' le_rfl (hη_area i)
        _ = ENNReal.ofReal ((curvOf i) ^ 2 * (9 * pstarUnitSturmConst * (scaleOf i) ^ 2)) :=
            (ENNReal.ofReal_mul (sq_nonneg _)).symm
        _ ≤ ENNReal.ofReal pstarUnitSturmConst := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hnn : 0 ≤ curvOf i * (3 * scaleOf i) := by
              have hB := pstarBandB_pos hC₁_pos hs i.1.1; dsimp only [curvOf]; positivity
            have h1 : (curvOf i * (3 * scaleOf i)) ^ 2 ≤ 1 := by nlinarith only [hBρ_all i, hnn]
            have hst := pstarUnitSturmConst_pos
            have heq : (curvOf i) ^ 2 * (9 * pstarUnitSturmConst * (scaleOf i) ^ 2) =
                (curvOf i * (3 * scaleOf i)) ^ 2 * pstarUnitSturmConst := by ring
            rw [heq]; nlinarith only [h1, hst]
    have hsum : ∫⁻ q in {q ∈ T_open | ψ q < 1}, ENNReal.ofReal (-surfaceGaussianCurvature g q) ∂μ ≤
        ∑ i : ι, ENNReal.ofReal pstarUnitSturmConst := by
      calc ∫⁻ q in {q ∈ T_open | ψ q < 1}, ENNReal.ofReal (-surfaceGaussianCurvature g q) ∂μ
          ≤ ∫⁻ q in ⋃ i : ι, Bi i, ENNReal.ofReal (-surfaceGaussianCurvature g q) ∂μ :=
            lintegral_mono_set hsub_bad
        _ ≤ ∑' i : ι, ∫⁻ q in Bi i, ENNReal.ofReal (-surfaceGaussianCurvature g q) ∂μ :=
            lintegral_iUnion_le _ _
        _ = ∑ i : ι, ∫⁻ q in Bi i, ENNReal.ofReal (-surfaceGaussianCurvature g q) ∂μ := tsum_fintype _
        _ ≤ ∑ _i : ι, ENNReal.ofReal pstarUnitSturmConst := Finset.sum_le_sum fun i _ => hball_curv i
    refine hsum.trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold pstarLemmaDCurvSlope pstarLemmaDCurvConst
    exact (mul_le_mul_of_nonneg_right hcard_ι_log pstarUnitSturmConst_pos.le).trans_eq (by ring)
  -- Step 7: Logarithmic Dirichlet energy bound.
  obtain ⟨_, hψ_int, hψ_en⟩ := pstar_product_cutoff_energy_and_area g hη_sm hη_bd hmult
    pstarSingleBumpEnergyConst_pos.le hη_en
  have hψ_en_log : ∫ q, normGradSqFun (I := 𝓘(ℝ,ℂ)) g ψ q ∂μ ≤
      pstarLemmaDEnergySlope C₁bar N_cov * Real.log (t / s) +
      pstarLemmaDEnergyConst C₁bar N_cov := by
    refine hψ_en.trans ?_
    unfold pstarLemmaDEnergySlope pstarLemmaDEnergyConst
    have hE := pstarSingleBumpEnergyConst_pos
    have hm_nn : (0 : ℝ) ≤ (pstarOverlapMultMax C₁bar N_cov : ℝ) := Nat.cast_nonneg _
    have h2 : (pstarOverlapMultMax C₁bar N_cov : ℝ) * (Fintype.card ι : ℝ) *
        pstarSingleBumpEnergyConst ≤
        (pstarOverlapMultMax C₁bar N_cov : ℝ) *
          ((2 * Real.log (t / s) + 2) * (pstarBandPackMax C₁bar N_cov : ℝ)) *
          pstarSingleBumpEnergyConst :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard_ι_log hm_nn) hE.le
    exact h2.trans_eq (by ring)
  -- Step 8: Unconditional `½`-stability on `Ω_M` via `dyadic_first_hit_separation_implies_half_stability_in_an_arbitrary_oriented_conformal_window`!
  have hm_not1 : ∀ (k : Fin (K + 1)) (m : M), m ∈ Ω_M → m ∉ VB1 k := by
    intro k m hmΩ h1
    have hρk := pstarBandRho_pos hC₁_pos hs k.1
    obtain ⟨z1, hz1F, hdz1⟩ := hF1_cov k m h1
    have hfar : ENNReal.ofReal (17 / 8 * (8 * pstarBandRho C₁bar s k.1)) < riemannianEDistOf g z1 m :=
      mem_iInter.mp hmΩ.2 ⟨k, ⟨z1, Finset.mem_union_left _ hz1F⟩⟩
    rw [riemannianEDistOf_comm] at hfar
    have hlt2 : riemannianEDistOf g m z1 < ENNReal.ofReal (17 / 8 * (8 * pstarBandRho C₁bar s k.1)) :=
      hdz1.trans ((ENNReal.ofReal_lt_ofReal_iff (by linarith only [hρk])).mpr (by linarith only [hρk]))
    exact not_lt_of_ge hfar.le hlt2
  have hm_not2 : ∀ (k : Fin (K + 1)) (m : M), m ∈ Ω_M → m ∉ VB2 k := by
    intro k m hmΩ h2
    have hρk := pstarBandRho_pos hC₁_pos hs k.1
    obtain ⟨z2, hz2F, hdz2⟩ := hF2_cov k m h2
    have hfar : ENNReal.ofReal (17 / 8 * (8 * pstarBandRho C₁bar s k.1)) < riemannianEDistOf g z2 m :=
      mem_iInter.mp hmΩ.2 ⟨k, ⟨z2, Finset.mem_union_right _ hz2F⟩⟩
    rw [riemannianEDistOf_comm] at hfar
    have hlt2 : riemannianEDistOf g m z2 < ENNReal.ofReal (17 / 8 * (8 * pstarBandRho C₁bar s k.1)) :=
      hdz2.trans ((ENNReal.ofReal_lt_ofReal_iff (by linarith only [hρk])).mpr (by linarith only [hρk]))
    exact not_lt_of_ge hfar.le hlt2
  refine ⟨ψ, Ω_M, pstarSmoothProductCutoff_smooth hη_sm, pstarSmoothProductCutoff_bounds hη_bd,
    hΩ_open, inter_subset_left, htsupp_sub, hArea_bad, hCurv_bad, hψ_int, hψ_en_log,
    fun f hfsm hfcomp hfsupp =>
      dyadic_first_hit_separation_implies_half_stability_in_an_arbitrary_oriented_conformal_window g embedded smoothY isometric regular minimal
        continuousN unit perpendicular y₀ hs ht hC₁ openSint hSint_sub hT_sub_Sint hΩ_open
        inter_subset_left hT_rad hproper_S hcurv_T hcurv_int G_band
        (fun k m hm hmΩ => by
          by_contra hnone; push Not at hnone
          exact hm_not1 k m hmΩ ⟨hm, hnone⟩)
        (fun k m hm hmΩ m_min hmS hmhb hmmin hK =>
          hm_not2 k m hmΩ ⟨hm, hm_not1 k m hmΩ, Or.inl ⟨m_min, hK, hmS, hmhb, hmmin⟩⟩)
        (fun k m hm hmΩ p₂ hp₂S τ hτ hp₂eq hfirst hK =>
          hm_not2 k m hmΩ ⟨hm, hm_not1 k m hmΩ, Or.inr ⟨p₂, hK, hp₂S, τ, hτ, hp₂eq, hfirst⟩⟩)
        D onY analytic conformal immersed injective aligned (fun m hm=>covers m hm.1) hfsm hfcomp hfsupp⟩


end MainTheorem
end PStarSurfaceLemmaD
end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.arbitrary_genus_dyadic_region_in_one_oriented_conformal_window_has_a_half_stable_cutoff_with_quadratic_bad_area_and_log_energy
