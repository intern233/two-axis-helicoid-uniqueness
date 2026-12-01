import TwoAxisHelicoid.PStarSurfaceRadialRay
import TwoAxisHelicoid.PStarSurfaceInterleaved
import TwoAxisHelicoid.PStarSurfaceLogGraph
import TwoAxisHelicoid.PStarSurfacePolarWedge
import TwoAxisHelicoid.PStarSurfaceSturm
import TwoAxisHelicoid.GaussPolarImmersion

/-!
# Surface Bridge Module 3B-3A: Radial Minimizing Geodesics on `g.Ψ` and `oh.Ψ₂`

Constructs the two radial minimizing geodesics `γ₁, γ₂` in the normal exponential chart of `y₀`
ending on the middle turns of `g.Ψ` and `oh.Ψ₂` at radius `2 * t`, and proves:

* `pstar_surface_log_graph_radial_dist`: sharp radial-ray height and intrinsic distance bounds
  `|u(x₂ + θ I) - u(x₁ + θ I)| ≤ ε (e^{x₂} - e^{x₁})` and `d ≤ (1 + ε) (e^{x₂} - e^{x₁})`.
* `pstar_orth_shifted_gaussPolarImmersion`: `GaussPolarImmersion` for `z ↦ T (Y (exp_{y₀} z) - Y y₀)`.
* `pstar_radial_ray_backward_turning`: backward turning bootstrap on `[a, b]` from `r b = lam * R₀`.
* `pstar_surface_multigraph_radial_ray`: unified radial geodesic theorem on any smooth injective
  `AlmostFlatMultigraph` with `r^{1/4}` curvature decay on its middle `±2π` turns, yielding:
  - unit direction `u_dir`, `L ∈ [2 t, 5 t / 2)`, `a₁ ≤ a₄ < R_in < L`,
  - continuous lift `w_ray : [a₁, L] → ℂ` staying in `|Im w - θ_mid| < π + 1/10`,
  - strict radial monotonicity on `[a₄, L]` and continuous radial-graph function
    `φ : [log(4 λ R₀), log(2 t)] → ℝ`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
section PStarSurfaceGeodesics

open Set Function Bundle Manifold Complex Filter Metric MeasureTheory Topology Matrix
  InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Analysis
open scoped Manifold ContDiff Topology ENNReal Matrix RealInnerProductSpace Interval

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]

/-! ## 1. Sharp Radial-Ray Height & Intrinsic Distance Bound on a Log-Graph -/

private theorem pstar_geo_log_graph_fderiv (u : ℂ → ℝ) {w : ℂ} (hu : DifferentiableAt ℝ u w) (v : ℂ) :
    fderiv ℝ (logarithmicGraph u) w v =
      ![(Complex.exp w * v).re, (Complex.exp w * v).im, fderiv ℝ u w v] := by
  let mulE : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.mul ℝ ℂ) (Complex.exp w)
  have he : HasFDerivAt Complex.exp mulE w :=
    ((Complex.hasDerivAt_exp w).hasFDerivAt.restrictScalars ℝ).congr_fderiv
      (by ext x; simp [mulE, mul_comm])
  have hpi : HasFDerivAt (logarithmicGraph u)
      (ContinuousLinearMap.pi ![Complex.reCLM.comp mulE,
        Complex.imCLM.comp mulE, fderiv ℝ u w]) w := by
    rw [hasFDerivAt_pi]; intro i; fin_cases i
    · exact Complex.reCLM.hasFDerivAt.comp w he
    · exact Complex.imCLM.hasFDerivAt.comp w he
    · exact hu.hasFDerivAt
  rw [hpi.fderiv]; ext i; fin_cases i <;> rfl

/-- Sharp radial-ray height and intrinsic distance bound on a smooth log-graph:
along `x ↦ Ψ (x + θ I)` for `x₁ ≤ x₂`:
1. `|u(x₂ + θ I) - u(x₁ + θ I)| ≤ ε * (e^{x₂} - e^{x₁})`.
2. `riemannianEDistOf g (Ψ(x₁ + θ I)) (Ψ(x₂ + θ I)) ≤ ENNReal.ofReal ((1 + ε) * (e^{x₂} - e^{x₁}))`. -/
theorem pstar_surface_log_graph_radial_dist [T2Space M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (embedded : IsEmbedding Y)
    (smoothY : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (q : M) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q w⟫ =
        g.inner q v w)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (y₀ : M) {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} (horth : ∀ a b, T a ⬝ᵥ T b = a ⬝ᵥ b)
    {Ψ : ℂ → M} {u : ℂ → ℝ} {U : Set ℂ} (openU : IsOpen U)
    (hsmooth : ∀ w ∈ U, ContDiffAt ℝ ∞ u w)
    (hgraph : ∀ w ∈ U, T (Y (Ψ w) - Y y₀) = logarithmicGraph u w)
    {x₁ x₂ θ ε : ℝ} (hx : x₁ ≤ x₂) (hε : 0 ≤ ε)
    (hseg : ∀ x ∈ Icc x₁ x₂, (x : ℂ) + (θ : ℂ) * I ∈ U)
    (hslope : ∀ x ∈ Icc x₁ x₂, ‖utsMgSlope u ((x : ℂ) + (θ : ℂ) * I)‖ ≤ ε) :
    |u ((x₂ : ℂ) + (θ : ℂ) * I) - u ((x₁ : ℂ) + (θ : ℂ) * I)| ≤
      ε * (Real.exp x₂ - Real.exp x₁) ∧
    riemannianEDistOf g (Ψ ((x₁ : ℂ) + (θ : ℂ) * I)) (Ψ ((x₂ : ℂ) + (θ : ℂ) * I)) ≤
      ENNReal.ofReal ((1 + ε) * (Real.exp x₂ - Real.exp x₁)) := by
  let γc : ℝ → ℂ := fun x => (x : ℂ) + (θ : ℂ) * I
  have hγc_d : ∀ x : ℝ, HasDerivAt γc 1 x := fun x => by
    simpa [γc] using (hasDerivAt_id x).ofReal_comp.add_const ((θ : ℂ) * I)
  have hdu_bd : ∀ x ∈ Icc x₁ x₂, |fderiv ℝ u (γc x) 1| ≤ ε * Real.exp x := by
    intro x hx_mem
    have hgrad_le : ‖utsMgGrad u (γc x)‖ ≤ ε * Real.exp x := by
      have hre : (γc x).re = x := by simp [γc]
      rw [uts_mg_grad_norm_eq, hre, mul_comm]
      exact mul_le_mul_of_nonneg_right (hslope x hx_mem) (Real.exp_pos _).le
    have hre1 : fderiv ℝ u (γc x) 1 = (utsMgGrad u (γc x)).re := by simp [utsMgGrad]
    rw [hre1]; exact (Complex.abs_re_le_norm _).trans hgrad_le
  have hexp_int : ∫ x in x₁..x₂, Real.exp x = Real.exp x₂ - Real.exp x₁ := by
    rw [integral_exp]
  constructor
  · have hd : ∀ x ∈ uIcc x₁ x₂, HasDerivAt (u ∘ γc) (fderiv ℝ u (γc x) 1) x := fun x hx_m => by
      rw [uIcc_of_le hx] at hx_m
      exact ((hsmooth _ (hseg x hx_m)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt x (hγc_d x)
    have hcont : ContinuousOn (fun x => fderiv ℝ u (γc x) 1) (Icc x₁ x₂) := by
      intro x hx_m
      have hfd_c : ContinuousAt (fderiv ℝ u) (γc x) :=
        ((hsmooth _ (hseg x hx_m)).fderiv_right (m := (1 : ℕ∞)) (by simp)).continuousAt
      have hcγ : ContinuousAt γc x := (hγc_d x).continuousAt
      exact ((hfd_c.comp hcγ).clm_apply continuousAt_const).continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable_of_Icc hx)
    change |(u ∘ γc) x₂ - (u ∘ γc) x₁| ≤ _
    rw [← hftc, ← Real.norm_eq_abs]
    calc ‖∫ x in x₁..x₂, fderiv ℝ u (γc x) 1‖
        ≤ ∫ x in x₁..x₂, ‖fderiv ℝ u (γc x) 1‖ := intervalIntegral.norm_integral_le_integral_norm hx
      _ ≤ ∫ x in x₁..x₂, ε * Real.exp x :=
          intervalIntegral.integral_mono_on hx (hcont.norm.intervalIntegrable_of_Icc hx)
            ((continuous_const.mul Real.continuous_exp).intervalIntegrable _ _)
            fun x hx_m => by simpa [Real.norm_eq_abs] using hdu_bd x hx_m
      _ = ε * (Real.exp x₂ - Real.exp x₁) := by rw [intervalIntegral.integral_const_mul, hexp_int]
  · let γ : ℝ → M := Ψ ∘ γc
    have hYΨ_eq : ∀ w ∈ U, Y (Ψ w) = Y y₀ + T.symm (logarithmicGraph u w) := fun w hw => by
      have h1 := congrArg T.symm (hgraph w hw); rw [T.symm_apply_apply] at h1; rw [← h1]; abel
    have hYΨ_sm : ∀ w ∈ U, ContDiffAt ℝ ∞ (Y ∘ Ψ) w := fun w hw => by
      have hev : Y ∘ Ψ =ᶠ[𝓝 w] fun z => Y y₀ + T.symm (logarithmicGraph u z) := by
        filter_upwards [openU.mem_nhds hw] with z hz; exact hYΨ_eq z hz
      exact (contDiffAt_const.add (T.symm.contDiff.contDiffAt.comp w
        (logarithmicGraph_contDiffAt (hsmooth w hw)))).congr_of_eventuallyEq hev
    have hΨ_sm : ∀ w ∈ U, ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ Ψ w := fun w hw => by
      have hcΨ : ContinuousAt Ψ w := embedded.isInducing.continuousAt_iff.mpr (hYΨ_sm w hw).continuousAt
      have hchart := embedded_surface_parameter_chart_smooth embedded (regular (Ψ w))
        (mem_chart_source ℂ (Ψ w)) (hYΨ_sm w hw)
      rw [contMDiffAt_iff]; exact ⟨hcΨ, by simpa [extChartAt, chartAt] using hchart.contDiffWithinAt⟩
    have hγc_sm : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) ∞ γc :=
      (Complex.ofRealCLM.contDiff.add contDiff_const).contMDiff
    have hγC1 : ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) 1 γ (Icc x₁ x₂) := fun x hx_m =>
      (((hΨ_sm _ (hseg x hx_m)).comp x hγc_sm.contMDiffAt).of_le (by simp)).contMDiffWithinAt
    let _ : RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ) : M → Type _) := ⟨g.toRiemannianMetric⟩
    have hle : riemannianEDistOf g (Ψ (γc x₁)) (Ψ (γc x₂)) ≤
        Manifold.pathELength (I := 𝓘(ℝ,ℂ)) (M := M) γ x₁ x₂ :=
      Manifold.riemannianEDist_le_pathELength hγC1 rfl rfl hx
    rw [← riemannianCurveELength_eq_pathELength g] at hle
    refine hle.trans ?_
    unfold riemannianCurveELength
    have hspeed_le : ∀ x ∈ Icc x₁ x₂, riemannianCurveSpeed g γ x ≤ (1 + ε) * Real.exp x := by
      intro x hx_m
      have hmdX := (coordinateToEuclidean.contDiff.contMDiff.comp smoothY).mdifferentiable (by simp) (γ x)
      have hmdγ : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ x :=
        ((hΨ_sm _ (hseg x hx_m)).comp x hγc_sm.contMDiffAt).mdifferentiableAt (by simp)
      have hchain := mfderiv_comp x hmdX hmdγ
      have hev : (coordinateToEuclidean ∘ Y) ∘ γ =ᶠ[𝓝 x]
          fun s => coordinateToEuclidean (Y y₀) +
            coordinateToEuclidean (T.symm (logarithmicGraph u (γc s))) := by
        filter_upwards [(hγc_sm.continuous.isOpen_preimage U openU).mem_nhds (hseg x hx_m)] with s hs
        change coordinateToEuclidean (Y (Ψ (γc s))) = _; rw [hYΨ_eq _ hs, map_add]
      have hd0 : HasDerivAt (fun s => logarithmicGraph u (γc s))
          (fderiv ℝ (logarithmicGraph u) (γc x) 1) x := by
        simpa only [Function.comp_def] using
          ((logarithmicGraph_contDiffAt (hsmooth _ (hseg x hx_m))).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
            x (hγc_d x)
      let L : (Fin 3 → ℝ) →L[ℝ] SurfaceEuclideanSpace :=
        coordinateToEuclidean.toContinuousLinearMap.comp T.symm.toContinuousLinearMap
      have hd_Xγ : HasDerivAt ((coordinateToEuclidean ∘ Y) ∘ γ)
          (coordinateToEuclidean (T.symm (fderiv ℝ (logarithmicGraph u) (γc x) 1))) x :=
        ((L.hasFDerivAt.comp_hasDerivAt x hd0).const_add (coordinateToEuclidean (Y y₀))).congr_of_eventuallyEq hev
      have hval_sp : (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) (γ x)
          (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ x (1 : TangentSpace 𝓘(ℝ,ℝ) x)) : SurfaceEuclideanSpace) =
          coordinateToEuclidean (T.symm (fderiv ℝ (logarithmicGraph u) (γc x) 1)) := by
        have h1 := congrArg (fun L : TangentSpace 𝓘(ℝ,ℝ) x →L[ℝ]
            TangentSpace 𝓘(ℝ,SurfaceEuclideanSpace) (((coordinateToEuclidean ∘ Y) ∘ γ) x) =>
            (L (1 : TangentSpace 𝓘(ℝ,ℝ) x) : SurfaceEuclideanSpace)) hchain.symm
        refine h1.trans ?_
        rw [hd_Xγ.hasFDerivAt.hasMFDerivAt.mfderiv]
        change ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (coordinateToEuclidean (T.symm (fderiv ℝ (logarithmicGraph u) (γc x) 1))) 1 = _
        simp
      have hnorm_sp : riemannianCurveSpeed g γ x =
          ‖coordinateToEuclidean (T.symm (fderiv ℝ (logarithmicGraph u) (γc x) 1))‖ := by
        unfold riemannianCurveSpeed; rw [← isometric (γ x)]
        change Real.sqrt (@inner ℝ SurfaceEuclideanSpace _
            (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) (γ x)
              (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ x (1 : TangentSpace 𝓘(ℝ,ℝ) x)))
            (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) (γ x)
              (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ x (1 : TangentSpace 𝓘(ℝ,ℝ) x)))) = _
        rw [hval_sp, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
      rw [hnorm_sp]
      have horth_symm : ∀ a b : Fin 3 → ℝ, T.symm a ⬝ᵥ T.symm b = a ⬝ᵥ b := fun a b => by
        have h := horth (T.symm a) (T.symm b); rw [T.apply_symm_apply, T.apply_symm_apply] at h; exact h.symm
      rw [pstar_orth_norm_eq T.symm horth_symm,
        pstar_geo_log_graph_fderiv u ((hsmooth _ (hseg x hx_m)).differentiableAt (by simp)) 1]
      have hsq : ‖coordinateToEuclidean ![((Complex.exp (γc x) * 1).re),
            ((Complex.exp (γc x) * 1).im), fderiv ℝ u (γc x) 1]‖ ^ 2 ≤
          ((1 + ε) * Real.exp x) ^ 2 := by
        rw [coordinateToEuclidean_apply, EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_one]
        have hxy : (Complex.exp (γc x)).re ^ 2 + (Complex.exp (γc x)).im ^ 2 = Real.exp x ^ 2 := by
          have h1 : (Complex.exp (γc x)).re ^ 2 + (Complex.exp (γc x)).im ^ 2 = ‖Complex.exp (γc x)‖ ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]; ring
          rw [h1, Complex.norm_exp]; simp [γc]
        rw [hxy]
        have h2sq : (fderiv ℝ u (γc x) 1) ^ 2 ≤ (ε * Real.exp x) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hdu_bd x hx_m) 2
        nlinarith only [h2sq, hε, Real.exp_pos x]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    calc ∫⁻ x in Icc x₁ x₂, ENNReal.ofReal (riemannianCurveSpeed g γ x)
        ≤ ∫⁻ x in Icc x₁ x₂, ENNReal.ofReal ((1 + ε) * Real.exp x) :=
          setLIntegral_mono' measurableSet_Icc fun x hx_m => ENNReal.ofReal_le_ofReal (hspeed_le x hx_m)
      _ = ENNReal.ofReal (∫ x in Icc x₁ x₂, (1 + ε) * Real.exp x) :=
          (ofReal_integral_eq_lintegral_ofReal
            ((continuous_const.mul Real.continuous_exp).continuousOn.integrableOn_Icc)
            (ae_of_all _ fun x => mul_nonneg (by linarith only [hε]) (Real.exp_pos x).le)).symm
      _ = ENNReal.ofReal ((1 + ε) * (Real.exp x₂ - Real.exp x₁)) := by
          congr 1
          rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
            ← intervalIntegral.integral_of_le hx, intervalIntegral.integral_const_mul, hexp_int]

/-- Euclidean distance is bounded by intrinsic Riemannian distance on an isometric immersion. -/
theorem pstar_surface_dist_le_riemannianEDist
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smoothY : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (q : M) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q w⟫ =
        g.inner q v w)
    {p q : M} {R : ℝ} (hR : 0 ≤ R) (hle : riemannianEDistOf g p q ≤ ENNReal.ofReal R) :
    dist (coordinateToEuclidean (Y p)) (coordinateToEuclidean (Y q)) ≤ R := by
  have hSmoothX : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) 1 (coordinateToEuclidean ∘ Y) :=
    (coordinateToEuclidean.contDiff.contMDiff.comp smoothY).of_le (by simp)
  have h1 : edist (coordinateToEuclidean (Y p)) (coordinateToEuclidean (Y q)) ≤
      riemannianEDistOf g p q := by
    let _ : RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ) : M → Type _) := ⟨g.toRiemannianMetric⟩
    exact edist_le_riemannianEDist_of_differential_bound hSmoothX
      (fun z v => by
        change ‖mvfderiv 𝓘(ℝ,ℂ) (coordinateToEuclidean ∘ Y) z v‖ ≤ ‖v‖
        rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]
        have heq : ⟪mvfderiv 𝓘(ℝ,ℂ) (coordinateToEuclidean ∘ Y) z v,
            mvfderiv 𝓘(ℝ,ℂ) (coordinateToEuclidean ∘ Y) z v⟫ = g.inner z v v := by
          rw [← isometric z v v]; rfl
        rw [heq]; rfl) p q
  have h2 : edist (coordinateToEuclidean (Y p)) (coordinateToEuclidean (Y q)) ≤ ENNReal.ofReal R :=
    h1.trans hle
  rw [edist_dist] at h2
  exact (ENNReal.ofReal_le_ofReal_iff hR).mp h2

/-! ## 2. Shifted-Rotated `GaussPolarImmersion` & Backward Turning Bootstrap -/

/-- Produces a `GaussPolarImmersion` for the `T`-rotated, `y₀`-centered exponential immersion
`z ↦ T (Y (framedExpMap g y₀ z) - Y y₀)`. -/
theorem pstar_orth_shifted_gaussPolarImmersion [T2Space M] [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (smoothY : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (q : M) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q w⟫ =
        g.inner q v w)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (horth : ∀ a b, T a ⬝ᵥ T b = a ⬝ᵥ b)
    (y₀ : M) {R : ℝ} (hR : 0 < R)
    (domain : ∀ z ∈ ball (0 : ℂ) (3 * R), normalFrame g y₀ z ∈ expDomain g y₀)
    (nonpos : ∀ (x : M) (v Z : TangentSpace 𝓘(ℝ,ℂ) x),
      g.inner x (riemannOp (LeviCivita g) x v Z Z) v ≤ 0) :
    GaussPolarImmersion (fun z => T (Y (framedExpMap g y₀ z) - Y y₀))
      (hadamardMetricCoefficients g y₀)
      (fun z => surfaceCurvatureScale Y (framedExpMap g y₀ z)) R := by
  let b : Fin 3 → ℝ := -T (Y y₀)
  let W : M → Fin 3 → ℝ := fun q => b + T (Y q)
  have hW_eq : ∀ q : M, W q = T (Y q - Y y₀) := fun q => by
    dsimp [W, b]; rw [map_sub]; abel
  have smoothW : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ W :=
    contMDiff_const.add (T.contDiff.contMDiff.comp smoothY)
  have isometricW : ∀ (p : M) (v w : TangentSpace 𝓘(ℝ,ℂ) p),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ W) p v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ W) p w⟫ =
        g.inner p v w := by
    intro p v w
    let A : SurfaceEuclideanSpace →L[ℝ] SurfaceEuclideanSpace :=
      (coordinateToEuclidean.toContinuousLinearMap.comp T.toContinuousLinearMap).comp
        surfaceCartesianEquiv.toContinuousLinearMap
    have hfun : (coordinateToEuclidean ∘ W) =
        fun x => coordinateToEuclidean b + A ((coordinateToEuclidean ∘ Y) x) := by
      funext x; simp only [Function.comp_apply, W, A, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, map_add, surfaceCartesian_toEuclidean]; rfl
    let Yv : SurfaceEuclideanSpace :=
      mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p v
    let Yw : SurfaceEuclideanSpace :=
      mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p w
    have hderivW : ∀ (u : TangentSpace 𝓘(ℝ,ℂ) p) (Yu : SurfaceEuclideanSpace),
        Yu = mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p u →
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ W) p u : SurfaceEuclideanSpace) =
          coordinateToEuclidean (T (surfaceCartesianEquiv Yu)) := by
      intro u Yu hYu
      rw [hfun]
      have hmdY := (coordinateToEuclidean.contDiff.contMDiff.comp smoothY).mdifferentiable (by simp) p
      have hAff : HasMFDerivAt 𝓘(ℝ,SurfaceEuclideanSpace) 𝓘(ℝ,SurfaceEuclideanSpace)
          (fun y => coordinateToEuclidean b + A y) ((coordinateToEuclidean ∘ Y) p) A :=
        (A.hasFDerivAt.const_add (coordinateToEuclidean b)).hasMFDerivAt
      have hcomp := mfderiv_comp p hAff.mdifferentiableAt hmdY
      have h1 := congrArg (fun L : TangentSpace 𝓘(ℝ,ℂ) p →L[ℝ]
          TangentSpace 𝓘(ℝ,SurfaceEuclideanSpace) _ => (L u : SurfaceEuclideanSpace)) hcomp
      change (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace)
        ((fun y => coordinateToEuclidean b + A y) ∘ (coordinateToEuclidean ∘ Y)) p u :
          SurfaceEuclideanSpace) = _
      refine h1.trans ?_
      change (mfderiv 𝓘(ℝ,SurfaceEuclideanSpace) 𝓘(ℝ,SurfaceEuclideanSpace)
        (fun y => coordinateToEuclidean b + A y) ((coordinateToEuclidean ∘ Y) p) _ :
          SurfaceEuclideanSpace) = _
      rw [hAff.mfderiv]
      change A (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) p u : SurfaceEuclideanSpace) = _
      rw [← hYu]; rfl
    change @inner ℝ SurfaceEuclideanSpace _
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ W) p v : SurfaceEuclideanSpace)
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ W) p w : SurfaceEuclideanSpace) = _
    rw [hderivW v Yv rfl, hderivW w Yw rfl, pstar_orth_inner_eq T horth,
      surfaceEuclidean_toCartesian, surfaceEuclidean_toCartesian]
    exact isometric p v w
  have regularW : ∀ p, RegularImmersionChart W (chartAt ℂ p) := by
    intro p z hz
    obtain ⟨hsm, hinj⟩ := regular p z hz
    refine ⟨contDiffAt_const.add (T.contDiff.contDiffAt.comp z hsm), ?_⟩
    intro x y hxy
    have hd : ∀ u : ℂ, fderiv ℝ (W ∘ (chartAt ℂ p).symm) z u =
        T (fderiv ℝ (Y ∘ (chartAt ℂ p).symm) z u) := fun u => by
      change fderiv ℝ (fun t => b + (T ∘ (Y ∘ (chartAt ℂ p).symm)) t) z u = _
      rw [fderiv_const_add, T.comp_fderiv]; rfl
    rw [hd x, hd y] at hxy; exact hinj (T.injective hxy)
  have minimalW : ∀ p, coordinateMeanCurvature (W ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p) = 0 :=
    fun p => coordinate_minimal_orthogonal_affine T horth b (minimal p)
  have hG := exponential_gaussPolarImmersion g smoothW isometricW regularW minimalW y₀ hR domain nonpos
  have hcurv_eq : (fun z => surfaceCurvatureScale W (framedExpMap g y₀ z)) =
      (fun z => surfaceCurvatureScale Y (framedExpMap g y₀ z)) :=
    funext fun z => pstar_surface_orth_affine_curvature_scale g smoothY isometric regular minimal T horth b _
  have hF_eq : (W ∘ framedExpMap g y₀) = (fun z => T (Y (framedExpMap g y₀ z) - Y y₀)) :=
    funext fun z => hW_eq _
  rwa [hF_eq, hcurv_eq] at hG

/-- Companion backward turning bootstrap on `[a, b]`: if `r` attains its lower bound `lam * R₀` at
the right endpoint `b`, then `‖T τ - T b‖ ≤ 1 / 100` for every `τ ∈ Icc a b`. -/
theorem pstar_radial_ray_backward_turning
    {F : ℂ → Fin 3 → ℝ} {b_m : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} {κ : ℂ → ℝ} {R_exp : ℝ}
    (hG : GaussPolarImmersion F b_m κ R_exp)
    {u : ℂ} (hunit : ‖u‖ = 1)
    {C R₀ lam R_out R₂ a b : ℝ}
    (hC : 0 < C) (hR₀ : 0 < R₀) (hRout : 0 < R_out)
    (hlam : pstarFourthRootRatio C ≤ lam)
    (hR₂ : pstarFourthRootRatio C * R_out ≤ R₂)
    (ha : 0 < a) (hab : a ≤ b) (hbR : b < R_exp) (hlen : b - a ≤ 3 * R_out)
    (hκ_cont : ContinuousOn (fun τ => κ (τ • u)) (Icc a b))
    (hr_end : ‖pstarProjXY (coordinateToEuclidean (F (b • u)))‖ = lam * R₀)
    (hr_lo : ∀ τ ∈ Icc a b, lam * R₀ ≤ ‖pstarProjXY (coordinateToEuclidean (F (τ • u)))‖)
    (hr_hi : ∀ τ ∈ Icc a b, ‖pstarProjXY (coordinateToEuclidean (F (τ • u)))‖ ≤ 4 * R_out)
    (hX_le : ∀ τ ∈ Icc a b, ‖coordinateToEuclidean (F (τ • u))‖ ≤
      (11 / 10 : ℝ) * ‖pstarProjXY (coordinateToEuclidean (F (τ • u)))‖)
    (hκ_le : ∀ τ ∈ Icc a b, κ (τ • u) ≤
      C * ((‖pstarProjXY (coordinateToEuclidean (F (τ • u)))‖ / R₂) ^ (1 / 4 : ℝ) +
           (R₀ / ‖pstarProjXY (coordinateToEuclidean (F (τ • u)))‖) ^ (1 / 4 : ℝ)) /
        ‖pstarProjXY (coordinateToEuclidean (F (τ • u)))‖) :
    ∀ τ ∈ Icc a b, ‖coordinateToEuclidean (fderiv ℝ F (τ • u) u) -
      coordinateToEuclidean (fderiv ℝ F (b • u) u)‖ ≤ 1 / 100 := by
  let X : ℝ → SurfaceEuclideanSpace := fun τ => coordinateToEuclidean (F (τ • u))
  let T : ℝ → SurfaceEuclideanSpace := fun τ => coordinateToEuclidean (fderiv ℝ F (τ • u) u)
  have hmem : ∀ τ ∈ Icc a b, τ • u ∈ ball (0 : ℂ) R_exp := fun τ hτ => by
    rw [mem_ball_zero_iff, norm_smul, hunit, mul_one, Real.norm_of_nonneg (ha.le.trans hτ.1)]
    exact lt_of_le_of_lt hτ.2 hbR
  have hX_deriv : ∀ τ ∈ Icc a b, HasDerivAt X (T τ) τ := fun τ hτ =>
    hG.radial_position_hasDerivAt (hmem τ hτ)
  have hT_deriv : ∀ τ ∈ Icc a b,
      HasDerivAt T (coordinateToEuclidean (fderiv ℝ (fderiv ℝ F) (τ • u) u u)) τ := fun τ hτ =>
    hG.radial_tangent_hasDerivAt (hmem τ hτ)
  have hT_unit : ∀ τ ∈ Icc a b, ‖T τ‖ = 1 := fun τ hτ =>
    hG.radial_speed hunit (ha.trans_le hτ.1).ne' (hmem τ hτ)
  have hT_acc : ∀ τ ∈ Icc a b, ‖deriv T τ‖ ≤ κ (τ • u) := fun τ hτ => by
    rw [(hT_deriv τ hτ).deriv]
    exact hG.radial_unit_acceleration_bound hunit (ha.trans_le hτ.1) (hmem τ hτ)
  have hT_cont : ContinuousOn T (Icc a b) := fun τ hτ => (hT_deriv τ hτ).continuousAt.continuousWithinAt
  -- Step: if `‖T σ - T b‖ ≤ 1 / 50` on `[τ, b]`, then `‖T σ - T b‖ ≤ 1 / 100` on `[τ, b]`.
  have hstep : ∀ τ ∈ Icc a b, (∀ σ ∈ Icc τ b, ‖T σ - T b‖ ≤ 1 / 50) →
      ∀ σ ∈ Icc τ b, ‖T σ - T b‖ ≤ 1 / 100 := by
    intro τ hτ hturn
    have hr_lo2 : ∀ σ ∈ Icc τ b, (b - σ) / 4 ≤ ‖pstarProjXY (X σ)‖ := by
      intro σ hσ
      have hσab : σ ∈ Icc a b := ⟨hτ.1.trans hσ.1, hσ.2⟩
      by_cases hnear : b - σ ≤ 4 * lam * R₀
      · have h1 := hr_lo σ hσab; linarith only [h1, hnear]
      · push Not at hnear
        let f_proj : ℝ → ℝ := fun s => ⟪X b - X s, T b⟫
        have hf_deriv : ∀ s ∈ Icc σ b, HasDerivAt f_proj (-⟪T s, T b⟫) s := fun s hs => by
          have hsab : s ∈ Icc a b := ⟨hτ.1.trans (hσ.1.trans hs.1), hs.2⟩
          have hd := ((hasDerivAt_const s (X b)).sub (hX_deriv s hsab)).inner (𝕜 := ℝ) (hasDerivAt_const s (T b))
          simpa [f_proj] using hd
        have hf_ge : ∀ s ∈ Icc σ b, (99 / 100 : ℝ) ≤ ⟪T s, T b⟫ := fun s hs => by
          have hsab : s ∈ Icc a b := ⟨hτ.1.trans (hσ.1.trans hs.1), hs.2⟩
          have hnsq : ‖T s - T b‖ ^ 2 = 2 - 2 * ⟪T s, T b⟫ := by
            rw [norm_sub_sq_real, hT_unit s hsab, hT_unit b (right_mem_Icc.mpr hab)]; ring
          have hbd : ‖T s - T b‖ ^ 2 ≤ (1 / 50 : ℝ) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hturn s ⟨hσ.1.trans hs.1, hs.2⟩) 2
          linarith only [hnsq, hbd]
        have hf_inc : (99 / 100 : ℝ) * (b - σ) ≤ f_proj σ := by
          let g_dec : ℝ → ℝ := fun s => -(f_proj s - (99 / 100 : ℝ) * (b - s))
          have hg_deriv : ∀ s ∈ Icc σ b, HasDerivAt g_dec (⟪T s, T b⟫ - 99 / 100) s := fun s hs => by
            have hlin : HasDerivAt (fun x : ℝ => (99 / 100 : ℝ) * (b - x)) (-(99 / 100 : ℝ)) s := by
              have h1 := ((hasDerivAt_const s b).sub (hasDerivAt_id s)).const_mul (99 / 100 : ℝ)
              exact h1.congr_deriv (by ring)
            exact ((hf_deriv s hs).sub hlin).neg.congr_deriv (by ring)
          have hmono : MonotoneOn g_dec (Icc σ b) :=
            monotoneOn_of_deriv_nonneg (convex_Icc σ b)
              (fun s hs => (hg_deriv s hs).continuousAt.continuousWithinAt)
              (fun s hs => by
                have hs' : s ∈ Icc σ b := Ioo_subset_Icc_self (by rwa [interior_Icc] at hs)
                exact (hg_deriv s hs').differentiableAt.differentiableWithinAt)
              (fun s hs => by
                have hs' : s ∈ Icc σ b := Ioo_subset_Icc_self (by rwa [interior_Icc] at hs)
                rw [(hg_deriv s hs').deriv]; linarith only [hf_ge s hs'])
          have hge := hmono (left_mem_Icc.mpr hσ.2) (right_mem_Icc.mpr hσ.2) hσ.2
          have hgb : g_dec b = 0 := by simp [g_dec, f_proj]
          rw [hgb] at hge; dsimp [g_dec] at hge; linarith only [hge]
        have hXdiff : (99 / 100 : ℝ) * (b - σ) ≤ ‖X b - X σ‖ := by
          calc (99 / 100 : ℝ) * (b - σ) ≤ |⟪X b - X σ, T b⟫| := hf_inc.trans (le_abs_self _)
            _ ≤ ‖X b - X σ‖ * ‖T b‖ := abs_real_inner_le_norm _ _
            _ = ‖X b - X σ‖ := by rw [hT_unit b (right_mem_Icc.mpr hab), mul_one]
        have hXb_le : ‖X b‖ ≤ (11 / 10 : ℝ) * (lam * R₀) := by
          have h1 := hX_le b (right_mem_Icc.mpr hab); rwa [hr_end] at h1
        have hXσ_ge : ‖X b - X σ‖ ≤ ‖X b‖ + ‖X σ‖ := norm_sub_le (X b) (X σ)
        have hXσ_le : ‖X σ‖ ≤ (11 / 10 : ℝ) * ‖pstarProjXY (X σ)‖ := hX_le σ hσab
        have h4lam : 4 * (lam * R₀) < b - σ := by
          have : 4 * (lam * R₀) = 4 * lam * R₀ := by ring
          linarith only [hnear, this]
        have h1 : (99 / 100 : ℝ) * (b - σ) ≤
            (11 / 10 : ℝ) * (lam * R₀) + (11 / 10 : ℝ) * ‖pstarProjXY (X σ)‖ :=
          hXdiff.trans (hXσ_ge.trans (add_le_add hXb_le hXσ_le))
        linarith only [h1, h4lam, hσ.2]
    intro σ hσ
    have hT_cont_d : ContinuousOn (fun s => coordinateToEuclidean (fderiv ℝ (fderiv ℝ F) (s • u) u u)) (Icc σ b) := by
      have hsm2 : ContDiffOn ℝ 2 F (ball (0 : ℂ) R_exp) := fun z hz =>
        ((hG.smooth z hz).of_le (by simp)).contDiffWithinAt
      have hfd1 : ContDiffOn ℝ 1 (fderiv ℝ F) (ball (0 : ℂ) R_exp) :=
        hsm2.fderiv_of_isOpen isOpen_ball (by norm_num)
      have hfd2 : ContDiffOn ℝ 0 (fderiv ℝ (fderiv ℝ F)) (ball (0 : ℂ) R_exp) :=
        hfd1.fderiv_of_isOpen isOpen_ball (by norm_num)
      exact coordinateToEuclidean.continuous.comp_continuousOn
        (((hfd2.continuousOn.comp (continuous_id.smul continuous_const).continuousOn
          fun s hs => hmem s ⟨hτ.1.trans (hσ.1.trans hs.1), hs.2⟩).clm_apply
          continuousOn_const).clm_apply continuousOn_const)
    have hftc : T b - T σ = ∫ s in σ..b, coordinateToEuclidean (fderiv ℝ (fderiv ℝ F) (s • u) u u) :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs => hT_deriv s ⟨hτ.1.trans (hσ.1.trans (uIcc_of_le hσ.2 ▸ hs).1), (uIcc_of_le hσ.2 ▸ hs).2⟩)
        (hT_cont_d.intervalIntegrable_of_Icc hσ.2)).symm
    have hnorm_le : ‖T σ - T b‖ ≤ ∫ s in (0 : ℝ)..(b - σ), κ ((b - s) • u) := by
      rw [norm_sub_rev, hftc]
      calc ‖∫ s in σ..b, coordinateToEuclidean (fderiv ℝ (fderiv ℝ F) (s • u) u u)‖
          ≤ ∫ s in σ..b, ‖coordinateToEuclidean (fderiv ℝ (fderiv ℝ F) (s • u) u u)‖ :=
            intervalIntegral.norm_integral_le_integral_norm hσ.2
        _ ≤ ∫ s in σ..b, κ (s • u) :=
            intervalIntegral.integral_mono_on hσ.2
              (hT_cont_d.norm.intervalIntegrable_of_Icc hσ.2)
              ((hκ_cont.mono (Icc_subset_Icc (hτ.1.trans hσ.1) le_rfl)).intervalIntegrable_of_Icc hσ.2)
              fun s hs => by
                have hsab : s ∈ Icc a b := ⟨hτ.1.trans (hσ.1.trans hs.1), hs.2⟩
                rw [← (hT_deriv s hsab).deriv]; exact hT_acc s hsab
        _ = ∫ s in (0 : ℝ)..(b - σ), κ ((b - s) • u) := by
            rw [intervalIntegral.integral_comp_sub_left (fun x => κ (x • u)) b]; simp
    exact hnorm_le.trans (pstar_fourth_root_turning_bound hC hR₀ hRout hlam hR₂ (sub_nonneg.mpr hσ.2)
      (by linarith only [hσ.1, hτ.1, hlen])
      (hκ_cont.comp (continuous_const.sub continuous_id).continuousOn fun s hs =>
        ⟨by linarith only [hs.2, hσ.1, hτ.1], by linarith only [hs.1]⟩)
      (fun s hs => hr_lo (b - s) ⟨by linarith only [hs.2, hσ.1, hτ.1], by linarith only [hs.1]⟩)
      (fun s hs => by
        have h1 := hr_lo2 (b - s) ⟨by linarith only [hs.2, hσ.1], by linarith only [hs.1]⟩
        dsimp only [X] at h1
        simpa [sub_zero, sub_sub_cancel] using h1)
      (fun s hs => hr_hi (b - s) ⟨by linarith only [hs.2, hσ.1, hτ.1], by linarith only [hs.1]⟩)
      (fun s hs => hκ_le (b - s) ⟨by linarith only [hs.2, hσ.1, hτ.1], by linarith only [hs.1]⟩))
  -- Clopen bootstrap on `Icc a b` starting from `b`.
  let S_boot : Set (Icc a b) := {t | ∀ σ ∈ Icc t.1 b, ‖T σ - T b‖ ≤ 1 / 50}
  have hS_closed : IsClosed S_boot := by
    rw [← isSeqClosed_iff_isClosed]
    intro u_seq t hu hlim σ hσ
    by_cases hσt : σ = t.1
    · subst hσt
      have hcont_t : ContinuousAt (fun x : Icc a b => ‖T x.1 - T b‖) t :=
        ((continuousOn_iff_continuous_domRestrict.mp hT_cont).sub continuous_const).norm.continuousAt
      exact le_of_tendsto' (hcont_t.tendsto.comp hlim) fun n => hu n (u_seq n).1 ⟨le_rfl, (u_seq n).2.2⟩
    · have hlt : t.1 < σ := lt_of_le_of_ne hσ.1 (Ne.symm hσt)
      have hev : ∀ᶠ n in atTop, (u_seq n).1 < σ :=
        (continuous_subtype_val.tendsto t |>.comp hlim).eventually (isOpen_Iio.mem_nhds hlt)
      obtain ⟨n, hn⟩ := hev.exists
      exact hu n σ ⟨hn.le, hσ.2⟩
  have hS_open : IsOpen S_boot := by
    rw [Metric.isOpen_iff]
    intro t ht
    have htight := hstep t.1 t.2 ht
    have hcont_n : Continuous (fun x : Icc a b => ‖T x.1 - T b‖) :=
      ((continuousOn_iff_continuous_domRestrict.mp hT_cont).sub continuous_const).norm
    have ht_lt : ‖T t.1 - T b‖ < 1 / 50 := lt_of_le_of_lt (htight t.1 ⟨le_rfl, t.2.2⟩) (by norm_num)
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp (isOpen_Iio.preimage hcont_n) t ht_lt
    refine ⟨δ, hδ_pos, fun t' ht' σ hσ => ?_⟩
    by_cases hge : t.1 ≤ σ
    · exact ht σ ⟨hge, hσ.2⟩
    · push Not at hge
      have hσ_mem : σ ∈ Icc a b := ⟨t'.2.1.trans hσ.1, hσ.2⟩
      have hdist_σ : dist (⟨σ, hσ_mem⟩ : Icc a b) t < δ := by
        have hd' : |t'.1 - t.1| < δ := by simpa [Subtype.dist_eq, Real.dist_eq] using mem_ball.mp ht'
        rw [Subtype.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr hge)]
        linarith only [hσ.1, (abs_lt.mp hd').1]
      exact (hδ_ball (mem_ball.mpr hdist_σ)).le
  have instConn : ConnectedSpace (Icc a b) :=
    Subtype.connectedSpace ⟨⟨b, right_mem_Icc.mpr hab⟩, isPreconnected_Icc⟩
  have hall : S_boot = univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨⟨b, right_mem_Icc.mpr hab⟩,
    fun σ hσ => by have hσb : σ = b := le_antisymm hσ.2 hσ.1; rw [hσb, sub_self, norm_zero]; norm_num⟩
  have ha_in : (⟨a, left_mem_Icc.mpr hab⟩ : Icc a b) ∈ S_boot := by rw [hall]; trivial
  exact hstep a (left_mem_Icc.mpr hab) ha_in

/-! ## 3. Unified Single-Graph Radial Minimizing Geodesic & Radial-Graph Angle `φ` -/

/-- **Unified Single-Graph Radial Minimizing Geodesic Theorem (`pstar_surface_multigraph_radial_ray`)**:
On a `K ≤ 0` minimal plane `(M, g, Y)` (`M ≃ₜ ℂ`), given any smooth injective `AlmostFlatMultigraph`
`(T, Ψ, u, ρ₁, ρ₂, α, N_t, ε_g)` with `r^{1/4}` curvature decay on its middle `±2π` turns,
height `|u w| ≤ (1 / 10) e^{w.re}`, and anchor radius `R_in`, the minimizing geodesic `γ` from `y₀`
to `q_end = Ψ(log(2 t) + θ_mid I)` satisfies:
1. `γ` stays inside `Ψ`'s middle `±(π + 1/10)` turns on `[a₁, L]` (`r(a₁) = λ R₀`),
2. `r(γ τ)` is strictly increasing on `[a₄, L]` (`r(a₄) = 4 λ R₀`, `a₄ < R_in < 2 t ≤ L < 5 t / 2`),
3. `γ` is a continuous radial graph `w.im = φ(w.re)` on `[log(4 λ R₀), log(2 t)]` with
   `|φ x - θ_mid| < π + 1 / 10`. -/
theorem pstar_surface_multigraph_radial_ray [T2Space M] [SigmaCompactSpace M]
    [PreconnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ,ℂ) M)]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (embedded : IsEmbedding Y)
    (smoothY : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (q : M) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q w⟫ =
        g.inner q v w)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (hM : M ≃ₜ ℂ) (y₀ : M)
    {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} {Ψ : ℂ → M} {u : ℂ → ℝ}
    {ρ₁ ρ₂ α ε_g θ_mid C R₀ lam R₂ R_in t : ℝ} {N_t : ℕ}
    (mg : AlmostFlatMultigraph (fun q => Y q - Y y₀) (surfaceCurvatureScale Y) T Ψ u ρ₁ ρ₂ α N_t ε_g)
    (hinj : InjOn Ψ (almostFlatLogRegion ρ₁ ρ₂ α N_t))
    (hε_pos : 0 ≤ ε_g) (hε_le : ε_g ≤ 1 / 1000)
    (hC : 0 < C) (hR₀ : 0 < R₀) (ht : 0 < t) (hRin_pos : 0 < R_in)
    (hlam : pstarFourthRootRatio C ≤ lam)
    (hR₂ : pstarFourthRootRatio C * t ≤ R₂)
    (h4lam_t : 4 * lam * R₀ < t)
    (hρ₁_lo : 0 < ρ₁) (hρ₁_lt : ρ₁ < lam * R₀ / 2) (hρ₂_gt : 4 * t < ρ₂)
    (hR₀_lo : Real.log R₀ + 3 ≤ Real.log (lam * R₀))
    (hR₂_hi : Real.log (4 * t) ≤ Real.log R₂ - 3)
    (hθ_lo : α + 2 * Real.pi < θ_mid) (hθ_hi : θ_mid + 2 * Real.pi < α + 2 * Real.pi * (N_t : ℝ))
    (hheight : ∀ w : ℂ, Real.log (lam * R₀) - 1 ≤ w.re → w.re ≤ Real.log (4 * t) + 1 →
      |w.im - θ_mid| ≤ 2 * Real.pi → |u w| ≤ (1 / 10 : ℝ) * Real.exp w.re)
    (hcurv : ∀ w : ℂ, Real.log R₀ + 3 ≤ w.re → w.re ≤ Real.log R₂ - 3 →
      |w.im - θ_mid| ≤ 2 * Real.pi →
      surfaceCurvatureScale Y (Ψ w) ≤
        C * ((Real.exp w.re / R₂) ^ (1 / 4 : ℝ) + (R₀ / Real.exp w.re) ^ (1 / 4 : ℝ)) / Real.exp w.re)
    (hanchor : ∀ w : ℂ, Real.log (lam * R₀) ≤ w.re → w.re ≤ Real.log (4 * lam * R₀) →
      |w.im - θ_mid| ≤ 2 * Real.pi →
      riemannianEDistOf g y₀ (Ψ w) < ENNReal.ofReal R_in)
    (hend_dist : riemannianEDistOf g y₀ (Ψ ((Real.log (2 * t) : ℂ) + (θ_mid : ℂ) * I)) <
      ENNReal.ofReal (5 * t / 2))
    (hcomp9 : IsCompact {q : M | riemannianEDistOf g y₀ q ≤ ENNReal.ofReal (9 * t)}) :
    ∃ (u_dir : ℂ) (L a₁ a₄ : ℝ) (w_ray : ℝ → ℂ) (φ : ℝ → ℝ),
      ‖u_dir‖ = 1 ∧ 2 * t ≤ L ∧ L < 5 * t / 2 ∧
      0 < a₁ ∧ a₁ ≤ a₄ ∧ a₄ < R_in ∧
      framedExpMap g y₀ (L • u_dir) = Ψ ((Real.log (2 * t) : ℂ) + (θ_mid : ℂ) * I) ∧
      ContinuousOn w_ray (Icc a₁ L) ∧
      (∀ τ ∈ Icc a₁ L, Ψ (w_ray τ) = framedExpMap g y₀ (τ • u_dir) ∧
        Real.log (lam * R₀) ≤ (w_ray τ).re ∧ (w_ray τ).re ≤ Real.log (3 * t) ∧
        |(w_ray τ).im - θ_mid| < Real.pi + 1 / 10) ∧
      (w_ray L = (Real.log (2 * t) : ℂ) + (θ_mid : ℂ) * I) ∧
      (w_ray a₁).re = Real.log (lam * R₀) ∧
      (w_ray a₄).re = Real.log (4 * lam * R₀) ∧
      (∀ τ ∈ Icc a₄ L, Real.log (4 * lam * R₀) ≤ (w_ray τ).re) ∧
      StrictMonoOn (fun τ => (w_ray τ).re) (Icc a₄ L) ∧
      ContinuousOn φ (Icc (Real.log (4 * lam * R₀)) (Real.log (2 * t))) ∧
      (∀ x ∈ Icc (Real.log (4 * lam * R₀)) (Real.log (2 * t)),
        |φ x - θ_mid| < Real.pi + 1 / 10 ∧
        ∃ τ ∈ Icc a₄ L, framedExpMap g y₀ (τ • u_dir) = Ψ ((x : ℂ) + (φ x : ℂ) * I)) ∧
      (∀ τ ∈ Icc a₄ L, (w_ray τ).im = φ (w_ray τ).re) := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hlam16 : 16 ≤ lam := (pstarFourthRootRatio_ge_16 C).trans hlam
  have hlam_pos : 0 < lam := by linarith only [hlam16]
  have nonpos := minimal_nonpos_curv_sectional g smoothY isometric regular minimal
  -- Step 1: Normal ball of radius `3 * t` around `y₀`, `GaussPolarImmersion` for `F_T`, and `q_end = exp(L • u_dir)`.
  have hcomp3 : IsCompact {q : M | riemannianEDistOf g y₀ q ≤ ENNReal.ofReal (3 * t)} :=
    hcomp9.of_isClosed_subset (intrinsic_surface_closed_ball_isClosed g y₀ (by positivity))
      fun x hx => hx.trans (ENNReal.ofReal_le_ofReal (by linarith only [ht]))
  have hdom9 : ∀ z ∈ ball (0 : ℂ) (3 * (3 * t)), normalFrame g y₀ z ∈ expDomain g y₀ := fun z hz =>
    framed_exp_domain_of_compact_distance_ball g y₀ hcomp9
      (by rwa [show 3 * (3 * t) = 9 * t by ring] at hz)
  have hG := pstar_orth_shifted_gaussPolarImmersion g smoothY isometric regular minimal T mg.orthogonal
    y₀ (by positivity : 0 < 3 * t) hdom9 nonpos
  have hnorm3 : IsNormalIntrinsicBall g y₀ (3 * t) :=
    minimal_nonpos_curv_disk_normal_ball_of_plane g smoothY isometric regular minimal y₀ le_rfl
      hcomp3 isOpen_univ ((Homeomorph.Set.univ M).trans hM) (subset_univ _)
  set w_end : ℂ := (Real.log (2 * t) : ℂ) + (θ_mid : ℂ) * I
  have hwend_in : w_end ∈ almostFlatLogRegion ρ₁ ρ₂ α N_t := by
    refine ⟨?_, ?_, by simp [w_end]; linarith only [hθ_lo, hpi], by simp [w_end]; linarith only [hθ_hi, hpi]⟩
    · simp only [w_end, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
      have hlamR₀ : 0 < lam * R₀ := mul_pos hlam_pos hR₀
      exact Real.log_lt_log hρ₁_lo (by linarith only [hρ₁_lt, h4lam_t, hlamR₀, ht])
    · simp only [w_end, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
      exact Real.log_lt_log (by positivity) (by linarith only [hρ₂_gt, ht])
  have hqend_ball : riemannianEDistOf g y₀ (Ψ w_end) < ENNReal.ofReal (3 * t) :=
    hend_dist.trans ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith only [ht]))
  obtain ⟨z_end, hz_end_ball, hz_end_eq⟩ := hnorm3.surjective (Ψ w_end) hqend_ball
  set L : ℝ := ‖z_end‖
  have hL_dist : riemannianEDistOf g y₀ (Ψ w_end) = ENNReal.ofReal L := by
    rw [← hz_end_eq]; exact hnorm3.distance z_end hz_end_ball
  have hL_lt : L < 5 * t / 2 := by
    rw [hL_dist] at hend_dist
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hend_dist
  have hL_ge : 2 * t ≤ L := by
    have hX_ge : 2 * t ≤ dist (coordinateToEuclidean (Y (Ψ w_end))) (coordinateToEuclidean (Y y₀)) := by
      rw [dist_eq_norm, ← map_sub, ← pstar_orth_norm_eq T mg.orthogonal, mg.graph w_end hwend_in]
      have hsq : (2 * t) ^ 2 ≤ ‖coordinateToEuclidean (logarithmicGraph u w_end)‖ ^ 2 := by
        rw [coordinateToEuclidean_apply, EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_three, logarithmicGraph, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
        have hxy : (Complex.exp w_end).re ^ 2 + (Complex.exp w_end).im ^ 2 = (2 * t) ^ 2 := by
          have h1 : (Complex.exp w_end).re ^ 2 + (Complex.exp w_end).im ^ 2 = ‖Complex.exp w_end‖ ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]; ring
          rw [h1, Complex.norm_exp]
          have hre : w_end.re = Real.log (2 * t) := by simp [w_end]
          rw [hre, Real.exp_log (by positivity)]
        nlinarith only [hxy, sq_nonneg (u w_end)]
      exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hsq
    have hle_ed := pstar_surface_dist_le_riemannianEDist g smoothY isometric (norm_nonneg z_end) hL_dist.le
    rw [dist_comm] at hle_ed; linarith only [hX_ge, hle_ed]
  have hL_pos : 0 < L := by linarith only [hL_ge, ht]
  let u_dir : ℂ := (L⁻¹ : ℝ) • z_end
  have hu_unit : ‖u_dir‖ = 1 := by
    dsimp only [u_dir]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL_pos),
      inv_mul_cancel₀ hL_pos.ne']
  have hLu_eq : L • u_dir = z_end := by
    dsimp only [u_dir]; rw [smul_smul, mul_inv_cancel₀ hL_pos.ne', one_smul]
  -- Step 2: PartialDiffeomorph `Φ_log` of `Ψ` on `U_mid := (log(lam*R₀/2), log(4 t)) × (θ_mid - 2π, θ_mid + 2π)`.
  let U_mid : Set ℂ := almostFlatLogRegion (lam * R₀ / 2) (4 * t) (θ_mid - 2 * Real.pi) 2
  have hUmid_open : IsOpen U_mid :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        ((isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_lt Complex.continuous_im continuous_const)))
  have hUmid_sub : U_mid ⊆ almostFlatLogRegion ρ₁ ρ₂ α N_t := fun w hw =>
    ⟨(Real.log_lt_log hρ₁_lo hρ₁_lt).trans hw.1, hw.2.1.trans (Real.log_lt_log (by positivity) hρ₂_gt),
      by linarith only [hw.2.2.1, hθ_lo], by
        have h4 : w.im < θ_mid - 2 * Real.pi + 2 * Real.pi * ((2 : ℕ) : ℝ) := hw.2.2.2
        norm_num at h4; linarith only [h4, hθ_hi]⟩
  obtain ⟨Φ_log, hΦcoe, hΦsrc, -, -, -⟩ :=
    pstar_surface_log_graph_partialDiffeomorph g embedded smoothY isometric regular y₀ mg.orthogonal
      hUmid_open (hinj.mono hUmid_sub) (fun w hw => mg.smooth w (hUmid_sub hw))
      (fun w hw => mg.graph w (hUmid_sub hw))
  -- Ray functions in the `T`-rotated coordinates.
  let γ : ℝ → M := fun τ => framedExpMap g y₀ (τ • u_dir)
  let F_T : ℂ → Fin 3 → ℝ := fun z => T (Y (framedExpMap g y₀ z) - Y y₀)
  let X_T : ℝ → SurfaceEuclideanSpace := fun τ => coordinateToEuclidean (F_T (τ • u_dir))
  let T_T : ℝ → SurfaceEuclideanSpace := fun τ => coordinateToEuclidean (fderiv ℝ F_T (τ • u_dir) u_dir)
  have hmem3 : ∀ τ ∈ Icc (0 : ℝ) L, τ • u_dir ∈ ball (0 : ℂ) (3 * t) := fun τ hτ => by
    rw [mem_ball_zero_iff, norm_smul, hu_unit, mul_one, Real.norm_of_nonneg hτ.1]
    linarith only [hτ.2, hL_lt, ht]
  have hγ_cont : ContinuousOn γ (Icc 0 L) := fun τ hτ =>
    ((contMDiffAt_framedExpMap g y₀ (hdom9 _ (ball_subset_ball (by linarith only [ht]) (hmem3 τ hτ)))).continuousAt.comp
      (f := fun s : ℝ => s • u_dir) (continuous_id.smul continuous_const).continuousAt).continuousWithinAt
  -- Every point on `γ` has `‖X_T τ‖ ≤ τ < 5 t / 2 < 3 t`.
  have hXT_le_τ : ∀ τ ∈ Icc (0 : ℝ) L, ‖X_T τ‖ ≤ τ := fun τ hτ => by
    have hdist : riemannianEDistOf g y₀ (γ τ) = ENNReal.ofReal τ := by
      have h1 := hnorm3.distance (τ • u_dir) (hmem3 τ hτ)
      rwa [norm_smul, hu_unit, mul_one, Real.norm_of_nonneg hτ.1] at h1
    have hle := pstar_surface_dist_le_riemannianEDist g smoothY isometric hτ.1 hdist.le
    rw [dist_comm, dist_eq_norm, ← map_sub, ← pstar_orth_norm_eq T mg.orthogonal] at hle
    exact hle
  -- Define compact box `Box_c` inside `U_mid`: `[log(lam R₀), log(3 t)] × [θ_mid - 3π/2, θ_mid + 3π/2]`.
  let Box_c : Set ℂ := {w | Real.log (lam * R₀) ≤ w.re ∧ w.re ≤ Real.log (3 * t) ∧
    |w.im - θ_mid| ≤ 3 * Real.pi / 2}
  have hlamR₀ : 0 < lam * R₀ := mul_pos hlam_pos hR₀
  have hBox_sub : Box_c ⊆ U_mid := fun w hw => by
    have h1 : Real.log (lam * R₀ / 2) < Real.log (lam * R₀) :=
      Real.log_lt_log (by positivity) (by linarith only [hlamR₀])
    have h2 : Real.log (3 * t) < Real.log (4 * t) := Real.log_lt_log (by positivity) (by linarith only [ht])
    have him := abs_le.mp hw.2.2
    refine ⟨lt_of_lt_of_le h1 hw.1, lt_of_le_of_lt hw.2.1 h2, by linarith only [him.1, hpi], ?_⟩
    push_cast; linarith only [him.2, hpi]
  have hBox_comp : IsCompact Box_c := by
    have heq : Box_c = Complex.equivRealProdCLM.symm ''
        (Icc (Real.log (lam * R₀)) (Real.log (3 * t)) ×ˢ Icc (θ_mid - 3 * Real.pi / 2) (θ_mid + 3 * Real.pi / 2)) := by
      ext w; constructor
      · intro hw; refine ⟨(w.re, w.im), ⟨⟨hw.1, hw.2.1⟩, ?_⟩, Complex.equivRealProdCLM.symm_apply_apply w⟩
        have := abs_le.mp hw.2.2; exact ⟨by linarith only [this.1], by linarith only [this.2]⟩
      · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
        have hre : (Complex.equivRealProdCLM.symm (x, y)).re = x := rfl
        have him : (Complex.equivRealProdCLM.symm (x, y)).im = y := rfl
        refine ⟨hre.symm ▸ hx.1, hre.symm ▸ hx.2,
          abs_le.mpr ⟨by rw [him]; linarith only [hy.1], by rw [him]; linarith only [hy.2]⟩⟩
    rw [heq]; exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
  have hΨ_cont_U : ContinuousOn Ψ U_mid := by
    rw [← hΦcoe, ← hΦsrc]; exact Φ_log.contMDiffOn_toFun.continuousOn
  have hBox_img_closed : IsClosed (Ψ '' Box_c) :=
    (hBox_comp.image_of_continuousOn (hΨ_cont_U.mono hBox_sub)).isClosed
  -- Step 3: Take `a₁ := sInf {a ∈ Icc 0 L | ∀ τ ∈ Icc a L, γ τ ∈ Ψ '' Box_c}`!
  let S_stay : Set ℝ := {a ∈ Icc (0 : ℝ) L | ∀ τ ∈ Icc a L, γ τ ∈ Ψ '' Box_c}
  have hL_in_stay : L ∈ S_stay := by
    refine ⟨right_mem_Icc.mpr hL_pos.le, fun τ hτ => ?_⟩
    have hτL : τ = L := le_antisymm hτ.2 hτ.1
    rw [hτL]
    refine ⟨w_end, ⟨?_, ?_, by simp [w_end]; positivity⟩, by dsimp only [γ]; rw [hLu_eq, hz_end_eq]⟩
    · simp only [w_end, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
      exact Real.log_le_log (by positivity) (by linarith only [h4lam_t, hlamR₀, ht])
    · simp only [w_end, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
      exact Real.log_le_log (by positivity) (by linarith only [ht])
  set a₁ : ℝ := sInf S_stay
  have ha₁_ge0 : 0 ≤ a₁ := le_csInf ⟨L, hL_in_stay⟩ fun a ha => ha.1.1
  have ha₁_leL : a₁ ≤ L := csInf_le ⟨0, fun a ha => ha.1.1⟩ hL_in_stay
  have ha₁_stay : ∀ τ ∈ Icc a₁ L, γ τ ∈ Ψ '' Box_c := by
    intro τ hτ
    by_cases hgt : a₁ < τ
    · obtain ⟨a, haS, ha_lt⟩ := Real.lt_sInf_add_pos ⟨L, hL_in_stay⟩ (sub_pos.mpr hgt)
      exact haS.2 τ ⟨by linarith only [ha_lt], hτ.2⟩
    · have hτeq : τ = a₁ := le_antisymm (not_lt.mp hgt) hτ.1
      subst hτeq
      -- Limit of `γ(a_n) ∈ Ψ '' Box_c` (closed!) as `a_n ↓ a₁`.
      by_contra hnot
      have hopen_c : IsOpen ((Ψ '' Box_c)ᶜ) := hBox_img_closed.isOpen_compl
      have hnhds := (hγ_cont a₁ ⟨ha₁_ge0, ha₁_leL⟩).eventually (hopen_c.mem_nhds hnot)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hnhds
      obtain ⟨δ, hδ_pos, hδ⟩ := hnhds
      obtain ⟨a, haS, ha_lt⟩ := Real.lt_sInf_add_pos ⟨L, hL_in_stay⟩ hδ_pos
      have ha_dist : dist a a₁ < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le ⟨0, fun x hx => hx.1.1⟩ haS))]
        linarith only [ha_lt]
      exact hδ ha_dist haS.1 (haS.2 a ⟨le_rfl, haS.1.2⟩)
  -- Step 4: Continuous lift `w_ray := Φ_log.symm ∘ γ` on `[a₁, L]`!
  let w_ray : ℝ → ℂ := fun τ => Φ_log.symm (γ τ)
  have hw_ray_box : ∀ τ ∈ Icc a₁ L, w_ray τ ∈ Box_c ∧ Ψ (w_ray τ) = γ τ := by
    intro τ hτ
    obtain ⟨w, hwB, hw_eq⟩ := ha₁_stay τ hτ
    have hw_src : w ∈ Φ_log.source := hΦsrc.symm ▸ hBox_sub hwB
    have hlift : w_ray τ = w := by
      dsimp only [w_ray]; rw [← hw_eq, ← hΦcoe]; exact Φ_log.left_inv hw_src
    exact ⟨hlift ▸ hwB, hlift ▸ hw_eq⟩
  have hw_ray_cont : ContinuousOn w_ray (Icc a₁ L) :=
    Φ_log.contMDiffOn_invFun.continuousOn.comp (hγ_cont.mono (Icc_subset_Icc ha₁_ge0 le_rfl)) fun τ hτ => by
      obtain ⟨w, hwB, hw_eq⟩ := ha₁_stay τ hτ
      rw [← hw_eq, ← hΦcoe]; exact Φ_log.map_source (hΦsrc.symm ▸ hBox_sub hwB)
  have hw_ray_L : w_ray L = w_end := by
    have h1 := (hw_ray_box L (right_mem_Icc.mpr ha₁_leL)).2
    have h2 : γ L = Ψ w_end := by dsimp only [γ]; rw [hLu_eq, hz_end_eq]
    exact hinj (hUmid_sub (hBox_sub (hw_ray_box L (right_mem_Icc.mpr ha₁_leL)).1)) hwend_in (h1.trans h2)
  have ha₁_pos : 0 < a₁ := by
    by_contra h0
    have ha0 : a₁ = 0 := le_antisymm (not_lt.mp h0) ha₁_ge0
    have h0_box := hw_ray_box 0 ⟨ha0.le, hL_pos.le⟩
    have hX0 : ‖X_T 0‖ = 0 := le_antisymm (hXT_le_τ 0 (left_mem_Icc.mpr hL_pos.le)) (norm_nonneg _)
    have hgr0 := mg.graph (w_ray 0) (hUmid_sub (hBox_sub h0_box.1))
    have hFT0 : F_T ((0 : ℝ) • u_dir) = logarithmicGraph u (w_ray 0) := by
      dsimp only [F_T]; change T (Y (γ 0) - Y y₀) = _; rw [← h0_box.2]; exact hgr0
    have hr0 : ‖pstarProjXY (X_T 0)‖ = Real.exp (w_ray 0).re := by
      dsimp only [X_T]; rw [hFT0]
      have hsq : ‖pstarProjXY (coordinateToEuclidean (logarithmicGraph u (w_ray 0)))‖ ^ 2 =
          Real.exp (w_ray 0).re ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [pstarProjXY, logarithmicGraph, coordinateToEuclidean_apply]
        have h1 : (Complex.exp (w_ray 0)).re ^ 2 + (Complex.exp (w_ray 0)).im ^ 2 = ‖Complex.exp (w_ray 0)‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; ring
        rw [← sq, ← sq, h1, Complex.norm_exp]
      exact (sq_eq_sq₀ (norm_nonneg _) (Real.exp_pos _).le).mp hsq
    have hle0 := (pstarProjXY_norm_le (X_T 0)).trans hX0.le
    rw [hr0] at hle0; exact not_lt_of_ge hle0 (Real.exp_pos _)
  -- Step 5: Compute polar coords & verify all hypotheses on `[a₁, L]`, using `τ_min` trick to rule out angular exit!
  have hr_eq : ∀ τ ∈ Icc a₁ L, ‖pstarProjXY (X_T τ)‖ = Real.exp (w_ray τ).re ∧
      (X_T τ) 0 = ‖pstarProjXY (X_T τ)‖ * Real.cos (w_ray τ).im ∧
      (X_T τ) 1 = ‖pstarProjXY (X_T τ)‖ * Real.sin (w_ray τ).im ∧
      ‖X_T τ‖ ≤ (11 / 10 : ℝ) * ‖pstarProjXY (X_T τ)‖ := by
    intro τ hτ
    have hwb := hw_ray_box τ hτ
    have hgr := mg.graph (w_ray τ) (hUmid_sub (hBox_sub hwb.1))
    have hFT : F_T (τ • u_dir) = logarithmicGraph u (w_ray τ) := by
      dsimp only [F_T]; change T (Y (γ τ) - Y y₀) = _; rw [← hwb.2]; exact hgr
    have h0 : (X_T τ) 0 = Real.exp (w_ray τ).re * Real.cos (w_ray τ).im := by
      dsimp only [X_T]; rw [hFT]; simp [coordinateToEuclidean_apply, logarithmicGraph, Complex.exp_re]
    have h1 : (X_T τ) 1 = Real.exp (w_ray τ).re * Real.sin (w_ray τ).im := by
      dsimp only [X_T]; rw [hFT]; simp [coordinateToEuclidean_apply, logarithmicGraph, Complex.exp_im]
    have h2 : (X_T τ) 2 = u (w_ray τ) := by
      dsimp only [X_T]; rw [hFT]; simp [coordinateToEuclidean_apply, logarithmicGraph]
    have hr : ‖pstarProjXY (X_T τ)‖ = Real.exp (w_ray τ).re := by
      have hsq : ‖pstarProjXY (X_T τ)‖ ^ 2 = Real.exp (w_ray τ).re ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, pstarProjXY_re, pstarProjXY_im, h0, h1]
        linear_combination Real.exp (w_ray τ).re ^ 2 * Real.cos_sq_add_sin_sq (w_ray τ).im
      exact (sq_eq_sq₀ (norm_nonneg _) (Real.exp_pos _).le).mp hsq
    have hu_bd : |u (w_ray τ)| ≤ (1 / 10 : ℝ) * Real.exp (w_ray τ).re :=
      hheight (w_ray τ) (by linarith only [hwb.1.1])
        (by have := Real.log_le_log (by positivity : 0 < 3 * t) (by linarith only [ht] : 3 * t ≤ 4 * t)
            linarith only [hwb.1.2.1, this])
        (hwb.1.2.2.trans (by linarith only [hpi]))
    have hX_bd : ‖X_T τ‖ ≤ (11 / 10 : ℝ) * ‖pstarProjXY (X_T τ)‖ := by
      rw [hr]
      have hsq : ‖X_T τ‖ ^ 2 ≤ ((11 / 10 : ℝ) * Real.exp (w_ray τ).re) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, h0, h1, h2]
        have hxy : (Real.exp (w_ray τ).re * Real.cos (w_ray τ).im) ^ 2 +
            (Real.exp (w_ray τ).re * Real.sin (w_ray τ).im) ^ 2 = Real.exp (w_ray τ).re ^ 2 := by
          linear_combination Real.exp (w_ray τ).re ^ 2 * Real.cos_sq_add_sin_sq (w_ray τ).im
        have hz2 : u (w_ray τ) ^ 2 ≤ ((1 / 10 : ℝ) * Real.exp (w_ray τ).re) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu_bd 2
        nlinarith only [hxy, hz2, Real.exp_pos (w_ray τ).re]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    exact ⟨hr, by rw [hr]; exact h0, by rw [hr]; exact h1, hX_bd⟩
  -- Slope of tangent vector `T_T τ` at any `τ ∈ [a₁, L]` is `≤ 1 / 4` (since `T_T τ` is tangent to `u` with `‖∇u‖ ≤ ε_g ≤ 1/1000`).
  have hslope_T : ∀ τ ∈ Icc a₁ L, |(T_T τ) 2| ≤ (1 / 4 : ℝ) * ‖pstarProjXY (T_T τ)‖ := by
    intro τ hτ
    have hwb := hw_ray_box τ hτ
    have hw_in : w_ray τ ∈ U_mid := hBox_sub hwb.1
    have hsm_w : ContDiffAt ℝ ∞ u (w_ray τ) := mg.smooth (w_ray τ) (hUmid_sub hw_in)
    have hΨ_loc : ∀ᶠ s in 𝓝 τ, F_T (s • u_dir) = logarithmicGraph u (Φ_log.symm (γ s)) := by
      have hγ_at : ContinuousAt γ τ :=
        (contMDiffAt_framedExpMap g y₀ (hdom9 _ (ball_subset_ball (by linarith only [ht])
          (hmem3 τ ⟨ha₁_ge0.trans hτ.1, hτ.2⟩)))).continuousAt.comp (f := fun s : ℝ => s • u_dir)
          (continuous_id.smul continuous_const).continuousAt
      have hmem_tgt : γ τ ∈ Φ_log.target := by
        rw [← hwb.2, ← hΦcoe]; exact Φ_log.map_source (hΦsrc.symm ▸ hw_in)
      filter_upwards [hγ_at.eventually (Φ_log.open_target.mem_nhds hmem_tgt)] with s hs
      have hws : Φ_log.symm (γ s) ∈ U_mid := hΦsrc ▸ Φ_log.map_target hs
      have hΨs : Ψ (Φ_log.symm (γ s)) = γ s := by rw [← hΦcoe]; exact Φ_log.right_inv hs
      have hmg := mg.graph (Φ_log.symm (γ s)) (hUmid_sub hws)
      rwa [hΨs] at hmg
    have hlift_diff : DifferentiableAt ℝ (fun s => Φ_log.symm (γ s)) τ := by
      have hray_md : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) ∞ (fun s : ℝ => s • u_dir) τ :=
        (contDiff_id.smul contDiff_const).contMDiff.contMDiffAt
      have hγ_md : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) ∞ γ τ :=
        ContMDiffAt.comp (g := framedExpMap g y₀) (f := fun s : ℝ => s • u_dir) τ
          (contMDiffAt_framedExpMap g y₀ (hdom9 _ (ball_subset_ball (by linarith only [ht])
            (hmem3 τ ⟨ha₁_ge0.trans hτ.1, hτ.2⟩)))) hray_md
      have hmem_tgt : γ τ ∈ Φ_log.target := by
        rw [← hwb.2, ← hΦcoe]; exact Φ_log.map_source (hΦsrc.symm ▸ hw_in)
      exact (ContMDiffAt.comp (g := (Φ_log.symm : M → ℂ)) (f := γ) τ
        ((Φ_log.contMDiffOn_invFun _ hmem_tgt).contMDiffAt (Φ_log.open_target.mem_nhds hmem_tgt)) hγ_md).mdifferentiableAt
        (by simp) |>.differentiableAt
    have hd_comp : HasDerivAt (fun s => logarithmicGraph u (Φ_log.symm (γ s)))
        (fderiv ℝ (logarithmicGraph u) (w_ray τ) (deriv (fun s => Φ_log.symm (γ s)) τ)) τ :=
      ((logarithmicGraph_contDiffAt hsm_w).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt τ
        hlift_diff.hasDerivAt
    have hd_FT : HasDerivAt (fun s => F_T (s • u_dir)) (fderiv ℝ F_T (τ • u_dir) u_dir) τ := by
      simpa only [Function.comp_def] using
        ((hG.smooth _ (hmem3 τ ⟨ha₁_ge0.trans hτ.1, hτ.2⟩)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt τ
          (GaussPolarImmersion.ray_hasDerivAt u_dir τ)
    have hT_eq : fderiv ℝ F_T (τ • u_dir) u_dir =
        fderiv ℝ (logarithmicGraph u) (w_ray τ) (deriv (fun s => Φ_log.symm (γ s)) τ) :=
      hd_FT.unique (hd_comp.congr_of_eventuallyEq hΨ_loc)
    set v_d : ℂ := deriv (fun s => Φ_log.symm (γ s)) τ
    rw [pstar_geo_log_graph_fderiv u (hsm_w.differentiableAt (by simp)) v_d] at hT_eq
    have hproj_norm : ‖pstarProjXY (T_T τ)‖ = Real.exp (w_ray τ).re * ‖v_d‖ := by
      have hsq : ‖pstarProjXY (T_T τ)‖ ^ 2 = (Real.exp (w_ray τ).re * ‖v_d‖) ^ 2 := by
        dsimp only [T_T]; rw [hT_eq, Complex.sq_norm, Complex.normSq_apply]
        simp only [pstarProjXY_re, pstarProjXY_im, coordinateToEuclidean_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        have h1 : (Complex.exp (w_ray τ) * v_d).re ^ 2 + (Complex.exp (w_ray τ) * v_d).im ^ 2 =
            ‖Complex.exp (w_ray τ) * v_d‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; ring
        rw [← sq, ← sq, h1, norm_mul, Complex.norm_exp]
      exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    have h2_eq : (T_T τ) 2 = fderiv ℝ u (w_ray τ) v_d := by
      dsimp only [T_T]; rw [hT_eq]; simp [coordinateToEuclidean_apply]
    have hgrad_le : ‖utsMgGrad u (w_ray τ)‖ ≤ ε_g * Real.exp (w_ray τ).re := by
      have hg := mg.gradient (w_ray τ) (hUmid_sub hw_in)
      have hsq : ‖utsMgGrad u (w_ray τ)‖ ^ 2 ≤ (ε_g * Real.exp (w_ray τ).re) ^ 2 := by
        rw [uts_mg_grad_norm_sq, mul_pow, ← Real.exp_nat_mul]
        simpa [show (2 : ℕ) * (w_ray τ).re = 2 * (w_ray τ).re by ring] using hg
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    have hdu : |fderiv ℝ u (w_ray τ) v_d| ≤ ε_g * (Real.exp (w_ray τ).re * ‖v_d‖) := by
      have hinner : fderiv ℝ u (w_ray τ) v_d = ⟪utsMgGrad u (w_ray τ), v_d⟫ := by
        rw [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im]
        have hex := real_linear_complex_expansion (fderiv ℝ u (w_ray τ)) v_d
        simp only [smul_eq_mul] at hex; rw [hex]; simp [utsMgGrad]
      rw [hinner]
      calc |⟪utsMgGrad u (w_ray τ), v_d⟫| ≤ ‖utsMgGrad u (w_ray τ)‖ * ‖v_d‖ := abs_real_inner_le_norm _ _
        _ ≤ (ε_g * Real.exp (w_ray τ).re) * ‖v_d‖ := mul_le_mul_of_nonneg_right hgrad_le (norm_nonneg _)
        _ = ε_g * (Real.exp (w_ray τ).re * ‖v_d‖) := by ring
    rw [h2_eq, hproj_norm]
    exact hdu.trans (mul_le_mul_of_nonneg_right (hε_le.trans (by norm_num)) (by positivity))
  -- Curvature hypotheses on `[a₁, L]`.
  have hκ_cont_all : ContinuousOn (fun τ => surfaceCurvatureScale Y (γ τ)) (Icc a₁ L) :=
    (surfaceCurvatureScale_continuous regular minimal).comp_continuousOn
      (hγ_cont.mono (Icc_subset_Icc ha₁_ge0 le_rfl))
  have hκ_le_all : ∀ τ ∈ Icc a₁ L, surfaceCurvatureScale Y (γ τ) ≤
      C * ((‖pstarProjXY (X_T τ)‖ / R₂) ^ (1 / 4 : ℝ) + (R₀ / ‖pstarProjXY (X_T τ)‖) ^ (1 / 4 : ℝ)) /
        ‖pstarProjXY (X_T τ)‖ := by
    intro τ hτ
    have hwb := hw_ray_box τ hτ
    rw [← hwb.2, (hr_eq τ hτ).1]
    exact hcurv (w_ray τ) (hR₀_lo.trans hwb.1.1)
      (hwb.1.2.1.trans ((Real.log_le_log (by positivity) (by linarith only [ht])).trans hR₂_hi))
      (hwb.1.2.2.trans (by linarith only [hpi]))
  -- Step 6: `τ_min` trick! Find the minimum of `r(τ) = ‖pstarProjXY (X_T τ)‖` on `[a₁, L]`,
  -- apply forward + backward turning bootstraps from `τ_min` → `‖T τ - T a₁‖ ≤ 1 / 50` on `[a₁, L]`
  -- → `|Im(w_ray τ) - θ_mid| < π + 1 / 10` on `[a₁, L]` → `r(a₁) = lam * R₀`!
  have hr_cont : ContinuousOn (fun τ => ‖pstarProjXY (X_T τ)‖) (Icc a₁ L) :=
    ((Real.continuous_exp.comp Complex.continuous_re).comp_continuousOn hw_ray_cont).congr
      fun τ hτ => (hr_eq τ hτ).1
  obtain ⟨τ_min, hτ_min_mem, hτ_min_isMin⟩ :=
    isCompact_Icc.exists_isMinOn ⟨L, right_mem_Icc.mpr ha₁_leL⟩ hr_cont
  set R_min : ℝ := ‖pstarProjXY (X_T τ_min)‖
  set lam_eff : ℝ := R_min / R₀
  have hRmin_ge : lam * R₀ ≤ R_min := by
    rw [show R_min = Real.exp (w_ray τ_min).re from (hr_eq τ_min hτ_min_mem).1]
    rw [← Real.exp_log (by positivity : 0 < lam * R₀)]
    exact Real.exp_le_exp.mpr (hw_ray_box τ_min hτ_min_mem).1.1
  have hlameff_ge : lam ≤ lam_eff := (le_div_iff₀ hR₀).mpr hRmin_ge
  have hlameff_eq : lam_eff * R₀ = R_min := div_mul_cancel₀ R_min hR₀.ne'
  have hr_min_lo : ∀ τ ∈ Icc a₁ L, lam_eff * R₀ ≤ ‖pstarProjXY (X_T τ)‖ := fun τ hτ =>
    hlameff_eq.symm ▸ hτ_min_isMin hτ
  have hr_max_hi : ∀ τ ∈ Icc a₁ L, ‖pstarProjXY (X_T τ)‖ ≤ 4 * t := fun τ hτ => by
    rw [(hr_eq τ hτ).1]
    have h1 : Real.exp (w_ray τ).re ≤ 3 * t := by
      rw [← Real.exp_log (by positivity : 0 < 3 * t)]
      exact Real.exp_le_exp.mpr (hw_ray_box τ hτ).1.2.1
    linarith only [h1, ht]
  -- Forward from `τ_min` to `L`:
  have hfwd := pstar_radial_ray_turning_bootstrap hG hu_unit hC hR₀ ht (hlam.trans hlameff_ge) hR₂
    (lt_of_lt_of_le ha₁_pos hτ_min_mem.1) hτ_min_mem.2 (by linarith only [hL_lt, ht])
    (by linarith only [ha₁_pos, hτ_min_mem.1, hL_lt, ht])
    (hκ_cont_all.mono (Icc_subset_Icc hτ_min_mem.1 le_rfl))
    hlameff_eq.symm
    (fun τ hτ => hr_min_lo τ ⟨hτ_min_mem.1.trans hτ.1, hτ.2⟩)
    (fun τ hτ => hr_max_hi τ ⟨hτ_min_mem.1.trans hτ.1, hτ.2⟩)
    (fun τ hτ => (hr_eq τ ⟨hτ_min_mem.1.trans hτ.1, hτ.2⟩).2.2.2)
    (hslope_T τ_min hτ_min_mem)
    (fun τ hτ => hκ_le_all τ ⟨hτ_min_mem.1.trans hτ.1, hτ.2⟩)
  -- Backward from `τ_min` to `a₁`:
  have hbwd := pstar_radial_ray_backward_turning hG hu_unit hC hR₀ ht (hlam.trans hlameff_ge) hR₂
    ha₁_pos hτ_min_mem.1 (by linarith only [hτ_min_mem.2, hL_lt, ht])
    (by linarith only [ha₁_pos, hτ_min_mem.2, hL_lt, ht])
    (hκ_cont_all.mono (Icc_subset_Icc le_rfl hτ_min_mem.2))
    hlameff_eq.symm
    (fun τ hτ => hr_min_lo τ ⟨hτ.1, hτ.2.trans hτ_min_mem.2⟩)
    (fun τ hτ => hr_max_hi τ ⟨hτ.1, hτ.2.trans hτ_min_mem.2⟩)
    (fun τ hτ => (hr_eq τ ⟨hτ.1, hτ.2.trans hτ_min_mem.2⟩).2.2.2)
    (fun τ hτ => hκ_le_all τ ⟨hτ.1, hτ.2.trans hτ_min_mem.2⟩)
  -- Combine: `‖T_T τ - T_T L‖ ≤ 1 / 50` on `[a₁, L]`, hence `|Im(w_ray τ) - θ_mid| < π + 1 / 10` on `[a₁, L]`!
  have hturn_L : ∀ τ ∈ Icc a₁ L, ‖T_T τ - T_T L‖ ≤ 1 / 50 := fun τ hτ => by
    have hL_diff : ‖T_T L - T_T τ_min‖ ≤ 1 / 100 := hfwd.1 L (right_mem_Icc.mpr hτ_min_mem.2)
    have hτ_diff : ‖T_T τ - T_T τ_min‖ ≤ 1 / 100 := by
      rcases le_total τ τ_min with hle | hge
      · exact hbwd τ ⟨hτ.1, hle⟩
      · exact hfwd.1 τ ⟨hge, hτ.2⟩
    have htri := norm_sub_le_norm_sub_add_norm_sub (T_T τ) (T_T τ_min) (T_T L)
    rw [norm_sub_rev (T_T τ_min) (T_T L)] at htri
    linarith only [htri, hτ_diff, hL_diff]
  have hang_bound : ∀ τ ∈ Icc a₁ L, |(w_ray τ).im - θ_mid| < Real.pi + 1 / 10 := by
    intro τ hτ
    -- Apply `pstar_T5_curve_turning_cone_and_angle` backwards from `L` (`s ↦ X_T (L - s)` on `[0, L - a₁]`).
    let γ_rev : ℝ → SurfaceEuclideanSpace := fun s => X_T (L - s)
    let T_rev : ℝ → SurfaceEuclideanSpace := fun s => -T_T (L - s)
    let r_rev : ℝ → ℝ := fun s => ‖pstarProjXY (X_T (L - s))‖
    let θ_rev : ℝ → ℝ := fun s => (w_ray (L - s)).im
    have hrev_mem : ∀ s ∈ Icc (0 : ℝ) (L - a₁), L - s ∈ Icc a₁ L := fun s hs =>
      ⟨by linarith only [hs.2], by linarith only [hs.1]⟩
    set C₂_aux : ℝ := max (32 * (L - a₁)) (32 * ‖X_T L‖) + 1
    have hC₂_pos : 0 < C₂_aux := by positivity
    have hres := pstar_T5_curve_turning_cone_and_angle (ℓ := L - a₁) (δ₀ := 1 / 16)
      (C₂ := C₂_aux) (s := 1) (sub_nonneg.mpr ha₁_leL) hC₂_pos one_pos le_rfl
      (by have h1 : 32 * (L - a₁) ≤ C₂_aux := le_trans (le_max_left _ _) (by linarith only)
          linarith only [h1, sub_nonneg.mpr ha₁_leL])
      (γ := γ_rev) (T := T_rev)
      (fun s hs => by
        have h1 : HasDerivAt (fun x : ℝ => L - x) (-1 : ℝ) s :=
          ((hasDerivAt_id s).const_sub L).congr_deriv (by ring)
        have hX := hG.radial_position_hasDerivAt (hmem3 (L - s) ⟨ha₁_ge0.trans (hrev_mem s hs).1, (hrev_mem s hs).2⟩)
        have h2 : HasDerivAt γ_rev (T_rev s) s := (hX.scomp s h1).congr_deriv (neg_one_smul ℝ _)
        exact h2)
      (fun s hs => by
        dsimp only [T_rev]; rw [norm_neg]
        exact hG.radial_speed hu_unit (lt_of_lt_of_le ha₁_pos (hrev_mem s hs).1).ne'
          (hmem3 (L - s) ⟨ha₁_ge0.trans (hrev_mem s hs).1, (hrev_mem s hs).2⟩))
      (fun s hs => by
        dsimp only [T_rev]; rw [sub_zero, neg_sub_neg, norm_sub_rev]
        exact (hturn_L (L - s) (hrev_mem s hs)).trans (by norm_num))
      (by
        dsimp only [T_rev]; rw [sub_zero]
        have h1 : |(-T_T L) 2| = |(T_T L) 2| := by simp
        have h2 : Real.sqrt ((-T_T L) 0 ^ 2 + (-T_T L) 1 ^ 2) = ‖pstarProjXY (T_T L)‖ := by
          have hsq : ‖pstarProjXY (T_T L)‖ ^ 2 = (-T_T L) 0 ^ 2 + (-T_T L) 1 ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
          rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
        rw [h1, h2]; exact hslope_T L (right_mem_Icc.mpr ha₁_leL))
      (by
        dsimp [γ_rev]; rw [sub_zero]
        have h1 : 32 * ‖X_T L‖ ≤ C₂_aux := le_trans (le_max_right _ _) (by linarith only)
        linarith only [h1, norm_nonneg (X_T L)])
      (r := r_rev) (θ := θ_rev)
      ((Complex.continuous_im.comp_continuousOn hw_ray_cont).comp
        (continuous_const.sub continuous_id).continuousOn fun s hs => hrev_mem s hs)
      (fun s hs => ⟨(hr_eq (L - s) (hrev_mem s hs)).2.1, (hr_eq (L - s) (hrev_mem s hs)).2.2.1⟩)
    have hval := hres.2 (L - τ) ⟨sub_nonneg.mpr hτ.2, sub_le_sub_left hτ.1 L⟩
    dsimp [θ_rev] at hval
    rw [sub_sub_cancel, sub_zero, hw_ray_L] at hval
    simpa [w_end] using hval
  -- Step 7: Deduce `(w_ray a₁).re = log (lam * R₀)` (otherwise `a₁` would lie in the strict interior of `Box_c`!).
  have ha₁_re : (w_ray a₁).re = Real.log (lam * R₀) := by
    by_contra hne
    have hgt_lo : Real.log (lam * R₀) < (w_ray a₁).re :=
      lt_of_le_of_ne (hw_ray_box a₁ (left_mem_Icc.mpr ha₁_leL)).1.1 (Ne.symm hne)
    have hlt_hi : (w_ray a₁).re < Real.log (3 * t) := by
      have h1 : Real.exp (w_ray a₁).re ≤ L :=
        (hr_eq a₁ (left_mem_Icc.mpr ha₁_leL)).1 ▸
          (pstarProjXY_norm_le _).trans ((hXT_le_τ a₁ ⟨ha₁_ge0, ha₁_leL⟩).trans ha₁_leL)
      have h2 : Real.exp (w_ray a₁).re < 3 * t := lt_of_le_of_lt h1 (by linarith only [hL_lt, ht])
      rw [← Real.log_exp (w_ray a₁).re]; exact Real.log_lt_log (Real.exp_pos _) h2
    have hlt_ang : |(w_ray a₁).im - θ_mid| < 3 * Real.pi / 2 :=
      (hang_bound a₁ (left_mem_Icc.mpr ha₁_leL)).trans (by linarith only [hpi3])
    let Box_int : Set ℂ := {w | Real.log (lam * R₀) < w.re ∧ w.re < Real.log (3 * t) ∧
      |w.im - θ_mid| < 3 * Real.pi / 2}
    have hBi_open : IsOpen Box_int :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        ((isOpen_lt Complex.continuous_re continuous_const).inter
          (isOpen_lt (Complex.continuous_im.sub continuous_const).abs continuous_const))
    have hBi_sub : Box_int ⊆ Box_c := fun w hw => ⟨hw.1.le, hw.2.1.le, hw.2.2.le⟩
    have himg_open : IsOpen (Ψ '' Box_int) := by
      rw [← hΦcoe]
      exact image_opens_isOpen Φ_log (U := ⟨Box_int, hBi_open⟩)
        (hBi_sub.trans (hBox_sub.trans (by rw [hΦsrc])))
    have hγa₁_in : γ a₁ ∈ Ψ '' Box_int :=
      ⟨w_ray a₁, ⟨hgt_lo, hlt_hi, hlt_ang⟩, (hw_ray_box a₁ (left_mem_Icc.mpr ha₁_leL)).2⟩
    have hγ_at : ContinuousAt γ a₁ :=
      (contMDiffAt_framedExpMap g y₀ (hdom9 _ (ball_subset_ball (by linarith only [ht])
        (hmem3 a₁ ⟨ha₁_ge0, ha₁_leL⟩)))).continuousAt.comp (f := fun s : ℝ => s • u_dir)
        (continuous_id.smul continuous_const).continuousAt
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hγ_at.eventually (himg_open.mem_nhds hγa₁_in))
    set a' : ℝ := max (a₁ / 2) (a₁ - δ / 2)
    have ha'_lt : a' < a₁ := max_lt (by linarith only [ha₁_pos]) (by linarith only [hδ_pos])
    have ha'_in : a' ∈ S_stay := by
      refine ⟨⟨le_trans (by linarith only [ha₁_pos]) (le_max_left _ _), ha'_lt.le.trans ha₁_leL⟩,
        fun τ hτ => ?_⟩
      by_cases hge : a₁ ≤ τ
      · exact ha₁_stay τ ⟨hge, hτ.2⟩
      · push Not at hge
        have hd : dist τ a₁ < δ := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hge)]
          have h1 : a₁ - δ / 2 ≤ τ := (le_max_right _ _).trans hτ.1
          linarith only [h1, hδ_pos]
        exact Set.image_mono hBi_sub (hδ hd)
    exact not_lt_of_ge (csInf_le ⟨0, fun x hx => hx.1.1⟩ ha'_in) ha'_lt
  -- Step 8: Now run `pstar_radial_ray_turning_bootstrap` starting at `a₁` (where `r(a₁) = lam * R₀`!)
  -- to get strict radial monotonicity `0 < ⟪pstarProjXY (X_T τ), pstarProjXY (T_T τ)⟫` whenever `r(τ) ≥ 4 λ R₀`!
  have hboot := pstar_radial_ray_turning_bootstrap hG hu_unit hC hR₀ ht hlam hR₂
    ha₁_pos ha₁_leL (by linarith only [hL_lt, ht]) (by linarith only [ha₁_pos, hL_lt, ht])
    hκ_cont_all
    (by rw [(hr_eq a₁ (left_mem_Icc.mpr ha₁_leL)).1, ha₁_re, Real.exp_log (by positivity)])
    (fun τ hτ => by
      rw [(hr_eq τ hτ).1, ← Real.exp_log (by positivity : 0 < lam * R₀)]
      exact Real.exp_le_exp.mpr (hw_ray_box τ hτ).1.1)
    hr_max_hi
    (fun τ hτ => (hr_eq τ hτ).2.2.2)
    (hslope_T a₁ (left_mem_Icc.mpr ha₁_leL))
    hκ_le_all
  -- Step 9: Define `a₄ := sSup {τ ∈ Icc a₁ L | (w_ray τ).re ≤ log (4 * lam * R₀)}`!
  let S₄ : Set ℝ := {τ ∈ Icc a₁ L | (w_ray τ).re ≤ Real.log (4 * lam * R₀)}
  have ha₁_in_S₄ : a₁ ∈ S₄ := ⟨left_mem_Icc.mpr ha₁_leL, by
    rw [ha₁_re]; exact Real.log_le_log (by positivity) (by linarith only [hlamR₀])⟩
  set a₄ : ℝ := sSup S₄
  have ha₄_ge : a₁ ≤ a₄ := le_csSup ⟨L, fun x hx => hx.1.2⟩ ha₁_in_S₄
  have ha₄_le : a₄ ≤ L := csSup_le ⟨a₁, ha₁_in_S₄⟩ fun x hx => hx.1.2
  have hS₄_closed : IsClosed S₄ := by
    have heq : S₄ = (Subtype.val : Icc a₁ L → ℝ) ''
        {t : Icc a₁ L | (w_ray t.1).re ≤ Real.log (4 * lam * R₀)} := by
      ext τ; constructor
      · intro h; exact ⟨⟨τ, h.1⟩, h.2, rfl⟩
      · rintro ⟨t, ht, rfl⟩; exact ⟨t.2, ht⟩
    rw [heq]
    have hcl_sub : IsClosed {t : Icc a₁ L | (w_ray t.1).re ≤ Real.log (4 * lam * R₀)} :=
      isClosed_Iic.preimage (Complex.continuous_re.comp (continuousOn_iff_continuous_domRestrict.mp hw_ray_cont))
    have _ : CompactSpace (Icc a₁ L) := isCompact_iff_compactSpace.mp isCompact_Icc
    exact (hcl_sub.isCompact.image continuous_subtype_val).isClosed
  have ha₄_in_S₄ : a₄ ∈ S₄ := hS₄_closed.csSup_mem ⟨a₁, ha₁_in_S₄⟩ ⟨L, fun x hx => hx.1.2⟩
  have ha₄_ltL : a₄ < L := by
    by_contra hge
    have heq : a₄ = L := le_antisymm ha₄_le (not_lt.mp hge)
    have h1 := ha₄_in_S₄.2
    rw [heq, hw_ray_L] at h1
    have hre_end : w_end.re = Real.log (2 * t) := by simp [w_end]
    rw [hre_end] at h1
    have h2 := (Real.log_le_log_iff (by positivity) (by positivity)).mp h1
    linarith only [h2, h4lam_t, ht]
  have ha₄_re : (w_ray a₄).re = Real.log (4 * lam * R₀) := by
    refine le_antisymm ha₄_in_S₄.2 ?_
    by_contra hlt; push Not at hlt
    have hcont_re : ContinuousOn (fun τ => (w_ray τ).re) (Icc a₁ L) :=
      Complex.continuous_re.comp_continuousOn hw_ray_cont
    have hnhds := (hcont_re a₄ ⟨ha₄_ge, ha₄_le⟩).eventually (isOpen_Iio.mem_nhds hlt)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hnhds
    obtain ⟨δ, hδ_pos, hδ⟩ := hnhds
    set τ' : ℝ := min L (a₄ + δ / 2)
    have hτ'_gt : a₄ < τ' := lt_min ha₄_ltL (by linarith only [hδ_pos])
    have hτ'_in : τ' ∈ Icc a₁ L := ⟨ha₄_ge.trans hτ'_gt.le, min_le_left _ _⟩
    have hτ'_dist : dist τ' a₄ < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hτ'_gt)]
      linarith only [min_le_right L (a₄ + δ / 2), hδ_pos]
    have hτ'_S₄ : τ' ∈ S₄ := ⟨hτ'_in, (hδ hτ'_dist hτ'_in).le⟩
    exact not_lt_of_ge (le_csSup ⟨L, fun x hx => hx.1.2⟩ hτ'_S₄) hτ'_gt
  have ha₄_above : ∀ τ ∈ Icc a₄ L, Real.log (4 * lam * R₀) ≤ (w_ray τ).re := by
    intro τ hτ
    rcases eq_or_lt_of_le hτ.1 with rfl | hgt
    · exact ha₄_re.ge
    · by_contra hlt; push Not at hlt
      have hτ_in : τ ∈ S₄ := ⟨⟨ha₄_ge.trans hτ.1, hτ.2⟩, hlt.le⟩
      exact not_lt_of_ge (le_csSup ⟨L, fun x hx => hx.1.2⟩ hτ_in) hgt
  have ha₄_lt_Rin : a₄ < R_in := by
    have h1 := hanchor (w_ray a₄) (hw_ray_box a₄ ⟨ha₄_ge, ha₄_le⟩).1.1 ha₄_re.le
      ((hw_ray_box a₄ ⟨ha₄_ge, ha₄_le⟩).1.2.2.trans (by linarith only [hpi]))
    rw [(hw_ray_box a₄ ⟨ha₄_ge, ha₄_le⟩).2] at h1
    have hdist : riemannianEDistOf g y₀ (γ a₄) = ENNReal.ofReal a₄ := by
      have h := hnorm3.distance (a₄ • u_dir) (hmem3 a₄ ⟨ha₁_ge0.trans ha₄_ge, ha₄_le⟩)
      rwa [norm_smul, hu_unit, mul_one, Real.norm_of_nonneg (ha₁_ge0.trans ha₄_ge)] at h
    rw [hdist] at h1
    exact (ENNReal.ofReal_lt_ofReal_iff hRin_pos).mp h1
  -- Step 10: Strict monotonicity of `(w_ray τ).re` on `[a₄, L]` via `hboot.2.2`!
  have hstrict_re : StrictMonoOn (fun τ => (w_ray τ).re) (Icc a₄ L) := by
    let r2 : ℝ → ℝ := fun τ => ‖pstarProjXY (X_T τ)‖ ^ 2
    have hr2_deriv : ∀ τ ∈ Icc a₄ L, HasDerivAt r2 (2 * ⟪pstarProjXY (X_T τ), pstarProjXY (T_T τ)⟫) τ := by
      intro τ hτ
      have hX_d := hG.radial_position_hasDerivAt (hmem3 τ ⟨ha₁_ge0.trans (ha₄_ge.trans hτ.1), hτ.2⟩)
      have hz_d : HasDerivAt (fun s => pstarProjXY (X_T s)) (pstarProjXY (T_T τ)) τ :=
        pstarProjXY.hasFDerivAt.comp_hasDerivAt τ hX_d
      have hsq_d := hz_d.inner (𝕜 := ℝ) hz_d
      have heq_f : (fun s => ⟪pstarProjXY (X_T s), pstarProjXY (X_T s)⟫) = r2 :=
        funext fun s => real_inner_self_eq_norm_sq _
      rw [heq_f] at hsq_d
      exact hsq_d.congr_deriv (by rw [real_inner_comm]; ring)
    have hr2_pos : ∀ τ ∈ Icc a₄ L, 0 < 2 * ⟪pstarProjXY (X_T τ), pstarProjXY (T_T τ)⟫ := fun τ hτ => by
      have hge4 : 4 * lam * R₀ ≤ ‖pstarProjXY (X_T τ)‖ := by
        rw [(hr_eq τ ⟨ha₄_ge.trans hτ.1, hτ.2⟩).1, ← Real.exp_log (by positivity : 0 < 4 * lam * R₀)]
        exact Real.exp_le_exp.mpr (ha₄_above τ hτ)
      have h := hboot.2.2 τ ⟨ha₄_ge.trans hτ.1, hτ.2⟩ hge4
      linarith only [h]
    have hstrict_r2 : StrictMonoOn r2 (Icc a₄ L) :=
      strictMonoOn_of_deriv_pos (convex_Icc a₄ L)
        (fun τ hτ => (hr2_deriv τ hτ).continuousAt.continuousWithinAt)
        fun τ hτ => by
          have hτ' : τ ∈ Icc a₄ L := Ioo_subset_Icc_self (by rwa [interior_Icc] at hτ)
          rw [(hr2_deriv τ hτ').deriv]; exact hr2_pos τ hτ'
    intro τ₁ hτ₁ τ₂ hτ₂ hlt
    have h1 := hstrict_r2 hτ₁ hτ₂ hlt
    dsimp [r2] at h1
    rw [(hr_eq τ₁ ⟨ha₄_ge.trans hτ₁.1, hτ₁.2⟩).1, (hr_eq τ₂ ⟨ha₄_ge.trans hτ₂.1, hτ₂.2⟩).1] at h1
    have h2 : Real.exp (w_ray τ₁).re < Real.exp (w_ray τ₂).re := by
      nlinarith only [h1, Real.exp_pos (w_ray τ₁).re, Real.exp_pos (w_ray τ₂).re]
    exact Real.exp_lt_exp.mp h2
  -- Step 11: Invert `(w_ray τ).re` on compact `Icc a₄ L` to get continuous `φ` on `[log(4 λ R₀), log(2 t)]`!
  set x_lo : ℝ := Real.log (4 * lam * R₀)
  set x_hi : ℝ := Real.log (2 * t)
  let f_re : Icc a₄ L → Icc x_lo x_hi := fun τ =>
    ⟨(w_ray τ.1).re, ⟨ha₄_above τ.1 τ.2, by
      have h1 := hstrict_re.monotoneOn τ.2 (right_mem_Icc.mpr ha₄_le) τ.2.2
      rw [hw_ray_L] at h1; simpa [x_hi, w_end] using h1⟩⟩
  have hf_cont : Continuous f_re :=
    (Complex.continuous_re.comp (continuousOn_iff_continuous_domRestrict.mp
      (hw_ray_cont.mono (Icc_subset_Icc ha₄_ge le_rfl)))).subtype_mk _
  have hf_inj : Function.Injective f_re := fun τ₁ τ₂ h =>
    Subtype.ext (hstrict_re.injOn τ₁.2 τ₂.2 (congrArg Subtype.val h))
  have hf_surj : Function.Surjective f_re := by
    rintro ⟨x, hx⟩
    have hconn := isPreconnected_Icc.image (fun τ => (w_ray τ).re)
      (Complex.continuous_re.comp_continuousOn (hw_ray_cont.mono (Icc_subset_Icc ha₄_ge le_rfl)))
    have hmem_img : x ∈ Icc ((w_ray a₄).re) ((w_ray L).re) := by
      rw [ha₄_re, hw_ray_L]; simpa [x_lo, x_hi, w_end] using hx
    obtain ⟨τ, hτ, hτx⟩ := hconn.Icc_subset ⟨a₄, left_mem_Icc.mpr ha₄_le, rfl⟩
      ⟨L, right_mem_Icc.mpr ha₄_le, rfl⟩ hmem_img
    exact ⟨⟨τ, hτ⟩, Subtype.ext hτx⟩
  have _ : CompactSpace (Icc a₄ L) := isCompact_iff_compactSpace.mp isCompact_Icc
  let e_re : Icc a₄ L ≃ₜ Icc x_lo x_hi :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f_re ⟨hf_inj, hf_surj⟩) hf_cont
  classical
  let φ : ℝ → ℝ := fun x => if hx : x ∈ Icc x_lo x_hi then (w_ray (e_re.symm ⟨x, hx⟩).1).im else θ_mid
  have hφ_cont : ContinuousOn φ (Icc x_lo x_hi) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hcomp : Continuous (fun x : Icc x_lo x_hi => (w_ray (e_re.symm x).1).im) :=
      (Complex.continuous_im.comp (continuousOn_iff_continuous_domRestrict.mp
        (hw_ray_cont.mono (Icc_subset_Icc ha₄_ge le_rfl)))).comp e_re.symm.continuous
    refine hcomp.congr fun x => ?_
    change (w_ray (e_re.symm x).1).im = if hx : x.1 ∈ Icc x_lo x_hi then (w_ray (e_re.symm ⟨x.1, hx⟩).1).im else θ_mid
    split_ifs with h
    · rfl
    · exact absurd x.2 h
  have hφ_prop : ∀ x ∈ Icc x_lo x_hi, |φ x - θ_mid| < Real.pi + 1 / 10 ∧
      ∃ τ ∈ Icc a₄ L, framedExpMap g y₀ (τ • u_dir) = Ψ ((x : ℂ) + (φ x : ℂ) * I) := by
    intro x hx
    set τs : Icc a₄ L := e_re.symm ⟨x, hx⟩
    have hφ_eq : φ x = (w_ray τs.1).im := by
      dsimp only [φ]; split_ifs; rfl
    have hre_eq : (w_ray τs.1).re = x := by
      have h1 : e_re τs = ⟨x, hx⟩ := e_re.apply_symm_apply ⟨x, hx⟩
      exact congrArg Subtype.val h1
    have hw_eq : (x : ℂ) + (φ x : ℂ) * I = w_ray τs.1 := by
      apply Complex.ext <;> simp [hφ_eq, hre_eq]
    refine ⟨hφ_eq ▸ hang_bound τs.1 ⟨ha₄_ge.trans τs.2.1, τs.2.2⟩, τs.1, τs.2, ?_⟩
    rw [hw_eq]; exact (hw_ray_box τs.1 ⟨ha₄_ge.trans τs.2.1, τs.2.2⟩).2.symm
  have hφ_im : ∀ τ ∈ Icc a₄ L, (w_ray τ).im = φ (w_ray τ).re := by
    intro τ hτ
    have hx : (w_ray τ).re ∈ Icc x_lo x_hi := (f_re ⟨τ, hτ⟩).2
    have hφ_eq : φ (w_ray τ).re = (w_ray (e_re.symm ⟨(w_ray τ).re, hx⟩).1).im := by
      dsimp only [φ]; split_ifs; rfl
    have hsymm : e_re.symm ⟨(w_ray τ).re, hx⟩ = ⟨τ, hτ⟩ := e_re.symm_apply_apply ⟨τ, hτ⟩
    rw [hφ_eq, hsymm]
  exact ⟨u_dir, L, a₁, a₄, w_ray, φ, hu_unit, hL_ge, hL_lt, ha₁_pos, ha₄_ge, ha₄_lt_Rin,
    by rw [hLu_eq, hz_end_eq], hw_ray_cont,
    fun τ hτ => ⟨(hw_ray_box τ hτ).2, (hw_ray_box τ hτ).1.1, (hw_ray_box τ hτ).1.2.1, hang_bound τ hτ⟩,
    hw_ray_L, ha₁_re, ha₄_re, ha₄_above, hstrict_re, hφ_cont, hφ_prop, hφ_im⟩

end PStarSurfaceGeodesics
end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.pstar_surface_log_graph_radial_dist
#print axioms TwoAxisHelicoid.pstar_orth_shifted_gaussPolarImmersion
#print axioms TwoAxisHelicoid.pstar_radial_ray_backward_turning
#print axioms TwoAxisHelicoid.pstar_surface_multigraph_radial_ray
