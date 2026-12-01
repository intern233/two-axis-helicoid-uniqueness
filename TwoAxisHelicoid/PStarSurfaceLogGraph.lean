import TwoAxisHelicoid.UTSMinimalGraphLogSlope
import TwoAxisHelicoid.PartialChartIntegral
import TwoAxisHelicoid.BallChartMetricExtension
import TwoAxisHelicoid.SmoothPlaneSectionCoordinates
import TwoAxisHelicoid.PStarSurfaceCutoff
import TwoAxisHelicoid.PStarSurfacePolarWedge

/-!
# Surface Bridge Module 3B-1b: Log-Graph PartialDiffeomorph, Set Integrals, Gradients & Balls

* `pstar_surface_log_graph_partialDiffeomorph`: lifts any smooth injective log-graph `Ψ` to a
  `PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ M ∞` with exact pullback area density
  `e^{2 Re w} √(1 + ‖utsMgSlope u w‖²)`.
* `pstar_surface_log_graph_rect_setIntegral`: exact change-of-variables set integral on any
  compactly contained log-polar rectangle (arbitrary aspect ratio, via smooth bump metric extension).
* `pstar_surface_log_graph_im_grad_le`: `normGradSqFun g (β ∘ (Φ.symm ·).im) (Ψ w) ≤
  (deriv β w.im)² * (1 + ‖utsMgSlope u w‖²) / e^{2 w.re}`.
* `pstar_surface_log_graph_segment_dist` & `pstar_surface_log_graph_intrinsic_ball`: straight
  segment height/distance bounds and local intrinsic-ball containment `ℬ_{r/4}(Ψ w) ⊆ Ψ  ball w (1/2)`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
section PStarSurfaceLogGraph

open Set Function Bundle Manifold Complex Filter Metric MeasureTheory Topology Matrix
  InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Operator
  DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis
open scoped Manifold ContDiff Topology ENNReal Matrix RealInnerProductSpace Interval

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]

private theorem pstar_lg_orth_inner_eq (T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ))
    (horth : ∀ a b, T a ⬝ᵥ T b = a ⬝ᵥ b) (a b : Fin 3 → ℝ) :
    ⟪coordinateToEuclidean (T a), coordinateToEuclidean (T b)⟫ =
      ⟪coordinateToEuclidean a, coordinateToEuclidean b⟫ := by
  have hinner : ∀ x y : Fin 3 → ℝ,
      ⟪coordinateToEuclidean x, coordinateToEuclidean y⟫ = x ⬝ᵥ y := fun x y => by
    rw [coordinateToEuclidean_apply, coordinateToEuclidean_apply, EuclideanSpace.inner_toLp_toLp,
      star_trivial, dotProduct_comm]
  rw [hinner, hinner, horth]

private theorem pstar_lg_orth_norm_eq (T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ))
    (horth : ∀ a b, T a ⬝ᵥ T b = a ⬝ᵥ b) (v : Fin 3 → ℝ) :
    ‖coordinateToEuclidean (T v)‖ = ‖coordinateToEuclidean v‖ := by
  have hsq : ‖coordinateToEuclidean (T v)‖ ^ 2 = ‖coordinateToEuclidean v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, pstar_lg_orth_inner_eq T horth]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-! ## 3. Log-Graph `PartialDiffeomorph`, Pullback Metric Density, and Rectangle Set Integrals -/

private theorem pstar_logarithmicGraph_fderiv (u : ℂ → ℝ) {w : ℂ} (hu : DifferentiableAt ℝ u w)
    (v : ℂ) :
    fderiv ℝ (logarithmicGraph u) w v =
      ![(Complex.exp w * v).re, (Complex.exp w * v).im, fderiv ℝ u w v] := by
  let mulE : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.mul ℝ ℂ) (Complex.exp w)
  have he : HasFDerivAt Complex.exp mulE w := by
    have h := (Complex.hasDerivAt_exp w).hasFDerivAt.restrictScalars ℝ
    refine h.congr_fderiv ?_
    ext x; simp [mulE, mul_comm]
  have hre : HasFDerivAt (fun z => (Complex.exp z).re) (Complex.reCLM.comp mulE) w :=
    Complex.reCLM.hasFDerivAt.comp w he
  have him : HasFDerivAt (fun z => (Complex.exp z).im) (Complex.imCLM.comp mulE) w :=
    Complex.imCLM.hasFDerivAt.comp w he
  have hpi : HasFDerivAt (logarithmicGraph u)
      (ContinuousLinearMap.pi ![Complex.reCLM.comp mulE,
        Complex.imCLM.comp mulE, fderiv ℝ u w]) w := by
    rw [hasFDerivAt_pi]
    intro i; fin_cases i
    · exact hre
    · exact him
    · exact hu.hasFDerivAt
  rw [hpi.fderiv]
  ext i; fin_cases i <;> rfl

/-- Lifts any smooth injective log-graph `Ψ` on an open set `U ⊆ ℂ` to a `PartialDiffeomorph`
with exact area density `e^{2 Re w} * √(1 + ‖utsMgSlope u w‖²)`. -/
theorem pstar_surface_log_graph_partialDiffeomorph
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
    (hinj : InjOn Ψ U) (hsmooth : ∀ w ∈ U, ContDiffAt ℝ ∞ u w)
    (hgraph : ∀ w ∈ U, T (Y (Ψ w) - Y y₀) = logarithmicGraph u w) :
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ M ∞,
      (Φ : ℂ → M) = Ψ ∧
      Φ.source = U ∧
      Φ.target = Ψ '' U ∧
      (∀ w ∈ U, ∀ a b : ℂ,
        pullbackMetricCoefficients g (Φ : ℂ → M) w a b =
          Real.exp (2 * w.re) * ⟪a, b⟫ + (fderiv ℝ u w a) * (fderiv ℝ u w b)) ∧
      (∀ w ∈ U,
        metricCartesianAreaDensity (pullbackMetricCoefficients g (Φ : ℂ → M)) w =
          Real.exp (2 * w.re) * Real.sqrt (1 + ‖utsMgSlope u w‖ ^ 2)) := by
  have hYΨ_eq : ∀ w ∈ U, Y (Ψ w) = Y y₀ + T.symm (logarithmicGraph u w) := fun w hw => by
    have h1 := congrArg T.symm (hgraph w hw)
    rw [T.symm_apply_apply] at h1
    rw [← h1]; abel
  have hYΨ_sm : ∀ w ∈ U, ContDiffAt ℝ ∞ (Y ∘ Ψ) w := fun w hw => by
    have hev : Y ∘ Ψ =ᶠ[𝓝 w] fun z => Y y₀ + T.symm (logarithmicGraph u z) := by
      filter_upwards [openU.mem_nhds hw] with z hz; exact hYΨ_eq z hz
    exact (contDiffAt_const.add (T.symm.contDiff.contDiffAt.comp w
      (logarithmicGraph_contDiffAt (hsmooth w hw)))).congr_of_eventuallyEq hev
  have hΨ_sm : ∀ w ∈ U, ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ Ψ w := fun w hw => by
    have hcΨ : ContinuousAt Ψ w :=
      embedded.isInducing.continuousAt_iff.mpr (hYΨ_sm w hw).continuousAt
    have hchart := embedded_surface_parameter_chart_smooth embedded (regular (Ψ w))
      (mem_chart_source ℂ (Ψ w)) (hYΨ_sm w hw)
    rw [contMDiffAt_iff]
    exact ⟨hcΨ, by simpa [extChartAt, chartAt] using hchart.contDiffWithinAt⟩
  have hlocal : IsLocalDiffeomorphOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ Ψ U := by
    rintro ⟨w, hw⟩
    have hmdY : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) Y (Ψ w) :=
      smoothY.mdifferentiable (by simp) (Ψ w)
    have hmdΨ : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Ψ w := (hΨ_sm w hw).mdifferentiableAt (by simp)
    have hchain := mfderiv_comp w hmdY hmdΨ
    have hev : Y ∘ Ψ =ᶠ[𝓝 w] fun z => Y y₀ + T.symm (logarithmicGraph u z) := by
      filter_upwards [openU.mem_nhds hw] with z hz; exact hYΨ_eq z hz
    have hfd_eq : fderiv ℝ (Y ∘ Ψ) w =
        T.symm.toContinuousLinearMap.comp (fderiv ℝ (logarithmicGraph u) w) := by
      rw [hev.fderiv_eq, fderiv_const_add]
      exact (T.symm.hasFDerivAt.comp w
        ((logarithmicGraph_contDiffAt (hsmooth w hw)).differentiableAt (by simp)).hasFDerivAt).fderiv
    have hmf_YΨ : mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) (Y ∘ Ψ) w =
        fderiv ℝ (Y ∘ Ψ) w := ((hYΨ_sm w hw).differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt.mfderiv
    have hinj_mf : Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Ψ w) := by
      intro a b hab
      have h1 : mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) (Y ∘ Ψ) w a =
          mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) (Y ∘ Ψ) w b := by
        rw [hchain]; simp only [ContinuousLinearMap.comp_apply, hab]
      rw [hmf_YΨ] at h1
      change fderiv ℝ (Y ∘ Ψ) w a = fderiv ℝ (Y ∘ Ψ) w b at h1
      rw [hfd_eq] at h1
      exact logarithmicGraph_immersion ((hsmooth w hw).differentiableAt (by simp))
        (T.symm.injective h1)
    let D : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Ψ w
    let e := ((D.toLinearMap).linearEquivOfInjective hinj_mf rfl).toContinuousLinearEquiv
    exact DifferentialGeometry.Topology.isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible_mfderiv
      openU hw (fun z hz => (hΨ_sm z hz).contMDiffWithinAt) ⟨e, rfl⟩
  let Uop : TopologicalSpace.Opens ℂ := ⟨U, openU⟩
  let Φ := injectiveLocalPartialChart Uop hlocal hinj
  have hΦcoe : (Φ : ℂ → M) = Ψ := injectiveLocalPartialChart_coe Uop hlocal hinj
  have hΦsrc : Φ.source = U := injectiveLocalPartialChart_source Uop hlocal hinj
  have hΦtgt : Φ.target = Ψ '' U := by
    rw [← Φ.toPartialEquiv.image_source_eq_target, hΦsrc, hΦcoe]
  have hpb : ∀ w ∈ U, ∀ a b : ℂ,
      pullbackMetricCoefficients g (Φ : ℂ → M) w a b =
        Real.exp (2 * w.re) * ⟪a, b⟫ + (fderiv ℝ u w a) * (fderiv ℝ u w b) := by
    intro w hw a b
    have hmdX : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) (Ψ w) :=
      (coordinateToEuclidean.contDiff.contMDiff.comp smoothY).mdifferentiable (by simp) (Ψ w)
    have hmdΨ : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Ψ w := (hΨ_sm w hw).mdifferentiableAt (by simp)
    have hchain := mfderiv_comp w hmdX hmdΨ
    have hev : Y ∘ Ψ =ᶠ[𝓝 w] fun z => Y y₀ + T.symm (logarithmicGraph u z) := by
      filter_upwards [openU.mem_nhds hw] with z hz; exact hYΨ_eq z hz
    have hfd_Y : fderiv ℝ (Y ∘ Ψ) w =
        T.symm.toContinuousLinearMap.comp (fderiv ℝ (logarithmicGraph u) w) := by
      rw [hev.fderiv_eq, fderiv_const_add]
      exact (T.symm.hasFDerivAt.comp w
        ((logarithmicGraph_contDiffAt (hsmooth w hw)).differentiableAt (by simp)).hasFDerivAt).fderiv
    have hmf_XΨ : mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) ((coordinateToEuclidean ∘ Y) ∘ Ψ) w =
        coordinateToEuclidean.toContinuousLinearMap.comp (fderiv ℝ (Y ∘ Ψ) w) :=
      (coordinateToEuclidean.hasFDerivAt.comp w
        ((hYΨ_sm w hw).differentiableAt (by simp)).hasFDerivAt).hasMFDerivAt.mfderiv
    have hfd_X : ∀ v : ℂ,
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) (Ψ w)
          (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Ψ w v) : SurfaceEuclideanSpace) =
          coordinateToEuclidean (T.symm (fderiv ℝ (logarithmicGraph u) w v)) := fun v => by
      have h := congrArg (fun L : TangentSpace 𝓘(ℝ,ℂ) w →L[ℝ]
          TangentSpace 𝓘(ℝ,SurfaceEuclideanSpace) (((coordinateToEuclidean ∘ Y) ∘ Ψ) w) =>
          (L v : SurfaceEuclideanSpace)) hchain.symm
      change (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) (Ψ w)
          (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) Ψ w v) : SurfaceEuclideanSpace) =
          (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) ((coordinateToEuclidean ∘ Y) ∘ Ψ) w v :
            SurfaceEuclideanSpace) at h
      rw [h, hmf_XΨ]; simp only [hfd_Y]; rfl
    have horth_symm : ∀ x y : Fin 3 → ℝ, T.symm x ⬝ᵥ T.symm y = x ⬝ᵥ y := fun x y => by
      have h := horth (T.symm x) (T.symm y)
      rw [T.apply_symm_apply, T.apply_symm_apply] at h
      exact h.symm
    change g.inner (Φ w) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Φ : ℂ → M) w a)
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Φ : ℂ → M) w b) = _
    rw [hΦcoe, ← isometric (Ψ w), hfd_X a, hfd_X b]
    refine (pstar_lg_orth_inner_eq T.symm horth_symm _ _).trans ?_
    have hinner : ∀ x y : Fin 3 → ℝ,
        ⟪coordinateToEuclidean x, coordinateToEuclidean y⟫ = x ⬝ᵥ y := fun x y => by
      rw [coordinateToEuclidean_apply, coordinateToEuclidean_apply, EuclideanSpace.inner_toLp_toLp,
        star_trivial, dotProduct_comm]
    rw [hinner, pstar_logarithmicGraph_fderiv u ((hsmooth w hw).differentiableAt (by simp)) a,
      pstar_logarithmicGraph_fderiv u ((hsmooth w hw).differentiableAt (by simp)) b]
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have hprod : (Complex.exp w * a).re * (Complex.exp w * b).re +
        (Complex.exp w * a).im * (Complex.exp w * b).im = Real.exp (2 * w.re) * ⟪a, b⟫ := by
      have hre_inner : ∀ x y : ℂ, ⟪x, y⟫ = x.re * y.re + x.im * y.im := fun x y => by
        rw [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
      rw [hre_inner a b]
      simp only [Complex.mul_re, Complex.mul_im]
      have hnsq : (Complex.exp w).re ^ 2 + (Complex.exp w).im ^ 2 = Real.exp (2 * w.re) := by
        have h1 : (Complex.exp w).re ^ 2 + (Complex.exp w).im ^ 2 = ‖Complex.exp w‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; ring
        rw [h1, Complex.norm_exp, ← Real.exp_nat_mul]; congr 1
      linear_combination (a.re * b.re + a.im * b.im) * hnsq
    linarith only [hprod]
  have hdens : ∀ w ∈ U,
      metricCartesianAreaDensity (pullbackMetricCoefficients g (Φ : ℂ → M)) w =
        Real.exp (2 * w.re) * Real.sqrt (1 + ‖utsMgSlope u w‖ ^ 2) := by
    intro w hw
    unfold metricCartesianAreaDensity
    rw [hpb w hw 1 1, hpb w hw I I, hpb w hw 1 I]
    have h11 : (⟪(1 : ℂ), (1 : ℂ)⟫ : ℝ) = 1 := by simp
    have hII : (⟪I, I⟫ : ℝ) = 1 := by simp
    have h1I : (⟪(1 : ℂ), I⟫ : ℝ) = 0 := by simp
    rw [h11, hII, h1I, mul_one, mul_zero, zero_add]
    have hdet : (Real.exp (2 * w.re) + fderiv ℝ u w 1 * fderiv ℝ u w 1) *
          (Real.exp (2 * w.re) + fderiv ℝ u w I * fderiv ℝ u w I) -
        (fderiv ℝ u w 1 * fderiv ℝ u w I) ^ 2 =
        Real.exp (2 * w.re) ^ 2 * (1 + ‖utsMgSlope u w‖ ^ 2) := by
      have hsn : ‖utsMgSlope u w‖ ^ 2 = Real.exp (-2 * w.re) * (fderiv ℝ u w 1 ^ 2 + fderiv ℝ u w I ^ 2) := by
        rw [uts_mg_slope_norm, mul_pow, uts_mg_grad_norm_sq, ← Real.exp_nat_mul]
        congr 2; ring
      rw [hsn]
      have hcan : Real.exp (2 * w.re) * Real.exp (-2 * w.re) = 1 := by
        rw [← Real.exp_add]; simp
      calc (Real.exp (2 * w.re) + fderiv ℝ u w 1 * fderiv ℝ u w 1) *
              (Real.exp (2 * w.re) + fderiv ℝ u w I * fderiv ℝ u w I) -
            (fderiv ℝ u w 1 * fderiv ℝ u w I) ^ 2
          = Real.exp (2 * w.re) ^ 2 + Real.exp (2 * w.re) * (fderiv ℝ u w 1 ^ 2 + fderiv ℝ u w I ^ 2) := by ring
        _ = Real.exp (2 * w.re) ^ 2 *
              (1 + Real.exp (-2 * w.re) * (fderiv ℝ u w 1 ^ 2 + fderiv ℝ u w I ^ 2)) := by
            have h2 : Real.exp (2 * w.re) ^ 2 * Real.exp (-2 * w.re) = Real.exp (2 * w.re) := by
              rw [sq, mul_assoc, hcan, mul_one]
            linear_combination -(fderiv ℝ u w 1 ^ 2 + fderiv ℝ u w I ^ 2) * h2
    rw [hdet, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]
  exact ⟨Φ, hΦcoe, hΦsrc, hΦtgt, hpb, hdens⟩

/-- Smooth 1D plateau bump equal to `1` on `[a, b]` and `0` outside `(a - δ, b + δ)`. -/
def pstarSmoothIntervalBump (a b δ x : ℝ) : ℝ :=
  Real.smoothTransition ((x - (a - δ)) / δ) * Real.smoothTransition (((b + δ) - x) / δ)

private theorem pstarSmoothIntervalBump_props {a b δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ ∞ (pstarSmoothIntervalBump a b δ) ∧
    (∀ x, 0 ≤ pstarSmoothIntervalBump a b δ x ∧ pstarSmoothIntervalBump a b δ x ≤ 1) ∧
    (∀ x ∈ Icc a b, pstarSmoothIntervalBump a b δ x = 1) ∧
    (∀ x, x ≤ a - δ ∨ b + δ ≤ x → pstarSmoothIntervalBump a b δ x = 0) := by
  refine ⟨?_, fun x => ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      by unfold pstarSmoothIntervalBump
         nlinarith only [Real.smoothTransition.nonneg ((x - (a - δ)) / δ),
           Real.smoothTransition.le_one ((x - (a - δ)) / δ),
           Real.smoothTransition.nonneg (((b + δ) - x) / δ),
           Real.smoothTransition.le_one (((b + δ) - x) / δ)]⟩, fun x hx => ?_, fun x hx => ?_⟩
  · exact (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const δ)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const δ))
  · unfold pstarSmoothIntervalBump
    have h1 : Real.smoothTransition ((x - (a - δ)) / δ) = 1 :=
      Real.smoothTransition.one_of_one_le ((one_le_div hδ).mpr (by linarith only [hx.1]))
    have h2 : Real.smoothTransition (((b + δ) - x) / δ) = 1 :=
      Real.smoothTransition.one_of_one_le ((one_le_div hδ).mpr (by linarith only [hx.2]))
    rw [h1, h2, mul_one]
  · unfold pstarSmoothIntervalBump
    rcases hx with h1 | h2
    · have hz : Real.smoothTransition ((x - (a - δ)) / δ) = 0 :=
        Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith only [h1]) hδ.le)
      rw [hz, zero_mul]
    · have hz : Real.smoothTransition (((b + δ) - x) / δ) = 0 :=
        Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith only [h2]) hδ.le)
      rw [hz, mul_zero]

section PurePlanarRectExt
local instance pstarLG_clmNorm1 : NormedAddCommGroup (ℂ →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance pstarLG_clmSpace1 : NormedSpace ℝ (ℂ →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance pstarLG_clmNorm2 : NormedAddCommGroup (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance pstarLG_clmSpace2 : NormedSpace ℝ (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

private theorem pstar_rect_planar_metric_extension
    {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} {x₁ x₂ θ₁ θ₂ δ : ℝ} (hδ : 0 < δ)
    (hsmooth : ContDiffOn ℝ ∞ b {w : ℂ | x₁ - 2 * δ < w.re ∧ w.re < x₂ + 2 * δ ∧
      θ₁ - 2 * δ < w.im ∧ w.im < θ₂ + 2 * δ})
    (hsymm : ∀ z u v, b z u v = b z v u)
    (hpos : ∀ z ∈ {w : ℂ | x₁ - 2 * δ < w.re ∧ w.re < x₂ + 2 * δ ∧
      θ₁ - 2 * δ < w.im ∧ w.im < θ₂ + 2 * δ}, ∀ v : ℂ, v ≠ 0 → 0 < b z v v) :
    ∃ h : SmoothRiemannianMetric 𝓘(ℝ,ℂ) ℂ,
      ∀ z ∈ {w : ℂ | x₁ < w.re ∧ w.re < x₂ ∧ θ₁ < w.im ∧ w.im < θ₂},
        ∀ u v : ℂ, h.inner z u v = b z u v := by
  let Ubox : Set ℂ := {w : ℂ | x₁ - 2 * δ < w.re ∧ w.re < x₂ + 2 * δ ∧
    θ₁ - 2 * δ < w.im ∧ w.im < θ₂ + 2 * δ}
  have hUbox_open : IsOpen Ubox := by
    have heq : Ubox = (Complex.re ⁻¹' Ioi (x₁ - 2 * δ) ∩ Complex.re ⁻¹' Iio (x₂ + 2 * δ)) ∩
        (Complex.im ⁻¹' Ioi (θ₁ - 2 * δ) ∩ Complex.im ⁻¹' Iio (θ₂ + 2 * δ)) := by
      ext w; simp [Ubox, and_assoc]
    rw [heq]
    exact ((isOpen_Ioi.preimage Complex.continuous_re).inter (isOpen_Iio.preimage Complex.continuous_re)).inter
      ((isOpen_Ioi.preimage Complex.continuous_im).inter (isOpen_Iio.preimage Complex.continuous_im))
  let ζ : ℂ → ℝ := fun z =>
    pstarSmoothIntervalBump x₁ x₂ δ z.re * pstarSmoothIntervalBump θ₁ θ₂ δ z.im
  obtain ⟨hbx_sm, hbx_bd, hbx_one, hbx_zero⟩ := pstarSmoothIntervalBump_props (a := x₁) (b := x₂) hδ
  obtain ⟨hbθ_sm, hbθ_bd, hbθ_one, hbθ_zero⟩ := pstarSmoothIntervalBump_props (a := θ₁) (b := θ₂) hδ
  have hζ_sm : ContDiff ℝ ∞ ζ :=
    (hbx_sm.comp Complex.reCLM.contDiff).mul (hbθ_sm.comp Complex.imCLM.contDiff)
  have hζ_bd : ∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1 := fun z =>
    ⟨mul_nonneg (hbx_bd z.re).1 (hbθ_bd z.im).1,
      by nlinarith only [(hbx_bd z.re).1, (hbx_bd z.re).2, (hbθ_bd z.im).1, (hbθ_bd z.im).2]⟩
  let euc : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := innerSL ℝ
  let c : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ := fun z => ζ z • b z + (1 - ζ z) • euc
  have hζ_zero_outside : ∀ z, z ∉ Ubox → ζ z = 0 := fun z hz => by
    dsimp [ζ]
    by_contra hne
    have h1 : x₁ - δ < z.re := by by_contra h; exact hne (by rw [hbx_zero z.re (Or.inl (not_lt.mp h)), zero_mul])
    have h2 : z.re < x₂ + δ := by by_contra h; exact hne (by rw [hbx_zero z.re (Or.inr (not_lt.mp h)), zero_mul])
    have h3 : θ₁ - δ < z.im := by by_contra h; exact hne (by rw [hbθ_zero z.im (Or.inl (not_lt.mp h)), mul_zero])
    have h4 : z.im < θ₂ + δ := by by_contra h; exact hne (by rw [hbθ_zero z.im (Or.inr (not_lt.mp h)), mul_zero])
    exact hz ⟨by linarith only [h1, hδ], by linarith only [h2, hδ],
      by linarith only [h3, hδ], by linarith only [h4, hδ]⟩
  have hc_sm : ContDiff ℝ ∞ c := by
    rw [contDiff_iff_contDiffAt]; intro z
    by_cases hz : z ∈ Ubox
    · exact (hζ_sm.contDiffAt.smul (hsmooth.contDiffAt (hUbox_open.mem_nhds hz))).add
        ((contDiffAt_const.sub hζ_sm.contDiffAt).smul contDiffAt_const)
    · let Vout : Set ℂ := {w : ℂ | w.re < x₁ - δ ∨ x₂ + δ < w.re ∨ w.im < θ₁ - δ ∨ θ₂ + δ < w.im}
      have hVout_open : IsOpen Vout := by
        have heq : Vout = Complex.re ⁻¹' Iio (x₁ - δ) ∪ (Complex.re ⁻¹' Ioi (x₂ + δ) ∪
            (Complex.im ⁻¹' Iio (θ₁ - δ) ∪ Complex.im ⁻¹' Ioi (θ₂ + δ))) := by ext w; simp [Vout]
        rw [heq]
        exact (isOpen_Iio.preimage Complex.continuous_re).union
          ((isOpen_Ioi.preimage Complex.continuous_re).union
            ((isOpen_Iio.preimage Complex.continuous_im).union (isOpen_Ioi.preimage Complex.continuous_im)))
      have hzV : z ∈ Vout := by
        by_contra hnot
        simp only [Vout, Set.mem_ofPred_eq, not_or, not_lt] at hnot
        exact hz ⟨by linarith only [hnot.1, hδ], by linarith only [hnot.2.1, hδ],
          by linarith only [hnot.2.2.1, hδ], by linarith only [hnot.2.2.2, hδ]⟩
      have hev : c =ᶠ[𝓝 z] fun _ => euc := by
        filter_upwards [hVout_open.mem_nhds hzV] with w hw
        have hζ0 : ζ w = 0 := by
          dsimp [ζ]
          rcases hw with h1 | h2 | h3 | h4
          · rw [hbx_zero w.re (Or.inl h1.le), zero_mul]
          · rw [hbx_zero w.re (Or.inr h2.le), zero_mul]
          · rw [hbθ_zero w.im (Or.inl h3.le), mul_zero]
          · rw [hbθ_zero w.im (Or.inr h4.le), mul_zero]
        simp [c, hζ0]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hc_symm : ∀ z u v, c z u v = c z v u := fun z u v => by
    have heuc : euc u v = ⟪u, v⟫ := rfl
    have heuc' : euc v u = ⟪v, u⟫ := rfl
    simp only [c, _root_.add_apply, _root_.smul_apply, smul_eq_mul, heuc, heuc',
      real_inner_comm v u, hsymm z u v]
  have hc_pos : ∀ z v, v ≠ 0 → 0 < c z v v := fun z v hv => by
    have hv_pos : 0 < ⟪v, v⟫ := real_inner_self_pos.mpr hv
    have heuc : euc v v = ⟪v, v⟫ := rfl
    simp only [c, _root_.add_apply, _root_.smul_apply, smul_eq_mul, heuc]
    by_cases hz : z ∈ Ubox
    · have hb_pos : 0 < b z v v := hpos z hz v hv
      rcases eq_or_lt_of_le (hζ_bd z).1 with h0 | hpos'
      · rw [← h0]; nlinarith only [hv_pos]
      · nlinarith only [hpos', (hζ_bd z).2, hb_pos, hv_pos]
    · rw [hζ_zero_outside z hz]; linarith only [hv_pos]
  obtain ⟨h, hcoeff⟩ := exists_planar_metric_of_coefficients c hc_sm hc_symm hc_pos
  refine ⟨h, fun z hz u v => ?_⟩
  rw [hcoeff z u v]
  have hζ1 : ζ z = 1 := by
    dsimp [ζ]; rw [hbx_one z.re ⟨hz.1.le, hz.2.1.le⟩, hbθ_one z.im ⟨hz.2.2.1.le, hz.2.2.2.le⟩, mul_one]
  simp [c, hζ1]

end PurePlanarRectExt

/-- **Exact set integral on any compactly contained log-polar rectangle** of arbitrary aspect ratio,
via a smooth rectangle-bump planar metric extension. -/
theorem pstar_surface_log_graph_rect_setIntegral [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    (Φ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ M ∞)
    {x₁ x₂ θ₁ θ₂ δ : ℝ} (hδ : 0 < δ)
    (hsrc : {w : ℂ | x₁ - 2 * δ < w.re ∧ w.re < x₂ + 2 * δ ∧
      θ₁ - 2 * δ < w.im ∧ w.im < θ₂ + 2 * δ} ⊆ Φ.source)
    (f : M → ℝ) {A : Set ℂ} (hA_meas : MeasurableSet A)
    (hA_sub : A ⊆ {w : ℂ | x₁ < w.re ∧ w.re < x₂ ∧ θ₁ < w.im ∧ w.im < θ₂}) :
    (∫ p in Φ '' A, f p ∂riemannianVolumeMeasure (I := 𝓘(ℝ,ℂ)) (M := M) g) =
      ∫ z in A, metricCartesianAreaDensity (pullbackMetricCoefficients g (Φ : ℂ → M)) z * f (Φ z) := by
  let Ubox : Set ℂ := {w : ℂ | x₁ - 2 * δ < w.re ∧ w.re < x₂ + 2 * δ ∧
    θ₁ - 2 * δ < w.im ∧ w.im < θ₂ + 2 * δ}
  have hUbox_open : IsOpen Ubox := by
    have heq : Ubox = (Complex.re ⁻¹' Ioi (x₁ - 2 * δ) ∩ Complex.re ⁻¹' Iio (x₂ + 2 * δ)) ∩
        (Complex.im ⁻¹' Ioi (θ₁ - 2 * δ) ∩ Complex.im ⁻¹' Iio (θ₂ + 2 * δ)) := by
      ext w; simp [Ubox, and_assoc]
    rw [heq]
    exact ((isOpen_Ioi.preimage Complex.continuous_re).inter (isOpen_Iio.preimage Complex.continuous_re)).inter
      ((isOpen_Ioi.preimage Complex.continuous_im).inter (isOpen_Iio.preimage Complex.continuous_im))
  let Q : Set ℂ := {w : ℂ | x₁ < w.re ∧ w.re < x₂ ∧ θ₁ < w.im ∧ w.im < θ₂}
  have hQ_open : IsOpen Q := by
    have heq : Q = (Complex.re ⁻¹' Ioi x₁ ∩ Complex.re ⁻¹' Iio x₂) ∩
        (Complex.im ⁻¹' Ioi θ₁ ∩ Complex.im ⁻¹' Iio θ₂) := by
      ext w; simp [Q, and_assoc]
    rw [heq]
    exact ((isOpen_Ioi.preimage Complex.continuous_re).inter (isOpen_Iio.preimage Complex.continuous_re)).inter
      ((isOpen_Ioi.preimage Complex.continuous_im).inter (isOpen_Iio.preimage Complex.continuous_im))
  have hQ_sub : Q ⊆ Φ.source := fun w hw => hsrc ⟨by linarith only [hw.1, hδ],
    by linarith only [hw.2.1, hδ], by linarith only [hw.2.2.1, hδ], by linarith only [hw.2.2.2, hδ]⟩
  let b := pullbackMetricCoefficients g (Φ : ℂ → M)
  have smoothB : ContDiffOn ℝ ∞ b Ubox :=
    contDiffOn_pullback_metric_coefficients g hUbox_open (Φ.contMDiffOn_toFun.mono hsrc)
  obtain ⟨h, hc_Q⟩ := pstar_rect_planar_metric_extension hδ smoothB (fun z u v => g.symm _ _ _)
    (fun z hz v hv => by
      have hloc : IsLocalDiffeomorphAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (Φ : ℂ → M) z := ⟨Φ, hsrc hz, fun _ _ => rfl⟩
      exact pullbackMetricCoefficients_pos g (hloc.mfderivToContinuousLinearEquiv (by simp)).injective hv)
  let Qop : TopologicalSpace.Opens ℂ := ⟨Q, hQ_open⟩
  rw [partialChart_planar_setIntegral g Φ (U := Qop) hQ_sub h (fun q u v => hc_Q q.1 q.2 u v) f
    hA_meas hA_sub]
  apply setIntegral_congr_fun hA_meas
  intro z hz
  have hcz : planarMetricCoefficients h z = b z := by
    ext u v; exact hc_Q z (hA_sub hz) u v
  dsimp only; unfold metricCartesianAreaDensity; rw [hcz]

/-! ## 4. Gradient of Angular Functions `β ∘ (Φ.symm ·).im` on a Log-Graph -/

/-- Exact gradient-squared upper bound for a smooth function `f` agreeing near `Ψ w` with
`q ↦ β (Φ.symm q).im`: `‖∇ f(Ψ w)‖² ≤ (deriv β w.im)² * (1 + ‖utsMgSlope u w‖²) / e^{2 w.re}`. -/
theorem pstar_surface_log_graph_im_grad_le
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M)
    (Φ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ M ∞)
    {u : ℂ → ℝ} {w : ℂ} (hw : w ∈ Φ.source)
    (hpb : ∀ a b : ℂ, pullbackMetricCoefficients g (Φ : ℂ → M) w a b =
      Real.exp (2 * w.re) * ⟪a, b⟫ + (fderiv ℝ u w a) * (fderiv ℝ u w b))
    {β : ℝ → ℝ} (hβ : DifferentiableAt ℝ β w.im)
    {f : M → ℝ} (hf : f =ᶠ[𝓝 (Φ w)] fun q => β (Φ.symm q).im) :
    normGradSqFun (I := 𝓘(ℝ,ℂ)) g f (Φ w) ≤
      (deriv β w.im) ^ 2 * (1 + ‖utsMgSlope u w‖ ^ 2) / Real.exp (2 * w.re) := by
  have htgt : Φ w ∈ Φ.target := Φ.map_source hw
  have hsymm_w : Φ.symm (Φ w) = w := Φ.toPartialEquiv.left_inv hw
  have hmdΦ : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Φ : ℂ → M) w :=
    (Φ.contMDiffOn_toFun w hw).mdifferentiableWithinAt (by simp) |>.mdifferentiableAt
      (Φ.open_source.mem_nhds hw)
  have hmdSymm : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Φ.symm : M → ℂ) (Φ w) :=
    (Φ.contMDiffOn_invFun (Φ w) htgt).mdifferentiableWithinAt (by simp) |>.mdifferentiableAt
      (Φ.open_target.mem_nhds htgt)
  -- Express `mfderiv f (Φ w) (mfderiv Φ w v) = (deriv β w.im) * v.im`.
  have hchain_id : (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Φ : ℂ → M) w).comp
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Φ.symm : M → ℂ) (Φ w)) =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ,ℂ) (Φ w)) := by
    have hcomp := mfderiv_comp (Φ w) (hsymm_w.symm ▸ hmdΦ) hmdSymm
    have hev : (Φ : ℂ → M) ∘ (Φ.symm : M → ℂ) =ᶠ[𝓝 (Φ w)] id := by
      filter_upwards [Φ.open_target.mem_nhds htgt] with x hx
      exact Φ.toPartialEquiv.right_inv hx
    rw [hev.mfderiv_eq, mfderiv_id] at hcomp
    have hstep : ∀ (z' : ℂ) (_ : z' = w),
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Φ : ℂ → M) z').comp (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Φ.symm : M → ℂ) (Φ w)) =
          ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ,ℂ) (Φ w)) →
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Φ : ℂ → M) w).comp (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Φ.symm : M → ℂ) (Φ w)) =
          ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ,ℂ) (Φ w)) := by
      rintro z' rfl h; exact h
    exact hstep (Φ.symm (Φ w)) hsymm_w hcomp.symm
  -- Solve the 2×2 linear system `g.inner (Φ w) (dΦ v₀) (dΦ v) = (deriv β w.im) * v.im`.
  set E : ℝ := Real.exp (2 * w.re) + (fderiv ℝ u w 1) ^ 2
  set F : ℝ := fderiv ℝ u w 1 * fderiv ℝ u w I
  set G : ℝ := Real.exp (2 * w.re) + (fderiv ℝ u w I) ^ 2
  set D : ℝ := E * G - F ^ 2
  have hD_eq : D = Real.exp (2 * w.re) ^ 2 * (1 + ‖utsMgSlope u w‖ ^ 2) := by
    have hsn : ‖utsMgSlope u w‖ ^ 2 = Real.exp (-2 * w.re) * (fderiv ℝ u w 1 ^ 2 + fderiv ℝ u w I ^ 2) := by
      rw [uts_mg_slope_norm, mul_pow, uts_mg_grad_norm_sq, ← Real.exp_nat_mul]; congr 2; ring
    have hcan : Real.exp (2 * w.re) * Real.exp (-2 * w.re) = 1 := by rw [← Real.exp_add]; simp
    have h2 : Real.exp (2 * w.re) ^ 2 * Real.exp (-2 * w.re) = Real.exp (2 * w.re) := by
      rw [sq, mul_assoc, hcan, mul_one]
    dsimp [D, E, F, G]; rw [hsn]
    linear_combination -(fderiv ℝ u w 1 ^ 2 + fderiv ℝ u w I ^ 2) * h2
  have hD_pos : 0 < D := by rw [hD_eq]; positivity
  set dβ : ℝ := deriv β w.im
  let a₀ : ℂ := ⟨-dβ * F / D, dβ * E / D⟩
  let v₀ : TangentSpace 𝓘(ℝ,ℂ) (Φ w) := mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Φ : ℂ → M) w a₀
  have hbilin : ∀ a b : ℂ, pullbackMetricCoefficients g (Φ : ℂ → M) w a b =
      E * (a.re * b.re) + F * (a.re * b.im + a.im * b.re) + G * (a.im * b.im) := by
    intro a b; rw [hpb a b]
    have hre_in : ⟪a, b⟫ = a.re * b.re + a.im * b.im := by
      rw [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    have hda : fderiv ℝ u w a = a.re * fderiv ℝ u w 1 + a.im * fderiv ℝ u w I := by
      simpa only [smul_eq_mul] using real_linear_complex_expansion (fderiv ℝ u w) a
    have hdb : fderiv ℝ u w b = b.re * fderiv ℝ u w 1 + b.im * fderiv ℝ u w I := by
      simpa only [smul_eq_mul] using real_linear_complex_expansion (fderiv ℝ u w) b
    rw [hre_in, hda, hdb]; dsimp [E, F, G]; ring
  have hpair_c : ∀ b : ℂ, pullbackMetricCoefficients g (Φ : ℂ → M) w a₀ b = dβ * b.im := by
    intro b; rw [hbilin a₀ b]; dsimp [a₀]; field_simp [hD_pos.ne']; dsimp [D]; ring
  have hpair : ∀ v : TangentSpace 𝓘(ℝ,ℂ) (Φ w),
      g.inner (Φ w) v₀ v = mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) f (Φ w) v := by
    intro v
    set b : ℂ := mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Φ.symm : M → ℂ) (Φ w) v with hb_def
    have hv_eq : v = mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (Φ : ℂ → M) w b := by
      have h1 := congrArg (fun L : TangentSpace 𝓘(ℝ,ℂ) (Φ w) →L[ℝ] TangentSpace 𝓘(ℝ,ℂ) (Φ w) => L v) hchain_id
      exact h1.symm
    have hL : g.inner (Φ w) v₀ v = dβ * b.im := by
      rw [hv_eq]; exact hpair_c b
    rw [hL]
    have hcomp_sm : DifferentiableAt ℝ (fun z : ℂ => β z.im) (Φ.symm (Φ w)) := by
      rw [hsymm_w]; exact hβ.comp w Complex.imCLM.differentiableAt
    have hchain_f := mfderiv_comp (Φ w) hcomp_sm.mdifferentiableAt hmdSymm
    have hval : (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) (fun q => β (Φ.symm q).im) (Φ w) v : ℝ) = dβ * b.im := by
      have h1 := congrArg (fun L : TangentSpace 𝓘(ℝ,ℂ) (Φ w) →L[ℝ]
          TangentSpace 𝓘(ℝ,ℝ) (β (Φ.symm (Φ w)).im) => (L v : ℝ)) hchain_f
      refine h1.trans ?_
      change (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) (fun z : ℂ => β z.im) (Φ.symm (Φ w)) b : ℝ) = dβ * b.im
      have hstep : ∀ (z' : ℂ) (_ : z' = w),
          (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) (fun z : ℂ => β z.im) z' b : ℝ) = dβ * b.im := by
        rintro z' rfl
        have hd : HasFDerivAt (fun z : ℂ => β z.im)
            ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) dβ).comp Complex.imCLM) z' :=
          (hβ.hasDerivAt.hasFDerivAt).comp z' Complex.imCLM.hasFDerivAt
        have h1 := congrArg (fun L : TangentSpace 𝓘(ℝ,ℂ) z' →L[ℝ] TangentSpace 𝓘(ℝ,ℝ) (β z'.im) =>
          (L b : ℝ)) hd.hasMFDerivAt.mfderiv
        refine h1.trans ?_
        change (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) dβ) (Complex.imCLM b) = dβ * b.im
        simp only [ContinuousLinearMap.smulRight_apply, Complex.imCLM_apply, smul_eq_mul,
          one_apply_eq_self, mul_comm]
      exact hstep (Φ.symm (Φ w)) hsymm_w
    rw [hf.mfderiv_eq, hf.eq_of_nhds]; exact hval.symm
  have hgf : gradFun (I := 𝓘(ℝ,ℂ)) g f (Φ w) = v₀ := pstar_gradFun_eq_of_inner g hpair
  rw [normGradSqFun_def, hgf]
  have hself : g.inner (Φ w) v₀ v₀ = dβ ^ 2 * E / D := by
    have h1 := hpair_c a₀
    change g.inner (Φ w) v₀ v₀ = dβ * a₀.im at h1
    rw [h1]; dsimp [a₀]; ring
  rw [hself]
  have hE_le : E ≤ Real.exp (2 * w.re) * (1 + ‖utsMgSlope u w‖ ^ 2) := by
    have hsn : ‖utsMgSlope u w‖ ^ 2 = Real.exp (-2 * w.re) * (fderiv ℝ u w 1 ^ 2 + fderiv ℝ u w I ^ 2) := by
      rw [uts_mg_slope_norm, mul_pow, uts_mg_grad_norm_sq, ← Real.exp_nat_mul]; congr 2; ring
    have hcan : Real.exp (2 * w.re) * Real.exp (-2 * w.re) = 1 := by rw [← Real.exp_add]; simp
    rw [hsn, mul_add, mul_one, ← mul_assoc, hcan, one_mul]
    dsimp [E]; linarith only [sq_nonneg (fderiv ℝ u w I)]
  have hD_ge : Real.exp (2 * w.re) ^ 2 ≤ D := by
    rw [hD_eq]; nlinarith only [sq_nonneg ‖utsMgSlope u w‖, sq_nonneg (Real.exp (2 * w.re))]
  calc dβ ^ 2 * E / D
      ≤ dβ ^ 2 * (Real.exp (2 * w.re) * (1 + ‖utsMgSlope u w‖ ^ 2)) / Real.exp (2 * w.re) ^ 2 := by
        refine (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hE_le (sq_nonneg dβ)) hD_pos.le).trans ?_
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hD_ge
    _ = dβ ^ 2 * (1 + ‖utsMgSlope u w‖ ^ 2) / Real.exp (2 * w.re) := by
        field_simp [(Real.exp_pos (2 * w.re)).ne']

/-! ## 5. Log-Graph Height, Intrinsic Distance, and Local Intrinsic Ball Containment -/

/-- Straight-segment height bound and intrinsic curve-length bound on a smooth log-graph:
for any `a, b ∈ U` with `segment ℝ a b ⊆ U` and `‖utsMgSlope u z‖ ≤ ε` on `segment ℝ a b`:
1. `|u b - u a| ≤ ε * max (e^{a.re}) (e^{b.re}) * ‖b - a‖`.
2. `riemannianEDistOf g (Ψ a) (Ψ b) ≤ ENNReal.ofReal ((1 + ε) * max (e^{a.re}) (e^{b.re}) * ‖b - a‖)`. -/
theorem pstar_surface_log_graph_segment_dist [T2Space M]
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
    {a b : ℂ} {ε : ℝ} (hε : 0 ≤ ε)
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, a + (t : ℂ) * (b - a) ∈ U)
    (hslope : ∀ t ∈ Icc (0 : ℝ) 1, ‖utsMgSlope u (a + (t : ℂ) * (b - a))‖ ≤ ε) :
    |u b - u a| ≤ ε * max (Real.exp a.re) (Real.exp b.re) * ‖b - a‖ ∧
    riemannianEDistOf g (Ψ a) (Ψ b) ≤
      ENNReal.ofReal ((1 + ε) * max (Real.exp a.re) (Real.exp b.re) * ‖b - a‖) := by
  let γc : ℝ → ℂ := fun t => a + (t : ℂ) * (b - a)
  have hγc_d : ∀ t : ℝ, HasDerivAt γc (b - a) t := fun t => by
    simpa [γc] using (((hasDerivAt_id t).ofReal_comp).mul_const (b - a)).const_add a
  set R_max : ℝ := max (Real.exp a.re) (Real.exp b.re)
  have hexp_le : ∀ t ∈ Icc (0 : ℝ) 1, Real.exp (γc t).re ≤ R_max := by
    intro t ht
    have hre : (γc t).re = (1 - t) * a.re + t * b.re := by simp [γc]; ring
    have hle : (γc t).re ≤ max a.re b.re := by
      rw [hre]
      have h1 : (1 - t) * a.re ≤ (1 - t) * max a.re b.re :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith only [ht.2])
      have h2 : t * b.re ≤ t * max a.re b.re :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) ht.1
      linarith only [h1, h2]
    exact (Real.exp_le_exp.mpr hle).trans (by
      rcases le_total a.re b.re with h | h
      · rw [max_eq_right h]; exact le_max_right _ _
      · rw [max_eq_left h]; exact le_max_left _ _)
  have hdu_bd : ∀ t ∈ Icc (0 : ℝ) 1, |fderiv ℝ u (γc t) (b - a)| ≤ ε * R_max * ‖b - a‖ := by
    intro t ht
    have hgrad_le : ‖utsMgGrad u (γc t)‖ ≤ ε * R_max := by
      rw [uts_mg_grad_norm_eq, mul_comm]
      exact mul_le_mul (hslope t ht) (hexp_le t ht) (Real.exp_pos _).le hε
    have hinner : fderiv ℝ u (γc t) (b - a) = ⟪utsMgGrad u (γc t), b - a⟫ := by
      rw [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      have hex := real_linear_complex_expansion (fderiv ℝ u (γc t)) (b - a)
      simp only [smul_eq_mul] at hex
      rw [hex]; simp [utsMgGrad]
    rw [hinner]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hgrad_le (norm_nonneg _))
  constructor
  · have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le (f := u ∘ γc)
      (C := ε * R_max * ‖b - a‖)
      (fun t ht => (((hsmooth _ (hseg t ht)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
        t (hγc_d t)).differentiableAt)
      (fun t ht => by
        rw [((((hsmooth _ (hseg t ht)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
          t (hγc_d t)).deriv), Real.norm_eq_abs]
        exact hdu_bd t ht)
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    simpa [γc, Real.norm_eq_abs] using hmvt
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
    have hγc_sm : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) ∞ γc := by
      have h1 : ContDiff ℝ ∞ γc := contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)
      exact h1.contMDiff
    have hγC1 : ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) 1 γ (Icc 0 1) := fun t ht =>
      (((hΨ_sm _ (hseg t ht)).comp t (hγc_sm.contMDiffAt)).of_le (by simp)).contMDiffWithinAt
    let _ : RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ) : M → Type _) := ⟨g.toRiemannianMetric⟩
    have hle : riemannianEDistOf g (Ψ a) (Ψ b) ≤
        Manifold.pathELength (I := 𝓘(ℝ,ℂ)) (M := M) γ 0 1 :=
      Manifold.riemannianEDist_le_pathELength hγC1 (by simp [γ, γc]) (by simp [γ, γc]) zero_le_one
    rw [← riemannianCurveELength_eq_pathELength g] at hle
    refine hle.trans ?_
    unfold riemannianCurveELength
    have hspeed_le : ∀ t ∈ Icc (0 : ℝ) 1,
        riemannianCurveSpeed g γ t ≤ (1 + ε) * R_max * ‖b - a‖ := by
      intro t ht
      have hmdX := (coordinateToEuclidean.contDiff.contMDiff.comp smoothY).mdifferentiable (by simp) (γ t)
      have hmdγ : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ t :=
        ((hΨ_sm _ (hseg t ht)).comp t hγc_sm.contMDiffAt).mdifferentiableAt (by simp)
      have hchain := mfderiv_comp t hmdX hmdγ
      have hev : (coordinateToEuclidean ∘ Y) ∘ γ =ᶠ[𝓝 t]
          fun s => coordinateToEuclidean (Y y₀) +
            coordinateToEuclidean (T.symm (logarithmicGraph u (γc s))) := by
        filter_upwards [(hγc_sm.continuous.isOpen_preimage U openU).mem_nhds (hseg t ht)] with s hs
        change coordinateToEuclidean (Y (Ψ (γc s))) = _
        rw [hYΨ_eq _ hs, map_add]
      have hd0 : HasDerivAt (fun s => logarithmicGraph u (γc s))
          (fderiv ℝ (logarithmicGraph u) (γc t) (b - a)) t := by
        simpa only [Function.comp_def] using
          ((logarithmicGraph_contDiffAt (hsmooth _ (hseg t ht))).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
            t (hγc_d t)
      let L : (Fin 3 → ℝ) →L[ℝ] SurfaceEuclideanSpace :=
        coordinateToEuclidean.toContinuousLinearMap.comp T.symm.toContinuousLinearMap
      have hd2 : HasDerivAt (fun s => coordinateToEuclidean (Y y₀) +
            coordinateToEuclidean (T.symm (logarithmicGraph u (γc s))))
          (coordinateToEuclidean (T.symm (fderiv ℝ (logarithmicGraph u) (γc t) (b - a)))) t := by
        have h := (L.hasFDerivAt.comp_hasDerivAt t hd0).const_add (coordinateToEuclidean (Y y₀))
        exact h
      have hd_Xγ : HasDerivAt ((coordinateToEuclidean ∘ Y) ∘ γ)
          (coordinateToEuclidean (T.symm (fderiv ℝ (logarithmicGraph u) (γc t) (b - a)))) t :=
        hd2.congr_of_eventuallyEq hev
      have hval_sp : (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) (γ t)
          (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ t (1 : TangentSpace 𝓘(ℝ,ℝ) t)) : SurfaceEuclideanSpace) =
          coordinateToEuclidean (T.symm (fderiv ℝ (logarithmicGraph u) (γc t) (b - a))) := by
        have h1 := congrArg (fun L : TangentSpace 𝓘(ℝ,ℝ) t →L[ℝ]
            TangentSpace 𝓘(ℝ,SurfaceEuclideanSpace) (((coordinateToEuclidean ∘ Y) ∘ γ) t) =>
            (L (1 : TangentSpace 𝓘(ℝ,ℝ) t) : SurfaceEuclideanSpace)) hchain.symm
        refine h1.trans ?_
        rw [hd_Xγ.hasFDerivAt.hasMFDerivAt.mfderiv]
        change ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (coordinateToEuclidean (T.symm (fderiv ℝ (logarithmicGraph u) (γc t) (b - a)))) 1 = _
        simp
      have hnorm_sp : riemannianCurveSpeed g γ t =
          ‖coordinateToEuclidean (T.symm (fderiv ℝ (logarithmicGraph u) (γc t) (b - a)))‖ := by
        unfold riemannianCurveSpeed
        rw [← isometric (γ t)]
        change Real.sqrt (@inner ℝ SurfaceEuclideanSpace _
            (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) (γ t)
              (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ t (1 : TangentSpace 𝓘(ℝ,ℝ) t)))
            (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) (γ t)
              (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) γ t (1 : TangentSpace 𝓘(ℝ,ℝ) t)))) = _
        rw [hval_sp, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
      rw [hnorm_sp]
      have horth_symm : ∀ x y : Fin 3 → ℝ, T.symm x ⬝ᵥ T.symm y = x ⬝ᵥ y := fun x y => by
        have h := horth (T.symm x) (T.symm y)
        rw [T.apply_symm_apply, T.apply_symm_apply] at h; exact h.symm
      rw [pstar_lg_orth_norm_eq T.symm horth_symm,
        pstar_logarithmicGraph_fderiv u ((hsmooth _ (hseg t ht)).differentiableAt (by simp)) (b - a)]
      have hsq : ‖coordinateToEuclidean ![((Complex.exp (γc t) * (b - a)).re),
            ((Complex.exp (γc t) * (b - a)).im), fderiv ℝ u (γc t) (b - a)]‖ ^ 2 ≤
          ((1 + ε) * R_max * ‖b - a‖) ^ 2 := by
        rw [coordinateToEuclidean_apply, EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        have hxy : (Complex.exp (γc t) * (b - a)).re ^ 2 + (Complex.exp (γc t) * (b - a)).im ^ 2 =
            (Real.exp (γc t).re * ‖b - a‖) ^ 2 := by
          have h1 : (Complex.exp (γc t) * (b - a)).re ^ 2 + (Complex.exp (γc t) * (b - a)).im ^ 2 =
              ‖Complex.exp (γc t) * (b - a)‖ ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]; ring
          rw [h1, norm_mul, Complex.norm_exp]
        rw [hxy]
        have h1 : Real.exp (γc t).re * ‖b - a‖ ≤ R_max * ‖b - a‖ :=
          mul_le_mul_of_nonneg_right (hexp_le t ht) (norm_nonneg _)
        have h2 : |fderiv ℝ u (γc t) (b - a)| ≤ ε * R_max * ‖b - a‖ := hdu_bd t ht
        have h1sq : (Real.exp (γc t).re * ‖b - a‖) ^ 2 ≤ (R_max * ‖b - a‖) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
        have h2sq : (fderiv ℝ u (γc t) (b - a)) ^ 2 ≤ (ε * R_max * ‖b - a‖) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
        have hR_nn : 0 ≤ R_max * ‖b - a‖ := by positivity
        nlinarith only [h1sq, h2sq, hε, hR_nn]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    calc ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (riemannianCurveSpeed g γ t)
        ≤ ∫⁻ _t in Icc (0 : ℝ) 1, ENNReal.ofReal ((1 + ε) * R_max * ‖b - a‖) :=
          setLIntegral_mono' measurableSet_Icc fun t ht => ENNReal.ofReal_le_ofReal (hspeed_le t ht)
      _ = ENNReal.ofReal ((1 + ε) * R_max * ‖b - a‖) * volume (Icc (0 : ℝ) 1) := setLIntegral_const _ _
      _ = ENNReal.ofReal ((1 + ε) * R_max * ‖b - a‖) := by simp

/-- **Local intrinsic ball containment on a log-graph (`pstar_surface_log_graph_intrinsic_ball`)**:
if `ball w 1 ⊆ U` and `riemannianEDistOf g (Ψ w) q < ENNReal.ofReal (Real.exp w.re / 4)`, then
`q ∈ Ψ '' ball w (1 / 2)`. -/
theorem pstar_surface_log_graph_intrinsic_ball [T2Space M]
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
    (hinj : InjOn Ψ U) (hsmooth : ∀ z ∈ U, ContDiffAt ℝ ∞ u z)
    (hgraph : ∀ z ∈ U, T (Y (Ψ z) - Y y₀) = logarithmicGraph u z)
    {w : ℂ} (hball : ball w 1 ⊆ U) {q : M}
    (hq : riemannianEDistOf g (Ψ w) q < ENNReal.ofReal (Real.exp w.re / 4)) :
    q ∈ Ψ '' ball w (1 / 2) := by
  obtain ⟨Φ, hΦcoe, hΦsrc, _, _, _⟩ :=
    pstar_surface_log_graph_partialDiffeomorph g embedded smoothY isometric regular y₀ horth
      openU hinj hsmooth hgraph
  let _ : RiemannianBundle (TangentSpace 𝓘(ℝ,ℂ) : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨γ, hγ0, hγ1, hγC1, hpathLen⟩ := exists_lt_of_riemannianEDist_lt hq
  rw [← riemannianCurveELength_eq_pathELength g] at hpathLen
  set r : ℝ := Real.exp w.re
  have hr_pos : 0 < r := Real.exp_pos w.re
  have hXsm : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) ∞ (coordinateToEuclidean ∘ Y) :=
    coordinateToEuclidean.contDiff.contMDiff.comp smoothY
  -- Every point along `γ` stays within Euclidean distance `< r / 4` of `Ψ w`.
  have hXdist : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖coordinateToEuclidean (Y (γ t)) - coordinateToEuclidean (Y (Ψ w))‖ < r / 4 := by
    intro t ht
    have hdisp := edist_comp_le_riemannianCurveELength_of_bound_on_path g isOpen_univ
      (hXsm.contMDiffOn.of_le (by simp)) ht.1
      (hγC1.mono (Icc_subset_Icc_right ht.2)) (mapsTo_univ _ _) (C := 1) (by
        intro u' _ v
        simp only [NNReal.coe_one, one_mul]
        let v' : SurfaceEuclideanSpace :=
          mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) (γ u') v
        change ‖v'‖ ≤ Real.sqrt (g.inner (γ u') v v)
        rw [← isometric (γ u') v v]
        change ‖v'‖ ≤ Real.sqrt ⟪v', v'⟫
        rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg v')])
    have hmono : riemannianCurveELength g γ 0 t ≤ riemannianCurveELength g γ 0 1 := by
      unfold riemannianCurveELength; exact lintegral_mono_set (Icc_subset_Icc_right ht.2)
    have hlt' : edist (coordinateToEuclidean (Y (γ 0))) (coordinateToEuclidean (Y (γ t))) <
        ENNReal.ofReal (r / 4) := by
      simp only [ENNReal.coe_one, one_mul] at hdisp
      exact (hdisp.trans hmono).trans_lt hpathLen
    rw [hγ0, edist_comm, edist_dist, dist_eq_norm] at hlt'
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hlt'
  -- Clopenness of `S := {t ∈ [0, 1] | γ t ∈ Ψ '' ball w (1 / 2)}`.
  have hopen_img : IsOpen (Ψ '' ball w (1 / 2)) := by
    rw [← hΦcoe]
    exact image_opens_isOpen Φ (U := ⟨ball w (1 / 2), isOpen_ball⟩)
      ((ball_subset_ball (by norm_num)).trans (hball.trans (by rw [hΦsrc])))
  let S : Set (Icc (0 : ℝ) 1) := {t | γ t.1 ∈ Ψ '' ball w (1 / 2)}
  have hcont_γ : Continuous (fun t : Icc (0 : ℝ) 1 => γ t.1) :=
    continuousOn_iff_continuous_domRestrict.mp hγC1.continuousOn
  have hS_open : IsOpen S := hopen_img.preimage hcont_γ
  have hS_sub_cb : ∀ t ∈ S, γ t.1 ∈ Ψ '' closedBall w (1 / 3) := by
    rintro t ⟨z, hz_ball, hz_eq⟩
    refine ⟨z, ?_, hz_eq⟩
    have hzU : z ∈ U := hball (ball_subset_ball (by norm_num) hz_ball)
    have hwU : w ∈ U := hball (mem_ball_self one_pos)
    have hdiff_lt : ‖coordinateToEuclidean (Y (Ψ z) - Y (Ψ w))‖ < r / 4 := by
      rw [map_sub, hz_eq]; exact hXdist t.1 t.2
    have hTdiff : T (Y (Ψ z) - Y (Ψ w)) = logarithmicGraph u z - logarithmicGraph u w := by
      have h1 : Y (Ψ z) - Y (Ψ w) = (Y (Ψ z) - Y y₀) - (Y (Ψ w) - Y y₀) := by abel
      rw [h1, map_sub, hgraph z hzU, hgraph w hwU]
    have hexp_lt : ‖Complex.exp z - Complex.exp w‖ < r / 4 := by
      have hsq : ‖Complex.exp z - Complex.exp w‖ ^ 2 ≤ ‖coordinateToEuclidean (T (Y (Ψ z) - Y (Ψ w)))‖ ^ 2 := by
        rw [hTdiff, Complex.sq_norm, Complex.normSq_apply, coordinateToEuclidean_apply,
          EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_three, Pi.sub_apply, logarithmicGraph, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
          Real.norm_eq_abs, sq_abs, Complex.sub_re, Complex.sub_im]
        nlinarith only [sq_nonneg (u z - u w)]
      have hle : ‖Complex.exp z - Complex.exp w‖ ≤ ‖coordinateToEuclidean (Y (Ψ z) - Y (Ψ w))‖ := by
        rw [pstar_lg_orth_norm_eq T horth] at hsq
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
      exact lt_of_le_of_lt hle hdiff_lt
    -- Recover `z - w = Complex.log (1 + (exp z - exp w) / exp w)` and bound `‖z - w‖ ≤ 1 / 3`.
    have hdiv_lt : ‖(Complex.exp z - Complex.exp w) / Complex.exp w‖ < 1 / 4 := by
      rw [norm_div, Complex.norm_exp, div_lt_iff₀ hr_pos]; linarith only [hexp_lt]
    have hlog_eq : Complex.log (1 + (Complex.exp z - Complex.exp w) / Complex.exp w) = z - w := by
      have h1 : 1 + (Complex.exp z - Complex.exp w) / Complex.exp w = Complex.exp (z - w) := by
        rw [sub_div, div_self (Complex.exp_ne_zero w), add_sub_cancel, Complex.exp_sub]
      rw [h1, Complex.log_exp]
      · have him : |(z - w).im| < 1 / 2 := (Complex.abs_im_le_norm _).trans_lt (mem_ball_iff_norm.mp hz_ball)
        linarith only [(abs_lt.mp him).1, Real.pi_gt_three]
      · have him : |(z - w).im| < 1 / 2 := (Complex.abs_im_le_norm _).trans_lt (mem_ball_iff_norm.mp hz_ball)
        linarith only [(abs_lt.mp him).2, Real.pi_gt_three]
    rw [mem_closedBall_iff_norm, ← hlog_eq]
    -- Tighter bound `‖log(1 + ζ)‖ ≤ (1/4) / (1 - 1/4) = 1/3` for `‖ζ‖ < 1/4`.
    let ζ := (Complex.exp z - Complex.exp w) / Complex.exp w
    let f : ℝ → ℂ := fun s => Complex.log (1 + (s : ℂ) * ζ)
    have hre_ge : ∀ s ∈ Icc (0 : ℝ) 1, 3 / 4 ≤ (1 + (s : ℂ) * ζ).re := by
      intro s hs
      have hns : ‖(s : ℂ) * ζ‖ ≤ 1 / 4 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
        nlinarith only [hs.2, hdiv_lt, norm_nonneg ζ]
      have h1' := (abs_le.mp ((Complex.abs_re_le_norm _).trans hns)).1
      simp only [Complex.add_re, Complex.one_re]; linarith only [h1']
    have hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt f (ζ / (1 + (s : ℂ) * ζ)) s := fun s hs => by
      have hlin : HasDerivAt (fun x : ℝ => (1 : ℂ) + (x : ℂ) * ζ) ζ s := by
        simpa using (((hasDerivAt_id s).ofReal_comp).mul_const ζ).const_add (1 : ℂ)
      exact ((Complex.hasDerivAt_log (Or.inl (by linarith only [hre_ge s hs]))).comp s hlin).congr_deriv
        (by rw [div_eq_mul_inv, mul_comm])
    have hbd : ∀ s ∈ Icc (0 : ℝ) 1, ‖deriv f s‖ ≤ 1 / 3 := fun s hs => by
      rw [(hd s hs).deriv, norm_div]
      have hden : 3 / 4 ≤ ‖(1 : ℂ) + (s : ℂ) * ζ‖ := (hre_ge s hs).trans (Complex.re_le_norm _)
      rw [div_le_iff₀ (by linarith only [hden])]
      nlinarith only [hdiv_lt, hden]
    have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
      (fun s hs => (hd s hs).differentiableAt) hbd
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    simpa [f, ζ] using hmvt
  have hS_closed : IsClosed S := by
    have hcb_comp : IsCompact (Ψ '' closedBall w (1 / 3)) :=
      (isCompact_closedBall w (1 / 3)).image_of_continuousOn
        ((hΦcoe ▸ Φ.contMDiffOn_toFun.continuousOn).mono
          ((closedBall_subset_ball (by norm_num)).trans (hball.trans (by rw [hΦsrc]))))
    have hseq : S = {t : Icc (0 : ℝ) 1 | γ t.1 ∈ Ψ '' closedBall w (1 / 3)} := by
      ext t; constructor
      · exact hS_sub_cb t
      · rintro ⟨z, hz, hzeq⟩
        exact ⟨z, closedBall_subset_ball (by norm_num) hz, hzeq⟩
    rw [hseq]
    exact hcb_comp.isClosed.preimage hcont_γ
  have instConn : ConnectedSpace (Icc (0 : ℝ) 1) :=
    Subtype.connectedSpace ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩, isPreconnected_Icc⟩
  have hclopen : IsClopen S := ⟨hS_closed, hS_open⟩
  have hall : S = univ :=
    hclopen.eq_univ
      ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩, ⟨w, mem_ball_self (by norm_num), hγ0.symm⟩⟩
  have h1 : (⟨1, right_mem_Icc.mpr zero_le_one⟩ : Icc (0 : ℝ) 1) ∈ S := by rw [hall]; trivial
  simpa only [S, Set.mem_ofPred_eq, hγ1] using h1

end PStarSurfaceLogGraph
end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.pstar_surface_log_graph_partialDiffeomorph
#print axioms TwoAxisHelicoid.pstar_surface_log_graph_rect_setIntegral
#print axioms TwoAxisHelicoid.pstar_surface_log_graph_im_grad_le
#print axioms TwoAxisHelicoid.pstar_surface_log_graph_segment_dist
#print axioms TwoAxisHelicoid.pstar_surface_log_graph_intrinsic_ball
