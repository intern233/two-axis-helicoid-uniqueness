import TwoAxisHelicoid.PStarSurfaceLogGraph
import TwoAxisHelicoid.PStarSurfaceInterleaved
import TwoAxisHelicoid.PStarSheetCount
import TwoAxisHelicoid.CM2Cor213IntrinsicSheet
import TwoAxisHelicoid.SurfaceSheetSeparation
import TwoAxisHelicoid.SheetGraphOverPlane
import TwoAxisHelicoid.EmbeddedMinimalParametrization
import TwoAxisHelicoid.OrthogonalMeanCurvature

/-!
# Surface Bridge Module 4A: Extension Property (EP) & Local Horizontal Log-Graphs

Implements the Extension Property (EP) for Lemma SC on a minimal surface `(M, g, Y, N)` relative to
an orthogonal frame `T`:

* `pstarFrameAxis T` and `pstarHorizMap T`: unit vertical axis `T⁻¹ e₃` and linear isometry
  `ℂ ≃ₗᵢ[ℝ] normalReferencePlane (pstarFrameAxis T)`.
* `pstar_surface_log_graph_normal_close_of_slope`: if a smooth log-graph has slope `≤ ε_sl`, its
  unit normal is within `2 * ε_sl` of `±pstarFrameAxis T`.
* `pstar_surface_utg_log_graph`: lifts any `UniformTangentGraph Y N p B r` whose center normal is
  within `1 / 16` of `±pstarFrameAxis T` (`4 B r ≤ 1 / 16`) to a `C^∞` minimal log-polar graph
  `(Φ_loc, u_loc)` on `ball w₀ δ_log` satisfying `SublinearSepMinimalGraph u_loc (ball w₀ δ_log)`
  and staying inside the intrinsic ball `ℬ_r(p)`.
* `pstar_surface_ep_tilt_and_lift`: given a reference point `p₁` with `‖V - σ₁ N p₁‖ ≤ 1 / 40` and
  a vertically close point `p₂` (`|T (Y p₂ - Y p₁) 2| ≤ r / 10000`) with the same horizontal
  projection `exp w₀` and curvature `≤ B` on `ℬ̄_{4 r}(p₁), ℬ̄_{4 r}(p₂)` (`1000 B r ≤ 1`), combines
  intersecting-sheet triangle inequality and `uniformTangentGraph_sheet_tilt` to obtain the `C^∞`
  minimal log-polar graph `(Φ_loc, u_loc)` through `p₂` on `ball w₀ δ_log`.
* `pstar_surface_log_graph_unique_or_disjoint`: two smooth log-graphs of `M` over a connected open
  set `U ⊆ ℂ` either coincide everywhere on `U` or are pointwise disjoint everywhere on `U`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
section PStarSurfaceEP

open Set Function Bundle Manifold Complex Filter Metric MeasureTheory Topology Matrix
  InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Analysis
open scoped Manifold ContDiff Topology ENNReal Matrix RealInnerProductSpace

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-! ## 1. Rotated Vertical Axis and Horizontal Projection Isometry -/

/-- Unit vertical axis `T⁻¹ e₃` in ambient `SurfaceEuclideanSpace`. -/
def pstarFrameAxis (T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) : SurfaceEuclideanSpace :=
  coordinateToEuclidean (T.symm ![0, 0, 1])

private theorem pstar_ep_orth_symm (T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ))
    (horth : ∀ a b, T a ⬝ᵥ T b = a ⬝ᵥ b) (a b : Fin 3 → ℝ) :
    T.symm a ⬝ᵥ T.symm b = a ⬝ᵥ b := by
  have h := horth (T.symm a) (T.symm b)
  rw [T.apply_symm_apply, T.apply_symm_apply] at h
  exact h.symm

theorem pstarFrameAxis_norm (T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ))
    (horth : ∀ a b, T a ⬝ᵥ T b = a ⬝ᵥ b) :
    ‖pstarFrameAxis T‖ = 1 := by
  unfold pstarFrameAxis
  rw [pstar_orth_norm_eq T.symm (pstar_ep_orth_symm T horth)]
  have hsq : ‖coordinateToEuclidean ![0, 0, (1 : ℝ)]‖ ^ 2 = 1 := by
    rw [coordinateToEuclidean_apply, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)

theorem pstarFrameAxis_inner_eq (T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ))
    (horth : ∀ a b, T a ⬝ᵥ T b = a ⬝ᵥ b) (v : Fin 3 → ℝ) :
    ⟪coordinateToEuclidean v, pstarFrameAxis T⟫ = T v 2 := by
  unfold pstarFrameAxis
  rw [← pstar_orth_inner_eq T horth, T.apply_symm_apply]
  rw [coordinateToEuclidean_apply, coordinateToEuclidean_apply, EuclideanSpace.inner_toLp_toLp,
    star_trivial]
  simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul, add_zero, zero_add, one_mul]

/-- Linear isometry identifying `ℂ` with the horizontal plane `(pstarFrameAxis T)⊥`. -/
def pstarHorizMap (T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ))
    (horth : ∀ a b, T a ⬝ᵥ T b = a ⬝ᵥ b) :
    ℂ →L[ℝ] normalReferencePlane (pstarFrameAxis T) :=
  (show ℂ →ₗ[ℝ] normalReferencePlane (pstarFrameAxis T) from
    { toFun := fun z =>
        ⟨coordinateToEuclidean (T.symm ![z.re, z.im, 0]), by
          rw [normalReferencePlane_mem, pstarFrameAxis_inner_eq T horth, T.apply_symm_apply]
          rfl⟩
      map_add' := fun z₁ z₂ => by
        apply Subtype.ext
        change coordinateToEuclidean (T.symm ![(z₁ + z₂).re, (z₁ + z₂).im, 0]) =
          coordinateToEuclidean (T.symm ![z₁.re, z₁.im, 0]) +
            coordinateToEuclidean (T.symm ![z₂.re, z₂.im, 0])
        rw [← map_add, ← map_add]
        congr 2; ext i; fin_cases i <;> simp
      map_smul' := fun c z => by
        apply Subtype.ext
        change coordinateToEuclidean (T.symm ![(c • z).re, (c • z).im, 0]) =
          c • coordinateToEuclidean (T.symm ![z.re, z.im, 0])
        rw [← map_smul, ← map_smul]
        congr 2; ext i; fin_cases i <;> simp }).toContinuousLinearMap

theorem pstarHorizMap_norm (T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ))
    (horth : ∀ a b, T a ⬝ᵥ T b = a ⬝ᵥ b) (z : ℂ) :
    ‖pstarHorizMap T horth z‖ = ‖z‖ := by
  change ‖coordinateToEuclidean (T.symm ![z.re, z.im, 0])‖ = ‖z‖
  rw [pstar_orth_norm_eq T.symm (pstar_ep_orth_symm T horth)]
  have hsq : ‖coordinateToEuclidean ![z.re, z.im, 0]‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [coordinateToEuclidean_apply, EuclideanSpace.norm_sq_eq, Complex.sq_norm, Complex.normSq_apply]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

theorem pstarHorizMap_proj_eq (T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ))
    (horth : ∀ a b, T a ⬝ᵥ T b = a ⬝ᵥ b) (v : Fin 3 → ℝ) :
    (normalReferencePlane (pstarFrameAxis T)).orthogonalProjectionOnto (coordinateToEuclidean v) =
      pstarHorizMap T horth ((T v 0 : ℂ) + (T v 1 : ℂ) * I) := by
  let K := normalReferencePlane (pstarFrameAxis T)
  let z : ℂ := (T v 0 : ℂ) + (T v 1 : ℂ) * I
  have hdecomp : coordinateToEuclidean v =
      (pstarHorizMap T horth z : SurfaceEuclideanSpace) + (T v 2) • pstarFrameAxis T := by
    have hvec : v = T.symm ![z.re, z.im, 0] + (T v 2) • T.symm ![0, 0, 1] := by
      apply T.injective
      rw [map_add, map_smul, T.apply_symm_apply, T.apply_symm_apply]
      ext i; fin_cases i <;> simp [z]
    conv_lhs => rw [hvec]
    rw [map_add, map_smul]; rfl
  have horth_axis : pstarFrameAxis T ∈ Kᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    exact (normalReferencePlane_mem (pstarFrameAxis T) w).mp hw
  have hproj_axis : K.orthogonalProjectionOnto ((T v 2) • pstarFrameAxis T) = 0 := by
    rw [map_smul, (Submodule.orthogonalProjectionOnto_eq_zero_iff).mpr horth_axis, smul_zero]
  rw [hdecomp, map_add, hproj_axis, add_zero]
  exact K.orthogonalProjectionOnto_mem_subspace_eq_self (pstarHorizMap T horth z)

theorem pstarHorizMap_injective (T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ))
    (horth : ∀ a b, T a ⬝ᵥ T b = a ⬝ᵥ b) :
    Function.Injective (pstarHorizMap T horth) := by
  intro z₁ z₂ h
  have hsub : pstarHorizMap T horth (z₁ - z₂) = 0 := by rw [map_sub, h, sub_self]
  have hn : ‖z₁ - z₂‖ = 0 := by rw [← pstarHorizMap_norm T horth, hsub, norm_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)

/-! ## 2. Normal-Vector Closeness from Log-Graph Slope -/

/-- If a smooth log-graph `(Φ, u)` has slope `≤ ε_sl` at `w₀`, then the surface unit normal at
`Φ w₀` is within `2 * ε_sl` of `±pstarFrameAxis T`. -/
theorem pstar_surface_log_graph_normal_close_of_slope
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (embedded : IsEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    {N : M → SurfaceEuclideanSpace} (unit : ∀ q, ‖N q‖ = 1)
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (y₀ : M) {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} (horth : ∀ a b, T a ⬝ᵥ T b = a ⬝ᵥ b)
    {Φ : ℂ → M} {u : ℂ → ℝ} {U : Set ℂ} (openU : IsOpen U)
    {w₀ : ℂ} (hw₀ : w₀ ∈ U)
    (hsmooth : ∀ w ∈ U, ContDiffAt ℝ ∞ u w)
    (hgraph : ∀ w ∈ U, T (Y (Φ w) - Y y₀) = logarithmicGraph u w)
    {ε_sl : ℝ} (hε : 0 ≤ ε_sl) (hslope : ‖utsMgSlope u w₀‖ ≤ ε_sl) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ‖pstarFrameAxis T - σ • N (Φ w₀)‖ ≤ 2 * ε_sl := by
  have horthS := pstar_ep_orth_symm T horth
  have hYΦ_eq : ∀ w ∈ U, Y (Φ w) = Y y₀ + T.symm (logarithmicGraph u w) := fun w hw => by
    have h1 := congrArg T.symm (hgraph w hw); rw [T.symm_apply_apply] at h1; rw [← h1]; abel
  have hYΦ_sm : ContDiffAt ℝ ∞ (Y ∘ Φ) w₀ := by
    have hev : Y ∘ Φ =ᶠ[𝓝 w₀] fun z => Y y₀ + T.symm (logarithmicGraph u z) := by
      filter_upwards [openU.mem_nhds hw₀] with z hz; exact hYΦ_eq z hz
    exact (contDiffAt_const.add (T.symm.contDiff.contDiffAt.comp w₀
      (logarithmicGraph_contDiffAt (hsmooth w₀ hw₀)))).congr_of_eventuallyEq hev
  -- Tangency: `⟪coordinateToEuclidean (fderiv (Y ∘ Φ) w₀ v), N (Φ w₀)⟫ = 0` for every `v : ℂ`.
  obtain ⟨D, -, hfac⟩ := embedded_surface_parameter_chart_derivative embedded
    (regular (Φ w₀)) (mem_chart_source ℂ _)
    ((hYΦ_sm.differentiableAt (by simp)).hasFDerivAt)
  have htan : ∀ v : ℂ, ⟪coordinateToEuclidean (fderiv ℝ (Y ∘ Φ) w₀ v), N (Φ w₀)⟫ = 0 := fun v => by
    have h1 := congrArg (fun L : ℂ →L[ℝ] (Fin 3 → ℝ) => L v) hfac
    simp only [ContinuousLinearMap.comp_apply] at h1
    rw [← h1]; exact perpendicular (Φ w₀) (D v)
  have hfd_YΦ : ∀ v : ℂ, fderiv ℝ (Y ∘ Φ) w₀ v =
      T.symm ![(Complex.exp w₀ * v).re, (Complex.exp w₀ * v).im, fderiv ℝ u w₀ v] := by
    have hev : Y ∘ Φ =ᶠ[𝓝 w₀] fun z => Y y₀ + T.symm (logarithmicGraph u z) := by
      filter_upwards [openU.mem_nhds hw₀] with z hz; exact hYΦ_eq z hz
    have hmul : HasFDerivAt Complex.exp ((ContinuousLinearMap.mul ℝ ℂ) (Complex.exp w₀)) w₀ :=
      ((Complex.hasDerivAt_exp w₀).hasFDerivAt.restrictScalars ℝ).congr_fderiv
        (by ext x; simp [mul_comm])
    have hlog_fd : HasFDerivAt (logarithmicGraph u)
        (ContinuousLinearMap.pi ![Complex.reCLM.comp ((ContinuousLinearMap.mul ℝ ℂ) (Complex.exp w₀)),
          Complex.imCLM.comp ((ContinuousLinearMap.mul ℝ ℂ) (Complex.exp w₀)),
          fderiv ℝ u w₀]) w₀ := by
      rw [hasFDerivAt_pi]; intro i; fin_cases i
      · exact Complex.reCLM.hasFDerivAt.comp w₀ hmul
      · exact Complex.imCLM.hasFDerivAt.comp w₀ hmul
      · exact ((hsmooth w₀ hw₀).differentiableAt (by simp)).hasFDerivAt
    have hcomp := ((T.symm.hasFDerivAt.comp w₀ hlog_fd).const_add (Y y₀)).congr_of_eventuallyEq hev
    intro v
    rw [hcomp.fderiv]; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    congr 1; ext i; fin_cases i <;> rfl
  let n_rot : Fin 3 → ℝ := T (surfaceCartesianEquiv (N (Φ w₀)))
  have hn_norm : n_rot 0 ^ 2 + n_rot 1 ^ 2 + n_rot 2 ^ 2 = 1 := by
    have h1 : ‖coordinateToEuclidean n_rot‖ = 1 := by
      dsimp only [n_rot]; rw [pstar_orth_norm_eq T horth, surfaceEuclidean_toCartesian, unit]
    have hsq : ‖coordinateToEuclidean n_rot‖ ^ 2 = 1 := by rw [h1, one_pow]
    rw [coordinateToEuclidean_apply, EuclideanSpace.norm_sq_eq] at hsq
    simpa [Fin.sum_univ_three] using hsq
  have horth_eq : ∀ v : ℂ, (Complex.exp w₀ * v).re * n_rot 0 + (Complex.exp w₀ * v).im * n_rot 1 +
      fderiv ℝ u w₀ v * n_rot 2 = 0 := fun v => by
    have h0 := htan v
    rw [hfd_YΦ v, ← surfaceEuclidean_toCartesian (N (Φ w₀)), ← pstar_orth_inner_eq T horth,
      T.apply_symm_apply] at h0
    have h1 : ⟪coordinateToEuclidean ![(Complex.exp w₀ * v).re, (Complex.exp w₀ * v).im, fderiv ℝ u w₀ v],
        coordinateToEuclidean n_rot⟫ = 0 := h0
    rw [coordinateToEuclidean_apply, coordinateToEuclidean_apply, EuclideanSpace.inner_toLp_toLp,
      star_trivial] at h1
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h1
    linarith only [h1]
  have heq1 := horth_eq 1
  have heqI := horth_eq I
  simp only [mul_one, Complex.mul_I_re, Complex.mul_I_im] at heq1 heqI
  have hexp_sq : (Complex.exp w₀).re ^ 2 + (Complex.exp w₀).im ^ 2 = Real.exp w₀.re ^ 2 := by
    have h1 : (Complex.exp w₀).re ^ 2 + (Complex.exp w₀).im ^ 2 = ‖Complex.exp w₀‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [h1, Complex.norm_exp]
  have hxy_id : Real.exp w₀.re ^ 2 * (n_rot 0 ^ 2 + n_rot 1 ^ 2) =
      (fderiv ℝ u w₀ 1 ^ 2 + fderiv ℝ u w₀ I ^ 2) * n_rot 2 ^ 2 := by
    rw [← hexp_sq]
    have h1a : (Complex.exp w₀).re * n_rot 0 + (Complex.exp w₀).im * n_rot 1 =
        -(fderiv ℝ u w₀ 1 * n_rot 2) := by linarith only [heq1]
    have h2a : -(Complex.exp w₀).im * n_rot 0 + (Complex.exp w₀).re * n_rot 1 =
        -(fderiv ℝ u w₀ I * n_rot 2) := by linarith only [heqI]
    have h1 : ((Complex.exp w₀).re * n_rot 0 + (Complex.exp w₀).im * n_rot 1) ^ 2 =
        (fderiv ℝ u w₀ 1 * n_rot 2) ^ 2 := by rw [h1a]; ring
    have h2 : (-(Complex.exp w₀).im * n_rot 0 + (Complex.exp w₀).re * n_rot 1) ^ 2 =
        (fderiv ℝ u w₀ I * n_rot 2) ^ 2 := by rw [h2a]; ring
    linarith only [h1, h2]
  have hgrad_sq : fderiv ℝ u w₀ 1 ^ 2 + fderiv ℝ u w₀ I ^ 2 ≤ (ε_sl * Real.exp w₀.re) ^ 2 := by
    have hg : ‖utsMgGrad u w₀‖ ≤ ε_sl * Real.exp w₀.re := by
      rw [uts_mg_grad_norm_eq, mul_comm]
      exact mul_le_mul_of_nonneg_right hslope (Real.exp_pos _).le
    rw [← uts_mg_grad_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) hg 2
  have hxy_le : n_rot 0 ^ 2 + n_rot 1 ^ 2 ≤ ε_sl ^ 2 := by
    have hn2_le : n_rot 2 ^ 2 ≤ 1 := by nlinarith only [hn_norm, sq_nonneg (n_rot 0), sq_nonneg (n_rot 1)]
    have hprod : Real.exp w₀.re ^ 2 * (n_rot 0 ^ 2 + n_rot 1 ^ 2) ≤ Real.exp w₀.re ^ 2 * ε_sl ^ 2 := by
      rw [hxy_id]
      calc (fderiv ℝ u w₀ 1 ^ 2 + fderiv ℝ u w₀ I ^ 2) * n_rot 2 ^ 2
          ≤ (ε_sl * Real.exp w₀.re) ^ 2 * 1 :=
            mul_le_mul hgrad_sq hn2_le (sq_nonneg _) (by positivity)
        _ = Real.exp w₀.re ^ 2 * ε_sl ^ 2 := by ring
    exact le_of_mul_le_mul_left hprod (pow_pos (Real.exp_pos _) 2)
  -- Pick `σ = 1` if `0 ≤ n_rot 2`, else `σ = -1`.
  have hchoose : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ‖coordinateToEuclidean (![0, 0, 1] - σ • n_rot)‖ ≤ 2 * ε_sl := by
    have hstep : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → 0 ≤ σ * n_rot 2 →
        ‖coordinateToEuclidean (![0, 0, 1] - σ • n_rot)‖ ≤ 2 * ε_sl := by
      intro σ hσ hpos
      have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
      have hsq : ‖coordinateToEuclidean (![0, 0, 1] - σ • n_rot)‖ ^ 2 ≤ (2 * ε_sl) ^ 2 := by
        rw [coordinateToEuclidean_apply, EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        have hval : (0 - σ * n_rot 0) ^ 2 + (0 - σ * n_rot 1) ^ 2 + (1 - σ * n_rot 2) ^ 2 =
            2 - 2 * (σ * n_rot 2) := by
          have : σ ^ 2 * (n_rot 0 ^ 2 + n_rot 1 ^ 2 + n_rot 2 ^ 2) = 1 := by rw [hσ2, hn_norm, one_mul]
          linarith only [this]
        have h1 : 1 - (σ * n_rot 2) ^ 2 = n_rot 0 ^ 2 + n_rot 1 ^ 2 := by
          have : (σ * n_rot 2) ^ 2 = σ ^ 2 * n_rot 2 ^ 2 := by ring
          rw [this, hσ2, one_mul]; linarith only [hn_norm]
        have h2 : 2 - 2 * (σ * n_rot 2) ≤ 2 * (1 - (σ * n_rot 2) ^ 2) := by
          have hle1 : σ * n_rot 2 ≤ 1 := by
            have : (σ * n_rot 2) ^ 2 ≤ 1 := by linarith only [h1, sq_nonneg (n_rot 0), sq_nonneg (n_rot 1)]
            nlinarith only [this, hpos]
          nlinarith only [hpos, hle1]
        nlinarith only [hval, h1, h2, hxy_le, sq_nonneg ε_sl]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    rcases le_or_gt 0 (n_rot 2) with hge | hlt
    · exact ⟨1, Or.inl rfl, hstep 1 (Or.inl rfl) (by linarith only [hge])⟩
    · exact ⟨-1, Or.inr rfl, hstep (-1) (Or.inr rfl) (by linarith only [hlt])⟩
  obtain ⟨σ, hσ, hbd⟩ := hchoose
  refine ⟨σ, hσ, ?_⟩
  have heq : pstarFrameAxis T - σ • N (Φ w₀) =
      coordinateToEuclidean (T.symm (![0, 0, 1] - σ • n_rot)) := by
    unfold pstarFrameAxis
    rw [map_sub, map_smul, map_sub, map_smul]
    dsimp only [n_rot]; rw [T.symm_apply_apply, surfaceEuclidean_toCartesian]
  rw [heq, pstar_orth_norm_eq T.symm horthS]
  exact hbd

/-! ## 3. Lifting a Nearly-Horizontal `UniformTangentGraph` to a `C^∞` Minimal Log-Graph -/

/-- Lifts a `UniformTangentGraph Y N p B r` whose center normal is within `1 / 16` of
`±pstarFrameAxis T` (`4 B r ≤ 1 / 16`) to a `C^∞` minimal log-polar graph `(Φ_loc, u_loc)` on
`ball w₀ δ_log` (`δ_log ≤ 1 / 4`, `4 * δ_log * e^{w₀.re} < r / 2`) with `SublinearSepMinimalGraph`
control and intrinsic ball containment `Φ_loc w ∈ ℬ_r(p)`. -/
theorem pstar_surface_utg_log_graph
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (embedded : IsEmbedding Y)
    (smoothY : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (q : M) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q w⟫ =
        g.inner q v w)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {N : M → SurfaceEuclideanSpace} (unit : ∀ q, ‖N q‖ = 1)
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (y₀ p : M) {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} (horth : ∀ a b, T a ⬝ᵥ T b = a ⬝ᵥ b)
    {B r δ_log : ℝ} {w₀ : ℂ}
    (G : UniformTangentGraph Y N p B r)
    (hB : 0 ≤ B) (hr : 0 < r) (h4Br : 4 * B * r ≤ 1 / 16)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hnear : ‖pstarFrameAxis T - σ • N p‖ ≤ 1 / 16)
    (hproj_re : T (Y p - Y y₀) 0 = (Complex.exp w₀).re)
    (hproj_im : T (Y p - Y y₀) 1 = (Complex.exp w₀).im)
    (hδ_pos : 0 < δ_log) (hδ_le : δ_log ≤ 1 / 4)
    (hδ_room : 4 * δ_log * Real.exp w₀.re < r / 2) :
    ∃ (Φ_loc : ℂ → M) (u_loc : ℂ → ℝ),
      Φ_loc w₀ = p ∧
      ContinuousOn Φ_loc (ball w₀ δ_log) ∧
      (∀ w ∈ ball w₀ δ_log, T (Y (Φ_loc w) - Y y₀) = logarithmicGraph u_loc w) ∧
      SublinearSepMinimalGraph u_loc (ball w₀ δ_log) ∧
      (∀ w ∈ ball w₀ δ_log, ‖utsMgSlope u_loc w‖ ≤ 1 / 2) ∧
      (∀ w ∈ ball w₀ δ_log, ‖pstarFrameAxis T - σ • N (Φ_loc w)‖ ≤ 1 / 8) ∧
      (∀ w ∈ ball w₀ δ_log, riemannianEDistOf g p (Φ_loc w) ≤ ENNReal.ofReal r) := by
  let V := pstarFrameAxis T
  have hV_unit : ‖V‖ = 1 := pstarFrameAxis_norm T horth
  let r' : ℝ := 2 * δ_log * Real.exp w₀.re
  have hr'_pos : 0 < r' := by positivity
  have hroom : 2 * r' < r / 2 := by dsimp only [r']; linarith only [hδ_room]
  obtain ⟨s, hs0, hs_prop⟩ := uniformTangentGraph_section_over_plane G (unit p) embedded regular
    perpendicular hB hV_unit hσ (hnear.trans (by norm_num)) (h4Br.trans (by norm_num)) hr'_pos hroom
  let Hmap := pstarHorizMap T horth
  let φ_c : ℂ → normalReferencePlane V := fun w => Hmap (Complex.exp w - Complex.exp w₀)
  let Φ_loc : ℂ → M := fun w => G.complexParameter (unit p) (s (φ_c w))
  let u_loc : ℂ → ℝ := fun w => T (Y (Φ_loc w) - Y y₀) 2
  have hφ_ball : ∀ w ∈ ball w₀ δ_log, φ_c w ∈ ball (0 : normalReferencePlane V) r' := by
    intro w hw
    rw [mem_ball_zero_iff]
    dsimp only [φ_c, Hmap]
    rw [pstarHorizMap_norm T horth]
    have hfac : Complex.exp w - Complex.exp w₀ = Complex.exp w₀ * (Complex.exp (w - w₀) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add, add_sub_cancel]
    have hdw : ‖w - w₀‖ < δ_log := by simpa only [mem_ball, dist_eq_norm] using hw
    have hexp_le : Real.exp ‖w - w₀‖ ≤ 2 := by
      have h1 : (1 : ℝ) - 1 / 4 ≤ Real.exp (-(1 / 4 : ℝ)) := by
        linarith only [Real.add_one_le_exp (-(1 / 4 : ℝ))]
      have h2 : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
        rw [show (4 / 3 : ℝ) = (1 - 1 / 4)⁻¹ by norm_num]
        have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 - 1 / 4) h1
        rwa [← Real.exp_neg, neg_neg] at this
      exact (Real.exp_le_exp.mpr (hdw.le.trans hδ_le)).trans (h2.trans (by norm_num))
    rw [hfac, norm_mul, Complex.norm_exp]
    have hsub := pstar_norm_exp_sub_one_le (w - w₀)
    have h1 : ‖Complex.exp (w - w₀) - 1‖ < 2 * δ_log :=
      hsub.trans_lt (by nlinarith only [hdw, hexp_le, norm_nonneg (w - w₀)])
    have h2 := mul_lt_mul_of_pos_left h1 (Real.exp_pos w₀.re)
    dsimp only [r']; linarith only [h2]
  have hΦ_w0 : Φ_loc w₀ = p := by
    have h0 : φ_c w₀ = 0 := by simp [φ_c]
    dsimp only [Φ_loc]; rw [h0, hs0]
    change G.parameter (normalReferencePlaneCoordinates (unit p) 0) = p
    rw [map_zero, G.center]
  have hgraph_loc : ∀ w ∈ ball w₀ δ_log, T (Y (Φ_loc w) - Y y₀) = logarithmicGraph u_loc w := by
    intro w hw
    have hproj := (hs_prop (φ_c w) (hφ_ball w hw)).2.1
    have hcenter0 : G.complexPosition (unit p) 0 = coordinateToEuclidean (Y p) := by
      change coordinateToEuclidean (Y (G.parameter (normalReferencePlaneCoordinates (unit p) 0))) = _
      rw [map_zero, G.center]
    rw [hcenter0] at hproj
    have hdiff_eq : G.complexPosition (unit p) (s (φ_c w)) - coordinateToEuclidean (Y p) =
        coordinateToEuclidean (Y (Φ_loc w) - Y p) := by
      rw [map_sub]; rfl
    rw [hdiff_eq, pstarHorizMap_proj_eq T horth] at hproj
    have hsub_z : ((T (Y (Φ_loc w) - Y p) 0 : ℂ) + (T (Y (Φ_loc w) - Y p) 1 : ℂ) * I) =
        Complex.exp w - Complex.exp w₀ := pstarHorizMap_injective T horth hproj
    have hre_d : T (Y (Φ_loc w) - Y p) 0 = (Complex.exp w).re - (Complex.exp w₀).re := by
      have := congrArg Complex.re hsub_z; simpa using this
    have him_d : T (Y (Φ_loc w) - Y p) 1 = (Complex.exp w).im - (Complex.exp w₀).im := by
      have := congrArg Complex.im hsub_z; simpa using this
    have hadd_v : T (Y (Φ_loc w) - Y y₀) = T (Y (Φ_loc w) - Y p) + T (Y p - Y y₀) := by
      rw [← map_add]; congr 1; abel
    ext i; fin_cases i
    · change T (Y (Φ_loc w) - Y y₀) 0 = (Complex.exp w).re
      rw [hadd_v]; simp only [Pi.add_apply, hre_d, hproj_re]; ring
    · change T (Y (Φ_loc w) - Y y₀) 1 = (Complex.exp w).im
      rw [hadd_v]; simp only [Pi.add_apply, him_d, hproj_im]; ring
    · rfl
  have hXΦ_sm : ∀ w ∈ ball w₀ δ_log, ContDiffAt ℝ ∞ ((coordinateToEuclidean ∘ Y) ∘ Φ_loc) w := by
    intro w hw
    have hφ_sm : ContDiffAt ℝ ∞ φ_c w :=
      Hmap.contDiff.contDiffAt.comp w (Complex.contDiff_exp.contDiffAt.sub contDiffAt_const)
    have hcomp := (hs_prop (φ_c w) (hφ_ball w hw)).2.2.2.1.comp w hφ_sm
    exact hcomp
  have hu_sm : ∀ w ∈ ball w₀ δ_log, ContDiffAt ℝ ∞ u_loc w := fun w hw => by
    have h1 : u_loc = fun z =>
        ⟪((coordinateToEuclidean ∘ Y) ∘ Φ_loc) z - coordinateToEuclidean (Y y₀), V⟫ := by
      funext z; dsimp only [u_loc, Function.comp_apply, V]
      rw [← map_sub, pstarFrameAxis_inner_eq T horth]
    rw [h1]
    exact ((hXΦ_sm w hw).sub contDiffAt_const).inner ℝ contDiffAt_const
  have hΦ_cont : ContinuousOn Φ_loc (ball w₀ δ_log) := by
    intro w hw
    have hY_cont : ContinuousAt (Y ∘ Φ_loc) w := by
      have h1 : Y ∘ Φ_loc = surfaceCartesianEquiv ∘ ((coordinateToEuclidean ∘ Y) ∘ Φ_loc) := by
        funext z; exact (surfaceCartesian_toEuclidean _).symm
      rw [h1]; exact surfaceCartesianEquiv.continuous.continuousAt.comp (hXΦ_sm w hw).continuousAt
    exact (embedded.isInducing.continuousAt_iff.mpr hY_cont).continuousWithinAt
  have hu_min : ∀ w ∈ ball w₀ δ_log, coordinateMeanCurvature (logarithmicGraph u_loc) w = 0 := by
    intro w hw
    have hY_sm : ContDiffAt ℝ ∞ (Y ∘ Φ_loc) w := by
      have h1 : Y ∘ Φ_loc = surfaceCartesianEquiv ∘ ((coordinateToEuclidean ∘ Y) ∘ Φ_loc) := by
        funext z; exact (surfaceCartesian_toEuclidean _).symm
      rw [h1]; exact surfaceCartesianEquiv.contDiff.contDiffAt.comp w (hXΦ_sm w hw)
    have hmin1 := embedded_minimal_surface_parameter embedded regular minimal hY_sm
    have hmin2 := coordinate_minimal_orthogonal_affine T horth (-T (Y y₀)) hmin1
    have hev : (fun z => -T (Y y₀) + T ((Y ∘ Φ_loc) z)) =ᶠ[𝓝 w] logarithmicGraph u_loc := by
      filter_upwards [isOpen_ball.mem_nhds hw] with z hz
      have h1 : -T (Y y₀) + T (Y (Φ_loc z)) = T (Y (Φ_loc z) - Y y₀) := by rw [map_sub]; abel
      rw [Function.comp_apply, h1, hgraph_loc z hz]
    rwa [coordinateMeanCurvature_congr hev] at hmin2
  have hnormal_loc : ∀ w ∈ ball w₀ δ_log, ‖V - σ • N (Φ_loc w)‖ ≤ 1 / 8 := fun w hw => by
    have hs_ball : s (φ_c w) ∈ ball (0 : ℂ) r :=
      ball_subset_ball (by linarith only [hr]) (hs_prop (φ_c w) (hφ_ball w hw)).1
    have hn := G.normal_near (unit p) hB hσ (V := V) hs_ball
    linarith only [hn, hnear, h4Br]
  have hdu_le : ∀ w ∈ ball w₀ δ_log, ∀ v : ℂ, |fderiv ℝ u_loc w v| ≤ (1 / 4 : ℝ) * Real.exp w.re * ‖v‖ := by
    intro w hw v
    have hsp := hs_prop (φ_c w) (hφ_ball w hw)
    have hs_ball : s (φ_c w) ∈ ball (0 : ℂ) r := ball_subset_ball (by linarith only [hr]) hsp.1
    have hφ_fd : HasFDerivAt φ_c (Hmap.comp ((ContinuousLinearMap.mul ℝ ℂ) (Complex.exp w))) w := by
      have hexp_d : HasFDerivAt (fun z => Complex.exp z - Complex.exp w₀)
          ((ContinuousLinearMap.mul ℝ ℂ) (Complex.exp w)) w :=
        (((Complex.hasDerivAt_exp w).hasFDerivAt.restrictScalars ℝ).sub_const _).congr_fderiv
          (by ext x; simp [mul_comm])
      exact Hmap.hasFDerivAt.comp w hexp_d
    have hX_fd : HasFDerivAt ((coordinateToEuclidean ∘ Y) ∘ Φ_loc)
        ((fderiv ℝ (G.complexPosition (unit p) ∘ s) (φ_c w)).comp
          (Hmap.comp ((ContinuousLinearMap.mul ℝ ℂ) (Complex.exp w)))) w :=
      ((hsp.2.2.2.1.differentiableAt (by simp)).hasFDerivAt).comp w hφ_fd
    have hu_eq : u_loc = fun z =>
        ⟪((coordinateToEuclidean ∘ Y) ∘ Φ_loc) z - coordinateToEuclidean (Y y₀), V⟫ := by
      funext z; dsimp only [u_loc, Function.comp_apply, V]
      rw [← map_sub, pstarFrameAxis_inner_eq T horth]
    have hu_fd : HasFDerivAt u_loc
        (ContinuousLinearMap.comp (innerSL ℝ V) (fderiv ℝ ((coordinateToEuclidean ∘ Y) ∘ Φ_loc) w)) w := by
      have h1 : HasFDerivAt (fun z => ⟪((coordinateToEuclidean ∘ Y) ∘ Φ_loc) z - coordinateToEuclidean (Y y₀), V⟫)
          ((innerSL ℝ V).comp (fderiv ℝ ((coordinateToEuclidean ∘ Y) ∘ Φ_loc) w)) w := by
        have h2 := (hX_fd.sub_const (coordinateToEuclidean (Y y₀)))
        rw [← hX_fd.fderiv] at h2
        have h3 := (innerSL ℝ V).hasFDerivAt.comp w h2
        simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm] using h3
      rwa [← hu_eq] at h1
    rw [hu_fd.fderiv]
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    rw [real_inner_comm, hX_fd.fderiv]
    simp only [ContinuousLinearMap.comp_apply]
    set dH : normalReferencePlane V := Hmap (Complex.exp w * v)
    have hsl := G.slope_bound (unit p) embedded regular perpendicular (h := s)
      (hsp.2.2.1.differentiableAt (by simp)) hs_ball dH V σ
    have hspd := hsp.2.2.2.2 dH
    have hdH_norm : ‖dH‖ = Real.exp w.re * ‖v‖ := by
      dsimp only [dH, Hmap]; rw [pstarHorizMap_norm T horth, norm_mul, Complex.norm_exp]
    have hn_le := hnormal_loc w hw
    change |⟪fderiv ℝ (G.complexPosition (unit p) ∘ s) (φ_c w) dH, V⟫| ≤ _
    calc |⟪fderiv ℝ (G.complexPosition (unit p) ∘ s) (φ_c w) dH, V⟫|
        ≤ ‖fderiv ℝ (G.complexPosition (unit p) ∘ s) (φ_c w) dH‖ * ‖V - σ • N (Φ_loc w)‖ := hsl
      _ ≤ (2 * ‖dH‖) * (1 / 8) := mul_le_mul hspd hn_le (norm_nonneg _) (by positivity)
      _ = (1 / 4 : ℝ) * Real.exp w.re * ‖v‖ := by rw [hdH_norm]; ring
  have hgrad_loc : ∀ w ∈ ball w₀ δ_log,
      fderiv ℝ u_loc w 1 ^ 2 + fderiv ℝ u_loc w I ^ 2 ≤ Real.exp (2 * w.re) / 4 := fun w hw => by
    have h1 := hdu_le w hw 1
    have hI := hdu_le w hw I
    rw [norm_one, mul_one] at h1
    rw [Complex.norm_I, mul_one] at hI
    have hsq1 : fderiv ℝ u_loc w 1 ^ 2 ≤ ((1 / 4 : ℝ) * Real.exp w.re) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hsqI : fderiv ℝ u_loc w I ^ 2 ≤ ((1 / 4 : ℝ) * Real.exp w.re) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hI 2
    have hexp2 : Real.exp (2 * w.re) = Real.exp w.re ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [hexp2]; nlinarith only [hsq1, hsqI]
  have hslope_loc : ∀ w ∈ ball w₀ δ_log, ‖utsMgSlope u_loc w‖ ≤ 1 / 2 := fun w hw => by
    rw [uts_mg_slope_norm]
    have hgn : ‖utsMgGrad u_loc w‖ ≤ (1 / 2 : ℝ) * Real.exp w.re := by
      have hsq : ‖utsMgGrad u_loc w‖ ^ 2 ≤ ((1 / 2 : ℝ) * Real.exp w.re) ^ 2 := by
        rw [uts_mg_grad_norm_sq]
        have hexp2 : Real.exp (2 * w.re) = Real.exp w.re ^ 2 := by rw [sq, ← Real.exp_add]; congr 1; ring
        have hg := hgrad_loc w hw; rw [hexp2] at hg; linarith only [hg]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    calc Real.exp (-w.re) * ‖utsMgGrad u_loc w‖
        ≤ Real.exp (-w.re) * ((1 / 2 : ℝ) * Real.exp w.re) :=
          mul_le_mul_of_nonneg_left hgn (Real.exp_pos _).le
      _ = (1 / 2 : ℝ) * (Real.exp (-w.re) * Real.exp w.re) := by ring
      _ = 1 / 2 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hdist_loc : ∀ w ∈ ball w₀ δ_log, riemannianEDistOf g p (Φ_loc w) ≤ ENNReal.ofReal r := by
    intro w hw
    set z_s : ℂ := s (φ_c w)
    have hz_s : z_s ∈ ball (0 : ℂ) (r / 2) := (hs_prop (φ_c w) (hφ_ball w hw)).1
    let a : normalReferencePlane (N p) := normalReferencePlaneCoordinates (unit p) z_s
    have ha_norm : ‖a‖ < r / 2 := by
      have h1 : ‖a‖ = ‖z_s‖ := (normalReferencePlaneCoordinates (unit p)).norm_map z_s
      rw [h1]; exact mem_ball_zero_iff.mp hz_s
    let γ_r : ℝ → M := fun τ => G.parameter (τ • a)
    have hmem_Ioo : ∀ τ ∈ Ioo (-1 : ℝ) 2, τ • a ∈ ball (0 : normalReferencePlane (N p)) r := fun τ hτ => by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs]
      have hτabs : |τ| < 2 := abs_lt.mpr ⟨by linarith only [hτ.1], hτ.2⟩
      nlinarith only [hτabs, ha_norm, norm_nonneg a]
    have hderiv : ∀ τ ∈ Ioo (-1 : ℝ) 2,
        HasDerivAt ((coordinateToEuclidean ∘ Y) ∘ γ_r)
          (fderiv ℝ ((coordinateToEuclidean ∘ Y) ∘ G.parameter) (τ • a) a) τ := fun τ hτ => by
      have h1 := ((G.smooth _ (hmem_Ioo τ hτ)).differentiableAt (by simp)).hasFDerivAt
      have h2 : HasDerivAt (fun t : ℝ => t • a) a τ := by simpa using (hasDerivAt_id τ).smul_const a
      simpa only [Function.comp_def] using h1.comp_hasDerivAt τ h2
    have hcont_v : ContinuousOn (fun τ => fderiv ℝ ((coordinateToEuclidean ∘ Y) ∘ G.parameter) (τ • a) a)
        (Ioo (-1 : ℝ) 2) := by
      have hsm2 : ContDiffOn ℝ 2 ((coordinateToEuclidean ∘ Y) ∘ G.parameter) (ball 0 r) := fun x hx =>
        ((G.smooth x hx).of_le (by simp)).contDiffWithinAt
      have hfd1 : ContinuousOn (fderiv ℝ ((coordinateToEuclidean ∘ Y) ∘ G.parameter)) (ball 0 r) :=
        (hsm2.fderiv_of_isOpen (m := 1) isOpen_ball (by norm_num)).continuousOn
      exact (hfd1.comp (continuous_id.smul continuous_const).continuousOn hmem_Ioo).clm_apply
        continuousOn_const
    have hbd_v : ∀ τ ∈ Icc (0 : ℝ) 1,
        ‖fderiv ℝ ((coordinateToEuclidean ∘ Y) ∘ G.parameter) (τ • a) a‖ ≤ 2 * ‖a‖ := fun τ hτ =>
      G.speed _ (hmem_Ioo τ ⟨by linarith only [hτ.1], by linarith only [hτ.2]⟩) a
    have hcd := cm2_curve_edist_le_of_extrinsic_deriv g embedded smoothY isometric regular
      (C := 2 * ‖a‖) (by positivity) hderiv hcont_v hbd_v (right_mem_Icc.mpr zero_le_one)
    have h0 : γ_r 0 = p := by dsimp only [γ_r]; rw [zero_smul, G.center]
    have h1 : γ_r 1 = Φ_loc w := by dsimp only [γ_r, Φ_loc, a, z_s]; rw [one_smul]; rfl
    rw [h0, h1, mul_one] at hcd
    exact hcd.trans (ENNReal.ofReal_le_ofReal (by linarith only [ha_norm]))
  exact ⟨Φ_loc, u_loc, hΦ_w0, hΦ_cont, hgraph_loc, ⟨hu_sm, hu_min, hgrad_loc⟩,
    hslope_loc, hnormal_loc, hdist_loc⟩

/-! ## 4. Tilt + Local Log-Graph Lift from a Vertically Close Reference Point (EP) -/

/-- **EP Local Log-Graph Continuation (`pstar_surface_ep_tilt_and_lift`)**:
Given a reference point `p₁` with nearly-vertical normal (`‖V - σ₁ N p₁‖ ≤ 1 / 40`) and a
vertically close point `p₂` (`|T (Y p₂ - Y p₁) 2| ≤ r / 10000`) having the same `T`-horizontal
projection `exp w₀`, with curvature `≤ B` on `ℬ̄_{4 r}(p₁)` and `ℬ̄_{4 r}(p₂)` (`1000 B r ≤ 1`),
constructs a `C^∞` minimal log-polar graph `(Φ_loc, u_loc)` through `p₂` on `ball w₀ δ_log`. -/
theorem pstar_surface_ep_tilt_and_lift
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (embedded : IsEmbedding Y)
    (smoothY : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (q : M) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q w⟫ =
        g.inner q v w)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {N : M → SurfaceEuclideanSpace} (continuousN : Continuous N) (unit : ∀ q, ‖N q‖ = 1)
    (perpendicular : ∀ q v, ⟪coordinateToEuclidean
      (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (y₀ p₁ p₂ : M) {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} (horth : ∀ a b, T a ⬝ᵥ T b = a ⬝ᵥ b)
    {B r ρ_prop δ_log : ℝ} {w₀ : ℂ}
    (hB : 0 ≤ B) (hr : 0 < r) (hsmall : 1000 * B * r ≤ 1)
    (hcurv₁ : ∀ q, riemannianEDistOf g p₁ q ≤ ENNReal.ofReal (4 * r) → surfaceCurvatureScale Y q ≤ B)
    (hcurv₂ : ∀ q, riemannianEDistOf g p₂ q ≤ ENNReal.ofReal (4 * r) → surfaceCurvatureScale Y q ≤ B)
    (hprop₁ : IsClosed (range Y ∩ closedBall (Y p₁) ρ_prop))
    (hprop₂ : IsClosed (range Y ∩ closedBall (Y p₂) ρ_prop))
    (hreach : 8 * r < ρ_prop)
    {σ₁ : ℝ} (hσ₁ : σ₁ = 1 ∨ σ₁ = -1) (hnear₁ : ‖pstarFrameAxis T - σ₁ • N p₁‖ ≤ 1 / 40)
    (hproj₁_re : T (Y p₁ - Y y₀) 0 = (Complex.exp w₀).re)
    (hproj₁_im : T (Y p₁ - Y y₀) 1 = (Complex.exp w₀).im)
    (hproj₂_re : T (Y p₂ - Y y₀) 0 = (Complex.exp w₀).re)
    (hproj₂_im : T (Y p₂ - Y y₀) 1 = (Complex.exp w₀).im)
    (hgap : |T (Y p₂ - Y p₁) 2| ≤ r / 10000)
    (hδ_pos : 0 < δ_log) (hδ_le : δ_log ≤ 1 / 4)
    (hδ_room : 4 * δ_log * Real.exp w₀.re < r / 2) :
    ∃ (Φ_loc : ℂ → M) (u_loc : ℂ → ℝ),
      Φ_loc w₀ = p₂ ∧
      ContinuousOn Φ_loc (ball w₀ δ_log) ∧
      (∀ w ∈ ball w₀ δ_log, T (Y (Φ_loc w) - Y y₀) = logarithmicGraph u_loc w) ∧
      SublinearSepMinimalGraph u_loc (ball w₀ δ_log) ∧
      (∀ w ∈ ball w₀ δ_log, ‖utsMgSlope u_loc w‖ ≤ 1 / 2) ∧
      (∀ w ∈ ball w₀ δ_log, riemannianEDistOf g p₂ (Φ_loc w) ≤ ENNReal.ofReal r) := by
  have hangle : 4 * B * r ≤ 1 / 4 := by linarith only [hsmall, hB, hr]
  obtain ⟨G₁⟩ := cm2_intrinsic_ball_uniform_tangent_graph g embedded smoothY isometric regular minimal
    continuousN unit perpendicular p₁ hB hr le_rfl hangle hcurv₁ hprop₁ hreach
  obtain ⟨G₂⟩ := cm2_intrinsic_ball_uniform_tangent_graph g embedded smoothY isometric regular minimal
    continuousN unit perpendicular p₂ hB hr le_rfl hangle hcurv₂ hprop₂ hreach
  have hclose : ‖coordinateToEuclidean (Y p₂) - coordinateToEuclidean (Y p₁)‖ ≤ r / 10000 := by
    rw [← map_sub, ← pstar_orth_norm_eq T horth]
    have h0 : T (Y p₂ - Y p₁) 0 = 0 := by
      have h1 : T (Y p₂ - Y p₁) = T (Y p₂ - Y y₀) - T (Y p₁ - Y y₀) := by rw [← map_sub]; congr 1; abel
      rw [h1]; simp only [Pi.sub_apply, hproj₂_re, hproj₁_re, sub_self]
    have h1 : T (Y p₂ - Y p₁) 1 = 0 := by
      have h2 : T (Y p₂ - Y p₁) = T (Y p₂ - Y y₀) - T (Y p₁ - Y y₀) := by rw [← map_sub]; congr 1; abel
      rw [h2]; simp only [Pi.sub_apply, hproj₂_im, hproj₁_im, sub_self]
    have hsq : ‖coordinateToEuclidean (T (Y p₂ - Y p₁))‖ ^ 2 = |T (Y p₂ - Y p₁) 2| ^ 2 := by
      rw [coordinateToEuclidean_apply, EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, h0, h1, abs_zero, zero_pow two_ne_zero, zero_add]
    have heq : ‖coordinateToEuclidean (T (Y p₂ - Y p₁))‖ = |T (Y p₂ - Y p₁) 2| :=
      (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq
    rw [heq]; exact hgap
  -- Normal alignment at `p₂`: split on whether the two `r`-sheets meet or are disjoint!
  have halign₂ : ∃ σ₂ : ℝ, (σ₂ = 1 ∨ σ₂ = -1) ∧ ‖pstarFrameAxis T - σ₂ • N p₂‖ ≤ 1 / 16 := by
    by_cases hmeet : ∃ a ∈ ball (0 : normalReferencePlane (N p₁)) r,
        ∃ b ∈ ball (0 : normalReferencePlane (N p₂)) r, Y (G₁.parameter a) = Y (G₂.parameter b)
    · obtain ⟨a, ha, b, hb, hYeq⟩ := hmeet
      have hpeq : G₁.parameter a = G₂.parameter b := embedded.injective hYeq
      have hn1 := G₁.normal_change a ha
      have hn2 := G₂.normal_change b hb
      rw [hpeq] at hn1
      have ha_lt : ‖a‖ < r := mem_ball_zero_iff.mp ha
      have hb_lt : ‖b‖ < r := mem_ball_zero_iff.mp hb
      have hdiff : ‖N p₁ - N p₂‖ ≤ 8 * B * r := by
        have htri := norm_sub_le_norm_sub_add_norm_sub (N p₁) (N (G₂.parameter b)) (N p₂)
        rw [norm_sub_rev (N p₁) (N (G₂.parameter b))] at htri
        have h1 : 4 * B * ‖a‖ ≤ 4 * B * r := mul_le_mul_of_nonneg_left ha_lt.le (by positivity)
        have h2 : 4 * B * ‖b‖ ≤ 4 * B * r := mul_le_mul_of_nonneg_left hb_lt.le (by positivity)
        linarith only [htri, hn1, hn2, h1, h2]
      refine ⟨σ₁, hσ₁, ?_⟩
      have hσ1_abs : ‖σ₁‖ = 1 := by rcases hσ₁ with rfl | rfl <;> simp
      have htri := norm_sub_le_norm_sub_add_norm_sub (pstarFrameAxis T) (σ₁ • N p₁) (σ₁ • N p₂)
      rw [← smul_sub, norm_smul, hσ1_abs, one_mul] at htri
      linarith only [htri, hnear₁, hdiff, hsmall]
    · push Not at hmeet
      have htilt := uniformTangentGraph_sheet_tilt G₁ G₂ embedded embedded regular regular
        perpendicular perpendicular (unit p₁) (unit p₂) hB hmeet (ρ := r / 10000) (τ := r / 8)
        (by positivity) (by linarith only [hr]) (by linarith only [hsmall, hB, hr])
        (by linarith only [hr]) hclose
      have hsin : ‖N p₁ - ⟪N p₁, N p₂⟫ • N p₂‖ ≤ 11 / 1000 := by
        have h1 : (r / 8) * ‖N p₁ - ⟪N p₁, N p₂⟫ • N p₂‖ ≤ (r / 8) * (11 / 1000) := by
          have hBr : 10 * (8 * B) * (r / 8) ^ 2 ≤ r / 800 := by
            have heq : 10 * (8 * B) * (r / 8) ^ 2 = (1000 * B * r) * (r / 800) := by ring
            rw [heq]; nlinarith only [hsmall, hr]
          linarith only [htilt, hBr, hr]
        exact le_of_mul_le_mul_left h1 (by positivity)
      obtain ⟨σ', hσ', hsq⟩ := unit_normal_sign_near (unit p₁) (unit p₂)
      have hnear12 : ‖N p₁ - σ' • N p₂‖ ≤ 2 / 100 := by
        have h1 : ‖N p₁ - σ' • N p₂‖ ^ 2 ≤ (2 / 100 : ℝ) ^ 2 := by
          have h2 : ‖N p₁ - ⟪N p₁, N p₂⟫ • N p₂‖ ^ 2 ≤ (11 / 1000 : ℝ) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hsin 2
          linarith only [hsq, h2]
        exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp h1
      refine ⟨σ₁ * σ', ?_, ?_⟩
      · rcases hσ₁ with rfl | rfl <;> rcases hσ' with rfl | rfl <;> norm_num
      · have hσ1_abs : ‖σ₁‖ = 1 := by rcases hσ₁ with rfl | rfl <;> simp
        have htri := norm_sub_le_norm_sub_add_norm_sub (pstarFrameAxis T) (σ₁ • N p₁) ((σ₁ * σ') • N p₂)
        rw [mul_smul, ← smul_sub, norm_smul, hσ1_abs, one_mul] at htri
        rw [mul_smul]
        linarith only [htri, hnear₁, hnear12]
  obtain ⟨σ₂, hσ₂, hnear₂⟩ := halign₂
  obtain ⟨Φ_loc, u_loc, h0, hcont, hgr, hsub, hsl, -, hdist⟩ :=
    pstar_surface_utg_log_graph g embedded smoothY isometric regular minimal unit perpendicular
      y₀ p₂ horth G₂ hB hr (by linarith only [hsmall, hB, hr]) hσ₂ hnear₂ hproj₂_re hproj₂_im
      hδ_pos hδ_le hδ_room
  exact ⟨Φ_loc, u_loc, h0, hcont, hgr, hsub, hsl, hdist⟩

/-! ## 5. Unique-or-Disjoint Continuation Principle for Smooth Log-Graphs -/

/-- Two smooth log-graphs `(Φ₁, u₁)` and `(Φ₂, u₂)` of an embedded surface `M` over a connected
open set `U ⊆ ℂ` either agree everywhere on `U` or are pointwise disjoint everywhere on `U`. -/
theorem pstar_surface_log_graph_unique_or_disjoint
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) M) {Y : M → Fin 3 → ℝ}
    (embedded : IsEmbedding Y)
    (smoothY : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    (isometric : ∀ (q : M) (v w : TangentSpace 𝓘(ℝ,ℂ) q),
      ⟪mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,SurfaceEuclideanSpace) (coordinateToEuclidean ∘ Y) q w⟫ =
        g.inner q v w)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (y₀ : M) {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} (horth : ∀ a b, T a ⬝ᵥ T b = a ⬝ᵥ b)
    {U : Set ℂ} (openU : IsOpen U) (connU : IsPreconnected U)
    {Φ₁ Φ₂ : ℂ → M} {u₁ u₂ : ℂ → ℝ}
    (hsm₁ : ∀ w ∈ U, ContDiffAt ℝ ∞ u₁ w) (hsm₂ : ∀ w ∈ U, ContDiffAt ℝ ∞ u₂ w)
    (hgr₁ : ∀ w ∈ U, T (Y (Φ₁ w) - Y y₀) = logarithmicGraph u₁ w)
    (hgr₂ : ∀ w ∈ U, T (Y (Φ₂ w) - Y y₀) = logarithmicGraph u₂ w) :
    (∀ w ∈ U, Φ₁ w = Φ₂ w ∧ u₁ w = u₂ w) ∨ (∀ w ∈ U, Φ₁ w ≠ Φ₂ w ∧ u₁ w ≠ u₂ w) := by
  have hcont_of : ∀ (Φ : ℂ → M) (u : ℂ → ℝ),
      (∀ w ∈ U, ContDiffAt ℝ ∞ u w) → (∀ w ∈ U, T (Y (Φ w) - Y y₀) = logarithmicGraph u w) →
      ContinuousOn Φ U := by
    intro Φ u hsm hgr w hw
    have hY_eq : ∀ z ∈ U, Y (Φ z) = Y y₀ + T.symm (logarithmicGraph u z) := fun z hz => by
      have h1 := congrArg T.symm (hgr z hz); rw [T.symm_apply_apply] at h1; rw [← h1]; abel
    have hY_at : ContinuousAt (Y ∘ Φ) w := by
      have hev : Y ∘ Φ =ᶠ[𝓝 w] fun z => Y y₀ + T.symm (logarithmicGraph u z) := by
        filter_upwards [openU.mem_nhds hw] with z hz; exact hY_eq z hz
      exact (continuousAt_const.add (T.symm.continuous.continuousAt.comp
        (logarithmicGraph_contDiffAt (hsm w hw)).continuousAt)).congr hev.symm
    exact (embedded.isInducing.continuousAt_iff.mpr hY_at).continuousWithinAt
  have hcont₁ : ContinuousOn Φ₁ U := hcont_of Φ₁ u₁ hsm₁ hgr₁
  have hcont₂ : ContinuousOn Φ₂ U := hcont_of Φ₂ u₂ hsm₂ hgr₂
  let S_eq : Set U := {w | Φ₁ w.1 = Φ₂ w.1}
  have hclosed : IsClosed S_eq :=
    isClosed_eq (continuousOn_iff_continuous_domRestrict.mp hcont₁)
      (continuousOn_iff_continuous_domRestrict.mp hcont₂)
  have hopen : IsOpen S_eq := by
    rw [isOpen_iff_forall_mem_open]
    rintro ⟨w, hw⟩ heq
    obtain ⟨r_b, hr_b_pos, hr_b_sub⟩ := Metric.isOpen_iff.mp openU w hw
    let δ : ℝ := min r_b (1 / 4)
    have hδ_pos : 0 < δ := lt_min hr_b_pos (by norm_num)
    have hB_sub : ball w δ ⊆ U := (ball_subset_ball (min_le_left _ _)).trans hr_b_sub
    have hinj_B : InjOn Φ₁ (ball w δ) := by
      intro z₁ hz₁ z₂ hz₂ hΦeq
      have h1 := hgr₁ z₁ (hB_sub hz₁)
      have h2 := hgr₁ z₂ (hB_sub hz₂)
      rw [hΦeq] at h1
      have hlog_eq := h1.symm.trans h2
      have hexp_eq : Complex.exp z₁ = Complex.exp z₂ := by
        apply Complex.ext
        · exact congrFun hlog_eq 0
        · exact congrFun hlog_eq 1
      have hdiff_exp : Complex.exp (z₁ - z₂) = 1 := by
        rw [Complex.exp_sub, hexp_eq, div_self (Complex.exp_ne_zero z₂)]
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hdiff_exp
      have hnorm : ‖z₁ - z₂‖ < 1 / 2 := by
        have h1d : ‖z₁ - w‖ < 1 / 4 := by
          rw [← dist_eq_norm]; exact (mem_ball.mp hz₁).trans_le (min_le_right _ _)
        have h2d : ‖z₂ - w‖ < 1 / 4 := by
          rw [← dist_eq_norm]; exact (mem_ball.mp hz₂).trans_le (min_le_right _ _)
        have htri := norm_sub_le_norm_sub_add_norm_sub z₁ w z₂
        rw [norm_sub_rev w z₂] at htri; linarith only [htri, h1d, h2d]
      have hk0 : k = 0 := by
        by_contra hkne
        have habs : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hkne
        have hkn : ‖(k : ℂ) * (2 * Real.pi * I)‖ = |(k : ℝ)| * (2 * Real.pi) := by
          rw [norm_mul, Complex.norm_intCast, norm_mul, norm_mul, Complex.norm_I, mul_one,
            Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
        rw [hk, hkn] at hnorm
        nlinarith only [habs, hnorm, Real.pi_gt_three]
      rw [hk0] at hk; simp at hk; exact sub_eq_zero.mp hk
    obtain ⟨Ψ_d, hΨcoe, hΨsrc, hΨtgt, -, -⟩ :=
      pstar_surface_log_graph_partialDiffeomorph g embedded smoothY isometric regular y₀ horth
        isOpen_ball hinj_B (fun z hz => hsm₁ z (hB_sub hz)) (fun z hz => hgr₁ z (hB_sub hz))
    have himg_open : IsOpen (Φ₁ '' ball w δ) := by
      rw [← hΨcoe, ← hΨsrc, Ψ_d.toPartialEquiv.image_source_eq_target]; exact Ψ_d.open_target
    have hΦ₂_at : ContinuousAt Φ₂ w := (hcont₂ w hw).continuousAt (openU.mem_nhds hw)
    have hmem_img : Φ₂ w ∈ Φ₁ '' ball w δ := ⟨w, mem_ball_self hδ_pos, heq⟩
    obtain ⟨δ', hδ'_pos, hδ'_map⟩ := Metric.eventually_nhds_iff.mp
      (hΦ₂_at.eventually (himg_open.mem_nhds hmem_img))
    let δ'' : ℝ := min δ δ'
    have hδ''_pos : 0 < δ'' := lt_min hδ_pos hδ'_pos
    refine ⟨(Subtype.val : U → ℂ) ⁻¹' ball w δ'', ?_, isOpen_ball.preimage continuous_subtype_val,
      mem_ball_self hδ''_pos⟩
    rintro ⟨z, hzU⟩ hz_ball
    have hz_d : dist z w < δ' := (mem_ball.mp hz_ball).trans_le (min_le_right _ _)
    have hz_B : z ∈ ball w δ := ball_subset_ball (min_le_left _ _) hz_ball
    obtain ⟨z', hz'B, hΦ_eq⟩ := hδ'_map hz_d
    have h1 := hgr₁ z' (hB_sub hz'B)
    have h2 := hgr₂ z hzU
    rw [hΦ_eq] at h1
    have hexp_eq : Complex.exp z' = Complex.exp z := by
      have hlog := h1.symm.trans h2
      apply Complex.ext
      · exact congrFun hlog 0
      · exact congrFun hlog 1
    have hdiff_exp : Complex.exp (z' - z) = 1 := by
      rw [Complex.exp_sub, hexp_eq, div_self (Complex.exp_ne_zero z)]
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hdiff_exp
    have hnorm : ‖z' - z‖ < 1 / 2 := by
      have h1d : ‖z' - w‖ < 1 / 4 := by
        rw [← dist_eq_norm]; exact (mem_ball.mp hz'B).trans_le (min_le_right _ _)
      have h2d : ‖z - w‖ < 1 / 4 := by
        rw [← dist_eq_norm]; exact (mem_ball.mp hz_B).trans_le (min_le_right _ _)
      have htri := norm_sub_le_norm_sub_add_norm_sub z' w z
      rw [norm_sub_rev w z] at htri; linarith only [htri, h1d, h2d]
    have hk0 : k = 0 := by
      by_contra hkne
      have habs : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hkne
      have hkn : ‖(k : ℂ) * (2 * Real.pi * I)‖ = |(k : ℝ)| * (2 * Real.pi) := by
        rw [norm_mul, Complex.norm_intCast, norm_mul, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      rw [hk, hkn] at hnorm
      nlinarith only [habs, hnorm, Real.pi_gt_three]
    have hzz' : z' = z := sub_eq_zero.mp (by rw [hk, hk0]; simp)
    rw [hzz'] at hΦ_eq; exact hΦ_eq
  have hu_iff : ∀ w ∈ U, Φ₁ w = Φ₂ w ↔ u₁ w = u₂ w := fun w hw => by
    constructor
    · intro h
      have h1 := hgr₁ w hw; rw [h, hgr₂ w hw] at h1
      exact (congrFun h1 2).symm
    · intro hu
      have h1 : T (Y (Φ₁ w) - Y y₀) = T (Y (Φ₂ w) - Y y₀) := by
        rw [hgr₁ w hw, hgr₂ w hw, logarithmicGraph, logarithmicGraph, hu]
      exact embedded.injective (sub_left_inj.mp (T.injective h1))
  by_cases hne : S_eq.Nonempty
  · have : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp connU
    have hall : S_eq = univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ hne
    refine Or.inl fun w hw => ?_
    have hΦ : Φ₁ w = Φ₂ w := by
      have : (⟨w, hw⟩ : U) ∈ S_eq := hall ▸ mem_univ _
      exact this
    exact ⟨hΦ, (hu_iff w hw).mp hΦ⟩
  · refine Or.inr fun w hw => ?_
    have hΦ : Φ₁ w ≠ Φ₂ w := fun h => hne ⟨⟨w, hw⟩, h⟩
    exact ⟨hΦ, fun hu => hΦ ((hu_iff w hw).mpr hu)⟩

end PStarSurfaceEP
end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.pstarFrameAxis_norm
#print axioms TwoAxisHelicoid.pstarHorizMap_proj_eq
#print axioms TwoAxisHelicoid.pstar_surface_log_graph_normal_close_of_slope
#print axioms TwoAxisHelicoid.pstar_surface_utg_log_graph
#print axioms TwoAxisHelicoid.pstar_surface_ep_tilt_and_lift
#print axioms TwoAxisHelicoid.pstar_surface_log_graph_unique_or_disjoint
