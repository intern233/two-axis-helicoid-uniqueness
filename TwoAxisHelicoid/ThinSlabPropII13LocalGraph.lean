import TwoAxisHelicoid.TiltFromThinness
import TwoAxisHelicoid.CM1GraphCurvature
import TwoAxisHelicoid.LogarithmicGraphCurvature
import TwoAxisHelicoid.MinimalSurfaceCurvatureScale
import TwoAxisHelicoid.ThinSlabUTSBasics
import TwoAxisHelicoid.OrthogonalMeanCurvature

/-!
# Track 2 Foundation 2: Local `C^∞` Graph Regularity, Interior Slope & Curvature Transfer

Turns a continuous interleaved second sheet `(Ψ₂, u₂)` inside an embedded minimal surface `Y : M → ℝ³`
with nonvanishing vertical normal component `(N_V (Ψ₂ w)).ofLp 2 ≠ 0` into a genuine
`AlmostFlatMultigraph ... (1 / 1000)`:

1. `thinSlab_surfaceCurvatureScale_orthogonal_affine`: `surfaceCurvatureScale` is invariant under
   ANY orthogonal affine motion `q ↦ o + L (Y q)` (including orientation-reversing reflections).
2. `thinSlab_local_log_graph_smooth_and_minimal`: Inverse Function Theorem on the horizontal
   projection proves `ContDiffAt ℝ ∞ u w₀`, `coordinateMeanCurvature (logarithmicGraph u) w₀ = 0`,
   and `surfaceCurvatureScale Y (Ψ w₀) = chartCurvatureScale (logarithmicGraph u) w₀`.
3. `thinSlab_logarithmic_branch_small_ball`: small-ball (`‖exp a‖ / 8` → `ball a (1 / 4)`)
   Cartesian minimal graph branch + curvature equality + forward/backward slope identities.
4. `thinSlab_interleaved_graph_almost_flat`: combines (2), (3), `TiltFromThinness.tilt_from_thinness_between_graphs`,
   and `CM1GraphCurvature.cm1_small_slope_curvature_bound` to produce `AlmostFlatMultigraph ... (1 / 1000)`
   whenever `ε ≤ thinSlabLocalGraphEpsMax` (`= 1 / 10 ^ 22`).
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Metric Topology Filter Function Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace Matrix

/-- Universal smallness threshold for interior slope & curvature transfer on an interleaved sheet. -/
def thinSlabLocalGraphEpsMax : ℝ := 1 / (10 : ℝ) ^ 24

theorem thinSlabLocalGraphEpsMax_pos : 0 < thinSlabLocalGraphEpsMax := by
  unfold thinSlabLocalGraphEpsMax; positivity

/-! ## 1. Invariance of `chartCurvatureScale` & `surfaceCurvatureScale` under all orthogonal affine maps -/

private theorem lagrange_cross_dot_self (u v : Fin 3 → ℝ) :
    (u ⨯₃ v) ⬝ᵥ (u ⨯₃ v) = (u ⬝ᵥ u) * (v ⬝ᵥ v) - (u ⬝ᵥ v) ^ 2 := by
  simp only [crossProduct, dotProduct, Fin.sum_univ_three, LinearMap.mk₂_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

private theorem orthogonal_toMatrix_det_sq (L : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ))
    (orth : ∀ u v, L u ⬝ᵥ L v = u ⬝ᵥ v) :
    (LinearMap.toMatrix' L.toLinearEquiv.toLinearMap).det ^ 2 = 1 := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := LinearMap.toMatrix' L.toLinearEquiv.toLinearMap
  have hmul : Aᵀ * A = 1 := by
    ext i j
    have hi : ∀ k : Fin 3, A k i = L (Pi.single i 1) k := fun k => by
      simp [A]
    have hj : ∀ k : Fin 3, A k j = L (Pi.single j 1) k := fun k => by
      simp [A]
    rw [Matrix.mul_apply]
    have hsum : ∑ k : Fin 3, Aᵀ i k * A k j = L (Pi.single i 1) ⬝ᵥ L (Pi.single j 1) := by
      simp only [Matrix.transpose_apply, hi, hj, dotProduct]
    rw [hsum, orth]
    simp only [dotProduct, Fin.sum_univ_three, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> simp
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hdet
  nlinarith only [hdet]

theorem thinSlab_chartCurvatureScale_orthogonal_affine {Y : ℂ → Fin 3 → ℝ} {z : ℂ}
    (L : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (orth : ∀ u v, L u ⬝ᵥ L v = u ⬝ᵥ v) (o : Fin 3 → ℝ) :
    chartCurvatureScale (fun w => o + L (Y w)) z = chartCurvatureScale Y z := by
  let W : ℂ → Fin 3 → ℝ := fun w => o + L (Y w)
  let dL : ℝ := (LinearMap.toMatrix' L.toLinearEquiv.toLinearMap).det
  have hdL_sq : dL ^ 2 = 1 := orthogonal_toMatrix_det_sq L orth
  have hfirst : fderiv ℝ W = fun w => L.toContinuousLinearMap.comp (fderiv ℝ Y w) := by
    funext w
    rw [show fderiv ℝ W w = fderiv ℝ (L ∘ Y) w from fderiv_const_add o, L.comp_fderiv]
  have hfirstAt : ∀ u : ℂ, fderiv ℝ W z u = L (fderiv ℝ Y z u) := fun u => by rw [hfirst]; rfl
  have hsecond : ∀ v w : ℂ, iteratedFDeriv ℝ 2 W z ![v, w] = L (iteratedFDeriv ℝ 2 Y z ![v, w]) := fun v w => by
    simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hfirst, fderiv_continuousLinearEquiv_comp]
    rfl
  have hcross_norm : (L (fderiv ℝ Y z 1) ⨯₃ L (fderiv ℝ Y z I)) ⬝ᵥ
      (L (fderiv ℝ Y z 1) ⨯₃ L (fderiv ℝ Y z I)) =
      (fderiv ℝ Y z 1 ⨯₃ fderiv ℝ Y z I) ⬝ᵥ (fderiv ℝ Y z 1 ⨯₃ fderiv ℝ Y z I) := by
    rw [lagrange_cross_dot_self, lagrange_cross_dot_self, orth, orth, orth]
  have hh : ∀ v w : ℂ, chartScalarSecondFundamentalForm W z v w =
      dL * chartScalarSecondFundamentalForm Y z v w := fun v w => by
    unfold chartScalarSecondFundamentalForm unitCrossNormal
    have htr : L (iteratedFDeriv ℝ 2 Y z ![v, w]) ⬝ᵥ
        (L (fderiv ℝ Y z 1) ⨯₃ L (fderiv ℝ Y z I)) =
        (iteratedFDeriv ℝ 2 Y z ![v, w] ⬝ᵥ (fderiv ℝ Y z 1 ⨯₃ fderiv ℝ Y z I)) * dL :=
      spatial_triple_product_map L.toLinearEquiv.toLinearMap
        (iteratedFDeriv ℝ 2 Y z ![v, w]) (fderiv ℝ Y z 1) (fderiv ℝ Y z I)
    rw [hsecond v w, hfirstAt 1, hfirstAt I, hcross_norm, dotProduct_smul, dotProduct_smul, htr]
    simp only [smul_eq_mul]
    ring
  have hG : chartGaussianCurvature W z = chartGaussianCurvature Y z := by
    unfold chartGaussianCurvature
    simp only [hfirstAt, orth, hh]
    have hnum : (dL * chartScalarSecondFundamentalForm Y z 1 1) *
        (dL * chartScalarSecondFundamentalForm Y z I I) -
        (dL * chartScalarSecondFundamentalForm Y z 1 I) ^ 2 =
        dL ^ 2 * (chartScalarSecondFundamentalForm Y z 1 1 *
          chartScalarSecondFundamentalForm Y z I I -
          chartScalarSecondFundamentalForm Y z 1 I ^ 2) := by ring
    rw [hnum, hdL_sq, one_mul]
  unfold chartCurvatureScale
  exact congrArg (fun x => Real.sqrt (-x)) hG

theorem thinSlab_surfaceCurvatureScale_orthogonal_affine {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ}
    (L : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (orth : ∀ u v, L u ⬝ᵥ L v = u ⬝ᵥ v) (o : Fin 3 → ℝ)
    (q : M) :
    surfaceCurvatureScale (fun p => o + L (Y p)) q = surfaceCurvatureScale Y q :=
  thinSlab_chartCurvatureScale_orthogonal_affine L orth o

/-! ## 2. Local `C^∞` graph lift via Inverse Function Theorem -/

/-- If a continuous logarithmic graph `(Ψ, u)` on an open set `U ⊆ ℂ` lies inside a smooth minimal
surface `Y : M → ℝ³` and its unit normal at `Ψ w₀` has nonzero third component, then `u` is `C^∞`
at `w₀`, `logarithmicGraph u` has zero mean curvature at `w₀`, and its chart curvature scale equals
`surfaceCurvatureScale Y (Ψ w₀)`. -/
theorem thinSlab_local_log_graph_smooth_and_minimal {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ}
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {N_V : M → SurfaceEuclideanSpace}
    {U : Set ℂ} (openU : IsOpen U) {Ψ : ℂ → M} {u : ℂ → ℝ}
    (hΨ_cont : ContinuousOn Ψ U)
    (hgraph : ∀ w ∈ U, Y (Ψ w) = logarithmicGraph u w)
    (hN_perp : ∀ w ∈ U, ∀ v : ℂ,
      ⟪fderiv ℝ ((coordinateToEuclidean ∘ Y) ∘ (chartAt ℂ (Ψ w)).symm)
        ((chartAt ℂ (Ψ w)) (Ψ w)) v, N_V (Ψ w)⟫ = 0)
    (hN_ne : ∀ w ∈ U, (N_V (Ψ w)).ofLp 2 ≠ 0) :
    ∀ w₀ ∈ U,
      ContDiffAt ℝ ∞ u w₀ ∧
      coordinateMeanCurvature (logarithmicGraph u) w₀ = 0 ∧
      surfaceCurvatureScale Y (Ψ w₀) = chartCurvatureScale (logarithmicGraph u) w₀ := by
  -- First obtain `ContDiffAt ℝ ∞ u w` and `coordinateMeanCurvature = 0` plus the local chart transition `k` at every `w ∈ U`:
  have hpoint_raw : ∀ w₀ ∈ U,
      ContDiffAt ℝ ∞ u w₀ ∧
      coordinateMeanCurvature (logarithmicGraph u) w₀ = 0 ∧
      ∃ k : ℂ → ℂ, k w₀ = (chartAt ℂ (Ψ w₀)) (Ψ w₀) ∧ ContDiffAt ℝ 2 k w₀ ∧
        logarithmicGraph u =ᶠ[𝓝 w₀] (Y ∘ (chartAt ℂ (Ψ w₀)).symm) ∘ k := by
    intro w₀ hw₀
    let q : M := Ψ w₀
    let c : OpenPartialHomeomorph M ℂ := chartAt ℂ q
    let z₀ : ℂ := c q
    let Z : ℂ → Fin 3 → ℝ := Y ∘ c.symm
    let π : ℂ → ℂ := spatialGraphProjection 0 1 ∘ Z
    have hqc : q ∈ c.source := mem_chart_source ℂ q
    have hz₀ : z₀ ∈ c.target := c.map_source hqc
    have hZ_reg : ContDiffAt ℝ ∞ Z z₀ ∧ Function.Injective (fderiv ℝ Z z₀) := regular q z₀ hz₀
    have hπ_smooth : ContDiffAt ℝ ∞ π z₀ :=
      (spatialGraphProjection 0 1).contDiff.contDiffAt.comp z₀ hZ_reg.1
    have hπ_fderiv : fderiv ℝ π z₀ = (spatialGraphProjection 0 1).comp (fderiv ℝ Z z₀) :=
      ((spatialGraphProjection 0 1).hasFDerivAt.comp z₀
        (hZ_reg.1.differentiableAt (by simp)).hasFDerivAt).fderiv
    have hπ_inj : Function.Injective (fderiv ℝ π z₀) := by
      intro a b hab
      have hsub : fderiv ℝ π z₀ (a - b) = 0 := by rw [map_sub, hab, sub_self]
      rw [hπ_fderiv, ContinuousLinearMap.comp_apply] at hsub
      set D : Fin 3 → ℝ := fderiv ℝ Z z₀ (a - b)
      have hD0 : D 0 = 0 := by
        have := congrArg Complex.re hsub
        simpa [spatialGraphProjection, Complex.equivRealProdCLM_symm_apply] using this
      have hD1 : D 1 = 0 := by
        have := congrArg Complex.im hsub
        simpa [spatialGraphProjection, Complex.equivRealProdCLM_symm_apply] using this
      have hperp := hN_perp w₀ hw₀ (a - b)
      have hfcomp : fderiv ℝ ((coordinateToEuclidean ∘ Y) ∘ c.symm) z₀ (a - b) =
          coordinateToEuclidean D := by
        have hd := (coordinateToEuclidean.hasFDerivAt.comp z₀
          (hZ_reg.1.differentiableAt (by simp)).hasFDerivAt).fderiv
        change fderiv ℝ (coordinateToEuclidean ∘ Z) z₀ (a - b) = _
        rw [hd]; rfl
      rw [hfcomp, coordinateToEuclidean_apply] at hperp
      have hinner : D 0 * (N_V q).ofLp 0 + D 1 * (N_V q).ofLp 1 + D 2 * (N_V q).ofLp 2 = 0 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct] at hperp
        simp only [star_trivial, dotProduct, Fin.sum_univ_three] at hperp
        linarith only [hperp]
      rw [hD0, hD1, zero_mul, zero_mul, zero_add, zero_add] at hinner
      have hD2 : D 2 = 0 := (mul_eq_zero.mp hinner).resolve_right (hN_ne w₀ hw₀)
      have hD_zero : fderiv ℝ Z z₀ (a - b) = fderiv ℝ Z z₀ 0 := by
        rw [map_zero]; ext j; fin_cases j <;> assumption
      exact sub_eq_zero.mp (hZ_reg.2 hD_zero)
    have hπ_bij : Function.Bijective (fderiv ℝ π z₀) :=
      ⟨hπ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl
        (f := (fderiv ℝ π z₀).toLinearMap)).mp hπ_inj⟩
    let A : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofBijective (fderiv ℝ π z₀).toLinearMap hπ_bij).toContinuousLinearEquiv
    have hdπ : HasFDerivAt π A.toContinuousLinearMap z₀ :=
      (hπ_smooth.differentiableAt (by simp)).hasFDerivAt
    let e : OpenPartialHomeomorph ℂ ℂ := hπ_smooth.toOpenPartialHomeomorph π hdπ (by simp)
    have hz₀_e : z₀ ∈ e.source := hπ_smooth.mem_toOpenPartialHomeomorph_source hdπ (by simp)
    have he_symm_smooth : ContDiffAt ℝ ∞ e.symm (π z₀) := hπ_smooth.to_localInverse hdπ (by simp)
    have hπz₀ : π z₀ = Complex.exp w₀ := by
      have hZq : Z z₀ = Y q := congrArg Y (c.left_inv hqc)
      change spatialGraphProjection 0 1 (Z z₀) = Complex.exp w₀
      rw [hZq, hgraph w₀ hw₀]
      apply Complex.ext <;> simp [spatialGraphProjection, logarithmicGraph, Complex.equivRealProdCLM_symm_apply]
    have hΨ_at : ContinuousAt Ψ w₀ := hΨ_cont.continuousAt (openU.mem_nhds hw₀)
    have hcΨ_at : ContinuousAt (fun w => c (Ψ w)) w₀ := (c.continuousAt hqc).comp hΨ_at
    have hev_in : ∀ᶠ w in 𝓝 w₀, w ∈ U ∧ Ψ w ∈ c.source ∧ c (Ψ w) ∈ e.source := by
      filter_upwards [openU.mem_nhds hw₀, hΨ_at.preimage_mem_nhds (c.open_source.mem_nhds hqc),
        hcΨ_at.preimage_mem_nhds (e.open_source.mem_nhds hz₀_e)] with w hwU hwc hwe
      exact ⟨hwU, hwc, hwe⟩
    let k : ℂ → ℂ := fun w => e.symm (Complex.exp w)
    have hk_eq : ∀ᶠ w in 𝓝 w₀, c (Ψ w) = k w := by
      filter_upwards [hev_in] with w ⟨hwU, hwc, hwe⟩
      have hπ_val : π (c (Ψ w)) = Complex.exp w := by
        have hZc : Z (c (Ψ w)) = Y (Ψ w) := congrArg Y (c.left_inv hwc)
        change spatialGraphProjection 0 1 (Z (c (Ψ w))) = Complex.exp w
        rw [hZc, hgraph w hwU]
        apply Complex.ext <;> simp [spatialGraphProjection, logarithmicGraph, Complex.equivRealProdCLM_symm_apply]
      have hleft : e.symm (e (c (Ψ w))) = c (Ψ w) := e.left_inv hwe
      change e.symm (π (c (Ψ w))) = c (Ψ w) at hleft
      rw [hπ_val] at hleft
      exact hleft.symm
    have hgerm : logarithmicGraph u =ᶠ[𝓝 w₀] Z ∘ k := by
      filter_upwards [hev_in, hk_eq] with w ⟨hwU, hwc, _⟩ hkw
      calc logarithmicGraph u w = Y (Ψ w) := (hgraph w hwU).symm
        _ = Z (c (Ψ w)) := (congrArg Y (c.left_inv hwc)).symm
        _ = Z (k w) := congrArg Z hkw
    have hk_val : k w₀ = z₀ := by
      dsimp [k]; rw [← hπz₀]; exact e.left_inv hz₀_e
    have hexp_smooth : ContDiffAt ℝ ∞ Complex.exp w₀ :=
      (show ContDiff ℂ ∞ Complex.exp from Complex.contDiff_exp).contDiffAt.restrict_scalars ℝ
    have hk_smooth : ContDiffAt ℝ ∞ k w₀ := by
      have hs : ContDiffAt ℝ ∞ e.symm (Complex.exp w₀) := hπz₀ ▸ he_symm_smooth
      exact hs.comp w₀ hexp_smooth
    have hu_germ : u =ᶠ[𝓝 w₀] fun w => Z (k w) 2 := by
      filter_upwards [hgerm] with w hw
      exact congrFun hw 2
    have hu_smooth : ContDiffAt ℝ ∞ u w₀ := by
      have hZk : ContDiffAt ℝ ∞ (Z ∘ k) w₀ := (hk_val.symm ▸ hZ_reg.1).comp w₀ hk_smooth
      exact (contDiffAt_pi.mp hZk 2).congr_of_eventuallyEq hu_germ
    have hmin_log : coordinateMeanCurvature (logarithmicGraph u) w₀ = 0 := by
      rw [coordinateMeanCurvature_congr hgerm]
      have hminZ : coordinateMeanCurvature Z (k w₀) = 0 := by rw [hk_val]; exact minimal q
      exact minimal_surface_reparametrization ((hk_val.symm ▸ hZ_reg.1).of_le (by norm_num))
        (hk_smooth.of_le (by norm_num)) hminZ
    exact ⟨hu_smooth, hmin_log, k, hk_val, hk_smooth.of_le (by norm_num), hgerm⟩
  -- Now transfer curvature scale on `openU` using `local_minimal_curvature_scale_of_change`:
  have hlog_reg : ∀ w ∈ U, ContDiffAt ℝ ∞ (logarithmicGraph u) w ∧
      Function.Injective (fderiv ℝ (logarithmicGraph u) w) := fun w hw =>
    ⟨logarithmicGraph_contDiffAt (hpoint_raw w hw).1,
      logarithmicGraph_immersion ((hpoint_raw w hw).1.differentiableAt (by simp))⟩
  intro w₀ hw₀
  obtain ⟨hu_smooth, hmin_log, k, hk_val, hk_c2, hgerm⟩ := hpoint_raw w₀ hw₀
  let q := Ψ w₀
  let c := chartAt ℂ q
  have hz₀ : c q ∈ c.target := c.map_source (mem_chart_source ℂ q)
  have hcurv_eq : chartCurvatureScale (logarithmicGraph u) w₀ = chartCurvatureScale (Y ∘ c.symm) (c q) := by
    have htr := local_minimal_curvature_scale_of_change openU c.open_target hlog_reg (regular q)
      hw₀ (hk_val.symm ▸ hz₀) hmin_log (hk_val.symm ▸ minimal q) hgerm hk_c2
    rwa [hk_val] at htr
  exact ⟨hu_smooth, hmin_log, hcurv_eq.symm⟩

/-! ## 3. Small-ball Cartesian minimal graph branch (`R = ‖exp a‖ / 16`) & slope transfer -/

/-- On `ball 0 (‖exp a‖ / 16)`, `logarithmicGraphBranch a` maps into `ball a (1 / 8)` with exact
derivative `(exp (logarithmicGraphBranch a w))⁻¹`. -/
theorem thinSlab_logarithmicGraphBranch_small_control {a w : ℂ}
    (hw : w ∈ ball (0 : ℂ) (‖Complex.exp a‖ / 16)) :
    logarithmicGraphBranch a w ∈ ball a (1 / 8) ∧
      AnalyticAt ℂ (logarithmicGraphBranch a) w ∧
      Complex.exp (logarithmicGraphBranch a w) = Complex.exp a + w ∧
      HasDerivAt (logarithmicGraphBranch a) (Complex.exp (logarithmicGraphBranch a w))⁻¹ w := by
  have hpos : 0 < ‖Complex.exp a‖ := norm_pos_iff.mpr (Complex.exp_ne_zero a)
  have hsmall : ‖w / Complex.exp a‖ < 1 / 16 := by
    rw [norm_div, div_lt_iff₀ hpos]
    have h := mem_ball_zero_iff.mp hw
    linarith only [h]
  have hhalf : ‖w / Complex.exp a‖ ≤ 1 / 2 := by linarith only [hsmall]
  have hslit : 1 + w / Complex.exp a ∈ slitPlane := mem_slitPlane_of_norm_lt_one (by linarith only [hsmall])
  have hexp : Complex.exp (logarithmicGraphBranch a w) = Complex.exp a + w := by
    rw [logarithmicGraphBranch, Complex.exp_add, Complex.exp_log (slitPlane_ne_zero hslit)]
    field_simp [Complex.exp_ne_zero a]
  have hmem : logarithmicGraphBranch a w ∈ ball a (1 / 8) := by
    rw [mem_ball, dist_eq_norm]
    change ‖(a + Complex.log (1 + w / Complex.exp a)) - a‖ < 1 / 8
    rw [add_sub_cancel_left]
    have hlog := norm_log_one_add_half_le_self hhalf
    linarith only [hlog, hsmall]
  have hana : AnalyticAt ℂ (logarithmicGraphBranch a) w :=
    analyticAt_const.add ((analyticAt_const.add analyticAt_id.div_const).clog hslit)
  have hderiv : HasDerivAt (logarithmicGraphBranch a) (Complex.exp (logarithmicGraphBranch a w))⁻¹ w := by
    have h1 : HasDerivAt (fun t : ℂ => 1 + t / Complex.exp a) (1 / Complex.exp a) w :=
      ((hasDerivAt_id w).div_const (Complex.exp a)).const_add 1
    have h2 : HasDerivAt (fun t : ℂ => a + Complex.log (1 + t / Complex.exp a))
        ((1 / Complex.exp a) / (1 + w / Complex.exp a)) w :=
      (h1.clog hslit).const_add a
    have hval : (1 / Complex.exp a) / (1 + w / Complex.exp a) =
        (Complex.exp (logarithmicGraphBranch a w))⁻¹ := by
      rw [hexp]
      have hne1 : Complex.exp a ≠ 0 := Complex.exp_ne_zero a
      have hne2 : Complex.exp a + w ≠ 0 := by rw [← hexp]; exact Complex.exp_ne_zero _
      have hne3 : 1 + w / Complex.exp a ≠ 0 := slitPlane_ne_zero hslit
      field_simp [hne1, hne2, hne3]
    rwa [hval] at h2
  exact ⟨hmem, hana, hexp, hderiv⟩

/-- Small-ball Cartesian branch regularity, minimality, and curvature equality requiring control
only on `ball a (1 / 8)`. -/
theorem thinSlab_logarithmic_branch_small_ball {u : ℂ → ℝ} {a : ℂ}
    (smooth : ∀ z ∈ ball a (1 / 8), ContDiffAt ℝ ∞ u z)
    (minimal : ∀ z ∈ ball a (1 / 8), coordinateMeanCurvature (logarithmicGraph u) z = 0) :
    let s := logarithmicGraphBranch a
    let v := u ∘ s
    (∀ w ∈ ball (0 : ℂ) (‖Complex.exp a‖ / 16),
      ContDiffAt ℝ ∞ v w ∧ MinimalGraphEquation v w ∧
      logarithmicGraph u (s w) = ![(Complex.exp a).re, (Complex.exp a).im, 0] + euclideanGraph v w) ∧
    chartCurvatureScale (euclideanGraph v) 0 = chartCurvatureScale (logarithmicGraph u) a := by
  intro s v
  let c : Fin 3 → ℝ := ![(Complex.exp a).re, (Complex.exp a).im, 0]
  have hbranch : ∀ w ∈ ball (0 : ℂ) (‖Complex.exp a‖ / 16),
      ContDiffAt ℝ ∞ v w ∧ MinimalGraphEquation v w ∧
      logarithmicGraph u (s w) = c + euclideanGraph v w := by
    intro w hw
    obtain ⟨hmem, hana, hexp, _⟩ := thinSlab_logarithmicGraphBranch_small_control hw
    have hss : ContDiffAt ℝ ∞ s w := hana.contDiffAt.restrict_scalars ℝ
    have hsv : ContDiffAt ℝ ∞ v w := (smooth _ hmem).comp w hss
    have heq : ∀ t ∈ ball (0 : ℂ) (‖Complex.exp a‖ / 16), logarithmicGraph u (s t) = c + euclideanGraph v t := by
      intro t ht
      have he := (thinSlab_logarithmicGraphBranch_small_control ht).2.2.1
      ext j
      fin_cases j <;> simp [logarithmicGraph, euclideanGraph, c, v, Function.comp_apply, s, he, add_re, add_im]
    have hgerm : euclideanGraph v =ᶠ[𝓝 w] fun t => logarithmicGraph u (s t) - c := by
      filter_upwards [isOpen_ball.mem_nhds hw] with t ht
      rw [heq t ht]; abel
    have hcomp : coordinateMeanCurvature (logarithmicGraph u ∘ s) w = 0 :=
      minimal_surface_reparametrization ((logarithmicGraph_contDiffAt (smooth _ hmem)).of_le (by norm_num))
        (hss.of_le (by norm_num)) (minimal _ hmem)
    have htr : coordinateMeanCurvature (fun t => logarithmicGraph u (s t) - c) w = 0 := by
      simpa only [one_smul, Function.comp_apply] using
        coordinate_minimal_dilation_translation (a := 1) one_ne_zero c hcomp
    refine ⟨hsv, (euclideanGraph_zero_mean_curvature_iff (hsv.of_le (by norm_num))).mp ?_, heq w hw⟩
    rw [coordinateMeanCurvature_congr hgerm]
    exact htr
  refine ⟨hbranch, ?_⟩
  let r : ℝ := ‖Complex.exp a‖ / 16
  have hrp : 0 < r := div_pos (norm_pos_iff.mpr (Complex.exp_ne_zero a)) (by norm_num)
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self hrp
  have hs0 : s 0 = a := logarithmicGraphBranch_center a
  let Y_tr : ℂ → Fin 3 → ℝ := fun z => logarithmicGraph u z - c
  have hrx : ∀ w ∈ ball (0 : ℂ) r, ContDiffAt ℝ ∞ (euclideanGraph v) w ∧
      Function.Injective (fderiv ℝ (euclideanGraph v) w) := fun w hw =>
    ⟨euclideanGraph_contDiffAt (hbranch w hw).1,
      euclideanGraph_immersion ((hbranch w hw).1.differentiableAt (by simp))⟩
  have hreg : ∀ z ∈ ball a (1 / 8), ContDiffAt ℝ ∞ (logarithmicGraph u) z ∧
      Function.Injective (fderiv ℝ (logarithmicGraph u) z) := fun z hz =>
    ⟨logarithmicGraph_contDiffAt (smooth z hz),
      logarithmicGraph_immersion ((smooth z hz).differentiableAt (by simp))⟩
  have hry : ∀ z ∈ ball a (1 / 8), ContDiffAt ℝ ∞ Y_tr z ∧ Function.Injective (fderiv ℝ Y_tr z) := by
    intro z hz
    refine ⟨(hreg z hz).1.sub contDiffAt_const, ?_⟩
    have hd := (((hreg z hz).1.differentiableAt (by simp)).hasFDerivAt.sub_const c).fderiv
    change Function.Injective (fderiv ℝ (fun w => logarithmicGraph u w - c) z)
    rw [hd]; exact (hreg z hz).2
  have hsy : ∀ z ∈ ball a (1 / 8), coordinateMeanCurvature Y_tr z = 0 := fun z hz => by
    simpa only [one_smul] using coordinate_minimal_dilation_translation (a := 1) one_ne_zero c (minimal z hz)
  have hgerm : euclideanGraph v =ᶠ[𝓝 0] Y_tr ∘ s := by
    filter_upwards [ball_mem_nhds (0 : ℂ) hrp] with w hw
    have eq := (hbranch w hw).2.2
    change euclideanGraph v w = logarithmicGraph u (s w) - c
    change logarithmicGraph u (s w) = c + euclideanGraph v w at eq
    rw [eq]; abel
  have htgt : s 0 ∈ ball a (1 / 8) := by rw [hs0]; exact mem_ball_self (by norm_num)
  have hss : ContDiffAt ℝ 2 s 0 :=
    (thinSlab_logarithmicGraphBranch_small_control h0).2.1.contDiffAt.restrict_scalars ℝ
  have hsame := local_minimal_curvature_scale_of_change isOpen_ball isOpen_ball hrx hry h0 htgt
    ((euclideanGraph_zero_mean_curvature_iff ((hbranch 0 h0).1.of_le (by norm_num))).mpr (hbranch 0 h0).2.1)
    (hsy _ htgt) hgerm hss
  rw [hs0] at hsame
  have htr_curv : chartCurvatureScale Y_tr a = chartCurvatureScale (logarithmicGraph u) a := by
    have heq : Y_tr = fun w => (-c) + (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) (logarithmicGraph u w) := by
      funext w; simp [Y_tr, sub_eq_add_neg, add_comm]
    rw [heq]
    exact thinSlab_chartCurvatureScale_orthogonal_affine (ContinuousLinearEquiv.refl ℝ _) (fun _ _ => rfl) (-c)
  exact hsame.trans htr_curv

/-- Forward slope transfer: if `f : ℂ → ℝ` satisfies the log-polar gradient bound `≤ ε` at
`z = logarithmicGraphBranch a w`, then `f ∘ logarithmicGraphBranch a` has Cartesian derivative norm `≤ ε` at `w`. -/
theorem thinSlab_branch_fderiv_norm_le {f : ℂ → ℝ} {a w : ℂ} {ε : ℝ} (hε : 0 ≤ ε)
    (hw : w ∈ ball (0 : ℂ) (‖Complex.exp a‖ / 16))
    (hdiff : DifferentiableAt ℝ f (logarithmicGraphBranch a w))
    (hgrad : fderiv ℝ f (logarithmicGraphBranch a w) 1 ^ 2 +
      fderiv ℝ f (logarithmicGraphBranch a w) I ^ 2 ≤
      ε ^ 2 * Real.exp (2 * (logarithmicGraphBranch a w).re)) :
    DifferentiableAt ℝ (f ∘ logarithmicGraphBranch a) w ∧
      ‖fderiv ℝ (f ∘ logarithmicGraphBranch a) w‖ ≤ ε := by
  let s := logarithmicGraphBranch a
  obtain ⟨_, _, _, hs_deriv⟩ := thinSlab_logarithmicGraphBranch_small_control hw
  have hs_fderiv : HasFDerivAt s
      ((ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp (s w))⁻¹).restrictScalars ℝ) w :=
    hs_deriv.hasFDerivAt.restrictScalars ℝ
  have hcomp : HasFDerivAt (f ∘ s)
      ((fderiv ℝ f (s w)).comp
        ((ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp (s w))⁻¹).restrictScalars ℝ)) w :=
    hdiff.hasFDerivAt.comp w hs_fderiv
  refine ⟨hcomp.differentiableAt, ?_⟩
  rw [hcomp.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ hε fun v => ?_
  set z : ℂ := (Complex.exp (s w))⁻¹ * v
  have hval : ((fderiv ℝ f (s w)).comp
      ((ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp (s w))⁻¹).restrictScalars ℝ)) v =
      fderiv ℝ f (s w) z := by
    simp [z, mul_comm]
  rw [hval, Real.norm_eq_abs, real_linear_complex_expansion (fderiv ℝ f (s w)) z]
  simp only [smul_eq_mul]
  have hcs : (z.re * fderiv ℝ f (s w) 1 + z.im * fderiv ℝ f (s w) I) ^ 2 ≤
      (z.re ^ 2 + z.im ^ 2) * (fderiv ℝ f (s w) 1 ^ 2 + fderiv ℝ f (s w) I ^ 2) := by
    nlinarith only [sq_nonneg (z.re * fderiv ℝ f (s w) I - z.im * fderiv ℝ f (s w) 1)]
  have hz_norm : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hzn : ‖z‖ = (Real.exp (s w).re)⁻¹ * ‖v‖ := by
    dsimp [z]; rw [norm_mul, norm_inv, Complex.norm_exp]
  have hexp_sq : (Real.exp (s w).re)⁻¹ ^ 2 * Real.exp (2 * (s w).re) = 1 := by
    rw [inv_pow, ← Real.exp_nat_mul]
    have h2 : ((2 : ℕ) : ℝ) * (s w).re = 2 * (s w).re := by norm_num
    rw [h2, inv_mul_cancel₀ (Real.exp_pos _).ne']
  apply le_of_sq_le_sq _ (mul_nonneg hε (norm_nonneg v))
  rw [sq_abs]
  calc (z.re * fderiv ℝ f (s w) 1 + z.im * fderiv ℝ f (s w) I) ^ 2
      ≤ ‖z‖ ^ 2 * (fderiv ℝ f (s w) 1 ^ 2 + fderiv ℝ f (s w) I ^ 2) := by rwa [hz_norm] at hcs
    _ ≤ ‖z‖ ^ 2 * (ε ^ 2 * Real.exp (2 * (s w).re)) := mul_le_mul_of_nonneg_left hgrad (sq_nonneg _)
    _ = (ε * ‖v‖) ^ 2 * ((Real.exp (s w).re)⁻¹ ^ 2 * Real.exp (2 * (s w).re)) := by
        rw [hzn, mul_pow]; ring
    _ = (ε * ‖v‖) ^ 2 := by rw [hexp_sq, mul_one]

/-- Backward slope identity at `w = 0`: recovers the exact log-polar gradient squared from the
Cartesian branch gradient `‖utsMgGrad (u ∘ logarithmicGraphBranch a) 0‖`. -/
theorem thinSlab_branch_log_grad_sq_eq {u : ℂ → ℝ} {a : ℂ}
    (hdiff : DifferentiableAt ℝ u a) :
    fderiv ℝ u a 1 ^ 2 + fderiv ℝ u a I ^ 2 =
      ‖utsMgGrad (u ∘ logarithmicGraphBranch a) 0‖ ^ 2 * Real.exp (2 * a.re) := by
  let s := logarithmicGraphBranch a
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (‖Complex.exp a‖ / 16) :=
    mem_ball_self (div_pos (norm_pos_iff.mpr (Complex.exp_ne_zero a)) (by norm_num))
  obtain ⟨_, _, _, hs_deriv⟩ := thinSlab_logarithmicGraphBranch_small_control h0
  have hs0 : s 0 = a := logarithmicGraphBranch_center a
  have hs_deriv0 : HasDerivAt s (Complex.exp a)⁻¹ 0 := by
    change HasDerivAt s (Complex.exp (s 0))⁻¹ 0 at hs_deriv
    rwa [hs0] at hs_deriv
  have hs_fderiv : HasFDerivAt s
      ((ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp a)⁻¹).restrictScalars ℝ) 0 :=
    hs_deriv0.hasFDerivAt.restrictScalars ℝ
  have hcomp : HasFDerivAt (u ∘ s)
      ((fderiv ℝ u a).comp
        ((ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp a)⁻¹).restrictScalars ℝ)) 0 := by
    have hd : DifferentiableAt ℝ u (s 0) := by rwa [hs0]
    simpa only [hs0] using hd.hasFDerivAt.comp 0 hs_fderiv
  have hfd : ∀ v : ℂ, fderiv ℝ (u ∘ s) 0 v = fderiv ℝ u a ((Complex.exp a)⁻¹ * v) := fun v => by
    rw [hcomp.fderiv]; simp [mul_comm]
  set e : ℂ := Complex.exp a
  have he_ne : e ≠ 0 := Complex.exp_ne_zero a
  have h1 : fderiv ℝ u a 1 = e.re * fderiv ℝ (u ∘ s) 0 1 + e.im * fderiv ℝ (u ∘ s) 0 I := by
    have hmul : fderiv ℝ (u ∘ s) 0 e = fderiv ℝ u a 1 := by
      rw [hfd e, inv_mul_cancel₀ he_ne]
    rw [← hmul, real_linear_complex_expansion (fderiv ℝ (u ∘ s) 0) e]
    simp only [smul_eq_mul]
  have hI : fderiv ℝ u a I = -e.im * fderiv ℝ (u ∘ s) 0 1 + e.re * fderiv ℝ (u ∘ s) 0 I := by
    have hmul : fderiv ℝ (u ∘ s) 0 (e * I) = fderiv ℝ u a I := by
      rw [hfd (e * I), ← mul_assoc, inv_mul_cancel₀ he_ne, one_mul]
    rw [← hmul, real_linear_complex_expansion (fderiv ℝ (u ∘ s) 0) (e * I)]
    simp only [smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, zero_sub, add_zero]
  have he_sq : e.re ^ 2 + e.im ^ 2 = Real.exp (2 * a.re) := by
    have h1 : e.re ^ 2 + e.im ^ 2 = ‖e‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [h1, Complex.norm_exp, ← Real.exp_nat_mul]
    congr 1
  rw [uts_mg_grad_norm_sq, h1, hI, ← he_sq]
  ring

/-! ## 4. Main theorem: interleaved sheet → `AlmostFlatMultigraph ... (1 / 1000)` -/

/-- **Interleaved-sheet regularity, slope, and curvature transfer**:
if `(Ψ₂, u₂)` is a continuous logarithmic graph in a smooth minimal surface `Y : M → ℝ³` over an
open set `U_ext ⊆ ℂ` containing the `1/4`-neighborhood of `almostFlatLogRegion ρ₁ ρ₂ α₂ M₂`, with
nonvanishing vertical unit normal component and strictly trapped between consecutive sheets of an
`AlmostFlatMultigraph` `mg₁` of flatness `ε ≤ thinSlabLocalGraphEpsMax`, then `(Ψ₂, u₂)` is itself
an `AlmostFlatMultigraph` with tolerance `1 / 1000` on `almostFlatLogRegion ρ₁ ρ₂ α₂ M₂`. -/
theorem thinSlab_interleaved_graph_almost_flat {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ}
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {N_V : M → SurfaceEuclideanSpace}
    {Ψ₁ : ℂ → M} {u₁ : ℂ → ℝ} {r₁ r₂ α₁ : ℝ} {N₁ : ℕ} {ε : ℝ}
    (hε_pos : 0 < ε) (hε_max : ε ≤ thinSlabLocalGraphEpsMax)
    (mg₁ : AlmostFlatMultigraph Y (surfaceCurvatureScale Y)
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ₁ u₁ r₁ r₂ α₁ N₁ ε)
    {U_ext : Set ℂ} (hU_open : IsOpen U_ext)
    {Ψ₂ : ℂ → M} {u₂ : ℂ → ℝ} {ρ₁ ρ₂ α₂ : ℝ} {M₂ : ℕ}
    (hN_perp : ∀ w ∈ U_ext, ∀ v : ℂ,
      ⟪fderiv ℝ ((coordinateToEuclidean ∘ Y) ∘ (chartAt ℂ (Ψ₂ w)).symm)
        ((chartAt ℂ (Ψ₂ w)) (Ψ₂ w)) v, N_V (Ψ₂ w)⟫ = 0)
    (hΨ₂_cont : ContinuousOn Ψ₂ U_ext)
    (hΨ₂_graph : ∀ w ∈ U_ext, Y (Ψ₂ w) = logarithmicGraph u₂ w)
    (hΨ₂_norm : ∀ w ∈ U_ext, (N_V (Ψ₂ w)).ofLp 2 ≠ 0)
    (hU_sub_dom : ∀ w ∈ U_ext, w ∈ almostFlatLogRegion r₁ r₂ α₁ N₁ ∧
      w + logarithmicGraphStep ∈ almostFlatLogRegion r₁ r₂ α₁ N₁)
    (hU_interleave : ∀ w ∈ U_ext, u₁ (w + logarithmicGraphStep) < u₂ w ∧ u₂ w < u₁ w)
    (hmargin : ∀ a ∈ almostFlatLogRegion ρ₁ ρ₂ α₂ M₂, ball a (1 / 8) ⊆ U_ext) :
    AlmostFlatMultigraph Y (surfaceCurvatureScale Y)
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ₂ u₂ ρ₁ ρ₂ α₂ M₂ (1 / 1000) := by
  have hreg_sub : almostFlatLogRegion ρ₁ ρ₂ α₂ M₂ ⊆ U_ext := fun a ha =>
    hmargin a ha (mem_ball_self (by norm_num))
  -- Numerical estimates for `ε ≤ 1 / 10 ^ 24`:
  set δ' : ℝ := 66 * Real.pi * ε
  have hδ'_nn : 0 ≤ δ' := by dsimp [δ']; positivity
  have hδ'_ub : δ' ≤ (20 / (10 : ℝ) ^ 12) ^ 2 := by
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have he : ε ≤ 1 / (10 : ℝ) ^ 24 := hε_max
    dsimp [δ']
    nlinarith only [hpi, hε_pos, he]
  have hsqrt_ub : Real.sqrt δ' ≤ 20 / (10 : ℝ) ^ 12 :=
    (Real.sqrt_le_sqrt hδ'_ub).trans_eq (Real.sqrt_sq (by positivity))
  set η : ℝ := 211 * Real.sqrt δ' + 72 * ε
  have hsmall : 79 * Real.sqrt δ' + 27 * ε ≤ 1 / 2 := by
    have he : ε ≤ 1 / (10 : ℝ) ^ 24 := hε_max
    linarith only [hsqrt_ub, he]
  have hη_ub : η ≤ 5 / (10 : ℝ) ^ 9 := by
    have he : ε ≤ 1 / (10 : ℝ) ^ 24 := hε_max
    dsimp [η]; linarith only [hsqrt_ub, he]
  have hη_le_third : η ≤ 1 / 3 := hη_ub.trans (by norm_num)
  have hη_le_milli : η ≤ 1 / 1000 := hη_ub.trans (by norm_num)
  have hcurv_const : Real.sqrt 2 * 16384 * η ≤ 1 / 1000 := by
    have hsq2 : Real.sqrt 2 ≤ 2 := by
      have h : (2 : ℝ) ≤ 2 ^ 2 := by norm_num
      exact (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq (by norm_num))
    have hη_nn : 0 ≤ η := by dsimp [η]; positivity
    nlinarith only [hsq2, hη_ub, hη_nn]
  have hloc_all : ∀ w ∈ U_ext,
      ContDiffAt ℝ ∞ u₂ w ∧ coordinateMeanCurvature (logarithmicGraph u₂) w = 0 ∧
      surfaceCurvatureScale Y (Ψ₂ w) = chartCurvatureScale (logarithmicGraph u₂) w :=
    thinSlab_local_log_graph_smooth_and_minimal regular minimal hU_open hΨ₂_cont hΨ₂_graph hN_perp hΨ₂_norm
  -- Pointwise local regularity, slope, and curvature at any `a ∈ almostFlatLogRegion ρ₁ ρ₂ α₂ M₂`:
  have hpoint : ∀ a ∈ almostFlatLogRegion ρ₁ ρ₂ α₂ M₂,
      ContDiffAt ℝ ∞ u₂ a ∧
      coordinateMeanCurvature (logarithmicGraph u₂) a = 0 ∧
      fderiv ℝ u₂ a 1 ^ 2 + fderiv ℝ u₂ a I ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 * Real.exp (2 * a.re) ∧
      Real.sqrt 2 * surfaceCurvatureScale Y (Ψ₂ a) * Real.exp a.re ≤ 1 / 1000 := by
    intro a ha
    have hball_U : ball a (1 / 8) ⊆ U_ext := hmargin a ha
    have hloc : ∀ z ∈ ball a (1 / 8),
        ContDiffAt ℝ ∞ u₂ z ∧ coordinateMeanCurvature (logarithmicGraph u₂) z = 0 ∧
        surfaceCurvatureScale Y (Ψ₂ z) = chartCurvatureScale (logarithmicGraph u₂) z := fun z hz =>
      hloc_all z (hball_U hz)
    have ha_loc := hloc a (mem_ball_self (by norm_num))
    -- Construct Cartesian branch on `ball 0 R_b` (`R_b = ‖exp a‖ / 16`):
    let s := logarithmicGraphBranch a
    let v : ℂ → ℝ := u₂ ∘ s
    let f_hi : ℂ → ℝ := u₁ ∘ s
    let f_lo : ℂ → ℝ := (fun z => u₁ (z + logarithmicGraphStep)) ∘ s
    let R_b : ℝ := ‖Complex.exp a‖ / 16
    have hRb_pos : 0 < R_b := div_pos (norm_pos_iff.mpr (Complex.exp_ne_zero a)) (by norm_num)
    obtain ⟨hbr, hcurv_br⟩ := thinSlab_logarithmic_branch_small_ball
      (fun z hz => (hloc z hz).1) (fun z hz => (hloc z hz).2.1)
    -- Derivative bounds for `f_hi` and `f_lo` on `ball 0 R_b`:
    have hfhi : ∀ w ∈ ball (0 : ℂ) R_b, DifferentiableAt ℝ f_hi w ∧ ‖fderiv ℝ f_hi w‖ ≤ ε := by
      intro w hw
      have hsw := (thinSlab_logarithmicGraphBranch_small_control hw).1
      have hdom := (hU_sub_dom (s w) (hball_U hsw)).1
      exact thinSlab_branch_fderiv_norm_le hε_pos.le hw
        ((mg₁.smooth (s w) hdom).differentiableAt (by simp)) (mg₁.gradient (s w) hdom)
    have hflo : ∀ w ∈ ball (0 : ℂ) R_b, DifferentiableAt ℝ f_lo w ∧ ‖fderiv ℝ f_lo w‖ ≤ ε := by
      intro w hw
      have hsw := (thinSlab_logarithmicGraphBranch_small_control hw).1
      have hdom := (hU_sub_dom (s w) (hball_U hsw)).2
      have hsh_diff : DifferentiableAt ℝ (fun z => u₁ (z + logarithmicGraphStep)) (s w) :=
        ((mg₁.smooth _ hdom).differentiableAt (by simp)).comp (s w)
          ((differentiableAt_id).add (differentiableAt_const _))
      have hsh_fd : fderiv ℝ (fun z => u₁ (z + logarithmicGraphStep)) (s w) =
          fderiv ℝ u₁ (s w + logarithmicGraphStep) :=
        fderiv_comp_add_right logarithmicGraphStep
      have hsh_re : (s w + logarithmicGraphStep).re = (s w).re := by
        simp [logarithmicGraphStep]
      have hsh_grad : fderiv ℝ (fun z => u₁ (z + logarithmicGraphStep)) (s w) 1 ^ 2 +
          fderiv ℝ (fun z => u₁ (z + logarithmicGraphStep)) (s w) I ^ 2 ≤
          ε ^ 2 * Real.exp (2 * (s w).re) := by
        rw [hsh_fd, ← hsh_re]; exact mg₁.gradient _ hdom
      exact thinSlab_branch_fderiv_norm_le hε_pos.le hw hsh_diff hsh_grad
    -- Apply `tilt_from_thinness_between_graphs` at EVERY `w ∈ ball 0 (R_b / 2)`!
    have hslope_ball : ∀ w ∈ ball (0 : ℂ) (R_b / 2), ‖utsMgGrad v w‖ ≤ η := by
      intro w hw
      have hsub_ball : ball w (R_b / 2) ⊆ ball (0 : ℂ) R_b := by
        intro x hx
        rw [mem_ball_zero_iff]; rw [mem_ball, dist_eq_norm] at hx hw
        calc ‖x‖ = ‖(x - w) + w‖ := by ring_nf
          _ ≤ ‖x - w‖ + ‖w‖ := norm_add_le _ _
          _ < R_b / 2 + R_b / 2 := add_lt_add hx (by simpa using hw)
          _ = R_b := by ring
      have hw_Rb : w ∈ ball (0 : ℂ) R_b := hsub_ball (mem_ball_self (half_pos hRb_pos))
      have hsw := (thinSlab_logarithmicGraphBranch_small_control hw_Rb).1
      -- Gap bound `f_hi w - f_lo w ≤ δ' * (R_b / 2)` via MVT along `[0, 2π]`:
      have hgap : f_hi w - f_lo w ≤ δ' * (R_b / 2) := by
        let γ : ℝ → ℂ := fun t => s w + (t : ℂ) * I
        have hdom_seg : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), γ t ∈ almostFlatLogRegion r₁ r₂ α₁ N₁ := by
          intro t ht
          have h0 := (hU_sub_dom (s w) (hball_U hsw)).1
          have h1 := (hU_sub_dom (s w) (hball_U hsw)).2
          refine ⟨?_, ?_, ?_, ?_⟩
          · simpa [γ] using h0.1
          · simpa [γ] using h0.2.1
          · simp only [γ, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero, add_zero]
            linarith only [h0.2.2.1, ht.1]
          · simp only [γ, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero, add_zero]
            have h1_im := h1.2.2.2
            simp only [logarithmicGraphStep, add_im, mul_im, mul_re, ofReal_re, ofReal_im, I_re, I_im,
              re_ofNat, im_ofNat, mul_one, mul_zero, add_zero, sub_zero] at h1_im
            linarith only [h1_im, ht.2]
        have hderiv_seg : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi),
            HasDerivAt (u₁ ∘ γ) (fderiv ℝ u₁ (γ t) I) t := by
          intro t ht
          have hγ_d : HasDerivAt γ I t := by
            simpa [γ] using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const I).const_add (s w)
          have hu_d := ((mg₁.smooth (γ t) (hdom_seg t ht)).differentiableAt (by simp)).hasFDerivAt
          exact hu_d.comp_hasDerivAt t hγ_d
        have hbound_seg : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi),
            ‖deriv (u₁ ∘ γ) t‖ ≤ ε * Real.exp (s w).re := by
          intro t ht
          rw [(hderiv_seg t ht).deriv, Real.norm_eq_abs]
          have hgr := mg₁.gradient (γ t) (hdom_seg t ht)
          have hre_eq : (γ t).re = (s w).re := by simp [γ]
          rw [hre_eq] at hgr
          apply le_of_sq_le_sq _ (mul_nonneg hε_pos.le (Real.exp_pos _).le)
          rw [sq_abs, mul_pow, ← Real.exp_nat_mul]
          have h2 : ((2 : ℕ) : ℝ) * (s w).re = 2 * (s w).re := by norm_num
          rw [h2]
          nlinarith only [hgr, sq_nonneg (fderiv ℝ u₁ (γ t) 1)]
        have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
          (fun t ht => (hderiv_seg t ht).differentiableAt) hbound_seg (convex_Icc 0 (2 * Real.pi))
          (left_mem_Icc.mpr (by positivity)) (right_mem_Icc.mpr (by positivity))
        have hγ0 : γ 0 = s w := by simp [γ]
        have hγ1 : γ (2 * Real.pi) = s w + logarithmicGraphStep := by
          simp [γ, logarithmicGraphStep]
        rw [Function.comp_apply, Function.comp_apply, hγ0, hγ1, Real.norm_eq_abs, Real.norm_eq_abs,
          sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hmvt
        have hexp_sw : Real.exp (s w).re ≤ 33 * (R_b / 2) := by
          have heq := (thinSlab_logarithmicGraphBranch_small_control hw_Rb).2.2.1
          rw [← Complex.norm_exp, heq]
          have hw_lt : ‖w‖ < R_b / 2 := by simpa only [mem_ball_zero_iff] using hw
          calc ‖Complex.exp a + w‖ ≤ ‖Complex.exp a‖ + ‖w‖ := norm_add_le _ _
            _ ≤ 16 * R_b + R_b / 2 := by
                have : ‖Complex.exp a‖ = 16 * R_b := by dsimp [R_b]; ring
                linarith only [hw_lt, this]
            _ = 33 * (R_b / 2) := by ring
        have hsub_le : u₁ (s w) - u₁ (s w + logarithmicGraphStep) ≤ 2 * Real.pi * (ε * Real.exp (s w).re) := by
          have h1 := (abs_le.mp hmvt).1
          linarith only [h1]
        change u₁ (s w) - u₁ (s w + logarithmicGraphStep) ≤ (66 * Real.pi * ε) * (R_b / 2)
        have hmul : 2 * Real.pi * (ε * Real.exp (s w).re) ≤ 2 * Real.pi * (ε * (33 * (R_b / 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_sw hε_pos.le) (by positivity)
        linarith only [hsub_le, hmul]
      exact (tilt_from_thinness_between_graphs (half_pos hRb_pos) hδ'_nn hε_pos.le
        (fun z hz => (hbr z (hsub_ball hz)).1) (fun z hz => (hbr z (hsub_ball hz)).2.1)
        (fun z hz => (hflo z (hsub_ball hz)).1) (fun z hz => (hfhi z (hsub_ball hz)).1)
        (fun z hz => (hflo z (hsub_ball hz)).2) (fun z hz => (hfhi z (hsub_ball hz)).2)
        (fun z hz =>
          have hsz := (thinSlab_logarithmicGraphBranch_small_control (hsub_ball hz)).1
          ⟨(hU_interleave (s z) (hball_U hsz)).1.le, (hU_interleave (s z) (hball_U hsz)).2.le⟩)
        hgap hsmall).1
    -- Gradient bound at `a` from `w = 0`:
    have hgrad_a : fderiv ℝ u₂ a 1 ^ 2 + fderiv ℝ u₂ a I ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 * Real.exp (2 * a.re) := by
      rw [thinSlab_branch_log_grad_sq_eq (ha_loc.1.differentiableAt (by simp))]
      have h0_slope : ‖utsMgGrad v 0‖ ≤ 1 / 1000 :=
        (hslope_ball 0 (mem_ball_self (half_pos hRb_pos))).trans hη_le_milli
      have hsq : ‖utsMgGrad v 0‖ ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 :=
        sq_le_sq' (by linarith only [norm_nonneg (utsMgGrad v 0)]) h0_slope
      exact mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
    -- Curvature bound at `a` via `cm1_small_slope_curvature_bound` on `ball 0 (R_b / 2)`:
    have hcurv_a : Real.sqrt 2 * surfaceCurvatureScale Y (Ψ₂ a) * Real.exp a.re ≤ 1 / 1000 := by
      have hhalf_le : R_b / 2 ≤ ‖Complex.exp a‖ / 16 := by
        dsimp only [R_b] at hRb_pos ⊢; linarith only [hRb_pos]
      have hcm1 := cm1_small_slope_curvature_bound (half_pos hRb_pos) hη_le_third
        (fun z hz => (hbr z (ball_subset_ball hhalf_le hz)).1)
        (fun z hz => (hbr z (ball_subset_ball hhalf_le hz)).2.1)
        hslope_ball
      rw [hcurv_br, ← ha_loc.2.2] at hcm1
      have hexp_eq : R_b / 2 = Real.exp a.re / 32 := by
        dsimp [R_b]; rw [Complex.norm_exp]; ring
      rw [hexp_eq] at hcm1
      have h1 : surfaceCurvatureScale Y (Ψ₂ a) * Real.exp a.re ≤ 16384 * η := by
        have hpos : 0 < Real.exp a.re := Real.exp_pos a.re
        have hrew : 512 * η / (Real.exp a.re / 32) = 16384 * η / Real.exp a.re := by
          field_simp [hpos.ne']; ring
        rw [hrew, le_div_iff₀ hpos] at hcm1
        exact hcm1
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg 2)
      linarith only [h2, hcurv_const]
    exact ⟨ha_loc.1, ha_loc.2.1, hgrad_a, hcurv_a⟩
  exact
    { orthogonal := fun _ _ => rfl
      continuous := hΨ₂_cont.mono hreg_sub
      graph := fun w hw => hΨ₂_graph w (hreg_sub hw)
      smooth := fun w hw => (hpoint w hw).1
      minimal := fun w hw => (hpoint w hw).2.1
      gradient := fun w hw => (hpoint w hw).2.2.1
      curvature := fun w hw => (hpoint w hw).2.2.2 }

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.thinSlab_chartCurvatureScale_orthogonal_affine
#print axioms TwoAxisHelicoid.thinSlab_surfaceCurvatureScale_orthogonal_affine
#print axioms TwoAxisHelicoid.thinSlab_local_log_graph_smooth_and_minimal
#print axioms TwoAxisHelicoid.thinSlab_logarithmic_branch_small_ball
#print axioms TwoAxisHelicoid.thinSlab_interleaved_graph_almost_flat
