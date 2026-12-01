import TwoAxisHelicoid.ThinSlabPropII13DoubleSpiral

/-!
# Thin-slab CM IV Prop II.1.3 local horizontal-projection section at an edge limit

Exports `thinSlab_edge_local_section`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Metric Matrix Topology Filter Function InnerProductSpace Manifold
open DifferentialGeometry
open scoped Matrix RealInnerProductSpace ContDiff Manifold ENNReal

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)


/-! ## 1. Local horizontal-projection invertibility at an edge limit point -/

/-- If `p_edge` is a limit of points `Ψ (w_n)` on an almost-flat multigraph `Ψ` with `ε' ≤ 1 / 1000`
and fixed radius `Real.exp (w_n).re = ρ > 0`, then in `chartAt ℂ p_edge` the horizontal projection
`π_c x = spatialGraphProjection 0 1 (ds.L_norm (Y ((chartAt ℂ p_edge).symm x) - Y y))` has an
invertible differential at `c = chartAt ℂ p_edge p_edge`, hence admits a continuous local right inverse
around `π_c c`. -/
theorem thinSlab_edge_local_section
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    {d : ThinSlabVerticalDisk M Y V r β₀}
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₂ C₃ : ℝ}
    {g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃}
    (ds : ThinSlabDoubleSpiralData d g)
    {Ψ : ℂ → M} {u : ℂ → ℝ} {r_in r_out α ε' : ℝ} {m : ℕ}
    (hε'_nn : 0 ≤ ε') (hε'_le : ε' ≤ 1 / 1000)
    (hmg : AlmostFlatMultigraph (fun p => Y p - Y y) (surfaceCurvatureScale Y) ds.L_norm Ψ u r_in r_out α m ε')
    {p_edge : M} {w_seq : ℕ → ℂ} {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hw_mem : ∀ n, w_seq n ∈ almostFlatLogRegion r_in r_out α m)
    (hw_re : ∀ n, (w_seq n).re = Real.log ρ)
    (hp_tend : Tendsto (fun n => Ψ (w_seq n)) atTop (𝓝 p_edge)) :
    ∃ (δ : ℝ) (σ : ℂ → M), 0 < δ ∧
      ContinuousOn σ (ball (spatialGraphProjection 0 1 (ds.L_norm (Y p_edge - Y y))) δ) ∧
      σ (spatialGraphProjection 0 1 (ds.L_norm (Y p_edge - Y y))) = p_edge ∧
      ∀ z ∈ ball (spatialGraphProjection 0 1 (ds.L_norm (Y p_edge - Y y))) δ,
        spatialGraphProjection 0 1 (ds.L_norm (Y (σ z) - Y y)) = z := by
  let φ := chartAt ℂ p_edge
  let c : ℂ := φ p_edge
  have hc_src : p_edge ∈ φ.source := mem_chart_source ℂ p_edge
  have hc_tgt : c ∈ φ.target := φ.map_source hc_src
  let F : ℂ → Fin 3 → ℝ := fun x => ds.L_norm (Y (φ.symm x) - Y y)
  let π_c : ℂ → ℂ := fun x => spatialGraphProjection 0 1 (F x)
  have hY_norm_emb : IsClosedEmbedding (fun p => ds.L_norm (Y p - Y y)) :=
    ds.L_norm.toHomeomorph.isClosedEmbedding.comp
      ((Homeomorph.subRight (Y y)).isClosedEmbedding.comp d.closedEmbedding)
  have hY_norm_reg : ∀ p : M, RegularImmersionChart (fun q => ds.L_norm (Y q - Y y)) (chartAt ℂ p) := fun p z hz => by
    obtain ⟨hsm, hinj'⟩ := d.regular p z hz
    refine ⟨ds.L_norm.contDiff.contDiffAt.comp _ (hsm.sub contDiffAt_const), ?_⟩
    have hfd : fderiv ℝ ((fun q => ds.L_norm (Y q - Y y)) ∘ (chartAt ℂ p).symm) z =
        ds.L_norm.toContinuousLinearMap.comp (fderiv ℝ (Y ∘ (chartAt ℂ p).symm) z) :=
      (ds.L_norm.hasFDerivAt.comp z ((hsm.differentiableAt (by simp)).hasFDerivAt.sub_const (Y y))).fderiv
    rw [hfd]; exact ds.L_norm.injective.comp hinj'
  have hF_smooth_on : ∀ x ∈ φ.target, ContDiffAt ℝ ∞ F x := fun x hx => (hY_norm_reg p_edge x hx).1
  have hF_inj : Function.Injective (fderiv ℝ F c) := (hY_norm_reg p_edge c hc_tgt).2
  let U : Set ℂ := almostFlatLogRegion r_in r_out α m
  have hU_open : IsOpen U := by
    have hEq : U = ({z : ℂ | Real.log r_in < z.re} ∩ {z : ℂ | z.re < Real.log r_out}) ∩
        ({z : ℂ | α < z.im} ∩ {z : ℂ | z.im < α + 2 * Real.pi * (m : ℝ)}) := by
      ext z; simp [U, almostFlatLogRegion, and_assoc]
    rw [hEq]
    exact ((isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const))
  -- At every `c_n := φ (Ψ (w_seq n)) ∈ φ.target`, slope bound `|d(F 2)_{c_n} v| ≤ 6/1000 * ‖d(π_c)_{c_n} v‖`.
  have hslope_at : ∀ n, Ψ (w_seq n) ∈ φ.source → ∀ v : ℂ,
      |(fderiv ℝ F (φ (Ψ (w_seq n))) v) 2| ≤ (6 / 1000 : ℝ) * ‖fderiv ℝ π_c (φ (Ψ (w_seq n))) v‖ := by
    intro n hn_src v
    set wn : ℂ := w_seq n
    set cn : ℂ := φ (Ψ wn)
    have hcn_tgt : cn ∈ φ.target := φ.map_source hn_src
    have hwn_U : wn ∈ U := hw_mem n
    obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.isOpen_iff.mp hU_open wn hwn_U
    obtain ⟨δ₂, hδ₂_pos, hδ₂_exp⟩ := Metric.continuousAt_iff.mp Complex.continuous_exp.continuousAt (ρ / 2) (by positivity)
    set δn : ℝ := min (1 / 4) (min δ₁ δ₂)
    have hδn_pos : 0 < δn := lt_min (by norm_num) (lt_min hδ₁_pos hδ₂_pos)
    have hball_U : ball wn δn ⊆ U := (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))).trans hδ₁_sub
    have hΨB_open : IsOpen (Ψ '' ball wn δn) :=
      thinSlab_log_graph_image_isOpen hY_norm_emb hY_norm_reg isOpen_ball (hmg.continuous.mono hball_U)
        (fun z hz => ⟨hmg.graph z (hball_U hz), hmg.smooth z (hball_U hz)⟩)
    -- Uniform MVT bounds on `u` and `Complex.exp` over `ball wn δn`.
    have hu_lip : ∀ z ∈ ball wn δn, |u z - u wn| ≤ (3 / 1000 : ℝ) * ρ * ‖z - wn‖ := by
      intro z hz
      have hdiff : DifferentiableOn ℝ u (ball wn δn) := fun ζ hζ =>
        (hmg.smooth ζ (hball_U hζ)).differentiableAt (by simp) |>.differentiableWithinAt
      have hbd : ∀ ζ ∈ ball wn δn, ‖fderiv ℝ u ζ‖ ≤ (3 / 1000 : ℝ) * ρ := by
        intro ζ hζ
        have hgr := hmg.gradient ζ (hball_U hζ)
        have hre_le : ζ.re ≤ Real.log ρ + 1 / 4 := by
          have h1 : |ζ.re - wn.re| ≤ ‖ζ - wn‖ := by
            have := Complex.abs_re_le_norm (ζ - wn); simpa using this
          have h2 : ‖ζ - wn‖ < 1 / 4 := (dist_eq_norm ζ wn ▸ mem_ball.mp hζ).trans_le (min_le_left _ _)
          rw [hw_re n] at h1; linarith only [(abs_le.mp h1).2, h2]
        have hexp_le : Real.exp ζ.re ≤ (3 / 2 : ℝ) * ρ := by
          have h1 : Real.exp ζ.re ≤ Real.exp (Real.log ρ + 1 / 4) := Real.exp_le_exp.mpr hre_le
          rw [Real.exp_add, Real.exp_log hρ_pos] at h1
          have h2 : Real.exp (1 / 4 : ℝ) ≤ 3 / 2 := by
            have h3 : 1 - (1 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
            rw [Real.exp_neg] at h3
            have h4 : (3 / 4 : ℝ) * Real.exp (1 / 4 : ℝ) ≤ 1 := by
              have := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (1 / 4 : ℝ)).le
              rw [inv_mul_cancel₀ (Real.exp_pos _).ne'] at this; linarith only [this]
            linarith only [h4]
          nlinarith only [h1, h2, hρ_pos]
        have hexp2 : Real.exp (2 * ζ.re) = Real.exp ζ.re ^ 2 := by
          rw [show 2 * ζ.re = ζ.re + ζ.re by ring, Real.exp_add, sq]
        rw [hexp2] at hgr
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ξ => ?_
        have hlin : fderiv ℝ u ζ ξ = ξ.re * fderiv ℝ u ζ 1 + ξ.im * fderiv ℝ u ζ I := by
          have hdecomp : ξ = ξ.re • (1 : ℂ) + ξ.im • I := by
            apply Complex.ext <;> simp [Complex.real_smul]
          conv_lhs => rw [hdecomp]
          rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        rw [Real.norm_eq_abs, hlin]
        have hcs : (ξ.re * fderiv ℝ u ζ 1 + ξ.im * fderiv ℝ u ζ I) ^ 2 ≤
            (ξ.re ^ 2 + ξ.im ^ 2) * (fderiv ℝ u ζ 1 ^ 2 + fderiv ℝ u ζ I ^ 2) := by
          nlinarith only [sq_nonneg (ξ.re * fderiv ℝ u ζ I - ξ.im * fderiv ℝ u ζ 1)]
        have hξ_sq : ξ.re ^ 2 + ξ.im ^ 2 = ‖ξ‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
        rw [hξ_sq] at hcs
        have hsq_le : |ξ.re * fderiv ℝ u ζ 1 + ξ.im * fderiv ℝ u ζ I| ^ 2 ≤ ((3 / 1000 : ℝ) * ρ * ‖ξ‖) ^ 2 := by
          rw [sq_abs]
          have hgr' : fderiv ℝ u ζ 1 ^ 2 + fderiv ℝ u ζ I ^ 2 ≤ ((3 / 1000 : ℝ) * ρ) ^ 2 := by
            have h1 : ε' * Real.exp ζ.re ≤ (3 / 1000 : ℝ) * ρ := by
              nlinarith only [hε'_nn, hε'_le, hexp_le, Real.exp_pos ζ.re, hρ_pos]
            have hsq1 : (ε' * Real.exp ζ.re) ^ 2 ≤ ((3 / 1000 : ℝ) * ρ) ^ 2 :=
              pow_le_pow_left₀ (by positivity) h1 2
            linarith only [hgr, hsq1, show ε' ^ 2 * Real.exp ζ.re ^ 2 = (ε' * Real.exp ζ.re) ^ 2 by ring]
          nlinarith only [hcs, hgr', sq_nonneg ‖ξ‖]
        nlinarith only [hsq_le, abs_nonneg (ξ.re * fderiv ℝ u ζ 1 + ξ.im * fderiv ℝ u ζ I),
          mul_nonneg (by positivity : (0 : ℝ) ≤ (3 / 1000 : ℝ) * ρ) (norm_nonneg ξ)]
      have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun ζ hζ => (hmg.smooth ζ (hball_U hζ)).differentiableAt (by simp)) hbd (convex_ball wn δn)
        (mem_ball_self hδn_pos) hz
      simpa [Real.norm_eq_abs] using hmvt
    have hexp_lo : ∀ z ∈ ball wn δn, (ρ / 2) * ‖z - wn‖ ≤ ‖Complex.exp z - Complex.exp wn‖ := by
      intro z hz
      let g_exp : ℂ → ℂ := fun ζ => Complex.exp ζ - Complex.exp wn * ζ
      have hg_diff_at : ∀ ζ ∈ ball wn δn, DifferentiableAt ℂ g_exp ζ :=
        fun ζ _ => Complex.differentiableAt_exp.sub ((differentiableAt_const _).mul differentiableAt_id)
      have hg_bd : ∀ ζ ∈ ball wn δn, ‖deriv g_exp ζ‖ ≤ ρ / 2 := by
        intro ζ hζ
        have hder : HasDerivAt g_exp (Complex.exp ζ - Complex.exp wn) ζ := by
          have h1 : HasDerivAt (fun x : ℂ => Complex.exp wn * x) (Complex.exp wn) ζ := by
            simpa using (hasDerivAt_id ζ).const_mul (Complex.exp wn)
          exact (Complex.hasDerivAt_exp ζ).sub h1
        rw [hder.deriv, ← dist_eq_norm]
        exact (hδ₂_exp ((mem_ball.mp hζ).trans_le ((min_le_right _ _).trans (min_le_right _ _)))).le
      have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le hg_diff_at hg_bd
        (convex_ball wn δn) (mem_ball_self hδn_pos) hz
      have hrew : g_exp z - g_exp wn = (Complex.exp z - Complex.exp wn) - Complex.exp wn * (z - wn) := by
        dsimp [g_exp]; ring
      rw [hrew] at hmvt
      have hnorm_wn : ‖Complex.exp wn‖ = ρ := by rw [Complex.norm_exp, hw_re n, Real.exp_log hρ_pos]
      have htri := norm_sub_norm_le (Complex.exp wn * (z - wn)) (Complex.exp z - Complex.exp wn)
      rw [norm_mul, hnorm_wn, norm_sub_rev (Complex.exp wn * (z - wn))] at htri
      linarith only [htri, hmvt]
    -- Along `t ↦ cn + t • v`, for small `t > 0`, `φ.symm (cn + t • v) ∈ Ψ '' ball wn δn`.
    have hopen_pre : IsOpen (φ.target ∩ φ.symm ⁻¹' (Ψ '' ball wn δn)) :=
      φ.continuousOn_invFun.isOpen_inter_preimage φ.open_target hΨB_open
    have hcn_in : cn ∈ φ.target ∩ φ.symm ⁻¹' (Ψ '' ball wn δn) :=
      ⟨hcn_tgt, by simp only [mem_preimage, cn, φ.left_inv hn_src]; exact ⟨wn, mem_ball_self hδn_pos, rfl⟩⟩
    have hline_cont : Continuous (fun t : ℝ => cn + t • v) := continuous_const.add (continuous_id.smul continuous_const)
    obtain ⟨η_t, hη_t_pos, hη_t_sub⟩ := Metric.isOpen_iff.mp (hopen_pre.preimage hline_cont) (0 : ℝ)
      (by simpa [zero_smul, add_zero] using hcn_in)
    have hdiff_F : HasFDerivAt F (fderiv ℝ F cn) cn := ((hF_smooth_on cn hcn_tgt).differentiableAt (by simp)).hasFDerivAt
    have hdiff_Fline : HasDerivAt (fun t : ℝ => F (cn + t • v)) (fderiv ℝ F cn v) 0 := by
      have hline : HasDerivAt (fun t : ℝ => cn + t • v) v 0 := by
        simpa [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add cn
      have hF' : HasFDerivAt F (fderiv ℝ F cn) (cn + (0 : ℝ) • v) := by
        simpa [zero_smul, add_zero] using hdiff_F
      exact hF'.comp_hasDerivAt 0 hline
    have hdiff_F2 : HasDerivAt (fun t : ℝ => F (cn + t • v) 2) ((fderiv ℝ F cn v) 2) 0 :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).hasFDerivAt.comp_hasDerivAt 0 hdiff_Fline
    have hdiff_π : HasDerivAt (fun t : ℝ => π_c (cn + t • v)) (fderiv ℝ π_c cn v) 0 := by
      have hπ_fd : HasFDerivAt π_c ((spatialGraphProjection 0 1).comp (fderiv ℝ F cn)) cn :=
        (spatialGraphProjection 0 1).hasFDerivAt.comp cn hdiff_F
      have hπ_eq : fderiv ℝ π_c cn = (spatialGraphProjection 0 1).comp (fderiv ℝ F cn) := hπ_fd.fderiv
      rw [hπ_eq]
      exact (spatialGraphProjection 0 1).hasFDerivAt.comp_hasDerivAt 0 hdiff_Fline
    have hseq0 : Tendsto (fun k : ℕ => η_t / (k + 2 : ℝ)) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (((tendsto_const_div_atTop_nhds_zero_nat η_t).comp (tendsto_add_atTop_nat 2)).congr
          (fun k => by dsimp only [Function.comp_apply]; push_cast; rfl))
        (Eventually.of_forall fun k => (div_pos hη_t_pos (by positivity : (0 : ℝ) < k + 2)).ne')
    have htend_lhs : Tendsto (fun k : ℕ => |((F (cn + (η_t / (k + 2 : ℝ)) • v) 2 - F cn 2) / (η_t / (k + 2 : ℝ)))|)
        atTop (𝓝 |(fderiv ℝ F cn v) 2|) := by
      have hslope := hdiff_F2.tendsto_slope_zero.comp hseq0
      exact (continuous_abs.continuousAt.tendsto.comp hslope).congr (fun k => by
        simp [div_eq_inv_mul, zero_smul, add_zero])
    have htend_rhs : Tendsto (fun k : ℕ => (6 / 1000 : ℝ) * ‖(η_t / (k + 2 : ℝ))⁻¹ • (π_c (cn + (η_t / (k + 2 : ℝ)) • v) - π_c cn)‖)
        atTop (𝓝 ((6 / 1000 : ℝ) * ‖fderiv ℝ π_c cn v‖)) := by
      have hslope := hdiff_π.tendsto_slope_zero.comp hseq0
      exact ((continuous_const.mul continuous_norm).continuousAt.tendsto.comp hslope).congr (fun k => by
        simp [zero_smul, add_zero])
    refine le_of_tendsto_of_tendsto htend_lhs htend_rhs (Eventually.of_forall fun k => ?_)
    set tk : ℝ := η_t / (k + 2 : ℝ)
    have htk_pos : 0 < tk := div_pos hη_t_pos (by positivity)
    have htk_lt : tk < η_t := div_lt_self hη_t_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hmem_k := hη_t_sub (show tk ∈ ball (0 : ℝ) η_t by rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos htk_pos]; exact htk_lt)
    obtain ⟨zk, hzk_ball, hzk_eq⟩ := hmem_k.2
    have hF_zk : F (cn + tk • v) = logarithmicGraph u zk := by
      dsimp only [F]; rw [← hzk_eq]; exact hmg.graph zk (hball_U hzk_ball)
    have hF_cn : F cn = logarithmicGraph u wn := by
      dsimp only [F, cn]; rw [φ.left_inv hn_src]; exact hmg.graph wn hwn_U
    have hF2_diff : |F (cn + tk • v) 2 - F cn 2| = |u zk - u wn| := by
      rw [hF_zk, hF_cn]; simp [logarithmicGraph]
    have hπ_diff : ‖π_c (cn + tk • v) - π_c cn‖ = ‖Complex.exp zk - Complex.exp wn‖ := by
      dsimp only [π_c]; rw [hF_zk, hF_cn]
      have h1 : spatialGraphProjection 0 1 (logarithmicGraph u zk) = Complex.exp zk := by
        apply Complex.ext <;> simp [spatialGraphProjection, logarithmicGraph]
      have h2 : spatialGraphProjection 0 1 (logarithmicGraph u wn) = Complex.exp wn := by
        apply Complex.ext <;> simp [spatialGraphProjection, logarithmicGraph]
      rw [h1, h2]
    dsimp only
    rw [abs_div, abs_of_pos htk_pos, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos htk_pos,
      hF2_diff, hπ_diff, div_eq_inv_mul]
    have hbound_k : |u zk - u wn| ≤ (6 / 1000 : ℝ) * ‖Complex.exp zk - Complex.exp wn‖ := by
      have h1 := hu_lip zk hzk_ball
      have h2 := hexp_lo zk hzk_ball
      nlinarith only [h1, h2]
    have hmul := mul_le_mul_of_nonneg_left hbound_k (inv_pos.mpr htk_pos).le
    linarith only [hmul]
  -- Pass `n → ∞` to get `|d(F 2)_c v| ≤ (6/1000) * ‖d(π_c)_c v‖` at `c = φ p_edge`.
  have hslope_c : ∀ v : ℂ, |(fderiv ℝ F c v) 2| ≤ (6 / 1000 : ℝ) * ‖fderiv ℝ π_c c v‖ := by
    intro v
    have hc_tend : Tendsto (fun n => φ (Ψ (w_seq n))) atTop (𝓝 c) :=
      ((φ.continuousOn p_edge hc_src).continuousAt (φ.open_source.mem_nhds hc_src)).tendsto.comp hp_tend
    have hF_fd_cont : ContinuousAt (fderiv ℝ F) c :=
      (hF_smooth_on c hc_tgt).continuousAt_fderiv (by simp)
    have hπ_smooth_c : ContDiffAt ℝ ∞ π_c c :=
      (spatialGraphProjection 0 1).contDiff.contDiffAt.comp c (hF_smooth_on c hc_tgt)
    have hπ_fd_cont : ContinuousAt (fderiv ℝ π_c) c :=
      hπ_smooth_c.continuousAt_fderiv (by simp)
    have hlhs : Tendsto (fun n => |(fderiv ℝ F (φ (Ψ (w_seq n))) v) 2|) atTop (𝓝 |(fderiv ℝ F c v) 2|) :=
      ((continuous_abs.comp ((continuous_apply (2 : Fin 3)).comp (ContinuousLinearMap.apply ℝ (Fin 3 → ℝ) v).continuous)).continuousAt.tendsto).comp
        (hF_fd_cont.tendsto.comp hc_tend)
    have hrhs : Tendsto (fun n => (6 / 1000 : ℝ) * ‖fderiv ℝ π_c (φ (Ψ (w_seq n))) v‖) atTop
        (𝓝 ((6 / 1000 : ℝ) * ‖fderiv ℝ π_c c v‖)) :=
      ((continuous_const.mul (continuous_norm.comp (ContinuousLinearMap.apply ℝ ℂ v).continuous)).continuousAt.tendsto).comp
        (hπ_fd_cont.tendsto.comp hc_tend)
    have hev : ∀ᶠ n in atTop, Ψ (w_seq n) ∈ φ.source :=
      hp_tend.eventually (φ.open_source.mem_nhds hc_src)
    exact le_of_tendsto_of_tendsto hlhs hrhs (hev.mono fun n hn => hslope_at n hn v)
  -- `fderiv ℝ π_c c` is injective, hence a linear isomorphism on finite-dimensional `ℂ`, so IFT applies!
  have hπ_inj : Function.Injective (fderiv ℝ π_c c) := by
    intro v₁ v₂ hEq
    have hsub0 : fderiv ℝ π_c c (v₁ - v₂) = 0 := by rw [map_sub, hEq, sub_self]
    have hF2_zero : (fderiv ℝ F c (v₁ - v₂)) 2 = 0 := by
      have h := hslope_c (v₁ - v₂)
      rw [hsub0, norm_zero, mul_zero] at h
      exact abs_nonpos_iff.mp h
    have hπ_fd : fderiv ℝ π_c c = (spatialGraphProjection 0 1).comp (fderiv ℝ F c) :=
      ((spatialGraphProjection 0 1).hasFDerivAt.comp c (((hF_smooth_on c hc_tgt).differentiableAt (by simp)).hasFDerivAt)).fderiv
    rw [hπ_fd, ContinuousLinearMap.comp_apply] at hsub0
    have hF0_zero : (fderiv ℝ F c (v₁ - v₂)) 0 = 0 := by
      have := congrArg Complex.re hsub0; simpa [spatialGraphProjection] using this
    have hF1_zero : (fderiv ℝ F c (v₁ - v₂)) 1 = 0 := by
      have := congrArg Complex.im hsub0; simpa [spatialGraphProjection] using this
    have hF_zero : fderiv ℝ F c (v₁ - v₂) = 0 := by
      ext j; fin_cases j <;> assumption
    have hv_sub : v₁ - v₂ = 0 := hF_inj (by rw [hF_zero, map_zero])
    exact sub_eq_zero.mp hv_sub
  have hπ_bij : Function.Bijective (fderiv ℝ π_c c) :=
    ⟨hπ_inj, LinearMap.injective_iff_surjective.mp hπ_inj⟩
  let L_equiv : ℂ ≃L[ℝ] ℂ :=
    (LinearEquiv.ofBijective (fderiv ℝ π_c c).toLinearMap hπ_bij).toContinuousLinearEquiv
  have hL_eq : (L_equiv : ℂ →L[ℝ] ℂ) = fderiv ℝ π_c c := by ext v; rfl
  have hπ_strict : HasStrictFDerivAt π_c (L_equiv : ℂ →L[ℝ] ℂ) c := by
    rw [hL_eq]
    exact ((spatialGraphProjection 0 1).contDiff.contDiffAt.comp c (hF_smooth_on c hc_tgt)).hasStrictFDerivAt (by simp)
  let hloc := hπ_strict.toOpenPartialHomeomorph π_c
  have hc_loc_src : c ∈ hloc.source := hπ_strict.mem_toOpenPartialHomeomorph_source
  have hπc_loc_tgt : π_c c ∈ hloc.target := hloc.map_source hc_loc_src
  have hsymm_c : hloc.symm (π_c c) = c := hloc.left_inv hc_loc_src
  have hinv_cont_tgt : ContinuousOn hloc.symm (hloc.target ∩ hloc.symm ⁻¹' φ.target) :=
    hloc.continuousOn_invFun.mono inter_subset_left
  have hopen_dom : IsOpen (hloc.target ∩ hloc.symm ⁻¹' φ.target) :=
    hloc.continuousOn_invFun.isOpen_inter_preimage hloc.open_target φ.open_target
  have hπc_in : π_c c ∈ hloc.target ∩ hloc.symm ⁻¹' φ.target :=
    ⟨hπc_loc_tgt, by show hloc.symm (π_c c) ∈ φ.target; rw [hsymm_c]; exact hc_tgt⟩
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hopen_dom (π_c c) hπc_in
  have hπc_eq : π_c c = spatialGraphProjection 0 1 (ds.L_norm (Y p_edge - Y y)) := by
    dsimp only [π_c, F, c]; rw [φ.left_inv hc_src]
  refine ⟨δ, fun z => φ.symm (hloc.symm z), hδ_pos, ?_, ?_, ?_⟩
  · rw [← hπc_eq]
    exact φ.continuousOn_invFun.comp (hinv_cont_tgt.mono hδ_sub) (fun z hz => (hδ_sub hz).2)
  · dsimp only; rw [← hπc_eq, hsymm_c]; exact φ.left_inv hc_src
  · intro z hz
    rw [← hπc_eq] at hz
    have hmem := hδ_sub hz
    change π_c (hloc.symm z) = z
    exact hloc.right_inv hmem.1


end TwoAxisHelicoid
