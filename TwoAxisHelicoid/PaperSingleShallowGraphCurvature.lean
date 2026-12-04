import TwoAxisHelicoid.TwoAxisSingularDiskPlane
import TwoAxisHelicoid.OneSidedDiskCurvatureUnconditional

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open TwoAxisHelicoid
open Complex Set Metric Filter Topology Function Matrix InnerProductSpace
open scoped ContDiff Manifold RealInnerProductSpace
local notation "𝔼" => SurfaceEuclideanSpace

private theorem surfaceCurvatureScale_le_of_one_sided_hs
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ}
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {p : M} {C : ℝ} (hC : 0 ≤ C)
    (hhs : let e := chartAt ℂ p
      let D := fderiv ℝ (Y ∘ e.symm) (e p)
      let N := fderiv ℝ (euclideanUnitChartNormal (Y ∘ e.symm)) (e p)
      ∀ u v : ℂ, D u ⬝ᵥ D u = 1 → D v ⬝ᵥ D v = 1 → D u ⬝ᵥ D v = 0 →
        ‖N u‖ ^ 2 + ‖N v‖ ^ 2 ≤ C ^ 2) :
    surfaceCurvatureScale Y p ≤ C := by
  let e := chartAt ℂ p
  have hp_tgt : e p ∈ e.target := e.map_source (mem_chart_source ℂ p)
  obtain ⟨u, v, hu, hv, huv⟩ := immersed_chart_has_orthonormal_directions (regular p (e p) hp_tgt).2
  have hb := hhs u v hu hv huv
  rw [minimal_chart_squared_shape_norm (regular p) hp_tgt (minimal p) hu hv] at hb
  have hK : -chartGaussianCurvature (Y ∘ e.symm) (e p) ≤ C ^ 2 := by nlinarith [sq_nonneg C]
  change Real.sqrt (-chartGaussianCurvature (Y ∘ e.symm) (e p)) ≤ C
  exact (Real.sqrt_le_iff).mpr ⟨hC, hK⟩

/-- Openness of a smooth horizontal graph section in a regular immersed surface. -/
private theorem smooth_rotated_graph_isOpen {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ}
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ))
    {U : Set ℂ} (hU : IsOpen U) {Φ : ℂ → M} {g : ℂ → ℝ}
    (hcont : ContinuousOn Φ U) (hsm : ∀ w ∈ U, ContDiffAt ℝ ∞ g w)
    (hgraph : ∀ w ∈ U, T (Y (Φ w)) = ![w.re, w.im, g w]) :
    IsOpen (Φ '' U) := by
  rw [isOpen_iff_forall_mem_open]
  rintro p ⟨w₀, hw₀, rfl⟩
  let e := chartAt ℂ (Φ w₀)
  have hp_src : Φ w₀ ∈ e.source := mem_chart_source ℂ (Φ w₀)
  set z₀ : ℂ := e (Φ w₀)
  have hz₀_tgt : z₀ ∈ e.target := e.map_source hp_src
  obtain ⟨hf_sm0, hf_inj0⟩ := regular (Φ w₀) z₀ hz₀_tgt
  let f : ℂ → Fin 3 → ℝ := (T ∘ Y) ∘ e.symm
  have hf_sm : ContDiffAt ℝ ∞ f z₀ := T.contDiff.contDiffAt.comp z₀ hf_sm0
  have hf_inj : Injective (fderiv ℝ f z₀) := by
    have hfd : fderiv ℝ f z₀ = T.toContinuousLinearMap.comp (fderiv ℝ (Y ∘ e.symm) z₀) :=
      (T.hasFDerivAt.comp z₀ (hf_sm0.differentiableAt (by simp)).hasFDerivAt).fderiv
    rw [hfd]; exact T.injective.comp hf_inj0
  let ψ : ℂ → ℂ := e ∘ Φ
  have hΦ_cont : ContinuousAt Φ w₀ := hcont.continuousAt (hU.mem_nhds hw₀)
  have hψ_cont : ContinuousAt ψ w₀ := (e.continuousAt hp_src).comp hΦ_cont
  have hfψ_eq : f ∘ ψ =ᶠ[𝓝 w₀] euclideanGraph g := by
    filter_upwards [hU.mem_nhds hw₀, hΦ_cont.eventually (e.open_source.mem_nhds hp_src)] with w hwU hwsrc
    change T (Y (e.symm (e (Φ w)))) = euclideanGraph g w
    rw [e.left_inv hwsrc, hgraph w hwU]; rfl
  have hfψ_sm : ContDiffAt ℝ ∞ (f ∘ ψ) w₀ :=
    (euclideanGraph_contDiffAt (hsm w₀ hw₀)).congr_of_eventuallyEq hfψ_eq
  have hψ_sm : ContDiffAt ℝ ∞ ψ w₀ :=
    contDiffAt_of_comp_immersion hf_sm hf_inj hψ_cont hfψ_sm
  let F : ℂ → ℂ := spatialGraphProjection 0 1 ∘ f
  have hF_sm : ContDiffAt ℝ ∞ F z₀ := (spatialGraphProjection 0 1).contDiff.contDiffAt.comp z₀ hf_sm
  have hFψ_eq : F ∘ ψ =ᶠ[𝓝 w₀] id := by
    filter_upwards [hfψ_eq] with w hw
    change spatialGraphProjection 0 1 ((f ∘ ψ) w) = w
    rw [hw]; apply Complex.ext <;> simp [spatialGraphProjection, euclideanGraph]
  have hcomp_deriv : (fderiv ℝ F z₀).comp (fderiv ℝ ψ w₀) = ContinuousLinearMap.id ℝ ℂ := by
    have h1 := ((hF_sm.differentiableAt (by simp)).hasFDerivAt.comp w₀
      (hψ_sm.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq hFψ_eq.symm
    have h2 := h1.unique (hasFDerivAt_id w₀)
    exact h2
  have hψ_inj : Injective (fderiv ℝ ψ w₀) := fun u v huv => by
    have h1 := congrArg (fun L : ℂ →L[ℝ] ℂ => L u) hcomp_deriv
    have h2 := congrArg (fun L : ℂ →L[ℝ] ℂ => L v) hcomp_deriv
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
    rw [← h1, ← h2, huv]
  have hψ_bij : Bijective (fderiv ℝ ψ w₀) :=
    ⟨hψ_inj, LinearMap.surjective_of_injective (f := (fderiv ℝ ψ w₀).toLinearMap) hψ_inj⟩
  let eL : ℂ ≃L[ℝ] ℂ :=
    (LinearEquiv.ofBijective (fderiv ℝ ψ w₀).toLinearMap hψ_bij).toContinuousLinearEquiv
  have hStrict : HasStrictFDerivAt ψ eL.toContinuousLinearMap w₀ :=
    hψ_sm.hasStrictFDerivAt (by simp)
  have hopen_ψ := hStrict.map_nhds_eq_of_equiv
  have hU_nb : U ∩ Φ ⁻¹' e.source ∈ 𝓝 w₀ :=
    inter_mem (hU.mem_nhds hw₀) (hΦ_cont.eventually (e.open_source.mem_nhds hp_src))
  have himg_nb : ψ '' (U ∩ Φ ⁻¹' e.source) ∈ 𝓝 z₀ := by
    change ψ '' (U ∩ Φ ⁻¹' e.source) ∈ 𝓝 (ψ w₀)
    rw [← hopen_ψ]; exact Filter.image_mem_map hU_nb
  obtain ⟨W, hW_sub, hWo, hz₀W⟩ := _root_.mem_nhds_iff.mp himg_nb
  let O := e.source ∩ e ⁻¹' W
  refine ⟨O, ?_, e.continuousOn.isOpen_inter_preimage e.open_source hWo,
    ⟨hp_src, hz₀W⟩⟩
  rintro q ⟨hq_src, hqW⟩
  obtain ⟨w, ⟨hwU, hw_src⟩, hψw⟩ := hW_sub hqW
  have heq : Φ w = q := e.injOn hw_src hq_src hψw
  exact ⟨w, hwU, heq⟩

/-- A single embedded shallow graph bounds the curvature of every
nearby component of the original dilated punctured torus. On the
component carrying the barrier, its own heights lie in the same slab. -/
theorem dilated_surface_curvature_of_single_shallow_graph
    (s : PaperSurface) :
    ∃ (ε_OS B : ℝ), 0 < ε_OS ∧ ε_OS ≤ 1 ∧ 0 < B ∧
      ∀ (a r₁ : ℝ), 0 < a → 0 < r₁ → ∀ (y : 𝔼), a * B + 12 * r₁ ≤ ‖y‖ →
        ∀ (T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)), (∀ u v, T u ⬝ᵥ T v = u ⬝ᵥ v) →
        let Y := fun q => a • s.position q
        let X := fun q => a • coordinateToEuclidean (s.position q)
        let π := fun v : Fin 3 → ℝ => spatialGraphProjection 0 1 (T v)
        let zc := fun v : Fin 3 → ℝ => (T v) 2
        ∀ (Φ : ℂ → s.carrier) (g : ℂ → ℝ),
          ContinuousOn Φ (ball (π (WithLp.ofLp y)) (12 * r₁)) →
          (∀ w ∈ ball (π (WithLp.ofLp y)) (12 * r₁), ContDiffAt ℝ ∞ g w) →
          (∀ w ∈ ball (π (WithLp.ofLp y)) (12 * r₁), |g w - zc (WithLp.ofLp y)| ≤ ε_OS * r₁ / 8) →
          (∀ w ∈ ball (π (WithLp.ofLp y)) (12 * r₁), T (Y (Φ w)) = ![w.re, w.im, g w]) →
          ∀ q : s.carrier, dist (X q) y < ε_OS * r₁ / 4 →
            surfaceCurvatureScale Y q ≤ 1 / r₁ := by
  obtain ⟨ε₀, hε₀_pos, hcm⟩ := paper_unconditional_one_sided_disk_estimate
  obtain ⟨B, hB_pos, hdisks⟩ := paper_dilated_transverse_ball_disks s
  let ε_OS : ℝ := min ε₀ 1
  have hε_pos : 0 < ε_OS := lt_min hε₀_pos zero_lt_one
  have hε_le1 : ε_OS ≤ 1 := min_le_right _ _
  have hε_le0 : ε_OS ≤ ε₀ := min_le_left _ _
  refine ⟨ε_OS, B, hε_pos, hε_le1, hB_pos, ?_⟩
  intro a r₁ ha hr₁ y hfar T hT_orth Y X π zc Φ₀ g₀ hΦ₀ hg₀ hband hon q hq_near
  -- Unit normal `n_T = coord (T.symm ![0, 0, 1])` so `⟪coord v, n_T⟫ = (T v) 2 = zc v`
  let nT : 𝔼 := coordinateToEuclidean (T.symm ![0, 0, 1])
  have hT_norm (v : Fin 3 → ℝ) : ‖coordinateToEuclidean (T v)‖ = ‖coordinateToEuclidean v‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simpa [coordinateToEuclidean] using hT_orth v v
  have hnT_unit : ‖nT‖ = 1 := by
    have h1 := hT_norm (T.symm ![0, 0, 1])
    rw [T.apply_symm_apply] at h1
    rw [← h1]
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp [coordinateToEuclidean, dotProduct, Fin.sum_univ_three]
  have hinner_nT (v : Fin 3 → ℝ) : ⟪coordinateToEuclidean v, nT⟫ = zc v := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    have h1 := hT_orth v (T.symm ![0, 0, 1])
    rw [T.apply_symm_apply] at h1
    simpa [nT, zc, coordinateToEuclidean, dotProduct, Fin.sum_univ_three, mul_comm] using h1.symm
  have hproj_dist (u v : Fin 3 → ℝ) : ‖π u - π v‖ ≤ dist (coordinateToEuclidean u) (coordinateToEuclidean v) := by
    have hsub : ‖π u - π v‖ ^ 2 ≤ ‖coordinateToEuclidean (T (u - v))‖ ^ 2 := by
      have h1 : ‖π u - π v‖ ^ 2 = (T (u - v) 0) ^ 2 + (T (u - v) 1) ^ 2 := by
        have hp : π u - π v = ⟨T (u - v) 0, T (u - v) 1⟩ := by
          apply Complex.ext <;> simp [π, spatialGraphProjection, map_sub]
        rw [hp, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have h2 : ‖coordinateToEuclidean (T (u - v))‖ ^ 2 =
          (T (u - v) 0) ^ 2 + (T (u - v) 1) ^ 2 + (T (u - v) 2) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
        simp [coordinateToEuclidean, dotProduct, Fin.sum_univ_three, sq]
      nlinarith [sq_nonneg (T (u - v) 2)]
    rw [hT_norm (u - v)] at hsub
    have hdist : dist (coordinateToEuclidean u) (coordinateToEuclidean v) = ‖coordinateToEuclidean (u - v)‖ := by
      rw [dist_eq_norm]; rfl
    rw [hdist]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsub
  have hX_eq : X = coordinateToEuclidean ∘ Y := by funext w; exact (map_smul _ _ _).symm
  have hY_emb : IsClosedEmbedding Y :=
    (Homeomorph.smulOfNeZero a ha.ne').isClosedEmbedding.comp s.closedEmbedding
  have hY_reg (w : s.carrier) : RegularImmersionChart Y (chartAt ℂ w) := by
    simpa only [sub_zero] using regular_chart_positive_dilation (s.regular_charts w) ha 0
  have hY_min (w : s.carrier) : coordinateMeanCurvature (Y ∘ (chartAt ℂ w).symm) ((chartAt ℂ w) w) = 0 := by
    simpa only [Y, Function.comp_def, sub_zero] using coordinate_minimal_dilation_translation ha.ne' 0 (s.minimal w)
  let U_disk : Set ℂ := ball (π (WithLp.ofLp y)) (12 * r₁)
  have hside (σ : ℝ) (hσ_sq : σ ^ 2 = 1) (Φ : ℂ → s.carrier) (g : ℂ → ℝ)
      (hΦ_cont : ContinuousOn Φ U_disk)
      (hg_sm : ∀ w ∈ U_disk, ContDiffAt ℝ ∞ g w)
      (hg_band : ∀ w ∈ U_disk, |g w - zc (WithLp.ofLp y)| ≤ ε_OS * r₁ / 8)
      (hg_on : ∀ w ∈ U_disk, T (Y (Φ w)) = ![w.re, w.im, g w])
      (hq_side : 0 ≤ σ * (zc (Y q) - g (π (Y q)))) :
      surfaceCurvatureScale Y q ≤ 1 / r₁ := by
    let c : 𝔼 := y - (σ * (ε_OS * r₁ / 4)) • nT
    have hσ_abs : |σ| = 1 := by nlinarith [sq_abs σ, hσ_sq, abs_nonneg σ]
    have hc_dist_y : dist c y = ε_OS * r₁ / 4 := by
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, hnT_unit, mul_one,
        abs_mul, hσ_abs, one_mul, abs_of_pos (by positivity)]
    have hc_far : a * B + 5 * r₁ ≤ ‖c‖ := by
      have h1 : ‖y‖ - ‖c‖ ≤ dist y c := by
        rw [dist_eq_norm]; exact norm_sub_norm_le y c
      rw [dist_comm, hc_dist_y] at h1
      nlinarith [hfar, h1, hε_le1, hr₁]
    obtain ⟨R, hR_bounds, htrans, hcomp⟩ := hdisks a ha r₁ hr₁ c hc_far
    have hR_pos : 0 < R := lt_trans (by positivity) hR_bounds.1
    have hq_dist_c : dist (X q) c < ε_OS * r₁ / 2 := by
      have h1 := dist_triangle (X q) y c
      rw [dist_comm y c, hc_dist_y] at h1
      linarith [h1, hq_near]
    have hq_in_ball : X q ∈ ball c R := by
      rw [mem_ball]; nlinarith [hq_dist_c, hR_bounds.1, hε_le1, hr₁]
    let V := connectedComponentIn (X ⁻¹' ball c R) q
    obtain ⟨hfr, D, hD⟩ := hcomp q hq_in_ball
    have hX_cont : Continuous X :=
      (coordinateToEuclidean.continuous.comp hY_emb.continuous).congr (fun w => (congrFun hX_eq w).symm)
    have hV_open : IsOpen V := by
      rw [isOpen_iff_forall_mem_open]
      intro m hm
      let e := chartAt ℂ m
      have hms : m ∈ e.source := mem_chart_source ℂ m
      have hmU : m ∈ X ⁻¹' ball c R := connectedComponentIn_subset _ _ hm
      have hopen_pre : IsOpen (e.target ∩ e.symm ⁻¹' (X ⁻¹' ball c R)) :=
        e.continuousOn_symm.isOpen_inter_preimage e.open_target (isOpen_ball.preimage hX_cont)
      obtain ⟨ρ, hρp, hρsub⟩ := Metric.isOpen_iff.mp hopen_pre (e m) ⟨e.map_source hms, by simpa [e.left_inv hms] using hmU⟩
      refine ⟨e.source ∩ e ⁻¹' ball (e m) ρ, ?_,
        e.continuousOn.isOpen_inter_preimage e.open_source isOpen_ball,
        ⟨hms, mem_ball_self hρp⟩⟩
      have hsub_ball : e.source ∩ e ⁻¹' ball (e m) ρ ⊆ X ⁻¹' ball c R := by
        rintro w ⟨hws, hwb⟩
        have h1 := (hρsub hwb).2
        simpa [e.left_inv hws] using h1
      have hconn_nb : IsPreconnected (e.source ∩ e ⁻¹' ball (e m) ρ) := by
        have heq : e.source ∩ e ⁻¹' ball (e m) ρ = e.symm '' ball (e m) ρ := by
          ext w; constructor
          · rintro ⟨hws, hwb⟩; exact ⟨e w, hwb, e.left_inv hws⟩
          · rintro ⟨z, hzb, rfl⟩
            have hzt := (hρsub hzb).1
            exact ⟨e.map_target hzt, by simpa [e.right_inv hzt] using hzb⟩
        rw [heq]
        exact (convex_ball (e m) ρ).isPreconnected.image _
          (e.continuousOn_symm.mono fun z hz => (hρsub hz).1)
      have hle := hconn_nb.subset_connectedComponentIn ⟨hms, mem_ball_self hρp⟩ hsub_ball
      exact hle.trans (connectedComponentIn_eq hm).symm.subset
    have hV_sub : MapsTo X V (ball c R) := connectedComponentIn_subset _ _
    have hqV : q ∈ V := mem_connectedComponentIn hq_in_ball
    have hV_conn : IsPreconnected V := isPreconnected_connectedComponentIn
    -- Every `m ∈ closure V` satisfies `π (Y m) ∈ U_disk`
    have hclV_ball : ∀ m ∈ closure V, dist (X m) c ≤ R := fun m hm => by
      have hsub : closure V ⊆ X ⁻¹' closedBall c R :=
        closure_minimal (Set.Subset.trans (connectedComponentIn_subset _ _)
          (preimage_mono ball_subset_closedBall))
          (isClosed_closedBall.preimage hX_cont)
      exact mem_closedBall.mp (hsub hm)
    have hclV_proj : ∀ m ∈ closure V, π (Y m) ∈ U_disk := fun m hm => by
      rw [mem_ball, dist_eq_norm]
      have h1 := hproj_dist (Y m) (WithLp.ofLp y)
      have hYm_eq : coordinateToEuclidean (Y m) = X m :=
        (map_smul coordinateToEuclidean a (s.position m)).symm
      have hy_eq : coordinateToEuclidean (WithLp.ofLp y) = y := rfl
      rw [hYm_eq, hy_eq] at h1
      have htri := dist_triangle (X m) c y
      rw [hc_dist_y] at htri
      nlinarith [h1, htri, hclV_ball m hm, hR_bounds.2, hε_le1, hr₁]
    have hg_cont : ContinuousOn g U_disk := fun w hw => (hg_sm w hw).continuousAt.continuousWithinAt
    -- The graph is both open and closed inside the connected disk component.
    have hsheet_open : IsOpen (Φ '' U_disk) :=
      smooth_rotated_graph_isOpen hY_reg T isOpen_ball hΦ_cont hg_sm hg_on
    have hG_iff : ∀ m ∈ V, m ∈ Φ '' U_disk ↔ zc (Y m) = g (π (Y m)) := fun m hm => by
      constructor
      · rintro ⟨w, hwU, rfl⟩
        have hπ : π (Y (Φ w)) = w := by
          apply Complex.ext <;> simp [π, spatialGraphProjection, hg_on w hwU]
        rw [hπ]; simp [zc, hg_on w hwU]
      · intro heq
        let w := π (Y m)
        have hwU : w ∈ U_disk := hclV_proj m (subset_closure hm)
        have hTY : T (Y m) = T (Y (Φ w)) := by
          rw [hg_on w hwU]
          ext j; fin_cases j
          · rfl
          · rfl
          · exact heq
        exact ⟨w, hwU, (hY_emb.injective (T.injective hTY)).symm⟩
    have hcont_diff : ContinuousOn (fun m => zc (Y m) - g (π (Y m))) V := by
      have h1 : ContinuousOn (fun m => zc (Y m)) V :=
        ((continuous_apply 2).comp (T.continuous.comp hY_emb.continuous)).continuousOn
      have h2 : ContinuousOn (fun m => g (π (Y m))) V :=
        hg_cont.comp ((spatialGraphProjection 0 1).continuous.comp (T.continuous.comp hY_emb.continuous)).continuousOn
          (fun m hm => hclV_proj m (subset_closure hm))
      exact h1.sub h2
    have hopen_zero : IsOpen {m : V | (m : s.carrier) ∈ Φ '' U_disk} :=
      hsheet_open.preimage continuous_subtype_val
    have hclosed_zero : IsClosed {m : V | (m : s.carrier) ∈ Φ '' U_disk} := by
      have heq : {m : V | (m : s.carrier) ∈ Φ '' U_disk} =
          (fun m : V => zc (Y m.1) - g (π (Y m.1))) ⁻¹' {0} := by
        ext ⟨m, hm⟩
        change m ∈ Φ '' U_disk ↔ zc (Y m) - g (π (Y m)) = 0
        rw [sub_eq_zero, hG_iff m hm]
      rw [heq]; exact isClosed_singleton.preimage (continuousOn_iff_continuous_domRestrict.mp hcont_diff)
    have : PreconnectedSpace V := isPreconnected_iff_preconnectedSpace.mp hV_conn
    have hclopen := isClopen_iff.mp ⟨hclosed_zero, hopen_zero⟩
    have hσ_ne : σ ≠ 0 := by intro h0; rw [h0] at hσ_sq; norm_num at hσ_sq
    have hV_pos : ∀ m ∈ V, 0 ≤ σ * (zc (Y m) - g (π (Y m))) := by
      intro m hm
      rcases hclopen with empty | full
      · by_contra! neg
        have ct : ContinuousOn (fun w => σ * (zc (Y w) - g (π (Y w)))) V :=
          continuousOn_const.mul hcont_diff
        obtain ⟨u,hu,zero⟩ := hV_conn.intermediate_value hm hqV ct ⟨neg.le,hq_side⟩
        have eq := sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left hσ_ne)
        have inc : (⟨u,hu⟩ : V) ∈ {m : V | (m : s.carrier) ∈ Φ '' U_disk} := (hG_iff u hu).mpr eq
        rw [empty] at inc
        exact inc
      · have inc : (⟨m,hm⟩ : V) ∈ {m : V | (m : s.carrier) ∈ Φ '' U_disk} := full ▸ mem_univ _
        rw [(hG_iff m hm).mp inc,sub_self,mul_zero]
    have hclV_nn : ∀ m ∈ closure V, 0 ≤ σ * (zc (Y m) - g (π (Y m))) := by
      have hcont_cl : ContinuousOn (fun w => σ * (zc (Y w) - g (π (Y w)))) (closure V) := by
        have h1 : ContinuousOn (fun w => zc (Y w)) (closure V) :=
          ((continuous_apply 2).comp (T.continuous.comp hY_emb.continuous)).continuousOn
        have h2 : ContinuousOn (fun w => g (π (Y w))) (closure V) :=
          hg_cont.comp ((spatialGraphProjection 0 1).continuous.comp (T.continuous.comp hY_emb.continuous)).continuousOn
            hclV_proj
        exact continuousOn_const.mul (h1.sub h2)
      intro m hm
      -- Use `closure_minimal` in `s.carrier` via `mem_closure_iff`
      by_contra hlt0; push Not at hlt0
      have hnb : ∀ᶠ w in 𝓝[closure V] m, σ * (zc (Y w) - g (π (Y w))) < 0 :=
        (hcont_cl m hm).eventually (Iio_mem_nhds hlt0)
      obtain ⟨t, ht, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hnb
      obtain ⟨U, hUsub, hUo, hmU⟩ := mem_nhds_iff.mp ht
      obtain ⟨w, hwU, hwV⟩ := mem_closure_iff.mp hm U hUo hmU
      exact (hV_pos w hwV).not_gt (hsub ⟨hUsub hwU, subset_closure hwV⟩)
    -- Therefore `0 < ⟪X m - c, σ • nT⟫` for EVERY `m ∈ closure V`!
    have hhalfspace : ∀ m ∈ closure V, 0 < ⟪(coordinateToEuclidean ∘ Y) m - c, σ • nT⟫ := by
      intro m hm
      have h1 : ⟪coordinateToEuclidean (Y m) - c, σ • nT⟫ =
          σ * (zc (Y m) - zc (WithLp.ofLp y)) + ε_OS * r₁ / 4 := by
        rw [inner_smul_right, inner_sub_left, hinner_nT]
        have hc_in : ⟪c, nT⟫ = zc (WithLp.ofLp y) - σ * (ε_OS * r₁ / 4) := by
          dsimp [c]
          rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hnT_unit, one_pow, mul_one,
            show ⟪y, nT⟫ = zc (WithLp.ofLp y) from hinner_nT (WithLp.ofLp y)]
          simp
        rw [hc_in]
        have : σ * (zc (Y m) - (zc (WithLp.ofLp y) - σ * (ε_OS * r₁ / 4))) =
            σ * (zc (Y m) - zc (WithLp.ofLp y)) + σ ^ 2 * (ε_OS * r₁ / 4) := by ring
        rw [this, hσ_sq, one_mul]
      rw [show (coordinateToEuclidean ∘ Y) m = coordinateToEuclidean (Y m) from rfl, h1]
      have hnn := hclV_nn m hm
      have hgb := hg_band (π (Y m)) (hclV_proj m hm)
      have hσ_gb : |σ * (g (π (Y m)) - zc (WithLp.ofLp y))| ≤ ε_OS * r₁ / 8 := by
        rw [abs_mul, hσ_abs, one_mul]; exact hgb
      have hsplit : σ * (zc (Y m) - zc (WithLp.ofLp y)) =
          σ * (zc (Y m) - g (π (Y m))) + σ * (g (π (Y m)) - zc (WithLp.ofLp y)) := by ring
      linarith [hsplit, hnn, (abs_le.mp hσ_gb).1, mul_pos hε_pos hr₁]
    -- Apply `OneSidedEmbeddedMinimalDiskEstimate` (`hcm`) with `r := R / 2`, center `c`, normal `σ • nT`!
    have hr2_pos : 0 < R / 2 := half_pos hR_pos
    have h2r2 : 2 * (R / 2) = R := by ring
    have hn_unit : ‖σ • nT‖ = 1 := by rw [norm_smul, Real.norm_eq_abs, hσ_abs, hnT_unit, one_mul]
    have hq_in_r2 : q ∈ V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball c (R / 2) := by
      refine ⟨hqV, ?_⟩
      change dist (coordinateToEuclidean (Y q)) c < R / 2
      rw [show coordinateToEuclidean (Y q) = X q from (congrFun hX_eq q).symm]
      nlinarith [hq_dist_c, hR_bounds.1, hε_le1, hr₁]
    have hq_in_eps : (connectedComponentIn (V ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball c (R / 2)) q ∩
        (coordinateToEuclidean ∘ Y) ⁻¹' ball c (ε₀ * (R / 2))).Nonempty := by
      refine ⟨q, mem_connectedComponentIn hq_in_r2, ?_⟩
      change dist (coordinateToEuclidean (Y q)) c < ε₀ * (R / 2)
      rw [show coordinateToEuclidean (Y q) = X q from (congrFun hX_eq q).symm]
      have h1 : ε_OS * r₁ / 2 < ε_OS * (R / 2) := by nlinarith [hR_bounds.1, hε_pos, hr₁]
      have h2 : ε_OS * (R / 2) ≤ ε₀ * (R / 2) := mul_le_mul_of_nonneg_right hε_le0 hr2_pos.le
      linarith [hq_dist_c, h1, h2]
    have hhs := hcm s.carrier Y hY_emb hY_reg hY_min V c (σ • nT) (R / 2) hr2_pos hn_unit hV_open
      (by rwa [h2r2, ← hX_eq])
      (fun m hm => by rw [h2r2, ← hX_eq]; exact hfr m hm)
      (fun m hm => by
        have hdist : dist (X m) c = R := by simpa only [mem_sphere] using hfr m hm
        obtain ⟨b, hmb, v, hv⟩ := htrans m hdist
        refine ⟨b, hmb, v, ?_⟩
        simpa only [← hX_eq] using hv)
      ⟨D, hD⟩ hhalfspace q hq_in_r2 hq_in_eps
    have hsc := surfaceCurvatureScale_le_of_one_sided_hs hY_reg hY_min (inv_nonneg.mpr hr2_pos.le) hhs
    have hle_inv : (R / 2)⁻¹ ≤ 1 / r₁ := by
      rw [one_div, inv_le_inv₀ hr2_pos hr₁]; linarith [hR_bounds.1]
    exact hsc.trans hle_inv
  rcases le_total (g₀ (π (Y q))) (zc (Y q)) with h | h
  · exact hside 1 (by norm_num) Φ₀ g₀ hΦ₀ hg₀ hband hon (by linarith)
  · exact hside (-1) (by norm_num) Φ₀ g₀ hΦ₀ hg₀ hband hon (by linarith)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.dilated_surface_curvature_of_single_shallow_graph
