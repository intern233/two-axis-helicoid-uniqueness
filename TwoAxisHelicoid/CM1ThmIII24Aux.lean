import TwoAxisHelicoid.ThinSlabPropII13CM1Bridge
import TwoAxisHelicoid.CM1SpacerCorII37
import TwoAxisHelicoid.CM1SpacerLemmaII38Wedges

/-!
# Node H2 (Aux): CM I Theorem III.2.4 Reduction & Barrier-Graph Contradiction

Provides the two unconditional geometric reductions for `CM1TheoremIII24Statement`
(`ThinSlabPropII13CM1Bridge.lean`):

1. `cm1_thmIII24_slab_and_component`: from the hypotheses of `CM1TheoremIII24Statement`
   (`d₁ ≥ 8`, `0 < d₂ ≤ 1 / 10`), establishes:
   * the razor-thin slab bound `|u₁ w| < 7 * d₂ * r₀` and `|u₂ w| < 7 * d₂ * r₀` on `ball y₀ (3 * r₀)`;
   * `K ⊆ K_cyl` where `K_cyl := connectedComponentIn S q` with
     `S := {p ∈ U | ‖π (Y p) - y₀‖ < (3 / 2) * r₀ ∧ u₁ (π (Y p)) < Y p 2 ∧ Y p 2 < u₂ (π (Y p))}`;
   * every `p ∈ K_cyl` satisfies `|Y p 2| < 7 * d₂ * r₀` and `dist (Y p) (y₀, 0) < 2 * r₀`.
2. `cm1_thmIII24_nonvertical_implies_inj`: if every point `p ∈ K_cyl` has an injective horizontal
   tangent map `fderiv ℝ ((π ∘ Y) ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p)`, then radial segment
   lifting on `ball y₀ ((3 / 2) * r₀)` yields a global continuous section `τ : ball y₀ ((3 / 2) * r₀) → K_cyl`
   whose image is clopen in connected `K_cyl`, proving `InjOn (π ∘ Y) K_cyl` (hence `InjOn (π ∘ Y) K`).
3. `cm1_thmIII24_barrier_graph_contradiction`: given any continuous barrier disk `Q` avoiding `Y '' U`
   carrying a 2-valued horizontal `AlmostFlatMultigraph` `(Ψ_d, u_d)` centered at `z₀`
   (`‖z₀ - y₀‖ < (16 / 10) * r₀`) over `(r₁, 15 * r₀)` (`r₁ < (2 / 10) * r₀`) whose sheet at an inner
   point `z_start` on the ray from `z₀` toward `0` lies strictly between `u₁ z_start` and `u₂ z_start`,
   1D IVT along `[z_start, w₁]`, `[z_start, w₂]`, and the connecting curve `γ ⊂ U ∩ B_{3 r₀}(0)`
   forces a crossing `Y (γ t*) ∈ Q '' ball 0 1`, contradiction!
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Function Filter MeasureTheory Metric Topology Manifold Bundle InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
  DifferentialGeometry.Topology
open scoped ContDiff Topology Manifold TwoAxisHelicoid.PlateauOperators RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ## 1. Local horizontal inverse and radial segment lifting -/

/-- Local horizontal inverse at any regular immersion point `p` with injective horizontal
derivative (mirrors `thinSlab_local_horiz_open_and_inv`). -/
theorem cm1_thmIII24_local_horiz_inv {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    {p : M}
    (hπ_inj : Function.Injective
      (fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y) ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p)))
    {S : Set M} (hS : IsOpen S) (hpS : p ∈ S) :
    ∃ r > 0, ∃ τ : ℂ → M,
      ContinuousOn τ (ball (spatialGraphProjection 0 1 (Y p)) r) ∧
      τ (spatialGraphProjection 0 1 (Y p)) = p ∧
      (∀ w ∈ ball (spatialGraphProjection 0 1 (Y p)) r,
        τ w ∈ S ∧ spatialGraphProjection 0 1 (Y (τ w)) = w) ∧
      LocallyInjectiveAt (fun m => spatialGraphProjection 0 1 (Y m)) p := by
  let c := chartAt ℂ p
  let z₀ := c p
  have hpc : p ∈ c.source := mem_chart_source ℂ p
  have hz₀ : z₀ ∈ c.target := c.map_source hpc
  let P : ℂ → ℂ := (spatialGraphProjection 0 1 ∘ Y) ∘ c.symm
  have hP_sm : ContDiffAt ℝ ∞ P z₀ :=
    (spatialGraphProjection 0 1).contDiff.contDiffAt.comp z₀ (regular p z₀ hz₀).1
  have hP_bij : Function.Bijective (fderiv ℝ P z₀) :=
    ⟨hπ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl
      (f := (fderiv ℝ P z₀).toLinearMap)).mp hπ_inj⟩
  let A : ℂ ≃L[ℝ] ℂ :=
    (LinearEquiv.ofBijective (fderiv ℝ P z₀).toLinearMap hP_bij).toContinuousLinearEquiv
  have hP_strict : HasStrictFDerivAt P A.toContinuousLinearMap z₀ :=
    hP_sm.hasStrictFDerivAt (by simp)
  let e := hP_strict.toOpenPartialHomeomorph P
  have hz₀_e : z₀ ∈ e.source := hP_strict.mem_toOpenPartialHomeomorph_source
  let V_src : Set ℂ := e.source ∩ (c.target ∩ c.symm ⁻¹' S)
  have hV_open : IsOpen V_src :=
    e.open_source.inter (c.continuousOn_symm.isOpen_inter_preimage c.open_target hS)
  have hz₀_V : z₀ ∈ V_src := ⟨hz₀_e, hz₀, by simpa [z₀, c.left_inv hpc] using hpS⟩
  let W : Set ℂ := e.target ∩ e.symm ⁻¹' V_src
  have hW_open : IsOpen W := e.continuousOn_symm.isOpen_inter_preimage e.open_target hV_open
  have hPz₀ : P z₀ = spatialGraphProjection 0 1 (Y p) :=
    congrArg (spatialGraphProjection 0 1 ∘ Y) (c.left_inv hpc)
  have hez₀ : e z₀ = spatialGraphProjection 0 1 (Y p) := hPz₀
  have hπp_W : spatialGraphProjection 0 1 (Y p) ∈ W := by
    refine ⟨hez₀ ▸ e.map_source hz₀_e, ?_⟩
    change e.symm (spatialGraphProjection 0 1 (Y p)) ∈ V_src
    rw [← hez₀, e.left_inv hz₀_e]; exact hz₀_V
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hW_open _ hπp_W
  let τ : ℂ → M := fun w => c.symm (e.symm w)
  have hτ_cont : ContinuousOn τ (ball (spatialGraphProjection 0 1 (Y p)) r) :=
    (c.continuousOn_symm.comp (e.continuousOn_symm.mono inter_subset_left) fun w hw => hw.2.2.1).mono hr_sub
  have hτ_p : τ (spatialGraphProjection 0 1 (Y p)) = p := by
    dsimp [τ]; rw [← hez₀, e.left_inv hz₀_e]; exact c.left_inv hpc
  have hτ_mem : ∀ w ∈ ball (spatialGraphProjection 0 1 (Y p)) r,
      τ w ∈ S ∧ spatialGraphProjection 0 1 (Y (τ w)) = w := fun w hw => by
    have hwW := hr_sub hw
    refine ⟨hwW.2.2.2, ?_⟩
    change P (e.symm w) = w
    exact e.right_inv hwW.1
  have hloc : LocallyInjectiveAt (fun m => spatialGraphProjection 0 1 (Y m)) p := by
    let O : Set M := c.source ∩ c ⁻¹' e.source
    have hO_open : IsOpen O := c.continuousOn.isOpen_inter_preimage c.open_source e.open_source
    refine ⟨O, hO_open.mem_nhds ⟨hpc, hz₀_e⟩, fun p₁ hp₁ p₂ hp₂ hEq => ?_⟩
    have hPeq : P (c p₁) = P (c p₂) := by
      dsimp only [P, Function.comp_apply]
      rw [c.left_inv hp₁.1, c.left_inv hp₂.1]; exact hEq
    have hce : c p₁ = c p₂ := e.injOn hp₁.2 hp₂.2 hPeq
    have := congrArg c.symm hce
    rwa [c.left_inv hp₁.1, c.left_inv hp₂.1] at this
  exact ⟨r, hr_pos, τ, hτ_cont, hτ_p, hτ_mem, hloc⟩

/-! ## 2. Slab confinement and `K ⊆ K_cyl` -/

/-- Under the hypotheses of `CM1TheoremIII24Statement` (`d₁ ≥ 8`, `0 < d₂ ≤ 1 / 10`), the bounding
graphs `u₁ < u₂` satisfy `|uᵢ w| < 7 * d₂ * r₀` on `ball y₀ (3 * r₀)`, and the between-graphs ball
component `K` lies inside `K_cyl := connectedComponentIn S q`. -/
theorem cm1_thmIII24_slab_and_component
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (embedded : IsClosedEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    {U : Set M} (hU_open : IsOpen U) {r₀ d₂ : ℝ} (hr₀ : 0 < r₀) (hd₂ : 0 < d₂) (hd₂_le : d₂ ≤ 1 / 10)
    {y₀ : ℂ} {σ₁ σ₂ : ℂ → M} {u₁ u₂ : ℂ → ℝ}
    (hσ₁_cont : ContinuousOn σ₁ (ball y₀ (3 * r₀)))
    (hσ₂_cont : ContinuousOn σ₂ (ball y₀ (3 * r₀)))
    (hσ_spec : ∀ w ∈ ball y₀ (3 * r₀),
      σ₁ w ∈ U ∧ σ₂ w ∈ U ∧
      Y (σ₁ w) = euclideanGraph u₁ w ∧ Y (σ₂ w) = euclideanGraph u₂ w ∧
      u₁ w < u₂ w ∧
      ContDiffAt ℝ ∞ u₁ w ∧ ContDiffAt ℝ ∞ u₂ w ∧
      ‖fderiv ℝ u₁ w‖ ≤ d₂ ∧ ‖fderiv ℝ u₂ w‖ ≤ d₂)
    (hmeet₁ : ∃ w₁ ∈ ball y₀ (3 * r₀),
      dist (coordinateToEuclidean (Y (σ₁ w₁))) (coordinateToEuclidean ![y₀.re, y₀.im, 0]) < d₂ * r₀)
    (hmeet₂ : ∃ w₂ ∈ ball y₀ (3 * r₀),
      dist (coordinateToEuclidean (Y (σ₂ w₂))) (coordinateToEuclidean ![y₀.re, y₀.im, 0]) < d₂ * r₀)
    {q : M} (hqU : q ∈ U)
    (hq_ball : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean ![y₀.re, y₀.im, 0]) < r₀)
    (hq_lo : u₁ (spatialGraphProjection 0 1 (Y q)) < Y q 2)
    (hq_hi : Y q 2 < u₂ (spatialGraphProjection 0 1 (Y q))) :
    let c₀ : 𝔼 := coordinateToEuclidean ![y₀.re, y₀.im, 0]
    let S : Set M := {p ∈ U | ‖spatialGraphProjection 0 1 (Y p) - y₀‖ < (3 / 2 : ℝ) * r₀ ∧
      u₁ (spatialGraphProjection 0 1 (Y p)) < Y p 2 ∧
      Y p 2 < u₂ (spatialGraphProjection 0 1 (Y p))}
    let K : Set M := connectedComponentIn (U ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball c₀ r₀) q
    let K_cyl : Set M := connectedComponentIn S q
    (∀ w ∈ ball y₀ (3 * r₀), |u₁ w| < 7 * d₂ * r₀ ∧ |u₂ w| < 7 * d₂ * r₀) ∧
    IsOpen S ∧
    K ⊆ K_cyl ∧
    (∀ p ∈ K_cyl, |Y p 2| < 7 * d₂ * r₀ ∧ dist (coordinateToEuclidean (Y p)) c₀ < 2 * r₀) := by
  intro c₀ S K K_cyl
  have instLC : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace ℂ M
  -- 1. Height bound `|uᵢ w| < 7 * d₂ * r₀` on `ball y₀ (3 * r₀)` via MVT
  have hbound_u : ∀ (σ : ℂ → M) (u : ℂ → ℝ),
      (∀ w ∈ ball y₀ (3 * r₀), Y (σ w) = euclideanGraph u w ∧ ContDiffAt ℝ ∞ u w ∧ ‖fderiv ℝ u w‖ ≤ d₂) →
      (∃ w₁ ∈ ball y₀ (3 * r₀), dist (coordinateToEuclidean (Y (σ w₁))) c₀ < d₂ * r₀) →
      ∀ w ∈ ball y₀ (3 * r₀), |u w| < 7 * d₂ * r₀ := by
    intro σ u hspec ⟨w₁, hw₁, hdist₁⟩ w hw
    have hu₁_abs : |u w₁| < d₂ * r₀ := by
      have hcoord : |u w₁| ≤ dist (coordinateToEuclidean (Y (σ w₁))) c₀ := by
        rw [dist_eq_norm, ← map_sub]
        have hsq : (Y (σ w₁) 2 - 0) ^ 2 ≤ ‖coordinateToEuclidean (Y (σ w₁) - ![y₀.re, y₀.im, 0])‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, coordinateToEuclidean_apply, EuclideanSpace.inner_toLp_toLp, star_trivial]
          simp only [dotProduct, Fin.sum_univ_three, Pi.sub_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
          nlinarith only [sq_nonneg (Y (σ w₁) 0 - y₀.re), sq_nonneg (Y (σ w₁) 1 - y₀.im)]
        have habs := abs_le_of_sq_le_sq hsq (norm_nonneg _)
        simpa [(hspec w₁ hw₁).1, euclideanGraph] using habs
      exact lt_of_le_of_lt hcoord hdist₁
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (f := u) (C := d₂) (s := ball y₀ (3 * r₀))
      (fun z hz => (hspec z hz).2.1.differentiableAt (by simp))
      (fun z hz => (hspec z hz).2.2) (convex_ball y₀ (3 * r₀)) hw₁ hw
    rw [Real.norm_eq_abs] at hmvt
    have hsep : ‖w - w₁‖ < 6 * r₀ := by
      have h1 : ‖w - y₀‖ < 3 * r₀ := by simpa [mem_ball, dist_eq_norm] using hw
      have h2 : ‖w₁ - y₀‖ < 3 * r₀ := by simpa [mem_ball, dist_eq_norm] using hw₁
      have htri := norm_sub_le (w - y₀) (w₁ - y₀)
      have heq : (w - y₀) - (w₁ - y₀) = w - w₁ := by ring
      rw [heq] at htri; linarith only [htri, h1, h2]
    have hmul : d₂ * ‖w - w₁‖ ≤ d₂ * (6 * r₀) := mul_le_mul_of_nonneg_left hsep.le hd₂.le
    have htri := abs_add_le (u w - u w₁) (u w₁)
    simp only [sub_add_cancel] at htri
    linarith only [htri, hmvt, hmul, hu₁_abs]
  have hu_bd : ∀ w ∈ ball y₀ (3 * r₀), |u₁ w| < 7 * d₂ * r₀ ∧ |u₂ w| < 7 * d₂ * r₀ := fun w hw =>
    ⟨hbound_u σ₁ u₁ (fun z hz => let h := hσ_spec z hz; ⟨h.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩) hmeet₁ w hw,
     hbound_u σ₂ u₂ (fun z hz => let h := hσ_spec z hz; ⟨h.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩) hmeet₂ w hw⟩
  -- 2. Openness of `S`
  have hπY_cont : Continuous (spatialGraphProjection 0 1 ∘ Y) :=
    (spatialGraphProjection 0 1).continuous.comp embedded.continuous
  have hY2_cont : Continuous (fun p : M => Y p 2) := (continuous_apply 2).comp embedded.continuous
  have hu₁_cont : ContinuousOn u₁ (ball y₀ (3 * r₀)) :=
    fun z hz => ((hσ_spec z hz).2.2.2.2.2.1.continuousAt).continuousWithinAt
  have hu₂_cont : ContinuousOn u₂ (ball y₀ (3 * r₀)) :=
    fun z hz => ((hσ_spec z hz).2.2.2.2.2.2.1.continuousAt).continuousWithinAt
  have hS_open : IsOpen S := by
    rw [isOpen_iff_forall_mem_open]
    intro p hp
    have hp_rad : spatialGraphProjection 0 1 (Y p) ∈ ball y₀ ((3 / 2 : ℝ) * r₀) := by
      simpa [mem_ball, dist_eq_norm] using hp.2.1
    have hp_rad3 : spatialGraphProjection 0 1 (Y p) ∈ ball y₀ (3 * r₀) :=
      ball_subset_ball (by linarith only [hr₀]) hp_rad
    have hu1_at : ContinuousAt (fun m => u₁ (spatialGraphProjection 0 1 (Y m))) p :=
      (hu₁_cont.continuousAt (isOpen_ball.mem_nhds hp_rad3)).comp (f := spatialGraphProjection 0 1 ∘ Y) hπY_cont.continuousAt
    have hu2_at : ContinuousAt (fun m => u₂ (spatialGraphProjection 0 1 (Y m))) p :=
      (hu₂_cont.continuousAt (isOpen_ball.mem_nhds hp_rad3)).comp (f := spatialGraphProjection 0 1 ∘ Y) hπY_cont.continuousAt
    have hO1 : {m : M | u₁ (spatialGraphProjection 0 1 (Y m)) < Y m 2} ∈ 𝓝 p :=
      (isOpen_lt continuous_fst continuous_snd).mem_nhds (show (u₁ (spatialGraphProjection 0 1 (Y p)), Y p 2) ∈ _ from hp.2.2.1)
        |> (hu1_at.prodMk hY2_cont.continuousAt).preimage_mem_nhds
    have hO2 : {m : M | Y m 2 < u₂ (spatialGraphProjection 0 1 (Y m))} ∈ 𝓝 p :=
      (isOpen_lt continuous_fst continuous_snd).mem_nhds (show (Y p 2, u₂ (spatialGraphProjection 0 1 (Y p))) ∈ _ from hp.2.2.2)
        |> (hY2_cont.continuousAt.prodMk hu2_at).preimage_mem_nhds
    have hnhds : S ∈ 𝓝 p :=
      Filter.mem_of_superset
        (Filter.inter_mem (Filter.inter_mem (hU_open.mem_nhds hp.1)
          (hπY_cont.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hp_rad)))
          (Filter.inter_mem hO1 hO2))
        (fun m hm => ⟨hm.1.1, by simpa [mem_ball, dist_eq_norm] using hm.1.2, hm.2.1, hm.2.2⟩)
    obtain ⟨O, hO_sub, hO_open, hpO⟩ := _root_.mem_nhds_iff.mp hnhds
    exact ⟨O, hO_sub, hO_open, hpO⟩
  -- 3. `K ⊆ S` (hence `K ⊆ K_cyl`) because `Σ₁, Σ₂` are open in `M` and closed in `U ∩ B_{r₀}(c₀)`
  have hS1_open : IsOpen (σ₁ '' ball y₀ (3 * r₀)) :=
    thinSlab_smooth_graph_image_isOpen embedded regular hσ₁_cont
      (fun w hw => ⟨(hσ_spec w hw).2.2.1, (hσ_spec w hw).2.2.2.2.2.1⟩)
  have hS2_open : IsOpen (σ₂ '' ball y₀ (3 * r₀)) :=
    thinSlab_smooth_graph_image_isOpen embedded regular hσ₂_cont
      (fun w hw => ⟨(hσ_spec w hw).2.2.2.1, (hσ_spec w hw).2.2.2.2.2.2.1⟩)
  have hproj_lt : ∀ p : M, dist (coordinateToEuclidean (Y p)) c₀ < r₀ →
      ‖spatialGraphProjection 0 1 (Y p) - y₀‖ < r₀ := fun p hp => by
    have hle : ‖spatialGraphProjection 0 1 (Y p) - y₀‖ ≤ dist (coordinateToEuclidean (Y p)) c₀ := by
      have h1 := horizontal_complex_projection_norm_le (Y p - ![y₀.re, y₀.im, 0])
      have heq : spatialGraphProjection 0 1 (Y p - ![y₀.re, y₀.im, 0]) = spatialGraphProjection 0 1 (Y p) - y₀ := by
        rw [map_sub]; rfl
      rw [heq, map_sub] at h1
      simpa [c₀, dist_eq_norm] using h1
    exact lt_of_le_of_lt hle hp
  have hq_in_B : q ∈ U ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball c₀ r₀ := ⟨hqU, by simpa [c₀, mem_ball] using hq_ball⟩
  have hK_sub_B : K ⊆ U ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball c₀ r₀ := connectedComponentIn_subset _ _
  have hK_conn : IsPreconnected K := isPreconnected_connectedComponentIn
  have hK_sub_S : K ⊆ S := by
    -- `K ∩ {u₁ < Y 2 < u₂}` is nonempty, open in `K`, and its complement in `K` is also open in `K`
    -- because `Y p 2 = uᵢ (π (Y p))` forces `p = σᵢ (π (Y p)) ∈ Σᵢ` (open in `M`)!
    have hK_disj1 : ∀ p ∈ K, Y p 2 ≠ u₁ (spatialGraphProjection 0 1 (Y p)) := by
      intro p hp heq
      have hpB := hK_sub_B hp
      have hw : spatialGraphProjection 0 1 (Y p) ∈ ball y₀ (3 * r₀) := by
        rw [mem_ball, dist_eq_norm]; exact (hproj_lt p (mem_ball.mp hpB.2)).trans (by linarith only [hr₀])
      have hYp_eq : Y p = Y (σ₁ (spatialGraphProjection 0 1 (Y p))) := by
        rw [(hσ_spec _ hw).2.2.1]; ext j; fin_cases j
        · simp [euclideanGraph, spatialGraphProjection, Complex.equivRealProdCLM_symm_apply]
        · simp [euclideanGraph, spatialGraphProjection, Complex.equivRealProdCLM_symm_apply]
        · simpa [euclideanGraph] using heq
      have hp_eq : p = σ₁ (spatialGraphProjection 0 1 (Y p)) := embedded.injective hYp_eq
      have hU_set_open : IsOpen (σ₁ '' ball y₀ (3 * r₀)) := hS1_open
      have hV_set_open : IsOpen ((U ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball c₀ r₀) \ (σ₁ '' ball y₀ (3 * r₀))) := by
        rw [isOpen_iff_forall_mem_open]
        intro x hx
        have hxw : spatialGraphProjection 0 1 (Y x) ∈ ball y₀ (3 * r₀) := by
          rw [mem_ball, dist_eq_norm]; exact (hproj_lt x (mem_ball.mp hx.1.2)).trans (by linarith only [hr₀])
        have hne_val : Y x 2 ≠ u₁ (spatialGraphProjection 0 1 (Y x)) := fun heq_x => by
          have hYx : Y x = Y (σ₁ (spatialGraphProjection 0 1 (Y x))) := by
            rw [(hσ_spec _ hxw).2.2.1]; ext j; fin_cases j
            · simp [euclideanGraph, spatialGraphProjection, Complex.equivRealProdCLM_symm_apply]
            · simp [euclideanGraph, spatialGraphProjection, Complex.equivRealProdCLM_symm_apply]
            · simpa [euclideanGraph] using heq_x
          exact hx.2 ⟨_, hxw, (embedded.injective hYx).symm⟩
        have hB_open : IsOpen (U ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball c₀ r₀) :=
          hU_open.inter (isOpen_ball.preimage (coordinateToEuclidean.continuous.comp embedded.continuous))
        have hu1_at : ContinuousAt (fun m => u₁ (spatialGraphProjection 0 1 (Y m))) x :=
          (hu₁_cont.continuousAt (isOpen_ball.mem_nhds hxw)).comp (f := spatialGraphProjection 0 1 ∘ Y) hπY_cont.continuousAt
        have hne_nhds : {m : M | Y m 2 ≠ u₁ (spatialGraphProjection 0 1 (Y m))} ∈ 𝓝 x :=
          (isClosed_diagonal.isOpen_compl.mem_nhds (show (Y x 2, u₁ (spatialGraphProjection 0 1 (Y x))) ∈ (diagonal ℝ)ᶜ from hne_val))
            |> (hY2_cont.continuousAt.prodMk hu1_at).preimage_mem_nhds
        obtain ⟨O, hO_sub, hO_open, hxO⟩ :=
          _root_.mem_nhds_iff.mp (Filter.inter_mem (hB_open.mem_nhds hx.1) hne_nhds)
        refine ⟨O, fun m hm => ⟨(hO_sub hm).1, ?_⟩, hO_open, hxO⟩
        rintro ⟨w, hw_b, rfl⟩
        have hπ_w : spatialGraphProjection 0 1 (Y (σ₁ w)) = w := by
          rw [(hσ_spec w hw_b).2.2.1]; apply Complex.ext <;>
            simp [spatialGraphProjection, euclideanGraph, Complex.equivRealProdCLM_symm_apply]
        have h2_w : Y (σ₁ w) 2 = u₁ w := by rw [(hσ_spec w hw_b).2.2.1]; rfl
        exact (hO_sub hm).2 (by rw [hπ_w, h2_w])
      have hq_not1 : q ∉ σ₁ '' ball y₀ (3 * r₀) := by
        rintro ⟨w, hw_b, hqw⟩
        have hπ_w : spatialGraphProjection 0 1 (Y q) = w := by
          rw [← hqw, (hσ_spec w hw_b).2.2.1]; apply Complex.ext <;>
            simp [spatialGraphProjection, euclideanGraph, Complex.equivRealProdCLM_symm_apply]
        have h2_w : Y q 2 = u₁ w := by rw [← hqw, (hσ_spec w hw_b).2.2.1]; rfl
        rw [hπ_w] at hq_lo; linarith only [hq_lo, h2_w]
      obtain ⟨m, hmK, hm1, hm2⟩ := hK_conn _ _ hU_set_open hV_set_open
        (fun x hx => by by_cases h : x ∈ σ₁ '' ball y₀ (3 * r₀); exact Or.inl h; exact Or.inr ⟨hK_sub_B hx, h⟩)
        ⟨p, hp, ⟨_, hw, hp_eq.symm⟩⟩ ⟨q, mem_connectedComponentIn hq_in_B, ⟨hq_in_B, hq_not1⟩⟩
      exact hm2.2 hm1
    have hK_disj2 : ∀ p ∈ K, Y p 2 ≠ u₂ (spatialGraphProjection 0 1 (Y p)) := by
      intro p hp heq
      have hpB := hK_sub_B hp
      have hw : spatialGraphProjection 0 1 (Y p) ∈ ball y₀ (3 * r₀) := by
        rw [mem_ball, dist_eq_norm]; exact (hproj_lt p (mem_ball.mp hpB.2)).trans (by linarith only [hr₀])
      have hYp_eq : Y p = Y (σ₂ (spatialGraphProjection 0 1 (Y p))) := by
        rw [(hσ_spec _ hw).2.2.2.1]; ext j; fin_cases j
        · simp [euclideanGraph, spatialGraphProjection, Complex.equivRealProdCLM_symm_apply]
        · simp [euclideanGraph, spatialGraphProjection, Complex.equivRealProdCLM_symm_apply]
        · simpa [euclideanGraph] using heq
      have hp_eq : p = σ₂ (spatialGraphProjection 0 1 (Y p)) := embedded.injective hYp_eq
      have hV_set_open : IsOpen ((U ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball c₀ r₀) \ (σ₂ '' ball y₀ (3 * r₀))) := by
        rw [isOpen_iff_forall_mem_open]
        intro x hx
        have hxw : spatialGraphProjection 0 1 (Y x) ∈ ball y₀ (3 * r₀) := by
          rw [mem_ball, dist_eq_norm]; exact (hproj_lt x (mem_ball.mp hx.1.2)).trans (by linarith only [hr₀])
        have hne_val : Y x 2 ≠ u₂ (spatialGraphProjection 0 1 (Y x)) := fun heq_x => by
          have hYx : Y x = Y (σ₂ (spatialGraphProjection 0 1 (Y x))) := by
            rw [(hσ_spec _ hxw).2.2.2.1]; ext j; fin_cases j
            · simp [euclideanGraph, spatialGraphProjection, Complex.equivRealProdCLM_symm_apply]
            · simp [euclideanGraph, spatialGraphProjection, Complex.equivRealProdCLM_symm_apply]
            · simpa [euclideanGraph] using heq_x
          exact hx.2 ⟨_, hxw, (embedded.injective hYx).symm⟩
        have hB_open : IsOpen (U ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball c₀ r₀) :=
          hU_open.inter (isOpen_ball.preimage (coordinateToEuclidean.continuous.comp embedded.continuous))
        have hu2_at : ContinuousAt (fun m => u₂ (spatialGraphProjection 0 1 (Y m))) x :=
          (hu₂_cont.continuousAt (isOpen_ball.mem_nhds hxw)).comp (f := spatialGraphProjection 0 1 ∘ Y) hπY_cont.continuousAt
        have hne_nhds : {m : M | Y m 2 ≠ u₂ (spatialGraphProjection 0 1 (Y m))} ∈ 𝓝 x :=
          (isClosed_diagonal.isOpen_compl.mem_nhds (show (Y x 2, u₂ (spatialGraphProjection 0 1 (Y x))) ∈ (diagonal ℝ)ᶜ from hne_val))
            |> (hY2_cont.continuousAt.prodMk hu2_at).preimage_mem_nhds
        obtain ⟨O, hO_sub, hO_open, hxO⟩ :=
          _root_.mem_nhds_iff.mp (Filter.inter_mem (hB_open.mem_nhds hx.1) hne_nhds)
        refine ⟨O, fun m hm => ⟨(hO_sub hm).1, ?_⟩, hO_open, hxO⟩
        rintro ⟨w, hw_b, rfl⟩
        have hπ_w : spatialGraphProjection 0 1 (Y (σ₂ w)) = w := by
          rw [(hσ_spec w hw_b).2.2.2.1]; apply Complex.ext <;>
            simp [spatialGraphProjection, euclideanGraph, Complex.equivRealProdCLM_symm_apply]
        have h2_w : Y (σ₂ w) 2 = u₂ w := by rw [(hσ_spec w hw_b).2.2.2.1]; rfl
        exact (hO_sub hm).2 (by rw [hπ_w, h2_w])
      have hq_not2 : q ∉ σ₂ '' ball y₀ (3 * r₀) := by
        rintro ⟨w, hw_b, hqw⟩
        have hπ_w : spatialGraphProjection 0 1 (Y q) = w := by
          rw [← hqw, (hσ_spec w hw_b).2.2.2.1]; apply Complex.ext <;>
            simp [spatialGraphProjection, euclideanGraph, Complex.equivRealProdCLM_symm_apply]
        have h2_w : Y q 2 = u₂ w := by rw [← hqw, (hσ_spec w hw_b).2.2.2.1]; rfl
        rw [hπ_w] at hq_hi; linarith only [hq_hi, h2_w]
      obtain ⟨m, hmK, hm1, hm2⟩ := hK_conn _ _ hS2_open hV_set_open
        (fun x hx => by by_cases h : x ∈ σ₂ '' ball y₀ (3 * r₀); exact Or.inl h; exact Or.inr ⟨hK_sub_B hx, h⟩)
        ⟨p, hp, ⟨_, hw, hp_eq.symm⟩⟩ ⟨q, mem_connectedComponentIn hq_in_B, ⟨hq_in_B, hq_not2⟩⟩
      exact hm2.2 hm1
    -- Now use intermediate value on connected `K` for `f₁(p) = Y p 2 - u₁ (π (Y p))` and `f₂(p) = u₂ (π (Y p)) - Y p 2`!
    have hK_cont_f1 : ContinuousOn (fun p => Y p 2 - u₁ (spatialGraphProjection 0 1 (Y p))) K := fun p hp => by
      have hw : spatialGraphProjection 0 1 (Y p) ∈ ball y₀ (3 * r₀) := by
        rw [mem_ball, dist_eq_norm]; exact (hproj_lt p (mem_ball.mp (hK_sub_B hp).2)).trans (by linarith only [hr₀])
      exact (hY2_cont.continuousAt.sub ((hu₁_cont.continuousAt (isOpen_ball.mem_nhds hw)).comp (f := spatialGraphProjection 0 1 ∘ Y) hπY_cont.continuousAt)).continuousWithinAt
    have hK_cont_f2 : ContinuousOn (fun p => u₂ (spatialGraphProjection 0 1 (Y p)) - Y p 2) K := fun p hp => by
      have hw : spatialGraphProjection 0 1 (Y p) ∈ ball y₀ (3 * r₀) := by
        rw [mem_ball, dist_eq_norm]; exact (hproj_lt p (mem_ball.mp (hK_sub_B hp).2)).trans (by linarith only [hr₀])
      exact (((hu₂_cont.continuousAt (isOpen_ball.mem_nhds hw)).comp (f := spatialGraphProjection 0 1 ∘ Y) hπY_cont.continuousAt).sub hY2_cont.continuousAt).continuousWithinAt
    intro p hp
    have hpB := hK_sub_B hp
    refine ⟨hpB.1, (hproj_lt p (mem_ball.mp hpB.2)).trans (by linarith only [hr₀]), ?_, ?_⟩
    · by_contra hle; push Not at hle
      have h0 : (0 : ℝ) ∈ (fun m => Y m 2 - u₁ (spatialGraphProjection 0 1 (Y m))) '' K :=
        (hK_conn.image _ hK_cont_f1).Icc_subset (mem_image_of_mem _ hp)
          (mem_image_of_mem _ (mem_connectedComponentIn hq_in_B)) ⟨by linarith only [hle], by linarith only [hq_lo]⟩
      obtain ⟨m, hmK, hm0⟩ := h0
      exact hK_disj1 m hmK (by linarith only [hm0])
    · by_contra hle; push Not at hle
      have h0 : (0 : ℝ) ∈ (fun m => u₂ (spatialGraphProjection 0 1 (Y m)) - Y m 2) '' K :=
        (hK_conn.image _ hK_cont_f2).Icc_subset (mem_image_of_mem _ hp)
          (mem_image_of_mem _ (mem_connectedComponentIn hq_in_B)) ⟨by linarith only [hle], by linarith only [hq_hi]⟩
      obtain ⟨m, hmK, hm0⟩ := h0
      exact hK_disj2 m hmK (by linarith only [hm0])
  have hK_sub_Kcyl : K ⊆ K_cyl :=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hq_in_B) hK_sub_S
  -- 4. Slab height and ball radius on `K_cyl`
  have hKcyl_bd : ∀ p ∈ K_cyl, |Y p 2| < 7 * d₂ * r₀ ∧ dist (coordinateToEuclidean (Y p)) c₀ < 2 * r₀ := by
    intro p hp
    have hpS : p ∈ S := connectedComponentIn_subset S q hp
    have hw3 : spatialGraphProjection 0 1 (Y p) ∈ ball y₀ (3 * r₀) := by
      rw [mem_ball, dist_eq_norm]; linarith only [hpS.2.1, hr₀]
    obtain ⟨hb1, hb2⟩ := hu_bd _ hw3
    have hht : |Y p 2| < 7 * d₂ * r₀ := abs_lt.mpr
      ⟨(abs_lt.mp hb1).1.trans hpS.2.2.1, hpS.2.2.2.trans (abs_lt.mp hb2).2⟩
    have hnorm := physical_norm_le_radius_add_height (Y p - ![y₀.re, y₀.im, 0])
    have hrad : catenoidSpatialRadius (Y p - ![y₀.re, y₀.im, 0]) = ‖spatialGraphProjection 0 1 (Y p) - y₀‖ := by
      change ‖spatialGraphProjection 0 1 (Y p - ![y₀.re, y₀.im, 0])‖ = _
      rw [map_sub]; rfl
    have h2eq : (Y p - ![y₀.re, y₀.im, 0]) 2 = Y p 2 := by simp
    have hdist_eq : dist (coordinateToEuclidean (Y p)) c₀ = ‖coordinateToEuclidean (Y p - ![y₀.re, y₀.im, 0])‖ := by
      rw [dist_eq_norm, ← map_sub]
    rw [hdist_eq]; rw [hrad, h2eq] at hnorm
    have h7 : 7 * d₂ * r₀ ≤ (7 / 10 : ℝ) * r₀ := by nlinarith only [hd₂_le, hr₀]
    -- Wait: `(3 / 2) + 7 / 10 = 2.2`, use Pythagoras `√((3/2)^2 + (7/10)^2) = √(2.74) < 2`!
    have hdist_sq : dist (coordinateToEuclidean (Y p)) c₀ ^ 2 =
        ‖spatialGraphProjection 0 1 (Y p) - y₀‖ ^ 2 + Y p 2 ^ 2 := by
      dsimp only [c₀]
      rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, ← map_sub, coordinateToEuclidean_apply,
        EuclideanSpace.inner_toLp_toLp, star_trivial, Complex.sq_norm, Complex.normSq_apply]
      have hre : (spatialGraphProjection 0 1 (Y p)).re = Y p 0 := by
        simp [spatialGraphProjection, Complex.equivRealProdCLM_symm_apply]
      have him : (spatialGraphProjection 0 1 (Y p)).im = Y p 1 := by
        simp [spatialGraphProjection, Complex.equivRealProdCLM_symm_apply]
      simp only [dotProduct, Fin.sum_univ_three, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Complex.sub_re, Complex.sub_im,
        hre, him, sub_zero]
      ring
    have hsq_lt : dist (coordinateToEuclidean (Y p)) c₀ ^ 2 < (2 * r₀) ^ 2 := by
      rw [hdist_sq]
      have h1 : ‖spatialGraphProjection 0 1 (Y p) - y₀‖ ^ 2 < ((3 / 2 : ℝ) * r₀) ^ 2 :=
        sq_lt_sq' (by linarith only [norm_nonneg (spatialGraphProjection 0 1 (Y p) - y₀), hr₀]) hpS.2.1
      have h2 : Y p 2 ^ 2 < ((7 / 10 : ℝ) * r₀) ^ 2 :=
        sq_lt_sq.mpr (by rw [abs_of_pos (by linarith only [hr₀] : (0 : ℝ) < (7 / 10 : ℝ) * r₀)]; exact hht.trans_le h7)
      nlinarith only [h1, h2, hr₀]
    refine ⟨hht, ?_⟩
    rw [← hdist_eq]
    nlinarith only [hsq_lt, dist_nonneg (x := coordinateToEuclidean (Y p)) (y := c₀), hr₀]
  exact ⟨hu_bd, hS_open, hK_sub_Kcyl, hKcyl_bd⟩

/-! ## 3. Non-verticality on `K_cyl` implies `InjOn (π ∘ Y) K_cyl` (radial segment lifting) -/

/-- Unique continuation of lifts parametrized over an arbitrary preconnected domain `S ⊆ E`
with projection `proj : N → Z`. -/
private lemma cm1_thmIII24_lift_eqOn_param {N E Z : Type*} [TopologicalSpace N] [T2Space N]
    [TopologicalSpace E] {proj : N → Z} {S : Set E} (connected : IsPreconnected S)
    {φ₁ φ₂ : E → N} (continuous₁ : ContinuousOn φ₁ S) (continuous₂ : ContinuousOn φ₂ S)
    (same : ∀ u ∈ S, proj (φ₁ u) = proj (φ₂ u))
    (injective : ∀ u ∈ S, LocallyInjectiveAt proj (φ₁ u)) {u₀ : E} (h₀ : u₀ ∈ S)
    (agree : φ₁ u₀ = φ₂ u₀) : EqOn φ₁ φ₂ S := by
  have instPre : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp connected
  let f₁ : S → N := fun u => φ₁ u
  let f₂ : S → N := fun u => φ₂ u
  have c₁ : Continuous f₁ := continuousOn_iff_continuous_domRestrict.mp continuous₁
  have c₂ : Continuous f₂ := continuousOn_iff_continuous_domRestrict.mp continuous₂
  let T : Set S := {u | f₁ u = f₂ u}
  have closed : IsClosed T := isClosed_eq c₁ c₂
  have opened : IsOpen T := by
    rw [isOpen_iff_mem_nhds]
    intro u hu
    obtain ⟨O, hO, inj⟩ := injective u u.2
    have near₁ : ∀ᶠ w in 𝓝 u, f₁ w ∈ O := c₁.continuousAt.eventually_mem hO
    have hO' : O ∈ 𝓝 (f₂ u) := by
      have equal : f₁ u = f₂ u := hu
      rw [← equal]; exact hO
    have near₂ : ∀ᶠ w in 𝓝 u, f₂ w ∈ O := c₂.continuousAt.eventually_mem hO'
    filter_upwards [near₁, near₂] with w h₁ h₂
    exact inj h₁ h₂ (same w w.2)
  have whole : T = univ := IsClopen.eq_univ ⟨closed, opened⟩ ⟨⟨u₀, h₀⟩, agree⟩
  intro u hu
  have member : (⟨u, hu⟩ : S) ∈ T := by rw [whole]; trivial
  exact member

/-- **Non-verticality implies injectivity**: if every point `p ∈ K_cyl` has an injective horizontal
tangent derivative, then `π ∘ Y : K_cyl → ball y₀ ((3 / 2) * r₀)` is a proper local homeomorphism
from a connected space onto a convex ball, hence injective (`InjOn (π ∘ Y) K_cyl`). -/
theorem cm1_thmIII24_nonvertical_implies_inj
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (embedded : IsClosedEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    {U : Set M} (hU_open : IsOpen U) (hU_comp : IsCompact (closure U))
    {d₁ d₂ r₀ : ℝ} (hd₁ : 8 ≤ d₁) (hd₂ : 0 < d₂) (hd₂_le : d₂ ≤ 1 / 10) (hr₀ : 0 < r₀)
    {y₀ : ℂ} (hy₀ : ‖y₀‖ = 5 * r₀)
    (hU_fr : ∀ p ∈ frontier U, d₁ * r₀ ≤ dist (coordinateToEuclidean (Y p)) 0)
    {σ₁ σ₂ : ℂ → M} {u₁ u₂ : ℂ → ℝ}
    (hσ₁_cont : ContinuousOn σ₁ (ball y₀ (3 * r₀)))
    (hσ₂_cont : ContinuousOn σ₂ (ball y₀ (3 * r₀)))
    (hσ_spec : ∀ w ∈ ball y₀ (3 * r₀),
      σ₁ w ∈ U ∧ σ₂ w ∈ U ∧
      Y (σ₁ w) = euclideanGraph u₁ w ∧ Y (σ₂ w) = euclideanGraph u₂ w ∧
      u₁ w < u₂ w ∧
      ContDiffAt ℝ ∞ u₁ w ∧ ContDiffAt ℝ ∞ u₂ w ∧
      ‖fderiv ℝ u₁ w‖ ≤ d₂ ∧ ‖fderiv ℝ u₂ w‖ ≤ d₂)
    (hmeet₁ : ∃ w₁ ∈ ball y₀ (3 * r₀),
      dist (coordinateToEuclidean (Y (σ₁ w₁))) (coordinateToEuclidean ![y₀.re, y₀.im, 0]) < d₂ * r₀)
    (hmeet₂ : ∃ w₂ ∈ ball y₀ (3 * r₀),
      dist (coordinateToEuclidean (Y (σ₂ w₂))) (coordinateToEuclidean ![y₀.re, y₀.im, 0]) < d₂ * r₀)
    {q : M} (hqU : q ∈ U)
    (hq_ball : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean ![y₀.re, y₀.im, 0]) < r₀)
    (hq_lo : u₁ (spatialGraphProjection 0 1 (Y q)) < Y q 2)
    (hq_hi : Y q 2 < u₂ (spatialGraphProjection 0 1 (Y q)))
    (hnonvert :
      let S : Set M := {p ∈ U | ‖spatialGraphProjection 0 1 (Y p) - y₀‖ < (3 / 2 : ℝ) * r₀ ∧
        u₁ (spatialGraphProjection 0 1 (Y p)) < Y p 2 ∧
        Y p 2 < u₂ (spatialGraphProjection 0 1 (Y p))}
      ∀ p ∈ connectedComponentIn S q, Function.Injective
        (fderiv ℝ ((spatialGraphProjection 0 1 ∘ Y) ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p))) :
    let S : Set M := {p ∈ U | ‖spatialGraphProjection 0 1 (Y p) - y₀‖ < (3 / 2 : ℝ) * r₀ ∧
      u₁ (spatialGraphProjection 0 1 (Y p)) < Y p 2 ∧
      Y p 2 < u₂ (spatialGraphProjection 0 1 (Y p))}
    InjOn (spatialGraphProjection 0 1 ∘ Y) (connectedComponentIn S q) := by
  classical
  intro S
  have instLC : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace ℂ M
  have instFC : FirstCountableTopology M := embedded.isEmbedding.firstCountableTopology
  obtain ⟨hu_bd, hS_open, hK_sub_Kcyl, hKcyl_bd⟩ :=
    cm1_thmIII24_slab_and_component embedded regular hU_open hr₀ hd₂ hd₂_le hσ₁_cont hσ₂_cont
      hσ_spec hmeet₁ hmeet₂ hqU hq_ball hq_lo hq_hi
  set K_cyl : Set M := connectedComponentIn S q
  have hKcyl_open : IsOpen K_cyl := hS_open.connectedComponentIn
  have hKcyl_conn : IsPreconnected K_cyl := isPreconnected_connectedComponentIn
  have hq_in_K : q ∈ K_cyl := hK_sub_Kcyl (mem_connectedComponentIn ⟨hqU, by simpa [mem_ball] using hq_ball⟩)
  let πY : M → ℂ := spatialGraphProjection 0 1 ∘ Y
  have hπY_cont : Continuous πY := (spatialGraphProjection 0 1).continuous.comp embedded.continuous
  have hY2_cont : Continuous (fun p : M => Y p 2) := (continuous_apply 2).comp embedded.continuous
  have hS1_open : IsOpen (σ₁ '' ball y₀ (3 * r₀)) :=
    thinSlab_smooth_graph_image_isOpen embedded regular hσ₁_cont
      (fun w hw => ⟨(hσ_spec w hw).2.2.1, (hσ_spec w hw).2.2.2.2.2.1⟩)
  have hS2_open : IsOpen (σ₂ '' ball y₀ (3 * r₀)) :=
    thinSlab_smooth_graph_image_isOpen embedded regular hσ₂_cont
      (fun w hw => ⟨(hσ_spec w hw).2.2.2.1, (hσ_spec w hw).2.2.2.2.2.2.1⟩)
  -- 1. Properness: for any compact `C ⊆ ball y₀ ((3 / 2) * r₀)`, `{p ∈ K_cyl | πY p ∈ C}` is compact!
  have hproper : ∀ C : Set ℂ, IsCompact C → C ⊆ ball y₀ ((3 / 2 : ℝ) * r₀) →
      IsCompact (K_cyl ∩ πY ⁻¹' C) := by
    intro C hC_comp hC_sub
    have hsub_clU : K_cyl ∩ πY ⁻¹' C ⊆ closure U :=
      fun p hp => subset_closure (connectedComponentIn_subset S q hp.1).1
    refine hU_comp.of_isClosed_subset ?_ hsub_clU
    rw [← isSeqClosed_iff_isClosed]
    intro seq p hseq hlim
    have hp_clU : p ∈ closure U := isClosed_closure.mem_of_tendsto hlim (Filter.Eventually.of_forall fun n => hsub_clU (hseq n))
    have hπ_lim : Tendsto (fun n => πY (seq n)) atTop (𝓝 (πY p)) := (hπY_cont.tendsto p).comp hlim
    have hp_C : πY p ∈ C := hC_comp.isClosed.mem_of_tendsto hπ_lim (Filter.Eventually.of_forall fun n => (hseq n).2)
    have hp_rad : ‖πY p - y₀‖ < (3 / 2 : ℝ) * r₀ := by simpa [mem_ball, dist_eq_norm] using hC_sub hp_C
    have hp_rad3 : πY p ∈ ball y₀ (3 * r₀) := by rw [mem_ball, dist_eq_norm]; linarith only [hp_rad, hr₀]
    have hp_ht : |Y p 2| ≤ 7 * d₂ * r₀ := by
      have h2_lim : Tendsto (fun n => |Y (seq n) 2|) atTop (𝓝 |Y p 2|) :=
        (continuous_abs.comp hY2_cont |>.tendsto p).comp hlim
      exact le_of_tendsto h2_lim (Filter.Eventually.of_forall fun n => (hKcyl_bd _ (hseq n).1).1.le)
    have hpU : p ∈ U := by
      by_contra hp_notU
      have hp_fr : p ∈ frontier U := ⟨hp_clU, by rw [hU_open.interior_eq]; exact hp_notU⟩
      have hfar := hU_fr p hp_fr
      have hnorm := physical_norm_le_radius_add_height (Y p)
      have hrad0 : catenoidSpatialRadius (Y p) = ‖πY p‖ := rfl
      have hπ_le : ‖πY p‖ < (13 / 2 : ℝ) * r₀ := by
        have htri := norm_add_le (πY p - y₀) y₀; simp only [sub_add_cancel] at htri
        rw [hy₀] at htri; linarith only [htri, hp_rad]
      have hdist0 : dist (coordinateToEuclidean (Y p)) 0 < 8 * r₀ := by
        rw [dist_zero_right]; rw [hrad0] at hnorm
        have h7 : 7 * d₂ * r₀ ≤ (7 / 10 : ℝ) * r₀ := by nlinarith only [hd₂_le, hr₀]
        linarith only [hnorm, hπ_le, hp_ht, h7, hr₀]
      have hd1r : 8 * r₀ ≤ d₁ * r₀ := mul_le_mul_of_nonneg_right hd₁ hr₀.le
      linarith only [hfar, hdist0, hd1r]
    have hu1_at : ContinuousAt (fun m => u₁ (πY m)) p :=
      ((hσ_spec _ hp_rad3).2.2.2.2.2.1.continuousAt).comp hπY_cont.continuousAt
    have hu2_at : ContinuousAt (fun m => u₂ (πY m)) p :=
      ((hσ_spec _ hp_rad3).2.2.2.2.2.2.1.continuousAt).comp hπY_cont.continuousAt
    have hp_ge1 : u₁ (πY p) ≤ Y p 2 :=
      le_of_tendsto_of_tendsto ((hu1_at.tendsto).comp hlim) ((hY2_cont.tendsto p).comp hlim)
        (Filter.Eventually.of_forall fun n => (connectedComponentIn_subset S q (hseq n).1).2.2.1.le)
    have hp_le2 : Y p 2 ≤ u₂ (πY p) :=
      le_of_tendsto_of_tendsto ((hY2_cont.tendsto p).comp hlim) ((hu2_at.tendsto).comp hlim)
        (Filter.Eventually.of_forall fun n => (connectedComponentIn_subset S q (hseq n).1).2.2.2.le)
    have hp_gt1 : u₁ (πY p) < Y p 2 := by
      refine lt_of_le_of_ne hp_ge1 fun heq => ?_
      have hYp : Y p = Y (σ₁ (πY p)) := by
        rw [(hσ_spec _ hp_rad3).2.2.1]; ext j; fin_cases j
        · simp [πY, euclideanGraph, spatialGraphProjection, Complex.equivRealProdCLM_symm_apply]
        · simp [πY, euclideanGraph, spatialGraphProjection, Complex.equivRealProdCLM_symm_apply]
        · simpa [euclideanGraph] using heq.symm
      have hp_mem1 : p ∈ σ₁ '' ball y₀ (3 * r₀) := ⟨πY p, hp_rad3, (embedded.injective hYp).symm⟩
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim (hS1_open.mem_nhds hp_mem1))
      obtain ⟨w, hwb, hseqN⟩ := hN N le_rfl
      have hlo := (connectedComponentIn_subset S q (hseq N).1).2.2.1
      have hπN : πY (seq N) = w := by
        rw [← hseqN]; change spatialGraphProjection 0 1 (Y (σ₁ w)) = w
        rw [(hσ_spec w hwb).2.2.1]; apply Complex.ext <;>
          simp [spatialGraphProjection, euclideanGraph, Complex.equivRealProdCLM_symm_apply]
      have h2N : Y (seq N) 2 = u₁ w := by rw [← hseqN, (hσ_spec w hwb).2.2.1]; rfl
      change u₁ (πY (seq N)) < Y (seq N) 2 at hlo
      rw [hπN, h2N] at hlo; exact lt_irrefl _ hlo
    have hp_lt2 : Y p 2 < u₂ (πY p) := by
      refine lt_of_le_of_ne hp_le2 fun heq => ?_
      have hYp : Y p = Y (σ₂ (πY p)) := by
        rw [(hσ_spec _ hp_rad3).2.2.2.1]; ext j; fin_cases j
        · simp [πY, euclideanGraph, spatialGraphProjection, Complex.equivRealProdCLM_symm_apply]
        · simp [πY, euclideanGraph, spatialGraphProjection, Complex.equivRealProdCLM_symm_apply]
        · simpa [euclideanGraph] using heq
      have hp_mem2 : p ∈ σ₂ '' ball y₀ (3 * r₀) := ⟨πY p, hp_rad3, (embedded.injective hYp).symm⟩
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim (hS2_open.mem_nhds hp_mem2))
      obtain ⟨w, hwb, hseqN⟩ := hN N le_rfl
      have hhi := (connectedComponentIn_subset S q (hseq N).1).2.2.2
      have hπN : πY (seq N) = w := by
        rw [← hseqN]; change spatialGraphProjection 0 1 (Y (σ₂ w)) = w
        rw [(hσ_spec w hwb).2.2.2.1]; apply Complex.ext <;>
          simp [spatialGraphProjection, euclideanGraph, Complex.equivRealProdCLM_symm_apply]
      have h2N : Y (seq N) 2 = u₂ w := by rw [← hseqN, (hσ_spec w hwb).2.2.2.1]; rfl
      change Y (seq N) 2 < u₂ (πY (seq N)) at hhi
      rw [hπN, h2N] at hhi; exact lt_irrefl _ hhi
    have hpS : p ∈ S := ⟨hpU, hp_rad, hp_gt1, hp_lt2⟩
    -- Connected component `K_cyl` is closed in `S` (since `S` is open in locally connected `M`)!
    have hpK : p ∈ K_cyl := by
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim ((hS_open.connectedComponentIn (x := p)).mem_nhds
        (mem_connectedComponentIn hpS)))
      have hseqN_in_p : seq N ∈ connectedComponentIn S p := hN N le_rfl
      have heq_cc : connectedComponentIn S p = K_cyl := by
        have h1 : connectedComponentIn S p = connectedComponentIn S (seq N) :=
          connectedComponentIn_eq hseqN_in_p
        have h2 : K_cyl = connectedComponentIn S (seq N) :=
          connectedComponentIn_eq (hseq N).1
        exact h1.trans h2.symm
      rw [← heq_cc]; exact mem_connectedComponentIn hpS
    exact ⟨hpK, hp_C⟩
  -- 2. Local inverse choice at every `p ∈ K_cyl`
  have hloc_inv : ∀ p ∈ K_cyl, ∃ r > 0, ∃ τ : ℂ → M,
      ContinuousOn τ (ball (πY p) r) ∧ τ (πY p) = p ∧
      (∀ w ∈ ball (πY p) r, τ w ∈ K_cyl ∧ πY (τ w) = w) ∧
      LocallyInjectiveAt πY p := fun p hp =>
    cm1_thmIII24_local_horiz_inv regular (hnonvert p hp) hKcyl_open hp
  -- 3. Unique radial lifting along `α w t = (1 - t) • πY q + t • w` for every `w ∈ ball y₀ ((3 / 2) * r₀)`
  let w₀ : ℂ := πY q
  have hw₀_B : w₀ ∈ ball y₀ ((3 / 2 : ℝ) * r₀) := by
    simpa [w₀, πY, mem_ball, dist_eq_norm] using (connectedComponentIn_subset S q hq_in_K).2.1
  let α : ℂ → ℝ → ℂ := fun w t => ((1 - t : ℝ) : ℂ) * w₀ + (t : ℂ) * w
  have hα_cont : ∀ w : ℂ, Continuous (α w) := fun w =>
    ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul continuous_const).add
      (Complex.continuous_ofReal.mul continuous_const)
  have hα_mem : ∀ w ∈ ball y₀ ((3 / 2 : ℝ) * r₀), ∀ t ∈ Icc (0 : ℝ) 1, α w t ∈ ball y₀ ((3 / 2 : ℝ) * r₀) := by
    intro w hw t ht
    have hseg : α w t = (1 - t) • w₀ + t • w := by simp [α, Complex.real_smul]
    rw [hseg]
    exact (convex_ball y₀ ((3 / 2 : ℝ) * r₀)) hw₀_B hw (by linarith only [ht.2]) ht.1 (by ring)
  have hlift_uniq : ∀ (w : ℂ) {t : ℝ} (ht : 0 ≤ t) {φ₁ φ₂ : ℝ → M},
      ContinuousOn φ₁ (Icc 0 t) → ContinuousOn φ₂ (Icc 0 t) →
      φ₁ 0 = q → φ₂ 0 = q →
      (∀ s ∈ Icc 0 t, φ₁ s ∈ K_cyl ∧ πY (φ₁ s) = α w s) →
      (∀ s ∈ Icc 0 t, φ₂ s ∈ K_cyl ∧ πY (φ₂ s) = α w s) →
      EqOn φ₁ φ₂ (Icc 0 t) := by
    intro w t ht φ₁ φ₂ hc1 hc2 h01 h02 hm1 hm2
    exact cm1_thmIII24_lift_eqOn_param (convex_Icc 0 t).isPreconnected hc1 hc2
      (fun s hs => by rw [(hm1 s hs).2, (hm2 s hs).2])
      (fun s hs => (hloc_inv (φ₁ s) (hm1 s hs).1).choose_spec.2.choose_spec.2.2.2)
      (⟨le_rfl, ht⟩ : (0 : ℝ) ∈ Icc 0 t) (h01.trans h02.symm)
  have hlift_exists : ∀ w ∈ ball y₀ ((3 / 2 : ℝ) * r₀),
      ∃ φ : ℝ → M, ContinuousOn φ (Icc 0 1) ∧ φ 0 = q ∧
        ∀ s ∈ Icc 0 1, φ s ∈ K_cyl ∧ πY (φ s) = α w s := by
    intro w hw
    let GoodT : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | ∃ φ : ℝ → M, ContinuousOn φ (Icc 0 t) ∧ φ 0 = q ∧
      ∀ s ∈ Icc 0 t, φ s ∈ K_cyl ∧ πY (φ s) = α w s}
    have h0_good : (0 : ℝ) ∈ GoodT := ⟨⟨le_rfl, zero_le_one⟩, fun _ => q, continuousOn_const, rfl,
      fun s hs => by
        have hs0 : s = 0 := le_antisymm hs.2 hs.1
        rw [hs0]; exact ⟨hq_in_K, by simp [α, w₀]⟩⟩
    have hbdd : BddAbove GoodT := ⟨1, fun _ ht => ht.1.2⟩
    set t_sup := sSup GoodT
    have ht_sup_mem : t_sup ∈ Icc (0 : ℝ) 1 := ⟨le_csSup hbdd h0_good, csSup_le ⟨0, h0_good⟩ fun _ ht => ht.1.2⟩
    -- Prove `t_sup ∈ GoodT`!
    have ht_sup_good : t_sup ∈ GoodT := by
      by_cases h0eq : t_sup = 0
      · rwa [h0eq]
      have ht_pos : 0 < t_sup := lt_of_le_of_ne ht_sup_mem.1 (Ne.symm h0eq)
      -- For every `s ∈ Ico 0 t_sup`, pick a `t ∈ GoodT` with `s ≤ t` and define `ψ s`!
      have hex_above : ∀ s ∈ Ico (0 : ℝ) t_sup, ∃ t ∈ GoodT, s < t := fun s hs => by
        obtain ⟨t, htG, hst⟩ := exists_lt_of_lt_csSup ⟨0, h0_good⟩ hs.2
        exact ⟨t, htG, hst⟩
      let ψ : ℝ → M := fun s =>
        if hs : s ∈ Ico (0 : ℝ) t_sup then
          (hex_above s hs).choose_spec.1.2.choose s
        else q
      have hψ_agrees : ∀ t ∈ GoodT, ∀ φ : ℝ → M,
          ContinuousOn φ (Icc 0 t) → φ 0 = q → (∀ s ∈ Icc 0 t, φ s ∈ K_cyl ∧ πY (φ s) = α w s) →
          ∀ s ∈ Icc 0 t, s < t_sup → ψ s = φ s := by
        intro t htG φ hφc hφ0 hφm s hs hlt
        have hsIco : s ∈ Ico (0 : ℝ) t_sup := ⟨hs.1, hlt⟩
        have hψ_val : ψ s = (hex_above s hsIco).choose_spec.1.2.choose s := by
          dsimp only [ψ]; rw [dite_eq_left_of_eq_true (eq_true hsIco)]
        rw [hψ_val]
        set t' := (hex_above s hsIco).choose
        have ht'G := (hex_above s hsIco).choose_spec.1
        have hst' := (hex_above s hsIco).choose_spec.2
        set φ' := ht'G.2.choose
        have hφ' := ht'G.2.choose_spec
        set m_t := min t t'
        have hmt0 : 0 ≤ m_t := le_min htG.1.1 ht'G.1.1
        have hs_m : s ∈ Icc 0 m_t := ⟨hs.1, le_min hs.2 hst'.le⟩
        exact hlift_uniq w hmt0 (hφ'.1.mono (Icc_subset_Icc_right (min_le_right _ _)))
          (hφc.mono (Icc_subset_Icc_right (min_le_left _ _))) hφ'.2.1 hφ0
          (fun u hu => hφ'.2.2 u ⟨hu.1, hu.2.trans (min_le_right _ _)⟩)
          (fun u hu => hφm u ⟨hu.1, hu.2.trans (min_le_left _ _)⟩) hs_m
      have hψ_props : ∀ s ∈ Ico (0 : ℝ) t_sup, ψ s ∈ K_cyl ∧ πY (ψ s) = α w s := fun s hs => by
        have hψ_val : ψ s = (hex_above s hs).choose_spec.1.2.choose s := by
          dsimp only [ψ]; rw [dite_eq_left_of_eq_true (eq_true hs)]
        rw [hψ_val]
        exact (hex_above s hs).choose_spec.1.2.choose_spec.2.2 s ⟨hs.1, (hex_above s hs).choose_spec.2.le⟩
      have hψ_cont : ContinuousOn ψ (Ico 0 t_sup) := fun s hs => by
        obtain ⟨t, htG, hst⟩ := hex_above s hs
        obtain ⟨φ, hφc, hφ0, hφm⟩ := htG.2
        have hlt_min : s < min t t_sup := lt_min hst hs.2
        have hmem_nhds : Ico 0 t_sup ∩ Iio (min t t_sup) ∈ 𝓝[Ico 0 t_sup] s :=
          inter_mem_nhdsWithin _ (Iio_mem_nhds hlt_min)
        have heq_ev : ψ =ᶠ[𝓝[Ico 0 t_sup] s] φ :=
          Filter.eventually_of_mem hmem_nhds fun u hu =>
            hψ_agrees t htG φ hφc hφ0 hφm u ⟨hu.1.1, (lt_of_lt_of_le hu.2 (min_le_left _ _)).le⟩ hu.1.2
        have hφ_c : ContinuousWithinAt φ (Ico 0 t_sup) s :=
          (hφc s ⟨hs.1, hst.le⟩).mono_of_mem_nhdsWithin (Filter.mem_of_superset hmem_nhds fun u hu =>
            ⟨hu.1.1, (lt_of_lt_of_le hu.2 (min_le_left _ _)).le⟩)
        exact hφ_c.congr_of_eventuallyEq heq_ev (hψ_agrees t htG φ hφc hφ0 hφm s ⟨hs.1, hst.le⟩ hs.2)
      -- Take sequence `s_n = t_sup * (1 - 1 / (n + 2))` in `Ico 0 t_sup` converging to `t_sup`
      let s_seq : ℕ → ℝ := fun n => t_sup * (1 - 1 / ((n : ℝ) + 2))
      have hs_in : ∀ n, s_seq n ∈ Ico (0 : ℝ) t_sup := fun n => by
        have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith only [(Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))]
        have hdiv_pos : 0 < 1 / ((n : ℝ) + 2) := by positivity
        have hdiv_le : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := by rw [one_div_le_one_div (by positivity) (by norm_num)]; linarith only [hn]
        dsimp only [s_seq]; exact ⟨by nlinarith only [ht_pos, hdiv_le], by nlinarith only [ht_pos, hdiv_pos]⟩
      have hs_lim : Tendsto s_seq atTop (𝓝 t_sup) := by
        have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have h2 := (tendsto_const_nhds (x := t_sup)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub h1)
        simpa [s_seq] using h2
      -- Compactness of `K_cyl ∩ πY ⁻¹' (α w '' Icc 0 1)` yields a cluster point `p_end ∈ K_cyl`!
      have hC_comp : IsCompact (α w '' Icc 0 1) := isCompact_Icc.image (hα_cont w)
      have hC_sub : α w '' Icc 0 1 ⊆ ball y₀ ((3 / 2 : ℝ) * r₀) := by
        rintro _ ⟨s, hs, rfl⟩; exact hα_mem w hw s hs
      have hcomp_K := hproper _ hC_comp hC_sub
      obtain ⟨p_end, hp_end_mem, φ_sub, hφ_mono, hφ_lim⟩ :=
        hcomp_K.tendsto_subseq fun n => ⟨(hψ_props (s_seq n) (hs_in n)).1,
          ⟨s_seq n, ⟨(hs_in n).1, (hs_in n).2.le.trans ht_sup_mem.2⟩, (hψ_props (s_seq n) (hs_in n)).2.symm⟩⟩
      have hπ_end : πY p_end = α w t_sup := by
        have h1 : Tendsto (fun n => πY (ψ (s_seq (φ_sub n)))) atTop (𝓝 (πY p_end)) :=
          (hπY_cont.tendsto p_end).comp hφ_lim
        have h2 : Tendsto (fun n => α w (s_seq (φ_sub n))) atTop (𝓝 (α w t_sup)) :=
          ((hα_cont w).tendsto t_sup).comp (hs_lim.comp hφ_mono.tendsto_atTop)
        have heq : (fun n => πY (ψ (s_seq (φ_sub n)))) = fun n => α w (s_seq (φ_sub n)) :=
          funext fun n => (hψ_props _ (hs_in _)).2
        rw [heq] at h1; exact tendsto_nhds_unique h1 h2
      obtain ⟨r_e, hr_e_pos, τ_e, hτ_cont, hτ_p, hτ_mem, hloc_e⟩ := hloc_inv p_end hp_end_mem.1
      obtain ⟨O_e, hOe_nhds, hOe_inj⟩ := hloc_e
      have hτ_at : ContinuousAt (fun s => τ_e (α w s)) t_sup :=
        (hτ_cont.continuousAt (isOpen_ball.mem_nhds (by rw [hπ_end]; exact mem_ball_self hr_e_pos))).comp
          ((hα_cont w).continuousAt)
      have hτ_val : τ_e (α w t_sup) = p_end := by rw [← hπ_end, hτ_p]
      have hnear_nhds : {s : ℝ | α w s ∈ ball (πY p_end) r_e ∧ τ_e (α w s) ∈ O_e} ∈ 𝓝 t_sup :=
        Filter.inter_mem
          (((hα_cont w).continuousAt).preimage_mem_nhds (isOpen_ball.mem_nhds (by rw [hπ_end]; exact mem_ball_self hr_e_pos)))
          (hτ_at.preimage_mem_nhds (hτ_val.symm ▸ hOe_nhds))
      obtain ⟨δ_e, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hnear_nhds
      have hev_sub : ∀ᶠ n in atTop, s_seq (φ_sub n) ∈ ball t_sup δ_e ∧ ψ (s_seq (φ_sub n)) ∈ O_e :=
        ((hs_lim.comp hφ_mono.tendsto_atTop).eventually (isOpen_ball.mem_nhds (mem_ball_self hδ_pos))).and
          (hφ_lim.eventually hOe_nhds)
      obtain ⟨n₀, hn₀_ball, hn₀_O⟩ := hev_sub.exists
      set s₀ := s_seq (φ_sub n₀)
      have hs₀_lt : s₀ < t_sup := (hs_in (φ_sub n₀)).2
      have hs₀_ge : 0 ≤ s₀ := (hs_in (φ_sub n₀)).1
      have hψ_s₀_eq : ψ s₀ = τ_e (α w s₀) :=
        hOe_inj hn₀_O (hδ_sub hn₀_ball).2 (by rw [(hψ_props s₀ (hs_in _)).2, (hτ_mem _ (hδ_sub hn₀_ball).1).2])
      -- On `Ico s₀ t_sup`, `ψ` and `τ_e ∘ α w` agree by unique continuation!
      have hIco_sub : Icc s₀ t_sup ⊆ ball t_sup δ_e := fun s hs => by
        rw [mem_ball, Real.dist_eq]; have h1 : |s₀ - t_sup| < δ_e := by simpa [mem_ball, Real.dist_eq] using hn₀_ball
        rw [abs_of_neg (by linarith only [hs₀_lt])] at h1
        rw [abs_of_nonpos (by linarith only [hs.2])]; linarith only [h1, hs.1]
      have hψ_eq_τ : EqOn ψ (fun s => τ_e (α w s)) (Ico s₀ t_sup) :=
        cm1_thmIII24_lift_eqOn_param (convex_Ico s₀ t_sup).isPreconnected
          (hψ_cont.mono (Ico_subset_Ico_left hs₀_ge))
          (hτ_cont.comp (hα_cont w).continuousOn fun s hs => (hδ_sub (hIco_sub ⟨hs.1, hs.2.le⟩)).1)
          (fun s hs => by rw [(hψ_props s ⟨hs₀_ge.trans hs.1, hs.2⟩).2, (hτ_mem _ (hδ_sub (hIco_sub ⟨hs.1, hs.2.le⟩)).1).2])
          (fun s hs => (hloc_inv (ψ s) (hψ_props s ⟨hs₀_ge.trans hs.1, hs.2⟩).1).choose_spec.2.choose_spec.2.2.2)
          (⟨le_rfl, hs₀_lt⟩ : s₀ ∈ Ico s₀ t_sup) hψ_s₀_eq
      -- Extend `ψ` to `Icc 0 t_sup` by setting `φ_end t_sup = p_end`!
      let φ_end : ℝ → M := fun s => if s < t_sup then ψ s else p_end
      have hφ_end_cont : ContinuousOn φ_end (Icc 0 t_sup) := by
        intro s hs
        by_cases hlt : s < t_sup
        · have hev : φ_end =ᶠ[𝓝[Icc 0 t_sup] s] ψ :=
            Filter.eventually_of_mem (inter_mem_nhdsWithin _ (Iio_mem_nhds hlt)) fun u hu => by
              dsimp only [φ_end]; rw [ite_eq_left_iff.mpr fun h => absurd (show u < t_sup from hu.2) h]
          exact ((hψ_cont s ⟨hs.1, hlt⟩).mono_of_mem_nhdsWithin
            (Filter.mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds hlt)) fun u hu => ⟨hu.1.1, hu.2⟩)).congr_of_eventuallyEq
            hev (by dsimp only [φ_end]; rw [ite_eq_left_iff.mpr fun h => absurd hlt h])
        · have hseq_eq : s = t_sup := le_antisymm hs.2 (not_lt.mp hlt)
          subst hseq_eq
          have hev : φ_end =ᶠ[𝓝[Icc 0 t_sup] t_sup] fun u => τ_e (α w u) :=
            Filter.eventually_of_mem (inter_mem_nhdsWithin _ (Ioi_mem_nhds hs₀_lt)) fun u hu => by
              dsimp only [φ_end]
              by_cases hu_lt : u < t_sup
              · rw [ite_eq_left_iff.mpr fun h => absurd hu_lt h]; exact hψ_eq_τ ⟨hu.2.le, hu_lt⟩
              · rw [ite_eq_right_iff.mpr fun h => absurd h hu_lt]
                have hu_eq : u = t_sup := le_antisymm hu.1.2 (not_lt.mp hu_lt)
                rw [hu_eq, hτ_val]
          exact (hτ_at.continuousWithinAt).congr_of_eventuallyEq hev
            (by dsimp only [φ_end]; rw [ite_eq_right_iff.mpr fun h => absurd h (lt_irrefl t_sup), hτ_val])
      refine ⟨ht_sup_mem, φ_end, hφ_end_cont, (by
        dsimp only [φ_end]; rw [ite_eq_left_iff.mpr fun h => absurd ht_pos h]
        exact hψ_agrees 0 h0_good (fun _ => q) continuousOn_const rfl
          (fun s hs => by have hs0 : s = 0 := le_antisymm hs.2 hs.1; rw [hs0]; exact ⟨hq_in_K, by simp [α, w₀]⟩)
          0 ⟨le_rfl, le_rfl⟩ ht_pos), ?_⟩
      intro s hs
      dsimp only [φ_end]
      by_cases hlt : s < t_sup
      · rw [ite_eq_left_iff.mpr fun h => absurd hlt h]; exact hψ_props s ⟨hs.1, hlt⟩
      · rw [ite_eq_right_iff.mpr fun h => absurd h hlt]
        have hs_eq : s = t_sup := le_antisymm hs.2 (not_lt.mp hlt)
        rw [hs_eq]; exact ⟨hp_end_mem.1, hπ_end⟩
    -- Prove `t_sup = 1` (otherwise extend slightly past `t_sup`!)
    have ht_sup_one : t_sup = 1 := by
      by_contra hne1
      have ht_lt1 : t_sup < 1 := lt_of_le_of_ne ht_sup_mem.2 hne1
      obtain ⟨φ, hφc, hφ0, hφm⟩ := ht_sup_good.2
      obtain ⟨r_e, hr_e_pos, τ_e, hτ_cont, hτ_p, hτ_mem, _⟩ := hloc_inv (φ t_sup) (hφm t_sup ⟨ht_sup_mem.1, le_rfl⟩).1
      have hα_at : ContinuousAt (α w) t_sup := (hα_cont w).continuousAt
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp
        (hα_at.preimage_mem_nhds (isOpen_ball.mem_nhds (by rw [← (hφm t_sup ⟨ht_sup_mem.1, le_rfl⟩).2]; exact mem_ball_self hr_e_pos)))
      set t_new := min 1 (t_sup + δ / 2)
      have ht_new_gt : t_sup < t_new := lt_min ht_lt1 (by linarith only [hδ_pos])
      have ht_new_mem : t_new ∈ Icc (0 : ℝ) 1 := ⟨ht_sup_mem.1.trans ht_new_gt.le, min_le_left _ _⟩
      let φ_new : ℝ → M := fun s => if s ≤ t_sup then φ s else τ_e (α w s)
      have hIcc_ball : ∀ s ∈ Icc t_sup t_new, α w s ∈ ball (πY (φ t_sup)) r_e := fun s hs =>
        hδ_sub (by rw [mem_ball, Real.dist_eq, abs_of_nonneg (by linarith only [hs.1])]
                   have : t_new ≤ t_sup + δ / 2 := min_le_right _ _; linarith only [hs.2, this, hδ_pos])
      have hφ_new_cont : ContinuousOn φ_new (Icc 0 t_new) := by
        have h1 : ContinuousOn φ_new (Icc 0 t_sup) :=
          hφc.congr fun s hs => by dsimp only [φ_new]; rw [ite_eq_left_iff.mpr fun h => absurd hs.2 h]
        have h2 : ContinuousOn φ_new (Icc t_sup t_new) :=
          (hτ_cont.comp (hα_cont w).continuousOn hIcc_ball).congr fun s hs => by
            dsimp only [φ_new]
            by_cases hle : s ≤ t_sup
            · rw [ite_eq_left_iff.mpr fun h => absurd hle h]
              have heq : s = t_sup := le_antisymm hle hs.1
              change φ s = τ_e (α w s)
              rw [heq, ← (hφm t_sup ⟨ht_sup_mem.1, le_rfl⟩).2, hτ_p]
            · rw [ite_eq_right_iff.mpr fun h => absurd h hle]; rfl
        have hcov : Icc 0 t_new = Icc 0 t_sup ∪ Icc t_sup t_new :=
          (Icc_union_Icc_eq_Icc ht_sup_mem.1 ht_new_gt.le).symm
        rw [hcov]
        exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
      have ht_new_good : t_new ∈ GoodT := ⟨ht_new_mem, φ_new, hφ_new_cont,
        (by dsimp only [φ_new]; rw [ite_eq_left_iff.mpr fun h => absurd ht_sup_mem.1 h]; exact hφ0),
        fun s hs => by
          dsimp only [φ_new]
          by_cases hle : s ≤ t_sup
          · rw [ite_eq_left_iff.mpr fun h => absurd hle h]; exact hφm s ⟨hs.1, hle⟩
          · rw [ite_eq_right_iff.mpr fun h => absurd h hle]; exact hτ_mem _ (hIcc_ball s ⟨le_of_not_ge hle, hs.2⟩)⟩
      exact not_lt_of_ge (le_csSup hbdd ht_new_good) ht_new_gt
    rw [ht_sup_one] at ht_sup_good; exact ht_sup_good.2
  -- 4. Define global section `τ_glob : ball y₀ ((3 / 2) * r₀) → K_cyl` and prove it agrees locally with `τ_p`!
  let τ_glob : ℂ → M := fun w => if hw : w ∈ ball y₀ ((3 / 2 : ℝ) * r₀) then (hlift_exists w hw).choose 1 else q
  have hτ_glob_eq : ∀ w ∈ ball y₀ ((3 / 2 : ℝ) * r₀), ∀ φ : ℝ → M,
      ContinuousOn φ (Icc 0 1) → φ 0 = q → (∀ s ∈ Icc 0 1, φ s ∈ K_cyl ∧ πY (φ s) = α w s) →
      τ_glob w = φ 1 := fun w hw φ hφc hφ0 hφm => by
    have hval : τ_glob w = (hlift_exists w hw).choose 1 := by
      dsimp only [τ_glob]; rw [dite_eq_left_of_eq_true (eq_true hw)]
    rw [hval]
    exact hlift_uniq w zero_le_one (hlift_exists w hw).choose_spec.1 hφc
      (hlift_exists w hw).choose_spec.2.1 hφ0 (hlift_exists w hw).choose_spec.2.2 hφm ⟨zero_le_one, le_rfl⟩
  have hτ_glob_props : ∀ w ∈ ball y₀ ((3 / 2 : ℝ) * r₀), τ_glob w ∈ K_cyl ∧ πY (τ_glob w) = w := fun w hw => by
    have hval : τ_glob w = (hlift_exists w hw).choose 1 := by
      dsimp only [τ_glob]; rw [dite_eq_left_of_eq_true (eq_true hw)]
    rw [hval]
    have h1 := (hlift_exists w hw).choose_spec.2.2 1 ⟨zero_le_one, le_rfl⟩
    simpa [α] using h1
  have hτ_glob_w₀ : τ_glob w₀ = q :=
    hτ_glob_eq w₀ hw₀_B (fun _ => q) continuousOn_const rfl
      (fun s _ => ⟨hq_in_K, by simp [α]; ring⟩)
  -- Local agreement & continuity of `τ_glob`: cover compact `[0, 1]` by finitely many local-inverse balls!
  have hτ_glob_local : ∀ w ∈ ball y₀ ((3 / 2 : ℝ) * r₀),
      ∃ δ > 0, ball w δ ⊆ ball y₀ ((3 / 2 : ℝ) * r₀) ∧
        ∃ τ_loc : ℂ → M, ContinuousOn τ_loc (ball w δ) ∧
          (∀ w' ∈ ball w δ, τ_glob w' = τ_loc w') := by
    intro w hw
    obtain ⟨φ, hφc, hφ0, hφm⟩ := hlift_exists w hw
    -- For each `t ∈ [0, 1]`, get `r_t > 0`, `τ_t` on `ball (α w t) r_t`, and an open interval `ball t η_t`
    have hcov_pt : ∀ t ∈ Icc (0 : ℝ) 1, ∃ η > 0, ∃ r_t > 0, ∃ τ_t : ℂ → M,
        ContinuousOn τ_t (ball (α w t) r_t) ∧ τ_t (α w t) = φ t ∧
        (∀ z ∈ ball (α w t) r_t, τ_t z ∈ K_cyl ∧ πY (τ_t z) = z) ∧
        (∀ s ∈ Icc 0 1, |s - t| < η → α w s ∈ ball (α w t) (r_t / 2) ∧ φ s = τ_t (α w s)) := by
      intro t ht
      obtain ⟨r_t, hr_pos, τ_t, hτc, hτp, hτm, hloc⟩ := hloc_inv (φ t) (hφm t ht).1
      rw [(hφm t ht).2] at hτc hτp hτm
      obtain ⟨O_t, hOt_nhds, hOt_inj⟩ := hloc
      have hτ_at : ContinuousAt (fun s => τ_t (α w s)) t :=
        (hτc.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr_pos))).comp (hα_cont w).continuousAt
      have hnhds : {s : ℝ | α w s ∈ ball (α w t) (r_t / 2) ∧ τ_t (α w s) ∈ O_t} ∈ 𝓝 t :=
        Filter.inter_mem
          (((hα_cont w).continuousAt).preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self (half_pos hr_pos))))
          (hτ_at.preimage_mem_nhds (hτp.symm ▸ hOt_nhds))
      have hφ_nhds : φ ⁻¹' O_t ∈ 𝓝[Icc 0 1] t := (hφc t ht).preimage_mem_nhdsWithin hOt_nhds
      obtain ⟨η₁, hη₁_pos, hη₁_sub⟩ := Metric.mem_nhds_iff.mp hnhds
      obtain ⟨η₂, hη₂_pos, hη₂_sub⟩ := Metric.mem_nhdsWithin_iff.mp hφ_nhds
      refine ⟨min η₁ η₂, lt_min hη₁_pos hη₂_pos, r_t, hr_pos, τ_t, hτc, hτp, hτm, fun s hs hst => ?_⟩
      have hs1 : s ∈ ball t η₁ := by rw [mem_ball, Real.dist_eq]; exact lt_of_lt_of_le hst (min_le_left _ _)
      have hs2 : s ∈ ball t η₂ := by rw [mem_ball, Real.dist_eq]; exact lt_of_lt_of_le hst (min_le_right _ _)
      have h1 := hη₁_sub hs1
      have h2 := hη₂_sub ⟨hs2, hs⟩
      refine ⟨h1.1, hOt_inj h2 h1.2 ?_⟩
      rw [(hφm s hs).2, (hτm _ (ball_subset_ball (by linarith only [hr_pos]) h1.1)).2]
    -- Uniform Lebesgue number `η_u > 0` for the open cover of compact `Icc 0 1`!
    obtain ⟨η_u, hη_pos, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_Icc
      (c := fun (t : Icc (0 : ℝ) 1) => ball t.1 (hcov_pt t.1 t.2).choose)
      (fun _ => isOpen_ball)
      (fun t ht => mem_iUnion.mpr ⟨⟨t, ht⟩, mem_ball_self (hcov_pt t ht).choose_spec.1⟩)
    -- Choose `N : ℕ` with `1 / N < η_u / 2`, partition `[0, 1]` into `N` equal subintervals `[j/N, (j+1)/N]`!
    obtain ⟨N, hN_gt⟩ := exists_nat_gt (2 / η_u)
    have hN_pos : 0 < N := by
      by_contra h0; push Not at h0; have hN0 : N = 0 := Nat.le_zero.mp h0
      rw [hN0, Nat.cast_zero] at hN_gt; linarith only [hN_gt, div_pos (by norm_num : (0 : ℝ) < 2) hη_pos]
    have hN_real : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
    have hstep_lt : (1 : ℝ) / (N : ℝ) < η_u / 2 := by
      rw [div_lt_div_iff₀ hN_real (by norm_num)]; have := (div_lt_iff₀ hη_pos).mp hN_gt; nlinarith only [this]
    -- For each `j : Fin N`, extract opaque `(t_p j, r_p j, τ_p j)` covering `[j/N, (j+1)/N]` (zero nested `.choose`!)
    have hpiece_exists : ∀ j : Fin N, ∃ (t_j : ℝ) (r_j : ℝ) (τ_j : ℂ → M),
        0 < r_j ∧
        ContinuousOn τ_j (ball (α w t_j) r_j) ∧
        (∀ z ∈ ball (α w t_j) r_j, τ_j z ∈ K_cyl ∧ πY (τ_j z) = z) ∧
        (∀ s ∈ Icc ((j.1 : ℝ) / (N : ℝ)) (((j.1 + 1 : ℕ) : ℝ) / (N : ℝ)),
          α w s ∈ ball (α w t_j) (r_j / 2) ∧ φ s = τ_j (α w s)) := by
      intro j
      have hmid_in : ((j.1 : ℝ) / (N : ℝ)) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (Nat.cast_nonneg _) hN_real.le, (div_le_one hN_real).mpr (by exact_mod_cast j.2.le)⟩
      obtain ⟨t_j, ht_sub⟩ := hleb _ hmid_in
      have hspec := (hcov_pt t_j.1 t_j.2).choose_spec
      obtain ⟨r_j, hr_pos, τ_j, hτc, _, hτm, hnear⟩ := hspec.2
      refine ⟨t_j.1, r_j, τ_j, hr_pos, hτc, hτm, fun s hs => ?_⟩
      have hs01 : s ∈ Icc (0 : ℝ) 1 :=
        ⟨(div_nonneg (Nat.cast_nonneg _) hN_real.le).trans hs.1,
          hs.2.trans ((div_le_one hN_real).mpr (by exact_mod_cast j.2))⟩
      have hs_ball : s ∈ ball t_j.1 (hcov_pt t_j.1 t_j.2).choose := ht_sub (by
        rw [mem_ball, Real.dist_eq, abs_of_nonneg (by linarith only [hs.1])]
        have hdiff : ((j.1 + 1 : ℕ) : ℝ) / (N : ℝ) - (j.1 : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by push_cast; ring
        linarith only [hs.2, hdiff, hstep_lt, hη_pos])
      exact hnear s hs01 (by simpa [mem_ball, Real.dist_eq] using hs_ball)
    choose t_p r_p τ_p hrp_pos hτp_cont hτp_mem hτp_near using hpiece_exists
    -- Minimum half-radius `δ_min` over all `j : Fin N` and distance to `∂(ball y₀ ((3 / 2) * r₀))`!
    obtain ⟨δ_B, hδB_pos, hδB_sub⟩ := Metric.isOpen_iff.mp isOpen_ball w hw
    have hfin_nonempty : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN_pos⟩, Finset.mem_univ _⟩
    set δ_grid : ℝ := (Finset.univ : Finset (Fin N)).inf' hfin_nonempty fun j => r_p j / 2
    have hδgrid_pos : 0 < δ_grid := (Finset.lt_inf'_iff _).mpr fun j _ => half_pos (hrp_pos j)
    set δ := min δ_B δ_grid
    have hδ_pos : 0 < δ := lt_min hδB_pos hδgrid_pos
    have hδ_sub : ball w δ ⊆ ball y₀ ((3 / 2 : ℝ) * r₀) :=
      (ball_subset_ball (min_le_left _ _)).trans hδB_sub
    have hδ_le_half : ∀ j : Fin N, δ ≤ r_p j / 2 := fun j =>
      (min_le_right _ _).trans (Finset.inf'_le (f := fun i => r_p i / 2) (Finset.mem_univ j))
    -- Take the last piece `j_last = ⟨N - 1, ...⟩`!
    let j_last : Fin N := ⟨N - 1, Nat.sub_lt hN_pos Nat.one_pos⟩
    have h1_in_last : (1 : ℝ) ∈ Icc ((j_last.1 : ℝ) / (N : ℝ)) (((j_last.1 + 1 : ℕ) : ℝ) / (N : ℝ)) := by
      have hcast : ((j_last.1 + 1 : ℕ) : ℝ) = (N : ℝ) := by
        dsimp only [j_last]; exact_mod_cast Nat.sub_add_cancel hN_pos
      rw [hcast, div_self hN_real.ne']
      exact ⟨(div_le_one hN_real).mpr (by exact_mod_cast Nat.sub_le N 1), le_rfl⟩
    have hball_w_in_last : ball w δ ⊆ ball (α w (t_p j_last)) (r_p j_last) := fun w' hw' => by
      have h1 := (hτp_near j_last 1 h1_in_last).1
      have hα1 : α w 1 = w := by simp [α]
      rw [hα1] at h1
      have hle := hδ_le_half j_last
      rw [mem_ball, dist_eq_norm] at h1 hw' ⊢
      have htri := norm_add_le (w' - w) (w - α w (t_p j_last))
      rw [sub_add_sub_cancel] at htri; linarith only [htri, h1, hw', hle]
    refine ⟨δ, hδ_pos, hδ_sub, τ_p j_last, (hτp_cont j_last).mono hball_w_in_last, fun w' hw' => ?_⟩
    have hα_shift : ∀ s ∈ Icc (0 : ℝ) 1, ‖α w' s - α w s‖ < δ := fun s hs => by
      have hdiff : α w' s - α w s = (s : ℂ) * (w' - w) := by dsimp only [α]; ring
      rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
      have hw'_lt : ‖w' - w‖ < δ := by simpa [mem_ball, dist_eq_norm] using hw'
      nlinarith only [hs.2, hw'_lt, norm_nonneg (w' - w)]
    have hpiece_mem : ∀ (j : Fin N), ∀ s ∈ Icc ((j.1 : ℝ) / (N : ℝ)) (((j.1 + 1 : ℕ) : ℝ) / (N : ℝ)),
        α w' s ∈ ball (α w (t_p j)) (r_p j) := fun j s hs => by
      have hs01 : s ∈ Icc (0 : ℝ) 1 :=
        ⟨(div_nonneg (Nat.cast_nonneg _) hN_real.le).trans hs.1,
          hs.2.trans ((div_le_one hN_real).mpr (by exact_mod_cast j.2))⟩
      have h1 := (hτp_near j s hs).1
      have h2 := hα_shift s hs01
      have hle := hδ_le_half j
      rw [mem_ball, dist_eq_norm] at h1 ⊢
      have htri := norm_add_le (α w' s - α w s) (α w s - α w (t_p j))
      rw [sub_add_sub_cancel] at htri; linarith only [htri, h1, h2, hle]
    obtain ⟨φ', hφ'c, hφ'0, hφ'm⟩ := hlift_exists w' (hδ_sub hw')
    have hstep_eq : ∀ (k : ℕ) (hk : k < N),
        φ' (((k + 1 : ℕ) : ℝ) / (N : ℝ)) = τ_p ⟨k, hk⟩ (α w' (((k + 1 : ℕ) : ℝ) / (N : ℝ))) := by
      intro k
      induction k with
      | zero =>
        intro h0N
        let j0 : Fin N := ⟨0, h0N⟩
        have h0_in : (0 : ℝ) ∈ Icc ((j0.1 : ℝ) / (N : ℝ)) (((j0.1 + 1 : ℕ) : ℝ) / (N : ℝ)) := by
          dsimp only [j0]; simp only [Nat.cast_zero, zero_div, zero_add, Nat.cast_one]
          exact ⟨le_rfl, div_nonneg zero_le_one hN_real.le⟩
        have h0_eq : φ' 0 = τ_p j0 (α w' 0) := by
          have hα0 : α w' 0 = α w 0 := by simp [α]
          rw [hφ'0, hα0, ← hφ0]
          exact (hτp_near j0 0 h0_in).2
        have hIcc_eq := cm1_thmIII24_lift_eqOn_param (convex_Icc (0 : ℝ) (1 / (N : ℝ))).isPreconnected
          (hφ'c.mono (Icc_subset_Icc_right ((div_le_one hN_real).mpr (by exact_mod_cast h0N))))
          ((hτp_cont j0).comp (hα_cont w').continuousOn fun s hs => hpiece_mem j0 s (by simpa [j0] using hs))
          (fun s hs => by
            have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ((div_le_one hN_real).mpr (by exact_mod_cast h0N))⟩
            change πY (φ' s) = πY (τ_p j0 (α w' s))
            rw [(hφ'm s hs01).2, (hτp_mem j0 _ (hpiece_mem j0 s (by simpa [j0] using hs))).2])
          (fun s hs =>
            have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ((div_le_one hN_real).mpr (by exact_mod_cast h0N))⟩
            (hloc_inv (φ' s) (hφ'm s hs01).1).choose_spec.2.choose_spec.2.2.2)
          (⟨le_rfl, div_nonneg zero_le_one hN_real.le⟩ : (0 : ℝ) ∈ Icc 0 (1 / (N : ℝ))) h0_eq
        simpa [j0] using hIcc_eq ⟨div_nonneg zero_le_one hN_real.le, le_rfl⟩
      | succ k ih =>
        intro hk1
        have hk : k < N := Nat.lt_of_succ_lt hk1
        let j1 : Fin N := ⟨k, hk⟩
        let j2 : Fin N := ⟨k + 1, hk1⟩
        set s_mid : ℝ := ((k + 1 : ℕ) : ℝ) / (N : ℝ)
        have hsmid_01 : s_mid ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (Nat.cast_nonneg _) hN_real.le, (div_le_one hN_real).mpr (by exact_mod_cast hk1.le)⟩
        have hsmid_j1 : s_mid ∈ Icc ((j1.1 : ℝ) / (N : ℝ)) (((j1.1 + 1 : ℕ) : ℝ) / (N : ℝ)) :=
          ⟨div_le_div_of_nonneg_right (by push_cast; linarith) hN_real.le, le_rfl⟩
        have hsmid_j2 : s_mid ∈ Icc ((j2.1 : ℝ) / (N : ℝ)) (((j2.1 + 1 : ℕ) : ℝ) / (N : ℝ)) :=
          ⟨le_rfl, div_le_div_of_nonneg_right (by dsimp only [j2]; push_cast; linarith) hN_real.le⟩
        have hB_sub1 : ball (α w s_mid) δ ⊆ ball (α w (t_p j1)) (r_p j1) := fun z hz => by
          have h1 := (hτp_near j1 s_mid hsmid_j1).1
          have hle := hδ_le_half j1
          rw [mem_ball, dist_eq_norm] at h1 hz ⊢
          have htri := norm_add_le (z - α w s_mid) (α w s_mid - α w (t_p j1))
          rw [sub_add_sub_cancel] at htri; linarith only [htri, h1, hz, hle]
        have hB_sub2 : ball (α w s_mid) δ ⊆ ball (α w (t_p j2)) (r_p j2) := fun z hz => by
          have h1 := (hτp_near j2 s_mid hsmid_j2).1
          have hle := hδ_le_half j2
          rw [mem_ball, dist_eq_norm] at h1 hz ⊢
          have htri := norm_add_le (z - α w s_mid) (α w s_mid - α w (t_p j2))
          rw [sub_add_sub_cancel] at htri; linarith only [htri, h1, hz, hle]
        have hmid_center_eq : τ_p j1 (α w s_mid) = τ_p j2 (α w s_mid) :=
          (hτp_near j1 s_mid hsmid_j1).2.symm.trans (hτp_near j2 s_mid hsmid_j2).2
        have hτ12_eq := cm1_thmIII24_lift_eqOn_param (convex_ball (α w s_mid) δ).isPreconnected
          ((hτp_cont j1).mono hB_sub1) ((hτp_cont j2).mono hB_sub2)
          (fun z hz => by rw [(hτp_mem j1 z (hB_sub1 hz)).2, (hτp_mem j2 z (hB_sub2 hz)).2])
          (fun z hz => (hloc_inv (τ_p j1 z) (hτp_mem j1 z (hB_sub1 hz)).1).choose_spec.2.choose_spec.2.2.2)
          (mem_ball_self hδ_pos) hmid_center_eq
        have hsmid_eq : φ' s_mid = τ_p j2 (α w' s_mid) :=
          (ih hk).trans (hτ12_eq (by rw [mem_ball, dist_eq_norm]; exact hα_shift s_mid hsmid_01))
        set s_hi : ℝ := ((k + 1 + 1 : ℕ) : ℝ) / (N : ℝ)
        have hshi_le : s_mid ≤ s_hi := div_le_div_of_nonneg_right (by push_cast; linarith) hN_real.le
        have hIcc_eq := cm1_thmIII24_lift_eqOn_param (convex_Icc s_mid s_hi).isPreconnected
          (hφ'c.mono (Icc_subset_Icc hsmid_01.1 ((div_le_one hN_real).mpr (by exact_mod_cast hk1))))
          ((hτp_cont j2).comp (hα_cont w').continuousOn (hpiece_mem j2))
          (fun s hs => by
            have hs01 : s ∈ Icc (0 : ℝ) 1 :=
              ⟨hsmid_01.1.trans hs.1, hs.2.trans ((div_le_one hN_real).mpr (by exact_mod_cast hk1))⟩
            change πY (φ' s) = πY (τ_p j2 (α w' s))
            rw [(hφ'm s hs01).2, (hτp_mem j2 _ (hpiece_mem j2 s hs)).2])
          (fun s hs =>
            have hs01 : s ∈ Icc (0 : ℝ) 1 :=
              ⟨hsmid_01.1.trans hs.1, hs.2.trans ((div_le_one hN_real).mpr (by exact_mod_cast hk1))⟩
            (hloc_inv (φ' s) (hφ'm s hs01).1).choose_spec.2.choose_spec.2.2.2)
          (⟨le_rfl, hshi_le⟩ : s_mid ∈ Icc s_mid s_hi) hsmid_eq
        exact hIcc_eq ⟨hshi_le, le_rfl⟩
    have hlast := hstep_eq (N - 1) (Nat.sub_lt hN_pos Nat.one_pos)
    have hcast : ((N - 1 + 1 : ℕ) : ℝ) / (N : ℝ) = 1 := by
      have : N - 1 + 1 = N := Nat.sub_add_cancel hN_pos
      rw [this, div_self hN_real.ne']
    rw [hcast] at hlast
    have hα1' : α w' 1 = w' := by simp [α]
    rw [hα1'] at hlast
    exact (hτ_glob_eq w' (hδ_sub hw') φ' hφ'c hφ'0 hφ'm).trans hlast
  -- 5. `τ_glob` is continuous on `ball y₀ ((3 / 2) * r₀)`, and `τ_glob '' ball y₀ ((3 / 2) * r₀)` is clopen in `K_cyl`!
  have hτ_glob_cont : ContinuousOn τ_glob (ball y₀ ((3 / 2 : ℝ) * r₀)) := fun w hw => by
    obtain ⟨δ, hδ_pos, _, τ_loc, hτc, hτeq⟩ := hτ_glob_local w hw
    have hev : τ_glob =ᶠ[𝓝[ball y₀ ((3 / 2 : ℝ) * r₀)] w] τ_loc :=
      Filter.eventually_of_mem (inter_mem_nhdsWithin _ (isOpen_ball.mem_nhds (mem_ball_self hδ_pos)))
        fun w' hw' => hτeq w' hw'.2
    exact ((hτc.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hδ_pos))).continuousWithinAt).congr_of_eventuallyEq
      hev (hτeq w (mem_ball_self hδ_pos))
  set Im : Set M := τ_glob '' ball y₀ ((3 / 2 : ℝ) * r₀)
  have hIm_open : IsOpen Im := by
    rw [isOpen_iff_forall_mem_open]
    rintro p ⟨w, hw, rfl⟩
    obtain ⟨δ, hδ_pos, hδ_sub, τ_loc, hτc, hτeq⟩ := hτ_glob_local w hw
    obtain ⟨O, hO_nhds, hO_inj⟩ := (hloc_inv (τ_glob w) (hτ_glob_props w hw).1).choose_spec.2.choose_spec.2.2.2
    have hπ_w : πY (τ_glob w) = w := (hτ_glob_props w hw).2
    have hτ_at : ContinuousAt (fun m => τ_glob (πY m)) (τ_glob w) :=
      (hτ_glob_cont.continuousAt (isOpen_ball.mem_nhds (by rwa [hπ_w]))).comp hπY_cont.continuousAt
    have hnhds : O ∩ πY ⁻¹' ball y₀ ((3 / 2 : ℝ) * r₀) ∩ (fun m => τ_glob (πY m)) ⁻¹' O ∈ 𝓝 (τ_glob w) :=
      Filter.inter_mem (Filter.inter_mem hO_nhds
        (hπY_cont.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (by rwa [hπ_w]))))
        (hτ_at.preimage_mem_nhds (by simpa [hπ_w] using hO_nhds))
    obtain ⟨O', hO'_sub, hO'_open, hpO'⟩ := _root_.mem_nhds_iff.mp hnhds
    refine ⟨O', fun m hm => ?_, hO'_open, hpO'⟩
    have hm' := hO'_sub hm
    have heq : m = τ_glob (πY m) := hO_inj hm'.1.1 hm'.2 (hτ_glob_props (πY m) hm'.1.2).2.symm
    exact ⟨πY m, hm'.1.2, heq.symm⟩
  have hIm_compl_open : IsOpen (K_cyl \ Im) := by
    rw [isOpen_iff_forall_mem_open]
    intro p ⟨hpK, hpNotIm⟩
    have hp_rad : πY p ∈ ball y₀ ((3 / 2 : ℝ) * r₀) := by
      simpa [πY, mem_ball, dist_eq_norm] using (connectedComponentIn_subset S q hpK).2.1
    have hne : p ≠ τ_glob (πY p) := fun heq => hpNotIm ⟨πY p, hp_rad, heq.symm⟩
    obtain ⟨O₁, O₂, hO₁_open, hO₂_open, hpO₁, hτO₂, hdisj⟩ := t2_separation hne
    have hτ_at : ContinuousAt (fun m => τ_glob (πY m)) p :=
      (hτ_glob_cont.continuousAt (isOpen_ball.mem_nhds hp_rad)).comp hπY_cont.continuousAt
    have hnhds : K_cyl ∩ O₁ ∩ (fun m => τ_glob (πY m)) ⁻¹' O₂ ∈ 𝓝 p :=
      Filter.inter_mem (Filter.inter_mem (hKcyl_open.mem_nhds hpK) (hO₁_open.mem_nhds hpO₁))
        (hτ_at.preimage_mem_nhds (hO₂_open.mem_nhds hτO₂))
    obtain ⟨O', hO'_sub, hO'_open, hpO'⟩ := _root_.mem_nhds_iff.mp hnhds
    refine ⟨O', fun m hm => ⟨(hO'_sub hm).1.1, ?_⟩, hO'_open, hpO'⟩
    rintro ⟨w, hw, rfl⟩
    have hm' := hO'_sub hm
    have hπw : πY (τ_glob w) = w := (hτ_glob_props w hw).2
    have h2 : τ_glob w ∈ O₂ := by simpa [hπw] using hm'.2
    exact Set.disjoint_left.mp hdisj hm'.1.2 h2
  have hKcyl_sub_Im : K_cyl ⊆ Im := by
    intro p hpK
    by_contra hpNotIm
    obtain ⟨m, _, hm1, hm2⟩ := hKcyl_conn Im (K_cyl \ Im) hIm_open hIm_compl_open
      (fun x hx => by by_cases h : x ∈ Im; exact Or.inl h; exact Or.inr ⟨hx, h⟩)
      ⟨q, hq_in_K, ⟨w₀, hw₀_B, hτ_glob_w₀⟩⟩ ⟨p, hpK, ⟨hpK, hpNotIm⟩⟩
    exact hm2.2 hm1
  -- Finally, `InjOn πY K_cyl` in 3 lines!
  intro p₁ hp₁ p₂ hp₂ hEq
  obtain ⟨w₁, hw₁, rfl⟩ := hKcyl_sub_Im hp₁
  obtain ⟨w₂, hw₂, rfl⟩ := hKcyl_sub_Im hp₂
  change πY (τ_glob w₁) = πY (τ_glob w₂) at hEq
  rw [(hτ_glob_props w₁ hw₁).2, (hτ_glob_props w₂ hw₂).2] at hEq
  rw [hEq]

/-! ## 4. Convex half-plane barrier-graph contradiction (1D IVT) -/

/-- **Barrier-graph contradiction**: if a continuous map `F : ball 0 1 → ℝ³` avoids `Y '' U` and
carries a horizontal `AlmostFlatMultigraph` `(Ψ_d, u_d)` centered at `z₀` (`‖z₀ - y₀‖ < (16 / 10) * r₀`)
over `(r₁, 15 * r₀)` (`0 < r₁ < (2 / 10) * r₀`) covering at least one full turn containing
`arg (-z₀) + 2π k`, whose single-valued sheet over the inward half-plane
`H_in = {w | ((w - z₀) * conj z₀).re < -r₁ * ‖z₀‖}` lies strictly between `u₁ z_start` and
`u₂ z_start` at some `z_start ∈ H_in ∩ ball y₀ (3 * r₀) ∩ ball z₀ (15 * r₀)`, then `JoinedIn`
connecting `Σ₁` to `Σ₂` inside `U ∩ B_{3 r₀}(0)` yields `False`! -/
theorem cm1_thmIII24_barrier_graph_contradiction
    {M : Type*} [TopologicalSpace M] [T2Space M]
    {Y : M → Fin 3 → ℝ} (embedded : IsClosedEmbedding Y)
    {U : Set M} {r₀ : ℝ} (hr₀ : 0 < r₀) {y₀ : ℂ} (hy₀ : ‖y₀‖ = 5 * r₀)
    {σ₁ σ₂ : ℂ → M} {u₁ u₂ : ℂ → ℝ}
    (hσ_spec : ∀ w ∈ ball y₀ (3 * r₀),
      σ₁ w ∈ U ∧ σ₂ w ∈ U ∧
      Y (σ₁ w) = euclideanGraph u₁ w ∧ Y (σ₂ w) = euclideanGraph u₂ w ∧
      ContDiffAt ℝ ∞ u₁ w ∧ ContDiffAt ℝ ∞ u₂ w)
    {p₁ p₂ : M} (hp₁ : p₁ ∈ σ₁ '' ball y₀ (3 * r₀)) (hp₂ : p₂ ∈ σ₂ '' ball y₀ (3 * r₀))
    (hjoin : JoinedIn (U ∩ (coordinateToEuclidean ∘ Y) ⁻¹' ball (0 : 𝔼) (3 * r₀)) p₁ p₂)
    {F : ℂ → Fin 3 → ℝ} (hF_avoid : ∀ z ∈ ball (0 : ℂ) 1, ∀ m ∈ U, F z ≠ Y m)
    {z₀ : ℂ} (hz₀_near : ‖z₀ - y₀‖ < (16 / 10 : ℝ) * r₀)
    {r₁ R_out θ_c : ℝ} (hr₁_pos : 0 < r₁) (hr₁_lt : r₁ < (2 / 10 : ℝ) * r₀)
    (hRout : 15 * r₀ ≤ R_out)
    (hθc_dir : Complex.exp ((θ_c : ℂ) * I) = -(z₀ / (‖z₀‖ : ℂ)))
    {Ψ_d : ℂ → ℂ} {u_d : ℂ → ℝ}
    (hΨ_ball : ∀ w ∈ cm1LogBand r₁ R_out (θ_c - Real.pi / 2) (θ_c + Real.pi / 2), Ψ_d w ∈ ball (0 : ℂ) 1)
    (hΨ_graph : ∀ w ∈ cm1LogBand r₁ R_out (θ_c - Real.pi / 2) (θ_c + Real.pi / 2),
      F (Ψ_d w) = ![z₀.re + (Complex.exp w).re, z₀.im + (Complex.exp w).im, u_d w])
    (hu_d_cont : ContinuousOn u_d (cm1LogBand r₁ R_out (θ_c - Real.pi / 2) (θ_c + Real.pi / 2)))
    {z_start : ℂ} (hzs_ball : z_start ∈ ball y₀ (3 * r₀))
    (hzs_rad_hi : ‖z_start - z₀‖ < R_out)
    (hzs_half : r₁ < ((z_start - z₀) * Complex.exp (-((θ_c : ℂ) * I))).re)
    (hzs_bet : u₁ z_start < u_d (cm1SectorLog θ_c (z_start - z₀)) ∧
      u_d (cm1SectorLog θ_c (z_start - z₀)) < u₂ z_start) :
    False := by
  have hz₀_lo : (34 / 10 : ℝ) * r₀ < ‖z₀‖ := by
    have htri := norm_add_le (z₀ - y₀) (-z₀)
    have heq : z₀ - y₀ + -z₀ = -y₀ := by ring
    rw [heq, norm_neg, norm_neg, hy₀] at htri; linarith only [htri, hz₀_near]
  have hz₀_hi : ‖z₀‖ < (66 / 10 : ℝ) * r₀ := by
    have htri := norm_add_le (z₀ - y₀) y₀; simp only [sub_add_cancel] at htri
    rw [hy₀] at htri; linarith only [htri, hz₀_near]
  have hz₀_pos : 0 < ‖z₀‖ := lt_trans (by positivity) hz₀_lo
  -- Define the open convex half-plane `H_in := {w | r₁ < ((w - z₀) * exp (-θ_c i)).re}`
  let e_neg : ℂ := Complex.exp (-((θ_c : ℂ) * I))
  have he_neg_eq : e_neg = -(starRingEnd ℂ z₀ / (‖z₀‖ : ℂ)) := by
    have h1 : Complex.exp ((θ_c : ℂ) * I) * e_neg = 1 := by
      dsimp only [e_neg]; rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have h2 : Complex.exp ((θ_c : ℂ) * I) * (-(starRingEnd ℂ z₀ / (‖z₀‖ : ℂ))) = 1 := by
      rw [hθc_dir]
      have hmul : z₀ * starRingEnd ℂ z₀ = ((‖z₀‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hne : (‖z₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz₀_pos.ne'
      calc -(z₀ / (‖z₀‖ : ℂ)) * -(starRingEnd ℂ z₀ / (‖z₀‖ : ℂ))
          = (z₀ * starRingEnd ℂ z₀) / ((‖z₀‖ : ℂ) ^ 2) := by ring
        _ = ((‖z₀‖ ^ 2 : ℝ) : ℂ) / ((‖z₀‖ : ℂ) ^ 2) := by rw [hmul]
        _ = 1 := by push_cast; exact div_self (pow_ne_zero 2 hne)
    have hne_exp : Complex.exp ((θ_c : ℂ) * I) ≠ 0 := Complex.exp_ne_zero _
    exact mul_left_cancel₀ hne_exp (h1.trans h2.symm)
  let H_in : Set ℂ := {w : ℂ | r₁ < ((w - z₀) * e_neg).re}
  have hHin_convex : Convex ℝ H_in := by
    intro a ha b hb s t hs ht hst
    show r₁ < ((s • a + t • b - z₀) * e_neg).re
    have heq : (s • a + t • b - z₀) * e_neg = (s : ℂ) * ((a - z₀) * e_neg) + (t : ℂ) * ((b - z₀) * e_neg) := by
      have h1 : (s : ℂ) + (t : ℂ) = 1 := by exact_mod_cast hst
      simp only [Complex.real_smul]
      calc ((s : ℂ) * a + (t : ℂ) * b - z₀) * e_neg
          = ((s : ℂ) * a + (t : ℂ) * b - ((s : ℂ) + (t : ℂ)) * z₀) * e_neg := by rw [h1, one_mul]
        _ = (s : ℂ) * ((a - z₀) * e_neg) + (t : ℂ) * ((b - z₀) * e_neg) := by ring
    rw [heq, add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    have ha' : r₁ < ((a - z₀) * e_neg).re := ha
    have hb' : r₁ < ((b - z₀) * e_neg).re := hb
    rcases hs.eq_or_lt with rfl | hs_pos
    · have ht1 : t = 1 := by linarith only [hst]
      rw [ht1, zero_mul, zero_add, one_mul]; exact hb'
    · have h1 : s * r₁ < s * ((a - z₀) * e_neg).re := mul_lt_mul_of_pos_left ha' hs_pos
      have h2 : t * r₁ ≤ t * ((b - z₀) * e_neg).re := mul_le_mul_of_nonneg_left hb'.le ht
      have h3 : s * r₁ + t * r₁ = r₁ := by rw [← add_mul, hst, one_mul]
      linarith only [h1, h2, h3]
  -- Every `w ∈ H_in ∩ ball z₀ R_out` maps smoothly via `cm1SectorLog θ_c (w - z₀)` into the band!
  let v_Γ : ℂ → ℝ := fun w => u_d (cm1SectorLog θ_c (w - z₀))
  have hHin_maps : ∀ w ∈ H_in ∩ ball z₀ R_out,
      cm1SectorLog θ_c (w - z₀) ∈ cm1LogBand r₁ R_out (θ_c - Real.pi / 2) (θ_c + Real.pi / 2) ∧
      Complex.exp (cm1SectorLog θ_c (w - z₀)) = w - z₀ ∧
      0 < ((w - z₀) * e_neg).re := by
    intro w ⟨hwH, hwB⟩
    have hwH' : r₁ < ((w - z₀) * e_neg).re := hwH
    have hre_pos : 0 < ((w - z₀) * e_neg).re := hr₁_pos.trans hwH'
    have hnorm_gt : r₁ < ‖w - z₀‖ := by
      have h1 : ((w - z₀) * e_neg).re ≤ ‖(w - z₀) * e_neg‖ := Complex.re_le_norm _
      have h2 : ‖(w - z₀) * e_neg‖ = ‖w - z₀‖ := by
        dsimp only [e_neg]; rw [spacer_norm_rot]
      linarith only [hwH', h1, h2]
    have hnorm_lt : ‖w - z₀‖ < R_out := by simpa [mem_ball, dist_eq_norm] using hwB
    have hre_log : (cm1SectorLog θ_c (w - z₀)).re = Real.log ‖w - z₀‖ := by
      unfold cm1SectorLog; rw [add_re, Complex.log_re, spacer_norm_rot]; simp
    have him_log : (cm1SectorLog θ_c (w - z₀)).im = θ_c + Complex.arg ((w - z₀) * e_neg) := by
      unfold cm1SectorLog; rw [add_im, Complex.log_im]; simp [e_neg, add_comm]
    have harg_bd : |Complex.arg ((w - z₀) * e_neg)| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre_pos)
    have hne : (w - z₀) * e_neg ≠ 0 := fun h0 => by
      rw [h0, zero_re] at hre_pos; exact lt_irrefl 0 hre_pos
    have hexp : Complex.exp (cm1SectorLog θ_c (w - z₀)) = w - z₀ := by
      unfold cm1SectorLog
      rw [Complex.exp_add, Complex.exp_log hne, mul_assoc, ← Complex.exp_add, neg_add_cancel,
        Complex.exp_zero, mul_one]
    exact ⟨⟨by rw [hre_log]; exact Real.log_lt_log hr₁_pos hnorm_gt,
        by rw [hre_log]; exact Real.log_lt_log (hr₁_pos.trans hnorm_gt) hnorm_lt,
        by rw [him_log]; linarith only [(abs_lt.mp harg_bd).1],
        by rw [him_log]; linarith only [(abs_lt.mp harg_bd).2]⟩, hexp, hre_pos⟩
  have hv_cont : ContinuousOn v_Γ (H_in ∩ ball z₀ R_out) :=
    hu_d_cont.comp (fun w hw => by
      have hre := (hHin_maps w hw).2.2
      have hslit : (w - z₀) * e_neg ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hre)
      have hlog : ContDiffAt ℝ ∞ Complex.log ((w - z₀) * e_neg) :=
        ((analyticAt_id (𝕜 := ℂ) (z := (w - z₀) * e_neg)).clog hslit).contDiffAt.restrict_scalars ℝ
      have hsm : ContDiffAt ℝ ∞ (fun x => cm1SectorLog θ_c (x - z₀)) w :=
        (hlog.comp w ((contDiffAt_id.sub contDiffAt_const).mul contDiffAt_const)).add contDiffAt_const
      exact hsm.continuousAt.continuousWithinAt)
      (fun w hw => (hHin_maps w hw).1)
  have hv_in_F : ∀ w ∈ H_in ∩ ball z₀ R_out, ∃ z ∈ ball (0 : ℂ) 1, F z = euclideanGraph v_Γ w := fun w hw => by
    obtain ⟨hmem, hexp, _⟩ := hHin_maps w hw
    refine ⟨Ψ_d (cm1SectorLog θ_c (w - z₀)), hΨ_ball _ hmem, ?_⟩
    rw [hΨ_graph _ hmem, hexp]
    ext j; fin_cases j <;> simp [euclideanGraph, v_Γ]
  -- Every `w ∈ ball 0 (3 * r₀)` lies in `H_in ∩ ball z₀ R_out`!
  have hB3_sub : ball (0 : ℂ) (3 * r₀) ⊆ H_in ∩ ball z₀ R_out := by
    intro w hw
    have hwn : ‖w‖ < 3 * r₀ := by simpa [mem_ball_zero_iff] using hw
    refine ⟨?_, ?_⟩
    · show r₁ < ((w - z₀) * e_neg).re
      rw [he_neg_eq]
      have hcalc : ((w - z₀) * -(starRingEnd ℂ z₀ / (‖z₀‖ : ℂ))).re =
          ‖z₀‖ - (w * starRingEnd ℂ z₀).re / ‖z₀‖ := by
        have h1 : (w - z₀) * -(starRingEnd ℂ z₀ / (‖z₀‖ : ℂ)) =
            (z₀ * starRingEnd ℂ z₀) / (‖z₀‖ : ℂ) - (w * starRingEnd ℂ z₀) / (‖z₀‖ : ℂ) := by ring
        have h2 : (z₀ * starRingEnd ℂ z₀) / (‖z₀‖ : ℂ) = (‖z₀‖ : ℂ) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
          have hne : (‖z₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz₀_pos.ne'
          push_cast; field_simp [hne]
        rw [h1, h2, sub_re, ofReal_re, Complex.div_ofReal_re]
      rw [hcalc]
      have hre_le : (w * starRingEnd ℂ z₀).re ≤ ‖w‖ * ‖z₀‖ := by
        have h1 := Complex.re_le_norm (w * starRingEnd ℂ z₀)
        rwa [norm_mul, Complex.norm_conj] at h1
      have hdiv_le : (w * starRingEnd ℂ z₀).re / ‖z₀‖ ≤ ‖w‖ := by
        rw [div_le_iff₀ hz₀_pos]; exact hre_le
      linarith only [hz₀_lo, hwn, hdiv_le, hr₁_lt, hr₀]
    · rw [mem_ball, dist_eq_norm]
      have htri := norm_sub_le w z₀
      linarith only [htri, hwn, hz₀_hi, hRout, hr₀]
  -- Extract `w₁, w₂` of the connecting endpoints `p₁ = σ₁ w₁`, `p₂ = σ₂ w₂`!
  obtain ⟨γ, hγ_mem⟩ := hjoin
  obtain ⟨w₁, hw₁_b, hp₁_eq⟩ := hp₁
  obtain ⟨w₂, hw₂_b, hp₂_eq⟩ := hp₂
  have hγ_proj_B3 : ∀ t : unitInterval, spatialGraphProjection 0 1 (Y (γ t)) ∈ ball (0 : ℂ) (3 * r₀) := fun t => by
    have ht := hγ_mem t
    have hnorm : ‖coordinateToEuclidean (Y (γ t))‖ < 3 * r₀ := by simpa [mem_ball_zero_iff] using ht.2
    have hle := horizontal_complex_projection_norm_le (Y (γ t))
    rw [mem_ball_zero_iff]; exact lt_of_le_of_lt hle hnorm
  have hw₁_B3 : w₁ ∈ ball (0 : ℂ) (3 * r₀) := by
    have h0 := hγ_proj_B3 0
    rw [γ.source, ← hp₁_eq, (hσ_spec w₁ hw₁_b).2.2.1] at h0
    have heq : spatialGraphProjection 0 1 (euclideanGraph u₁ w₁) = w₁ := by
      apply Complex.ext <;> simp [spatialGraphProjection, euclideanGraph, Complex.equivRealProdCLM_symm_apply]
    rwa [heq] at h0
  have hw₂_B3 : w₂ ∈ ball (0 : ℂ) (3 * r₀) := by
    have h1 := hγ_proj_B3 1
    rw [γ.target, ← hp₂_eq, (hσ_spec w₂ hw₂_b).2.2.2.1] at h1
    have heq : spatialGraphProjection 0 1 (euclideanGraph u₂ w₂) = w₂ := by
      apply Complex.ext <;> simp [spatialGraphProjection, euclideanGraph, Complex.equivRealProdCLM_symm_apply]
    rwa [heq] at h1
  -- 1D IVT on `[z_start, w₁]`: `u₁ w₁ < v_Γ w₁`!
  have hseg_in : ∀ w_end ∈ ball y₀ (3 * r₀) ∩ (H_in ∩ ball z₀ R_out),
      segment ℝ z_start w_end ⊆ ball y₀ (3 * r₀) ∩ (H_in ∩ ball z₀ R_out) := fun w_end hw =>
    ((convex_ball y₀ (3 * r₀)).inter (hHin_convex.inter (convex_ball z₀ R_out))).segment_subset
      ⟨hzs_ball, hzs_half, by simpa [mem_ball, dist_eq_norm] using hzs_rad_hi⟩ hw
  have hv_gt_u1 : u₁ w₁ < v_Γ w₁ := by
    by_contra hle; push Not at hle
    have hsub := hseg_in w₁ ⟨hw₁_b, hB3_sub hw₁_B3⟩
    have hconn := (convex_segment z_start w₁).isPreconnected
    have hf_cont : ContinuousOn (fun w => v_Γ w - u₁ w) (segment ℝ z_start w₁) :=
      (hv_cont.mono (hsub.trans inter_subset_right)).sub
        (fun w hw => ((hσ_spec w (hsub hw).1).2.2.2.2.1.continuousAt).continuousWithinAt)
    have h0 : (0 : ℝ) ∈ (fun w => v_Γ w - u₁ w) '' segment ℝ z_start w₁ :=
      (hconn.image _ hf_cont).Icc_subset (mem_image_of_mem _ (right_mem_segment ℝ _ _))
        (mem_image_of_mem _ (left_mem_segment ℝ _ _)) ⟨by linarith only [hle], by linarith only [hzs_bet.1]⟩
    obtain ⟨w, hw_seg, hw0⟩ := h0
    obtain ⟨z, hz_ball, hFz⟩ := hv_in_F w (hsub hw_seg).2
    have hEq : F z = Y (σ₁ w) := by
      rw [hFz, (hσ_spec w (hsub hw_seg).1).2.2.1]
      ext j; fin_cases j <;> simp [euclideanGraph]
      linarith only [hw0]
    exact hF_avoid z hz_ball (σ₁ w) (hσ_spec w (hsub hw_seg).1).1 hEq
  -- 1D IVT on `[z_start, w₂]`: `v_Γ w₂ < u₂ w₂`!
  have hv_lt_u2 : v_Γ w₂ < u₂ w₂ := by
    by_contra hle; push Not at hle
    have hsub := hseg_in w₂ ⟨hw₂_b, hB3_sub hw₂_B3⟩
    have hconn := (convex_segment z_start w₂).isPreconnected
    have hf_cont : ContinuousOn (fun w => u₂ w - v_Γ w) (segment ℝ z_start w₂) :=
      (show ContinuousOn u₂ (segment ℝ z_start w₂) from
        fun w hw => ((hσ_spec w (hsub hw).1).2.2.2.2.2.continuousAt).continuousWithinAt).sub
        (hv_cont.mono (hsub.trans inter_subset_right))
    have h0 : (0 : ℝ) ∈ (fun w => u₂ w - v_Γ w) '' segment ℝ z_start w₂ :=
      (hconn.image _ hf_cont).Icc_subset (mem_image_of_mem _ (right_mem_segment ℝ _ _))
        (mem_image_of_mem _ (left_mem_segment ℝ _ _)) ⟨by linarith only [hle], by linarith only [hzs_bet.2]⟩
    obtain ⟨w, hw_seg, hw0⟩ := h0
    obtain ⟨z, hz_ball, hFz⟩ := hv_in_F w (hsub hw_seg).2
    have hEq : F z = Y (σ₂ w) := by
      rw [hFz, (hσ_spec w (hsub hw_seg).1).2.2.2.1]
      ext j; fin_cases j <;> simp [euclideanGraph]
      linarith only [hw0]
    exact hF_avoid z hz_ball (σ₂ w) (hσ_spec w (hsub hw_seg).1).2.1 hEq
  -- Final 1D IVT along `γ : unitInterval → U ∩ B_{3 r₀}(0)`!
  let f_γ : unitInterval → ℝ := fun t => Y (γ t) 2 - v_Γ (spatialGraphProjection 0 1 (Y (γ t)))
  have hf_γ_cont : Continuous f_γ :=
    ((continuous_apply 2).comp (embedded.continuous.comp γ.continuous)).sub
      (hv_cont.comp_continuous ((spatialGraphProjection 0 1).continuous.comp
        (embedded.continuous.comp γ.continuous)) fun t => hB3_sub (hγ_proj_B3 t))
  have hf0 : f_γ 0 < 0 := by
    dsimp only [f_γ]; rw [γ.source, ← hp₁_eq, (hσ_spec w₁ hw₁_b).2.2.1]
    have hπ : spatialGraphProjection 0 1 (euclideanGraph u₁ w₁) = w₁ := by
      apply Complex.ext <;> simp [spatialGraphProjection, euclideanGraph, Complex.equivRealProdCLM_symm_apply]
    rw [hπ]; change u₁ w₁ - v_Γ w₁ < 0; linarith only [hv_gt_u1]
  have hf1 : 0 < f_γ 1 := by
    dsimp only [f_γ]; rw [γ.target, ← hp₂_eq, (hσ_spec w₂ hw₂_b).2.2.2.1]
    have hπ : spatialGraphProjection 0 1 (euclideanGraph u₂ w₂) = w₂ := by
      apply Complex.ext <;> simp [spatialGraphProjection, euclideanGraph, Complex.equivRealProdCLM_symm_apply]
    rw [hπ]; change u₂ w₂ - v_Γ w₂ > 0; linarith only [hv_lt_u2]
  have h0_mem : (0 : ℝ) ∈ f_γ '' univ :=
    (isPreconnected_univ.image f_γ hf_γ_cont.continuousOn).Icc_subset
      (mem_image_of_mem _ (mem_univ 0)) (mem_image_of_mem _ (mem_univ 1)) ⟨hf0.le, hf1.le⟩
  obtain ⟨t_star, -, ht_star⟩ := h0_mem
  obtain ⟨z, hz_ball, hFz⟩ := hv_in_F _ (hB3_sub (hγ_proj_B3 t_star))
  have hEq : F z = Y (γ t_star) := by
    rw [hFz]; ext j; fin_cases j
    · simp [euclideanGraph, spatialGraphProjection, Complex.equivRealProdCLM_symm_apply]
    · simp [euclideanGraph, spatialGraphProjection, Complex.equivRealProdCLM_symm_apply]
    · dsimp only [f_γ] at ht_star; simp [euclideanGraph]; linarith only [ht_star]
  exact hF_avoid z hz_ball (γ t_star) (hγ_mem t_star).1 hEq

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_thmIII24_local_horiz_inv
#print axioms TwoAxisHelicoid.cm1_thmIII24_slab_and_component
#print axioms TwoAxisHelicoid.cm1_thmIII24_nonvertical_implies_inj
#print axioms TwoAxisHelicoid.cm1_thmIII24_barrier_graph_contradiction
