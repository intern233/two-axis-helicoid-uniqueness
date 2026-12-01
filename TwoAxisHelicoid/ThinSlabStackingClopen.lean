import TwoAxisHelicoid.ThinSlabStacking

/-!
# Clopen sheet lemmas, convex mid-strip extraction, and horizontal pair graphs (Part III)

Establishes the topological/analytic glue connecting `ThinSlabStacking` (Nodes C4/C8/C6) to
`ThinSlabStackingOrder` (Nodes C5/C3/C2):

* **T1** (`thin_slab_horizontal_sheet_isOpen`): any smooth horizontal graph sheet `Φ '' U` on an
  embedded minimal surface `M` is open in `M`.
* **T2a** (`thin_slab_clopen_graph_lt`): on a connected open `U ⊆ ℂ`, two smooth horizontal
  graph sheets with `g₁ w₀ < g₂ w₀` at one point satisfy `∀ w ∈ U, g₁ w < g₂ w`.
* **T2b** (`thin_slab_clopen_component_gt`, `thin_slab_clopen_component_lt`): a ball component
  `C = Σ_{c₀, R}` not contained in a horizontal graph sheet `Φ '' U` (covering `B_R(Π c₀)`)
  lies strictly on one side of `g`.
* **T3** (`thin_slab_horizontal_multigraph_sheet_on_halfplane`, `thinSlabMidStrip`): single-valued
  smooth horizontal sheet extraction on open half-annuli and on the convex strip `thinSlabMidStrip`.
* **T4** (`ThinSlabHorizontalPairGraph`, `thin_slab_horizontal_regraph_with_sep`): packages
  global horizontal re-graphing `mg_h` of any `ThinSlabPairGraph` on `R_loc = r / 4` together with
  the Node C4 separation lower bound directly on `mg_h`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Metric Matrix Topology Filter
open scoped Matrix RealInnerProductSpace ContDiff Manifold ENNReal

/-! ## T1 & T2: Clopen sheet lemmas on a `ThinSlabVerticalDisk` -/

/-- Continuous linear horizontal projection `(v 0, v 1) ↦ v 0 + i v 1`. -/
def thinSlabHorizProjCLM : (Fin 3 → ℝ) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0) +
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).smulRight I

theorem thinSlabHorizProjCLM_apply (v : Fin 3 → ℝ) :
    thinSlabHorizProjCLM v = spatialGraphProjection 0 1 v := by
  apply Complex.ext <;> simp [thinSlabHorizProjCLM, spatialGraphProjection]

theorem thinSlabHorizProj_euclideanGraph (g : ℂ → ℝ) (w : ℂ) :
    spatialGraphProjection 0 1 (euclideanGraph g w) = w := by
  apply Complex.ext <;> simp [spatialGraphProjection, euclideanGraph]

theorem norm_spatialGraphProjection_sub_le_dist (v₁ v₂ : Fin 3 → ℝ) :
    ‖spatialGraphProjection 0 1 v₁ - spatialGraphProjection 0 1 v₂‖ ≤
      dist (coordinateToEuclidean v₁) (coordinateToEuclidean v₂) := by
  apply le_of_sq_le_sq _ dist_nonneg
  have hL : ‖spatialGraphProjection 0 1 v₁ - spatialGraphProjection 0 1 v₂‖ ^ 2 =
      (v₁ 0 - v₂ 0) ^ 2 + (v₁ 1 - v₂ 1) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [spatialGraphProjection]; ring
  have hR : dist (coordinateToEuclidean v₁) (coordinateToEuclidean v₂) ^ 2 =
      (v₁ 0 - v₂ 0) ^ 2 + (v₁ 1 - v₂ 1) ^ 2 + (v₁ 2 - v₂ 2) ^ 2 := by
    rw [dist_eq_norm, ← map_sub, ← real_inner_self_eq_norm_sq, coordinateToEuclidean_apply,
      EuclideanSpace.inner_toLp_toLp, star_trivial]
    simp [dotProduct, Fin.sum_univ_three]; ring
  nlinarith only [hL, hR, sq_nonneg (v₁ 2 - v₂ 2)]

/-- **T1 (Openness of a smooth horizontal graph sheet inside `M`).** -/
theorem thin_slab_horizontal_sheet_isOpen {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r β : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β)
    {U : Set ℂ} (hU : IsOpen U) {Φ : ℂ → M} {g : ℂ → ℝ}
    (hcont : ContinuousOn Φ U) (hsm : ∀ w ∈ U, ContDiffAt ℝ ∞ g w)
    (hgraph : ∀ w ∈ U, Y (Φ w) = euclideanGraph g w) :
    IsOpen (Φ '' U) := by
  rw [isOpen_iff_forall_mem_open]
  rintro p ⟨w₀, hw₀, rfl⟩
  let e := chartAt ℂ (Φ w₀)
  have hp_src : Φ w₀ ∈ e.source := mem_chart_source ℂ (Φ w₀)
  set z₀ : ℂ := e (Φ w₀)
  have hz₀_tgt : z₀ ∈ e.target := e.map_source hp_src
  obtain ⟨hf_sm, hf_inj⟩ := d.regular (Φ w₀) z₀ hz₀_tgt
  let f : ℂ → Fin 3 → ℝ := Y ∘ e.symm
  let ψ : ℂ → ℂ := e ∘ Φ
  have hΦ_cont : ContinuousAt Φ w₀ := hcont.continuousAt (hU.mem_nhds hw₀)
  have hψ_cont : ContinuousAt ψ w₀ := (e.continuousAt hp_src).comp hΦ_cont
  have hfψ_eq : f ∘ ψ =ᶠ[𝓝 w₀] euclideanGraph g := by
    filter_upwards [hU.mem_nhds hw₀, hΦ_cont.eventually (e.open_source.mem_nhds hp_src)] with w hwU hwsrc
    change Y (e.symm (e (Φ w))) = euclideanGraph g w
    rw [e.left_inv hwsrc, hgraph w hwU]
  have hfψ_sm : ContDiffAt ℝ ∞ (f ∘ ψ) w₀ :=
    (euclideanGraph_contDiffAt (hsm w₀ hw₀)).congr_of_eventuallyEq hfψ_eq
  have hψ_sm : ContDiffAt ℝ ∞ ψ w₀ :=
    contDiffAt_of_comp_immersion hf_sm hf_inj hψ_cont hfψ_sm
  let F : ℂ → ℂ := thinSlabHorizProjCLM ∘ f
  have hF_sm : ContDiffAt ℝ ∞ F z₀ := thinSlabHorizProjCLM.contDiff.contDiffAt.comp z₀ hf_sm
  have hFψ_eq : F ∘ ψ =ᶠ[𝓝 w₀] id := by
    filter_upwards [hfψ_eq] with w hw
    change thinSlabHorizProjCLM ((f ∘ ψ) w) = w
    rw [hw, thinSlabHorizProjCLM_apply, thinSlabHorizProj_euclideanGraph]
  have hF_diff : DifferentiableAt ℝ F z₀ := hF_sm.differentiableAt (by simp)
  have hψ_diff : DifferentiableAt ℝ ψ w₀ := hψ_sm.differentiableAt (by simp)
  have hcomp_deriv : (fderiv ℝ F z₀).comp (fderiv ℝ ψ w₀) = ContinuousLinearMap.id ℝ ℂ := by
    have h1 := (hF_diff.hasFDerivAt.comp w₀ hψ_diff.hasFDerivAt).fderiv
    have h2 : fderiv ℝ (F ∘ ψ) w₀ = ContinuousLinearMap.id ℝ ℂ := by
      rw [hFψ_eq.fderiv_eq, fderiv_id]
    exact h1.symm.trans h2
  have hsurj : Function.Surjective (fderiv ℝ F z₀).toLinearMap := by
    intro v
    refine ⟨fderiv ℝ ψ w₀ v, ?_⟩
    exact congrArg (fun L : ℂ →L[ℝ] ℂ => L v) hcomp_deriv
  have hinj : Function.Injective (fderiv ℝ F z₀).toLinearMap :=
    LinearMap.injective_iff_surjective.mpr hsurj
  let DF_equiv : ℂ ≃L[ℝ] ℂ :=
    (LinearEquiv.ofBijective (fderiv ℝ F z₀).toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv
  have hDF_eq : (DF_equiv : ℂ →L[ℝ] ℂ) = fderiv ℝ F z₀ := by ext v; rfl
  have hF_strict : HasStrictFDerivAt F (DF_equiv : ℂ →L[ℝ] ℂ) z₀ := by
    rw [hDF_eq]; exact hF_sm.hasStrictFDerivAt (by simp)
  let φ := hF_strict.toOpenPartialHomeomorph F
  have hz₀_φ : z₀ ∈ φ.source := hF_strict.mem_toOpenPartialHomeomorph_source
  have hev : ∀ᶠ w in 𝓝 w₀, w ∈ U ∧ Φ w ∈ e.source ∧ ψ w ∈ φ.source :=
    Filter.Eventually.and (hU.mem_nhds hw₀)
      (Filter.Eventually.and (hΦ_cont.eventually (e.open_source.mem_nhds hp_src))
        (hψ_cont.eventually (φ.open_source.mem_nhds hz₀_φ)))
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.eventually_nhds_iff.mp hev
  let W : Set M := (e.source ∩ e ⁻¹' φ.source) ∩ (thinSlabHorizProjCLM ∘ Y) ⁻¹' ball w₀ δ
  have hW_open : IsOpen W :=
    (e.isOpen_inter_preimage φ.open_source).inter
      (isOpen_ball.preimage (thinSlabHorizProjCLM.continuous.comp d.closedEmbedding.continuous))
  have hp_W : Φ w₀ ∈ W := by
    refine ⟨⟨hp_src, hz₀_φ⟩, ?_⟩
    change thinSlabHorizProjCLM (Y (Φ w₀)) ∈ ball w₀ δ
    rw [hgraph w₀ hw₀, thinSlabHorizProjCLM_apply, thinSlabHorizProj_euclideanGraph]
    exact mem_ball_self hδ_pos
  refine ⟨W, ?_, hW_open, hp_W⟩
  intro q ⟨⟨hq_src, hq_φ⟩, hq_ball⟩
  set w : ℂ := thinSlabHorizProjCLM (Y q)
  have hw_dist : dist w w₀ < δ := mem_ball.mp hq_ball
  obtain ⟨hw_U, hΦw_src, hψw_φ⟩ := hδ_sub hw_dist
  have hφ_eq : φ (e q) = φ (e (Φ w)) := by
    have h1 : φ (e q) = F (e q) := rfl
    have h2 : φ (e (Φ w)) = F (e (Φ w)) := rfl
    rw [h1, h2]
    change thinSlabHorizProjCLM (Y (e.symm (e q))) = thinSlabHorizProjCLM (Y (e.symm (e (Φ w))))
    rw [e.left_inv hq_src, e.left_inv hΦw_src, hgraph w hw_U]
    change w = thinSlabHorizProjCLM (euclideanGraph g w)
    rw [thinSlabHorizProjCLM_apply, thinSlabHorizProj_euclideanGraph]
  have he_eq : e q = e (Φ w) := φ.injOn hq_φ hψw_φ hφ_eq
  have hq_eq : q = Φ w := e.injOn hq_src hΦw_src he_eq
  exact ⟨w, hw_U, hq_eq.symm⟩

/-- **T2a (Strict sheet ordering on a preconnected open base `U`).** -/
theorem thin_slab_clopen_graph_lt {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r β : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β)
    {U : Set ℂ} (hU_open : IsOpen U) (hU_conn : IsPreconnected U)
    {Φ₁ Φ₂ : ℂ → M} {g₁ g₂ : ℂ → ℝ}
    (hcont₁ : ContinuousOn Φ₁ U) (hsm₁ : ∀ w ∈ U, ContDiffAt ℝ ∞ g₁ w)
    (hgraph₁ : ∀ w ∈ U, Y (Φ₁ w) = euclideanGraph g₁ w)
    (hcont₂ : ContinuousOn Φ₂ U) (hsm₂ : ∀ w ∈ U, ContDiffAt ℝ ∞ g₂ w)
    (hgraph₂ : ∀ w ∈ U, Y (Φ₂ w) = euclideanGraph g₂ w)
    {w₀ : ℂ} (hw₀ : w₀ ∈ U) (h0 : g₁ w₀ < g₂ w₀) :
    ∀ w ∈ U, g₁ w < g₂ w := by
  have hopen₁ : IsOpen (Φ₁ '' U) := thin_slab_horizontal_sheet_isOpen d hU_open hcont₁ hsm₁ hgraph₁
  let S_eq : Set ℂ := {w ∈ U | g₁ w = g₂ w}
  let S_ne : Set ℂ := {w ∈ U | g₁ w ≠ g₂ w}
  have hS_eq_open : IsOpen S_eq := by
    rw [isOpen_iff_mem_nhds]
    intro w ⟨hwU, hgeq⟩
    have hYeq : Y (Φ₁ w) = Y (Φ₂ w) := by
      rw [hgraph₁ w hwU, hgraph₂ w hwU]
      ext j; fin_cases j <;> simp [euclideanGraph, hgeq]
    have hΦeq : Φ₁ w = Φ₂ w := d.closedEmbedding.injective hYeq
    have hmem : Φ₂ w ∈ Φ₁ '' U := hΦeq ▸ ⟨w, hwU, rfl⟩
    have hcont2 := hcont₂.continuousAt (hU_open.mem_nhds hwU)
    filter_upwards [hU_open.mem_nhds hwU, hcont2.eventually (hopen₁.mem_nhds hmem)] with w' hw'U hhit
    obtain ⟨w'', hw''U, hhit_eq⟩ := hhit
    have hproj : w'' = w' := by
      have h1 := congrArg (spatialGraphProjection 0 1 ∘ Y) hhit_eq
      simpa only [Function.comp_apply, hgraph₁ w'' hw''U, hgraph₂ w' hw'U,
        thinSlabHorizProj_euclideanGraph] using h1
    subst hproj
    have h2 := congrArg (fun p : M => Y p 2) hhit_eq
    simp only [hgraph₁ w'' hw''U, hgraph₂ w'' hw'U, euclideanGraph, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] at h2
    exact ⟨hw'U, h2⟩
  have hS_ne_open : IsOpen S_ne := by
    rw [isOpen_iff_mem_nhds]
    intro w ⟨hwU, hgne⟩
    have hc1 := (hsm₁ w hwU).continuousAt
    have hc2 := (hsm₂ w hwU).continuousAt
    filter_upwards [hU_open.mem_nhds hwU, (hc1.sub hc2).eventually_ne (sub_ne_zero.mpr hgne)] with w' hw'U hne
    exact ⟨hw'U, sub_ne_zero.mp hne⟩
  have hne_all : ∀ w ∈ U, g₁ w ≠ g₂ w := by
    intro w hw hEq
    have hsub : U ⊆ S_eq ∪ S_ne := fun x hx => by
      by_cases h : g₁ x = g₂ x
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
    obtain ⟨z, -, hz1, hz2⟩ := hU_conn S_eq S_ne hS_eq_open hS_ne_open hsub
      ⟨w, hw, hw, hEq⟩ ⟨w₀, hw₀, hw₀, ne_of_lt h0⟩
    exact hz2.2 hz1.2
  have hdiff_cont : ContinuousOn (fun w => g₂ w - g₁ w) U := fun w hw =>
    ((hsm₂ w hw).continuousAt.sub (hsm₁ w hw).continuousAt).continuousWithinAt
  intro w hw
  by_contra hnot
  push Not at hnot
  have hlt : g₂ w - g₁ w < 0 := sub_neg.mpr (lt_of_le_of_ne hnot (hne_all w hw).symm)
  have hgt : 0 < g₂ w₀ - g₁ w₀ := sub_pos.mpr h0
  obtain ⟨w', hw'U, hw'0⟩ := hU_conn.intermediate_value hw hw₀ hdiff_cont ⟨hlt.le, hgt.le⟩
  exact hne_all w' hw'U (sub_eq_zero.mp hw'0).symm

/-- **T2b core**: a ball component `C = Σ_{c₀, R}` whose horizontal projection stays in `U` and
which contains a point outside `Φ '' U` is completely disjoint from `Φ '' U`. -/
theorem thin_slab_clopen_component_disjoint {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r β : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β)
    {U : Set ℂ} (hU : IsOpen U) {Φ : ℂ → M} {g : ℂ → ℝ}
    (hcont : ContinuousOn Φ U) (hsm : ∀ w ∈ U, ContDiffAt ℝ ∞ g w)
    (hgraph : ∀ w ∈ U, Y (Φ w) = euclideanGraph g w)
    {c₀ : M} {R : ℝ}
    (hball : ball (spatialGraphProjection 0 1 (Y c₀)) R ⊆ U)
    {q_out : M} (hq_out : q_out ∈ thinSlabExtrinsicBallComponent Y V c₀ R)
    (hq_not : q_out ∉ Φ '' U) :
    ∀ q ∈ thinSlabExtrinsicBallComponent Y V c₀ R,
      q ∉ Φ '' U ∧
      spatialGraphProjection 0 1 (Y q) ∈ U ∧
      Y q 2 ≠ g (spatialGraphProjection 0 1 (Y q)) := by
  set C : Set M := thinSlabExtrinsicBallComponent Y V c₀ R
  have hproj_in : ∀ q ∈ C, spatialGraphProjection 0 1 (Y q) ∈ U := by
    intro q hq
    apply hball
    rw [mem_ball, dist_eq_norm]
    have hlt : dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean (Y c₀)) < R :=
      mem_ball.mp (connectedComponentIn_subset _ _ hq).2
    exact (norm_spatialGraphProjection_sub_le_dist (Y q) (Y c₀)).trans_lt hlt
  have hO₁_open : IsOpen (Φ '' U) := thin_slab_horizontal_sheet_isOpen d hU hcont hsm hgraph
  let O₂ : Set M :=
    {q : M | spatialGraphProjection 0 1 (Y q) ∈ U ∧ Y q 2 ≠ g (spatialGraphProjection 0 1 (Y q))}
  have hproj_cont : Continuous (fun q : M => spatialGraphProjection 0 1 (Y q)) := by
    have heq : (fun q : M => spatialGraphProjection 0 1 (Y q)) = thinSlabHorizProjCLM ∘ Y := by
      funext q; exact (thinSlabHorizProjCLM_apply (Y q)).symm
    rw [heq]; exact thinSlabHorizProjCLM.continuous.comp d.closedEmbedding.continuous
  have hO₂_open : IsOpen O₂ := by
    rw [isOpen_iff_mem_nhds]
    intro q ⟨hqU, hqne⟩
    have hc1 : ContinuousAt (fun p : M => Y p 2) q :=
      ((continuous_apply 2).comp d.closedEmbedding.continuous).continuousAt
    have hc2 : ContinuousAt (fun p : M => g (spatialGraphProjection 0 1 (Y p))) q :=
      (hsm _ hqU).continuousAt.comp (f := fun p : M => spatialGraphProjection 0 1 (Y p))
        hproj_cont.continuousAt
    filter_upwards [hproj_cont.continuousAt.eventually (hU.mem_nhds hqU),
      (hc1.sub hc2).eventually_ne (sub_ne_zero.mpr hqne)] with p hpU hpne
    exact ⟨hpU, sub_ne_zero.mp hpne⟩
  have hsub : C ⊆ (Φ '' U) ∪ O₂ := by
    intro q hq
    have hqU := hproj_in q hq
    by_cases hEq : Y q 2 = g (spatialGraphProjection 0 1 (Y q))
    · left
      set w := spatialGraphProjection 0 1 (Y q)
      have hYq : Y q = Y (Φ w) := by
        rw [hgraph w hqU]
        ext j; fin_cases j
        · rfl
        · rfl
        · exact hEq
      exact ⟨w, hqU, (d.closedEmbedding.injective hYq).symm⟩
    · exact Or.inr ⟨hqU, hEq⟩
  have hq_out_O₂ : q_out ∈ O₂ := by
    rcases hsub hq_out with h1 | h2
    · exact (hq_not h1).elim
    · exact h2
  have hdisj : ∀ q ∈ C, q ∉ Φ '' U := by
    intro q hq hhit
    obtain ⟨p, -, hp1, hp2⟩ := isPreconnected_connectedComponentIn (Φ '' U) O₂ hO₁_open hO₂_open hsub
      ⟨q, hq, hhit⟩ ⟨q_out, hq_out, hq_out_O₂⟩
    obtain ⟨w, hwU, rfl⟩ := hp1
    have hproj : spatialGraphProjection 0 1 (Y (Φ w)) = w := by
      rw [hgraph w hwU, thinSlabHorizProj_euclideanGraph]
    have h2 : Y (Φ w) 2 = g w := by
      simp [hgraph w hwU, euclideanGraph]
    exact hp2.2 (by rwa [hproj])
  intro q hq
  rcases hsub hq with h1 | h2
  · exact (hdisj q hq h1).elim
  · exact ⟨hdisj q hq, h2.1, h2.2⟩

/-- **T2b (Component strictly above a horizontal graph sheet).** -/
theorem thin_slab_clopen_component_gt {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r β : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β)
    {U : Set ℂ} (hU : IsOpen U) {Φ : ℂ → M} {g : ℂ → ℝ}
    (hcont : ContinuousOn Φ U) (hsm : ∀ w ∈ U, ContDiffAt ℝ ∞ g w)
    (hgraph : ∀ w ∈ U, Y (Φ w) = euclideanGraph g w)
    {c₀ : M} {R : ℝ}
    (hball : ball (spatialGraphProjection 0 1 (Y c₀)) R ⊆ U)
    {q_out q₀ : M}
    (hq_out : q_out ∈ thinSlabExtrinsicBallComponent Y V c₀ R) (hq_not : q_out ∉ Φ '' U)
    (hq₀ : q₀ ∈ thinSlabExtrinsicBallComponent Y V c₀ R)
    (hgt : g (spatialGraphProjection 0 1 (Y q₀)) < Y q₀ 2) :
    ∀ q ∈ thinSlabExtrinsicBallComponent Y V c₀ R,
      g (spatialGraphProjection 0 1 (Y q)) < Y q 2 := by
  have hall := thin_slab_clopen_component_disjoint d hU hcont hsm hgraph hball hq_out hq_not
  have hproj_cont : Continuous (fun q : M => spatialGraphProjection 0 1 (Y q)) := by
    have heq : (fun q : M => spatialGraphProjection 0 1 (Y q)) = thinSlabHorizProjCLM ∘ Y := by
      funext q; exact (thinSlabHorizProjCLM_apply (Y q)).symm
    rw [heq]; exact thinSlabHorizProjCLM.continuous.comp d.closedEmbedding.continuous
  have hf_cont : ContinuousOn (fun q : M => Y q 2 - g (spatialGraphProjection 0 1 (Y q)))
      (thinSlabExtrinsicBallComponent Y V c₀ R) := by
    intro q hq
    have hc1 : ContinuousAt (fun p : M => Y p 2) q :=
      ((continuous_apply 2).comp d.closedEmbedding.continuous).continuousAt
    have hc2 : ContinuousAt (fun p : M => g (spatialGraphProjection 0 1 (Y p))) q :=
      (hsm _ (hall q hq).2.1).continuousAt.comp (f := fun p : M => spatialGraphProjection 0 1 (Y p))
        hproj_cont.continuousAt
    exact (hc1.sub hc2).continuousWithinAt
  intro q hq
  by_contra hnot
  push Not at hnot
  have hlt : Y q 2 - g (spatialGraphProjection 0 1 (Y q)) < 0 :=
    sub_neg.mpr (lt_of_le_of_ne hnot (hall q hq).2.2)
  obtain ⟨p, hpC, hp0⟩ := isPreconnected_connectedComponentIn.intermediate_value hq hq₀ hf_cont
    ⟨hlt.le, (sub_pos.mpr hgt).le⟩
  exact (hall p hpC).2.2 (sub_eq_zero.mp hp0)

/-- **T2b (Component strictly below a horizontal graph sheet).** -/
theorem thin_slab_clopen_component_lt {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r β : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β)
    {U : Set ℂ} (hU : IsOpen U) {Φ : ℂ → M} {g : ℂ → ℝ}
    (hcont : ContinuousOn Φ U) (hsm : ∀ w ∈ U, ContDiffAt ℝ ∞ g w)
    (hgraph : ∀ w ∈ U, Y (Φ w) = euclideanGraph g w)
    {c₀ : M} {R : ℝ}
    (hball : ball (spatialGraphProjection 0 1 (Y c₀)) R ⊆ U)
    {q_out q₀ : M}
    (hq_out : q_out ∈ thinSlabExtrinsicBallComponent Y V c₀ R) (hq_not : q_out ∉ Φ '' U)
    (hq₀ : q₀ ∈ thinSlabExtrinsicBallComponent Y V c₀ R)
    (hlt : Y q₀ 2 < g (spatialGraphProjection 0 1 (Y q₀))) :
    ∀ q ∈ thinSlabExtrinsicBallComponent Y V c₀ R,
      Y q 2 < g (spatialGraphProjection 0 1 (Y q)) := by
  have hall := thin_slab_clopen_component_disjoint d hU hcont hsm hgraph hball hq_out hq_not
  have hproj_cont : Continuous (fun q : M => spatialGraphProjection 0 1 (Y q)) := by
    have heq : (fun q : M => spatialGraphProjection 0 1 (Y q)) = thinSlabHorizProjCLM ∘ Y := by
      funext q; exact (thinSlabHorizProjCLM_apply (Y q)).symm
    rw [heq]; exact thinSlabHorizProjCLM.continuous.comp d.closedEmbedding.continuous
  have hf_cont : ContinuousOn (fun q : M => g (spatialGraphProjection 0 1 (Y q)) - Y q 2)
      (thinSlabExtrinsicBallComponent Y V c₀ R) := by
    intro q hq
    have hc1 : ContinuousAt (fun p : M => Y p 2) q :=
      ((continuous_apply 2).comp d.closedEmbedding.continuous).continuousAt
    have hc2 : ContinuousAt (fun p : M => g (spatialGraphProjection 0 1 (Y p))) q :=
      (hsm _ (hall q hq).2.1).continuousAt.comp (f := fun p : M => spatialGraphProjection 0 1 (Y p))
        hproj_cont.continuousAt
    exact (hc2.sub hc1).continuousWithinAt
  intro q hq
  by_contra hnot
  push Not at hnot
  have hneg : g (spatialGraphProjection 0 1 (Y q)) - Y q 2 < 0 :=
    sub_neg.mpr (lt_of_le_of_ne hnot (hall q hq).2.2.symm)
  obtain ⟨p, hpC, hp0⟩ := isPreconnected_connectedComponentIn.intermediate_value hq hq₀ hf_cont
    ⟨hneg.le, (sub_pos.mpr hlt).le⟩
  exact (hall p hpC).2.2 (sub_eq_zero.mp hp0).symm

/-! ## T3: Single-valued horizontal sheets on half-annuli and convex mid-strips -/

/-- Open half-annulus centered at `y'` oriented along direction `exp (θ_mid * I)`. -/
def thinSlabHalfAnnulus (y' : ℂ) (ρ₁ ρ₂ θ_mid : ℝ) : Set ℂ :=
  {w : ℂ | 0 < ((w - y') * exp (-((θ_mid : ℂ) * I))).re ∧ ρ₁ < ‖w - y'‖ ∧ ‖w - y'‖ < ρ₂}

theorem isOpen_thinSlabHalfAnnulus (y' : ℂ) (ρ₁ ρ₂ θ_mid : ℝ) :
    IsOpen (thinSlabHalfAnnulus y' ρ₁ ρ₂ θ_mid) := by
  have hc1 : Continuous (fun w : ℂ => ((w - y') * exp (-((θ_mid : ℂ) * I))).re) :=
    Complex.continuous_re.comp ((continuous_id.sub continuous_const).mul continuous_const)
  have hc2 : Continuous (fun w : ℂ => ‖w - y'‖) := (continuous_id.sub continuous_const).norm
  exact (isOpen_lt continuous_const hc1).inter
    ((isOpen_lt continuous_const hc2).inter (isOpen_lt hc2 continuous_const))

/-- Single-valued log coordinate `L w = log ((w - y') * exp (-i θ_mid)) + i θ_mid` on
`thinSlabHalfAnnulus y' ρ₁ ρ₂ θ_mid`. -/
def thinSlabHalfLog (y' : ℂ) (θ_mid : ℝ) (w : ℂ) : ℂ :=
  Complex.log ((w - y') * exp (-((θ_mid : ℂ) * I))) + (θ_mid : ℂ) * I

/-- **T3a (Single-valued smooth horizontal sheet on an open half-annulus).** -/
theorem thin_slab_horizontal_multigraph_sheet_on_halfplane
    {M : Type} [TopologicalSpace M] {Y : M → Fin 3 → ℝ} {κ : M → ℝ}
    {y : M} {Ψ_h : ℂ → M} {u_h : ℂ → ℝ} {ρ₁ ρ₂ α_h ε_h θ_mid : ℝ} {N_h : ℕ}
    (mg_h : AlmostFlatMultigraph (fun q => Y q - Y y) κ
      (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) Ψ_h u_h ρ₁ ρ₂ α_h N_h ε_h)
    (hρ₁ : 0 < ρ₁)
    (hθ₁ : α_h + Real.pi / 2 ≤ θ_mid)
    (hθ₂ : θ_mid ≤ α_h + 2 * Real.pi * (N_h : ℝ) - Real.pi / 2) :
    let y' : ℂ := spatialGraphProjection 0 1 (Y y)
    let U : Set ℂ := thinSlabHalfAnnulus y' ρ₁ ρ₂ θ_mid
    let L : ℂ → ℂ := thinSlabHalfLog y' θ_mid
    (∀ w ∈ U, L w ∈ almostFlatLogRegion ρ₁ ρ₂ α_h N_h) ∧
    (∀ w ∈ U, ContDiffAt ℝ ∞ L w) ∧
    ContinuousOn (Ψ_h ∘ L) U ∧
    (∀ w ∈ U, ContDiffAt ℝ ∞ (fun z => Y y 2 + u_h (L z)) w) ∧
    (∀ w ∈ U, Y (Ψ_h (L w)) = euclideanGraph (fun z => Y y 2 + u_h (L z)) w) := by
  intro y' U L
  have hnorm_e : ‖exp (-((θ_mid : ℂ) * I))‖ = 1 := by
    rw [Complex.norm_exp]; simp
  have hL_mem : ∀ w ∈ U, L w ∈ almostFlatLogRegion ρ₁ ρ₂ α_h N_h := by
    intro w ⟨hre_pos, hlow, hhigh⟩
    set ζ : ℂ := (w - y') * exp (-((θ_mid : ℂ) * I))
    have harg : |Complex.arg ζ| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre_pos)
    have hre_L : (L w).re = Real.log ‖w - y'‖ := by
      simp [L, thinSlabHalfLog, Complex.log_re, hnorm_e]
    have him_L : (L w).im = Complex.arg ζ + θ_mid := by
      simp [L, thinSlabHalfLog, Complex.log_im]; rfl
    have harg' := abs_lt.mp harg
    refine ⟨by rw [hre_L]; exact Real.log_lt_log hρ₁ hlow,
      by rw [hre_L]; exact Real.log_lt_log (hρ₁.trans hlow) hhigh,
      by rw [him_L]; linarith only [harg'.1, hθ₁],
      by rw [him_L]; linarith only [harg'.2, hθ₂]⟩
  have hL_sm : ∀ w ∈ U, ContDiffAt ℝ ∞ L w := by
    intro w ⟨hre_pos, _, _⟩
    have hlin : ContDiffAt ℝ ∞ (fun z : ℂ => (z - y') * exp (-((θ_mid : ℂ) * I))) w :=
      ((contDiffAt_id (𝕜 := ℂ)).sub contDiffAt_const |>.mul contDiffAt_const).restrict_scalars ℝ
    have hslit : (w - y') * exp (-((θ_mid : ℂ) * I)) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl hre_pos)
    have hlog : ContDiffAt ℝ ∞ Complex.log ((w - y') * exp (-((θ_mid : ℂ) * I))) :=
      ((analyticAt_id (𝕜 := ℂ)).clog hslit).contDiffAt.restrict_scalars ℝ
    have hcomp : ContDiffAt ℝ ∞ (Complex.log ∘ fun z : ℂ => (z - y') * exp (-((θ_mid : ℂ) * I))) w :=
      ContDiffAt.comp w hlog hlin
    exact hcomp.add contDiffAt_const
  have hcont_Φ : ContinuousOn (Ψ_h ∘ L) U :=
    mg_h.continuous.comp (fun w hw => (hL_sm w hw).continuousAt.continuousWithinAt) hL_mem
  have hsm_g : ∀ w ∈ U, ContDiffAt ℝ ∞ (fun z => Y y 2 + u_h (L z)) w := fun w hw =>
    contDiffAt_const.add ((mg_h.smooth _ (hL_mem w hw)).comp w (hL_sm w hw))
  have hgraph_g : ∀ w ∈ U, Y (Ψ_h (L w)) = euclideanGraph (fun z => Y y 2 + u_h (L z)) w := by
    intro w hw
    have hre_pos := hw.1
    set ζ : ℂ := (w - y') * exp (-((θ_mid : ℂ) * I))
    have hζ_ne : ζ ≠ 0 := by intro h0; rw [h0, zero_re] at hre_pos; exact lt_irrefl 0 hre_pos
    have hexp_L : exp (L w) = w - y' := by
      dsimp only [L, thinSlabHalfLog]
      rw [exp_add, Complex.exp_log hζ_ne]
      dsimp only [ζ]
      rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
    have hmg := mg_h.graph (L w) (hL_mem w hw)
    change Y (Ψ_h (L w)) - Y y = logarithmicGraph u_h (L w) at hmg
    have hsub0 : Y (Ψ_h (L w)) 0 - Y y 0 = (w - y').re := by
      have h := congrFun hmg 0; simpa [logarithmicGraph, hexp_L] using h
    have hsub1 : Y (Ψ_h (L w)) 1 - Y y 1 = (w - y').im := by
      have h := congrFun hmg 1; simpa [logarithmicGraph, hexp_L] using h
    have hsub2 : Y (Ψ_h (L w)) 2 - Y y 2 = u_h (L w) := by
      have h := congrFun hmg 2; simpa [logarithmicGraph] using h
    ext j; fin_cases j
    · simp only [euclideanGraph]; change Y (Ψ_h (L w)) 0 = w.re
      simp [y', spatialGraphProjection] at hsub0; linarith only [hsub0]
    · simp only [euclideanGraph]; change Y (Ψ_h (L w)) 1 = w.im
      simp [y', spatialGraphProjection] at hsub1; linarith only [hsub1]
    · simp only [euclideanGraph]; change Y (Ψ_h (L w)) 2 = Y y 2 + u_h (L w)
      linarith only [hsub2]
  exact ⟨hL_mem, hL_sm, hcont_Φ, hsm_g, hgraph_g⟩

/-- **T3b (Convex open mid-strip between two centers `z₁ ≠ z₂`).** -/
def thinSlabMidStrip (c₀ : ℂ) (R_out : ℝ) (z₁ : ℂ) (r₁ : ℝ) (z₂ : ℂ) (r₂ : ℝ) : Set ℂ :=
  let e : ℂ := (z₂ - z₁) / (‖z₂ - z₁‖ : ℂ)
  {w : ℂ | ‖w - c₀‖ < R_out ∧ r₁ < ((w - z₁) * e⁻¹).re ∧ ((w - z₁) * e⁻¹).re < ‖z₂ - z₁‖ - r₂}

theorem isOpen_thinSlabMidStrip (c₀ : ℂ) (R_out : ℝ) (z₁ : ℂ) (r₁ : ℝ) (z₂ : ℂ) (r₂ : ℝ) :
    IsOpen (thinSlabMidStrip c₀ R_out z₁ r₁ z₂ r₂) := by
  let e : ℂ := (z₂ - z₁) / (‖z₂ - z₁‖ : ℂ)
  have hc0 : Continuous (fun w : ℂ => ‖w - c₀‖) := (continuous_id.sub continuous_const).norm
  have hc1 : Continuous (fun w : ℂ => ((w - z₁) * e⁻¹).re) :=
    Complex.continuous_re.comp ((continuous_id.sub continuous_const).mul continuous_const)
  exact (isOpen_lt hc0 continuous_const).inter
    ((isOpen_lt continuous_const hc1).inter (isOpen_lt hc1 continuous_const))

theorem convex_thinSlabMidStrip (c₀ : ℂ) (R_out : ℝ) (z₁ : ℂ) (r₁ : ℝ) (z₂ : ℂ) (r₂ : ℝ) :
    Convex ℝ (thinSlabMidStrip c₀ R_out z₁ r₁ z₂ r₂) := by
  let e : ℂ := (z₂ - z₁) / (‖z₂ - z₁‖ : ℂ)
  intro x hx y hy a b ha hb hab
  have hmix_lt : ∀ {c u v : ℝ}, c < u → c < v → c < a * u + b * v := fun {c u v} hu hv => by
    by_cases ha0 : a = 0
    · subst ha0; have hb1 : b = 1 := by linarith only [hab]
      rw [hb1]; linarith only [hv]
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have h1 : a * c < a * u := mul_lt_mul_of_pos_left hu ha_pos
      have h2 : b * c ≤ b * v := mul_le_mul_of_nonneg_left hv.le hb
      have hsum : a * c + b * c = c := by linear_combination c * hab
      linarith only [h1, h2, hsum]
  have hmix_gt : ∀ {c u v : ℝ}, u < c → v < c → a * u + b * v < c := fun {c u v} hu hv => by
    by_cases ha0 : a = 0
    · subst ha0; have hb1 : b = 1 := by linarith only [hab]
      rw [hb1]; linarith only [hv]
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have h1 : a * u < a * c := mul_lt_mul_of_pos_left hu ha_pos
      have h2 : b * v ≤ b * c := mul_le_mul_of_nonneg_left hv.le hb
      have hsum : a * c + b * c = c := by linear_combination c * hab
      linarith only [h1, h2, hsum]
  have hlin : ((a • x + b • y - z₁) * e⁻¹).re =
      a * ((x - z₁) * e⁻¹).re + b * ((y - z₁) * e⁻¹).re := by
    have hcomb : a • x + b • y - z₁ = (a : ℂ) * (x - z₁) + (b : ℂ) * (y - z₁) := by
      simp only [Complex.real_smul]
      have h1 : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
      linear_combination z₁ * h1
    rw [hcomb, add_mul, mul_assoc, mul_assoc, add_re, mul_re, mul_re]
    simp
  refine ⟨?_, by rw [hlin]; exact hmix_lt hx.2.1 hy.2.1, by rw [hlin]; exact hmix_gt hx.2.2 hy.2.2⟩
  have hball : a • x + b • y ∈ ball c₀ R_out :=
    convex_ball c₀ R_out (mem_ball.mpr (by simpa [dist_eq_norm] using hx.1))
      (mem_ball.mpr (by simpa [dist_eq_norm] using hy.1)) ha hb hab
  simpa [mem_ball, dist_eq_norm] using hball

/-- Every `w ∈ thinSlabMidStrip` lies in BOTH half-annuli around `z₁` (direction `e`) and
`z₂` (direction `-e`). -/
theorem thinSlabMidStrip_mem_halfAnnuli {c₀ z₁ z₂ : ℂ} {R_out r₁ r₂ ρ₂₁ ρ₂₂ θ₁ θ₂ : ℝ}
    (hne : z₁ ≠ z₂) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (he₁ : exp ((θ₁ : ℂ) * I) = (z₂ - z₁) / (‖z₂ - z₁‖ : ℂ))
    (he₂ : exp ((θ₂ : ℂ) * I) = -((z₂ - z₁) / (‖z₂ - z₁‖ : ℂ)))
    (hR₁ : R_out + ‖c₀ - z₁‖ ≤ ρ₂₁) (hR₂ : R_out + ‖c₀ - z₂‖ ≤ ρ₂₂)
    {w : ℂ} (hw : w ∈ thinSlabMidStrip c₀ R_out z₁ r₁ z₂ r₂) :
    w ∈ thinSlabHalfAnnulus z₁ r₁ ρ₂₁ θ₁ ∧ w ∈ thinSlabHalfAnnulus z₂ r₂ ρ₂₂ θ₂ := by
  set e : ℂ := (z₂ - z₁) / (‖z₂ - z₁‖ : ℂ)
  have hd_pos : 0 < ‖z₂ - z₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  have he_norm : ‖e‖ = 1 := by
    dsimp only [e]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hd_pos.le, div_self hd_pos.ne']
  have he_inv1 : exp (-((θ₁ : ℂ) * I)) = e⁻¹ := by rw [exp_neg, he₁]
  have he_inv2 : exp (-((θ₂ : ℂ) * I)) = (-e)⁻¹ := by rw [exp_neg, he₂]
  have hz₂_z₁_e : (z₂ - z₁) * e⁻¹ = (‖z₂ - z₁‖ : ℂ) := by
    dsimp only [e]
    have hne_c : (z₂ - z₁) ≠ 0 := sub_ne_zero.mpr hne.symm
    field_simp [hne_c, hd_pos.ne']
  have hre2 : ((w - z₂) * (-e)⁻¹).re = ‖z₂ - z₁‖ - ((w - z₁) * e⁻¹).re := by
    have h1 : (w - z₂) * (-e)⁻¹ = (z₂ - z₁) * e⁻¹ - (w - z₁) * e⁻¹ := by
      rw [inv_neg]; ring
    rw [h1, hz₂_z₁_e, sub_re, ofReal_re]
  have hnorm1 : ‖w - z₁‖ = ‖(w - z₁) * e⁻¹‖ := by rw [norm_mul, norm_inv, he_norm, inv_one, mul_one]
  have hnorm2 : ‖w - z₂‖ = ‖(w - z₂) * (-e)⁻¹‖ := by
    rw [norm_mul, norm_inv, norm_neg, he_norm, inv_one, mul_one]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [he_inv1]; linarith only [hw.2.1, hr₁]
  · rw [hnorm1]; exact lt_of_lt_of_le hw.2.1 (Complex.re_le_norm _)
  · have htri := norm_add_le (w - c₀) (c₀ - z₁)
    rw [sub_add_sub_cancel] at htri; linarith only [htri, hw.1, hR₁]
  · rw [he_inv2, hre2]; linarith only [hw.2.2, hr₂]
  · rw [hnorm2]; exact lt_of_lt_of_le (by linarith only [hre2, hw.2.2]) (Complex.re_le_norm _)
  · have htri := norm_add_le (w - c₀) (c₀ - z₂)
    rw [sub_add_sub_cancel] at htri; linarith only [htri, hw.1, hR₂]

/-! ## T4: Globally re-graphed horizontal pair graph with Node C4 separation -/

/-- Bundled horizontal re-graphing of a `ThinSlabPairGraph` on `R_loc`, carrying Node B4
scale/tilt control and Node C4 separation lower bound directly on the horizontal sheets. -/
structure ThinSlabHorizontalPairGraph {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r : ℝ}
    (c : ThinSlabPart3Constants) (d : ThinSlabVerticalDisk M Y V r c.β₀)
    {y : M} {s R_loc : ℝ} (g : ThinSlabPairGraph d y s R_loc part3N c.ε c.C₂ c.C₃) where
  w_map : ℂ → ℂ
  u_h : ℂ → ℝ
  α_h : ℝ
  mg_h : AlmostFlatMultigraph (fun q => Y q - Y y) (surfaceCurvatureScale Y)
    (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ)) (g.Ψ ∘ w_map) u_h
    (2 * s) (R_loc / (4 * c.C₂)) α_h (part3N - 5) (2 * (1 / 1000 + c.ε))
  mapsTo_w : MapsTo w_map
    (almostFlatLogRegion (2 * s) (R_loc / (4 * c.C₂)) α_h (part3N - 5))
    (almostFlatLogRegion s (R_loc / (2 * c.C₂)) (g.α + 4 * Real.pi) (part3N - 4))
  hs_Cbar : s ≤ (R_loc / 2) / c.Cbar
  htilt_g : Real.sqrt ((g.T ![0, 0, 1] 0) ^ 2 + (g.T ![0, 0, 1] 1) ^ 2) ≤ 1 / 1000
  sep_sign :
    (∀ ξ ∈ almostFlatLogRegion (2 * s) (R_loc / (4 * c.C₂)) α_h (part3N - 5),
      ξ + logarithmicGraphStep ∈ almostFlatLogRegion (2 * s) (R_loc / (4 * c.C₂)) α_h (part3N - 5) →
      0 < sublinearSepSeparation u_h ξ) ∨
    (∀ ξ ∈ almostFlatLogRegion (2 * s) (R_loc / (4 * c.C₂)) α_h (part3N - 5),
      ξ + logarithmicGraphStep ∈ almostFlatLogRegion (2 * s) (R_loc / (4 * c.C₂)) α_h (part3N - 5) →
      sublinearSepSeparation u_h ξ < 0)
  sep_lower : ∀ (ρ θ : ℝ),
    4 * s ≤ ρ → Real.exp (part3SepSheets + 1) * ρ < R_loc / (4 * c.C₂) →
    α_h + Real.pi * part3SepSheets + 2 * Real.pi + 2 ≤ θ →
    θ ≤ α_h + 2 * Real.pi * ((part3N - 5 : ℕ) : ℝ) - (Real.pi * part3SepSheets + 4 * Real.pi + 2) →
    (c.C₃ / (2 * part3HarnackFactor)) * (s / ρ) ^ part3SepExp * s ≤
      |sublinearSepSeparation u_h ((Real.log ρ : ℂ) + (θ : ℂ) * I)|

/-- **T4 (Global horizontal re-graphing + Node C4 separation directly on `mg_h`).** -/
theorem thin_slab_horizontal_regraph_with_sep {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r : ℝ}
    (c : ThinSlabPart3Constants) (d : ThinSlabVerticalDisk M Y V r c.β₀)
    {y : M} {s R_loc : ℝ} (hy : y ∈ V) (hs : 0 < s) (hR_lo : r / 16 ≤ R_loc)
    (hscale : 4 * c.C₂ * s < R_loc)
    (g : ThinSlabPairGraph d y s R_loc part3N c.ε c.C₂ c.C₃) :
    Nonempty (ThinSlabHorizontalPairGraph c d g) := by
  have hC₂ : 8 ≤ c.C₂ := c.hC₂
  have hC₃ : 0 < c.C₃ := c.hC₃
  have hCb : 32 ≤ c.C_b := c.hCb
  have hN30 : 30 ≤ part3N := part3N_ge_30
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hNS10 : 10 < part3SepSheets := part3SepSheets_gt_ten
  have hNsep : 2 * part3SepSheets + 24 ≤ (part3N : ℝ) := part3N_ge_sep
  have hr : 0 < r := d.r_pos
  have hR_pos : 0 < R_loc := by linarith only [hR_lo, hr]
  obtain ⟨hs_Cbar, htilt_g, -⟩ := g.uts_outer_tilt_and_scale c d hy hs hR_lo hscale
  have hCbar_sep : 256 * c.C₂ * Real.exp (part3SepSheets + 2) * c.C_b ≤ c.Cbar := c.hCbar_ge_sepDom
  have hCbar_pos : 0 < c.Cbar := by
    have h1 : 0 < 256 * c.C₂ * Real.exp (part3SepSheets + 2) * c.C_b := by positivity
    linarith only [h1, hCbar_sep]
  have hs_Cbar_mul : s * c.Cbar ≤ R_loc / 2 := (le_div_iff₀ hCbar_pos).mp hs_Cbar
  -- Restrict `g.mg` to `[s, R_loc/(2 C₂)] × (g.α + 4π, g.α + 4π + 2π(part3N - 4))`.
  have hsub_res : almostFlatLogRegion s (R_loc / (2 * c.C₂)) (g.α + 4 * Real.pi) (part3N - 4) ⊆
      almostFlatLogRegion (s / 4) (R_loc / (2 * c.C₂)) g.α part3N := by
    intro w hw
    have hcast : ((part3N - 4 : ℕ) : ℝ) = (part3N : ℝ) - 4 := by
      simpa using Nat.cast_sub (R := ℝ) (show 4 ≤ part3N by omega)
    have him2 : w.im < g.α + 4 * Real.pi + 2 * Real.pi * ((part3N : ℝ) - 4) := by
      simpa [hcast] using hw.2.2.2
    refine ⟨lt_trans (Real.log_lt_log (by positivity) (by linarith only [hs])) hw.1, hw.2.1,
      by linarith only [hw.2.2.1, hpi], by linarith only [him2, hpi]⟩
  let mg_res : AlmostFlatMultigraph (fun q => Y q - Y y) (surfaceCurvatureScale Y) g.T g.Ψ g.u
      s (R_loc / (2 * c.C₂)) (g.α + 4 * Real.pi) (part3N - 4) c.ε :=
    { orthogonal := g.mg.orthogonal
      continuous := g.mg.continuous.mono hsub_res
      graph := fun w hw => g.mg.graph w (hsub_res hw)
      smooth := fun w hw => g.mg.smooth w (hsub_res hw)
      minimal := fun w hw => g.mg.minimal w (hsub_res hw)
      gradient := fun w hw => g.mg.gradient w (hsub_res hw)
      curvature := fun w hw => g.mg.curvature w (hsub_res hw) }
  have h4s_lt : 4 * s < R_loc / (2 * c.C₂) := by
    rw [lt_div_iff₀ (by linarith only [hC₂])]
    have h1 : 16 * c.C₂ < c.Cbar := by
      have hexp1 : 1 ≤ Real.exp (part3SepSheets + 2) := Real.one_le_exp (by linarith only [hNS10])
      have h2 : 256 * c.C₂ * 1 * 32 ≤ 256 * c.C₂ * Real.exp (part3SepSheets + 2) * c.C_b := by
        have ha : 0 < 256 * c.C₂ := by linarith only [hC₂]
        have hb : 1 * 32 ≤ Real.exp (part3SepSheets + 2) * c.C_b := by nlinarith only [hexp1, hCb]
        nlinarith only [ha, hb]
      linarith only [h2, hCbar_sep, hC₂]
    have h2 : 4 * s * (2 * c.C₂) = s * (8 * c.C₂) := by ring
    nlinarith only [h1, h2, hs, hs_Cbar_mul, hR_pos]
  have hheight_res : ∀ w ∈ almostFlatLogRegion s (R_loc / (2 * c.C₂)) (g.α + 4 * Real.pi) (part3N - 4),
      |g.u w| ≤ 4 * Real.exp w.re := fun w hw =>
    g.height_linear_bound (by omega) hs (by linarith only [hC₂]) hscale
      c.hε_pos.le (c.hε_height_budget.trans (by norm_num)) w (hsub_res hw) hw.1.le
  obtain ⟨w_map, u_h, α_h, mg_h_raw, hmaps_w, hsep_raw⟩ :=
    thin_slab_multigraph_regraph_horizontal mg_res c.hε_pos.le c.hε_le_1000
      (by norm_num : (0 : ℝ) ≤ 1 / 1000) le_rfl htilt_g hs h4s_lt (by omega) hheight_res
  have hdiv_eq : (R_loc / (2 * c.C₂)) / 2 = R_loc / (4 * c.C₂) := by ring
  have hNsub_eq : part3N - 4 - 1 = part3N - 5 := by omega
  rw [hdiv_eq, hNsub_eq] at mg_h_raw hmaps_w hsep_raw
  set Ω_h : Set ℂ := almostFlatLogRegion (2 * s) (R_loc / (4 * c.C₂)) α_h (part3N - 5)
  set Ω_h1 : Set ℂ := almostFlatLogRegion (2 * s) (R_loc / (4 * c.C₂)) α_h (part3N - 6)
  have hN2_cast : ((part3N - 5 : ℕ) : ℝ) = (part3N : ℝ) - 5 := by
    simpa using Nat.cast_sub (R := ℝ) (show 5 ≤ part3N by omega)
  have hN3_cast : ((part3N - 6 : ℕ) : ℝ) = (part3N : ℝ) - 6 := by
    simpa using Nat.cast_sub (R := ℝ) (show 6 ≤ part3N by omega)
  have hΩ_h1_pair : ∀ ξ ∈ Ω_h1, ξ ∈ Ω_h ∧ ξ + logarithmicGraphStep ∈ Ω_h := by
    intro ξ hξ
    have him2 : ξ.im < α_h + 2 * Real.pi * ((part3N : ℝ) - 6) := by simpa [hN3_cast] using hξ.2.2.2
    refine ⟨⟨hξ.1, hξ.2.1, hξ.2.2.1, by rw [hN2_cast]; linarith only [him2, hpi]⟩,
      ⟨by simpa [logarithmicGraphStep] using hξ.1, by simpa [logarithmicGraphStep] using hξ.2.1,
       by simp [logarithmicGraphStep]; linarith only [hξ.2.2.1, hpi],
       by simp [logarithmicGraphStep]; rw [hN2_cast]; linarith only [him2]⟩⟩
  have hΩ_h1_back : ∀ ξ ∈ Ω_h, ξ + logarithmicGraphStep ∈ Ω_h → ξ ∈ Ω_h1 := by
    intro ξ hξ hξ2
    refine ⟨hξ.1, hξ.2.1, hξ.2.2.1, ?_⟩
    rw [hN3_cast]
    have h := hξ2.2.2.2; rw [hN2_cast] at h; simp [logarithmicGraphStep] at h; linarith only [h]
  -- Nonvanishing & constant strict sign of `sublinearSepSeparation u_h` on `Ω_h1`.
  have hsep_h_ne : ∀ ξ ∈ Ω_h1, sublinearSepSeparation u_h ξ ≠ 0 := by
    intro ξ hξ h0
    obtain ⟨w', hw'_res, hw'2_res, -, hle⟩ := hsep_raw ξ (hΩ_h1_pair ξ hξ).1 (hΩ_h1_pair ξ hξ).2
    rw [h0, abs_zero] at hle
    have hw'_0 : sublinearSepSeparation g.u w' = 0 := abs_nonpos_iff.mp (by linarith only [hle])
    exact g.sep_ne_zero (hsub_res hw'_res) (hsub_res hw'2_res) hw'_0
  have hsep_sign : (∀ ξ ∈ Ω_h, ξ + logarithmicGraphStep ∈ Ω_h → 0 < sublinearSepSeparation u_h ξ) ∨
      (∀ ξ ∈ Ω_h, ξ + logarithmicGraphStep ∈ Ω_h → sublinearSepSeparation u_h ξ < 0) := by
    have hconv : Convex ℝ Ω_h1 := by
      intro x hx y' hy' a b ha hb hab
      have hre : (a • x + b • y').re = a * x.re + b * y'.re := by simp
      have him : (a • x + b • y').im = a * x.im + b * y'.im := by simp
      have hmix_lt : ∀ {c₀ u v : ℝ}, c₀ < u → c₀ < v → c₀ < a * u + b * v := fun {c₀ u v} hu hv => by
        by_cases ha0 : a = 0
        · subst ha0; have hb1 : b = 1 := by linarith only [hab]
          rw [hb1]; linarith only [hv]
        · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
          have h1 : a * c₀ < a * u := mul_lt_mul_of_pos_left hu ha_pos
          have h2 : b * c₀ ≤ b * v := mul_le_mul_of_nonneg_left hv.le hb
          have hsum : a * c₀ + b * c₀ = c₀ := by linear_combination c₀ * hab
          linarith only [h1, h2, hsum]
      have hmix_gt : ∀ {c₀ u v : ℝ}, u < c₀ → v < c₀ → a * u + b * v < c₀ := fun {c₀ u v} hu hv => by
        by_cases ha0 : a = 0
        · subst ha0; have hb1 : b = 1 := by linarith only [hab]
          rw [hb1]; linarith only [hv]
        · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
          have h1 : a * u < a * c₀ := mul_lt_mul_of_pos_left hu ha_pos
          have h2 : b * v ≤ b * c₀ := mul_le_mul_of_nonneg_left hv.le hb
          have hsum : a * c₀ + b * c₀ = c₀ := by linear_combination c₀ * hab
          linarith only [h1, h2, hsum]
      exact ⟨by rw [hre]; exact hmix_lt hx.1 hy'.1, by rw [hre]; exact hmix_gt hx.2.1 hy'.2.1,
        by rw [him]; exact hmix_lt hx.2.2.1 hy'.2.2.1, by rw [him]; exact hmix_gt hx.2.2.2 hy'.2.2.2⟩
    have hcont : ContinuousOn (sublinearSepSeparation u_h) Ω_h1 := fun ξ hξ =>
      (((mg_h_raw.smooth _ (hΩ_h1_pair ξ hξ).2).continuousAt.comp
          (f := fun z : ℂ => z + logarithmicGraphStep) (continuousAt_id.add continuousAt_const)).sub
        (mg_h_raw.smooth _ (hΩ_h1_pair ξ hξ).1).continuousAt).continuousWithinAt
    set ξ_pt : ℂ := (Real.log (4 * s) : ℂ) + ((α_h + Real.pi : ℝ) : ℂ) * I
    have h4s_lt_out : 4 * s < R_loc / (4 * c.C₂) := by
      rw [lt_div_iff₀ (by linarith only [hC₂])]
      have h1 : 32 * c.C₂ < c.Cbar := by
        have hexp1 : 1 ≤ Real.exp (part3SepSheets + 2) := Real.one_le_exp (by linarith only [hNS10])
        have ha : 0 < 256 * c.C₂ := by linarith only [hC₂]
        have hb : 1 * 32 ≤ Real.exp (part3SepSheets + 2) * c.C_b := by nlinarith only [hexp1, hCb]
        have h2 : 256 * c.C₂ * 32 ≤ 256 * c.C₂ * Real.exp (part3SepSheets + 2) * c.C_b := by
          nlinarith only [ha, hb]
        linarith only [h2, hCbar_sep, hC₂]
      have h2 : 4 * s * (4 * c.C₂) = s * (16 * c.C₂) := by ring
      nlinarith only [h1, h2, hs, hs_Cbar_mul, hR_pos]
    have hξ_pt : ξ_pt ∈ Ω_h1 := by
      refine ⟨by simp [ξ_pt]; exact Real.log_lt_log (by positivity) (by linarith only [hs]),
        by simp [ξ_pt]; exact Real.log_lt_log (by positivity) h4s_lt_out,
        by simp [ξ_pt]; linarith only [hpi],
        by simp [ξ_pt]; rw [hN3_cast]; have : (30 : ℝ) ≤ (part3N : ℝ) := by exact_mod_cast hN30
           nlinarith only [this, hpi]⟩
    rcases lt_or_gt_of_ne (hsep_h_ne ξ_pt hξ_pt) with hneg | hpos
    · right; intro ξ hξ hξ2; have h1 := hΩ_h1_back ξ hξ hξ2
      by_contra hnot; push Not at hnot
      have hpos' : 0 < sublinearSepSeparation u_h ξ := lt_of_le_of_ne hnot (hsep_h_ne ξ h1).symm
      obtain ⟨z, hz1, hz0⟩ := hconv.isPreconnected.intermediate_value hξ_pt h1 hcont ⟨hneg.le, hpos'.le⟩
      exact hsep_h_ne z hz1 hz0
    · left; intro ξ hξ hξ2; have h1 := hΩ_h1_back ξ hξ hξ2
      by_contra hnot; push Not at hnot
      have hneg' : sublinearSepSeparation u_h ξ < 0 := lt_of_le_of_ne hnot (hsep_h_ne ξ h1)
      obtain ⟨z, hz1, hz0⟩ := hconv.isPreconnected.intermediate_value h1 hξ_pt hcont ⟨hneg'.le, hpos.le⟩
      exact hsep_h_ne z hz1 hz0
  -- Bridge inner separation at `r_in = 4 * s` from `g.mg` to `mg_h` via Harnack, then Node C4.
  have hsep_lower : ∀ (ρ θ : ℝ),
      4 * s ≤ ρ → Real.exp (part3SepSheets + 1) * ρ < R_loc / (4 * c.C₂) →
      α_h + Real.pi * part3SepSheets + 2 * Real.pi + 2 ≤ θ →
      θ ≤ α_h + 2 * Real.pi * ((part3N - 5 : ℕ) : ℝ) - (Real.pi * part3SepSheets + 4 * Real.pi + 2) →
      (c.C₃ / (2 * part3HarnackFactor)) * (s / ρ) ^ part3SepExp * s ≤
        |sublinearSepSeparation u_h ((Real.log ρ : ℂ) + (θ : ℂ) * I)| := by
    intro ρ θ hρ_low hρ_high hθ₁ hθ₂
    have hρ_pos : 0 < ρ := lt_of_lt_of_le (by positivity) hρ_low
    set ξ₀ : ℂ := (Real.log (4 * s) : ℂ) + (θ : ℂ) * I
    have h4s_lt_out : 4 * s < R_loc / (4 * c.C₂) := by
      have hexp1 : 1 ≤ Real.exp (part3SepSheets + 1) := Real.one_le_exp (by linarith only [hNS10])
      nlinarith only [hρ_low, hρ_high, hexp1, hρ_pos]
    have hξ₀_h1 : ξ₀ ∈ Ω_h1 := by
      refine ⟨by simp [ξ₀]; exact Real.log_lt_log (by positivity) (by linarith only [hs]),
        by simp [ξ₀]; exact Real.log_lt_log (by positivity) h4s_lt_out,
        by simp [ξ₀]; nlinarith only [hθ₁, hNS10, hpi],
        by simp [ξ₀]; rw [hN3_cast]; rw [hN2_cast] at hθ₂; nlinarith only [hθ₂, hNS10, hpi]⟩
    obtain ⟨w', hw'_res, hw'2_res, hw'_re, hsep_45⟩ :=
      hsep_raw ξ₀ (hΩ_h1_pair ξ₀ hξ₀_h1).1 (hΩ_h1_pair ξ₀ hξ₀_h1).2
    -- Orthogonality bound: `exp w'.re ≤ 8 * s`.
    have hexp_w'_le : Real.exp w'.re ≤ 8 * s := by
      set w₁ := w_map ξ₀
      have hw₁_res := hmaps_w (hΩ_h1_pair ξ₀ hξ₀_h1).1
      have hre_eq : w'.re = w₁.re := hw'_re
      rw [hre_eq]
      have hgr_h := mg_h_raw.graph ξ₀ (hΩ_h1_pair ξ₀ hξ₀_h1).1
      have hgr_g := g.mg.graph w₁ (hsub_res hw₁_res)
      change Y (g.Ψ w₁) - Y y = logarithmicGraph u_h ξ₀ at hgr_h
      set v : Fin 3 → ℝ := logarithmicGraph g.u w₁
      set Δ : Fin 3 → ℝ := Y (g.Ψ w₁) - Y y
      have hΔ_eq : Δ = g.T.symm v := by
        have := congrArg g.T.symm hgr_g
        simpa [Δ, v] using this
      have hnorm_sq : Δ 0 ^ 2 + Δ 1 ^ 2 + Δ 2 ^ 2 = Real.exp w₁.re ^ 2 + g.u w₁ ^ 2 := by
        have hdot := orthogonal_symm g.mg.orthogonal v v
        rw [← hΔ_eq] at hdot
        simp only [dotProduct, Fin.sum_univ_three, v, logarithmicGraph, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hdot
        have hexp_sq : (exp w₁).re ^ 2 + (exp w₁).im ^ 2 = Real.exp w₁.re ^ 2 := by
          rw [← Complex.norm_exp, Complex.sq_norm, Complex.normSq_apply]; ring
        nlinarith only [hdot, hexp_sq]
      have hhoriz_sq : Δ 0 ^ 2 + Δ 1 ^ 2 = (4 * s) ^ 2 := by
        have h0 := congrFun hgr_h 0; have h1 := congrFun hgr_h 1
        simp only [logarithmicGraph, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
        have hexp_sq : (exp ξ₀).re ^ 2 + (exp ξ₀).im ^ 2 = Real.exp ξ₀.re ^ 2 := by
          rw [← Complex.norm_exp, Complex.sq_norm, Complex.normSq_apply]; ring
        have hξ₀_re : Real.exp ξ₀.re = 4 * s := by simp [ξ₀, Real.exp_log (by positivity : 0 < 4 * s)]
        rw [h0, h1, hexp_sq, hξ₀_re]
      have hΔ2_le : |Δ 2| ≤ (1 / 1000) * Real.exp w₁.re + |g.u w₁| := by
        have hdot2 : Δ 2 = v ⬝ᵥ g.T ![0, 0, 1] := by
          have h1 : Δ 2 = Δ ⬝ᵥ ![0, 0, 1] := by simp [dotProduct, Fin.sum_univ_three]
          rw [h1, hΔ_eq, orthogonal_symm_dot_right g.mg.orthogonal]
        rw [hdot2]
        simp only [dotProduct, Fin.sum_univ_three, v, logarithmicGraph, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        have hsin_sq : (g.T ![0, 0, 1] 0) ^ 2 + (g.T ![0, 0, 1] 1) ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := by
          have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) htilt_g 2
          rwa [Real.sq_sqrt (by positivity)] at h
        have hunit : (g.T ![0, 0, 1] 0) ^ 2 + (g.T ![0, 0, 1] 1) ^ 2 + (g.T ![0, 0, 1] 2) ^ 2 = 1 := by
          have h := g.mg.orthogonal ![0, 0, 1] ![0, 0, 1]
          simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h; linarith only [h]
        have he2_sq : g.T ![0, 0, 1] 2 ^ 2 ≤ 1 ^ 2 := by
          nlinarith only [hunit, sq_nonneg (g.T ![0, 0, 1] 0), sq_nonneg (g.T ![0, 0, 1] 1)]
        have he2 : |g.T ![0, 0, 1] 2| ≤ 1 := abs_le_of_sq_le_sq he2_sq zero_le_one
        have hp1 : |(exp w₁).re * g.T ![0, 0, 1] 0 + (exp w₁).im * g.T ![0, 0, 1] 1| ≤
            (1 / 1000) * Real.exp w₁.re := by
          apply abs_le_of_sq_le_sq _ (by positivity)
          have hexp_sq : (exp w₁).re ^ 2 + (exp w₁).im ^ 2 = Real.exp w₁.re ^ 2 := by
            rw [← Complex.norm_exp, Complex.sq_norm, Complex.normSq_apply]; ring
          have hcs : ((exp w₁).re * g.T ![0, 0, 1] 0 + (exp w₁).im * g.T ![0, 0, 1] 1) ^ 2 ≤
              Real.exp w₁.re ^ 2 * ((g.T ![0, 0, 1] 0) ^ 2 + (g.T ![0, 0, 1] 1) ^ 2) := by
            rw [← hexp_sq]
            nlinarith only [sq_nonneg ((exp w₁).re * g.T ![0, 0, 1] 1 - (exp w₁).im * g.T ![0, 0, 1] 0)]
          nlinarith only [hcs, hsin_sq, sq_nonneg (Real.exp w₁.re)]
        have hp2 : |g.u w₁ * g.T ![0, 0, 1] 2| ≤ |g.u w₁| := by
          rw [abs_mul]; exact (mul_le_mul_of_nonneg_left he2 (abs_nonneg _)).trans (by rw [mul_one])
        exact (abs_add_le _ _).trans (add_le_add hp1 hp2)
      have hΔ2_sq : Δ 2 ^ 2 ≤ ((1 / 1000) * Real.exp w₁.re + |g.u w₁|) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hΔ2_le 2
      have hu₁_le : |g.u w₁| ≤ 4 * Real.exp w₁.re := hheight_res w₁ hw₁_res
      have hsq_ge : (1 / 4 : ℝ) * Real.exp w₁.re ^ 2 ≤ (4 * s) ^ 2 := by
        have hcross : (1 / 1000) * Real.exp w₁.re * |g.u w₁| ≤ (4 / 1000) * Real.exp w₁.re ^ 2 := by
          nlinarith only [hu₁_le, Real.exp_pos w₁.re]
        have husq : |g.u w₁| ^ 2 = g.u w₁ ^ 2 := sq_abs _
        nlinarith only [hnorm_sq, hhoriz_sq, hΔ2_sq, hcross, husq, Real.exp_pos w₁.re]
      nlinarith only [hsq_ge, Real.exp_pos w₁.re, hs]
    -- Radial Harnack on `g.mg` from `w_in := log s + i w'.im` to `w'` (`r = 1 / 4`, `25` steps).
    have hg_sep_w' : c.C₃ * s / minimalGraphSeparationHarnackConstant ^ 25 ≤
        |sublinearSepSeparation g.u w'| := by
      set U_g : Set ℂ := almostFlatLogRegion (s / 4) (R_loc / (2 * c.C₂)) g.α (part3N - 1)
      have hUg_open : IsOpen U_g := isOpen_almostFlatLogRegion _ _ _ _
      have hΩg_open : IsOpen (almostFlatLogRegion (s / 4) (R_loc / (2 * c.C₂)) g.α part3N) :=
        isOpen_almostFlatLogRegion _ _ _ _
      have hN1_cast : ((part3N - 1 : ℕ) : ℝ) = (part3N : ℝ) - 1 := by
        simpa using Nat.cast_sub (R := ℝ) (show 1 ≤ part3N by omega)
      have hUg_sub : ∀ z ∈ U_g,
          z ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * c.C₂)) g.α part3N ∧
          z + logarithmicGraphStep ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * c.C₂)) g.α part3N := by
        intro z hz
        have hz2 : z.im < g.α + 2 * Real.pi * ((part3N : ℝ) - 1) := by simpa [hN1_cast] using hz.2.2.2
        refine ⟨⟨hz.1, hz.2.1, hz.2.2.1, by linarith only [hz2, hpi]⟩,
          ⟨by simpa [logarithmicGraphStep] using hz.1, by simpa [logarithmicGraphStep] using hz.2.1,
           by simp [logarithmicGraphStep]; linarith only [hz.2.2.1, hpi],
           by simp [logarithmicGraphStep]; linarith only [hz2]⟩⟩
      set w_in : ℂ := (Real.log s : ℂ) + (w'.im : ℂ) * I
      have hw'_gt_s : Real.log s < w'.re := hw'_res.1
      have hw'_le_8s : w'.re ≤ Real.log (8 * s) := by
        have h := Real.log_le_log (Real.exp_pos w'.re) hexp_w'_le; rwa [Real.log_exp] at h
      have hlog8s_lt : Real.log (8 * s) + 1 / 4 < Real.log (R_loc / (2 * c.C₂)) := by
        have h8e : 8 * s * Real.exp (1 / 4) < R_loc / (2 * c.C₂) := by
          rw [lt_div_iff₀ (by linarith only [hC₂])]
          have he14 : Real.exp (1 / 4) < 3 := by
            exact (Real.exp_lt_exp.mpr (by norm_num : (1 / 4 : ℝ) < 1)).trans (by linarith [Real.exp_one_lt_d9])
          have h1 : 96 * c.C₂ < c.Cbar := by
            have hexp1 : 1 ≤ Real.exp (part3SepSheets + 2) := Real.one_le_exp (by linarith only [hNS10])
            have ha : 0 < 256 * c.C₂ := by linarith only [hC₂]
            have hb : 1 * 32 ≤ Real.exp (part3SepSheets + 2) * c.C_b := by nlinarith only [hexp1, hCb]
            have h2 : 256 * c.C₂ * 32 ≤ 256 * c.C₂ * Real.exp (part3SepSheets + 2) * c.C_b := by
              nlinarith only [ha, hb]
            linarith only [h2, hCbar_sep, hC₂]
          have h2 : 8 * s * Real.exp (1 / 4) * (2 * c.C₂) < s * (48 * c.C₂) := by
            have hC₂s : 0 < c.C₂ * s := by nlinarith only [hC₂, hs]
            have h3 : 8 * s * Real.exp (1 / 4) * (2 * c.C₂) = 16 * Real.exp (1 / 4) * (c.C₂ * s) := by ring
            have h4 : s * (48 * c.C₂) = 48 * (c.C₂ * s) := by ring
            nlinarith only [h3, h4, he14, hC₂s]
          nlinarith only [h1, h2, hs, hs_Cbar_mul, hR_pos]
        have h := Real.log_lt_log (by positivity) h8e
        rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h; exact h
      have hseg_g : ∀ p ∈ segment ℝ w_in w', closedBall p (1 / 4) ⊆ U_g := by
        rintro p ⟨a, b, ha, hb, hab, rfl⟩ z hz
        have hzd : ‖z - (a • w_in + b • w')‖ ≤ 1 / 4 := by rwa [mem_closedBall, dist_eq_norm] at hz
        have hre_p : (a • w_in + b • w').re = a * Real.log s + b * w'.re := by simp [w_in]
        have him_p : (a • w_in + b • w').im = w'.im := by
          simp only [add_im, smul_im, smul_eq_mul, w_in, ofReal_im, mul_im, ofReal_re, I_re, I_im,
            mul_one, mul_zero, zero_add, add_zero]
          linear_combination w'.im * hab
        have hre_d := abs_le.mp ((Complex.abs_re_le_norm _).trans hzd)
        have him_d := abs_le.mp ((Complex.abs_im_le_norm _).trans hzd)
        rw [Complex.sub_re, hre_p] at hre_d; rw [Complex.sub_im, him_p] at him_d
        have hmix1 : Real.log s ≤ a * Real.log s + b * w'.re := by
          have h1 := mul_le_mul_of_nonneg_left hw'_gt_s.le hb
          have h2 : a * Real.log s + b * Real.log s = Real.log s := by linear_combination Real.log s * hab
          linarith only [h1, h2]
        have hmix2 : a * Real.log s + b * w'.re ≤ Real.log (8 * s) := by
          have h1 := mul_le_mul_of_nonneg_left (hw'_gt_s.le.trans hw'_le_8s) ha
          have h2 := mul_le_mul_of_nonneg_left hw'_le_8s hb
          have h3 : a * Real.log (8 * s) + b * Real.log (8 * s) = Real.log (8 * s) := by
            linear_combination Real.log (8 * s) * hab
          linarith only [h1, h2, h3]
        have hlog2 : Real.log (s / 4) + 1 / 4 < Real.log s := by
          have h4 : Real.log 4 = 2 * Real.log 2 := by
            rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
          rw [Real.log_div hs.ne' (by norm_num), h4]; linarith only [Real.log_two_gt_d9]
        have hNres_cast : ((part3N - 4 : ℕ) : ℝ) = (part3N : ℝ) - 4 := by
          simpa using Nat.cast_sub (R := ℝ) (show 4 ≤ part3N by omega)
        have hw'_im2 : w'.im + 2 * Real.pi < g.α + 4 * Real.pi + 2 * Real.pi * ((part3N : ℝ) - 4) := by
          have h := hw'2_res.2.2.2; rw [hNres_cast] at h; simpa [logarithmicGraphStep] using h
        refine ⟨by linarith only [hre_d.1, hmix1, hlog2], by linarith only [hre_d.2, hmix2, hlog8s_lt],
          by linarith only [him_d.1, hw'_res.2.2.1, hpi],
          by rw [hN1_cast]; linarith only [him_d.2, hw'_im2, hpi]⟩
      have hdist_g : 2 * ‖w' - w_in‖ < (25 : ℕ) * (1 / 4 : ℝ) := by
        have hdiff : w' - w_in = ((w'.re - Real.log s : ℝ) : ℂ) := by
          apply Complex.ext <;> simp [w_in]
        rw [hdiff, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hw'_gt_s.le)]
        have hlog8 : Real.log (8 * s) - Real.log s < 3 := by
          rw [Real.log_mul (by norm_num) hs.ne']
          have h8 : Real.log 8 = 3 * Real.log 2 := by
            rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num
          linarith only [h8, Real.log_two_lt_d9]
        push_cast; linarith only [hw'_le_8s, hlog8]
      have hwin_mem : w_in ∈ U_g := hseg_g w_in (left_mem_segment ℝ w_in w') (mem_closedBall_self (by norm_num))
      have hsep_win : c.C₃ * s ≤ |sublinearSepSeparation g.u w_in| :=
        g.sep_inner w_in (hUg_sub w_in hwin_mem).1 (hUg_sub w_in hwin_mem).2 (by simp [w_in])
      have hCH25 : 0 < minimalGraphSeparationHarnackConstant ^ 25 := by
        have := sector_harnack_constant_one_le; positivity
      have hg_sm1 : ∀ z ∈ U_g, ContDiffAt ℝ 2 g.u z := fun z hz => (g.mg.smooth z (hUg_sub z hz).1).of_le (by simp)
      have hg_sm2 : ∀ z ∈ U_g, ContDiffAt ℝ 2 (fun y' => g.u (y' + logarithmicGraphStep)) z := fun z hz =>
        ((g.mg.smooth _ (hUg_sub z hz).2).of_le (by simp)).comp z (contDiffAt_id.add contDiffAt_const)
      have hg_min1 : ∀ z ∈ U_g, SublinearSepLogMinimal g.u z := fun z hz =>
        sublinear_sep_log_minimal_of_open hΩg_open (hUg_sub z hz).1 g.mg.smooth g.mg.minimal
      have hg_min2 : ∀ z ∈ U_g, SublinearSepLogMinimal (fun y' => g.u (y' + logarithmicGraphStep)) z := fun z hz =>
        sublinear_sep_log_minimal_translate sublinear_sep_step_re
          (sublinear_sep_log_minimal_of_open hΩg_open (hUg_sub z hz).2 g.mg.smooth g.mg.minimal)
      have hg_grad1 : ∀ z ∈ U_g, fderiv ℝ g.u z 1 ^ 2 + fderiv ℝ g.u z I ^ 2 ≤ Real.exp (2 * z.re) / 4 :=
        fun z hz => (g.mg.sublinearSep c.hε_pos.le (c.hε_le_1000.trans (by norm_num))).gradient z (hUg_sub z hz).1
      have hg_grad2 : ∀ z ∈ U_g,
          fderiv ℝ (fun y' => g.u (y' + logarithmicGraphStep)) z 1 ^ 2 +
          fderiv ℝ (fun y' => g.u (y' + logarithmicGraphStep)) z I ^ 2 ≤ Real.exp (2 * z.re) / 4 := fun z hz => by
        simpa [fderiv_comp_add_right, sublinear_sep_step_re] using
          (g.mg.sublinearSep c.hε_pos.le (c.hε_le_1000.trans (by norm_num))).gradient _ (hUg_sub z hz).2
      rcases g.sep_strict_sign (by omega) hs (by linarith only [hC₂]) hscale with hpos | hneg
      · have hh := sector_harnack_log_segment hUg_open hg_sm1 hg_sm2 hg_min1 hg_min2 hg_grad1 hg_grad2
          (convex_segment w_in w') (by norm_num : (0 : ℝ) < 1 / 4) hseg_g
          (fun p hp z hz => sub_pos.mp (hpos z (hUg_sub z (hseg_g p hp (ball_subset_closedBall hz))).1
            (hUg_sub z (hseg_g p hp (ball_subset_closedBall hz))).2))
          (left_mem_segment ℝ w_in w') (right_mem_segment ℝ w_in w') hdist_g
        rw [abs_of_pos (hpos w_in (hUg_sub w_in hwin_mem).1 (hUg_sub w_in hwin_mem).2)] at hsep_win
        rw [abs_of_pos (hpos w' (hsub_res hw'_res) (hsub_res hw'2_res))]
        unfold sublinearSepSeparation at hsep_win ⊢
        rw [div_le_iff₀ hCH25]; linarith only [hh, hsep_win]
      · have hh := sector_harnack_log_segment hUg_open hg_sm2 hg_sm1 hg_min2 hg_min1 hg_grad2 hg_grad1
          (convex_segment w_in w') (by norm_num : (0 : ℝ) < 1 / 4) hseg_g
          (fun p hp z hz => sub_pos.mp (by
            have h := hneg z (hUg_sub z (hseg_g p hp (ball_subset_closedBall hz))).1
              (hUg_sub z (hseg_g p hp (ball_subset_closedBall hz))).2
            unfold sublinearSepSeparation at h; linarith only [h]))
          (left_mem_segment ℝ w_in w') (right_mem_segment ℝ w_in w') hdist_g
        rw [abs_of_neg (hneg w_in (hUg_sub w_in hwin_mem).1 (hUg_sub w_in hwin_mem).2)] at hsep_win
        rw [abs_of_neg (hneg w' (hsub_res hw'_res) (hsub_res hw'2_res))]
        unfold sublinearSepSeparation at hsep_win ⊢
        rw [div_le_iff₀ hCH25]; linarith only [hh, hsep_win]
    -- Combine with `(4 / 5) * |sep g.u w'| ≤ |sep u_h ξ₀|` and call `thin_slab_lemma_III16_general`.
    have hcin_h : (4 / 5 : ℝ) * (c.C₃ * s / minimalGraphSeparationHarnackConstant ^ 25) ≤
        |sublinearSepSeparation u_h ξ₀| :=
      (mul_le_mul_of_nonneg_left hg_sep_w' (by norm_num)).trans hsep_45
    set n₃ : ℕ := Nat.ceil (4 * (part3SepSheets + 1)) + 4 * part3N
    have hn₃ : 8 * (part3SepSheets + 1) < (n₃ : ℝ) := by
      have h1 : 4 * (part3SepSheets + 1) ≤ (Nat.ceil (4 * (part3SepSheets + 1)) : ℝ) := Nat.le_ceil _
      push_cast [n₃]; linarith only [h1, hNsep, hNS10]
    have h4s_in : Real.exp (1 / 2) * (2 * s) < 4 * s := by
      have h1 : Real.exp (1 / 2) < 2 := by
        apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
        rw [sq, ← Real.exp_add]; norm_num; linarith [Real.exp_one_lt_d9]
      nlinarith only [h1, hs]
    have hεp : 0 < c.ε := c.hε_pos
    have hεh_le : 2 * (1 / 1000 + c.ε) ≤ 1 / 2 := by
      have := c.hε_le_1000; linarith only [this]
    have hCH1 : 1 ≤ minimalGraphSeparationHarnackConstant := sector_harnack_constant_one_le
    have hCH_pos : 0 < minimalGraphSeparationHarnackConstant := lt_of_lt_of_le zero_lt_one hCH1
    have hC4 := thin_slab_lemma_III16_general mg_h_raw (by positivity) (by positivity) hεh_le (by omega)
      hsep_sign h4s_in hρ_low hρ_high hθ₁ hθ₂ (by positivity) hcin_h hn₃
    have hsteps_le : 25 + n₃ ≤ part3HarnackSteps := by
      unfold part3HarnackSteps; dsimp only [n₃]; omega
    have hpow_le : minimalGraphSeparationHarnackConstant ^ (25 + n₃) ≤ part3HarnackFactor := by
      unfold part3HarnackFactor; exact pow_le_pow_right₀ hCH1 hsteps_le
    have hCH25_pos : 0 < minimalGraphSeparationHarnackConstant ^ 25 := by positivity
    have hCHn3_pos : 0 < minimalGraphSeparationHarnackConstant ^ n₃ := by positivity
    have hcoeff : c.C₃ / (2 * part3HarnackFactor) * s ≤
        (4 / 5 : ℝ) * (c.C₃ * s / minimalGraphSeparationHarnackConstant ^ 25) /
          minimalGraphSeparationHarnackConstant ^ n₃ := by
      rw [show (4 / 5 : ℝ) * (c.C₃ * s / minimalGraphSeparationHarnackConstant ^ 25) /
            minimalGraphSeparationHarnackConstant ^ n₃ =
          (4 / 5 : ℝ) * (c.C₃ * s) / minimalGraphSeparationHarnackConstant ^ (25 + n₃) by
        rw [pow_add]; ring]
      rw [show c.C₃ / (2 * part3HarnackFactor) * s = (1 / 2 : ℝ) * (c.C₃ * s) / part3HarnackFactor by ring]
      have h1 : (1 / 2 : ℝ) * (c.C₃ * s) / part3HarnackFactor ≤
          (1 / 2 : ℝ) * (c.C₃ * s) / minimalGraphSeparationHarnackConstant ^ (25 + n₃) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_le
      have h2 : (1 / 2 : ℝ) * (c.C₃ * s) / minimalGraphSeparationHarnackConstant ^ (25 + n₃) ≤
          (4 / 5 : ℝ) * (c.C₃ * s) / minimalGraphSeparationHarnackConstant ^ (25 + n₃) :=
        div_le_div_of_nonneg_right (by nlinarith only [hC₃, hs]) (by positivity)
      exact h1.trans h2
    have hrpow_le : (s / ρ) ^ part3SepExp ≤ (4 * s / ρ) ^ part3SepExp :=
      Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right (by linarith only [hs]) hρ_pos.le)
        part3SepExp_pos.le
    calc (c.C₃ / (2 * part3HarnackFactor)) * (s / ρ) ^ part3SepExp * s
        = (c.C₃ / (2 * part3HarnackFactor) * s) * (s / ρ) ^ part3SepExp := by ring
      _ ≤ ((4 / 5 : ℝ) * (c.C₃ * s / minimalGraphSeparationHarnackConstant ^ 25) /
            minimalGraphSeparationHarnackConstant ^ n₃) * (4 * s / ρ) ^ part3SepExp :=
          mul_le_mul hcoeff hrpow_le (Real.rpow_nonneg (by positivity) _) (by positivity)
      _ ≤ |sublinearSepSeparation u_h ((Real.log ρ : ℂ) + (θ : ℂ) * I)| := hC4
  exact ⟨{
    w_map := w_map
    u_h := u_h
    α_h := α_h
    mg_h := mg_h_raw
    mapsTo_w := hmaps_w
    hs_Cbar := hs_Cbar
    htilt_g := htilt_g
    sep_sign := hsep_sign
    sep_lower := hsep_lower
  }⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.thin_slab_horizontal_sheet_isOpen
#print axioms TwoAxisHelicoid.thin_slab_clopen_graph_lt
#print axioms TwoAxisHelicoid.thin_slab_clopen_component_gt
#print axioms TwoAxisHelicoid.thin_slab_clopen_component_lt
#print axioms TwoAxisHelicoid.thin_slab_horizontal_multigraph_sheet_on_halfplane
#print axioms TwoAxisHelicoid.thin_slab_horizontal_regraph_with_sep
