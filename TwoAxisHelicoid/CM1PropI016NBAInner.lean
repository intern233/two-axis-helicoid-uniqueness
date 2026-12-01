import TwoAxisHelicoid.OtherHalfLemmaII11
import TwoAxisHelicoid.CM1PropI016NBACore
import TwoAxisHelicoid.AlmostFlatSubsectorStrip

/-!
# CM I Prop I.0.16 `(NBA)` Inner-Ball Connectedness & Crossing-Chart Helpers

Reusable infrastructure for `TwoAxisHelicoid.CM1PropI016NBA`:

1. `cm1_nba_inner_ball_connected`: drops `[SecondCountableTopology M]` and ambient
   `hpath : ∀ a b : M, Joined a b` from `OtherHalfLemmaII11.otherHalf_lemmaII11` by restricting
   to the clopen connected component `M₀ = connectedComponent p_a` of `M`.
2. `cm1_nba_periodic_loop_of_paths`: glues two paths `p₁ : Path a b`, `p₂ : Path b a` into a
   continuous `1`-periodic loop `γ : ℝ → ℂ`.
3. `cm1_nba_crossing_chart_of_polar_section`: constructs the local `C¹` crossing chart `(ξ, L_ξ, δ₀)`
   and nonconstancy `fderiv ℝ (fun w => Ψ w 0) z_* ≠ 0` at a polar section point `Φ (r_box, θ_star)`
   via the Inverse Function Theorem on `spatialGraphProjection 0 1 ∘ Ψ`.
4. `cm1_nba_two_valued_graph_of_multigraph`: builds `OtherHalfTwoValuedGraph r₀ θ₀ u` from a
   strictly decreasing `AlmostFlatMultigraph` with `ε_g ≤ otherHalfEpsS` and `|u_g| ≤ r₀`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Function Filter Metric Topology InnerProductSpace Manifold
open scoped Topology ContDiff Manifold RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Inner-ball connectedness without ambient `SecondCountableTopology` or global `Joined` -/

/-- **Disk-intrinsic CM IV Lemma II.1.1**: drops `[SecondCountableTopology M]` (derived from
`IsClosedEmbedding Y`) and ambient `hpath : ∀ a b : M, Joined a b` (by restricting to the clopen
connected component `connectedComponent p_a ⊆ M`). -/
theorem cm1_nba_inner_ball_connected
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (embedded : IsClosedEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {V : Set M} (openV : IsOpen V)
    (H : closedBall (0 : ℂ) 1 ≃ₜ closure V)
    (hH : ∀ z : closedBall (0 : ℂ) 1, z.1 ∈ ball (0 : ℂ) 1 ↔ (H z).1 ∈ V)
    {r₀ θ₀ : ℝ} {u : ℝ × ℝ → ℝ} (hG : OtherHalfTwoValuedGraph r₀ θ₀ u)
    (away : ∀ q ∈ frontier V, otherHalfCs * r₀ < dist (coordinateToEuclidean (Y q)) 0)
    (hSd_in_V : otherHalfTwoValuedImage r₀ θ₀ u ⊆ (coordinateToEuclidean ∘ Y) '' V)
    {p_a : M} (hp_a_V : p_a ∈ V)
    (hp_a_Sd : coordinateToEuclidean (Y p_a) ∈ otherHalfTwoValuedImage r₀ θ₀ u) :
    ∀ y ∈ V, coordinateToEuclidean (Y y) ∈ otherHalfInnerE0 r₀ θ₀ u →
      ∃ σ₀ : Path p_a y, ∀ t : unitInterval,
        σ₀ t ∈ V ∧ dist (coordinateToEuclidean (Y (σ₀ t))) 0 < otherHalfCs * r₀ := by
  classical
  let _ : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace ℂ M
  let M₀ : TopologicalSpace.Opens M := ⟨connectedComponent p_a, isOpen_connectedComponent⟩
  have hM₀_cl : IsClosed (M₀ : Set M) := isClosed_connectedComponent
  let Y₀ : M₀ → Fin 3 → ℝ := fun m => Y m.1
  have hY₀_emb : IsClosedEmbedding Y₀ := embedded.comp hM₀_cl.isClosedEmbedding_subtypeVal
  let _ : SecondCountableTopology M₀ := hY₀_emb.isEmbedding.secondCountableTopology
  -- `M₀` is connected and charted over `ℂ`, hence path-connected.
  have hpath₀ : ∀ a b : M₀, Joined a b := by
    intro a b
    have hM₀_conn : ConnectedSpace M₀ :=
      isConnected_iff_connectedSpace.mp isConnected_connectedComponent
    have hlocal_join : ∀ x : M₀, ∃ O : Set M₀, IsOpen O ∧ x ∈ O ∧ ∀ z ∈ O, Joined x z := by
      intro x
      let e := chartAt ℂ x
      have hx_src : x ∈ e.source := mem_chart_source ℂ x
      have hx_tgt : e x ∈ e.target := e.map_source hx_src
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp e.open_target (e x) hx_tgt
      let O : Set M₀ := e.source ∩ e ⁻¹' ball (e x) δ
      have hO_open : IsOpen O := e.continuousOn.isOpen_inter_preimage e.open_source isOpen_ball
      refine ⟨O, hO_open, ⟨hx_src, mem_ball_self hδ_pos⟩, fun z hz => ?_⟩
      have hpc : IsPathConnected (ball (e x) δ) :=
        (convex_ball (e x) δ).isPathConnected ⟨e x, mem_ball_self hδ_pos⟩
      obtain ⟨γ, hγ⟩ := hpc.joinedIn (e x) (mem_ball_self hδ_pos) (e z) hz.2
      have hγ_cont : Continuous (fun t : unitInterval => e.symm (γ t)) :=
        e.continuousOn_symm.comp_continuous γ.continuous fun t => hδ_sub (hγ t)
      exact ⟨{
        toFun := fun t => e.symm (γ t)
        continuous_toFun := hγ_cont
        source' := by rw [γ.source, e.left_inv hx_src]
        target' := by rw [γ.target, e.left_inv hz.1]
      }⟩
    let P : Set M₀ := {z : M₀ | Joined a z}
    have hP_open : IsOpen P := by
      rw [isOpen_iff_mem_nhds]
      intro x hxP
      obtain ⟨O, hO_open, hxO, hOx⟩ := hlocal_join x
      exact Filter.mem_of_superset (hO_open.mem_nhds hxO) fun z hzO => hxP.trans (hOx z hzO)
    have hPc_open : IsOpen Pᶜ := by
      rw [isOpen_iff_mem_nhds]
      intro x hxnot
      obtain ⟨O, hO_open, hxO, hOx⟩ := hlocal_join x
      exact Filter.mem_of_superset (hO_open.mem_nhds hxO) fun z hzO hzP =>
        hxnot (hzP.trans (hOx z hzO).symm)
    have hP_clopen : IsClopen P := ⟨isOpen_compl_iff.mp hPc_open, hP_open⟩
    rcases isClopen_iff.mp hP_clopen with h0 | h1
    · exfalso
      have ha : a ∈ P := Joined.refl a
      rw [h0] at ha; exact ha
    · show b ∈ P; rw [h1]; trivial
  -- Regularity and minimality restrict cleanly to the open submanifold `M₀`.
  have hreg₀ : ∀ q : M₀, RegularImmersionChart Y₀ (chartAt ℂ q) := by
    intro q u hu
    obtain ⟨_, h2⟩ := tube_opens_chart_symm M₀ q hu
    have heq : Y₀ ∘ (chartAt ℂ q).symm =ᶠ[𝓝 u] Y ∘ (chartAt ℂ (q : M)).symm := by
      filter_upwards [(chartAt ℂ q).open_target.mem_nhds hu] with w hw
      exact congrArg Y (tube_opens_chart_symm M₀ q hw).1
    obtain ⟨hsm, hinj⟩ := regular (q : M) u h2
    exact ⟨hsm.congr_of_eventuallyEq heq, by rw [heq.fderiv_eq]; exact hinj⟩
  have hmin₀ : ∀ q : M₀,
      coordinateMeanCurvature (Y₀ ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0 := by
    intro q
    have hq : (chartAt ℂ q) q ∈ (chartAt ℂ q).target :=
      (chartAt ℂ q).map_source (mem_chart_source ℂ q)
    obtain ⟨h1, h2⟩ := tube_opens_chart_symm M₀ q hq
    have heq : Y₀ ∘ (chartAt ℂ q).symm =ᶠ[𝓝 ((chartAt ℂ q) q)] Y ∘ (chartAt ℂ (q : M)).symm := by
      filter_upwards [(chartAt ℂ q).open_target.mem_nhds hq] with w hw
      exact congrArg Y (tube_opens_chart_symm M₀ q hw).1
    rw [coordinateMeanCurvature_congr heq]
    have hval : (chartAt ℂ q) q = (chartAt ℂ (q : M)) (q : M) := by
      have hsub : ((chartAt ℂ q).symm ((chartAt ℂ q) q) : M) = (q : M) :=
        congrArg Subtype.val ((chartAt ℂ q).left_inv (mem_chart_source ℂ q))
      rw [h1] at hsub
      have := congrArg (chartAt ℂ (q : M)) hsub
      rwa [(chartAt ℂ (q : M)).right_inv h2] at this
    rw [hval]
    exact minimal (q : M)
  -- `V` is connected (`ball 0 1 ≃ₜ V`), so `V ⊆ M₀` and `closure V ⊆ M₀`.
  have hV_pre : IsPreconnected V := by
    let fH : ℂ → M := fun z =>
      if hz : z ∈ closedBall (0 : ℂ) 1 then (H ⟨z, hz⟩).1 else p_a
    have hEqV : V = fH '' ball (0 : ℂ) 1 := by
      ext m; constructor
      · intro hm
        let z := H.symm ⟨m, subset_closure hm⟩
        have hz_b : z.1 ∈ ball (0 : ℂ) 1 := (hH z).mpr (by simpa [z] using hm)
        refine ⟨z.1, hz_b, ?_⟩
        have hz_cb : z.1 ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz_b
        simp only [fH, hz_cb, ↓reduceDIte, Subtype.coe_eta]
        change (H (H.symm ⟨m, subset_closure hm⟩)).1 = m
        simp
      · rintro ⟨z, hz, rfl⟩
        have hz_cb : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
        simp only [fH, hz_cb, ↓reduceDIte]
        exact (hH ⟨z, hz_cb⟩).mp hz
    have hfH_cont : ContinuousOn fH (ball (0 : ℂ) 1) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hc : Continuous (fun w : ball (0 : ℂ) 1 => (H ⟨w.1, ball_subset_closedBall w.2⟩).1) :=
        continuous_subtype_val.comp (H.continuous.comp (continuous_subtype_val.subtype_mk _))
      refine hc.congr fun w => ?_
      have hw_cb : w.1 ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall w.2
      change (H ⟨w.1, hw_cb⟩).1 = fH w.1
      simp only [fH, hw_cb, ↓reduceDIte]
    rw [hEqV]
    exact (convex_ball (0 : ℂ) 1).isPreconnected.image fH hfH_cont
  have hV_sub : V ⊆ (M₀ : Set M) := hV_pre.subset_connectedComponent hp_a_V
  have hclV_sub : closure V ⊆ (M₀ : Set M) := closure_minimal hV_sub hM₀_cl
  -- Pull `V` back to `V₀ ⊆ M₀`.
  let V₀ : Set M₀ := Subtype.val ⁻¹' V
  have openV₀ : IsOpen V₀ := openV.preimage continuous_subtype_val
  have hclV₀ : closure V₀ = Subtype.val ⁻¹' closure V := by
    apply Subset.antisymm
    · exact closure_minimal (preimage_mono subset_closure)
        (isClosed_closure.preimage continuous_subtype_val)
    · intro x hx
      rw [_root_.mem_closure_iff]
      intro O hO_open hxO
      have hO_M : IsOpen ((Subtype.val : M₀ → M) '' O) :=
        M₀.isOpen.isOpenMap_subtype_val O hO_open
      obtain ⟨v, ⟨⟨w, hwO, hw_eq⟩, hvV⟩⟩ :=
        _root_.mem_closure_iff.mp hx _ hO_M ⟨x, hxO, rfl⟩
      exact ⟨w, hwO, by change w.1 ∈ V; rwa [hw_eq]⟩
  have hfrV₀ : ∀ q ∈ frontier V₀, q.1 ∈ frontier V := by
    intro q ⟨hqcl, hqnot⟩
    rw [hclV₀] at hqcl
    rw [openV₀.interior_eq] at hqnot
    exact ⟨hqcl, by rwa [openV.interior_eq]⟩
  let H₀ : closedBall (0 : ℂ) 1 ≃ₜ closure V₀ :=
    { toFun := fun z => ⟨⟨(H z).1, hclV_sub (H z).2⟩, by rw [hclV₀]; exact (H z).2⟩
      invFun := fun q => H.symm ⟨q.1.1, hclV₀.subset q.2⟩
      left_inv := fun z => by
        change H.symm ⟨(H z).1, (H z).2⟩ = z
        simp only [Subtype.coe_eta, Homeomorph.symm_apply_apply]
      right_inv := fun q => by
        apply Subtype.ext; apply Subtype.ext
        change (H (H.symm ⟨q.1.1, _⟩)).1 = q.1.1
        simp only [Homeomorph.apply_symm_apply]
      continuous_toFun := ((continuous_subtype_val.comp H.continuous).subtype_mk
        (fun z => hclV_sub (H z).2)).subtype_mk (fun z => by rw [hclV₀]; exact (H z).2)
      continuous_invFun := H.symm.continuous.comp
        ((continuous_subtype_val.comp (continuous_subtype_val : Continuous (Subtype.val : closure V₀ → M₀))).subtype_mk
          (fun q => hclV₀.subset q.2)) }
  have hH₀ : ∀ z : closedBall (0 : ℂ) 1, z.1 ∈ ball (0 : ℂ) 1 ↔ (H₀ z).1 ∈ V₀ := fun z => hH z
  have away₀ : ∀ q ∈ frontier V₀, otherHalfCs * r₀ < dist (coordinateToEuclidean (Y₀ q)) 0 :=
    fun q hq => away q.1 (hfrV₀ q hq)
  have hSd₀ : otherHalfTwoValuedImage r₀ θ₀ u ⊆ (coordinateToEuclidean ∘ Y₀) '' V₀ := by
    intro P hP
    obtain ⟨m, hmV, hmEq⟩ := hSd_in_V hP
    exact ⟨⟨m, hV_sub hmV⟩, hmV, hmEq⟩
  let p_a₀ : M₀ := ⟨p_a, hV_sub hp_a_V⟩
  intro y hyV hyE0
  obtain ⟨-, σ₀, hσ₀⟩ := otherHalf_lemmaII11 hY₀_emb hpath₀ hreg₀ hmin₀ openV₀ H₀ hH₀ hG away₀
    hSd₀ (p_a := p_a₀) hp_a_V hp_a_Sd ⟨y, hV_sub hyV⟩ hyV hyE0
  exact ⟨σ₀.map continuous_subtype_val, fun t => hσ₀ t⟩

/-! ### 2. Continuous `1`-periodic loop from two complementary paths -/

/-- Glues two complementary paths `p₁ : Path a b` and `p₂ : Path b a` in `ℂ` into a continuous
`1`-periodic loop `γ : ℝ → ℂ` running along `p₁` on `[0, 1/2]` and `p₂` on `[1/2, 1]`. -/
theorem cm1_nba_periodic_loop_of_paths {a b : ℂ} (p₁ : Path a b) (p₂ : Path b a) :
    ∃ γ : ℝ → ℂ,
      Continuous γ ∧
      (∀ t : ℝ, γ (t + 1) = γ t) ∧
      (∀ t (ht : t ∈ Icc (0 : ℝ) (1 / 2)), γ t = p₁ ⟨2 * t, by linarith only [ht.1], by linarith only [ht.2]⟩) ∧
      (∀ t (ht : t ∈ Icc (1 / 2 : ℝ) 1), γ t = p₂ ⟨2 * t - 1, by linarith only [ht.1], by linarith only [ht.2]⟩) ∧
      (∀ t : ℝ, (∃ s : unitInterval, γ t = p₁ s) ∨ (∃ s : unitInterval, γ t = p₂ s)) := by
  let g : ℝ → ℂ := fun t =>
    if t ≤ 1 / 2 then p₁ (projIcc 0 1 zero_le_one (2 * t))
    else p₂ (projIcc 0 1 zero_le_one (2 * t - 1))
  have hg_cont : Continuous g := by
    refine Continuous.if_le
      (p₁.continuous.comp (continuous_projIcc.comp (continuous_const.mul continuous_id)))
      (p₂.continuous.comp (continuous_projIcc.comp ((continuous_const.mul continuous_id).sub continuous_const)))
      continuous_id continuous_const fun t ht => ?_
    have h1 : (2 : ℝ) * t = 1 := by linarith only [ht]
    have h2 : (2 : ℝ) * t - 1 = 0 := by linarith only [ht]
    rw [h2, h1, projIcc_right, projIcc_left]
    exact p₁.target.trans p₂.source.symm
  have hg0 : g 0 = a := by
    simp only [g, show (0 : ℝ) ≤ 1 / 2 by norm_num, ↓reduceIte, mul_zero, projIcc_left]
    exact p₁.source
  have hg1 : g 1 = a := by
    simp only [g, show ¬((1 : ℝ) ≤ 1 / 2) by norm_num, ↓reduceIte, mul_one,
      show (2 : ℝ) - 1 = 1 by norm_num, projIcc_right]
    exact p₂.target
  let γ : ℝ → ℂ := fun t => g (Int.fract t)
  have hγ_per : ∀ t : ℝ, γ (t + 1) = γ t := fun t => by
    dsimp only [γ]; rw [Int.fract_add_one]
  have hγ_cont : Continuous γ := by
    rw [continuous_iff_continuousAt]
    intro t₀
    by_cases hInt : ∃ k : ℤ, t₀ = (k : ℝ)
    · rcases hInt with ⟨k, rfl⟩
      have hγk : γ (k : ℝ) = a := by dsimp only [γ]; rw [Int.fract_intCast, hg0]
      rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp (hg_cont.continuousAt (x := 0)) ε hε
      obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp (hg_cont.continuousAt (x := 1)) ε hε
      let δ : ℝ := min (1 / 2) (min δ₁ δ₂)
      have hδ_pos : 0 < δ := lt_min (by norm_num) (lt_min hδ₁_pos hδ₂_pos)
      refine ⟨δ, hδ_pos, fun t ht => ?_⟩
      rw [Real.dist_eq] at ht
      have ht_lo : (k : ℝ) - δ < t := by linarith only [(abs_lt.mp ht).1]
      have ht_hi : t < (k : ℝ) + δ := by linarith only [(abs_lt.mp ht).2]
      have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
      have hδ_1 : δ ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
      have hδ_2 : δ ≤ δ₂ := (min_le_right _ _).trans (min_le_right _ _)
      rw [hγk]
      by_cases hge : (k : ℝ) ≤ t
      · have hfl : ⌊t⌋ = k := Int.floor_eq_iff.mpr ⟨hge, by linarith only [ht_hi, hδ_half]⟩
        have hfr : Int.fract t = t - (k : ℝ) := by unfold Int.fract; rw [hfl]
        change dist (g (Int.fract t)) a < ε
        rw [hfr, ← hg0]
        exact hδ₁ (by rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith only [hge])]; linarith only [ht_hi, hδ_1])
      · push Not at hge
        have hfl : ⌊t⌋ = k - 1 := Int.floor_eq_iff.mpr
          ⟨by push_cast; linarith only [ht_lo, hδ_half], by push_cast; linarith only [hge]⟩
        have hfr : Int.fract t = t - ((k - 1 : ℤ) : ℝ) := by unfold Int.fract; rw [hfl]
        change dist (g (Int.fract t)) a < ε
        rw [hfr, ← hg1]
        refine hδ₂ ?_
        rw [Real.dist_eq]; push_cast
        have hsub : t - ((k : ℝ) - 1) - 1 = t - (k : ℝ) := by ring
        rw [hsub, abs_of_neg (by linarith only [hge])]
        linarith only [ht_lo, hδ_2]
    · push Not at hInt
      let k : ℤ := ⌊t₀⌋
      have hk_lt : (k : ℝ) < t₀ := lt_of_le_of_ne (Int.floor_le t₀) (fun h => hInt k h.symm)
      have hlt_k1 : t₀ < (k : ℝ) + 1 := Int.lt_floor_add_one t₀
      have hEq : γ =ᶠ[𝓝 t₀] fun t => g (t - (k : ℝ)) := by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨hk_lt, hlt_k1⟩] with t ht
        have hfl : ⌊t⌋ = k := Int.floor_eq_iff.mpr ⟨ht.1.le, ht.2⟩
        change g (Int.fract t) = g (t - (k : ℝ))
        unfold Int.fract; rw [hfl]
      exact (hg_cont.comp (continuous_id.sub continuous_const)).continuousAt.congr hEq.symm
  refine ⟨γ, hγ_cont, hγ_per, ?_, ?_, ?_⟩
  · intro t ht
    have hfr : Int.fract t = t := Int.fract_eq_self.mpr ⟨ht.1, by linarith only [ht.2]⟩
    change g (Int.fract t) = _
    rw [hfr]; simp only [g, ht.2, ↓reduceIte]
    congr 1
    exact projIcc_of_mem zero_le_one ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
  · intro t ht
    by_cases ht1 : t = 1
    · subst ht1
      change g (Int.fract 1) = _
      rw [Int.fract_one, hg0]
      have h1 : (⟨2 * (1 : ℝ) - 1, by norm_num, by norm_num⟩ : unitInterval) = 1 :=
        Subtype.ext (by norm_num)
      rw [h1, p₂.target]
    · have ht_lt1 : t < 1 := lt_of_le_of_ne ht.2 ht1
      have hfr : Int.fract t = t := Int.fract_eq_self.mpr ⟨by linarith only [ht.1], ht_lt1⟩
      change g (Int.fract t) = _
      rw [hfr]
      by_cases hth : t = 1 / 2
      · subst hth
        simp only [g, le_refl, ↓reduceIte]
        have hL : projIcc 0 1 zero_le_one (2 * (1 / 2 : ℝ)) = 1 :=
          Subtype.ext (by rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, projIcc_right]; rfl)
        rw [hL, p₁.target]
        have h0 : (⟨2 * (1 / 2 : ℝ) - 1, by norm_num, by norm_num⟩ : unitInterval) = 0 :=
          Subtype.ext (by norm_num)
        rw [h0, p₂.source]
      · have hnot : ¬ (t ≤ 1 / 2) := not_le.mpr (lt_of_le_of_ne ht.1 (Ne.symm hth))
        simp only [g, hnot, ↓reduceIte]
        congr 1
        exact projIcc_of_mem zero_le_one ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
  · intro t
    change (∃ s, g (Int.fract t) = p₁ s) ∨ (∃ s, g (Int.fract t) = p₂ s)
    dsimp only [g]
    split_ifs
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr ⟨_, rfl⟩

/-! ### 3. Local `C¹` crossing chart via IFT on a polar section -/

/-- Given a harmonic conformal chart `(W, F, Ψ, N)` on an open disk, a continuous polar section
`Φ : S_rect → W` with `spatialGraphProjection 0 1 (Y (Φ (ρ, φ))) = ρ * exp (φ * I)`, and a
non-vertical normal `N z_* 2 ≠ 0` at `z_* = F (Φ (r_box, θ_star))`, produces:
1. a local `C¹` diffeomorphism `ξ` at `0` (`HasFDerivAt ξ L_ξ 0`, `L_ξ : ℂ ≃L[ℝ] ℂ`),
2. nonconstancy `fderiv ℝ (fun w => Ψ w 0) z_* ≠ 0`,
3. exact agreement `ξ w = (F ⟨Φ (r_box + w.re, θ_star + sign * w.im), _⟩).1` on `closedBall 0 δ₀`,
4. `InjOn ξ (closedBall 0 δ₀)`. -/
theorem cm1_nba_crossing_chart_of_polar_section
    {M : Type*} [TopologicalSpace M]
    {Y : M → Fin 3 → ℝ}
    {W : TopologicalSpace.Opens M} {F : W ≃ₜ ball (0 : ℂ) 1}
    {Ψ : ℂ → Fin 3 → ℝ} {N : ℂ → 𝔼}
    (hΨ_sm : ContDiffOn ℝ ∞ Ψ (ball (0 : ℂ) 1))
    (hΨ_prop : ∀ w (hw : w ∈ ball (0 : ℂ) 1),
      Ψ w = Y (F.symm ⟨w, hw⟩).1 ∧
      Injective (fderiv ℝ Ψ w) ∧
      ‖N w‖ = 1 ∧
      (∀ v : ℂ, ⟪N w, coordinateToEuclidean (fderiv ℝ Ψ w v)⟫ = 0))
    {Φ : ℝ × ℝ → M} {S_rect : Set (ℝ × ℝ)}
    (hS_open : IsOpen S_rect) (hΦ_cont : ContinuousOn Φ S_rect)
    (hΦ_W : ∀ x ∈ S_rect, Φ x ∈ (W : Set M))
    (hΦ_proj : ∀ x ∈ S_rect,
      spatialGraphProjection 0 1 (Y (Φ x)) = (x.1 : ℂ) * Complex.exp ((x.2 : ℂ) * I))
    {r_box θ_star sign : ℝ} (hr_box : 0 < r_box) (hsign : sign = 1 ∨ sign = -1)
    (hcenter : (r_box, θ_star) ∈ S_rect)
    (hN2 : N (F ⟨Φ (r_box, θ_star), hΦ_W _ hcenter⟩).1 2 ≠ 0) :
    let z_star : ℂ := (F ⟨Φ (r_box, θ_star), hΦ_W _ hcenter⟩).1
    ∃ (ξ : ℂ → ℂ) (L_ξ : ℂ ≃L[ℝ] ℂ) (δ₀ : ℝ),
      0 < δ₀ ∧
      HasFDerivAt ξ (L_ξ : ℂ →L[ℝ] ℂ) 0 ∧
      fderiv ℝ (fun w => Ψ w 0) z_star ≠ 0 ∧
      (∀ w ∈ closedBall (0 : ℂ) δ₀,
        ∃ hx : (r_box + w.re, θ_star + sign * w.im) ∈ S_rect,
          ξ w = (F ⟨Φ (r_box + w.re, θ_star + sign * w.im), hΦ_W _ hx⟩).1) ∧
      InjOn ξ (closedBall (0 : ℂ) δ₀) := by
  intro z_star
  have hz_ball : z_star ∈ ball (0 : ℂ) 1 := (F ⟨Φ (r_box, θ_star), hΦ_W _ hcenter⟩).2
  have hΨ_at : ContDiffAt ℝ ∞ Ψ z_star := hΨ_sm.contDiffAt (isOpen_ball.mem_nhds hz_ball)
  have hΨ_diff : DifferentiableAt ℝ Ψ z_star := hΨ_at.differentiableAt (by simp)
  -- Horizontal projection `P = spatialGraphProjection 0 1 ∘ Ψ` is a local diffeomorphism at `z_star`.
  let P : ℂ → ℂ := fun w => spatialGraphProjection 0 1 (Ψ w)
  have hP_sm : ContDiffAt ℝ ∞ P z_star :=
    (spatialGraphProjection 0 1).contDiff.contDiffAt.comp z_star hΨ_at
  have hP_fd : fderiv ℝ P z_star = (spatialGraphProjection 0 1).comp (fderiv ℝ Ψ z_star) :=
    ((spatialGraphProjection 0 1).hasFDerivAt.comp z_star hΨ_diff.hasFDerivAt).fderiv
  have hP_inj : Injective (fderiv ℝ P z_star) := by
    intro v₁ v₂ hv
    have hsub0 : fderiv ℝ P z_star (v₁ - v₂) = 0 := by rw [map_sub, hv, sub_self]
    rw [hP_fd, ContinuousLinearMap.comp_apply] at hsub0
    have h0 : fderiv ℝ Ψ z_star (v₁ - v₂) 0 = 0 := by
      simpa [spatialGraphProjection, Complex.equivRealProdCLM_symm_apply] using congrArg Complex.re hsub0
    have h1 : fderiv ℝ Ψ z_star (v₁ - v₂) 1 = 0 := by
      simpa [spatialGraphProjection, Complex.equivRealProdCLM_symm_apply] using congrArg Complex.im hsub0
    have horth := (hΨ_prop z_star hz_ball).2.2.2 (v₁ - v₂)
    rw [EuclideanSpace.inner_eq_star_dotProduct] at horth
    simp only [star_trivial, dotProduct, Fin.sum_univ_three, coordinateToEuclidean_apply,
      h0, h1, zero_mul, zero_add] at horth
    have h2 : fderiv ℝ Ψ z_star (v₁ - v₂) 2 = 0 :=
      (mul_eq_zero.mp horth).resolve_right hN2
    have hD0 : fderiv ℝ Ψ z_star (v₁ - v₂) = 0 := by
      ext j; fin_cases j <;> assumption
    have hdiff0 : v₁ - v₂ = 0 := (hΨ_prop z_star hz_ball).2.1 (hD0.trans (map_zero _).symm)
    exact sub_eq_zero.mp hdiff0
  have hP_bij : Bijective (fderiv ℝ P z_star) :=
    ⟨hP_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl
      (f := (fderiv ℝ P z_star).toLinearMap)).mp hP_inj⟩
  let L_P : ℂ ≃L[ℝ] ℂ :=
    (LinearEquiv.ofBijective (fderiv ℝ P z_star).toLinearMap hP_bij).toContinuousLinearEquiv
  have hP_strict : HasStrictFDerivAt P (L_P : ℂ →L[ℝ] ℂ) z_star :=
    hP_sm.hasStrictFDerivAt (by simp)
  let e_P := hP_strict.toOpenPartialHomeomorph P
  have hz_src : z_star ∈ e_P.source := hP_strict.mem_toOpenPartialHomeomorph_source
  have hPz : P z_star = (r_box : ℂ) * Complex.exp ((θ_star : ℂ) * I) := by
    dsimp only [P]
    rw [(hΨ_prop z_star hz_ball).1]
    have hsymm : (F.symm ⟨z_star, hz_ball⟩).1 = Φ (r_box, θ_star) := by
      change (F.symm (F ⟨Φ (r_box, θ_star), hΦ_W _ hcenter⟩)).1 = _
      simp only [Homeomorph.symm_apply_apply]
    rw [hsymm]; exact hΦ_proj _ hcenter
  -- Nonconstancy `fderiv ℝ (fun w => Ψ w 0) z_star ≠ 0` from surjectivity of `L_P`.
  have hnc : fderiv ℝ (fun w => Ψ w 0) z_star ≠ 0 := by
    obtain ⟨v, hv⟩ := hP_bij.2 (1 : ℂ)
    have hv0 : fderiv ℝ Ψ z_star v 0 = 1 := by
      rw [hP_fd, ContinuousLinearMap.comp_apply] at hv
      simpa [spatialGraphProjection, Complex.equivRealProdCLM_symm_apply] using congrArg Complex.re hv
    have hfd0 : fderiv ℝ (fun w => Ψ w 0) z_star v = fderiv ℝ Ψ z_star v 0 := by
      have h1 := ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)).hasFDerivAt.comp z_star
        hΨ_diff.hasFDerivAt).fderiv
      change fderiv ℝ ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)) ∘ Ψ) z_star v = _
      rw [h1]; rfl
    intro h0
    rw [h0, zero_apply] at hfd0
    linarith only [hv0, hfd0]
  -- Smooth polar diffeomorphism `pol : ℂ → ℂ` around `0`.
  let pol : ℂ → ℂ := fun w =>
    ((r_box + w.re : ℝ) : ℂ) * Complex.exp (((θ_star + sign * w.im : ℝ) : ℂ) * I)
  have hpol0 : pol 0 = P z_star := by
    rw [hPz]; dsimp only [pol]; simp
  let f₁ : ℂ → ℂ := fun w => (r_box : ℂ) + Complex.ofRealCLM (Complex.reCLM w)
  let A₁ : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.reCLM
  have hf₁ : HasFDerivAt f₁ A₁ 0 := A₁.hasFDerivAt.const_add (r_box : ℂ)
  let A₂ : ℂ →L[ℝ] ℂ := ContinuousLinearMap.smulRight Complex.imCLM ((sign : ℂ) * I)
  let f₂ : ℂ → ℂ := fun w => (θ_star : ℂ) * I + A₂ w
  have hf₂ : HasFDerivAt f₂ A₂ 0 := A₂.hasFDerivAt.const_add ((θ_star : ℂ) * I)
  let E_exp : ℂ →L[ℝ] ℂ :=
    (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (Complex.exp ((θ_star : ℂ) * I))).restrictScalars ℝ
  have hexp_at : HasFDerivAt Complex.exp E_exp (f₂ 0) := by
    have hf20 : f₂ 0 = (θ_star : ℂ) * I := by simp [f₂, A₂]
    rw [hf20]
    exact (Complex.hasDerivAt_exp ((θ_star : ℂ) * I)).hasFDerivAt.restrictScalars ℝ
  have hcexp : HasFDerivAt (Complex.exp ∘ f₂) (E_exp.comp A₂) 0 := hexp_at.comp 0 hf₂
  have hpol_eq : pol = fun w => f₁ w * (Complex.exp ∘ f₂) w := by
    funext w
    have h1 : f₁ w = ((r_box + w.re : ℝ) : ℂ) := by simp [f₁]
    have h2 : f₂ w = ((θ_star + sign * w.im : ℝ) : ℂ) * I := by
      simp only [f₂, A₂, ContinuousLinearMap.smulRight_apply, Complex.imCLM_apply,
        Complex.real_smul]; push_cast; ring
    change ((r_box + w.re : ℝ) : ℂ) * Complex.exp (((θ_star + sign * w.im : ℝ) : ℂ) * I) =
      f₁ w * Complex.exp (f₂ w)
    rw [h1, h2]
  have hpol_fd : HasFDerivAt pol
      (f₁ 0 • (E_exp.comp A₂) + (Complex.exp ∘ f₂) 0 • A₁) 0 := by
    rw [hpol_eq]; exact hf₁.mul hcexp
  let D_pol : ℂ →L[ℝ] ℂ := f₁ 0 • (E_exp.comp A₂) + (Complex.exp ∘ f₂) 0 • A₁
  have hDpol_apply : ∀ v : ℂ, D_pol v =
      ((v.re : ℂ) + (r_box : ℂ) * ((v.im : ℂ) * ((sign : ℂ) * I))) *
        Complex.exp ((θ_star : ℂ) * I) := by
    intro v
    have hf10 : f₁ 0 = (r_box : ℂ) := by simp [f₁]
    have hf20 : f₂ 0 = (θ_star : ℂ) * I := by simp [f₂, A₂]
    simp only [D_pol, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, Function.comp_apply, hf10, hf20, E_exp, A₂, A₁,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self, Complex.ofRealCLM_apply, Complex.reCLM_apply,
      Complex.imCLM_apply, smul_eq_mul, Complex.real_smul]
    ring
  have hDpol_inj : Injective D_pol := by
    intro v₁ v₂ hv
    have h0 : D_pol (v₁ - v₂) = 0 := by rw [map_sub, hv, sub_self]
    rw [hDpol_apply] at h0
    have hfac : (((v₁ - v₂).re : ℂ) + (r_box : ℂ) * (((v₁ - v₂).im : ℂ) * ((sign : ℂ) * I))) = 0 :=
      (mul_eq_zero.mp h0).resolve_right (Complex.exp_ne_zero _)
    have hre : (v₁ - v₂).re = 0 := by
      have := congrArg Complex.re hfac
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, Complex.zero_re] at this
      exact this
    have him : (v₁ - v₂).im = 0 := by
      have := congrArg Complex.im hfac
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.mul_re,
        Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_one, mul_zero, zero_mul, sub_zero,
        add_zero, zero_add, Complex.zero_im] at this
      have hsign_ne : sign ≠ 0 := by rcases hsign with rfl | rfl <;> norm_num
      have hprod : r_box * ((v₁ - v₂).im * sign) = 0 := this
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hr_box.ne')).resolve_right hsign_ne
    exact sub_eq_zero.mp (Complex.ext hre him)
  have hDpol_bij : Bijective D_pol :=
    ⟨hDpol_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl
      (f := D_pol.toLinearMap)).mp hDpol_inj⟩
  let L_pol : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofBijective D_pol.toLinearMap hDpol_bij).toContinuousLinearEquiv
  -- Local inverse `e_P.symm` at `P z_star` and composition `ξ := e_P.symm ∘ pol`.
  have hinv_fd : HasFDerivAt e_P.symm (L_P.symm : ℂ →L[ℝ] ℂ) (P z_star) := by
    have hfw : HasFDerivAt P (L_P : ℂ →L[ℝ] ℂ) (e_P.symm (P z_star)) := by
      have hEq : P z_star = e_P z_star := rfl
      rw [hEq, e_P.left_inv hz_src]
      exact hP_strict.hasFDerivAt
    exact HasFDerivAt.of_local_left_inverse
      (e_P.symm.continuousAt (e_P.map_source hz_src)) hfw
      (by filter_upwards [e_P.open_target.mem_nhds (e_P.map_source hz_src)] with y hy
          exact e_P.right_inv hy)
  let ξ : ℂ → ℂ := fun w => e_P.symm (pol w)
  let L_ξ : ℂ ≃L[ℝ] ℂ := L_pol.trans L_P.symm
  have hξ_fd : HasFDerivAt ξ (L_ξ : ℂ →L[ℝ] ℂ) 0 := by
    have h1 : HasFDerivAt e_P.symm (L_P.symm : ℂ →L[ℝ] ℂ) (pol 0) := by rwa [hpol0]
    exact h1.comp 0 hpol_fd
  -- Choose `δ₀ > 0` so `w ↦ (r_box + w.re, θ_star + sign * w.im)` maps `closedBall 0 δ₀` into
  -- `S_rect` with `(F (Φ ...)).1 ∈ e_P.source`, and `pol` is injective on `closedBall 0 δ₀`.
  let mapR : ℂ → ℝ × ℝ := fun w => (r_box + w.re, θ_star + sign * w.im)
  have hmapR_cont : Continuous mapR :=
    (continuous_const.add Complex.continuous_re).prodMk
      (continuous_const.add (continuous_const.mul Complex.continuous_im))
  have hmapR0 : mapR 0 = (r_box, θ_star) := by simp [mapR]
  have hS_nhd : mapR ⁻¹' S_rect ∈ 𝓝 (0 : ℂ) :=
    hmapR_cont.continuousAt.preimage_mem_nhds (hS_open.mem_nhds (by rwa [hmapR0]))
  have hFΦ_nhd : {x : ℝ × ℝ | ∃ hx : x ∈ S_rect, (F ⟨Φ x, hΦ_W x hx⟩).1 ∈ e_P.source} ∈
      𝓝 (r_box, θ_star) := by
    have hΦ_at : ContinuousAt Φ (r_box, θ_star) := hΦ_cont.continuousAt (hS_open.mem_nhds hcenter)
    let O_M : Set M := (Subtype.val : W → M) '' (F ⁻¹' (Subtype.val ⁻¹' e_P.source))
    have hOM_open : IsOpen O_M :=
      W.isOpen.isOpenMap_subtype_val _
        ((e_P.open_source.preimage continuous_subtype_val).preimage F.continuous)
    have hΦ0_OM : Φ (r_box, θ_star) ∈ O_M := ⟨⟨Φ (r_box, θ_star), hΦ_W _ hcenter⟩, hz_src, rfl⟩
    filter_upwards [hS_open.mem_nhds hcenter, hΦ_at.preimage_mem_nhds (hOM_open.mem_nhds hΦ0_OM)]
      with x hxS hxOM
    rcases hxOM with ⟨w, hw, hwEq⟩
    have hw' : w = ⟨Φ x, hΦ_W x hxS⟩ := Subtype.ext hwEq
    exact ⟨hxS, hw' ▸ hw⟩
  have hboth_nhd : mapR ⁻¹' {x : ℝ × ℝ | ∃ hx : x ∈ S_rect, (F ⟨Φ x, hΦ_W x hx⟩).1 ∈ e_P.source} ∈
      𝓝 (0 : ℂ) :=
    hmapR_cont.continuousAt.preimage_mem_nhds (by rwa [hmapR0])
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.mem_nhds_iff.mp hboth_nhd
  let δ₀ : ℝ := min (δ₁ / 2) (min (r_box / 2) (1 / 2))
  have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hδ₁_pos) (lt_min (half_pos hr_box) (by norm_num))
  have hξ_agree : ∀ w ∈ closedBall (0 : ℂ) δ₀,
      ∃ hx : (r_box + w.re, θ_star + sign * w.im) ∈ S_rect,
        ξ w = (F ⟨Φ (r_box + w.re, θ_star + sign * w.im), hΦ_W _ hx⟩).1 := by
    intro w hw
    have hw_lt : w ∈ ball (0 : ℂ) δ₁ := by
      rw [mem_ball_zero_iff]
      have hw_le : ‖w‖ ≤ δ₀ := mem_closedBall_zero_iff.mp hw
      have h1 : δ₀ ≤ δ₁ / 2 := min_le_left _ _
      linarith only [hw_le, h1, hδ₁_pos]
    obtain ⟨hx, hsrc⟩ := hδ₁ hw_lt
    refine ⟨hx, ?_⟩
    set z_w : ℂ := (F ⟨Φ (mapR w), hΦ_W _ hx⟩).1
    have hzw_ball : z_w ∈ ball (0 : ℂ) 1 := (F ⟨Φ (mapR w), hΦ_W _ hx⟩).2
    have hPzw : P z_w = pol w := by
      dsimp only [P]
      rw [(hΨ_prop z_w hzw_ball).1]
      have hsymm : (F.symm ⟨z_w, hzw_ball⟩).1 = Φ (mapR w) := by
        change (F.symm (F ⟨Φ (mapR w), hΦ_W _ hx⟩)).1 = _
        simp only [Homeomorph.symm_apply_apply]
      rw [hsymm]
      exact hΦ_proj (mapR w) hx
    change e_P.symm (pol w) = z_w
    rw [← hPzw]
    exact e_P.left_inv hsrc
  have hξ_inj : InjOn ξ (closedBall (0 : ℂ) δ₀) := by
    intro w₁ hw₁ w₂ hw₂ hEq
    obtain ⟨hx₁, hξ₁⟩ := hξ_agree w₁ hw₁
    obtain ⟨hx₂, hξ₂⟩ := hξ_agree w₂ hw₂
    have hF_eq : F ⟨Φ (mapR w₁), hΦ_W _ hx₁⟩ = F ⟨Φ (mapR w₂), hΦ_W _ hx₂⟩ :=
      Subtype.ext (hξ₁.symm.trans (hEq.trans hξ₂))
    have hΦ_eq : Φ (mapR w₁) = Φ (mapR w₂) := congrArg Subtype.val (F.injective hF_eq)
    have hpol_eq' : pol w₁ = pol w₂ := by
      have h1 := hΦ_proj (mapR w₁) hx₁
      have h2 := hΦ_proj (mapR w₂) hx₂
      rw [hΦ_eq] at h1; exact h1.symm.trans h2
    have hw1_le : ‖w₁‖ ≤ δ₀ := mem_closedBall_zero_iff.mp hw₁
    have hw2_le : ‖w₂‖ ≤ δ₀ := mem_closedBall_zero_iff.mp hw₂
    have hδ_r : δ₀ ≤ r_box / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hδ_half : δ₀ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hr1_pos : 0 < r_box + w₁.re := by
      have := (abs_le.mp (Complex.abs_re_le_norm w₁)).1
      linarith only [this, hw1_le, hδ_r, hr_box]
    have hr2_pos : 0 < r_box + w₂.re := by
      have := (abs_le.mp (Complex.abs_re_le_norm w₂)).1
      linarith only [this, hw2_le, hδ_r, hr_box]
    have hnorm := congrArg norm hpol_eq'
    simp only [pol, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr1_pos.le,
      Real.norm_of_nonneg hr2_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one] at hnorm
    have hre_eq : w₁.re = w₂.re := by linarith only [hnorm]
    have hexp_eq : Complex.exp (((θ_star + sign * w₁.im : ℝ) : ℂ) * I) =
        Complex.exp (((θ_star + sign * w₂.im : ℝ) : ℂ) * I) := by
      dsimp only [pol] at hpol_eq'
      rw [hre_eq] at hpol_eq'
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr2_pos.ne') hpol_eq'
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
    have him_eq_k : sign * (w₁.im - w₂.im) = (k : ℝ) * (2 * Real.pi) := by
      have him := congrArg Complex.im hk
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.add_im, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
        Complex.re_ofNat, Complex.im_ofNat, mul_one, mul_zero, zero_mul, add_zero, sub_zero] at him
      linarith only [him]
    have hdiff_le : |sign * (w₁.im - w₂.im)| ≤ 1 := by
      have h1 := Complex.abs_im_le_norm w₁
      have h2 := Complex.abs_im_le_norm w₂
      have hs1 : |sign| = 1 := by rcases hsign with rfl | rfl <;> norm_num
      rw [abs_mul, hs1, one_mul]
      have htri := abs_sub w₁.im w₂.im
      linarith only [htri, h1, h2, hw1_le, hw2_le, hδ_half]
    have hk0 : k = 0 := by
      by_contra hk_ne
      have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
        have : (1 : ℤ) ≤ |k| := Int.one_le_abs hk_ne
        exact_mod_cast this
      have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hge : 2 * Real.pi ≤ |(k : ℝ) * (2 * Real.pi)| := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
        nlinarith only [hk1, hpi3]
      rw [← him_eq_k] at hge
      linarith only [hdiff_le, hge, hpi3]
    subst hk0
    simp only [Int.cast_zero, zero_mul] at him_eq_k
    have hsign_ne : sign ≠ 0 := by rcases hsign with rfl | rfl <;> norm_num
    have him_eq : w₁.im = w₂.im := sub_eq_zero.mp ((mul_eq_zero.mp him_eq_k).resolve_left hsign_ne)
    exact Complex.ext hre_eq him_eq
  exact ⟨ξ, L_ξ, δ₀, hδ₀_pos, hξ_fd, hnc, hξ_agree, hξ_inj⟩

/-! ### 4. `OtherHalfTwoValuedGraph` from a strictly decreasing `AlmostFlatMultigraph` -/

/-- Converts a strictly decreasing `AlmostFlatMultigraph` `(Ψ_g, u_g)` with `ε_g ≤ otherHalfEpsS`
and `|u_g| ≤ r₀` into an `OtherHalfTwoValuedGraph r₀ θ₀` over `[r₀, 3 r₀] × [θ₀, θ₀ + 4π]`. -/
theorem cm1_nba_two_valued_graph_of_multigraph
    {M : Type*} [TopologicalSpace M]
    {Y : M → Fin 3 → ℝ} {κ : M → ℝ}
    {Ψ_g : ℂ → M} {u_g : ℂ → ℝ} {r_g_in r_g_out α : ℝ} {N : ℕ} {ε_g : ℝ}
    (hrg_pos : 0 < r_g_in) (hε_pos : 0 < ε_g) (hε_le : ε_g ≤ otherHalfEpsS)
    (mg : AlmostFlatMultigraph Y κ (ContinuousLinearEquiv.refl ℝ (Fin 3 → ℝ))
      Ψ_g u_g r_g_in r_g_out α N ε_g)
    (hdec : ∀ w ∈ almostFlatLogRegion r_g_in r_g_out α N,
      w + logarithmicGraphStep ∈ almostFlatLogRegion r_g_in r_g_out α N →
      u_g (w + logarithmicGraphStep) < u_g w)
    {r₀ θ₀ : ℝ} (hr₀_in : r_g_in < r₀) (hr₀_out : 3 * r₀ < r_g_out)
    (hθ₀_lo : α < θ₀) (hθ₀_hi : θ₀ + 4 * Real.pi < α + 2 * Real.pi * (N : ℝ))
    (hcone : ∀ w ∈ almostFlatLogRegion r_g_in r_g_out α N, |u_g w| ≤ r₀) :
    OtherHalfTwoValuedGraph r₀ θ₀ (fun x => u_g ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I)) := by
  have hr₀_pos : 0 < r₀ := hrg_pos.trans hr₀_in
  let u : ℝ × ℝ → ℝ := fun x => u_g ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I)
  have hmem_reg : ∀ ρ ∈ Icc r₀ (3 * r₀), ∀ φ ∈ Icc θ₀ (θ₀ + 4 * Real.pi),
      (Real.log ρ : ℂ) + (φ : ℂ) * I ∈ almostFlatLogRegion r_g_in r_g_out α N := by
    intro ρ hρ φ hφ
    have hρ_pos : 0 < ρ := hr₀_pos.trans_le hρ.1
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
      exact Real.log_lt_log hrg_pos (lt_of_lt_of_le hr₀_in hρ.1)
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
      exact Real.log_lt_log hρ_pos (lt_of_le_of_lt hρ.2 hr₀_out)
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, Complex.I_re, mul_one, mul_zero, zero_add, add_zero]
      linarith only [hθ₀_lo, hφ.1]
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, Complex.I_re, mul_one, mul_zero, zero_add, add_zero]
      linarith only [hθ₀_hi, hφ.2]
  refine OtherHalfTwoValuedGraph.of_lipPolar hr₀_pos ?_ ?_ ?_ ?_
  · -- Continuity on `Icc r₀ (3 * r₀) ×ˢ Icc θ₀ (θ₀ + 4π)`.
    intro x hx
    have hcont_at : ContinuousAt u_g ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I) :=
      (mg.smooth _ (hmem_reg x.1 hx.1 x.2 hx.2)).continuousAt
    have hlog_at : ContinuousAt (fun p : ℝ × ℝ => (Real.log p.1 : ℂ) + (p.2 : ℂ) * I) x :=
      (Complex.continuous_ofReal.continuousAt.comp
        ((Real.continuousAt_log (hr₀_pos.trans_le hx.1.1).ne').comp continuous_fst.continuousAt)).add
        ((Complex.continuous_ofReal.continuousAt.comp continuous_snd.continuousAt).mul continuousAt_const)
    exact (ContinuousAt.comp (g := u_g)
      (f := fun p : ℝ × ℝ => (Real.log p.1 : ℂ) + (p.2 : ℂ) * I) hcont_at hlog_at).continuousWithinAt
  · -- Strict sheet separation `u(ρ, φ + 2π) < u(ρ, φ)`.
    intro ρ hρ φ hφ
    have hw := hmem_reg ρ hρ φ ⟨hφ.1, by linarith only [hφ.2, Real.pi_pos]⟩
    have hw2 := hmem_reg ρ hρ (φ + 2 * Real.pi) ⟨by linarith only [hφ.1, Real.pi_pos], by linarith only [hφ.2]⟩
    have hstep : ((Real.log ρ : ℂ) + (φ : ℂ) * I) + logarithmicGraphStep =
        (Real.log ρ : ℂ) + ((φ + 2 * Real.pi : ℝ) : ℂ) * I := by
      dsimp only [logarithmicGraphStep]; push_cast; ring
    have h := hdec _ hw (by rwa [hstep])
    rwa [hstep] at h
  · -- Cone bound `|u(ρ, φ)| ≤ ρ`.
    intro ρ hρ φ hφ
    exact (hcone _ (hmem_reg ρ hρ φ hφ)).trans hρ.1
  · -- Polar Lipschitz bound via 1D radial & angular MVT.
    intro ρ₁ hρ₁ φ₁ hφ₁ ρ₂ hρ₂ φ₂ hφ₂
    -- Step A: radial segment `(ρ, φ₁)` from `ρ₁` to `ρ₂`.
    have hrad : |u (ρ₁, φ₁) - u (ρ₂, φ₁)| ≤ ε_g * |ρ₁ - ρ₂| := by
      let f_r : ℝ → ℝ := fun r => u_g ((Real.log r : ℂ) + (φ₁ : ℂ) * I)
      have hf_der : ∀ r ∈ Icc r₀ (3 * r₀),
          HasDerivAt f_r (fderiv ℝ u_g ((Real.log r : ℂ) + (φ₁ : ℂ) * I) (r⁻¹ : ℂ)) r := by
        intro r hr
        have hr_pos : 0 < r := hr₀_pos.trans_le hr.1
        have hu_d : HasFDerivAt u_g (fderiv ℝ u_g ((Real.log r : ℂ) + (φ₁ : ℂ) * I))
            ((Real.log r : ℂ) + (φ₁ : ℂ) * I) :=
          ((mg.smooth _ (hmem_reg r hr φ₁ hφ₁)).differentiableAt (by simp)).hasFDerivAt
        have hpath_d : HasDerivAt (fun t : ℝ => (Real.log t : ℂ) + (φ₁ : ℂ) * I) (r⁻¹ : ℂ) r := by
          have h1 := (Real.hasDerivAt_log hr_pos.ne').ofReal_comp
          simpa using h1.add_const ((φ₁ : ℂ) * I)
        exact hu_d.comp_hasDerivAt r hpath_d
      have hf_bd : ∀ r ∈ Icc r₀ (3 * r₀), ‖deriv f_r r‖ ≤ ε_g := by
        intro r hr
        have hr_pos : 0 < r := hr₀_pos.trans_le hr.1
        rw [(hf_der r hr).deriv, Real.norm_eq_abs]
        have hlin : fderiv ℝ u_g ((Real.log r : ℂ) + (φ₁ : ℂ) * I) (r⁻¹ : ℂ) =
            r⁻¹ * fderiv ℝ u_g ((Real.log r : ℂ) + (φ₁ : ℂ) * I) 1 := by
          have : (r⁻¹ : ℂ) = r⁻¹ • (1 : ℂ) := by simp [Complex.real_smul]
          rw [this, map_smul, smul_eq_mul]
        rw [hlin, abs_mul, abs_of_pos (inv_pos.mpr hr_pos)]
        have hgr := mg.gradient _ (hmem_reg r hr φ₁ hφ₁)
        have hre_eq : ((Real.log r : ℂ) + (φ₁ : ℂ) * I).re = Real.log r := by simp
        rw [hre_eq, show (2 : ℝ) * Real.log r = Real.log (r ^ 2) by rw [Real.log_pow]; ring,
          Real.exp_log (sq_pos_of_pos hr_pos)] at hgr
        have hsq : (fderiv ℝ u_g ((Real.log r : ℂ) + (φ₁ : ℂ) * I) 1) ^ 2 ≤ (ε_g * r) ^ 2 := by
          nlinarith only [hgr, sq_nonneg (fderiv ℝ u_g ((Real.log r : ℂ) + (φ₁ : ℂ) * I) I)]
        have habs : |fderiv ℝ u_g ((Real.log r : ℂ) + (φ₁ : ℂ) * I) 1| ≤ ε_g * r :=
          le_of_sq_le_sq (by rwa [sq_abs]) (mul_nonneg hε_pos.le hr_pos.le)
        calc r⁻¹ * |fderiv ℝ u_g ((Real.log r : ℂ) + (φ₁ : ℂ) * I) 1|
            ≤ r⁻¹ * (ε_g * r) := mul_le_mul_of_nonneg_left habs (inv_pos.mpr hr_pos).le
          _ = ε_g := by field_simp [hr_pos.ne']
      simpa only [f_r, Real.norm_eq_abs] using
        Convex.norm_image_sub_le_of_norm_deriv_le (fun r hr => (hf_der r hr).differentiableAt)
          hf_bd (convex_Icc r₀ (3 * r₀)) hρ₂ hρ₁
    -- Step B: angular segment `(ρ₂, φ)` from `φ₁` to `φ₂`.
    have hang : |u (ρ₂, φ₁) - u (ρ₂, φ₂)| ≤ ε_g * (3 * r₀) * |φ₁ - φ₂| := by
      let f_a : ℝ → ℝ := fun φ => u_g ((Real.log ρ₂ : ℂ) + (φ : ℂ) * I)
      have hρ₂_pos : 0 < ρ₂ := hr₀_pos.trans_le hρ₂.1
      have hf_der : ∀ φ ∈ Icc θ₀ (θ₀ + 4 * Real.pi),
          HasDerivAt f_a (fderiv ℝ u_g ((Real.log ρ₂ : ℂ) + (φ : ℂ) * I) I) φ := by
        intro φ hφ
        have hu_d : HasFDerivAt u_g (fderiv ℝ u_g ((Real.log ρ₂ : ℂ) + (φ : ℂ) * I))
            ((Real.log ρ₂ : ℂ) + (φ : ℂ) * I) :=
          ((mg.smooth _ (hmem_reg ρ₂ hρ₂ φ hφ)).differentiableAt (by simp)).hasFDerivAt
        have hpath_d : HasDerivAt (fun t : ℝ => (Real.log ρ₂ : ℂ) + (t : ℂ) * I) I φ := by
          simpa using ((Complex.ofRealCLM.hasDerivAt (x := φ)).mul_const I).const_add (Real.log ρ₂ : ℂ)
        exact hu_d.comp_hasDerivAt φ hpath_d
      have hf_bd : ∀ φ ∈ Icc θ₀ (θ₀ + 4 * Real.pi), ‖deriv f_a φ‖ ≤ ε_g * (3 * r₀) := by
        intro φ hφ
        rw [(hf_der φ hφ).deriv, Real.norm_eq_abs]
        have hgr := mg.gradient _ (hmem_reg ρ₂ hρ₂ φ hφ)
        have hre_eq : ((Real.log ρ₂ : ℂ) + (φ : ℂ) * I).re = Real.log ρ₂ := by simp
        rw [hre_eq, show (2 : ℝ) * Real.log ρ₂ = Real.log (ρ₂ ^ 2) by rw [Real.log_pow]; ring,
          Real.exp_log (sq_pos_of_pos hρ₂_pos)] at hgr
        have hsq : (fderiv ℝ u_g ((Real.log ρ₂ : ℂ) + (φ : ℂ) * I) I) ^ 2 ≤ (ε_g * ρ₂) ^ 2 := by
          nlinarith only [hgr, sq_nonneg (fderiv ℝ u_g ((Real.log ρ₂ : ℂ) + (φ : ℂ) * I) 1)]
        have habs : |fderiv ℝ u_g ((Real.log ρ₂ : ℂ) + (φ : ℂ) * I) I| ≤ ε_g * ρ₂ :=
          le_of_sq_le_sq (by rwa [sq_abs]) (mul_nonneg hε_pos.le hρ₂_pos.le)
        exact habs.trans (mul_le_mul_of_nonneg_left hρ₂.2 hε_pos.le)
      simpa only [f_a, Real.norm_eq_abs] using
        Convex.norm_image_sub_le_of_norm_deriv_le (fun φ hφ => (hf_der φ hφ).differentiableAt)
          hf_bd (convex_Icc θ₀ (θ₀ + 4 * Real.pi)) hφ₂ hφ₁
    have htri : |u (ρ₁, φ₁) - u (ρ₂, φ₂)| ≤ |u (ρ₁, φ₁) - u (ρ₂, φ₁)| + |u (ρ₂, φ₁) - u (ρ₂, φ₂)| := by
      have := abs_add_le (u (ρ₁, φ₁) - u (ρ₂, φ₁)) (u (ρ₂, φ₁) - u (ρ₂, φ₂))
      simpa only [sub_add_sub_cancel] using this
    have hsum_nn : 0 ≤ |ρ₁ - ρ₂| + 3 * r₀ * |φ₁ - φ₂| := by
      have : 0 ≤ 3 * r₀ * |φ₁ - φ₂| := mul_nonneg (by positivity) (abs_nonneg _)
      linarith only [abs_nonneg (ρ₁ - ρ₂), this]
    nlinarith only [htri, hrad, hang, hε_le, hsum_nn]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_nba_inner_ball_connected
#print axioms TwoAxisHelicoid.cm1_nba_periodic_loop_of_paths
#print axioms TwoAxisHelicoid.cm1_nba_crossing_chart_of_polar_section
#print axioms TwoAxisHelicoid.cm1_nba_two_valued_graph_of_multigraph
