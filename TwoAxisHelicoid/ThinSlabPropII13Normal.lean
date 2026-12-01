import TwoAxisHelicoid.ThinSlabPart3Interfaces
import TwoAxisHelicoid.ThinSlabConformalDisk
import TwoAxisHelicoid.ThinSlabOuterSlope
import TwoAxisHelicoid.ThinSlabPropII13LocalGraph
import TwoAxisHelicoid.OrthogonalMeanCurvature
import TwoAxisHelicoid.OtherHalfPropII13

/-!
# Thin-slab CM IV Proposition II.1.3 helpers: submanifold restriction, unit normal, and bounds

Prepares the geometric inputs required by `otherHalf_propII13_complete` and
`thinSlab_disk_frontier_hits_band` from a `ThinSlabVerticalDisk` and a `ThinSlabPairGraph`:

* `thinSlab_connectedComponent_submanifold`: restricts `M` to the path-connected clopen component
  `M_c = connectedComponentOpen y` carrying `closure V`, preserving closed embedding, regularity,
  minimality, and closed-disk topology.
* `tubeUnitNormalAt_orthogonal_logarithmicGraph`: any unit normal `n` at `Ψ w` of a smooth
  logarithmic graph `Y (Ψ w) = logarithmicGraph u w` is orthogonal to the graph tangent plane,
  hence satisfies `n 2 ≠ 0`.
* `thinSlab_disk_global_unit_normal`: extracts a globally continuous unit normal `N_V : M → 𝔼` on
  `V` for an orthogonally normalized frame `Y_norm q = L (Y q - Y y)` with `0 < N_V (Ψ w) 2` on
  the multivalued graph.
* `thinSlab_pairGraph_sign_norm_and_bounds`: sign-normalizes a `ThinSlabPairGraph` so that
  `u_norm` strictly decreases across consecutive sheets, establishes radial/angular height and
  Lipschitz bounds, builds `OtherHalfTwoValuedGraph (4 * s) ...`, and extracts the tilted slab
  `(V_s, c_s, H_slab)` for `otherHalf_propII13_complete`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Metric Matrix Topology Filter Function InnerProductSpace
open scoped Matrix RealInnerProductSpace ContDiff Manifold

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ## 1. Path-connected clopen submanifold carrying `closure V` -/

/-- Any `ChartedSpace ℂ P` is locally path-connected. -/
theorem chartedSpace_locallyPathConnectedSpace {P : Type*} [TopologicalSpace P]
    [ChartedSpace ℂ P] : LocallyPathConnectedSpace P := by
  refine ⟨fun x => ?_⟩
  let e := chartAt ℂ x
  have hx : x ∈ e.source := mem_chart_source ℂ x
  have htx : e x ∈ e.target := e.map_source hx
  rw [Filter.hasBasis_iff]
  intro s
  constructor
  · intro hs
    have hpre : e.symm ⁻¹' (s ∩ e.source) ∈ 𝓝 (e x) := by
      have h1 : s ∩ e.source ∈ 𝓝 x := Filter.inter_mem hs (e.open_source.mem_nhds hx)
      have h2 : e.symm (e x) = x := e.left_inv hx
      rw [← h2] at h1
      exact (e.continuousAt_symm htx).preimage_mem_nhds h1
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hpre (e.open_target.mem_nhds htx))
    have hsub_t : ball (e x) δ ⊆ e.target := fun z hz => (hball hz).2
    refine ⟨e.symm '' ball (e x) δ, ⟨?_, ?_⟩, ?_⟩
    · have hopen : IsOpen (e.symm '' ball (e x) δ) :=
        e.isOpen_image_symm_of_subset_target isOpen_ball hsub_t
      exact hopen.mem_nhds ⟨e x, mem_ball_self hδ, e.left_inv hx⟩
    · have hpc_ball : IsPathConnected (ball (e x) δ) :=
        (convex_ball (e x) δ).isPathConnected (nonempty_ball.mpr hδ)
      exact hpc_ball.image' (e.continuousOn_symm.mono hsub_t)
    · rintro p ⟨z, hz, rfl⟩
      exact (hball hz).1.1
  · rintro ⟨i, hi, his⟩
    exact Filter.mem_of_superset hi.1 his

/-- Restrict a `ThinSlabVerticalDisk` (after orthogonal frame normalization `Y_norm q = L (Y q - Y y)`)
to the clopen path-connected component `M_c = connectedComponentOpen y` containing `closure V`. -/
theorem thinSlab_connectedComponent_submanifold
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀)
    (L : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (hL_orth : ∀ a b, L a ⬝ᵥ L b = a ⬝ᵥ b)
    {y : M} (hyV : y ∈ V) :
    let M_c : TopologicalSpace.Opens M := DifferentialGeometry.connectedComponentOpen (I := 𝓘(ℝ,ℂ)) y
    let Y_norm : M → Fin 3 → ℝ := fun q => L (Y q - Y y)
    let Y_sub : M_c → Fin 3 → ℝ := fun q => Y_norm q.1
    let V_sub : Set M_c := Subtype.val ⁻¹' V
    (∀ a b : M_c, Joined a b) ∧
    IsClosedEmbedding Y_sub ∧
    (∀ q : M_c, RegularImmersionChart Y_sub (chartAt ℂ q)) ∧
    (∀ q : M_c, coordinateMeanCurvature (Y_sub ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0) ∧
    IsOpen V_sub ∧
    (closure V ⊆ (M_c : Set M)) ∧
    (∃ H_sub : closedBall (0 : ℂ) 1 ≃ₜ closure V_sub,
      ∀ z : closedBall (0 : ℂ) 1, z.1 ∈ ball (0 : ℂ) 1 ↔ (H_sub z).1 ∈ V_sub) ∧
    (∀ q : M_c, q ∈ frontier V_sub → q.1 ∈ frontier V) := by
  intro M_c Y_norm Y_sub V_sub
  have hY_norm_emb : IsClosedEmbedding Y_norm :=
    L.toHomeomorph.isClosedEmbedding.comp
      ((Homeomorph.subRight (Y y)).isClosedEmbedding.comp d.closedEmbedding)
  have hY_norm_reg : ∀ q : M, RegularImmersionChart Y_norm (chartAt ℂ q) := by
    intro q z hz
    obtain ⟨hsm, hinj⟩ := d.regular q z hz
    have hcomp : Y_norm ∘ (chartAt ℂ q).symm =
        fun w => L ((Y ∘ (chartAt ℂ q).symm) w - Y y) := rfl
    rw [hcomp]
    refine ⟨L.contDiff.contDiffAt.comp _ (hsm.sub contDiffAt_const), ?_⟩
    have hfd : fderiv ℝ (fun w => L ((Y ∘ (chartAt ℂ q).symm) w - Y y)) z =
        L.toContinuousLinearMap.comp (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) z) := by
      have h1 : HasFDerivAt (fun w => (Y ∘ (chartAt ℂ q).symm) w - Y y)
          (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) z) z :=
        (hsm.differentiableAt (by simp)).hasFDerivAt.sub_const (Y y)
      exact (L.hasFDerivAt.comp z h1).fderiv
    rw [hfd]
    exact L.injective.comp hinj
  have hY_norm_min : ∀ q : M,
      coordinateMeanCurvature (Y_norm ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0 := by
    intro q
    have heq : Y_norm ∘ (chartAt ℂ q).symm =
        fun w => (-L (Y y)) + L ((Y ∘ (chartAt ℂ q).symm) w) := by
      funext w
      change L (Y ((chartAt ℂ q).symm w) - Y y) = -L (Y y) + L (Y ((chartAt ℂ q).symm w))
      rw [map_sub]; abel
    rw [heq]
    exact coordinate_minimal_orthogonal_affine L hL_orth (-L (Y y)) (d.minimal q)
  have hpath : ∀ a b : M_c, Joined a b := by
    have instConn : ConnectedSpace M_c :=
      DifferentialGeometry.connectedComponentOpen_connectedSpace (I := 𝓘(ℝ,ℂ)) y
    have instLPC : LocallyPathConnectedSpace M_c := chartedSpace_locallyPathConnectedSpace
    have hpc : IsPathConnected (univ : Set M_c) :=
      isOpen_univ.isConnected_iff_isPathConnected.mp isConnected_univ
    intro a b
    exact (hpc.joinedIn a (mem_univ a) b (mem_univ b)).joined
  have hMc_closed : IsClosed (M_c : Set M) := isClosed_connectedComponent
  have hY_sub_emb : IsClosedEmbedding Y_sub :=
    hY_norm_emb.comp hMc_closed.isClosedEmbedding_subtypeVal
  have hY_sub_reg : ∀ q : M_c, RegularImmersionChart Y_sub (chartAt ℂ q) := by
    intro q u hu
    obtain ⟨_, h2⟩ := tube_opens_chart_symm M_c q hu
    have heq : Y_sub ∘ (chartAt ℂ q).symm =ᶠ[𝓝 u] Y_norm ∘ (chartAt ℂ q.1).symm := by
      filter_upwards [(chartAt ℂ q).open_target.mem_nhds hu] with w hw
      exact congrArg Y_norm (tube_opens_chart_symm M_c q hw).1
    obtain ⟨hsm, hinj⟩ := hY_norm_reg q.1 u h2
    exact ⟨hsm.congr_of_eventuallyEq heq, by rw [heq.fderiv_eq]; exact hinj⟩
  have hY_sub_min : ∀ q : M_c,
      coordinateMeanCurvature (Y_sub ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0 := by
    intro q
    have hq : (chartAt ℂ q) q ∈ (chartAt ℂ q).target :=
      (chartAt ℂ q).map_source (mem_chart_source ℂ q)
    obtain ⟨h1, h2⟩ := tube_opens_chart_symm M_c q hq
    have heq : Y_sub ∘ (chartAt ℂ q).symm =ᶠ[𝓝 ((chartAt ℂ q) q)] Y_norm ∘ (chartAt ℂ q.1).symm := by
      filter_upwards [(chartAt ℂ q).open_target.mem_nhds hq] with w hw
      exact congrArg Y_norm (tube_opens_chart_symm M_c q hw).1
    rw [coordinateMeanCurvature_congr heq]
    have hval : (chartAt ℂ q) q = (chartAt ℂ q.1) q.1 := by
      have hleft := (chartAt ℂ q).left_inv (mem_chart_source ℂ q)
      have hsub : ((chartAt ℂ q).symm ((chartAt ℂ q) q) : M) = q.1 := congrArg Subtype.val hleft
      rw [h1] at hsub
      have := congrArg (chartAt ℂ q.1) hsub
      rwa [(chartAt ℂ q.1).right_inv h2] at this
    rw [hval]
    exact hY_norm_min q.1
  have hV_sub_open : IsOpen V_sub := d.openV.preimage continuous_subtype_val
  obtain ⟨H, hH⟩ := d.closedDisk
  have hclV_sub : closure V ⊆ (M_c : Set M) := by
    have hpc_cb : IsPreconnected (univ : Set (closedBall (0 : ℂ) 1)) := by
      have instConnCB : ConnectedSpace (closedBall (0 : ℂ) 1) :=
        Subtype.connectedSpace ⟨⟨0, mem_closedBall_self zero_le_one⟩,
          (convex_closedBall (0 : ℂ) 1).isPreconnected⟩
      exact isPreconnected_univ
    have hpc_cl : IsPreconnected (closure V) := by
      have heq : closure V = (fun z : closedBall (0 : ℂ) 1 => (H z).1) '' univ := by
        ext m; constructor
        · intro hm
          exact ⟨H.symm ⟨m, hm⟩, mem_univ _, by simp⟩
        · rintro ⟨z, -, rfl⟩; exact (H z).2
      rw [heq]
      exact hpc_cb.image _ (continuous_subtype_val.comp H.continuous).continuousOn
    exact hpc_cl.subset_connectedComponent (subset_closure hyV)
  have hcl_eq : closure V_sub = Subtype.val ⁻¹' closure V :=
    (M_c.isOpen.isOpenMap_subtype_val.preimage_closure_eq_closure_preimage
      continuous_subtype_val V).symm
  have hcl_mem : ∀ p : M_c, p ∈ closure V_sub ↔ p.1 ∈ closure V := fun p => by
    rw [hcl_eq]; rfl
  have hH_sub_ex : ∃ H_sub : closedBall (0 : ℂ) 1 ≃ₜ closure V_sub,
      ∀ z : closedBall (0 : ℂ) 1, z.1 ∈ ball (0 : ℂ) 1 ↔ (H_sub z).1 ∈ V_sub := by
    let toSub : closure V → closure V_sub := fun p =>
      ⟨⟨p.1, hclV_sub p.2⟩, (hcl_mem ⟨p.1, hclV_sub p.2⟩).mpr p.2⟩
    let fromSub : closure V_sub → closure V := fun q =>
      ⟨q.1.1, (hcl_mem q.1).mp q.2⟩
    let eCl : closure V ≃ₜ closure V_sub :=
      { toFun := toSub
        invFun := fromSub
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun :=
          (continuous_subtype_val.subtype_mk (fun p => hclV_sub p.2)).subtype_mk _
        continuous_invFun :=
          (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
    refine ⟨H.trans eCl, fun z => ?_⟩
    exact hH z
  have hfr_sub : ∀ q : M_c, q ∈ frontier V_sub → q.1 ∈ frontier V := by
    intro q hq
    refine ⟨(hcl_mem q).mp hq.1, ?_⟩
    rw [d.openV.interior_eq]
    intro hqV
    exact hq.2 (by rw [hV_sub_open.interior_eq]; exact hqV)
  exact ⟨hpath, hY_sub_emb, hY_sub_reg, hY_sub_min, hV_sub_open, hclV_sub, hH_sub_ex, hfr_sub⟩

/-! ## 2. Global unit normal on `V` oriented upward along `g.Ψ` -/

/-- Any unit normal `n` at a point `Ψ w` of a smooth logarithmic graph
`Y (Ψ w) = logarithmicGraph u w` is orthogonal to the graph tangent plane, hence `n 2 ≠ 0`. -/
theorem tubeUnitNormalAt_orthogonal_logarithmicGraph
    {M : Type*} [TopologicalSpace M] {Y : M → Fin 3 → ℝ}
    {Ψ : ℂ → M} {u : ℂ → ℝ} {U : Set ℂ} {w : ℂ} (hU : IsOpen U) (hw : w ∈ U)
    (hΨ_cont : ContinuousOn Ψ U)
    (hgraph : ∀ z ∈ U, Y (Ψ z) = logarithmicGraph u z)
    (hu_diff : DifferentiableAt ℝ u w)
    {n : 𝔼} (hn : TubeUnitNormalAt Y (Ψ w) n) :
    (∀ v : ℂ, ⟪n, coordinateToEuclidean (fderiv ℝ (logarithmicGraph u) w v)⟫ = 0) ∧
    n 2 ≠ 0 := by
  obtain ⟨hn_unit, e, hreg, hmem_e, hperp⟩ := hn
  let P : ℂ → 𝔼 := coordinateToEuclidean ∘ (Y ∘ e.symm)
  let z₀ : ℂ := e (Ψ w)
  have hz₀_t : z₀ ∈ e.target := e.map_source hmem_e
  have hP_diff : DifferentiableAt ℝ P z₀ :=
    coordinateToEuclidean.differentiableAt.comp z₀ ((hreg z₀ hz₀_t).1.differentiableAt (by simp))
  have hL_inj : Injective (fderiv ℝ P z₀) := by
    have hfd : fderiv ℝ P z₀ =
        coordinateToEuclidean.toContinuousLinearMap.comp (fderiv ℝ (Y ∘ e.symm) z₀) :=
      (coordinateToEuclidean.hasFDerivAt.comp z₀
        ((hreg z₀ hz₀_t).1.differentiableAt (by simp)).hasFDerivAt).fderiv
    rw [hfd]
    exact surfaceCartesianEquiv.symm.injective.comp (hreg z₀ hz₀_t).2
  -- Lower bound `m * ‖ζ‖ ≤ ‖fderiv ℝ P z₀ ζ‖` from compactness of the unit circle `sphere 0 1`.
  have h_inv_ex : ∃ c : ℝ, 0 < c ∧ ∀ ζ : ℂ, ‖ζ‖ ≤ c * ‖fderiv ℝ P z₀ ζ‖ := by
    have hcomp_S : IsCompact (sphere (0 : ℂ) 1) := isCompact_sphere 0 1
    have hne_S : (sphere (0 : ℂ) 1).Nonempty := ⟨1, by simp⟩
    obtain ⟨ζ₀, hζ₀_S, hζ₀_min⟩ := hcomp_S.exists_isMinOn hne_S
      (fderiv ℝ P z₀).continuous.norm.continuousOn
    set m : ℝ := ‖fderiv ℝ P z₀ ζ₀‖
    have hm_pos : 0 < m := by
      rw [norm_pos_iff]
      intro h0
      have hζ₀_zero : ζ₀ = 0 := hL_inj (by rw [h0, map_zero])
      have h1 : ‖ζ₀‖ = 1 := mem_sphere_zero_iff_norm.mp hζ₀_S
      rw [hζ₀_zero, norm_zero] at h1
      norm_num at h1
    refine ⟨m⁻¹, inv_pos.mpr hm_pos, fun ζ => ?_⟩
    by_cases hζ : ζ = 0
    · simp [hζ]
    · have hnorm_pos : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ
      let uζ : ℂ := (‖ζ‖⁻¹ : ℝ) • ζ
      have huζ_S : uζ ∈ sphere (0 : ℂ) 1 := by
        rw [mem_sphere_zero_iff_norm]
        simp only [uζ, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
          inv_mul_cancel₀ hnorm_pos.ne']
      have hm_le : m ≤ ‖fderiv ℝ P z₀ uζ‖ := hζ₀_min huζ_S
      have hscale : ‖fderiv ℝ P z₀ uζ‖ = ‖ζ‖⁻¹ * ‖fderiv ℝ P z₀ ζ‖ := by
        rw [show uζ = (‖ζ‖⁻¹ : ℝ) • ζ from rfl, map_smul, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hnorm_pos)]
      rw [hscale] at hm_le
      have h1 : m * ‖ζ‖ ≤ ‖fderiv ℝ P z₀ ζ‖ := by
        have := mul_le_mul_of_nonneg_left hm_le hnorm_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hnorm_pos.ne', one_mul, mul_comm] at this
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hm_pos.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul] at h2
  obtain ⟨c, hc_pos, h_inv_bound⟩ := h_inv_ex
  -- Key little-o estimate: `|⟪n, P z - P z₀⟫| = o(‖P z - P z₀‖)` as `z → z₀`.
  have hlittle : (fun z => ⟪n, P z - P z₀⟫) =o[𝓝 z₀] (fun z => P z - P z₀) := by
    have ho : (fun z => P z - P z₀ - fderiv ℝ P z₀ (z - z₀)) =o[𝓝 z₀] (fun z => z - z₀) :=
      hP_diff.hasFDerivAt.isLittleO
    rw [Asymptotics.isLittleO_iff] at ho ⊢
    intro ε hε
    set δ : ℝ := min (1 / (2 * c)) (ε / (2 * c))
    have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
    filter_upwards [ho hδ_pos] with z hz
    have h1 : ‖P z - P z₀ - fderiv ℝ P z₀ (z - z₀)‖ ≤ δ * ‖z - z₀‖ := hz
    have h2 : ‖fderiv ℝ P z₀ (z - z₀)‖ - ‖P z - P z₀‖ ≤ ‖P z - P z₀ - fderiv ℝ P z₀ (z - z₀)‖ := by
      have := norm_sub_norm_le (fderiv ℝ P z₀ (z - z₀)) (P z - P z₀)
      rwa [norm_sub_rev (fderiv ℝ P z₀ (z - z₀)) (P z - P z₀)] at this
    have h3 : (1 / c) * ‖z - z₀‖ ≤ ‖fderiv ℝ P z₀ (z - z₀)‖ := by
      rw [one_div, inv_mul_le_iff₀ hc_pos]
      exact h_inv_bound (z - z₀)
    have hδ1 : δ ≤ 1 / (2 * c) := min_le_left _ _
    have hδ2 : δ ≤ ε / (2 * c) := min_le_right _ _
    have hP_ge : (1 / (2 * c)) * ‖z - z₀‖ ≤ ‖P z - P z₀‖ := by
      have hmul : δ * ‖z - z₀‖ ≤ (1 / (2 * c)) * ‖z - z₀‖ :=
        mul_le_mul_of_nonneg_right hδ1 (norm_nonneg _)
      have hhalf : (1 / c) * ‖z - z₀‖ - (1 / (2 * c)) * ‖z - z₀‖ =
          (1 / (2 * c)) * ‖z - z₀‖ := by ring
      linarith only [h1, h2, h3, hmul, hhalf]
    have hinner_eq : ⟪n, P z - P z₀⟫ = ⟪n, P z - P z₀ - fderiv ℝ P z₀ (z - z₀)⟫ := by
      have h := inner_sub_right (𝕜 := ℝ) (x := n) (P z - P z₀) (fderiv ℝ P z₀ (z - z₀))
      rw [h, hperp (z - z₀), sub_zero]
    have hinner_le : ‖⟪n, P z - P z₀⟫‖ ≤ δ * ‖z - z₀‖ := by
      rw [hinner_eq]
      calc ‖⟪n, P z - P z₀ - fderiv ℝ P z₀ (z - z₀)⟫‖
          ≤ ‖n‖ * ‖P z - P z₀ - fderiv ℝ P z₀ (z - z₀)‖ := norm_inner_le_norm _ _
        _ = ‖P z - P z₀ - fderiv ℝ P z₀ (z - z₀)‖ := by rw [hn_unit, one_mul]
        _ ≤ δ * ‖z - z₀‖ := h1
    have hε_bound : δ * ‖z - z₀‖ ≤ ε * ‖P z - P z₀‖ := by
      calc δ * ‖z - z₀‖ ≤ (ε / (2 * c)) * ‖z - z₀‖ :=
            mul_le_mul_of_nonneg_right hδ2 (norm_nonneg _)
        _ = ε * ((1 / (2 * c)) * ‖z - z₀‖) := by ring
        _ ≤ ε * ‖P z - P z₀‖ := mul_le_mul_of_nonneg_left hP_ge hε.le
    exact hinner_le.trans hε_bound
  have hlog_diff : DifferentiableAt ℝ (logarithmicGraph u) w := by
    have hexp_diff : DifferentiableAt ℝ Complex.exp w :=
      ((Complex.hasDerivAt_exp w).hasFDerivAt.restrictScalars ℝ).differentiableAt
    have hre : DifferentiableAt ℝ (fun z : ℂ => (Complex.exp z).re) w :=
      Complex.reCLM.differentiableAt.comp w hexp_diff
    have him : DifferentiableAt ℝ (fun z : ℂ => (Complex.exp z).im) w :=
      Complex.imCLM.differentiableAt.comp w hexp_diff
    rw [differentiableAt_pi]
    intro i; fin_cases i
    · exact hre
    · exact him
    · exact hu_diff
  have horth : ∀ v : ℂ, ⟪n, coordinateToEuclidean (fderiv ℝ (logarithmicGraph u) w v)⟫ = 0 := by
    intro v
    let γ : ℝ → 𝔼 := fun t => coordinateToEuclidean (logarithmicGraph u (w + (t : ℂ) * v))
    have hline : HasDerivAt (fun t : ℝ => w + (t : ℂ) * v) v 0 := by
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) 0 := Complex.ofRealCLM.hasDerivAt
      simpa using (h1.mul_const v).const_add w
    have hline0 : w + ((0 : ℝ) : ℂ) * v = w := by simp
    have hγ_deriv : HasDerivAt γ (coordinateToEuclidean (fderiv ℝ (logarithmicGraph u) w v)) 0 := by
      have hlog_at : HasFDerivAt (logarithmicGraph u) (fderiv ℝ (logarithmicGraph u) w)
          (w + ((0 : ℝ) : ℂ) * v) := by
        rw [hline0]; exact hlog_diff.hasFDerivAt
      have hlog_d := hlog_at.comp_hasDerivAt 0 hline
      exact coordinateToEuclidean.hasFDerivAt.comp_hasDerivAt 0 hlog_d
    have hinner_deriv : HasDerivAt (fun t : ℝ => ⟪n, γ t - γ 0⟫)
        ⟪n, coordinateToEuclidean (fderiv ℝ (logarithmicGraph u) w v)⟫ 0 := by
      have h1 : HasDerivAt (fun t : ℝ => γ t - γ 0)
          (coordinateToEuclidean (fderiv ℝ (logarithmicGraph u) w v)) 0 := hγ_deriv.sub_const (γ 0)
      exact (innerSL ℝ n).hasFDerivAt.comp_hasDerivAt 0 h1
    have hΨ_at : ContinuousAt Ψ w := hΨ_cont.continuousAt (hU.mem_nhds hw)
    have hline_cont : ContinuousAt (fun t : ℝ => w + (t : ℂ) * v) 0 := hline.continuousAt
    have hΨ_line : ContinuousAt (fun t : ℝ => Ψ (w + (t : ℂ) * v)) 0 :=
      ContinuousAt.comp (by rw [hline0]; exact hΨ_at) hline_cont
    have hU_ev : ∀ᶠ t : ℝ in 𝓝 0, w + (t : ℂ) * v ∈ U :=
      hline_cont.preimage_mem_nhds (by rw [hline0]; exact hU.mem_nhds hw)
    have he_ev : ∀ᶠ t : ℝ in 𝓝 0, Ψ (w + (t : ℂ) * v) ∈ e.source :=
      hΨ_line.preimage_mem_nhds (by rw [hline0]; exact e.open_source.mem_nhds hmem_e)
    have hcomp_tendsto : Tendsto (fun t : ℝ => e (Ψ (w + (t : ℂ) * v))) (𝓝 0) (𝓝 z₀) := by
      have h1 : ContinuousAt (fun t : ℝ => e (Ψ (w + (t : ℂ) * v))) 0 :=
        ContinuousAt.comp (by rw [hline0]; exact e.continuousAt hmem_e) hΨ_line
      simpa [hline0, z₀] using h1.tendsto
    have hlittle_t : (fun t : ℝ => ⟪n, γ t - γ 0⟫) =o[𝓝 0] (fun t : ℝ => γ t - γ 0) := by
      have hcomp := hlittle.comp_tendsto hcomp_tendsto
      refine hcomp.congr' ?_ ?_
      · filter_upwards [hU_ev, he_ev] with t htU hte
        have hPt : P (e (Ψ (w + (t : ℂ) * v))) = γ t := by
          simp only [P, γ, Function.comp_apply, e.left_inv hte, hgraph _ htU]
        have hP0 : P z₀ = γ 0 := by
          simp only [P, γ, z₀, hline0, Function.comp_apply, e.left_inv hmem_e, hgraph _ hw]
        change ⟪n, P (e (Ψ (w + (t : ℂ) * v))) - P z₀⟫ = ⟪n, γ t - γ 0⟫
        rw [hPt, hP0]
      · filter_upwards [hU_ev, he_ev] with t htU hte
        have hPt : P (e (Ψ (w + (t : ℂ) * v))) = γ t := by
          simp only [P, γ, Function.comp_apply, e.left_inv hte, hgraph _ htU]
        have hP0 : P z₀ = γ 0 := by
          simp only [P, γ, z₀, hline0, Function.comp_apply, e.left_inv hmem_e, hgraph _ hw]
        change P (e (Ψ (w + (t : ℂ) * v))) - P z₀ = γ t - γ 0
        rw [hPt, hP0]
    have hγ_bigO : (fun t : ℝ => γ t - γ 0) =O[𝓝 0] (fun t : ℝ => t - 0) :=
      hγ_deriv.hasFDerivAt.isBigO_sub
    have ho_t : (fun t : ℝ => ⟪n, γ t - γ 0⟫) =o[𝓝 0] (fun t : ℝ => t - 0) :=
      hlittle_t.trans_isBigO hγ_bigO
    have hzero_deriv : HasDerivAt (fun t : ℝ => ⟪n, γ t - γ 0⟫) 0 0 := by
      rw [hasDerivAt_iff_isLittleO]
      simpa [sub_self, inner_zero_right] using ho_t
    exact hinner_deriv.unique hzero_deriv
  refine ⟨horth, fun hn2 => ?_⟩
  have hexp_d : HasFDerivAt Complex.exp
      (ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp w) |>.restrictScalars ℝ) w :=
    Complex.hasDerivAt_exp w |>.hasFDerivAt.restrictScalars ℝ
  have hre_fd (v : ℂ) : fderiv ℝ (logarithmicGraph u) w v 0 = (Complex.exp w * v).re := by
    have h0 : HasFDerivAt (fun z => logarithmicGraph u z 0)
        (Complex.reCLM.comp (ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp w) |>.restrictScalars ℝ)) w :=
      Complex.reCLM.hasFDerivAt.comp w hexp_d
    have hcomp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).hasFDerivAt.comp w
      hlog_diff.hasFDerivAt
    have huniq := hcomp.unique h0
    simpa [mul_comm] using congrArg (fun L : ℂ →L[ℝ] ℝ => L v) huniq
  have him_fd (v : ℂ) : fderiv ℝ (logarithmicGraph u) w v 1 = (Complex.exp w * v).im := by
    have h1 : HasFDerivAt (fun z => logarithmicGraph u z 1)
        (Complex.imCLM.comp (ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp w) |>.restrictScalars ℝ)) w :=
      Complex.imCLM.hasFDerivAt.comp w hexp_d
    have hcomp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).hasFDerivAt.comp w
      hlog_diff.hasFDerivAt
    have huniq := hcomp.unique h1
    simpa [mul_comm] using congrArg (fun L : ℂ →L[ℝ] ℝ => L v) huniq
  have hdot (v : ℂ) : n 0 * (Complex.exp w * v).re + n 1 * (Complex.exp w * v).im = 0 := by
    have h := horth v
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    simp only [star_trivial, dotProduct, Fin.sum_univ_three, coordinateToEuclidean_apply,
      hre_fd v, him_fd v, hn2, mul_zero, add_zero] at h
    linarith only [h]
  have hd1 := hdot 1
  have hdI := hdot I
  simp only [mul_one, Complex.mul_I_re, Complex.mul_I_im] at hd1 hdI
  have hdet : (Complex.exp w).re ^ 2 + (Complex.exp w).im ^ 2 = Real.exp (2 * w.re) := by
    have h1 : (Complex.exp w).re ^ 2 + (Complex.exp w).im ^ 2 = ‖Complex.exp w‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [h1, Complex.norm_exp, ← Real.exp_nat_mul]; rfl
  have hdet_pos : 0 < (Complex.exp w).re ^ 2 + (Complex.exp w).im ^ 2 := by
    rw [hdet]; exact Real.exp_pos _
  have hsum_zero : ((Complex.exp w).re ^ 2 + (Complex.exp w).im ^ 2) * (n 0 ^ 2 + n 1 ^ 2) = 0 := by
    nlinarith only [hd1, hdI]
  have hn01 : n 0 ^ 2 + n 1 ^ 2 = 0 :=
    (mul_eq_zero.mp hsum_zero).resolve_left hdet_pos.ne'
  have hnorm_sq : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
    have h1 : ‖n‖ ^ 2 = 1 := by rw [hn_unit, one_pow]
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct] at h1
    simp only [star_trivial, dotProduct, Fin.sum_univ_three] at h1
    nlinarith only [h1]
  rw [hn2] at hnorm_sq
  linarith only [hn01, hnorm_sq]

/-- Extract a globally continuous unit normal `N_V : M → 𝔼` on `V` for the normalized frame
`Y_norm q = L (Y q - Y y)`, oriented so that `0 < N_V (Ψ w) 2` on `almostFlatLogRegion`. -/
theorem thinSlab_disk_global_unit_normal
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀)
    (L : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (hL_orth : ∀ a b, L a ⬝ᵥ L b = a ⬝ᵥ b)
    {y : M} {Ψ : ℂ → M} {u : ℂ → ℝ} {ρ₁ ρ₂ α ε : ℝ} {N : ℕ}
    (hρ₁ : 0 < ρ₁) (hρ₁₂ : ρ₁ < ρ₂) (hN : 1 ≤ N)
    (mg : AlmostFlatMultigraph (fun q => Y q - Y y) (surfaceCurvatureScale Y) L Ψ u ρ₁ ρ₂ α N ε)
    (hΨV : ∀ w ∈ almostFlatLogRegion ρ₁ ρ₂ α N, Ψ w ∈ V) :
    ∃ N_V : M → 𝔼,
      ContinuousOn N_V V ∧
      (∀ q ∈ V, TubeUnitNormalAt (fun m => L (Y m - Y y)) q (N_V q)) ∧
      (∀ w ∈ almostFlatLogRegion ρ₁ ρ₂ α N, 0 < N_V (Ψ w) 2) := by
  classical
  let V₀ : TopologicalSpace.Opens M := ⟨V, d.openV⟩
  obtain ⟨_, S, N₀, _, _, _, _, _, _, _, _, _, hRegV, _, _, hN₀_cont, hN₀_unit, hN₀_perp, _, _, _, _⟩ :=
    thin_slab_conformal_disk_structure d
  let Y_norm : M → Fin 3 → ℝ := fun m => L (Y m - Y y)
  let N_raw : M → 𝔼 := fun m =>
    if hm : m ∈ V then coordinateToEuclidean (L (surfaceCartesianEquiv (N₀ ⟨m, hm⟩))) else 0
  have hN_raw_cont : ContinuousOn N_raw V := by
    intro q hq
    have hcontV : Continuous (fun v : V₀ =>
        coordinateToEuclidean (L (surfaceCartesianEquiv (N₀ v)))) :=
      coordinateToEuclidean.continuous.comp
        (L.continuous.comp (surfaceCartesianEquiv.continuous.comp hN₀_cont))
    rw [continuousWithinAt_iff_continuousAt (d.openV.mem_nhds hq)]
    have hopen_emb : IsOpenEmbedding (Subtype.val : V₀ → M) := V₀.isOpen.isOpenEmbedding_subtypeVal
    have hcont_sub : ContinuousAt (N_raw ∘ (Subtype.val : V₀ → M)) ⟨q, hq⟩ := by
      refine hcontV.continuousAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => ?_)
      change (if hm : v.1 ∈ V then coordinateToEuclidean (L (surfaceCartesianEquiv (N₀ ⟨v.1, hm⟩))) else 0) =
        coordinateToEuclidean (L (surfaceCartesianEquiv (N₀ v)))
      split_ifs with hv
      · rfl
      · exact absurd v.2 hv
    exact hopen_emb.continuousAt_iff.mp hcont_sub
  have hN_raw_unit : ∀ q ∈ V, TubeUnitNormalAt Y_norm q (N_raw q) := by
    intro q hq
    simp only [N_raw, hq, ↓reduceDIte]
    let q₀ : V₀ := ⟨q, hq⟩
    let eV : OpenPartialHomeomorph V₀ ℂ := @chartAt ℂ _ V₀ _ S q₀
    have hq₀_src : q₀ ∈ eV.source := @mem_chart_source ℂ V₀ _ _ S q₀
    let eM : OpenPartialHomeomorph M ℂ := otherHalfLiftOpenChart V₀ eV
    have hq_src : q ∈ eM.source := by
      change q ∈ (Subtype.val : V₀ → M) '' eV.source
      exact ⟨q₀, hq₀_src, rfl⟩
    have hreg_eM : RegularImmersionChart Y_norm eM := by
      intro z hz
      have hreg_Y : RegularImmersionChart Y eM := fun w hw => hRegV q₀ w hw
      obtain ⟨hsm, hinj⟩ := hreg_Y z hz
      have hcomp : Y_norm ∘ eM.symm = fun w => L ((Y ∘ eM.symm) w - Y y) := rfl
      rw [hcomp]
      refine ⟨L.contDiff.contDiffAt.comp _ (hsm.sub contDiffAt_const), ?_⟩
      have hfd : fderiv ℝ (fun w => L ((Y ∘ eM.symm) w - Y y)) z =
          L.toContinuousLinearMap.comp (fderiv ℝ (Y ∘ eM.symm) z) :=
        (L.hasFDerivAt.comp z ((hsm.differentiableAt (by simp)).hasFDerivAt.sub_const (Y y))).fderiv
      rw [hfd]
      exact L.injective.comp hinj
    have hnorm1 : ‖coordinateToEuclidean (L (surfaceCartesianEquiv (N₀ q₀)))‖ = 1 := by
      rw [orthogonal_coord_norm_eq hL_orth]
      have heq : coordinateToEuclidean (surfaceCartesianEquiv (N₀ q₀)) = N₀ q₀ := rfl
      rw [heq]; exact hN₀_unit q₀
    refine ⟨hnorm1, eM, hreg_eM, hq_src, fun v => ?_⟩
    have heM_eq : eM q = eV q₀ := by
      have h1 : eM.symm (eV q₀) = q := by
        change (eV.symm (eV q₀) : M) = q
        rw [eV.left_inv hq₀_src]
      rw [← h1, eM.right_inv (eV.map_source hq₀_src)]
    have hsm_q : DifferentiableAt ℝ (Y ∘ eM.symm) (eV q₀) :=
      (hRegV q₀ _ (eV.map_source hq₀_src)).1.differentiableAt (by simp)
    have hfd_norm : fderiv ℝ (coordinateToEuclidean ∘ (Y_norm ∘ eM.symm)) (eM q) v =
        coordinateToEuclidean (L (fderiv ℝ (Y ∘ eM.symm) (eV q₀) v)) := by
      rw [heM_eq]
      have h1 : HasFDerivAt (fun w => (Y ∘ eM.symm) w - Y y)
          (fderiv ℝ (Y ∘ eM.symm) (eV q₀)) (eV q₀) := hsm_q.hasFDerivAt.sub_const (Y y)
      have h2 := (coordinateToEuclidean.hasFDerivAt.comp _ (L.hasFDerivAt.comp (eV q₀) h1)).fderiv
      exact congrArg (fun F => F v) h2
    rw [hfd_norm, coordinateToEuclidean_apply, coordinateToEuclidean_apply,
      EuclideanSpace.inner_toLp_toLp, star_trivial, hL_orth]
    have hperp0 := hN₀_perp q₀ v
    rw [real_inner_comm] at hperp0
    have hcomp_eq : (fun v : V₀ => Y v.1) ∘ eV.symm = Y ∘ eM.symm := rfl
    rw [hcomp_eq] at hperp0
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hperp0
    simp only [star_trivial, coordinateToEuclidean_apply] at hperp0
    exact hperp0
  let R : Set ℂ := almostFlatLogRegion ρ₁ ρ₂ α N
  have hR_open : IsOpen R := by
    have h1 : R = {w : ℂ | Real.log ρ₁ < w.re} ∩ {w : ℂ | w.re < Real.log ρ₂} ∩
        {w : ℂ | α < w.im} ∩ {w : ℂ | w.im < α + 2 * Real.pi * (N : ℝ)} := by
      ext w; simp [R, almostFlatLogRegion, and_assoc]
    rw [h1]
    exact (((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)).inter
      (isOpen_lt continuous_const Complex.continuous_im)).inter
      (isOpen_lt Complex.continuous_im continuous_const)
  have hR_conv : Convex ℝ R := by
    have hgt : ∀ {a b x y L : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 → L < x → L < y → L < a * x + b * y := by
      intro a b x y L ha hb hab hx hy
      by_cases ha0 : a = 0
      · subst ha0; simp at hab; subst hab; simpa using hy
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have h1 : a * L < a * x := mul_lt_mul_of_pos_left hx ha_pos
        have h2 : b * L ≤ b * y := mul_le_mul_of_nonneg_left hy.le hb
        have h3 : L = a * L + b * L := by linear_combination -L * hab
        linarith only [h1, h2, h3]
    have hlt : ∀ {a b x y U : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 → x < U → y < U → a * x + b * y < U := by
      intro a b x y U ha hb hab hx hy
      have h := hgt ha hb hab (show -U < -x by linarith only [hx]) (show -U < -y by linarith only [hy])
      linarith only [h]
    intro x hx z hz a b ha hb hab
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      exact hgt ha hb hab hx.1 hz.1
    · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      exact hlt ha hb hab hx.2.1 hz.2.1
    · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      exact hgt ha hb hab hx.2.2.1 hz.2.2.1
    · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      exact hlt ha hb hab hx.2.2.2 hz.2.2.2
  have hN_raw_ne : ∀ w ∈ R, N_raw (Ψ w) 2 ≠ 0 := fun w hw =>
    (tubeUnitNormalAt_orthogonal_logarithmicGraph hR_open hw mg.continuous
      (fun z hz => mg.graph z hz) ((mg.smooth w hw).differentiableAt (by simp))
      (hN_raw_unit (Ψ w) (hΨV w hw))).2
  let w_mid : ℂ := (((Real.log ρ₁ + Real.log ρ₂) / 2 : ℝ) : ℂ) +
    ((α + Real.pi : ℝ) : ℂ) * I
  have hw_mid : w_mid ∈ R := by
    have hlog_lt : Real.log ρ₁ < Real.log ρ₂ := Real.log_lt_log hρ₁ hρ₁₂
    have hN_r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [w_mid]
    · linarith only [hlog_lt]
    · linarith only [hlog_lt]
    · exact Real.pi_pos
    · nlinarith only [hN_r, Real.pi_pos]
  let σ_N : ℝ := if 0 < N_raw (Ψ w_mid) 2 then 1 else -1
  have hσ_sq : |σ_N| = 1 := by
    dsimp [σ_N]; split_ifs <;> norm_num
  have hσ_pos_mid : 0 < (σ_N • N_raw (Ψ w_mid)) 2 := by
    have hne := hN_raw_ne w_mid hw_mid
    dsimp [σ_N]
    split_ifs with hpos
    · simpa using hpos
    · push Not at hpos
      have hneg : N_raw (Ψ w_mid) 2 < 0 := lt_of_le_of_ne hpos hne
      change (-1 : ℝ) * N_raw (Ψ w_mid) 2 > 0
      linarith only [hneg]
  let N_V : M → 𝔼 := fun m => σ_N • N_raw m
  have hN_V_cont : ContinuousOn N_V V := hN_raw_cont.const_smul σ_N
  have hN_V_unit : ∀ q ∈ V, TubeUnitNormalAt Y_norm q (N_V q) := by
    intro q hq
    obtain ⟨h1, e, hreg, hsrc, hperp⟩ := hN_raw_unit q hq
    refine ⟨?_, e, hreg, hsrc, fun v => ?_⟩
    · simp only [N_V, norm_smul, Real.norm_eq_abs, hσ_sq, one_mul, h1]
    · simp only [N_V, inner_smul_left, RCLike.conj_to_real, hperp v, mul_zero]
  have hN_V_pos : ∀ w ∈ R, 0 < N_V (Ψ w) 2 := by
    have hf_cont : ContinuousOn (fun w => N_V (Ψ w) 2) R :=
      ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp_continuousOn
        (hN_V_cont.comp mg.continuous hΨV))
    have hconn : IsPreconnected ((fun w => N_V (Ψ w) 2) '' R) :=
      hR_conv.isPreconnected.image _ hf_cont
    intro w hw
    by_contra hle; push Not at hle
    have hne : N_V (Ψ w) 2 ≠ 0 := by
      change σ_N * N_raw (Ψ w) 2 ≠ 0
      exact mul_ne_zero (by dsimp [σ_N]; split_ifs <;> norm_num) (hN_raw_ne w hw)
    have hneg : N_V (Ψ w) 2 < 0 := lt_of_le_of_ne hle hne
    have h0_mem : (0 : ℝ) ∈ (fun z => N_V (Ψ z) 2) '' R :=
      hconn.Icc_subset ⟨w, hw, rfl⟩ ⟨w_mid, hw_mid, rfl⟩ ⟨hneg.le, hσ_pos_mid.le⟩
    obtain ⟨z, hz, hz0⟩ := h0_mem
    have hzne : N_V (Ψ z) 2 ≠ 0 := by
      change σ_N * N_raw (Ψ z) 2 ≠ 0
      exact mul_ne_zero (by dsimp [σ_N]; split_ifs <;> norm_num) (hN_raw_ne z hz)
    exact hzne hz0
  exact ⟨N_V, hN_V_cont, hN_V_unit, hN_V_pos⟩

/-! ## 3. Sign normalization, height/Lipschitz bounds, 2-valued graph, and tilted slab -/

/-- Sign-normalize a `ThinSlabPairGraph` so `u_norm` strictly decreases across consecutive sheets,
and establish all height, polar Lipschitz, 2-valued graph, and tilted-slab bounds needed by
`thinSlab_disk_frontier_hits_band` and `otherHalf_propII13_complete`. -/
theorem thinSlab_pairGraph_sign_norm_and_bounds
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀)
    {y : M} {s R_loc : ℝ} {N : ℕ} {ε C₁ C₂ C₃ C₀ β_II13 : ℝ}
    (hp : ThinSlabPairIII11 d C₁ 8 y s)
    (hR_pos : 0 < R_loc)
    (hN : 24 ≤ N) (hε_pos : 0 < ε) (hε_milli : ε ≤ 1 / 1000)
    (hε_epsS : ε ≤ otherHalfEpsS / 100)
    (hε_tilt : ε ≤ otherHalfLemmaBTiltMax / (10 * Real.pi))
    (hNε : 2 * Real.pi * (N : ℝ) * ε ≤ 1 / 100)
    (hC₂ : 8 ≤ C₂) (hC₀ : 100 ≤ C₀)
    (hscale : 8 * C₂ * C₀ * s < R_loc)
    (hβ_H : β_II13 ≤ otherHalfLemmaBHMax 1 * (7 / (96 * C₂)))
    (hβ_tilt : β_II13 ≤ otherHalfLemmaBTiltMax / (40 * C₂))
    (hβ : β₀ * r ≤ β_II13 * R_loc)
    (g : ThinSlabPairGraph d y s R_loc N ε C₂ C₃) :
    let r_in_ext : ℝ := (21 / 32 : ℝ) * s
    let ρstar : ℝ := (7 / 48 : ℝ) * R_loc / C₂
    let φ_a : ℝ := g.α + Real.pi / 2
    let φ_b : ℝ := g.α + 2 * Real.pi * ((N - 1 : ℕ) : ℝ) - Real.pi / 2
    ∃ (L_norm : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (u_norm : ℂ → ℝ) (flipped : Bool),
      (∀ a b, L_norm a ⬝ᵥ L_norm b = a ⬝ᵥ b) ∧
      ((flipped = false ∧ L_norm = g.T ∧ u_norm = g.u) ∨
       (flipped = true ∧ L_norm = g.T.trans utsMgHeightFlip ∧ u_norm = fun w => -g.u w)) ∧
      AlmostFlatMultigraph (fun q => Y q - Y y) (surfaceCurvatureScale Y) L_norm g.Ψ u_norm
        (s / 4) (R_loc / (2 * C₂)) g.α N ε ∧
      (∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N,
        w + logarithmicGraphStep ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N →
        u_norm (w + logarithmicGraphStep) < u_norm w) ∧
      (∀ θ ∈ Ioo g.α (g.α + 2 * Real.pi * (N : ℝ)),
        |u_norm ((Real.log s : ℂ) + (θ : ℂ) * I)| ≤ (175 / 100 : ℝ) * s) ∧
      (∀ ρ ∈ Icc (3 * s / 4) (3 * s), ∀ θ ∈ Ioo g.α (g.α + 2 * Real.pi * (N : ℝ)),
        |u_norm ((Real.log ρ : ℂ) + (θ : ℂ) * I)| ≤ (176 / 100 : ℝ) * s) ∧
      (∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N,
        r_in_ext ≤ Real.exp w.re → |u_norm w| ≤ 3 * Real.exp w.re) ∧
      (∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N,
        4 * s ≤ Real.exp w.re → |u_norm w| ≤ Real.exp w.re) ∧
      OtherHalfTwoValuedGraph (4 * s) ((φ_a + φ_b) / 2 - Real.pi)
        (fun x => u_norm ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I)) ∧
      (∃ (V_s c_s : 𝔼),
        ‖V_s‖ = 1 ∧
        ‖verticalUnit - V_s‖ ≤ otherHalfLemmaBTiltMax ∧
        0 < β₀ * r ∧ β₀ * r ≤ otherHalfLemmaBHMax ρstar / 2 ∧
        ∀ q ∈ V, |⟪V_s, coordinateToEuclidean (L_norm (Y q - Y y)) - c_s⟫| ≤ β₀ * r) := by
  intro r_in_ext ρstar φ_a φ_b
  have hs_pos : 0 < s := hp.s_pos
  have hC₂_pos : 0 < C₂ := by linarith only [hC₂]
  have hs_out : 100 * s < R_loc / (2 * C₂) := by
    have h1 : 8 * C₂ * 100 * s ≤ 8 * C₂ * C₀ * s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC₀ (by positivity)) hs_pos.le
    have h2 : 8 * C₂ * 100 * s < R_loc := h1.trans_lt hscale
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂)]
    nlinarith only [h2, hC₂_pos, hs_pos]
  -- Step 1: `sublinearSepSeparation g.u` is continuous and nowhere zero on the overlap region.
  let R_ov : Set ℂ := almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α (N - 1)
  have hstep_re : ∀ w : ℂ, (w + logarithmicGraphStep).re = w.re := fun w => by
    simp [logarithmicGraphStep]
  have hstep_im : ∀ w : ℂ, (w + logarithmicGraphStep).im = w.im + 2 * Real.pi := fun w => by
    simp [logarithmicGraphStep]
  have hR_ov_sub : ∀ w ∈ R_ov,
      w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N ∧
      w + logarithmicGraphStep ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N := by
    intro w hw
    have hN1 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N)
    refine ⟨⟨hw.1, hw.2.1, hw.2.2.1, by nlinarith only [hw.2.2.2, hN1, Real.pi_pos]⟩, ?_⟩
    refine ⟨by rw [hstep_re]; exact hw.1,
            by rw [hstep_re]; exact hw.2.1,
            by rw [hstep_im]; linarith only [hw.2.2.1, Real.pi_pos],
            by rw [hstep_im]; nlinarith only [hw.2.2.2, hN1, Real.pi_pos]⟩
  have hsep_ne : ∀ w ∈ R_ov, sublinearSepSeparation g.u w ≠ 0 := by
    intro w hw h0
    have hmem := hR_ov_sub w hw
    have hu_eq : g.u (w + logarithmicGraphStep) = g.u w := sub_eq_zero.mp h0
    have hT_eq : g.T (Y (g.Ψ (w + logarithmicGraphStep)) - Y y) = g.T (Y (g.Ψ w) - Y y) := by
      rw [g.mg.graph _ hmem.2, g.mg.graph _ hmem.1]
      ext j; fin_cases j
      · simp [logarithmicGraph, logarithmicGraphStep, Complex.exp_add, Complex.exp_two_pi_mul_I]
      · simp [logarithmicGraph, logarithmicGraphStep, Complex.exp_add, Complex.exp_two_pi_mul_I]
      · simp [logarithmicGraph, hu_eq]
    have hY_eq : Y (g.Ψ (w + logarithmicGraphStep)) = Y (g.Ψ w) :=
      sub_left_inj.mp (g.T.injective hT_eq)
    have hΨ_eq : g.Ψ (w + logarithmicGraphStep) = g.Ψ w := d.closedEmbedding.injective hY_eq
    have hw_eq : w + logarithmicGraphStep = w := g.injOn hmem.2 hmem.1 hΨ_eq
    have hstep0 : logarithmicGraphStep = 0 := add_left_cancel (a := w) (by simpa using hw_eq)
    have him := congrArg Complex.im hstep0
    simp [logarithmicGraphStep] at him
  have hR_ov_conv : Convex ℝ R_ov := by
    have hgt : ∀ {a b x y L : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 → L < x → L < y → L < a * x + b * y := by
      intro a b x y L ha hb hab hx hy
      by_cases ha0 : a = 0
      · subst ha0; simp at hab; subst hab; simpa using hy
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have h1 : a * L < a * x := mul_lt_mul_of_pos_left hx ha_pos
        have h2 : b * L ≤ b * y := mul_le_mul_of_nonneg_left hy.le hb
        have h3 : L = a * L + b * L := by linear_combination -L * hab
        linarith only [h1, h2, h3]
    have hlt : ∀ {a b x y U : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 → x < U → y < U → a * x + b * y < U := by
      intro a b x y U ha hb hab hx hy
      have h := hgt ha hb hab (show -U < -x by linarith only [hx]) (show -U < -y by linarith only [hy])
      linarith only [h]
    intro x hx z hz a b ha hb hab
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      exact hgt ha hb hab hx.1 hz.1
    · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      exact hlt ha hb hab hx.2.1 hz.2.1
    · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      exact hgt ha hb hab hx.2.2.1 hz.2.2.1
    · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      exact hlt ha hb hab hx.2.2.2 hz.2.2.2
  have hsep_cont : ContinuousOn (sublinearSepSeparation g.u) R_ov := by
    intro w hw
    have hmem := hR_ov_sub w hw
    have h1 : ContinuousAt (fun z => g.u (z + logarithmicGraphStep)) w :=
      ContinuousAt.comp ((g.mg.smooth _ hmem.2).continuousAt) (continuousAt_id.add continuousAt_const)
    have h2 : ContinuousAt g.u w := (g.mg.smooth _ hmem.1).continuousAt
    exact (h1.sub h2).continuousWithinAt
  let w_ref : ℂ := (Real.log s : ℂ) + ((g.α + Real.pi : ℝ) : ℂ) * I
  have hw_ref : w_ref ∈ R_ov := by
    have hN1 : (23 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (show 23 ≤ N - 1 by omega)
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [w_ref]
    · exact Real.log_lt_log (by positivity) (by linarith only [hs_pos])
    · exact Real.log_lt_log hs_pos (by linarith only [hs_out, hs_pos])
    · exact Real.pi_pos
    · nlinarith only [hN1, Real.pi_pos]
  have hsep_const_sign :
      (∀ w ∈ R_ov, sublinearSepSeparation g.u w < 0) ∨
      (∀ w ∈ R_ov, 0 < sublinearSepSeparation g.u w) := by
    have hconn := hR_ov_conv.isPreconnected.image _ hsep_cont
    rcases lt_or_gt_of_ne (hsep_ne w_ref hw_ref) with hneg | hpos
    · left; intro w hw
      by_contra hge; push Not at hge
      have h0 : (0 : ℝ) ∈ sublinearSepSeparation g.u '' R_ov :=
        hconn.Icc_subset ⟨w_ref, hw_ref, rfl⟩ ⟨w, hw, rfl⟩ ⟨hneg.le, hge⟩
      obtain ⟨z, hz, hz0⟩ := h0; exact hsep_ne z hz hz0
    · right; intro w hw
      by_contra hle; push Not at hle
      have h0 : (0 : ℝ) ∈ sublinearSepSeparation g.u '' R_ov :=
        hconn.Icc_subset ⟨w, hw, rfl⟩ ⟨w_ref, hw_ref, rfl⟩ ⟨hle, hpos.le⟩
      obtain ⟨z, hz, hz0⟩ := h0; exact hsep_ne z hz hz0
  let flipped : Bool := decide (0 < sublinearSepSeparation g.u w_ref)
  let L_norm : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
    if flipped then g.T.trans utsMgHeightFlip else g.T
  let u_norm : ℂ → ℝ := if flipped then (fun w => -g.u w) else g.u
  have hchoice : (flipped = false ∧ L_norm = g.T ∧ u_norm = g.u) ∨
      (flipped = true ∧ L_norm = g.T.trans utsMgHeightFlip ∧ u_norm = fun w => -g.u w) := by
    cases hf : flipped
    · left; exact ⟨rfl, by simp [L_norm, hf], by simp [u_norm, hf]⟩
    · right; exact ⟨rfl, by simp [L_norm, hf], by simp [u_norm, hf]⟩
  have hmg_norm : AlmostFlatMultigraph (fun q => Y q - Y y) (surfaceCurvatureScale Y) L_norm
      g.Ψ u_norm (s / 4) (R_loc / (2 * C₂)) g.α N ε := by
    rcases hchoice with ⟨_, hL, hu⟩ | ⟨_, hL, hu⟩
    · rw [hL, hu]; exact g.mg
    · rw [hL, hu]; exact almostFlatMultigraph_flip_sign g.mg
  have hL_orth : ∀ a b, L_norm a ⬝ᵥ L_norm b = a ⬝ᵥ b := hmg_norm.orthogonal
  have hsep_norm : ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N,
      w + logarithmicGraphStep ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N →
      u_norm (w + logarithmicGraphStep) < u_norm w := by
    intro w hw hw_step
    have hw_ov : w ∈ R_ov := by
      have hN1 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N)
      refine ⟨hw.1, hw.2.1, hw.2.2.1, ?_⟩
      have him := hw_step.2.2.2
      rw [hstep_im] at him
      nlinarith only [him, hN1, Real.pi_pos]
    rcases hchoice with ⟨hff, _, hu_eq⟩ | ⟨hft, _, hu_eq⟩
    · have hnot : ¬ (0 < sublinearSepSeparation g.u w_ref) := by
        simpa [flipped] using hff
      rcases hsep_const_sign with hall_neg | hall_pos
      · rw [hu_eq]; exact sub_neg.mp (hall_neg w hw_ov)
      · exact (hnot (hall_pos w_ref hw_ref)).elim
    · have hpos : 0 < sublinearSepSeparation g.u w_ref := by
        simpa [flipped] using hft
      rcases hsep_const_sign with hall_neg | hall_pos
      · linarith only [hpos, hall_neg w_ref hw_ref]
      · rw [hu_eq]; dsimp; linarith only [sub_pos.mp (hall_pos w hw_ov)]
  -- Step 2: Polar Lipschitz helper (exact radial & angular MVT on `almostFlatLogRegion`).
  have hrad_lip : ∀ θ ∈ Ioo g.α (g.α + 2 * Real.pi * (N : ℝ)),
      ∀ ρ₁ ∈ Ioo (s / 4) (R_loc / (2 * C₂)), ∀ ρ₂ ∈ Ioo (s / 4) (R_loc / (2 * C₂)),
        |u_norm ((Real.log ρ₁ : ℂ) + (θ : ℂ) * I) - u_norm ((Real.log ρ₂ : ℂ) + (θ : ℂ) * I)| ≤
          ε * |ρ₁ - ρ₂| := by
    intro θ hθ ρ₁ hρ₁ ρ₂ hρ₂
    wlog hle : ρ₁ ≤ ρ₂ generalizing ρ₁ ρ₂
    · rw [abs_sub_comm, abs_sub_comm ρ₁ ρ₂]
      exact this ρ₂ hρ₂ ρ₁ hρ₁ (le_of_not_ge hle)
    let γ : ℝ → ℂ := fun ρ => (Real.log ρ : ℂ) + (θ : ℂ) * I
    have hγ_mem : ∀ ρ ∈ Icc ρ₁ ρ₂, γ ρ ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N := by
      intro ρ hρ
      have hρ_pos : 0 < ρ := (by positivity : (0 : ℝ) < s / 4).trans (hρ₁.1.trans_le hρ.1)
      refine ⟨by simp [γ]; exact Real.log_lt_log (by positivity) (hρ₁.1.trans_le hρ.1),
              by simp [γ]; exact Real.log_lt_log hρ_pos (hρ.2.trans_lt hρ₂.2),
              by simp [γ]; exact hθ.1, by simp [γ]; exact hθ.2⟩
    have hderiv : ∀ ρ ∈ Icc ρ₁ ρ₂,
        HasDerivAt (fun t => u_norm (γ t)) (ρ⁻¹ * fderiv ℝ u_norm (γ ρ) 1) ρ := by
      intro ρ hρ
      have hρ_pos : 0 < ρ := (by positivity : (0 : ℝ) < s / 4).trans (hρ₁.1.trans_le hρ.1)
      have hdu := (hmg_norm.smooth _ (hγ_mem ρ hρ)).differentiableAt (by simp)
      have hγd : HasDerivAt γ ((ρ⁻¹ : ℝ) • (1 : ℂ)) ρ := by
        have h1 := (Real.hasDerivAt_log hρ_pos.ne').ofReal_comp.add_const ((θ : ℂ) * I)
        simpa [γ, Complex.real_smul] using h1
      have hcomp := hdu.hasFDerivAt.comp_hasDerivAt ρ hγd
      rwa [map_smul, smul_eq_mul] at hcomp
    have hspeed : ∀ ρ ∈ Icc ρ₁ ρ₂, ‖deriv (fun t => u_norm (γ t)) ρ‖ ≤ ε := by
      intro ρ hρ
      have hρ_pos : 0 < ρ := (by positivity : (0 : ℝ) < s / 4).trans (hρ₁.1.trans_le hρ.1)
      rw [(hderiv ρ hρ).deriv, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hρ_pos]
      have hgr := hmg_norm.gradient _ (hγ_mem ρ hρ)
      have hre : (γ ρ).re = Real.log ρ := by simp [γ]
      have hexp : Real.exp (2 * Real.log ρ) = ρ ^ 2 := by
        rw [show 2 * Real.log ρ = Real.log ρ * 2 by ring, Real.exp_mul, Real.exp_log hρ_pos]; norm_num
      rw [hre, hexp] at hgr
      have habs : |fderiv ℝ u_norm (γ ρ) 1| ≤ ε * ρ := by
        apply abs_le_of_sq_le_sq _ (mul_nonneg hε_pos.le hρ_pos.le)
        nlinarith only [hgr, sq_nonneg (fderiv ℝ u_norm (γ ρ) I)]
      calc ρ⁻¹ * |fderiv ℝ u_norm (γ ρ) 1| ≤ ρ⁻¹ * (ε * ρ) :=
            mul_le_mul_of_nonneg_left habs (inv_nonneg.mpr hρ_pos.le)
        _ = ε := by field_simp [hρ_pos.ne']
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun ρ hρ => (hderiv ρ hρ).differentiableAt) hspeed (convex_Icc ρ₁ ρ₂)
      (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle)
    simpa only [Real.norm_eq_abs, abs_sub_comm] using hmvt
  have hang_lip : ∀ ρ ∈ Ioo (s / 4) (R_loc / (2 * C₂)),
      ∀ θ₁ ∈ Ioo g.α (g.α + 2 * Real.pi * (N : ℝ)),
      ∀ θ₂ ∈ Ioo g.α (g.α + 2 * Real.pi * (N : ℝ)),
        |u_norm ((Real.log ρ : ℂ) + (θ₁ : ℂ) * I) - u_norm ((Real.log ρ : ℂ) + (θ₂ : ℂ) * I)| ≤
          ε * ρ * |θ₁ - θ₂| := by
    intro ρ hρ θ₁ hθ₁ θ₂ hθ₂
    have hρ_pos : 0 < ρ := (by positivity : (0 : ℝ) < s / 4).trans hρ.1
    wlog hle : θ₁ ≤ θ₂ generalizing θ₁ θ₂
    · rw [abs_sub_comm, abs_sub_comm θ₁ θ₂]
      exact this θ₂ hθ₂ θ₁ hθ₁ (le_of_not_ge hle)
    let γ : ℝ → ℂ := fun θ => (Real.log ρ : ℂ) + (θ : ℂ) * I
    have hγ_mem : ∀ θ ∈ Icc θ₁ θ₂, γ θ ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N := by
      intro θ hθ
      refine ⟨by simp [γ]; exact Real.log_lt_log (by positivity) hρ.1,
              by simp [γ]; exact Real.log_lt_log hρ_pos hρ.2,
              by simp [γ]; exact hθ₁.1.trans_le hθ.1,
              by simp [γ]; exact hθ.2.trans_lt hθ₂.2⟩
    have hderiv : ∀ θ ∈ Icc θ₁ θ₂, HasDerivAt (fun t => u_norm (γ t)) (fderiv ℝ u_norm (γ θ) I) θ := by
      intro θ hθ
      have hdu := (hmg_norm.smooth _ (hγ_mem θ hθ)).differentiableAt (by simp)
      have hγd : HasDerivAt γ I θ := by
        simpa [γ] using ((hasDerivAt_id θ).ofReal_comp.mul_const I).const_add (Real.log ρ : ℂ)
      exact hdu.hasFDerivAt.comp_hasDerivAt θ hγd
    have hspeed : ∀ θ ∈ Icc θ₁ θ₂, ‖deriv (fun t => u_norm (γ t)) θ‖ ≤ ε * ρ := by
      intro θ hθ
      rw [(hderiv θ hθ).deriv, Real.norm_eq_abs]
      have hgr := hmg_norm.gradient _ (hγ_mem θ hθ)
      have hre : (γ θ).re = Real.log ρ := by simp [γ]
      have hexp : Real.exp (2 * Real.log ρ) = ρ ^ 2 := by
        rw [show 2 * Real.log ρ = Real.log ρ * 2 by ring, Real.exp_mul, Real.exp_log hρ_pos]; norm_num
      rw [hre, hexp] at hgr
      apply abs_le_of_sq_le_sq _ (mul_nonneg hε_pos.le hρ_pos.le)
      nlinarith only [hgr, sq_nonneg (fderiv ℝ u_norm (γ θ) 1)]
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun θ hθ => (hderiv θ hθ).differentiableAt) hspeed (convex_Icc θ₁ θ₂)
      (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle)
    simpa only [Real.norm_eq_abs, abs_sub_comm] using hmvt
  -- Step 3: Base height at `ρ = s` from `g.near_center`: `s^2 + u^2 ≤ 4 s^2 ⇒ |u| ≤ (174 / 100) s`.
  obtain ⟨θ₀, hθ₀_lo, hθ₀_hi, hθ₀_edist⟩ := g.near_center
  have hθ₀_dist : dist (coordinateToEuclidean (Y y))
      (coordinateToEuclidean (Y (g.Ψ ((Real.log s : ℂ) + (θ₀ : ℂ) * I)))) ≤ 2 * s :=
    dist_le_of_thinSlabIntrinsicEDist_le d (by positivity) hθ₀_edist
  have hs_Ioo : s ∈ Ioo (s / 4) (R_loc / (2 * C₂)) :=
    ⟨by linarith only [hs_pos], by linarith only [hs_out, hs_pos]⟩
  have hw₀_mem : (Real.log s : ℂ) + (θ₀ : ℂ) * I ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N :=
    ⟨by simp; exact Real.log_lt_log (by positivity) hs_Ioo.1,
     by simp; exact Real.log_lt_log hs_pos hs_Ioo.2,
     by simp; exact hθ₀_lo, by simp; exact hθ₀_hi⟩
  have hbase_θ₀ : |u_norm ((Real.log s : ℂ) + (θ₀ : ℂ) * I)| ≤ (174 / 100 : ℝ) * s := by
    have hnorm_le : ‖coordinateToEuclidean (L_norm (Y (g.Ψ ((Real.log s : ℂ) + (θ₀ : ℂ) * I)) - Y y))‖ ≤
        2 * s := by
      rw [orthogonal_coord_norm_eq hL_orth, map_sub, ← dist_eq_norm, dist_comm]
      exact hθ₀_dist
    rw [hmg_norm.graph _ hw₀_mem] at hnorm_le
    have hsq : ‖coordinateToEuclidean (logarithmicGraph u_norm ((Real.log s : ℂ) + (θ₀ : ℂ) * I))‖ ^ 2 ≤
        (2 * s) ^ 2 := sq_le_sq' (by linarith only [norm_nonneg (coordinateToEuclidean (logarithmicGraph u_norm ((Real.log s : ℂ) + (θ₀ : ℂ) * I))), hs_pos]) hnorm_le
    rw [← real_inner_self_eq_norm_sq, coordinateToEuclidean_apply, EuclideanSpace.inner_toLp_toLp,
      star_trivial] at hsq
    simp only [dotProduct, Fin.sum_univ_three, logarithmicGraph, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hsq
    have hexp_sq : (Complex.exp ((Real.log s : ℂ) + (θ₀ : ℂ) * I)).re ^ 2 +
        (Complex.exp ((Real.log s : ℂ) + (θ₀ : ℂ) * I)).im ^ 2 = s ^ 2 := by
      have h1 : (Complex.exp ((Real.log s : ℂ) + (θ₀ : ℂ) * I)).re ^ 2 +
          (Complex.exp ((Real.log s : ℂ) + (θ₀ : ℂ) * I)).im ^ 2 =
          ‖Complex.exp ((Real.log s : ℂ) + (θ₀ : ℂ) * I)‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [h1, Complex.norm_exp]; simp [Real.exp_log hs_pos]
    have hu_sq : u_norm ((Real.log s : ℂ) + (θ₀ : ℂ) * I) ^ 2 ≤ 3 * s ^ 2 := by
      nlinarith only [hsq, hexp_sq]
    apply abs_le_of_sq_le_sq _ (by positivity)
    nlinarith only [hu_sq, sq_nonneg s]
  have hheight_s : ∀ θ ∈ Ioo g.α (g.α + 2 * Real.pi * (N : ℝ)),
      |u_norm ((Real.log s : ℂ) + (θ : ℂ) * I)| ≤ (175 / 100 : ℝ) * s := by
    intro θ hθ
    have hdiff := hang_lip s hs_Ioo θ hθ θ₀ ⟨hθ₀_lo, hθ₀_hi⟩
    have hθ_dist : |θ - θ₀| ≤ 2 * Real.pi * (N : ℝ) :=
      abs_le.mpr ⟨by linarith only [hθ.1, hθ₀_hi], by linarith only [hθ.2, hθ₀_lo]⟩
    have hdiff_le : |u_norm ((Real.log s : ℂ) + (θ : ℂ) * I) -
        u_norm ((Real.log s : ℂ) + (θ₀ : ℂ) * I)| ≤ (1 / 100 : ℝ) * s := by
      calc _ ≤ ε * s * |θ - θ₀| := hdiff
        _ ≤ ε * s * (2 * Real.pi * (N : ℝ)) := mul_le_mul_of_nonneg_left hθ_dist (by positivity)
        _ = (2 * Real.pi * (N : ℝ) * ε) * s := by ring
        _ ≤ (1 / 100 : ℝ) * s := mul_le_mul_of_nonneg_right hNε hs_pos.le
    have htri := abs_add_le (u_norm ((Real.log s : ℂ) + (θ : ℂ) * I) -
      u_norm ((Real.log s : ℂ) + (θ₀ : ℂ) * I)) (u_norm ((Real.log s : ℂ) + (θ₀ : ℂ) * I))
    rw [sub_add_cancel] at htri
    linarith only [htri, hdiff_le, hbase_θ₀]
  have hheight_3s : ∀ ρ ∈ Icc (3 * s / 4) (3 * s), ∀ θ ∈ Ioo g.α (g.α + 2 * Real.pi * (N : ℝ)),
      |u_norm ((Real.log ρ : ℂ) + (θ : ℂ) * I)| ≤ (176 / 100 : ℝ) * s := by
    intro ρ hρ θ hθ
    have hρ_Ioo : ρ ∈ Ioo (s / 4) (R_loc / (2 * C₂)) :=
      ⟨by linarith only [hs_pos, hρ.1], by linarith only [hs_out, hs_pos, hρ.2]⟩
    have hdiff := hrad_lip θ hθ ρ hρ_Ioo s hs_Ioo
    have habs : |ρ - s| ≤ 2 * s := abs_le.mpr ⟨by linarith only [hρ.1, hs_pos], by linarith only [hρ.2]⟩
    have hprod : ε * |ρ - s| ≤ (1 / 1000 : ℝ) * (2 * s) :=
      mul_le_mul hε_milli habs (abs_nonneg _) (by norm_num)
    have htri := abs_add_le (u_norm ((Real.log ρ : ℂ) + (θ : ℂ) * I) -
      u_norm ((Real.log s : ℂ) + (θ : ℂ) * I)) (u_norm ((Real.log s : ℂ) + (θ : ℂ) * I))
    rw [sub_add_cancel] at htri
    have hs1 := hheight_s θ hθ
    linarith only [htri, hdiff, hprod, hs1, hs_pos]
  have hheight_3ρ : ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N,
      r_in_ext ≤ Real.exp w.re → |u_norm w| ≤ 3 * Real.exp w.re := by
    intro w hw hρ_ge
    set ρ : ℝ := Real.exp w.re
    have hρ_Ioo : ρ ∈ Ioo (s / 4) (R_loc / (2 * C₂)) :=
      ⟨by rw [← Real.exp_log (by positivity : (0 : ℝ) < s / 4)]; exact Real.exp_lt_exp.mpr hw.1,
       by rw [← Real.exp_log (by positivity : (0 : ℝ) < R_loc / (2 * C₂))]; exact Real.exp_lt_exp.mpr hw.2.1⟩
    have hw_eq : (Real.log ρ : ℂ) + (w.im : ℂ) * I = w := by
      rw [Real.log_exp]; exact Complex.re_add_im w
    have hdiff := hrad_lip w.im ⟨hw.2.2.1, hw.2.2.2⟩ ρ hρ_Ioo s hs_Ioo
    rw [hw_eq] at hdiff
    have hs1 := hheight_s w.im ⟨hw.2.2.1, hw.2.2.2⟩
    have htri := abs_add_le (u_norm w - u_norm ((Real.log s : ℂ) + (w.im : ℂ) * I))
      (u_norm ((Real.log s : ℂ) + (w.im : ℂ) * I))
    rw [sub_add_cancel] at htri
    have habs_le : |ρ - s| ≤ ρ + s := by
      have h1 := abs_sub_le ρ 0 s
      rw [sub_zero, zero_sub, abs_neg, abs_of_pos (Real.exp_pos w.re), abs_of_pos hs_pos] at h1
      exact h1
    have hprod : ε * |ρ - s| ≤ (1 / 1000 : ℝ) * (ρ + s) :=
      mul_le_mul hε_milli habs_le (abs_nonneg _) (by norm_num)
    dsimp [r_in_ext] at hρ_ge
    linarith only [htri, hdiff, hprod, hs1, hρ_ge, hs_pos, Real.exp_pos w.re]
  have hheight_cone : ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N,
      4 * s ≤ Real.exp w.re → |u_norm w| ≤ Real.exp w.re := by
    intro w hw hρ_ge
    set ρ : ℝ := Real.exp w.re
    have hρ_Ioo : ρ ∈ Ioo (s / 4) (R_loc / (2 * C₂)) :=
      ⟨by rw [← Real.exp_log (by positivity : (0 : ℝ) < s / 4)]; exact Real.exp_lt_exp.mpr hw.1,
       by rw [← Real.exp_log (by positivity : (0 : ℝ) < R_loc / (2 * C₂))]; exact Real.exp_lt_exp.mpr hw.2.1⟩
    have hw_eq : (Real.log ρ : ℂ) + (w.im : ℂ) * I = w := by
      rw [Real.log_exp]; exact Complex.re_add_im w
    have hdiff := hrad_lip w.im ⟨hw.2.2.1, hw.2.2.2⟩ ρ hρ_Ioo s hs_Ioo
    rw [hw_eq] at hdiff
    have hs1 := hheight_s w.im ⟨hw.2.2.1, hw.2.2.2⟩
    have htri := abs_add_le (u_norm w - u_norm ((Real.log s : ℂ) + (w.im : ℂ) * I))
      (u_norm ((Real.log s : ℂ) + (w.im : ℂ) * I))
    rw [sub_add_cancel] at htri
    have habs : |ρ - s| ≤ ρ := by
      rw [abs_of_nonneg (by linarith only [hρ_ge, hs_pos])]; linarith only [hs_pos]
    have hprod : ε * |ρ - s| ≤ (1 / 1000 : ℝ) * ρ :=
      mul_le_mul hε_milli habs (abs_nonneg _) (by norm_num)
    linarith only [htri, hdiff, hprod, hs1, hρ_ge, hs_pos]
  -- Step 4: `OtherHalfTwoValuedGraph (4 * s) ((φ_a + φ_b) / 2 - π) u_pol`.
  let u_pol : ℝ × ℝ → ℝ := fun x => u_norm ((Real.log x.1 : ℂ) + (x.2 : ℂ) * I)
  let θ_2v : ℝ := (φ_a + φ_b) / 2 - Real.pi
  have hθ_2v_sub : Icc θ_2v (θ_2v + 4 * Real.pi) ⊆ Ioo g.α (g.α + 2 * Real.pi * (N : ℝ)) := by
    intro θ hθ
    have hN1 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N)
    have hN24 : (24 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    dsimp [θ_2v, φ_a, φ_b] at hθ
    exact ⟨by nlinarith only [hθ.1, hN1, hN24, Real.pi_pos],
           by nlinarith only [hθ.2, hN1, hN24, Real.pi_pos]⟩
  have h2val : OtherHalfTwoValuedGraph (4 * s) θ_2v u_pol := by
    refine OtherHalfTwoValuedGraph.of_lipPolar (by positivity) ?_ ?_ ?_ ?_
    · intro x hx
      have hρ_pos : 0 < x.1 := by linarith only [hx.1.1, hs_pos]
      have hθ_in := hθ_2v_sub hx.2
      have hmem : (Real.log x.1 : ℂ) + (x.2 : ℂ) * I ∈
          almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N :=
        ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [hx.1.1, hs_pos]),
         by simp; exact Real.log_lt_log hρ_pos (by linarith only [hx.1.2, hs_out, hs_pos]),
         by simp; exact hθ_in.1, by simp; exact hθ_in.2⟩
      have hcont_re : ContinuousAt (fun p : ℝ × ℝ => (Real.log p.1 : ℂ)) x :=
        ContinuousAt.comp Complex.continuous_ofReal.continuousAt
          (ContinuousAt.comp (Real.continuousAt_log hρ_pos.ne') continuous_fst.continuousAt)
      have hcont_im : ContinuousAt (fun p : ℝ × ℝ => (p.2 : ℂ) * I) x :=
        (Complex.continuous_ofReal.comp continuous_snd).continuousAt.mul continuousAt_const
      have hcont_map : ContinuousAt (fun p : ℝ × ℝ => (Real.log p.1 : ℂ) + (p.2 : ℂ) * I) x :=
        hcont_re.add hcont_im
      have hu_at : ContinuousAt u_norm ((fun p : ℝ × ℝ => (Real.log p.1 : ℂ) + (p.2 : ℂ) * I) x) :=
        (hmg_norm.smooth _ hmem).continuousAt
      exact (ContinuousAt.comp (g := u_norm)
        (f := fun p : ℝ × ℝ => (Real.log p.1 : ℂ) + (p.2 : ℂ) * I) hu_at hcont_map).continuousWithinAt
    · intro ρ hρ φ hφ
      have hρ_pos : 0 < ρ := by linarith only [hρ.1, hs_pos]
      have hφ1 := hθ_2v_sub ⟨hφ.1, by linarith only [hφ.2, Real.pi_pos]⟩
      have hφ2 := hθ_2v_sub (show φ + 2 * Real.pi ∈ Icc θ_2v (θ_2v + 4 * Real.pi) from
        ⟨by linarith only [hφ.1, Real.pi_pos], by linarith only [hφ.2]⟩)
      have hm1 : (Real.log ρ : ℂ) + (φ : ℂ) * I ∈
          almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N :=
        ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [hρ.1, hs_pos]),
         by simp; exact Real.log_lt_log hρ_pos (by linarith only [hρ.2, hs_out, hs_pos]),
         by simp; exact hφ1.1, by simp; exact hφ1.2⟩
      have hm2 : (Real.log ρ : ℂ) + (φ : ℂ) * I + logarithmicGraphStep ∈
          almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N := by
        refine ⟨by rw [hstep_re]; exact hm1.1,
                by rw [hstep_re]; exact hm1.2.1,
                by rw [hstep_im]; simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im,
                     mul_zero, mul_one, zero_add, add_zero]; exact hφ2.1,
                by rw [hstep_im]; simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im,
                     mul_zero, mul_one, zero_add, add_zero]; exact hφ2.2⟩
      have hlt := hsep_norm _ hm1 hm2
      have heq : (Real.log ρ : ℂ) + (φ : ℂ) * I + logarithmicGraphStep =
          (Real.log ρ : ℂ) + ((φ + 2 * Real.pi : ℝ) : ℂ) * I := by
        simp [logarithmicGraphStep]; ring
      simpa [u_pol, heq] using hlt
    · intro ρ hρ φ hφ
      have hρ_pos : 0 < ρ := by linarith only [hρ.1, hs_pos]
      have hφ_in := hθ_2v_sub hφ
      have hm : (Real.log ρ : ℂ) + (φ : ℂ) * I ∈
          almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N :=
        ⟨by simp; exact Real.log_lt_log (by positivity) (by linarith only [hρ.1, hs_pos]),
         by simp; exact Real.log_lt_log hρ_pos (by linarith only [hρ.2, hs_out, hs_pos]),
         by simp; exact hφ_in.1, by simp; exact hφ_in.2⟩
      have hhc := hheight_cone _ hm (by simp [Real.exp_log hρ_pos]; exact hρ.1)
      simpa [u_pol, Real.exp_log hρ_pos] using hhc
    · intro ρ₁ hρ₁ φ₁ hφ₁ ρ₂ hρ₂ φ₂ hφ₂
      have hρ₁_Ioo : ρ₁ ∈ Ioo (s / 4) (R_loc / (2 * C₂)) :=
        ⟨by linarith only [hρ₁.1, hs_pos], by linarith only [hρ₁.2, hs_out, hs_pos]⟩
      have hρ₂_Ioo : ρ₂ ∈ Ioo (s / 4) (R_loc / (2 * C₂)) :=
        ⟨by linarith only [hρ₂.1, hs_pos], by linarith only [hρ₂.2, hs_out, hs_pos]⟩
      have h1 := hrad_lip φ₁ (hθ_2v_sub hφ₁) ρ₁ hρ₁_Ioo ρ₂ hρ₂_Ioo
      have h2 := hang_lip ρ₂ hρ₂_Ioo φ₁ (hθ_2v_sub hφ₁) φ₂ (hθ_2v_sub hφ₂)
      have htri := abs_sub_le (u_pol (ρ₁, φ₁)) (u_pol (ρ₂, φ₁)) (u_pol (ρ₂, φ₂))
      have hε_le : ε ≤ otherHalfEpsS := by
        have := otherHalfEpsS_pos; linarith only [hε_epsS, this]
      have h3 : ε * ρ₂ * |φ₁ - φ₂| ≤ otherHalfEpsS * (3 * (4 * s) * |φ₁ - φ₂|) := by
        have hρ₂_le : ρ₂ ≤ 3 * (4 * s) := hρ₂.2
        have hm1 : ε * ρ₂ ≤ otherHalfEpsS * (3 * (4 * s)) :=
          mul_le_mul hε_le hρ₂_le (by linarith only [hρ₂.1, hs_pos]) otherHalfEpsS_pos.le
        have hm2 := mul_le_mul_of_nonneg_right hm1 (abs_nonneg (φ₁ - φ₂))
        linarith only [hm2]
      have h4 : ε * |ρ₁ - ρ₂| ≤ otherHalfEpsS * |ρ₁ - ρ₂| :=
        mul_le_mul_of_nonneg_right hε_le (abs_nonneg _)
      dsimp [u_pol] at htri ⊢
      linarith only [htri, h1, h2, h3, h4]
  -- Step 5: Tilted slab `(V_s, c_s, H_slab := β₀ * r)` in the normalized frame `Y_norm`.
  let v_raw : Fin 3 → ℝ := L_norm ![0, 0, 1]
  let σ_s : ℝ := if 0 ≤ v_raw 2 then 1 else -1
  let V_s : 𝔼 := σ_s • coordinateToEuclidean v_raw
  let c_s : 𝔼 := coordinateToEuclidean (-L_norm (Y y))
  have hv_unit : v_raw 0 ^ 2 + v_raw 1 ^ 2 + v_raw 2 ^ 2 = 1 := by
    have h := hL_orth ![0, 0, 1] ![0, 0, 1]
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h
    dsimp [v_raw]; nlinarith only [h]
  have hVs_unit : ‖V_s‖ = 1 := by
    have hσ_abs : |σ_s| = 1 := by dsimp [σ_s]; split_ifs <;> norm_num
    have hnorm_v : ‖coordinateToEuclidean v_raw‖ = 1 := by
      apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      rw [one_pow, ← real_inner_self_eq_norm_sq, coordinateToEuclidean_apply,
        EuclideanSpace.inner_toLp_toLp, star_trivial]
      simp only [dotProduct, Fin.sum_univ_three]
      nlinarith only [hv_unit]
    simp only [V_s, norm_smul, Real.norm_eq_abs, hσ_abs, one_mul, hnorm_v]
  have hVs2_nn : 0 ≤ V_s 2 := by
    dsimp [V_s, σ_s]
    split_ifs with hnn
    · simpa using hnn
    · push Not at hnn
      change 0 ≤ (-1 : ℝ) * v_raw 2
      linarith only [hnn]
  have hVs_slab : ∀ q ∈ V, |⟪V_s, coordinateToEuclidean (L_norm (Y q - Y y)) - c_s⟫| ≤ β₀ * r := by
    intro q hq
    have hsub : coordinateToEuclidean (L_norm (Y q - Y y)) - c_s =
        coordinateToEuclidean (L_norm (Y q)) := by
      ext j
      change L_norm (Y q - Y y) j - (-L_norm (Y y)) j = L_norm (Y q) j
      rw [map_sub]; simp
    rw [hsub]
    have hinner : ⟪V_s, coordinateToEuclidean (L_norm (Y q))⟫ = σ_s * Y q 2 := by
      dsimp [V_s]
      rw [inner_smul_left, RCLike.conj_to_real, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial]
      change σ_s * (L_norm (Y q) ⬝ᵥ v_raw) = σ_s * Y q 2
      rw [dotProduct_comm]
      dsimp [v_raw]
      rw [hL_orth]
      simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul, one_mul, zero_add]
    rw [hinner, abs_mul]
    have hσ_abs : |σ_s| = 1 := by dsimp [σ_s]; split_ifs <;> norm_num
    rw [hσ_abs, one_mul]
    exact d.slab q (subset_closure hq)
  have hβr_pos : 0 < β₀ * r := mul_pos d.β₀_pos d.r_pos
  have hsin_bound : Real.sqrt (v_raw 0 ^ 2 + v_raw 1 ^ 2) ≤ otherHalfLemmaBTiltMax / 4 := by
    set ρ' : ℝ := R_loc / (4 * C₂)
    have hρ'_lo : s / 4 < ρ' := by
      have h2 : R_loc / (2 * C₂) = 2 * ρ' := by dsimp [ρ']; ring
      linarith only [hs_out, hs_pos, h2]
    have hρ'_hi : ρ' < R_loc / (2 * C₂) := by
      have hpos : 0 < ρ' := by dsimp [ρ']; positivity
      have h2 : R_loc / (2 * C₂) = 2 * ρ' := by dsimp [ρ']; ring
      linarith only [hpos, h2]
    have hslab_g : ∀ w ∈ almostFlatLogRegion (s / 4) (R_loc / (2 * C₂)) g.α N,
        |(fun q => Y q - Y y) (g.Ψ w) 2| ≤ 2 * (β₀ * r) := by
      intro w hw
      have hmemV : g.Ψ w ∈ V :=
        (connectedComponentIn_subset _ _ (g.mapsTo_comp w hw)).1
      have h1 := d.slab (g.Ψ w) (subset_closure hmemV)
      have h2 := d.slab y (subset_closure hp.memV)
      have htri := abs_sub_le (Y (g.Ψ w) 2) 0 (Y y 2)
      simp only [sub_zero, zero_sub, abs_neg] at htri
      change |Y (g.Ψ w) 2 - Y y 2| ≤ 2 * (β₀ * r)
      linarith only [htri, h1, h2]
    have htilt := thin_slab_multigraph_plane_tilt hmg_norm (by omega : 3 ≤ N) (by positivity)
      hε_pos.le (by linarith only [hβr_pos]) hρ'_lo hρ'_hi hslab_g
    have hterm1 : 2 * (β₀ * r) / ρ' ≤ otherHalfLemmaBTiltMax / 5 := by
      have h1 : 2 * (β₀ * r) / ρ' = 8 * C₂ * (β₀ * r) / R_loc := by
        dsimp [ρ']; field_simp [hC₂_pos.ne', hR_pos.ne']; ring
      rw [h1, div_le_iff₀ hR_pos]
      have h2 : 8 * C₂ * (β₀ * r) ≤ 8 * C₂ * (β_II13 * R_loc) :=
        mul_le_mul_of_nonneg_left hβ (by positivity)
      have h3 : 8 * C₂ * β_II13 ≤ otherHalfLemmaBTiltMax / 5 := by
        have hmul := mul_le_mul_of_nonneg_left hβ_tilt (by positivity : (0 : ℝ) ≤ 8 * C₂)
        have hsimp : 8 * C₂ * (otherHalfLemmaBTiltMax / (40 * C₂)) = otherHalfLemmaBTiltMax / 5 := by
          field_simp [hC₂_pos.ne']; ring
        linarith only [hmul, hsimp]
      nlinarith only [h2, h3, hR_pos]
    have hterm2 : Real.pi * ε / 2 ≤ otherHalfLemmaBTiltMax / 20 := by
      have hmul := mul_le_mul_of_nonneg_left hε_tilt (by positivity : (0 : ℝ) ≤ Real.pi / 2)
      have hsimp : Real.pi / 2 * (otherHalfLemmaBTiltMax / (10 * Real.pi)) =
          otherHalfLemmaBTiltMax / 20 := by
        field_simp [Real.pi_pos.ne']; ring
      linarith only [hmul, hsimp]
    dsimp [v_raw] at htilt ⊢
    linarith only [htilt, hterm1, hterm2]
  have hVs_tilt : ‖verticalUnit - V_s‖ ≤ otherHalfLemmaBTiltMax := by
    have hsq_eq : ‖verticalUnit - V_s‖ ^ 2 = 2 * (1 - V_s 2) := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hVs_unit]
      have hvu : ‖verticalUnit‖ = 1 := by
        apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
        rw [one_pow, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
        simp [verticalUnit, dotProduct, Fin.sum_univ_three]
      have hdot : ⟪verticalUnit, V_s⟫ = V_s 2 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [verticalUnit, dotProduct, Fin.sum_univ_three]
      have hdot2 : ⟪V_s, verticalUnit⟫ = V_s 2 := by rw [real_inner_comm]; exact hdot
      rw [hvu, hdot, hdot2]; ring
    have hV2_sq : V_s 2 ^ 2 = v_raw 2 ^ 2 := by
      have hσ_sq : σ_s ^ 2 = 1 := by dsimp [σ_s]; split_ifs <;> norm_num
      change (σ_s * v_raw 2) ^ 2 = v_raw 2 ^ 2
      rw [mul_pow, hσ_sq, one_mul]
    have h2_le : 2 * (1 - V_s 2) ≤ 2 * (v_raw 0 ^ 2 + v_raw 1 ^ 2) := by
      have h1 : 1 - V_s 2 ^ 2 = v_raw 0 ^ 2 + v_raw 1 ^ 2 := by rw [hV2_sq]; linarith only [hv_unit]
      have h2 : (1 - V_s 2) * (1 + V_s 2) = v_raw 0 ^ 2 + v_raw 1 ^ 2 := by linarith only [h1]
      have h3 : 1 - V_s 2 ≤ (1 - V_s 2) * (1 + V_s 2) := by
        have hV2_le : V_s 2 ≤ 1 := by nlinarith only [hv_unit, hV2_sq, sq_nonneg (v_raw 0), sq_nonneg (v_raw 1)]
        nlinarith only [hVs2_nn, hV2_le]
      linarith only [h2, h3]
    have hsq_sin : v_raw 0 ^ 2 + v_raw 1 ^ 2 ≤ (otherHalfLemmaBTiltMax / 4) ^ 2 := by
      rw [← Real.sq_sqrt (by positivity : (0 : ℝ) ≤ v_raw 0 ^ 2 + v_raw 1 ^ 2)]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hsin_bound 2
    apply le_of_sq_le_sq _ (by unfold otherHalfLemmaBTiltMax; norm_num)
    rw [hsq_eq]
    nlinarith only [h2_le, hsq_sin]
  have hH_le : β₀ * r ≤ otherHalfLemmaBHMax ρstar / 2 := by
    have hscale_H : otherHalfLemmaBHMax ρstar / 2 = otherHalfLemmaBHMax 1 * (7 / (96 * C₂)) * R_loc := by
      unfold otherHalfLemmaBHMax otherHalfLemmaBRg otherHalfLemmaBRs
      dsimp [ρstar]
      ring
    rw [hscale_H]
    exact hβ.trans (mul_le_mul_of_nonneg_right hβ_H hR_pos.le)
  exact ⟨L_norm, u_norm, flipped, hL_orth, hchoice, hmg_norm, hsep_norm, hheight_s, hheight_3s,
    hheight_3ρ, hheight_cone, h2val,
    ⟨V_s, c_s, hVs_unit, hVs_tilt, hβr_pos, hH_le, hVs_slab⟩⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.thinSlab_connectedComponent_submanifold
#print axioms TwoAxisHelicoid.tubeUnitNormalAt_orthogonal_logarithmicGraph
#print axioms TwoAxisHelicoid.thinSlab_disk_global_unit_normal
#print axioms TwoAxisHelicoid.thinSlab_pairGraph_sign_norm_and_bounds
