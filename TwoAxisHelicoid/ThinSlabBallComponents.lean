import TwoAxisHelicoid.ThinSlabStartPair
import TwoAxisHelicoid.RegularMinimalDistanceMaximum
import TwoAxisHelicoid.BallComponentComplement
import TwoAxisHelicoid.ConnectedPlanarFrontier
import TwoAxisHelicoid.RegularBallComponentBoundary
import TwoAxisHelicoid.RegularBoundaryManifold
import TwoAxisHelicoid.CompactRealCurveCircle
import TwoAxisHelicoid.ProvedPlanarSchoenflies
import TwoAxisHelicoid.CompactChartPatchBoundary

/-!
# Node B8: Ball components of an embedded minimal disk are closed disks

Generalizes `distant_transverse_ball_components_are_disks` from the helicoid end to *any*
embedded regular minimal disk `V` (`H : closedBall (0:ℂ) 1 ≃ₜ closure V` with
`z.1 ∈ ball 0 1 ↔ (H z).1 ∈ V`):

* `minimal_disk_ball_component_plane_model`: for any center `c` and radius `ρ` such that
  `∀ q ∈ frontier V, ρ < dist (X q) c` (no transversality required), every component
  `U = connectedComponentIn (V ∩ X⁻¹(ball c ρ)) p` has `closure U ⊆ V`, `IsCompact (closure U)`,
  `frontier U ⊆ X⁻¹(sphere c ρ)`, and its pullback `W ⊂ ball (0:ℂ) 1` is relatively compact
  in `ball (0:ℂ) 1` with preconnected complement `Wᶜ` and connected `frontier W`.
* `minimal_disk_transverse_ball_component_closed_disk`: when `sphere c ρ` is transverse to `Y`
  on `V`, `U` has a closed-disk homeomorphism `D : closedBall (0:ℂ) 1 ≃ₜ closure U` with
  `z.1 ∈ ball 0 1 ↔ (D z).1 ∈ U`.
* `thin_slab_transverse_subball_closed_disk`: direct specialization to `ThinSlabVerticalDisk`
  for any `c` and `ρ > 0` with `dist c 0 + ρ < 2 * r`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Metric Matrix Topology Filter
open scoped Matrix RealInnerProductSpace ContDiff Manifold

/-- Radial retraction of `ℂ` onto `closedBall (0:ℂ) 1`. -/
private def complexUnitBallRetract (z : ℂ) : closedBall (0:ℂ) 1 :=
  ⟨((max 1 ‖z‖)⁻¹ : ℝ) • z, by
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
    have hpos : 0 < max 1 ‖z‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    rw [inv_mul_le_iff₀ hpos, mul_one]
    exact le_max_right _ _⟩

private theorem complexUnitBallRetract_continuous : Continuous complexUnitBallRetract := by
  refine Continuous.subtype_mk ?_ _
  have hne : ∀ z : ℂ, max (1 : ℝ) ‖z‖ ≠ 0 := fun z =>
    (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'
  exact ((continuous_const.max continuous_norm).inv₀ hne).smul continuous_id

private theorem complexUnitBallRetract_of_mem {z : ℂ} (hz : z ∈ closedBall (0:ℂ) 1) :
    complexUnitBallRetract z = ⟨z, hz⟩ := by
  apply Subtype.ext
  have hle : ‖z‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hz
  change ((max 1 ‖z‖)⁻¹ : ℝ) • z = z
  rw [max_eq_left hle, inv_one, one_smul]

/-- Connectedness of a set whose components all intersect one preconnected core. -/
private theorem isPreconnected_of_components_meet_core {α : Type*} [TopologicalSpace α]
    {U A : Set α} (hA : IsPreconnected A) (hAU : A ⊆ U)
    (hmeet : ∀ z ∈ U, (connectedComponentIn U z ∩ A).Nonempty) : IsPreconnected U := by
  by_cases hU : U.Nonempty
  · obtain ⟨z₀, hz₀⟩ := hU
    obtain ⟨a₀, -, ha₀⟩ := hmeet z₀ hz₀
    have hcore : A ⊆ connectedComponentIn U a₀ :=
      hA.subset_connectedComponentIn ha₀ hAU
    have hsub : U ⊆ connectedComponentIn U a₀ := by
      intro z hz
      obtain ⟨a, haC, haA⟩ := hmeet z hz
      have h1 : connectedComponentIn U z = connectedComponentIn U a := connectedComponentIn_eq haC
      have h2 : connectedComponentIn U a₀ = connectedComponentIn U a :=
        connectedComponentIn_eq (hcore haA)
      rw [h2, ← h1]
      exact mem_connectedComponentIn hz
    have heq : U = connectedComponentIn U a₀ :=
      Subset.antisymm hsub (connectedComponentIn_subset U a₀)
    rw [heq]
    exact isPreconnected_connectedComponentIn
  · rw [not_nonempty_iff_eq_empty.mp hU]
    exact isPreconnected_empty

/-- **Node B8 (topological plane model, no transversality needed).**
Inside any regular minimal open disk `V` (`closedBall 0 1 ≃ₜ closure V`), any extrinsic open ball
`ball c ρ` separated from `frontier V` cuts out components `U` whose pullback `W ⊂ ball 0 1`
is relatively compact in `ball 0 1` with preconnected complement `Wᶜ` and connected `frontier W`. -/
theorem minimal_disk_ball_component_plane_model
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (contY : Continuous Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {V : Set M} (openV : IsOpen V)
    (H : closedBall (0:ℂ) 1 ≃ₜ closure V)
    (hH : ∀ z : closedBall (0:ℂ) 1, z.1 ∈ ball (0:ℂ) 1 ↔ (H z).1 ∈ V)
    {c : SurfaceEuclideanSpace} {ρ : ℝ}
    (away : ∀ q ∈ frontier V, ρ < dist (coordinateToEuclidean (Y q)) c)
    {p : M} (hpV : p ∈ V) (hpBall : coordinateToEuclidean (Y p) ∈ ball c ρ) :
    let X : M → SurfaceEuclideanSpace := coordinateToEuclidean ∘ Y
    let U : Set M := connectedComponentIn (V ∩ X ⁻¹' ball c ρ) p
    ∃ W : Set ℂ,
      IsOpen W ∧ IsConnected W ∧ closure W ⊆ ball (0:ℂ) 1 ∧ IsCompact (closure W) ∧
      IsPreconnected Wᶜ ∧ IsConnected (frontier W) ∧
      IsOpen U ∧ p ∈ U ∧ closure U ⊆ V ∧ IsCompact (closure U) ∧
      (∀ q ∈ frontier U, X q ∈ sphere c ρ) ∧
      (∃ Φ : closure W ≃ₜ closure U, ∀ z : closure W, z.1 ∈ W ↔ (Φ z).1 ∈ U) ∧
      Nonempty (frontier W ≃ₜ frontier U) := by
  intro X U
  have hXcont : Continuous X := coordinateToEuclidean.continuous.comp contY
  let _ : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace ℂ M
  -- Build the interior homeomorphism `H₀ : ball (0:ℂ) 1 ≃ₜ V`.
  let H₀ : ball (0:ℂ) 1 ≃ₜ V :=
    { toFun := fun z => ⟨(H ⟨z.1, ball_subset_closedBall z.2⟩).1, (hH _).mp z.2⟩
      invFun := fun q =>
        ⟨(H.symm ⟨q.1, subset_closure q.2⟩).1,
          (hH _).mpr (by simpa only [Homeomorph.apply_symm_apply] using q.2)⟩
      left_inv := fun z => by
        apply Subtype.ext
        dsimp only
        have h1 : (⟨(H ⟨z.1, ball_subset_closedBall z.2⟩).1,
            subset_closure ((hH _).mp z.2)⟩ : closure V) =
            H ⟨z.1, ball_subset_closedBall z.2⟩ := rfl
        rw [h1, Homeomorph.symm_apply_apply]
      right_inv := fun q => by
        apply Subtype.ext
        dsimp only
        have h1 : (⟨(H.symm ⟨q.1, subset_closure q.2⟩).1,
            ball_subset_closedBall ((hH _).mpr (by simpa only [Homeomorph.apply_symm_apply] using q.2))⟩ :
              closedBall (0:ℂ) 1) = H.symm ⟨q.1, subset_closure q.2⟩ := rfl
        rw [h1, Homeomorph.apply_symm_apply]
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact continuous_subtype_val.comp (H.continuous.comp
          (Continuous.subtype_mk continuous_subtype_val _))
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        exact continuous_subtype_val.comp (H.symm.continuous.comp
          (Continuous.subtype_mk continuous_subtype_val _)) }
  -- Continuous extension of the distance function to all of `ℂ` via `complexUnitBallRetract`.
  let f_cl : closedBall (0:ℂ) 1 → ℝ := fun z => dist (X (H z).1) c
  have hf_cl_cont : Continuous f_cl :=
    (hXcont.comp (continuous_subtype_val.comp H.continuous)).dist continuous_const
  let f : ℂ → ℝ := f_cl ∘ complexUnitBallRetract
  have hf_cont : Continuous f := hf_cl_cont.comp complexUnitBallRetract_continuous
  have hf_ball (z : ℂ) (hz : z ∈ ball (0:ℂ) 1) : f z = dist (X (H₀ ⟨z, hz⟩).1) c := by
    simp only [f, Function.comp_apply, complexUnitBallRetract_of_mem (ball_subset_closedBall hz)]
    rfl
  -- `f_cl > ρ` on the boundary `sphere (0:ℂ) 1`.
  have hboundary : ∀ z : closedBall (0:ℂ) 1, ‖z.1‖ = 1 → ρ < f_cl z := by
    intro z hz
    have hnotball : z.1 ∉ ball (0:ℂ) 1 := by
      simp [mem_ball, dist_zero_right, hz]
    have hnotV : (H z).1 ∉ V := fun h => hnotball ((hH z).mpr h)
    have hfr : (H z).1 ∈ frontier V := ⟨(H z).2, by rw [openV.interior_eq]; exact hnotV⟩
    exact away _ hfr
  -- Find `r₁ ∈ (0, 1)` such that `f_cl > ρ` whenever `r₁ < ‖z‖ ≤ 1`.
  have hr₁_exists : ∃ r₁ : ℝ, 0 < r₁ ∧ r₁ < 1 ∧
      ∀ z : closedBall (0:ℂ) 1, r₁ < ‖z.1‖ → ρ < f_cl z := by
    let S : Set (closedBall (0:ℂ) 1) := {z | f_cl z ≤ ρ}
    have hSclosed : IsClosed S := isClosed_le hf_cl_cont continuous_const
    have : CompactSpace (closedBall (0:ℂ) 1) :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
    have hScomp : IsCompact S := hSclosed.isCompact
    by_cases hSne : S.Nonempty
    · obtain ⟨z₀, hz₀S, hmax⟩ := hScomp.exists_isMaxOn hSne
        (continuous_norm.comp continuous_subtype_val).continuousOn
      have hz₀_lt : ‖z₀.1‖ < 1 := by
        have hle : ‖z₀.1‖ ≤ 1 := mem_closedBall_zero_iff.mp z₀.2
        refine lt_of_le_of_ne hle ?_
        intro heq
        have hgt := hboundary z₀ heq
        have hle' : f_cl z₀ ≤ ρ := hz₀S
        linarith
      refine ⟨max (1 / 2) ((‖z₀.1‖ + 1) / 2), by positivity, max_lt (by norm_num) (by linarith), ?_⟩
      intro z hz
      by_contra hnot
      push Not at hnot
      have hle : ‖z.1‖ ≤ ‖z₀.1‖ := isMaxOn_iff.mp hmax z hnot
      have : (‖z₀.1‖ + 1) / 2 < ‖z.1‖ := lt_of_le_of_lt (le_max_right _ _) hz
      linarith
    · refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
      intro z _
      by_contra hnot
      push Not at hnot
      exact hSne ⟨z, hnot⟩
  obtain ⟨r₁, hr₁pos, hr₁lt, hr₁far⟩ := hr₁_exists
  -- `f > ρ` on all of `{z : ℂ | r₁ < ‖z‖}`.
  have hf_far : ∀ z : ℂ, r₁ < ‖z‖ → ρ < f z := by
    intro z hz
    by_cases h1 : ‖z‖ ≤ 1
    · have hzcl : z ∈ closedBall (0:ℂ) 1 := by simpa [mem_closedBall, dist_zero_right] using h1
      simp only [f, Function.comp_apply, complexUnitBallRetract_of_mem hzcl]
      exact hr₁far ⟨z, hzcl⟩ hz
    · push Not at h1
      have hnorm : ‖(complexUnitBallRetract z).1‖ = 1 := by
        change ‖((max 1 ‖z‖)⁻¹ : ℝ) • z‖ = 1
        rw [max_eq_right h1.le, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z)),
          inv_mul_cancel₀ (by linarith)]
      exact hboundary (complexUnitBallRetract z) hnorm
  -- Transport `minimal_manifold_no_local_distance_max` to `f` on `ball (0:ℂ) 1`.
  have hno_local_max : ∀ z ∈ ball (0:ℂ) 1, ¬ IsLocalMax f z := by
    intro z hz hmax
    let q₀ : M := (H₀ ⟨z, hz⟩).1
    apply minimal_manifold_no_local_distance_max regular minimal q₀ c
    have hopen : V ∈ 𝓝 q₀ := openV.mem_nhds (H₀ ⟨z, hz⟩).2
    have hmap : ContinuousAt (fun q : V => (H₀.symm q).1) ⟨q₀, (H₀ ⟨z, hz⟩).2⟩ :=
      continuous_subtype_val.continuousAt.comp H₀.symm.continuous.continuousAt
    have htend : Tendsto (fun q : V => (H₀.symm q).1) (𝓝 ⟨q₀, (H₀ ⟨z, hz⟩).2⟩) (𝓝 z) := by
      have h0 : (H₀.symm ⟨q₀, (H₀ ⟨z, hz⟩).2⟩).1 = z := by
        have : (⟨q₀, (H₀ ⟨z, hz⟩).2⟩ : V) = H₀ ⟨z, hz⟩ := rfl
        rw [this, Homeomorph.symm_apply_apply]
      simpa only [h0] using hmap.tendsto
    have hsub_nhds := htend.eventually (hmax.and (isOpen_ball.mem_nhds hz))
    rw [openV.isOpenEmbedding_subtypeVal.isInducing.nhds_eq_comap] at hsub_nhds
    obtain ⟨T, hT, hTsub⟩ := Filter.mem_comap.mp hsub_nhds
    filter_upwards [hT, hopen] with q hqT hqV
    have hpair := hTsub (a := ⟨q, hqV⟩) hqT
    have hfq := hf_ball (H₀.symm ⟨q, hqV⟩).1 hpair.2
    have hfz := hf_ball z hz
    have hqeq : (H₀ ⟨(H₀.symm ⟨q, hqV⟩).1, hpair.2⟩).1 = q := by
      have : (⟨(H₀.symm ⟨q, hqV⟩).1, hpair.2⟩ : ball (0:ℂ) 1) = H₀.symm ⟨q, hqV⟩ := rfl
      rw [this, Homeomorph.apply_symm_apply]
    rw [hqeq] at hfq
    have hle : f (H₀.symm ⟨q, hqV⟩).1 ≤ f z := hpair.1
    rw [hfq, hfz] at hle
    exact hle
  -- Define `B_V = {z : ℂ | f z < ρ}` and `U_ext = {z : ℂ | ρ < f z}`.
  let B_V : Set ℂ := {z : ℂ | f z < ρ}
  let U_ext : Set ℂ := {z : ℂ | ρ < f z}
  have hBV_open : IsOpen B_V := isOpen_lt hf_cont continuous_const
  have hUext_open : IsOpen U_ext := isOpen_lt continuous_const hf_cont
  have hBV_sub : B_V ⊆ closedBall (0:ℂ) r₁ := by
    intro z hz
    rw [mem_closedBall, dist_zero_right]
    by_contra hgt
    push Not at hgt
    have := hf_far z hgt
    have : f z < ρ := hz
    linarith
  have hA_sub : {z : ℂ | r₁ < ‖z‖} ⊆ U_ext := fun z hz => hf_far z hz
  -- Every component of `U_ext` meets `{z | r₁ < ‖z‖}`, so `U_ext` is preconnected.
  have hUext_preconn : IsPreconnected U_ext := by
    refine isPreconnected_of_components_meet_core
      (complex_norm_exterior_isPreconnected hr₁pos.le) hA_sub ?_
    intro z hz
    by_contra hdisj
    have hsub_ball : connectedComponentIn U_ext z ⊆ closedBall (0:ℂ) r₁ := by
      intro w hw
      rw [mem_closedBall, dist_zero_right]
      by_contra hgt
      push Not at hgt
      exact hdisj ⟨w, hw, hgt⟩
    have hK_sub : closure (connectedComponentIn U_ext z) ⊆ closedBall (0:ℂ) r₁ :=
      closure_minimal hsub_ball isClosed_closedBall
    have hK_comp : IsCompact (closure (connectedComponentIn U_ext z)) :=
      (isCompact_closedBall (0:ℂ) r₁).of_isClosed_subset isClosed_closure hK_sub
    have hKne : (closure (connectedComponentIn U_ext z)).Nonempty :=
      ⟨z, subset_closure (mem_connectedComponentIn hz)⟩
    obtain ⟨w₀, hw₀K, hw₀max⟩ := hK_comp.exists_isMaxOn hKne hf_cont.continuousOn
    have hw₀_gt : ρ < f w₀ :=
      lt_of_lt_of_le hz (isMaxOn_iff.mp hw₀max z (subset_closure (mem_connectedComponentIn hz)))
    have hw₀_inC : w₀ ∈ connectedComponentIn U_ext z := by
      have hopenC : IsOpen (connectedComponentIn U_ext w₀) := hUext_open.connectedComponentIn
      obtain ⟨w₁, hw₁C, hw₁z⟩ := mem_closure_iff.mp hw₀K _ hopenC (mem_connectedComponentIn hw₀_gt)
      have heq : connectedComponentIn U_ext z = connectedComponentIn U_ext w₀ :=
        (connectedComponentIn_eq hw₁z).trans (connectedComponentIn_eq hw₁C).symm
      rw [heq]
      exact mem_connectedComponentIn hw₀_gt
    have hw₀_ball : w₀ ∈ ball (0:ℂ) 1 := by
      have hle : ‖w₀‖ ≤ r₁ := by simpa [mem_closedBall, dist_zero_right] using hK_sub hw₀K
      rw [mem_ball, dist_zero_right]
      linarith
    apply hno_local_max w₀ hw₀_ball
    filter_upwards [hUext_open.connectedComponentIn.mem_nhds hw₀_inC] with w hw
    exact isMaxOn_iff.mp hw₀max w (subset_closure hw)
  -- `B_Vᶜ = closure U_ext`, hence `B_Vᶜ` is preconnected.
  have hBVc_eq : B_Vᶜ = closure U_ext := by
    have h1 : B_Vᶜ = {z : ℂ | ρ ≤ f z} := by
      ext z
      change ¬ f z < ρ ↔ ρ ≤ f z
      exact not_lt
    rw [h1]
    symm
    refine weak_superlevel_closure_of_no_local_max hf_cont ρ ?_
    intro z hfz
    have hzball : z ∈ ball (0:ℂ) 1 := by
      rw [mem_ball, dist_zero_right]
      by_contra hge
      push Not at hge
      have := hf_far z (lt_of_lt_of_le hr₁lt hge)
      linarith
    exact hno_local_max z hzball
  have hBVc_preconn : IsPreconnected B_Vᶜ := hBVc_eq ▸ hUext_preconn.closure
  -- Pull back `U` via `H₀` to `W = connectedComponentIn B_V z_p`.
  let z_p : ℂ := (H₀.symm ⟨p, hpV⟩).1
  have hzp_ball : z_p ∈ ball (0:ℂ) 1 := (H₀.symm ⟨p, hpV⟩).2
  have hzp_BV : z_p ∈ B_V := by
    change f z_p < ρ
    rw [hf_ball z_p hzp_ball]
    have hpeq : (H₀ ⟨z_p, hzp_ball⟩).1 = p := by
      have : (⟨z_p, hzp_ball⟩ : ball (0:ℂ) 1) = H₀.symm ⟨p, hpV⟩ := rfl
      rw [this, Homeomorph.apply_symm_apply]
    rw [hpeq]
    exact hpBall
  let W : Set ℂ := connectedComponentIn B_V z_p
  have hW_open : IsOpen W := hBV_open.connectedComponentIn
  have hW_conn : IsConnected W := ⟨⟨z_p, mem_connectedComponentIn hzp_BV⟩, isPreconnected_connectedComponentIn⟩
  have hW_cl_sub_r₁ : closure W ⊆ closedBall (0:ℂ) r₁ :=
    closure_minimal ((connectedComponentIn_subset B_V z_p).trans hBV_sub) isClosed_closedBall
  have hW_cl_ball : closure W ⊆ ball (0:ℂ) 1 :=
    hW_cl_sub_r₁.trans (closedBall_subset_ball hr₁lt)
  have hW_comp : IsCompact (closure W) :=
    (isCompact_closedBall (0:ℂ) r₁).of_isClosed_subset isClosed_closure hW_cl_sub_r₁
  have hWc_preconn : IsPreconnected Wᶜ :=
    complement_open_component_preconnected hBV_open hBVc_preconn z_p
  have hW_ne_univ : W ≠ univ := fun h =>
    noncompact_univ ℂ (by simpa only [h, closure_univ] using hW_comp)
  have hfrW_conn : IsConnected (frontier W) :=
    ⟨nonempty_frontier_iff.mpr ⟨hW_conn.nonempty, hW_ne_univ⟩,
      connected_open_plane_frontier hW_open hW_conn.isPreconnected hWc_preconn⟩
  -- Identify `U` as the image of `W` under `j := Subtype.val ∘ H ∘ complexUnitBallRetract`.
  let j_cl : closedBall (0:ℂ) 1 → M := fun z => (H z).1
  have hj_cl_emb : IsEmbedding j_cl := Topology.IsEmbedding.subtypeVal.comp H.isEmbedding
  have hU_open : IsOpen U := (openV.inter (isOpen_ball.preimage hXcont)).connectedComponentIn
  have hpU : p ∈ U := mem_connectedComponentIn ⟨hpV, hpBall⟩
  -- Compare `W` and `U` via the open embedding `e_emb : ball 0 1 → M`.
  let e_emb : ball (0:ℂ) 1 → M := fun z => (H₀ z).1
  have he_openEmb : IsOpenEmbedding e_emb := openV.isOpenEmbedding_subtypeVal.comp H₀.isOpenEmbedding
  have hW_sub_ball : W ⊆ ball (0:ℂ) 1 := subset_closure.trans hW_cl_ball
  have himage_eq : j_cl '' (Subtype.val ⁻¹' W) = U := by
    have h1 : ∀ z : closedBall (0:ℂ) 1, z.1 ∈ B_V ↔ j_cl z ∈ V ∩ X ⁻¹' ball c ρ := by
      intro z
      constructor
      · intro hz
        have hzb : z.1 ∈ ball (0:ℂ) 1 := closedBall_subset_ball hr₁lt (hBV_sub hz)
        have hV : j_cl z ∈ V := (hH z).mp hzb
        have hB : dist (X (j_cl z)) c < ρ := by
          have := hz
          change f z.1 < ρ at this
          rwa [hf_ball z.1 hzb] at this
        exact ⟨hV, hB⟩
      · rintro ⟨hV, hB⟩
        have hzb : z.1 ∈ ball (0:ℂ) 1 := (hH z).mpr hV
        change f z.1 < ρ
        rw [hf_ball z.1 hzb]
        exact hB
    -- `W_sub := Subtype.val ⁻¹' W` is the connected component of `⟨z_p, _⟩` in `Subtype.val ⁻¹' B_V`.
    have hsub : j_cl '' (Subtype.val ⁻¹' W) ⊆ U := by
      have hconn_im : IsPreconnected (j_cl '' (Subtype.val ⁻¹' W)) := by
        have hpre : IsPreconnected (Subtype.val ⁻¹' W : Set (closedBall (0:ℂ) 1)) := by
          have him : complexUnitBallRetract '' W = Subtype.val ⁻¹' W := by
            ext z
            constructor
            · rintro ⟨w, hwW, rfl⟩
              have hcl : w ∈ closedBall (0:ℂ) 1 := ball_subset_closedBall (hW_sub_ball hwW)
              simpa only [mem_preimage, complexUnitBallRetract_of_mem hcl] using hwW
            · intro hz
              exact ⟨z.1, hz, complexUnitBallRetract_of_mem z.2⟩
          rw [← him]
          exact hW_conn.isPreconnected.image complexUnitBallRetract
            complexUnitBallRetract_continuous.continuousOn
        exact hpre.image j_cl hj_cl_emb.continuous.continuousOn
      have hmemp : p ∈ j_cl '' (Subtype.val ⁻¹' W) := by
        refine ⟨⟨z_p, ball_subset_closedBall hzp_ball⟩, mem_connectedComponentIn hzp_BV, ?_⟩
        have : (⟨z_p, ball_subset_closedBall hzp_ball⟩ : closedBall (0:ℂ) 1) =
            H.symm ⟨p, subset_closure hpV⟩ := rfl
        change (H ⟨z_p, ball_subset_closedBall hzp_ball⟩).1 = p
        rw [this, Homeomorph.apply_symm_apply]
      have hsubB : j_cl '' (Subtype.val ⁻¹' W) ⊆ V ∩ X ⁻¹' ball c ρ := by
        rintro _ ⟨z, hzW, rfl⟩
        exact (h1 z).mp (connectedComponentIn_subset B_V z_p hzW)
      exact hconn_im.subset_connectedComponentIn hmemp hsubB
    refine Subset.antisymm hsub ?_
    -- Conversely, pull `U` back to `ℂ` via `H.symm`.
    let U_pre : Set ℂ := Subtype.val '' (H.symm '' (Subtype.val ⁻¹' U))
    have hU_subV : U ⊆ V := (connectedComponentIn_subset _ _).trans inter_subset_left
    have hU_pre_sub_BV : U_pre ⊆ B_V := by
      rintro _ ⟨w, ⟨q, hqU, rfl⟩, rfl⟩
      have hqV : q.1 ∈ V := hU_subV hqU
      have hqB : q.1 ∈ V ∩ X ⁻¹' ball c ρ := connectedComponentIn_subset _ _ hqU
      have hjeq : j_cl (H.symm q) = q.1 := by
        change (H (H.symm q)).1 = q.1
        rw [Homeomorph.apply_symm_apply]
      exact (h1 (H.symm q)).mpr (hjeq.symm ▸ hqB)
    have hU_pre_conn : IsPreconnected U_pre := by
      have hU_sub_cl : (Subtype.val : closure V → M) '' (Subtype.val ⁻¹' U) = U :=
        image_preimage_eq_iff.mpr (by rw [Subtype.range_coe]; exact hU_subV.trans subset_closure)
      have hpre1 : IsPreconnected (Subtype.val ⁻¹' U : Set (closure V)) :=
        Topology.IsInducing.subtypeVal.isPreconnected_image.mp
          (hU_sub_cl.symm ▸ isPreconnected_connectedComponentIn)
      exact (hpre1.image H.symm H.symm.continuous.continuousOn).image Subtype.val continuous_subtype_val.continuousOn
    have hzp_in_Upre : z_p ∈ U_pre :=
      ⟨H.symm ⟨p, subset_closure hpV⟩, ⟨⟨p, subset_closure hpV⟩, hpU, rfl⟩, rfl⟩
    have hUpre_sub_W : U_pre ⊆ W :=
      hU_pre_conn.subset_connectedComponentIn hzp_in_Upre hU_pre_sub_BV
    intro q hqU
    let qcl : closure V := ⟨q, subset_closure (hU_subV hqU)⟩
    refine ⟨H.symm qcl, ?_, ?_⟩
    · exact hUpre_sub_W ⟨H.symm qcl, ⟨qcl, hqU, rfl⟩, rfl⟩
    · change (H (H.symm qcl)).1 = q
      rw [Homeomorph.apply_symm_apply]
  -- Now transport closure and frontier cleanly via `compact_chart_patch_correspondence`.
  let W_sub : Set (closedBall (0:ℂ) 1) := Subtype.val ⁻¹' W
  have hW_sub_open : IsOpen W_sub := hW_open.preimage continuous_subtype_val
  have hW_sub_val : (Subtype.val : closedBall (0:ℂ) 1 → ℂ) '' W_sub = W :=
    image_preimage_eq_iff.mpr (by rw [Subtype.range_coe]; exact hW_sub_ball.trans ball_subset_closedBall)
  have hW_sub_cl_comp : IsCompact (closure W_sub) := by
    have : CompactSpace (closedBall (0:ℂ) 1) :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
    exact isClosed_closure.isCompact
  have hU_cl_eq : closure U = j_cl '' closure W_sub := by
    have hcl_sub : j_cl '' closure W_sub = closure (j_cl '' W_sub) :=
      (image_closure_subset_closure_image hj_cl_emb.continuous).antisymm
        (closure_minimal (image_mono subset_closure) (hW_sub_cl_comp.image hj_cl_emb.continuous).isClosed)
    rw [← himage_eq, hcl_sub]
  have hU_comp : IsCompact (closure U) := by
    rw [hU_cl_eq]
    exact hW_sub_cl_comp.image hj_cl_emb.continuous
  have hW_sub_cl_val : (Subtype.val : closedBall (0:ℂ) 1 → ℂ) '' closure W_sub = closure W := by
    have := (image_closure_subset_closure_image (f := (Subtype.val : closedBall (0:ℂ) 1 → ℂ))
      continuous_subtype_val).antisymm
      (closure_minimal (image_mono subset_closure) (hW_sub_cl_comp.image continuous_subtype_val).isClosed)
    rwa [hW_sub_val] at this
  have hU_cl_subV : closure U ⊆ V := by
    rw [hU_cl_eq]
    rintro _ ⟨z, hz, rfl⟩
    have hzWcl : z.1 ∈ closure W := hW_sub_cl_val ▸ ⟨z, hz, rfl⟩
    exact (hH z).mp (hW_cl_ball hzWcl)
  have hfrU_sph : ∀ q ∈ frontier U, X q ∈ sphere c ρ := by
    intro q hq
    have hqV : q ∈ V := hU_cl_subV (frontier_subset_closure hq)
    have hle : dist (X q) c ≤ ρ := by
      have hsub : U ⊆ {y | dist (X y) c ≤ ρ} := fun y hy =>
        (show dist (X y) c < ρ from (connectedComponentIn_subset _ _ hy).2).le
      exact closure_minimal hsub (isClosed_le (hXcont.dist continuous_const) continuous_const)
        (frontier_subset_closure hq)
    rw [mem_sphere]
    refine le_antisymm hle (le_of_not_gt ?_)
    intro hlt
    have hq_in : q ∈ V ∩ X ⁻¹' ball c ρ := ⟨hqV, hlt⟩
    let Uq := connectedComponentIn (V ∩ X ⁻¹' ball c ρ) q
    have hUq_open : IsOpen Uq := (openV.inter (isOpen_ball.preimage hXcont)).connectedComponentIn
    obtain ⟨w, hwUq, hwU⟩ := mem_closure_iff.mp (frontier_subset_closure hq) Uq hUq_open
      (mem_connectedComponentIn hq_in)
    have heq : U = Uq := (connectedComponentIn_eq hwU).trans (connectedComponentIn_eq hwUq).symm
    have hqU : q ∈ U := heq ▸ mem_connectedComponentIn hq_in
    exact hq.2 (hU_open.interior_eq.symm ▸ hqU)
  -- Build `closure W ≃ₜ closure U` and `frontier W ≃ₜ frontier U` via `compact_chart_patch_correspondence`.
  obtain ⟨⟨Φ₁, hΦ₁⟩, ⟨ψ₁, -⟩⟩ := compact_chart_patch_correspondence
    Topology.IsEmbedding.subtypeVal Topology.IsEmbedding.id
    hW_sub_open hW_open hW_sub_cl_comp hW_comp (by simpa only [image_id] using hW_sub_val)
  obtain ⟨⟨Φ₂, hΦ₂⟩, ⟨ψ₂, -⟩⟩ := compact_chart_patch_correspondence
    hj_cl_emb Topology.IsEmbedding.id
    hW_sub_open hU_open hW_sub_cl_comp hU_comp (by simpa only [image_id] using himage_eq)
  refine ⟨W, hW_open, hW_conn, hW_cl_ball, hW_comp, hWc_preconn, hfrW_conn,
    hU_open, hpU, hU_cl_subV, hU_comp, hfrU_sph, ?_, ⟨ψ₁.symm.trans ψ₂⟩⟩
  refine ⟨Φ₁.symm.trans Φ₂, fun z => ?_⟩
  have h1 := (hΦ₁ (Φ₁.symm z)).2
  rw [Homeomorph.apply_symm_apply] at h1
  have h2 := (hΦ₂ (Φ₁.symm z)).2
  exact h1.symm.trans h2

/-- **Node B8 (closed-disk theorem for transverse ball components of any minimal disk).**
When `sphere c ρ` is transverse to `Y` on `V` and misses `frontier V`, every component
`U = connectedComponentIn (V ∩ X⁻¹(ball c ρ)) p` has `closure U ≃ₜ closedBall (0:ℂ) 1`
matching `ball (0:ℂ) 1` with `U`. -/
theorem minimal_disk_transverse_ball_component_closed_disk
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (contY : Continuous Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {V : Set M} (openV : IsOpen V)
    (H : closedBall (0:ℂ) 1 ≃ₜ closure V)
    (hH : ∀ z : closedBall (0:ℂ) 1, z.1 ∈ ball (0:ℂ) 1 ↔ (H z).1 ∈ V)
    {c : SurfaceEuclideanSpace} {ρ : ℝ} (hρ : 0 < ρ)
    (away : ∀ q ∈ frontier V, ρ < dist (coordinateToEuclidean (Y q)) c)
    (transverse : ∀ q ∈ V, dist (coordinateToEuclidean (Y q)) c = ρ →
      ∃ a : M, q ∈ (chartAt ℂ a).source ∧ ∃ v : ℂ,
        ⟪coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ a).symm) ((chartAt ℂ a) q) v),
          c - coordinateToEuclidean (Y q)⟫ ≠ 0)
    {p : M} (hpV : p ∈ V) (hpBall : coordinateToEuclidean (Y p) ∈ ball c ρ) :
    let X : M → SurfaceEuclideanSpace := coordinateToEuclidean ∘ Y
    let U : Set M := connectedComponentIn (V ∩ X ⁻¹' ball c ρ) p
    IsOpen U ∧ p ∈ U ∧ closure U ⊆ V ∧ IsCompact (closure U) ∧
      MapsTo X U (ball c ρ) ∧
      (∀ q ∈ frontier U, X q ∈ sphere c ρ) ∧
      ∃ D : closedBall (0:ℂ) 1 ≃ₜ closure U, ∀ z, z.1 ∈ ball (0:ℂ) 1 ↔ (D z).1 ∈ U := by
  intro X U
  obtain ⟨W, hW_open, hW_conn, -, hW_comp, -, hfrW_conn,
    hU_open, hpU, hU_cl_subV, hU_comp, hfrU_sph, ⟨Φ, hΦ⟩, ⟨ψ⟩⟩ :=
    minimal_disk_ball_component_plane_model contY regular minimal openV H hH away hpV hpBall
  -- Regular half-plane charts at every point of `frontier U`.
  have hreg_frontier : ∀ q ∈ frontier U, ∃ e : OpenPartialHomeomorph M (ℝ × ℝ),
      q ∈ e.source ∧ e.IsImage (frontier U) ({0} ×ˢ (univ : Set ℝ)) := by
    intro q hq
    have hqV : q ∈ V := hU_cl_subV (frontier_subset_closure hq)
    have hlevel : dist (X q) c = ρ := mem_sphere.mp (hfrU_sph q hq)
    obtain ⟨a, qa, v, hit⟩ := transverse q hqV hlevel
    let e := chartAt ℂ a
    let z := e q
    let F : ℂ → SurfaceEuclideanSpace := coordinateToEuclidean ∘ Y ∘ e.symm
    have sy : ContDiffAt ℝ ∞ (Y ∘ e.symm) z := (regular a z (e.map_source qa)).1
    have sf : ContDiffAt ℝ ∞ F z := coordinateToEuclidean.contDiff.contDiffAt.comp z sy
    have df : fderiv ℝ F z =
        coordinateToEuclidean.toContinuousLinearMap.comp (fderiv ℝ (Y ∘ e.symm) z) :=
      (coordinateToEuclidean.hasFDerivAt.comp z (sy.differentiableAt (by simp)).hasFDerivAt).fderiv
    have fy : F z = X q := congrArg X (e.left_inv qa)
    have angle : ⟪fderiv ℝ F z v, c - F z⟫ ≠ 0 := by
      rw [fy, df]
      exact hit
    obtain ⟨b, zb, -, -, -, side⟩ :=
      transverse_sphere_has_half_plane_chart hρ sf (fy.symm ▸ hlevel) ⟨v, angle⟩
    let h := (e.trans b).restr V
    have hq_src : q ∈ h.source := ⟨⟨qa, zb⟩, openV.interior_eq.symm ▸ hqV⟩
    have hcut : ∀ x ∈ h.source, x ∈ V ∩ X ⁻¹' ball c ρ ↔ (h x).1 < 0 := by
      intro x hx
      have hxV : x ∈ V := interior_subset hx.2
      have hxe : x ∈ e.source := hx.1.1
      have heq : F (e x) = X x := congrArg X (e.left_inv hxe)
      change (x ∈ V ∧ X x ∈ ball c ρ) ↔ (b (e x)).1 < 0
      rw [and_iff_right hxV, ← heq]
      exact (side (e x)).1
    obtain ⟨d, dq, -, -, -, line⟩ :=
      component_regular_half_plane (frontier_subset_closure hq) h hq_src hcut
    exact ⟨d, dq, line⟩
  obtain ⟨⟨S⟩, -, -⟩ := compact_regular_frontier_is_finite_manifold hU_comp hreg_frontier
  have hatlas : Nonempty (ChartedSpace ℝ (frontier W)) := by
    let _ := S
    exact ⟨ψ.symm.chartedSpace⟩
  obtain ⟨D_W, hD_W⟩ := jordan_patch_is_closed_disk compact_real_curve_classification
    proved_planar_schoenflies hW_open hW_conn.nonempty hW_comp hfrW_conn hatlas
  refine ⟨hU_open, hpU, hU_cl_subV, hU_comp,
    fun q hq => (connectedComponentIn_subset _ _ hq).2, hfrU_sph, D_W.trans Φ, fun z => ?_⟩
  exact (hD_W z).trans (hΦ (D_W z))

/-- **Node B8 specialized to `ThinSlabVerticalDisk`.**
For any `c` and `ρ > 0` with `dist c 0 + ρ < 2 * r` such that `sphere c ρ` is transverse to `Y`
on `V`, every ball component `U = connectedComponentIn (V ∩ X⁻¹(ball c ρ)) p` is a closed
topological disk inside `V` with boundary on `sphere c ρ`. -/
theorem thin_slab_transverse_subball_closed_disk
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℝ,ℂ) ∞ M] {Y : M → Fin 3 → ℝ} {V : Set M} {r β₀ : ℝ}
    (d : ThinSlabVerticalDisk M Y V r β₀)
    {c : SurfaceEuclideanSpace} {ρ : ℝ} (hρ : 0 < ρ)
    (insideBall : dist c 0 + ρ < 2 * r)
    (transverse : ∀ q ∈ V, dist (coordinateToEuclidean (Y q)) c = ρ →
      ∃ a : M, q ∈ (chartAt ℂ a).source ∧ ∃ v : ℂ,
        ⟪coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ a).symm) ((chartAt ℂ a) q) v),
          c - coordinateToEuclidean (Y q)⟫ ≠ 0)
    {p : M} (hpV : p ∈ V) (hpBall : coordinateToEuclidean (Y p) ∈ ball c ρ) :
    let X : M → SurfaceEuclideanSpace := coordinateToEuclidean ∘ Y
    let U : Set M := connectedComponentIn (V ∩ X ⁻¹' ball c ρ) p
    IsOpen U ∧ p ∈ U ∧ closure U ⊆ V ∧ IsCompact (closure U) ∧
      MapsTo X U (ball c ρ) ∧
      (∀ q ∈ frontier U, X q ∈ sphere c ρ) ∧
      ∃ D : closedBall (0:ℂ) 1 ≃ₜ closure U, ∀ z, z.1 ∈ ball (0:ℂ) 1 ↔ (D z).1 ∈ U := by
  obtain ⟨H, hH⟩ := d.closedDisk
  have haway : ∀ q ∈ frontier V, ρ < dist (coordinateToEuclidean (Y q)) c := by
    intro q hq
    have hsph : dist (coordinateToEuclidean (Y q)) 0 = 2 * r :=
      mem_sphere.mp (d.frontierOnSphere q hq)
    have htri := dist_triangle (coordinateToEuclidean (Y q)) c 0
    linarith
  exact minimal_disk_transverse_ball_component_closed_disk d.closedEmbedding.continuous d.regular
    d.minimal d.openV H hH hρ haway transverse hpV hpBall

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.minimal_disk_ball_component_plane_model
#print axioms TwoAxisHelicoid.minimal_disk_transverse_ball_component_closed_disk
#print axioms TwoAxisHelicoid.thin_slab_transverse_subball_closed_disk
