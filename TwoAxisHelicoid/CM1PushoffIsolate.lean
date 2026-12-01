import TwoAxisHelicoid.RegularBallComponentBoundary
import TwoAxisHelicoid.SpacerThmI08

/-!
# Disk-isolated `T_I` push-off barrier and `(P_side)` escape path

Given a closed embedded regular minimal surface `(M, Y)` containing a transverse closed minimal
disk `U ⊆ M` inside `ball x₀ R` (`IsOpen U`, `p ∈ U`, `closedBall 0 1 ≃ₜ closure U`,
`MapsTo X U (ball x₀ R)`, `frontier U ⊆ X⁻¹(sphere x₀ R)`), extraneous components of `M \ U`
may still enter `ball x₀ R`. This module isolates `U` inside a compact collar
`S_disk = X '' closure U_ext` so that `S_disk ∩ closedBall x₀ R = X '' closure U` while preserving
the germ of `infDist · (range X)` near `S_disk ∩ closedBall x₀ R`:

* `cm1_disk_isolated_collar`: constructs compact `S_disk ⊆ range X` and `r_iso > 0` with
  `S_disk ∩ closedBall x₀ R = X '' closure U`, `S_disk ∩ ball x₀ R = X '' U`, and for every
  `y ∈ closedBall x₀ R` with `infDist y S_disk < r_iso`, both
  `(fun z => infDist z S_disk) =ᶠ[𝓝 y] (fun z => infDist z (range X))` and
  `∀ᶠ z in 𝓝 y, z ∈ range X ↔ z ∈ S_disk`.
* `cm1_disk_isolated_region_barrier`: transfers `tube_transverse_region_barrier` to `S_disk`
  for every open, relatively clopen `Ω ⊆ ball x₀ R \ S_disk`.
* `cm1_disk_isolated_auto_side_component`: constructs the positive-side connected component
  `Ω ⊆ ball x₀ R \ S_disk` of `X m₀ + s • n₀` (`s > 0` small).
* `cm1_disk_isolated_TI_pushoff_with_escape_path`: full unconditional disk-isolated `T_I` push-off
  Morrey disk `Q` in `Ω ∩ ball x₀ R` (disjoint from `X '' U`, unaffected by `M \ U`) with
  `(barrierRegularLocus Q : Set ℂ) = ball 0 1` and `(P_side)` escape path `η`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Function Manifold Bundle MeasureTheory Topology InnerProductSpace Metric
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Topology
open scoped Topology ContDiff Manifold TwoAxisHelicoid.PlateauOperators RealInnerProductSpace

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ## 1. `EventuallyEq` transfer for distance regularity and rigidity -/

private theorem cm1_fderiv2_eq_of_eventuallyEq {f g : 𝔼 → ℝ} {x : 𝔼} (h : f =ᶠ[𝓝 x] g) :
    fderiv ℝ (fderiv ℝ f) x = fderiv ℝ (fderiv ℝ g) x := by
  have h1 : fderiv ℝ f =ᶠ[𝓝 x] fderiv ℝ g := h.eventuallyEq_nhds.mono fun _ hy => hy.fderiv_eq
  exact h1.fderiv_eq

private theorem cm1_tubeDistanceRegularAt_of_eventuallyEq {S₁ S₂ : Set 𝔼} {x : 𝔼}
    (h : (fun y => infDist y S₁) =ᶠ[𝓝 x] (fun y => infDist y S₂))
    (hreg : TubeDistanceRegularAt S₂ x) : TubeDistanceRegularAt S₁ x := by
  have hd1 : fderiv ℝ (fun y => infDist y S₁) x = fderiv ℝ (fun y => infDist y S₂) x :=
    h.fderiv_eq
  have hd2 : fderiv ℝ (fderiv ℝ (fun y => infDist y S₁)) x =
      fderiv ℝ (fderiv ℝ (fun y => infDist y S₂)) x :=
    cm1_fderiv2_eq_of_eventuallyEq h
  refine ⟨hreg.1.congr_of_eventuallyEq h, ?_, ?_, ?_⟩
  · rw [hd1]; exact hreg.2.1
  · rw [hd1, hd2]; exact hreg.2.2.1
  · intro w₁ w₂ ho he h1 h2
    rw [hd1] at h1 h2
    rw [hd2]
    exact hreg.2.2.2 w₁ w₂ ho he h1 h2

private theorem cm1_tubeRigidAt_of_eventuallyEq {S₁ S₂ : Set 𝔼} {x : 𝔼}
    (h : (fun y => infDist y S₁) =ᶠ[𝓝 x] (fun y => infDist y S₂))
    (hrig : tube_interior_avoid_rigid_at S₂ x) : tube_interior_avoid_rigid_at S₁ x := by
  have hd1 : fderiv ℝ (fun y => infDist y S₁) x = fderiv ℝ (fun y => infDist y S₂) x :=
    h.fderiv_eq
  have hd2 : fderiv ℝ (fderiv ℝ (fun y => infDist y S₁)) x =
      fderiv ℝ (fderiv ℝ (fun y => infDist y S₂)) x :=
    cm1_fderiv2_eq_of_eventuallyEq h
  intro w₁ w₂ ho he hne h1 h2 htr
  rw [hd1] at h1 h2
  rw [hd2] at htr ⊢
  exact hrig w₁ w₂ ho he hne h1 h2 htr

/-! ## 2. Compact collar isolating a transverse closed minimal disk -/

/-- **Compact collar isolating a transverse closed minimal disk `U ⊆ M` inside `ball x₀ R`.**
Constructs a compact subset `S_disk ⊆ range (coordinateToEuclidean ∘ Y)` and `r_iso > 0` such that:
1. `S_disk ∩ closedBall x₀ R = X '' closure U` and `S_disk ∩ ball x₀ R = X '' U`;
2. for every `y ∈ closedBall x₀ R` with `infDist y S_disk < r_iso`, `infDist · S_disk` agrees
   locally near `y` with `infDist · (range X)`, and `z ∈ range X ↔ z ∈ S_disk` holds near `y`. -/
theorem cm1_disk_isolated_collar
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (embedded : IsClosedEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    {x₀ : 𝔼} {R : ℝ} (hR : 0 < R)
    {U : Set M} {p : M} (hUopen : IsOpen U) (hpU : p ∈ U)
    (hUdisk : ∃ D : closedBall (0 : ℂ) 1 ≃ₜ closure U, ∀ z, z.1 ∈ ball (0 : ℂ) 1 ↔ (D z).1 ∈ U)
    (hUmaps : MapsTo (coordinateToEuclidean ∘ Y) U (ball x₀ R))
    (hUfr : ∀ q ∈ frontier U, coordinateToEuclidean (Y q) ∈ sphere x₀ R)
    (transverse : ∀ q : M, dist (coordinateToEuclidean (Y q)) x₀ = R → ∃ a : M,
      q ∈ (chartAt ℂ a).source ∧ ∃ v : ℂ,
        ⟪coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ a).symm) ((chartAt ℂ a) q) v),
          x₀ - coordinateToEuclidean (Y q)⟫ ≠ 0) :
    let X : M → 𝔼 := coordinateToEuclidean ∘ Y
    ∃ (S_disk : Set 𝔼) (r_iso : ℝ), 0 < r_iso ∧
      IsCompact S_disk ∧ IsClosed S_disk ∧ S_disk ⊆ range X ∧
      S_disk ∩ closedBall x₀ R = X '' closure U ∧
      S_disk ∩ ball x₀ R = X '' U ∧
      (∀ y ∈ closedBall x₀ R, infDist y S_disk < r_iso →
        (fun z => infDist z S_disk) =ᶠ[𝓝 y] (fun z => infDist z (range X))) ∧
      (∀ y ∈ closedBall x₀ R, infDist y S_disk < r_iso →
        ∀ᶠ z in 𝓝 y, z ∈ range X ↔ z ∈ S_disk) := by
  classical
  intro X
  have hXemb : IsClosedEmbedding X :=
    ⟨tube_surface_isEmbedding embedded, tube_surface_isClosed embedded⟩
  have hXcont : Continuous X := hXemb.continuous
  obtain ⟨D, hD⟩ := hUdisk
  -- `closure U` and `frontier U` are compact.
  have hclU_compact : IsCompact (closure U) := by
    have hcomp1 : IsCompact (univ : Set (closedBall (0 : ℂ) 1)) :=
      (isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)).isCompact_univ
    have hEq : closure U =
        (Subtype.val : closure U → M) '' (D '' (univ : Set (closedBall (0 : ℂ) 1))) := by
      rw [Set.image_univ, D.surjective.range_eq]; simp
    rw [hEq]
    exact (hcomp1.image D.continuous).image continuous_subtype_val
  have hfrU_compact : IsCompact (frontier U) :=
    hclU_compact.of_isClosed_subset isClosed_frontier frontier_subset_closure
  -- Identify `U = connectedComponentIn (X ⁻¹' ball x₀ R) p`.
  have hU_eq_comp : U = connectedComponentIn (X ⁻¹' ball x₀ R) p := by
    have hUconn : IsPreconnected U := by
      let fD : ℂ → M := fun z =>
        if hz : z ∈ closedBall (0 : ℂ) 1 then (D ⟨z, hz⟩).1 else p
      have hEqU : U = fD '' ball (0 : ℂ) 1 := by
        ext m; constructor
        · intro hm
          let z := D.symm ⟨m, subset_closure hm⟩
          have hz_ball : z.1 ∈ ball (0 : ℂ) 1 := (hD z).mpr (by simpa [z] using hm)
          refine ⟨z.1, hz_ball, ?_⟩
          have hz_cb : z.1 ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz_ball
          simp only [fD, hz_cb, ↓reduceDIte, Subtype.coe_eta]
          change (D (D.symm ⟨m, subset_closure hm⟩)).1 = m
          simp
        · rintro ⟨z, hz, rfl⟩
          have hz_cb : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
          simp only [fD, hz_cb, ↓reduceDIte]
          exact (hD ⟨z, hz_cb⟩).mp hz
      have hfD_cont : ContinuousOn fD (ball (0 : ℂ) 1) := by
        rw [continuousOn_iff_continuous_domRestrict]
        have h1 : Continuous (fun w : ball (0 : ℂ) 1 =>
            (D ⟨w.1, ball_subset_closedBall w.2⟩).1) :=
          continuous_subtype_val.comp (D.continuous.comp (continuous_subtype_val.subtype_mk _))
        refine h1.congr fun w => ?_
        have hw_cb : w.1 ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall w.2
        change (D ⟨w.1, hw_cb⟩).1 = fD w.1
        simp only [fD, hw_cb, ↓reduceDIte]
      rw [hEqU]
      exact (convex_ball (0 : ℂ) 1).isPreconnected.image fD hfD_cont
    have hsub1 : U ⊆ connectedComponentIn (X ⁻¹' ball x₀ R) p :=
      hUconn.subset_connectedComponentIn hpU hUmaps
    have hsub2 : connectedComponentIn (X ⁻¹' ball x₀ R) p ⊆ U := by
      have hopen_rest : IsOpen ((X ⁻¹' ball x₀ R) \ U) := by
        have hEq : (X ⁻¹' ball x₀ R) \ U = (X ⁻¹' ball x₀ R) \ closure U := by
          ext m; constructor
          · rintro ⟨hmB, hmU⟩
            refine ⟨hmB, fun hmcl => ?_⟩
            have hfr : m ∈ frontier U := ⟨hmcl, by rw [hUopen.interior_eq]; exact hmU⟩
            have hsp : dist (X m) x₀ = R := hUfr m hfr
            have hlt : dist (X m) x₀ < R := hmB
            linarith
          · rintro ⟨hmB, hmcl⟩; exact ⟨hmB, fun hmU => hmcl (subset_closure hmU)⟩
        rw [hEq]
        exact (isOpen_ball.preimage hXcont).sdiff isClosed_closure
      exact isPreconnected_connectedComponentIn.subset_left_of_subset_union hUopen hopen_rest
        disjoint_sdiff_right
        (fun m hm => by
          by_cases hmU : m ∈ U
          · exact Or.inl hmU
          · exact Or.inr ⟨connectedComponentIn_subset _ _ hm, hmU⟩)
        ⟨p, mem_connectedComponentIn (hUmaps hpU), hpU⟩
    exact Subset.antisymm hsub1 hsub2
  -- Around each `q ∈ frontier U`, build a precompact open neighborhood `V q` with
  -- `closure (V q) \ closure U ⊆ {m | R < dist (X m) x₀}`.
  have hloc : ∀ q ∈ frontier U, ∃ V : Set M, IsOpen V ∧ q ∈ V ∧ IsCompact (closure V) ∧
      ∀ m ∈ closure V \ closure U, R < dist (X m) x₀ := by
    intro q hq
    have hq_dist : dist (X q) x₀ = R := hUfr q hq
    obtain ⟨a, hqa, v, hv⟩ := transverse q hq_dist
    have hchart_sm : ContDiffAt ℝ ∞ (X ∘ (chartAt ℂ a).symm) ((chartAt ℂ a) q) :=
      tube_chart_position_contDiffAt (regular a) ((chartAt ℂ a).map_source hqa)
    have hchart_trans : ∃ v' : ℂ,
        ⟪fderiv ℝ (X ∘ (chartAt ℂ a).symm) ((chartAt ℂ a) q) v',
          x₀ - (X ∘ (chartAt ℂ a).symm) ((chartAt ℂ a) q)⟫ ≠ 0 := by
      refine ⟨v, ?_⟩
      dsimp only [X]
      rw [Function.comp_assoc, tube_chart_position_fderiv (regular a) ((chartAt ℂ a).map_source hqa)]
      simpa only [Function.comp_apply, ContinuousLinearMap.comp_apply,
        (chartAt ℂ a).left_inv hqa] using hv
    have hchart_level : dist ((X ∘ (chartAt ℂ a).symm) ((chartAt ℂ a) q)) x₀ = R := by
      simpa only [Function.comp_apply, (chartAt ℂ a).left_inv hqa] using hq_dist
    obtain ⟨e, he_src, -, -, -, he_cuts⟩ :=
      transverse_sphere_has_half_plane_chart hR hchart_sm hchart_level hchart_trans
    let eM : OpenPartialHomeomorph M (ℝ × ℝ) := (chartAt ℂ a).trans e
    have hq_eM : q ∈ eM.source := ⟨hqa, he_src⟩
    have hcut_ball : ∀ m ∈ eM.source, m ∈ X ⁻¹' ball x₀ R ↔ (eM m).1 < 0 := by
      intro m hm
      have h1 := (he_cuts ((chartAt ℂ a) m)).1
      simpa only [eM, OpenPartialHomeomorph.trans_apply, Function.comp_apply,
        (chartAt ℂ a).left_inv hm.1, mem_preimage] using h1
    have hcut_closed : ∀ m ∈ eM.source, X m ∈ closedBall x₀ R ↔ (eM m).1 ≤ 0 := by
      intro m hm
      have h1 := (he_cuts ((chartAt ℂ a) m)).2.2
      simpa only [eM, OpenPartialHomeomorph.trans_apply, Function.comp_apply,
        (chartAt ℂ a).left_inv hm.1] using h1
    have hq_cl : q ∈ closure (connectedComponentIn (X ⁻¹' ball x₀ R) p) := by
      rw [← hU_eq_comp]; exact frontier_subset_closure hq
    obtain ⟨d, hqd, hd_eq, -, hd_cl, -⟩ :=
      component_regular_half_plane hq_cl eM hq_eM hcut_ball
    -- Open neighborhood of `d q` inside `d.target ∩ d.symm ⁻¹' (d.source ∩ eM.source)`.
    have hO_open : IsOpen (d.target ∩ d.symm ⁻¹' (d.source ∩ eM.source)) :=
      d.symm.isOpen_inter_preimage (d.open_source.inter eM.open_source)
    have hO_mem : d q ∈ d.target ∩ d.symm ⁻¹' (d.source ∩ eM.source) := by
      refine ⟨d.map_source hqd, ?_⟩
      change d.symm (d q) ∈ d.source ∩ eM.source
      rw [d.left_inv hqd]
      exact ⟨hqd, hq_eM⟩
    obtain ⟨ρ₀, hρ₀_pos, hρ₀_sub⟩ := Metric.isOpen_iff.mp hO_open (d q) hO_mem
    let ρ : ℝ := ρ₀ / 2
    have hρ_pos : 0 < ρ := half_pos hρ₀_pos
    have hcb_sub : closedBall (d q) ρ ⊆ d.target ∩ d.symm ⁻¹' (d.source ∩ eM.source) :=
      (closedBall_subset_ball (half_lt_self hρ₀_pos)).trans hρ₀_sub
    let V : Set M := d.source ∩ d ⁻¹' ball (d q) ρ
    have hV_open : IsOpen V := d.isOpen_inter_preimage isOpen_ball
    have hqV : q ∈ V := ⟨hqd, mem_ball_self hρ_pos⟩
    let KV : Set M := d.symm '' closedBall (d q) ρ
    have hKV_comp : IsCompact KV :=
      (isCompact_closedBall (d q) ρ).image_of_continuousOn
        (d.continuousOn_symm.mono (hcb_sub.trans inter_subset_left))
    have hV_sub_KV : V ⊆ KV := by
      intro m ⟨hmd, hmB⟩
      exact ⟨d m, ball_subset_closedBall hmB, d.left_inv hmd⟩
    have hclV_sub_KV : closure V ⊆ KV := closure_minimal hV_sub_KV hKV_comp.isClosed
    refine ⟨V, hV_open, hqV, hKV_comp.of_isClosed_subset isClosed_closure hclV_sub_KV, ?_⟩
    intro m ⟨hmclV, hm_not_clU⟩
    obtain ⟨z, hz_cb, rfl⟩ := hclV_sub_KV hmclV
    have hzd : z ∈ d.target := (hcb_sub hz_cb).1
    have hmsrc : d.symm z ∈ d.source := (hcb_sub hz_cb).2.1
    have hmeM : d.symm z ∈ eM.source := (hcb_sub hz_cb).2.2
    have hnot_le : ¬ (d (d.symm z)).1 ≤ 0 := by
      intro hle
      have hmem : d.symm z ∈ closure (connectedComponentIn (X ⁻¹' ball x₀ R) p) :=
        (hd_cl hmsrc).mp ⟨hle, mem_univ _⟩
      rw [← hU_eq_comp] at hmem
      exact hm_not_clU hmem
    have hnot_eM : ¬ (eM (d.symm z)).1 ≤ 0 := by
      rwa [show (eM (d.symm z)) = d (d.symm z) from (congrFun hd_eq (d.symm z)).symm]
    have hnot_cb : X (d.symm z) ∉ closedBall x₀ R := fun h => hnot_eM ((hcut_closed _ hmeM).mp h)
    rwa [mem_closedBall, not_le] at hnot_cb
  -- Cover compact `frontier U` by finitely many `V q`.
  choose V_of hV_open hqV hV_comp hV_out using hloc
  have hcover : frontier U ⊆ ⋃ q : frontier U, V_of q.1 q.2 :=
    fun q hq => mem_iUnion.mpr ⟨⟨q, hq⟩, hqV q hq⟩
  obtain ⟨s, hs⟩ := hfrU_compact.elim_finite_subcover
    (fun q : frontier U => V_of q.1 q.2) (fun q => hV_open q.1 q.2) hcover
  let U_ext : Set M := U ∪ ⋃ q ∈ s, V_of q.1 q.2
  have hUext_open : IsOpen U_ext :=
    hUopen.union (isOpen_biUnion fun q _ => hV_open q.1 q.2)
  have hclU_sub_Uext : closure U ⊆ U_ext := by
    intro m hm
    by_cases hmU : m ∈ U
    · exact Or.inl hmU
    · have hfr : m ∈ frontier U := ⟨hm, by rw [hUopen.interior_eq]; exact hmU⟩
      exact Or.inr (hs hfr)
  have hclUext_eq : closure U_ext = closure U ∪ ⋃ q ∈ s, closure (V_of q.1 q.2) := by
    dsimp only [U_ext]
    rw [closure_union, Finset.closure_biUnion]
  have hclUext_comp : IsCompact (closure U_ext) := by
    rw [hclUext_eq]
    exact hclU_compact.union (s.isCompact_biUnion fun q _ => hV_comp q.1 q.2)
  have hclUext_out : ∀ m ∈ closure U_ext \ closure U, R < dist (X m) x₀ := by
    intro m ⟨hm1, hm2⟩
    rw [hclUext_eq] at hm1
    rcases hm1 with hcl | hbi
    · exact absurd hcl hm2
    · obtain ⟨q, _, hmq⟩ := mem_iUnion₂.mp hbi
      exact hV_out q.1 q.2 m ⟨hmq, hm2⟩
  -- Define `S_disk := X '' closure U_ext`, `K := X '' closure U`, `F := X '' (M \ U_ext)`.
  let S_disk : Set 𝔼 := X '' closure U_ext
  let K : Set 𝔼 := X '' closure U
  let F : Set 𝔼 := X '' (U_extᶜ)
  have hS_comp : IsCompact S_disk := hclUext_comp.image hXcont
  have hS_closed : IsClosed S_disk := hS_comp.isClosed
  have hS_sub : S_disk ⊆ range X := image_subset_range _ _
  have hK_comp : IsCompact K := hclU_compact.image hXcont
  have hK_sub_S : K ⊆ S_disk := image_mono (hclU_sub_Uext.trans subset_closure)
  have hF_closed : IsClosed F := hXemb.isClosedMap _ hUext_open.isClosed_compl
  have hrange_eq : range X = S_disk ∪ F := by
    ext y; constructor
    · rintro ⟨m, rfl⟩
      by_cases hm : m ∈ U_ext
      · exact Or.inl ⟨m, subset_closure hm, rfl⟩
      · exact Or.inr ⟨m, hm, rfl⟩
    · rintro (⟨m, -, rfl⟩ | ⟨m, -, rfl⟩) <;> exact ⟨m, rfl⟩
  have hKF_disj : Disjoint K F := by
    rw [Set.disjoint_left]
    rintro _ ⟨m₁, hm₁, rfl⟩ ⟨m₂, hm₂, heq⟩
    have hm_eq : m₁ = m₂ := hXemb.injective heq.symm
    exact hm₂ (hm_eq ▸ hclU_sub_Uext hm₁)
  -- `S_disk ∩ closedBall x₀ R = K` and `S_disk ∩ ball x₀ R = X '' U`.
  have hS_inter_cb : S_disk ∩ closedBall x₀ R = K := by
    ext y; constructor
    · rintro ⟨⟨m, hm_ext, rfl⟩, hm_cb⟩
      by_cases hm_clU : m ∈ closure U
      · exact ⟨m, hm_clU, rfl⟩
      · have hgt := hclUext_out m ⟨hm_ext, hm_clU⟩
        have hle : dist (X m) x₀ ≤ R := hm_cb
        linarith
    · rintro ⟨m, hm_clU, rfl⟩
      refine ⟨hK_sub_S ⟨m, hm_clU, rfl⟩, ?_⟩
      by_cases hmU : m ∈ U
      · exact ball_subset_closedBall (hUmaps hmU)
      · have hfr : m ∈ frontier U := ⟨hm_clU, by rw [hUopen.interior_eq]; exact hmU⟩
        exact sphere_subset_closedBall (hUfr m hfr)
  have hS_inter_ball : S_disk ∩ ball x₀ R = X '' U := by
    ext y; constructor
    · rintro ⟨hyS, hyB⟩
      have hyK : y ∈ K := hS_inter_cb ▸ ⟨hyS, ball_subset_closedBall hyB⟩
      obtain ⟨m, hm_clU, rfl⟩ := hyK
      by_cases hmU : m ∈ U
      · exact ⟨m, hmU, rfl⟩
      · have hfr : m ∈ frontier U := ⟨hm_clU, by rw [hUopen.interior_eq]; exact hmU⟩
        have hsp : dist (X m) x₀ = R := hUfr m hfr
        have hlt : dist (X m) x₀ < R := hyB
        linarith
    · rintro ⟨m, hmU, rfl⟩
      exact ⟨hK_sub_S ⟨m, subset_closure hmU, rfl⟩, hUmaps hmU⟩
  -- Handle `F = ∅` vs `F.Nonempty` cleanly.
  rcases F.eq_empty_or_nonempty with hF_empty | hF_ne
  · have hS_eq_range : S_disk = range X := by rw [hrange_eq, hF_empty, union_empty]
    refine ⟨S_disk, 1, one_pos, hS_comp, hS_closed, hS_sub, hS_inter_cb, hS_inter_ball,
      fun y _ _ => by simp only [hS_eq_range]; exact EventuallyEq.rfl,
      fun y _ _ => Eventually.of_forall fun z => by rw [hS_eq_range]⟩
  · -- Positive gap `δ_gap > 0` between compact `K` and closed `F`.
    have hK_ne : K.Nonempty := ⟨X p, p, subset_closure hpU, rfl⟩
    obtain ⟨xk, hxkK, hxk_min⟩ := hK_comp.exists_isMinOn hK_ne (continuous_infDist_pt F).continuousOn
    let δ_gap : ℝ := infDist xk F
    have hδ_gap_pos : 0 < δ_gap :=
      (hF_closed.notMem_iff_infDist_pos hF_ne).mp (Set.disjoint_left.mp hKF_disj hxkK)
    have hKF_dist : ∀ a ∈ K, ∀ b ∈ F, δ_gap ≤ dist a b := fun a ha b hb =>
      (isMinOn_iff.mp hxk_min a ha).trans (infDist_le_dist_of_mem hb)
    -- Open collar `W_gap := {z | infDist z K < δ_gap / 4}` around `K`, and positive separation
    -- `η_ext > 0` of `S_disk \ W_gap` from `closedBall x₀ R`.
    let W_gap : Set 𝔼 := {z | infDist z K < δ_gap / 4}
    have hW_open : IsOpen W_gap := isOpen_lt (continuous_infDist_pt K) continuous_const
    have hSW_comp : IsCompact (S_disk \ W_gap) := hS_comp.diff hW_open
    have hη_exists : ∃ η_ext > 0, ∀ z ∈ S_disk \ W_gap, R + η_ext ≤ dist z x₀ := by
      rcases (S_disk \ W_gap).eq_empty_or_nonempty with hSW_empty | hSW_ne
      · exact ⟨1, one_pos, fun z hz => by rw [hSW_empty] at hz; exact hz.elim⟩
      · obtain ⟨zs, hzs, hzs_min⟩ :=
          hSW_comp.exists_isMinOn hSW_ne
            (continuous_id.dist (continuous_const (y := x₀))).continuousOn
        have hzs_gt : R < dist zs x₀ := by
          by_contra hle
          push Not at hle
          have hzs_K : zs ∈ K := hS_inter_cb ▸ ⟨hzs.1, hle⟩
          have h0 : infDist zs K = 0 := infDist_zero_of_mem hzs_K
          exact hzs.2 (show infDist zs K < δ_gap / 4 by rw [h0]; linarith)
        refine ⟨dist zs x₀ - R, sub_pos.mpr hzs_gt, fun z hz => ?_⟩
        have hle : dist zs x₀ ≤ dist z x₀ := isMinOn_iff.mp hzs_min z hz
        linarith
    obtain ⟨η_ext, hη_pos, hη_dist⟩ := hη_exists
    let r_iso : ℝ := min (δ_gap / 8) (η_ext / 2)
    have hr_iso_pos : 0 < r_iso := lt_min (by positivity) (by positivity)
    have hS_ne : S_disk.Nonempty := hK_ne.mono hK_sub_S
    -- Key local estimate: for `y ∈ closedBall x₀ R` with `infDist y S_disk < r_iso`,
    -- every `z ∈ ball y (δ_gap / 8)` has `infDist z K < δ_gap / 2`.
    have hnear_K : ∀ y ∈ closedBall x₀ R, infDist y S_disk < r_iso →
        ∀ z ∈ ball y (δ_gap / 8), infDist z K < δ_gap / 2 := by
      intro y hy_cb hy_lt z hz
      obtain ⟨w, hwS, hwy⟩ := hS_comp.exists_infDist_eq_dist hS_ne y
      have hwy_lt : dist y w < r_iso := hwy ▸ hy_lt
      have hw_W : w ∈ W_gap := by
        by_contra hnot
        have hdist_w := hη_dist w ⟨hwS, hnot⟩
        have htri := dist_triangle w y x₀
        have hy_le : dist y x₀ ≤ R := hy_cb
        rw [dist_comm w y] at htri
        have h1 : r_iso ≤ η_ext / 2 := min_le_right _ _
        linarith
      have hinf_yK : infDist y K < 3 * δ_gap / 8 := by
        have htri : infDist y K ≤ infDist w K + dist y w := infDist_le_infDist_add_dist
        have h1 : r_iso ≤ δ_gap / 8 := min_le_left _ _
        have hwK : infDist w K < δ_gap / 4 := hw_W
        linarith
      have htri2 : infDist z K ≤ infDist y K + dist z y := infDist_le_infDist_add_dist
      have hzy : dist z y < δ_gap / 8 := hz
      linarith
    have hinf_eq_of_K : ∀ z : 𝔼, infDist z K < δ_gap / 2 →
        infDist z S_disk = infDist z (range X) ∧ (z ∈ range X ↔ z ∈ S_disk) := by
      intro z hzK
      obtain ⟨a, haK, hza⟩ := hK_comp.exists_infDist_eq_dist hK_ne z
      have hza_lt : dist z a < δ_gap / 2 := hza ▸ hzK
      have hF_far : ∀ b ∈ F, δ_gap / 2 < dist z b := by
        intro b hb
        have h1 := hKF_dist a haK b hb
        have htri := dist_triangle a z b
        rw [dist_comm a z] at htri
        linarith
      have hz_notF : z ∉ F := fun hzF => by
        have := hF_far z hzF
        rw [dist_self] at this
        linarith
      have hmem_iff : z ∈ range X ↔ z ∈ S_disk := by
        rw [hrange_eq]; simp [hz_notF]
      have hinf_eq : infDist z S_disk = infDist z (range X) := by
        apply le_antisymm
        · have hS_le : infDist z S_disk ≤ infDist z K := infDist_le_infDist_of_subset hK_sub_S hK_ne
          have hS_lt : infDist z S_disk < δ_gap / 2 := hS_le.trans_lt hzK
          have hrange_ne : (range X).Nonempty := hS_ne.mono hS_sub
          obtain ⟨q, hqR, hzq⟩ := hXemb.isClosed_range.exists_infDist_eq_dist hrange_ne z
          rw [hrange_eq] at hqR
          rcases hqR with hqS | hqF
          · exact hzq ▸ infDist_le_dist_of_mem hqS
          · exfalso
            have hgt := hF_far q hqF
            have hle : infDist z (range X) ≤ infDist z S_disk :=
              infDist_le_infDist_of_subset hS_sub hS_ne
            linarith
        · exact infDist_le_infDist_of_subset hS_sub hS_ne
      exact ⟨hinf_eq, hmem_iff⟩
    refine ⟨S_disk, r_iso, hr_iso_pos, hS_comp, hS_closed, hS_sub, hS_inter_cb, hS_inter_ball,
      ?_, ?_⟩
    · intro y hy_cb hy_lt
      filter_upwards [ball_mem_nhds y (by positivity : (0 : ℝ) < δ_gap / 8)] with z hz
      exact (hinf_eq_of_K z (hnear_K y hy_cb hy_lt z hz)).1
    · intro y hy_cb hy_lt
      filter_upwards [ball_mem_nhds y (by positivity : (0 : ℝ) < δ_gap / 8)] with z hz
      exact (hinf_eq_of_K z (hnear_K y hy_cb hy_lt z hz)).2

/-! ## 3. Disk-isolated region barrier and automatic side component -/

/-- **Disk-isolated corner region barrier.** Given a compact collar `(S_disk, r_iso)` isolating
`U` inside `ball x₀ R`, constructs `IsTubeRegionBarrier S_disk Ω x₀ R (2 * ℓ)` for all small `ℓ`
and every open, relatively clopen `Ω ⊆ ball x₀ R \ S_disk`. -/
theorem cm1_disk_isolated_region_barrier
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (embedded : IsClosedEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {x₀ : 𝔼} {R : ℝ} (hR : 0 < R)
    (transverse : ∀ q : M, dist (coordinateToEuclidean (Y q)) x₀ = R → ∃ a : M,
      q ∈ (chartAt ℂ a).source ∧ ∃ v : ℂ,
        ⟪coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ a).symm) ((chartAt ℂ a) q) v),
          x₀ - coordinateToEuclidean (Y q)⟫ ≠ 0)
    {S_disk : Set 𝔼} {r_iso : ℝ} (hr_iso : 0 < r_iso)
    (hS_closed : IsClosed S_disk) (hS_sub : S_disk ⊆ range (coordinateToEuclidean ∘ Y))
    (hInfEq : ∀ y ∈ closedBall x₀ R, infDist y S_disk < r_iso →
      (fun z => infDist z S_disk) =ᶠ[𝓝 y] (fun z => infDist z (range (coordinateToEuclidean ∘ Y))))
    (hMemEq : ∀ y ∈ closedBall x₀ R, infDist y S_disk < r_iso →
      ∀ᶠ z in 𝓝 y, z ∈ range (coordinateToEuclidean ∘ Y) ↔ z ∈ S_disk) :
    ∃ ℓ₀ > 0, ∀ ℓ, 0 < ℓ → ℓ < ℓ₀ → ∀ Ω : Set 𝔼, IsOpen Ω →
      Ω ⊆ ball x₀ R \ S_disk →
      IsOpen ((ball x₀ R \ S_disk) \ Ω) →
      IsTubeRegionBarrier S_disk Ω x₀ R (2 * ℓ) (tubeBarrier Ω S_disk x₀ R ℓ) := by
  let X : M → 𝔼 := coordinateToEuclidean ∘ Y
  have hXclosed : IsClosed (range X) := tube_surface_isClosed embedded
  obtain ⟨ℓ_base, hℓ_base, hbase_bar⟩ :=
    tube_transverse_region_barrier embedded regular minimal x₀ hR transverse
  obtain ⟨r_str, hr_str, k, hk0, hstrong⟩ :=
    tube_distance_strong_compact embedded regular minimal (isCompact_closedBall x₀ R)
  obtain ⟨ℓ_tr, hℓ_tr, -, htrans⟩ :=
    tube_sphere_transversal embedded regular x₀ hR transverse
  let ℓ₀ : ℝ := min ℓ_base (min (r_iso / 2) (min (r_str / 2) (min (R / 2)
    (min (1 / (4 * (k + 1))) ℓ_tr))))
  have hℓ₀_pos : 0 < ℓ₀ := lt_min hℓ_base (lt_min (half_pos hr_iso) (lt_min (half_pos hr_str)
    (lt_min (half_pos hR) (lt_min (by positivity) hℓ_tr))))
  refine ⟨ℓ₀, hℓ₀_pos, fun ℓ hℓ hℓlt Ω hΩ hsub clopen => ?_⟩
  have hℓ_base_lt : ℓ < ℓ_base := hℓlt.trans_le (min_le_left _ _)
  have h2ℓ_iso : 2 * ℓ < r_iso := by
    have := hℓlt.trans_le ((min_le_right _ _).trans (min_le_left _ _)); linarith
  have h2ℓ_str : 2 * ℓ < r_str := by
    have := hℓlt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    linarith
  have hℓR : ℓ < R / 2 := hℓlt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))))
  have hℓk : ℓ < 1 / (4 * (k + 1)) := hℓlt.trans_le ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _)))))
  have hℓ_tr_le : ℓ ≤ ℓ_tr := (hℓlt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))).le
  have hkℓ : k * ℓ ≤ 1 / 4 := by
    have h1 : ℓ * (4 * (k + 1)) < 1 := (lt_div_iff₀ (by positivity)).mp hℓk
    nlinarith
  -- Auxiliary `Ω' := Ω \ range X` inherits full smoothness from `tube_transverse_region_barrier`.
  let Ω' : Set 𝔼 := Ω \ range X
  have hΩ'_open : IsOpen Ω' := hΩ.sdiff hXclosed
  have hΩ'_sub : Ω' ⊆ ball x₀ R \ range X := fun y hy => ⟨(hsub hy.1).1, hy.2⟩
  have hΩ'_clopen : IsOpen ((ball x₀ R \ range X) \ Ω') := by
    have hEq : (ball x₀ R \ range X) \ Ω' = ((ball x₀ R \ S_disk) \ Ω) \ range X := by
      ext y; constructor
      · rintro ⟨⟨hyB, hyX⟩, hyNot⟩
        refine ⟨⟨⟨hyB, fun hyS => hyX (hS_sub hyS)⟩, fun hyΩ => hyNot ⟨hyΩ, hyX⟩⟩, hyX⟩
      · rintro ⟨⟨⟨hyB, -⟩, hyNotΩ⟩, hyX⟩
        exact ⟨⟨hyB, hyX⟩, fun h => hyNotΩ h.1⟩
    rw [hEq]
    exact clopen.sdiff hXclosed
  have hbar' := hbase_bar ℓ hℓ hℓ_base_lt Ω' hΩ'_open hΩ'_sub hΩ'_clopen
  -- Prove `ContDiff ℝ ∞ (tubeBarrier Ω S_disk x₀ R ℓ)` point-by-point.
  have hballSmooth := tubeBallFactor_contDiff x₀ R ℓ
  have houtside : ∀ y : 𝔼, R ≤ ‖y - x₀‖ → tubeBallFactor x₀ R ℓ y = 0 := fun y hy => by
    unfold tubeBallFactor tubeBallFunction
    apply tubeProfile_of_nonpos hℓ
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    nlinarith [norm_nonneg (y - x₀)]
  have hsm : ContDiff ℝ ∞ (tubeBarrier Ω S_disk x₀ R ℓ) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hA : R < ‖x - x₀‖
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      have hcn : Continuous (fun y : 𝔼 => ‖y - x₀‖) :=
        continuous_norm.comp (continuous_id.sub continuous_const)
      filter_upwards [hcn.continuousAt.eventually (lt_mem_nhds hA)] with y hy
      unfold tubeBarrier
      rw [houtside y hy.le, mul_zero]
    push Not at hA
    have hx_cb : x ∈ closedBall x₀ R := by rw [mem_closedBall, dist_eq_norm]; exact hA
    by_cases hNear : infDist x S_disk < r_iso
    · -- Near `S_disk ∩ closedBall x₀ R`, `tubeBarrier Ω S_disk =ᶠ tubeBarrier Ω' (range X)`.
      apply hbar'.contDiff.contDiffAt.congr_of_eventuallyEq
      filter_upwards [hInfEq x hx_cb hNear, hMemEq x hx_cb hNear] with y hyInf hyMem
      unfold tubeBarrier
      congr 1
      have hΩ_iff : y ∈ Ω ↔ y ∈ Ω' := by
        constructor
        · intro hyΩ; exact ⟨hyΩ, fun hyX => (hsub hyΩ).2 (hyMem.mp hyX)⟩
        · intro hyΩ'; exact hyΩ'.1
      by_cases hyΩ : y ∈ Ω
      · rw [tubeInnerFactor_of_mem hyΩ, tubeInnerFactor_of_mem (hΩ_iff.mp hyΩ), hyInf]
      · rw [tubeInnerFactor_of_not_mem hyΩ, tubeInnerFactor_of_not_mem (mt hΩ_iff.mpr hyΩ)]
    push Not at hNear
    -- Away from `S_disk` (`r_iso ≤ infDist x S_disk`, `2 * ℓ < r_iso`).
    by_cases hB : x ∈ closure Ω
    swap
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hB] with y hy
      unfold tubeBarrier
      rw [tubeInnerFactor_of_not_mem (fun h => hy (subset_closure h)), zero_mul]
    have hx_notS : x ∉ S_disk := by
      intro hxS
      have h0 : infDist x S_disk = 0 := infDist_zero_of_mem hxS
      linarith
    obtain ⟨ρ₁, hρ₁_pos, hρ₁⟩ := Metric.isOpen_iff.mp hS_closed.isOpen_compl x hx_notS
    have hcd : Continuous (fun y => infDist y S_disk) := continuous_infDist_pt S_disk
    have hgt_ℓ : ℓ < infDist x S_disk := by linarith
    have hinA : ball x ρ₁ ∩ ball x₀ R ⊆ ball x₀ R \ S_disk := fun y hy => ⟨hy.2, hρ₁ hy.1⟩
    have hmeets : (ball x ρ₁ ∩ ball x₀ R ∩ Ω).Nonempty := by
      obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.mp hB _ isOpen_ball (mem_ball_self hρ₁_pos)
      exact ⟨z, ⟨hz1, (hsub hz2).1⟩, hz2⟩
    have hinΩ : ball x ρ₁ ∩ ball x₀ R ⊆ Ω := by
      rcases tube_region_trichotomy hΩ clopen
          (((convex_ball x ρ₁).inter (convex_ball x₀ R)).isPreconnected) hinA with h | h
      · exact h
      · obtain ⟨z, hz⟩ := hmeets; rw [h] at hz; exact hz.elim
    apply hballSmooth.contDiffAt.congr_of_eventuallyEq
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hρ₁_pos),
      hcd.continuousAt.eventually (lt_mem_nhds hgt_ℓ)] with y hyB hyD
    unfold tubeBarrier
    by_cases hyBall : y ∈ ball x₀ R
    · rw [tubeInnerFactor_of_mem (hinΩ ⟨hyB, hyBall⟩), tubeProfile_of_ge hℓ hyD.le, one_mul]
    · rw [mem_ball, dist_eq_norm, not_lt] at hyBall
      rw [houtside y hyBall, mul_zero]
  -- Transfer `strongΩ` and `transversal` from `range X` to `S_disk` via `hInfEq`.
  have hstrongΩ : ∀ x ∈ Ω, 0 < infDist x S_disk → infDist x S_disk < 2 * ℓ →
      TubeDistanceRegularAt S_disk x ∧
        ∀ u : 𝔼, fderiv ℝ (fun y => infDist y S_disk) x u = 0 →
          fderiv ℝ (fderiv ℝ (fun y => infDist y S_disk)) x u u ≤ k * ‖u‖ ^ 2 := by
    intro x hxΩ hd0 hd2
    have hx_cb : x ∈ closedBall x₀ R := ball_subset_closedBall (hsub hxΩ).1
    have heq := hInfEq x hx_cb (hd2.trans h2ℓ_iso)
    have hval : infDist x S_disk = infDist x (range X) := heq.self_of_nhds
    obtain ⟨hregX, htanX⟩ := hstrong x hx_cb (hval ▸ hd0) (hval ▸ hd2.trans h2ℓ_str)
    refine ⟨cm1_tubeDistanceRegularAt_of_eventuallyEq heq hregX, fun u hu => ?_⟩
    rw [heq.fderiv_eq] at hu
    rw [cm1_fderiv2_eq_of_eventuallyEq heq]
    exact htanX u hu
  have htransΩ : ∀ x ∈ Ω, infDist x S_disk ≤ ℓ → R - ‖x - x₀‖ ≤ 2 * ℓ →
      fderiv ℝ (fun y => infDist y S_disk) x (x - x₀) < ‖x - x₀‖ := by
    intro x hxΩ hdℓ hsh
    have hx_ball : x ∈ ball x₀ R := (hsub hxΩ).1
    have hx_cb : x ∈ closedBall x₀ R := ball_subset_closedBall hx_ball
    have hd_iso : infDist x S_disk < r_iso := by linarith
    have heq := hInfEq x hx_cb hd_iso
    have hmem := (hMemEq x hx_cb hd_iso).self_of_nhds
    have hx_notX : x ∉ range X := fun h => (hsub hxΩ).2 (hmem.mp h)
    have hval : infDist x (range X) = infDist x S_disk := heq.self_of_nhds.symm
    have hxb : ‖x - x₀‖ ≤ R := by rw [← dist_eq_norm]; exact hx_cb
    rw [heq.fderiv_eq]
    exact htrans x hx_notX (by rw [hval]; exact hdℓ.trans hℓ_tr_le) hxb (by linarith)
  exact ⟨contMDiff_iff_contDiff.mpr hsm, hsm, tubeBarrier_nonneg, tubeBarrier_le_one,
    tubeBarrier_support hR hℓ, tubeBarrier_compact hR hℓ,
    fun x h0 h1 => (tubeBarrier_meanConvex_corner hℓ hℓR hΩ hk0 hkℓ hstrongΩ htransΩ h0 h1).1,
    fun x h0 h1 => (tubeBarrier_meanConvex_corner hℓ hℓR hΩ hk0 hkℓ hstrongΩ htransΩ h0 h1).2,
    tubeBarrier_flat hℓ hℓR hΩ clopen,
    fun x hx hd hb => tubeBarrier_core hℓ hℓR hx hd hb⟩

/-- **Automatic positive-side connected component `Ω ⊆ ball x₀ R \ S_disk`.**
Given `m₀ ∈ M` with `X m₀ ∈ ball x₀ R` and unit normal `n₀` (`TubeUnitNormalAt Y m₀ n₀`),
constructs the connected component `Ω` of `ball x₀ R \ S_disk` containing `X m₀ + s • n₀`
for all sufficiently small `s > 0`. -/
theorem cm1_disk_isolated_auto_side_component
    {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (embedded : IsClosedEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    {x₀ : 𝔼} {R : ℝ} {S_disk : Set 𝔼}
    (hS_closed : IsClosed S_disk) (hS_sub : S_disk ⊆ range (coordinateToEuclidean ∘ Y))
    {m₀ : M} (hm₀_ball : coordinateToEuclidean (Y m₀) ∈ ball x₀ R)
    {n₀ : 𝔼} (hn₀ : TubeUnitNormalAt Y m₀ n₀) :
    ∃ Ω : Set 𝔼, IsOpen Ω ∧ Ω ⊆ ball x₀ R \ S_disk ∧
      IsOpen ((ball x₀ R \ S_disk) \ Ω) ∧
      ∀ᶠ s in 𝓝[>] (0 : ℝ), coordinateToEuclidean (Y m₀) + s • n₀ ∈ Ω := by
  let X : M → 𝔼 := coordinateToEuclidean ∘ Y
  have hA_open : IsOpen (ball x₀ R \ S_disk) := isOpen_ball.sdiff hS_closed
  -- Local push-off distance from `range X`.
  obtain ⟨r₁, hr₁_pos, hpush⟩ := tube_pushoff_compact embedded regular (isCompact_singleton (x := m₀))
  have hm₀_dist : dist (X m₀) x₀ < R := hm₀_ball
  let r₂ : ℝ := min r₁ (R - dist (X m₀) x₀)
  have hr₂_pos : 0 < r₂ := lt_min hr₁_pos (sub_pos.mpr hm₀_dist)
  have hseg_in : ∀ s ∈ Ioo (0 : ℝ) r₂, X m₀ + s • n₀ ∈ ball x₀ R \ S_disk := by
    intro s hs
    have hs1 : |s| < r₁ := by rw [abs_of_pos hs.1]; exact hs.2.trans_le (min_le_left _ _)
    have hs2 : s < R - dist (X m₀) x₀ := hs.2.trans_le (min_le_right _ _)
    have hd_eq : infDist (X m₀ + s • n₀) (range X) = |s| :=
      (hpush m₀ (mem_singleton m₀) n₀ hn₀ s hs1).1
    refine ⟨?_, ?_⟩
    · rw [mem_ball]
      have htri := norm_add_le (X m₀ - x₀) (s • n₀)
      have he : ‖s • n₀‖ = s := by
        rw [norm_smul, hn₀.1, mul_one, Real.norm_eq_abs, abs_of_pos hs.1]
      rw [← add_sub_right_comm, he, ← dist_eq_norm, ← dist_eq_norm] at htri
      linarith
    · intro hmemS
      have h0 : infDist (X m₀ + s • n₀) (range X) = 0 := infDist_zero_of_mem (hS_sub hmemS)
      rw [hd_eq, abs_of_pos hs.1] at h0
      exact hs.1.ne' h0
  let s₀ : ℝ := r₂ / 2
  have hs₀_mem : s₀ ∈ Ioo (0 : ℝ) r₂ := ⟨half_pos hr₂_pos, half_lt_self hr₂_pos⟩
  let Ω : Set 𝔼 := connectedComponentIn (ball x₀ R \ S_disk) (X m₀ + s₀ • n₀)
  have hΩ_open : IsOpen Ω := hA_open.connectedComponentIn
  have hΩ_sub : Ω ⊆ ball x₀ R \ S_disk := connectedComponentIn_subset _ _
  have hclopen : IsOpen ((ball x₀ R \ S_disk) \ Ω) := by
    rw [isOpen_iff_mem_nhds]
    intro y ⟨hyA, hyNotΩ⟩
    have hcomp_open : IsOpen (connectedComponentIn (ball x₀ R \ S_disk) y) :=
      hA_open.connectedComponentIn
    have hsub_rest : connectedComponentIn (ball x₀ R \ S_disk) y ⊆ (ball x₀ R \ S_disk) \ Ω := by
      intro z hz
      refine ⟨connectedComponentIn_subset _ _ hz, fun hzΩ => hyNotΩ ?_⟩
      have h1 : connectedComponentIn (ball x₀ R \ S_disk) y =
          connectedComponentIn (ball x₀ R \ S_disk) z := connectedComponentIn_eq hz
      have h2 : Ω = connectedComponentIn (ball x₀ R \ S_disk) z := connectedComponentIn_eq hzΩ
      rw [h2, ← h1]
      exact mem_connectedComponentIn hyA
    exact Filter.mem_of_superset (hcomp_open.mem_nhds (mem_connectedComponentIn hyA)) hsub_rest
  have hseg_sub : (fun s : ℝ => X m₀ + s • n₀) '' Ioo 0 r₂ ⊆ Ω := by
    have hpre : IsPreconnected ((fun s : ℝ => X m₀ + s • n₀) '' Ioo 0 r₂) :=
      isPreconnected_Ioo.image _ (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
    refine hpre.subset_connectedComponentIn ⟨s₀, hs₀_mem, rfl⟩ ?_
    rintro _ ⟨s, hs, rfl⟩
    exact hseg_in s hs
  refine ⟨Ω, hΩ_open, hΩ_sub, hclopen, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hr₂_pos] with s hs
  exact hseg_sub ⟨s, hs, rfl⟩

/-! ## 4. Unconditional disk-isolated `T_I` push-off + `(P_side)` escape path -/

/-- **Unconditional disk-isolated `T_I` push-off disk + `(P_side)` escape path.**
Given a closed embedded regular minimal surface `(M, Y)`, a compact collar `(S_disk, r_iso)`
isolating a disk `U` inside `ball x₀ R` (`S_disk ∩ ball x₀ R = X '' U`), an open relatively
clopen `Ω ⊆ ball x₀ R \ S_disk`, and a smooth embedded push-off disk `(φ, n)` lying in `X '' U`
with `n` pointing into `Ω`: for every sufficiently small `0 < ℓ < ℓ₀`, produces an immersed F6
Morrey disk `Q` in `Ω ∩ ball x₀ R` (hence completely disjoint from `X '' U`, unaffected by any
extraneous components of `M \ U`) with `(barrierRegularLocus Q : Set ℂ) = ball 0 1`, together
with the `(P_side)` crossing point `c`, `JoinedIn` escape path `η`, and `param_disk_recov_escape`. -/
theorem cm1_disk_isolated_TI_pushoff_with_escape_path
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} (embedded : IsClosedEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {x₀ : 𝔼} {R : ℝ} (hR : 0 < R)
    (transverse : ∀ q : M, dist (coordinateToEuclidean (Y q)) x₀ = R → ∃ a : M,
      q ∈ (chartAt ℂ a).source ∧ ∃ v : ℂ,
        ⟪coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ a).symm) ((chartAt ℂ a) q) v),
          x₀ - coordinateToEuclidean (Y q)⟫ ≠ 0)
    {S_disk : Set 𝔼} {r_iso : ℝ} (hr_iso : 0 < r_iso)
    (hS_closed : IsClosed S_disk) (hS_sub : S_disk ⊆ range (coordinateToEuclidean ∘ Y))
    (hInfEq : ∀ y ∈ closedBall x₀ R, infDist y S_disk < r_iso →
      (fun z => infDist z S_disk) =ᶠ[𝓝 y] (fun z => infDist z (range (coordinateToEuclidean ∘ Y))))
    (hMemEq : ∀ y ∈ closedBall x₀ R, infDist y S_disk < r_iso →
      ∀ᶠ z in 𝓝 y, z ∈ range (coordinateToEuclidean ∘ Y) ↔ z ∈ S_disk)
    {Ω : Set 𝔼} (hΩ : IsOpen Ω) (hsub : Ω ⊆ ball x₀ R \ S_disk)
    (clopen : IsOpen ((ball x₀ R \ S_disk) \ Ω))
    {φ n : ℂ → 𝔼} (smoothφ : ContDiff ℝ ∞ φ) (smoothn : ContDiff ℝ ∞ n)
    (surface : ∀ z ∈ closedBall (0 : ℂ) 1, ∃ m : M, φ z = coordinateToEuclidean (Y m) ∧
      φ z ∈ S_disk ∧ TubeUnitNormalAt Y m (n z))
    (inside : ∀ z ∈ closedBall (0 : ℂ) 1, φ z ∈ ball x₀ R)
    (injective : InjOn φ (sphere (0 : ℂ) 1))
    (immersed : ∀ w ∈ sphere (0 : ℂ) 1, fderiv ℝ φ w (w * I) ≠ 0)
    (side : ∀ᶠ s in 𝓝[>] (0 : ℝ), φ 0 + s • n 0 ∈ Ω) :
    ∃ ℓ₀ > 0, ∀ ℓ, 0 < ℓ → ℓ < ℓ₀ →
      ∃ h : IsTubeRegionBarrier S_disk Ω x₀ R (6 * ℓ) (tubeBarrier Ω S_disk x₀ R (3 * ℓ)),
        ∃ γU : freeLoop h.positive, IsSmoothEmbeddedLoop (E := 𝔼) γU ∧
          (∀ t : ℝ, (γU (t : loopCircle) : 𝔼) = φ (circleMap 0 1 (2 * Real.pi * t)) +
            (3 * ℓ) • n (circleMap 0 1 (2 * Real.pi * t))) ∧
          (∀ θ, infDist (γU θ : 𝔼) S_disk = 3 * ℓ) ∧
          ∃ (q : C(closedDisk, h.positive)) (Q : ℂ → h.positive),
            IsMorreyDisk (canonicalPositiveDomainMetric (euclideanMetric (E := 𝔼)) h.smooth
              h.positive h.mem_positive) γU q ∧
            ∃ _ : SmoothDiskExtension (E := 𝔼) q Q,
              (∀ z ∈ closedBall (0 : ℂ) 1,
                tubeBarrier Ω S_disk x₀ R (3 * ℓ) (Q z) = 1) ∧
              (∀ z ∈ ball (0 : ℂ) 1, HarmonicAt (fun w => (Q w : 𝔼)) z) ∧
              (∀ z ∈ closedBall (0 : ℂ) 1, (Q z : 𝔼) ∈ Ω ∩ ball x₀ R) ∧
              (barrierRegularLocus Q : Set ℂ) = ball (0 : ℂ) 1 ∧
              let F : ℂ → Fin 3 → ℝ := fun z => surfaceCartesianEquiv (Q z : 𝔼)
              ∀ {g hf : (Fin 3 → ℝ) → ℝ}, Continuous g → Continuous hf →
                ∀ {Rplus : Set (Fin 3 → ℝ)}, IsOpen Rplus → (∀ x, g x ≤ 0 → x ∈ Rplus) →
                ∀ {t₀ t₁ : ℝ}, t₀ < t₁ → t₁ < t₀ + 1 →
                (∀ t ∈ Icc t₀ t₁, g (F (complexCircleTraversal t)) ≤ 0) →
                (∀ t ∈ Icc t₀ t₁, g (F (complexCircleTraversal t)) = 0 →
                  hf (F (complexCircleTraversal t)) ≠ 0) →
                (∀ t ∈ Icc t₁ (t₀ + 1), g (F (complexCircleTraversal t)) ≤ 0 →
                  hf (F (complexCircleTraversal t)) ≠ 0) →
                0 < hf (F (complexCircleTraversal t₁)) →
                hf (F (complexCircleTraversal t₀)) < 0 →
                ∀ {Near : Set ℂ} {r₀_II : ℝ},
                (∀ x ∈ Rplus, ‖spatialGraphProjection 0 1 x‖ ≤ r₀_II) →
                (∀ z ∈ sphere (0 : ℂ) 1, F z ∈ Rplus → z ∈ Near) →
                ∃ c ∈ ball (0 : ℂ) 1, g (F c) = 0 ∧ hf (F c) = 0 ∧
                  JoinedIn {z | z ∈ closedBall (0 : ℂ) 1 ∧ F z ∈ Rplus} c
                    (complexCircleTraversal t₁) ∧
                  param_disk_recov_escape F Near r₀_II c := by
  let X : M → 𝔼 := coordinateToEuclidean ∘ Y
  have hXclosed : IsClosed (range X) := tube_surface_isClosed embedded
  -- Barrier family on `S_disk`.
  obtain ⟨ℓ₁, hℓ₁_pos, hbar_fam⟩ :=
    cm1_disk_isolated_region_barrier embedded regular minimal hR transverse hr_iso
      hS_closed hS_sub hInfEq hMemEq
  -- Push-off disk properties via `Ω' := Ω \ range X` and `tube_pushoff_disk`.
  let Ω' : Set 𝔼 := Ω \ range X
  have hΩ'_open : IsOpen Ω' := hΩ.sdiff hXclosed
  have hΩ'_clopen : IsOpen ((ball x₀ R \ range X) \ Ω') := by
    have hEq : (ball x₀ R \ range X) \ Ω' = ((ball x₀ R \ S_disk) \ Ω) \ range X := by
      ext y; constructor
      · rintro ⟨⟨hyB, hyX⟩, hyNot⟩
        refine ⟨⟨⟨hyB, fun hyS => hyX (hS_sub hyS)⟩, fun hyΩ => hyNot ⟨hyΩ, hyX⟩⟩, hyX⟩
      · rintro ⟨⟨⟨hyB, -⟩, hyNotΩ⟩, hyX⟩
        exact ⟨⟨hyB, hyX⟩, fun h => hyNotΩ h.1⟩
    rw [hEq]
    exact clopen.sdiff hXclosed
  have hside' : ∀ᶠ s in 𝓝[>] (0 : ℝ), φ 0 + s • n 0 ∈ Ω' := by
    obtain ⟨m₀, hm₀, -, hn₀⟩ := surface 0 (by simp)
    obtain ⟨r_p, hr_p, hpush0⟩ := tube_pushoff_compact embedded regular (isCompact_singleton (x := m₀))
    filter_upwards [side, Ioo_mem_nhdsGT hr_p] with s hsΩ hs_pos
    refine ⟨hsΩ, fun hmemX => ?_⟩
    have hd := (hpush0 m₀ (mem_singleton m₀) (n 0) hn₀ s (by rw [abs_of_pos hs_pos.1]; exact hs_pos.2)).1
    rw [← hm₀] at hd
    have h0 : infDist (φ 0 + s • n 0) (range X) = 0 := infDist_zero_of_mem hmemX
    rw [hd, abs_of_pos hs_pos.1] at h0
    exact hs_pos.1.ne' h0
  obtain ⟨ℓ₂, hℓ₂_pos, hpush⟩ := tube_pushoff_disk embedded regular hΩ'_open hΩ'_clopen
    smoothφ smoothn (fun z hz => by obtain ⟨m, hm, -, hn⟩ := surface z hz; exact ⟨m, hm, hn⟩)
    inside injective immersed hside'
  obtain ⟨μ, hμ_pos, hmargin⟩ := tube_interior_avoid_pushoff_margin smoothφ.continuous
    (fun z hz => by rcases surface z hz with ⟨_, _, _, hn⟩; exact hn.1) inside
  obtain ⟨r₁, hr₁_pos, hdistRegX⟩ :=
    tube_distance_regular_compact embedded regular minimal (isCompact_closedBall x₀ R)
  obtain ⟨r₂, hr₂_pos, hdistRigX⟩ :=
    tube_interior_avoid_rigid_compact embedded regular minimal (isCompact_closedBall x₀ R)
  let r_reg : ℝ := min r_iso r₁
  let r_rig : ℝ := min r_iso r₂
  have hr_reg_pos : 0 < r_reg := lt_min hr_iso hr₁_pos
  have hr_rig_pos : 0 < r_rig := lt_min hr_iso hr₂_pos
  have hdistRegS : ∀ x ∈ closedBall x₀ R, 0 < infDist x S_disk → infDist x S_disk < r_reg →
      TubeDistanceRegularAt S_disk x := by
    intro x hx h0 hlt
    have heq := hInfEq x hx (hlt.trans_le (min_le_left _ _))
    have hval : infDist x S_disk = infDist x (range X) := heq.self_of_nhds
    exact cm1_tubeDistanceRegularAt_of_eventuallyEq heq
      (hdistRegX x hx (hval ▸ h0) (hval ▸ hlt.trans_le (min_le_right _ _)))
  have hdistRigS : ∀ x ∈ closedBall x₀ R, 0 < infDist x S_disk → infDist x S_disk < r_rig →
      tube_interior_avoid_rigid_at S_disk x := by
    intro x hx h0 hlt
    have heq := hInfEq x hx (hlt.trans_le (min_le_left _ _))
    have hval : infDist x S_disk = infDist x (range X) := heq.self_of_nhds
    exact cm1_tubeRigidAt_of_eventuallyEq heq
      (hdistRigX x hx (hval ▸ h0) (hval ▸ hlt.trans_le (min_le_right _ _)))
  let ℓ₀ : ℝ := min (ℓ₁ / 3) (min ℓ₂ (min μ (min (r_reg / 3) (r_rig / 3))))
  have hℓ₀_pos : 0 < ℓ₀ := lt_min (by positivity) (lt_min hℓ₂_pos (lt_min hμ_pos
    (lt_min (by positivity) (by positivity))))
  refine ⟨ℓ₀, hℓ₀_pos, fun ℓ hℓ hℓlt => ?_⟩
  have b₁ : 3 * ℓ < ℓ₁ := by
    have := hℓlt.trans_le (min_le_left _ _); linarith
  have b₂ : ℓ < ℓ₂ := hℓlt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have b₃ : ℓ < μ := hℓlt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
    (min_le_left _ _)))
  have b₄ : 3 * ℓ < r_reg := by
    have := hℓlt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))); linarith
  have b₅ : 3 * ℓ < r_rig := by
    have := hℓlt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))); linarith
  have L3 : 0 < 3 * ℓ := by linarith
  have h : IsTubeRegionBarrier S_disk Ω x₀ R (6 * ℓ) (tubeBarrier Ω S_disk x₀ R (3 * ℓ)) := by
    have h0 := hbar_fam (3 * ℓ) L3 b₁ Ω hΩ hsub clopen
    rwa [show (2 : ℝ) * (3 * ℓ) = 6 * ℓ by ring] at h0
  obtain ⟨hdisk, hinj, himm⟩ := hpush ℓ hℓ b₂
  -- Distance to `S_disk` on the pushed-off disk equals `3 * ℓ`.
  have hdiskS : ∀ z ∈ closedBall (0 : ℂ) 1,
      φ z + (3 * ℓ) • n z ∈ Ω ∧ infDist (φ z + (3 * ℓ) • n z) S_disk = 3 * ℓ := by
    intro z hz
    obtain ⟨hinΩ', hdX, -⟩ := hdisk z hz
    have hinΩ : φ z + (3 * ℓ) • n z ∈ Ω := hinΩ'.1
    rcases surface z hz with ⟨_, _, hφS, hn⟩
    have hdS_le : infDist (φ z + (3 * ℓ) • n z) S_disk ≤ 3 * ℓ := by
      have h1 := infDist_le_dist_of_mem hφS (x := φ z + (3 * ℓ) • n z)
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hn.1, mul_one,
        Real.norm_eq_abs, abs_of_pos L3] at h1
      exact h1
    have hdS_lt : infDist (φ z + (3 * ℓ) • n z) S_disk < r_iso :=
      hdS_le.trans_lt (b₄.trans_le (min_le_left _ _))
    have heq := (hInfEq _ (ball_subset_closedBall (hsub hinΩ).1) hdS_lt).self_of_nhds
    exact ⟨hinΩ, heq.trans hdX⟩
  have hcore : ∀ z ∈ closedBall (0 : ℂ) 1,
      tubeBarrier Ω S_disk x₀ R (3 * ℓ) (φ z + (3 * ℓ) • n z) = 1 ∧
        3 * ℓ < tubeBallFunction x₀ R (φ z + (3 * ℓ) • n z) := fun z hz =>
    tube_interior_avoid_pushoff_core hR L3 (hdiskS z hz).1 (hdiskS z hz).2
      (by have := hmargin ℓ hℓ b₃ z hz; linarith)
  have hinsideU : ∀ z ∈ closedBall (0 : ℂ) 1, φ z + (3 * ℓ) • n z ∈ h.positive := fun z hz => by
    show 0 < tubeBarrier Ω S_disk x₀ R (3 * ℓ) (φ z + (3 * ℓ) • n z)
    rw [(hcore z hz).1]
    exact one_pos
  obtain ⟨v, V, hext, hval, hloop⟩ := tube_disk_trace_loop (U := h.positive)
    (Φ := fun z => φ z + (3 * ℓ) • n z) (by fun_prop) hinsideU hinj himm
  have honBoundary (θ : loopCircle) :
      (diskTrace v θ : 𝔼) = φ (diskBoundary θ) + (3 * ℓ) • n (diskBoundary θ) :=
    hval (diskBoundary θ)
  have honCore : ∀ θ, tubeBarrier Ω S_disk x₀ R (3 * ℓ) (diskTrace v θ) = 1 := fun θ => by
    rw [honBoundary]; exact (hcore _ (diskBoundary θ).2).1
  have hloopDist : ∀ θ, infDist (diskTrace v θ : 𝔼) S_disk = 3 * ℓ := fun θ => by
    rw [honBoundary]; exact (hdiskS _ (diskBoundary θ).2).2
  obtain ⟨q, Q, hq, hQ, hcoreQ, hharmQ, hinΩB⟩ :=
    h.stable_disk (diskTrace v) hloop honCore hext rfl
  have hExcl : h.FalseBranchExclusion (diskTrace v) :=
    tube_ti_false_branch_core_boundary_exclusion h hℓ b₄ b₅ hdistRegS hdistRigS hloop hloopDist
  have hOss : h.OssermanGlue (diskTrace v) := h.ossermanGlue (diskTrace v)
  have hReg : (barrierRegularLocus Q : Set ℂ) = ball (0 : ℂ) 1 :=
    h.morrey_regular_locus_eq_ball (smooth_embedded_open_loop_nonconstant hloop) hq hQ hharmQ
      (hOss q Q hq hQ hcoreQ hharmQ) (hExcl q Q hq hQ hcoreQ hharmQ)
  have hcontF : ContinuousOn (fun z => surfaceCartesianEquiv (Q z : 𝔼)) (closedBall (0 : ℂ) 1) := by
    obtain ⟨_, O, _, subO, smoothQ⟩ := hQ
    have hcontQ : ContinuousOn (fun z => (Q z : 𝔼)) (closedBall (0 : ℂ) 1) :=
      ((contMDiff_subtype_val.comp_contMDiffOn smoothQ).continuousOn).mono subO
    exact surfaceCartesianEquiv.continuous.comp_continuousOn hcontQ
  refine ⟨h, diskTrace v, hloop, tube_trace_circleMap (Φ := fun z => φ z + (3 * ℓ) • n z) hval,
    hloopDist, q, Q, hq, hQ, hcoreQ, hharmQ, hinΩB, hReg, ?_⟩
  intro F g hf cg chf Rplus openR boxSub t₀ t₁ h01 h10 inL edgeL sideM up down Near r₀_II radR nearR
  exact spacer_pushed_loop_escape_path hcontF cg chf openR boxSub h01 h10 inL edgeL sideM
    up down radR nearR

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_disk_isolated_collar
#print axioms TwoAxisHelicoid.cm1_disk_isolated_region_barrier
#print axioms TwoAxisHelicoid.cm1_disk_isolated_auto_side_component
#print axioms TwoAxisHelicoid.cm1_disk_isolated_TI_pushoff_with_escape_path
