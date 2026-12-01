import TwoAxisHelicoid.TubeGreenDisk
import TwoAxisHelicoid.TopologicalSurfaceNormal
import TwoAxisHelicoid.HolomorphicCoverPullback
import TwoAxisHelicoid.MinimalManifoldComplexStructure
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Induced holomorphic disk coordinates, upgraded Green sub-disks, and loop-bounded smooth disks

Provides the smooth disk-parametrization infrastructure shared by `OtherHalfLemmaII11` (Node D6)
and `OtherHalfPropII13` (Node D5 / Theorem 1.4):

* `otherHalf_open_disk_induced_holomorphic_atlas`: any open subset `V` of a regular minimal
  surface (`RegularImmersionChart` + vanishing `coordinateMeanCurvature`) homeomorphic to `ℂ`
  carries a continuous transverse normal `N` and an induced complex analytic (`ω`) oriented
  isothermal atlas on `V`.
* `otherHalf_green_disk_conformal_chart`: for any compact `K ⊆ V`, builds an open sub-disk
  `W ⊆ V` containing `K`, a homeomorphism `F : W ≃ₜ ball (0:ℂ) 1`, a smooth regular immersion
  `Ψ : ℂ → Fin 3 → ℝ` on `ball (0:ℂ) 1` agreeing with `Y ∘ F.symm`, and a smooth `TubeUnitNormalAt`
  field `N : ℂ → 𝔼` on `ball (0:ℂ) 1`.
* `otherHalf_green_disk_immersed_data` and `otherHalf_closed_disk_green_immersed_data`: upgraded
  Green sub-disk data returning `InjOn φ (closedBall 0 1)`, `∀ z ∈ closedBall 0 1, Injective (fderiv ℝ φ z)`,
  and `∀ z ∈ closedBall 0 1, ‖n z‖ = 1 ∧ ∀ v, ⟪n z, fderiv ℝ φ z v⟫ = 0` (exact inputs for both
  `normal_coordinate_data` and `tube_pushoff_stable_disk_immersed`).
* `otherHalf_smooth_disk_from_embedded_loop`: extends any 1-periodic smooth embedded curve
  `c : ℝ → ball (0:ℂ) 1` to a globally smooth map `γ_disk : ℂ → ball (0:ℂ) 1` and composes with
  `(Ψ, N)` to produce `(φ, n)` ready for `tube_pushoff_stable_disk_immersed` with boundary
  `θ ↦ Ψ (c (θ / (2π)))`.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter Topology Function Metric InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace Manifold

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Induced holomorphic atlas and lifted charts on an open minimal disk -/

/-- Lift an `OpenPartialHomeomorph` on an open subset `V ⊆ M` back to `M`. -/
def otherHalfLiftOpenChart {M : Type*} [TopologicalSpace M] (V : TopologicalSpace.Opens M)
    (e : OpenPartialHomeomorph V ℂ) : OpenPartialHomeomorph M ℂ := by
  classical
  refine
    { toFun := fun m => if h : m ∈ V then e ⟨m, h⟩ else 0
      invFun := fun z => (e.symm z).1
      source := (Subtype.val : V → M) '' e.source
      target := e.target
      map_source' := ?_
      map_target' := ?_
      left_inv' := ?_
      right_inv' := ?_
      open_source := V.isOpen.isOpenMap_subtype_val _ e.open_source
      open_target := e.open_target
      continuousOn_toFun := ?_
      continuousOn_invFun := continuous_subtype_val.comp_continuousOn e.continuousOn_symm }
  · rintro m ⟨v, hv, rfl⟩
    simp only [v.2, ↓reduceDIte]
    exact e.map_source hv
  · intro z hz
    exact ⟨e.symm z, e.map_target hz, rfl⟩
  · rintro m ⟨v, hv, rfl⟩
    simp only [v.2, ↓reduceDIte]
    exact congrArg Subtype.val (e.left_inv hv)
  · intro z hz
    simp only [(e.symm z).2, ↓reduceDIte]
    exact e.right_inv hz
  · rw [continuousOn_iff_continuous_domRestrict]
    have hcont : Continuous (fun x : ((Subtype.val : V → M) '' e.source) =>
        e ⟨x.1, by obtain ⟨v, _, hv⟩ := x.2; exact hv ▸ v.2⟩) := by
      rw [continuous_iff_continuousAt]
      rintro ⟨m, v, hv, rfl⟩
      have h1 : ContinuousAt (fun x : ((Subtype.val : V → M) '' e.source) =>
          (⟨x.1, by obtain ⟨w, _, hw⟩ := x.2; exact hw ▸ w.2⟩ : V)) ⟨v.1, v, hv, rfl⟩ :=
        Continuous.continuousAt ((continuous_subtype_val.comp continuous_id).subtype_mk _)
      exact ContinuousAt.comp (g := e) (f := fun x : ((Subtype.val : V → M) '' e.source) =>
        (⟨x.1, by obtain ⟨w, _, hw⟩ := x.2; exact hw ▸ w.2⟩ : V)) (e.continuousAt hv) h1
    refine hcont.congr ?_
    rintro ⟨m, v, hv, rfl⟩
    change e v = if h : v.1 ∈ V then e ⟨v.1, h⟩ else 0
    simp only [v.2, ↓reduceDIte, Subtype.coe_eta]

theorem otherHalfLiftOpenChart_comp_symm {M : Type*} [TopologicalSpace M]
    (V : TopologicalSpace.Opens M) (e : OpenPartialHomeomorph V ℂ) (Y : M → Fin 3 → ℝ) :
    Y ∘ (otherHalfLiftOpenChart V e).symm = (fun v : V => Y v.1) ∘ e.symm := rfl

/-- Any open subset `V` of a regular minimal surface homeomorphic to `ℂ` admits a continuous
transverse normal `N` and an induced complex analytic (`ω`) oriented isothermal atlas on `V`. -/
theorem otherHalf_open_disk_induced_holomorphic_atlas {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ}
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {V : TopologicalSpace.Opens M} (T : V ≃ₜ ℂ) :
    ∃ N : V → Fin 3 → ℝ, Continuous N ∧
      ∃ S : ChartedSpace ℂ V, let _ := S
        IsManifold 𝓘(ℂ, ℂ) ω V ∧
        ∀ e ∈ atlas ℂ V, OrientedIsothermalChart (fun v : V => Y v.1) N e := by
  let F : V → Fin 3 → ℝ := fun v => Y v.1
  -- Ambient charts restricted to `V` are regular immersion charts with vanishing mean curvature.
  have hregV : ∀ x : V, RegularImmersionChart F (chartAt ℂ x) := by
    intro x u hu
    obtain ⟨h1, h2⟩ := tube_opens_chart_symm V x hu
    have heq : F ∘ (chartAt ℂ x).symm =ᶠ[𝓝 u] Y ∘ (chartAt ℂ (x : M)).symm := by
      filter_upwards [(chartAt ℂ x).open_target.mem_nhds hu] with w hw
      exact congrArg Y (tube_opens_chart_symm V x hw).1
    obtain ⟨hsm, hinj⟩ := regular (x : M) u h2
    exact ⟨hsm.congr_of_eventuallyEq heq, by rw [heq.fderiv_eq]; exact hinj⟩
  have hminV : ∀ x : V, coordinateMeanCurvature (F ∘ (chartAt ℂ x).symm) ((chartAt ℂ x) x) = 0 := by
    intro x
    have hx : (chartAt ℂ x) x ∈ (chartAt ℂ x).target := (chartAt ℂ x).map_source (mem_chart_source ℂ x)
    obtain ⟨h1, h2⟩ := tube_opens_chart_symm V x hx
    have heq : F ∘ (chartAt ℂ x).symm =ᶠ[𝓝 ((chartAt ℂ x) x)] Y ∘ (chartAt ℂ (x : M)).symm := by
      filter_upwards [(chartAt ℂ x).open_target.mem_nhds hx] with w hw
      exact congrArg Y (tube_opens_chart_symm V x hw).1
    rw [coordinateMeanCurvature_congr heq]
    have hval : (chartAt ℂ x) x = (chartAt ℂ (x : M)) (x : M) := by
      have hleft := (chartAt ℂ x).left_inv (mem_chart_source ℂ x)
      have hsub : ((chartAt ℂ x).symm ((chartAt ℂ x) x) : M) = (x : M) := congrArg Subtype.val hleft
      rw [h1] at hsub
      have := congrArg (chartAt ℂ (x : M)) hsub
      rwa [(chartAt ℂ (x : M)).right_inv h2] at this
    rw [hval]
    exact minimal (x : M)
  -- Positive-degree topological reference atlas from `T : V ≃ₜ ℂ`.
  have hd_pos : ∃ d : V → OpenPartialHomeomorph V ℂ, (∀ x, x ∈ (d x).source) ∧
      ∀ x y z, z ∈ (d x).source → z ∈ (d y).source → planeChartIndex (d x) (d y) z = 1 := by
    let _ : ChartedSpace ℂ V := holomorphicCoverAtlas T.isLocalHomeomorph
    have _ : IsManifold 𝓘(ℂ, ℂ) ω V := holomorphicCoverAtlas_isManifold T.isLocalHomeomorph
    exact ⟨chartAt ℂ, mem_chart_source ℂ, fun x y _ hx hy =>
      planeChartIndex_holomorphic
        (IsManifold.subset_maximalAtlas (chart_mem_atlas ℂ x))
        (IsManifold.subset_maximalAtlas (chart_mem_atlas ℂ y)) hx hy⟩
  obtain ⟨d, hd, hpos⟩ := hd_pos
  obtain ⟨N, hN, htrans⟩ :=
    surface_transverse_field_of_topological_atlas (chartAt ℂ) d (mem_chart_source ℂ) hd hregV hpos
  obtain ⟨S, hS, hcharts⟩ := minimal_surface_induced_complex_structure hN (fun x => by
    let e := chartAt ℂ x
    have hx : x ∈ e.source := mem_chart_source ℂ x
    obtain ⟨hc, hinj⟩ := hregV x _ (e.map_source hx)
    refine ⟨e, hx, hc.of_le (by norm_num), hinj, ?_, htrans x⟩
    filter_upwards [e.open_target.mem_nhds (e.map_source hx)] with y hy
    exact minimal_surface_chart_meanCurvature_zero hregV hminV (hregV x) hy)
  exact ⟨N, hN, S, hS, hcharts⟩

/-! ### 2. Conformal Green-disk chart and upgraded Green sub-disk data -/

/-- For any compact subset `K` of an open minimal disk `V` (`T : V ≃ₜ ℂ`), produces an open
sub-disk `W ⊆ V` containing `K`, a homeomorphism `F : W ≃ₜ ball (0:ℂ) 1`, a smooth regular
immersion `Ψ : ℂ → Fin 3 → ℝ` on `ball (0:ℂ) 1` parametrizing `W`, and a smooth unit normal
`N : ℂ → 𝔼` on `ball (0:ℂ) 1` satisfying `TubeUnitNormalAt`. -/
theorem otherHalf_green_disk_conformal_chart {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ} (embedded : Injective Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {V : TopologicalSpace.Opens M} (T : V ≃ₜ ℂ) {K : Set M} (hK : IsCompact K) (hKV : K ⊆ V) :
    ∃ (W : TopologicalSpace.Opens M) (F : W ≃ₜ ball (0:ℂ) 1) (Ψ : ℂ → Fin 3 → ℝ) (N : ℂ → 𝔼),
      K ⊆ (W : Set M) ∧ (W : Set M) ⊆ (V : Set M) ∧
      ContDiffOn ℝ ∞ Ψ (ball (0:ℂ) 1) ∧ ContDiffOn ℝ ∞ N (ball (0:ℂ) 1) ∧
      InjOn Ψ (ball (0:ℂ) 1) ∧
      (∀ w (hw : w ∈ ball (0:ℂ) 1),
        Ψ w = Y (F.symm ⟨w, hw⟩).1 ∧
        Injective (fderiv ℝ Ψ w) ∧
        ‖N w‖ = 1 ∧
        (∀ v : ℂ, ⟪N w, coordinateToEuclidean (fderiv ℝ Ψ w v)⟫ = 0) ∧
        TubeUnitNormalAt Y (F.symm ⟨w, hw⟩).1 (N w)) := by
  classical
  -- Induced complex structure on `V` where `Y ∘ Subtype.val` is an oriented isothermal immersion.
  obtain ⟨_, _, S, hS, hcharts⟩ := otherHalf_open_disk_induced_holomorphic_atlas regular minimal T
  let _ : ChartedSpace ℂ V := S
  let _ : IsManifold 𝓘(ℂ, ℂ) ω V := hS
  let YV : V → Fin 3 → ℝ := fun v => Y v.1
  have hregS : ∀ v : V, RegularImmersionChart YV (chartAt ℂ v) :=
    fun v => (hcharts _ (chart_mem_atlas ℂ v)).1
  -- Pick a marked ball `B_R = T_top⁻¹(ball 0 R) ⊆ ⊤ ⊆ V` covering `K`.
  let Vtop : TopologicalSpace.Opens V := ⊤
  let eTop : Vtop ≃ₜ V :=
    { toFun := fun v => v.1
      invFun := fun v => ⟨v, trivial⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_id.subtype_mk _ }
  let Ttop : Vtop ≃ₜ ℂ := eTop.trans T
  have KVc : IsCompact ((Subtype.val : V → M) ⁻¹' K) :=
    (IsInducing.subtypeVal.isCompact_preimage_iff (by rw [Subtype.range_coe]; exact hKV)).mpr hK
  obtain ⟨R₀, hR₀⟩ := (KVc.image T.continuous).isBounded.subset_ball (0:ℂ)
  let R : ℝ := max R₀ 1
  have Rpos : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  let D : TopologicalSpace.Opens Vtop := markedBallDomain Ttop R
  have hKD : ∀ k ∈ K, ∃ x : D, (((x : Vtop) : V) : M) = k := by
    intro k hk
    have kV : k ∈ (V : Set M) := hKV hk
    refine ⟨⟨⟨⟨k, kV⟩, trivial⟩, ?_⟩, rfl⟩
    show Ttop ⟨⟨k, kV⟩, trivial⟩ ∈ ball (0:ℂ) R
    exact ball_subset_ball (le_max_left _ _) (hR₀ ⟨⟨k, kV⟩, hk, rfl⟩)
  -- Green modulus & biholomorphism `f : D → ball 0 1`.
  obtain ⟨p, ρ, hρ⟩ := marked_disk_dirichlet_green Ttop Rpos
  obtain ⟨f, fhol, finj, frange, _⟩ :=
    disk_coordinate_from_green_modulus (markedBallPlaneHomeomorph Ttop Rpos) hρ
  have _ : Nonempty D := ⟨p⟩
  let ιV : D → V := fun x => ((x : Vtop) : V)
  let ι : D → M := fun x => (ιV x).1
  have ιinj : Injective ι :=
    Subtype.val_injective.comp (Subtype.val_injective.comp Subtype.val_injective)
  have fg : ∀ w ∈ ball (0:ℂ) 1, f (invFun f w) = w := fun w hw =>
    invFun_eq (by rw [← frange] at hw; exact hw)
  -- Open subset `W ⊆ M` corresponding to `D ⊆ Vtop ≃ V`.
  let W : TopologicalSpace.Opens M :=
    ⟨ι '' (univ : Set D), by
      have hEq : ι '' (univ : Set D) =
          (Subtype.val : V → M) '' ((Subtype.val : Vtop → V) '' (D : Set Vtop)) := by
        ext m
        constructor
        · rintro ⟨x, -, rfl⟩
          exact ⟨ιV x, ⟨(x : Vtop), x.2, rfl⟩, rfl⟩
        · rintro ⟨v, ⟨vt, hvt, rfl⟩, rfl⟩
          exact ⟨⟨vt, hvt⟩, mem_univ _, rfl⟩
      rw [hEq]
      exact V.isOpen.isOpenMap_subtype_val _ (Vtop.isOpen.isOpenMap_subtype_val _ D.isOpen)⟩
  have hW_mem : ∀ m : M, m ∈ W ↔ ∃ x : D, ι x = m := by
    intro m
    constructor
    · rintro ⟨x, -, rfl⟩; exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩; exact ⟨x, mem_univ _, rfl⟩
  have hKW : K ⊆ (W : Set M) := fun k hk => (hW_mem k).mpr (hKD k hk)
  have hWV : (W : Set M) ⊆ (V : Set M) := by
    rintro _ ⟨x, -, rfl⟩
    exact (ιV x).2
  -- Homeomorphism `eWD : W ≃ₜ D`.
  let toD : W → D := fun w => Classical.choose ((hW_mem w.1).mp w.2)
  have htoD_spec : ∀ w : W, ι (toD w) = w.1 := fun w =>
    Classical.choose_spec ((hW_mem w.1).mp w.2)
  have htoD_left : ∀ x : D, toD ⟨ι x, (hW_mem (ι x)).mpr ⟨x, rfl⟩⟩ = x := fun x =>
    ιinj (htoD_spec _)
  have htoD_cont : Continuous toD := by
    have h1 : Continuous (fun w : W => (⟨⟨w.1, hWV w.2⟩, trivial⟩ : Vtop)) :=
      (continuous_subtype_val.subtype_mk _).subtype_mk _
    have h2 : ∀ w : W, (toD w : Vtop) = ⟨⟨w.1, hWV w.2⟩, trivial⟩ := fun w =>
      Subtype.ext (Subtype.ext (htoD_spec w))
    exact Continuous.subtype_mk (h1.congr (fun w => (h2 w).symm)) _
  let eWD : W ≃ₜ D :=
    { toFun := toD
      invFun := fun x => ⟨ι x, (hW_mem (ι x)).mpr ⟨x, rfl⟩⟩
      left_inv := fun w => Subtype.ext (htoD_spec w)
      right_inv := htoD_left
      continuous_toFun := htoD_cont
      continuous_invFun :=
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _ }
  -- Local inverse regularity of `f` on `ball 0 1`, hence `f : D ≃ₜ ball 0 1`.
  have hf_open : ContinuousOn (invFun f) (ball (0:ℂ) 1) := by
    intro w hw
    let x := invFun f w
    have hfx : f x = w := fg w hw
    obtain ⟨g, ag, _, _, near⟩ := tube_univalent_local_inverse fhol finj x
    rw [hfx] at ag near
    have hev : invFun f =ᶠ[𝓝 w] fun y => (chartAt ℂ x).symm (g y) :=
      near.mono fun y hy => hy.2
    have hcont_symm : ContinuousAt (fun y => (chartAt ℂ x).symm (g y)) w := by
      have hg_mem : g w ∈ (chartAt ℂ x).target := (near.self_of_nhds).1
      exact ContinuousAt.comp (g := (chartAt ℂ x).symm) (f := g)
        ((chartAt ℂ x).continuousAt_symm hg_mem) ag.continuousAt
    exact (hcont_symm.congr hev.symm).continuousWithinAt
  let fHomeo : D ≃ₜ ball (0:ℂ) 1 :=
    { toFun := fun x => ⟨f x, by rw [← frange]; exact ⟨x, rfl⟩⟩
      invFun := fun w => invFun f w.1
      left_inv := fun x => leftInverse_invFun finj x
      right_inv := fun w => Subtype.ext (fg w.1 w.2)
      continuous_toFun := fhol.continuous.subtype_mk (fun x => by rw [← frange]; exact ⟨x, rfl⟩)
      continuous_invFun := by
        rw [continuous_iff_continuousAt]
        intro w
        exact ContinuousAt.comp (g := invFun f) (f := Subtype.val)
          (hf_open.continuousAt (isOpen_ball.mem_nhds w.2)) continuous_subtype_val.continuousAt }
  let F : W ≃ₜ ball (0:ℂ) 1 := eWD.trans fHomeo
  -- Parametrization `Ψ` and unit normal `N` on `ball 0 1`.
  let Ψ : ℂ → Fin 3 → ℝ := fun w => Y (ι (invFun f w))
  let N : ℂ → 𝔼 := fun w => euclideanUnitChartNormal Ψ w
  have hlocalΨ : ∀ w ∈ ball (0:ℂ) 1,
      ContDiffAt ℝ ∞ Ψ w ∧ Injective (fderiv ℝ Ψ w) ∧
      ∀ v : ℂ, ∃ u : ℂ,
        fderiv ℝ (YV ∘ (chartAt ℂ (ιV (invFun f w))).symm)
          (chartAt ℂ (ιV (invFun f w)) (ιV (invFun f w))) v = fderiv ℝ Ψ w u := by
    intro w hw
    let x : D := invFun f w
    have hfx : f x = w := fg w hw
    obtain ⟨g, ag, g0, dg0, near⟩ := tube_univalent_local_inverse fhol finj x
    rw [hfx] at ag g0 dg0 near
    have hat : chartAt ℂ x x ∈ (chartAt ℂ x).target :=
      (chartAt ℂ x).map_source (mem_chart_source ℂ x)
    obtain ⟨hsubV1, hsubV2⟩ := tube_opens2_chart_eventually YV x hat
    obtain ⟨hΨs, hΨi⟩ := hregS (ιV x) (chartAt ℂ x x) hsubV2
    have hDsm : ContDiffAt ℝ ∞ ((Y ∘ ι) ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) :=
      hΨs.congr_of_eventuallyEq hsubV1
    have hDinj : Injective (fderiv ℝ ((Y ∘ ι) ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)) := by
      change Injective (fderiv ℝ ((YV ∘ fun d : D => ((d : Vtop) : V)) ∘ (chartAt ℂ x).symm)
        (chartAt ℂ x x))
      rw [hsubV1.fderiv_eq]; exact hΨi
    have hval_eq : chartAt ℂ x x = chartAt ℂ (ιV x) (ιV x) := by
      obtain ⟨a1, b1⟩ := tube_opens_chart_symm D x hat
      obtain ⟨a2, _⟩ := tube_opens_chart_symm Vtop (x : Vtop) b1
      have hleft := congrArg (fun d : D => ((d : Vtop) : V)) ((chartAt ℂ x).left_inv (mem_chart_source ℂ x))
      change (((chartAt ℂ x).symm (chartAt ℂ x x) : Vtop) : V) = ιV x at hleft
      rw [a1, a2] at hleft
      have := congrArg (chartAt ℂ (ιV x)) hleft
      rwa [(chartAt ℂ (ιV x)).right_inv hsubV2] at this
    have eqΨ : Ψ =ᶠ[𝓝 w] ((Y ∘ ι) ∘ (chartAt ℂ x).symm) ∘ g := by
      filter_upwards [near] with y hy
      show Y (ι (invFun f y)) = Y (ι ((chartAt ℂ x).symm (g y)))
      rw [hy.2]
    have hgC : ContDiffAt ℝ ∞ g w := ag.contDiffAt.restrict_scalars ℝ
    have hfd : HasFDerivAt (((Y ∘ ι) ∘ (chartAt ℂ x).symm) ∘ g)
        ((fderiv ℝ ((Y ∘ ι) ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)).comp
          ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv g w)).restrictScalars ℝ)) w := by
      have h1 : HasFDerivAt ((Y ∘ ι) ∘ (chartAt ℂ x).symm)
          (fderiv ℝ ((Y ∘ ι) ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)) (g w) := by
        rw [g0]
        exact (hDsm.differentiableAt (by simp)).hasFDerivAt
      exact h1.comp w (ag.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
    have fdΨ : fderiv ℝ Ψ w =
        (fderiv ℝ ((Y ∘ ι) ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)).comp
          ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv g w)).restrictScalars ℝ) := by
      rw [eqΨ.fderiv_eq]; exact hfd.fderiv
    have happly : ∀ u : ℂ, fderiv ℝ Ψ w u =
        fderiv ℝ ((Y ∘ ι) ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) (u * deriv g w) := by
      intro u
      rw [fdΨ]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul]
    refine ⟨((by rw [g0]; exact hDsm : ContDiffAt ℝ ∞ _ (g w)).comp w hgC).congr_of_eventuallyEq eqΨ,
      ?_, ?_⟩
    · intro a b hab
      rw [happly, happly] at hab
      exact mul_right_cancel₀ dg0 (hDinj hab)
    · intro v
      refine ⟨v / deriv g w, ?_⟩
      rw [happly, div_mul_cancel₀ v dg0, ← hval_eq]
      exact (congrArg (fun L : ℂ →L[ℝ] (Fin 3 → ℝ) => L v) (hsubV1.fderiv_eq (𝕜 := ℝ))).symm
  refine ⟨W, F, Ψ, N, hKW, hWV,
    fun w hw => (hlocalΨ w hw).1.contDiffWithinAt,
    fun w hw => (tube_unit_normal_contDiffAt (hlocalΨ w hw).1 (hlocalΨ w hw).2.1).contDiffWithinAt,
    ?_, ?_⟩
  · intro w₁ hw₁ w₂ hw₂ hEq
    have hD := ιinj (embedded hEq)
    rw [← fg w₁ hw₁, ← fg w₂ hw₂]
    exact congrArg f hD
  · intro w hw
    obtain ⟨_, hinj, htang⟩ := hlocalΨ w hw
    refine ⟨rfl, hinj, euclideanUnitChartNormal_unit hinj,
      fun v => tube_unit_normal_tangent hinj v, ?_⟩
    let xV : V := ιV (invFun f w)
    let eM : OpenPartialHomeomorph M ℂ := otherHalfLiftOpenChart V (chartAt ℂ xV)
    have heM_reg : RegularImmersionChart Y eM := by
      intro u hu
      exact hregS xV u hu
    have heM_src : (F.symm ⟨w, hw⟩).1 ∈ eM.source :=
      ⟨xV, mem_chart_source ℂ xV, rfl⟩
    have heM_val : eM (F.symm ⟨w, hw⟩).1 = chartAt ℂ xV xV := by
      change (if h : xV.1 ∈ V then chartAt ℂ xV ⟨xV.1, h⟩ else 0) = chartAt ℂ xV xV
      simp [xV.2]
    refine ⟨euclideanUnitChartNormal_unit hinj, eM, heM_reg, heM_src, ?_⟩
    intro v
    rw [tube_chart_position_fderiv heM_reg (eM.map_source heM_src), heM_val]
    obtain ⟨u, hu⟩ := htang v
    change ⟪euclideanUnitChartNormal Ψ w,
      coordinateToEuclidean (fderiv ℝ (YV ∘ (chartAt ℂ xV).symm) (chartAt ℂ xV xV) v)⟫ = 0
    rw [hu]
    exact tube_unit_normal_tangent hinj u

/-- **Upgraded Green sub-disk data** on any open minimal disk `V` (`T : V ≃ₜ ℂ`): returns globally
smooth `(φ, n)` covering compact `K ⊆ V` inside `ball (0:ℂ) 1`, with injectivity, immersion, and
unit-normal orthogonality on the entire closed unit disk `closedBall (0:ℂ) 1`. -/
theorem otherHalf_green_disk_immersed_data {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ} (embedded : Injective Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {V : TopologicalSpace.Opens M} (T : V ≃ₜ ℂ) {K : Set M} (hK : IsCompact K) (hKV : K ⊆ V) :
    ∃ φ n : ℂ → 𝔼, ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ n ∧
      (∀ z ∈ closedBall (0:ℂ) 1, ∃ m ∈ (V : Set M),
        φ z = coordinateToEuclidean (Y m) ∧ TubeUnitNormalAt Y m (n z)) ∧
      InjOn φ (closedBall (0:ℂ) 1) ∧
      (∀ z ∈ closedBall (0:ℂ) 1, Injective (fderiv ℝ φ z)) ∧
      (∀ z ∈ closedBall (0:ℂ) 1, ‖n z‖ = 1 ∧ ∀ v : ℂ, ⟪n z, fderiv ℝ φ z v⟫ = 0) ∧
      (∀ w ∈ sphere (0:ℂ) 1, fderiv ℝ φ w (w * I) ≠ 0) ∧
      (∀ k ∈ K, ∃ z ∈ ball (0:ℂ) 1, φ z = coordinateToEuclidean (Y k)) ∧
      (∀ w ∈ sphere (0:ℂ) 1, ∀ k ∈ K, φ w ≠ coordinateToEuclidean (Y k)) := by
  obtain ⟨W, F, Ψ, N, hKW, hWV, hΨsm, hNsm, hΨinj, hΨprop⟩ :=
    otherHalf_green_disk_conformal_chart embedded regular minimal T hK hKV
  -- Compact image of `K` in `ball (0:ℂ) 1`.
  have hKWc : IsCompact ((Subtype.val : W → M) ⁻¹' K) :=
    (IsInducing.subtypeVal.isCompact_preimage_iff (by rw [Subtype.range_coe]; exact hKW)).mpr hK
  let fK : Set ℂ := (Subtype.val : ball (0:ℂ) 1 → ℂ) '' (F '' ((Subtype.val : W → M) ⁻¹' K))
  have hfK_comp : IsCompact fK :=
    (hKWc.image F.continuous).image continuous_subtype_val
  have hfK_sub : fK ⊆ ball (0:ℂ) 1 := by
    rintro _ ⟨w, -, rfl⟩
    exact w.2
  obtain ⟨s, hs1, hsK⟩ := exists_lt_subset_ball hfK_comp.isClosed hfK_sub
  let σ : ℝ := (1 + max s 0) / 2
  have hσ_pos : 0 < σ := by dsimp [σ]; linarith [le_max_right s 0]
  have hσ_lt : σ < 1 := by dsimp [σ]; linarith [max_lt hs1 one_pos]
  have hsσ : max s 0 < σ := by dsimp [σ]; linarith [max_lt hs1 one_pos]
  have hσ_ne : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ_pos.ne'
  have hnormσ : ‖(σ : ℂ)‖ = σ := by rw [Complex.norm_real, Real.norm_of_nonneg hσ_pos.le]
  have hrad : 1 < 1 / σ := one_lt_one_div hσ_pos hσ_lt
  have hmem : ∀ z ∈ ball (0:ℂ) (1 / σ), (σ : ℂ) * z ∈ ball (0:ℂ) 1 := by
    intro z hz
    rw [mem_ball_zero_iff, norm_mul, hnormσ]
    rw [mem_ball_zero_iff, lt_div_iff₀ hσ_pos] at hz
    linarith
  -- Cutoff on `ball (0:ℂ) (1/σ)` equal to `1` on `closedBall (0:ℂ) ((1 + 1/σ)/2)`.
  obtain ⟨χ, hχs, hχone, hχsupp, _⟩ := DifferentialGeometry.Analysis.exists_bump_one_on
    (isCompact_closedBall (0:ℂ) ((1 + 1 / σ) / 2)) isOpen_ball
    (closedBall_subset_ball (show (1 + 1 / σ) / 2 < 1 / σ by linarith))
  have hscale : ContDiff ℝ ∞ (fun z : ℂ => (σ : ℂ) * z) :=
    contDiff_const.mul contDiff_id
  have hφ0_sm : ContDiffOn ℝ ∞ (fun z : ℂ => coordinateToEuclidean (Ψ ((σ : ℂ) * z)))
      (ball (0:ℂ) (1 / σ)) := fun z hz =>
    (coordinateToEuclidean.contDiff.contDiffAt.comp z
      ((hΨsm.contDiffAt (isOpen_ball.mem_nhds (hmem z hz))).comp z hscale.contDiffAt)).contDiffWithinAt
  have hn0_sm : ContDiffOn ℝ ∞ (fun z : ℂ => N ((σ : ℂ) * z)) (ball (0:ℂ) (1 / σ)) := fun z hz =>
    ((hNsm.contDiffAt (isOpen_ball.mem_nhds (hmem z hz))).comp z hscale.contDiffAt).contDiffWithinAt
  let φ : ℂ → 𝔼 := fun z => χ z • coordinateToEuclidean (Ψ ((σ : ℂ) * z))
  let n : ℂ → 𝔼 := fun z => χ z • N ((σ : ℂ) * z)
  have hφ_sm : ContDiff ℝ ∞ φ :=
    DifferentialGeometry.Analysis.contDiff_cutoff_smul isOpen_ball hχs hχsupp hφ0_sm
  have hn_sm : ContDiff ℝ ∞ n :=
    DifferentialGeometry.Analysis.contDiff_cutoff_smul isOpen_ball hχs hχsupp hn0_sm
  have hinner : ∀ z ∈ closedBall (0:ℂ) 1,
      z ∈ ball (0:ℂ) ((1 + 1 / σ) / 2) ∧ z ∈ ball (0:ℂ) (1 / σ) := by
    intro z hz
    rw [mem_closedBall_zero_iff] at hz
    exact ⟨by rw [mem_ball_zero_iff]; linarith, by rw [mem_ball_zero_iff]; linarith⟩
  have hnearφ : ∀ z ∈ closedBall (0:ℂ) 1,
      φ =ᶠ[𝓝 z] fun w => coordinateToEuclidean (Ψ ((σ : ℂ) * w)) := by
    intro z hz
    filter_upwards [isOpen_ball.mem_nhds (hinner z hz).1] with w hw
    show χ w • coordinateToEuclidean (Ψ ((σ : ℂ) * w)) = _
    rw [hχone (ball_subset_closedBall hw), Pi.one_apply, one_smul]
  have hvalφ : ∀ z ∈ closedBall (0:ℂ) 1, φ z = coordinateToEuclidean (Ψ ((σ : ℂ) * z)) :=
    fun z hz => (hnearφ z hz).self_of_nhds
  have hvaln : ∀ z ∈ closedBall (0:ℂ) 1, n z = N ((σ : ℂ) * z) := by
    intro z hz
    show χ z • N ((σ : ℂ) * z) = _
    rw [hχone (ball_subset_closedBall (hinner z hz).1), Pi.one_apply, one_smul]
  have hfderivφ : ∀ z ∈ closedBall (0:ℂ) 1, ∀ v : ℂ,
      fderiv ℝ φ z v = coordinateToEuclidean (fderiv ℝ Ψ ((σ : ℂ) * z) ((σ : ℂ) * v)) := by
    intro z hz v
    have hΨd : DifferentiableAt ℝ Ψ ((σ : ℂ) * z) :=
      (hΨsm.contDiffAt (isOpen_ball.mem_nhds (hmem z (hinner z hz).2))).differentiableAt (by simp)
    have hmul : HasFDerivAt (fun w : ℂ => (σ : ℂ) * w)
        ((ContinuousLinearMap.toSpanSingleton ℂ (σ : ℂ)).restrictScalars ℝ) z := by
      simpa only [mul_one, id_eq] using ((hasDerivAt_id z).const_mul (σ : ℂ)).hasFDerivAt.restrictScalars ℝ
    have hcomp : HasFDerivAt (fun w : ℂ => coordinateToEuclidean (Ψ ((σ : ℂ) * w)))
        ((coordinateToEuclidean.toContinuousLinearMap.comp (fderiv ℝ Ψ ((σ : ℂ) * z))).comp
          ((ContinuousLinearMap.toSpanSingleton ℂ (σ : ℂ)).restrictScalars ℝ)) z :=
      (coordinateToEuclidean.hasFDerivAt.comp ((σ : ℂ) * z) hΨd.hasFDerivAt).comp z hmul
    rw [(hnearφ z hz).fderiv_eq, hcomp.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm]
    rfl
  have hinj_cl : InjOn φ (closedBall (0:ℂ) 1) := by
    intro z₁ hz₁ z₂ hz₂ hEq
    rw [hvalφ z₁ hz₁, hvalφ z₂ hz₂] at hEq
    have hΨeq := hΨinj (hmem z₁ (hinner z₁ hz₁).2) (hmem z₂ (hinner z₂ hz₂).2)
      (tube_coordinate_injective hEq)
    exact mul_left_cancel₀ hσ_ne hΨeq
  have hcover : ∀ k ∈ K, ∃ z ∈ ball (0:ℂ) 1, φ z = coordinateToEuclidean (Y k) := by
    intro k hk
    let wk : W := ⟨k, hKW hk⟩
    have hFw : (F wk).1 ∈ ball (0:ℂ) s :=
      hsK ⟨F wk, ⟨wk, hk, rfl⟩, rfl⟩
    let z : ℂ := (F wk).1 / (σ : ℂ)
    have hz_ball : z ∈ ball (0:ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_div, hnormσ, div_lt_one hσ_pos]
      have := mem_ball_zero_iff.mp hFw
      linarith [le_max_left s 0]
    refine ⟨z, hz_ball, ?_⟩
    rw [hvalφ z (ball_subset_closedBall hz_ball)]
    have hσz : (σ : ℂ) * z = (F wk).1 := mul_div_cancel₀ _ hσ_ne
    rw [hσz, (hΨprop (F wk).1 (F wk).2).1]
    simp only [Subtype.coe_eta, Homeomorph.symm_apply_apply]
    rfl
  refine ⟨φ, n, hφ_sm, hn_sm, ?_, hinj_cl, ?_, ?_, ?_, hcover, ?_⟩
  · intro z hz
    have hw := hmem z (hinner z hz).2
    obtain ⟨hΨy, _, _, _, hNtub⟩ := hΨprop _ hw
    refine ⟨(F.symm ⟨(σ : ℂ) * z, hw⟩).1, hWV (F.symm ⟨(σ : ℂ) * z, hw⟩).2, ?_, ?_⟩
    · rw [hvalφ z hz, hΨy]
    · rw [hvaln z hz]; exact hNtub
  · intro z hz v₁ v₂ hv
    rw [hfderivφ z hz v₁, hfderivφ z hz v₂] at hv
    have hΨi := (hΨprop _ (hmem z (hinner z hz).2)).2.1
    exact mul_left_cancel₀ hσ_ne (hΨi (tube_coordinate_injective hv))
  · intro z hz
    obtain ⟨_, _, hN1, hNort, _⟩ := hΨprop _ (hmem z (hinner z hz).2)
    rw [hvaln z hz]
    refine ⟨hN1, fun v => ?_⟩
    rw [hfderivφ z hz v]
    exact hNort ((σ : ℂ) * v)
  · intro w hw h0
    have hinj := (hΨprop _ (hmem w (hinner w (sphere_subset_closedBall hw)).2)).2.1
    rw [hfderivφ w (sphere_subset_closedBall hw) (w * I)] at h0
    have h1 : (σ : ℂ) * (w * I) = 0 :=
      hinj ((tube_coordinate_injective (h0.trans (map_zero _).symm)).trans (map_zero _).symm)
    have hw0 : w ≠ 0 := by rintro rfl; simp at hw
    exact mul_ne_zero hσ_ne (mul_ne_zero hw0 I_ne_zero) h1
  · intro w hw k hk hEq
    obtain ⟨z, hz_ball, hz_eq⟩ := hcover k hk
    have hwz : w = z := hinj_cl (sphere_subset_closedBall hw) (ball_subset_closedBall hz_ball)
      (hEq.trans hz_eq.symm)
    rw [hwz] at hw
    have h1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hw
    have h2 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz_ball
    linarith

/-- Specialization of `otherHalf_green_disk_immersed_data` to a closed topological minimal disk
`D : closedBall (0:ℂ) 1 ≃ₜ closure V` (as produced by `thin_slab_transverse_subball_closed_disk_generic`). -/
theorem otherHalf_closed_disk_green_immersed_data {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ} (embedded : Injective Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {V : TopologicalSpace.Opens M}
    (D : closedBall (0:ℂ) 1 ≃ₜ closure (V : Set M))
    (interior : ∀ z : closedBall (0:ℂ) 1, z.1 ∈ ball (0:ℂ) 1 ↔ (D z).1 ∈ (V : Set M))
    {K : Set M} (hK : IsCompact K) (hKV : K ⊆ V) :
    ∃ φ n : ℂ → 𝔼, ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ n ∧
      (∀ z ∈ closedBall (0:ℂ) 1, ∃ m ∈ (V : Set M),
        φ z = coordinateToEuclidean (Y m) ∧ TubeUnitNormalAt Y m (n z)) ∧
      InjOn φ (closedBall (0:ℂ) 1) ∧
      (∀ z ∈ closedBall (0:ℂ) 1, Injective (fderiv ℝ φ z)) ∧
      (∀ z ∈ closedBall (0:ℂ) 1, ‖n z‖ = 1 ∧ ∀ v : ℂ, ⟪n z, fderiv ℝ φ z v⟫ = 0) ∧
      (∀ w ∈ sphere (0:ℂ) 1, fderiv ℝ φ w (w * I) ≠ 0) ∧
      (∀ k ∈ K, ∃ z ∈ ball (0:ℂ) 1, φ z = coordinateToEuclidean (Y k)) ∧
      (∀ w ∈ sphere (0:ℂ) 1, ∀ k ∈ K, φ w ≠ coordinateToEuclidean (Y k)) := by
  obtain ⟨T⟩ := tube_disk_homeomorph_plane D interior
  exact otherHalf_green_disk_immersed_data embedded regular minimal T hK hKV

/-! ### 3. Smooth disk extension of a 1-periodic smooth embedded loop in `ball (0:ℂ) 1` -/

/-- `Complex.arg` is `C^∞` on `Complex.slitPlane`. -/
theorem otherHalf_arg_contDiffAt_slitPlane {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ Complex.arg w := by
  have hdiff : DifferentiableOn ℂ Complex.log Complex.slitPlane :=
    fun z hz => (Complex.hasDerivAt_log hz).differentiableAt.differentiableWithinAt
  have hlog_sm : ContDiffOn ℂ ∞ Complex.log Complex.slitPlane :=
    hdiff.contDiffOn Complex.isOpen_slitPlane
  have hlog_at : ContDiffAt ℝ ∞ Complex.log w :=
    (hlog_sm.contDiffAt (Complex.isOpen_slitPlane.mem_nhds hw)).restrict_scalars ℝ
  have harg_eq : Complex.arg = fun z => Complex.imCLM (Complex.log z) := by
    funext z
    exact (Complex.log_im z).symm
  rw [harg_eq]
  exact Complex.imCLM.contDiff.contDiffAt.comp w hlog_at

/-- For any 1-periodic smooth embedded loop `c : ℝ → ball (0:ℂ) 1`, radial shrinking with a
smooth bump produces a globally `C^∞` map `γ : ℂ → ball (0:ℂ) 1` agreeing with `c (arg z / 2π)`
near `sphere (0:ℂ) 1`, with nonvanishing boundary tangent `fderiv ℝ γ w (w * I) ≠ 0`. -/
theorem otherHalf_smooth_disk_extension_of_loop {c : ℝ → ℂ}
    (hc_sm : ContDiff ℝ ∞ c)
    (hc_per : ∀ t, c (t + 1) = c t)
    (hc_ball : ∀ t, c t ∈ ball (0:ℂ) 1)
    (hc_inj : InjOn c (Ico 0 1))
    (hc_imm : ∀ t, deriv c t ≠ 0) :
    ∃ γ : ℂ → ℂ, ContDiff ℝ ∞ γ ∧
      (∀ z : ℂ, γ z ∈ ball (0:ℂ) 1) ∧
      (∀ θ : ℝ, γ (Complex.exp ((θ : ℂ) * I)) = c (θ / (2 * Real.pi))) ∧
      InjOn γ (sphere (0:ℂ) 1) ∧
      ∀ w ∈ sphere (0:ℂ) 1, fderiv ℝ γ w (w * I) ≠ 0 := by
  -- 1-periodicity iterated to arbitrary integer shifts.
  have hc_int : ∀ (t : ℝ) (k : ℤ), c (t + k) = c t := by
    intro t k
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have : t + ((n + 1 : ℤ) : ℝ) = (t + ((n : ℤ) : ℝ)) + 1 := by push_cast; ring
      rw [this, hc_per, ih]
    | pred n ih =>
      have : t + ((-n - 1 : ℤ) : ℝ) + 1 = t + ((-n : ℤ) : ℝ) := by push_cast; ring
      rw [← hc_per, this, ih]
  -- Smooth bump `χ₀ = 1` on `closedBall 0 (1/2)`, `0` outside `ball 0 (3/4)`; set `χ = 1 - χ₀`.
  obtain ⟨χ₀, hχ₀s, hχ₀one, hχ₀supp, hχ₀range⟩ := DifferentialGeometry.Analysis.exists_bump_one_on
    (isCompact_closedBall (0:ℂ) (1 / 2)) isOpen_ball
    (closedBall_subset_ball (show (1 : ℝ) / 2 < 3 / 4 by norm_num))
  let χ : ℂ → ℝ := fun z => 1 - χ₀ z
  have hχs : ContDiff ℝ ∞ χ := contDiff_const.sub hχ₀s
  have hχ_bounds : ∀ z : ℂ, 0 ≤ χ z ∧ χ z ≤ 1 := fun z => by
    have h := hχ₀range ⟨z, rfl⟩
    exact ⟨by dsimp [χ]; linarith [h.2], by dsimp [χ]; linarith [h.1]⟩
  have hχ_zero : ∀ z ∈ ball (0:ℂ) (1 / 2), χ z = 0 := fun z hz => by
    dsimp [χ]; rw [hχ₀one (ball_subset_closedBall hz), Pi.one_apply, sub_self]
  have hχ_one : ∀ z : ℂ, 3 / 4 < ‖z‖ → χ z = 1 := fun z hz => by
    have hnot : z ∉ tsupport χ₀ := fun h => by
      have := mem_ball_zero_iff.mp (hχ₀supp h)
      linarith
    dsimp [χ]; rw [image_eq_zero_of_notMem_tsupport hnot, sub_zero]
  let g : ℂ → ℂ := fun z => c (Complex.arg z / (2 * Real.pi))
  let γ : ℂ → ℂ := fun z => χ z • g z
  -- Helper: near any `z₀ ≠ 0`, `g` agrees locally with `c (θ₀ / (2π) + arg (z * exp(-θ₀ I)) / (2π))`.
  have hg_local : ∀ z₀ : ℂ, z₀ ≠ 0 →
      g =ᶠ[𝓝 z₀] fun z =>
        c ((Complex.arg z₀ + Complex.arg (z * Complex.exp (-(Complex.arg z₀ : ℂ) * I))) /
          (2 * Real.pi)) := by
    intro z₀ hz₀
    filter_upwards [isOpen_ne.mem_nhds hz₀] with z hz
    set θ₀ := Complex.arg z₀
    set w := z * Complex.exp (-(θ₀ : ℂ) * I)
    have hneg : -(θ₀ : ℂ) * I = ((-θ₀ : ℝ) : ℂ) * I := by push_cast; ring
    have hw_norm : ‖w‖ = ‖z‖ := by
      simp only [w, hneg, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hexp : Complex.exp ((Complex.arg z : ℂ) * I) =
        Complex.exp (((θ₀ + Complex.arg w : ℝ) : ℂ) * I) := by
      have hz_nz : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
      apply mul_left_cancel₀ hz_nz
      rw [Complex.norm_mul_exp_arg_mul_I]
      have hmul : ((θ₀ + Complex.arg w : ℝ) : ℂ) * I =
          (θ₀ : ℂ) * I + (Complex.arg w : ℂ) * I := by push_cast; ring
      rw [hmul, Complex.exp_add, mul_left_comm, ← hw_norm, Complex.norm_mul_exp_arg_mul_I]
      simp only [w]
      rw [mul_left_comm, ← Complex.exp_add]
      have h0 : (θ₀ : ℂ) * I + -(θ₀ : ℂ) * I = 0 := by ring
      rw [h0, Complex.exp_zero, mul_one]
    rw [Complex.exp_eq_exp_iff_exists_int] at hexp
    obtain ⟨k, hk⟩ := hexp
    have hI : ((Complex.arg z : ℂ) - ((θ₀ + Complex.arg w : ℝ) : ℂ)) * I =
        (k : ℂ) * (2 * Real.pi * I) := by linear_combination hk
    have hcancel : (Complex.arg z : ℂ) - ((θ₀ + Complex.arg w : ℝ) : ℂ) =
        (k : ℂ) * (2 * Real.pi) := by
      apply mul_right_cancel₀ Complex.I_ne_zero
      simpa [mul_assoc] using hI
    have hre := congrArg Complex.re hcancel
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.intCast_re,
      Complex.ofReal_im, Complex.intCast_im, mul_zero, sub_zero, Complex.re_ofNat] at hre
    have hdiv : Complex.arg z / (2 * Real.pi) =
        (θ₀ + Complex.arg w) / (2 * Real.pi) + (k : ℝ) := by
      have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      field_simp [hpi]
      linarith
    show c (Complex.arg z / (2 * Real.pi)) = c ((θ₀ + Complex.arg w) / (2 * Real.pi))
    rw [hdiv, hc_int]
  have hg_sm : ∀ z₀ : ℂ, z₀ ≠ 0 → ContDiffAt ℝ ∞ g z₀ := by
    intro z₀ hz₀
    set θ₀ := Complex.arg z₀
    have hrot_val : z₀ * Complex.exp (-(θ₀ : ℂ) * I) = (‖z₀‖ : ℂ) := by
      have h1 := Complex.norm_mul_exp_arg_mul_I z₀
      have h0 : (θ₀ : ℂ) * I + -(θ₀ : ℂ) * I = 0 := by ring
      calc z₀ * Complex.exp (-(θ₀ : ℂ) * I)
          = ((‖z₀‖ : ℂ) * Complex.exp ((θ₀ : ℂ) * I)) * Complex.exp (-(θ₀ : ℂ) * I) := by
            rw [h1]
        _ = (‖z₀‖ : ℂ) * Complex.exp ((θ₀ : ℂ) * I + -(θ₀ : ℂ) * I) := by
            rw [mul_assoc, ← Complex.exp_add]
        _ = (‖z₀‖ : ℂ) := by rw [h0, Complex.exp_zero, mul_one]
    have hslit : z₀ * Complex.exp (-(θ₀ : ℂ) * I) ∈ Complex.slitPlane := by
      rw [hrot_val, Complex.mem_slitPlane_iff]
      left
      simp [norm_pos_iff.mpr hz₀]
    have hrot_sm : ContDiffAt ℝ ∞ (fun z : ℂ => z * Complex.exp (-(θ₀ : ℂ) * I)) z₀ :=
      contDiffAt_id.mul contDiffAt_const
    have harg_sm : ContDiffAt ℝ ∞ (fun z : ℂ =>
        Complex.arg (z * Complex.exp (-(θ₀ : ℂ) * I))) z₀ := by
      change ContDiffAt ℝ ∞ (Complex.arg ∘ fun z : ℂ => z * Complex.exp (-(θ₀ : ℂ) * I)) z₀
      exact (otherHalf_arg_contDiffAt_slitPlane hslit).comp z₀ hrot_sm
    have hangle_sm : ContDiffAt ℝ ∞ (fun z : ℂ =>
        (θ₀ + Complex.arg (z * Complex.exp (-(θ₀ : ℂ) * I))) / (2 * Real.pi)) z₀ :=
      (contDiffAt_const.add harg_sm).div_const (2 * Real.pi)
    exact (hc_sm.contDiffAt.comp z₀ hangle_sm).congr_of_eventuallyEq (hg_local z₀ hz₀)
  have hγ_sm : ContDiff ℝ ∞ γ := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z = 0
    · have hev : γ =ᶠ[𝓝 z] fun _ => (0 : ℂ) := by
        filter_upwards [isOpen_ball.mem_nhds (show z ∈ ball (0:ℂ) (1 / 2) by
          rw [hz, mem_ball_zero_iff, norm_zero]; norm_num)] with w hw
        show χ w • g w = 0
        rw [hχ_zero w hw, zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · exact hχs.contDiffAt.smul (hg_sm z hz)
  have hγ_exp : ∀ θ : ℝ, γ (Complex.exp ((θ : ℂ) * I)) = c (θ / (2 * Real.pi)) := by
    intro θ
    have hnorm : ‖Complex.exp ((θ : ℂ) * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    have hχ1 : χ (Complex.exp ((θ : ℂ) * I)) = 1 := hχ_one _ (by rw [hnorm]; norm_num)
    show χ (Complex.exp ((θ : ℂ) * I)) • c (Complex.arg (Complex.exp ((θ : ℂ) * I)) / (2 * Real.pi)) = _
    rw [hχ1, one_smul]
    -- `arg (exp (θ I))` and `θ` differ by `2π k`.
    have hexp : Complex.exp ((Complex.arg (Complex.exp ((θ : ℂ) * I)) : ℂ) * I) =
        Complex.exp ((θ : ℂ) * I) := by
      have h := Complex.norm_mul_exp_arg_mul_I (Complex.exp ((θ : ℂ) * I))
      rwa [hnorm, Complex.ofReal_one, one_mul] at h
    rw [Complex.exp_eq_exp_iff_exists_int] at hexp
    obtain ⟨k, hk⟩ := hexp
    have hI : ((Complex.arg (Complex.exp ((θ : ℂ) * I)) : ℂ) - (θ : ℂ)) * I =
        (k : ℂ) * (2 * Real.pi * I) := by linear_combination hk
    have hcancel : (Complex.arg (Complex.exp ((θ : ℂ) * I)) : ℂ) - (θ : ℂ) =
        (k : ℂ) * (2 * Real.pi) := by
      apply mul_right_cancel₀ Complex.I_ne_zero
      simpa [mul_assoc] using hI
    have hre := congrArg Complex.re hcancel
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.intCast_re,
      Complex.ofReal_im, Complex.intCast_im, mul_zero, sub_zero, Complex.re_ofNat] at hre
    have hdiv : Complex.arg (Complex.exp ((θ : ℂ) * I)) / (2 * Real.pi) =
        θ / (2 * Real.pi) + (k : ℝ) := by
      have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      field_simp [hpi]; linarith
    rw [hdiv, hc_int]
  refine ⟨γ, hγ_sm, ?_, hγ_exp, ?_, ?_⟩
  · intro z
    rw [mem_ball_zero_iff]
    show ‖χ z • g z‖ < 1
    rw [norm_smul, Real.norm_of_nonneg (hχ_bounds z).1]
    have hgnorm : ‖g z‖ < 1 := mem_ball_zero_iff.mp (hc_ball _)
    nlinarith [(hχ_bounds z).1, (hχ_bounds z).2, norm_nonneg (g z)]
  · intro w₁ hw₁ w₂ hw₂ hEq
    have hw₁_n : ‖w₁‖ = 1 := mem_sphere_zero_iff_norm.mp hw₁
    have hw₂_n : ‖w₂‖ = 1 := mem_sphere_zero_iff_norm.mp hw₂
    have hw₁_e : w₁ = Complex.exp ((Complex.arg w₁ : ℂ) * I) := by
      have h := Complex.norm_mul_exp_arg_mul_I w₁
      rw [hw₁_n, Complex.ofReal_one, one_mul] at h
      exact h.symm
    have hw₂_e : w₂ = Complex.exp ((Complex.arg w₂ : ℂ) * I) := by
      have h := Complex.norm_mul_exp_arg_mul_I w₂
      rw [hw₂_n, Complex.ofReal_one, one_mul] at h
      exact h.symm
    rw [hw₁_e, hw₂_e, hγ_exp, hγ_exp] at hEq
    -- Reduce both parameters modulo `1` into `Ico 0 1`.
    let t₁ := Complex.arg w₁ / (2 * Real.pi)
    let t₂ := Complex.arg w₂ / (2 * Real.pi)
    let s₁ := Int.fract t₁
    let s₂ := Int.fract t₂
    have hs₁ : s₁ ∈ Ico 0 1 := ⟨Int.fract_nonneg t₁, Int.fract_lt_one t₁⟩
    have hs₂ : s₂ ∈ Ico 0 1 := ⟨Int.fract_nonneg t₂, Int.fract_lt_one t₂⟩
    have hc₁ : c s₁ = c t₁ := by
      have h : t₁ = s₁ + (⌊t₁⌋ : ℤ) := by dsimp [s₁]; rw [Int.fract]; ring
      rw [h, hc_int]
    have hc₂ : c s₂ = c t₂ := by
      have h : t₂ = s₂ + (⌊t₂⌋ : ℤ) := by dsimp [s₂]; rw [Int.fract]; ring
      rw [h, hc_int]
    have hs_eq : s₁ = s₂ := hc_inj hs₁ hs₂ (hc₁.trans (hEq.trans hc₂.symm))
    have hdiff : t₁ - t₂ = ((⌊t₁⌋ - ⌊t₂⌋ : ℤ) : ℝ) := by
      dsimp [s₁, s₂] at hs_eq
      rw [Int.fract, Int.fract] at hs_eq
      push_cast
      linarith
    have hmul : Complex.arg w₁ = Complex.arg w₂ + ((⌊t₁⌋ - ⌊t₂⌋ : ℤ) : ℝ) * (2 * Real.pi) := by
      have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      dsimp [t₁, t₂] at hdiff
      field_simp [hpi] at hdiff
      linarith
    rw [hw₁_e, hw₂_e, hmul]
    push_cast
    rw [add_mul, Complex.exp_add]
    have hper : Complex.exp (((⌊t₁⌋ - ⌊t₂⌋ : ℤ) : ℂ) * (2 * Real.pi * I)) = 1 :=
      Complex.exp_int_mul_two_pi_mul_I _
    simpa [mul_assoc] using congrArg (Complex.exp ((Complex.arg w₂ : ℂ) * I) * ·) hper
  · intro w hw
    have hw_n : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
    let θ₀ : ℝ := Complex.arg w
    have hw_e : Complex.exp ((θ₀ : ℂ) * I) = w := by
      have h := Complex.norm_mul_exp_arg_mul_I w
      rwa [hw_n, Complex.ofReal_one, one_mul] at h
    -- Differentiate `θ ↦ γ (exp (θ I)) = c (θ / (2π))` at `θ₀`.
    let α : ℝ → ℂ := fun θ => Complex.exp ((θ : ℂ) * I)
    have hα : HasDerivAt α (w * I) θ₀ := by
      have h1 : HasDerivAt (fun θ : ℝ => (θ : ℂ) * I) I θ₀ := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := θ₀)).mul_const I)
      have h2 := (Complex.hasDerivAt_exp ((θ₀ : ℂ) * I)).hasFDerivAt.restrictScalars ℝ
      have h3 := h2.comp_hasDerivAt θ₀ h1
      have h4 : (ContinuousLinearMap.restrictScalars ℝ
          (ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp ((θ₀ : ℂ) * I)))) I = w * I := by
        simp only [ContinuousLinearMap.coe_restrictScalars',
          ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
        rw [hw_e, mul_comm]
      rw [h4] at h3
      exact h3
    have hγd : HasFDerivAt γ (fderiv ℝ γ w) (α θ₀) := by
      change HasFDerivAt γ (fderiv ℝ γ w) (Complex.exp ((θ₀ : ℂ) * I))
      rw [hw_e]
      exact (hγ_sm.contDiffAt.differentiableAt (by simp)).hasFDerivAt
    have hcomp1 : HasDerivAt (γ ∘ α) (fderiv ℝ γ w (w * I)) θ₀ :=
      hγd.comp_hasDerivAt θ₀ hα
    have hcomp2 : HasDerivAt (fun θ : ℝ => c (θ / (2 * Real.pi)))
        ((1 / (2 * Real.pi)) • deriv c (θ₀ / (2 * Real.pi))) θ₀ := by
      have hdiv : HasDerivAt (fun θ : ℝ => θ / (2 * Real.pi)) (1 / (2 * Real.pi)) θ₀ :=
        (hasDerivAt_id θ₀).div_const (2 * Real.pi)
      have hcd : HasDerivAt c (deriv c (θ₀ / (2 * Real.pi))) (θ₀ / (2 * Real.pi)) :=
        (hc_sm.contDiffAt.differentiableAt (by simp)).hasDerivAt
      exact hcd.scomp θ₀ hdiv
    have heq_fn : (γ ∘ α) = fun θ : ℝ => c (θ / (2 * Real.pi)) := funext hγ_exp
    rw [heq_fn] at hcomp1
    have huniq := hcomp1.unique hcomp2
    rw [huniq]
    exact smul_ne_zero (by positivity) (hc_imm _)

/-- Compose `otherHalf_smooth_disk_extension_of_loop` with a conformal Green-disk chart
`(W, F, Ψ, N)` (from `otherHalf_green_disk_conformal_chart`) and an orientation sign `σ ∈ {±1}`
to produce globally smooth `(φ, n)` ready for `tube_pushoff_stable_disk_immersed`. -/
theorem otherHalf_smooth_disk_from_embedded_loop {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
    {Y : M → Fin 3 → ℝ} {W : TopologicalSpace.Opens M} (F : W ≃ₜ ball (0:ℂ) 1)
    {Ψ : ℂ → Fin 3 → ℝ} {N : ℂ → 𝔼}
    (hΨsm : ContDiffOn ℝ ∞ Ψ (ball (0:ℂ) 1))
    (hNsm : ContDiffOn ℝ ∞ N (ball (0:ℂ) 1))
    (hΨinj : InjOn Ψ (ball (0:ℂ) 1))
    (hΨprop : ∀ w (hw : w ∈ ball (0:ℂ) 1),
      Ψ w = Y (F.symm ⟨w, hw⟩).1 ∧
      Injective (fderiv ℝ Ψ w) ∧
      ‖N w‖ = 1 ∧
      (∀ v : ℂ, ⟪N w, coordinateToEuclidean (fderiv ℝ Ψ w v)⟫ = 0) ∧
      TubeUnitNormalAt Y (F.symm ⟨w, hw⟩).1 (N w))
    {c : ℝ → ℂ} (hc_sm : ContDiff ℝ ∞ c) (hc_per : ∀ t, c (t + 1) = c t)
    (hc_ball : ∀ t, c t ∈ ball (0:ℂ) 1) (hc_inj : InjOn c (Ico 0 1))
    (hc_imm : ∀ t, deriv c t ≠ 0) (sign : ℝ) (hsign : sign = 1 ∨ sign = -1) :
    ∃ φ n : ℂ → 𝔼, ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ n ∧
      (∀ z ∈ closedBall (0:ℂ) 1, ∃ m ∈ (W : Set M),
        φ z = coordinateToEuclidean (Y m) ∧ TubeUnitNormalAt Y m (n z)) ∧
      (∀ θ : ℝ, φ (Complex.exp ((θ : ℂ) * I)) =
        coordinateToEuclidean (Ψ (c (θ / (2 * Real.pi))))) ∧
      (∀ θ : ℝ, n (Complex.exp ((θ : ℂ) * I)) = sign • N (c (θ / (2 * Real.pi)))) ∧
      InjOn φ (sphere (0:ℂ) 1) ∧
      ∀ w ∈ sphere (0:ℂ) 1, fderiv ℝ φ w (w * I) ≠ 0 := by
  obtain ⟨γ, hγsm, hγball, hγexp, hγinj, hγimm⟩ :=
    otherHalf_smooth_disk_extension_of_loop hc_sm hc_per hc_ball hc_inj hc_imm
  let φ : ℂ → 𝔼 := fun z => coordinateToEuclidean (Ψ (γ z))
  let n : ℂ → 𝔼 := fun z => sign • N (γ z)
  have hφsm : ContDiff ℝ ∞ φ := by
    rw [contDiff_iff_contDiffAt]
    intro z
    exact coordinateToEuclidean.contDiff.contDiffAt.comp z
      ((hΨsm.contDiffAt (isOpen_ball.mem_nhds (hγball z))).comp z hγsm.contDiffAt)
  have hnsm : ContDiff ℝ ∞ n := by
    rw [contDiff_iff_contDiffAt]
    intro z
    exact (contDiffAt_const (c := sign)).smul
      ((hNsm.contDiffAt (isOpen_ball.mem_nhds (hγball z))).comp z hγsm.contDiffAt)
  have hsign_abs : |sign| = 1 := by rcases hsign with rfl | rfl <;> norm_num
  refine ⟨φ, n, hφsm, hnsm, ?_, ?_, ?_, ?_, ?_⟩
  · intro z _
    have hw := hγball z
    obtain ⟨hΨy, _, _, _, hNtub⟩ := hΨprop (γ z) hw
    refine ⟨(F.symm ⟨γ z, hw⟩).1, (F.symm ⟨γ z, hw⟩).2, ?_, ?_⟩
    · show coordinateToEuclidean (Ψ (γ z)) = _
      rw [hΨy]
    · obtain ⟨hN1, e, he_reg, he_src, he_ort⟩ := hNtub
      refine ⟨by show ‖sign • N (γ z)‖ = 1; rw [norm_smul, Real.norm_eq_abs, hsign_abs, one_mul, hN1],
        e, he_reg, he_src, fun v => ?_⟩
      show ⟪sign • N (γ z), _⟫ = 0
      rw [real_inner_smul_left, he_ort v, mul_zero]
  · intro θ
    show coordinateToEuclidean (Ψ (γ (Complex.exp ((θ : ℂ) * I)))) = _
    rw [hγexp]
  · intro θ
    show sign • N (γ (Complex.exp ((θ : ℂ) * I))) = _
    rw [hγexp]
  · intro w₁ hw₁ w₂ hw₂ hEq
    exact hγinj hw₁ hw₂ (hΨinj (hγball w₁) (hγball w₂) (tube_coordinate_injective hEq))
  · intro w hw h0
    have hΨd : DifferentiableAt ℝ Ψ (γ w) :=
      (hΨsm.contDiffAt (isOpen_ball.mem_nhds (hγball w))).differentiableAt (by simp)
    have hγd : DifferentiableAt ℝ γ w := hγsm.contDiffAt.differentiableAt (by simp)
    have hcomp : HasFDerivAt φ
        ((coordinateToEuclidean.toContinuousLinearMap.comp (fderiv ℝ Ψ (γ w))).comp
          (fderiv ℝ γ w)) w :=
      (coordinateToEuclidean.hasFDerivAt.comp (γ w) hΨd.hasFDerivAt).comp w hγd.hasFDerivAt
    rw [hcomp.fderiv] at h0
    simp only [ContinuousLinearMap.comp_apply] at h0
    have hΨi := (hΨprop (γ w) (hγball w)).2.1
    exact hγimm w hw (hΨi ((tube_coordinate_injective (h0.trans (map_zero _).symm)).trans
      (map_zero _).symm))

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.otherHalf_open_disk_induced_holomorphic_atlas
#print axioms TwoAxisHelicoid.otherHalf_green_disk_conformal_chart
#print axioms TwoAxisHelicoid.otherHalf_green_disk_immersed_data
#print axioms TwoAxisHelicoid.otherHalf_closed_disk_green_immersed_data
#print axioms TwoAxisHelicoid.otherHalf_arg_contDiffAt_slitPlane
#print axioms TwoAxisHelicoid.otherHalf_smooth_disk_extension_of_loop
#print axioms TwoAxisHelicoid.otherHalf_smooth_disk_from_embedded_loop
