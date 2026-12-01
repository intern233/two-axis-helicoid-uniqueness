import TwoAxisHelicoid.OtherHalfDiskData
import TwoAxisHelicoid.OrientedMinimalHarmonicAtlas
import TwoAxisHelicoid.HarmonicImmersionReparametrization
import TwoAxisHelicoid.OrthogonalMeanCurvature
import TwoAxisHelicoid.AlmostFlatSubsectorStrip

/-!
# CM I Push-off Loop Core: Harmonic Conformal Disks, Interpolated Spanning Disk & Rigid Normalization

Provides three foundational building blocks for `TwoAxisHelicoid.CM1PushoffLoop` (with zero dependency on
`CM1PushoffNodal*`):

1. `cm1_green_disk_harmonic_conformal_chart`: upgrades `otherHalf_green_disk_conformal_chart`
   (`OtherHalfDiskData`) so the conformal immersion `Ψ : ℂ → Fin 3 → ℝ` on `ball (0 : ℂ) 1`
   explicitly carries `∀ i : Fin 3, HarmonicOnNhd (fun w => Ψ w i) (ball (0 : ℂ) 1)`.
2. `cm1SpanningAnnulus` / `cm1SpanningHeight`: the globally continuous interpolated spanning disk
   height `ĥ : ℂ → ℝ` of `cfix` §2.2, smoothly gluing `u(r, θ₀ + 2π + α)` and `u(r, θ₀ + α)`
   across the negative real axis `α = ±π`, coned continuously to `0` inside `ball 0 r₀`, radially
   constant outside `closedBall 0 ρ`, globally bounded by `M`, and lying strictly between any
   enclosing upper and lower sheets on `r₀ ≤ ‖w‖ ≤ ρ`.
3. `cm1_orthogonal_affine_preserves_minimal_surface`, `cm1HorizontalRotationCLE`,
   `cm1VerticalFlipCLE`: exact Euclidean rigid-motion invariance for closed embedded regular
   minimal surfaces, sphere transversality, and horizontal-angle/vertical-sign normalization.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid
open Complex Set Filter Topology Function Metric InnerProductSpace Matrix
open scoped Topology ContDiff RealInnerProductSpace Manifold Matrix

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ## 1. Harmonic conformal Green-disk chart -/

/-- Upgrade of `otherHalf_green_disk_conformal_chart` also certifying that every coordinate
`w ↦ Ψ w i` is harmonic on `ball (0 : ℂ) 1`. -/
theorem cm1_green_disk_harmonic_conformal_chart {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ} (embedded : Injective Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    {V : TopologicalSpace.Opens M} (T : V ≃ₜ ℂ) {K : Set M} (hK : IsCompact K) (hKV : K ⊆ V) :
    ∃ (W : TopologicalSpace.Opens M) (F : W ≃ₜ ball (0:ℂ) 1) (Ψ : ℂ → Fin 3 → ℝ) (N : ℂ → 𝔼),
      K ⊆ (W : Set M) ∧ (W : Set M) ⊆ (V : Set M) ∧
      ContDiffOn ℝ ∞ Ψ (ball (0:ℂ) 1) ∧ ContDiffOn ℝ ∞ N (ball (0:ℂ) 1) ∧
      InjOn Ψ (ball (0:ℂ) 1) ∧
      (∀ i : Fin 3, HarmonicOnNhd (fun w => Ψ w i) (ball (0:ℂ) 1)) ∧
      (∀ w (hw : w ∈ ball (0:ℂ) 1),
        Ψ w = Y (F.symm ⟨w, hw⟩).1 ∧
        Injective (fderiv ℝ Ψ w) ∧
        ‖N w‖ = 1 ∧
        (∀ v : ℂ, ⟪N w, coordinateToEuclidean (fderiv ℝ Ψ w v)⟫ = 0) ∧
        TubeUnitNormalAt Y (F.symm ⟨w, hw⟩).1 (N w)) := by
  classical
  -- Original ambient charts restricted to `V` are regular and minimal.
  let YV : V → Fin 3 → ℝ := fun v => Y v.1
  have hregV_orig : ∀ x : V, RegularImmersionChart YV (chartAt ℂ x) := by
    intro x u hu
    obtain ⟨_, h2⟩ := tube_opens_chart_symm V x hu
    have heq : YV ∘ (chartAt ℂ x).symm =ᶠ[𝓝 u] Y ∘ (chartAt ℂ (x : M)).symm := by
      filter_upwards [(chartAt ℂ x).open_target.mem_nhds hu] with w hw
      exact congrArg Y (tube_opens_chart_symm V x hw).1
    obtain ⟨hsm, hinj⟩ := regular (x : M) u h2
    exact ⟨hsm.congr_of_eventuallyEq heq, by rw [heq.fderiv_eq]; exact hinj⟩
  have hminV_orig : ∀ x : V,
      coordinateMeanCurvature (YV ∘ (chartAt ℂ x).symm) ((chartAt ℂ x) x) = 0 := by
    intro x
    have hx : (chartAt ℂ x) x ∈ (chartAt ℂ x).target := (chartAt ℂ x).map_source (mem_chart_source ℂ x)
    obtain ⟨h1, h2⟩ := tube_opens_chart_symm V x hx
    have heq : YV ∘ (chartAt ℂ x).symm =ᶠ[𝓝 ((chartAt ℂ x) x)] Y ∘ (chartAt ℂ (x : M)).symm := by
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
  -- Induced complex structure `S` on `V` where every chart is oriented isothermal, hence harmonic.
  obtain ⟨NV, _, S, hS, hcharts⟩ := otherHalf_open_disk_induced_holomorphic_atlas regular minimal T
  have hharmS : ∀ e ∈ @atlas ℂ _ V _ S, HarmonicImmersionChart YV e :=
    fun e he => @oriented_isothermal_chart_actual_harmonic V _ V.instChartedSpace YV NV
      hregV_orig hminV_orig e (hcharts e he)
  let _ : ChartedSpace ℂ V := S
  let _ : IsManifold 𝓘(ℂ, ℂ) ω V := hS
  have hregS : ∀ v : V, RegularImmersionChart YV (chartAt ℂ v) :=
    fun v => (hcharts _ (chart_mem_atlas ℂ v)).1
  have hharm_chart : ∀ v : V, HarmonicImmersionChart YV (chartAt ℂ v) :=
    fun v => hharmS _ (chart_mem_atlas ℂ v)
  -- Marked ball `D ⊆ Vtop ≃ V` covering `K`, biholomorphic to `ball (0 : ℂ) 1`.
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
    (Topology.IsInducing.subtypeVal.isCompact_preimage_iff (by rw [Subtype.range_coe]; exact hKV)).mpr hK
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
  let W : TopologicalSpace.Opens M :=
    ⟨ι '' (univ : Set D), by
      have hEq : ι '' (univ : Set D) =
          (Subtype.val : V → M) '' ((Subtype.val : Vtop → V) '' (D : Set Vtop)) := by
        ext m; constructor
        · rintro ⟨x, -, rfl⟩; exact ⟨ιV x, ⟨(x : Vtop), x.2, rfl⟩, rfl⟩
        · rintro ⟨v, ⟨vt, hvt, rfl⟩, rfl⟩; exact ⟨⟨vt, hvt⟩, mem_univ _, rfl⟩
      rw [hEq]
      exact V.isOpen.isOpenMap_subtype_val _ (Vtop.isOpen.isOpenMap_subtype_val _ D.isOpen)⟩
  have hW_mem : ∀ m : M, m ∈ W ↔ ∃ x : D, ι x = m := fun m =>
    ⟨fun ⟨x, _, hx⟩ => ⟨x, hx⟩, fun ⟨x, hx⟩ => ⟨x, mem_univ _, hx⟩⟩
  have hKW : K ⊆ (W : Set M) := fun k hk => (hW_mem k).mpr (hKD k hk)
  have hWV : (W : Set M) ⊆ (V : Set M) := by rintro _ ⟨x, -, rfl⟩; exact (ιV x).2
  let toD : W → D := fun w => Classical.choose ((hW_mem w.1).mp w.2)
  have htoD_spec : ∀ w : W, ι (toD w) = w.1 := fun w => Classical.choose_spec ((hW_mem w.1).mp w.2)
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
  have hf_open : ContinuousOn (invFun f) (ball (0:ℂ) 1) := by
    intro w hw
    let x := invFun f w
    have hfx : f x = w := fg w hw
    obtain ⟨g, ag, _, _, near⟩ := tube_univalent_local_inverse fhol finj x
    rw [hfx] at ag near
    have hev : invFun f =ᶠ[𝓝 w] fun y => (chartAt ℂ x).symm (g y) := near.mono fun _ hy => hy.2
    have hcont_symm : ContinuousAt (fun y => (chartAt ℂ x).symm (g y)) w :=
      ContinuousAt.comp (g := (chartAt ℂ x).symm) (f := g)
        ((chartAt ℂ x).continuousAt_symm (near.self_of_nhds).1) ag.continuousAt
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
  let Ψ : ℂ → Fin 3 → ℝ := fun w => Y (ι (invFun f w))
  let N : ℂ → 𝔼 := fun w => euclideanUnitChartNormal Ψ w
  have hlocalΨ : ∀ w ∈ ball (0:ℂ) 1,
      ContDiffAt ℝ ∞ Ψ w ∧ Injective (fderiv ℝ Ψ w) ∧
      (∀ i : Fin 3, HarmonicAt (fun z => Ψ z i) w) ∧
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
      have hleft := congrArg (fun d : D => ((d : Vtop) : V))
        ((chartAt ℂ x).left_inv (mem_chart_source ℂ x))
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
        rw [g0]; exact (hDsm.differentiableAt (by simp)).hasFDerivAt
      exact h1.comp w (ag.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
    have fdΨ : fderiv ℝ Ψ w =
        (fderiv ℝ ((Y ∘ ι) ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)).comp
          ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv g w)).restrictScalars ℝ) := by
      rw [eqΨ.fderiv_eq]; exact hfd.fderiv
    have happly : ∀ u : ℂ, fderiv ℝ Ψ w u =
        fderiv ℝ ((Y ∘ ι) ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) (u * deriv g w) := by
      intro u; rw [fdΨ]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul]
    -- Harmonicity of every coordinate `w ↦ Ψ w i` at `w`.
    have hharm_w : ∀ i : Fin 3, HarmonicAt (fun z => Ψ z i) w := by
      intro i
      have hcoord_eq : (fun z => Ψ z i) =ᶠ[𝓝 w]
          (fun u => YV ((chartAt ℂ (ιV x)).symm u) i) ∘ g := by
        have hg_ev : ∀ᶠ y in 𝓝 w, ((Y ∘ ι) ∘ (chartAt ℂ x).symm) (g y) =
            (YV ∘ (chartAt ℂ (ιV x)).symm) (g y) :=
          ag.continuousAt.eventually (by rw [g0]; exact hsubV1)
        filter_upwards [eqΨ, hg_ev] with y hy1 hy2
        exact congrFun (hy1.trans hy2) i
      have hh_chart : HarmonicAt (fun u => YV ((chartAt ℂ (ιV x)).symm u) i) (g w) := by
        rw [g0]
        exact (hharm_chart (ιV x) (chartAt ℂ x x) hsubV2).1 i
      exact (harmonicAt_congr_nhds hcoord_eq).mpr (harmonic_scalar_comp_analytic hh_chart ag)
    refine ⟨((by rw [g0]; exact hDsm : ContDiffAt ℝ ∞ _ (g w)).comp w hgC).congr_of_eventuallyEq eqΨ,
      ?_, hharm_w, ?_⟩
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
    ?_, fun i w hw => (hlocalΨ w hw).2.2.1 i, ?_⟩
  · intro w₁ hw₁ w₂ hw₂ hEq
    have hD := ιinj (embedded hEq)
    rw [← fg w₁ hw₁, ← fg w₂ hw₂]
    exact congrArg f hD
  · intro w hw
    obtain ⟨_, hinj, _, htang⟩ := hlocalΨ w hw
    refine ⟨rfl, hinj, euclideanUnitChartNormal_unit hinj,
      fun v => tube_unit_normal_tangent hinj v, ?_⟩
    refine ⟨euclideanUnitChartNormal_unit hinj,
      otherHalfLiftOpenChart V (chartAt ℂ (ιV (invFun f w))), ?_, ?_, ?_⟩
    · intro u hu
      exact hregS (ιV (invFun f w)) u hu
    · exact ⟨ιV (invFun f w), mem_chart_source ℂ (ιV (invFun f w)), rfl⟩
    · intro v
      have heq_chart : otherHalfLiftOpenChart V (chartAt ℂ (ιV (invFun f w)))
          (F.symm ⟨w, hw⟩).1 = chartAt ℂ (ιV (invFun f w)) (ιV (invFun f w)) := by
        change (if h : (F.symm ⟨w, hw⟩).1 ∈ V then
          chartAt ℂ (ιV (invFun f w)) ⟨(F.symm ⟨w, hw⟩).1, h⟩ else 0) = _
        have hmemV : (F.symm ⟨w, hw⟩).1 ∈ V := (ιV (invFun f w)).2
        simp only [hmemV, ↓reduceDIte]
        rfl
      rw [heq_chart, otherHalfLiftOpenChart_comp_symm]
      obtain ⟨u, hu⟩ := htang v
      have hcomp : fderiv ℝ (coordinateToEuclidean ∘ YV ∘ (chartAt ℂ (ιV (invFun f w))).symm)
          (chartAt ℂ (ιV (invFun f w)) (ιV (invFun f w))) v =
          coordinateToEuclidean (fderiv ℝ (YV ∘ (chartAt ℂ (ιV (invFun f w))).symm)
            (chartAt ℂ (ιV (invFun f w)) (ιV (invFun f w))) v) := by
        have hdiff : DifferentiableAt ℝ (YV ∘ (chartAt ℂ (ιV (invFun f w))).symm)
            (chartAt ℂ (ιV (invFun f w)) (ιV (invFun f w))) :=
          (hregS (ιV (invFun f w)) _
            ((chartAt ℂ (ιV (invFun f w))).map_source (mem_chart_source ℂ _))).1.differentiableAt
            (by simp)
        rw [fderiv_comp _ coordinateToEuclidean.differentiableAt hdiff,
          coordinateToEuclidean.fderiv]
        rfl
      rw [hcomp, hu]
      exact tube_unit_normal_tangent hinj u

/-! ## 2. Globally continuous interpolated spanning disk height (`cfix` §2.2) -/

/-- Annular interpolated height `ĥ_ann(w) = (1 - t) u(log ‖w‖ + (θ₀ + 2π + arg w) i) + t u(log ‖w‖ + (θ₀ + arg w) i)`
with `t = (arg w + π) / (2π)`. Both limits `arg w → ±π` match `u(log ‖w‖ + (θ₀ + π) i)`. -/
def cm1SpanningAnnulus (u : ℂ → ℝ) (θ₀ : ℝ) (w : ℂ) : ℝ :=
  let t : ℝ := (Complex.arg w + Real.pi) / (2 * Real.pi)
  (1 - t) * u ((Real.log ‖w‖ : ℂ) + ((θ₀ + 2 * Real.pi + Complex.arg w : ℝ) : ℂ) * I) +
    t * u ((Real.log ‖w‖ : ℂ) + ((θ₀ + Complex.arg w : ℝ) : ℂ) * I)

/-- Globally continuous spanning disk height `ĥ : ℂ → ℝ` agreeing with `cm1SpanningAnnulus` on
`r₀ ≤ ‖w‖ ≤ ρ`, linearly coned to `0` on `‖w‖ < r₀`, and radially constant on `‖w‖ > ρ`. -/
def cm1SpanningHeight (u : ℂ → ℝ) (θ₀ r₀ ρ : ℝ) (w : ℂ) : ℝ :=
  if w = 0 then 0
  else min 1 (‖w‖ / r₀) * cm1SpanningAnnulus u θ₀ (((max r₀ (min ρ ‖w‖) / ‖w‖) : ℝ) • w)

lemma cm1SpanningHeight_eq_annulus {u : ℂ → ℝ} {θ₀ r₀ ρ : ℝ} (hr₀ : 0 < r₀)
    {w : ℂ} (hlo : r₀ ≤ ‖w‖) (hhi : ‖w‖ ≤ ρ) :
    cm1SpanningHeight u θ₀ r₀ ρ w = cm1SpanningAnnulus u θ₀ w := by
  have hw0 : w ≠ 0 := by intro h; rw [h, norm_zero] at hlo; linarith
  have h1 : min 1 (‖w‖ / r₀) = 1 := min_eq_left ((one_le_div hr₀).mpr hlo)
  have h2 : max r₀ (min ρ ‖w‖) = ‖w‖ := by rw [min_eq_right hhi, max_eq_right hlo]
  unfold cm1SpanningHeight
  rw [ite_eq_right_iff.mpr fun h => absurd h hw0, h1, h2, div_self (norm_ne_zero_iff.mpr hw0),
    one_smul, one_mul]

/-- Closed log-polar rectangle covering both interpolated sheets of `cm1SpanningAnnulus` on
`r₀ ≤ ‖w‖ ≤ ρ`. -/
def cm1SpanningLogBox (θ₀ r₀ ρ : ℝ) : Set ℂ :=
  {z : ℂ | Real.log r₀ ≤ z.re ∧ z.re ≤ Real.log ρ ∧
    θ₀ - Real.pi ≤ z.im ∧ z.im ≤ θ₀ + 3 * Real.pi}

lemma cm1SpanningLogBox_isCompact (θ₀ r₀ ρ : ℝ) : IsCompact (cm1SpanningLogBox θ₀ r₀ ρ) := by
  have hEq : cm1SpanningLogBox θ₀ r₀ ρ =
      Complex.equivRealProdCLM.symm '' (Icc (Real.log r₀) (Real.log ρ) ×ˢ
        Icc (θ₀ - Real.pi) (θ₀ + 3 * Real.pi)) := by
    ext z; constructor
    · intro hz
      refine ⟨(z.re, z.im), ⟨⟨hz.1, hz.2.1⟩, ⟨hz.2.2.1, hz.2.2.2⟩⟩, ?_⟩
      exact Complex.equivRealProdCLM.symm_apply_apply z
    · rintro ⟨⟨a, b⟩, ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, rfl⟩
      exact ⟨ha1, ha2, hb1, hb2⟩
  rw [hEq]
  exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous

lemma cm1SpanningAnnulus_mem_logBox {θ₀ r₀ ρ : ℝ} {w : ℂ} (hr₀ : 0 < r₀)
    (hlo : r₀ ≤ ‖w‖) (hhi : ‖w‖ ≤ ρ) :
    ((Real.log ‖w‖ : ℂ) + ((θ₀ + Complex.arg w : ℝ) : ℂ) * I) ∈ cm1SpanningLogBox θ₀ r₀ ρ ∧
    ((Real.log ‖w‖ : ℂ) + ((θ₀ + 2 * Real.pi + Complex.arg w : ℝ) : ℂ) * I) ∈
      cm1SpanningLogBox θ₀ r₀ ρ := by
  have hwpos : 0 < ‖w‖ := lt_of_lt_of_le hr₀ hlo
  have hlog1 : Real.log r₀ ≤ Real.log ‖w‖ := Real.log_le_log hr₀ hlo
  have hlog2 : Real.log ‖w‖ ≤ Real.log ρ := Real.log_le_log hwpos hhi
  have harg1 : -Real.pi < Complex.arg w := Complex.neg_pi_lt_arg w
  have harg2 : Complex.arg w ≤ Real.pi := Complex.arg_le_pi w
  refine ⟨⟨by simpa using hlog1, by simpa using hlog2, by simp; linarith, by simp; linarith⟩,
    ⟨by simpa using hlog1, by simpa using hlog2, by simp; linarith, by simp; linarith⟩⟩

/-- Continuity of `cm1SpanningAnnulus u θ₀` on the closed annulus `{r₀ ≤ ‖w‖ ≤ ρ}` (including
across the negative real ray `arg w = ±π`). -/
theorem cm1SpanningAnnulus_continuousOn {u : ℂ → ℝ} {θ₀ r₀ ρ : ℝ}
    (hr₀ : 0 < r₀) (_hρ : r₀ ≤ ρ)
    (hu : ContinuousOn u (cm1SpanningLogBox θ₀ r₀ ρ)) :
    ContinuousOn (cm1SpanningAnnulus u θ₀) {w : ℂ | r₀ ≤ ‖w‖ ∧ ‖w‖ ≤ ρ} := by
  let A : Set ℂ := {w : ℂ | r₀ ≤ ‖w‖ ∧ ‖w‖ ≤ ρ}
  have hu_bdd : ∃ M : ℝ, 0 < M ∧ ∀ z ∈ cm1SpanningLogBox θ₀ r₀ ρ, |u z| ≤ M := by
    obtain ⟨M₀, hM₀⟩ := ((cm1SpanningLogBox_isCompact θ₀ r₀ ρ).image_of_continuousOn hu).isBounded.subset_ball (0 : ℝ)
    refine ⟨max M₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun z hz => ?_⟩
    have hlt : |u z| < M₀ := by
      have := mem_ball.mp (hM₀ ⟨z, hz, rfl⟩)
      simpa [Real.dist_eq] using this
    exact hlt.le.trans (le_max_left _ _)
  obtain ⟨M, hM_pos, hM⟩ := hu_bdd
  intro w₀ hw₀
  have hw₀_pos : 0 < ‖w₀‖ := lt_of_lt_of_le hr₀ hw₀.1
  have hw₀_ne : w₀ ≠ 0 := norm_pos_iff.mp hw₀_pos
  by_cases hslit : w₀ ∈ Complex.slitPlane
  · -- Away from the negative real ray, `Complex.arg` is continuous at `w₀`.
    have harg_c : ContinuousAt Complex.arg w₀ := Complex.continuousAt_arg hslit
    have hlog_c : ContinuousAt (fun w : ℂ => Real.log ‖w‖) w₀ :=
      (Real.continuousAt_log hw₀_pos.ne').comp continuous_norm.continuousAt
    have ht_c : ContinuousAt (fun w : ℂ => (Complex.arg w + Real.pi) / (2 * Real.pi)) w₀ :=
      (harg_c.add continuousAt_const).div_const _
    have hpt1_c : ContinuousAt (fun w : ℂ =>
        (Real.log ‖w‖ : ℂ) + ((θ₀ + 2 * Real.pi + Complex.arg w : ℝ) : ℂ) * I) w₀ :=
      (Complex.continuous_ofReal.continuousAt.comp hlog_c).add
        ((Complex.continuous_ofReal.continuousAt.comp (continuousAt_const.add harg_c)).mul continuousAt_const)
    have hpt2_c : ContinuousAt (fun w : ℂ =>
        (Real.log ‖w‖ : ℂ) + ((θ₀ + Complex.arg w : ℝ) : ℂ) * I) w₀ :=
      (Complex.continuous_ofReal.continuousAt.comp hlog_c).add
        ((Complex.continuous_ofReal.continuousAt.comp (continuousAt_const.add harg_c)).mul continuousAt_const)
    have hmem := cm1SpanningAnnulus_mem_logBox (θ₀ := θ₀) hr₀ hw₀.1 hw₀.2
    have hu1 : ContinuousWithinAt
        (fun w : ℂ => u ((Real.log ‖w‖ : ℂ) + ((θ₀ + 2 * Real.pi + Complex.arg w : ℝ) : ℂ) * I)) A w₀ :=
      (hu _ hmem.2).comp (f := fun w : ℂ => (Real.log ‖w‖ : ℂ) + ((θ₀ + 2 * Real.pi + Complex.arg w : ℝ) : ℂ) * I)
        hpt1_c.continuousWithinAt (fun w hw => (cm1SpanningAnnulus_mem_logBox (θ₀ := θ₀) hr₀ hw.1 hw.2).2)
    have hu2 : ContinuousWithinAt
        (fun w : ℂ => u ((Real.log ‖w‖ : ℂ) + ((θ₀ + Complex.arg w : ℝ) : ℂ) * I)) A w₀ :=
      (hu _ hmem.1).comp (f := fun w : ℂ => (Real.log ‖w‖ : ℂ) + ((θ₀ + Complex.arg w : ℝ) : ℂ) * I)
        hpt2_c.continuousWithinAt (fun w hw => (cm1SpanningAnnulus_mem_logBox (θ₀ := θ₀) hr₀ hw.1 hw.2).1)
    exact ((continuousWithinAt_const.sub ht_c.continuousWithinAt).mul hu1).add
      (ht_c.continuousWithinAt.mul hu2)
  · -- On the negative real ray (`w₀.re < 0`, `w₀.im = 0`), `arg w₀ = π` and both branches meet at
    -- `z₀ := log ‖w₀‖ + (θ₀ + π) I`.
    have hw₀_re_nonpos : w₀.re ≤ 0 := by
      by_contra hpos; push Not at hpos
      exact hslit (Complex.mem_slitPlane_iff.mpr (Or.inl hpos))
    have hw₀_im : w₀.im = 0 := by
      by_contra hne
      exact hslit (Complex.mem_slitPlane_iff.mpr (Or.inr hne))
    have hw₀_re_neg : w₀.re < 0 := by
      refine lt_of_le_of_ne hw₀_re_nonpos fun hre => hw₀_ne (Complex.ext hre hw₀_im)
    have harg0 : Complex.arg w₀ = Real.pi := by
      rw [Complex.arg_eq_pi_iff]; exact ⟨hw₀_re_neg, hw₀_im⟩
    let z₀ : ℂ := (Real.log ‖w₀‖ : ℂ) + ((θ₀ + Real.pi : ℝ) : ℂ) * I
    have hz₀_box : z₀ ∈ cm1SpanningLogBox θ₀ r₀ ρ := by
      simpa [z₀, harg0] using (cm1SpanningAnnulus_mem_logBox (θ₀ := θ₀) hr₀ hw₀.1 hw₀.2).1
    have hval0 : cm1SpanningAnnulus u θ₀ w₀ = u z₀ := by
      have ht1 : (Real.pi + Real.pi) / (2 * Real.pi) = 1 := by
        have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
        field_simp [hpi]; ring
      dsimp only [cm1SpanningAnnulus, z₀]
      rw [harg0, ht1, sub_self, zero_mul, zero_add, one_mul]
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    -- Use continuity of `u` at `z₀` inside `cm1SpanningLogBox`.
    obtain ⟨δu, hδu_pos, hδu⟩ := Metric.continuousWithinAt_iff.mp (hu z₀ hz₀_box) (ε / 2) (half_pos hε)
    let δa : ℝ := min (min (δu / 2) (Real.pi / 2)) (Real.pi * ε / (4 * M))
    have hδa_pos : 0 < δa :=
      lt_min (lt_min (half_pos hδu_pos) (half_pos Real.pi_pos)) (by positivity)
    -- Choose `δw > 0` so `dist w w₀ < δw` forces `|log ‖w‖ - log ‖w₀‖| < δu / 2` and
    -- `|Real.pi - |Complex.arg w|| < δa`.
    have hlog_c : ContinuousAt (fun w : ℂ => Real.log ‖w‖) w₀ :=
      (Real.continuousAt_log hw₀_pos.ne').comp continuous_norm.continuousAt
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hlog_c (δu / 2) (half_pos hδu_pos)
    have hcos_lt : Real.cos (Real.pi - δa) > -1 := by
      have h1 : Real.cos (Real.pi - δa) = -Real.cos δa := Real.cos_pi_sub δa
      rw [h1]
      have hlt : Real.cos δa < 1 := by
        have hgt0 : 0 < δa := hδa_pos
        have hle : δa ≤ Real.pi / 2 := (min_le_left _ _).trans (min_le_right _ _)
        have hsin : 0 < Real.sin δa := Real.sin_pos_of_pos_of_lt_pi hgt0 (by linarith [Real.pi_pos])
        nlinarith [Real.cos_sq_add_sin_sq δa, Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hle⟩]
      linarith
    -- `w ↦ w.re / ‖w‖` is continuous at `w₀` with value `-1`.
    have hre_div_c : ContinuousAt (fun w : ℂ => w.re / ‖w‖) w₀ :=
      Complex.continuous_re.continuousAt.div continuous_norm.continuousAt hw₀_pos.ne'
    have hre_div0 : w₀.re / ‖w₀‖ = -1 := by
      have hnw : ‖w₀‖ = -w₀.re := by
        rw [Complex.norm_def, Complex.normSq_apply, hw₀_im, mul_zero, add_zero,
          ← sq, Real.sqrt_sq_eq_abs, abs_of_neg hw₀_re_neg]
      rw [hnw, div_neg, div_self hw₀_re_neg.ne]
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp hre_div_c
      (Real.cos (Real.pi - δa) - (-1)) (by linarith)
    refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun w hwA hdist => ?_⟩
    have hw_pos : 0 < ‖w‖ := lt_of_lt_of_le hr₀ hwA.1
    have hlog_close : |Real.log ‖w‖ - Real.log ‖w₀‖| < δu / 2 := by
      simpa [Real.dist_eq] using hδ₁ (hdist.trans_le (min_le_left _ _))
    have hcos_close : Real.cos (Complex.arg w) < Real.cos (Real.pi - δa) := by
      have h1 := hδ₂ (hdist.trans_le (min_le_right _ _))
      rw [Real.dist_eq, hre_div0] at h1
      have h2 := (abs_lt.mp h1).2
      rw [Complex.cos_arg (norm_pos_iff.mp hw_pos)]
      linarith
    have habs_arg_gt : Real.pi - δa < |Complex.arg w| := by
      by_contra hle; push Not at hle
      have hδa_le : δa ≤ Real.pi / 2 := (min_le_left _ _).trans (min_le_right _ _)
      have h1 : Real.cos (Real.pi - δa) ≤ Real.cos |Complex.arg w| :=
        Real.strictAntiOn_cos.antitoneOn
          ⟨abs_nonneg _, (abs_le.mpr ⟨(Complex.neg_pi_lt_arg w).le, Complex.arg_le_pi w⟩)⟩
          ⟨by linarith [Real.pi_pos, hδa_le], by linarith [hδa_pos]⟩ hle
      rw [Real.cos_abs] at h1
      linarith
    have hmemw := cm1SpanningAnnulus_mem_logBox (θ₀ := θ₀) hr₀ hwA.1 hwA.2
    have hdist_pt : ∀ (a : ℝ), |a - (θ₀ + Real.pi)| < δa →
        dist ((Real.log ‖w‖ : ℂ) + (a : ℂ) * I) z₀ < δu := by
      intro a ha
      rw [Complex.dist_eq]
      have hdiff : ((Real.log ‖w‖ : ℂ) + (a : ℂ) * I) - z₀ =
          ((Real.log ‖w‖ - Real.log ‖w₀‖ : ℝ) : ℂ) + ((a - (θ₀ + Real.pi) : ℝ) : ℂ) * I := by
        dsimp only [z₀]; push_cast; ring
      rw [hdiff]
      calc ‖((Real.log ‖w‖ - Real.log ‖w₀‖ : ℝ) : ℂ) + ((a - (θ₀ + Real.pi) : ℝ) : ℂ) * I‖
          ≤ ‖((Real.log ‖w‖ - Real.log ‖w₀‖ : ℝ) : ℂ)‖ +
              ‖((a - (θ₀ + Real.pi) : ℝ) : ℂ) * I‖ := norm_add_le _ _
        _ = |Real.log ‖w‖ - Real.log ‖w₀‖| + |a - (θ₀ + Real.pi)| := by
            rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
              Real.norm_eq_abs, Complex.norm_I, mul_one]
        _ < δu / 2 + δa := add_lt_add hlog_close ha
        _ ≤ δu := by
            have hδa_u : δa ≤ δu / 2 := (min_le_left _ _).trans (min_le_left _ _)
            linarith
    let t : ℝ := (Complex.arg w + Real.pi) / (2 * Real.pi)
    let p₁ : ℂ := (Real.log ‖w‖ : ℂ) + ((θ₀ + 2 * Real.pi + Complex.arg w : ℝ) : ℂ) * I
    let p₂ : ℂ := (Real.log ‖w‖ : ℂ) + ((θ₀ + Complex.arg w : ℝ) : ℂ) * I
    have ht_nn : 0 ≤ t := div_nonneg (by linarith [Complex.neg_pi_lt_arg w]) (by positivity)
    have ht_le : t ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [Complex.arg_le_pi w])
    rw [Real.dist_eq, hval0]
    change |(1 - t) * u p₁ + t * u p₂ - u z₀| < ε
    have hsplit : (1 - t) * u p₁ + t * u p₂ - u z₀ =
        (1 - t) * (u p₁ - u z₀) + t * (u p₂ - u z₀) := by ring
    rw [hsplit]
    have hle_tri : |(1 - t) * (u p₁ - u z₀) + t * (u p₂ - u z₀)| ≤
        (1 - t) * |u p₁ - u z₀| + t * |u p₂ - u z₀| := by
      calc |(1 - t) * (u p₁ - u z₀) + t * (u p₂ - u z₀)|
          ≤ |(1 - t) * (u p₁ - u z₀)| + |t * (u p₂ - u z₀)| := abs_add_le _ _
        _ = (1 - t) * |u p₁ - u z₀| + t * |u p₂ - u z₀| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg ht_nn]
    have hM_diff : ∀ p ∈ cm1SpanningLogBox θ₀ r₀ ρ, |u p - u z₀| ≤ 2 * M := fun p hp =>
      (abs_sub _ _).trans (by linarith [hM p hp, hM z₀ hz₀_box])
    by_cases hsign : 0 ≤ Complex.arg w
    · -- Near `+π`: `1 - t < δa / (2π)` and `p₂` is close to `z₀`.
      rw [abs_of_nonneg hsign] at habs_arg_gt
      have hdiff_arg : |θ₀ + Complex.arg w - (θ₀ + Real.pi)| < δa := by
        rw [show θ₀ + Complex.arg w - (θ₀ + Real.pi) = -(Real.pi - Complex.arg w) by ring,
          abs_neg, abs_of_nonneg (by linarith [Complex.arg_le_pi w])]
        linarith
      have hu2_close : |u p₂ - u z₀| < ε / 2 := by
        simpa only [Real.dist_eq, p₂] using hδu hmemw.1 (hdist_pt _ hdiff_arg)
      have h1mt_lt : 1 - t < ε / (4 * M) := by
        have h1 : 1 - t = (Real.pi - Complex.arg w) / (2 * Real.pi) := by
          dsimp only [t]; field_simp [Real.pi_pos.ne']; ring
        rw [h1]
        have h2 : (Real.pi - Complex.arg w) / (2 * Real.pi) < δa / (2 * Real.pi) :=
          div_lt_div_of_pos_right (by linarith) (by positivity)
        have h3 : δa / (2 * Real.pi) ≤ (Real.pi * ε / (4 * M)) / (2 * Real.pi) :=
          div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
        have h4 : (Real.pi * ε / (4 * M)) / (2 * Real.pi) = ε / (8 * M) := by
          field_simp [Real.pi_pos.ne', hM_pos.ne']; ring
        have h5 : ε / (8 * M) < ε / (4 * M) := by
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
        linarith
      have hterm1 : (1 - t) * |u p₁ - u z₀| < ε / 2 := by
        calc (1 - t) * |u p₁ - u z₀| ≤ (1 - t) * (2 * M) :=
              mul_le_mul_of_nonneg_left (hM_diff p₁ hmemw.2) (by linarith)
          _ < (ε / (4 * M)) * (2 * M) := mul_lt_mul_of_pos_right h1mt_lt (by positivity)
          _ = ε / 2 := by field_simp [hM_pos.ne']; ring
      have hterm2 : t * |u p₂ - u z₀| ≤ ε / 2 := by
        calc t * |u p₂ - u z₀| ≤ 1 * |u p₂ - u z₀| :=
              mul_le_mul_of_nonneg_right ht_le (abs_nonneg _)
          _ ≤ ε / 2 := by linarith
      linarith
    · -- Near `-π`: `t < δa / (2π)` and `p₁` is close to `z₀`.
      push Not at hsign
      rw [abs_of_neg hsign] at habs_arg_gt
      have hdiff_arg : |θ₀ + 2 * Real.pi + Complex.arg w - (θ₀ + Real.pi)| < δa := by
        rw [show θ₀ + 2 * Real.pi + Complex.arg w - (θ₀ + Real.pi) = Real.pi + Complex.arg w by ring,
          abs_of_pos (by linarith [Complex.neg_pi_lt_arg w])]
        linarith
      have hu1_close : |u p₁ - u z₀| < ε / 2 := by
        simpa only [Real.dist_eq, p₁] using hδu hmemw.2 (hdist_pt _ hdiff_arg)
      have ht_lt : t < ε / (4 * M) := by
        have h2 : t < δa / (2 * Real.pi) :=
          div_lt_div_of_pos_right (by linarith) (by positivity)
        have h3 : δa / (2 * Real.pi) ≤ (Real.pi * ε / (4 * M)) / (2 * Real.pi) :=
          div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
        have h4 : (Real.pi * ε / (4 * M)) / (2 * Real.pi) = ε / (8 * M) := by
          field_simp [Real.pi_pos.ne', hM_pos.ne']; ring
        have h5 : ε / (8 * M) < ε / (4 * M) := by
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
        linarith
      have hterm1 : (1 - t) * |u p₁ - u z₀| ≤ ε / 2 := by
        calc (1 - t) * |u p₁ - u z₀| ≤ 1 * |u p₁ - u z₀| :=
              mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
          _ ≤ ε / 2 := by linarith
      have hterm2 : t * |u p₂ - u z₀| < ε / 2 := by
        calc t * |u p₂ - u z₀| ≤ t * (2 * M) :=
              mul_le_mul_of_nonneg_left (hM_diff p₂ hmemw.1) ht_nn
          _ < (ε / (4 * M)) * (2 * M) := mul_lt_mul_of_pos_right ht_lt (by positivity)
          _ = ε / 2 := by field_simp [hM_pos.ne']; ring
      linarith

/-- Global continuity of `cm1SpanningHeight u θ₀ r₀ ρ` on all of `ℂ`. -/
theorem cm1SpanningHeight_continuous {u : ℂ → ℝ} {θ₀ r₀ ρ : ℝ}
    (hr₀ : 0 < r₀) (hρ : r₀ ≤ ρ)
    (hu : ContinuousOn u (cm1SpanningLogBox θ₀ r₀ ρ)) :
    Continuous (cm1SpanningHeight u θ₀ r₀ ρ) := by
  have hann := cm1SpanningAnnulus_continuousOn hr₀ hρ hu
  have hu_bdd : ∃ M : ℝ, 0 < M ∧ ∀ z ∈ cm1SpanningLogBox θ₀ r₀ ρ, |u z| ≤ M := by
    obtain ⟨M₀, hM₀⟩ :=
      ((cm1SpanningLogBox_isCompact θ₀ r₀ ρ).image_of_continuousOn hu).isBounded.subset_ball (0 : ℝ)
    refine ⟨max M₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun z hz => ?_⟩
    exact (by simpa [Real.dist_eq] using mem_ball.mp (hM₀ ⟨z, hz, rfl⟩) : |u z| < M₀).le.trans
      (le_max_left _ _)
  obtain ⟨M, hM_pos, hM⟩ := hu_bdd
  have hrad_mem : ∀ w : ℂ, w ≠ 0 →
      r₀ ≤ ‖((max r₀ (min ρ ‖w‖) / ‖w‖) : ℝ) • w‖ ∧
      ‖((max r₀ (min ρ ‖w‖) / ‖w‖) : ℝ) • w‖ ≤ ρ := by
    intro w hw
    have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hcl_pos : 0 < max r₀ (min ρ ‖w‖) := lt_of_lt_of_le hr₀ (le_max_left _ _)
    have hnorm : ‖((max r₀ (min ρ ‖w‖) / ‖w‖) : ℝ) • w‖ = max r₀ (min ρ ‖w‖) := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hcl_pos.le hwpos.le),
        div_mul_cancel₀ _ hwpos.ne']
    rw [hnorm]
    exact ⟨le_max_left _ _, max_le hρ (min_le_left _ _)⟩
  rw [continuous_iff_continuousAt]
  intro w₀
  by_cases hw0 : w₀ = 0
  · subst hw0
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨min r₀ (r₀ * ε / M), lt_min hr₀ (by positivity), fun w hw => ?_⟩
    rw [dist_zero_right] at hw
    rw [Real.dist_eq]
    unfold cm1SpanningHeight
    simp only [↓reduceIte, sub_zero]
    by_cases hwz : w = 0
    · simp [hwz, hε]
    · simp only [hwz, ↓reduceIte]
      have hrm := hrad_mem w hwz
      have hmem := cm1SpanningAnnulus_mem_logBox (θ₀ := θ₀) hr₀ hrm.1 hrm.2
      have harg_t : 0 ≤ (Complex.arg (((max r₀ (min ρ ‖w‖) / ‖w‖) : ℝ) • w) + Real.pi) / (2 * Real.pi) ∧
          (Complex.arg (((max r₀ (min ρ ‖w‖) / ‖w‖) : ℝ) • w) + Real.pi) / (2 * Real.pi) ≤ 1 :=
        ⟨div_nonneg (by linarith [Complex.neg_pi_lt_arg (((max r₀ (min ρ ‖w‖) / ‖w‖) : ℝ) • w)])
          (by positivity),
          (div_le_one (by positivity)).mpr
            (by linarith [Complex.arg_le_pi (((max r₀ (min ρ ‖w‖) / ‖w‖) : ℝ) • w)])⟩
      have hann_le : |cm1SpanningAnnulus u θ₀ (((max r₀ (min ρ ‖w‖) / ‖w‖) : ℝ) • w)| ≤ M := by
        unfold cm1SpanningAnnulus
        set t := (Complex.arg (((max r₀ (min ρ ‖w‖) / ‖w‖) : ℝ) • w) + Real.pi) / (2 * Real.pi)
        calc |(1 - t) * u _ + t * u _|
            ≤ |(1 - t) * u _| + |t * u _| := abs_add_le _ _
          _ = (1 - t) * |u _| + t * |u _| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [harg_t.2]), abs_of_nonneg harg_t.1]
          _ ≤ (1 - t) * M + t * M := add_le_add
              (mul_le_mul_of_nonneg_left (hM _ hmem.2) (by linarith [harg_t.2]))
              (mul_le_mul_of_nonneg_left (hM _ hmem.1) harg_t.1)
          _ = M := by ring
      have hmin_nn : 0 ≤ min 1 (‖w‖ / r₀) := le_min zero_le_one (div_nonneg (norm_nonneg w) hr₀.le)
      rw [abs_mul, abs_of_nonneg hmin_nn]
      calc min 1 (‖w‖ / r₀) * |cm1SpanningAnnulus u θ₀ _|
          ≤ (‖w‖ / r₀) * M := mul_le_mul (min_le_right _ _) hann_le (abs_nonneg _) (div_nonneg (norm_nonneg w) hr₀.le)
        _ < (r₀ * ε / M / r₀) * M := by
            refine mul_lt_mul_of_pos_right (div_lt_div_of_pos_right (hw.trans_le (min_le_right _ _)) hr₀) hM_pos
        _ = ε := by field_simp [hr₀.ne', hM_pos.ne']
  · -- At `w₀ ≠ 0`, `cm1SpanningHeight` agrees on `{w ≠ 0}` with a composition of continuous maps.
    let rad : ℂ → ℂ := fun w => ((max r₀ (min ρ ‖w‖) / ‖w‖) : ℝ) • w
    have hrad_c : ContinuousAt rad w₀ :=
      ((continuous_const.max (continuous_const.min continuous_norm)).continuousAt.div
        continuous_norm.continuousAt (norm_ne_zero_iff.mpr hw0)).smul continuousAt_id
    have hann_rad : ContinuousAt (fun w => cm1SpanningAnnulus u θ₀ (rad w)) w₀ := by
      have h1 := (hann (rad w₀) (hrad_mem w₀ hw0)).comp (f := rad) hrad_c.continuousWithinAt
        (s := {w : ℂ | w ≠ 0}) (fun w hw => hrad_mem w hw)
      exact h1.continuousAt (isOpen_ne.mem_nhds hw0)
    have hsc_c : ContinuousAt (fun w : ℂ => min 1 (‖w‖ / r₀)) w₀ :=
      (continuous_const.min (continuous_norm.div_const r₀)).continuousAt
    have hprod_c := hsc_c.mul hann_rad
    refine hprod_c.congr ?_
    filter_upwards [isOpen_ne.mem_nhds hw0] with w hw
    simp [cm1SpanningHeight, hw, rad]

/-- Global uniform bound `|cm1SpanningHeight u θ₀ r₀ ρ w| ≤ M` whenever `|u| ≤ M` on the box. -/
lemma cm1SpanningHeight_abs_le {u : ℂ → ℝ} {θ₀ r₀ ρ M : ℝ} (hr₀ : 0 < r₀) (hρ : r₀ ≤ ρ)
    (hM0 : 0 ≤ M) (huM : ∀ z ∈ cm1SpanningLogBox θ₀ r₀ ρ, |u z| ≤ M) (w : ℂ) :
    |cm1SpanningHeight u θ₀ r₀ ρ w| ≤ M := by
  unfold cm1SpanningHeight
  by_cases hw : w = 0
  · simp [hw, hM0]
  · simp only [hw, ↓reduceIte]
    have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hcl_pos : 0 < max r₀ (min ρ ‖w‖) := lt_of_lt_of_le hr₀ (le_max_left _ _)
    let z : ℂ := ((max r₀ (min ρ ‖w‖) / ‖w‖) : ℝ) • w
    have hz_norm : ‖z‖ = max r₀ (min ρ ‖w‖) := by
      dsimp only [z]
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hcl_pos.le hwpos.le),
        div_mul_cancel₀ _ hwpos.ne']
    have hmem := cm1SpanningAnnulus_mem_logBox (θ₀ := θ₀) hr₀ (hz_norm ▸ le_max_left r₀ (min ρ ‖w‖))
      (hz_norm ▸ max_le hρ (min_le_left ρ ‖w‖))
    set t : ℝ := (Complex.arg z + Real.pi) / (2 * Real.pi)
    have ht0 : 0 ≤ t := div_nonneg (by linarith [Complex.neg_pi_lt_arg z]) (by positivity)
    have ht1 : t ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [Complex.arg_le_pi z])
    have hann_le : |cm1SpanningAnnulus u θ₀ z| ≤ M := by
      unfold cm1SpanningAnnulus
      calc |(1 - t) * u _ + t * u _|
          ≤ |(1 - t) * u _| + |t * u _| := abs_add_le _ _
        _ = (1 - t) * |u _| + t * |u _| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg ht0]
        _ ≤ (1 - t) * M + t * M := add_le_add
            (mul_le_mul_of_nonneg_left (huM _ hmem.2) (by linarith))
            (mul_le_mul_of_nonneg_left (huM _ hmem.1) ht0)
        _ = M := by ring
    have hmin0 : 0 ≤ min 1 (‖w‖ / r₀) := le_min zero_le_one (div_nonneg (norm_nonneg w) hr₀.le)
    rw [abs_mul, abs_of_nonneg hmin0]
    calc min 1 (‖w‖ / r₀) * |cm1SpanningAnnulus u θ₀ z|
        ≤ 1 * M := mul_le_mul (min_le_left _ _) hann_le (abs_nonneg _) zero_le_one
      _ = M := one_mul M

/-- Strict sandwich: on `r₀ ≤ ‖w‖ ≤ ρ`, `cm1SpanningHeight u θ₀ r₀ ρ w` lies strictly between
any `lo` and `hi` strictly bracketing both `u(log ‖w‖ + (θ₀ + arg w) i)` and
`u(log ‖w‖ + (θ₀ + 2π + arg w) i)`. -/
lemma cm1SpanningHeight_strict_between {u : ℂ → ℝ} {θ₀ r₀ ρ lo hi : ℝ}
    (hr₀ : 0 < r₀) {w : ℂ} (hlo : r₀ ≤ ‖w‖) (hhi : ‖w‖ ≤ ρ)
    (h1_lo : lo < u ((Real.log ‖w‖ : ℂ) + ((θ₀ + Complex.arg w : ℝ) : ℂ) * I))
    (h2_lo : lo < u ((Real.log ‖w‖ : ℂ) + ((θ₀ + 2 * Real.pi + Complex.arg w : ℝ) : ℂ) * I))
    (h1_hi : u ((Real.log ‖w‖ : ℂ) + ((θ₀ + Complex.arg w : ℝ) : ℂ) * I) < hi)
    (h2_hi : u ((Real.log ‖w‖ : ℂ) + ((θ₀ + 2 * Real.pi + Complex.arg w : ℝ) : ℂ) * I) < hi) :
    lo < cm1SpanningHeight u θ₀ r₀ ρ w ∧ cm1SpanningHeight u θ₀ r₀ ρ w < hi := by
  rw [cm1SpanningHeight_eq_annulus hr₀ hlo hhi]
  unfold cm1SpanningAnnulus
  set t : ℝ := (Complex.arg w + Real.pi) / (2 * Real.pi)
  have ht0 : 0 ≤ t := div_nonneg (by linarith [Complex.neg_pi_lt_arg w]) (by positivity)
  have ht1 : t ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [Complex.arg_le_pi w])
  constructor
  · rcases eq_or_lt_of_le ht0 with h0 | hpos
    · rw [← h0]; linarith
    · nlinarith
  · rcases eq_or_lt_of_le ht0 with h0 | hpos
    · rw [← h0]; linarith
    · nlinarith

/-! ## 3. Euclidean rigid-motion normalization (horizontal rotation & vertical flip) -/

/-- Horizontal rotation by angle `φ` in the `(x₀, x₁)`-plane fixing `x₂`. -/
def cm1HorizontalRotationCLE (φ : ℝ) : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v =>
        ![Real.cos φ * v 0 - Real.sin φ * v 1, Real.sin φ * v 0 + Real.cos φ * v 1, v 2]
      invFun := fun v =>
        ![Real.cos φ * v 0 + Real.sin φ * v 1, -Real.sin φ * v 0 + Real.cos φ * v 1, v 2]
      map_add' := fun a b => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c a => by ext i; fin_cases i <;> simp <;> ring
      left_inv := fun v => by
        ext i; fin_cases i
        · change Real.cos φ * (Real.cos φ * v 0 - Real.sin φ * v 1) +
              Real.sin φ * (Real.sin φ * v 0 + Real.cos φ * v 1) = v 0
          linear_combination v 0 * Real.cos_sq_add_sin_sq φ
        · change -Real.sin φ * (Real.cos φ * v 0 - Real.sin φ * v 1) +
              Real.cos φ * (Real.sin φ * v 0 + Real.cos φ * v 1) = v 1
          linear_combination v 1 * Real.cos_sq_add_sin_sq φ
        · rfl
      right_inv := fun v => by
        ext i; fin_cases i
        · change Real.cos φ * (Real.cos φ * v 0 + Real.sin φ * v 1) -
              Real.sin φ * (-Real.sin φ * v 0 + Real.cos φ * v 1) = v 0
          linear_combination v 0 * Real.cos_sq_add_sin_sq φ
        · change Real.sin φ * (Real.cos φ * v 0 + Real.sin φ * v 1) +
              Real.cos φ * (-Real.sin φ * v 0 + Real.cos φ * v 1) = v 1
          linear_combination v 1 * Real.cos_sq_add_sin_sq φ
        · rfl }

lemma cm1HorizontalRotationCLE_orthogonal (φ : ℝ) (a b : Fin 3 → ℝ) :
    cm1HorizontalRotationCLE φ a ⬝ᵥ cm1HorizontalRotationCLE φ b = a ⬝ᵥ b := by
  simp only [dotProduct, Fin.sum_univ_three]
  change (Real.cos φ * a 0 - Real.sin φ * a 1) * (Real.cos φ * b 0 - Real.sin φ * b 1) +
      (Real.sin φ * a 0 + Real.cos φ * a 1) * (Real.sin φ * b 0 + Real.cos φ * b 1) +
      a 2 * b 2 = a 0 * b 0 + a 1 * b 1 + a 2 * b 2
  linear_combination (a 0 * b 0 + a 1 * b 1) * Real.cos_sq_add_sin_sq φ

/-- Vertical reflection `(x₀, x₁, x₂) ↦ (x₀, x₁, -x₂)`. -/
def cm1VerticalFlipCLE : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => ![v 0, v 1, -v 2]
      invFun := fun v => ![v 0, v 1, -v 2]
      map_add' := fun a b => by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c a => by ext i; fin_cases i <;> simp
      left_inv := fun v => by ext i; fin_cases i <;> simp
      right_inv := fun v => by ext i; fin_cases i <;> simp }

lemma cm1VerticalFlipCLE_orthogonal (a b : Fin 3 → ℝ) :
    cm1VerticalFlipCLE a ⬝ᵥ cm1VerticalFlipCLE b = a ⬝ᵥ b := by
  simp only [dotProduct, Fin.sum_univ_three]
  change a 0 * b 0 + a 1 * b 1 + (-a 2) * (-b 2) = a 0 * b 0 + a 1 * b 1 + a 2 * b 2
  ring

/-- Any orthogonal affine motion `v ↦ o + L v` preserves closed embeddings, regular immersion
charts, vanishing mean curvature, Euclidean distances, and sphere transversality. -/
theorem cm1_orthogonal_affine_preserves_minimal_surface {M : Type*} [TopologicalSpace M]
    [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ}
    (embedded : IsClosedEmbedding Y)
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (minimal : ∀ q, coordinateMeanCurvature (Y ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0)
    (L : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (orth : ∀ a b, L a ⬝ᵥ L b = a ⬝ᵥ b) (o : Fin 3 → ℝ) :
    let Y' : M → Fin 3 → ℝ := fun q => o + L (Y q)
    IsClosedEmbedding Y' ∧
    (∀ q, RegularImmersionChart Y' (chartAt ℂ q)) ∧
    (∀ q, coordinateMeanCurvature (Y' ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0) ∧
    (∀ a b : Fin 3 → ℝ,
      dist (coordinateToEuclidean (o + L a)) (coordinateToEuclidean (o + L b)) =
        dist (coordinateToEuclidean a) (coordinateToEuclidean b)) ∧
    (∀ (c : Fin 3 → ℝ) (R : ℝ),
      (∀ q : M, dist (coordinateToEuclidean (Y q)) (coordinateToEuclidean c) = R →
        ∃ a : M, q ∈ (chartAt ℂ a).source ∧ ∃ v : ℂ,
          ⟪coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ a).symm) ((chartAt ℂ a) q) v),
            coordinateToEuclidean c - coordinateToEuclidean (Y q)⟫ ≠ 0) →
      ∀ q : M, dist (coordinateToEuclidean (Y' q)) (coordinateToEuclidean (o + L c)) = R →
        ∃ a : M, q ∈ (chartAt ℂ a).source ∧ ∃ v : ℂ,
          ⟪coordinateToEuclidean (fderiv ℝ (Y' ∘ (chartAt ℂ a).symm) ((chartAt ℂ a) q) v),
            coordinateToEuclidean (o + L c) - coordinateToEuclidean (Y' q)⟫ ≠ 0) := by
  intro Y'
  have hinner : ∀ u v : Fin 3 → ℝ,
      ⟪coordinateToEuclidean (L u), coordinateToEuclidean (L v)⟫ =
        ⟪coordinateToEuclidean u, coordinateToEuclidean v⟫ := by
    intro u v
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    change ∑ i : Fin 3, L v i * L u i = ∑ i : Fin 3, v i * u i
    exact orth v u
  have hdist : ∀ a b : Fin 3 → ℝ,
      dist (coordinateToEuclidean (o + L a)) (coordinateToEuclidean (o + L b)) =
        dist (coordinateToEuclidean a) (coordinateToEuclidean b) := by
    intro a b
    have hsub : coordinateToEuclidean (o + L a) - coordinateToEuclidean (o + L b) =
        coordinateToEuclidean (L (a - b)) := by
      ext i; simp [coordinateToEuclidean, map_sub]
    have hsub0 : coordinateToEuclidean a - coordinateToEuclidean b =
        coordinateToEuclidean (a - b) := by
      ext i; simp [coordinateToEuclidean]
    rw [dist_eq_norm, dist_eq_norm, hsub, hsub0]
    have hsq : ‖coordinateToEuclidean (L (a - b))‖ ^ 2 = ‖coordinateToEuclidean (a - b)‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hinner]
    nlinarith [norm_nonneg (coordinateToEuclidean (L (a - b))),
      norm_nonneg (coordinateToEuclidean (a - b))]
  let haff_homeo : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ) :=
    L.toHomeomorph.trans (Homeomorph.addLeft o)
  have hemb : IsClosedEmbedding Y' := by
    have hEq : Y' = haff_homeo ∘ Y := funext fun q => rfl
    rw [hEq]
    exact haff_homeo.isClosedEmbedding.comp embedded
  have hreg : ∀ q, RegularImmersionChart Y' (chartAt ℂ q) := by
    intro q z hz
    obtain ⟨hsm, hinj⟩ := regular q z hz
    have hsm' : ContDiffAt ℝ ∞ (Y' ∘ (chartAt ℂ q).symm) z :=
      contDiffAt_const.add (L.contDiff.contDiffAt.comp z hsm)
    have hfd : fderiv ℝ (Y' ∘ (chartAt ℂ q).symm) z =
        L.toContinuousLinearMap.comp (fderiv ℝ (Y ∘ (chartAt ℂ q).symm) z) := by
      have h1 : Y' ∘ (chartAt ℂ q).symm = fun w => o + (L ∘ (Y ∘ (chartAt ℂ q).symm)) w := rfl
      rw [h1, fderiv_const_add, L.comp_fderiv]
    refine ⟨hsm', ?_⟩
    rw [hfd]
    exact L.injective.comp hinj
  have hmin : ∀ q, coordinateMeanCurvature (Y' ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) = 0 :=
    fun q => coordinate_minimal_orthogonal_affine L orth o (minimal q)
  refine ⟨hemb, hreg, hmin, hdist, ?_⟩
  intro c R htrans q hqR
  rw [hdist (Y q) c] at hqR
  obtain ⟨a, ha, v, hv⟩ := htrans q hqR
  refine ⟨a, ha, v, ?_⟩
  have hfd : fderiv ℝ (Y' ∘ (chartAt ℂ a).symm) ((chartAt ℂ a) q) v =
      L (fderiv ℝ (Y ∘ (chartAt ℂ a).symm) ((chartAt ℂ a) q) v) := by
    have h1 : Y' ∘ (chartAt ℂ a).symm = fun w => o + (L ∘ (Y ∘ (chartAt ℂ a).symm)) w := rfl
    rw [h1, fderiv_const_add, L.comp_fderiv]; rfl
  have hdiff : coordinateToEuclidean (o + L c) - coordinateToEuclidean (Y' q) =
      coordinateToEuclidean (L (c - Y q)) := by
    ext i; simp [Y', coordinateToEuclidean, map_sub]
  have hdiff0 : coordinateToEuclidean c - coordinateToEuclidean (Y q) =
      coordinateToEuclidean (c - Y q) := by
    ext i; simp [coordinateToEuclidean]
  rw [hfd, hdiff, hinner, ← hdiff0]
  exact hv

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_green_disk_harmonic_conformal_chart
#print axioms TwoAxisHelicoid.cm1SpanningAnnulus_continuousOn
#print axioms TwoAxisHelicoid.cm1SpanningHeight_continuous
#print axioms TwoAxisHelicoid.cm1SpanningHeight_abs_le
#print axioms TwoAxisHelicoid.cm1SpanningHeight_strict_between
#print axioms TwoAxisHelicoid.cm1HorizontalRotationCLE_orthogonal
#print axioms TwoAxisHelicoid.cm1VerticalFlipCLE_orthogonal
#print axioms TwoAxisHelicoid.cm1_orthogonal_affine_preserves_minimal_surface
