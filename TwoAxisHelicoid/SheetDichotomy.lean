import TwoAxisHelicoid.SurfaceSheetSeparation
import TwoAxisHelicoid.RegularProjectionLocalChart
import TwoAxisHelicoid.EmbeddedMinimalParametrization

/-!
# Same sheet or disjoint sheets

Two curvature-scale sheets of one embedded surface that come close are either disjoint or the
second one lies on the first. This "same sheet or disjoint sheets" dichotomy at curvature scale
is used by the first-hit function of CM II Lemma 2.15 (the hit sheet is disjoint from the base
sheet, so the tilt bound (2.12) applies) and by the packing of upper balls.

* `UniformTangentGraph.projected_differential_injective`: along a sheet, the projection to its
  reference plane restricted to the tangent plane of the surface is injective.
* `UniformTangentGraph.parameter_image_mem_nhds`: the parametrization of a sheet maps open
  sets to neighbourhoods in `M` (by `regular_projection_local_chart` and
  `local_projection_section_image_mem_nhds`), so `G.parameter '' ball 0 r` is open.
* `uniformTangentGraph_same_sheet_or_disjoint`: if `‖Y p₂ - Y p₁‖ ≤ ρ` and
  `4 r₂ + ρ < R₁`, then either the sheets are disjoint, or `p₂` lies on the first sheet. The proof
  is a clopen argument in the (connected) parameter ball of the second sheet. The parameter
  over which a point of the second sheet would meet the first is the projection
  `α b = P₁(Y(G₂ b) - Y p₁)`; meeting is the closed condition `Y(G₁(α b)) = Y(G₂ b)`, and it is
  open because the first sheet is open in `M`.
* `normal_hit_not_on_sheet`: a point at nonzero height on the normal line of `p₁` is not on
  the sheet of `p₁`. So the hit sheet of the first-hit function is disjoint from the base sheet.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Metric Filter Topology Complex
open scoped Topology ContDiff RealInnerProductSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] {Y : M → Fin 3 → ℝ}
  {N : M → SurfaceEuclideanSpace}

namespace UniformTangentGraph

/-- Along a sheet, the projected differential of the surface is injective. -/
theorem projected_differential_injective {p : M} {B r : ℝ} (G : UniformTangentGraph Y N p B r)
    (embedded : IsEmbedding Y) (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (unit : ‖N p‖ = 1) {a : normalReferencePlane (N p)} (ha : a ∈ ball 0 r) :
    Function.Injective ((normalReferencePlane (N p)).orthogonalProjectionOnto.comp
      (coordinateToEuclidean.comp (fderiv ℝ (Y ∘ (chartAt ℂ (G.parameter a)).symm)
        ((chartAt ℂ (G.parameter a)) (G.parameter a))))) := by
  obtain ⟨q, hq⟩ : ∃ q, q = G.parameter a := ⟨_, rfl⟩
  rw [← hq]
  let e := chartAt ℂ q
  let K := normalReferencePlane (N p)
  let P := K.orthogonalProjectionOnto
  have source : q ∈ e.source := mem_chart_source ℂ q
  have smoothE : ContDiffAt ℝ ∞ ((coordinateToEuclidean ∘ Y) ∘ G.parameter) a := G.smooth a ha
  have smoothX : ContDiffAt ℝ ∞ (Y ∘ G.parameter) a := by
    have h := surfaceCartesianEquiv.contDiff.contDiffAt.comp a smoothE
    have e2 : (surfaceCartesianEquiv ∘ ((coordinateToEuclidean ∘ Y) ∘ G.parameter)) =
        Y ∘ G.parameter := by
      funext a'
      exact surfaceCartesian_toEuclidean _
    rwa [e2] at h
  have inside : G.parameter a ∈ e.source := by rw [← hq]; exact source
  have ψsmooth : ContDiffAt ℝ ∞ (e ∘ G.parameter) a :=
    embedded_surface_parameter_chart_smooth embedded (regular q) inside smoothX
  have cont : ContinuousAt G.parameter a :=
    (G.continuous a ha).continuousAt (isOpen_ball.mem_nhds ha)
  have near : ∀ᶠ a' in 𝓝 a, G.parameter a' ∈ e.source :=
    cont.eventually (e.open_source.mem_nhds inside)
  have factor : (coordinateToEuclidean ∘ Y ∘ G.parameter) =ᶠ[𝓝 a]
      (coordinateToEuclidean ∘ Y ∘ e.symm) ∘ (e ∘ G.parameter) := by
    filter_upwards [near] with a' ha'
    show coordinateToEuclidean (Y (G.parameter a')) =
      coordinateToEuclidean (Y (e.symm (e (G.parameter a'))))
    rw [e.left_inv ha']
  have proj : (fun a' => P (coordinateToEuclidean (Y (G.parameter a')) -
      coordinateToEuclidean (Y p))) =ᶠ[𝓝 a] id := by
    filter_upwards [isOpen_ball.mem_nhds ha] with a' ha'
    exact G.projection a' ha'
  have eqa : e (G.parameter a) = e q := by rw [hq]
  have dZ : HasFDerivAt (coordinateToEuclidean ∘ Y ∘ e.symm)
      (coordinateToEuclidean.comp (fderiv ℝ (Y ∘ e.symm) (e q))) ((e ∘ G.parameter) a) := by
    show HasFDerivAt (coordinateToEuclidean ∘ Y ∘ e.symm)
      (coordinateToEuclidean.comp (fderiv ℝ (Y ∘ e.symm) (e q))) (e (G.parameter a))
    rw [eqa]
    exact coordinateToEuclidean.hasFDerivAt.comp (e q)
      (((regular q) (e q) (e.map_source source)).1.differentiableAt (by simp)).hasFDerivAt
  have dψ : HasFDerivAt (e ∘ G.parameter) (fderiv ℝ (e ∘ G.parameter) a) a :=
    (ψsmooth.differentiableAt (by simp)).hasFDerivAt
  have dX : HasFDerivAt (coordinateToEuclidean ∘ Y ∘ G.parameter)
      ((coordinateToEuclidean.comp (fderiv ℝ (Y ∘ e.symm) (e q))).comp
        (fderiv ℝ (e ∘ G.parameter) a)) a :=
    (dZ.comp a dψ).congr_of_eventuallyEq factor
  have dP : HasFDerivAt (fun a' => P (coordinateToEuclidean (Y (G.parameter a')) -
      coordinateToEuclidean (Y p)))
      (P.comp ((coordinateToEuclidean.comp (fderiv ℝ (Y ∘ e.symm) (e q))).comp
        (fderiv ℝ (e ∘ G.parameter) a))) a :=
    P.hasFDerivAt.comp a (dX.sub_const _)
  have idEq : P.comp ((coordinateToEuclidean.comp (fderiv ℝ (Y ∘ e.symm) (e q))).comp
      (fderiv ℝ (e ∘ G.parameter) a)) = ContinuousLinearMap.id ℝ K :=
    dP.unique ((hasFDerivAt_id a).congr_of_eventuallyEq proj)
  have surj : Function.Surjective
      (P.comp (coordinateToEuclidean.comp (fderiv ℝ (Y ∘ e.symm) (e q)))) := by
    intro k
    refine ⟨fderiv ℝ (e ∘ G.parameter) a k, ?_⟩
    have := congrArg (fun F : K →L[ℝ] K => F k) idEq
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using this
  have dims : Module.finrank ℝ ℂ = Module.finrank ℝ K :=
    Complex.finrank_real_complex.trans (normalReferencePlane_finrank unit).symm
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims
    (f := (P.comp (coordinateToEuclidean.comp (fderiv ℝ (Y ∘ e.symm) (e q)))).toLinearMap)).mpr
    surj

/-- The parametrization of a sheet maps open subsets of its ball to neighbourhoods in `M`. -/
theorem parameter_image_mem_nhds {p : M} {B r : ℝ} (G : UniformTangentGraph Y N p B r)
    (embedded : IsEmbedding Y) (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (unit : ‖N p‖ = 1) {U : Set (normalReferencePlane (N p))} (openU : IsOpen U)
    (sub : U ⊆ ball 0 r) {a : normalReferencePlane (N p)} (ha : a ∈ U) :
    G.parameter '' U ∈ 𝓝 (G.parameter a) := by
  have har : a ∈ ball 0 r := sub ha
  obtain ⟨k, hk, agrees⟩ := regular_projection_local_chart (regular (G.parameter a))
    (mem_chart_source ℂ _) (c := coordinateToEuclidean (Y p)) unit
    (G.projected_differential_injective embedded regular unit har)
  exact local_projection_section_image_mem_nhds (f := G.parameter)
    (g := fun w => (normalReferencePlane (N p)).orthogonalProjectionOnto
      (coordinateToEuclidean (Y w) - coordinateToEuclidean (Y p)))
    openU ha ((G.continuous a har).continuousAt (isOpen_ball.mem_nhds har))
    (fun v hv => G.projection v (sub hv)) k hk agrees

/-- The image of the parameter ball of a sheet is open in `M`. -/
theorem parameter_image_isOpen {p : M} {B r : ℝ} (G : UniformTangentGraph Y N p B r)
    (embedded : IsEmbedding Y) (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (unit : ‖N p‖ = 1) : IsOpen (G.parameter '' ball (0 : normalReferencePlane (N p)) r) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨a, ha, rfl⟩
  exact G.parameter_image_mem_nhds embedded regular unit isOpen_ball subset_rfl ha

end UniformTangentGraph

/-- **Same sheet or disjoint sheets.** -/
theorem uniformTangentGraph_same_sheet_or_disjoint {p₁ p₂ : M} {B R₁ r₂ ρ : ℝ}
    (G₁ : UniformTangentGraph Y N p₁ B R₁) (G₂ : UniformTangentGraph Y N p₂ B r₂)
    (embedded : IsEmbedding Y) (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    (unit₁ : ‖N p₁‖ = 1) (r₂pos : 0 < r₂)
    (close : ‖coordinateToEuclidean (Y p₂) - coordinateToEuclidean (Y p₁)‖ ≤ ρ)
    (fits : 4 * r₂ + ρ < R₁) :
    (∀ a ∈ ball (0 : normalReferencePlane (N p₁)) R₁,
      ∀ b ∈ ball (0 : normalReferencePlane (N p₂)) r₂, G₁.parameter a ≠ G₂.parameter b) ∨
      p₂ ∈ G₁.parameter '' ball (0 : normalReferencePlane (N p₁)) R₁ := by
  by_cases hmeet : ∃ a ∈ ball (0 : normalReferencePlane (N p₁)) R₁,
      ∃ b ∈ ball (0 : normalReferencePlane (N p₂)) r₂, G₁.parameter a = G₂.parameter b
  swap
  · left
    intro a ha b hb h
    exact hmeet ⟨a, ha, b, hb, h⟩
  right
  obtain ⟨a₀, ha₀, b₀, hb₀, h₀⟩ := hmeet
  let K₁ := normalReferencePlane (N p₁)
  let K₂ := normalReferencePlane (N p₂)
  let P₁ := K₁.orthogonalProjectionOnto
  let W := G₁.parameter '' ball (0 : K₁) R₁
  have Wopen : IsOpen W := G₁.parameter_image_isOpen embedded regular unit₁
  have Yc : Continuous Y := embedded.continuous
  -- the parameter of the first sheet below a point of the second
  let α : K₂ → K₁ := fun b =>
    P₁ (coordinateToEuclidean (Y (G₂.parameter b)) - coordinateToEuclidean (Y p₁))
  have αcont : ContinuousOn α (ball (0 : K₂) r₂) :=
    P₁.continuous.comp_continuousOn
      ((coordinateToEuclidean.continuous.comp_continuousOn
        (Yc.comp_continuousOn G₂.continuous)).sub continuousOn_const)
  have αball : ∀ b ∈ ball (0 : K₂) r₂, α b ∈ ball (0 : K₁) R₁ := by
    intro b hb
    rw [mem_ball_zero_iff]
    have t := G₂.travel b hb
    rw [dist_eq_norm] at t
    have hb' : ‖b‖ < r₂ := mem_ball_zero_iff.mp hb
    calc ‖α b‖ ≤ ‖coordinateToEuclidean (Y (G₂.parameter b)) - coordinateToEuclidean (Y p₁)‖ :=
          K₁.norm_orthogonalProjectionOnto_apply_le _
      _ ≤ ‖coordinateToEuclidean (Y (G₂.parameter b)) - coordinateToEuclidean (Y p₂)‖ +
          ‖coordinateToEuclidean (Y p₂) - coordinateToEuclidean (Y p₁)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < R₁ := by linarith
  -- meeting the first sheet is a closed condition
  let Fz : K₂ → SurfaceEuclideanSpace := fun b =>
    coordinateToEuclidean (Y (G₁.parameter (α b))) - coordinateToEuclidean (Y (G₂.parameter b))
  have Fzcont : ContinuousOn Fz (ball (0 : K₂) r₂) :=
    (coordinateToEuclidean.continuous.comp_continuousOn
      (Yc.comp_continuousOn (G₁.continuous.comp αcont (fun b hb => αball b hb)))).sub
      (coordinateToEuclidean.continuous.comp_continuousOn (Yc.comp_continuousOn G₂.continuous))
  have memW : ∀ b ∈ ball (0 : K₂) r₂, G₂.parameter b ∈ W ↔ Fz b = 0 := by
    intro b hb
    constructor
    · rintro ⟨a, ha, hab⟩
      have hα : α b = a := by
        show P₁ (coordinateToEuclidean (Y (G₂.parameter b)) - coordinateToEuclidean (Y p₁)) = a
        rw [← hab]
        exact G₁.projection a ha
      show coordinateToEuclidean (Y (G₁.parameter (α b))) -
        coordinateToEuclidean (Y (G₂.parameter b)) = 0
      rw [hα, hab, sub_self]
    · intro h
      have h' : coordinateToEuclidean (Y (G₁.parameter (α b))) =
          coordinateToEuclidean (Y (G₂.parameter b)) := sub_eq_zero.mp h
      have hY : Y (G₁.parameter (α b)) = Y (G₂.parameter b) := by
        have := congrArg surfaceCartesianEquiv h'
        rwa [surfaceCartesian_toEuclidean, surfaceCartesian_toEuclidean] at this
      exact ⟨α b, αball b hb, embedded.injective hY⟩
  -- the clopen argument
  let u := ball (0 : K₂) r₂ ∩ G₂.parameter ⁻¹' W
  have uopen : IsOpen u := G₂.continuous.isOpen_inter_preimage isOpen_ball Wopen
  have hu : (ball (0 : K₂) r₂ ∩ u).Nonempty := ⟨b₀, hb₀, hb₀, ⟨a₀, ha₀, h₀⟩⟩
  have closed : closure u ∩ ball (0 : K₂) r₂ ⊆ u := by
    rintro b ⟨hcl, hb⟩
    have hcont : ContinuousAt Fz b := (Fzcont b hb).continuousAt (isOpen_ball.mem_nhds hb)
    have himg : Fz b ∈ closure (Fz '' u) := hcont.continuousWithinAt.mem_closure_image hcl
    have hsub : Fz '' u ⊆ {0} := by
      rintro _ ⟨b', hb', rfl⟩
      exact (memW b' hb'.1).mp hb'.2
    have h0 : Fz b ∈ ({0} : Set SurfaceEuclideanSpace) := by
      have := closure_mono hsub himg
      rwa [closure_singleton] at this
    exact ⟨hb, (memW b hb).mpr h0⟩
  have all := (convex_ball (0 : K₂) r₂).isPreconnected.subset_of_closure_inter_subset uopen hu
    closed
  have h0 : (0 : K₂) ∈ u := all (mem_ball_self r₂pos)
  rw [← G₂.center]
  exact h0.2

/-- A point at nonzero height on the normal line of `p₁` is not on the sheet of `p₁`. -/
theorem normal_hit_not_on_sheet {p₁ p₂ : M} {B R₁ t : ℝ} (G₁ : UniformTangentGraph Y N p₁ B R₁)
    (unit₁ : ‖N p₁‖ = 1) (ht : t ≠ 0)
    (hit : coordinateToEuclidean (Y p₂) = coordinateToEuclidean (Y p₁) + t • N p₁) :
    p₂ ∉ G₁.parameter '' ball (0 : normalReferencePlane (N p₁)) R₁ := by
  rintro ⟨a, ha, hap⟩
  have hproj := G₁.projection a ha
  rw [hap, hit, add_sub_cancel_left] at hproj
  have zero : ((normalReferencePlane (N p₁)).orthogonalProjectionOnto (t • N p₁) :
      SurfaceEuclideanSpace) = 0 := by
    rw [normalReferencePlane_projection unit₁]
    simp only [fixedNormalProjection, _root_.sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, ContinuousLinearMap.toSpanSingleton_apply,
      inner_smul_right, real_inner_self_eq_norm_sq, unit₁, one_pow, mul_one, sub_self]
  have a0 : a = 0 := by
    rw [← hproj]
    exact Subtype.ext zero
  rw [a0, G₁.center] at hap
  rw [← hap] at hit
  have h2 : t • N p₁ = 0 := by
    have h3 : coordinateToEuclidean (Y p₁) + t • N p₁ = coordinateToEuclidean (Y p₁) + 0 := by
      rw [add_zero]
      exact hit.symm
    exact add_left_cancel h3
  have hn : N p₁ ≠ 0 := by
    intro h
    rw [h, norm_zero] at unit₁
    exact zero_ne_one unit₁
  exact ht ((smul_eq_zero.mp h2).resolve_right hn)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.uniformTangentGraph_same_sheet_or_disjoint
#print axioms TwoAxisHelicoid.normal_hit_not_on_sheet
