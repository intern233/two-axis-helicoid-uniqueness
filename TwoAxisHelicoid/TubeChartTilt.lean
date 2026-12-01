import TwoAxisHelicoid.ImmersedMinimalParametrization
import TwoAxisHelicoid.HorizontalPlaneComplexGraph
import TwoAxisHelicoid.TubeTrappedThinness

/-!
# Tilt of a tangent plane in the manifold chart (R1′, S1/S4 interface)

`ChartTilt Y V κ x` says that every tangent vector of the immersion `Y` at `x`, read in
the manifold chart at `x`, has `|⟪T, V⟫| ≤ κ ‖T‖`. Two facts are proved:

* `chart_tilt_of_section`: a smooth local section `φ` of a projection `Pr` (onto a plane
  of dimension two) whose graph has slope `≤ s` at `u` makes the tilt at `φ u` at most `s`.
  So the slope bounds of S1 and S3 become the tilt hypothesis of S1 at the next point.
* `projection_locally_injective_of_chart_tilt`: if the tilt is `< 1` and `ker Pr` is the
  `V`-line, then `Pr ∘ Y` is injective near `x` (inverse function theorem in the chart). This
  is the local injectivity behind unique continuation of lifts in S4.

The horizontal specializations (`Pr` the horizontal projection, `V` vertical) follow.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Filter Function Topology Metric
open scoped Topology ContDiff RealInnerProductSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]

/-- The tangent plane of `Y` at `x`, read in the manifold chart at `x`, has tilt factor at
most `κ` with the plane `V⊥`. -/
def ChartTilt (Y : M → Fin 3 → ℝ) (V : SurfaceEuclideanSpace) (κ : ℝ) (x : M) : Prop :=
  ∀ w : ℂ, |⟪coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ x).symm) ((chartAt ℂ x) x) w), V⟫| ≤
    κ * ‖coordinateToEuclidean (fderiv ℝ (Y ∘ (chartAt ℂ x).symm) ((chartAt ℂ x) x) w)‖

theorem coordinateToEuclidean_injective : Injective coordinateToEuclidean :=
  Function.LeftInverse.injective surfaceCartesian_toEuclidean

/-- **A graph of slope `≤ s` has tilt `≤ s`.** -/
theorem chart_tilt_of_section {Y : M → Fin 3 → ℝ}
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (rank : Module.finrank ℝ E = 2) (Pr : (Fin 3 → ℝ) →L[ℝ] E)
    (contract : ∀ P, ‖Pr P‖ ≤ ‖coordinateToEuclidean P‖)
    {V : SurfaceEuclideanSpace} {φ : E → M} {u : E} (continuous : ContinuousAt φ u)
    (smooth : ContDiffAt ℝ ∞ (Y ∘ φ) u) {c : E}
    (projection : ∀ᶠ w in 𝓝 u, Pr (Y (φ w)) = w + c) {s : ℝ} (nonnegative : 0 ≤ s)
    (slope : ∀ v, |⟪coordinateToEuclidean (fderiv ℝ (Y ∘ φ) u v), V⟫| ≤ s * ‖v‖) :
    ChartTilt Y V s (φ u) := by
  let e := chartAt ℂ (φ u)
  have inside : φ u ∈ e.source := mem_chart_source ℂ (φ u)
  have chartSmooth : ContDiffAt ℝ ∞ (e ∘ φ) u :=
    continuous_surface_parameter_chart_smooth (regular (φ u)) inside continuous smooth
  have data := regular (φ u) (e (φ u)) (e.map_source inside)
  have equal : Y ∘ φ =ᶠ[𝓝 u] (Y ∘ e.symm) ∘ (e ∘ φ) := by
    filter_upwards [continuous.eventually (e.open_source.mem_nhds inside)] with v hv
    exact (congrArg Y (e.left_inv hv)).symm
  have chain : fderiv ℝ (Y ∘ φ) u =
      (fderiv ℝ (Y ∘ e.symm) (e (φ u))).comp (fderiv ℝ (e ∘ φ) u) := by
    rw [equal.fderiv_eq]
    exact fderiv_comp u (data.1.differentiableAt (by simp)) (chartSmooth.differentiableAt (by simp))
  have differentiable : DifferentiableAt ℝ (Y ∘ φ) u := smooth.differentiableAt (by simp)
  have composite : HasFDerivAt (fun w => Pr ((Y ∘ φ) w)) (Pr.comp (fderiv ℝ (Y ∘ φ) u)) u :=
    Pr.hasFDerivAt.comp u differentiable.hasFDerivAt
  have affine : HasFDerivAt (fun w => Pr ((Y ∘ φ) w)) (ContinuousLinearMap.id ℝ E) u :=
    ((hasFDerivAt_id u).add_const c).congr_of_eventuallyEq projection
  have identity : ∀ v, Pr (fderiv ℝ (Y ∘ φ) u v) = v := by
    intro v
    have same := composite.unique affine
    exact congrArg (fun A : E →L[ℝ] E => A v) same
  let D := fderiv ℝ (e ∘ φ) u
  have injectiveD : Injective D := by
    rw [injective_iff_map_eq_zero]
    intro v zero
    have value : fderiv ℝ (Y ∘ φ) u v = 0 := by
      rw [chain, ContinuousLinearMap.comp_apply]
      change fderiv ℝ (Y ∘ e.symm) (e (φ u)) (D v) = 0
      rw [zero, map_zero]
    have back := identity v
    rw [value, map_zero] at back
    exact back.symm
  have dimension : Module.finrank ℝ E = Module.finrank ℝ ℂ := rank.trans Complex.finrank_real_complex.symm
  have surjectiveD : Surjective D :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dimension (f := D.toLinearMap)).mp
      injectiveD
  intro w
  obtain ⟨v, hv⟩ := surjectiveD w
  have tangent : fderiv ℝ (Y ∘ (chartAt ℂ (φ u)).symm) ((chartAt ℂ (φ u)) (φ u)) w =
      fderiv ℝ (Y ∘ φ) u v := by
    rw [chain, ContinuousLinearMap.comp_apply]
    change fderiv ℝ (Y ∘ e.symm) (e (φ u)) w = fderiv ℝ (Y ∘ e.symm) (e (φ u)) (D v)
    rw [hv]
  rw [tangent]
  have length : ‖v‖ ≤ ‖coordinateToEuclidean (fderiv ℝ (Y ∘ φ) u v)‖ := by
    have bound := contract (fderiv ℝ (Y ∘ φ) u v)
    rwa [identity v] at bound
  exact (slope v).trans (mul_le_mul_of_nonneg_left length nonnegative)

/-- **Tilt `< 1` makes the projection locally injective.** -/
theorem projection_locally_injective_of_chart_tilt {Y : M → Fin 3 → ℝ}
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (rank : Module.finrank ℝ E = 2) (Pr : (Fin 3 → ℝ) →L[ℝ] E) {V : SurfaceEuclideanSpace}
    (kernel : ∀ P, Pr P = 0 → ‖coordinateToEuclidean P‖ ≤ |⟪coordinateToEuclidean P, V⟫|)
    {κ : ℝ} (lt : κ < 1) {x : M} (tilt : ChartTilt Y V κ x) :
    ∃ O ∈ 𝓝 x, InjOn (fun y => Pr (Y y)) O := by
  let e := chartAt ℂ x
  have inside : x ∈ e.source := mem_chart_source ℂ x
  let y₀ := e x
  have data := regular x y₀ (e.map_source inside)
  let F : ℂ → E := fun z => Pr ((Y ∘ e.symm) z)
  let L := fderiv ℝ (Y ∘ e.symm) y₀
  have smoothF : ContDiffAt ℝ ∞ F y₀ := Pr.contDiff.contDiffAt.comp y₀ data.1
  have derivativeF : HasFDerivAt F (Pr.comp L) y₀ :=
    Pr.hasFDerivAt.comp y₀ (data.1.differentiableAt (by simp)).hasFDerivAt
  have injective : Injective (Pr.comp L) := by
    rw [injective_iff_map_eq_zero]
    intro w zero
    have bound := kernel (L w) zero
    have tilted := tilt w
    have vanish : ‖coordinateToEuclidean (L w)‖ = 0 := by
      have nonneg := norm_nonneg (coordinateToEuclidean (L w))
      have small : ‖coordinateToEuclidean (L w)‖ ≤ κ * ‖coordinateToEuclidean (L w)‖ :=
        bound.trans tilted
      nlinarith
    have zeroL : L w = 0 := by
      apply coordinateToEuclidean_injective
      rw [map_zero]
      exact norm_eq_zero.mp vanish
    exact data.2 (zeroL.trans (map_zero L).symm)
  have dimension : Module.finrank ℝ ℂ = Module.finrank ℝ E := Complex.finrank_real_complex.trans rank.symm
  let A : ℂ ≃L[ℝ] E :=
    ((Pr.comp L).toLinearMap.linearEquivOfInjective injective dimension).toContinuousLinearEquiv
  have coe : (A : ℂ →L[ℝ] E) = Pr.comp L := by
    ext w
    rfl
  have strict : HasStrictFDerivAt F (A : ℂ →L[ℝ] E) y₀ := by
    rw [coe, ← derivativeF.fderiv]
    exact smoothF.hasStrictFDerivAt (by simp)
  let H := strict.toOpenPartialHomeomorph F
  have source : y₀ ∈ H.source := strict.mem_toOpenPartialHomeomorph_source
  refine ⟨e.source ∩ e ⁻¹' H.source, inter_mem (e.open_source.mem_nhds inside)
    ((e.continuousAt inside).preimage_mem_nhds (H.open_source.mem_nhds source)), ?_⟩
  intro y₁ h₁ y₂ h₂ same
  have value (y : M) (hy : y ∈ e.source) : H (e y) = Pr (Y y) := by
    change F (e y) = Pr (Y y)
    change Pr (Y (e.symm (e y))) = Pr (Y y)
    rw [e.left_inv hy]
  have chartEqual : e y₁ = e y₂ := H.injOn h₁.2 h₂.2 (by
    rw [value y₁ h₁.1, value y₂ h₂.1]
    exact same)
  exact e.injOn h₁.1 h₂.1 chartEqual

/-- The vertical unit vector. -/
abbrev verticalUnit : SurfaceEuclideanSpace := coordinateToEuclidean (![0, 0, 1] : Fin 3 → ℝ)

theorem horizontal_projection_kernel (P : Fin 3 → ℝ) (zero : spatialGraphProjection 0 1 P = 0) :
    ‖coordinateToEuclidean P‖ ≤ |⟪coordinateToEuclidean P, verticalUnit⟫| := by
  have bound := physical_norm_le_radius_add_height P
  have radius : catenoidSpatialRadius P = 0 := by
    change ‖spatialGraphProjection 0 1 P‖ = 0
    rw [zero, norm_zero]
  rw [cartesian_vertical_physical_inner]
  linarith

/-- Horizontal form of `chart_tilt_of_section`: a horizontal graph section whose height has
slope `≤ s` gives vertical tilt `≤ s`. -/
theorem chart_tilt_of_horizontal_section {Y : M → Fin 3 → ℝ}
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q)) {φ : ℂ → M} {u : ℂ}
    (continuous : ContinuousAt φ u) (smooth : ContDiffAt ℝ ∞ (Y ∘ φ) u)
    (projection : ∀ᶠ w in 𝓝 u, spatialGraphProjection 0 1 (Y (φ w)) = w) {s : ℝ}
    (nonnegative : 0 ≤ s)
    (slope : ∀ v, |fderiv ℝ (fun w => Y (φ w) 2) u v| ≤ s * ‖v‖) :
    ChartTilt Y verticalUnit s (φ u) := by
  have differentiable : DifferentiableAt ℝ (Y ∘ φ) u := smooth.differentiableAt (by simp)
  have height : ∀ v, fderiv ℝ (fun w => Y (φ w) 2) u v = fderiv ℝ (Y ∘ φ) u v 2 := by
    intro v
    have composite : HasFDerivAt (fun w => Y (φ w) 2)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).comp
          (fderiv ℝ (Y ∘ φ) u)) u :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).hasFDerivAt.comp u
        differentiable.hasFDerivAt
    rw [composite.fderiv]
    rfl
  refine chart_tilt_of_section regular (by simp) (spatialGraphProjection 0 1)
    horizontal_complex_projection_norm_le continuous smooth (c := 0)
    (by simpa only [add_zero] using projection) nonnegative ?_
  intro v
  rw [cartesian_vertical_physical_inner, ← height v]
  exact slope v

/-- Horizontal form of `projection_locally_injective_of_chart_tilt`. -/
theorem horizontal_locally_injective_of_chart_tilt {Y : M → Fin 3 → ℝ}
    (regular : ∀ q, RegularImmersionChart Y (chartAt ℂ q)) {κ : ℝ} (lt : κ < 1) {x : M}
    (tilt : ChartTilt Y verticalUnit κ x) :
    ∃ O ∈ 𝓝 x, InjOn (fun y => spatialGraphProjection 0 1 (Y y)) O :=
  projection_locally_injective_of_chart_tilt regular (by simp) (spatialGraphProjection 0 1)
    horizontal_projection_kernel lt tilt

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.chart_tilt_of_section
#print axioms TwoAxisHelicoid.projection_locally_injective_of_chart_tilt
#print axioms TwoAxisHelicoid.chart_tilt_of_horizontal_section
#print axioms TwoAxisHelicoid.horizontal_locally_injective_of_chart_tilt
