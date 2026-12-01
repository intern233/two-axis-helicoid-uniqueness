import TwoAxisHelicoid.GaussPolarRadialGeodesic
import TwoAxisHelicoid.NormalPlaneComplexCoordinates

/-!
# CM II Lemma 1.10, topology: the planar projection `f = Π(F - F(0))`

In the proof of CM II Lemma 1.10 (`external-search/colding-minicozzi-multivalued-graphs.txt`,
p. 4: "`Π⁻¹(∂D_{2s}) ∩ B_{8s}` is a collection of immersed multi-valued graphs over `∂D_{2s}`")
the projection `Π` to the plane `e⊥` is used in isometric coordinates `e⊥ ≅ ℂ`
(`normalReferencePlaneCoordinates`).

* `lemma110TopPlane unit : ℝ³ →L ℂ` is `Π_e` in these coordinates, with
  `‖lemma110TopPlane unit x‖ = ‖Π_e x‖` (`lemma110_top_plane_norm`).
* `lemma110TopProjection unit F z = Π_e (F z - F 0)` is the map `f`, and
  `lemma110TopHeight e F z = ⟨F z - F 0, e⟩` the height. A point is determined by its projection
  and its height (`lemma110_top_eq_of_projection_height`); with embeddedness this is the
  ordering of sheets.
* `GaussPolarImmersion.lemma110_top_chart`: where the unit normal is within `1/4` of `e`, `f` is
  a local diffeomorphism (inverse function theorem): an open partial homeomorphism with smooth
  inverse, inside any prescribed open set.
-/

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Complex Filter Metric Topology
open scoped ContDiff Topology RealInnerProductSpace

/-- `Π_e` in isometric planar coordinates `e⊥ ≅ ℂ`. -/
def lemma110TopPlane {e : SurfaceEuclideanSpace} (unit : ‖e‖ = 1) :
    SurfaceEuclideanSpace →L[ℝ] ℂ :=
  ((normalReferencePlaneCoordinates unit).symm.toContinuousLinearEquiv :
    normalReferencePlane e →L[ℝ] ℂ).comp (normalReferencePlane e).orthogonalProjectionOnto

/-- The planar projection `f = Π_e (F - F(0))` of CM II Lemma 1.10, in coordinates. -/
def lemma110TopProjection {e : SurfaceEuclideanSpace} (unit : ‖e‖ = 1)
    (F : ℂ → Fin 3 → ℝ) (z : ℂ) : ℂ :=
  lemma110TopPlane unit (coordinateToEuclidean (F z) - coordinateToEuclidean (F 0))

/-- The height `⟨F - F(0), e⟩`. -/
def lemma110TopHeight (e : SurfaceEuclideanSpace) (F : ℂ → Fin 3 → ℝ) (z : ℂ) : ℝ :=
  ⟪coordinateToEuclidean (F z) - coordinateToEuclidean (F 0), e⟫

theorem lemma110_top_plane_apply {e : SurfaceEuclideanSpace} (unit : ‖e‖ = 1)
    (x : SurfaceEuclideanSpace) : lemma110TopPlane unit x =
      (normalReferencePlaneCoordinates unit).symm
        ((normalReferencePlane e).orthogonalProjectionOnto x) := rfl

theorem lemma110_top_plane_norm {e : SurfaceEuclideanSpace} (unit : ‖e‖ = 1)
    (x : SurfaceEuclideanSpace) : ‖lemma110TopPlane unit x‖ = ‖fixedNormalProjection e x‖ := by
  rw [lemma110_top_plane_apply, LinearIsometryEquiv.norm_map, ← normalReferencePlane_projection unit]
  rfl

theorem lemma110_top_projection_norm {e : SurfaceEuclideanSpace} (unit : ‖e‖ = 1)
    (F : ℂ → Fin 3 → ℝ) (z : ℂ) : ‖lemma110TopProjection unit F z‖ =
      ‖fixedNormalProjection e (coordinateToEuclidean (F z) - coordinateToEuclidean (F 0))‖ :=
  lemma110_top_plane_norm unit _

theorem lemma110_top_split (e x : SurfaceEuclideanSpace) :
    fixedNormalProjection e x + ⟪x, e⟫ • e = x := by
  rw [fixedNormalProjection_apply, projectedTangentVelocity]
  abel

/-- A vector is determined by its planar projection and its height. -/
theorem lemma110_top_plane_ext {e : SurfaceEuclideanSpace} (unit : ‖e‖ = 1)
    {x y : SurfaceEuclideanSpace} (plane : lemma110TopPlane unit x = lemma110TopPlane unit y)
    (height : ⟪x, e⟫ = ⟪y, e⟫) : x = y := by
  rw [lemma110_top_plane_apply, lemma110_top_plane_apply] at plane
  have proj := (normalReferencePlaneCoordinates unit).symm.injective plane
  have fixed : fixedNormalProjection e x = fixedNormalProjection e y := by
    rw [← normalReferencePlane_projection unit, ← normalReferencePlane_projection unit, proj]
  rw [← lemma110_top_split e x, ← lemma110_top_split e y, fixed, height]

/-- **Ordering of sheets.** Two points of the surface with the same projection and the same
height coincide. -/
theorem lemma110_top_eq_of_projection_height {e : SurfaceEuclideanSpace} (unit : ‖e‖ = 1)
    {F : ℂ → Fin 3 → ℝ} {z w : ℂ}
    (plane : lemma110TopProjection unit F z = lemma110TopProjection unit F w)
    (height : lemma110TopHeight e F z = lemma110TopHeight e F w) : F z = F w := by
  have h := lemma110_top_plane_ext unit plane height
  have h' : coordinateToEuclidean (F z) = coordinateToEuclidean (F w) := sub_left_injective h
  have h'' := congrArg surfaceCartesianEquiv h'
  rwa [surfaceCartesian_toEuclidean, surfaceCartesian_toEuclidean] at h''

namespace GaussPolarImmersion
variable {F : ℂ → Fin 3 → ℝ} {b : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ} {κ : ℂ → ℝ} {R : ℝ}

/-- `f` is smooth, with derivative `Π_e ∘ dF`. -/
theorem lemma110_top_projection_hasFDerivAt (h : GaussPolarImmersion F b κ R)
    {e : SurfaceEuclideanSpace} (unit : ‖e‖ = 1) {z : ℂ} (hz : z ∈ ball (0:ℂ) R) :
    ContDiffAt ℝ ∞ (lemma110TopProjection unit F) z ∧
      HasFDerivAt (lemma110TopProjection unit F)
        ((lemma110TopPlane unit).comp (coordinateToEuclidean.comp (fderiv ℝ F z))) z := by
  have hF := h.smooth z hz
  have dF : HasFDerivAt F (fderiv ℝ F z) z := (hF.differentiableAt (by simp)).hasFDerivAt
  refine ⟨(lemma110TopPlane unit).contDiff.contDiffAt.comp z
      ((coordinateToEuclidean.contDiff.contDiffAt.comp z hF).sub contDiffAt_const), ?_⟩
  exact (lemma110TopPlane unit).hasFDerivAt.comp z
    ((coordinateToEuclidean.hasFDerivAt.comp z dF).sub_const _)

theorem lemma110_top_projection_continuousOn (h : GaussPolarImmersion F b κ R)
    {e : SurfaceEuclideanSpace} (unit : ‖e‖ = 1) :
    ContinuousOn (lemma110TopProjection unit F) (ball (0:ℂ) R) := fun _ hz =>
  (h.lemma110_top_projection_hasFDerivAt unit hz).2.continuousAt.continuousWithinAt

theorem lemma110_top_height_continuousOn (h : GaussPolarImmersion F b κ R)
    (e : SurfaceEuclideanSpace) : ContinuousOn (lemma110TopHeight e F) (ball (0:ℂ) R) := by
  intro z hz
  have hF := ((h.smooth z hz).differentiableAt (by simp)).continuousAt
  have hc : ContinuousAt (fun w => coordinateToEuclidean (F w) - coordinateToEuclidean (F 0)) z :=
    (coordinateToEuclidean.continuous.continuousAt.comp hF).sub continuousAt_const
  exact (hc.inner continuousAt_const).continuousWithinAt

/-- Where the normal is within `1/4` of `e`, the derivative of `f` is an isomorphism. -/
theorem lemma110_top_derivative_equiv (h : GaussPolarImmersion F b κ R)
    {e : SurfaceEuclideanSpace} (unit : ‖e‖ = 1) {z : ℂ} (hz : z ∈ ball (0:ℂ) R)
    (tilt : ‖euclideanUnitChartNormal F z - e‖ ≤ 1/4) :
    ∃ A : ℂ ≃L[ℝ] ℂ, (A : ℂ →L[ℝ] ℂ) =
      (lemma110TopPlane unit).comp (coordinateToEuclidean.comp (fderiv ℝ F z)) := by
  have injD : Injective (coordinateToEuclidean.comp (fderiv ℝ F z)) := by
    intro v w hvw
    apply h.immersion z hz
    have h' := congrArg surfaceCartesianEquiv hvw
    simp only [ContinuousLinearMap.comp_apply, surfaceCartesian_toEuclidean] at h'
    exact h'
  obtain ⟨iso, hiso, -⟩ := normal_plane_projected_differential_isomorphism injD unit tilt
    (fun v => by rw [real_inner_comm]; exact h.normal_tangent hz v)
  refine ⟨iso.trans (normalReferencePlaneCoordinates unit).symm.toContinuousLinearEquiv, ?_⟩
  refine ContinuousLinearMap.ext fun v => ?_
  have hv : iso v = (normalReferencePlane e).orthogonalProjectionOnto
      (coordinateToEuclidean (fderiv ℝ F z v)) := by
    rw [← ContinuousLinearEquiv.coe_coe, hiso]
    rfl
  change (normalReferencePlaneCoordinates unit).symm (iso v) =
    lemma110TopPlane unit (coordinateToEuclidean (fderiv ℝ F z v))
  rw [hv, lemma110_top_plane_apply]

/-- **`f` is a local diffeomorphism where the surface is nearly horizontal.** -/
theorem lemma110_top_chart (h : GaussPolarImmersion F b κ R)
    {e : SurfaceEuclideanSpace} (unit : ‖e‖ = 1) {z : ℂ} (hz : z ∈ ball (0:ℂ) R)
    (tilt : ‖euclideanUnitChartNormal F z - e‖ ≤ 1/4) {U : Set ℂ} (openU : IsOpen U)
    (zU : z ∈ U) :
    ∃ ψ : OpenPartialHomeomorph ℂ ℂ, z ∈ ψ.source ∧ ⇑ψ = lemma110TopProjection unit F ∧
      ψ.source ⊆ U ∧ ContDiffAt ℝ ∞ ψ.symm (ψ z) := by
  obtain ⟨smooth, deriv⟩ := h.lemma110_top_projection_hasFDerivAt unit hz
  obtain ⟨A, hA⟩ := h.lemma110_top_derivative_equiv unit hz tilt
  have deriv' : HasFDerivAt (lemma110TopProjection unit F) (A : ℂ →L[ℝ] ℂ) z := by
    rw [hA]
    exact deriv
  let ψ₀ := smooth.toOpenPartialHomeomorph (lemma110TopProjection unit F) deriv' (by simp)
  let ψ := ψ₀.restrOpen U openU
  have coe : ⇑ψ = lemma110TopProjection unit F := rfl
  have src : z ∈ ψ.source := by
    rw [OpenPartialHomeomorph.restrOpen_source]
    exact ⟨smooth.mem_toOpenPartialHomeomorph_source deriv' (by simp), zU⟩
  have back : ψ.symm (ψ z) = z := ψ.left_inv src
  refine ⟨ψ, src, coe, fun w hw => by
    rw [OpenPartialHomeomorph.restrOpen_source] at hw
    exact hw.2, ?_⟩
  apply ψ.contDiffAt_symm (ψ.map_source src) (f₀' := A)
  · rw [back, coe]
    exact deriv'
  · rw [back, coe]
    exact smooth

end GaussPolarImmersion

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.lemma110_top_plane_norm
#print axioms TwoAxisHelicoid.lemma110_top_eq_of_projection_height
#print axioms TwoAxisHelicoid.GaussPolarImmersion.lemma110_top_chart
