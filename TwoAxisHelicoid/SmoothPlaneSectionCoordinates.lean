import TwoAxisHelicoid.NormalPlaneProjectionIsomorphism
import TwoAxisHelicoid.Vendor.Plateau.Topology.Manifold.InverseFunction
import TwoAxisHelicoid.Vendor.Plateau.Topology.Manifold.LocalDiffeomorph.Open

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Filter Manifold Topology
open scoped Manifold ContDiff Topology
open DifferentialGeometry

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℝ,ℂ) ∞ M]

/-- A smooth section of an actual surface projection is a local
diffeomorphism onto the original surface. Rank follows by differentiating
the right-inverse identity, rather than from an assumed tangent angle. -/
theorem smooth_plane_section_local_diffeomorph
    {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    {V c : SurfaceEuclideanSpace} (unit : ‖V‖=1)
    {f : normalReferencePlane V → M} {U : Set (normalReferencePlane V)}
    (openU : IsOpen U)
    (smoothSection : ∀ u∈U,ContMDiffAt 𝓘(ℝ,normalReferencePlane V) 𝓘(ℝ,ℂ) ∞ f u)
    (right : ∀ u∈U,(normalReferencePlane V).orthogonalProjectionOnto
      (coordinateToEuclidean (Y (f u))-c)=u)
    {u : normalReferencePlane V} (inside : u∈U) :
    IsLocalDiffeomorphAt 𝓘(ℝ,normalReferencePlane V) 𝓘(ℝ,ℂ) ∞ f u := by
  let P := (normalReferencePlane V).orthogonalProjectionOnto
  let H := fun p => P (coordinateToEuclidean (Y p)-c)
  have smoothH : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,normalReferencePlane V) ∞ H :=
    P.contMDiff.comp ((coordinateToEuclidean.contMDiff.comp smooth).sub contMDiff_const)
  have identity : H ∘ f=ᶠ[𝓝 u] id := by
    filter_upwards [openU.mem_nhds inside] with v hv
    exact right v hv
  have derivativeIdentity : fderiv ℝ (H ∘ f) u=ContinuousLinearMap.id ℝ (normalReferencePlane V) := by
    rw [identity.fderiv_eq,fderiv_id]
  have chain := mfderiv_comp u (smoothH.mdifferentiable (by simp) _)
    ((smoothSection u inside).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv,derivativeIdentity] at chain
  let D : normalReferencePlane V →L[ℝ] ℂ :=
    mfderiv 𝓘(ℝ,normalReferencePlane V) 𝓘(ℝ,ℂ) f u
  let B : ℂ →L[ℝ] normalReferencePlane V :=
    mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,normalReferencePlane V) H (f u)
  change ContinuousLinearMap.id ℝ (normalReferencePlane V)=B.comp D at chain
  have injective : Injective D := by
    intro v w equal
    have bv := congrArg (fun L : normalReferencePlane V →L[ℝ] normalReferencePlane V => L v) chain
    have bw := congrArg (fun L : normalReferencePlane V →L[ℝ] normalReferencePlane V => L w) chain
    change v=B (D v) at bv
    change w=B (D w) at bw
    rw [equal] at bv
    exact bv.trans bw.symm
  have dimension : Module.finrank ℝ (normalReferencePlane V)=Module.finrank ℝ ℂ :=
    (normalReferencePlane_finrank unit).trans Complex.finrank_real_complex.symm
  let e := ((D.toLinearMap).linearEquivOfInjective injective dimension).toContinuousLinearEquiv
  apply DifferentialGeometry.Topology.isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible_mfderiv
    openU inside (fun v hv => (smoothSection v hv).contMDiffWithinAt)
  exact ⟨e,rfl⟩

/-- Every open part of a smooth physical projection section has open
image in the original source surface, even for a nonembedded immersion. -/
theorem smooth_plane_section_open_image
    {Y : M → Fin 3 → ℝ}
    (smooth : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Fin 3 → ℝ) ∞ Y)
    {V c : SurfaceEuclideanSpace} (unit : ‖V‖=1)
    {f : normalReferencePlane V → M} {U : Set (normalReferencePlane V)}
    (openU : IsOpen U)
    (smoothSection : ∀ u∈U,ContMDiffAt 𝓘(ℝ,normalReferencePlane V) 𝓘(ℝ,ℂ) ∞ f u)
    (right : ∀ u∈U,(normalReferencePlane V).orthogonalProjectionOnto
      (coordinateToEuclidean (Y (f u))-c)=u) : IsOpen (f '' U) := by
  let O : TopologicalSpace.Opens (normalReferencePlane V) := ⟨U,openU⟩
  have localMap : IsLocalDiffeomorphOn 𝓘(ℝ,normalReferencePlane V) 𝓘(ℝ,ℂ) ∞ f O :=
    fun u => smooth_plane_section_local_diffeomorph smooth unit openU smoothSection right u.property
  have openRange := (isLocalDiffeomorph_restrict_open O localMap).isOpenMap.isOpen_range
  have same : Set.range (fun u : O => f u)=f '' U := by
    ext p
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨u,u.property,rfl⟩
    · rintro ⟨u,hu,rfl⟩
      exact ⟨⟨u,hu⟩,rfl⟩
  rwa [same] at openRange

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.smooth_plane_section_local_diffeomorph
#print axioms TwoAxisHelicoid.smooth_plane_section_open_image
