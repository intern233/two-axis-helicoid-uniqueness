import TwoAxisHelicoid.PaperCompleteLocalPlaneImage
import TwoAxisHelicoid.NormalPlaneComplexCoordinates
import TwoAxisHelicoid.Vendor.Plateau.Topology.Manifold.OpenEmbedding

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Bundle Manifold Complex Metric Topology InnerProductSpace
open scoped Manifold ContDiff Topology RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- A complete smooth regular immersion on the plane whose image is in
an affine plane fills that entire affine plane, without injectivity or
extrinsic properness. -/
theorem complete_planar_parametrization_range {X : ℂ → SurfaceEuclideanSpace} (sm : ContDiff ℝ ∞ X)
    (im : ∀ z,Injective (fderiv ℝ X z)) {n:SurfaceEuclideanSpace} (unit : ‖n‖=1) {h:ℝ}
    (height : ∀ z,⟪X z,n⟫=h) (g : SmoothRiemannianMetric 𝓘(ℝ,ℂ) ℂ)
    (actual : ∀ z v w, g.inner z v w=⟪fderiv ℝ X z v,fderiv ℝ X z w⟫)
    (complete : RiemannianMetricComplete g) : range X={p:SurfaceEuclideanSpace|⟪p,n⟫=h} := by
  let V := normalReferencePlane n
  let E := normalReferencePlaneCoordinates unit
  let i : ℂ →L[ℝ] SurfaceEuclideanSpace := V.subtypeL.comp E.toContinuousLinearEquiv.toContinuousLinearMap
  let P : SurfaceEuclideanSpace →L[ℝ] ℂ := E.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp V.orthogonalProjectionOnto
  let o := X 0
  have back (p : SurfaceEuclideanSpace) (hp : ⟪p,n⟫=h) : i (P (p-o))+o=p := by
    have mem : p-o ∈ V := (normalReferencePlane_mem _ _).mpr (by rw [inner_sub_left,hp,height]; ring)
    let v : V := ⟨p-o,mem⟩
    have same : i (P (p-o))=(p-o) := by
      change ((E (E.symm (V.orthogonalProjectionOnto (v:SurfaceEuclideanSpace)))):SurfaceEuclideanSpace)=v
      rw [V.orthogonalProjectionOnto_mem_subspace_eq_self,E.apply_symm_apply]
    rw [same,sub_add_cancel]
  let W := fun z => P (X z-o)
  have sw : ContDiff ℝ ∞ W := P.contDiff.comp (sm.sub contDiff_const)
  have eq : X=fun z => i (W z)+o := funext fun z => (back _ (height z)).symm
  have dX (z:ℂ) : fderiv ℝ X z=i.comp (fderiv ℝ W z) := by
    apply HasFDerivAt.fderiv
    rw [eq]
    exact ((i.hasFDerivAt.comp z (sw.differentiable (by simp) z).hasFDerivAt).add_const o)
  have iw (z:ℂ) : Injective (fderiv ℝ W z) := by
    intro u v same
    apply im z
    rw [dX]
    exact congrArg i same
  have loc : IsLocalDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ W :=
    DifferentialGeometry.Topology.Manifold.isLocalDiffeomorph_of_injective_mfderiv W sw.contMDiff
      (fun z => by
        rw [mfderiv_eq_fderiv]
        exact (NormedSpace.fromTangentSpace (𝕜:=ℝ) (W z)).symm.injective.comp ((iw z).comp (NormedSpace.fromTangentSpace (𝕜:=ℝ) z).injective)) rfl
  have same : localPullMetric euclideanMetric W loc=g := by
    apply SmoothRiemannianMetric.ext_inner
    intro z v w
    rw [localPullMetric_inner,euclideanMetric_inner,actual,dX,mfderiv_eq_fderiv]
    exact (E.inner_map_map _ _).symm
  have onto := plane_local_diffeomorph_surjective_of_complete_pullback euclideanMetric loc (same ▸ complete)
  apply Subset.antisymm
  · rintro _ ⟨z,rfl⟩
    exact height z
  · intro p hp
    obtain ⟨z,hz⟩ := onto (P (p-o))
    exact ⟨z,(congrFun eq z).trans ((congrArg (fun w => i w+o) hz).trans (back p hp))⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.complete_planar_parametrization_range
