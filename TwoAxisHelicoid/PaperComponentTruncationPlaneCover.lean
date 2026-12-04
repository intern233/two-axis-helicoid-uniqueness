import TwoAxisHelicoid.PaperBoundaryHalfspacePlaneCover
import TwoAxisHelicoid.Vendor.Plateau.Topology.Connected.ComponentIn
import TwoAxisHelicoid.Vendor.Plateau.Topology.Manifold.LocalDiffeomorph.Open
import TwoAxisHelicoid.Vendor.Plateau.Topology.Manifold.ConnectedComponent

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Topology Manifold Bundle
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup Tensor0SBundle.tangentSpaceNormedSpace

/-- The component of a complete, nonpositively curved regular domain through
a chosen point has a smooth exponential-plane covering in the ambient surface. -/
theorem component_of_nonpositive_domain_smooth_plane_cover
    {M:Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ,ℂ) ∞ M]
    [T3Space M] [SecondCountableTopology M]
    (U:TopologicalSpace.Opens M) [SigmaCompactSpace U] (p:M) (hp:p∈U)
    (k:SmoothRiemannianMetric 𝓘(ℝ,ℂ) U)
    (complete:DifferentialGeometry.RiemannianMetricComplete k)
    (nonpos:∀ q:U,surfaceGaussianCurvature k q≤0) :
    ∃ F:ℂ→M,IsLocalDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ F ∧ ∃ j:ℂ,F j=p ∧
      ∃ inside:∀ z,F z∈connectedComponentIn (U:Set M) p,
        IsCoveringMap (fun z=>(⟨F z,inside z⟩:connectedComponentIn (U:Set M) p)) := by
  let pu:U:=⟨p,hp⟩
  let C:=connectedComponentOpen (I:=𝓘(ℝ,ℂ)) pu
  let cp:C:=connectedComponentPoint (I:=𝓘(ℝ,ℂ)) pu
  let :ConnectedSpace C:=connectedComponentOpen_connectedSpace (I:=𝓘(ℝ,ℂ)) pu
  let :LocallyCompactSpace U:=ChartedSpace.locallyCompactSpace ℂ U
  let :LocallyCompactSpace C:=ChartedSpace.locallyCompactSpace ℂ C
  let g:=k.restrictOpen C
  have full:DifferentialGeometry.RiemannianMetricComplete g:=
    DifferentialGeometry.RiemannianMetricComplete.restrictOpen_of_isClosed k complete C isClosed_connectedComponent
  have sec(q:C)(v w:TangentSpace 𝓘(ℝ,ℂ) q):
      g.inner q (riemannOp (LeviCivita g) q v w w) v ≤ 0 := by
    have hn:=intrinsic_leaf_sectional_nonpos_of_gaussian k (q:U) (nonpos q) v w
    have tr:=metricRm04StandardAt_restrictOpen k C q v w w v
    simp only [mfderiv_subtype_val_apply] at tr
    change metricRm04StandardAt g q v w w v=_ at tr
    have val:metricRm04StandardAt k (q:U) v w w v ≤ 0:=by
      erw [rm04_eq_inner_riem,k.symm (q:U) v _]
      exact hn
    have h:=tr.trans_le val
    rwa [rm04_eq_inner_riem,g.symm] at h
  let f:=framedExpMap g cp
  obtain ⟨cv,lf⟩:=complete_nonpositive_leaf_plane_cover g full cp sec
  let E:C ≃ₜ connectedComponentIn (U:Set M) p:=
    DifferentialGeometry.Topology.connectedComponentHomeomorphConnectedComponentIn hp
  let F:=fun z:ℂ=>(f z:U).val
  have isin(z:ℂ):F z∈connectedComponentIn (U:Set M) p:=(E (f z)).2
  refine ⟨F,isLocalDiffeomorph_comp (isLocalDiffeomorph_subtype_val (I:=𝓘(ℝ,ℂ)) U)
    (isLocalDiffeomorph_comp (isLocalDiffeomorph_subtype_val (I:=𝓘(ℝ,ℂ)) C) lf),?_,?_,isin,?_⟩
  · exact 0
  · change ((framedExpMap g cp 0:C):U).val=p
    simp only [framedExpMap_apply,map_zero,expMap_zero]
    rfl
  · change IsCoveringMap ((E: C→connectedComponentIn (U:Set M) p) ∘ f)
    exact cv.homeomorph_comp E
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.component_of_nonpositive_domain_smooth_plane_cover
