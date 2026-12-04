import TwoAxisHelicoid.PaperCircleOfDiskCutBoundary
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Manifold
open scoped Topology OnePoint RealInnerProductSpace
/-- The link of every individual original ball component at a large
regular centered sphere is one circle, including the genus-carrying piece. -/
theorem original_regular_centered_sphere_has_one_circle_per_component (s:PaperSurface) (core:s.carrier):
    let X:=coordinateToEuclidean ∘ s.position
    ∃B:ℝ,0<B ∧ ∀r:ℝ,B≤r→
      (∀p:s.carrier,dist (X p) 0=r→∃a:s.carrier,p∈(chartAt ℂ a).source ∧
        ∃v:ℂ,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ a).symm) ((chartAt ℂ a) p) v)) (0-X p)≠0)→
      ∀q∈X ⁻¹' ball 0 r,Nonempty (sphere (0:ℂ) 1≃ₜfrontier (connectedComponentIn (X ⁻¹' ball 0 r) q)):=by
  intro X
  let _ : T2Space s.carrier:=s.closedEmbedding.isEmbedding.t2Space
  let _ : LocallyConnectedSpace s.carrier:=ChartedSpace.locallyConnectedSpace ℂ _
  let _ : LocallyCompactSpace s.carrier:=ChartedSpace.locallyCompactSpace ℂ _
  have proper:IsProperMap X:=(surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding).isProperMap
  obtain ⟨A,ap,ac⟩:=original_centered_ball_has_only_one_possible_nondisk_component s core
  obtain ⟨B,bp,bc⟩:=original_centered_regular_ball_core_has_closed_disk_complement s core
  refine ⟨max A B,lt_of_lt_of_le ap (le_max_left _ _),?_⟩
  intro r large tr q pin
  let C:=connectedComponentIn (X ⁻¹' ball 0 r) core
  have vo:IsOpen C:=(isOpen_ball.preimage proper.continuous).connectedComponentIn
  by_cases inside:q∈C
  · have eq:C=connectedComponentIn (X ⁻¹' ball 0 r) q:=connectedComponentIn_eq inside
    rw [←eq]
    let i: s.carrier→OnePoint s.carrier:=OnePoint.some
    let Q:=i '' C
    obtain ⟨D,inter⟩:=bc r ((le_max_right _ _).trans large) tr
    obtain ⟨H⟩:=complementary_disk_parameter_gives_core_frontier_circle (OnePoint.isOpen_image_coe.mpr vo) D inter
    have ck:=proper.isCompact_preimage (isCompact_closedBall (0:E3) r)
    have kv:IsCompact (closure C):=ck.of_isClosed_subset isClosed_closure (closure_minimal
      ((connectedComponentIn_subset (X ⁻¹' ball 0 r) core).trans (preimage_mono ball_subset_closedBall)) ck.isClosed)
    have emb:IsOpenEmbedding i:=OnePoint.isOpenEmbedding_coe
    have sub:closure Q⊆i '' closure C:=closure_minimal (image_mono subset_closure) (kv.image emb.continuous).isClosed
    have same:i '' frontier C=frontier Q:=by
      have pre:i ⁻¹' frontier Q=frontier C:=by rw [emb.isOpenMap.preimage_frontier_eq_frontier_preimage emb.continuous,show Q=i '' C from rfl,preimage_image_eq _ emb.injective]
      rw [←pre]
      apply image_preimage_eq_of_subset
      exact (frontier_subset_closure.trans sub).trans (image_subset_range _ _)
    exact ⟨H.trans ((emb.isEmbedding.homeomorphImage (frontier C)).trans (Homeomorph.setCongr same)).symm⟩
  · obtain ⟨_,_,cap⟩:=ac r ((le_max_left _ _).trans large) q pin inside
    obtain ⟨D,ident⟩:=cap tr
    exact planar_disk_parameter_gives_frontier_circle (isOpen_ball.preimage proper.continuous).connectedComponentIn D ident
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.original_regular_centered_sphere_has_one_circle_per_component

