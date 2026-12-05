import TwoAxisHelicoid.PaperTwoNearPiecesMarkedCurvature
import TwoAxisHelicoid.PaperCentralOriginalBallDiskClassification
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Manifold
open scoped Topology RealInnerProductSpace
/-- On an original disk component, every regular strictly interior ball cut
through a marked point has a genuine closed disk as its closure, even when
other components of the same physical ball meet the genus core. -/
theorem original_disk_component_gives_marked_regular_subcuts (s:PaperSurface) (p:s.carrier) {R:ℝ}
    (disk:Nonempty (connectedComponentIn ((coordinateToEuclidean ∘ s.position) ⁻¹' ball 0 R) p≃ₜcomplexUnitDisk))
    {d:E3} {ρ:ℝ} (pos:0<ρ) (buffer:‖d‖+ρ<R)
    (transverse:∀q:s.carrier,dist (coordinateToEuclidean (s.position q)) d=ρ→∃a:s.carrier,q∈(chartAt ℂ a).source ∧
        ∃v:ℂ,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ a).symm) ((chartAt ℂ a) q) v)) (d-coordinateToEuclidean (s.position q))≠0):
    regularDiskCutAtPoint s.position d ρ p:=by
  refine ⟨transverse,?_⟩
  intro pin W
  let X:=coordinateToEuclidean ∘ s.position
  let V:=connectedComponentIn (X ⁻¹' ball 0 R) p
  let _ : T2Space s.carrier:=s.closedEmbedding.isEmbedding.t2Space
  let _ : LocallyConnectedSpace s.carrier:=ChartedSpace.locallyConnectedSpace ℂ _
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ : PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  have proper:IsProperMap X:=(surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding).isProperMap
  have kv:=proper.isCompact_preimage (isCompact_closedBall d ρ)
  have sub:closure W⊆X ⁻¹' closedBall d ρ:=closure_minimal
    ((connectedComponentIn_subset (X ⁻¹' ball d ρ) p).trans (preimage_mono ball_subset_closedBall)) kv.isClosed
  have compact:IsCompact (closure W):=kv.of_isClosed_subset isClosed_closure sub
  have nested:closure W⊆V:=by
    have pW:p∈W:=mem_connectedComponentIn pin
    apply (show IsPreconnected W from isPreconnected_connectedComponentIn).closure.subset_connectedComponentIn (subset_closure pW)
    intro q h
    have sq:dist (X q) d≤ρ:=sub h
    change dist (X q) 0<R
    have tri:=dist_triangle (X q) d 0
    simp only [dist_zero_right] at tri ⊢
    linarith only [sq,buffer,tri]
  have opV:IsOpen V:=(isOpen_ball.preimage proper.continuous).connectedComponentIn
  have op:IsOpen W:=(isOpen_ball.preimage proper.continuous).connectedComponentIn
  have pc:IsConnected W:=⟨⟨p,mem_connectedComponentIn pin⟩,isPreconnected_connectedComponentIn⟩
  obtain ⟨H⟩:=disk
  let J:ℂ≃ₜV:=(Homeomorph.unitBall (E:=ℂ)).trans H.symm
  let j:ℂ→s.carrier:=Subtype.val ∘ J
  have emb:IsOpenEmbedding j:=opV.isOpenEmbedding_subtypeVal.comp J.isOpenEmbedding
  have ran:range j=V:=by rw [show j=Subtype.val ∘ J from rfl,range_comp,J.surjective.range_eq,image_univ,Subtype.range_coe]
  have fits:closure W⊆range j:=ran.symm ▸ nested
  have ws:W⊆range j:=subset_closure.trans fits
  let O:=j ⁻¹' W
  have ko:IsCompact (closure O):=(emb.isEmbedding.isInducing.isCompact_preimage' compact fits).of_isClosed_subset
    isClosed_closure (closure_minimal (preimage_mono subset_closure) (isClosed_closure.preimage emb.continuous))
  have extra:∃q,q∉range j:=by
    let _:=punctured_complex_curve_noncompact (0:PeriodTorus s.modelTorus)
    let _ : NoncompactSpace s.carrier:=⟨fun h=>noncompact_univ (PuncturedPeriodTorus s.modelTorus) (by
      simpa only [image_univ,s.topologicalType.surjective.range_eq] using h.image s.topologicalType.continuous)⟩
    by_contra! full
    have all:univ⊆X ⁻¹' closedBall 0 R:=fun k _=> (preimage_mono ball_subset_closedBall) (connectedComponentIn_subset _ p (show k∈V by rw [←ran];exact full k))
    exact noncompact_univ s.carrier ((proper.isCompact_preimage (isCompact_closedBall 0 R)).of_isClosed_subset isClosed_univ all)
  let A:=ContinuousLinearEquiv.refl ℝ (Fin 3→ℝ)
  have exc:IsPreconnected Wᶜ:=by
    obtain ⟨S,reg⟩:=paper_linear_frame_harmonic_charts s A
    let _:=S
    exact one_ended_harmonic_ball_component_complement (homeomorphic_punctured_surface_connected_tails (0:PeriodTorus s.modelTorus) s.topologicalType) proper reg d ρ p
  have regular:=paper_regular_sphere_component_charts s A d pos transverse p
  have eq:j '' O=id '' W:=by rw [image_id];exact image_preimage_eq_of_subset ws
  refine ⟨fun _ h=>component_frontier_lies_on_level (proper.continuous.dist continuous_const) h,?_⟩
  exact regular_planar_patch_closed_disk emb IsOpenEmbedding.id (op.preimage emb.continuous)
    (pc.preimage_of_isOpenMap emb.injective emb.isOpenMap ws) ko (chart_spherical_complement_preconnected emb ws exc extra)
    op compact eq (fun q h=>by obtain ⟨e,qe,_,side,_,_⟩:=regular q h;exact ⟨e,qe,side⟩)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.original_disk_component_gives_marked_regular_subcuts

