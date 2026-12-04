import TwoAxisHelicoid.PaperClosedDiskComplementInEndChart
import TwoAxisHelicoid.PaperCentralOriginalBallDiskClassification
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Manifold
open scoped Topology OnePoint RealInnerProductSpace
/-- For a large regular physical sphere, the complement of its unique
core-containing component in the actual one-point compactification is a
single closed disk, with the open disk equal to the strict exterior of
that component's closure. -/
theorem original_centered_regular_ball_core_has_closed_disk_complement (s:PaperSurface) (core:s.carrier):
    let X:=coordinateToEuclidean ∘ s.position
    ∃B:ℝ,0<B ∧ ∀r:ℝ,B≤r→
      (∀p:s.carrier,dist (X p) 0=r→∃a:s.carrier,p∈(chartAt ℂ a).source ∧
        ∃v:ℂ,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ a).symm) ((chartAt ℂ a) p) v)) (0-X p)≠0)→
      let C:=connectedComponentIn (X ⁻¹' ball 0 r) core
      let Q:=(OnePoint.some:s.carrier→OnePoint s.carrier) '' C
      ∃D:closedBall (0:ℂ) 1≃ₜ(Qᶜ:Set (OnePoint s.carrier)),∀z,z.1∈ball (0:ℂ) 1↔(D z).1∉closure Q:=by
  intro X
  let _ : T2Space s.carrier:=s.closedEmbedding.isEmbedding.t2Space
  let _ : LocallyConnectedSpace s.carrier:=ChartedSpace.locallyConnectedSpace ℂ _
  let _ : LocallyCompactSpace s.carrier:=ChartedSpace.locallyCompactSpace ℂ _
  let L:=s.modelTorus
  let e:=s.topologicalType.onePointCongr.trans (punctureCompactification (0:PeriodTorus L))
  let _ : LocallyConnectedSpace (PeriodTorus L):=ChartedSpace.locallyConnectedSpace ℂ _
  let _ : LocallyConnectedSpace (OnePoint s.carrier):=e.isOpenEmbedding.locallyConnectedSpace
  let _:=periodTorus_compactSpace L
  obtain ⟨j,oj,j0,y,missing⟩:=compact_surface_open_plane_at (0:PeriodTorus L)
  let f:=e.symm ∘ j
  have emb:IsOpenEmbedding f:=e.symm.isOpenEmbedding.comp oj
  have inf:f 0=OnePoint.infty:=by change e.symm (j 0)=OnePoint.infty;rw [j0];exact e.symm_apply_apply OnePoint.infty
  have extra:∃w,w∉range f:=⟨e.symm y,fun ⟨z,h⟩=>missing ⟨z,e.symm.injective h⟩⟩
  let _:=punctured_complex_curve_noncompact (0:PeriodTorus L)
  let _ : NoncompactSpace s.carrier:=⟨fun h=>noncompact_univ (PuncturedPeriodTorus L) (by
    simpa only [image_univ,s.topologicalType.surjective.range_eq] using h.image s.topologicalType.continuous)⟩
  let _:=punctured_torus_is_path_connected L
  let _ : PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  have proper:IsProperMap X:=(surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding).isProperMap
  let R:=ContinuousLinearEquiv.refl ℝ (Fin 3→ℝ)
  have ext(r:ℝ):IsPreconnected (connectedComponentIn (X ⁻¹' ball 0 r) core)ᶜ:=by
    obtain ⟨S,reg⟩:=paper_linear_frame_harmonic_charts s R
    let _:=S
    exact one_ended_harmonic_ball_component_complement (homeomorphic_punctured_surface_connected_tails (0:PeriodTorus L) s.topologicalType) proper reg 0 r core
  have K:=((OnePoint.isOpen_iff_of_mem' (show ∞∈range f from ⟨0,inf⟩)).mp emb.isOpen_range).1
  obtain ⟨B,bp,contains⟩:=compact_set_eventually_in_distinguished_ball_component X proper.continuous core K
  refine ⟨B,bp,?_⟩
  intro r large transverse C Q
  have ck:=proper.isCompact_preimage (isCompact_closedBall 0 r)
  have kv:IsCompact (closure C):=ck.of_isClosed_subset isClosed_closure (closure_minimal
    ((connectedComponentIn_subset (X ⁻¹' ball 0 r) core).trans (preimage_mono ball_subset_closedBall)) ck.isClosed)
  have op:IsOpen Q:=OnePoint.isOpen_image_coe.mpr (isOpen_ball.preimage proper.continuous).connectedComponentIn
  have iq:IsPreconnected Q:=isPreconnected_connectedComponentIn.image _ OnePoint.continuous_coe.continuousOn
  have oc:IsPreconnected Qᶜ:=one_point_complement_of_relatively_compact kv (ext r)
  have sub:Qᶜ⊆range f:=by
    intro w miss
    induction w using OnePoint.rec with
    | infty=>exact ⟨0,inf⟩
    | coe q=>
      by_contra out
      exact miss (mem_image_of_mem _ (contains r large out))
  apply regular_core_has_closed_disk_complement_in_plane_chart op iq oc ⟨∞,OnePoint.infty_notMem_image_coe⟩ op.isClosed_compl.isCompact emb sub extra
  apply regular_boundary_charts_through_open_embedding OnePoint.isOpenEmbedding_coe kv
  intro q h
  obtain ⟨a,pa,_,side,_,_⟩:=paper_regular_sphere_component_charts s R 0 (bp.trans_le large) transverse core q h
  exact ⟨a,pa,side⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.original_centered_regular_ball_core_has_closed_disk_complement

