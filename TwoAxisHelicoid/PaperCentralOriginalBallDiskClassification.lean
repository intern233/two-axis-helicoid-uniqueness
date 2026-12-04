import TwoAxisHelicoid.PaperPlanarCentralBallComponentsOutsideCore
import TwoAxisHelicoid.PaperUniformEndDisks
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology Manifold
open scoped Topology OnePoint RealInnerProductSpace
/-- Every sufficiently large ball about the physical origin has at most
one non-disk component. At a regular sphere each remaining closed
component has a disk parametrization identifying the exact interior. -/
theorem original_centered_ball_has_only_one_possible_nondisk_component (s:PaperSurface) (core:s.carrier):
    let X:=coordinateToEuclidean ∘ s.position
    ∃B:ℝ,0<B ∧ ∀r:ℝ,B≤r→∀q∈X ⁻¹' ball 0 r,q∉connectedComponentIn (X ⁻¹' ball 0 r) core→
      let V:=connectedComponentIn (X ⁻¹' ball 0 r) q
      Nonempty (V≃ₜcomplexUnitDisk) ∧ (∀p∈frontier V,X p∈sphere 0 r) ∧
      ((∀p:s.carrier,dist (X p) 0=r→∃a:s.carrier,p∈(chartAt ℂ a).source ∧
        ∃v:ℂ,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ a).symm) ((chartAt ℂ a) p) v)) (0-X p)≠0)→
      ∃D:closedBall (0:ℂ) 1≃ₜclosure V,∀z,z.1∈ball (0:ℂ) 1↔(D z).1∈V):=by
  intro X
  let _ : T2Space s.carrier:=s.closedEmbedding.isEmbedding.t2Space
  let _ : LocallyConnectedSpace s.carrier:=ChartedSpace.locallyConnectedSpace ℂ _
  let _ : LocallyCompactSpace s.carrier:=ChartedSpace.locallyCompactSpace ℂ _
  let L:=s.modelTorus
  let e:=s.topologicalType.onePointCongr.trans (punctureCompactification (0:PeriodTorus L))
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
  have ext(r:ℝ)(q:s.carrier):IsPreconnected (connectedComponentIn (X ⁻¹' ball 0 r) q)ᶜ:=by
    obtain ⟨S,reg⟩:=paper_linear_frame_harmonic_charts s R
    let _:=S
    exact one_ended_harmonic_ball_component_complement (homeomorphic_punctured_surface_connected_tails (0:PeriodTorus L) s.topologicalType) proper reg 0 r q
  obtain ⟨B,bp,cuts⟩:=central_nondistinguished_ball_components_in_end_chart X proper core emb ⟨0,inf⟩ extra ext
  refine ⟨B,bp,?_⟩
  intro r large q inside notCore V
  obtain ⟨W,ow,cw,kw,outside,image⟩:=cuts r large q inside notCore
  let H:W≃ₜV:=((emb.isEmbedding.homeomorphImage W).trans (Homeomorph.setCongr image)).trans (OnePoint.isOpenEmbedding_coe.isEmbedding.homeomorphImage V).symm
  obtain ⟨D⟩:=bounded_connected_plane_complement_open_disk ow cw (kw.isBounded.subset subset_closure) (plane_complement_of_spherical_complement ow kw outside)
  refine ⟨⟨H.symm.trans D⟩,fun _ h=>component_frontier_lies_on_level (proper.continuous.dist continuous_const) h,?_⟩
  intro transverse
  have regular:=paper_regular_sphere_component_charts s R 0 (bp.trans_le large) transverse q
  have ov:IsOpen V:=(isOpen_ball.preimage proper.continuous).connectedComponentIn
  have ck:=proper.isCompact_preimage (isCompact_closedBall 0 r)
  have kv:IsCompact (closure V):=ck.of_isClosed_subset isClosed_closure (closure_minimal
    ((connectedComponentIn_subset (X ⁻¹' ball 0 r) q).trans (preimage_mono ball_subset_closedBall)) ck.isClosed)
  exact regular_planar_patch_closed_disk emb OnePoint.isOpenEmbedding_coe ow cw kw outside ov kv image
    (fun p h=>by obtain ⟨a,pa,_,side,_,_⟩:=regular p h;exact ⟨a,pa,side⟩)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.original_centered_ball_has_only_one_possible_nondisk_component

