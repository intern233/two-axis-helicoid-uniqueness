import TwoAxisHelicoid.PaperExhaustionByDistinguishedBallComponents
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology OnePoint
/-- Even for balls centered at the collapsing core, the closure of every
other component is captured by the same fixed planar end chart. -/
theorem central_nondistinguished_ball_components_in_end_chart
    {M E:Type*} [TopologicalSpace M] [T2Space M] [LocallyConnectedSpace M] [PathConnectedSpace M]
    [NoncompactSpace M] [LocallyCompactSpace M] [NormedAddCommGroup E] [ProperSpace E]
    (X:M→E) (proper:IsProperMap X) (p:M) {j:ℂ→OnePoint M} (emb:IsOpenEmbedding j)
    (inf:∞∈range j) (extra:∃w,w∉range j)
    (exterior:∀r q,IsPreconnected (connectedComponentIn (X ⁻¹' ball 0 r) q)ᶜ):
    ∃B:ℝ,0<B ∧ ∀r:ℝ,B≤r→∀q∈X ⁻¹' ball 0 r,q∉connectedComponentIn (X ⁻¹' ball 0 r) p→
      let V:=connectedComponentIn (X ⁻¹' ball 0 r) q
      ∃W:Set ℂ,IsOpen W ∧ IsConnected W ∧ IsCompact (closure W) ∧
      IsPreconnected ((OnePoint.some:ℂ→OnePoint ℂ) '' W)ᶜ ∧ j '' W=(OnePoint.some:M→OnePoint M) '' V:=by
  have K:=((OnePoint.isOpen_iff_of_mem' inf).mp emb.isOpen_range).1
  obtain ⟨B,bp,core⟩:=compact_set_eventually_in_distinguished_ball_component X proper.continuous p K
  refine ⟨B,bp,?_⟩
  intro r large q inside outside V
  let C:=connectedComponentIn (X ⁻¹' ball 0 r) p
  let A:=closure V
  have op:IsOpen (X ⁻¹' ball 0 r):=isOpen_ball.preimage proper.continuous
  have ct:IsCompact (X ⁻¹' closedBall 0 r):=proper.isCompact_preimage (isCompact_closedBall _ _)
  have cv:IsCompact A:=ct.of_isClosed_subset isClosed_closure (closure_minimal
    ((connectedComponentIn_subset _ q).trans (preimage_mono ball_subset_closedBall)) ct.isClosed)
  have vc:V⊆Cᶜ:=by
    intro w hw hc
    have equal:V=C:=(connectedComponentIn_eq hw).trans (connectedComponentIn_eq hc).symm
    apply outside
    change q∈C
    rw [←equal]
    exact mem_connectedComponentIn inside
  have ac:A⊆Cᶜ:=closure_minimal vc op.connectedComponentIn.isClosed_compl
  have aj:(OnePoint.some:M→OnePoint M) '' A⊆range j:=by
    rintro _ ⟨x,hx,rfl⟩
    by_contra miss
    exact (ac hx) (core r large miss)
  let Q:=(OnePoint.some:M→OnePoint M) '' V
  let W:=j ⁻¹' Q
  have qj:Q⊆range j:=(image_mono subset_closure).trans aj
  have ov:IsOpen V:=op.connectedComponentIn
  have conn:IsConnected V:=⟨⟨q,mem_connectedComponentIn inside⟩,isPreconnected_connectedComponentIn⟩
  have fit:W⊆j ⁻¹' ((OnePoint.some:M→OnePoint M) '' A):=preimage_mono (image_mono subset_closure)
  have bounded:=emb.isEmbedding.isInducing.isCompact_preimage' (cv.image OnePoint.continuous_coe) aj
  exact ⟨W,((OnePoint.isOpen_image_coe).mpr ov).preimage emb.continuous,(conn.image _ OnePoint.continuous_coe.continuousOn).preimage_of_isOpenMap emb.injective emb.isOpenMap qj,
    bounded.of_isClosed_subset isClosed_closure (closure_minimal fit bounded.isClosed),
    chart_spherical_complement_preconnected emb qj (one_point_complement_of_relatively_compact cv (exterior r q)) extra,
    image_preimage_eq_of_subset qj⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.central_nondistinguished_ball_components_in_end_chart

