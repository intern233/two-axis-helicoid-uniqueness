import TwoAxisHelicoid.PaperRecenteredEndLimit
import TwoAxisHelicoid.PaperTransverseLeafProjection
noncomputable section
namespace TwoAxisHelicoid.Paper.RecenteredEndLimit
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff
theorem on_every_nonflat_leaf_the_actual_intrinsic_position_minus_the_chosen_center_is_an_embedding_onto_the_relative_leaf_and_each_transverse_projection_is_a_local_homeomorphism
    {s:PaperSurface}{a:ℕ→ℝ}(D:RecenteredEndLimit s a){n x:E3}
    (flat:D.flatPlane n 0)(xr:x∈D.L\D.P)(nf:¬D.flatPlane n (inner ℝ x n)):
    letI:=D.raw.atlas.intrinsicLeafTopology (show x+D.center∈D.raw.L\D.raw.P from xr)
    let M:=IntrinsicBlowdownLeaf D.raw.atlas (x+D.center)
    let X:=fun y:M=>y.position-D.center
    Topology.IsEmbedding X ∧ range X=D.leaf x ∧
      ∀(P:E3→L[ℝ]ℂ)(U:Set M),(∀q∈U,∀v∈D.tangentPlane (X q),P (coordinateToEuclidean v)=0→v=0)→
      IsLocalHomeomorphOn (P ∘ X) U:=by
  let A:=D.raw.atlas
  have reg:x+D.center∈D.raw.L\D.raw.P:=xr
  let _:=A.intrinsicLeafTopology reg
  intro M X
  obtain ⟨N,nc,nu,no⟩:=punctured_minimal_immersion_continuous_unit_normal s.topologicalType s.smooth s.immersion s.minimal
  obtain ⟨single,_,_⟩:=every_point_at_a_nonflat_height_of_an_actual_blowdown_lies_in_a_single_topological_plane_with_nonclosed_physical_image s D.raw.finer D.raw.shrinks A D.raw.singular D.raw.regular D.raw.hits D.raw.outside N nc nu no (D.original_central_plane_parallel_to_a_recentered_flat_face flat) reg (D.nonflat_height nf)
  have emb:=A.single_leaf_position_isEmbedding D.raw.finer reg (fun q hq=>D.raw.regular q hq.2) D.raw.hits N nc nu no single
  let X₀:=IntrinsicBlowdownLeaf.position (A:=A) (x:=x+D.center)
  have translated:X=(Homeomorph.addRight (-D.center)) ∘ X₀:=funext fun _=>sub_eq_add_neg _ _
  refine ⟨translated ▸ (Homeomorph.addRight (-D.center)).isEmbedding.comp emb,?_,?_⟩
  · ext p
    constructor
    · rintro ⟨q,rfl⟩
      change q.position-D.center+D.center∈A.leaf (x+D.center)
      rw [sub_add_cancel];exact q.mem_leaf
    · intro hp
      exact ⟨⟨p+D.center,hp⟩,add_sub_cancel_right _ _⟩
  · intro P U kernel
    have loc:=A.intrinsic_transverse_projection_locally_homeomorphic reg P U (by
      intro q qU v vt kill
      apply kernel q qU v _ kill
      change v∈A.tangentPlane (q.position-D.center+D.center)
      rwa [sub_add_cancel])
    let T:=Homeomorph.addRight (-(P D.center))
    have eq:P ∘ X=T ∘ (fun q:M=>P q.position):=by
      funext q
      change P (q.position-D.center)=P q.position+ -(P D.center)
      rw [map_sub,sub_eq_add_neg]
    rw [eq]
    exact (T.isLocalHomeomorph.isLocalHomeomorphOn (s:=univ)).comp loc (fun _ _=>mem_univ _)
end TwoAxisHelicoid.Paper.RecenteredEndLimit
#print axioms TwoAxisHelicoid.Paper.RecenteredEndLimit.on_every_nonflat_leaf_the_actual_intrinsic_position_minus_the_chosen_center_is_an_embedding_onto_the_relative_leaf_and_each_transverse_projection_is_a_local_homeomorphism
