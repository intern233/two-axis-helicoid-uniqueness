import TwoAxisHelicoid.PaperAnActualSpatialProjectedUnitTurnOnAPrimaryGapLeafEnclosesEveryStrictlyInwardPathSeedOnItsOwnCompactPositiveHeightDiskWithExactIntrinsicCylinderBoundary
import TwoAxisHelicoid.PaperInjectivityOnANeighborhoodInARealTwoDimensionalTopologicalPlaneProducesAnActualOpenPartialProjectionHomeomorphismAtTheMarkedPoint
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold
/-- The actual projection needs only be one-to-one on the support in one spatial neighborhood of the identified boundary point. The hot mark is put in the interior of a genuine compact positive disk from its membership in a connected inward set whose closure meets the rim. -/
theorem FirstMergerRawBlowdown.a_connected_inward_set_at_a_positive_spatial_circle_under_local_support_injectivity_is_inside_a_compact_positive_leaf_disk_with_the_exact_spatial_rim
    {s:PaperSurface}{o:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s o a){n x:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0)(reg:x∈D.L\D.P)(gap:¬IsFlatBlowdownPlane D.atlas n (inner ℝ x n)):
    let L:=IntrinsicBlowdownLeaf D.atlas x
    letI:=D.atlas.intrinsicLeafTopology reg
    ∀(P:E3→L[ℝ]ℂ)(H:E3→L[ℝ]ℝ)(hot y:L)(J:Set L),
      IsPreconnected J→hot∈J→y∈closure J→(∀z∈J,‖P z.position‖<‖P y.position‖)→
      (∃U∈𝓝 y.position,InjOn P (U∩D.L))→∀curve:C(Circle,E3),
      curve 1=y.position→(∀u,curve u∈D.atlas.leaf x)→(∀u,P (curve u)=(u:ℂ)*P y.position)→(∀u,0<H (curve u))→
      ∃(K:Set L)(b:ℝ),IsCompact K ∧ hot∈interior K ∧ J⊆interior K ∧ 0<b ∧
        (∀z∈K,b≤H z.position ∧ ‖P z.position‖≤‖P y.position‖) ∧
        frontier K={z:L|z.position∈range curve} ∧ (∀z∈frontier K,‖P z.position‖=‖P y.position‖) ∧
        ∃F:ℂ≃ₜL,K=F '' closedBall (0:ℂ) 1 ∧ ∀u:Circle,(F (u:ℂ)).position=curve u:=by
  intro L
  let _:=D.atlas.intrinsicLeafTopology reg
  let _:=D.atlas.intrinsicLeaf_hausdorff reg
  intro P H hot y J con hotJ contact below spr curve base onLeaf proj pos
  obtain ⟨N,nc,un,orth⟩:=punctured_minimal_immersion_continuous_unit_normal s.topologicalType s.smooth s.immersion s.minimal
  obtain ⟨single,_,⟨G⟩⟩:=every_point_at_a_nonflat_height_of_an_actual_blowdown_lies_in_a_single_topological_plane_with_nonclosed_physical_image s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside N nc un orth flat reg gap
  have emb:=D.atlas.single_leaf_position_isEmbedding D.finer reg (fun z hz=>D.regular z hz.2) D.hits N nc un orth single
  let γ:=fun u:Circle=>(⟨curve u,onLeaf u⟩:L)
  have gc:Continuous γ:=emb.continuous_iff.mpr curve.continuous
  have rp:0<‖P y.position‖:=(norm_nonneg _).trans_lt (below hot hotJ)
  have gi:Injective γ:=by
    intro u v eq
    have pr:=congrArg (fun z:L=>P z.position) eq
    change P (curve u)=P (curve v) at pr
    rw [proj,proj] at pr
    exact Subtype.ext (mul_right_cancel₀ (norm_pos_iff.mp rp) pr)
  have ringEdge(t:Circle):P (γ t).position∈sphere 0 ‖P y.position‖:=by
    apply mem_sphere_zero_iff_norm.mpr
    change ‖P (curve t)‖=_
    rw [proj,norm_mul,Circle.norm_coe,one_mul]
  obtain ⟨F,b,par,bp,compact,front,inside,edge,side⟩:=D.on_a_genuine_primary_gap_leaf_a_positive_round_jordan_rim_encloses_every_connected_strictly_inward_approach_to_any_of_its_transverse_points flat reg gap P H 0 ‖P y.position‖ rp γ gc gi ringEdge pos
  obtain ⟨U,Uy,one⟩:=spr
  let V: Set L:=(fun z:L=>z.position) ⁻¹' U
  have Vy:V∈𝓝 y:=(D.atlas.intrinsicLeaf_position_continuous reg).continuousAt.preimage_mem_nhds Uy
  have localOne:InjOn (fun z:L=>P z.position) V:=by
    intro z hz v hv eq
    apply IntrinsicBlowdownLeaf.ext
    exact one ⟨hz,(D.atlas.leaf_subset_regular reg z.mem_leaf).1⟩ ⟨hv,(D.atlas.leaf_subset_regular reg v.mem_leaf).1⟩ eq
  obtain ⟨e,ys,agree⟩:=neighborhood_injectivity_of_a_continuous_projection_on_a_topological_plane_supplies_its_genuine_local_inverse G (fun z:L=>P z.position) (P.continuous.comp (D.atlas.intrinsicLeaf_position_continuous reg)) y ⟨V,Vy,localOne⟩
  have hit:y∈range γ:=⟨1,IntrinsicBlowdownLeaf.ext base⟩
  have ji:=side y hit e ys agree J con contact (fun z hz=>mem_ball_zero_iff.mpr (below z hz))
  let K:=F '' closedBall (0:ℂ) 1
  have openIn:F '' ball (0:ℂ) 1⊆interior K:=interior_maximal (image_mono ball_subset_closedBall) (F.isOpenMap _ isOpen_ball)
  have rf:range γ={z:L|z.position∈range curve}:=by
    ext z
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨u,rfl⟩
    · rintro ⟨u,eq⟩
      exact ⟨u,IntrinsicBlowdownLeaf.ext eq⟩
  refine ⟨K,b,compact,openIn (ji hotJ),ji.trans openIn,bp,?_,front.trans rf,?_,F,rfl,fun u=>congrArg (fun z:L=>z.position) (par u)⟩
  · intro z hz
    exact ⟨(inside z hz).1,mem_closedBall_zero_iff.mp (inside z hz).2⟩
  · intro z hz
    simpa only [dist_zero_right] using edge z hz
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.FirstMergerRawBlowdown.a_connected_inward_set_at_a_positive_spatial_circle_under_local_support_injectivity_is_inside_a_compact_positive_leaf_disk_with_the_exact_spatial_rim
