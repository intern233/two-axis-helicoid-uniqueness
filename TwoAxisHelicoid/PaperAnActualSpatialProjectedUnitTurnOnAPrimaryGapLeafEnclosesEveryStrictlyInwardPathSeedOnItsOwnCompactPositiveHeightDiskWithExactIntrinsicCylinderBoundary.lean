import TwoAxisHelicoid.PaperOnAnActualPrimaryGapLeafEveryStrictlyInwardConnectedApproachToATransverseRoundJordanRimLiesInTheTrueCompactPositiveHeightDiskWithThatExactIntrinsicBoundary
import Mathlib.Analysis.Complex.Circle
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold unitInterval
/-- An actual spatial loop with the prescribed projected turn lifts continuously to the same intrinsic leaf. The path starts anywhere on the leaf and need never be a height level path. Its endpoint on the rim is the only prescribed incidence. -/
theorem FirstMergerRawBlowdown.a_spatial_positive_circular_turn_in_a_primary_gap_leaf_fills_a_true_compact_positive_height_disk_containing_every_strictly_inward_path_seed
    {s:PaperSurface}{o:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s o a){n x:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0)(reg:x∈D.L\D.P)(gap:¬IsFlatBlowdownPlane D.atlas n (inner ℝ x n))
    (P:E3→L[ℝ]ℂ)(H:E3→L[ℝ]ℝ)(curve:C(Circle,E3)){v:ℂ}(vn:v≠0)
    (onLeaf:∀u,curve u∈D.atlas.leaf x)(proj:∀u,P (curve u)=(u:ℂ)*v)(pos:∀u,0<H (curve u)):
    let L:=IntrinsicBlowdownLeaf D.atlas x
    letI:=D.atlas.intrinsicLeafTopology reg
    ∃(F:ℂ≃ₜL)(b:ℝ),(∀u:Circle,(F (u:ℂ)).position=curve u) ∧ 0<b ∧
      IsCompact (F '' closedBall (0:ℂ) 1) ∧ frontier (F '' closedBall (0:ℂ) 1)={z:L|z.position∈range curve} ∧
      (∀z∈F '' closedBall (0:ℂ) 1,b≤H z.position ∧ ‖P z.position‖≤‖v‖) ∧
      (∀z∈frontier (F '' closedBall (0:ℂ) 1),‖P z.position‖=‖v‖) ∧
      ∀(u:Circle)(e:OpenPartialHomeomorph L ℂ),
        F (u:ℂ)∈e.source→EqOn (fun p:L=>P p.position) e e.source →
        ∀(hot:L)(θ:Path hot (F (u:ℂ))),(∀t:unitInterval,t<1→‖P (θ t).position‖<‖v‖)→hot∈F '' ball (0:ℂ) 1:=by
  intro L
  let _:=D.atlas.intrinsicLeafTopology reg
  let _:=D.atlas.intrinsicLeaf_hausdorff reg
  obtain ⟨N,nc,un,orth⟩:=punctured_minimal_immersion_continuous_unit_normal s.topologicalType s.smooth s.immersion s.minimal
  obtain ⟨single,_,_⟩:=every_point_at_a_nonflat_height_of_an_actual_blowdown_lies_in_a_single_topological_plane_with_nonclosed_physical_image s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside N nc un orth flat reg gap
  have embedding:=D.atlas.single_leaf_position_isEmbedding D.finer reg (fun z hz=>D.regular z hz.2) D.hits N nc un orth single
  let γ:=fun u:Circle=>(⟨curve u,onLeaf u⟩:L)
  have gc:Continuous γ:=embedding.continuous_iff.mpr curve.continuous
  have gi:Injective γ:=by
    intro z u eq
    have equal:=congrArg (fun q:L=>P q.position) eq
    change P (curve z)=P (curve u) at equal
    rw [proj,proj] at equal
    exact Subtype.ext (mul_right_cancel₀ vn equal)
  have ringEdge(t:Circle):P (γ t).position∈sphere 0 ‖v‖:=by
    apply mem_sphere_zero_iff_norm.mpr
    change ‖P (curve t)‖=_
    rw [proj,norm_mul,Circle.norm_coe,one_mul]
  obtain ⟨F,b,par,bp,compact,front,inside,edge,side⟩:=D.on_a_genuine_primary_gap_leaf_a_positive_round_jordan_rim_encloses_every_connected_strictly_inward_approach_to_any_of_its_transverse_points flat reg gap P H 0 ‖v‖ (norm_pos_iff.mpr vn) γ gc gi ringEdge pos
  have rf:range γ={z:L|z.position∈range curve}:=by
    ext z
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨u,rfl⟩
    · rintro ⟨u,eq⟩
      exact ⟨u,IntrinsicBlowdownLeaf.ext eq⟩
  refine ⟨F,b,fun u=>congrArg (fun q:L=>q.position) (par u),bp,compact,front.trans rf,?_,?_,?_⟩
  · intro z hz
    exact ⟨(inside z hz).1,mem_closedBall_zero_iff.mp (inside z hz).2⟩
  · intro z hz
    simpa only [dist_zero_right] using edge z hz
  · intro u e src agree hot θ below
    let T:=θ '' Ico (0:unitInterval) 1
    have connected:IsPreconnected T:=isPreconnected_Ico.image _ θ.continuous.continuousOn
    have last:F (u:ℂ)∈closure T:=by
      rw [←θ.target]
      apply image_closure_subset_closure_image θ.continuous
      exact ⟨1,by rw [closure_Ico zero_ne_one];exact ⟨zero_le_one,le_rfl⟩,rfl⟩
    have innerT(z:L)(hz:z∈T):P z.position∈ball 0 ‖v‖:=by
      obtain ⟨t,hi,rfl⟩:=hz
      exact mem_ball_zero_iff.mpr (below _ hi.2)
    exact side (F (u:ℂ)) ⟨u,(par u).symm⟩ e src agree T connected last innerT ⟨0,⟨le_rfl,zero_lt_one⟩,θ.source⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.FirstMergerRawBlowdown.a_spatial_positive_circular_turn_in_a_primary_gap_leaf_fills_a_true_compact_positive_height_disk_containing_every_strictly_inward_path_seed
