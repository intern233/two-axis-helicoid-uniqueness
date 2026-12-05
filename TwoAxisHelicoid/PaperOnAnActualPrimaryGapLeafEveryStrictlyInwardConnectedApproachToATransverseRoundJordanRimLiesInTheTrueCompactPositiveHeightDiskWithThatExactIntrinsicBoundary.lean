import TwoAxisHelicoid.PaperEveryConnectedSetInTheStrictProjectedCylinderAccumulatingAtALocallyInvertibleBoundaryPointOfAHarmonicallyConfinedJordanFillingLiesInItsActualOpenDisk
import TwoAxisHelicoid.PaperEveryRealLinearProjectionOfAGenuinePrimaryIntrinsicMinimalLeafStaysInsideTheClosedPlanarDiskBoundedByTheProjectionOfItsActualJordanRim
import TwoAxisHelicoid.PrescribedPlanarSchoenflies
import TwoAxisHelicoid.PaperEveryLeafSeedAtANonflatHeightOfAnUnmarkedBlowdownLiesOnANonproperTopologicalPlane
import TwoAxisHelicoid.PaperFirstMergerBlowdownCarriesTrueNormalizedMarks
import TwoAxisHelicoid.OpenEmbeddingCompactBoundary
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace Manifold
open scoped Topology RealInnerProductSpace ContDiff Manifold
/-- The compact disk, a positive height lower bound on it, and its exact intrinsic frontier are obtained from the actual simple rim. A marked connected set only needs to approach one transverse boundary point from smaller projected radius. -/
theorem FirstMergerRawBlowdown.on_a_genuine_primary_gap_leaf_a_positive_round_jordan_rim_encloses_every_connected_strictly_inward_approach_to_any_of_its_transverse_points
    {s:PaperSurface}{o:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s o a){n x:E3}
    (flat:IsFlatBlowdownPlane D.atlas n 0)(reg:x∈D.L\D.P)(gap:¬IsFlatBlowdownPlane D.atlas n (inner ℝ x n)):
    let L:=IntrinsicBlowdownLeaf D.atlas x
    letI:=D.atlas.intrinsicLeafTopology reg
    ∀(P:E3→L[ℝ]ℂ)(H:E3→L[ℝ]ℝ)(c:ℂ)(R:ℝ),0<R →
    ∀γ:sphere (0:ℂ) 1→L,Continuous γ→Injective γ→
    (∀v,P (γ v).position∈sphere c R)→(∀v,0<H (γ v).position)→
    ∃(F:ℂ≃ₜL)(b:ℝ),(∀v:sphere (0:ℂ) 1,F (v:ℂ)=γ v) ∧ 0<b ∧
      IsCompact (F '' closedBall (0:ℂ) 1) ∧ frontier (F '' closedBall (0:ℂ) 1)=range γ ∧
      (∀z∈F '' closedBall (0:ℂ) 1,b≤H z.position ∧ P z.position∈closedBall c R) ∧
      (∀z∈frontier (F '' closedBall (0:ℂ) 1),dist (P z.position) c=R) ∧
      ∀y∈range γ,∀e:OpenPartialHomeomorph L ℂ,y∈e.source →
        EqOn (fun u:L=>P u.position) e e.source →
        ∀T:Set L,IsPreconnected T→y∈closure T→(∀z∈T,P z.position∈ball c R)→T⊆F '' ball (0:ℂ) 1:=by
  intro L
  let _:=D.atlas.intrinsicLeafTopology reg
  let _:=D.atlas.intrinsicLeaf_hausdorff reg
  intro P H c R rp γ gc gi edge positive
  obtain ⟨N,nc,un,orth⟩:=punctured_minimal_immersion_continuous_unit_normal s.topologicalType s.smooth s.immersion s.minimal
  obtain ⟨_,_,⟨G⟩⟩:=every_point_at_a_nonflat_height_of_an_actual_blowdown_lies_in_a_single_topological_plane_with_nonclosed_physical_image s D.finer D.marks.shrinks D.atlas D.singular D.regular D.hits D.outside N nc un orth flat reg gap
  have ge:IsEmbedding γ:=(gc.isClosedEmbedding gi).isEmbedding
  let f:=G.symm ∘ γ
  obtain ⟨E,ext⟩:=planar_schoenflies_between_parametrizations ((↑):sphere (0:ℂ) 1→ℂ) f IsEmbedding.subtypeVal (G.symm.isEmbedding.comp ge)
  let F:=E.trans G
  have param(v:sphere (0:ℂ) 1):F (v:ℂ)=γ v:=by
    change G (E (v:ℂ))=γ v
    rw [ext]
    exact G.apply_symm_apply _
  let K:=F '' closedBall (0:ℂ) 1
  have rim:F '' sphere (0:ℂ) 1=range γ:=by
    ext q
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨⟨v,hv⟩,(param ⟨v,hv⟩).symm⟩
    · rintro ⟨v,rfl⟩
      exact ⟨v,v.property,param v⟩
  have boundary:frontier K=range γ:=by
    rw [show K=F '' closedBall (0:ℂ) 1 from rfl,open_embedding_frontier_compact_image F.isOpenEmbedding (isCompact_closedBall _ _),frontier_closedBall (0:ℂ) one_ne_zero,rim]
  have low(v:ℂ)(hv:v∈sphere (0:ℂ) 1):0<H (F v).position:=by rw [param ⟨v,hv⟩];exact positive _
  have ringEdge(v:ℂ)(hv:v∈sphere (0:ℂ) 1):P (F v).position∈sphere c R:=by rw [param ⟨v,hv⟩];exact edge _
  let height:=fun v:ℂ=>H (F v).position
  have cont:Continuous height:=H.continuous.comp ((D.atlas.intrinsicLeaf_position_continuous reg).comp F.continuous)
  obtain ⟨v,vR,minimal⟩:=(isCompact_sphere (0:ℂ) 1).exists_isMinOn ⟨1,by simp⟩ cont.continuousOn
  have bound:=D.atlas.every_linear_test_on_a_genuine_intrinsic_leaf_jordan_filling_is_controlled_by_its_actual_rim reg F F.isOpenEmbedding (-H) (-height v) (fun z hz=>by change -height z≤ -height v;exact neg_le_neg (minimal hz))
  have inside:=D.atlas.the_projection_of_every_genuine_intrinsic_leaf_jordan_filling_lies_in_each_closed_disk_that_contains_its_rim reg F F.isOpenEmbedding P c R (fun z hz=>sphere_subset_closedBall (ringEdge z hz))
  refine ⟨F,height v,param,low v vR,(isCompact_closedBall _ _).image F.continuous,boundary,?_,?_,?_⟩
  · rintro _ ⟨z,zb,rfl⟩
    exact ⟨by exact le_of_neg_le_neg (bound z zb),inside z zb⟩
  · intro z hz
    obtain ⟨u,rfl⟩:=boundary ▸ hz
    exact mem_sphere.mp (edge u)
  · intro y yr e ys agree T conn near below
    exact a_connected_set_strictly_inside_the_projected_cylinder_and_accumulating_at_a_transverse_rim_point_lies_in_the_true_jordan_filling F F.isOpenEmbedding (fun u:L=>P u.position) rp ringEdge inside (rim.symm ▸ yr) e ys agree conn near below
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.FirstMergerRawBlowdown.on_a_genuine_primary_gap_leaf_a_positive_round_jordan_rim_encloses_every_connected_strictly_inward_approach_to_any_of_its_transverse_points
