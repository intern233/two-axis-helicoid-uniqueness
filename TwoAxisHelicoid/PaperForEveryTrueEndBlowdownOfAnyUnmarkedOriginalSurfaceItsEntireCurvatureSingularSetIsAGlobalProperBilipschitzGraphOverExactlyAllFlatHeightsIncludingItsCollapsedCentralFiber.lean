import TwoAxisHelicoid.PaperEveryGenuineUnmarkedOriginalEndLimitHasExactlyOneCurvatureSingularityOnItsTrueCentralPlaneAndThatSingularityIsTheCollapsedTopologyCarryingOrigin
import TwoAxisHelicoid.PaperAHeightThatBoundsAllPairwisePhysicalDistancesIsProperOnTheClosureOfItsMaterialSet

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- The entire singular set, in the normal of any central true plane, is a
proper embedded graph over the closed set of genuine flat heights. The
linear two-point estimate includes all comparisons to the origin. -/
theorem RawEndLimit.the_entire_curvature_singular_set_is_a_global_proper_bilipschitz_graph_over_exactly_all_true_flat_heights_including_the_core
    {s:PaperSurface} {a:ℕ→ℝ} (D:RawEndLimit s a) {m:E3}
    (central:IsFlatBlowdownPlane D.atlas m 0) :
    let h:=fun x:E3=>inner ℝ x m
    ∃C>0,(∀x∈D.P,∀y∈D.P,dist x y≤C*|h x-h y|) ∧
      IsClosedEmbedding (fun x:D.P=>h x) ∧ IsProperMap (fun x:D.P=>h x) ∧
      h '' D.P={c:ℝ | IsFlatBlowdownPlane D.atlas m c} ∧
      IsClosed {c:ℝ | IsFlatBlowdownPlane D.atlas m c} ∧
      ∀c:ℝ,IsFlatBlowdownPlane D.atlas m c → ∃!x:E3,x∈D.P ∧ h x=c := by
  intro h
  obtain ⟨_,core,_⟩ := (D.hits 0 (D.inside D.origin) Set.univ Filter.univ_mem).exists
  obtain ⟨image,notZero⟩ := in_every_unmarked_original_blowdown_every_flat_height_is_a_singular_height_and_each_nonzero_flat_plane_has_exactly_one_curvature_singularity s D.finer D.shrinks D.atlas D.singular D.regular D.hits D.outside core D.lClosed D.origin central
  have onlyOne (c:ℝ) (face:IsFlatBlowdownPlane D.atlas m c) : ∃!x:E3, x∈D.P ∧ h x=c := by
    by_cases z:c=0
    · subst c
      exact ⟨0,⟨D.origin,inner_zero_left _⟩,fun p hp=>(D.the_actual_curvature_singular_set_meets_its_true_central_plane_exactly_at_the_collapsed_topological_core central p hp.1).1 hp.2⟩
    exact notZero c z face
  have faceAt (y:E3) (ys:y∈D.P) : IsFlatBlowdownPlane D.atlas m (h y) := by
    change h y∈{c:ℝ | IsFlatBlowdownPlane D.atlas m c}
    rw [image];exact ⟨y,ys,rfl⟩
  obtain ⟨B,b1,move⟩ := every_nearby_full_flat_level_of_an_arbitrary_original_blowdown_has_a_genuine_singularity_at_a_controlled_distance_from_the_original_one s D.finer D.shrinks D.atlas D.singular D.regular D.hits D.outside
  have bp : 0<B := by linarith
  have nearby (x:E3) (xs:x∈D.P) (y:E3) (ys:y∈D.P) (small:B*|h y-h x| < ‖x‖) :
      dist x y≤B*|h x-h y| := by
    have nx:x≠0 := norm_pos_iff.mp ((mul_nonneg bp.le (abs_nonneg _)).trans_lt small)
    obtain ⟨z,zs,zh,zd⟩:=move (faceAt y ys) x xs nx small
    have zy:z=y := (onlyOne _ (faceAt y ys)).unique ⟨zs,zh⟩ ⟨ys,rfl⟩
    rw [zy,dist_comm] at zd
    change dist x y ≤ B*|h y-h x| at zd
    rwa [abs_sub_comm (h y) (h x)] at zd
  have cb:0<2*B:=by positivity
  have pair (x:E3) (xs:x∈D.P) (y:E3) (ys:y∈D.P) : dist x y≤2*B*|h x-h y| := by
    have pprod : 0≤B*|h x-h y|:=mul_nonneg bp.le (abs_nonneg _)
    by_cases p:B*|h y-h x| < ‖x‖
    · have one:=nearby x xs y ys p
      linarith
    by_cases q:B*|h x-h y| < ‖y‖
    · have one:=nearby y ys x xs q
      rw [dist_comm,abs_sub_comm (h y) (h x)] at one
      linarith
    push Not at p q
    rw [abs_sub_comm (h y) (h x)] at p
    have xy := dist_triangle x (0:E3) y
    rw [dist_zero_right,dist_zero_left] at xy
    linarith
  have eh : h=(innerSL ℝ m : E3→ℝ) := by funext x;exact real_inner_comm _ _
  have uc : UniformContinuous h := eh ▸ (innerSL ℝ m).uniformContinuous
  have total := a_uniformly_continuous_height_bounding_pairwise_distances_is_a_proper_closed_embedding_on_the_entire_closure D.P h uc (2*B) cb pair
  rw [D.pClosed.closure_eq] at total
  exact ⟨2*B,cb,pair,total.2.1,total.2.2.1,image.symm,image ▸ total.2.2.2,onlyOne⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.RawEndLimit.the_entire_curvature_singular_set_is_a_global_proper_bilipschitz_graph_over_exactly_all_true_flat_heights_including_the_core
