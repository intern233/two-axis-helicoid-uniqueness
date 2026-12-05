import TwoAxisHelicoid.PaperAUniformFractionOfCoreAccessOnTheUnmarkedOriginalSurfaceForcesEveryNoncentralFlatPlaneOfEveryBlowdownToHaveItsActualCurvatureColumnInsideAnExplicitBallWheneverSupportCrossesThePlane
import TwoAxisHelicoid.PaperOnEveryUnmarkedOriginalSurfaceAllGenuineFlatHeightsOfEveryActualBlowdownAreExactlyItsSingularHeightsWithAUniqueTrueCurvatureSingularityOnEveryNoncentralPlane

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- The estimate is uniform over all the raw limits, all the normals and both
chosen heights of the fixed surface. -/
theorem the_unique_singularity_of_each_positive_true_plane_lies_in_a_uniform_ball_whose_radius_is_a_constant_times_the_height_of_any_higher_true_plane
    (s:PaperSurface) (core:s.carrier):
    ∃C>0,∀{a:ℕ→ℝ} (D:RawEndLimit s a) {m:E3} (_central:IsFlatBlowdownPlane D.atlas m 0)
      {c d:ℝ},0<c → c<d → IsFlatBlowdownPlane D.atlas m c → IsFlatBlowdownPlane D.atlas m d →
      ∀w∈D.P,inner ℝ w m=c → ‖w‖≤C*d := by
  obtain ⟨B,bp,locate⟩:=on_every_actual_positive_flat_plane_the_unique_curvature_column_is_spatially_located_by_every_original_support_point_above_the_plane s core
  refine ⟨1+2*B,by positivity,?_⟩
  intro a D m central c d cp lt face upper w ws wh
  have dp := cp.trans lt
  have height : inner ℝ (d • m) m=d := by rw [real_inner_smul_left,real_inner_self_eq_norm_sq,central.1];ring
  have size : ‖d • m‖=d := by rw [norm_smul,Real.norm_of_nonneg dp.le,central.1,mul_one]
  obtain ⟨z,bound,member⟩:=locate D face cp (d • m) (upper.2.1 height) (lt.trans_eq height.symm) (2*d) (by rw [size];linarith)
  let v:=c • m+concentrationPlaneInclusion face.1 z
  have orth : inner ℝ (concentrationPlaneInclusion face.1 z) m=0 :=
    (normalReferencePlane_mem _ _).mp (normalReferencePlaneCoordinates face.1 z).property
  have vh : inner ℝ v m=c := by
    dsimp [v];rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,orth,face.1];ring
  have unique := (in_every_unmarked_original_blowdown_every_flat_height_is_a_singular_height_and_each_nonzero_flat_plane_has_exactly_one_curvature_singularity s D.finer D.shrinks D.atlas D.singular D.regular D.hits D.outside core D.lClosed D.origin central).2 c cp.ne' face
  have ident : w=v := unique.unique ⟨ws,wh⟩ ⟨member,vh⟩
  rw [ident]
  calc ‖v‖ ≤ ‖c • m‖+‖concentrationPlaneInclusion face.1 z‖ := norm_add_le _ _
       _ ≤ c+B*(2*d) := by rw [(concentrationPlaneProjection_properties face.1).2.2.2,norm_smul,Real.norm_of_nonneg cp.le,face.1,mul_one];linarith
       _ ≤ (1+2*B)*d := by nlinarith

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_unique_singularity_of_each_positive_true_plane_lies_in_a_uniform_ball_whose_radius_is_a_constant_times_the_height_of_any_higher_true_plane
