import TwoAxisHelicoid.PaperOneFixedDoubleConeBoundOfEachUnmarkedOriginalSurfaceControlsAllSecantsOfItsActualCurvatureColumnsAtEveryScaleAndForEveryTruePlaneNormal

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- A parallel foliation gives an entire genuine curvature column in the
prescribed normal frame. Its Lipschitz constant is uniform over all ordinary
blowdowns of the fixed unmarked surface. -/
theorem at_every_true_parallel_foliation_of_the_original_surface_one_genuine_entire_lipschitz_column_through_zero_is_exactly_the_singular_set_with_a_single_bound_for_all_scales
    (s:PaperSurface) :
    ∃C:ℝ,1≤C ∧ ∀{a:ℕ→ℝ} (D:RawEndLimit s a) {m:E3},
      (∀t:ℝ,IsFlatBlowdownPlane D.atlas m t) →
      ∃β:ℝ→E3,β 0=0 ∧ range β=D.P ∧ (∀t:ℝ,inner ℝ (β t) m=t) ∧
        (∀t u:ℝ,dist (β t) (β u)≤C*|t-u|) ∧ Continuous β := by
  obtain ⟨C,c1,cone⟩:=the_entire_genuine_curvature_columns_of_all_raw_blowdowns_of_one_unmarked_original_surface_obey_one_uniform_two_point_spatial_cone_bound s
  refine ⟨C,c1,?_⟩
  intro a D m full
  obtain ⟨_,_,_,_,_,_,_,unique⟩:=D.the_entire_curvature_singular_set_is_a_global_proper_bilipschitz_graph_over_exactly_all_true_flat_heights_including_the_core (full 0)
  choose β onC using fun t:ℝ=>(unique t (full t)).exists
  have zero:β 0=0 := (unique 0 (full 0)).unique (onC 0) ⟨D.origin,inner_zero_left _⟩
  have exactRange:range β=D.P := by
    ext p
    constructor
    · rintro ⟨t,rfl⟩;exact (onC t).1
    intro hp
    exact ⟨inner ℝ p m,(unique _ (full _)).unique (onC _) ⟨hp,rfl⟩⟩
  have lip (t u:ℝ) : dist (β t) (β u)≤C*|t-u| := by
    have b:=(cone D (full 0) _ (onC t).1 _ (onC u).1).2
    simpa only [inner_sub_left,(onC t).2,(onC u).2] using b
  let k:NNReal:=⟨C,by linarith⟩
  have continuous:Continuous β:=(show LipschitzWith k β from LipschitzWith.of_dist_le_mul fun t u=>by change dist (β t) (β u)≤C*dist t u;simpa only [Real.dist_eq] using lip t u).continuous
  exact ⟨β,zero,exactRange,fun t=>(onC t).2,lip,continuous⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.at_every_true_parallel_foliation_of_the_original_surface_one_genuine_entire_lipschitz_column_through_zero_is_exactly_the_singular_set_with_a_single_bound_for_all_scales
