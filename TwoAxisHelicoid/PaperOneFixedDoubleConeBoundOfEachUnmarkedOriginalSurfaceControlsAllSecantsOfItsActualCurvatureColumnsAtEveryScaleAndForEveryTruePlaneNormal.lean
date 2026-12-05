import TwoAxisHelicoid.PaperOneFixedCurvatureTransportConstantOfTheUnmarkedOriginalSurfaceControlsItsGenuineSingularColumnsOnAllRawObservationScalesAndForEveryFlatHeight
import TwoAxisHelicoid.PaperForEveryTrueEndBlowdownOfAnyUnmarkedOriginalSurfaceItsEntireCurvatureSingularSetIsAGlobalProperBilipschitzGraphOverExactlyAllFlatHeightsIncludingItsCollapsedCentralFiber

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- In particular this bounds the tilt of every secant of every singular
column of the given surface in its own actual plane frame. The constant
is fixed before the scale sequence, subsequence, limit or frame is chosen. -/
theorem the_entire_genuine_curvature_columns_of_all_raw_blowdowns_of_one_unmarked_original_surface_obey_one_uniform_two_point_spatial_cone_bound
    (s:PaperSurface) :
    ∃C:ℝ,1≤C ∧ ∀{a:ℕ→ℝ} (D:RawEndLimit s a) {m:E3}, IsFlatBlowdownPlane D.atlas m 0 →
      ∀x∈D.P,∀y∈D.P,
        |inner ℝ (x-y) m|≤dist x y ∧ dist x y≤C*|inner ℝ (x-y) m| := by
  obtain ⟨B,b1,move⟩:=on_each_unmarked_original_surface_one_spatial_transport_constant_works_simultaneously_on_every_true_blowdown_and_every_genuine_flat_height s
  have bp:0<B:=by linarith
  refine ⟨2*B,by linarith,?_⟩
  intro a D m flat x xs y ys
  obtain ⟨_,_,_,_,_,image,_,onlyOne⟩:=D.the_entire_curvature_singular_set_is_a_global_proper_bilipschitz_graph_over_exactly_all_true_flat_heights_including_the_core flat
  let h:=fun t:E3=>inner ℝ t m
  have faceAt (t:E3) (ts:t∈D.P) : IsFlatBlowdownPlane D.atlas m (h t) := by
    change h t∈{c:ℝ | IsFlatBlowdownPlane D.atlas m c}
    rw [← image];exact ⟨t,ts,rfl⟩
  have nearby {p q:E3} (ps:p∈D.P) (qs:q∈D.P) (small:B*|h q-h p| < ‖p‖) :
      dist p q≤B*|h p-h q| := by
    have nz:p≠0:=norm_pos_iff.mp ((mul_nonneg bp.le (abs_nonneg _)).trans_lt small)
    obtain ⟨w,ws,wh,wd⟩:=move D (faceAt q qs) p ps nz small
    have eq:w=q := (onlyOne _ (faceAt q qs)).unique ⟨ws,wh⟩ ⟨qs,rfl⟩
    rw [eq,dist_comm] at wd
    change dist p q≤B*|h q-h p| at wd
    rwa [abs_sub_comm (h q) (h p)] at wd
  constructor
  · simpa only [flat.1,mul_one,dist_eq_norm] using abs_real_inner_le_norm (x-y) m
  rw [inner_sub_left]
  change dist x y≤2*B*|h x-h y|
  have pprod : 0≤B*|h x-h y|:=mul_nonneg bp.le (abs_nonneg _)
  by_cases p:B*|h y-h x| < ‖x‖
  · have one:=nearby xs ys p
    linarith
  by_cases q:B*|h x-h y| < ‖y‖
  · have one:=nearby ys xs q
    rw [dist_comm,abs_sub_comm (h y) (h x)] at one
    linarith
  push Not at p q
  rw [abs_sub_comm (h y) (h x)] at p
  have xy:=dist_triangle x (0:E3) y
  rw [dist_zero_right,dist_zero_left] at xy
  linarith

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_entire_genuine_curvature_columns_of_all_raw_blowdowns_of_one_unmarked_original_surface_obey_one_uniform_two_point_spatial_cone_bound
