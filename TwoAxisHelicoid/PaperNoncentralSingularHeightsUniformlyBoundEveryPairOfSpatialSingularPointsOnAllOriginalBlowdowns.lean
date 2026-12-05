import TwoAxisHelicoid.PaperEachSufficientlyCloseFullFlatHeightForcesANearbyActualSingularityAtMostALinearDistanceAway
import Mathlib.Topology.MetricSpace.Antilipschitz

set_option maxHeartbeats 800000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- The full Euclidean distance between any two noncentral singular points is bounded by one multiple of their height difference. -/
theorem the_height_difference_of_any_two_noncentral_singularities_of_an_arbitrary_original_surface_controls_their_full_physical_distance
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V):
    ∃(n:E3)(C:ℝ),‖n‖=1 ∧ 0<C ∧
      (∀z∈S,z≠0 → IsFlatBlowdownPlane A n (inner ℝ z n)) ∧
      let h:=fun z:E3=>inner ℝ z n
      ∀x∈S,h x≠0 → ∀y∈S,h y≠0 → dist x y≤C*|h x-h y| := by
  obtain ⟨n,nu,fib,_,flat⟩:=all_genuine_singularities_of_an_arbitrary_one_ended_original_torus_have_a_common_height_with_single_point_noncentral_fibers
    s finer sh A blow regular hits outside
  obtain ⟨B,b1,near⟩:=every_nearby_full_flat_level_of_an_arbitrary_original_blowdown_has_a_genuine_singularity_at_a_controlled_distance_from_the_original_one
    s finer sh A blow regular hits outside
  let h:=fun z:E3=>inner ℝ z n
  let D₀:=S∩{z|h z≠0}
  have nz {z:E3}(hz:z∈D₀):z≠0:=by rintro rfl;exact hz.2 (inner_zero_left _)
  have localBound(x:E3)(hx:x∈D₀)(y:E3)(hy:y∈D₀)(small:B*|h y-h x|<‖x‖):dist y x≤B*|h y-h x|:=by
    obtain ⟨w,sw,wh,bd⟩:=near (flat y hy.1 (nz hy)) x hx.1 (nz hx) small
    have wy:w=y:=fib (h y) hy.2 (show w∈S∩{w:E3|inner ℝ w n=h y} from ⟨sw,wh⟩)
      (show y∈S∩{w:E3|inner ℝ w n=h y} from ⟨hy.1,rfl⟩)
    exact wy ▸ bd
  have bound(x:E3)(hx:x∈D₀)(y:E3)(hy:y∈D₀):dist x y≤(2*B)*|h x-h y|:=by
    let d:=|h x-h y|
    have dp:0≤d:=abs_nonneg _
    have bp:0≤B:=zero_le_one.trans b1
    have lo:B*d≤2*B*d:=by nlinarith only [mul_nonneg bp dp]
    by_cases low:B*d<‖y‖
    · exact (localBound y hy x hx low).trans lo
    by_cases low':B*d<‖x‖
    · have bd:=localBound x hx y hy (by rwa [abs_sub_comm])
      rw [dist_comm y x,abs_sub_comm (h y) (h x)] at bd
      exact bd.trans lo
    have xy:=dist_triangle x 0 y
    rw [dist_zero_right,dist_zero_left] at xy
    change dist x y≤(2*B)*d
    nlinarith only [xy,le_of_not_gt low,le_of_not_gt low']

  have cp:0<2*B:=by linarith
  exact ⟨n,2*B,nu,cp,flat,fun x hx xn y hy yn=>bound x ⟨hx,xn⟩ y ⟨hy,yn⟩⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_height_difference_of_any_two_noncentral_singularities_of_an_arbitrary_original_surface_controls_their_full_physical_distance
