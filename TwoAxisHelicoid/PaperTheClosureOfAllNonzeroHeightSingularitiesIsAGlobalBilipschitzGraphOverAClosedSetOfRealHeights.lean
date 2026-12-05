import TwoAxisHelicoid.PaperAHeightThatBoundsAllPairwisePhysicalDistancesIsProperOnTheClosureOfItsMaterialSet
import Mathlib.Topology.MetricSpace.Antilipschitz

set_option maxHeartbeats 800000
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- Even when there are gaps among singular heights, the height projection
of the closure of the noncentral singular set is a proper closed embedding.
Its global inverse Lipschitz bound prevents singular points from escaping
horizontally along any sequence of bounded noncentral heights. -/
theorem the_closure_of_the_noncentral_singular_set_of_any_original_blowdown_is_a_global_bilipschitz_graph_over_a_closed_set_of_heights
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
      let D:=closure (S∩{z|h z≠0})
      D⊆S ∧ (∀x∈D,∀y∈D,dist x y≤C*|h x-h y|) ∧
      IsClosedEmbedding (fun x:D=>h x) ∧ IsProperMap (fun x:D=>h x) ∧
      IsClosed (h '' D) := by
  obtain ⟨n,C,nu,cp,flat,control⟩:=the_height_difference_of_any_two_noncentral_singularities_of_an_arbitrary_original_surface_controls_their_full_physical_distance
    s finer sh A blow regular hits outside
  let h:=fun z:E3=>inner ℝ z n
  let D₀:=S∩{z:E3|h z≠0}
  have eh:h=(innerSL ℝ n : E3→ℝ):=by funext z;exact real_inner_comm _ _
  have uc:UniformContinuous h:=eh ▸ (innerSL ℝ n).uniformContinuous
  have all:=a_uniformly_continuous_height_bounding_pairwise_distances_is_a_proper_closed_embedding_on_the_entire_closure D₀ h uc C cp
    (fun x hx y hy=>control x hx.1 hx.2 y hy.1 hy.2)
  have sub:D₀⊆S:=fun _ hz=>hz.1
  exact ⟨n,C,nu,cp,flat,closure_minimal sub A.closedS,all⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_closure_of_the_noncentral_singular_set_of_any_original_blowdown_is_a_global_bilipschitz_graph_over_a_closed_set_of_heights
