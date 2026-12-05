import TwoAxisHelicoid.PaperAnyPositiveFlatLevelOfAnIsolatedUnmarkedBlowdownConfinesAllBoundedOriginalCoreComponentsBelowEveryPositiveHeight
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- All samples of any positive limiting height are genuinely separated from the
original core inside every bounded observation ball once the isolated blowdown has
a positive flat plane. In particular this applies to the foot of that plane. -/
theorem every_original_sequence_with_positive_limit_height_on_the_side_of_an_isolated_flat_plane_is_detached_in_every_bounded_observation_ball
    (s:PaperSurface) 
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    (shrinks:Tendsto a atTop (𝓝 0)) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)

    (core:s.carrier)(isolated:∀z∈S,z=0){n:E3}(central:IsFlatBlowdownPlane A n 0)
    {d:ℝ}(dp:0<d)(flat:IsFlatBlowdownPlane A n d):
    let X:=coordinateToEuclidean ∘ s.position
    ∀{x:E3},0< inner ℝ x n→∀p:ℕ→s.carrier,Tendsto (fun i=>a i • X (p i)) (l:Filter ℕ) (𝓝 x)→
      ∀B:ℝ,∀ᶠ i in (l:Filter ℕ),p i∉connectedComponentIn ((fun q=>a i • X q) ⁻¹' ball 0 B) core:=by
  intro X x high p cv B
  have small:=a_positive_flat_level_of_an_isolated_original_blowdown_pins_every_distinguished_bounded_component_below_every_positive_height
    s finer shrinks A blowup regular hits outside core isolated central dp flat B _ (half_pos high)
  have near:=(cv.inner (𝕜:=ℝ) (tendsto_const_nhds (x:=n))).eventually_const_lt (half_lt_self high)
  filter_upwards [small,near] with i clip large inside
  exact large.not_ge (clip _ inside).le
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_original_sequence_with_positive_limit_height_on_the_side_of_an_isolated_flat_plane_is_detached_in_every_bounded_observation_ball
