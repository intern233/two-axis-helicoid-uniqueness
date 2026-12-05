import TwoAxisHelicoid.PaperRawSingularSetCommonUniformHeight
import TwoAxisHelicoid.PaperOneDimensionalBoundOnEveryBall
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric MeasureTheory
open scoped Topology MeasureTheory RealInnerProductSpace ENNReal

/-- Linear upper bound on the actual one-dimensional Hausdorff measure
of the singular set of an arbitrary original blowdown in every physical
ball, including across the origin. -/
theorem raw_blowdown_singular_set_has_linear_length_bound_on_every_ball
    (s:PaperSurface) (a:ℕ→ℝ) (shrinks:Tendsto a atTop (𝓝 0))
    {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (blowup:∀ z∈S,∀ V∈𝓝 z,∀ B:ℝ,∀ᶠ n in atTop,∃ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a n • s.position q) p)
    (regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ n in atTop,∀ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V → surfaceCurvatureScale (fun q=>a n • s.position q) p≤B)
    (hits:∀ z∈L,∀ V∈𝓝 z,∀ᶠ n in atTop,∃ p:s.carrier,a n • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ z∉L,∃ V∈𝓝 z,∀ᶠ n in atTop,∀ p:s.carrier,a n • coordinateToEuclidean (s.position p)∉V) :
  ∃ C:ℝ,0<C ∧ ∀ (z:E3) (R:ℝ),0<R →
    μH[1] (S∩closedBall z R) ≤ ENNReal.ofReal (C*R) := by
  by_cases ne:∃o∈S, o≠0
  · obtain ⟨N,hc,hu,hp⟩:=paper_surface_exists_continuous_unit_normal s
    obtain ⟨n,δ,B,un,dp,bp,_,cone⟩:=raw_singular_set_has_one_scale_invariant_physical_height
      hc hu hp a shrinks finer A blowup regular hits outside ne
    exact uniform_height_cone_bounds_length_on_every_ball un dp bp cone
  · let _ : NullSingletonClass (μH[1] : Measure E3) := Measure.nullSingletonClass_hausdorff _ (by norm_num)
    refine ⟨1,one_pos,?_⟩
    intro z R _
    have sub:S∩closedBall z R⊆({0}:Set E3):=fun x hx=>by
      by_contra bad
      exact ne ⟨x,hx.1,bad⟩
    exact (measure_mono (μ:=μH[1]) sub).trans (by simp)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.raw_blowdown_singular_set_has_linear_length_bound_on_every_ball
