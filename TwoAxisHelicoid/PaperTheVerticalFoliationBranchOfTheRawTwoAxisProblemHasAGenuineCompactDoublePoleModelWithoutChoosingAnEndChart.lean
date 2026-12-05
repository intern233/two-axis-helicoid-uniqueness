import TwoAxisHelicoid.PaperAPersistentVerticalCentralPlaneOnAnOriginalTwoAxisSurfaceForcesBothActualWeierstrassDoublePolesAndACompactModel
import TwoAxisHelicoid.PaperTwoActualStraightAxesSupplyTheOriginalPunctureAndTheFullRhombicMarkingWithoutEndAssumptions
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace Manifold ContDiff
/-- The raw vertical foliation branch supplies a compact double-pole
model of the actual surface. Even the choice of a conformal puncture is
discharged by its two original straight lines. -/
theorem the_raw_vertical_two_axis_foliation_branch_has_a_compact_double_pole_model_without_any_end_chart_input
    (s:PaperSurface){M:Set E3}(hs:s.image=M){N:E3 → E3}(normal:IsGeometricUnitNormalField M N)
    {T:ChartedSpace ℂ M}(hT:IsComplexStructureOf M N T)
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3 → ℝ)∈range s.position)(vertical:∀t:ℝ,(![0,0,t]:Fin 3 → ℝ)∈range s.position)
    (common:∀(a:ℕ → ℝ) (_shrinks:Tendsto a atTop (𝓝 0))
    {l:Ultrafilter ℕ} (_finer:(l:Filter ℕ)≤atTop) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L) (_origin:(0:E3)∈S)
    (_blowup:∀ z∈S,∀ V∈𝓝 z,∀ B:ℝ,∀ᶠ n in atTop,∃ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a n • s.position q) p)
    (_regular:∀ z∉S,∃ V∈𝓝 z,∃ B:ℝ,∀ᶠ n in atTop,∀ p:s.carrier,
      a n • coordinateToEuclidean (s.position p)∈V  →  surfaceCurvatureScale (fun q=>a n • s.position q) p≤B)
    (_hits:∀ z∈L,∀ V∈𝓝 z,∀ᶠ n in atTop,∃ p:s.carrier,a n • coordinateToEuclidean (s.position p)∈V)
    (_outside:∀ z∉L,∃ V∈𝓝 z,∀ᶠ n in atTop,∀ p:s.carrier,a n • coordinateToEuclidean (s.position p)∉V),
      IsFlatBlowdownPlane A e3 0):
    letI:=T
    Nonempty (CompactDoublePoleModel (fun p:M=>WithLp.ofLp (p:E3))):=by
  let _:=T
  have ax:x1Axis⊆M:=by
    rintro _ ⟨t,rfl⟩
    obtain ⟨p,hp⟩:=horizontal t
    exact hs ▸ ⟨p,congrArg coordinateToEuclidean hp⟩
  have az:x3Axis⊆M:=by
    rintro _ ⟨t,rfl⟩
    obtain ⟨p,hp⟩:=vertical t
    exact hs ▸ ⟨p,congrArg coordinateToEuclidean hp⟩
  obtain ⟨E,he,_⟩:=every_original_surface_containing_the_two_standard_lines_has_a_genuine_holomorphic_puncture_and_biholomorphic_rhombic_marking ⟨s,hs⟩ normal hT ax az
  exact (a_persistent_vertical_central_plane_on_an_original_two_axis_surface_forces_both_actual_double_poles_and_a_compact_model s hs normal hT horizontal vertical common E he).2.2.2.2.2
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_raw_vertical_two_axis_foliation_branch_has_a_compact_double_pole_model_without_any_end_chart_input
