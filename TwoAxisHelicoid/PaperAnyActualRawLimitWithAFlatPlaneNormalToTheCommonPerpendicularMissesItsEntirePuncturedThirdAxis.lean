import TwoAxisHelicoid.PaperEveryNonzeroThirdAxisMaterialLimitIsNecessarilyADoubleNormalSheetBecauseItsNearestPointCannotBeUnique
import TwoAxisHelicoid.PaperOneAffineFlatLevelDeterminesEveryNonzeroSingularAndRegularDoubleLevel
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function Complex InnerProductSpace Matrix
open scoped Topology RealInnerProductSpace ContDiff Matrix
/-- A flat level perpendicular to the common perpendicular forces the entire
punctured third axis to be absent from this raw material limit. -/
theorem a_flat_level_with_third_axis_normal_excludes_all_nonzero_material_points_on_that_axis
    (s:PaperSurface)(horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    {a:ℕ→ℝ}(sh:Tendsto a atTop (𝓝 0)){l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ n in atTop,∃q:s.carrier,a n • coordinateToEuclidean (s.position q)∈V ∧
      B<surfaceCurvatureScale (fun w=>a n • s.position w) q)
    (reg:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ n in atTop,∀q:s.carrier,a n • coordinateToEuclidean (s.position q)∈V →
      surfaceCurvatureScale (fun w=>a n • s.position w) q≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ n in atTop,∃q:s.carrier,a n • coordinateToEuclidean (s.position q)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀q:s.carrier,a i • coordinateToEuclidean (s.position q)∉V)
    {c:ℝ}(plane:IsFlatBlowdownPlane A e2 c){t:ℝ}(tn:t≠0):
    coordinateToEuclidean ![0,t,0]∉L:=by
  intro hit
  obtain ⟨N,cn,un,orth⟩:=punctured_minimal_immersion_continuous_unit_normal
    s.topologicalType s.smooth s.immersion s.minimal
  obtain dbl:=every_nonzero_third_axis_material_point_of_a_raw_two_axis_blowdown_has_double_normal_sheets
    s horizontal vertical cn un orth sh finer A blow reg hits tn hit
  let x:=coordinateToEuclidean ![0,t,0]
  have fp:=a_known_affine_flat_plane_forces_the_entire_parallel_level_at_every_regular_double_sheet
    s finer sh A blow reg hits outside cn un orth plane dbl
  apply two_axis_blowdown_no_x2_plane_at_nonzero_regular s horizontal vertical sh finer A tn dbl.1
  intro v hv
  have e:=fp.2.2.2 x dbl.1 rfl x (A.mem_leaf_self x) v hv
  simpa [e2,PiLp.inner_apply,Fin.sum_univ_three] using e
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_flat_level_with_third_axis_normal_excludes_all_nonzero_material_points_on_that_axis
