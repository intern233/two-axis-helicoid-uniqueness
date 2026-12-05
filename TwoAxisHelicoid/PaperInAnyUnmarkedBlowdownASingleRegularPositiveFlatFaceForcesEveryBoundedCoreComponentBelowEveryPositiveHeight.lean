import TwoAxisHelicoid.PaperOnePositiveRegularFlatPlaneInAnyGenuineRawAtlasMakesAllOriginalMaterialNormalsAndCurvaturesConvergeUniformlyOnEveryCompactSetInTheWholeNonnegativeHalfspaceAwayFromTheOrigin
import TwoAxisHelicoid.PaperNoOriginalCoreComponentCanCrossAPositiveHeightWindowOfUniformlyParallelSlabNormalsInsideAnyFixedBall
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- An arbitrary singular set is allowed. One regular positive full plane
keeps the actual core component of each bounded ball asymptotically in the
opposite closed halfspace, even when the paths can have unbounded length. -/
theorem a_single_positive_regular_flat_face_pins_each_actual_bounded_core_component_below_every_positive_height_in_an_arbitrary_unmarked_blowdown
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(fine:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (reg:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V→surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (off:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    (core:s.carrier){m:E3}{c:ℝ}(cp:0<c)(face:IsFlatBlowdownPlane A m c)
    (plane:∀v:E3,inner ℝ v m=c→v∉S):
    let X:=coordinateToEuclidean ∘ s.position
    ∀B ε:ℝ,0<ε→∀ᶠ i in (l:Filter ℕ),∀q:s.carrier,
      q∈connectedComponentIn ((fun t=>a i • X t) ⁻¹' ball 0 B) core→inner ℝ (a i • X q) m<ε:=by
  intro X B ε ep
  obtain ⟨N,normal⟩:=raw_punctured_torus_has_geometric_unit_normal (show IsEmbeddedMinimalPuncturedTorus s.image from ⟨s,rfl⟩)
  have hpos:=half_pos ep
  have gap:=half_lt_self ep
  have esc:=no_bounded_material_component_of_a_fixed_original_point_crosses_the_middle_of_a_positive_parallel_normal_slab (l:Filter ℕ) hpos gap s core normal a A.positive (sh.mono_left fine) face.1 (by
    intro K ck along η hp
    have nk:(0:E3)∉K:=fun zero=>by
      have h:ε/2≤ inner ℝ (0:E3) m:=(along _ zero).1
      rw [inner_zero_left] at h
      linarith
    exact (one_positive_regular_flat_plane_controls_all_original_curvature_and_normal_lines_on_every_compact_window_of_the_entire_nonnegative_halfspace s fine sh A blow reg hits off core cp face plane normal ck nk (fun z zk=>hpos.le.trans (along z zk).1) hp).mono fun i hi q qk=>(hi q qk).2) B
  filter_upwards [esc] with i hi q hq
  linarith only [hi q hq,gap]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_single_positive_regular_flat_face_pins_each_actual_bounded_core_component_below_every_positive_height_in_an_arbitrary_unmarked_blowdown
