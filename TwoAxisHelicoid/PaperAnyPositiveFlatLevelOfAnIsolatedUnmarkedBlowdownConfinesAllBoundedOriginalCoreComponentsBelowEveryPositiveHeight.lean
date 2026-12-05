import TwoAxisHelicoid.PaperNoOriginalCoreComponentCanCrossAPositiveHeightWindowOfUniformlyParallelSlabNormalsInsideAnyFixedBall
import TwoAxisHelicoid.PaperOnAnIsolatedCoreBlowdownTheEntireClosedSlabBetweenAnyTwoActualParallelPlanesHasOnlyFlatMaterialAndUniformlyParallelOriginalNormalLines
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- An isolated-core blowdown with even one strictly positive true flat level has
all material points in the distinguished bounded components below every positive
height in the limit. The conclusion includes points joined to the core by long paths. -/
theorem a_positive_flat_level_of_an_isolated_original_blowdown_pins_every_distinguished_bounded_component_below_every_positive_height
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
    ∀B ε:ℝ,0<ε→∀ᶠ i in (l:Filter ℕ),∀q:s.carrier,
      q∈connectedComponentIn ((fun t=>a i • X t) ⁻¹' ball 0 B) core→inner ℝ (a i • X q) n<ε:=by
  intro X B ε ep
  obtain ⟨N,normal⟩:=raw_punctured_torus_has_geometric_unit_normal (show IsEmbeddedMinimalPuncturedTorus s.image from ⟨s,rfl⟩)
  let w:=min d ε
  have wp:0<w:=lt_min dp ep
  have half:0<w/2:=half_pos wp
  have strict:w/2<w:=half_lt_self wp
  have ctrl:=(an_unmarked_blowdown_with_only_its_core_singular_has_only_genuine_flat_planes_between_any_two_parallel_flat_levels_and_uniform_parallel_original_normals_on_every_compact_subslab_away_from_zero
    s finer shrinks A blowup regular hits outside central isolated central flat).2 N normal
  have escape:=no_bounded_material_component_of_a_fixed_original_point_crosses_the_middle_of_a_positive_parallel_normal_slab (l:Filter ℕ)
    half strict s core normal a A.positive (shrinks.mono_left finer) central.1 (by
      intro K ck inside η pos
      apply ctrl K ck _ _ η pos
      · intro zero
        have lower: w/2≤ inner ℝ (0:E3) n:=(inside _ zero).1
        rw [inner_zero_left] at lower;exact half.not_ge lower
      · intro x hx
        exact ⟨half.le.trans (inside x hx).1,(inside x hx).2.trans (min_le_left _ _)⟩) B
  filter_upwards [escape] with i good q hq
  have hh:=good q hq
  linarith only [hh,strict,show w≤ε from min_le_right _ _]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_positive_flat_level_of_an_isolated_original_blowdown_pins_every_distinguished_bounded_component_below_every_positive_height
