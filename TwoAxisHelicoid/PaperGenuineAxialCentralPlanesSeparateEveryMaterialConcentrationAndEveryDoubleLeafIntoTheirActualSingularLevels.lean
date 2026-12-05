import TwoAxisHelicoid.PaperTheActualTwoSidedAxialCutForcesEveryNonzeroPointOfAGenuineCentralPlaneToBeRegular
import TwoAxisHelicoid.PaperRawSingularHeightsExactlyFlatLevels
import TwoAxisHelicoid.PaperOneAffineFlatLevelDeterminesEveryNonzeroSingularAndRegularDoubleLevel
import TwoAxisHelicoid.PaperPhysicalConcentrationPlanesHaveCountableSlices
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace
/-- With an actual central leaf normal to a contained axis, each singular
height has exactly one singular point. Physical concentration and double
leaves lie on the corresponding whole flat levels. -/
theorem true_central_axis_separates_physical_mass_and_double_sheets_into_its_genuine_singular_height_levels
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    {T:ChartedSpace ℂ s.image}(hT:IsComplexStructureOf s.image N T)
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)(vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop)
    (shrinks:Tendsto a atTop (𝓝 0)) {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    (blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (regular:∀ x∉S,∃ V∈𝓝 x,∃ B:ℝ,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a j • s.position q) p≤B)
    (hits:∀ x∈L,∀ V∈𝓝 x,∀ᶠ j in atTop,∃ p:s.carrier,a j • coordinateToEuclidean (s.position p)∈V)
    (outside:∀ x∉L,∃ V∈𝓝 x,∀ᶠ j in atTop,∀ p:s.carrier,a j • coordinateToEuclidean (s.position p)∉V)
     {m:E3}(axis:m=e1 ∨ m=e3)(flat:IsFlatBlowdownPlane A m 0):
    let J:Set ℝ:={t|t • m∈S}
    let W:=fun p:s.carrier=>N (coordinateToEuclidean (s.position p))
    IsClosed J ∧ 0∈J ∧ (∀y∈S,inner ℝ m y∈J) ∧
    areaConcentrationSet (s.rescaledPhysicalArea a) (l:Filter ℕ) ⊆ {y:E3|inner ℝ m y∈J} ∧
    (∀t:ℝ,(S∩{z:E3|inner ℝ m z=t}).Countable) ∧
    (∀y∈L\S,HasDoubleNormalSheets s W a l S L y→A.leaf y={z:E3|inner ℝ m z=inner ℝ m y}\S) ∧
    (∀y:E3,inner ℝ m y∈J→y∉S→A.leaf y={z:E3|inner ℝ m z=inner ℝ m y}\S):=by
  intro J W
  have clean:=the_genuine_two_sided_end_cut_along_a_contained_axis_excludes_every_nonzero_singularity_on_its_central_flat_plane s normal hT horizontal vertical finer shrinks A blowup regular hits outside axis flat
  have conf:=raw_central_plane_regularity_confines_all_singularities_to_true_axis s horizontal vertical finer shrinks A blowup regular hits outside A.closedL m axis flat clean
  obtain ⟨jc,zj,_,iffFlat⟩:=raw_true_axis_singular_heights_iff_full_flat_levels s horizontal vertical finer shrinks A blowup regular hits outside axis flat conf
  obtain ⟨nc,un,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  have singular(y:E3)(ys:y∈S):inner ℝ m y∈J:=by
    rw [real_inner_comm y m]
    exact (iffFlat _).mpr (conf y ys).2
  have cnt(t:ℝ):(S∩{z:E3|inner ℝ m z=t}).Countable:=by
    apply (countable_singleton (t • m)).mono
    rintro z ⟨zs,e⟩
    change inner ℝ m z=t at e
    rw [real_inner_comm z m] at e
    exact mem_singleton_iff.mpr ((conf z zs).1.trans (congrArg (fun v:ℝ=>v • m) e))
  have level(y:E3)(f:IsFlatBlowdownPlane A m (inner ℝ y m))(ys:y∉S):
      A.leaf y={z:E3|inner ℝ m z=inner ℝ m y}\S:=by
    have yr:y∈L\S:=⟨f.2.1 rfl,ys⟩
    have c:(S∩{z:E3|inner ℝ z m=inner ℝ y m}).Countable:=by
      simpa only [real_inner_comm _ m] using cnt (inner ℝ m y)
    have leaf:=raw_single_flat_leaf_fills_plane_of_preconnected finer A regular hits outside yr flat.1
      (f.2.2.2 y yr rfl) (isPathConnected_plane_sdiff_of_countable_slice flat.1 c).isConnected.isPreconnected
    simpa only [real_inner_comm _ m] using leaf
  have df(y:E3)(dy:HasDoubleNormalSheets s W a l S L y):=a_known_affine_flat_plane_forces_the_entire_parallel_level_at_every_regular_double_sheet s finer shrinks A blowup regular hits outside nc un orth flat dy
  refine ⟨jc,zj,singular,?_,cnt,fun y yr dy=>level y (df y dy) yr.2,?_⟩
  · intro y mass
    by_cases ys:y∈S
    · exact singular y ys
    have yr:y∈L\S:=⟨actual_concentration_point_mem_limit finer outside mass,ys⟩
    have dbl:=A.concentration_regular_implies_double_sheets nc un orth finer regular hits yr mass
    change inner ℝ m y∈J
    rw [real_inner_comm y m]
    exact (iffFlat _).mpr (df y dbl)
  · intro y yh ys
    rw [real_inner_comm y m] at yh
    exact level y ((iffFlat _).mp yh) ys
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.true_central_axis_separates_physical_mass_and_double_sheets_into_its_genuine_singular_height_levels
