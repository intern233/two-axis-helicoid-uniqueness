import TwoAxisHelicoid.PaperEveryGenuineRawAtlasOfAShallowMaterialBarrierSequenceHasTheActualRegularFlatOffsetLeafAndItsExpandingSingularityFreeRegion
import TwoAxisHelicoid.PaperARegularFlatPlaneAtNonzeroSignedHeightExcludesAllNoncoreSingularitiesFromItsEntireSideInAnyRawUnmarkedBlowdown
import TwoAxisHelicoid.PaperEveryCompactSpatialWindowMadeOfGenuineRegularFlatHeightsHasVanishingRescaledCurvatureForAllItsOriginalMaterial
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- Every genuine extraction of the same ordinary material barriers controls
curvature and both orientations of the actual normals of all sheets on each
compact subset of the closed inner strip away from the core. -/
theorem all_actual_raw_extractions_of_coherent_material_barriers_control_original_curvature_and_normals_across_the_whole_inner_slab
    (s:PaperSurface){d:ℕ→ℝ}{l:Ultrafilter ℕ}{S L:Set E3}(A:BlowdownRegularAtlas s d l S L)
    (fine:(l:Filter ℕ)≤atTop)(sh:Tendsto d atTop (𝓝 0))
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,d i • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>d i • s.position q) p)
    (reg:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,d i • coordinateToEuclidean (s.position p)∈V→surfaceCurvatureScale (fun q=>d i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,d i • coordinateToEuclidean (s.position p)∈V)
    (off:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,d i • coordinateToEuclidean (s.position p)∉V)
    (zero:(0:E3)∈S){m:E3}(unit:‖m‖=1){σ:ℝ}(sg:σ=1 ∨ σ= -1)(ψ:ℕ→ℂ→s.carrier)
    (anchor:∀i,d i • coordinateToEuclidean (s.position (ψ i 0))=σ • m)
    (bar:∀K>0,∀η>0,∀ᶠ i in atTop,
        let X:=fun p=>d i • coordinateToEuclidean (s.position p)
        let g:=fun z=>inner ℝ m (X (ψ i z))
        ContinuousOn (ψ i) (ball 0 K) ∧ (∀z∈ball (0:ℂ) K,AnalyticAt ℝ g z) ∧
        ∀z∈ball (0:ℂ) K,|g z-σ|<η ∧ X (ψ i z)=concentrationPlaneInclusion unit z+g z • m):
    (∀v∈S,v≠0→σ*inner ℝ v m<0) ∧
    ∀{N:E3→E3},IsGeometricUnitNormalField s.image N→∀K:Set E3,IsCompact K→(0:E3)∉K→
      (∀v∈K,σ*inner ℝ v m∈Icc (0:ℝ) 1)→∀η>0,
      ∀ᶠ i in (l:Filter ℕ),∀q:s.carrier,d i • coordinateToEuclidean (s.position q)∈K→
      surfaceCurvatureScale s.position q<η*d i ∧
      (‖N (coordinateToEuclidean (s.position q))-m‖<η ∨ ‖N (coordinateToEuclidean (s.position q))+m‖<η):=by
  obtain ⟨central,face,regular,_⟩:=any_genuine_atlas_of_an_ordinary_shallow_original_barrier_sequence_contains_its_true_regular_offset_leaf_and_expanding_singularity_free_region s A fine sh blow reg hits off unit sg ψ anchor bar
  obtain ⟨neg,flat,normals⟩:=a_genuine_regular_unit_offset_plane_excludes_every_noncore_singularity_from_its_whole_side_and_flattens_the_entire_inner_strip s fine sh A blow reg hits off zero sg central face (fun w sw e=>(regular w e).2 sw)
  refine ⟨neg,?_⟩
  intro N normal K ck nk levels η ep
  have curvature:=all_material_over_a_compact_family_of_regular_flat_heights_has_vanishing_rescaled_curvature A fine reg off ck (m:=m) (fun v vk vl=>⟨fun vs=>(neg v vs (fun e=>nk (e ▸ vk))).not_ge (levels v vk).1,flat v vl (levels v vk)⟩) ep
  filter_upwards [curvature,normals normal K ck nk levels η ep] with i ki ni
  exact fun q qk=>⟨ki q qk,ni q qk⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.all_actual_raw_extractions_of_coherent_material_barriers_control_original_curvature_and_normals_across_the_whole_inner_slab
