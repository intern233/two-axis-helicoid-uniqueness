import TwoAxisHelicoid.PaperEveryPointStrictlyBeyondAnEntireRegularPositiveFlatFaceHasOnePhysicalWindowWhereAllOriginalRescaledCurvaturesTendToZero
import TwoAxisHelicoid.PaperLocalOriginalCurvatureDecayAlongTheActualAtlasUltrafilterAloneMakesTheWholeConnectedGenuineLeafAffine
import TwoAxisHelicoid.PaperEveryLeafSeedAtANonflatHeightOfAnUnmarkedBlowdownLiesOnANonproperTopologicalPlane
import TwoAxisHelicoid.PaperEveryFiniteHeightGapAboveANonzeroSingularEndpointContainsEntireOutwardLogarithmicSingleLeafSheets
import TwoAxisHelicoid.PaperARegularFlatPlaneAtNonzeroSignedHeightExcludesAllNoncoreSingularitiesFromItsEntireSideInAnyRawUnmarkedBlowdown
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- A full regular positive plane forces every actual leaf on its far side to
be a full regular parallel plane. There is no assumption of local curvature
decay, a proper leaf, a preexisting second plane above it, or symmetries. -/
theorem the_whole_far_halfspace_of_any_full_regular_positive_flat_plane_of_an_unmarked_blowdown_has_only_entire_regular_parallel_leaves
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(fine:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (reg:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V→surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (off:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    (core:s.carrier){m:E3}{c:ℝ}(cp:0<c)(face:IsFlatBlowdownPlane A m c)
    (plane:∀v:E3,inner ℝ v m=c→v∉S):
    (∀v:E3,c≤ inner ℝ v m→v∉S) ∧
    ∀x∈L,c≤ inner ℝ x m→IsFlatBlowdownPlane A m (inner ℝ x m) ∧
      A.leaf x={v:E3|inner ℝ v m=inner ℝ x m}:=by
  obtain ⟨N,normal⟩:=raw_punctured_torus_has_geometric_unit_normal (show IsEmbeddedMinimalPuncturedTorus s.image from ⟨s,rfl⟩)
  let X:=coordinateToEuclidean ∘ s.position
  obtain ⟨nc,nu,orth⟩:=original_geometric_normal_in_physical_chart s rfl normal
  have localDecay:=fun {x:E3} (h:c< inner ℝ x m)=>every_point_strictly_beyond_an_entire_regular_positive_flat_plane_has_an_actual_vanishing_curvature_window s fine sh A reg hits off normal face core cp plane h
  have free(v:E3)(vh:c≤ inner ℝ v m):v∉S:=by
    rcases eq_or_lt_of_le vh with eq|lt
    · exact plane v eq.symm
    intro vs
    obtain ⟨r,rp,K⟩:=localDecay lt
    obtain ⟨i,all,⟨q,hit,big⟩⟩:=((K 1 zero_lt_one).and (fine (blow v vs _ (ball_mem_nhds v rp) 1))).exists
    exact big.not_ge (all q (mem_ball.mp hit)).le
  obtain ⟨n,p0,_⟩:=every_actual_blowdown_of_an_unmarked_original_surface_has_a_central_plane_and_a_closed_parallel_flat_height_set s fine sh A blow reg hits off
  have central:IsFlatBlowdownPlane A m 0:=by
    rcases flat_blowdown_planes_parallel paper_unconditional_one_sided_disk_estimate s a sh fine A blow reg hits off face p0 with eq|eq
    · rw [eq];exact p0
    · rw [eq];simpa only [neg_zero] using flat_plane_neg_normal A p0
  refine ⟨free,?_⟩
  intro x xl height
  have xr:x∈L\S:=⟨xl,free x height⟩
  have f:IsFlatBlowdownPlane A m (inner ℝ x m):=by
    rcases eq_or_lt_of_le height with eq|strict
    · rw [←eq];exact face
    by_contra gap
    obtain ⟨r,rp,cap⟩:=localDecay strict
    obtain ⟨k,ku,tan⟩:=A.affine_leaf_of_local_original_curvature_decay_along_the_same_ultrafilter normal xr rp cap
    have all:=a_genuine_flat_plane_preserves_every_strict_height_order_on_an_actual_leaf s fine sh A blow reg hits off face xr strict.ne'
    have side:=all.resolve_right (fun h=>strict.not_ge (h x (A.mem_leaf_self x)).le)
    have closedSide:closure (A.leaf x)⊆{v:E3|c≤ inner ℝ v m}:=closure_minimal
      (fun v hv=>(side v hv).le) (isClosed_le continuous_const (continuous_id.inner continuous_const))
    obtain ⟨W,_,eq⟩:=A.leaf_open_in_plane_of_constant_normal xr ku tan
    have inPlane:closure (A.leaf x)⊆{v:E3|inner ℝ v k=inner ℝ x k}:=closure_minimal
      (fun v hv=>(eq ▸ hv).2) (isClosed_eq (continuous_id.inner continuous_const) continuous_const)
    obtain ⟨_,⟨v,vc,_,missing⟩,_⟩:=every_point_at_a_nonflat_height_of_an_actual_blowdown_lies_in_a_single_topological_plane_with_nonclosed_physical_image s fine sh A blow reg hits off (N ∘ X) nc nu orth central xr gap
    exact missing (raw_single_flat_leaf_closed_away_from_singular fine A reg hits off xr ku tan vc (free v (closedSide vc)) (inPlane vc))
  have leaf:=(every_genuine_flat_level_of_any_unmarked_original_blowdown_is_the_closure_of_one_regular_punctured_plane s fine sh A blow reg hits off f xr rfl).1
  refine ⟨f,?_⟩
  rw [leaf]
  ext v
  constructor
  · exact fun h=>h.1
  · exact fun h=>⟨h,free v ((show inner ℝ v m=inner ℝ x m from h).symm ▸ height)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_whole_far_halfspace_of_any_full_regular_positive_flat_plane_of_an_unmarked_blowdown_has_only_entire_regular_parallel_leaves
