import TwoAxisHelicoid.PaperOneEntireRegularPositiveFlatPlaneInAnyUnmarkedBlowdownForcesEverySupportedNonnegativeHeightToBeGenuinelyFlatAndEveryNoncoreSingularityStrictlyNegative
import TwoAxisHelicoid.PaperEveryCompactSpatialWindowMadeOfGenuineRegularFlatHeightsHasVanishingRescaledCurvatureForAllItsOriginalMaterial
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- Simultaneous control of the true original normal lines and principal
curvature is uniform on the entire nonnegative side, compactly off the
origin, with no upper bound imposed on the heights. -/
theorem one_positive_regular_flat_plane_controls_all_original_curvature_and_normal_lines_on_every_compact_window_of_the_entire_nonnegative_halfspace
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(fine:(l:Filter ℕ)≤atTop)(sh:Tendsto a atTop (𝓝 0))
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧ B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (reg:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V→surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (off:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    (core:s.carrier){m:E3}{c:ℝ}(cp:0<c)(face:IsFlatBlowdownPlane A m c)
    (plane:∀v:E3,inner ℝ v m=c→v∉S)
    {N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){K:Set E3}(ck:IsCompact K)(nk:(0:E3)∉K)
    (pos:∀z∈K,0≤ inner ℝ z m){η:ℝ}(ep:0<η):
    ∀ᶠ i in (l:Filter ℕ),∀q:s.carrier,a i • coordinateToEuclidean (s.position q)∈K→
      surfaceCurvatureScale s.position q<η*a i ∧
      (‖N (coordinateToEuclidean (s.position q))-m‖<η ∨ ‖N (coordinateToEuclidean (s.position q))+m‖<η):=by
  obtain ⟨neg,flat,_⟩:=a_single_regular_positive_flat_plane_forces_every_nonnegative_material_height_to_be_genuinely_flat_and_all_noncore_singularities_strictly_negative s fine sh A blow reg hits off core cp face plane
  have full(z:E3)(zk:z∈K)(zl:z∈L):z∉S ∧ IsFlatBlowdownPlane A m (inner ℝ z m):=
    ⟨fun zs=>(neg z zs (fun e=>nk (e ▸ zk))).not_ge (pos z zk),flat z zl (pos z zk)⟩
  have curv:=all_material_over_a_compact_family_of_regular_flat_heights_has_vanishing_rescaled_curvature A fine reg off ck full ep
  have normals:=uniform_material_normal_lines_over_any_compact_set_of_parallel_regular_blowdown_plaques s normal fine A reg hits off (n:=m) ck (by
    intro z zk zl
    obtain ⟨ns,f⟩:=full z zk zl
    have zr:z∈L\S:=⟨zl,ns⟩
    exact ⟨zr,A.given_normal_eq_chart_sign zr face.1 (f.2.2.2 z zr rfl z (A.mem_leaf_self z))⟩) ep
  filter_upwards [curv,normals] with i ki ni
  exact fun q qk=>⟨ki q qk,ni q qk⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_positive_regular_flat_plane_controls_all_original_curvature_and_normal_lines_on_every_compact_window_of_the_entire_nonnegative_halfspace
