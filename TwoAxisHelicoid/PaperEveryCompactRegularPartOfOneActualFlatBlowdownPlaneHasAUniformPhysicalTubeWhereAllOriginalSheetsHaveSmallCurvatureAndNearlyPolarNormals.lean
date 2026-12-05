import TwoAxisHelicoid.PaperOriginalNormalsFlattenUniformlyOnEachCompactPortionOfARegularFlatLevel
import TwoAxisHelicoid.PaperAllMaterialCurvatureVanishesOnOneFlatLeaf
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function Complex InnerProductSpace
open scoped RealInnerProductSpace Topology Manifold ContDiff
theorem every_compact_regular_piece_of_a_genuine_flat_level_has_one_uniform_tube_where_all_original_material_has_small_rescaled_curvature_and_nearly_polar_normals
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N){a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {n:E3}{c:ℝ}(flat:IsFlatBlowdownPlane A n c){K:Set E3}(compact:IsCompact K)
    (plane:∀x∈K,inner ℝ x n=c ∧ x∉S){ε:ℝ}(ep:0<ε):
    let Z:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    ∃δ>0,∀ᶠ i in (l:Filter ℕ),∀p:s.carrier,∀y∈K,dist (Z i p) y<δ →
      surfaceCurvatureScale s.position p<ε*a i ∧
      (‖N (coordinateToEuclidean (s.position p))-n‖<ε ∨ ‖N (coordinateToEuclidean (s.position p))+n‖<ε):=by
  intro Z
  obtain ⟨U,op,sub,ang⟩:=compact_regular_flat_level_controls_every_original_normal s normal finer A regular hits outside flat compact plane ep
  let P:=fun i y=>∀p:s.carrier,Z i p=y → surfaceCurvatureScale s.position p<ε*a i
  have localB(x:E3)(xK:x∈K):∃r>0,∀ᶠ i in (l:Filter ℕ),∀y∈ball x r,P i y:=by
    obtain ⟨lev,free⟩:=plane x xK
    have xr:x∈L \ S:=⟨flat.2.1 lev,free⟩
    obtain ⟨r,rp,data⟩:=all_actual_sheets_near_one_flat_leaf_have_vanishing_rescaled_curvature A finer regular outside xr flat.1 (flat.2.2.2 x xr lev) ep
    refine ⟨r,rp,?_⟩
    filter_upwards [data] with i all y near p eq
    apply all p
    change dist (Z i p) x<r
    rw [eq];exact mem_ball.mp near
  obtain ⟨V,vo,vsub,bnd⟩:=compact_eventual_physical_neighborhood compact P localB
  obtain ⟨δ,dp,tube⟩:=compact.exists_thickening_subset_open (vo.inter op) (subset_inter vsub sub)
  refine ⟨δ,dp,?_⟩
  filter_upwards [ang,bnd] with i nar curv p y yK near
  have hit:=tube (Metric.mem_thickening_iff.mpr ⟨y,yK,near⟩)
  exact ⟨curv _ hit.1 p rfl,nar p hit.2⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_compact_regular_piece_of_a_genuine_flat_level_has_one_uniform_tube_where_all_original_material_has_small_rescaled_curvature_and_nearly_polar_normals
