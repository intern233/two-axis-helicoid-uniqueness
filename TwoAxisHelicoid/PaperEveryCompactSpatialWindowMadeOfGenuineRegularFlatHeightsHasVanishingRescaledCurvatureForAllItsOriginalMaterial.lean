import TwoAxisHelicoid.PaperAllMaterialCurvatureVanishesOnOneFlatLeaf
import TwoAxisHelicoid.PaperEveryUniformCurvatureBallOnAnArbitraryFlatBlowdownLevelHasTheCorrectOriginalNormal
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- Compact spatial windows may contain several regular flat levels, with
arbitrary original sheet multiplicity. The curvature bound applies to every
material point over the window. -/
theorem all_material_over_a_compact_family_of_regular_flat_heights_has_vanishing_rescaled_curvature
    {s:PaperSurface}{a:ℕ→ℝ}{l:Ultrafilter ℕ}{S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (fine:(l:Filter ℕ)≤atTop)
    (reg:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V→surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (off:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {K:Set E3}(ck:IsCompact K){m:E3}
    (full:∀x∈K,x∈L→x∉S ∧ IsFlatBlowdownPlane A m (inner ℝ x m)){η:ℝ}(ep:0<η):
    ∀ᶠ i in (l:Filter ℕ),∀q:s.carrier,a i • coordinateToEuclidean (s.position q)∈K→
      surfaceCurvatureScale s.position q<η*a i:=by
  let X:=fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)
  let C:=fun i (y:E3)=>∀q:s.carrier,X i q=y→surfaceCurvatureScale s.position q<η*a i
  obtain ⟨U,_,sub,all⟩:=compact_eventual_physical_neighborhood ck C (by
    intro x xk
    by_cases xl:x∈L
    · obtain ⟨ns,flat⟩:=full x xk xl
      have xr:x∈L\S:=⟨xl,ns⟩
      obtain ⟨r,rp,small⟩:=all_actual_sheets_near_one_flat_leaf_have_vanishing_rescaled_curvature A fine reg off xr flat.1 (flat.2.2.2 x xr rfl) ep
      refine ⟨r,rp,small.mono ?_⟩
      rintro i si y hy q eq
      subst y
      exact si q (mem_ball.mp hy)
    · obtain ⟨V,nb,avoid⟩:=off x xl
      obtain ⟨r,rp,inside⟩:=Metric.mem_nhds_iff.mp nb
      refine ⟨r,rp,?_⟩
      filter_upwards [fine avoid] with i none
      rintro y hy q eq
      subst y
      exact (none q (inside hy)).elim)
  exact all.mono fun i vi q qk=>vi _ (sub qk) q rfl
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.all_material_over_a_compact_family_of_regular_flat_heights_has_vanishing_rescaled_curvature
