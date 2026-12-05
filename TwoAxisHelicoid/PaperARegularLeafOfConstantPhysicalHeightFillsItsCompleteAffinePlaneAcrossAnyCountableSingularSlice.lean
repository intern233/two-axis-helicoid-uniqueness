import TwoAxisHelicoid.PaperEveryOriginalSurfaceHasTwoFixedDifferentCoordinateEquatorsWithSingularDoubleOrPlanarLeafContactsAtEveryBlowdown
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- A single regular leaf lying in a plane forces that whole plane to be
a genuine atlas plane when its singular slice is countable. The other
leaves can be curved and a previously known flat plane is unnecessary. -/
theorem an_entire_constant_height_leaf_with_a_countable_singular_slice_gives_a_genuine_flat_blowdown_plane
    (s:PaperSurface){a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)
    {S L:Set E3}(A:BlowdownRegularAtlas s a l S L)
    (blow:∀x∈S,∀V∈𝓝 x,∀B:ℝ,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V ∧
      B<surfaceCurvatureScale (fun q=>a i • s.position q) p)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {x m:E3}(reg:x∈L\S)(unit:‖m‖=1){c:ℝ}(flat:∀y∈A.leaf x,inner ℝ y m=c)
    (count:(S∩{y:E3|inner ℝ y m=c}).Countable):IsFlatBlowdownPlane A m c:=by
  have zero:=flat x (A.mem_leaf_self x)
  let H:E3→L[ℝ]ℝ:={
    toFun:=fun v=>inner ℝ v m
    map_add':=fun a b=>inner_add_left _ _ _
    map_smul':=fun r v=>real_inner_smul_left _ _ _
    cont:=continuous_id.inner continuous_const }
  have tangent:=A.leaf_tangent_of_constant_height reg H (d:=c) flat
  have count':(S∩{y:E3|inner ℝ y m=inner ℝ x m}).Countable:=by rwa [zero]
  have full:=raw_single_flat_leaf_fills_plane_of_preconnected finer A regular hits outside reg unit tangent
    (isPathConnected_plane_sdiff_of_countable_slice unit count').isConnected.isPreconnected
  rw [zero] at full
  refine ⟨unit,?_,⟨x,reg,zero⟩,?_⟩
  · intro y yp
    by_cases sy:y∈S
    · by_contra notL
      obtain ⟨V,v,miss⟩:=outside y notL
      obtain ⟨_,⟨⟨p,pv,_⟩,absent⟩⟩:=((blow y sy V v 0).and miss).exists
      exact absent p pv
    exact (A.leaf_subset_regular reg (full.symm ▸ (show y∈{z:E3|inner ℝ z m=c}\S from ⟨yp,sy⟩))).1
  · intro y yr yp z yz v tv
    have yx:y∈A.leaf x:=full.symm ▸ ⟨yp,yr.2⟩
    exact tangent z (Relation.EqvGen.trans x y z yx yz) v tv
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_entire_constant_height_leaf_with_a_countable_singular_slice_gives_a_genuine_flat_blowdown_plane

