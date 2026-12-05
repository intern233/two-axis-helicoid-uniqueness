import TwoAxisHelicoid.PaperClosedPositiveSingleLeafMeetsActualAxis
import TwoAxisHelicoid.PaperMissingAxialLabelClosesSingleLeafOverEquator
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function
open scoped Topology Manifold ContDiff RealInnerProductSpace
/-- Every positive-height material label of the original finite round
end occurs over the positive true ray in the same raw limit. This
includes the whole first positive gap, even when there is no positive
flat barrier anywhere in the atlas. -/
theorem every_true_halfspace_material_label_occurs_on_positive_axis
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) (j:s.carrier≃ₜM)
    (jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    {N:E3→E3} (normal:IsGeometricUnitNormalField M N) {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (no:letI:=S
      ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    (d:OpenPartialHomeomorph M ℂ) (hd:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    (core:IsCompact d.sourceᶜ) {r R:ℝ} (rp:0<r)
    (target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R}) (lim:Tendsto (fun p:M=>‖d p‖) (cocompact M) (𝓝 r))
    {a:ℕ→ℝ} {l:Ultrafilter ℕ} (finer:(l:Filter ℕ)≤atTop) (shr:Tendsto a atTop (𝓝 0))
    {P L:Set E3} (A:BlowdownRegularAtlas s a l P L) (zero:(0:E3)∈P)
    (regular:∀x∉P,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V→
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    (blow:∀w∈P,∀V∈𝓝 w,∀B:ℝ,∀ᶠ i in atTop,∃q:s.carrier,a i • coordinateToEuclidean (s.position q)∈V ∧
      B<surfaceCurvatureScale (fun v=>a i • s.position v) q)
    {m:E3}(flat:IsFlatBlowdownPlane A m 0)(conf:∀z∈P,z=(inner ℝ z m) • m)
    (axis:∀i:ℕ,∀t:ℝ,t • m∈range (fun (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)))
    {x:E3}(xp:0< inner ℝ x m){u:ℂ}
    (first:u∈materialLimitFiber l (fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)) (d ∘ j) x):
    ∃t:ℝ,0<t ∧ u∈materialLimitFiber l (fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)) (d ∘ j) (t • m):=by
  by_cases xs:x∈P
  · exact ⟨_,xp,(conf x xs) ▸ first⟩
  have inL:x∈L:=by
    by_contra bad
    obtain ⟨q,cv,_⟩:=first
    obtain ⟨V,nv,skip⟩:=outside x bad
    obtain ⟨i,avoid,near⟩:=(Filter.Eventually.and (finer skip) (cv.eventually nv)).exists
    exact avoid (q i) near
  have reg:x∈L\P:=⟨inL,xs⟩
  by_contra! miss
  obtain ⟨side,closed,full⟩:=positive_leaf_missing_axial_label_is_closed_single_over_full_equator s hs j jp normal hS no d hd core rp target lim
    finer shr A zero regular hits outside blow flat conf reg xp first miss
  obtain ⟨nc,un,orth⟩:=original_geometric_normal_in_physical_chart s hs normal
  have central:∀y∈P,inner ℝ y m=0→y=0:=fun y hy eq=>(conf y hy).trans (by rw [eq,zero_smul])
  obtain ⟨t,tp,hit⟩:=closed_positive_single_leaf_above_regular_equator_meets_true_normal_axis s finer shr A regular hits outside
    _ nc un orth flat.1 central axis reg side full closed
  exact miss t tp (every_single_material_label_propagates_to_the_whole_closed_regular_leaf s hs j jp normal hS d hd core rp target lim
    finer (shr.mono_left finer) A zero regular hits outside reg first _ (subset_closure hit))
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_true_halfspace_material_label_occurs_on_positive_axis
