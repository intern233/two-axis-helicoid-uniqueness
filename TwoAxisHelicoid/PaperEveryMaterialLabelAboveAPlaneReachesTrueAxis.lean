import TwoAxisHelicoid.PaperActualMaterialFiberSaturatesWholeLeafClosure
import TwoAxisHelicoid.PaperClosedAffinePlaneMeetsTrueAxisAboveBarrier
import TwoAxisHelicoid.PaperNonfillableOriginalEndForcesFullGapBoundaryPlanes
import TwoAxisHelicoid.PaperIsolatedRawNormalAxisLeaf
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function
open scoped Topology Manifold ContDiff RealInnerProductSpace

/-- The closure of every real leaf of a nonfillable original surface
contains an entire affine plane, independent of its multiplicity. -/
theorem every_raw_leaf_of_nonfillable_surface_contains_full_plane_in_closure
    (s:PaperSurface)(a:ℕ→ℝ)(shr:Tendsto a atTop (𝓝 0)){l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop){P L:Set E3}
    (A:BlowdownRegularAtlas s a l P L)
    (blow:∀w∈P,∀V∈𝓝 w,∀B:ℝ,∀ᶠ i in atTop,∃q:s.carrier,a i • coordinateToEuclidean (s.position q)∈V ∧
      B<surfaceCurvatureScale (fun v=>a i • s.position v) q)
    (regular:∀x∉P,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V→
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈L,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉L,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {M:Set E3}(hs:s.image=M){N:E3→E3}(normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M}(hS:IsComplexStructureOf M N S)
    (no:letI:=S
      ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M)):
    ∃n:E3,‖n‖=1 ∧ ∀x∈L\P,∃c:ℝ,{z:E3|inner ℝ n z=c}⊆closure (A.leaf x):=by
  obtain ⟨n,J,un,_,_,_,all⟩:=raw_nonfillable_ends_force_full_concentration_plane_boundary_for_every_nonhorizontal_leaf s a shr finer A blow regular hits outside hs normal hS no
  have dim:dimH P≤1:=(raw_blowdown_singular_projection_cover s a shr finer A blow regular hits outside).1
  refine ⟨n,un,?_⟩
  intro x xr
  rcases all x xr with eq|⟨_,c,_,inc,_⟩
  · refine ⟨inner ℝ n x,?_⟩
    rw [eq]
    exact physical_affine_plane_is_in_closure_of_plane_off_one_dimensional_set dim un _
  · exact ⟨c,inc⟩

/-- The material label of any sample over a regular point on the upper
side of a flat barrier is realized somewhere on the normal half-axis above
that same barrier. No mass hypothesis on that label is required. -/
theorem every_actual_label_above_flat_barrier_occurs_on_normal_axis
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
    {m:E3}{b:ℝ}(flat:IsFlatBlowdownPlane A m b){x:E3}(xr:x∈L\P)(height:b≤ inner ℝ x m){u:ℂ}
    (first:u∈materialLimitFiber l (fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)) (d ∘ j) x):
    ∃t:ℝ,b≤t ∧ u∈materialLimitFiber l (fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)) (d ∘ j) (t • m):=by
  have high:closure (A.leaf x)⊆{w:E3|b≤ inner ℝ w m}:=by
    apply closure_minimal _ (isClosed_le continuous_const (continuous_id.inner continuous_const))
    intro y hy
    change b≤ inner ℝ y m
    by_contra! low
    have yr:=A.leaf_subset_regular xr hy
    have same: A.leaf x=A.leaf y:=(A.leaf_eq_or_disjoint x y).resolve_right fun dis=>Set.disjoint_left.mp dis hy (A.mem_leaf_self _)
    have yx:x∈A.leaf y:=same ▸ A.mem_leaf_self x
    have rev:=regular_leaf_strictly_above_flat_plane A (flat_plane_neg_normal A flat) yr
      (by rw [inner_neg_right];linarith) x yx
    rw [inner_neg_right] at rev;linarith
  obtain ⟨n,un,all⟩:=every_raw_leaf_of_nonfillable_surface_contains_full_plane_in_closure s a shr finer A blow regular hits outside hs normal hS no
  obtain ⟨c,plane⟩:=all x xr
  obtain ⟨t,bt,inPlane⟩:=full_affine_plane_above_barrier_meets_normal_axis un flat.1 (fun w h=>high (plane h))
  exact ⟨t,bt,every_single_material_label_propagates_to_the_whole_closed_regular_leaf s hs j jp normal hS d hd core rp target lim
    finer (shr.mono_left finer) A zero regular hits outside xr first _ (plane inPlane)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_raw_leaf_of_nonfillable_surface_contains_full_plane_in_closure
#print axioms TwoAxisHelicoid.Paper.every_actual_label_above_flat_barrier_occurs_on_normal_axis
