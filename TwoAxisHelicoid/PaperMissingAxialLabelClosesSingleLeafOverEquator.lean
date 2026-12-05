import TwoAxisHelicoid.PaperEveryMaterialLabelAboveAPlaneReachesTrueAxis
import TwoAxisHelicoid.PaperEveryDoubleSheetHeightIsGenuinelyFlat
import TwoAxisHelicoid.PaperAffineBoundaryPlaneInClosedHalfspace
import TwoAxisHelicoid.PaperSingleSheetLeafIsOpenInSupport
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function
open scoped Topology Manifold ContDiff RealInnerProductSpace
/-- If a true positive axial ray misses one end label, each upper leaf
bearing that label is single and relatively closed in the open
halfspace, and its closure contains the entire equator. -/
theorem positive_leaf_missing_axial_label_is_closed_single_over_full_equator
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
    {x:E3}(xr:x∈L\P)(xp:0< inner ℝ x m){u:ℂ}
    (first:u∈materialLimitFiber l (fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)) (d ∘ j) x)
    (miss:∀t:ℝ,0<t→u∉materialLimitFiber l (fun i (q:s.carrier)=>a i • coordinateToEuclidean (s.position q)) (d ∘ j) (t • m)):
    (∀y∈A.leaf x,0< inner ℝ y m ∧ ¬HasDoubleNormalSheets s (N ∘ coordinateToEuclidean ∘ s.position) a l P L y) ∧
    (∀y:E3,0< inner ℝ y m→y∈closure (A.leaf x)→y∈A.leaf x) ∧
    {y:E3|inner ℝ y m=0}⊆closure (A.leaf x):=by
  obtain ⟨nc,un,orth⟩:=original_geometric_normal_in_physical_chart s hs normal
  have labels:=every_single_material_label_propagates_to_the_whole_closed_regular_leaf s hs j jp normal hS d hd core rp target lim
    finer (shr.mono_left finer) A zero regular hits outside xr first
  have pos:=regular_leaf_strictly_above_flat_plane A flat xr xp
  have noD(y:E3)(yr:y∈L\P)(yp:0< inner ℝ y m)(hy:y∈closure (A.leaf x)):
      ¬HasDoubleNormalSheets s (N ∘ coordinateToEuclidean ∘ s.position) a l P L y:=by
    intro dbl
    have fy:=raw_double_sheet_point_yields_flat_plane_at_its_own_height s finer shr A blow regular hits outside nc un orth flat dbl
    obtain ⟨t,le,hit⟩:=every_actual_label_above_flat_barrier_occurs_on_normal_axis s hs j jp normal hS no d hd core rp target lim
      finer shr A zero regular hits outside blow fy yr le_rfl (labels y hy)
    exact miss t (yp.trans_le le) hit
  refine ⟨fun y hy=>⟨pos y hy,noD y (A.leaf_subset_regular xr hy) (pos y hy) (subset_closure hy)⟩,?_,?_⟩
  · intro y yp hy
    by_cases ys:y∈P
    · exact ((miss (inner ℝ y m) yp) ((conf y ys) ▸ labels y hy)).elim
    have inside:closure (A.leaf x)⊆L:=closure_minimal (fun z hz=>(A.leaf_subset_regular xr hz).1) A.closedL
    have yr:y∈L\P:=⟨inside hy,ys⟩
    by_contra bad
    have dis:= (A.leaf_eq_or_disjoint x y).resolve_left (fun eq=>bad (eq ▸ A.mem_leaf_self y))
    have acc:y∈closure (L\A.leaf y):=closure_mono (fun z hz=>⟨(A.leaf_subset_regular xr hz).1,
      fun yy=>Set.disjoint_left.mp dis hz yy⟩ : A.leaf x⊆L\A.leaf y) hy
    exact noD y yr yp hy (accumulating_leaves_force_actual_double_normal_sheets finer A yr (regular y yr.2) hits _ nc un orth acc)
  · obtain ⟨n,nu,whole⟩:=every_raw_leaf_of_nonfillable_surface_contains_full_plane_in_closure s a shr finer A blow regular hits outside hs normal hS no
    obtain ⟨h,plane⟩:=whole x xr
    have high:closure (A.leaf x)⊆{z:E3|0≤ inner ℝ z m}:=closure_minimal (fun z hz=>(pos z hz).le)
      (isClosed_le continuous_const (continuous_id.inner continuous_const))
    obtain ⟨t,nonneg,hit⟩:=full_affine_plane_above_barrier_meets_normal_axis nu flat.1 (fun z hz=>high (plane hz))
    have t0:t=0:=le_antisymm (le_of_not_gt (fun tp=>miss t tp (labels _ (plane hit)))) nonneg
    subst t
    have h0:h=0:=by simpa using hit.symm
    rw [h0] at plane
    exact (plane_through_zero_in_closed_halfspace_contains_equator nu flat.1 (fun z hz=>high (plane hz))).trans plane
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.positive_leaf_missing_axial_label_is_closed_single_over_full_equator
