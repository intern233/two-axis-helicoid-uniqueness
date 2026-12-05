import TwoAxisHelicoid.PaperSecondaryBlowdownCentralPuncturedPlaneAndDownwardSingularCone
import TwoAxisHelicoid.PaperClosedAffinePlaneMeetsTrueAxisAboveBarrier
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology RealInnerProductSpace

/-- On an actual flat level with a unique singular point, every regular
point is on the same punctured affine plane. That leaf is dense in the
whole plane, including its singular point. -/
theorem every_flat_level_with_one_singularity_is_one_dense_punctured_leaf
    {s:PaperSurface}{a:ℕ→ℝ}{l:Ultrafilter ℕ}(finer:(l:Filter ℕ)≤atTop)
    {S P:Set E3}(A:BlowdownRegularAtlas s a l S P)
    (regular:∀x∉S,∃V∈𝓝 x,∃B:ℝ,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V →
      surfaceCurvatureScale (fun q=>a i • s.position q) p≤B)
    (hits:∀x∈P,∀V∈𝓝 x,∀ᶠ i in atTop,∃p:s.carrier,a i • coordinateToEuclidean (s.position p)∈V)
    (outside:∀x∉P,∃V∈𝓝 x,∀ᶠ i in atTop,∀p:s.carrier,a i • coordinateToEuclidean (s.position p)∉V)
    {m z:E3}{c:ℝ}(flat:IsFlatBlowdownPlane A m c)(zs:z∈S)(level:inner ℝ z m=c)
    (unique:∀y∈S,inner ℝ y m=c → y=z)(x:E3)(xh:inner ℝ x m=c)(off:x≠z):
    x∈P\S ∧ A.leaf x={y:E3|inner ℝ y m=c}\{z} ∧
    closure (A.leaf x)={y:E3|inner ℝ y m=c} ∧ z∈closure (A.leaf x):=by
  have xr:x∈P\S:=⟨flat.2.1 xh,fun pin=>off (unique x pin xh)⟩
  have slice:S∩{y:E3|inner ℝ y m=c}={z}:=by
    ext y
    constructor
    · rintro ⟨pin,h⟩
      exact unique y pin h
    · rintro rfl
      exact ⟨zs,level⟩
  have cnt:(S∩{y:E3|inner ℝ y m=inner ℝ x m}).Countable:=by
    rw [xh,slice];exact countable_singleton z
  have leaf:=raw_single_flat_leaf_fills_plane_of_preconnected finer A regular hits outside xr flat.1
    (flat.2.2.2 x xr xh) (isPathConnected_plane_sdiff_of_countable_slice flat.1 cnt).isConnected.isPreconnected
  rw [xh] at leaf
  have eq:A.leaf x={y:E3|inner ℝ y m=c}\{z}:=by
    rw [leaf]
    ext y
    constructor
    · rintro ⟨h,ns⟩;exact ⟨h,fun yz=>ns (by rwa [show y=z from yz])⟩
    · rintro ⟨h,nz⟩;exact ⟨h,fun pin=>nz (unique y pin h)⟩
  have closed:IsClosed {y:E3|inner ℝ y m=c}:=isClosed_eq (continuous_id.inner continuous_const) continuous_const
  have dense:=physical_affine_plane_is_in_closure_of_plane_off_one_dimensional_set
    (S:={z}) (by simp) flat.1 c
  have turn:{y:E3|inner ℝ m y=c}={y:E3|inner ℝ y m=c}:=by
    ext y;change inner ℝ m y=c ↔ inner ℝ y m=c;rw [real_inner_comm m y]
  rw [turn,←eq] at dense
  have full:closure (A.leaf x)={y:E3|inner ℝ y m=c}:=Subset.antisymm
    (closure_minimal (eq ▸ sdiff_subset) closed) dense
  exact ⟨xr,eq,full,full ▸ level⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_flat_level_with_one_singularity_is_one_dense_punctured_leaf

