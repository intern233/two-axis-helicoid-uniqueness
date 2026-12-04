import TwoAxisHelicoid.PaperBoundedAreaIsolatesActualLeaves
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
theorem continuous_connected_set_avoiding_height_lies_on_one_side
    {Y:Type*} [TopologicalSpace Y] {S:Set Y} (conn:IsPreconnected S) {f:Y→ℝ} (cont:Continuous f)
    {x:Y} (inside:x∈S) {t:ℝ} (miss:∀y∈S,f y≠t):
    (∀y∈S,t<f y) ∨ (∀y∈S,f y<t):=by
  rcases lt_or_gt_of_ne (miss x inside) with low|high
  · right
    intro y ys
    by_contra! large
    obtain ⟨v,vs,eq⟩:=conn.intermediate_value inside ys cont.continuousOn (show t∈Icc (f x) (f y) from ⟨low.le,large⟩)
    exact miss v vs eq
  · left
    intro y ys
    by_contra! small
    obtain ⟨v,vs,eq⟩:=conn.intermediate_value ys inside cont.continuousOn (show t∈Icc (f y) (f x) from ⟨small,high.le⟩)
    exact miss v vs eq

theorem continuous_connected_set_hits_all_heights_up_to_spatial_boundary
    {Y:Type*} [TopologicalSpace Y] {S:Set Y} (conn:IsPreconnected S) {f:Y→ℝ} (cont:Continuous f)
    {x y:Y} (inside:x∈S) (cy:y∈closure S):Ioo (min (f x) (f y)) (max (f x) (f y))⊆f '' S:=by
  intro u hu
  rcases le_total (f x) (f y) with h|h
  · rw [min_eq_left h,max_eq_right h] at hu
    obtain ⟨z,up,zs⟩:=mem_closure_iff_nhds.mp cy (f ⁻¹' Ioi u) ((cont.tendsto y) (Ioi_mem_nhds hu.2))
    exact conn.intermediate_value inside zs cont.continuousOn ⟨hu.1.le,le_of_lt up⟩
  · rw [min_eq_right h,max_eq_left h] at hu
    obtain ⟨z,lo,zs⟩:=mem_closure_iff_nhds.mp cy (f ⁻¹' Iio u) ((cont.tendsto y) (Iio_mem_nhds hu.1))
    exact conn.intermediate_value zs inside cont.continuousOn ⟨le_of_lt lo,hu.2.le⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.continuous_connected_set_avoiding_height_lies_on_one_side
#print axioms TwoAxisHelicoid.Paper.continuous_connected_set_hits_all_heights_up_to_spatial_boundary
