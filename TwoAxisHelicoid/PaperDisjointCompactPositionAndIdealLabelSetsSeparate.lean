import TwoAxisHelicoid.PaperEscapingMaterialLimitFiber
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric
/-- A compact family of spatial points and a compact family of material
labels, when disjoint at every material fiber, have uniform disjoint
neighborhoods already on the actual surfaces along the chosen ultrafilter. -/
theorem compact_spatial_and_material_sets_without_a_joint_limit_are_uniformly_separated
    {E Q Y:Type*}[PseudoMetricSpace E][PseudoMetricSpace Y][Nonempty Q]
    (l:Ultrafilter ℕ)(finer:(l:Filter ℕ)≤atTop)(X:ℕ→Q→E)(d:Q→Y)
    {K:Set E}{U:Set Y}(ck:IsCompact K)(cu:IsCompact U)
    (absent:∀x∈K,∀w∈U,w∉materialLimitFiber l X d x):
    ∃δ>0,∀ᶠ i in (l:Filter ℕ),∀x∈K,∀w∈U,∀q:Q,dist (X i q) x<δ → δ≤dist (d q) w:=by
  let Z:=fun i q=>(X i q,d q)
  obtain ⟨δ,dp,safe⟩:=uniform_neighborhood_of_converging_seeds l finer Z (fun _ _=>False) (ck.prod cu) (by
    intro z hz q cv
    have xy: Tendsto (fun i=>X i (q i)) (l:Filter ℕ) (𝓝 z.1) ∧ Tendsto (fun i=>d (q i)) (l:Filter ℕ) (𝓝 z.2):=
      (Prod.tendsto_iff _ _).mp cv
    exact False.elim (absent z.1 hz.1 z.2 hz.2 ⟨q,xy.1,xy.2⟩))
  refine ⟨δ,dp,?_⟩
  filter_upwards [safe] with i no
  intro x hx w hw q near
  by_contra! angle
  exact no (x,w) ⟨hx,hw⟩ q (show dist (Z i q) (x,w)<δ from (max_lt_iff).mpr ⟨near,angle⟩)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.compact_spatial_and_material_sets_without_a_joint_limit_are_uniformly_separated
