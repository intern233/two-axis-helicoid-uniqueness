import TwoAxisHelicoid.PaperASeparatedHighHorizontalSliceOnAnyUnmarkedOriginalSurfaceForcesFourDistinctActualCrossingsOfEverySufficientlyLargeSpatialSphere
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric
open scoped Topology
/-- The radius threshold may depend on the height and on the requested count. Each selected point is a physical point on the exact sphere. -/
theorem infinitely_many_distinct_whole_proper_components_at_one_physical_height_force_every_prescribed_number_of_distinct_points_on_all_large_spheres
    {M:Set E3}(h:E3→ℝ)(c:ℝ)
    :
    let L := {p:M|h (p:E3)=c}
    {C:Set L| (∃p:L,C=connectedComponent p) ∧
      ∃γ:ℝ→C,IsProperMap (fun t=>(show E3 from (γ t).val.val))}.Infinite →
    ∀n:ℕ,∀ᶠ R:ℝ in atTop,c∈physicalLevelsWithManyCrossings h (M∩sphere 0 R) n:=by
  classical
  intro L many n
  let A:={C:Set L| (∃p:L,C=connectedComponent p) ∧
    ∃γ:ℝ→C,IsProperMap (fun t=>(show E3 from (γ t).val.val))}
  let f:ℕ↪A:=many.natEmbedding A
  choose p comp using fun j:Fin n=>(f j).property.1
  choose γ proper using fun j:Fin n=>(f j).property.2
  let X(j:Fin n)(t:ℝ):E3:=(γ j t).val.val
  have bound:∀ᶠ R:ℝ in atTop,∀j:Fin n,‖X j 0‖ < R:=eventually_all.mpr fun j=>eventually_gt_atTop _
  filter_upwards [bound] with R large
  have cross(j:Fin n):∃t:ℝ,‖X j t‖=R:=by
    obtain ⟨⟨a,_,eq⟩,_⟩:=both_tails_of_a_proper_physical_line_cross_each_strictly_larger_sphere (X j) (proper j) 0 (large j)
    exact ⟨a,eq⟩
  choose t ht using cross
  refine ⟨fun j=>X j (t j),?_,?_⟩
  · intro i j same
    have ij:(γ i (t i)).val=(γ j (t j)).val:=Subtype.ext (Subtype.ext same)
    have mi: (γ i (t i)).val∈connectedComponent (p i):=comp i ▸ (γ i (t i)).property
    have mj: (γ j (t j)).val∈connectedComponent (p j):=comp j ▸ (γ j (t j)).property
    rw [ij] at mi
    have e:(f (i:ℕ)).val=(f (j:ℕ)).val:=(comp i).trans ((connectedComponent_eq mi).trans ((connectedComponent_eq mj).symm.trans (comp j).symm))
    exact Fin.ext (f.injective (Subtype.ext e))
  · intro j
    exact ⟨⟨(γ j (t j)).val.val.property,mem_sphere_zero_iff_norm.mpr (ht j)⟩,(γ j (t j)).val.property⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.infinitely_many_distinct_whole_proper_components_at_one_physical_height_force_every_prescribed_number_of_distinct_points_on_all_large_spheres
