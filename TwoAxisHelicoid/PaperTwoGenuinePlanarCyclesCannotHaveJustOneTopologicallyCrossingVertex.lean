import TwoAxisHelicoid.JordanLocalSides
import TwoAxisHelicoid.FourPlaneLinesJordan
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric
open scoped Topology
/-- The complement near a genuine Jordan vertex cannot lie in a single
connected part of the global complement. -/
theorem no_connected_complement_set_covers_a_full_local_punctured_jordan_neighborhood
    {C T U:Set Schoenflies.Plane}{v:Schoenflies.Plane}
    (curve:Schoenflies.IsJordanCurve C)(vc:v∈C)(nb:U∈𝓝 v)
    (away:T⊆Cᶜ)(conn:IsPreconnected T)(cover:U\C⊆T):False:=by
  have sep:=Schoenflies.jordan_curve_theorem curve
  obtain ⟨p,pu,pin⟩:=mem_closure_iff_nhds.mp
    (frontier_subset_closure (sep.frontier_inside.symm ▸ vc)) U nb
  obtain ⟨q,qu,qout⟩:=mem_closure_iff_nhds.mp
    (frontier_subset_closure (sep.frontier_outside.symm ▸ vc)) U nb
  have pp:p∈T:=cover ⟨pu,Schoenflies.inside_subset_compl pin⟩
  have qq:q∈T:=cover ⟨qu,Schoenflies.outside_subset_compl qout⟩
  have subset:=conn.subset_connectedComponentIn pp away
  rw [sep.connectedComponentIn_eq_inside pin] at subset
  exact (Set.disjoint_left.mp Schoenflies.disjoint_inside_outside) (subset qq) qout

/-- A connected track in the complement cannot join both actual local
sides at a Jordan vertex. This version takes the two chart sides as sets
and applies directly to material arcs after chart identification. -/
theorem one_connected_avoiding_track_cannot_meet_both_local_sides_of_a_planar_material_cycle
    {C A B D U:Set Schoenflies.Plane}{v:Schoenflies.Plane}
    (curve:Schoenflies.IsJordanCurve C)(vc:v∈C)(nb:U∈𝓝 v)
    (sides:U\C⊆A∪B)(a:IsPreconnected A)(b:IsPreconnected B)(d:IsPreconnected D)
    (ac:A⊆Cᶜ)(bc:B⊆Cᶜ)(dc:D⊆Cᶜ)
    (left:(A∩D).Nonempty)(right:(B∩D).Nonempty):False:=by
  apply no_connected_complement_set_covers_a_full_local_punctured_jordan_neighborhood curve vc nb
    (T:=A∪D∪B) (union_subset (union_subset ac dc) bc)
  · apply (a.union (Classical.choose left) (Classical.choose_spec left).1 (Classical.choose_spec left).2 d).union
      (Classical.choose right) (Or.inr (Classical.choose_spec right).2) (Classical.choose_spec right).1 b
  · intro q qu
    exact (sides qu).elim (fun h=>Or.inl (Or.inl h)) Or.inr
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.no_connected_complement_set_covers_a_full_local_punctured_jordan_neighborhood
#print axioms TwoAxisHelicoid.Paper.one_connected_avoiding_track_cannot_meet_both_local_sides_of_a_planar_material_cycle
