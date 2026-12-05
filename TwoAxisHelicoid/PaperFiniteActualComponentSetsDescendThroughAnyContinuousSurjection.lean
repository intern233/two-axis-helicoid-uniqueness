import TwoAxisHelicoid.PaperOneFinitelyPartitionedRegularLevelOfAPuncturedHolomorphicHeightGivesMeromorphicExtension
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Topology
/-- Finitely many connected components descend under an actual continuous
surjection, with no local connectedness or manifold hypothesis. -/
theorem a_continuous_surjection_preserves_finiteness_of_the_set_of_actual_connected_components
    {X Y:Type*}[TopologicalSpace X][TopologicalSpace Y](g:X→Y)(cg:Continuous g)(onto:Surjective g)
    (fin:(range (connectedComponent:X→Set X)).Finite):
    (range (connectedComponent:Y→Set Y)).Finite:=by
  classical
  let U:=range (connectedComponent:X→Set X)
  let φ:U→Set Y:=fun A=>connectedComponent (g A.property.choose)
  let _:Finite U:=fin.to_subtype
  apply (Set.finite_range φ).subset
  rintro _ ⟨y,rfl⟩
  obtain ⟨p,rfl⟩:=onto y
  let A:U:=⟨connectedComponent p,mem_range_self _⟩
  have own:p∈connectedComponent A.property.choose:=by rw [A.property.choose_spec];exact mem_connectedComponent
  exact ⟨A,connectedComponent_eq (cg.mapsTo_connectedComponent A.property.choose own)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_continuous_surjection_preserves_finiteness_of_the_set_of_actual_connected_components
