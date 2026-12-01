import Mathlib.Topology.Homotopy.Lifting

set_option autoImplicit false
namespace TwoAxisHelicoid

/-- A connected covering of a simply connected, locally path connected
space is bijective. Both inverse identities follow from actual lifting
and uniqueness, with a specified point in the covering space. -/
theorem connected_covering_simply_connected_bijective
    {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]
    [PreconnectedSpace E] [SimplyConnectedSpace B] [LocallyPathConnectedSpace B]
    {p : E → B} (covering : IsCoveringMap p) (e : E) : Function.Bijective p := by
  obtain ⟨s,⟨base,right⟩,_⟩ := covering.existsUnique_continuousMap_lifts
    (ContinuousMap.id B) (p e) e rfl
  have rightInverse : Function.RightInverse s p := fun b => congrFun right b
  have equal : (s : B → E) ∘ p = id := by
    apply covering.eq_of_comp_eq (s.continuous.comp covering.continuous) continuous_id
    · funext a
      exact rightInverse (p a)
    · exact base
  have leftInverse : Function.LeftInverse s p := fun a => congrFun equal a
  exact ⟨leftInverse.injective,rightInverse.surjective⟩

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.connected_covering_simply_connected_bijective
