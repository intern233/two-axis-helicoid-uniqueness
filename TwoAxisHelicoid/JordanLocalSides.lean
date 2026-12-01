import TwoAxisHelicoid.Vendor.Schoenflies.JordanClosed

namespace TwoAxisHelicoid
open Set Filter Topology
open scoped Topology

/-- If a Jordan curve has two connected local sides at one of its
points, one chosen point from each side cannot both lie outside the
bounded region. All global separation facts come from the proved
Jordan theorem. -/
theorem jordan_local_sides_meet_inside
    {C A B U : Set Schoenflies.Plane} {p a b : Schoenflies.Plane}
    (curve : Schoenflies.IsJordanCurve C) (onCurve : p∈C)
    (neighborhood : U∈𝓝 p) (cover : U\C⊆A∪B)
    (connectedA : IsPreconnected A) (connectedB : IsPreconnected B)
    (offA : A⊆Cᶜ) (offB : B⊆Cᶜ) (aA : a∈A) (bB : b∈B) :
    a∈Schoenflies.inside C ∨ b∈Schoenflies.inside C := by
  have separation := Schoenflies.jordan_curve_theorem curve
  have boundary : p∈frontier (Schoenflies.inside C) := by
    rw [separation.frontier_inside]
    exact onCurve
  obtain ⟨q,qU,qInside⟩ := (mem_closure_iff_nhds.mp
    (frontier_subset_closure boundary)) U neighborhood
  have qOff : q∉C := Schoenflies.inside_subset_compl qInside
  rcases cover ⟨qU,qOff⟩ with qA | qB
  · left
    have subset := connectedA.subset_connectedComponentIn qA offA
    rw [separation.connectedComponentIn_eq_inside qInside] at subset
    exact subset aA
  · right
    have subset := connectedB.subset_connectedComponentIn qB offB
    rw [separation.connectedComponentIn_eq_inside qInside] at subset
    exact subset bB

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.jordan_local_sides_meet_inside
