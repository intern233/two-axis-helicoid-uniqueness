import TwoAxisHelicoid.Vendor.Schoenflies.Curve
import Mathlib.Topology.Connected.LocallyPathConnected

namespace TwoAxisHelicoid
open Set Topology

/-- Paths from a common accessible boundary point can be extended
inside the two actual open components. The resulting path passes
through that boundary point and keeps the two endpoints in distinct
components. -/
theorem path_through_accessible_components
    {U V : Set Schoenflies.Plane} (openU : IsOpen U) (contained : U⊆V)
    {p a b x y : Schoenflies.Plane} (aU : a∈U) (bU : b∈U)
    (separate : connectedComponentIn U a≠connectedComponentIn U b)
    (accessA : JoinedIn V p a) (accessB : JoinedIn V p b)
    (xA : x∈connectedComponentIn U a) (yB : y∈connectedComponentIn U b) :
    connectedComponentIn U x≠connectedComponentIn U y ∧
      ∃ γ : Path x y, range γ⊆V ∧ p∈range γ := by
  have joinedA := openU.connectedComponentIn.isConnected_iff_isPathConnected.mp
    (isConnected_connectedComponentIn_iff.mpr aU)
  have joinedB := openU.connectedComponentIn.isConnected_iff_isPathConnected.mp
    (isConnected_connectedComponentIn_iff.mpr bU)
  have first : JoinedIn V p x := accessA.trans
    ((joinedA.joinedIn a (mem_connectedComponentIn aU) x xA).mono
      ((connectedComponentIn_subset U a).trans contained))
  have second : JoinedIn V p y := accessB.trans
    ((joinedB.joinedIn b (mem_connectedComponentIn bU) y yB).mono
      ((connectedComponentIn_subset U b).trans contained))
  refine ⟨?_,first.somePath.symm.trans second.somePath,?_,?_⟩
  · intro equal
    apply separate
    exact (connectedComponentIn_eq xA).trans (equal.trans (connectedComponentIn_eq yB).symm)
  · rw [Path.trans_range,Path.symm_range]
    rintro q (⟨t,rfl⟩ | ⟨t,rfl⟩)
    · exact first.somePath_mem t
    · exact second.somePath_mem t
  · rw [Path.trans_range]
    exact Or.inl first.somePath.symm.target_mem_range

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.path_through_accessible_components
