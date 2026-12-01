import TwoAxisHelicoid.ConnectedPatchConfinement
import Mathlib.Topology.Connected.LocallyPathConnected

namespace TwoAxisHelicoid
open Set Topology

/-- If a component misses the boundary of a compact patch, a path
within that component stays in the actual patch interior. This
allows connectedness in the whole surface to supply a controlled
patch path without assuming a separate local connectivity statement. -/
theorem compact_patch_component_path {M : Type*}
    [TopologicalSpace M] [T2Space M] [LocallyPathConnectedSpace M]
    {K U : Set M} (compactK : IsCompact K) (openU : IsOpen U)
    (avoids : Disjoint U (frontier K)) {p q : M}
    (pK : p∈K) (pU : p∈U) (joined : q∈connectedComponentIn U p) :
    JoinedIn (interior K∩U) p q := by
  have connected : IsConnected (connectedComponentIn U p) :=
    isConnected_connectedComponentIn_iff.mpr pU
  have confined := connected_patch_confinement connected.isPreconnected compactK.isClosed
    ⟨p,mem_connectedComponentIn pU,pK⟩
    (fun s hs edge => Set.disjoint_left.mp avoids
      (connectedComponentIn_subset U p hs) edge)
  have paths := openU.connectedComponentIn.isConnected_iff_isPathConnected.mp connected
  exact (paths.joinedIn p (mem_connectedComponentIn pU) q joined).mono
    (fun s hs => ⟨confined hs,connectedComponentIn_subset U p hs⟩)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.compact_patch_component_path
