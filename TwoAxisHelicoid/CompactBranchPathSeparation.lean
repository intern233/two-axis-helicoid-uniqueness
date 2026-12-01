import TwoAxisHelicoid.CompactPatchComponentPath

namespace TwoAxisHelicoid
open Set Topology

/-- Extending two endpoints inside a fixed actual region preserves
their failure to be joined there. A purported new joining path can
be concatenated with the two extension paths to join the old points. -/
theorem not_joinedIn_after_endpoint_paths {M : Type*} [TopologicalSpace M]
    {U : Set M} {a b x y : M} (separate : ¬JoinedIn U a b)
    (first : JoinedIn U a x) (second : JoinedIn U b y) : ¬JoinedIn U x y := by
  intro middle
  exact separate ((first.trans middle).trans second.symm)

/-- In a compact patch, the extended endpoints lie in distinct
components of an open physical comparison region if that region
misses the patch boundary and its interior part stays in the region
where the old endpoints could not be joined. Components are taken
in the full carrier, so reconnection outside the patch is excluded. -/
theorem compact_patch_components_separated_after_paths {M : Type*}
    [TopologicalSpace M] [T2Space M] [LocallyPathConnectedSpace M]
    {K U S : Set M} (compactK : IsCompact K) (openS : IsOpen S)
    (edge : Disjoint S (frontier K)) (contained : interior K∩S⊆U)
    {a b x y : M} (separate : ¬JoinedIn U a b)
    (first : JoinedIn U a x) (second : JoinedIn U b y)
    (xK : x∈K) (xS : x∈S) (yS : y∈S) :
    connectedComponentIn S x≠connectedComponentIn S y := by
  intro same
  have member : y∈connectedComponentIn S x := same.symm ▸ mem_connectedComponentIn yS
  have middle := compact_patch_component_path compactK openS edge xK xS member
  exact not_joinedIn_after_endpoint_paths separate first second (middle.mono contained)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.compact_patch_components_separated_after_paths
