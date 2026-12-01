import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.LocalAtTarget

namespace TwoAxisHelicoid
open Set Topology

/-- Properness is preserved by restricting both domain and codomain to
the full inverse image of an arbitrary set. No closedness of that set is
needed. In particular this applies to an open disk in a projection plane. -/
theorem proper_map_restrict_preimage {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (proper : IsProperMap f) (S : Set Y) :
    IsProperMap (S.restrictPreimage f) := by
  apply isProperMap_iff_isClosedMap_and_compact_fibers.mpr
  refine ⟨proper.continuous.restrictPreimage,proper.isClosedMap.restrictPreimage S,?_⟩
  intro y
  let A := f ⁻¹' {y.1}
  have compactA : IsCompact A := proper.isCompact_preimage (K := {y.1}) isCompact_singleton
  let _ : CompactSpace A := isCompact_iff_compactSpace.mp compactA
  let lift : A → f ⁻¹' S := fun x => ⟨x.1,by
    change f x.1∈S
    have equal : f x.1=y.1 := x.2
    rw [equal]
    exact y.2⟩
  have continuousLift : Continuous lift := continuous_subtype_val.subtype_mk _
  have rangeLift : range lift=(S.restrictPreimage f) ⁻¹' {y} := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      apply Subtype.ext
      exact z.2
    · intro hx
      refine ⟨⟨x.1,congrArg Subtype.val hx⟩,?_⟩
      exact Subtype.ext rfl
  rw [←rangeLift]
  exact isCompact_range continuousLift

end TwoAxisHelicoid
