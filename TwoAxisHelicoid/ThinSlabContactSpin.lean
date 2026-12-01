import TwoAxisHelicoid.ThinSlabDiskCurvature
import TwoAxisHelicoid.OriginalPositionalContactSpin

/-!
# Conditional closure of the original Annals theorems from the thin-slab estimate

Connects `ThinSlabEmbeddedMinimalDiskEstimate` (and its vertically normalized form) directly to
`OriginalPositionalTheoremOneOne` and `PlacedPositionalJointTheoremOneOne` via the frozen
`positional_contact_spin_of_end_shape`.

Kept separate from `TwoAxisHelicoid.ThinSlabDiskCurvature` so downstream `ThinSlab*` development and the
unified progress audit do not need to pull in the 7,000-module certified-helicoid closure.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid

/-- The two-sided thin-slab minimal disk estimate implies both closed original Annals theorems. -/
theorem positional_contact_spin_from_thin_slab_estimate
    (ts : ThinSlabEmbeddedMinimalDiskEstimate) :
    OriginalPositionalTheoremOneOne ∧ PlacedPositionalJointTheoremOneOne :=
  positional_contact_spin_of_end_shape (positional_end_curvature_from_thin_slab_estimate ts)

/-- The vertically normalized two-sided thin-slab estimate implies both closed original Annals
theorems. -/
theorem positional_contact_spin_from_vertical_thin_slab_estimate
    (vert : VerticalThinSlabEmbeddedMinimalDiskEstimate) :
    OriginalPositionalTheoremOneOne ∧ PlacedPositionalJointTheoremOneOne :=
  positional_contact_spin_of_end_shape
    (positional_end_curvature_from_vertical_thin_slab_estimate vert)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.positional_contact_spin_from_thin_slab_estimate
#print axioms TwoAxisHelicoid.positional_contact_spin_from_vertical_thin_slab_estimate
