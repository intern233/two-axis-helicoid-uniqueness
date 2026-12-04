import TwoAxisHelicoid.OriginalAnnalsReduction
import TwoAxisHelicoid.CM1PropIII11
import TwoAxisHelicoid.ThinSlabPropII13
import TwoAxisHelicoid.PStarSurfaceBridge

/-!
# Unconditional Closure of the Original Annals 2009 Conjecture (`OriginalAnnalsTheorem`)

Combines the three independently formalized Colding–Minicozzi pillars:
1. `TwoAxisHelicoid.cm1_prop_III_1_1` (`TwoAxisHelicoid.CM1PropIII11`) — CM I Proposition III.1.1 (discharging
   `CM1TheoremIII24Statement`, `CM1Theorem03Statement`, and `ThinSlabThmII22Data`),
2. `TwoAxisHelicoid.thin_slab_prop_II_1_3_of_cm1_thmIII24` (`TwoAxisHelicoid.ThinSlabPropII13`) — CM IV Proposition II.1.3,
3. `TwoAxisHelicoid.thin_slab_pstar_data` (`TwoAxisHelicoid.PStarSurfaceBridge`) — CM IV Proposition I.1.1 (`P*`-surface)

via `TwoAxisHelicoid.original_annals_theorems_of_remaining_inputs` (`TwoAxisHelicoid.OriginalAnnalsReduction`) to prove
unconditionally, with zero extra hypotheses and only Lean/mathlib standard axioms
`[propext, Classical.choice, Quot.sound]`:
* `TwoAxisHelicoid.thin_slab_embedded_minimal_disk_estimate : ThinSlabEmbeddedMinimalDiskEstimate`
* `TwoAxisHelicoid.original_positional_bounded_physical_end_curvature : ∀ s : OriginalPositionallyAsymptoticHelicoid, HasBoundedPhysicalEndCurvature s.toOriginalSmoothHelicoid`
* `TwoAxisHelicoid.original_annals_theorem_one_one : OriginalPositionalTheoremOneOne`
* `TwoAxisHelicoid.placed_original_annals_theorem_one_one : PlacedPositionalJointTheoremOneOne`
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid

/-- Unconditional Colding–Minicozzi I Theorem III.2.4. -/
theorem cm1_theorem_III_2_4 : CM1TheoremIII24Statement :=
  cm1_theorem_III_2_4_of_propIII11 cm1_prop_III_1_1

/-- Unconditional Colding–Minicozzi I Theorem 0.3. -/
theorem cm1_theorem_0_3 : CM1Theorem03Statement :=
  cm1_theorem_0_3_of_propIII11 cm1_prop_III_1_1

/-- Unconditional Colding–Minicozzi IV Theorem II.2.2 data. -/
theorem thin_slab_thm_II_2_2_data : ThinSlabThmII22Data :=
  thin_slab_thm_II_2_2_data_of_propIII11 cm1_prop_III_1_1

/-- Unconditional Colding–Minicozzi IV Proposition II.1.3 data. -/
theorem thin_slab_prop_II_1_3_data : ThinSlabPropII13Data :=
  thin_slab_prop_II_1_3_of_cm1_thmIII24 cm1_theorem_III_2_4

/-- Unconditional thin-slab embedded minimal disk curvature estimate (CM IV Theorem 0.2). -/
theorem thin_slab_embedded_minimal_disk_estimate : ThinSlabEmbeddedMinimalDiskEstimate :=
  (original_annals_theorems_of_remaining_inputs
    cm1_prop_III_1_1 thin_slab_prop_II_1_3_of_cm1_thmIII24 thin_slab_pstar_data).1

/-- Unconditional bounded physical end curvature for every original positionally asymptotic
genus-one helicoid (no `C¹`-graph-end hypothesis). -/
theorem original_positional_bounded_physical_end_curvature :
    ∀ s : OriginalPositionallyAsymptoticHelicoid,
      HasBoundedPhysicalEndCurvature s.toOriginalSmoothHelicoid :=
  (original_annals_theorems_of_remaining_inputs
    cm1_prop_III_1_1 thin_slab_prop_II_1_3_of_cm1_thmIII24 thin_slab_pstar_data).2.1

/-- **Weber–Hoffman–Wolf (2009), Conjecture 1, in the normalized positional class** (`OriginalPositionalTheoremOneOne`). -/
theorem original_annals_theorem_one_one : OriginalPositionalTheoremOneOne :=
  (original_annals_theorems_of_remaining_inputs
    cm1_prop_III_1_1 thin_slab_prop_II_1_3_of_cm1_thmIII24 thin_slab_pstar_data).2.2.1

/-- **Weber–Hoffman–Wolf (2009), Conjecture 1, in the placed positional class**
(`PlacedPositionalJointTheoremOneOne`). -/
theorem placed_original_annals_theorem_one_one : PlacedPositionalJointTheoremOneOne :=
  (original_annals_theorems_of_remaining_inputs
    cm1_prop_III_1_1 thin_slab_prop_II_1_3_of_cm1_thmIII24 thin_slab_pstar_data).2.2.2

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.cm1_theorem_III_2_4
#print axioms TwoAxisHelicoid.cm1_theorem_0_3
#print axioms TwoAxisHelicoid.thin_slab_thm_II_2_2_data
#print axioms TwoAxisHelicoid.thin_slab_prop_II_1_3_data
#print axioms TwoAxisHelicoid.thin_slab_embedded_minimal_disk_estimate
#print axioms TwoAxisHelicoid.original_positional_bounded_physical_end_curvature
#print axioms TwoAxisHelicoid.original_annals_theorem_one_one
#print axioms TwoAxisHelicoid.placed_original_annals_theorem_one_one
