import TwoAxisHelicoid.CM1PropIII11
import TwoAxisHelicoid.CM4ThmII22
import TwoAxisHelicoid.CM1ThmIII24OfPropIII11
import TwoAxisHelicoid.ThinSlabPropII13
import TwoAxisHelicoid.PStarSurfaceBridge
import TwoAxisHelicoid.ThinSlabPropIII22

/-!
# Unconditional CM I Theorem 0.3 & CM IV Thin-Slab Minimal Disk Curvature Estimate

Zero-`TraceData` assembly combining the already-proved pillars:
* `CM1PropIII11.cm1_prop_III_1_1`
* `CM4ThmII22.cm1_theorem_0_3_of_propIII11` & `thin_slab_thm_II_2_2_data_of_propIII11`
* `CM1ThmIII24OfPropIII11.cm1_theorem_III_2_4_of_propIII11`
* `ThinSlabPropII13.thin_slab_prop_II_1_3_of_cm1_thmIII24`
* `PStarSurfaceBridge.thin_slab_pstar_data`
* `ThinSlabPropIII22.vertical_thin_slab_estimate_of_part3_inputs` & `thin_slab_estimate_of_part3_inputs`
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid.Paper

/-- **Unconditional CM I Theorem 0.3** (`CM1Theorem03Statement`), zero `TraceData`. -/
theorem paper_unconditional_cm1_theorem_0_3 : CM1Theorem03Statement :=
  cm1_theorem_0_3_of_propIII11 cm1_prop_III_1_1

/-- **Unconditional CM I Theorem III.2.4** (`CM1TheoremIII24Statement`), zero `TraceData`. -/
theorem paper_unconditional_cm1_theorem_III_2_4 : CM1TheoremIII24Statement :=
  cm1_theorem_III_2_4_of_propIII11 cm1_prop_III_1_1

/-- **Unconditional CM IV Theorem II.2.2** (`ThinSlabThmII22Data`), zero `TraceData`. -/
theorem paper_unconditional_thin_slab_thm_II_2_2 : ThinSlabThmII22Data :=
  thin_slab_thm_II_2_2_data_of_propIII11 cm1_prop_III_1_1

/-- **Unconditional CM IV Proposition II.1.3** (`ThinSlabPropII13Data`), zero `TraceData`. -/
theorem paper_unconditional_thin_slab_prop_II_1_3 : ThinSlabPropII13Data :=
  thin_slab_prop_II_1_3_of_cm1_thmIII24 paper_unconditional_cm1_theorem_III_2_4

/-- **Unconditional vertically normalized CM IV Thin-Slab Minimal Disk Curvature Estimate**,
zero `TraceData`. -/
theorem paper_unconditional_vertical_thin_slab_estimate :
    VerticalThinSlabEmbeddedMinimalDiskEstimate :=
  vertical_thin_slab_estimate_of_part3_inputs
    paper_unconditional_thin_slab_thm_II_2_2
    paper_unconditional_thin_slab_prop_II_1_3
    thin_slab_pstar_data

/-- **Unconditional frame-free CM IV Thin-Slab Minimal Disk Curvature Estimate**,
zero `TraceData`. -/
theorem paper_unconditional_thin_slab_estimate :
    ThinSlabEmbeddedMinimalDiskEstimate :=
  thin_slab_estimate_of_part3_inputs
    paper_unconditional_thin_slab_thm_II_2_2
    paper_unconditional_thin_slab_prop_II_1_3
    thin_slab_pstar_data

end TwoAxisHelicoid.Paper
