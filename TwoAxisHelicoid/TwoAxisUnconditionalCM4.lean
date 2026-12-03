import TwoAxisHelicoid.TwoAxisSlabFoliationOfFlatPlane
import TwoAxisHelicoid.OneSidedDiskCurvatureUnconditional
import TwoAxisHelicoid.PaperTwoNearSheetsCenterCurvature

/-!
# Track A2-9d0: Unconditional CM IV Corollary 0.4 (`TwoNearSheetsCurvatureEstimate`)

Zero-`TraceData`, pure-axiom bridge discharging `TwoNearSheetsCurvatureEstimate`
directly from Track A1's `paper_unconditional_one_sided_disk_estimate` and AUX's
sealed `PaperTwoNearSheetsCenterCurvature.two_near_sheets_center_curvature`.
-/

set_option autoImplicit false
noncomputable section

namespace TwoAxisHelicoid.Paper

/-- Unconditional proof of `TwoNearSheetsCurvatureEstimate` (CM IV Corollary 0.4). -/
theorem paper_unconditional_two_near_sheets_estimate : TwoNearSheetsCurvatureEstimate :=
  two_near_sheets_center_curvature paper_unconditional_one_sided_disk_estimate

end TwoAxisHelicoid.Paper
