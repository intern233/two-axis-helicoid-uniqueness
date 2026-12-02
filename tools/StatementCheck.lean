import TwoAxisHelicoidManuscript
import Lean.Util.CollectAxioms

set_option autoImplicit false

open Topology

/-!
Small reproducible statement check for the accompanying paper.
These declarations add no geometric premises to the imported closed theorems.
Programmatic `!isUnsafe` and axiom checks verify all five declarations rely
solely on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
This is a check of the recorded entrypoint, not a replacement for the full audit.
-/

namespace TwoAxisHelicoid.PaperReview

theorem geometric_statement : ManuscriptGeometricTheoremOneOne :=
  manuscript_geometric_theorem_one_one

theorem normalized_statement : ManuscriptC1TheoremOneOne :=
  manuscript_theorem_one_one

theorem physical_statement : PlacedManuscriptC1TheoremOneOne :=
  placed_manuscript_theorem_one_one

theorem embedded_representative : IsClosedEmbedding certifiedTorusImmersion :=
  certified_global_closed_embedding

theorem spherical_fibers_on_same_cap :
    AllManuscriptC1Surfaces HasMarkedQuotientGaussFibers ∧
    AllPlacedManuscriptC1Surfaces HasMarkedQuotientGaussFibers :=
  manuscript_C1_same_cap_quotient_gauss_fibers

end TwoAxisHelicoid.PaperReview

#print axioms TwoAxisHelicoid.PaperReview.geometric_statement
#print axioms TwoAxisHelicoid.PaperReview.normalized_statement
#print axioms TwoAxisHelicoid.PaperReview.physical_statement
#print axioms TwoAxisHelicoid.PaperReview.embedded_representative
#print axioms TwoAxisHelicoid.PaperReview.spherical_fibers_on_same_cap

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for decl in #[
      `TwoAxisHelicoid.PaperReview.geometric_statement,
      `TwoAxisHelicoid.PaperReview.normalized_statement,
      `TwoAxisHelicoid.PaperReview.physical_statement,
      `TwoAxisHelicoid.PaperReview.embedded_representative,
      `TwoAxisHelicoid.PaperReview.spherical_fibers_on_same_cap] do
    let some cinfo := env.find? decl
      | throwError "STATEMENT_CHECK_MISSING: {decl}"
    if cinfo.isUnsafe then
      throwError "STATEMENT_CHECK_UNSAFE: {decl}"
    let .thmInfo _ := cinfo
      | throwError "STATEMENT_CHECK_NOT_THEOREM: {decl}"
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError "STATEMENT_CHECK_UNAPPROVED_AXIOM: {ax} in {decl}"
  logInfo "STATEMENT_CHECK_PASSED"
