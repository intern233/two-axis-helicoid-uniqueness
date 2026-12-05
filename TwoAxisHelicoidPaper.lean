import TwoAxisHelicoid.PaperEveryOriginalPairOfOrthogonalContainedLinesGivesTheHelicoidAndAllConclusionsOfProposition45
import TwoAxisHelicoid.PaperMainTheorems
import TwoAxisHelicoid.PaperTheorem15
import TwoAxisHelicoid.PaperStandardPosition
import TwoAxisHelicoid.PaperRemark

/-!
# Statements of the final paper

Entry point for the statements of Theorem 1.2, Corollary 1.3, Remark 1.4 and Theorem 1.5 of the
final paper (*Proof of the Weber–Hoffman–Wolf conjecture*), namespace
`TwoAxisHelicoid.Paper`. It is a separate root from `TwoAxisHelicoidManuscript`: importing both
dependency closures into one file exceeds the default Linux limit `vm.max_map_count = 65530` on
memory mappings of `.olean` files. The unconditional proof of Theorem 1.2 is exposed here.
`tools/FinalPaperAcceptance.lean` checks its exact type and transitive axioms.
-/
