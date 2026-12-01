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
memory mappings of `.olean` files. Theorem 1.2 currently has only conditional proofs.
`tools/CheckPaperTheorems.lean` is a progress check;
`tools/FinalPaperAcceptance.lean` requires closed main statements and currently fails.
-/
