import TwoAxisHelicoid.PaperMainTheorems
import TwoAxisHelicoid.PaperTheorem13
import TwoAxisHelicoid.PaperStandardPosition

/-!
# Statements of the final paper

Entry point for the statements of Theorem 1.1, Corollary 1.2 and Theorem 1.3 of the final paper
(*Proof of the Weber–Hoffman–Wolf conjecture*) and their proofs, namespace
`TwoAxisHelicoid.Paper`. It is a separate root from `TwoAxisHelicoidManuscript`: importing both
dependency closures into one file exceeds the default Linux limit `vm.max_map_count = 65530` on
memory mappings of `.olean` files. `tools/CheckPaperTheorems.lean` is the acceptance check.
-/
