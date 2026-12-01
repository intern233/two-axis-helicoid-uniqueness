import TwoAxisHelicoid.PaperMainTheorems
import TwoAxisHelicoid.PaperClassTheorem
import TwoAxisHelicoid.PaperTheorem15
import TwoAxisHelicoid.PaperStandardPosition
import TwoAxisHelicoid.PaperRemark
import TwoAxisHelicoid.ManuscriptTheoremOneOne
import TwoAxisHelicoid.ManuscriptGeometricTheoremOneOne
import Lean.Util.CollectAxioms

/-!
Acceptance check for the statements of the final paper
(`reference/main_sysv2.tex`): Theorem `thm:two-lines`, Corollary `cor:whw`,
and the classification theorems already in the development.

Each declaration must be a theorem whose type is *syntactically* the fixed
statement (no extra premises), and whose transitive axioms are only
`propext`, `Classical.choice`, `Quot.sound`. The only published input allowed
is the explicitly named premise of `theorem_1_2_of_bernstein_breiner`,
[BB11a, Corollary 1.3] (Construction-Theorem `consthm:bb`(4) of the paper),
which the paper's own proof of Theorem `thm:two-lines` uses.
-/

open Lean Elab Command Meta in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let bb := mkConst `TwoAxisHelicoid.Paper.BernsteinBreinerAsymptoticHelicoid
  let checks : Array (Name × Expr) := #[
    (`TwoAxisHelicoid.Paper.corollary_1_3, mkConst `TwoAxisHelicoid.Paper.Corollary13),
    (`TwoAxisHelicoid.Paper.corollary_1_3_axis_reading, mkConst `TwoAxisHelicoid.Paper.Corollary13AxisReading),
    (`TwoAxisHelicoid.Paper.corollary_1_3_whw_hw_statement, mkConst `TwoAxisHelicoid.Paper.Corollary13WHWHW),
    (`TwoAxisHelicoid.Paper.corollary_1_3_hw08, mkConst `TwoAxisHelicoid.Paper.Corollary13HW08),
    (`TwoAxisHelicoid.Paper.hw08_class_nonempty, mkConst `TwoAxisHelicoid.Paper.HW08ClassNonempty),
    (`TwoAxisHelicoid.Paper.remark_whw_scope, mkConst `TwoAxisHelicoid.Paper.RemarkWHWScope),
    (`TwoAxisHelicoid.Paper.theorem_1_2_given_asymptotic_helicoids, mkConst `TwoAxisHelicoid.Paper.Theorem12GivenAsymptoticHelicoids),
    (`TwoAxisHelicoid.Paper.theorem_1_2_of_bernstein_breiner, mkForall `bb .default bb (mkConst `TwoAxisHelicoid.Paper.Theorem12)),
    (`TwoAxisHelicoid.Paper.theorem_1_2_of_two_lines_asymptotic, mkForall `ta .default
      (mkConst `TwoAxisHelicoid.Paper.TwoLinesAsymptoticHelicoid) (mkConst `TwoAxisHelicoid.Paper.Theorem12)),
    (`TwoAxisHelicoid.Paper.theorem_1_5_part_1, mkConst `TwoAxisHelicoid.Paper.Theorem15Part1),
    (`TwoAxisHelicoid.Paper.theorem_1_5_part_2, mkConst `TwoAxisHelicoid.Paper.Theorem15Part2),
    (`TwoAxisHelicoid.Paper.theorem_1_5_part_3, mkConst `TwoAxisHelicoid.Paper.Theorem15Part3),
    (`TwoAxisHelicoid.Paper.theorem_1_5_similar_to_model, mkConst `TwoAxisHelicoid.Paper.Theorem15SimilarToModel),
    (`TwoAxisHelicoid.Paper.theorem_1_5_class_similar, mkConst `TwoAxisHelicoid.Paper.Theorem15ClassSimilar),
    (`TwoAxisHelicoid.original_annals_theorem_one_one, mkConst `TwoAxisHelicoid.OriginalPositionalTheoremOneOne),
    (`TwoAxisHelicoid.placed_original_annals_theorem_one_one, mkConst `TwoAxisHelicoid.PlacedPositionalJointTheoremOneOne),
    (`TwoAxisHelicoid.manuscript_theorem_one_one, mkConst `TwoAxisHelicoid.ManuscriptC1TheoremOneOne),
    (`TwoAxisHelicoid.placed_manuscript_theorem_one_one, mkConst `TwoAxisHelicoid.PlacedManuscriptC1TheoremOneOne),
    (`TwoAxisHelicoid.manuscript_geometric_theorem_one_one, mkConst `TwoAxisHelicoid.ManuscriptGeometricTheoremOneOne)]
  for (proof, goal) in checks do
    let some (.thmInfo info) := env.find? proof
      | throwError "PAPER_INCOMPLETE: no theorem {proof}"
    unless info.type.consumeMData == goal do
      throwError "PAPER_WRONG_TYPE: {proof} : {info.type} is not syntactically {goal}"
    let axioms ← collectAxioms proof
    for ax in axioms do
      unless allowed.contains ax do
        throwError "PAPER_UNAPPROVED_AXIOM: {ax} in {proof}"
    logInfo m!"PAPER_OK {proof} : {goal}; axioms = {axioms}"
  -- The expanded statements of the paper (for human comparison with the TeX source).
  for n in #[`TwoAxisHelicoid.Paper.Theorem12, `TwoAxisHelicoid.Paper.Corollary13, `TwoAxisHelicoid.Paper.IsEmbeddedHe1,
      `TwoAxisHelicoid.Paper.IsEmbeddedHe1AxisReading, `TwoAxisHelicoid.Paper.BernsteinBreinerAsymptoticHelicoid,
      `TwoAxisHelicoid.Paper.IsHelicoidWithAxis, `TwoAxisHelicoid.Paper.helicoidMap, `TwoAxisHelicoid.Paper.DistTendsToZero,
      `TwoAxisHelicoid.Paper.IsSimilar, `TwoAxisHelicoid.Paper.ContainsOrthogonalLines,
      `TwoAxisHelicoid.Paper.IsEmbeddedSymmetricNonperiodicHW, `TwoAxisHelicoid.Paper.InClassC,
      `TwoAxisHelicoid.Paper.HasC1GraphEnd, `TwoAxisHelicoid.Paper.HasC1GraphEndOverStandard, `TwoAxisHelicoid.Paper.helicoidNormal,
      `TwoAxisHelicoid.Paper.helicoidGradNorm, `TwoAxisHelicoid.Paper.leanModelSurface, `TwoAxisHelicoid.Paper.Theorem15Part1,
      `TwoAxisHelicoid.Paper.Theorem15Part3, `TwoAxisHelicoid.Paper.Theorem15Part2, `TwoAxisHelicoid.Paper.HasComplexMarking,
      `TwoAxisHelicoid.Paper.IsComplexStructureOf, `TwoAxisHelicoid.Paper.Corollary13HW08, `TwoAxisHelicoid.Paper.IsHW08SymmetricNonperiodic,
      `TwoAxisHelicoid.Paper.IsConformallyPuncturedTorus, `TwoAxisHelicoid.Paper.RemarkWHWScope, `TwoAxisHelicoid.Paper.HW08ClassNonempty, `TwoAxisHelicoid.Paper.TwoLinesAsymptoticHelicoid,
      `TwoAxisHelicoid.Paper.InStandardPosition, `TwoAxisHelicoid.Paper.IsClassCData, `TwoAxisHelicoid.Paper.stereoGauss, `TwoAxisHelicoid.Paper.cross3,
      `TwoAxisHelicoid.Paper.Phi0, `TwoAxisHelicoid.Paper.paperX0, `TwoAxisHelicoid.Paper.g1, `TwoAxisHelicoid.Paper.dh0] do
    let some (.defnInfo d) := env.find? n | throwError "missing definition {n}"
    let body ← liftTermElabM do return (← ppExpr d.value).pretty 110
    logInfo m!"PAPER_DEF {n} :=\n{body}"
  logInfo "PAPER_ACCEPTANCE_PASSED"
