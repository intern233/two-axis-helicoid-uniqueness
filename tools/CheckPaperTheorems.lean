import TwoAxisHelicoid.PaperMainTheorems
import TwoAxisHelicoid.PaperSphereTheorem15
import TwoAxisHelicoid.PaperModelIntegralFormula
import TwoAxisHelicoid.PaperClassTheorem
import TwoAxisHelicoid.PaperTheorem15
import TwoAxisHelicoid.PaperStandardPosition
import TwoAxisHelicoid.PaperRemark
import TwoAxisHelicoid.ManuscriptTheoremOneOne
import TwoAxisHelicoid.ManuscriptGeometricTheoremOneOne
import Lean.Util.CollectAxioms

/-!
Progress check for the statements of the final paper
(`reference/main_sysv2.tex`): Theorem `thm:two-lines`, Corollary `cor:whw`,
and the classification theorems already in the development.

Each declaration must be a theorem whose type is *syntactically* the fixed
statement (no extra premises), and whose transitive axioms are only
`propext`, `Classical.choice`, `Quot.sound`. The only published input allowed
is the explicitly named premise of `theorem_1_2_of_bernstein_breiner`,
[BB11a, Corollary 1.3] (Construction-Theorem `consthm:bb`(4) of the paper),
which the paper's own proof of Theorem `thm:two-lines` uses.

This is a progress check and explicitly accepts those conditional theorems.
It is not the independent final-paper completion gate. Run
`tools/FinalPaperAcceptance.lean` for the closed Theorem 1.2 requirement.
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
    (`TwoAxisHelicoid.Paper.theorem_1_5_part_2_sphere, mkConst `TwoAxisHelicoid.Paper.Theorem15Part2Sphere),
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
      `TwoAxisHelicoid.Paper.Theorem15Part3, `TwoAxisHelicoid.Paper.Theorem15Part2,
      `TwoAxisHelicoid.Paper.Theorem15Part2Sphere, `TwoAxisHelicoid.Paper.HasSphereComplexMarking, `TwoAxisHelicoid.Paper.sphereModelGauss, `TwoAxisHelicoid.Paper.HasComplexMarking,
      `TwoAxisHelicoid.Paper.IsComplexStructureOf, `TwoAxisHelicoid.Paper.Corollary13HW08, `TwoAxisHelicoid.Paper.IsHW08SymmetricNonperiodic,
      `TwoAxisHelicoid.Paper.IsConformallyPuncturedTorus, `TwoAxisHelicoid.Paper.RemarkWHWScope, `TwoAxisHelicoid.Paper.HW08ClassNonempty, `TwoAxisHelicoid.Paper.TwoLinesAsymptoticHelicoid,
      `TwoAxisHelicoid.Paper.InStandardPosition, `TwoAxisHelicoid.Paper.IsClassCData, `TwoAxisHelicoid.Paper.stereoGauss, `TwoAxisHelicoid.Paper.cross3,
      `TwoAxisHelicoid.Paper.Phi0, `TwoAxisHelicoid.Paper.paperX0, `TwoAxisHelicoid.Paper.g1, `TwoAxisHelicoid.Paper.dh0] do
    let some (.defnInfo d) := env.find? n | throwError "missing definition {n}"
    let body ← liftTermElabM do return (← ppExpr d.value).pretty 110
    logInfo m!"PAPER_DEF {n} :=\n{body}"
  logInfo "PAPER_PROGRESS_CHECK_PASSED: conditional Theorem 1.2 inputs remain allowed here."
  logInfo "Run tools/FinalPaperAcceptance.lean for independent final-paper completion."


-- Explicit statements test the genuine extension and every piecewise C1 path,
-- including points where the displayed finite formula has removable quotients.
private def expectedModelDifferential : Prop :=
  AnalyticOnNhd ℂ TwoAxisHelicoid.Paper.paperPhi0 TwoAxisHelicoid.certifiedPeriodPair.latticeᶜ ∧
  (∀ z v, v∈TwoAxisHelicoid.certifiedPeriodPair.lattice →
    TwoAxisHelicoid.Paper.paperPhi0 (z+v)=TwoAxisHelicoid.Paper.paperPhi0 z) ∧
  ∀ z, z∉TwoAxisHelicoid.certifiedPeriodPair.lattice →
    TwoAxisHelicoid.Paper.paperPhi0 z≠0 ∧
    HasFDerivAt TwoAxisHelicoid.Paper.X0global
      (TwoAxisHelicoid.nullRealDerivative (TwoAxisHelicoid.Paper.paperPhi0 z)) z

private def expectedModelIntegral : Prop :=
  AnalyticOnNhd ℂ TwoAxisHelicoid.Paper.paperPhi0 TwoAxisHelicoid.certifiedPeriodPair.latticeᶜ ∧
  (∀ z, z∉TwoAxisHelicoid.certifiedPeriodPair.lattice →
    z-TwoAxisHelicoid.Paper.a0∉TwoAxisHelicoid.certifiedPeriodPair.lattice →
    z+TwoAxisHelicoid.Paper.a0∉TwoAxisHelicoid.certifiedPeriodPair.lattice →
    TwoAxisHelicoid.Paper.paperPhi0 z=TwoAxisHelicoid.Paper.Phi0 z) ∧
  ∀ z, z∉TwoAxisHelicoid.certifiedPeriodPair.lattice →
    Nonempty (TwoAxisHelicoid.PiecewiseComplexPath TwoAxisHelicoid.certifiedPeriodPair.latticeᶜ 1 z) ∧
    ∀ c : TwoAxisHelicoid.PiecewiseComplexPath TwoAxisHelicoid.certifiedPeriodPair.latticeᶜ 1 z,
      TwoAxisHelicoid.Paper.X0global z=fun j =>
        (c.integral (fun w => TwoAxisHelicoid.Paper.paperPhi0 w j)).re

open Lean Elab Command Meta in
run_cmd do
  let env ← getEnv
  for (proof, goal) in #[
      (`TwoAxisHelicoid.Paper.paper_model_holomorphic_differential, ``expectedModelDifferential),
      (`TwoAxisHelicoid.Paper.paper_model_integral_formula, ``expectedModelIntegral)] do
    let some (.thmInfo info) := env.find? proof
      | throwError "MODEL_FORMULA_INCOMPLETE: {proof}"
    unless ← liftTermElabM (Meta.isDefEq info.type (mkConst goal)) do
      throwError "MODEL_FORMULA_WRONG_TYPE: {proof}; expected the full explicit formula"
    for ax in ← collectAxioms proof do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "MODEL_FORMULA_UNAPPROVED_AXIOM: {ax} in {proof}"
    logInfo m!"MODEL_FORMULA_CHECKED: {proof}; exact explicit statement and axioms"
