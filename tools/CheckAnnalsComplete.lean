import TwoAxisHelicoidAnnalsComplete
import Lean.Util.CollectAxioms
import Lean.Meta.Basic

/-!
# Complete Unconditional Gate for the Original Annals 2009 Conjecture

Independently checks that all 18 unconditional main theorems of the standalone
original-Annals-conjecture formalization (`annals-conjecture-complete_2026.12.03`)
exist as genuine theorems (`!isUnsafe`, zero universe-parameter slack, exact
syntactic/definitional types with ZERO extra hypotheses or literature axioms),
and reduce solely to Lean's three standard axioms:
`[propext, Classical.choice, Quot.sound]`.

Covered interpretations of Weber–Hoffman–Wolf Conjecture 1 (Annals of Mathematics
169 (2009), p. 351):
1. Weakest positional asymptotic reading (`dist(x, H) → 0`), general vertical-line
   reading (`TwoAxisHelicoid.Paper.Corollary13`).
2. Weakest positional asymptotic reading (`dist(x, H) → 0`), axis reading where
   the vertical line is the axis of `H` (`TwoAxisHelicoid.Paper.Corollary13AxisReading`).
3. HW08 symmetric nonperiodic genus-1 helicoid class (`Corollary13HW08`,
   `Corollary13WHWHW`, `HW08ClassNonempty`) and similarity scope (`RemarkWHWScope`).
4. Arbitrary orthogonal straight lines with asymptotic helicoid
   (`Theorem12GivenAsymptoticHelicoids`).
5. Strong `C¹` graph-end classification (`Theorem15Part1`, `Theorem15Part2`,
   `Theorem15Part2Sphere`, `Theorem15Part3`) plus explicit Weierstrass model
   differential and path-integral formulas.
6. Underlying unconditional Colding–Minicozzi I/IV curvature estimates and
   positional Annals uniqueness (`cm1_theorem_III_2_4`, `cm1_theorem_0_3`,
   `thin_slab_embedded_minimal_disk_estimate`, `original_annals_theorem_one_one`,
   `placed_original_annals_theorem_one_one`).
-/

set_option autoImplicit false

private def expectedModelDifferential : Prop :=
  AnalyticOnNhd ℂ TwoAxisHelicoid.Paper.paperPhi0 TwoAxisHelicoid.certifiedPeriodPair.latticeᶜ ∧
  (∀ z v, v ∈ TwoAxisHelicoid.certifiedPeriodPair.lattice →
    TwoAxisHelicoid.Paper.paperPhi0 (z + v) = TwoAxisHelicoid.Paper.paperPhi0 z) ∧
  ∀ z, z ∉ TwoAxisHelicoid.certifiedPeriodPair.lattice →
    TwoAxisHelicoid.Paper.paperPhi0 z ≠ 0 ∧
    HasFDerivAt TwoAxisHelicoid.Paper.X0global
      (TwoAxisHelicoid.nullRealDerivative (TwoAxisHelicoid.Paper.paperPhi0 z)) z

private def expectedModelIntegral : Prop :=
  AnalyticOnNhd ℂ TwoAxisHelicoid.Paper.paperPhi0 TwoAxisHelicoid.certifiedPeriodPair.latticeᶜ ∧
  (∀ z, z ∉ TwoAxisHelicoid.certifiedPeriodPair.lattice →
    z - TwoAxisHelicoid.Paper.a0 ∉ TwoAxisHelicoid.certifiedPeriodPair.lattice →
    z + TwoAxisHelicoid.Paper.a0 ∉ TwoAxisHelicoid.certifiedPeriodPair.lattice →
    TwoAxisHelicoid.Paper.paperPhi0 z = TwoAxisHelicoid.Paper.Phi0 z) ∧
  ∀ z, z ∉ TwoAxisHelicoid.certifiedPeriodPair.lattice →
    Nonempty (TwoAxisHelicoid.PiecewiseComplexPath TwoAxisHelicoid.certifiedPeriodPair.latticeᶜ 1 z) ∧
    ∀ c : TwoAxisHelicoid.PiecewiseComplexPath TwoAxisHelicoid.certifiedPeriodPair.latticeᶜ 1 z,
      TwoAxisHelicoid.Paper.X0global z = fun j =>
        (c.integral (fun w => TwoAxisHelicoid.Paper.paperPhi0 w j)).re

open Lean Elab Command Meta in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]

  -- Exact syntactic checks: zero extra hypotheses (explicit or implicit), zero universe slack.
  let closedChecks : Array (Name × Name) := #[
    (`TwoAxisHelicoid.Paper.corollary_1_3, `TwoAxisHelicoid.Paper.Corollary13),
    (`TwoAxisHelicoid.Paper.corollary_1_3_axis_reading, `TwoAxisHelicoid.Paper.Corollary13AxisReading),
    (`TwoAxisHelicoid.Paper.corollary_1_3_hw08, `TwoAxisHelicoid.Paper.Corollary13HW08),
    (`TwoAxisHelicoid.Paper.corollary_1_3_whw_hw_statement, `TwoAxisHelicoid.Paper.Corollary13WHWHW),
    (`TwoAxisHelicoid.Paper.hw08_class_nonempty, `TwoAxisHelicoid.Paper.HW08ClassNonempty),
    (`TwoAxisHelicoid.Paper.remark_whw_scope, `TwoAxisHelicoid.Paper.RemarkWHWScope),
    (`TwoAxisHelicoid.Paper.theorem_1_2_given_asymptotic_helicoids, `TwoAxisHelicoid.Paper.Theorem12GivenAsymptoticHelicoids),
    (`TwoAxisHelicoid.Paper.theorem_1_5_part_1, `TwoAxisHelicoid.Paper.Theorem15Part1),
    (`TwoAxisHelicoid.Paper.theorem_1_5_part_2, `TwoAxisHelicoid.Paper.Theorem15Part2),
    (`TwoAxisHelicoid.Paper.theorem_1_5_part_2_sphere, `TwoAxisHelicoid.Paper.Theorem15Part2Sphere),
    (`TwoAxisHelicoid.Paper.theorem_1_5_part_3, `TwoAxisHelicoid.Paper.Theorem15Part3),
    (`TwoAxisHelicoid.cm1_theorem_III_2_4, `TwoAxisHelicoid.CM1TheoremIII24Statement),
    (`TwoAxisHelicoid.cm1_theorem_0_3, `TwoAxisHelicoid.CM1Theorem03Statement),
    (`TwoAxisHelicoid.thin_slab_embedded_minimal_disk_estimate, `TwoAxisHelicoid.ThinSlabEmbeddedMinimalDiskEstimate),
    (`TwoAxisHelicoid.original_annals_theorem_one_one, `TwoAxisHelicoid.OriginalPositionalTheoremOneOne),
    (`TwoAxisHelicoid.placed_original_annals_theorem_one_one, `TwoAxisHelicoid.PlacedPositionalJointTheoremOneOne)]

  for (proof, goal) in closedChecks do
    let some cinfo := env.find? proof
      | throwError "ANNALS_COMPLETE_MISSING: {proof}"
    if cinfo.isUnsafe then
      throwError "ANNALS_COMPLETE_UNSAFE: {proof}"
    let .thmInfo info := cinfo
      | throwError "ANNALS_COMPLETE_NOT_THEOREM: {proof}"
    unless info.levelParams.isEmpty do
      throwError "ANNALS_COMPLETE_UNIVERSE_MISMATCH: {proof} has {info.levelParams}"
    unless info.type.consumeMData == mkConst goal do
      throwError "ANNALS_COMPLETE_WRONG_TYPE: {proof} : {info.type}; expected syntactically {goal}"
    let axioms ← collectAxioms proof
    for ax in axioms do
      unless allowed.contains ax do
        throwError "ANNALS_COMPLETE_UNAPPROVED_AXIOM: {ax} in {proof}"
    logInfo m!"ANNALS_COMPLETE_CHECKED: {proof} : {goal}; axioms = {axioms}"

  for (proof, goal) in #[
      (`TwoAxisHelicoid.Paper.paper_model_holomorphic_differential, ``expectedModelDifferential),
      (`TwoAxisHelicoid.Paper.paper_model_integral_formula, ``expectedModelIntegral)] do
    let some cinfo := env.find? proof
      | throwError "ANNALS_MODEL_MISSING: {proof}"
    if cinfo.isUnsafe then
      throwError "ANNALS_MODEL_UNSAFE: {proof}"
    let .thmInfo info := cinfo
      | throwError "ANNALS_MODEL_NOT_THEOREM: {proof}"
    unless info.levelParams.isEmpty do
      throwError "ANNALS_MODEL_UNIVERSE_MISMATCH: {proof} has {info.levelParams}"
    unless ← liftTermElabM (Meta.isDefEq info.type (mkConst goal)) do
      throwError "ANNALS_MODEL_WRONG_TYPE: {proof} : {info.type}; expected defeq to {goal}"
    let axioms ← collectAxioms proof
    for ax in axioms do
      unless allowed.contains ax do
        throwError "ANNALS_MODEL_UNAPPROVED_AXIOM: {ax} in {proof}"
    logInfo m!"ANNALS_MODEL_CHECKED: {proof}; axioms = {axioms}"

  logInfo "ANNALS_CONJECTURE_COMPLETE_PASSED: all 18 unconditional main statements verified with zero extra hypotheses and only [propext, Classical.choice, Quot.sound]"
