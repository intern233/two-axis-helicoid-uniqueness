import TwoAxisHelicoidPaper
import TwoAxisHelicoid.PaperSphereTheorem15
import TwoAxisHelicoid.PaperModelIntegralFormula
import TwoAxisHelicoid.PaperConstruction29Part4Bridge
import TwoAxisHelicoid.ManuscriptFEndpointEnclosures
import TwoAxisHelicoid.ManuscriptExactRootBox
import Lean.Util.CollectAxioms
import Lean.Meta.Basic

/-!
# arXiv submission scope gate for `arxiv-submission_2026.12.03`

This independent kernel gate verifies every closed main theorem, explicit model
formula, and Section 11 `cited as the proof` numerical certificate within the
formalized scope of the accompanying arXiv paper (`paper/two-axis-helicoid-uniqueness.tex`),
with the disclosure of five open or partial environments. They comprise
unconditional Theorem 1.2, Construction-Theorem 2.9(2)–(4), obtaining the end
used in Proposition 4.5, and Definition 8.1 and Lemma 8.2 in general genus.
Lemma 8.2(5) also has a remaining naturality problem on the general planar and
genus-one open domains for classes without a supplied embedded representative.

This gate supplements — and NEVER weakens or replaces — `tools/FinalPaperAcceptance.lean`,
which independently continues to require an unconditional `Paper.theorem_1_2 : Paper.Theorem12`.
-/

set_option autoImplicit false

open Set

-- Explicit model-formula targets (matching `FinalPaperAcceptance.lean`).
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

-- Explicit Section 11 (`cited as the proof` + zero uniqueness) exact targets.
private def expectedLemma11_3 : Prop :=
  ((-48 / 10 ^ 10 : ℝ) < TwoAxisHelicoid.ellipticFReal (70945978 / 100000000) / Real.pi ^ 2 ∧
    TwoAxisHelicoid.ellipticFReal (70945978 / 100000000) / Real.pi ^ 2 < -47 / 10 ^ 10 ∧
    (-47 / 10 ^ 10 : ℝ) < 0) ∧
  (0 < (139 / 10 ^ 10 : ℝ) ∧
    (139 / 10 ^ 10 : ℝ) < TwoAxisHelicoid.ellipticFReal (70945980 / 100000000) / Real.pi ^ 2 ∧
    TwoAxisHelicoid.ellipticFReal (70945980 / 100000000) / Real.pi ^ 2 < 140 / 10 ^ 10)

private def expectedLemma11_4 : Prop :=
  ∀ {t : ℝ}, ((1 / 8) : ℝ) ≤ t → t ≤ ((17 / 20) : ℝ) →
    (3 / 10000 : ℝ) < TwoAxisHelicoid.actualPeriodAlong t

private def expectedLemma11_5 : Prop :=
  ∀ {t : ℝ}, ((9 / 10) : ℝ) ≤ t → t ≤ ((7 / 5) : ℝ) →
    TwoAxisHelicoid.actualPeriodAlong t < (-1 / 25 : ℝ)

private def expectedLemma11_6_deriv : Prop :=
  ∀ {t : ℝ}, (17 / 20 : ℝ) ≤ t → t ≤ (9 / 10 : ℝ) →
    deriv TwoAxisHelicoid.actualPeriodAlong t < -1

private def expectedLemma11_6_strictAnti : Prop :=
  StrictAntiOn TwoAxisHelicoid.actualPeriodAlong (Icc (17 / 20 : ℝ) (9 / 10))

private def expectedLemma11_7_vertical : Prop :=
  ∀ {t : ℝ}, (7 / 5 : ℝ) ≤ t → t ≤ (141 / 100 : ℝ) →
    (1 / 20 : ℝ) < (TwoAxisHelicoid.thetaG t (9 / 10)).re

private def expectedLemma11_7_period : Prop :=
  ∀ {t a : ℝ}, (7 / 5 : ℝ) ≤ t → t ≤ (141 / 100 : ℝ) →
    (9 / 10 : ℝ) ≤ a → a ≤ 1 →
    TwoAxisHelicoid.thetaHorizontalPeriod t a < -7 / 5

private def expectedDefThm11_8 : Prop :=
  ∃! t : ℝ, t ∈ Ioo (0 : ℝ) TwoAxisHelicoid.ellipticVerticalUpper ∧
    TwoAxisHelicoid.originalPeriodAlong t = 0

private def expectedDefLemma11_9 : Prop :=
  TwoAxisHelicoid.originalPeriodAlong TwoAxisHelicoid.rootTLower ∈ Ioo (63 / 10 ^ 13 : ℝ) (64 / 10 ^ 13) ∧
  TwoAxisHelicoid.originalPeriodAlong TwoAxisHelicoid.rootTUpper ∈ Ioo (-37 / 10 ^ 13 : ℝ) (-36 / 10 ^ 13)

private def expectedLemma11_10 : Prop :=
  ∀ {t : ℝ}, t ∈ Icc (TwoAxisHelicoid.rootTLower : ℝ) TwoAxisHelicoid.rootTUpper →
    TwoAxisHelicoid.verticalA t ∈
      Icc (4409686737850678150959633307219 / 7427640235712281649394745344000 : ℝ)
        (4409686737857433550400689051219 / 7427640235712281649394745344000)

private def expectedThm12OfBB : Prop :=
  TwoAxisHelicoid.Paper.BernsteinBreinerAsymptoticHelicoid → TwoAxisHelicoid.Paper.Theorem12

open Lean Elab Command Meta in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mainGoal := mkConst `TwoAxisHelicoid.Paper.Theorem12

  -- 1. Negative controls: conditional Theorem 1.2 proofs must never count as closed Theorem 1.2.
  for proof in #[
      `TwoAxisHelicoid.Paper.theorem_1_2_of_bernstein_breiner,
      `TwoAxisHelicoid.Paper.theorem_1_2_of_two_lines_asymptotic,
      `TwoAxisHelicoid.Paper.theorem_1_2_given_asymptotic_helicoids,
      `TwoAxisHelicoid.Paper.theorem_1_2_of_two_axis_parts_2_3] do
    let some cinfo := env.find? proof
      | throwError "ARXIV_SCOPE_CONTROL_MISSING: {proof}"
    if cinfo.isUnsafe then
      throwError "ARXIV_SCOPE_UNSAFE: negative control {proof} is unsafe"
    let .thmInfo info := cinfo
      | throwError "ARXIV_SCOPE_CONTROL_MISSING: {proof}"
    let accepted ← liftTermElabM do Meta.isDefEq info.type mainGoal
    if accepted then
      throwError "ARXIV_SCOPE_CONTROL_FAILED: conditional or narrower {proof} passed as Theorem 1.2"
    logInfo m!"ARXIV_SCOPE_NEGATIVE_CONTROL_PASSED: {proof} is distinct from unconditional Theorem 1.2"

  -- Explicitly record unconditional Theorem 1.2 omission matching the manuscript (pp. 5-6).
  match env.find? `TwoAxisHelicoid.Paper.theorem_1_2 with
  | none =>
    logInfo "ARXIV_SCOPE_DISCLOSED_OMISSION: unconditional Paper.theorem_1_2 : Paper.Theorem12 is not formalized in this branch (see Formal verification and Appendix A)"
  | some _ =>
    logInfo "ARXIV_SCOPE_NOTE: Paper.theorem_1_2 is present"

  -- 2. All 11 closed main theorems (exact syntactic type, no extra premises, !isUnsafe, standard axioms).
  let closedChecks : Array (Name × Name) := #[
    (`TwoAxisHelicoid.Paper.corollary_1_3, `TwoAxisHelicoid.Paper.Corollary13),
    (`TwoAxisHelicoid.Paper.corollary_1_3_axis_reading, `TwoAxisHelicoid.Paper.Corollary13AxisReading),
    (`TwoAxisHelicoid.Paper.corollary_1_3_hw08, `TwoAxisHelicoid.Paper.Corollary13HW08),
    (`TwoAxisHelicoid.Paper.hw08_class_nonempty, `TwoAxisHelicoid.Paper.HW08ClassNonempty),
    (`TwoAxisHelicoid.Paper.remark_whw_scope, `TwoAxisHelicoid.Paper.RemarkWHWScope),
    (`TwoAxisHelicoid.Paper.theorem_1_5_part_1, `TwoAxisHelicoid.Paper.Theorem15Part1),
    (`TwoAxisHelicoid.Paper.theorem_1_5_part_2, `TwoAxisHelicoid.Paper.Theorem15Part2),
    (`TwoAxisHelicoid.Paper.theorem_1_5_part_2_sphere, `TwoAxisHelicoid.Paper.Theorem15Part2Sphere),
    (`TwoAxisHelicoid.Paper.theorem_1_5_part_3, `TwoAxisHelicoid.Paper.Theorem15Part3),
    (`TwoAxisHelicoid.original_annals_theorem_one_one, `TwoAxisHelicoid.OriginalPositionalTheoremOneOne),
    (`TwoAxisHelicoid.placed_original_annals_theorem_one_one, `TwoAxisHelicoid.PlacedPositionalJointTheoremOneOne)]
  for (proof, goal) in closedChecks do
    let some cinfo := env.find? proof
      | throwError "ARXIV_SCOPE_MISSING: {proof}"
    if cinfo.isUnsafe then
      throwError "ARXIV_SCOPE_UNSAFE: {proof}"
    let .thmInfo info := cinfo
      | throwError "ARXIV_SCOPE_NOT_THEOREM: {proof}"
    unless info.levelParams.isEmpty do
      throwError "ARXIV_SCOPE_UNIVERSE_MISMATCH: {proof} has level params {info.levelParams}"
    unless info.type.consumeMData == mkConst goal do
      throwError "ARXIV_SCOPE_WRONG_TYPE: {proof} : {info.type}; expected syntactically {goal}"
    let axioms ← collectAxioms proof
    for ax in axioms do
      unless allowed.contains ax do
        throwError "ARXIV_SCOPE_UNAPPROVED_AXIOM: {ax} in {proof}"
    logInfo m!"ARXIV_SCOPE_CLOSED_CHECKED: {proof} : {goal}; axioms = {axioms}"

  -- 3. Both explicit model formulas, conditional Theorem 1.2 under [BB11a], and ten Section 11 checks: eight direct citations plus monotonicity and global uniqueness.
  let exactDefEqChecks : Array (Name × Name) := #[
    (`TwoAxisHelicoid.Paper.paper_model_holomorphic_differential, ``expectedModelDifferential),
    (`TwoAxisHelicoid.Paper.paper_model_integral_formula, ``expectedModelIntegral),
    (`TwoAxisHelicoid.Paper.theorem_1_2_of_bernstein_breiner, ``expectedThm12OfBB),
    (`TwoAxisHelicoid.manuscript_ellipticF_endpoint_enclosures, ``expectedLemma11_3),
    (`TwoAxisHelicoid.actualPeriodAlong_positive_compact, ``expectedLemma11_4),
    (`TwoAxisHelicoid.actualPeriodAlong_negative_compact, ``expectedLemma11_5),
    (`TwoAxisHelicoid.actualPeriodAlong_deriv_lt_neg_one_middle, ``expectedLemma11_6_deriv),
    (`TwoAxisHelicoid.actualPeriodAlong_strictAntiOn_middle, ``expectedLemma11_6_strictAnti),
    (`TwoAxisHelicoid.right_vertical_boundary_gt_one_twentieth, ``expectedLemma11_7_vertical),
    (`TwoAxisHelicoid.right_rectangle_horizontal_period_lt, ``expectedLemma11_7_period),
    (`TwoAxisHelicoid.existsUnique_originalPeriodAlong_zero_full_domain, ``expectedDefThm11_8),
    (`TwoAxisHelicoid.manuscript_root_endpoint_period_enclosures, ``expectedDefLemma11_9),
    (`TwoAxisHelicoid.manuscript_exact_root_abscissa, ``expectedLemma11_10)]
  for (proof, goal) in exactDefEqChecks do
    let some cinfo := env.find? proof
      | throwError "ARXIV_SCOPE_MISSING: {proof}"
    if cinfo.isUnsafe then
      throwError "ARXIV_SCOPE_UNSAFE: {proof}"
    let .thmInfo info := cinfo
      | throwError "ARXIV_SCOPE_NOT_THEOREM: {proof}"
    unless info.levelParams.isEmpty do
      throwError "ARXIV_SCOPE_UNIVERSE_MISMATCH: {proof} has level params {info.levelParams}"
    unless ← liftTermElabM (Meta.isDefEq info.type (mkConst goal)) do
      throwError "ARXIV_SCOPE_WRONG_TYPE: {proof} : {info.type}; expected defeq to {goal}"
    let axioms ← collectAxioms proof
    for ax in axioms do
      unless allowed.contains ax do
        throwError "ARXIV_SCOPE_UNAPPROVED_AXIOM: {ax} in {proof}"
    logInfo m!"ARXIV_SCOPE_EXACT_CHECKED: {proof}; axioms = {axioms}"

  logInfo "ARXIV_PAPER_SCOPE_CHECK_PASSED: 11 closed main theorems, 2 model formulas, 4 negative controls, conditional [BB11a]=>1.2, and 10 Section 11 declarations (8 direct proof citations and 2 additional checks) verified with standard axioms only"
