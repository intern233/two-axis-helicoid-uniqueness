import TwoAxisHelicoidPaper
import TwoAxisHelicoid.PaperSphereTheorem15
import TwoAxisHelicoid.PaperModelIntegralFormula
import TwoAxisHelicoid.PaperConstruction29UnconditionalPrescribedFillingRotatedWeierstrassFormsAndPositionalHelicoid
import TwoAxisHelicoid.PaperConstruction29Part4Bridge
import Lean.Util.CollectAxioms
import Lean.Meta.Basic

/-!
# Independent completion gate for the final paper

Unlike `CheckPaperTheorems.lean`, this check does not accept a Bernstein–Breiner,
asymptotic-helicoid, curvature, or other extra premise in place of Theorem 1.2.
The expected theorem is `Paper.theorem_1_2 : Paper.Theorem12`.

The test must fail until every listed closed theorem exists. Such a failure is
an incomplete proof, not permission to weaken `Paper.Theorem12`. These kernel
checks supplement, and do not replace, review of the definitions against the
unchanged final paper and verification of the release source hashes.
-/

set_option autoImplicit false

open Lean Elab Command Meta in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mainGoal := mkConst `TwoAxisHelicoid.Paper.Theorem12

  -- Negative controls use actual proved conditional statements. Merely having
  -- no extra axioms must not make either one count as a closed Theorem 1.2.
  for proof in #[
      `TwoAxisHelicoid.Paper.theorem_1_2_of_bernstein_breiner,
      `TwoAxisHelicoid.Paper.theorem_1_2_of_two_lines_asymptotic,
      `TwoAxisHelicoid.Paper.theorem_1_2_given_asymptotic_helicoids,
      `TwoAxisHelicoid.Paper.theorem_1_2_of_two_axis_parts_2_3] do
    let some cinfo := env.find? proof
      | throwError "FINAL_PAPER_CONTROL_MISSING: {proof}"
    if cinfo.isUnsafe then
      throwError "FINAL_PAPER_UNSAFE: negative control {proof} is unsafe"
    let .thmInfo info := cinfo
      | throwError "FINAL_PAPER_CONTROL_MISSING: {proof}"
    let accepted ← liftTermElabM do Meta.isDefEq info.type mainGoal
    if accepted then
      throwError "FINAL_PAPER_CONTROL_FAILED: conditional or narrower {proof} passed as Theorem 1.2"
    logInfo m!"FINAL_PAPER_NEGATIVE_CONTROL_PASSED: {proof} is not closed Theorem 1.2"

  let checks : Array (Name × Name) := #[
    (`TwoAxisHelicoid.Paper.theorem_1_2, `TwoAxisHelicoid.Paper.Theorem12),
    (`TwoAxisHelicoid.Paper.paper_construction_2_9_part_4, `TwoAxisHelicoid.Paper.BernsteinBreinerAsymptoticHelicoid),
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
  let mut failed := false
  for (proof, goal) in checks do
    match env.find? proof with
    | some cinfo =>
      if cinfo.isUnsafe then
        failed := true
        logError m!"FINAL_PAPER_UNSAFE: {proof} is unsafe"
      else match cinfo with
      | .thmInfo info =>
        -- A theorem with explicit OR implicit binders cannot have this exact
        -- closed expression as its type.
        if info.type.consumeMData != mkConst goal then
          failed := true
          logError m!"FINAL_PAPER_WRONG_TYPE: {proof} : {info.type}; expected exactly {goal}"
        else
          let axioms ← collectAxioms proof
          for ax in axioms do
            unless allowed.contains ax do
              failed := true
              logError m!"FINAL_PAPER_UNAPPROVED_AXIOM: {ax} in {proof}"
          logInfo m!"FINAL_PAPER_CLOSED_TYPE_CHECKED: {proof} : {goal}; axioms = {axioms}"
      | _ =>
        failed := true
        logError m!"FINAL_PAPER_INCOMPLETE: no closed theorem {proof} : {goal}"
    | none =>
      failed := true
      logError m!"FINAL_PAPER_INCOMPLETE: no closed theorem {proof} : {goal}"
  if failed then
    throwError "FINAL_PAPER_ACCEPTANCE_FAILED: a required closed theorem is missing or invalid"
  logInfo "FINAL_PAPER_ACCEPTANCE_PASSED: all required closed main statements and transitive axioms checked"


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
    let some cinfo := env.find? proof
      | throwError "MODEL_FORMULA_INCOMPLETE: {proof}"
    if cinfo.isUnsafe then
      throwError "MODEL_FORMULA_UNSAFE: {proof}"
    let .thmInfo info := cinfo
      | throwError "MODEL_FORMULA_INCOMPLETE: {proof}"
    unless ← liftTermElabM (Meta.isDefEq info.type (mkConst goal)) do
      throwError "MODEL_FORMULA_WRONG_TYPE: {proof}; expected the full explicit formula"
    for ax in ← collectAxioms proof do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "MODEL_FORMULA_UNAPPROVED_AXIOM: {ax} in {proof}"
    logInfo m!"MODEL_FORMULA_CHECKED: {proof}; exact explicit statement and axioms"


open TwoAxisHelicoid TwoAxisHelicoid.Paper Set Filter Complex Topology in
open scoped Topology Manifold ContDiff in
private def expectedUnmarkedConstruction : Prop :=
  ∀ (s : PaperSurface) {M : Set E3}, s.image = M → ∀ {N : E3 → E3},
    IsGeometricUnitNormalField M N → ∀ {S : ChartedSpace ℂ M},
    IsComplexStructureOf M N S →
    (letI := S
     ∃ (E : PuncturedComplexEnd M) (J : OnePoint M ≃ₜ PeriodTorus s.modelTorus)
       (R : E3 ≃ₗᵢ[ℝ] E3) (β : ℝ),
       E.coord ∈ IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M ∧ J OnePoint.infty = 0 ∧
       (letI := compactifiedEndAtlas E
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧
        IsLocalDiffeomorph 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some : M → OnePoint M) ∧
        InjOn (OnePoint.some : M → OnePoint M) univ ∧
        range (OnePoint.some : M → OnePoint M) = {OnePoint.infty}ᶜ) ∧
       paperRotationDeterminant R = 1 ∧ β ≠ 0 ∧
       let h := rotatedMaterialHeightCoefficient N R E.coord
       let w := paperChartRotatedOmega N R E.coord
       MeromorphicAt h 0 ∧ meromorphicOrderAt h 0 = -2 ∧
       MeromorphicAt w 0 ∧ meromorphicOrderAt w 0 = -2 ∧
       ∃ Q : ℂ → ℂ, AnalyticAt ℂ Q 0 ∧ ∀ᶠ z in 𝓝[≠] (0:ℂ), w z - I*(β:ℂ)*h z = Q z) ∧
    ∃ H : Set E3, IsHelicoid H ∧ DistTendsToZero M H

open Lean Elab Command Meta in
run_cmd do
  let proof := `TwoAxisHelicoid.Paper.paper_construction_2_9_parts_2_3_4
  let env ← getEnv
  let some (.thmInfo info) := env.find? proof | throwError "FINAL_PAPER_INCOMPLETE: {proof}"
  unless ← liftTermElabM (Meta.isDefEq info.type (mkConst ``expectedUnmarkedConstruction)) do
    throwError "FINAL_PAPER_WRONG_TYPE: {proof}; expected the original compactification, both pulled-back forms and the positional helicoid"
  for ax in ← collectAxioms proof do
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "FINAL_PAPER_UNAPPROVED_AXIOM: {ax} in {proof}"
  logInfo m!"CONSTRUCTION_29_UNMARKED_CHECKED: {proof}"
