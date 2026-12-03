import TwoAxisHelicoid.PaperTwistingConeReductionToTheorem12
import TwoAxisHelicoid.PaperB1MainReduction
import Lean.Util.CollectAxioms
import Lean.Meta.Basic

/-! Independent exact-type and axiom checks (rigid universe-parameter bijection + `!isUnsafe`,
zero type-unchecked `extra` declarations) for Track B1 compact double-pole and twisting-cone
reductions to `Paper.Theorem12`. -/
set_option autoImplicit false
noncomputable section
open TwoAxisHelicoid TwoAxisHelicoid.Paper Complex Set Function Metric Filter Topology
  InnerProductSpace Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace

private def expectedCompactPolesOfVerticalTwistingCone : Prop :=
  ∀ (s : PaperSurface) (_vertical : x3Axis ⊆ s.image) (_d : PhysicalTwistingConeData s.image),
    Nonempty (CompactDoublePoleModel s.position)

private def expectedTheorem12OfFramedTwistingCone : Prop :=
  (∀ s : PaperSurface, ContainsOrthogonalLines s.image →
    ∃ F : HelicoidSpatialFrame, x3Axis ⊆ (s.transport F).image ∧
      Nonempty (PhysicalTwistingConeData (s.transport F).image)) →
    Theorem12

private def expectedTheorem12OfCompactDoublePoles : Prop :=
  (∀ s : PaperSurface, ContainsOrthogonalLines s.image →
    Nonempty (CompactDoublePoleModel s.position)) →
    Theorem12

private def expectedRotationOfCompactDoublePoles : Prop :=
  ∀ (s : PaperSurface) (A : CompactDoublePoleModel s.position),
    ∃ (U : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)) (β : ℝ), (∀ v w, U v ⬝ᵥ U w = v ⬝ᵥ w) ∧
      LinearMap.det U.toLinearMap = 1 ∧ β ≠ 0 ∧
      HasDoublePolesWithDifference (fun w => U (A.spatial (A.chart.symm w))) β

private partial def listPerms {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (listPerms xs).flatMap fun p =>
      (List.range (p.length + 1)).map fun i => p.take i ++ [x] ++ p.drop i

open Lean Elab Command Meta in
run_cmd do
  let env ← getEnv
  for (proof, goal) in #[
      (`TwoAxisHelicoid.Paper.PaperSurface.compact_poles_of_vertical_axis_and_twisting_cone, ``expectedCompactPolesOfVerticalTwistingCone),
      (`TwoAxisHelicoid.Paper.theorem12_of_framed_vertical_axis_and_twisting_cone, ``expectedTheorem12OfFramedTwistingCone),
      (`TwoAxisHelicoid.Paper.theorem12_of_two_axis_compactDoublePoles, ``expectedTheorem12OfCompactDoublePoles),
      (`TwoAxisHelicoid.Paper.PaperSurface.rotation_of_compactDoublePoles, ``expectedRotationOfCompactDoublePoles)] do
    let some info := env.find? proof | throwError "TRACK_B_TWISTING_B1_MISSING: {proof}"
    if info.isUnsafe then throwError "TRACK_B_TWISTING_B1_UNSAFE: {proof}"
    let some expectedInfo := env.find? goal | throwError "TRACK_B_TWISTING_B1_EXPECTED_MISSING: {goal}"
    if info.levelParams.length != expectedInfo.levelParams.length then
      throwError "TRACK_B_TWISTING_B1_LEVEL_ARITY_MISMATCH: {proof}"
    if info.levelParams.length > 4 then
      throwError "TRACK_B_TWISTING_B1_TOO_MANY_LEVELS: {proof}"
    let mut correct := false
    for lvls in listPerms (info.levelParams.map Level.param) do
      if ← liftTermElabM (Meta.isDefEq info.type (mkConst goal lvls)) then
        correct := true
        break
    unless correct do
      throwError "TRACK_B_TWISTING_B1_WRONG_TYPE: {proof}"
    for ax in ← collectAxioms proof do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "TRACK_B_TWISTING_B1_UNAPPROVED_AXIOM: {ax} in {proof}"
    logInfo m!"TRACK_B_TWISTING_B1_EXACT_STATEMENT_CHECKED: {proof}"
  logInfo "TRACK_B_TWISTING_B1_TYPES_CHECKED"
