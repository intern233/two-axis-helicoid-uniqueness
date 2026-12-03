import TwoAxisHelicoid.PaperTwoGraphReductionToTheorem12
import Lean.Util.CollectAxioms
import Lean.Meta.Basic

/-! Independent exact-type and axiom checks (rigid universe-parameter bijection + `!isUnsafe`,
zero type-unchecked `extra` declarations) for Track B2 two-graph-pair & polar-bound reduction
to `Paper.Theorem12` (`PaperTwoGraphReductionToTheorem12`). -/
set_option autoImplicit false
noncomputable section
open TwoAxisHelicoid TwoAxisHelicoid.Paper Complex Set Function Metric Filter Topology
open scoped Topology ContDiff Manifold RealInnerProductSpace

private def expectedImageAfterFrame : Prop :=
  ∀ (s : PaperSurface) (F : HelicoidSpatialFrame),
    (s.transport F).image = F.isometry '' s.image

private def expectedAsymptoticOfTwistingPair : Prop :=
  ∀ (s : PaperSurface) (F : HelicoidSpatialFrame)
    (_h : HasTwistingPairAndPolarBound (s.transport F).image),
    ∃ H, IsHelicoid H ∧ DistTendsToZero s.image H

private def expectedTheorem12OfGraphPair : Prop :=
  (∀ s : PaperSurface, ContainsOrthogonalLines s.image →
    ∃ F : HelicoidSpatialFrame, HasTwistingPairAndPolarBound (s.transport F).image) →
    Theorem12

private partial def listPerms {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (listPerms xs).flatMap fun p =>
      (List.range (p.length + 1)).map fun i => p.take i ++ [x] ++ p.drop i

open Lean Elab Command Meta in
run_cmd do
  let env ← getEnv
  for (proof, goal) in #[
      (`TwoAxisHelicoid.Paper.PaperSurface.image_after_frame, ``expectedImageAfterFrame),
      (`TwoAxisHelicoid.Paper.PaperSurface.asymptotic_of_framed_twisting_pair_and_polar_bound, ``expectedAsymptoticOfTwistingPair),
      (`TwoAxisHelicoid.Paper.theorem12_of_framed_graph_pair_and_polar_bound, ``expectedTheorem12OfGraphPair)] do
    let some info := env.find? proof | throwError "TRACK_B_TWO_GRAPH_MISSING: {proof}"
    if info.isUnsafe then throwError "TRACK_B_TWO_GRAPH_UNSAFE: {proof}"
    let some expectedInfo := env.find? goal | throwError "TRACK_B_TWO_GRAPH_EXPECTED_MISSING: {goal}"
    if info.levelParams.length != expectedInfo.levelParams.length then
      throwError "TRACK_B_TWO_GRAPH_LEVEL_ARITY_MISMATCH: {proof}"
    if info.levelParams.length > 4 then
      throwError "TRACK_B_TWO_GRAPH_TOO_MANY_LEVELS: {proof}"
    let mut correct := false
    for lvls in listPerms (info.levelParams.map Level.param) do
      if ← liftTermElabM (Meta.isDefEq info.type (mkConst goal lvls)) then
        correct := true
        break
    unless correct do
      throwError "TRACK_B_TWO_GRAPH_WRONG_TYPE: {proof}"
    for ax in ← collectAxioms proof do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "TRACK_B_TWO_GRAPH_UNAPPROVED_AXIOM: {ax} in {proof}"
    logInfo m!"TRACK_B_TWO_GRAPH_EXACT_STATEMENT_CHECKED: {proof}"
  logInfo "TRACK_B_TWO_GRAPH_TYPES_CHECKED"
