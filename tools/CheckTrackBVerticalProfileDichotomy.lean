import TwoAxisHelicoid.PaperVerticalProfileDichotomy
import Lean.Util.CollectAxioms
import Lean.Meta.Basic

/-! Independent exact-type and axiom checks (rigid universe-parameter bijection + `!isUnsafe`,
zero type-unchecked `extra` declarations) for Track B vertical blowdown profile dichotomy and
axis-exchange selection (`PaperVerticalProfileDichotomy`). -/
set_option autoImplicit false
noncomputable section
open TwoAxisHelicoid TwoAxisHelicoid.Paper Complex Set Function Metric Filter Topology
open scoped Topology ContDiff Manifold RealInnerProductSpace

private def expectedBlowdownAlternativeCommon : Prop :=
  ∀ {s : PaperSurface} (_h : HasTwoAxisBlowdownAlternative s),
    ∃ i : Fin 3,
      (∀ a : ℕ → ℝ, (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) →
        ∀ j, HasCoordinateBlowdownCurvature s a j → j = i) ∧
      ∀ a : ℕ → ℝ, (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ HasCoordinateBlowdownCurvature s (a ∘ φ) i

private def expectedBlowdownAlternativeRegularOfVertical : Prop :=
  ∀ {s : PaperSurface} (_h : HasTwoAxisBlowdownAlternative s)
    (_v : ExtractsVerticalCurvature s),
    HasRegularHorizontalBlowdownsOn s (blowdownCoordinateLine 2)ᶜ

private def expectedSelectVerticalRegularBlowdowns : Prop :=
  ∀ (s : PaperSurface) (_h : HasTwoAxisBlowdownAlternative s)
    (_hs : HasTwoAxisBlowdownAlternative (s.transport exchangeAxisFrame)),
    (ExtractsVerticalCurvature s ∧ HasRegularHorizontalBlowdownsOn s (blowdownCoordinateLine 2)ᶜ) ∨
    (ExtractsVerticalCurvature (s.transport exchangeAxisFrame) ∧
      HasRegularHorizontalBlowdownsOn (s.transport exchangeAxisFrame) (blowdownCoordinateLine 2)ᶜ)

private partial def listPerms {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (listPerms xs).flatMap fun p =>
      (List.range (p.length + 1)).map fun i => p.take i ++ [x] ++ p.drop i

open Lean Elab Command Meta in
run_cmd do
  let env ← getEnv
  for (proof, goal) in #[
      (`TwoAxisHelicoid.Paper.HasTwoAxisBlowdownAlternative.common, ``expectedBlowdownAlternativeCommon),
      (`TwoAxisHelicoid.Paper.HasTwoAxisBlowdownAlternative.regular_of_vertical, ``expectedBlowdownAlternativeRegularOfVertical),
      (`TwoAxisHelicoid.Paper.select_vertical_regular_blowdowns_after_axis_exchange, ``expectedSelectVerticalRegularBlowdowns)] do
    let some info := env.find? proof | throwError "TRACK_B_VERTICAL_PROFILE_MISSING: {proof}"
    if info.isUnsafe then throwError "TRACK_B_VERTICAL_PROFILE_UNSAFE: {proof}"
    let some expectedInfo := env.find? goal | throwError "TRACK_B_VERTICAL_PROFILE_EXPECTED_MISSING: {goal}"
    if info.levelParams.length != expectedInfo.levelParams.length then
      throwError "TRACK_B_VERTICAL_PROFILE_LEVEL_ARITY_MISMATCH: {proof}"
    if info.levelParams.length > 4 then
      throwError "TRACK_B_VERTICAL_PROFILE_TOO_MANY_LEVELS: {proof}"
    let mut correct := false
    for lvls in listPerms (info.levelParams.map Level.param) do
      if ← liftTermElabM (Meta.isDefEq info.type (mkConst goal lvls)) then
        correct := true
        break
    unless correct do
      throwError "TRACK_B_VERTICAL_PROFILE_WRONG_TYPE: {proof}"
    for ax in ← collectAxioms proof do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "TRACK_B_VERTICAL_PROFILE_UNAPPROVED_AXIOM: {ax} in {proof}"
    logInfo m!"TRACK_B_VERTICAL_PROFILE_EXACT_STATEMENT_CHECKED: {proof}"
  logInfo "TRACK_B_VERTICAL_PROFILE_TYPES_CHECKED"
