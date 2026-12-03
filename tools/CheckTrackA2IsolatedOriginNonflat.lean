import TwoAxisHelicoid.PaperOriginalIsolatedBlowdownNonflatLeaf
import Lean.Util.CollectAxioms
import Lean.Meta.Basic

/-! Independent exact-type and axiom check (rigid universe-parameter bijection + `!isUnsafe`,
zero type-unchecked `extra` declarations) for nonflat leaf existence in raw isolated-origin
two-axis blowdowns (`PaperOriginalIsolatedBlowdownNonflatLeaf`). -/
set_option autoImplicit false
noncomputable section
open TwoAxisHelicoid TwoAxisHelicoid.Paper Complex Set Function Metric Filter Topology
  InnerProductSpace Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace

private def expectedRawIsolatedBlowdownHasNonflatLeaf : Prop :=
  ∀ (s : PaperSurface)
    (_horizontal : ∀ t : ℝ, (![t, 0, 0] : Fin 3 → ℝ) ∈ range s.position)
    (_vertical : ∀ t : ℝ, (![0, 0, t] : Fin 3 → ℝ) ∈ range s.position)
    (a : ℕ → ℝ) (_shrinks : Tendsto a atTop (𝓝 0)) {l : Ultrafilter ℕ} (_finer : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L) (_iso : S ⊆ {0})
    (_regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ j in atTop, ∀ p : s.carrier,
      a j • coordinateToEuclidean (s.position p) ∈ V →
        surfaceCurvatureScale (fun q => a j • s.position q) p ≤ B)
    (_outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ j in atTop, ∀ p : s.carrier,
      a j • coordinateToEuclidean (s.position p) ∉ V),
    ∃ x ∈ L \ S, ¬∃ n : E3, ‖n‖ = 1 ∧
      ∀ z ∈ A.leaf x, ∀ v ∈ A.tangentPlane z, ⟪coordinateToEuclidean v, n⟫_ℝ = 0

private partial def listPerms {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (listPerms xs).flatMap fun p =>
      (List.range (p.length + 1)).map fun i => p.take i ++ [x] ++ p.drop i

open Lean Elab Command Meta in
run_cmd do
  let env ← getEnv
  for (proof, goal) in #[
      (`TwoAxisHelicoid.Paper.raw_isolated_origin_blowdown_has_nonflat_leaf, ``expectedRawIsolatedBlowdownHasNonflatLeaf)] do
    let some info := env.find? proof | throwError "TRACK_A2_ISOLATED_NONFLAT_MISSING: {proof}"
    if info.isUnsafe then throwError "TRACK_A2_ISOLATED_NONFLAT_UNSAFE: {proof}"
    let some expectedInfo := env.find? goal | throwError "TRACK_A2_ISOLATED_NONFLAT_EXPECTED_MISSING: {goal}"
    if info.levelParams.length != expectedInfo.levelParams.length then
      throwError "TRACK_A2_ISOLATED_NONFLAT_LEVEL_ARITY_MISMATCH: {proof}"
    if info.levelParams.length > 4 then
      throwError "TRACK_A2_ISOLATED_NONFLAT_TOO_MANY_LEVELS: {proof}"
    let mut correct := false
    for lvls in listPerms (info.levelParams.map Level.param) do
      if ← liftTermElabM (Meta.isDefEq info.type (mkConst goal lvls)) then
        correct := true
        break
    unless correct do
      throwError "TRACK_A2_ISOLATED_NONFLAT_WRONG_TYPE: {proof}"
    for ax in ← collectAxioms proof do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "TRACK_A2_ISOLATED_NONFLAT_UNAPPROVED_AXIOM: {ax} in {proof}"
    logInfo m!"TRACK_A2_ISOLATED_NONFLAT_EXACT_STATEMENT_CHECKED: {proof}"
  logInfo "TRACK_A2_ISOLATED_NONFLAT_TYPES_CHECKED"
