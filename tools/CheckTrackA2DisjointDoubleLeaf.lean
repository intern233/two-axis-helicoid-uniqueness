import TwoAxisHelicoid.TwoAxisDoubleLeafDisjointFlat
import Lean.Util.CollectAxioms
import Lean.Meta.Basic

/-! Independent exact-type and axiom check (rigid universe-parameter bijection + `!isUnsafe`,
zero type-unchecked `extra` declarations) for Track A2 disjoint-closure double-leaf planarity
(`TwoAxisDoubleLeafDisjointFlat`). -/
set_option autoImplicit false
noncomputable section
open TwoAxisHelicoid TwoAxisHelicoid.Paper Complex Set Function Metric Filter Topology
  InnerProductSpace Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace

private def expectedDoubleLeafDisjointFlat : Prop :=
  ∀ {s : PaperSurface} {N : s.carrier → E3}
    (_hN_cont : Continuous N) (_hN_unit : ∀ q, ‖N q‖ = 1)
    (_hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} (_hfiner : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (_regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (_hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (_outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {x : E3} (_hx : x ∈ L \ S) (_hx_double : HasDoubleNormalSheets s N a l S L x)
    (_hdisj : closure (A.leaf x) ∩ S = ∅),
    ∃ (n : E3) (d : ℝ), ‖n‖ = 1 ∧ A.leaf x ⊆ {y : E3 | ⟪y, n⟫ = d}

private partial def listPerms {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (listPerms xs).flatMap fun p =>
      (List.range (p.length + 1)).map fun i => p.take i ++ [x] ++ p.drop i

open Lean Elab Command Meta in
run_cmd do
  let env ← getEnv
  for (proof, goal) in #[
      (`TwoAxisHelicoid.Paper.double_leaf_flat_of_closure_disjoint_S, ``expectedDoubleLeafDisjointFlat)] do
    let some info := env.find? proof | throwError "TRACK_A2_DISJOINT_DOUBLE_MISSING: {proof}"
    if info.isUnsafe then throwError "TRACK_A2_DISJOINT_DOUBLE_UNSAFE: {proof}"
    let some expectedInfo := env.find? goal | throwError "TRACK_A2_DISJOINT_DOUBLE_EXPECTED_MISSING: {goal}"
    if info.levelParams.length != expectedInfo.levelParams.length then
      throwError "TRACK_A2_DISJOINT_DOUBLE_LEVEL_ARITY_MISMATCH: {proof}"
    if info.levelParams.length > 4 then
      throwError "TRACK_A2_DISJOINT_DOUBLE_TOO_MANY_LEVELS: {proof}"
    let mut correct := false
    for lvls in listPerms (info.levelParams.map Level.param) do
      if ← liftTermElabM (Meta.isDefEq info.type (mkConst goal lvls)) then
        correct := true
        break
    unless correct do
      throwError "TRACK_A2_DISJOINT_DOUBLE_WRONG_TYPE: {proof}"
    for ax in ← collectAxioms proof do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "TRACK_A2_DISJOINT_DOUBLE_UNAPPROVED_AXIOM: {ax} in {proof}"
    logInfo m!"TRACK_A2_DISJOINT_DOUBLE_EXACT_STATEMENT_CHECKED: {proof}"
  logInfo "TRACK_A2_DISJOINT_DOUBLE_LEAF_TYPES_CHECKED"
