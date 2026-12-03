import TwoAxisHelicoid.PaperAllGenusSpinInvariance
import TwoAxisHelicoid.PaperAllGenusMulticurveShiftAndCount
import Lean.Util.CollectAxioms
import Lean.Meta.Basic

/-! Independent exact-type and axiom checks (rigid universe-parameter bijection + `!isUnsafe`,
zero type-unchecked `extra` declarations) for Section 8 all-genus spin invariance and
general-position multicurve shift/reindexing/finiteness infrastructure
(`PaperAllGenusSpinInvariance`, `PaperAllGenusMulticurveShiftAndCount`). -/
set_option autoImplicit false
noncomputable section
open TwoAxisHelicoid TwoAxisHelicoid.Paper Complex Set Function Metric Filter Topology
open scoped Topology ContDiff Manifold

private def expectedHomeomorphNormalizedGaussSumEq : Prop :=
  ∀ {X Y : Type}
    [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace ℂ X] [ConnectedSpace X]
    [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ChartedSpace ℂ Y] [ConnectedSpace Y]
    (φ : X ≃ₜ Y) (q : geometricSingularH1 Y → ZMod 2),
    compactSingularH1NormalizedGaussSum (fun c => q (homeomorphSingularH1Equiv φ c)) =
      compactSingularH1NormalizedGaussSum q

private def expectedCrossingPairsFinite : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] [T2Space Y]
    (M : SmoothGeneralPositionMulticurve Y),
    M.crossingPairs.Finite

private def expectedCrossingCountEqZeroIff : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] [T2Space Y]
    (M : SmoothGeneralPositionMulticurve Y),
    M.crossingCount = 0 ↔
      (∀ i : Fin M.curves.length, Topology.IsEmbedding M.curves[i].map) ∧
      (∀ i j : Fin M.curves.length, i ≠ j → Disjoint (range M.curves[i].map) (range M.curves[j].map))

private def expectedReindexCrossingCount : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] [T2Space Y]
    (M : SmoothGeneralPositionMulticurve Y)
    (L : List (RegularSpinCurve Y)) (e : Fin L.length ≃ Fin M.curves.length)
    (he : ∀ i, L[i] = M.curves[e i]),
    (M.reindex L e he).crossingCount = M.crossingCount

private def expectedShiftAtCrossingCount : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] [T2Space Y]
    (M : SmoothGeneralPositionMulticurve Y)
    (i₀ : Fin M.curves.length) (a₀ : ℝ),
    (M.shiftAt i₀ a₀).crossingCount = M.crossingCount

private partial def listPerms {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (listPerms xs).flatMap fun p =>
      (List.range (p.length + 1)).map fun i => p.take i ++ [x] ++ p.drop i

open Lean Elab Command Meta in
run_cmd do
  let env ← getEnv
  for (proof, goal) in #[
      (`TwoAxisHelicoid.Paper.homeomorph_normalized_gauss_sum_eq, ``expectedHomeomorphNormalizedGaussSumEq),
      (`TwoAxisHelicoid.Paper.SmoothGeneralPositionMulticurve.crossingPairs_finite, ``expectedCrossingPairsFinite),
      (`TwoAxisHelicoid.Paper.SmoothGeneralPositionMulticurve.crossingCount_eq_zero_iff, ``expectedCrossingCountEqZeroIff),
      (`TwoAxisHelicoid.Paper.SmoothGeneralPositionMulticurve.reindex_crossingCount, ``expectedReindexCrossingCount),
      (`TwoAxisHelicoid.Paper.SmoothGeneralPositionMulticurve.shiftAt_crossingCount, ``expectedShiftAtCrossingCount)] do
    let some info := env.find? proof | throwError "SECTION8_ALL_GENUS_MULTICURVE_SPIN_MISSING: {proof}"
    if info.isUnsafe then throwError "SECTION8_ALL_GENUS_MULTICURVE_SPIN_UNSAFE: {proof}"
    let some expectedInfo := env.find? goal | throwError "SECTION8_ALL_GENUS_MULTICURVE_SPIN_EXPECTED_MISSING: {goal}"
    if info.levelParams.length != expectedInfo.levelParams.length then
      throwError "SECTION8_ALL_GENUS_MULTICURVE_SPIN_LEVEL_ARITY_MISMATCH: {proof}"
    if info.levelParams.length > 4 then
      throwError "SECTION8_ALL_GENUS_MULTICURVE_SPIN_TOO_MANY_LEVELS: {proof}"
    let mut correct := false
    for lvls in listPerms (info.levelParams.map Level.param) do
      if ← liftTermElabM (Meta.isDefEq info.type (mkConst goal lvls)) then
        correct := true
        break
    unless correct do
      throwError "SECTION8_ALL_GENUS_MULTICURVE_SPIN_WRONG_TYPE: {proof}"
    for ax in ← collectAxioms proof do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "SECTION8_ALL_GENUS_MULTICURVE_SPIN_UNAPPROVED_AXIOM: {ax} in {proof}"
    logInfo m!"SECTION8_ALL_GENUS_MULTICURVE_SPIN_EXACT_STATEMENT_CHECKED: {proof}"
  logInfo "SECTION8_ALL_GENUS_MULTICURVE_SPIN_TYPES_CHECKED"
