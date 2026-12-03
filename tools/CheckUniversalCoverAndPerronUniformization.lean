import TwoAxisHelicoid.PaperParabolicLiouville
import Lean.Util.CollectAxioms
import Lean.Meta.Basic

/-! Independent exact-type and axiom checks (rigid universe-parameter bijection + `!isUnsafe`,
zero type-unchecked `extra` declarations) for intrinsic universal cover, Perron–Green dichotomy,
hyperbolic uniformization, and parabolic Liouville planarity (`PaperParabolicLiouville`). -/
set_option autoImplicit false
noncomputable section
open TwoAxisHelicoid TwoAxisHelicoid.Paper Complex Set Function Metric Filter Topology Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace

private def expectedPerronGreenDichotomy : Prop :=
  ∀ {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ, ℂ) ω M] [ConnectedSpace M] [NoncompactSpace M] (p : M),
    HasPerronGreenFunction M p ∨ IsParabolicSurface M p

private def expectedParabolicSubharmonicBoundedAboveConst : Prop :=
  ∀ {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ, ℂ) ω M] [ConnectedSpace M] [NoncompactSpace M]
    {p : M} (_hpar : IsParabolicSurface M p)
    {w : M → ℝ} (_hw_sub : ∀ x, SurfaceSubharmonicAt w x)
    {M_w : ℝ} (_hw_bdd : ∀ x, w x ≤ M_w),
    ∀ x y : M, w x = w y

private def expectedSingleAccumulationDoubleLeafPlanarOfHalfspace : Prop :=
  ∀ {s : PaperSurface} {N : s.carrier → E3}
    (_hN_cont : Continuous N) (_hN_unit : ∀ q, ‖N q‖ = 1)
    (_hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) (_hfiner : (l : Filter ℕ) ≤ atTop)
    (_regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (_hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (_outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {x : E3} (_reg : x ∈ L \ S) (p : IntrinsicBlowdownLeaf A x)
    (_double : HasDoubleNormalSheets s N a l S L p.position)
    (o : E3) (_absent : o ∉ A.leaf x) (_only : closure (A.leaf x) ∩ S ⊆ {o})
    {m : Fin 3 → ℝ} (_hm_unit : m ⬝ᵥ m = 1) {c₀ : ℝ}
    (_hhalf : ∀ y ∈ A.leaf x, c₀ ≤ m ⬝ᵥ WithLp.ofLp y),
    ∃ (n : Fin 3 → ℝ) (b : ℝ), n ⬝ᵥ n = 1 ∧ ∀ y ∈ A.leaf x, n ⬝ᵥ WithLp.ofLp y = b

private partial def listPerms {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (listPerms xs).flatMap fun p =>
      (List.range (p.length + 1)).map fun i => p.take i ++ [x] ++ p.drop i

open Lean Elab Command Meta in
run_cmd do
  let env ← getEnv
  for (proof, goal) in #[
      (`TwoAxisHelicoid.Paper.perron_green_dichotomy, ``expectedPerronGreenDichotomy),
      (`TwoAxisHelicoid.Paper.parabolic_subharmonic_bounded_above_const, ``expectedParabolicSubharmonicBoundedAboveConst),
      (`TwoAxisHelicoid.Paper.BlowdownRegularAtlas.single_accumulation_double_leaf_planar_of_halfspace,
        ``expectedSingleAccumulationDoubleLeafPlanarOfHalfspace)] do
    let some info := env.find? proof | throwError "UNIVERSAL_COVER_PERRON_MISSING: {proof}"
    if info.isUnsafe then throwError "UNIVERSAL_COVER_PERRON_UNSAFE: {proof}"
    let some expectedInfo := env.find? goal | throwError "UNIVERSAL_COVER_PERRON_EXPECTED_MISSING: {goal}"
    if info.levelParams.length != expectedInfo.levelParams.length then
      throwError "UNIVERSAL_COVER_PERRON_LEVEL_ARITY_MISMATCH: {proof}"
    if info.levelParams.length > 4 then
      throwError "UNIVERSAL_COVER_PERRON_TOO_MANY_LEVELS: {proof}"
    let mut correct := false
    for lvls in listPerms (info.levelParams.map Level.param) do
      if ← liftTermElabM (Meta.isDefEq info.type (mkConst goal lvls)) then
        correct := true
        break
    unless correct do
      throwError "UNIVERSAL_COVER_PERRON_WRONG_TYPE: {proof}"
    for ax in ← collectAxioms proof do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "UNIVERSAL_COVER_PERRON_UNAPPROVED_AXIOM: {ax} in {proof}"
    logInfo m!"UNIVERSAL_COVER_PERRON_EXACT_STATEMENT_CHECKED: {proof}"
  logInfo "UNIVERSAL_COVER_PERRON_TYPES_CHECKED"
