import TwoAxisHelicoid.TwoAxisDoubleLeafDisjointFlat
import TwoAxisHelicoid.PaperAffineHalfspaceDoubleLeafPlane
import TwoAxisHelicoid.PaperAffineFlatLeafDoubleBarrier
import Lean.Util.CollectAxioms
import Lean.Meta.Basic

/-! Independent exact-type and axiom checks (with rigid universe-parameter bijection and
`!isUnsafe` checks; ZERO type-unchecked `extra` declarations) for Track A2 double-leaf
planarity barriers: disjoint-closure planarity (`TwoAxisDoubleLeafDisjointFlat`),
single-accumulation affine-halfspace planarity (`PaperAffineHalfspaceDoubleLeafPlane`),
and flat-leaf-through-singular-center planarity (`PaperAffineFlatLeafDoubleBarrier`). -/
set_option autoImplicit false
noncomputable section
open TwoAxisHelicoid TwoAxisHelicoid.Paper Complex Set Function Metric Filter Topology InnerProductSpace Matrix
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

private def expectedAffineHalfspaceDoubleLeafPlanar : Prop :=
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
    (T : E3 →L[ℝ] ℝ) (_unit : ‖T‖ ≤ 1)
    (_nonneg : ∀ q : IntrinsicBlowdownLeaf A x, 0 ≤ T (q.position - o)),
    ∃ d : ℝ, 0 ≤ d ∧ A.leaf x ⊆ {y : E3 | T (y - o) = d}

private def expectedAffineFlatLeafDoubleBarrier : Prop :=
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
    {q n : E3} (_regularQ : q ∈ L \ S) (_unit : ‖n‖ = 1) (_through : ⟪q, n⟫_ℝ = ⟪o, n⟫_ℝ)
    (_slice : (S ∩ {y : E3 | ⟪y, n⟫_ℝ = ⟪q, n⟫_ℝ}).Countable)
    (_orth : ∀ y ∈ A.leaf q, ∀ v ∈ A.tangentPlane y, ⟪coordinateToEuclidean v, n⟫_ℝ = 0),
    ∃ m : E3, ‖m‖ = 1 ∧ ∀ y ∈ A.leaf x, ∀ v ∈ A.tangentPlane y, ⟪coordinateToEuclidean v, m⟫_ℝ = 0

private partial def listPerms {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (listPerms xs).flatMap fun p =>
      (List.range (p.length + 1)).map fun i => p.take i ++ [x] ++ p.drop i

open Lean Elab Command Meta in
run_cmd do
  let env ← getEnv
  for (proof, goal) in #[
      (`TwoAxisHelicoid.Paper.double_leaf_flat_of_closure_disjoint_S, ``expectedDoubleLeafDisjointFlat),
      (`TwoAxisHelicoid.Paper.BlowdownRegularAtlas.double_leaf_single_accumulation_affine_halfspace_planar, ``expectedAffineHalfspaceDoubleLeafPlanar),
      (`TwoAxisHelicoid.Paper.BlowdownRegularAtlas.physical_double_leaf_planar_if_flat_leaf_through_singular_center, ``expectedAffineFlatLeafDoubleBarrier)] do
    let some info := env.find? proof | throwError "TRACK_A2_DOUBLE_LEAF_STATEMENT_MISSING: {proof}"
    if info.isUnsafe then throwError "TRACK_A2_DOUBLE_LEAF_STATEMENT_UNSAFE: {proof}"
    let some expectedInfo := env.find? goal | throwError "TRACK_A2_DOUBLE_LEAF_EXPECTED_TYPE_MISSING: {goal}"
    if info.levelParams.length != expectedInfo.levelParams.length then
      throwError "TRACK_A2_DOUBLE_LEAF_STATEMENT_LEVEL_ARITY_MISMATCH: {proof}"
    if info.levelParams.length > 4 then
      throwError "TRACK_A2_DOUBLE_LEAF_STATEMENT_TOO_MANY_LEVELS: {proof}"
    let mut correct := false
    for lvls in listPerms (info.levelParams.map Level.param) do
      if ← liftTermElabM (Meta.isDefEq info.type (mkConst goal lvls)) then
        correct := true
        break
    unless correct do
      throwError "TRACK_A2_DOUBLE_LEAF_STATEMENT_WRONG_TYPE: {proof}"
    for ax in ← collectAxioms proof do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "TRACK_A2_DOUBLE_LEAF_STATEMENT_UNAPPROVED_AXIOM: {ax} in {proof}"
    logInfo m!"TRACK_A2_DOUBLE_LEAF_EXACT_STATEMENT_CHECKED: {proof}"
  logInfo "TRACK_A2_DOUBLE_LEAF_TYPES_CHECKED"
