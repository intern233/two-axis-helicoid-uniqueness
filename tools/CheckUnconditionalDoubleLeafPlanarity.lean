import TwoAxisHelicoid.PaperUnconditionalGaussCapPlanarity
import Lean.Util.CollectAxioms
import Lean.Meta.Basic

/-! Independent exact-type and axiom checks (rigid universe-parameter bijection + `!isUnsafe`,
zero type-unchecked `extra` declarations) for unconditional double-leaf halfspace/origin-plane
barriers and Osserman/Bernstein Gauss-cap planarity
(`PaperUnconditionalHalfspaceDoubleLeafBarrier`, `PaperUnconditionalGaussCapPlanarity`). -/
set_option autoImplicit false
noncomputable section
open TwoAxisHelicoid TwoAxisHelicoid.Paper Complex Set Function Metric Filter Topology Matrix InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace

private def expectedSingleAccumulationDoubleLeafFlatOfHalfspace : Prop :=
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
    {o : E3} (_absent : o ∉ A.leaf x) (_only : closure (A.leaf x) ∩ S ⊆ {o})
    {n : E3} (_hn : ‖n‖ = 1) {c₀ : ℝ} (_hhalf : ∀ y ∈ A.leaf x, c₀ ≤ ⟪y, n⟫_ℝ),
    ∃ m : E3, ‖m‖ = 1 ∧ (∃ c : ℝ, ∀ y ∈ A.leaf x, ⟪y, m⟫_ℝ = c) ∧
      (∀ y ∈ A.leaf x, ∀ v ∈ A.tangentPlane y, ⟪coordinateToEuclidean v, m⟫_ℝ = 0)

private def expectedIsolatedDoubleLeafInClosedHalfspaceUnconditional : Prop :=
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
    {o : E3} (_absent : o ∉ A.leaf x) (_only : closure (A.leaf x) ∩ S ⊆ {o})
    (T : E3 →L[ℝ] ℝ) (_nonneg : ∀ q : IntrinsicBlowdownLeaf A x, 0 ≤ T q.position),
    ∃ c : ℝ, 0 ≤ c ∧ A.leaf x ⊆ {y | T y = c}

private def expectedIsolatedDoubleLeafPlanarIfOriginPlaneExistsUnconditional : Prop :=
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
    {o : E3} (_absent : o ∉ A.leaf x) (_only : closure (A.leaf x) ∩ S ⊆ {o})
    {q n : E3} (_regularQ : q ∈ L \ S) (_unit : ‖n‖ = 1) (_through : ⟪q, n⟫_ℝ = ⟪o, n⟫_ℝ)
    (_slice : (S ∩ {y : E3 | ⟪y, n⟫_ℝ = ⟪q, n⟫_ℝ}).Countable)
    (_orth : ∀ y ∈ A.leaf q, ∀ v ∈ A.tangentPlane y, ⟪coordinateToEuclidean v, n⟫_ℝ = 0),
    ∃ m : E3, ‖m‖ = 1 ∧ ∀ y ∈ A.leaf x, ∀ v ∈ A.tangentPlane y, ⟪coordinateToEuclidean v, m⟫_ℝ = 0

private def expectedIsolatedOriginOneOriginPlaneForcesFullDoublePlaneUnconditional : Prop :=
  ∀ (s : PaperSurface) (_horizontal : ∀ t : ℝ, (![t, 0, 0] : Fin 3 → ℝ) ∈ range s.position)
    (_vertical : ∀ t : ℝ, (![0, 0, t] : Fin 3 → ℝ) ∈ range s.position)
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} (_finer : (l : Filter ℕ) ≤ atTop)
    (_shrinks : Tendsto a atTop (𝓝 0)) {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (_origin : (0 : E3) ∈ S) (_iso : S ⊆ {0})
    (_regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ j in atTop, ∀ p : s.carrier,
      a j • coordinateToEuclidean (s.position p) ∈ V →
        surfaceCurvatureScale (fun q => a j • s.position q) p ≤ B)
    (_hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ j in atTop, ∃ p : s.carrier,
      a j • coordinateToEuclidean (s.position p) ∈ V)
    (_outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ j in atTop, ∀ p : s.carrier,
      a j • coordinateToEuclidean (s.position p) ∉ V)
    (N : s.carrier → E3) (_nc : Continuous N) (_unit : ∀ q, ‖N q‖ = 1)
    (_orth : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫_ℝ = 0)
    {q n₀ : E3} (_regularQ : q ∈ L \ S) (_hn₀ : ‖n₀‖ = 1) (_through : ⟪q, n₀⟫_ℝ = 0)
    (_orthQ : ∀ y ∈ A.leaf q, ∀ v ∈ A.tangentPlane y, ⟪coordinateToEuclidean v, n₀⟫_ℝ = 0),
    ∃ n : E3, ‖n‖ = 1 ∧
      (∀ y, HasDoubleNormalSheets s N a l S L y → A.leaf y = {z : E3 | ⟪z, n⟫_ℝ = ⟪y, n⟫_ℝ} \ S) ∧
      ∀ y : E3, ⟪y, n⟫_ℝ = 0 → y ∉ S → HasDoubleNormalSheets s N a l S L y

private def expectedSingleAccumulationDoubleLeafPlanarOfGaussOmitsCap : Prop :=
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
    {x : E3} (reg : x ∈ L \ S) (p : IntrinsicBlowdownLeaf A x)
    (_double : HasDoubleNormalSheets s N a l S L p.position)
    {o : E3} (_absent : o ∉ A.leaf x) (_only : closure (A.leaf x) ∩ S ⊆ {o})
    {m : Fin 3 → ℝ} (_hm_unit : m ⬝ᵥ m = 1) {ε : ℝ} (_hε : 0 < ε)
    (_homit : ∀ q : LeafOrientedComponent A reg, q.1.normal ⬝ᵥ m ≤ 1 - ε),
    ∃ m₀ : E3, ‖m₀‖ = 1 ∧ (∃ c : ℝ, ∀ y ∈ A.leaf x, ⟪y, m₀⟫_ℝ = c) ∧
      (∀ y ∈ A.leaf x, ∀ v ∈ A.tangentPlane y, ⟪coordinateToEuclidean v, m₀⟫_ℝ = 0)

private def expectedSingleAccumulationDoubleLeafPlanarOfGaussInHemisphere : Prop :=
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
    {x : E3} (reg : x ∈ L \ S) (p : IntrinsicBlowdownLeaf A x)
    (_double : HasDoubleNormalSheets s N a l S L p.position)
    {o : E3} (_absent : o ∉ A.leaf x) (_only : closure (A.leaf x) ∩ S ⊆ {o})
    {m : Fin 3 → ℝ} (_hm_unit : m ⬝ᵥ m = 1)
    (_hhemi : ∀ q : LeafOrientedComponent A reg, 0 ≤ q.1.normal ⬝ᵥ m),
    ∃ m₀ : E3, ‖m₀‖ = 1 ∧ (∃ c : ℝ, ∀ y ∈ A.leaf x, ⟪y, m₀⟫_ℝ = c) ∧
      (∀ y ∈ A.leaf x, ∀ v ∈ A.tangentPlane y, ⟪coordinateToEuclidean v, m₀⟫_ℝ = 0)

private partial def listPerms {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (listPerms xs).flatMap fun p =>
      (List.range (p.length + 1)).map fun i => p.take i ++ [x] ++ p.drop i

open Lean Elab Command Meta in
run_cmd do
  let env ← getEnv
  for (proof, goal) in #[
      (`TwoAxisHelicoid.Paper.BlowdownRegularAtlas.single_accumulation_double_leaf_flat_of_halfspace,
        ``expectedSingleAccumulationDoubleLeafFlatOfHalfspace),
      (`TwoAxisHelicoid.Paper.BlowdownRegularAtlas.isolated_double_leaf_in_closed_halfspace_unconditional,
        ``expectedIsolatedDoubleLeafInClosedHalfspaceUnconditional),
      (`TwoAxisHelicoid.Paper.BlowdownRegularAtlas.isolated_double_leaf_planar_if_origin_plane_exists_unconditional,
        ``expectedIsolatedDoubleLeafPlanarIfOriginPlaneExistsUnconditional),
      (`TwoAxisHelicoid.Paper.isolated_origin_one_origin_plane_forces_full_double_plane_unconditional,
        ``expectedIsolatedOriginOneOriginPlaneForcesFullDoublePlaneUnconditional),
      (`TwoAxisHelicoid.Paper.BlowdownRegularAtlas.single_accumulation_double_leaf_planar_of_gauss_omits_cap,
        ``expectedSingleAccumulationDoubleLeafPlanarOfGaussOmitsCap),
      (`TwoAxisHelicoid.Paper.BlowdownRegularAtlas.single_accumulation_double_leaf_planar_of_gauss_in_hemisphere,
        ``expectedSingleAccumulationDoubleLeafPlanarOfGaussInHemisphere)] do
    let some info := env.find? proof | throwError "UNCONDITIONAL_DOUBLE_LEAF_PLANARITY_MISSING: {proof}"
    if info.isUnsafe then throwError "UNCONDITIONAL_DOUBLE_LEAF_PLANARITY_UNSAFE: {proof}"
    let some expectedInfo := env.find? goal | throwError "UNCONDITIONAL_DOUBLE_LEAF_PLANARITY_EXPECTED_MISSING: {goal}"
    if info.levelParams.length != expectedInfo.levelParams.length then
      throwError "UNCONDITIONAL_DOUBLE_LEAF_PLANARITY_LEVEL_ARITY_MISMATCH: {proof}"
    if info.levelParams.length > 4 then
      throwError "UNCONDITIONAL_DOUBLE_LEAF_PLANARITY_TOO_MANY_LEVELS: {proof}"
    let mut correct := false
    for lvls in listPerms (info.levelParams.map Level.param) do
      if ← liftTermElabM (Meta.isDefEq info.type (mkConst goal lvls)) then
        correct := true
        break
    unless correct do
      throwError "UNCONDITIONAL_DOUBLE_LEAF_PLANARITY_WRONG_TYPE: {proof}"
    for ax in ← collectAxioms proof do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "UNCONDITIONAL_DOUBLE_LEAF_PLANARITY_UNAPPROVED_AXIOM: {ax} in {proof}"
    logInfo m!"UNCONDITIONAL_DOUBLE_LEAF_PLANARITY_EXACT_STATEMENT_CHECKED: {proof}"
  logInfo "UNCONDITIONAL_DOUBLE_LEAF_PLANARITY_TYPES_CHECKED"
