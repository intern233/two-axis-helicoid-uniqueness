import TwoAxisHelicoid.TwoAxisBranch2HalfspaceRigidity
import Lean.Util.CollectAxioms
import Lean.Meta.Basic

/-! Independent exact-type and axiom checks (rigid universe-parameter bijection + `!isUnsafe`,
zero type-unchecked `extra` declarations) for Branch 2 halfspace and adjacent-slab rigidity
(`TwoAxisBranch2HalfspaceRigidity`). -/
set_option autoImplicit false
noncomputable section
open TwoAxisHelicoid TwoAxisHelicoid.Paper Complex Set Function Metric Filter Topology
open scoped Topology ContDiff Manifold RealInnerProductSpace

private def expectedLeafStaysStrictlyAboveFlatPlane : Prop :=
  ∀ (_cm : OneSidedEmbeddedMinimalDiskEstimate) (s : PaperSurface)
    {N : s.carrier → E3} (_hN_cont : Continuous N) (_hN_unit : ∀ q, ‖N q‖ = 1)
    (_hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (a : ℕ → ℝ) (_shrinks : Tendsto a atTop (𝓝 0))
    {l : Ultrafilter ℕ} (_hfiner : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (_blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (_regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (_hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (_outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {n : E3} {c : ℝ} (_hflat : IsFlatBlowdownPlane A n c)
    {x : E3} (_hx : x ∈ L \ S) (_hx_gt : c < ⟪x, n⟫),
    ∀ y ∈ A.leaf x, c < ⟪y, n⟫

private def expectedHorizontalUpperHalfspaceNoDoublePointOfMaxPlane : Prop :=
  ∀ (_cm : OneSidedEmbeddedMinimalDiskEstimate) (_cm2 : TwoNearSheetsCurvatureEstimate)
    (s : PaperSurface)
    (_horizontal : ∀ t : ℝ, (![t, 0, 0] : Fin 3 → ℝ) ∈ range s.position)
    (_vertical : ∀ t : ℝ, (![0, 0, t] : Fin 3 → ℝ) ∈ range s.position)
    {N : s.carrier → E3} (_hN_cont : Continuous N) (_hN_unit : ∀ q, ‖N q‖ = 1)
    (_hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (a : ℕ → ℝ) (_shrinks : Tendsto a atTop (𝓝 0))
    {l : Ultrafilter ℕ} (_hfiner : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (_blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (_regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (_hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (_outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {c₁ : ℝ} (_hc₁_pos : 0 < c₁) (_hflat₁ : IsFlatBlowdownPlane A e3 c₁)
    (_hmax : ∀ c : ℝ, c₁ < c → ¬IsFlatBlowdownPlane A e3 c)
    (_hS_below : ∀ y ∈ S, y 2 ≤ c₁),
    (∀ y ∈ L, c₁ < y 2 → ¬HasDoubleNormalSheets s N a l S L y) ∧
    (∀ x ∈ L, c₁ < x 2 →
      closure (A.leaf x) ∩ {z : E3 | c₁ < z 2} = A.leaf x ∩ {z : E3 | c₁ < z 2}) ∧
    (closure (A.leaf (coordinateToEuclidean ![0, 0, c₁ + 1])) ∩
      ({y : E3 | y 2 = c₁} \ {coordinateToEuclidean ![0, 0, c₁]})).Nonempty ∧
    (∀ x ∈ L, c₁ < x 2 → ∀ (r : ℝ) (u : ℝ → ℝ), Continuous u →
      (∀ θ, u (θ + 2 * Real.pi) = u θ) →
      (∀ θ, coordinateToEuclidean ![r * Real.cos θ, r * Real.sin θ, u θ] ∈ A.leaf x) →
      (∀ θ, (![0, 0, 1] : Fin 3 → ℝ) ∉ A.tangentPlane
        (coordinateToEuclidean ![r * Real.cos θ, r * Real.sin θ, u θ])) → False)

private def expectedHorizontalAdjacentSlabNoSingleBoundaryDoubleLeaf : Prop :=
  ∀ (_cm : OneSidedEmbeddedMinimalDiskEstimate) (s : PaperSurface)
    {N : s.carrier → E3} (_hN_cont : Continuous N) (_hN_unit : ∀ q, ‖N q‖ = 1)
    (_hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)
    (a : ℕ → ℝ) (_shrinks : Tendsto a atTop (𝓝 0))
    {l : Ultrafilter ℕ} (_hfiner : (l : Filter ℕ) ≤ atTop)
    {S L : Set E3} (A : BlowdownRegularAtlas s a l S L)
    (_blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ K : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        K < surfaceCurvatureScale (fun q => a n • s.position q) p)
    (_regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (_hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V)
    (_outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    {c₁ c₂ : ℝ} (_hflat₁ : IsFlatBlowdownPlane A e3 c₁) (_hflat₂ : IsFlatBlowdownPlane A e3 c₂)
    (_hadj : ∀ c : ℝ, c₁ < c → c < c₂ → ¬IsFlatBlowdownPlane A e3 c)
    {x o : E3} (_hx : x ∈ L \ S) (_hx_lo : c₁ < x 2) (_hx_hi : x 2 < c₂)
    (_hdouble : HasDoubleNormalSheets s N a l S L x)
    (_honly : closure (A.leaf x) ∩ S ⊆ {o})
    (_ho_bdy : o 2 = c₁ ∨ o 2 = c₂),
    False

private partial def listPerms {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (listPerms xs).flatMap fun p =>
      (List.range (p.length + 1)).map fun i => p.take i ++ [x] ++ p.drop i

open Lean Elab Command Meta in
run_cmd do
  let env ← getEnv
  for (proof, goal) in #[
      (`TwoAxisHelicoid.Paper.leaf_stays_strictly_above_flat_plane, ``expectedLeafStaysStrictlyAboveFlatPlane),
      (`TwoAxisHelicoid.Paper.horizontal_upper_halfspace_no_double_point_of_max_plane,
        ``expectedHorizontalUpperHalfspaceNoDoublePointOfMaxPlane),
      (`TwoAxisHelicoid.Paper.horizontal_adjacent_slab_no_single_boundary_double_leaf,
        ``expectedHorizontalAdjacentSlabNoSingleBoundaryDoubleLeaf)] do
    let some info := env.find? proof | throwError "BRANCH2_HALFSPACE_RIGIDITY_MISSING: {proof}"
    if info.isUnsafe then throwError "BRANCH2_HALFSPACE_RIGIDITY_UNSAFE: {proof}"
    let some expectedInfo := env.find? goal | throwError "BRANCH2_HALFSPACE_RIGIDITY_EXPECTED_MISSING: {goal}"
    if info.levelParams.length != expectedInfo.levelParams.length then
      throwError "BRANCH2_HALFSPACE_RIGIDITY_LEVEL_ARITY_MISMATCH: {proof}"
    if info.levelParams.length > 4 then
      throwError "BRANCH2_HALFSPACE_RIGIDITY_TOO_MANY_LEVELS: {proof}"
    let mut correct := false
    for lvls in listPerms (info.levelParams.map Level.param) do
      if ← liftTermElabM (Meta.isDefEq info.type (mkConst goal lvls)) then
        correct := true
        break
    unless correct do
      throwError "BRANCH2_HALFSPACE_RIGIDITY_WRONG_TYPE: {proof}"
    for ax in ← collectAxioms proof do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "BRANCH2_HALFSPACE_RIGIDITY_UNAPPROVED_AXIOM: {ax} in {proof}"
    logInfo m!"BRANCH2_HALFSPACE_RIGIDITY_EXACT_STATEMENT_CHECKED: {proof}"
  logInfo "BRANCH2_HALFSPACE_RIGIDITY_TYPES_CHECKED"
