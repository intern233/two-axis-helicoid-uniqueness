import TwoAxisHelicoid.TwoAxisPuncturedDiskCoverStability
import TwoAxisHelicoid.TwoAxisHalfTurnNormalAntisymmetry
import Lean.Util.CollectAxioms
import Lean.Meta.Basic

/-! Independent exact-type and axiom checks (with rigid universe-parameter bijection and
`!isUnsafe` checks; ZERO type-unchecked `extra` declarations) for Track A2 punctured-disk
exponential-cover stability, double-leaf punctured-plane immersion planarity, and global
half-turn normal antisymmetry & single-sheet loop exclusion. -/
set_option autoImplicit false
noncomputable section
open TwoAxisHelicoid TwoAxisHelicoid.Paper Complex Set Function Metric Filter Topology MeasureTheory InnerProductSpace Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace ENNReal

private def expectedPuncturedDiskCoverStability : Prop :=
  ∀ {r₀ : ℝ} (_hr₀ : 0 < r₀) {Q : ℂ → ℝ}
    (_hQ : ContinuousOn Q (ball (0 : ℂ) r₀))
    (_hstab : ∀ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ {w : ℂ | w.re < Real.log r₀} →
      0 ≤ ∫ w : ℂ, (fderiv ℝ ψ w 1) ^ 2 + (fderiv ℝ ψ w I) ^ 2 -
        Q (Complex.exp w) * ‖Complex.exp w‖ ^ 2 * (ψ w) ^ 2)
    {φ : ℂ → ℝ} (_hφ : ContDiff ℝ ∞ φ) (_hφ_c : HasCompactSupport φ)
    (_hφ_sub : tsupport φ ⊆ ball (0 : ℂ) r₀),
    0 ≤ ∫ z : ℂ, (fderiv ℝ φ z 1) ^ 2 + (fderiv ℝ φ z I) ^ 2 - Q z * (φ z) ^ 2

private def expectedDoubleLeafPuncturedPlanePlanar : Prop :=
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
    (_double : HasDoubleNormalSheets s N a l S L p.position),
    letI := A.intrinsicLeafTopology reg
    letI := A.intrinsicLeafChartedSpace reg
    letI := A.intrinsicLeaf_isManifold reg
    ∀ (Y : ℂ → Fin 3 → ℝ) (F : ℂ → IntrinsicBlowdownLeaf A x),
      (∀ z : ℂ,
        (∀ j, InnerProductSpace.HarmonicAt (fun w => Y w j) z) ∧
        ConformalCoordinateDerivatives Y z ∧ Injective (fderiv ℝ Y z)) →
      (∀ z : ℂ, z ≠ 0 →
        ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ F z ∧ IntrinsicBlowdownLeaf.cartesian A (F z) = Y z) →
      let N₀ := harmonicChartNormal Y 0
      N₀ ⬝ᵥ N₀ = 1 ∧ (∀ z : ℂ, harmonicChartNormal Y z = N₀) ∧ ∀ z : ℂ, N₀ ⬝ᵥ (Y z - Y 0) = 0

private def expectedHalfTurnNormalAnti : Prop :=
  ∀ (s : PaperSurface)
    (_horizontal : ∀ t : ℝ, (![t, 0, 0] : Fin 3 → ℝ) ∈ range s.position)
    (_vertical : ∀ t : ℝ, (![0, 0, t] : Fin 3 → ℝ) ∈ range s.position)
    {N : s.carrier → E3} (_hN_cont : Continuous N) (_hN_unit : ∀ q, ‖N q‖ = 1)
    (_hN_perp : ∀ q v, ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0),
    ∃ f g : s.carrier ≃ₜ s.carrier,
      (∀ q, s.position (f q) = halfTurnX (s.position q)) ∧
      (∀ q, s.position (g q) = halfTurnZ (s.position q)) ∧
      (∀ q, N (f q) = - halfTurnX_E3 (N q)) ∧
      (∀ q, N (g q) = - halfTurnZ_E3 (N q)) ∧
      (∀ q, (N (f q)) 0 = - (N q) 0) ∧
      (∀ q, (N (g q)) 2 = - (N q) 2)

private def expectedSingleSheetUniqueLimitNormal : Prop :=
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
    {x : E3} (_hx : x ∈ L \ S) (_hsingle : ¬HasDoubleNormalSheets s N a l S L x),
    ∃ (ρ₁ : ℝ) (n_loc : E3 → E3), 0 < ρ₁ ∧
      ContinuousOn n_loc (L ∩ ball x ρ₁) ∧
      (∀ y ∈ L ∩ ball x ρ₁, ‖n_loc y‖ = 1 ∧
        (∀ v ∈ A.tangentPlane y, ⟪coordinateToEuclidean v, n_loc y⟫ = 0) ∧
        ∀ p : ℕ → s.carrier,
          Tendsto (fun n => a n • coordinateToEuclidean (s.position (p n))) (l : Filter ℕ) (𝓝 y) →
          Tendsto (fun n => N (p n)) (l : Filter ℕ) (𝓝 (n_loc y)))

private def expectedSingleSheetNoClosedNonverticalLoop : Prop :=
  ∀ (s : PaperSurface)
    (_horizontal : ∀ t : ℝ, (![t, 0, 0] : Fin 3 → ℝ) ∈ range s.position)
    (_vertical : ∀ t : ℝ, (![0, 0, t] : Fin 3 → ℝ) ∈ range s.position)
    {N : s.carrier → E3} (_hN_cont : Continuous N) (_hN_unit : ∀ q, ‖N q‖ = 1)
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
    {x : E3} (_hx : x ∈ L \ S) (_hsingle : ¬HasDoubleNormalSheets s N a l S L x)
    {r : ℝ} {u : ℝ → ℝ} (_hu_cont : Continuous u) (_hu_per : ∀ θ, u (θ + 2 * Real.pi) = u θ)
    (_hγ_leaf : ∀ θ, coordinateToEuclidean ![r * Real.cos θ, r * Real.sin θ, u θ] ∈ A.leaf x)
    (_hnonvert : ∀ θ, (![0, 0, 1] : Fin 3 → ℝ) ∉ A.tangentPlane
      (coordinateToEuclidean ![r * Real.cos θ, r * Real.sin θ, u θ])),
    False

private partial def listPerms {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (listPerms xs).flatMap fun p =>
      (List.range (p.length + 1)).map fun i => p.take i ++ [x] ++ p.drop i

open Lean Elab Command Meta in
run_cmd do
  let env ← getEnv
  for (proof, goal) in #[
      (`TwoAxisHelicoid.Paper.punctured_disk_stability_of_exp_cover_stability, ``expectedPuncturedDiskCoverStability),
      (`TwoAxisHelicoid.Paper.BlowdownRegularAtlas.double_leaf_punctured_plane_immersion_planar, ``expectedDoubleLeafPuncturedPlanePlanar),
      (`TwoAxisHelicoid.Paper.paper_two_axis_halfTurn_normal_anti, ``expectedHalfTurnNormalAnti),
      (`TwoAxisHelicoid.Paper.single_sheet_unique_limit_normal_local, ``expectedSingleSheetUniqueLimitNormal),
      (`TwoAxisHelicoid.Paper.single_sheet_R3_invariant_no_closed_nonvertical_loop, ``expectedSingleSheetNoClosedNonverticalLoop)] do
    let some info := env.find? proof | throwError "TRACK_A2_COVER_HALFTURN_STATEMENT_MISSING: {proof}"
    if info.isUnsafe then throwError "TRACK_A2_COVER_HALFTURN_STATEMENT_UNSAFE: {proof}"
    let some expectedInfo := env.find? goal | throwError "TRACK_A2_COVER_HALFTURN_EXPECTED_TYPE_MISSING: {goal}"
    if info.levelParams.length != expectedInfo.levelParams.length then
      throwError "TRACK_A2_COVER_HALFTURN_STATEMENT_LEVEL_ARITY_MISMATCH: {proof}"
    if info.levelParams.length > 4 then
      throwError "TRACK_A2_COVER_HALFTURN_STATEMENT_TOO_MANY_LEVELS: {proof}"
    let mut correct := false
    for lvls in listPerms (info.levelParams.map Level.param) do
      if ← liftTermElabM (Meta.isDefEq info.type (mkConst goal lvls)) then
        correct := true
        break
    unless correct do
      throwError "TRACK_A2_COVER_HALFTURN_STATEMENT_WRONG_TYPE: {proof}"
    for ax in ← collectAxioms proof do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "TRACK_A2_COVER_HALFTURN_STATEMENT_UNAPPROVED_AXIOM: {ax} in {proof}"
    logInfo m!"TRACK_A2_COVER_HALFTURN_EXACT_STATEMENT_CHECKED: {proof}"
  logInfo "TRACK_A2_COVER_HALFTURN_TYPES_CHECKED"
