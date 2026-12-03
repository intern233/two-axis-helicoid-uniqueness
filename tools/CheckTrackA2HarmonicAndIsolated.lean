import TwoAxisHelicoid.PaperIsolatedDoubleLeafPlaneBarrier
import TwoAxisHelicoid.PaperNegativeHarmonicDiskForcesSingleSheet
import Lean.Util.CollectAxioms
import Lean.Meta.Basic

/-! Independent exact-type and axiom checks (rigid universe-parameter bijection + `!isUnsafe`,
zero type-unchecked `extra` declarations) for isolated-origin double-leaf plane barriers and
physical double-leaf stability on harmonic disks. -/
set_option autoImplicit false
noncomputable section
open TwoAxisHelicoid TwoAxisHelicoid.Paper Complex Set Function Metric Filter Topology
  MeasureTheory InnerProductSpace Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace

private def expectedIsolatedDoubleLeafInHalfspace : Prop :=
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
    (_comparison : ExactOrderedAreaJacobiComparison)
    (_origin : (0 : E3) ∈ S) (_isolated : closure (A.leaf x) ∩ S ⊆ {0})
    (T : E3 →L[ℝ] ℝ) (_unit : ‖T‖ ≤ 1)
    (_nonneg : ∀ q : IntrinsicBlowdownLeaf A x, 0 ≤ T q.position),
    ∃ c : ℝ, 0 ≤ c ∧ A.leaf x ⊆ {y | T y = c}

private def expectedIsolatedDoubleLeafOriginPlane : Prop :=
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
    (_comparison : ExactOrderedAreaJacobiComparison)
    (_origin : (0 : E3) ∈ S) (_isolated : closure (A.leaf x) ∩ S ⊆ {0})
    {q n : E3} (_regularQ : q ∈ L \ S) (_unit : ‖n‖ = 1) (_through : ⟪q, n⟫_ℝ = 0)
    (_slice : (S ∩ {y : E3 | ⟪y, n⟫_ℝ = ⟪q, n⟫_ℝ}).Countable)
    (_orth : ∀ y ∈ A.leaf q, ∀ v ∈ A.tangentPlane y, ⟪coordinateToEuclidean v, n⟫_ℝ = 0),
    ∃ m : E3, ‖m‖ = 1 ∧ ∀ y ∈ A.leaf x, ∀ v ∈ A.tangentPlane y, ⟪coordinateToEuclidean v, m⟫_ℝ = 0

private def expectedPhysicalDoubleLeafStableOnHarmonicDisk : Prop :=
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
    ∀ F : ℂ → IntrinsicBlowdownLeaf A x, ∀ Ω : Set ℂ, IsOpen Ω →
      (∀ z ∈ Ω, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ F z) →
      let Y := IntrinsicBlowdownLeaf.cartesian A ∘ F
      (∀ z ∈ Ω, (∀ j, HarmonicAt (fun w => Y w j) z) ∧ ConformalCoordinateDerivatives Y z ∧ Injective (fderiv ℝ Y z)) →
      ∀ r > 0, ∀ R > r, closedBall (0 : ℂ) R ⊆ Ω →
      ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 r →
        0 ≤ ∫ z, planeGradientSq φ z - jacobiPotentialDensity Y z * (φ z) ^ 2

private def expectedNegativeHarmonicDiskForcesSingleSheet : Prop :=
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
    {x : E3} (reg : x ∈ L \ S),
    letI := A.intrinsicLeafTopology reg
    letI := A.intrinsicLeafChartedSpace reg
    letI := A.intrinsicLeaf_isManifold reg
    ∀ F : ℂ → IntrinsicBlowdownLeaf A x, ∀ Ω : Set ℂ, IsOpen Ω →
      (∀ z ∈ Ω, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ F z) →
      let Y := IntrinsicBlowdownLeaf.cartesian A ∘ F
      (∀ z ∈ Ω, (∀ j, HarmonicAt (fun w => Y w j) z) ∧ ConformalCoordinateDerivatives Y z ∧ Injective (fderiv ℝ Y z)) →
      ∀ r > 0, ∀ R > r, closedBall (0 : ℂ) R ⊆ Ω →
      (∃ φ : ℂ → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ ball 0 r ∧
        (∫ z, planeGradientSq φ z - jacobiPotentialDensity Y z * (φ z) ^ 2) < 0) →
      ∀ y ∈ A.leaf x, ¬HasDoubleNormalSheets s N a l S L y

private partial def listPerms {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (listPerms xs).flatMap fun p =>
      (List.range (p.length + 1)).map fun i => p.take i ++ [x] ++ p.drop i

open Lean Elab Command Meta in
run_cmd do
  let env ← getEnv
  for (proof, goal) in #[
      (`TwoAxisHelicoid.Paper.BlowdownRegularAtlas.isolated_double_leaf_in_closed_halfspace, ``expectedIsolatedDoubleLeafInHalfspace),
      (`TwoAxisHelicoid.Paper.BlowdownRegularAtlas.isolated_double_leaf_planar_if_origin_plane_exists, ``expectedIsolatedDoubleLeafOriginPlane),
      (`TwoAxisHelicoid.Paper.BlowdownRegularAtlas.physical_double_leaf_stable_on_harmonic_disk, ``expectedPhysicalDoubleLeafStableOnHarmonicDisk),
      (`TwoAxisHelicoid.Paper.BlowdownRegularAtlas.negative_harmonic_disk_forces_single_sheet_leaf, ``expectedNegativeHarmonicDiskForcesSingleSheet)] do
    let some info := env.find? proof | throwError "TRACK_A2_HARMONIC_ISOLATED_MISSING: {proof}"
    if info.isUnsafe then throwError "TRACK_A2_HARMONIC_ISOLATED_UNSAFE: {proof}"
    let some expectedInfo := env.find? goal | throwError "TRACK_A2_HARMONIC_ISOLATED_EXPECTED_MISSING: {goal}"
    if info.levelParams.length != expectedInfo.levelParams.length then
      throwError "TRACK_A2_HARMONIC_ISOLATED_LEVEL_ARITY_MISMATCH: {proof}"
    if info.levelParams.length > 4 then
      throwError "TRACK_A2_HARMONIC_ISOLATED_TOO_MANY_LEVELS: {proof}"
    let mut correct := false
    for lvls in listPerms (info.levelParams.map Level.param) do
      if ← liftTermElabM (Meta.isDefEq info.type (mkConst goal lvls)) then
        correct := true
        break
    unless correct do
      throwError "TRACK_A2_HARMONIC_ISOLATED_WRONG_TYPE: {proof}"
    for ax in ← collectAxioms proof do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "TRACK_A2_HARMONIC_ISOLATED_UNAPPROVED_AXIOM: {ax} in {proof}"
    logInfo m!"TRACK_A2_HARMONIC_ISOLATED_EXACT_STATEMENT_CHECKED: {proof}"
  logInfo "TRACK_A2_HARMONIC_ISOLATED_TYPES_CHECKED"
