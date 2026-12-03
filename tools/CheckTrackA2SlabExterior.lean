import TwoAxisHelicoid.TwoAxisSlabExteriorRegularity
import TwoAxisHelicoid.TwoAxisSlabExteriorAndFlatClosure
import Lean.Util.CollectAxioms
import Lean.Meta.Basic

/-! Independent exact-type and axiom checks (rigid universe-parameter bijection + `!isUnsafe`,
zero type-unchecked `extra` declarations) for Track A2 two-plane slab-exterior regularity and
flat-plane slab closure (`TwoAxisSlabExteriorRegularity`, `TwoAxisSlabExteriorAndFlatClosure`). -/
set_option autoImplicit false
noncomputable section
open TwoAxisHelicoid TwoAxisHelicoid.Paper Complex Set Function Metric Filter Topology
  InnerProductSpace Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace

private def expectedHorizontalTwoPlanesExteriorRegular : Prop :=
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
      a n • coordinateToEuclidean (s.position q) ∉ V),
    ∃ M_slab : ℝ, 0 < M_slab ∧
      ∀ {c₁ c₂ : ℝ}, c₁ < c₂ → c₁ ≠ 0 → c₂ ≠ 0 →
        IsFlatBlowdownPlane A e3 c₁ → IsFlatBlowdownPlane A e3 c₂ →
        ∀ p : E3,
          let ρ := Real.sqrt (p 0 ^ 2 + p 1 ^ 2)
          M_slab * max |p 2 - c₁| |p 2 - c₂| < ρ →
          p ∉ S ∧
          ∃ δ > 0, ∀ᶠ n in (l : Filter ℕ), ∀ q : s.carrier,
            dist (a n • coordinateToEuclidean (s.position q)) p < δ →
            surfaceCurvatureScale (fun w => a n • s.position w) q ≤ 30 / ρ

private def expectedHorizontalSlabCylinderBound : Prop :=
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
      a n • coordinateToEuclidean (s.position q) ∉ V),
    ∃ M_slab : ℝ, 0 < M_slab ∧
      ∀ {c₁ c₂ : ℝ}, c₁ < c₂ → c₁ ≠ 0 → c₂ ≠ 0 →
        IsFlatBlowdownPlane A e3 c₁ → IsFlatBlowdownPlane A e3 c₂ →
        ∀ p ∈ S, c₁ ≤ p 2 → p 2 ≤ c₂ →
          Real.sqrt (p 0 ^ 2 + p 1 ^ 2) ≤ M_slab * (c₂ - c₁)

private def expectedOriginInSingularSet : Prop :=
  ∀ (s : PaperSurface)
    (_horizontal : ∀ t : ℝ, (![t, 0, 0] : Fin 3 → ℝ) ∈ range s.position)
    (_vertical : ∀ t : ℝ, (![0, 0, t] : Fin 3 → ℝ) ∈ range s.position)
    {a : ℕ → ℝ} (_ha_pos : ∀ n, 0 < a n) (_shrinks : Tendsto a atTop (𝓝 0))
    {S : Set E3}
    (_regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B),
    (0 : E3) ∈ S

private def expectedClosedRegularSlabMinMaxPlanes : Prop :=
  ∀ {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L)
    {F : Set E3} (_hF_ne : F.Nonempty) (_hF_sub : F ⊆ L \ S) (_hF_closed : IsClosed F)
    (_hF_sat : ∀ y ∈ F, A.leaf y ⊆ F)
    {n₀ : E3} (_hn₀ : ‖n₀‖ = 1) {c₁ c₂ : ℝ}
    (_hF_slab : ∀ y ∈ F, c₁ ≤ ⟪y, n₀⟫ ∧ ⟪y, n₀⟫ ≤ c₂),
    ∃ h₁ h₂ : ℝ, c₁ ≤ h₁ ∧ h₁ ≤ h₂ ∧ h₂ ≤ c₂ ∧
      IsFlatBlowdownPlane A n₀ h₁ ∧ {y : E3 | ⟪y, n₀⟫ = h₁} ⊆ F ∧
      IsFlatBlowdownPlane A n₀ h₂ ∧ {y : E3 | ⟪y, n₀⟫ = h₂} ⊆ F

private partial def listPerms {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (listPerms xs).flatMap fun p =>
      (List.range (p.length + 1)).map fun i => p.take i ++ [x] ++ p.drop i

open Lean Elab Command Meta in
run_cmd do
  let env ← getEnv
  for (proof, goal) in #[
      (`TwoAxisHelicoid.Paper.horizontal_two_planes_exterior_regular, ``expectedHorizontalTwoPlanesExteriorRegular),
      (`TwoAxisHelicoid.Paper.horizontal_slab_singular_cylinder_bound, ``expectedHorizontalSlabCylinderBound),
      (`TwoAxisHelicoid.Paper.origin_in_blowdown_singular_set, ``expectedOriginInSingularSet),
      (`TwoAxisHelicoid.Paper.closed_regular_subset_slab_contains_min_max_planes, ``expectedClosedRegularSlabMinMaxPlanes)] do
    let some info := env.find? proof | throwError "TRACK_A2_SLAB_EXTERIOR_MISSING: {proof}"
    if info.isUnsafe then throwError "TRACK_A2_SLAB_EXTERIOR_UNSAFE: {proof}"
    let some expectedInfo := env.find? goal | throwError "TRACK_A2_SLAB_EXTERIOR_EXPECTED_MISSING: {goal}"
    if info.levelParams.length != expectedInfo.levelParams.length then
      throwError "TRACK_A2_SLAB_EXTERIOR_LEVEL_ARITY_MISMATCH: {proof}"
    if info.levelParams.length > 4 then
      throwError "TRACK_A2_SLAB_EXTERIOR_TOO_MANY_LEVELS: {proof}"
    let mut correct := false
    for lvls in listPerms (info.levelParams.map Level.param) do
      if ← liftTermElabM (Meta.isDefEq info.type (mkConst goal lvls)) then
        correct := true
        break
    unless correct do
      throwError "TRACK_A2_SLAB_EXTERIOR_WRONG_TYPE: {proof}"
    for ax in ← collectAxioms proof do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "TRACK_A2_SLAB_EXTERIOR_UNAPPROVED_AXIOM: {ax} in {proof}"
    logInfo m!"TRACK_A2_SLAB_EXTERIOR_EXACT_STATEMENT_CHECKED: {proof}"
  logInfo "TRACK_A2_SLAB_EXTERIOR_TYPES_CHECKED"
