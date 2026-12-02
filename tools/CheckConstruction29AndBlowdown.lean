import TwoAxisHelicoid.PaperConstruction29Part4Bridge
import TwoAxisHelicoid.PaperTwoAxisBlowdownStructure
import TwoAxisHelicoid.PaperBlowdownLaminationLeaves
import TwoAxisHelicoid.PaperOneSidedSlabBarrier
import TwoAxisHelicoid.PaperTwoAxisFoliationRigidity
import Lean.Util.CollectAxioms
import Lean.Meta.Basic

/-! Independent exact-type and axiom checks for the Construction-Theorem 2.9(2)+(3) => 2.9(4)
bridge and unconditional raw-surface / two-axis blowdown, lamination, one-sided slab barrier, and
complete punctured-plane foliation rigidity theorems. -/
set_option autoImplicit false
noncomputable section
open TwoAxisHelicoid TwoAxisHelicoid.Paper Complex Set Metric Filter Topology Module InnerProductSpace Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace

private def expectedC29Part4Bridge : Prop :=
  ∀ (s : PaperSurface) (_A : Construction29Parts23Model s.position),
    ∃ H : Set E3, IsHelicoid H ∧ DistTendsToZero s.image H

private def expectedBBOfParts23 : Prop :=
  (∀ s : PaperSurface, Nonempty (Construction29Parts23Model s.position)) →
    BernsteinBreinerAsymptoticHelicoid

private def expectedTheorem12OfParts23 : Prop :=
  Theorem12GivenAsymptoticHelicoids →
    (∀ s : PaperSurface, ContainsOrthogonalLines s.image →
      Nonempty (Construction29Parts23Model s.position)) →
    Theorem12

private def expectedTwoAxisBlowdownSymmetry : Prop :=
  ∀ (s : PaperSurface)
    (_horizontal : ∀ t : ℝ, (![t, 0, 0] : Fin 3 → ℝ) ∈ range s.position)
    (_vertical : ∀ t : ℝ, (![0, 0, t] : Fin 3 → ℝ) ∈ range s.position)
    (a : ℕ → ℝ) (_positive : ∀ n, 0 < a n) {S L : Set E3}
    (_blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ B : ℝ, ∀ᶠ n in atTop,
      ∃ q : s.carrier, a n • coordinateToEuclidean (s.position q) ∈ V ∧
        B < surfaceCurvatureScale (fun w => a n • s.position w) q)
    (_regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop,
      ∀ q : s.carrier, a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (_hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop,
      ∃ q : s.carrier, a n • coordinateToEuclidean (s.position q) ∈ V)
    (_outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop,
      ∀ q : s.carrier, a n • coordinateToEuclidean (s.position q) ∉ V),
    x1Axis ⊆ L ∧ x3Axis ⊆ L ∧
      (∀ x, halfTurnX_E3 x ∈ L ↔ x ∈ L) ∧
      (∀ x, halfTurnZ_E3 x ∈ L ↔ x ∈ L) ∧
      (∀ x, halfTurnY_E3 x ∈ L ↔ x ∈ L) ∧
      (∀ x, halfTurnX_E3 x ∈ S ↔ x ∈ S) ∧
      (∀ x, halfTurnZ_E3 x ∈ S ↔ x ∈ S) ∧
      (∀ x, halfTurnY_E3 x ∈ S ↔ x ∈ S)

private def expectedTwoAxisHelicoidAxis : Prop :=
  ∀ (s : PaperSurface)
    (_horizontal : ∀ t : ℝ, (![t, 0, 0] : Fin 3 → ℝ) ∈ range s.position)
    (_vertical : ∀ t : ℝ, (![0, 0, t] : Fin 3 → ℝ) ∈ range s.position)
    {H Z : Set E3}, IsHelicoidWithAxis H Z → DistTendsToZero s.image H →
    Z = x1Axis ∨ Z = x3Axis

private def expectedRawBlowdownRegularAtlas : Prop :=
  ∀ (s : PaperSurface) (a : ℕ → ℝ), (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) →
    ∃ (φ : ℕ → ℕ) (S L : Set E3) (l : Ultrafilter ℕ), StrictMono φ ∧ IsClosed S ∧ IsClosed L ∧
      (0 : E3) ∈ S ∧ S ⊆ L ∧ (l : Filter ℕ) ≤ atTop ∧
      (∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ B : ℝ, ∀ᶠ n in atTop, ∃ q : s.carrier,
        a (φ n) • coordinateToEuclidean (s.position q) ∈ V ∧
          B < surfaceCurvatureScale (fun w => a (φ n) • s.position w) q) ∧
      (∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
        a (φ n) • coordinateToEuclidean (s.position q) ∈ V →
          surfaceCurvatureScale (fun w => a (φ n) • s.position w) q ≤ B) ∧
      (∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∃ q : s.carrier,
        a (φ n) • coordinateToEuclidean (s.position q) ∈ V) ∧
      (∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
        a (φ n) • coordinateToEuclidean (s.position q) ∉ V) ∧
      Nonempty (BlowdownRegularAtlas s (a ∘ φ) l S L) ∧
      ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ c : E3, δ ≤ ‖c‖ → ∀ r : ℝ, r ≤ δ / 2 →
        ∀ p : s.carrier, a (φ n) • coordinateToEuclidean (s.position p) ∈ ball c r →
          Nonempty (connectedComponentIn
            ((fun q => a (φ n) • coordinateToEuclidean (s.position q)) ⁻¹' ball c r) p ≃ₜ
              complexUnitDisk)

private def expectedOneSidedEndMultigraphAlignment : Prop :=
  ∀ {δ : ℝ} {N : ℕ}, 0 < δ → 1 ≤ N →
    ∃ (Ω ε C lo hi : ℝ), 1 < Ω ∧ 0 < ε ∧ 1 ≤ C ∧ 0 < lo ∧ lo ≤ hi ∧ Ω * hi < 1 ∧
      ∀ s : PaperSurface, ∃ B : ℝ, 0 < B ∧
        ∀ (p : s.carrier) (r₀ : ℝ), 0 < r₀ →
          B + 5 * r₀ ≤ ‖coordinateToEuclidean (s.position p)‖ →
          2 * surfaceCurvatureScale s.position p ^ 2 = C ^ 2 / r₀ ^ 2 →
          (∀ q : s.carrier,
            dist (coordinateToEuclidean (s.position q)) (coordinateToEuclidean (s.position p)) ≤ r₀ →
            surfaceCurvatureScale s.position q ≤ 2 * surfaceCurvatureScale s.position p) →
          ∀ (n₀ : Fin 3 → ℝ) (h₀ : ℝ), n₀ ⬝ᵥ n₀ = 1 → 0 ≤ h₀ →
            (∀ q : s.carrier,
              dist (coordinateToEuclidean (s.position q)) (coordinateToEuclidean (s.position p)) < 5 * r₀ →
              0 ≤ n₀ ⬝ᵥ (s.position q - s.position p) + h₀) →
            ∃ (ρ : ℝ) (T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ))
              (Ψ : ℂ → s.carrier) (u : ℂ → ℝ) (α : ℝ),
              0 < ρ ∧ ρ < r₀ / Ω ∧ ρ ∈ Icc (lo * r₀) (hi * r₀) ∧
              AlmostFlatMultigraph (fun q => s.position q - s.position p)
                (surfaceCurvatureScale s.position) T Ψ u ρ (Ω * ρ) α N ε ∧
              InjOn Ψ (almostFlatLogRegion ρ (Ω * ρ) α N) ∧
              Real.sqrt (1 - (T.symm ![0, 0, 1] ⬝ᵥ n₀) ^ 2) ≤ δ + h₀ / (Ω * lo * r₀) ∧
              ∀ w ∈ almostFlatLogRegion ρ (Ω * ρ) α N,
                -h₀ ≤ n₀ ⬝ᵥ (s.position (Ψ w) - s.position p) ∧
                n₀ ⬝ᵥ (s.position (Ψ w) - s.position p) ≤
                  Real.exp w.re * (δ + h₀ / (Ω * lo * r₀)) + 4 * ρ + (δ / 2) * (Ω * ρ)

private def expectedConstantNormalDiscrete : Prop :=
  ∀ (s : PaperSurface)
    (_horizontal : ∀ t : ℝ, (![t, 0, 0] : Fin 3 → ℝ) ∈ range s.position)
    (_vertical : ∀ t : ℝ, (![0, 0, t] : Fin 3 → ℝ) ∈ range s.position)
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L)
    (_hLX : ∀ y, halfTurnX_E3 y ∈ L ↔ y ∈ L) (_hLZ : ∀ y, halfTurnZ_E3 y ∈ L ↔ y ∈ L)
    (_hSX : ∀ y, halfTurnX_E3 y ∈ S ↔ y ∈ S) (_hSZ : ∀ y, halfTurnZ_E3 y ∈ S ↔ y ∈ S)
    {x₀ : E3} (_hx₀ : x₀ ∈ L \ S) {n₀ : E3} (_hn₀ : ‖n₀‖ = 1)
    (_hconst : ∀ x ∈ L \ S, ∀ v ∈ A.tangentPlane x, ⟪coordinateToEuclidean v, n₀⟫ = 0),
    n₀ = e1 ∨ n₀ = -e1 ∨ n₀ = e2 ∨ n₀ = -e2 ∨ n₀ = e3 ∨ n₀ = -e3

private def expectedHorizontalFoliationRigidity : Prop :=
  ∀ (s : PaperSurface)
    (_horizontal : ∀ t : ℝ, (![t, 0, 0] : Fin 3 → ℝ) ∈ range s.position)
    (_vertical : ∀ t : ℝ, (![0, 0, t] : Fin 3 → ℝ) ∈ range s.position)
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) (_hfiner : (l : Filter ℕ) ≤ atTop)
    (_blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ B : ℝ, ∀ᶠ n in atTop,
      ∃ q : s.carrier, a n • coordinateToEuclidean (s.position q) ∈ V ∧
        B < surfaceCurvatureScale (fun w => a n • s.position w) q)
    (_regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (_hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop,
      ∃ q : s.carrier, a n • coordinateToEuclidean (s.position q) ∈ V)
    (_outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    (_hhoriz : ∀ x ∈ L \ S, ∀ v ∈ A.tangentPlane x, v 2 = 0)
    (_huniq : ∀ t : ℝ, ∀ x ∈ S, ∀ y ∈ S, x 2 = t → y 2 = t → x = y)
    (_hclosed_leaf : ∀ x ∈ L \ S, ∃ F : Set E3, IsClosed F ∧
      A.leaf x = F ∩ ({y : E3 | ⟪y, e3⟫ = ⟪x, e3⟫} \ S)),
    S = x3Axis ∧ ∀ x ∈ L \ x3Axis, A.leaf x = {y : E3 | y 2 = x 2} \ x3Axis

private def expectedX1FoliationRigidity : Prop :=
  ∀ (s : PaperSurface)
    (_horizontal : ∀ t : ℝ, (![t, 0, 0] : Fin 3 → ℝ) ∈ range s.position)
    (_vertical : ∀ t : ℝ, (![0, 0, t] : Fin 3 → ℝ) ∈ range s.position)
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) (_hfiner : (l : Filter ℕ) ≤ atTop)
    (_blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ B : ℝ, ∀ᶠ n in atTop,
      ∃ q : s.carrier, a n • coordinateToEuclidean (s.position q) ∈ V ∧
        B < surfaceCurvatureScale (fun w => a n • s.position w) q)
    (_regular : ∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B)
    (_hits : ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop,
      ∃ q : s.carrier, a n • coordinateToEuclidean (s.position q) ∈ V)
    (_outside : ∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V)
    (_hperp1 : ∀ x ∈ L \ S, ∀ v ∈ A.tangentPlane x, v 0 = 0)
    (_huniq : ∀ t : ℝ, ∀ x ∈ S, ∀ y ∈ S, x 0 = t → y 0 = t → x = y)
    (_hclosed_leaf : ∀ x ∈ L \ S, ∃ F : Set E3, IsClosed F ∧
      A.leaf x = F ∩ ({y : E3 | ⟪y, e1⟫ = ⟪x, e1⟫} \ S)),
    S = x1Axis ∧ ∀ x ∈ L \ x1Axis, A.leaf x = {y : E3 | y 0 = x 0} \ x1Axis

open Lean Elab Command Meta in
run_cmd do
  let env ← getEnv
  for (proof, goal) in #[
      (`TwoAxisHelicoid.Paper.paper_construction_2_9_part_4_of_parts_2_3, ``expectedC29Part4Bridge),
      (`TwoAxisHelicoid.Paper.bernstein_breiner_asymptotic_helicoid_of_parts_2_3, ``expectedBBOfParts23),
      (`TwoAxisHelicoid.Paper.theorem_1_2_of_two_axis_parts_2_3, ``expectedTheorem12OfParts23),
      (`TwoAxisHelicoid.Paper.paper_two_axis_blowdown_symmetry, ``expectedTwoAxisBlowdownSymmetry),
      (`TwoAxisHelicoid.Paper.two_axis_asymptotic_helicoid_axis_eq_x1_or_x3, ``expectedTwoAxisHelicoidAxis),
      (`TwoAxisHelicoid.Paper.paper_raw_blowdown_regular_atlas, ``expectedRawBlowdownRegularAtlas),
      (`TwoAxisHelicoid.Paper.paper_one_sided_end_multigraph_alignment, ``expectedOneSidedEndMultigraphAlignment),
      (`TwoAxisHelicoid.Paper.two_axis_blowdown_constant_normal_discrete, ``expectedConstantNormalDiscrete),
      (`TwoAxisHelicoid.Paper.two_axis_horizontal_foliation_complete_rigidity, ``expectedHorizontalFoliationRigidity),
      (`TwoAxisHelicoid.Paper.two_axis_x1_foliation_complete_rigidity, ``expectedX1FoliationRigidity)] do
    let some info := env.find? proof | throwError "C29_BLOWDOWN_STATEMENT_MISSING: {proof}"
    let some expectedInfo := env.find? goal | throwError "C29_BLOWDOWN_EXPECTED_TYPE_MISSING: {goal}"
    let correct ← liftTermElabM do
      let levels ← expectedInfo.levelParams.mapM (fun _ => mkFreshLevelMVar)
      Meta.isDefEq info.type (mkConst goal levels)
    unless correct do
      throwError "C29_BLOWDOWN_STATEMENT_WRONG_TYPE: {proof}"
    for ax in ← collectAxioms proof do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "C29_BLOWDOWN_STATEMENT_UNAPPROVED_AXIOM: {ax} in {proof}"
    logInfo m!"C29_BLOWDOWN_EXACT_STATEMENT_CHECKED: {proof}"
  for extra in #[
      `TwoAxisHelicoid.Paper.paper_has_positive_curvature,
      `TwoAxisHelicoid.Paper.paper_blowdown_singular_origin,
      `TwoAxisHelicoid.Paper.two_axis_asymptotic_helicoid_axis_not_x2Axis,
      `TwoAxisHelicoid.Paper.paper_coordinate_no_local_max,
      `TwoAxisHelicoid.Paper.paper_no_closed_coordinate_level_domain,
      `TwoAxisHelicoid.Paper.BlowdownRegularAtlas.local_minimal_graph_chart,
      `TwoAxisHelicoid.Paper.BlowdownRegularAtlas.leaf_eq_plane_sdiff_singular_of_closed,
      `TwoAxisHelicoid.Paper.almostFlatMultigraph_halfspace_tilt_bound,
      `TwoAxisHelicoid.Paper.two_axis_blowdown_halfTurn_equivariance,
      `TwoAxisHelicoid.Paper.two_axis_horizontal_foliation_forces_x3Axis_subset_S] do
    let some _ := env.find? extra | throwError "C29_BLOWDOWN_EXTRA_MISSING: {extra}"
    for ax in ← collectAxioms extra do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "C29_BLOWDOWN_EXTRA_UNAPPROVED_AXIOM: {ax} in {extra}"
    logInfo m!"C29_BLOWDOWN_EXTRA_AXIOMS_CHECKED: {extra}"
  logInfo "CONSTRUCTION29_BLOWDOWN_TYPES_CHECKED"
