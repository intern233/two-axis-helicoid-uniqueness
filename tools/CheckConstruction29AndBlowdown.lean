import TwoAxisHelicoid.PaperConstruction29Part4Bridge
import TwoAxisHelicoid.PaperTwoAxisBlowdownStructure
import TwoAxisHelicoid.PaperBlowdownLaminationLeaves
import TwoAxisHelicoid.PaperOneSidedSlabBarrier
import TwoAxisHelicoid.PaperTwoAxisFoliationRigidity
import TwoAxisHelicoid.PaperGeometricSpinRefinements
import Lean.Util.CollectAxioms
import Lean.Meta.Basic

/-! Independent exact-type and axiom checks (with rigid universe-parameter bijection and
`!isUnsafe` checks; ZERO type-unchecked `extra` declarations) for the Construction-Theorem
2.9(2)+(3) => 2.9(4) bridge, unconditional raw-surface / two-axis blowdown, lamination,
one-sided slab barrier, complete punctured-plane foliation rigidity, and geometric/small-parameter
refinements (`PaperGeometricSpinRefinements`). -/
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

private def expectedHasPositiveCurvature : Prop :=
  ∀ s : PaperSurface, ∃ p : s.carrier, 0 < surfaceCurvatureScale s.position p

private def expectedBlowdownSingularOrigin : Prop :=
  ∀ (s : PaperSurface) (a : ℕ → ℝ), (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) →
    ∀ {S : Set E3},
      (∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ K : ℝ, ∀ᶠ n in atTop,
        ∀ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V →
          surfaceCurvatureScale (fun q => a n • s.position q) p ≤ K) →
      (0 : E3) ∈ S

private def expectedAxisNotX2 : Prop :=
  ∀ (s : PaperSurface)
    (_horizontal : ∀ t : ℝ, (![t, 0, 0] : Fin 3 → ℝ) ∈ range s.position)
    (_vertical : ∀ t : ℝ, (![0, 0, t] : Fin 3 → ℝ) ∈ range s.position)
    {H Z : Set E3}, IsHelicoidWithAxis H Z → DistTendsToZero s.image H → Z ≠ x2Axis

private def expectedCoordinateNoLocalMax : Prop :=
  ∀ (s : PaperSurface) (j : Fin 3) (p₀ : s.carrier),
    ¬ IsLocalMax (fun p => s.position p j) p₀

private def expectedNoClosedCoordinateLevelDomain : Prop :=
  ∀ (s : PaperSurface) (j : Fin 3) (c : ℝ) {U : Set s.carrier},
    IsOpen U → IsCompact (closure U) → U.Nonempty →
    (∀ q ∈ frontier U, s.position q j = c) → False

private def expectedLocalMinimalGraphChart : Prop :=
  ∀ {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) {x : E3} (hx : x ∈ L \ S),
    let P := A.patches x hx
    ∃ (π : (Fin 3 → ℝ) →L[ℝ] ℂ) (U W : Set ℂ) (g : ℂ → Fin 3 → ℝ),
      IsOpen U ∧ IsOpen W ∧ (0 : ℂ) ∈ U ∧ U ⊆ ball (0 : ℂ) (1 / 4096) ∧
      π (P.position 0) ∈ W ∧ InjOn P.position U ∧ InjOn g W ∧
      ContDiffOn ℝ 2 g W ∧ P.position '' U = g '' W ∧
      (∀ w ∈ W, π (g w) = w) ∧
      (∀ z ∈ U, coordinateToEuclidean (P.position z) ∈ L \ S ∧
        coordinateMeanCurvature P.position z = 0)

private def expectedLeafEqPlaneSdiffSingular : Prop :=
  ∀ {s : PaperSurface} {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L) {x : E3} (_hx : x ∈ L \ S) {n₀ : E3}, ‖n₀‖ = 1 →
    (∀ y ∈ A.leaf x, ∀ v ∈ A.tangentPlane y, ⟪coordinateToEuclidean v, n₀⟫ = 0) →
    IsPreconnected ({y : E3 | ⟪y, n₀⟫ = ⟪x, n₀⟫} \ S) →
    (∃ F : Set E3, IsClosed F ∧ A.leaf x = F ∩ ({y : E3 | ⟪y, n₀⟫ = ⟪x, n₀⟫} \ S)) →
    A.leaf x = {y : E3 | ⟪y, n₀⟫ = ⟪x, n₀⟫} \ S

private def expectedHalfspaceTiltBound : Prop :=
  ∀ {P : Type*} [TopologicalSpace P]
    {X : P → Fin 3 → ℝ} {κ : P → ℝ} {T : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}
    {Ψ : ℂ → P} {u : ℂ → ℝ} {ρ₁ ρ₂ α : ℝ} {N : ℕ} {ε : ℝ},
    0 < ρ₁ → ρ₁ < ρ₂ → 1 ≤ N → 0 ≤ ε →
    AlmostFlatMultigraph X κ T Ψ u ρ₁ ρ₂ α N ε →
    ∀ {n₀ : Fin 3 → ℝ}, n₀ ⬝ᵥ n₀ = 1 → ∀ {h₀ : ℝ},
    (∀ w ∈ almostFlatLogRegion ρ₁ ρ₂ α N, 0 ≤ n₀ ⬝ᵥ X (Ψ w) + h₀) →
    ∀ {w₀ : ℂ}, w₀ ∈ almostFlatLogRegion ρ₁ ρ₂ α N →
    Real.sqrt (1 - (T.symm ![0, 0, 1] ⬝ᵥ n₀) ^ 2) ≤
      (|u w₀| + h₀) / ρ₂ + ε * (1 + 2 * Real.pi * N)

private def expectedHalfTurnEquivariance : Prop :=
  ∀ (s : PaperSurface)
    (_horizontal : ∀ t : ℝ, (![t, 0, 0] : Fin 3 → ℝ) ∈ range s.position)
    (_vertical : ∀ t : ℝ, (![0, 0, t] : Fin 3 → ℝ) ∈ range s.position)
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L),
    (∀ y, halfTurnX_E3 y ∈ L ↔ y ∈ L) → (∀ y, halfTurnZ_E3 y ∈ L ↔ y ∈ L) →
    (∀ y, halfTurnX_E3 y ∈ S ↔ y ∈ S) → (∀ y, halfTurnZ_E3 y ∈ S ↔ y ∈ S) →
    (∀ x ∈ L \ S, A.tangentPlane (halfTurnX_E3 x) =
        Submodule.map halfTurnX_linEquiv.toLinearMap (A.tangentPlane x)) ∧
    (∀ x ∈ L \ S, A.tangentPlane (halfTurnZ_E3 x) =
        Submodule.map halfTurnZ_linEquiv.toLinearMap (A.tangentPlane x)) ∧
    (∀ x : E3, halfTurnX_E3 '' A.leaf x = A.leaf (halfTurnX_E3 x)) ∧
    (∀ x : E3, halfTurnZ_E3 '' A.leaf x = A.leaf (halfTurnZ_E3 x))

private def expectedHorizontalFoliationForcesX3S : Prop :=
  ∀ (s : PaperSurface)
    (_vertical : ∀ t : ℝ, (![0, 0, t] : Fin 3 → ℝ) ∈ range s.position)
    {a : ℕ → ℝ} {l : Ultrafilter ℕ} {S L : Set E3}
    (A : BlowdownRegularAtlas s a l S L), (l : Filter ℕ) ≤ atTop →
    (∀ x ∉ S, ∃ V ∈ 𝓝 x, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∈ V →
        surfaceCurvatureScale (fun w => a n • s.position w) q ≤ B) →
    (∀ x ∉ L, ∃ V ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ q : s.carrier,
      a n • coordinateToEuclidean (s.position q) ∉ V) →
    x3Axis ⊆ L →
    (∀ x ∈ L \ S, ∀ v ∈ A.tangentPlane x, v 2 = 0) →
    x3Axis ⊆ S

private def expectedNoCompactBoundarylessMinimal : Prop :=
  ∀ {M : Type*} [TopologicalSpace M] [CompactSpace M] [Nonempty M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ, ℂ) 2 M]
    (X : M → Fin 3 → ℝ),
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 3 → ℝ) 2 X →
    (∀ p, Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 3 → ℝ) X p)) →
    (∀ p, coordinateMeanCurvature (X ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p) = 0) →
    False

private def expectedInfDistSimilarityEq : Prop :=
  ∀ {c : ℝ}, 0 < c → ∀ (U : E3 ≃ᵢ E3) (x : E3) (H : Set E3),
    infDist (c • U x) ((fun y => c • U y) '' H) = c * infDist x H

private def expectedLemma105Part2Full : Prop :=
  ∀ {t : ℝ}, 0 < t → t ≤ 1 / 4 →
    smallVerticalUpper t ∈ Ioo (1 / 2 : ℝ) 1 ∧
    jacobiRealE (-(leftNome t) ^ 2) (leftNome t / 2) < -(leftNome t) ∧
    (thetaG t (smallVerticalUpper t)).re < 0

private partial def listPerms {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (listPerms xs).flatMap fun p =>
      (List.range (p.length + 1)).map fun i => p.take i ++ [x] ++ p.drop i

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
      (`TwoAxisHelicoid.Paper.two_axis_x1_foliation_complete_rigidity, ``expectedX1FoliationRigidity),
      (`TwoAxisHelicoid.Paper.paper_has_positive_curvature, ``expectedHasPositiveCurvature),
      (`TwoAxisHelicoid.Paper.paper_blowdown_singular_origin, ``expectedBlowdownSingularOrigin),
      (`TwoAxisHelicoid.Paper.two_axis_asymptotic_helicoid_axis_not_x2Axis, ``expectedAxisNotX2),
      (`TwoAxisHelicoid.Paper.paper_coordinate_no_local_max, ``expectedCoordinateNoLocalMax),
      (`TwoAxisHelicoid.Paper.paper_no_closed_coordinate_level_domain, ``expectedNoClosedCoordinateLevelDomain),
      (`TwoAxisHelicoid.Paper.BlowdownRegularAtlas.local_minimal_graph_chart, ``expectedLocalMinimalGraphChart),
      (`TwoAxisHelicoid.Paper.BlowdownRegularAtlas.leaf_eq_plane_sdiff_singular_of_closed, ``expectedLeafEqPlaneSdiffSingular),
      (`TwoAxisHelicoid.Paper.almostFlatMultigraph_halfspace_tilt_bound, ``expectedHalfspaceTiltBound),
      (`TwoAxisHelicoid.Paper.two_axis_blowdown_halfTurn_equivariance, ``expectedHalfTurnEquivariance),
      (`TwoAxisHelicoid.Paper.two_axis_horizontal_foliation_forces_x3Axis_subset_S, ``expectedHorizontalFoliationForcesX3S),
      (`TwoAxisHelicoid.Paper.no_compact_boundaryless_minimal_surface, ``expectedNoCompactBoundarylessMinimal),
      (`TwoAxisHelicoid.Paper.infDist_similarity_eq, ``expectedInfDistSimilarityEq),
      (`TwoAxisHelicoid.Paper.paper_lemma_10_5_part_2_full, ``expectedLemma105Part2Full)] do
    let some info := env.find? proof | throwError "C29_BLOWDOWN_STATEMENT_MISSING: {proof}"
    if info.isUnsafe then throwError "C29_BLOWDOWN_STATEMENT_UNSAFE: {proof}"
    let some expectedInfo := env.find? goal | throwError "C29_BLOWDOWN_EXPECTED_TYPE_MISSING: {goal}"
    if info.levelParams.length != expectedInfo.levelParams.length then
      throwError "C29_BLOWDOWN_STATEMENT_LEVEL_ARITY_MISMATCH: {proof}"
    if info.levelParams.length > 4 then
      throwError "C29_BLOWDOWN_STATEMENT_TOO_MANY_LEVELS: {proof}"
    let mut correct := false
    for lvls in listPerms (info.levelParams.map Level.param) do
      if ← liftTermElabM (Meta.isDefEq info.type (mkConst goal lvls)) then
        correct := true
        break
    unless correct do
      throwError "C29_BLOWDOWN_STATEMENT_WRONG_TYPE: {proof}"
    for ax in ← collectAxioms proof do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "C29_BLOWDOWN_STATEMENT_UNAPPROVED_AXIOM: {ax} in {proof}"
    logInfo m!"C29_BLOWDOWN_EXACT_STATEMENT_CHECKED: {proof}"
  logInfo "CONSTRUCTION29_BLOWDOWN_TYPES_CHECKED"
