import TwoAxisHelicoid.PaperSection8SpinWeierstrass
import TwoAxisHelicoid.PaperInducedSpinSimilarity
import Lean.Util.CollectAxioms
import Lean.Meta.Basic

/-! Independent exact-type and axiom checks for Section 8 spin-structure, Weierstrass-spinor,
universal-winding, Arf-parity, and similarity-invariance theorems (zero `TraceData` closure). -/
set_option autoImplicit false
noncomputable section
open TwoAxisHelicoid TwoAxisHelicoid.Paper Complex Set Filter Topology Bundle
open scoped Topology ContDiff Manifold Bundle RealInnerProductSpace
universe u v

private def expectedDef81Part6Unique : Prop :=
  ∀ {Y : Type u} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    {X : Y → Fin 3 → ℝ} (hX : IsConformalSurfaceImmersion X)
    (F : Y → Type v)
    [∀ b, TopologicalSpace (F b)] [∀ b, AddCommGroup (F b)] [∀ b, Module ℂ (F b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ F)] [FiberBundle ℂ F] [VectorBundle ℂ ℂ F]
    [∀ b, Module ℝ (F b)] [VectorBundle ℝ ℂ F] [ContMDiffVectorBundle ∞ ℂ F 𝓘(ℝ,ℂ)]
    (ν : Bundle.TotalSpace ℂ F → SurfaceCotangentTotal (Y := Y))
    (_hν : IsSurfaceSpinSquare F ν)
    (T : Fin 2 → ∀ b, F b),
    (∀ i, ContMDiff 𝓘(ℝ,ℂ) (𝓘(ℝ,ℂ).prod 𝓘(ℝ,ℂ)) ∞
      (fun b => (⟨b, T i b⟩ : Bundle.TotalSpace ℂ F))) →
    (∀ b, cotangentPairForm F (spinSquareFiber ν) b (fun i => T i b) = surfacePartialX X b) →
    SurfaceSpinIsomorphic (InducedSpinFiber X hX) F (inducedSpinSquare X hX) ν

private def expectedGenusOneArfSign : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    (hY : IsCompactGenusOne Y)
    (E : Y → Type u)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := Y))
    (hμ : IsSurfaceSpinSquare E μ),
    genusOneSpinArf hY E μ hμ = 1 ∨ genusOneSpinArf hY E μ hμ = -1

private def expectedLemma82Part7 : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    (hY : IsCompactGenusOne Y)
    (E : Y → Type u)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := Y))
    (hμ : IsSurfaceSpinSquare E μ)
    (B : Module.Basis (Fin 2) (ZMod 2) (geometricSingularH1 Y)),
    genusOneSpinArf hY E μ hμ = -1 ↔
      genusOneSpinQuadratic hY E μ hμ (B 0) = 1 ∧
      genusOneSpinQuadratic hY E μ hμ (B 1) = 1

private def expectedLemma82Part5PuncturedIntrinsic : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    {Y₁ : Type} [TopologicalSpace Y₁] [T2Space Y₁] [CompactSpace Y₁]
    [ChartedSpace ℂ Y₁] [IsManifold 𝓘(ℂ) ω Y₁]
    (hY₁ : IsCompactGenusOne Y₁) (hY : IsCompactGenusOne Y)
    (y₁ : Y₁) (y₀ : Y)
    (F₀ : (puncturedOpen y₁) ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ (puncturedOpen y₀))
    (E : (puncturedOpen y₀) → Type u)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := puncturedOpen y₀))
    (hμ : IsSurfaceSpinSquare E μ)
    (c : geometricSingularH1 (puncturedOpen y₁)),
    let hμ' := paper_definition_8_1_part_2 F₀ E μ hμ
    puncturedGenusOneSpinQuadratic hY₁ y₁
      (BiholomorphicSpinPullbackFiber F₀ E) (surfaceSpinPullbackTotal F₀ E μ) hμ' c =
    puncturedGenusOneSpinQuadratic hY y₀ E μ hμ
      (geometricHomeomorphSingularH1Equiv F₀.toHomeomorph c)

private def expectedLemma83Part3Geometric : Prop :=
  ∀ {Y : Type u} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    [PreconnectedSpace Y]
    (X : Y → Fin 3 → ℝ) (hX : IsConformalSurfaceImmersion X),
    IsMinimalSurfaceMap X →
    (¬ ∃ a : ℝ, ∀ b : Y, X b 2 = a) →
    ∀ (N : Y → E3), (∀ b : Y, ‖N b‖ = 1) →
    IsImmersionComplexStructure (coordinateToEuclidean ∘ X) N ‹ChartedSpace ℂ Y› →
    ∃ fb : FiberBundle ℂ (InducedSpinFiber X hX),
      ∃ vb : (letI := fb; VectorBundle ℂ ℂ (InducedSpinFiber X hX)),
      ∃ _ha : (letI := fb; letI := vb; ContMDiffVectorBundle ω ℂ (InducedSpinFiber X hX) 𝓘(ℂ)),
        (letI := fb; ContMDiff (𝓘(ℂ).prod 𝓘(ℂ)) (𝓘(ℂ).prod 𝓘(ℂ, ℂ →L[ℂ] ℂ)) ω
          (inducedSpinSquare X hX)) ∧
        ContMDiffBetweenBundleAtlases (InducedSpinFiber X hX) (InducedSpinFiber X hX) 𝓘(ℝ,ℂ)
          (inducedSpinBundleCore X hX).fiberBundle fb ∞ id ∧
        ContMDiffBetweenBundleAtlases (InducedSpinFiber X hX) (InducedSpinFiber X hX) 𝓘(ℝ,ℂ)
          fb (inducedSpinBundleCore X hX).fiberBundle ∞ id ∧
        (letI := fb; ContMDiff 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω
          (fun b => (⟨b, inducedSpinSection X hX 1 b⟩ :
            Bundle.TotalSpace ℂ (InducedSpinFiber X hX)))) ∧
        inducedSpinSection X hX 1 ≠ 0 ∧
        (∀ b : Y, inducedSpinSquareFiber X hX b (inducedSpinSection X hX 1 b) =
          (-1 / 2 : ℂ) • (surfacePartialX X b 0 + I • surfacePartialX X b 1)) ∧
        (∀ (q b : Y), b ∈ (chartAt ℂ q).source → N b ≠ e3 → ∀ v : ℂ,
          (inducedSpinSquareFiber X hX b (inducedSpinSection X hX 1 b))
            ((trivializationAt ℂ (TangentSpace 𝓘(ℂ)) q).symmL ℂ b v) =
          stereoGauss (N b) *
            paperHeightDifferentialAmbient (N b)
              (fderiv ℝ (coordinateToEuclidean ∘ X ∘ (chartAt ℂ q).symm) (chartAt ℂ q b) v) / 4)

private def expectedLemma83Part4InducedGeometric : Prop :=
  ∀ {Y : Type u} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    [PreconnectedSpace Y] [T2Space Y]
    (X : Y → Fin 3 → ℝ) (hX : IsConformalSurfaceImmersion X),
    IsMinimalSurfaceMap X →
    (¬ ∃ a : ℝ, ∀ b : Y, X b 2 = a) →
    ∀ (N : Y → E3), (∀ b : Y, ‖N b‖ = 1) →
    IsImmersionComplexStructure (coordinateToEuclidean ∘ X) N ‹ChartedSpace ℂ Y› →
    ∀ (E : Y → Type v)
      [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
      [TopologicalSpace (Bundle.TotalSpace ℂ E)] [fbE : FiberBundle ℂ E]
      [vbE : VectorBundle ℂ ℂ E] [∀ b, Module ℝ (E b)]
      [vrE : VectorBundle ℝ ℂ E] [hsE : ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
      (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := Y)),
      IsSurfaceSpinSquare E μ →
      ∀ (fbE' : FiberBundle ℂ E) (vbE' : letI := fbE'; VectorBundle ℂ ℂ E)
        (haE' : letI := fbE'; letI := vbE'; ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)),
        (letI := fbE'; ∀ (S : ∀ y, E y) (q : Y),
          (∀ᶠ y in 𝓝 q, ContinuousAt (fun b => (⟨b, S b⟩ : Bundle.TotalSpace ℂ E)) y) →
          (ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) ω (fun b => (⟨b, S b⟩ : Bundle.TotalSpace ℂ E)) q ↔
            ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ, ℂ →L[ℂ] ℂ)) ω (fun b => μ ⟨b, S b⟩) q)) →
        ∀ (S : ∀ b, E b),
          (letI := fbE'; letI := vbE'; letI := haE'; MeromorphicNFBundleSection E S) →
          S ≠ 0 →
          (∀ (q b : Y), b ∈ (chartAt ℂ q).source → N b ≠ e3 →
            (spinSquareFiber μ b (S b))
              ((trivializationAt ℂ (TangentSpace 𝓘(ℂ)) q).symmL ℂ b (1 : ℂ)) =
            stereoGauss (N b) *
              paperHeightDifferentialAmbient (N b)
                (fderiv ℝ (coordinateToEuclidean ∘ X ∘ (chartAt ℂ q).symm) (chartAt ℂ q b) 1) / 4) →
          @SurfaceSpinIsomorphic Y _ _ E _ _ _ _ fbE (InducedSpinFiber X hX) _ _ _ _
            (inducedSpinBundleCore X hX).fiberBundle μ (inducedSpinSquare X hX)

private def expectedDefProp85Part2Scalar : Prop :=
  ∀ {t a c : ℝ} (ht : 0 < t), a ∈ Ioo (0 : ℝ) 1 → ∀ (m : ℤ) {z : ℂ},
    z ∉ (rhombicPeriodPair t ht).lattice →
    z + (a : ℂ) ∉ (rhombicPeriodPair t ht).lattice →
    thetaGauss t a m z *
        (I * (c : ℂ) * ((rhombicPeriodPair t ht).weierstrassP z -
          (rhombicPeriodPair t ht).weierstrassP a)) =
      (c : ℂ) * (thetaSigma t a)⁻¹ ^ 2 * (thetaSpinor t a m z) ^ 2

private def expectedDefProp85Part4GenusOne : Prop :=
  ∀ {t : ℝ} (ht : 0 < t) (m : ℤ),
    let L := rhombicPeriodPair t ht
    let χ := latticeSpinParity L m
    let hL : IsCompactGenusOne (PeriodTorus L) := ⟨L, ⟨Homeomorph.refl _⟩⟩
    genusOneSpinArf hL
      (analyticMultiplierBundleCore L χ).Fiber
      (multiplierSpinCotangentMap L χ)
      (multiplierSpinCotangentMap_isSurfaceSpinSquare L χ) =
      if Even m then -1 else 1

private partial def listPerms {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (listPerms xs).flatMap fun p =>
      (List.range (p.length + 1)).map fun i => p.take i ++ [x] ++ p.drop i

open Lean Elab Command Meta in
run_cmd do
  let env ← getEnv
  for (proof, goal) in #[
      (`TwoAxisHelicoid.Paper.paper_definition_8_1_part_6_unique, ``expectedDef81Part6Unique),
      (`TwoAxisHelicoid.Paper.genusOneSpinArf_eq_one_or_neg_one, ``expectedGenusOneArfSign),
      (`TwoAxisHelicoid.Paper.paper_lemma_8_2_part_7, ``expectedLemma82Part7),
      (`TwoAxisHelicoid.Paper.paper_lemma_8_2_part_5_punctured_genus_one_intrinsic, ``expectedLemma82Part5PuncturedIntrinsic),
      (`TwoAxisHelicoid.Paper.paper_lemma_8_3_part_3_geometric, ``expectedLemma83Part3Geometric),
      (`TwoAxisHelicoid.Paper.paper_lemma_8_3_part_4_induced_geometric, ``expectedLemma83Part4InducedGeometric),
      (`TwoAxisHelicoid.Paper.paper_defprop_8_5_part_2_scalar, ``expectedDefProp85Part2Scalar),
      (`TwoAxisHelicoid.Paper.paper_defprop_8_5_part_4_genus_one, ``expectedDefProp85Part4GenusOne)] do
    let some info := env.find? proof | throwError "SEC8_STATEMENT_MISSING: {proof}"
    if info.isUnsafe then throwError "SEC8_STATEMENT_UNSAFE: {proof}"
    let some expectedInfo := env.find? goal | throwError "SEC8_EXPECTED_TYPE_MISSING: {goal}"
    if info.levelParams.length != expectedInfo.levelParams.length then
      throwError "SEC8_STATEMENT_LEVEL_ARITY_MISMATCH: {proof}"
    if info.levelParams.length > 4 then
      throwError "SEC8_STATEMENT_TOO_MANY_LEVELS: {proof}"
    let mut correct := false
    for lvls in listPerms (info.levelParams.map Level.param) do
      if ← liftTermElabM (Meta.isDefEq info.type (mkConst goal lvls)) then
        correct := true
        break
    unless correct do
      throwError "SEC8_STATEMENT_WRONG_TYPE: {proof}"
    for ax in ← collectAxioms proof do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "SEC8_STATEMENT_UNAPPROVED_AXIOM: {ax} in {proof}"
    logInfo m!"SEC8_EXACT_STATEMENT_CHECKED: {proof}"
  logInfo "SECTION8_ALIGNMENT_TYPES_CHECKED"
