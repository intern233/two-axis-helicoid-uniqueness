import TwoAxisHelicoid.PaperGeneralSurfaceSpinWinding
import TwoAxisHelicoid.PaperOpenPlaneSpin
import TwoAxisHelicoid.PaperGeneralSurfaceSpinTorsor
import TwoAxisHelicoid.PaperSection8GeneralSurfaceSpin
import Lean.Util.CollectAxioms
import Lean.Meta.Basic

/-! Independent exact-type and axiom checks for the general-surface Section 8 spin modules:
- `PaperGeneralSurfaceSpinWinding`: curve-level winding formula, restriction, isomorphism
  invariance, and biholomorphic naturality on arbitrary Riemann surfaces `Y` of any genus;
- `PaperGeneralSurfaceSpinTorsor`: canonical `H¹(Y, ℤ/2)` spin-structure torsor difference class
  `q_{E₂}(u) = q_{E₁}(u) + δ(E₁, E₂)([u])` on arbitrary Riemann surfaces `Y` of any genus;
- `PaperOpenPlaneSpin`: intrinsic homology-level spin quadratic form on every open planar domain
  `U : Opens ℂ`;
- `PaperSection8GeneralSurfaceSpin`: intrinsic homology-level spin quadratic form, winding formula,
  restriction, isomorphism invariance, biholomorphic naturality on curves, and punctured-torus
  compatibility on EVERY open subset `U : Opens Y` of EVERY compact genus-1 Riemann surface `Y`. -/
set_option autoImplicit false
noncomputable section
open TwoAxisHelicoid TwoAxisHelicoid.Paper Complex Set Filter Topology Bundle
open scoped Topology ContDiff Manifold Bundle

private def expectedDef81Part4GeneralCurve : Prop :=
  ∀ {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    (E : Y → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := Y))
    (hμ : IsSurfaceSpinSquare E μ)
    (u : C(OrientationCircle, Y))
    (smooth : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (fun t : ℝ => u (t : OrientationCircle)))
    (regular : ∀ t : ℝ, surfaceCurveVelocity u t ≠ 0),
    (∃ v : C(unitInterval, TangentBundle 𝓘(ℂ) Y),
      (∀ s, (v s).1 = u (s.1 : OrientationCircle)) ∧
      v 1 = v 0 ∧ (∀ s, (show ℂ from (v s).2) ≠ 0) ∧
      HasSurfaceClosedSpinLift E μ u v) ∧
    (∀ (v : C(unitInterval, TangentBundle 𝓘(ℂ) Y))
      (hv_base : ∀ s, (v s).1 = u (s.1 : OrientationCircle))
      (hv_closed : v 1 = v 0) (hv_ne : ∀ s, (show ℂ from (v s).2) ≠ 0),
      HasSurfaceClosedSpinLift E μ u v →
      surfaceCurveSpinValue E μ hμ u smooth regular =
        (circleLoopWinding (surfaceCurveTangentRatio u smooth regular v hv_base hv_ne)
          (surfaceCurveTangentRatio_closed u smooth regular v hv_base hv_closed hv_ne) : ZMod 2) + 1)

private def expectedLemma82Part3GeneralCurve : Prop :=
  ∀ {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    (U : TopologicalSpace.Opens Y)
    (E : Y → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := Y))
    (hμ : IsSurfaceSpinSquare E μ)
    (u : C(OrientationCircle, U))
    (smooth : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (fun t : ℝ => u (t : OrientationCircle)))
    (regular : ∀ t : ℝ, surfaceCurveVelocity u t ≠ 0),
    let uY : C(OrientationCircle, Y) := (openSubsetContinuousInclusion U).comp u
    let smoothY : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (fun t : ℝ => uY (t : OrientationCircle)) :=
      ((openSubsetRealInclusion U).contMDiff.of_le (by simp)).comp smooth
    let regularY : ∀ t : ℝ, surfaceCurveVelocity uY t ≠ 0 := regular
    surfaceCurveSpinValue E μ hμ uY smoothY regularY =
      surfaceCurveSpinValue (OpenSubsetSpinFiber U E) (openSubsetSpinSquare U E μ)
        (openSubsetSpinSquare_isSurfaceSpinSquare U E μ hμ) u smooth regular

private def expectedLemma82Part4GeneralCurve : Prop :=
  ∀ {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    (E₁ E₂ : Y → Type*)
    [∀ b, TopologicalSpace (E₁ b)] [∀ b, AddCommGroup (E₁ b)] [∀ b, Module ℂ (E₁ b)]
    [∀ b, Module ℝ (E₁ b)] [∀ b, IsScalarTower ℝ ℂ (E₁ b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E₁)] [FiberBundle ℂ E₁] [VectorBundle ℂ ℂ E₁]
    [VectorBundle ℝ ℂ E₁] [ContMDiffVectorBundle ∞ ℂ E₁ 𝓘(ℝ,ℂ)]
    [∀ b, TopologicalSpace (E₂ b)] [∀ b, AddCommGroup (E₂ b)] [∀ b, Module ℂ (E₂ b)]
    [∀ b, Module ℝ (E₂ b)] [∀ b, IsScalarTower ℝ ℂ (E₂ b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E₂)] [FiberBundle ℂ E₂] [VectorBundle ℂ ℂ E₂]
    [VectorBundle ℝ ℂ E₂] [ContMDiffVectorBundle ∞ ℂ E₂ 𝓘(ℝ,ℂ)]
    (μ₁ : Bundle.TotalSpace ℂ E₁ → SurfaceCotangentTotal (Y := Y))
    (μ₂ : Bundle.TotalSpace ℂ E₂ → SurfaceCotangentTotal (Y := Y))
    (hμ₁ : IsSurfaceSpinSquare E₁ μ₁) (hμ₂ : IsSurfaceSpinSquare E₂ μ₂)
    (_hiso : SurfaceSpinIsomorphic E₁ E₂ μ₁ μ₂)
    (u : C(OrientationCircle, Y))
    (smooth : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (fun t : ℝ => u (t : OrientationCircle)))
    (regular : ∀ t : ℝ, surfaceCurveVelocity u t ≠ 0),
    surfaceCurveSpinValue E₁ μ₁ hμ₁ u smooth regular =
      surfaceCurveSpinValue E₂ μ₂ hμ₂ u smooth regular

private def expectedLemma82Part5GeneralCurve : Prop :=
  ∀ {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    {Y₁ : Type*} [TopologicalSpace Y₁] [ChartedSpace ℂ Y₁] [IsManifold 𝓘(ℂ) ω Y₁]
    (F₀ : Y₁ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ Y)
    (E : Y → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := Y))
    (hμ : IsSurfaceSpinSquare E μ)
    (u : C(OrientationCircle, Y₁))
    (smooth : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (fun t : ℝ => u (t : OrientationCircle)))
    (regular : ∀ t : ℝ, surfaceCurveVelocity u t ≠ 0),
    let hμ' := paper_definition_8_1_part_2 F₀ E μ hμ
    let v_curve : C(OrientationCircle, Y) := (⟨F₀, F₀.continuous⟩ : C(Y₁, Y)).comp u
    ∃ (smooth' : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (fun t : ℝ => v_curve (t : OrientationCircle)))
      (regular' : ∀ t : ℝ, surfaceCurveVelocity v_curve t ≠ 0),
      surfaceCurveSpinValue (BiholomorphicSpinPullbackFiber F₀ E)
        (surfaceSpinPullbackTotal F₀ E μ) hμ' u smooth regular =
      surfaceCurveSpinValue E μ hμ v_curve smooth' regular'

private def expectedSpinTorsorDifference : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    (E₁ E₂ : Y → Type*)
    [∀ b, TopologicalSpace (E₁ b)] [∀ b, AddCommGroup (E₁ b)] [∀ b, Module ℂ (E₁ b)]
    [∀ b, Module ℝ (E₁ b)] [∀ b, IsScalarTower ℝ ℂ (E₁ b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E₁)] [FiberBundle ℂ E₁] [VectorBundle ℂ ℂ E₁]
    [VectorBundle ℝ ℂ E₁] [ContMDiffVectorBundle ∞ ℂ E₁ 𝓘(ℝ,ℂ)]
    [∀ b, TopologicalSpace (E₂ b)] [∀ b, AddCommGroup (E₂ b)] [∀ b, Module ℂ (E₂ b)]
    [∀ b, Module ℝ (E₂ b)] [∀ b, IsScalarTower ℝ ℂ (E₂ b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E₂)] [FiberBundle ℂ E₂] [VectorBundle ℂ ℂ E₂]
    [VectorBundle ℝ ℂ E₂] [ContMDiffVectorBundle ∞ ℂ E₂ 𝓘(ℝ,ℂ)]
    (μ₁ : Bundle.TotalSpace ℂ E₁ → SurfaceCotangentTotal (Y := Y))
    (μ₂ : Bundle.TotalSpace ℂ E₂ → SurfaceCotangentTotal (Y := Y))
    (hμ₁ : IsSurfaceSpinSquare E₁ μ₁) (hμ₂ : IsSurfaceSpinSquare E₂ μ₂)
    (u : C(OrientationCircle, Y))
    (smooth : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (fun t : ℝ => u (t : OrientationCircle)))
    (regular : ∀ t : ℝ, surfaceCurveVelocity u t ≠ 0),
    surfaceCurveSpinValue E₂ μ₂ hμ₂ u smooth regular =
      surfaceCurveSpinValue E₁ μ₁ hμ₁ u smooth regular +
        surfaceSpinDifferenceH1 E₁ E₂ μ₁ μ₂ hμ₁ hμ₂ (geometricCircleHomologyClass u)

private def expectedOpenPlanePart2 : Prop :=
  ∀ (U : TopologicalSpace.Opens ℂ) (E : U → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E]
    [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := U))
    (hμ : IsSurfaceSpinSquare E μ) (c₁ c₂ : geometricSingularH1 U),
    openPlaneSpinQuadratic U E μ hμ (c₁ + c₂) =
      openPlaneSpinQuadratic U E μ hμ c₁ + openPlaneSpinQuadratic U E μ hμ c₂

private def expectedOpenPlanePart4 : Prop :=
  ∀ (U : TopologicalSpace.Opens ℂ) (E : U → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := U))
    (hμ : IsSurfaceSpinSquare E μ)
    (u : C(OrientationCircle, U)) (_embedded : IsEmbedding u)
    (smooth : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (fun t : ℝ => u (t : OrientationCircle)))
    (regular : ∀ t : ℝ, surfaceCurveVelocity u t ≠ 0),
    openPlaneSpinQuadratic U E μ hμ (geometricCircleHomologyClass u) =
      surfaceCurveSpinValue E μ hμ u smooth regular

private def expectedOpenGenusOnePart4 : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    (hY : IsCompactGenusOne Y)
    (U : TopologicalSpace.Opens Y) (E : U → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := U))
    (hμ : IsSurfaceSpinSquare E μ)
    (u : C(OrientationCircle, U)) (_embedded : IsEmbedding u)
    (smooth : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (fun t : ℝ => u (t : OrientationCircle)))
    (regular : ∀ t : ℝ, surfaceCurveVelocity u t ≠ 0),
    openGenusOneSpinQuadratic hY U E μ hμ (geometricCircleHomologyClass u) =
      surfaceCurveSpinValue E μ hμ u smooth regular

private def expectedOpenGenusOnePart2 : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    (hY : IsCompactGenusOne Y)
    (U : TopologicalSpace.Opens Y) (E : U → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E]
    [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := U))
    (hμ : IsSurfaceSpinSquare E μ) (c₁ c₂ : geometricSingularH1 U),
    openGenusOneSpinQuadratic hY U E μ hμ (c₁ + c₂) =
      openGenusOneSpinQuadratic hY U E μ hμ c₁ +
      openGenusOneSpinQuadratic hY U E μ hμ c₂ +
      openGenusOneIntersection hY U c₁ c₂

private def expectedOpenGenusOnePart3 : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    (hY : IsCompactGenusOne Y)
    (U : TopologicalSpace.Opens Y) (E : Y → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := Y))
    (hμ : IsSurfaceSpinSquare E μ)
    (c : geometricSingularH1 U),
    genusOneSpinQuadratic hY E μ hμ
      (geometricSingularH1Map (openSubsetContinuousInclusion U) c) =
    openGenusOneSpinQuadratic hY U
      (OpenSubsetSpinFiber U E) (openSubsetSpinSquare U E μ)
      (openSubsetSpinSquare_isSurfaceSpinSquare U E μ hμ) c

private def expectedOpenGenusOnePart4Iso : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    (hY : IsCompactGenusOne Y)
    (U : TopologicalSpace.Opens Y) (E₁ E₂ : U → Type*)
    [∀ b, TopologicalSpace (E₁ b)] [∀ b, AddCommGroup (E₁ b)] [∀ b, Module ℂ (E₁ b)]
    [∀ b, Module ℝ (E₁ b)] [TopologicalSpace (Bundle.TotalSpace ℂ E₁)]
    [FiberBundle ℂ E₁] [VectorBundle ℂ ℂ E₁] [VectorBundle ℝ ℂ E₁]
    [ContMDiffVectorBundle ∞ ℂ E₁ 𝓘(ℝ,ℂ)]
    [∀ b, TopologicalSpace (E₂ b)] [∀ b, AddCommGroup (E₂ b)] [∀ b, Module ℂ (E₂ b)]
    [∀ b, Module ℝ (E₂ b)] [TopologicalSpace (Bundle.TotalSpace ℂ E₂)]
    [FiberBundle ℂ E₂] [VectorBundle ℂ ℂ E₂] [VectorBundle ℝ ℂ E₂]
    [ContMDiffVectorBundle ∞ ℂ E₂ 𝓘(ℝ,ℂ)]
    (μ₁ : Bundle.TotalSpace ℂ E₁ → SurfaceCotangentTotal (Y := U))
    (μ₂ : Bundle.TotalSpace ℂ E₂ → SurfaceCotangentTotal (Y := U))
    (hμ₁ : IsSurfaceSpinSquare E₁ μ₁) (hμ₂ : IsSurfaceSpinSquare E₂ μ₂)
    (_hiso : SurfaceSpinIsomorphic E₁ E₂ μ₁ μ₂) (c : geometricSingularH1 U),
    openGenusOneSpinQuadratic hY U E₁ μ₁ hμ₁ c =
      openGenusOneSpinQuadratic hY U E₂ μ₂ hμ₂ c

private def expectedOpenGenusOnePart5Curves : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    {Y₁ : Type} [TopologicalSpace Y₁] [T2Space Y₁] [CompactSpace Y₁]
    [ChartedSpace ℂ Y₁] [IsManifold 𝓘(ℂ) ω Y₁]
    (hY₁ : IsCompactGenusOne Y₁) (hY : IsCompactGenusOne Y)
    (U₁ : TopologicalSpace.Opens Y₁) (U₂ : TopologicalSpace.Opens Y)
    (F₀ : U₁ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ U₂)
    (E : U₂ → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := U₂))
    (hμ : IsSurfaceSpinSquare E μ)
    (u : C(OrientationCircle, U₁)) (_embedded : IsEmbedding u)
    (_smooth : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) 1 (fun t : ℝ => u (t : OrientationCircle)))
    (_regular : ∀ t : ℝ, surfaceCurveVelocity u t ≠ 0),
    let hμ' := paper_definition_8_1_part_2 F₀ E μ hμ
    openGenusOneSpinQuadratic hY₁ U₁
      (BiholomorphicSpinPullbackFiber F₀ E) (surfaceSpinPullbackTotal F₀ E μ) hμ'
      (geometricCircleHomologyClass u) =
    openGenusOneSpinQuadratic hY U₂ E μ hμ
      (geometricHomeomorphSingularH1Equiv F₀.toHomeomorph (geometricCircleHomologyClass u))

open Lean Elab Command Meta in
run_cmd do
  let env ← getEnv
  for (proof, goal) in #[
      (`TwoAxisHelicoid.Paper.paper_definition_8_1_part_4_general_surface_curve, ``expectedDef81Part4GeneralCurve),
      (`TwoAxisHelicoid.Paper.paper_lemma_8_2_part_3_general_surface_curve, ``expectedLemma82Part3GeneralCurve),
      (`TwoAxisHelicoid.Paper.paper_lemma_8_2_part_4_general_surface_curve, ``expectedLemma82Part4GeneralCurve),
      (`TwoAxisHelicoid.Paper.paper_lemma_8_2_part_5_general_surface_curve, ``expectedLemma82Part5GeneralCurve),
      (`TwoAxisHelicoid.Paper.surfaceCurveSpinValue_add_difference, ``expectedSpinTorsorDifference),
      (`TwoAxisHelicoid.Paper.paper_lemma_8_2_part_2_open_plane, ``expectedOpenPlanePart2),
      (`TwoAxisHelicoid.Paper.paper_definition_8_1_part_4_open_plane, ``expectedOpenPlanePart4),
      (`TwoAxisHelicoid.Paper.paper_definition_8_1_part_4_open_genus_one, ``expectedOpenGenusOnePart4),
      (`TwoAxisHelicoid.Paper.paper_lemma_8_2_part_2_open_genus_one, ``expectedOpenGenusOnePart2),
      (`TwoAxisHelicoid.Paper.paper_lemma_8_2_part_3_open_genus_one, ``expectedOpenGenusOnePart3),
      (`TwoAxisHelicoid.Paper.paper_lemma_8_2_part_4_open_genus_one, ``expectedOpenGenusOnePart4Iso),
      (`TwoAxisHelicoid.Paper.paper_lemma_8_2_part_5_open_genus_one_curves, ``expectedOpenGenusOnePart5Curves)] do
    let some info := env.find? proof | throwError "SEC8_GEN_STATEMENT_MISSING: {proof}"
    let some expectedInfo := env.find? goal | throwError "SEC8_GEN_EXPECTED_TYPE_MISSING: {goal}"
    let correct ← liftTermElabM do
      let levels ← expectedInfo.levelParams.mapM (fun _ => mkFreshLevelMVar)
      Meta.isDefEq info.type (mkConst goal levels)
    unless correct do
      throwError "SEC8_GEN_STATEMENT_WRONG_TYPE: {proof}"
    for ax in ← collectAxioms proof do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "SEC8_GEN_STATEMENT_UNAPPROVED_AXIOM: {ax} in {proof}"
    logInfo m!"SEC8_GEN_EXACT_STATEMENT_CHECKED: {proof}"
  for extra in #[
      `TwoAxisHelicoid.Paper.paper_lemma_8_2_part_3_nested_open_genus_one,
      `TwoAxisHelicoid.Paper.openGenusOneSpinQuadratic_eq_punctured,
      `TwoAxisHelicoid.Paper.surfaceCurveSpinValue_eq_genusOneSpinQuadratic] do
    let some _ := env.find? extra | throwError "SEC8_GEN_EXTRA_MISSING: {extra}"
    for ax in ← collectAxioms extra do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "SEC8_GEN_EXTRA_UNAPPROVED_AXIOM: {ax} in {extra}"
    logInfo m!"SEC8_GEN_EXTRA_AXIOMS_CHECKED: {extra}"
  logInfo "SECTION8_GENERAL_SURFACE_TYPES_CHECKED"
