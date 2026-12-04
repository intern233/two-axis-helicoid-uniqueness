import TwoAxisHelicoid.PaperB1AllOpenNaturality
import Lean.Util.CollectAxioms
import Lean.Meta.Basic

set_option autoImplicit false
noncomputable section
open TwoAxisHelicoid TwoAxisHelicoid.Paper Bundle
open scoped Topology ContDiff Manifold Bundle

universe u

private def planeNaturality : Prop :=
  ∀ (U V : TopologicalSpace.Opens ℂ) (f : U ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ V) (E : V → Type u)
    [∀ p, TopologicalSpace (E p)] [∀ p, AddCommGroup (E p)] [∀ p, Module ℂ (E p)]
    [∀ p, Module ℝ (E p)] [∀ p, IsScalarTower ℝ ℂ (E p)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E]
    [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := V))
    (square : IsSurfaceSpinSquare E μ) (x : geometricSingularH1 U),
      openPlaneSpinQuadratic U (BiholomorphicSpinPullbackFiber f E) (surfaceSpinPullbackTotal f E μ)
        (paper_definition_8_1_part_2 f E μ square) x =
      openPlaneSpinQuadratic V E μ square (geometricHomeomorphSingularH1Equiv f.toHomeomorph x)

private def torusNaturality : Prop :=
  ∀ {Y Z : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℂ) ω Y] [TopologicalSpace Z] [T2Space Z] [CompactSpace Z] [ChartedSpace ℂ Z]
    [IsManifold 𝓘(ℂ) ω Z] (hY : IsCompactGenusOne Y) (hZ : IsCompactGenusOne Z)
    (U : TopologicalSpace.Opens Y) (V : TopologicalSpace.Opens Z)
    (f : U ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ V) (E : V → Type u)
    [∀ p, TopologicalSpace (E p)] [∀ p, AddCommGroup (E p)] [∀ p, Module ℂ (E p)]
    [∀ p, Module ℝ (E p)] [∀ p, IsScalarTower ℝ ℂ (E p)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E]
    [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := V))
    (square : IsSurfaceSpinSquare E μ) (x : geometricSingularH1 U),
      openGenusOneSpinQuadratic hY U (BiholomorphicSpinPullbackFiber f E) (surfaceSpinPullbackTotal f E μ)
        (paper_definition_8_1_part_2 f E μ square) x =
      openGenusOneSpinQuadratic hZ V E μ square (geometricHomeomorphSingularH1Equiv f.toHomeomorph x)

open Lean Elab Command Meta in
run_cmd do
  let env ← getEnv
  for (name, expected, expectedMatch) in #[
      (``paper_lemma_8_2_part_5_open_plane, ``planeNaturality, true),
      (``paper_lemma_8_2_part_5_open_genus_one, ``torusNaturality, true),
      (``openPlaneSpinQuadratic_pullback_connected, ``planeNaturality, false),
      (``openGenusOneSpinQuadratic_pullback_connected, ``torusNaturality, false),
      (``paper_lemma_8_2_part_5_open_genus_one_curves, ``torusNaturality, false)] do
    let some (.thmInfo info) := env.find? name | throwError "Missing theorem {name}"
    let expectedInfo ← getConstInfo expected
    let same ← if info.levelParams.length == expectedInfo.levelParams.length then
      liftTermElabM (Meta.isDefEq info.type (mkConst expected (info.levelParams.map Level.param)))
      else pure false
    if same != expectedMatch then throwError "Unexpected type for {name}"
    if expectedMatch then
      for ax in ← collectAxioms name do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "Additional axiom {ax} in {name}"
  logInfo "OPEN_SPIN_NATURALITY_TYPES_CHECKED"
