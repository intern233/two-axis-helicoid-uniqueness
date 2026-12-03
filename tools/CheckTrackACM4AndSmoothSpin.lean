import TwoAxisHelicoid.OneSidedDiskCurvatureUnconditional
import TwoAxisHelicoid.TwoAxisUnconditionalCM4
import TwoAxisHelicoid.PaperSmoothClosedSpinField
import TwoAxisHelicoid.PaperUniformizationFromDiskAbsorption
import TwoAxisHelicoid.TwoAxisGlobalNormalAndThirdAxis
import TwoAxisHelicoid.PaperTwoNearSheetsCenterCurvature
import Lean.Util.CollectAxioms
import Lean.Meta.Basic

/-! Independent exact-type and axiom checks (rigid universe-parameter bijection + `!isUnsafe`,
zero type-unchecked `extra` declarations) for unconditional CM IV Theorem 0.2 & Corollary 0.4,
global continuous unit normal & third-axis blowdown regularity, compact disk-absorption
uniformization, and Section 8 smooth closed spin-lift fields. -/
set_option autoImplicit false
noncomputable section
open TwoAxisHelicoid TwoAxisHelicoid.Paper Complex Set Function Metric Filter Topology
  TopologicalSpace Bundle InnerProductSpace Matrix
open scoped Topology ContDiff Manifold RealInnerProductSpace

private def expectedUnconditionalCM4Disk : Prop :=
  OneSidedEmbeddedMinimalDiskEstimate

private def expectedUnconditionalCM4TwoSheets : Prop :=
  TwoNearSheetsCurvatureEstimate

private def expectedTwoNearSheetsCenterCurvature : Prop :=
  ∀ (_cm : OneSidedEmbeddedMinimalDiskEstimate),
    ∃ k A : ℝ, 0 < k ∧ k ≤ 1 / 16 ∧ 1 < A ∧
      ∀ {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℝ, ℂ) ∞ M]
        {Y : M → Fin 3 → ℝ} (_ : IsClosedEmbedding Y) (_ : ∀ p, RegularImmersionChart Y (chartAt ℂ p))
        (_ : ∀ p, coordinateMeanCurvature (Y ∘ (chartAt ℂ p).symm) ((chartAt ℂ p) p) = 0)
        {c : E3} {r R : ℝ} (_ : 0 < r) (_ : A * r < R) (_ : regularDiskCutAt Y c R)
        {p q : M},
        let X := coordinateToEuclidean ∘ Y
        let U := connectedComponentIn (X ⁻¹' ball c R) p
        X p ∈ ball c (k * r) → X q ∈ ball c (k * r) → q ∉ U → (∀ m ∈ U, Joined q m) →
        (∀ d ∈ ball c r, ∃ ρ ∈ Ioo (2 * r) (3 * r), regularDiskCutAt Y d ρ) →
        surfaceCurvatureScale Y p ≤ r⁻¹

private def expectedGlobalContinuousUnitNormal : Prop :=
  ∀ s : PaperSurface,
    ∃ N : s.carrier → E3,
      Continuous N ∧
      (∀ q : s.carrier, ‖N q‖ = 1) ∧
      (∀ q : s.carrier, ∀ v : ℂ,
        ⟪coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v), N q⟫ = 0)

private def expectedThirdAxisRegular : Prop :=
  ∀ (s : PaperSurface)
    (_horizontal : ∀ t : ℝ, (![t, 0, 0] : Fin 3 → ℝ) ∈ range s.position)
    (_vertical : ∀ t : ℝ, (![0, 0, t] : Fin 3 → ℝ) ∈ range s.position)
    {a : ℕ → ℝ} (_hpos : ∀ n, 0 < a n) (_shrinks : Tendsto a atTop (𝓝 0))
    {S : Set E3}
    (_blowup : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∀ B : ℝ, ∀ᶠ n in atTop,
      ∃ p : s.carrier, a n • coordinateToEuclidean (s.position p) ∈ V ∧
        B < surfaceCurvatureScale (fun q => a n • s.position q) p),
    ∀ t : ℝ, t ≠ 0 → coordinateToEuclidean ![0, t, 0] ∉ S

private def expectedSimplyConnectedDiskAbsorption : Prop :=
  ∀ {M : Type*} [TopologicalSpace M] (_p : M)
    (_absorb : ∀ K : Set M, IsCompact K → ∃ U : Opens M, K ⊆ (U : Set M) ∧ Nonempty (U ≃ₜ ℂ)),
    SimplyConnectedSpace M

private def expectedPlaneOrDiskAbsorption : Prop :=
  ∀ {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    (_p : M)
    (_absorb : ∀ K : Set M, IsCompact K → ∃ U : Opens M, K ⊆ (U : Set M) ∧ Nonempty (U ≃ₜ ℂ)),
    Nonempty (Diffeomorph 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) M ℂ ω) ∨
      Nonempty (Diffeomorph 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) M RiemannUnitDisk ω)

private def expectedSmoothClosedLift : Prop :=
  ∀ {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    (E : Y → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ, ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := Y))
    [∀ b, IsScalarTower ℝ ℂ (E b)]
    (_hμ : IsSurfaceSpinSquare E μ) (u : C(OrientationCircle, Y))
    (_hu : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ (fun t : ℝ => u (t : OrientationCircle)))
    (_regular : ∀ t, surfaceCurveVelocity u t ≠ 0),
    ∃ (V : C(OrientationCircle, TangentBundle 𝓘(ℂ) Y))
      (G : C(OrientationCircle, Bundle.TotalSpace ℂ E)),
      ContMDiff 𝓘(ℝ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞
        (fun t : ℝ => V (t : OrientationCircle)) ∧
      ContMDiff 𝓘(ℝ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞
        (fun t : ℝ => G (t : OrientationCircle)) ∧
      ∀ z, (V z).1 = u z ∧ (G z).1 = u z ∧ (show ℂ from (V z).2) ≠ 0 ∧
        (show ℂ →L[ℂ] ℂ from (μ (G z)).2) (show ℂ from (V z).2) = 1

private def expectedSmoothLiftIff : Prop :=
  ∀ {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    (E : Y → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ, ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := Y))
    (_hμ : IsSurfaceSpinSquare E μ) (u : C(OrientationCircle, Y))
    (V : C(OrientationCircle, TangentBundle 𝓘(ℂ) Y)) (_hVb : ∀ z, (V z).1 = u z)
    (_hVs : ContMDiff 𝓘(ℝ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞
      (fun t : ℝ => V (t : OrientationCircle))),
    HasSurfaceSmoothClosedSpinLift μ u V ↔
      HasSurfaceClosedSpinLift E μ u (surfaceSpinCircleInterval V)

private def expectedSmoothWinding : Prop :=
  ∀ {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
    (E : Y → Type*)
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ, ℂ)]
    (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y := Y))
    [∀ b, IsScalarTower ℝ ℂ (E b)]
    (hμ : IsSurfaceSpinSquare E μ) (u : C(OrientationCircle, Y))
    (hu : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ (fun t : ℝ => u (t : OrientationCircle)))
    (regular : ∀ t, surfaceCurveVelocity u t ≠ 0)
    (V : C(OrientationCircle, TangentBundle 𝓘(ℂ) Y)) (hVb : ∀ z, (V z).1 = u z)
    (hVn : ∀ z, (show ℂ from (V z).2) ≠ 0)
    (_hVs : ContMDiff 𝓘(ℝ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞
      (fun t : ℝ => V (t : OrientationCircle)))
    (_hlift : HasSurfaceSmoothClosedSpinLift μ u V),
    let v := surfaceSpinCircleInterval V
    let hb : ∀ s : unitInterval, (v s).1 = u (s.1 : OrientationCircle) := fun s => hVb _
    let hn : ∀ s : unitInterval, (show ℂ from (v s).2) ≠ 0 := fun s => hVn _
    let hc : v 1 = v 0 := by
      change V ((1 : ℝ) : OrientationCircle) = V ((0 : ℝ) : OrientationCircle)
      rw [AddCircle.coe_period, AddCircle.coe_zero]
    let h1 := hu.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)
    surfaceCurveSpinValue E μ hμ u h1 regular =
      (circleLoopWinding (surfaceCurveTangentRatio u h1 regular v hb hn)
        (surfaceCurveTangentRatio_closed u h1 regular v hb hc hn) : ZMod 2) + 1

private partial def listPerms {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (listPerms xs).flatMap fun p =>
      (List.range (p.length + 1)).map fun i => p.take i ++ [x] ++ p.drop i

open Lean Elab Command Meta in
run_cmd do
  let env ← getEnv
  for (proof, goal) in #[
      (`TwoAxisHelicoid.Paper.paper_unconditional_one_sided_disk_estimate, ``expectedUnconditionalCM4Disk),
      (`TwoAxisHelicoid.Paper.paper_unconditional_two_near_sheets_estimate, ``expectedUnconditionalCM4TwoSheets),
      (`TwoAxisHelicoid.Paper.two_near_sheets_center_curvature, ``expectedTwoNearSheetsCenterCurvature),
      (`TwoAxisHelicoid.Paper.paper_surface_exists_continuous_unit_normal, ``expectedGlobalContinuousUnitNormal),
      (`TwoAxisHelicoid.Paper.paper_blowdown_third_axis_regular, ``expectedThirdAxisRegular),
      (`TwoAxisHelicoid.Paper.simply_connected_of_disk_absorption, ``expectedSimplyConnectedDiskAbsorption),
      (`TwoAxisHelicoid.Paper.plane_or_disk_of_compact_disk_absorption, ``expectedPlaneOrDiskAbsorption),
      (`TwoAxisHelicoid.Paper.paper_definition_8_1_part_4_smooth_closed_lift, ``expectedSmoothClosedLift),
      (`TwoAxisHelicoid.Paper.paper_definition_8_1_part_4_smooth_lift_iff, ``expectedSmoothLiftIff),
      (`TwoAxisHelicoid.Paper.paper_definition_8_1_part_4_smooth_winding, ``expectedSmoothWinding)] do
    let some info := env.find? proof | throwError "TRACK_A_CM4_SPIN_MISSING: {proof}"
    if info.isUnsafe then throwError "TRACK_A_CM4_SPIN_UNSAFE: {proof}"
    let some expectedInfo := env.find? goal | throwError "TRACK_A_CM4_SPIN_EXPECTED_MISSING: {goal}"
    if info.levelParams.length != expectedInfo.levelParams.length then
      throwError "TRACK_A_CM4_SPIN_LEVEL_ARITY_MISMATCH: {proof}"
    if info.levelParams.length > 4 then
      throwError "TRACK_A_CM4_SPIN_TOO_MANY_LEVELS: {proof}"
    let mut correct := false
    for lvls in listPerms (info.levelParams.map Level.param) do
      if ← liftTermElabM (Meta.isDefEq info.type (mkConst goal lvls)) then
        correct := true
        break
    unless correct do
      throwError "TRACK_A_CM4_SPIN_WRONG_TYPE: {proof}"
    for ax in ← collectAxioms proof do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "TRACK_A_CM4_SPIN_UNAPPROVED_AXIOM: {ax} in {proof}"
    logInfo m!"TRACK_A_CM4_SPIN_EXACT_STATEMENT_CHECKED: {proof}"
  logInfo "TRACK_A_CM4_SPIN_TYPES_CHECKED"
