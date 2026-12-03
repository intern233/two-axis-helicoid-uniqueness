import TwoAxisHelicoid.PaperAllGenusRegularRepresentatives
import TwoAxisHelicoid.PaperGeneralSurfaceSpinTorsor

/-! The homological difference class of two actual smooth spin lines on any connected
Riemann surface is detected by smooth regular curves and satisfies the cocycle identity
on all of its genuine singular H₁. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Bundle
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1200000

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] [PathConnectedSpace Y]
variable (E F G : Y → Type*)
variable [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ,ℂ)]
variable [∀ b,TopologicalSpace (F b)] [∀ b,AddCommGroup (F b)] [∀ b,Module ℂ (F b)]
  [∀ b,Module ℝ (F b)] [∀ b,IsScalarTower ℝ ℂ (F b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ F)] [FiberBundle ℂ F] [VectorBundle ℂ ℂ F]
  [VectorBundle ℝ ℂ F] [ContMDiffVectorBundle ∞ ℂ F 𝓘(ℝ,ℂ)]
variable [∀ b,TopologicalSpace (G b)] [∀ b,AddCommGroup (G b)] [∀ b,Module ℂ (G b)]
  [∀ b,Module ℝ (G b)] [∀ b,IsScalarTower ℝ ℂ (G b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ G)] [FiberBundle ℂ G] [VectorBundle ℂ ℂ G]
  [VectorBundle ℝ ℂ G] [ContMDiffVectorBundle ∞ ℂ G 𝓘(ℝ,ℂ)]
variable (μ : Bundle.TotalSpace ℂ E → SurfaceCotangentTotal (Y:=Y)) (hμ : IsSurfaceSpinSquare E μ)
    (ν : Bundle.TotalSpace ℂ F → SurfaceCotangentTotal (Y:=Y)) (hν : IsSurfaceSpinSquare F ν)
    (ξ : Bundle.TotalSpace ℂ G → SurfaceCotangentTotal (Y:=Y)) (hξ : IsSurfaceSpinSquare G ξ)

theorem surfaceSpinDifferenceH1_zero_iff_regular_winding_agrees :
    surfaceSpinDifferenceH1 E F μ ν hμ hν=0 ↔ ∀ k : RegularSpinCurve Y,
      ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (fun t : ℝ=>k.map (t : OrientationCircle)) →
      k.spinValue E μ hμ=k.spinValue F ν hν := by
  classical
  constructor
  · intro h k _
    have eq := surfaceCurveSpinValue_add_difference E F μ ν hμ hν k.map k.smooth k.regular
    rw [h] at eq
    change k.spinValue F ν hν=k.spinValue E μ hμ+0 at eq
    simpa using eq.symm
  · intro a
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    change surfaceSpinDifferenceH1 E F μ ν hμ hν c=0
    obtain ⟨k,_,smooth,eq⟩ := surfaceSingularH1_representedByRegularSmoothClosedCurve
      (Classical.choice (inferInstance : Nonempty Y)) c
    have d := surfaceCurveSpinValue_add_difference E F μ ν hμ hν k.map k.smooth k.regular
    rw [eq] at d
    have old := a k smooth
    change surfaceCurveSpinValue E μ hμ k.map k.smooth k.regular=surfaceCurveSpinValue F ν hν k.map k.smooth k.regular at old
    rw [←old] at d
    exact add_left_cancel (a:=surfaceCurveSpinValue E μ hμ k.map k.smooth k.regular) (by simpa only [add_zero] using d.symm)

theorem surfaceSpinDifferenceH1_cocycle :
    surfaceSpinDifferenceH1 E G μ ξ hμ hξ=
      surfaceSpinDifferenceH1 E F μ ν hμ hν+surfaceSpinDifferenceH1 F G ν ξ hν hξ := by
  classical
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  change surfaceSpinDifferenceH1 E G μ ξ hμ hξ c=surfaceSpinDifferenceH1 E F μ ν hμ hν c+surfaceSpinDifferenceH1 F G ν ξ hν hξ c
  obtain ⟨k,_,_,eq⟩ := surfaceSingularH1_representedByRegularSmoothClosedCurve
    (Classical.choice (inferInstance : Nonempty Y)) c
  have EF := surfaceCurveSpinValue_add_difference E F μ ν hμ hν k.map k.smooth k.regular
  have FG := surfaceCurveSpinValue_add_difference F G ν ξ hν hξ k.map k.smooth k.regular
  have EG := surfaceCurveSpinValue_add_difference E G μ ξ hμ hξ k.map k.smooth k.regular
  rw [eq] at EF FG EG
  rw [EF,add_assoc] at FG
  exact add_left_cancel (EG.symm.trans FG)

end TwoAxisHelicoid.Paper
