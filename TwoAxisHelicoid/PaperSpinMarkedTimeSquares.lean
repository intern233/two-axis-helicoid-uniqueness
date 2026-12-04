import TwoAxisHelicoid.PaperSpinMarkedGeometricArf
import TwoAxisHelicoid.PaperSpinArbitraryCoordinatePull
import TwoAxisHelicoid.PaperSpinMarkedRealOrientation
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Bundle Module
open scoped Manifold ContDiff Bundle Topology SmoothPlanarSpin SpinMarked
local notation "Rp" => 𝓘(ℝ,ℂ)
local notation "Cp" => 𝓘(ℂ,ℂ)
set_option maxHeartbeats 1000000

theorem spinMarkPart_restrict (L:ℂ→L[ℂ]ℂ) : spinMarkPart (L.restrictScalars ℝ)=L := by
  have h:= (spinMark_coefficients (a:=L 1) (b:=0) (L:=L.restrictScalars ℝ) (fun z=>by simp [spinMark_line_scalar L z])).1
  apply ContinuousLinearMap.ext
  intro z
  change spinMarkDz (L.restrictScalars ℝ)*z=L z
  rw [h,←spinMark_line_scalar L z]

variable {X Z:Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold Cp ω X] [TopologicalSpace Z] {F:X→Z}
variable (S:SpinMarkedHolomorphicCover F) (src:∀ x,SpinReferenceAnalytic (S.patch x).src)
    (t:Icc (0:ℝ) 1)

abbrev spinTimeMap := (S.realDiffeomorph src t).toContMDiffMap
abbrev spinTimeLine (E:X→Type*) := spinTimeMap S src t *ᵖ E

variable (E:X→Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [∀ b,Module ℝ (E b)] [∀ b,IsScalarTower ℝ ℂ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E Rp]
    (μ:Bundle.TotalSpace ℂ E→SurfaceCotangentTotal (Y:=X)) (sq:IsSurfaceSpinSquare E μ)

def spinTimeSquare : TotalSpace ℂ (spinTimeLine S src t E)→SurfaceCotangentTotal (Y:=S.Fiber t) :=
  spinMarkedPullbackSquare (spinTimeMap S src t) E μ

include sq in
omit [ContMDiffVectorBundle ∞ ℂ E Rp] [∀ b,IsScalarTower ℝ ℂ (E b)] in
theorem spinTime_is_square : IsSurfaceSpinSquare (spinTimeLine S src t E) (spinTimeSquare S src t E μ) :=
  spinMarkedPullback_is_square (spinTimeMap S src t) E (S.marking_orientation src t) μ sq

theorem spinTime_Arf [CompactSpace X] [ConnectedSpace X] [T2Space X] :
    compactSurfaceSpinArf _ _ (spinTime_is_square S src t E μ sq)=compactSurfaceSpinArf E μ sq :=
  spinMarked_Arf_natural (S.realDiffeomorph src t) E (S.marking_orientation src t) μ sq

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinTime_is_square
#print axioms TwoAxisHelicoid.Paper.spinTime_Arf
