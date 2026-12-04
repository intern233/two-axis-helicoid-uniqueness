import TwoAxisHelicoid.PaperSpinMarkedPoleWindow
import TwoAxisHelicoid.PaperSpinClosedOverlapFactors
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Complex Bundle Topology Module
open scoped Topology Manifold ContDiff Bundle SmoothPlanarSpin SpinMarked
local notation "Cp" => 𝓘(ℂ,ℂ)
local notation "Rp" => 𝓘(ℝ,ℂ)
set_option maxHeartbeats 900000
variable {X Z:Type} [TopologicalSpace X] [T2Space X] [ConnectedSpace X] [CompactSpace X]
    [ChartedSpace ℂ X] [IsManifold Cp ω X] [TopologicalSpace Z] {F:X→Z}
    {S:SpinMarkedHolomorphicCover F} (src:∀ x,SpinReferenceAnalytic (S.patch x).src) {mark:X} {p:Icc (0:ℝ) 1}
    {B:SpinFinitePhysicalWindow S.patch mark p.1} {T:SpinClosedTimeWindow p B.time}
variable {E:X→Type*} [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] {μ:Bundle.TotalSpace ℂ E→SurfaceCotangentTotal (Y:=X)}
    {A:SpinHolomorphicAtlas E μ} (G:SpinPhysicalWindowGauges S B T E μ A)
variable [∀ b,Module ℝ (E b)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E Rp]
    (sq:IsSurfaceSpinSquare E μ)
    (inRef:letI:=A.fb; ∀ j,(S.patch j).src.source⊆(trivializationAt ℂ E j).baseSet)
    (avoid:∀ x,x≠mark→mark∉(S.patch x).src.source)

def SpinPhysicalWindowGauges.fiber (t:Icc T.l T.u) : OriginalCompactSpinFiber B.index := by
  let Y:=S.Fiber (T.point t)
  let L:=spinTimeLine S src (T.point t) E
  let m:=spinTimeSquare S src (T.point t) E μ
  let hs:=spinTime_is_square S src (T.point t) E μ sq
  let D:SpinHolomorphicAtlas L m:=(spinHolomorphicAtlas_exists L m hs).some
  exact {
    Y:=Y
    E:=L
    square:=m
    spin:=hs
    atlas:=D
    point:=mark
    charts:=G.poleCharts src sq inRef avoid t D
    normalized:=G.pole_unit src sq inRef avoid t D }

theorem SpinPhysicalWindowGauges.fiber_dimension (t:Icc T.l T.u) :
    (G.fiber src sq inRef avoid t).dimension=finrank ℂ (surfaceOriginalSpinH0 _ _ (spinTime_is_square S src (T.point t) E μ sq)) := rfl

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinPhysicalWindowGauges.fiber
