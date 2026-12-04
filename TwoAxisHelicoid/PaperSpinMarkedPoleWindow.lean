import TwoAxisHelicoid.PaperSpinTimeFiberCoordinates
import TwoAxisHelicoid.PaperSpinClosedWindowPoints
import TwoAxisHelicoid.PaperOriginalSpinFamilyDeformation

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Complex Bundle Topology
open scoped Topology Manifold ContDiff Bundle SmoothPlanarSpin SpinMarked
local notation "Cp" => 𝓘(ℂ,ℂ)
local notation "Rp" => 𝓘(ℝ,ℂ)
set_option maxHeartbeats 850000
attribute [local irreducible] SpinPhysicalChartWindow.plane spinCenteredPlaneChart
variable {X Z:Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold Cp ω X] [TopologicalSpace Z] {F:X→Z}
    {S:SpinMarkedHolomorphicCover F} (src:∀ x,SpinReferenceAnalytic (S.patch x).src) {mark:X} {p:Icc (0:ℝ) 1}
    {B:SpinFinitePhysicalWindow S.patch mark p.1} {T:SpinClosedTimeWindow p B.time}
variable {E:X→Type*} [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] {μ:Bundle.TotalSpace ℂ E→SurfaceCotangentTotal (Y:=X)}
    {A:SpinHolomorphicAtlas E μ} (G:SpinPhysicalWindowGauges S B T E μ A)
variable [∀ b,Module ℝ (E b)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E]
    (sq:IsSurfaceSpinSquare E μ)
    (inRef:letI:=A.fb; ∀ j,(S.patch j).src.source⊆(trivializationAt ℂ E j).baseSet)
    (avoid:∀ x,x≠mark→mark∉(S.patch x).src.source)

def SpinPhysicalWindowGauges.poleCharts (t:Icc T.l T.u)
    (A':SpinHolomorphicAtlas (spinTimeLine S src (T.point t) E) (spinTimeSquare S src (T.point t) E μ)) :
    letI := A'.fb
    OriginalSpinPoleCharts (spinTimeLine S src (T.point t) E) (show S.Fiber (T.point t) from mark) B.index := by
  let := A'.fb
  exact {
    mark:=spinWindowMarkedIndex B
    chart:=spinWindowChart B T t
    maximal:=fun i=>IsManifold.subset_maximalAtlas (show S.member (T.point t).1 (spinWindowChart B T t i) from
      ⟨i.1,p.1,B.window i,B.reads i (T.legal t.2),rfl⟩)
    cover:=B.covers_chart (T.read t)
    center:=spinWindowCenter B T (spinWindowMarkedIndex B) t
    origin:=spinWindowCenter_coordinate B T (spinWindowMarkedIndex B) t
    avoid:=fun i neq h=>avoid i.1 (fun eq=>neq (Subtype.ext eq)) h.1
    scalar:=fun i x=>G.read src t i x
    frameHolomorphic:=fun i=>G.frame_holomorphic src sq inRef t i A' }

theorem SpinPhysicalWindowGauges.pole_unit (t:Icc T.l T.u)
    (A':SpinHolomorphicAtlas (spinTimeLine S src (T.point t) E) (spinTimeSquare S src (T.point t) E μ)) :
    letI := A'.fb
    let C:=G.poleCharts src sq inRef avoid t A'
    let d:=C.chart C.mark
    ∀ᶠ z in 𝓝 (0:ℂ),nativeSpinSquareFiber _ (spinTimeSquare S src (T.point t) E μ) (d.symm z) (C.frame C.mark (d.symm z))
      (mfderiv Cp Cp d.symm z (1:ℂ))=1 := by
  let i:=spinWindowMarkedIndex B
  let d:=spinWindowChart B T t i
  have value:=spinTime_physical_unit_square S src E μ sq i.1 (B.window i) (T.point t) (B.reads i (T.legal t.2))
    (letI:=A.fb; bundleUnitFrame E i.1) (G.factor i t) (G.factor_normalization t i)
  have h0:(0:ℂ)∈d.target:=by
    change 0∈ball (0:ℂ) (2*(B.window i).radius)
    exact mem_ball_self (by linarith [(B.window i).radius_pos])
  filter_upwards [d.open_target.mem_nhds h0] with z hz
  change nativeSpinSquareFiber _ (spinTimeSquare S src (T.point t) E μ) (d.symm z)
      ((G.read src t i (d.symm z)).symm 1) _=1
  have fr:=G.read_frame src t i (d.symm z) (inRef i.1 (d.map_target hz).1)
  change (G.read src t i (d.symm z)).symm 1=G.factor i t (d (d.symm z)) • _ at fr
  rw [d.right_inv hz] at fr
  rw [fr]
  exact value z hz

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinPhysicalWindowGauges.poleCharts
#print axioms TwoAxisHelicoid.Paper.SpinPhysicalWindowGauges.pole_unit
