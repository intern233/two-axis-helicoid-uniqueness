import TwoAxisHelicoid.PaperSpinPhysicalWindowGauges
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Complex Bundle Topology
open scoped Topology Manifold ContDiff Bundle SmoothPlanarSpin SpinMarked
local notation "Cp" => 𝓘(ℂ,ℂ)
local notation "Rp" => 𝓘(ℝ,ℂ)
set_option maxHeartbeats 950000
attribute [local irreducible] SpinPhysicalChartWindow.plane spinCenteredPlaneChart
variable {X Z:Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold Cp ω X] [TopologicalSpace Z] {F:X→Z}
    {S:SpinMarkedHolomorphicCover F} (src:∀ x,SpinReferenceAnalytic (S.patch x).src) {mark:X} {p:Icc (0:ℝ) 1}
    {B:SpinFinitePhysicalWindow S.patch mark p.1} {T:SpinClosedTimeWindow p B.time}
variable {E:X→Type*} [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] {μ:Bundle.TotalSpace ℂ E→SurfaceCotangentTotal (Y:=X)}
    {A:SpinHolomorphicAtlas E μ} (G:SpinPhysicalWindowGauges S B T E μ A)

def spinWindowChart (B:SpinFinitePhysicalWindow S.patch mark p.1) (T:SpinClosedTimeWindow p B.time)
    (t:Icc T.l T.u) (i:B.index) : OpenPartialHomeomorph (S.Fiber (T.point t)) ℂ := B.chart (T.read t) i

def SpinPhysicalWindowGauges.read (t:Icc T.l T.u) (i:B.index) (x:S.Fiber (T.point t)) :
    spinTimeLine S src (T.point t) E x ≃ₗ[ℂ] ℂ := by
  let := A.fb
  let := A.vb
  let d:=spinWindowChart B T t i
  exact spinNormalizedReading (spinReferenceReading E i.1 (S.forget (T.point t) x)) (G.factor i t (d x)) (G.factor_nz i t (d x))

theorem SpinPhysicalWindowGauges.read_frame (t:Icc T.l T.u) (i:B.index) (x:S.Fiber (T.point t)) :
    letI := A.fb
    S.forget (T.point t) x∈(trivializationAt ℂ E i.1).baseSet →
    (G.read src t i x).symm 1=G.factor i t (spinWindowChart B T t i x) • bundleUnitFrame E i.1 (S.forget (T.point t) x) := by
  let := A.fb
  let := A.vb
  intro hx
  exact (spinNormalizedReading_frame _ (G.factor_nz i t (spinWindowChart B T t i x))).trans (congrArg (fun v:E (S.forget (T.point t) x)=> G.factor i t (spinWindowChart B T t i x) • v) (spinReferenceReading_frame E hx))

theorem SpinPhysicalWindowGauges.factor_normalization (t:Icc T.l T.u) (i:B.index) :
    letI := A.fb
    let W:=B.window i
    let w:=W.plane (spinWindowTime S B T i t)
    let η:=fun x=>nativeSpinSquareFiber E μ x (bundleUnitFrame E i.1 x)
    ∀ z∈(spinWindowChart B T t i).target, (G.factor i t z)^2*
      (nativePunctureFormCoefficient η (S.patch i.1).src (w.symm z)*spinMarkDz (fderiv ℝ w.symm z))=1 := by
  let := A.fb
  intro W w η z hz
  have closed:z∈spinWindowDisk S B i:=ball_subset_closedBall hz
  have eq:=spinDiskScale_value (G.scale i) (t:=t) closed
  change G.factor i t z=G.scale i (t,⟨z,closed⟩) at eq
  rw [eq]
  exact G.normalized i (t,⟨z,closed⟩)

variable [∀ b,Module ℝ (E b)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E]
variable (sq:IsSurfaceSpinSquare E μ)

include sq in
theorem SpinPhysicalWindowGauges.frame_holomorphic
    (inRef:letI:=A.fb; ∀ j,(S.patch j).src.source⊆(trivializationAt ℂ E j).baseSet)
    (t:Icc T.l T.u) (i:B.index) (A':SpinHolomorphicAtlas (spinTimeLine S src (T.point t) E) (spinTimeSquare S src (T.point t) E μ)) :
    letI := A'.fb
    ∀ y∈(spinWindowChart B T t i).source, ContMDiffAt Cp (𝓘(ℂ).prod 𝓘(ℂ)) ω
      (fun x=>(⟨x,(G.read src t i x).symm 1⟩:TotalSpace ℂ (spinTimeLine S src (T.point t) E))) y := by
  let e:=spinWindowChart B T t i
  have ca:ContinuousOn (G.factor i t) e.target:=fun w hw=>
    ((spinDiskScale_continuousAt (G.scale i) t hw).comp (continuousAt_const (y:=t) |>.prodMk (continuousAt_id (x:=w)))).continuousWithinAt
  have hol:=spinTime_chart_holomorphic_frame S src E μ sq A i.1 (B.window i) (T.point t) (B.reads i (T.legal t.2)) (G.factor i t) A'
    (inRef i.1) ca (G.factor_normalization t i)
  let := A'.fb
  intro y hy
  apply (hol y hy).congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hy] with x hx
  exact congrArg (fun v=>(⟨x,v⟩:TotalSpace ℂ (spinTimeLine S src (T.point t) E))) (G.read_frame src t i x (inRef i.1 hx.1))

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinPhysicalWindowGauges.frame_holomorphic
