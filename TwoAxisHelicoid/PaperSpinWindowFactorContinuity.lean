import TwoAxisHelicoid.PaperSpinWindowMultiplierFormula
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Complex Bundle Topology Module
open scoped Topology Manifold ContDiff Bundle SmoothPlanarSpin SpinMarked
local notation "Cp" => 𝓘(ℂ,ℂ)
local notation "Rp" => 𝓘(ℝ,ℂ)
set_option maxHeartbeats 1000000
attribute [local irreducible] SpinPhysicalChartWindow.plane spinCenteredPlaneChart
variable {X Z:Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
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

theorem SpinPhysicalWindowGauges.multiplier_continuous (q:Icc T.l T.u) (n:ℕ) (i j:B.index) (z:ℂ)
    (h:z∈((B.chart (T.read q) i).symm.trans (B.chart (T.read q) j)).source) :
    ContinuousAt (fun r=>((G.fiber src sq inRef avoid r).system n).factor () i j z) q := by
  by_cases eq:i=j
  · subst j
    exact (continuousAt_const (y:=(1:ℂ))).congr_of_eventuallyEq (Eventually.of_forall fun t=>G.multiplier_self src sq inRef avoid t n i z)
  have hz:z∈ball 0 (2*(B.window i).radius):=h.1
  let x (t:Icc T.l T.u):X:=(B.chart (T.read t) i).symm z
  let w (t:Icc T.l T.u):ℂ:=B.chart (T.read t) j (x t)
  have hw:w q∈ball 0 (2*(B.window j).radius):=(B.chart (T.read q) j).map_source h.2
  let zi:spinWindowDisk S B i:=⟨z,ball_subset_closedBall hz⟩
  have cx:Continuous x:=(spinClosedWindowPoint_continuous B T i).comp (continuous_id.prodMk (continuous_const (y:=zi)))
  have cw:ContinuousAt w q:=(B.change_continuous (T.read q) i j z h).comp T.read_continuous.continuousAt
  have cf:ContinuousAt (fun t=>spinOldFrameChange A i.1 j.1 (x t)) q:=by
    let := A.fb
    let := A.vb
    let := A.ha
    let d (k:X):=trivializationAt ℂ E k
    have e:x q∈(d i.1).baseSet∩(d j.1).baseSet:=⟨inRef _ (spinClosedWindowPoint_in_source B T i (q,zi)),inRef _ h.2.1⟩
    exact ((spin_reference_transition_continuous E i.1 j.1).continuousAt
      (((d i.1).open_baseSet.inter (d j.1).open_baseSet).mem_nhds e)).comp cx.continuousAt
  have cj:ContinuousAt (fun t=>G.factor j t (w t)) q:=(spinDiskScale_continuousAt (G.scale j) q hw).comp (f:=fun t=>(t,w t)) (continuousAt_id.prodMk cw)
  have ci:ContinuousAt (fun t=>G.factor i t z) q:=(spinDiskScale_continuousAt (G.scale i) q hz).comp (f:=fun t=>(t,z)) (continuousAt_id.prodMk continuousAt_const)
  let wj:spinWindowDisk S B j:=⟨w q,ball_subset_closedBall hw⟩
  let v:Icc T.l T.u × spinWindowDisk S B i × spinWindowDisk S B j:=(q,zi,wj)
  have same:v∈spinClosedTransitionPairs (spinClosedWindowPoint B T) i j:= ((B.chart (T.read q) j).left_inv h.2).symm
  have nz:spinMarkedPower B n j (w q)≠0:=spinWindowPower_ne_on_overlap avoid n i j eq v same
  have reg:= (continuousAt_const (y:=spinMarkedPower B n i z)).div ((spinMarkedPower_continuous (B:=B) n j).continuousAt.comp cw) nz
  apply (reg.mul ((cj.div ci (G.factor_nz i q z)).mul cf)).congr_of_eventuallyEq
  exact Eventually.of_forall fun t=>G.multiplier_formula src sq inRef avoid t n i j eq z hz

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinPhysicalWindowGauges.multiplier_continuous
