import TwoAxisHelicoid.PaperSpinWindowMultiplierFormula
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Complex Bundle Topology Module
open scoped Topology Manifold ContDiff Bundle SmoothPlanarSpin SpinMarked
local notation "Cp" => 𝓘(ℂ,ℂ)
local notation "Rp" => 𝓘(ℝ,ℂ)
set_option maxHeartbeats 1200000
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

/-- The genuine pole-chart data of every marked spin fiber have one uniform
core multiplier bound over this entire closed time interval. -/
theorem SpinPhysicalWindowGauges.core_cover (n:ℕ) :
    ∃ c:ℝ,0<c ∧ ∀ t, ((G.fiber src sq inRef avoid t).system n).CoreCover
      (fun i=>closedBall 0 (B.window i).radius) c () := by
  obtain ⟨c,one,bound⟩:=spin_family_transition_bound (spinClosedWindowPoint B T)
    (spinClosedWindowPoint_continuous B T) (spinWindowPower B T n) (spinWindowPower_continuous n)
    G.closedFrame (fun i j _=>G.closedFrame_continuous inRef i j) (spinWindowPower_ne_on_overlap avoid n)
  refine ⟨c,lt_of_lt_of_le zero_lt_one one,?_⟩
  intro t i z hz
  let e:=spinWindowChart B T t i
  change z∈e.target at hz
  let x:=e.symm z
  obtain ⟨j,hj,core⟩:=B.covers_core (T.read t) x
  let d:=spinWindowChart B T t j
  let w:=d x
  have zc:z∈spinWindowDisk S B i:=ball_subset_closedBall hz
  have wc:w∈spinWindowDisk S B j:=ball_subset_closedBall (d.map_source hj)
  let v:Icc T.l T.u × spinWindowDisk S B i × spinWindowDisk S B j:=(t,⟨z,zc⟩,⟨w,wc⟩)
  have same:v∈spinClosedTransitionPairs (spinClosedWindowPoint B T) i j:= (d.left_inv hj).symm
  refine ⟨j,⟨hz,hj⟩,core,?_⟩
  by_cases eq:i=j
  · subst j
    rw [G.multiplier_self src sq inRef avoid t n i z,norm_one]
    exact one
  have formula:=G.multiplier_formula src sq inRef avoid t n i j eq z hz
  have ci:G.factor i t z=G.scale i (t,⟨z,zc⟩):=spinDiskScale_value _ zc
  have cj:G.factor j t w=G.scale j (t,⟨w,wc⟩):=spinDiskScale_value _ wc
  rw [formula]
  change ‖spinMarkedPower B n i z/spinMarkedPower B n j w*(G.factor j t w/G.factor i t z*spinOldFrameChange A i.1 j.1 (S.forget (T.point t) x))‖≤c
  rw [ci,cj]
  exact bound i j eq v same

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinPhysicalWindowGauges.core_cover
