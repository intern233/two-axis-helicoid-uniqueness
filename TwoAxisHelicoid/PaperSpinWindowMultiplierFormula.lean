import TwoAxisHelicoid.PaperSpinActualWindowFiber
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Complex Bundle Topology Module
open scoped Topology Manifold ContDiff Bundle SmoothPlanarSpin SpinMarked
local notation "Cp" => 𝓘(ℂ,ℂ)
local notation "Rp" => 𝓘(ℝ,ℂ)
set_option maxHeartbeats 950000
attribute [local irreducible] SpinPhysicalChartWindow.plane spinCenteredPlaneChart
variable {X Z:Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    [ChartedSpace ℂ X] [IsManifold Cp ω X] [TopologicalSpace Z] {F:X→Z}
    {S:SpinMarkedHolomorphicCover F} (src:∀ x,SpinReferenceAnalytic (S.patch x).src) {mark:X} {p:Icc (0:ℝ) 1}
    {B:SpinFinitePhysicalWindow S.patch mark p.1} {T:SpinClosedTimeWindow p B.time}
variable {E:X→Type*} [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [TopologicalSpace (Bundle.TotalSpace ℂ E)] {μ:Bundle.TotalSpace ℂ E→SurfaceCotangentTotal (Y:=X)}
    {A:SpinHolomorphicAtlas E μ} (G:SpinPhysicalWindowGauges S B T E μ A)

def spinOldFrameChange (A:SpinHolomorphicAtlas E μ) (i j x:X) : ℂ := by
  let := A.fb
  let := A.vb
  exact spinReferenceReading E i x ((spinReferenceReading E j x).symm 1)

def spinMarkedPower (B:SpinFinitePhysicalWindow S.patch mark p.1) (n:ℕ) (i:B.index) (w:ℂ):ℂ := by
  classical
  exact if i=spinWindowMarkedIndex B then w^n else 1

omit [T2Space X] [CompactSpace X] [ConnectedSpace X] [ChartedSpace ℂ X] [IsManifold Cp ω X] in
theorem spinMarkedPower_continuous (n:ℕ) (i:B.index) : Continuous (spinMarkedPower B n i) := by
  classical
  change Continuous (fun w:ℂ=>if i=spinWindowMarkedIndex B then w^n else 1)
  by_cases h:i=spinWindowMarkedIndex B
  · simp only [h,ite_true];fun_prop
  · simp only [h,ite_false];exact continuous_const

omit [T2Space X] [CompactSpace X] [ConnectedSpace X] in
theorem SpinPhysicalWindowGauges.read_transition (t:Icc T.l T.u) (i j:B.index) (x:S.Fiber (T.point t)) :
    G.read src t i x ((G.read src t j x).symm 1)=
      G.factor j t (spinWindowChart B T t j x)/G.factor i t (spinWindowChart B T t i x) *
        spinOldFrameChange A i.1 j.1 (S.forget (T.point t) x) := by
  let := A.fb
  let := A.vb
  exact spinNormalizedReading_transition _ _ (G.factor_nz i t _) (G.factor_nz j t _)

variable [∀ b,Module ℝ (E b)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E] [ContMDiffVectorBundle ∞ ℂ E Rp]
    (sq:IsSurfaceSpinSquare E μ)
    (inRef:letI:=A.fb; ∀ j,(S.patch j).src.source⊆(trivializationAt ℂ E j).baseSet)
    (avoid:∀ x,x≠mark→mark∉(S.patch x).src.source)

theorem SpinPhysicalWindowGauges.multiplier_formula (t:Icc T.l T.u) (n:ℕ) (i j:B.index) (ne:i≠j)
    (z:ℂ) (hz:z∈(spinWindowChart B T t i).target) :
    let x:=(spinWindowChart B T t i).symm z
    let w:=spinWindowChart B T t j x
    ((G.fiber src sq inRef avoid t).system n).factor () i j z=
      spinMarkedPower B n i z / spinMarkedPower B n j w *
        (G.factor j t w/G.factor i t z * spinOldFrameChange A i.1 j.1 (S.forget (T.point t) x)) := by
  classical
  intro x w
  simp only [OriginalCompactSpinFiber.system,OriginalSpinPoleCharts.singleFiberSystem,OriginalSpinPoleCharts.multiplier,ne,ite_false]
  let K:=G.fiber src sq inRef avoid t
  let := K.baseTopology
  let := K.complexCharts
  let := K.riemann
  let := K.fiberTopology
  let := K.fiberGroup
  let := K.fiberModule
  let := K.bundleTopology
  let := K.atlas.fb
  have power (k:B.index) (v:ℂ): K.charts.power n k v=spinMarkedPower B n k v := by
    have mk:K.charts.mark=spinWindowMarkedIndex B:=rfl
    by_cases h:k=spinWindowMarkedIndex B <;> simp [OriginalSpinPoleCharts.power,spinMarkedPower,mk,h]
  rw [power,power]
  change spinMarkedPower B n i z / spinMarkedPower B n j w * G.read src t i x ((G.read src t j x).symm 1)=_
  rw [G.read_transition]
  change _ / _ * (_ / G.factor i t (spinWindowChart B T t i ((spinWindowChart B T t i).symm z)) * _)=_
  rw [(spinWindowChart B T t i).right_inv hz]

theorem SpinPhysicalWindowGauges.multiplier_self (t:Icc T.l T.u) (n:ℕ) (i:B.index) (z:ℂ) :
    ((G.fiber src sq inRef avoid t).system n).factor () i i z=1 := by
  classical
  simp [OriginalCompactSpinFiber.system,OriginalSpinPoleCharts.singleFiberSystem,OriginalSpinPoleCharts.multiplier]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinPhysicalWindowGauges.multiplier_formula
#print axioms TwoAxisHelicoid.Paper.SpinPhysicalWindowGauges.multiplier_self
