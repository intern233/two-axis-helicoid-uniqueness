import TwoAxisHelicoid.PaperSpinMarkedTimeSquares
import TwoAxisHelicoid.PaperSpinPhysicalMarkingCoefficient

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Complex Bundle
open scoped Topology Manifold ContDiff Bundle SmoothPlanarSpin SpinMarked
local notation "Cp" => 𝓘(ℂ,ℂ)
local notation "Rp" => 𝓘(ℝ,ℂ)
set_option maxHeartbeats 800000
attribute [local irreducible] SpinPhysicalChartWindow.plane spinCenteredPlaneChart

variable {X Z:Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold Cp ω X] [TopologicalSpace Z] {F:X→Z}
variable (S:SpinMarkedHolomorphicCover F) (src:∀ x,SpinReferenceAnalytic (S.patch x).src)
variable (E:X→Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [∀ b,Module ℝ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E]
    (μ:Bundle.TotalSpace ℂ E→SurfaceCotangentTotal (Y:=X)) (sq:IsSurfaceSpinSquare E μ)

include sq in
theorem spinTime_physical_unit_square (j:X) {p:ℝ} (W:SpinPhysicalChartWindow (S.patch j) p)
    (t:Icc (0:ℝ) 1) (ht:t.1∈W.time) (s₀:∀ x,E x) (a:ℂ→ℂ) :
    let u:W.time:=⟨t.1,ht⟩
    let e:OpenPartialHomeomorph (S.Fiber t) ℂ:=W.chart u
    let η:=fun x=>nativeSpinSquareFiber E μ x (s₀ x)
    (∀ z∈e.target,(a z)^2*(nativePunctureFormCoefficient η (S.patch j).src ((W.plane u).symm z) *
      spinMarkDz (fderiv ℝ (W.plane u).symm z))=1) →
    ∀ z∈e.target,nativeSpinSquareFiber (spinTimeLine S src t E) (spinTimeSquare S src t E μ)
      (e.symm z) (a z • s₀ (S.forget t (e.symm z))) (mfderiv Cp Cp e.symm z (1:ℂ))=1 := by
  intro u e η normalized z hz
  let y:=e.symm z
  let sqT:=spinTime_is_square S src t E μ sq
  let v:spinTimeLine S src t E y:=s₀ (S.forget t y)
  have hom:=sqT.2.1 y (a z) v
  have eval:=congrArg (fun K:ℂ→L[ℂ]ℂ=>K (mfderiv Cp Cp e.symm z (1:ℂ))) hom
  have geom:=S.physical_spin_coefficient src j W t ht η z hz
  change nativeSpinSquareFiber _ _ y (a z • v) _ =
    (a z)^2 * nativePunctureFormCoefficient (fun w=>spinMarkCotangentPull (S.forget t) w (η (S.forget t w))) e z at eval
  exact eval.trans ((congrArg ((a z)^2 * ·) geom).trans (normalized z hz))

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinTime_physical_unit_square
