import TwoAxisHelicoid.PaperSpinTimeChartUnitSquare
import TwoAxisHelicoid.PaperSpinReferenceFrameLift
import TwoAxisHelicoid.PaperSpinClosedDiskScales

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Complex Bundle Topology
open scoped Topology Manifold ContDiff Bundle SmoothPlanarSpin SpinMarked
local notation "Cp" => 𝓘(ℂ,ℂ)
local notation "Rp" => 𝓘(ℝ,ℂ)
set_option maxHeartbeats 1000000
attribute [local irreducible] SpinPhysicalChartWindow.plane spinCenteredPlaneChart

variable {X Z:Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold Cp ω X] [TopologicalSpace Z] {F:X→Z}
variable (S:SpinMarkedHolomorphicCover F) (src:∀ x,SpinReferenceAnalytic (S.patch x).src)
variable (E:X→Type*) [∀ b,TopologicalSpace (E b)] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
    [∀ b,Module ℝ (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E]
    (μ:Bundle.TotalSpace ℂ E→SurfaceCotangentTotal (Y:=X)) (sq:IsSurfaceSpinSquare E μ) (A₀:SpinHolomorphicAtlas E μ)

include sq in
theorem spinTime_chart_holomorphic_frame (j:X) {p:ℝ} (W:SpinPhysicalChartWindow (S.patch j) p)
    (t:Icc (0:ℝ) 1) (ht:t.1∈W.time) (a:ℂ→ℂ) (A:SpinHolomorphicAtlas (spinTimeLine S src t E) (spinTimeSquare S src t E μ)) :
    letI := A₀.fb
    (S.patch j).src.source⊆(trivializationAt ℂ E j).baseSet →
    let u:W.time:=⟨t.1,ht⟩
    let e:OpenPartialHomeomorph (S.Fiber t) ℂ:=W.chart u
    let s₀:=bundleUnitFrame E j
    let η:=fun x=>nativeSpinSquareFiber E μ x (s₀ x)
    ContinuousOn a e.target →
    (∀ z∈e.target,(a z)^2*(nativePunctureFormCoefficient η (S.patch j).src ((W.plane u).symm z) *
      spinMarkDz (fderiv ℝ (W.plane u).symm z))=1) →
    let s:=fun y:S.Fiber t=>a (e y) • s₀ (S.forget t y)
    letI := A.fb
    ∀ y∈e.source,ContMDiffAt Cp (𝓘(ℂ).prod 𝓘(ℂ)) ω (fun x=>(⟨x,s x⟩:TotalSpace ℂ (spinTimeLine S src t E))) y := by
  have square:=spinTime_physical_unit_square S src E μ sq j W t ht
  let := A₀.fb
  let := A₀.vb
  intro inside u e s₀ η ca normalized s
  have mem:e∈IsManifold.maximalAtlas Cp ω (S.Fiber t):=
    IsManifold.subset_maximalAtlas (show S.member t.1 e from ⟨j,p,W,ht,rfl⟩)
  have cont:ContinuousOn (fun y=>(⟨y,s y⟩:TotalSpace ℂ (spinTimeLine S src t E))) e.source :=
    spin_reference_frame_pullback_continuous E (S.forget t) j e.source (fun y=>a (e y))
      (S.forget t).continuous.continuousOn (ca.comp e.continuousOn e.mapsTo)
      (fun _ hy=>inside hy.1)
  have value:=square s₀ a normalized
  have cov (y:S.Fiber t) (hy:y∈e.source) :
      spinTimeSquare S src t E μ ⟨y,s y⟩=⟨y,mfderiv Cp Cp e y⟩ := by
    let z:=e y
    have hz:z∈e.target:=e.map_source hy
    have v:=value z hz
    let ξ:=nativeSpinSquareFiber (spinTimeLine S src t E) (spinTimeSquare S src t E μ) (e.symm z)
       (a z • s₀ (S.forget t (e.symm z)))
    have eq:ξ=(show ℂ→L[ℂ]ℂ from mfderiv Cp Cp e (e.symm z)):=(spin_chart_unit_iff_covector mem hz ξ).mp v
    dsimp only [ξ,z] at eq
    rw [e.left_inv hy] at eq
    exact congrArg (fun η=>(⟨y,η⟩:SurfaceCotangentTotal (Y:=S.Fiber t))) eq
  exact fun y hy=>spin_unit_chart_section_holomorphic _ _ A e mem s cont cov hy

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinTime_chart_holomorphic_frame
