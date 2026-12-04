import TwoAxisHelicoid.PaperSpinReferenceFrameCoefficient
import TwoAxisHelicoid.PaperSpinPhysicalInverseFamily
import TwoAxisHelicoid.PaperSpinParameterBoxRoots

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Complex Metric Topology Bundle
open scoped ContDiff Manifold
set_option maxHeartbeats 800000
attribute [local irreducible] SpinPhysicalChartWindow.plane spinCenteredPlaneChart

variable {X Z:Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace Z]
    {F:X→Z} {B:SpinMarkedSurfacePatch F} {p:ℝ} (W:SpinPhysicalChartWindow B p)
variable (E:X→Type*) [∀ y,TopologicalSpace (E y)] [∀ y,AddCommGroup (E y)] [∀ y,Module ℂ (E y)]
    [TopologicalSpace (TotalSpace ℂ E)] (μ:TotalSpace ℂ E→SurfaceCotangentTotal (Y:=X)) (A:SpinHolomorphicAtlas E μ)

/-- Actual, jointly continuous normalizers of the spin square on the full closed
Beltrami chart box, with the coefficient computed from the original line bundle and
the Wirtinger derivative of the inverse chart. -/
theorem SpinPhysicalChartWindow.closed_spin_frame_normalizers_any_line
    (base:∀ v,(μ v).1=v.1) (onto:Function.Surjective μ)
    (hom:∀ x (c:ℂ) (v:E x),nativeSpinSquareFiber E μ x (c•v)=c^2 • nativeSpinSquareFiber E μ x v)
    (hd:B.src∈IsManifold.maximalAtlas 𝓘(ℂ) ω X) (x₀:X)
    {l u:ℝ} (ord:l≤u) (T:Icc l u→W.time) (ct:Continuous T) (legal:∀ s,(T s).1∈Icc 0 1) :
    letI := A.fb
    B.src.source⊆(trivializationAt ℂ E x₀).baseSet →
    let Q:=nativePunctureFormCoefficient (fun x=>nativeSpinSquareFiber E μ x (bundleUnitFrame E x₀ x)) B.src
    ∃ a:C(Icc l u × closedBall (0:ℂ) (2*W.radius),ℂ), ∀ s,
      (a s)^2*(Q ((W.plane (T s.1)).symm s.2.1)*spinMarkDz (fderiv ℝ (W.plane (T s.1)).symm s.2.1))=1 := by
  let := A.fb
  intro chart
  let P:=Icc l u × closedBall (0:ℂ) (2*W.radius)
  let t (s:P):=T s.1
  let z (s:P):ℂ:=s.2.1
  let v (s:P):=(W.plane (t s)).symm (z s)
  have ti:Continuous t:=ct.comp continuous_fst
  have cz:Continuous z:=continuous_subtype_val.comp continuous_snd
  have cv:Continuous v:=W.plane_inverse_joint.comp (ti.prodMk cz)
  have ok (s:P):v s∈B.src.target:=by
    unfold v SpinPhysicalChartWindow.plane
    exact (W.inverse_valid (t s) (z s) s.2.2).1
  let Q:=nativePunctureFormCoefficient (fun x=>nativeSpinSquareFiber E μ x (bundleUnitFrame E x₀ x)) B.src
  have old (s:P):AnalyticAt ℂ Q (v s) ∧ Q (v s)≠0:=
    spin_reference_frame_coefficient E μ A base onto hom x₀ B.src hd (v s) (ok s) (chart (B.src.map_target (ok s)))
  have cQ:Continuous (fun s=>Q (v s)):=continuous_iff_continuousAt.mpr (fun s=>(old s).1.continuousAt.comp cv.continuousAt)
  let J (s:P):=spinMarkDz (fderiv ℝ (W.plane (t s)).symm (z s))
  have jac:=W.inverse_spin_coefficient t ti (fun s=>legal s.1) z cz (fun s=>s.2.2)
  let q:C(P,ℂ):=⟨fun s=>Q (v s)*J s,cQ.mul jac.1⟩
  apply spin_closed_box_normalizer ord (by linarith [W.radius_pos]) q
  exact fun s=>mul_ne_zero (old s).2 (jac.2 s)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinPhysicalChartWindow.closed_spin_frame_normalizers_any_line
