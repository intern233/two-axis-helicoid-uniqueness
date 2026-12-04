import TwoAxisHelicoid.PaperSpinPrincipalCutChart

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Bundle Complex MeasureTheory
open scoped Topology Manifold ContDiff

theorem spinPrincipalNumerator_add (n : ℕ) (a b : Module.Dual ℂ (SpinJetSide n)) (z : ℂ) :
    spinPrincipalNumerator n (a+b) z=spinPrincipalNumerator n a z+spinPrincipalNumerator n b z := by
  simp [spinPrincipalNumerator,spinPolePolynomial,add_mul,Finset.sum_add_distrib]

theorem spinPrincipalNumerator_smul (n : ℕ) (r : ℂ) (a : Module.Dual ℂ (SpinJetSide n)) (z : ℂ) :
    spinPrincipalNumerator n (r • a) z=r*spinPrincipalNumerator n a z := by
  simp [spinPrincipalNumerator,spinPolePolynomial,Finset.mul_sum,mul_assoc]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable {E : Y → Type*} [∀ b, TopologicalSpace (E b)] [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E]
variable {p : Y} {d : OpenPartialHomeomorph Y ℂ} {u : ∀ y,E y} (C : SpinPrincipalCutChart E p d u)
  (n : ℕ) (ell : Module.Dual ℂ (SpinJetSide n))

def spinCutPolar (z : ℂ) : ℂ := C.cut z * spinPlanePolarCoefficient (u:=u) (p:=p) (d:=d) n ell z
def spinCutPolarDbar (z : ℂ) : ℂ := spinDbar C.cut z * spinPlanePolarCoefficient (u:=u) (p:=p) (d:=d) n ell z

omit [IsManifold 𝓘(ℂ) ω Y] in
theorem spinCutPolar_support : Function.support (spinCutPolar C n ell)⊆tsupport C.cut := by
  exact fun _ hs=>subset_closure (fun no=> hs (by simp [spinCutPolar,no]))

omit [IsManifold 𝓘(ℂ) ω Y] in
theorem spinCutPolarDbar_near_center : spinCutPolarDbar C n ell =ᶠ[𝓝 (chartAt ℂ p p)] 0 := by
  filter_upwards [C.one.eventually_nhds] with z hz
  change C.cut =ᶠ[𝓝 z] (fun _=>1) at hz
  have eq := hz.fderiv_eq (𝕜:=ℝ)
  simp [spinCutPolarDbar,spinDbar,eq]

omit [IsManifold 𝓘(ℂ) ω Y] in
theorem spinCutPolarDbar_support : Function.support (spinCutPolarDbar C n ell)⊆tsupport C.cut := by
  intro z hz
  by_contra out
  have eq := (notMem_tsupport_iff_eventuallyEq.mp out).fderiv_eq (𝕜:=ℝ)
  apply hz
  simp [spinCutPolarDbar,spinDbar,eq]

variable (hd : d∈IsManifold.maximalAtlas 𝓘(ℂ) ω Y) (hp : p∈d.source) (h0 : d p=0)

include hd hp h0 in
theorem spinCutPolarDbar_smooth : ContDiff ℝ ∞ (spinCutPolarDbar C n ell) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases special : z=chartAt ℂ p p
  · subst z
    exact contDiffAt_const.congr_of_eventuallyEq (spinCutPolarDbar_near_center C n ell)
  by_cases inside : z∈C.V
  · exact (spinDbar_smoothAt C.smooth.contDiffAt).mul
      ((spinPlanePolarCoefficient_analytic_off C hd hp h0 n ell z inside special).contDiffAt.restrict_scalars ℝ)
  · have outer : z∉tsupport C.cut := fun h=>inside (C.inside h)
    apply (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport C.cut).isOpen_compl.mem_nhds outer] with w hw
    exact Function.notMem_support.mp (fun nz=>hw (spinCutPolarDbar_support C n ell nz))

include hd hp h0 in
theorem spinCutPolar_differential_off (z : ℂ) (ne : z≠chartAt ℂ p p) :
    ContDiffAt ℝ ∞ (spinCutPolar C n ell) z ∧ spinDbar (spinCutPolar C n ell) z=spinCutPolarDbar C n ell z := by
  by_cases inside : z∈C.V
  · let a := spinPlanePolarCoefficient (u:=u) (p:=p) (d:=d) n ell
    have h : AnalyticAt ℂ a z := spinPlanePolarCoefficient_analytic_off C hd hp h0 n ell z inside ne
    have dr := (h.differentiableAt.restrictScalars ℝ)
    have zero := (spinDbar_eq_zero_iff dr).2 h.differentiableAt
    refine ⟨C.smooth.contDiffAt.mul (h.contDiffAt.restrict_scalars ℝ),?_⟩
    change spinDbar (fun w=>C.cut w*a w) z=spinDbar C.cut z*a z
    rw [spinDbar_product (C.smooth.differentiable (by simp) _) dr,zero,mul_zero,zero_add,mul_comm]
  · have outer : z∉tsupport C.cut := fun h=>inside (C.inside h)
    have eq : spinCutPolar C n ell =ᶠ[𝓝 z] 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp outer] with w hw
      change C.cut w=0 at hw
      simp [spinCutPolar,hw]
    refine ⟨contDiffAt_const.congr_of_eventuallyEq eq,?_⟩
    have eq' := eq.fderiv_eq (𝕜:=ℝ)
    rw [Function.notMem_support.mp (fun h=>outer (spinCutPolarDbar_support C n ell h))]
    simp [spinDbar,eq']

variable [T2Space Y] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)] [VectorBundle ℂ ℂ E] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)]
variable (P : SpinDbarPatchCover E)

def spinPolarSource (C : SpinPrincipalCutChart E p d u) (n : ℕ) (ell : Module.Dual ℂ (SpinJetSide n))
    (hd : d∈IsManifold.maximalAtlas 𝓘(ℂ) ω Y) (hp : p∈d.source) (h0 : d p=0) : spinDbarSmoothData P := by
  let a := spinCutPolarDbar C n ell
  let ka := tsupport C.cut
  have reg := spinCutPolarDbar_smooth C n ell hd hp h0
  let h : C(Unit × ℂ,ℂ) := ⟨fun x=>a x.2,reg.continuous.comp continuous_snd⟩
  let hu := fun (_ : Unit) (z : ℂ) (hz : z∉ka)=>Function.notMem_support.mp (fun x=>hz (spinCutPolarDbar_support C n ell x))
  let f := spinDbarPushFamily P p ka C.compact (spinPrincipalCutChart_insideJoint C) h hu ()
  refine ⟨f,?_⟩
  intro q y hq
  apply (spinDbarPushedCoeff_smoothAt p q y hq ka C.compact (spinPrincipalCutChart_insideJoint C) a reg (spinCutPolarDbar_support C n ell)).congr_of_eventuallyEq
  filter_upwards [spinDbarNear_chart_pair q q y hq hq] with z hz
  exact spinDbarRead_push P p q _ hz.2.1 ka C.compact (spinPrincipalCutChart_insideJoint C) h hu ()

theorem spinPolarSource_read (q y : Y) (hq : y∈spinLocalChartDomain E q) :
    spinDbarRead P (spinPolarSource P C n ell hd hp h0).val q y =
      spinDbarPushCoeff (E:=E) p q (fun (_ : Unit) z=>spinCutPolarDbar C n ell z) () y := by
  unfold spinPolarSource
  apply spinDbarRead_push P p q y hq

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinCutPolar_differential_off
#print axioms TwoAxisHelicoid.Paper.spinPolarSource_read
