import TwoAxisHelicoid.PaperSpinDbarPatchCover
import TwoAxisHelicoid.PlaneChartOrientationCocycle

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Function Bundle
open scoped Topology Manifold ContDiff ComplexConjugate

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable (E : Y → Type*) [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)]

/-- The transition multiplying a Dolbeault coefficient from chart q to chart p. -/
def spinDbarCoefficientTransition (p q y : Y) : ℂ :=
  bundleSectionLocalCoefficient E (bundleUnitFrame E q) p p (chartAt ℂ p y) *
    conj (deriv ((chartAt ℂ p).symm.trans (chartAt ℂ q)) (chartAt ℂ p y))

omit [IsManifold 𝓘(ℂ) ω Y] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)] in
private theorem spinFrameCoeff_eq (p q y : Y) (hp : y∈spinLocalChartDomain E p) :
    bundleSectionLocalCoefficient E (bundleUnitFrame E q) p p (chartAt ℂ p y) =
    (trivializationAt ℂ E p).linearEquivAt ℂ y hp.2 (bundleUnitFrame E q y) := by
  unfold bundleSectionLocalCoefficient
  rw [(chartAt ℂ p).left_inv hp.1]
  rfl

omit [IsManifold 𝓘(ℂ) ω Y] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)] in
theorem spinDbarCoefficientTransition_self (p y : Y) (hp : y∈spinLocalChartDomain E p) :
    spinDbarCoefficientTransition E p p y=1 := by
  let d := chartAt ℂ p
  have eq : (d.symm.trans d : ℂ → ℂ) =ᶠ[𝓝 (d y)] id := by
    filter_upwards [d.open_target.mem_nhds (d.map_source hp.1)] with w hw
    exact d.right_inv hw
  have der := eq.deriv_eq.trans (deriv_id _)
  let A := (trivializationAt ℂ E p).linearEquivAt ℂ y hp.2
  change spinDbarCoefficientTransition E p p y=1
  rw [spinDbarCoefficientTransition,spinFrameCoeff_eq E p p y hp]
  change A (A.symm 1) * conj (deriv (d.symm.trans d) (d y))=1
  rw [A.apply_symm_apply,der]
  simp

omit [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)] in
theorem spinDbarCoefficientTransition_comp (p q r y : Y) (hp : y∈spinLocalChartDomain E p)
    (hq : y∈spinLocalChartDomain E q) (hr : y∈spinLocalChartDomain E r) :
    spinDbarCoefficientTransition E p q y * spinDbarCoefficientTransition E q r y =
    spinDbarCoefficientTransition E p r y := by
  let c := chartAt ℂ p
  let d := chartAt ℂ q
  let e := chartAt ℂ r
  let A := (trivializationAt ℂ E p).linearEquivAt ℂ y hp.2
  let B := (trivializationAt ℂ E q).linearEquivAt ℂ y hq.2
  let u := bundleUnitFrame E r y
  have span : u = (B u) • B.symm 1 := by
    apply B.injective
    rw [map_smul,B.apply_symm_apply]
    exact (mul_one _).symm
  have frame : A (B.symm 1)* B u = A u := by
    conv_rhs => rw [span,map_smul]
    exact mul_comm _ _
  let f := c.symm.trans d
  let g := d.symm.trans e
  have fz : f (c y)=d y := congrArg d (c.left_inv hp.1)
  have fm := planeChart_transition_source hp.1 hq.1
  have gm := planeChart_transition_source hq.1 hr.1
  have atlas (i : Y) := IsManifold.chart_mem_maximalAtlas (I:=𝓘(ℂ)) (n:=ω) i
  have fd := (complexAtlas_realized_transition (atlas p) (atlas q) fm).analyticAt.differentiableAt
  have gd : DifferentiableAt ℂ g (f (c y)) := fz ▸ (complexAtlas_realized_transition (atlas q) (atlas r) gm).analyticAt.differentiableAt
  have eq : g ∘ f =ᶠ[𝓝 (c y)] (c.symm.trans e) := by
    filter_upwards [f.open_source.mem_nhds fm] with w hw
    change e (d.symm (d (c.symm w)))=e (c.symm w)
    exact congrArg e (d.left_inv (show c.symm w ∈ d.source from hw.2))
  have dd := (deriv_comp (c y) gd fd).symm.trans eq.deriv_eq
  rw [fz] at dd
  simp only [spinDbarCoefficientTransition,spinFrameCoeff_eq E p q y hp,spinFrameCoeff_eq E q r y hq,
    spinFrameCoeff_eq E p r y hp]
  change (A (B.symm 1) * conj (deriv f (c y))) * (B u * conj (deriv g (d y))) =
    A u * conj (deriv (c.symm.trans e) (c y))
  rw [← dd,map_mul,← frame]
  ring

theorem spinDbarCoefficientTransition_smoothAt (p q y : Y)
    (hp : y∈spinLocalChartDomain E p) (hq : y∈spinLocalChartDomain E q) :
    ContDiffAt ℝ ∞ (fun z=>spinDbarCoefficientTransition E p q ((chartAt ℂ p).symm z)) ((chartAt ℂ p) y) := by
  let c := chartAt ℂ p
  let d := chartAt ℂ q
  let e := trivializationAt ℂ E p
  let a := bundleSectionLocalCoefficient E (bundleUnitFrame E q) p p
  let h := c.symm.trans d
  have atlas (i : Y) := IsManifold.chart_mem_maximalAtlas (I:=𝓘(ℂ)) (n:=ω) i
  have ht := c.map_source hp.1
  have idy := c.left_inv hp.1
  have hol : AnalyticAt ℂ h (c y) := (complexAtlas_realized_transition (atlas p) (atlas q)
    (planeChart_transition_source hp.1 hq.1)).analyticAt
  have unit := bundleUnitFrame_holomorphic E q y hq.2
  have coords := (e.contMDiffAt_section_iff hp.2).1 unit
  have written : AnalyticAt ℂ a (c y) := by
    unfold a bundleSectionLocalCoefficient
    apply ContDiffAt.analyticAt
    apply ContMDiffAt.contDiffAt
    exact (idy ▸ coords).comp _ (contMDiffAt_symm_of_mem_maximalAtlas (atlas p) ht)
  have orig : ContDiffAt ℝ ∞ (fun z=>a z*conj (deriv h z)) (c y) :=
    (written.contDiffAt.restrict_scalars ℝ).mul
      (Complex.conjCLE.contDiff.contDiffAt.comp _ ((hol.deriv.contDiffAt).restrict_scalars ℝ))
  apply orig.congr_of_eventuallyEq
  filter_upwards [c.open_target.mem_nhds ht] with z hz
  change a (c (c.symm z)) * conj (deriv h (c (c.symm z))) = _
  rw [c.right_inv hz]

theorem spinDbarCoefficientTransition_continuousAt (p q y : Y)
    (hp : y∈spinLocalChartDomain E p) (hq : y∈spinLocalChartDomain E q) :
    ContinuousAt (spinDbarCoefficientTransition E p q) y := by
  let c := chartAt ℂ p
  have sm := (spinDbarCoefficientTransition_smoothAt E p q y hp hq).continuousAt.comp (c.continuousAt hp.1)
  apply sm.congr_of_eventuallyEq
  filter_upwards [c.open_source.mem_nhds hp.1] with x hx
  exact (congrArg (spinDbarCoefficientTransition E p q) (c.left_inv hx)).symm

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinDbarCoefficientTransition_comp
#print axioms TwoAxisHelicoid.Paper.spinDbarCoefficientTransition_smoothAt
