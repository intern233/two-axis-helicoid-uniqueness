import TwoAxisHelicoid.PaperSpinDbarPatchExtension
import TwoAxisHelicoid.PaperSpinSmoothingError

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set MeasureTheory Filter Topology Function Bundle
open scoped Topology Manifold ContDiff

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y]
variable {E : Y → Type*} [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b,Module ℂ (E b)]
  [TopologicalSpace (Bundle.TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
  [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)]
variable (P : SpinDbarPatchCover E)

def spinDbarPlaneSource (i : P.points) : Set ℂ := (chartAt ℂ i.val) '' tsupport (P.weight i)

instance spinDbarPlaneSource_compact (i : P.points) : CompactSpace ↥(spinDbarPlaneSource P i) :=
  isCompact_iff_compactSpace.mp ((isClosed_tsupport (P.weight i)).isCompact.image_of_continuousOn
    ((chartAt ℂ i.val).continuousOn.mono (fun _ hx=>(P.inside i hx).1)))

def spinDbarPlaneSourcePoint (i : P.points) : C(↥(spinDbarPlaneSource P i),SpinDbarPatch P i) := by
  let c := chartAt ℂ i.val
  have h (w : ↥(spinDbarPlaneSource P i)) : c.symm w.val∈tsupport (P.weight i) ∧ w.val∈c.target := by
    obtain ⟨y,hy,eq⟩ := w.property
    rw [←eq,c.left_inv (P.inside i hy).1]
    exact ⟨hy,c.map_source (P.inside i hy).1⟩
  exact ⟨fun w=>⟨c.symm w.val,(h w).1⟩,
    (continuous_iff_continuousAt.mpr (fun w=>(c.continuousAt_symm (h w).2).comp continuous_subtype_val.continuousAt)).subtype_mk _⟩

/-- Restrict a genuine continuous differential coefficient to one of the finite
source patches and express it in the plane coordinate. -/
def spinDbarPlaneRestriction (i : P.points) :
    spinDbarBanachSections P →L[ℂ] C(↥(spinDbarPlaneSource P i),ℂ) :=
  (ContinuousMap.compCLM ℂ ℂ (spinDbarPlaneSourcePoint P i)).comp
    ((ContinuousLinearMap.proj i).comp (spinDbarBanachSections P).subtypeL)

def spinDbarRemainderPlaneKernel (i : P.points) : C(↥(spinDbarPlaneSource P i) × ℂ,ℂ) := by
  let cut := P.cutoff i
  let weight := fun w : ↥(spinDbarPlaneSource P i) => (P.weight i (spinDbarPlaneSourcePoint P i w) : ℂ)
  have wc : Continuous weight := Complex.continuous_ofReal.comp
    ((P.smooth i).continuous.comp (continuous_subtype_val.comp (spinDbarPlaneSourcePoint P i).continuous))
  have one (w : ↥(spinDbarPlaneSource P i)) := P.cutoff_one i w.val w.property
  let b := spinDbar cut
  have bc : Continuous b := by
    have ev (v : ℂ) := ((P.cutoff_smooth i).continuous_fderiv (by simp)).clm_apply (continuous_const (y:=v))
    exact ((ev 1).add (continuous_const.mul (ev I))).div_const _
  refine ⟨fun wz=>(Real.pi:ℂ)⁻¹*weight wz.1*b wz.2*(wz.2-wz.1.val)⁻¹,
    continuous_iff_continuousAt.mpr (fun wz=>?_)⟩
  by_cases eq : wz.2=wz.1.val
  · have zero : b =ᶠ[𝓝 wz.1.val] 0 := by
      filter_upwards [(one wz.1).eventually_nhds] with x hx
      change cut =ᶠ[𝓝 x] (fun _=>1) at hx
      unfold b spinDbar
      rw [hx.fderiv_eq]
      simp
    have tend : Tendsto (fun a : ↥(spinDbarPlaneSource P i) × ℂ=>a.2) (𝓝 wz) (𝓝 wz.1.val) := eq ▸ continuous_snd.continuousAt.tendsto
    apply (continuousAt_const (y:=(0:ℂ))).congr_of_eventuallyEq
    filter_upwards [zero.comp_tendsto tend] with a ha
    change b a.2=0 at ha
    simp [ha]
  · exact (((continuousAt_const.mul ((wc.comp continuous_fst).continuousAt)).mul (bc.comp continuous_snd).continuousAt).mul
      ((continuous_snd.continuousAt.sub (continuous_subtype_val.comp continuous_fst).continuousAt).inv₀ (sub_ne_zero.mpr eq)))

omit [T2Space Y] [CompactSpace Y] [IsManifold 𝓘(ℂ) ω Y] [∀ b,AddCommGroup (E b)] [∀ b,Module ℂ (E b)] [VectorBundle ℂ ℂ E] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ)] in
private theorem spinDbarRemainderPlaneKernel_support (i : P.points) (w : ↥(spinDbarPlaneSource P i)) (z : ℂ)
    (out : z∉tsupport (P.cutoff i)) : spinDbarRemainderPlaneKernel P i (w,z)=0 := by
  have zz := notMem_tsupport_iff_eventuallyEq.mp out
  change (P.cutoff i) =ᶠ[𝓝 z] (fun _=>0) at zz
  have eq : spinDbar (P.cutoff i) z=0 := by unfold spinDbar;rw [zz.fderiv_eq];simp
  change _ * _ * spinDbar (P.cutoff i) z * _ = 0
  rw [eq,mul_zero,zero_mul]

def spinDbarGlobalRemainderKernel (i : P.points) : C(↥(spinDbarPlaneSource P i),spinDbarBanachSections P) :=
  spinDbarPushFamily P i.val (tsupport (P.cutoff i)) (P.cutoff_compact i) (P.cutoff_inside i)
    (spinDbarRemainderPlaneKernel P i) (spinDbarRemainderPlaneKernel_support P i)

def spinDbarPlaneMeasure (i : P.points) : Measure ↥(spinDbarPlaneSource P i) :=
  volume.comap ((↑) : ↥(spinDbarPlaneSource P i) → ℂ)

instance spinDbarPlaneMeasure_finite (i : P.points) : IsFiniteMeasure (spinDbarPlaneMeasure P i) :=
  spinCauchy_source_measure_finite _

/-- The global Fredholm remainder on the original bundle and curve. All source
measures, partitions, transition functions, and integral kernels are fixed by
the chosen patch cover, whose existence has already been proved. -/
def spinDbarGlobalRemainder : spinDbarBanachSections P →L[ℂ] spinDbarBanachSections P :=
  ∑ i : P.points,(spinCompactKernelOperator (spinDbarPlaneMeasure P i) (spinDbarGlobalRemainderKernel P i)).comp
    (spinDbarPlaneRestriction P i)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinDbarPlaneRestriction
#print axioms TwoAxisHelicoid.Paper.spinDbarGlobalRemainder
