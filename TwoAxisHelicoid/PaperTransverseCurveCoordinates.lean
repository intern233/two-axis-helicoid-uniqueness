import TwoAxisHelicoid.PaperSmoothCrossingModel
import TwoAxisHelicoid.PaperTransverseTangentChart
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! Straighten and resolve any actual pair of smooth transverse curve germs. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Metric Filter Topology
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 2200000

def crossingAxesLinear (a b : ℂ) : ℂ →L[ℝ] ℂ :=
  Complex.reCLM.smulRight a+Complex.imCLM.smulRight b

private theorem crossingAxes_coords (a b z : ℂ) :
    (crossingAxesLinear a b z).re=z.re*a.re+z.im*b.re ∧
    (crossingAxesLinear a b z).im=z.re*a.im+z.im*b.im := by
  simp [crossingAxesLinear,Complex.real_smul]

theorem crossingAxesLinear_injective {a b : ℂ} (transverse : crossingDeterminant a b≠0) :
    Function.Injective (crossingAxesLinear a b) := by
  intro v w h
  have hr:=congrArg Complex.re h
  have hi:=congrArg Complex.im h
  rw [(crossingAxes_coords ..).1,(crossingAxes_coords ..).1] at hr
  rw [(crossingAxes_coords ..).2,(crossingAxes_coords ..).2] at hi
  have h₁ : crossingDeterminant a b*(v.re-w.re)=0 := by
    unfold crossingDeterminant
    linear_combination b.im*hr-b.re*hi
  have h₂ : crossingDeterminant a b*(v.im-w.im)=0 := by
    unfold crossingDeterminant
    linear_combination a.re*hi-a.im*hr
  exact Complex.ext (sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_left transverse))
    (sub_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_left transverse))

def crossingAxesEquiv (a b : ℂ) (h : crossingDeterminant a b≠0) : ℂ ≃L[ℝ] ℂ :=
  (LinearEquiv.ofBijective (crossingAxesLinear a b).toLinearMap
    ⟨crossingAxesLinear_injective h,LinearMap.injective_iff_surjective.mp (crossingAxesLinear_injective h)⟩).toContinuousLinearEquiv

/-- This map takes the actual two coordinate axes to the two curve germs, with their
original parameters and orientations. -/
def crossingCoordinateMap (u v : ℝ → ℂ) (z : ℂ) : ℂ := u z.re+v z.im-v 0

theorem crossingCoordinateMap_real (u v : ℝ → ℂ) (s : ℝ) :
    crossingCoordinateMap u v (s:ℂ)=u s := by simp [crossingCoordinateMap]

theorem crossingCoordinateMap_imaginary {u v : ℝ → ℂ} (h : u 0=v 0) (s : ℝ) :
    crossingCoordinateMap u v ((s:ℂ)*Complex.I)=v s := by simp [crossingCoordinateMap,h]

private theorem crossingCoordinateMap_deriv {u v : ℝ → ℂ} {z : ℂ}
    (hu : DifferentiableAt ℝ u z.re) (hv : DifferentiableAt ℝ v z.im) :
    HasFDerivAt (crossingCoordinateMap u v) (crossingAxesLinear (deriv u z.re) (deriv v z.im)) z := by
  have h := (((hu.hasDerivAt.hasFDerivAt.comp z Complex.reCLM.hasFDerivAt).add
    (hv.hasDerivAt.hasFDerivAt.comp z Complex.imCLM.hasFDerivAt)).sub_const (v 0))
  convert h using 1 <;> rfl

/-- Every transverse pair of smooth local parametrizations admits a common local
coordinate that preserves both actual parametrizations. Its differential stays invertible
on a single ball about their crossing. -/
theorem transverse_curve_germs_simultaneous_chart {u v : ℝ → ℂ} {U V : Set ℝ}
    (ou : IsOpen U) (ov : IsOpen V) (zu : (0:ℝ)∈U) (zv : (0:ℝ)∈V)
    (hu : ContDiffOn ℝ ∞ u U) (hv : ContDiffOn ℝ ∞ v V)
    (N : Set ℂ) (hN : N ∈ 𝓝 (u 0)) (hcross : u 0=v 0) (transverse : crossingDeterminant (deriv u 0) (deriv v 0)≠0) :
    ∃ (r : ℝ) (e : OpenPartialHomeomorph ℂ ℂ), 0<r ∧ ball 0 r⊆e.source ∧
      (∀ z,e z=crossingCoordinateMap u v z) ∧ (∀ s : ℝ,e (s:ℂ)=u s) ∧
      (∀ s : ℝ,e ((s:ℂ)*Complex.I)=v s) ∧
      ContDiffOn ℝ ∞ (crossingCoordinateMap u v) (ball 0 r) ∧
      ∀ z∈ball 0 r, crossingCoordinateMap u v z∈N ∧
        HasFDerivAt (crossingCoordinateMap u v) (crossingAxesLinear (deriv u z.re) (deriv v z.im)) z ∧
        Function.Injective (fderiv ℝ (crossingCoordinateMap u v) z) ∧
        deriv u z.re∈crossingTangentCone (deriv u 0) (deriv v 0) ∧
        deriv v z.im∈crossingTangentCone (deriv u 0) (deriv v 0) := by
  let S := Complex.re ⁻¹' U ∩ Complex.im ⁻¹' V
  have os : IsOpen S := (ou.preimage Complex.continuous_re).inter (ov.preimage Complex.continuous_im)
  have zs : (0:ℂ)∈S := ⟨zu,zv⟩
  have cd : ContDiffOn ℝ ∞ (crossingCoordinateMap u v) S :=
    ((hu.comp Complex.reCLM.contDiff.contDiffOn (fun _ hz => hz.1)).add
     (hv.comp Complex.imCLM.contDiff.contDiffOn (fun _ hz => hz.2))).sub contDiffOn_const
  have d (z : ℂ) (hz : z∈S) := crossingCoordinateMap_deriv
    ((hu.contDiffAt (ou.mem_nhds hz.1)).differentiableAt (by simp))
    ((hv.contDiffAt (ov.mem_nhds hz.2)).differentiableAt (by simp))
  let A := crossingAxesEquiv (deriv u 0) (deriv v 0) transverse
  have hA : HasFDerivAt (crossingCoordinateMap u v) (A:ℂ →L[ℝ] ℂ) 0 := d 0 zs
  have hcd := cd.contDiffAt (os.mem_nhds zs)
  let e := hcd.toOpenPartialHomeomorph (crossingCoordinateMap u v) hA (by simp)
  have he : (0:ℂ)∈e.source := hcd.mem_toOpenPartialHomeomorph_source hA (by simp)
  have cu := (hu.deriv_of_isOpen ou (by simp : (0:ℕ∞ω)+1≤∞)).continuousOn.continuousAt (ou.mem_nhds zu)
  have cv := (hv.deriv_of_isOpen ov (by simp : (0:ℕ∞ω)+1≤∞)).continuousOn.continuousAt (ov.mem_nhds zv)
  have cuZero : ContinuousAt (deriv u) (Complex.re (0:ℂ)) := cu
  have cvZero : ContinuousAt (deriv v) (Complex.im (0:ℂ)) := cv
  have cuR : ContinuousAt (deriv u ∘ Complex.re) (0:ℂ) := cuZero.comp Complex.continuous_re.continuousAt
  have cvI : ContinuousAt (deriv v ∘ Complex.im) (0:ℂ) := cvZero.comp Complex.continuous_im.continuousAt
  have cdet : ContinuousAt (fun z : ℂ => crossingDeterminant (deriv u z.re) (deriv v z.im)) 0 := by
    apply ContinuousAt.sub
    · exact ((Complex.continuous_re.continuousAt.comp cuR).mul
        (Complex.continuous_im.continuousAt.comp cvI))
    · exact ((Complex.continuous_im.continuousAt.comp cuR).mul
        (Complex.continuous_re.continuousAt.comp cvI))
  have hne := cdet.eventually_ne (show crossingDeterminant (deriv u (0:ℂ).re) (deriv v (0:ℂ).im)≠0 from transverse)
  let C := crossingTangentCone (deriv u 0) (deriv v 0)
  have Copen : IsOpen C := crossingTangentCone_open _ _
  have C₀ := crossingTangentCone_directions transverse
  have inU := cuR (Copen.mem_nhds C₀.1)
  have inV := cvI (Copen.mem_nhds C₀.2)
  have nF : crossingCoordinateMap u v ⁻¹' N ∈ 𝓝 0 := hcd.continuousAt (by simpa [crossingCoordinateMap] using hN)
  have combo : e.source ∩ (S ∩ ({z : ℂ | crossingDeterminant (deriv u z.re) (deriv v z.im)≠0} ∩
      ((crossingCoordinateMap u v ⁻¹' N) ∩ (((deriv u ∘ Complex.re) ⁻¹' C) ∩ ((deriv v ∘ Complex.im) ⁻¹' C))))) ∈ 𝓝 (0:ℂ) :=
    inter_mem (e.open_source.mem_nhds he) (inter_mem (os.mem_nhds zs) (inter_mem hne (inter_mem nF (inter_mem inU inV))))
  obtain ⟨r,hr,inc⟩ := Metric.mem_nhds_iff.mp combo
  refine ⟨r,e,hr,fun _ hz => (inc hz).1,fun _ => rfl,crossingCoordinateMap_real u v,
    crossingCoordinateMap_imaginary hcross,cd.mono (fun _ hz => (inc hz).2.1),?_⟩
  intro z hz
  obtain ⟨_,hS,hD,hF,huC,hvC⟩ := inc hz
  refine ⟨hF,d z hS,?_,huC,hvC⟩
  rw [(d z hS).fderiv]
  exact crossingAxesLinear_injective hD

end TwoAxisHelicoid.Paper
