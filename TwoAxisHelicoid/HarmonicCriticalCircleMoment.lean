import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.Complex.RemovableSingularity

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Metric Filter Topology InnerProductSpace Real
open scoped Topology ComplexConjugate

/-- At a zero critical point of an actual harmonic function, its first
vector Fourier moment on every interior circle vanishes. The moment is
derived from a holomorphic conjugate and removable divided difference. -/
theorem harmonic_critical_inner_circle_moment {h : ℂ → ℝ} {R r : ℝ}
    (positive : 0<r) (room : r<R)
    (harmonic : HarmonicOnNhd h (ball 0 R))
    (zero : h 0=0) (critical : fderiv ℝ h 0=0) :
    circleAverage (fun z => (h z) • z) 0 r=0 := by
  have positiveR : 0<R := positive.trans room
  have center : (0:ℂ)∈ball 0 R := mem_ball_self positiveR
  obtain ⟨F,analytic,realpart⟩ := harmonic.exists_analyticOnNhd_ball_re_eq
  have realDerivative := Complex.reCLM.hasFDerivAt.comp 0
    (((analytic 0 center).differentiableAt.hasDerivAt.hasFDerivAt).restrictScalars ℝ)
  have identity : h =ᶠ[𝓝 0] Complex.reCLM ∘ F := by
    filter_upwards [ball_mem_nhds (0:ℂ) positiveR] with z hz
    exact (realpart hz).symm
  have derivative := realDerivative.congr_of_eventuallyEq identity
  have first := congrArg (fun L : ℂ →L[ℝ] ℝ => L 1)
    (derivative.fderiv.symm.trans critical)
  have second := congrArg (fun L : ℂ →L[ℝ] ℝ => L I)
    (derivative.fderiv.symm.trans critical)
  have dF : deriv F 0=0 := by
    apply Complex.ext
    · simpa using first
    · simpa using second
  let A : ℂ → ℂ := fun z => F z-F 0
  have dA : DifferentiableOn ℂ A (ball 0 R) := analytic.differentiableOn.sub_const _
  have A0 : A 0=0 := sub_self _
  have derivativeA : deriv A 0=0 := by
    dsimp only [A]
    rw [deriv_sub_const,dF]
  let G := dslope A 0
  have dG : DifferentiableOn ℂ G (ball 0 R) :=
    (differentiableOn_dslope (ball_mem_nhds (0:ℂ) positiveR)).mpr dA
  have G0 : G 0=0 := by simpa only [G,dslope_same] using derivativeA
  have representation (z : ℂ) : A z=z*G z := by
    by_cases hz : z=0
    · simp [hz,A0]
    · simp only [G,dslope_of_ne _ hz,slope,vsub_eq_sub,sub_zero,A0,sub_zero,smul_eq_mul]
      field_simp
  have domain : closure (ball (0:ℂ) |r|)⊆ball 0 R := by
    rw [abs_of_pos positive,closure_ball _ positive.ne']
    exact closedBall_subset_ball room
  have meanG : circleAverage G 0 r=0 := by
    rw [(show DiffContOnCl ℂ G (ball 0 |r|) from
      ⟨dG.mono (subset_closure.trans domain),dG.continuousOn.mono domain⟩).circleAverage,G0]
  have meanA : circleAverage (fun z => A z*z) 0 r=0 := by
    have differentiable : DifferentiableOn ℂ (fun z => A z*z) (ball 0 R) :=
      dA.mul differentiableOn_id
    rw [(show DiffContOnCl ℂ (fun z => A z*z) (ball 0 |r|) from
      ⟨differentiable.mono (subset_closure.trans domain),
        differentiable.continuousOn.mono domain⟩).circleAverage,mul_zero]
  have sphereDomain : sphere (0:ℂ) |r|⊆ball 0 R := by
    rw [abs_of_pos positive]
    exact sphere_subset_ball room
  have cG : CircleIntegrable G 0 r :=
    (dG.continuousOn.mono sphereDomain).circleIntegrable'
  have cA : CircleIntegrable (fun z => A z*z) 0 r :=
    ((dA.continuousOn.mul continuousOn_id).mono sphereDomain).circleIntegrable'
  have continuousConjugateG : ContinuousOn (fun z => conj (G z)) (sphere 0 |r|) :=
    Complex.conjCLE.continuous.comp_continuousOn (dG.continuousOn.mono sphereDomain)
  have equality : EqOn (fun z => (h z) • z)
      (fun z => (1/2:ℝ) • (A z*z+(r^2:ℝ) • conj (G z))) (sphere 0 |r|) := by
    intro z hz
    have inside : z∈ball (0:ℂ) R := sphereDomain hz
    have reA : (A z).re=h z := by simp only [A,sub_re,realpart inside,realpart center,zero,sub_zero]
    have normZ : normSq z=r^2 := by
      rw [normSq_eq_norm_sq]
      have norm := mem_sphere_zero_iff_norm.mp hz
      rw [norm,abs_of_pos positive]
    dsimp only
    rw [←reA]
    apply Complex.ext <;>
      simp only [smul_re,smul_im,smul_eq_mul,mul_re,mul_im,add_re,add_im,conj_re,conj_im] <;>
      have az := representation z <;>
      have arz := congrArg Complex.re az <;>
      have aiz := congrArg Complex.im az <;>
      simp only [mul_re,mul_im] at arz aiz <;>
      simp only [normSq_apply] at normZ <;>
      nlinarith [congrArg (fun x : ℝ => x*(G z).re) normZ,
        congrArg (fun x : ℝ => x*(G z).im) normZ,
        congrArg (fun x : ℝ => x*z.re) arz,congrArg (fun x : ℝ => x*z.im) arz,
        congrArg (fun x : ℝ => x*z.re) aiz,congrArg (fun x : ℝ => x*z.im) aiz]
  have continuousScaled : ContinuousOn (fun z => (r^2:ℝ) • conj (G z)) (sphere 0 |r|) := by
    intro z hz
    exact (continuousWithinAt_const (b := (r^2:ℝ))).smul (continuousConjugateG z hz)
  have scaledCG : CircleIntegrable (fun z => (r^2:ℝ) • conj (G z)) 0 r :=
    continuousScaled.circleIntegrable'
  have meanConj : circleAverage (fun z => conj (G z)) 0 r=0 := by
    change circleAverage (Complex.conjCLE.toContinuousLinearMap ∘ G) 0 r=0
    rw [Complex.conjCLE.toContinuousLinearMap.circleAverage_comp_comm cG,meanG,map_zero]
  rw [circleAverage_congr_sphere equality,circleAverage_fun_smul,
    circleAverage_fun_add cA scaledCG,circleAverage_fun_smul,meanConj,meanA]
  simp only [smul_zero,add_zero]

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.harmonic_critical_inner_circle_moment
