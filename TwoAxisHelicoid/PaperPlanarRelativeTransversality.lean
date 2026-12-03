import TwoAxisHelicoid.PaperTransverseCurveCoordinates
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-! Generic arbitrarily small simultaneous perturbations of two parametrized curve branches.
The exceptional parameter set has measure zero even when the bump functions vary. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Metric MeasureTheory
open scoped Topology ContDiff
set_option maxHeartbeats 1700000

theorem crossingDeterminant_zero_has_real_kernel {a b : ℂ} (tr : crossingDeterminant a b=0) :
    ∃ w : ℂ,w≠0 ∧ (w.re:ℂ)*a=(w.im:ℂ)*b := by
  change a.re*b.im-a.im*b.re=0 at tr
  by_cases ar : a.re=0 ∧ b.re=0
  · by_cases ai : a.im=0 ∧ b.im=0
    · have za : a=0 := Complex.ext (by simpa using ar.1) (by simpa using ai.1)
      exact ⟨1,one_ne_zero,by simp [za]⟩
    · refine ⟨⟨b.im,a.im⟩,?_,?_⟩
      · intro h
        exact ai ⟨by simpa using congrArg Complex.im h,by simpa using congrArg Complex.re h⟩
      · apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,ar.1,ar.2,mul_comm]
  · refine ⟨⟨b.re,a.re⟩,?_,?_⟩
    · intro h
      exact ar ⟨by simpa using congrArg Complex.im h,by simpa using congrArg Complex.re h⟩
    · apply Complex.ext
      · simp [Complex.mul_re,mul_comm]
      · simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
        linarith only [tr]

theorem realDifferentiableAt_complex_quotient {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E→ℂ} {x : E} (df : DifferentiableAt ℝ f x) (dg : DifferentiableAt ℝ g x) (n : g x≠0) :
    DifferentiableAt ℝ (fun v=>f v/g v) x := by
  simp only [div_eq_mul_inv]
  exact df.mul (dg.inv n)

def crossingParameterMap (f g ψ χ : ℝ → ℂ) (x : ℂ) : ℂ :=
  (g x.im-f x.re)/(ψ x.re-χ x.im)

theorem crossingParameterMap_critical (f g ψ χ : ℝ → ℂ)
    (x : ℂ) (hf : DifferentiableAt ℝ f x.re) (hg : DifferentiableAt ℝ g x.im)
    (hψ : DifferentiableAt ℝ ψ x.re) (hχ : DifferentiableAt ℝ χ x.im) (sep : ψ x.re≠χ x.im) :
    let P := crossingParameterMap f g ψ χ
    crossingDeterminant (deriv f x.re+deriv ψ x.re*P x) (deriv g x.im+deriv χ x.im*P x)=0 →
      (fderiv ℝ P x).det=0 := by
  intro P flat
  obtain ⟨w,nw,ker⟩ := crossingDeterminant_zero_has_real_kernel flat
  have dp : DifferentiableAt ℝ P x :=
    realDifferentiableAt_complex_quotient ((hg.comp x Complex.imCLM.differentiableAt).sub (hf.comp x Complex.reCLM.differentiableAt))
      ((hψ.comp x Complex.reCLM.differentiableAt).sub (hχ.comp x Complex.imCLM.differentiableAt)) (sub_ne_zero.mpr sep)
  let j := fun t : ℝ=>x+(t:ℂ)*w
  have j0 : j 0=x := by simp [j]
  have dj : HasDerivAt j w 0 := by
    simpa [j, Complex.ofRealCLM_apply] using ((Complex.ofRealCLM.hasDerivAt (x := (0:ℝ))).mul_const w).const_add x
  have re' : HasDerivAt (fun t=>(j t).re) w.re 0 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 dj
  have im' : HasDerivAt (fun t=>(j t).im) w.im 0 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 dj
  have dP : HasDerivAt (P ∘ j) (fderiv ℝ P x w) 0 := by
    have h1 : HasFDerivAt P (fderiv ℝ P x) (j 0) := by rw [j0]; exact dp.hasFDerivAt
    exact h1.comp_hasDerivAt 0 dj
  have atR (k : ℝ → ℂ) (hk : DifferentiableAt ℝ k x.re) :
      HasDerivAt (fun t=>k (j t).re) (w.re • deriv k x.re) 0 := by
    have d : HasDerivAt k (deriv k x.re) (j 0).re := by simpa only [j0] using hk.hasDerivAt
    exact d.scomp (h:=fun t=>(j t).re) 0 re'
  have atI (k : ℝ → ℂ) (hk : DifferentiableAt ℝ k x.im) :
      HasDerivAt (fun t=>k (j t).im) (w.im • deriv k x.im) 0 := by
    have d : HasDerivAt k (deriv k x.im) (j 0).im := by simpa only [j0] using hk.hasDerivAt
    exact d.scomp (h:=fun t=>(j t).im) 0 im'
  let H := fun t : ℝ=>f (j t).re+ψ (j t).re*P (j t) -(g (j t).im+χ (j t).im*P (j t))
  have eq : H=ᶠ[𝓝 0] (fun _=>0) := by
    have diff := (atR ψ hψ).continuousAt.sub (atI χ hχ).continuousAt
    filter_upwards [diff.eventually_ne (show ψ (j 0).re-χ (j 0).im≠0 by rw [j0]; exact sub_ne_zero.mpr sep)] with t ht
    have ht' : ψ (j t).re - χ (j t).im ≠ 0 := ht
    dsimp [H,P,crossingParameterMap]
    field_simp [ht']
    ring
  have dr := (((atR f hf).add ((atR ψ hψ).mul dP)).sub ((atI g hg).add ((atI χ hχ).mul dP))).deriv
  change deriv H 0=_ at dr
  rw [eq.deriv_eq,deriv_const] at dr
  simp only [Function.comp_apply,j0,Complex.real_smul] at dr
  have kr : (ψ x.re-χ x.im)*fderiv ℝ P x w=0 := by linear_combination -dr-ker
  have k := (mul_eq_zero.mp kr).resolve_left (sub_ne_zero.mpr sep)
  change ((fderiv ℝ P x):ℂ →ₗ[ℝ] ℂ).det=0
  exact LinearMap.det_eq_zero_iff_ker_ne_bot.mpr (fun eq=>nw (show w∈(⊥:Submodule ℝ ℂ) from eq ▸ (show w∈LinearMap.ker ((fderiv ℝ P x):ℂ →ₗ[ℝ] ℂ) from k)))

/-- For two plane curves with arbitrary smooth bumps, choose an arbitrarily small complex
parameter for which every intersection with unequal bump values is transverse. The
two curves (and bumps) may coincide, giving a relative self-transversality theorem. -/
theorem plane_curves_generic_perturbation_transverse (f g ψ χ : ℝ → ℂ) (U V : Set ℝ)
    (hf : ∀ s∈U,DifferentiableAt ℝ f s) (hg : ∀ t∈V,DifferentiableAt ℝ g t)
    (hψ : ∀ s∈U,DifferentiableAt ℝ ψ s) (hχ : ∀ t∈V,DifferentiableAt ℝ χ t) (ε : ℝ) (ep : 0<ε) :
    ∃ z : ℂ,‖z‖<ε ∧ ∀ s∈U,∀ t∈V,ψ s≠χ t → f s+ψ s*z=g t+χ t*z →
      crossingDeterminant (deriv (fun v=>f v+ψ v*z) s) (deriv (fun v=>g v+χ v*z) t)≠0 := by
  let P := crossingParameterMap f g ψ χ
  let S : Set ℂ := {x | x.re∈U ∧ x.im∈V ∧ ψ x.re≠χ x.im ∧ (fderiv ℝ P x).det=0}
  have zero : volume (P '' S)=0 := by
    refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (f':=fun x=>fderiv ℝ P x) ?_ (fun x hx=>hx.2.2.2)
    intro x hx
    have dp : DifferentiableAt ℝ P x :=
      realDifferentiableAt_complex_quotient (((hg _ hx.2.1).comp x Complex.imCLM.differentiableAt).sub ((hf _ hx.1).comp x Complex.reCLM.differentiableAt))
      (((hψ _ hx.1).comp x Complex.reCLM.differentiableAt).sub ((hχ _ hx.2.1).comp x Complex.imCLM.differentiableAt)) (sub_ne_zero.mpr hx.2.2.1)
    exact dp.hasFDerivAt.hasFDerivWithinAt
  have point : ∃ z∈ball (0:ℂ) ε,z∉P '' S := by
    by_contra! h
    have le : volume (ball (0:ℂ) ε) ≤ volume (P '' S) := measure_mono h
    have p := isOpen_ball.measure_pos volume (⟨0,mem_ball_self ep⟩ : (ball (0:ℂ) ε).Nonempty)
    rw [zero] at le
    exact (not_lt_of_ge le) p
  obtain ⟨z,hz,nz⟩ := point
  refine ⟨z,by simpa only [mem_ball,dist_zero_right] using hz,?_⟩
  intro s hs t ht sep cross flat
  let x : ℂ := ⟨s,t⟩
  have eq : P x=z := (div_eq_iff (sub_ne_zero.mpr sep)).mpr (by linear_combination -cross)
  have dl := ((hf s hs).hasDerivAt.add ((hψ s hs).hasDerivAt.mul_const z)).deriv
  have dr := ((hg t ht).hasDerivAt.add ((hχ t ht).hasDerivAt.mul_const z)).deriv
  change deriv (fun v=>f v+ψ v*z) s=_ at dl
  change deriv (fun v=>g v+χ v*z) t=_ at dr
  rw [dl,dr] at flat
  apply nz
  exact ⟨x,⟨hs,ht,sep,crossingParameterMap_critical f g ψ χ x (hf _ hs) (hg _ ht) (hψ _ hs) (hχ _ ht) sep (by change crossingDeterminant (_+_*P x) (_+_*P x)=0;rw [eq];exact flat)⟩,eq⟩

end TwoAxisHelicoid.Paper
