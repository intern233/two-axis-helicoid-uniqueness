import TwoAxisHelicoid.PaperGeneralPositionPlaneCurves
import Mathlib.Analysis.Calculus.Gradient.Basic

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Filter Metric MeasureTheory InnerProductSpace
open scoped Topology ContDiff Gradient

/-- A linear perturbation supported later by a chart cutoff can be chosen
arbitrarily small so the gradient has only nondegenerate zeros wherever
the cutoff equals one. This local assertion works on arbitrary plane opens. -/
theorem planar_function_small_morse_tilt (f : ℂ→ℝ) (U : Set ℂ) (ou : IsOpen U)
    (smooth : ContDiffOn ℝ ∞ f U) (ε : ℝ) (pos : 0<ε) :
    ∃ v : ℂ, ‖v‖<ε ∧ ∀ z∈U,
      gradient (fun x=>f x-(toDual ℝ ℂ v) x) z=0 →
        (fderiv ℝ (gradient (fun x=>f x-(toDual ℝ ℂ v) x)) z).det≠0 := by
  let G := gradient f
  let B : Set ℂ := {z | z∈U ∧ (fderiv ℝ G z).det=0}
  have sm (z : ℂ) (hz : z∈U) : ContDiffAt ℝ ∞ f z := (smooth z hz).contDiffAt (ou.mem_nhds hz)
  have dG (z : ℂ) (hz : z∈U) : DifferentiableAt ℝ G z := by
    let R := (toDual ℝ ℂ).symm
    have d := (sm z hz).fderiv_right (m:=1) (by simp)
    exact R.toContinuousLinearEquiv.differentiableAt.comp z (d.differentiableAt (by simp))
  have null : volume (G '' B)=0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (fun z hz=>(dG z hz.1).hasFDerivAt.hasFDerivWithinAt) (fun _ hz=>hz.2)
  obtain ⟨v,small,out⟩ : ∃ v∈ball (0:ℂ) ε,v∉G '' B := by
    apply not_subset.mp
    intro inc
    have le := measure_mono (μ:=volume) inc
    rw [null] at le
    exact (not_le_of_gt (isOpen_ball.measure_pos volume ⟨0,mem_ball_self pos⟩)) le
  refine ⟨v,by simpa only [mem_ball,dist_zero_right] using small,?_⟩
  intro z hz
  have nearby : gradient (fun x=>f x-(toDual ℝ ℂ v) x) =ᶠ[𝓝 z] (fun x=>G x-v) := by
    filter_upwards [ou.mem_nhds hz] with x hx
    unfold gradient
    rw [fderiv_fun_sub ((sm x hx).differentiableAt (by simp)) (toDual ℝ ℂ v).differentiableAt]
    rw [(toDual ℝ ℂ v).fderiv,map_sub,LinearIsometryEquiv.symm_apply_apply]
    rfl
  intro zero bad
  have gz : G z=v := sub_eq_zero.mp (nearby.eq_of_nhds.symm.trans zero)
  apply out ⟨z,⟨hz,?_⟩,gz⟩
  rw [nearby.fderiv_eq,fderiv_fun_sub (dG z hz) (differentiableAt_const v),(hasFDerivAt_const v z).fderiv,sub_zero] at bad
  exact bad

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.planar_function_small_morse_tilt
