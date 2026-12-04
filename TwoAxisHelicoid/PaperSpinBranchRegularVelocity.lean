import TwoAxisHelicoid.PaperSpinBranchClosedLifts
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function Bundle
open scoped Topology OnePoint BigOperators Manifold ContDiff
namespace SpinOddBranchModel
variable (B : SpinOddBranchModel)

theorem regular_chart_is_x (p : B.Curve) (hp : p∉B.marks) : (chartAt ℂ p : B.Curve→ℂ)=B.X := by
  classical
  cases p using OnePoint.rec with
  | infty => exact False.elim (hp (Finset.mem_insert_self _ _))
  | coe q =>
    have away : q.val.1∉B.S := fun h=>hp ((B.belongs_marks q).mpr h)
    let := spinAffineComplexAtlas B.S
    change (finiteOnePointChart (if h : q.val.1∈B.S then spinAffineRamifiedChart B.S q.val.1 h
      else spinAffineRegularChart B.S q.val.1 q.val.2 h q.property).chart : B.Curve→ℂ)=_
    rw [dite_eq_right away]
    funext z
    cases z using OnePoint.rec <;> rfl

theorem regular_x_derivative (p : B.Curve) (hp : p∉B.marks) :
    mfderiv 𝓘(ℂ) 𝓘(ℂ) B.X p=ContinuousLinearMap.id ℂ ℂ := by
  rw [←B.regular_chart_is_x p hp]
  exact mfderiv_extChartAt_self (I:=𝓘(ℂ)) (x:=p)

theorem regular_curve_velocity (u : C(OrientationCircle,B.Curve)) (away : ∀ a,u a∉B.marks) (t : ℝ) :
    surfaceCurveVelocity u t=deriv (fun r:ℝ=>B.X (u (r:OrientationCircle))) t := by
  unfold surfaceCurveVelocity
  rw [B.regular_chart_is_x _ (away _)]

theorem regular_lift_smooth (u : C(OrientationCircle,B.Curve)) (away : ∀ a,u a∉B.marks) {n : ℕ∞ω}
    (smooth : ContDiff ℝ n (fun r:ℝ=>B.X (u (r:OrientationCircle)))) :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) n (fun r:ℝ=>u (r:OrientationCircle)) := by
  intro t
  apply contMDiffAt_iff_target.mpr
  refine ⟨(u.continuous.comp (AddCircle.continuous_mk' (1:ℝ))).continuousAt,?_⟩
  change ContMDiffAt 𝓘(ℝ) 𝓘(ℝ,ℂ) n ((chartAt ℂ (u (t:OrientationCircle))) ∘ (fun r:ℝ=>u (r:OrientationCircle))) t
  rw [B.regular_chart_is_x _ (away _)]
  exact smooth.contDiffAt.contMDiffAt

theorem regular_differential_velocity (D : Finset ℂ) (u : C(OrientationCircle,B.Curve))
    (away : ∀ a,u a∉B.marks) (t : ℝ) :
    (show ℂ →L[ℂ] ℂ from B.differential D (u (t:OrientationCircle))) (surfaceCurveVelocity u t)=
      (spinBranchPolynomial D (B.X (u (t:OrientationCircle)))/(B.xy (u (t:OrientationCircle))).2)*
        deriv (fun r:ℝ=>B.X (u (r:OrientationCircle))) t := by
  change B.weight D (u (t:OrientationCircle))*(show ℂ →L[ℂ] ℂ from mfderiv 𝓘(ℂ) 𝓘(ℂ) B.X (u (t:OrientationCircle))) (surfaceCurveVelocity u t)=_
  rw [B.regular_x_derivative _ (away _),B.regular_curve_velocity u away]
  rfl

end SpinOddBranchModel
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinOddBranchModel.regular_chart_is_x
#print axioms TwoAxisHelicoid.Paper.SpinOddBranchModel.regular_lift_smooth
#print axioms TwoAxisHelicoid.Paper.SpinOddBranchModel.regular_differential_velocity
