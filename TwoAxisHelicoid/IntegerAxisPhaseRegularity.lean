import TwoAxisHelicoid.IntegerAxisGaussPhase
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Smoothness and the two separate half-cycle increments of the actual
regular logarithmic phase, for every integer branch. -/
noncomputable section
namespace TwoAxisHelicoid
open Complex Set Filter MeasureTheory
open scoped Topology ContDiff
set_option maxHeartbeats 1800000
attribute [local irreducible] thetaZeta thetaEtaExpression

theorem axisClosedRegularOmega_on_axis_eq (t a y:ℝ) (m:ℤ) :
    axisClosedRegularOmega t a m (I*y)=zetaAxisDifference t a y+
      (2*(m:ℂ)*thetaEtaExpression t+2*((m:ℂ)-a)*((Real.pi:ℂ)/t-thetaEtaExpression t)) := by
  unfold axisClosedRegularOmega zetaAxisDifference
  rw [show I*(y:ℂ)-(a:ℂ)= -(a:ℂ)+(y:ℂ)*I by ring,
      show I*(y:ℂ)+(a:ℂ)=(a:ℂ)+(y:ℂ)*I by ring]
  ring

theorem axisClosedRegularOmega_reflection {t a:ℝ} (ht:0<t)
    (ha:a∈Ioo (0:ℝ) 1) (m:ℤ) (y:ℝ) :
    axisClosedRegularOmega t a m (I*(2*t-y:ℝ))=axisClosedRegularOmega t a m (I*y) := by
  have even:zetaAxisDifference t a (-y)=zetaAxisDifference t a y:=by
    unfold zetaAxisDifference
    rw [Complex.ofReal_neg,
      show -(a:ℂ)+ -(y:ℂ)*I= -((a:ℂ)+(y:ℂ)*I) by ring,
      show (a:ℂ)+ -(y:ℂ)*I= -(-(a:ℂ)+(y:ℂ)*I) by ring,
      thetaZeta_neg,thetaZeta_neg]
    ring
  rw [axisClosedRegularOmega_on_axis_eq,axisClosedRegularOmega_on_axis_eq,
    show 2*t-y= -y+2*t by ring,(zetaAxisDifference_periodic ht ha) (-y),even]

theorem integerAxisPhase_exact_half_increments {t a:ℝ} (ht:0<t)
    (ha:a∈Ioo (0:ℝ) 1) (m:ℤ) :
    integerAxisPhase t a m 0= -Real.pi*(2*(m:ℝ)-1) ∧
    integerAxisPhase t a m t=0 ∧
    integerAxisPhase t a m (2*t)=Real.pi*(2*(m:ℝ)-1) ∧
    (∀ y,integerAxisPhase t a m (2*t-y)= -integerAxisPhase t a m y) := by
  let P:=integerAxisPhase t a m
  let k:=fun y:ℝ=>(axisClosedRegularOmega t a m (I*y)).re
  have refl (y:ℝ):P (2*t-y)= -P y:=by
    have e:=intervalIntegral.integral_comp_sub_left (a:=t) (b:=y) k (2*t)
    have kr:(fun x=>k (2*t-x))=k:=funext fun x=>
      congrArg re (axisClosedRegularOmega_reflection ht ha m x)
    rw [kr,show 2*t-t=t by ring] at e
    change (∫ x:ℝ in t..2*t-y,k x)= -(∫ x:ℝ in t..y,k x)
    rw [e,intervalIntegral.integral_symm]
  have total:=integerAxisPhase_total_increment ht ha m
  have flip:=refl 0
  rw [sub_zero] at flip
  change P (2*t)-P 0=2*Real.pi*(2*(m:ℝ)-1) at total
  exact ⟨by change P 0= _;linarith,integerAxisPhase_midpoint t a m,
    by change P (2*t)=_;linarith,refl⟩

theorem axisClosedRegularOmega_smooth_axis {t a:ℝ} (ht:0<t)
    (ha:a∈Ioo (0:ℝ) 1) (m:ℤ) :
    ContDiff ℝ ∞ (fun y:ℝ=>axisClosedRegularOmega t a m (I*y)) := by
  let L:=rhombicPeriodPair t ht
  have hol:AnalyticOnNhd ℂ (thetaZeta t) L.latticeᶜ:=by
    have diff:DifferentiableOn ℂ (thetaZeta t) L.latticeᶜ:=fun z hz=>
      (thetaZeta_hasDerivAt_of_pos ht ht hz).differentiableAt.differentiableWithinAt
    exact fun z hz=>diff.analyticAt (L.isClosed_lattice.isOpen_compl.mem_nhds hz)
  have smooth (x:ℝ) (hx:|x|<1) (hn:x≠0):
      ContDiff ℝ ∞ (fun y:ℝ=>thetaZeta t ((x:ℂ)+(y:ℂ)*I)):=by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    have h:AnalyticAt ℝ (thetaZeta t) ((x:ℂ)+(y:ℂ)*I):=
      (hol _ (rhombic_noninteger_vertical_not_mem ht hx hn y)).restrictScalars
    exact h.contDiffAt.comp y
      (contDiffAt_const.add (Complex.ofRealCLM.contDiff.contDiffAt.mul contDiffAt_const))
  have hp:|a|<1:=by simpa [abs_of_pos ha.1] using ha.2
  have eq:(fun y:ℝ=>axisClosedRegularOmega t a m (I*y))=
      fun y:ℝ=>thetaZeta t ((-a:ℝ)+(y:ℂ)*I)-thetaZeta t ((a:ℂ)+(y:ℂ)*I)+
        (2*(m:ℂ)*thetaEtaExpression t+2*((m:ℂ)-a)*((Real.pi:ℂ)/t-thetaEtaExpression t)):=by
    funext y
    rw [axisClosedRegularOmega_on_axis_eq]
    simp only [zetaAxisDifference,Complex.ofReal_neg]
  rw [eq]
  exact ((smooth (-a) (by simpa using hp) (neg_ne_zero.mpr ha.1.ne')).sub
    (smooth a hp ha.1.ne')).add contDiff_const

theorem integerAxisPhase_smooth {t a:ℝ} (ht:0<t)
    (ha:a∈Ioo (0:ℝ) 1) (m:ℤ) : ContDiff ℝ ∞ (integerAxisPhase t a m) := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun y=>(integerAxisPhase_hasDerivAt ht ha m y).differentiableAt,?_⟩
  have eq:deriv (integerAxisPhase t a m)=fun y:ℝ=>(axisClosedRegularOmega t a m (I*y)).re:=
    funext fun y=>(integerAxisPhase_hasDerivAt ht ha m y).deriv
  rw [eq]
  exact Complex.reCLM.contDiff.comp (axisClosedRegularOmega_smooth_axis ht ha m)

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.integerAxisPhase_exact_half_increments
#print axioms TwoAxisHelicoid.integerAxisPhase_smooth
