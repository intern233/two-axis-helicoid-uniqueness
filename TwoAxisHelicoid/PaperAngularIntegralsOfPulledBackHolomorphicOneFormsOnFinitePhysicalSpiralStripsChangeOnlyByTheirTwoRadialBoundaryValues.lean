import TwoAxisHelicoid.RectangularGreenFlux
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.Conformal
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set MeasureTheory Filter Function Topology
open scoped Interval ContDiff
/-- The component of the pullback of F dW in a physical log coordinate direction. -/
def physicalHolomorphicFormComponent (F W:ℂ→ℂ)(v z:ℂ):ℂ:=F z*(fderiv ℝ W z v)

private theorem derivative_of_component (F W:ℂ→ℂ){z:ℂ}(df:DifferentiableAt ℝ F z)(cw:ContDiffAt ℝ 2 W z)(v d:ℂ):
    fderiv ℝ (physicalHolomorphicFormComponent F W v) z d =
      F z*fderiv ℝ (fderiv ℝ W) z d v + fderiv ℝ F z d*fderiv ℝ W z v:=by
  let g:=fun t:ℂ=>fderiv ℝ W t v
  have dg:HasFDerivAt g ((ContinuousLinearMap.apply ℝ ℂ v).comp (fderiv ℝ (fderiv ℝ W) z)) z:=
    (ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp z ((cw.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have product:=df.hasFDerivAt.mul dg
  change fderiv ℝ (F*g) z d=_
  rw [product.fderiv]
  change F z*(fderiv ℝ (fderiv ℝ W) z d v) + g z*(fderiv ℝ F z d)=_
  dsimp [g]
  ring

theorem physical_holomorphic_form_components_have_equal_cross_derivatives (F W:ℂ→ℂ){z:ℂ}
    (df:DifferentiableAt ℝ F z)(cw:ContDiffAt ℝ 2 W z)
    (wedge:fderiv ℝ F z 1*fderiv ℝ W z I=fderiv ℝ F z I*fderiv ℝ W z 1):
    fderiv ℝ (physicalHolomorphicFormComponent F W I) z 1 =
      fderiv ℝ (physicalHolomorphicFormComponent F W 1) z I:=by
  rw [derivative_of_component F W df cw,derivative_of_component F W df cw,wedge,cw.isSymmSndFDerivAt (by norm_num) 1 I]

/-- Holomorphic differentials in any common conformal parameter have zero
wedge even in real physical coordinates on the original graph. -/
theorem two_holomorphic_functions_in_one_actual_smooth_parameter_have_zero_wedge_in_any_physical_chart
    (f w q:ℂ→ℂ){z:ℂ}(df:DifferentiableAt ℂ f (q z))(dw:DifferentiableAt ℂ w (q z))(dq:DifferentiableAt ℝ q z):
    fderiv ℝ (f ∘ q) z 1*fderiv ℝ (w ∘ q) z I=fderiv ℝ (f ∘ q) z I*fderiv ℝ (w ∘ q) z 1:=by
  have ff:=(df.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp z dq.hasFDerivAt
  have ww:=(dw.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp z dq.hasFDerivAt
  rw [ff.fderiv,ww.fderiv]
  change (fderiv ℝ q z 1*deriv f (q z))*(fderiv ℝ q z I*deriv w (q z))=(fderiv ℝ q z I*deriv f (q z))*(fderiv ℝ q z 1*deriv w (q z))
  ring

/-- Exact Stokes formula in spatial, potentially nonconformal, log coordinates. -/
theorem the_angular_period_of_a_closed_physical_complex_form_changes_by_its_radial_seam_difference
    (F W:ℂ→ℂ)(a b:ℝ×ℝ)(order:a≤b)
    (hf:∀q∈Icc a b,ContDiffAt ℝ 1 F (Complex.equivRealProdCLM.symm q))
    (hw:∀q∈Icc a b,ContDiffAt ℝ 2 W (Complex.equivRealProdCLM.symm q))
    (wedge:∀q∈Icc a b,let z:=Complex.equivRealProdCLM.symm q
      fderiv ℝ F z 1*fderiv ℝ W z I=fderiv ℝ F z I*fderiv ℝ W z 1):
    let E:=Complex.equivRealProdCLM.symm
    let A:=physicalHolomorphicFormComponent F W I
    let B:=physicalHolomorphicFormComponent F W 1
    (∫ t in a.2..b.2,A (E (b.1,t)))-(∫ t in a.2..b.2,A (E (a.1,t))) =
      (∫ x in a.1..b.1,B (E (x,b.2)))-(∫ x in a.1..b.1,B (E (x,a.2))):=by
  intro E A B
  let u:=fun q:ℝ×ℝ=>A (E q)
  let v:=fun q:ℝ×ℝ=> -B (E q)
  have cu(d:ℂ)(q:ℝ×ℝ)(hq:q∈Icc a b):ContDiffAt ℝ 1 (fun p:ℝ×ℝ=>physicalHolomorphicFormComponent F W d (E p)) q:=
    ((hf q hq).mul ((ContinuousLinearMap.apply ℝ ℂ d).contDiff.contDiffAt.comp _ ((hw q hq).fderiv_right (by norm_num)))).comp q E.contDiff.contDiffAt
  have uc(q:ℝ×ℝ)(hq:q∈Icc a b):ContDiffAt ℝ 1 u q:=cu I q hq
  have vc(q:ℝ×ℝ)(hq:q∈Icc a b):ContDiffAt ℝ 1 v q:=(cu 1 q hq).neg
  have ez:E (1,0)=1:=by simp [E,Complex.equivRealProdCLM_symm_apply]
  have ei:E (0,1)=I:=by simp [E,Complex.equivRealProdCLM_symm_apply]
  have diff(d:ℂ)(q:ℝ×ℝ)(hq:q∈Icc a b):DifferentiableAt ℝ (physicalHolomorphicFormComponent F W d) (E q):=
    ((hf q hq).differentiableAt (by decide)).mul ((ContinuousLinearMap.apply ℝ ℂ d).differentiableAt.comp _ (((hw q hq).fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero))
  have cancel(q:ℝ×ℝ)(hq:q∈Icc a b):fderiv ℝ u q (1,0)+fderiv ℝ v q (0,1)=0:=by
    have first:=(diff I q hq).hasFDerivAt.comp q E.hasFDerivAt
    have second:=((diff 1 q hq).hasFDerivAt.comp q E.hasFDerivAt).neg
    rw [show fderiv ℝ u q=_ from first.fderiv,show fderiv ℝ v q=_ from second.fderiv]
    simp only [neg_apply,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,ez,ei]
    exact sub_eq_zero.mpr (physical_holomorphic_form_components_have_equal_cross_derivatives F W ((hf q hq).differentiableAt (by decide)) (hw q hq) (wedge q hq))
  have eq:=MeasureTheory.integral_divergence_prod_Icc_of_hasFDerivAt_of_le u v (fderiv ℝ u) (fderiv ℝ v) a b order
    (fun q hq=>(uc q hq).continuousAt.continuousWithinAt) (fun q hq=>(vc q hq).continuousAt.continuousWithinAt)
    (fun q hq=>((uc q ⟨⟨hq.1.1.le,hq.2.1.le⟩,⟨hq.1.2.le,hq.2.2.le⟩⟩).differentiableAt (by decide)).hasFDerivAt)
    (fun q hq=>((vc q ⟨⟨hq.1.1.le,hq.2.1.le⟩,⟨hq.1.2.le,hq.2.2.le⟩⟩).differentiableAt (by decide)).hasFDerivAt)
    (integrableOn_zero.congr_fun (fun q hq=>(cancel q hq).symm) measurableSet_Icc)
  rw [setIntegral_congr_fun measurableSet_Icc (fun q hq=>cancel q hq)] at eq
  simp only [u,v,integral_zero,intervalIntegral.integral_neg] at eq
  linear_combination -eq
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_angular_period_of_a_closed_physical_complex_form_changes_by_its_radial_seam_difference
