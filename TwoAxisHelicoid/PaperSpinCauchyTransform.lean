import TwoAxisHelicoid.PaperSpinCauchyFundamentalSolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Filter Topology Set MeasureTheory
open scoped ContDiff Topology Convolution

private theorem spinCauchy_locallyIntegrable : LocallyIntegrable (fun z : ℂ=>z⁻¹) volume := by
  apply locallyIntegrable_of_norm_le_rpow (C:=1) (α:=1) (by simp) (by simp)
  · exact ae_of_all _ (fun z=>by simp [Real.rpow_neg (norm_nonneg _)])
  · exact measurable_id.inv.aestronglyMeasurable

private theorem spinDbar_translate_reflect (f : ℂ → ℂ) (hf : Differentiable ℝ f) (x z : ℂ) :
    spinDbar (fun w=>f (x-w)) z = -spinDbar f (x-z) := by
  have h := ((hf (x-z)).hasFDerivAt.comp z ((hasFDerivAt_const x z).sub (hasFDerivAt_id z)))
  unfold spinDbar
  rw [show fderiv ℝ (fun w=>f (x-w)) z = _ from h.fderiv]
  change ((fderiv ℝ f (x-z)) (0-1)+I*(fderiv ℝ f (x-z)) (0-I))/2=_
  rw [zero_sub,zero_sub,map_neg,map_neg]
  ring

/-- The usual Cauchy transform, using the locally integrable singular kernel
and the real Lebesgue measure on a complex coordinate chart. -/
def spinCauchyTransform (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (Real.pi:ℂ)⁻¹ * ((fun w : ℂ=>w⁻¹) ⋆[ContinuousLinearMap.mul ℝ ℂ] f) z

theorem spinCauchyTransform_contDiff {n : ℕ∞} (f : ℂ → ℂ) (hf : ContDiff ℝ n f) (supp : HasCompactSupport f) :
    ContDiff ℝ n (spinCauchyTransform f) :=
  contDiff_const.mul (supp.contDiff_convolution_right _ spinCauchy_locallyIntegrable hf)

/-- The Cauchy transform solves the inhomogeneous d-bar equation pointwise
for arbitrary compactly supported C¹ data, without a solvability hypothesis. -/
theorem spinCauchyTransform_right_inverse (f : ℂ → ℂ) (hf : ContDiff ℝ 1 f) (supp : HasCompactSupport f) (x : ℂ) :
    spinDbar (spinCauchyTransform f) x = f x := by
  let L := ContinuousLinearMap.mul ℝ ℂ
  let K (w : ℂ) := w⁻¹
  let T := K ⋆[L] f
  have diff := supp.hasFDerivAt_convolution_right L spinCauchy_locallyIntegrable hf x
  have deriv (v : ℂ) : fderiv ℝ T x v = ∫ t,(t:ℂ)⁻¹*fderiv ℝ f (x-t) v := by
    rw [show fderiv ℝ T x = _ from diff.fderiv]
    exact convolution_precompR_apply L spinCauchy_locallyIntegrable (supp.fderiv ℝ) (hf.continuous_fderiv one_ne_zero) x v
  have int (v : ℂ) : Integrable (fun t : ℂ=>t⁻¹*fderiv ℝ f (x-t) v) :=
    (supp.fderiv_apply (𝕜:=ℝ) v).convolutionExists_right L spinCauchy_locallyIntegrable
      ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const) x
  have commute : spinDbar T x = ∫ t : ℂ,t⁻¹*spinDbar f (x-t) := by
    unfold spinDbar
    rw [deriv,deriv,← integral_const_mul,← integral_add (int 1) ((int I).const_mul I),← integral_div]
    apply integral_congr_ae
    filter_upwards [] with t
    ring
  let phi (z : ℂ) := f (x-z)
  have phiC : ContDiff ℝ 1 phi := hf.comp (contDiff_const.sub contDiff_id)
  have phiK : HasCompactSupport phi := supp.comp_homeomorph (Homeomorph.subLeft x)
  have fund := spinCauchyFundamentalSolution phi phiC phiK
  have eq (t : ℂ) : t⁻¹*spinDbar phi t = -(t⁻¹*spinDbar f (x-t)) := by
    rw [show spinDbar phi t = _ from spinDbar_translate_reflect f (hf.differentiable one_ne_zero) x t,mul_neg]
  rw [funext eq,integral_neg,neg_inj] at fund
  have uno : spinDbar (fun _ : ℂ => (Real.pi:ℂ)⁻¹) x = 0 := (spinDbar_eq_zero_iff (differentiableAt_const _)).2 (differentiableAt_const _)
  change spinDbar (fun z=>(Real.pi:ℂ)⁻¹*T z) x = f x
  rw [spinDbar_product (differentiableAt_const _) diff.differentiableAt,uno,commute,fund]
  simp [phi,Complex.real_smul]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinCauchyTransform_contDiff
#print axioms TwoAxisHelicoid.Paper.spinCauchyTransform_right_inverse
