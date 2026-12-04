import TwoAxisHelicoid.PaperConicalHeightFluxMaximizers
import Mathlib.Analysis.Calculus.Deriv.Slope

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace

/-- A conical height extremum imposes a tangent estimate on each
actual physical curve. The radial norm causes no differentiability
requirement at its center. -/
theorem physical_curve_tangent_conical_flux_bound
    (Y:ℝ→E3)(H J:ℝ→ℝ){v:E3}{h j:ℝ}{κ slope:ℝ}
    (kp:0<κ)(lp:0<slope)(dy:HasDerivAt Y v 0)(dh:HasDerivAt H h 0)(dj:HasDerivAt J j 0)
    (near:∀ᶠ t in 𝓝 (0:ℝ),H 0-κ*‖Y 0‖ < H t-κ*‖Y t‖ →
      slope*((H t-κ*‖Y t‖)-(H 0-κ*‖Y 0‖)) < |J 0|-|J t|):
    h≤κ*‖v‖+|j|/slope:=by
  have cH:=dh.tendsto_slope_zero_right
  have cY:=dy.tendsto_slope_zero_right.norm
  have cJ:=dj.tendsto_slope_zero_right.abs
  apply le_of_tendsto_of_tendsto cH ((tendsto_const_nhds.mul cY).add (cJ.div_const slope))
  filter_upwards [self_mem_nhdsWithin,near.filter_mono nhdsWithin_le_nhds] with t pos test
  have pt:0<t:=pos
  have inc:H t-H 0≤κ*‖Y t-Y 0‖+|J t-J 0|/slope:=by
    have nd:=norm_sub_norm_le (Y t) (Y 0)
    by_cases g:H 0-κ*‖Y 0‖ < H t-κ*‖Y t‖
    · have a:=test g
      have jd:|J 0|-|J t|≤|J t-J 0|:=by simpa only [Real.norm_eq_abs,abs_sub_comm] using norm_sub_norm_le (J 0) (J t)
      have c:((H t-κ*‖Y t‖)-(H 0-κ*‖Y 0‖))≤|J t-J 0|/slope:=
        (le_div_iff₀ lp).mpr (by rw [mul_comm];exact a.le.trans jd)
      linarith [mul_le_mul_of_nonneg_left nd kp.le]
    · have fin:0≤|J t-J 0|/slope:=by positivity
      linarith [mul_le_mul_of_nonneg_left nd kp.le]
  simp only [zero_add,smul_eq_mul,norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (inv_pos.mpr pt)]
  calc
    t⁻¹*(H t-H 0) ≤ t⁻¹*(κ*‖Y t-Y 0‖+|J t-J 0|/slope) := mul_le_mul_of_nonneg_left inc (inv_nonneg.mpr pt.le)
    _ = _ := by ring
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.physical_curve_tangent_conical_flux_bound
