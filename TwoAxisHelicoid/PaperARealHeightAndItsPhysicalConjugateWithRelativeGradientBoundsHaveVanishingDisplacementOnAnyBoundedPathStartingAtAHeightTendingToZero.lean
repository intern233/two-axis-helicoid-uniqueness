import TwoAxisHelicoid.PaperTheComplexDifferentialOfARealHarmonicHeightOnAnyConformalDiskIsControlledByTheActualHeightOscillationOnItsBoundaryCircle
import Mathlib.Analysis.Calculus.Deriv.MeanValue
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology
theorem on_a_unit_parameter_interval_a_relative_height_differential_bound_controls_the_entire_companion_displacement_by_the_starting_height_times_an_explicit_gronwall_factor
    (h v h' v':ℝ→ℝ){A:ℝ}(ap:0≤A)(h0:0≤h 0)
    (ch:ContinuousOn h (Icc 0 1))(cv:ContinuousOn v (Icc 0 1))
    (dh:∀s∈Ioo (0:ℝ) 1,HasDerivAt h (h' s) s)(dv:∀s∈Ioo (0:ℝ) 1,HasDerivAt v (v' s) s)
    (bh:∀s∈Ioo (0:ℝ) 1,h' s≤A*h s)(bv:∀s∈Ioo (0:ℝ) 1,|v' s|≤A*h s):
    |v 1-v 0|≤(A*Real.exp A)*h 0:=by
  let f(s:ℝ):=h s*Real.exp (-A*s)
  let D(s:ℝ):=h' s*Real.exp (-A*s)+h s*(Real.exp (-A*s)*(-A))
  have df(s:ℝ)(hs:s∈Ioo (0:ℝ) 1):HasDerivAt f (D s) s:=by
    simpa only [f,D,mul_one,Pi.mul_apply] using! (dh s hs).mul (((hasDerivAt_id' s).const_mul (-A)).exp)
  have d0(s:ℝ)(hs:s∈Ioo (0:ℝ) 1):D s≤0:=by
    calc D s=(h' s-A*h s)*Real.exp (-A*s):=by dsimp only [D];ring
         _≤0:=mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (bh s hs)) (Real.exp_pos _).le
  have ii:interior (Icc (0:ℝ) 1)=Ioo 0 1:=interior_Icc
  have anti:AntitoneOn f (Icc 0 1):=antitoneOn_of_hasDerivWithinAt_nonpos (f':=D) (convex_Icc _ _)
    (ch.mul ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn))
    (fun s hs=>(df s (ii ▸ hs)).hasDerivWithinAt) (fun s hs=>d0 s (ii ▸ hs))
  obtain ⟨s,hs,mv⟩:=exists_hasDerivAt_eq_slope v v' zero_lt_one cv dv
  have a:=anti (left_mem_Icc.mpr zero_le_one) (Ioo_subset_Icc_self hs) hs.1.le
  have ratio:h s/Real.exp (A*s)≤h 0:=by
    simpa only [f,neg_mul,Real.exp_neg,mul_zero,Real.exp_zero,inv_one,mul_one,div_eq_mul_inv] using a
  have val:h s≤h 0*Real.exp A:=((div_le_iff₀ (Real.exp_pos _)).mp ratio).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_of_le_one_right ap hs.2.le)) h0)
  have e:v' s=v 1-v 0:=by simpa using mv
  calc |v 1-v 0|=|v' s|:=congrArg abs e.symm
       _≤ A*h s:=bv s hs
       _≤A*(h 0*Real.exp A):=mul_le_mul_of_nonneg_left val ap
       _=_:=by ring
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.on_a_unit_parameter_interval_a_relative_height_differential_bound_controls_the_entire_companion_displacement_by_the_starting_height_times_an_explicit_gronwall_factor
