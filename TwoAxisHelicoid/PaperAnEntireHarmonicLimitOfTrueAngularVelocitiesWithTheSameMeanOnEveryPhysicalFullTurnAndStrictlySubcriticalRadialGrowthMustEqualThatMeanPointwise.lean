import TwoAxisHelicoid.PaperAnEntireRealHarmonicFullTurnPeriodicLimitWithStrictlySubunitRadialGrowthIsAffineInTheLogarithmicRadiusAndHasNoAngularVariation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex MeasureTheory InnerProductSpace
open scoped Topology Interval
theorem a_continuous_real_function_with_the_same_angular_window_integral_at_every_complex_mark_is_periodic_in_the_actual_window_width
    (v:ℂ→ℝ)(cv:Continuous v)(T C:ℝ)(integral:∀z:ℂ,(∫t in 0..T,v (z+t • I))=C):
    Periodic v (T • I):=by
  intro z
  let g(t:ℝ):=v (z+t • I)
  have cg:Continuous g:=cv.comp (continuous_const.add (continuous_id.smul continuous_const))
  let P(t:ℝ):=∫s in 0..t,g s
  have dp(t:ℝ):HasDerivAt P (g t) t:=(cg.integral_hasStrictDerivAt 0 t).hasDerivAt
  have shift(t:ℝ):P (T+t)-P t=C:=by
    have eq: (∫s in 0..T,g (t+s))=C:=by
      simpa only [g,add_smul,add_assoc] using integral (z+t • I)
    rw [intervalIntegral.integral_comp_add_left,add_zero,add_comm t T] at eq
    have add:=intervalIntegral.integral_add_adjacent_intervals (cg.intervalIntegrable (μ:=volume) 0 t) (cg.intervalIntegrable (μ:=volume) t (T+t))
    change _+_=P (T+t) at add
    change P t+(∫s in t..T+t,g s)=P (T+t) at add
    linarith only [add,eq]
  have d:HasDerivAt (fun t:ℝ=>P (T+t)-P t) (g T-g 0) 0:=by
    have qa:HasDerivAt (fun t:ℝ=>P (T+t)) (g T) 0:=by
      have atT:HasDerivAt P (g T) (T+0):=by simpa only [add_zero] using dp T
      simpa only [Function.comp_def,mul_one] using! atT.comp 0 ((hasDerivAt_id' 0).const_add T)
    exact qa.sub (dp 0)
  rw [show (fun t:ℝ=>P (T+t)-P t)=fun _=>C by funext t;exact shift t] at d
  have eql:g T-g 0=0:=by simpa only [deriv_const] using d.deriv.symm
  simpa only [g,zero_smul,add_zero] using sub_eq_zero.mp eql
theorem an_entire_real_harmonic_function_with_the_same_integral_across_all_full_angular_turns_and_subcritical_radial_growth_on_one_turn_is_constant_everywhere
    (v:ℂ→ℝ)(hv:HarmonicOnNhd v univ)(C:ℝ)(integral:∀z:ℂ,(∫t in 0..(2*Real.pi),v (z+t • I))=C)
    {B k:ℝ}(bp:0<B)(k0:0≤k)(k1:k<1)(rate:∀z:ℂ,0≤z.im → z.im≤2*Real.pi → |v z|≤B*Real.exp (k*|z.re|)):
    ∀z:ℂ,v z=C/(2*Real.pi):=by
  have cv:Continuous v:=continuous_iff_continuousAt.mpr (fun z=>(hv z (mem_univ _)).1.continuousAt)
  have qper:=a_continuous_real_function_with_the_same_angular_window_integral_at_every_complex_mark_is_periodic_in_the_actual_window_width v cv (2*Real.pi) C integral
  have eq:(2*Real.pi) • I=2*(Real.pi:ℂ)*I:=by change ((2*Real.pi:ℝ):ℂ)*I=2*(Real.pi:ℂ)*I;push_cast;rfl
  have per:Periodic v (2*Real.pi*I):=eq ▸ qper
  have grow(z:ℂ):|v z|≤B*Real.exp (k*|z.re|):=by
    let p:ℝ:=2*Real.pi
    have pp:0<p:=by dsimp [p];positivity
    let n:ℤ:=⌊z.im/p⌋
    let w:ℂ:=z+((-n:ℤ):ℂ)*(2*Real.pi*I)
    have rim:w.im=z.im-(n:ℝ)*p:=by simp [w,p,Complex.mul_im,Complex.mul_re];ring
    have rre:w.re=z.re:=by simp [w,Complex.mul_re,Complex.mul_im]
    have val:v w=v z:=per.int_mul (-n) z
    have m:=rate w (rim ▸ Int.sub_floor_div_mul_nonneg z.im pp) ((rim ▸ Int.sub_floor_div_mul_lt z.im pp).le)
    simpa only [val,rre] using m
  obtain ⟨a,b,formula⟩:=an_entire_real_harmonic_full_turn_periodic_function_with_strictly_subunit_radial_growth_is_affine_in_the_logarithmic_radius v hv per bp k0 k1 grow
  intro z
  have val:=integral z
  have const:(fun t:ℝ=>v (z+t • I))=fun _=>v z:=by funext t;rw [formula,formula z];simp
  rw [const,intervalIntegral.integral_const,sub_zero,smul_eq_mul] at val
  exact (eq_div_iff (by positivity)).mpr ((mul_comm _ _).trans val)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_entire_real_harmonic_function_with_the_same_integral_across_all_full_angular_turns_and_subcritical_radial_growth_on_one_turn_is_constant_everywhere
