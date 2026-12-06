import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter MeasureTheory
open scoped Topology Interval

private theorem angular_arc_energy_below_first_frequency (f d:ℝ→ℝ){a b κ:ℝ}
    (width:a≤b)(kp:0≤κ)(short:κ*(b-a)<Real.pi)
    (fa:f a=0)(fb:f b=0)(df:∀x∈Icc a b,HasDerivAt f (d x) x)(dc:ContinuousOn d (Icc a b)):
    κ^2*(∫ x in a..b,(f x)^2) ≤ ∫ x in a..b,(d x)^2:=by
  let v:=fun x:ℝ=>κ*(x-(a+b)/2)
  let q:=fun x=> -κ*Real.tan (v x)
  let G:=fun x=>q x*(f x)^2
  let g:=fun x=>(-κ^2-(q x)^2)*(f x)^2+q x*(2*f x*d x)
  have dv(x:ℝ):HasDerivAt v κ x:=by
    simpa only [mul_one] using ((hasDerivAt_id' x).sub_const ((a+b)/2)).const_mul κ
  have nz (x:ℝ)(hx:x∈Icc a b):Real.cos (v x)≠0:=by
    apply (Real.cos_pos_of_mem_Ioo _).ne'
    dsimp [v]
    constructor <;> nlinarith only [short,mul_le_mul_of_nonneg_left hx.1 kp,mul_le_mul_of_nonneg_left hx.2 kp]
  have dq(x:ℝ)(hx:x∈Icc a b):HasDerivAt q (-κ^2-(q x)^2) x:=by
    have w:=((Real.hasDerivAt_tan (nz x hx)).comp x (dv x)).const_mul (-κ)
    convert w using 1
    dsimp [q]
    have eq:=Real.one_add_tan_sq_mul_cos_sq_eq_one (nz x hx)
    field_simp [(nz x hx)]
    linear_combination -κ^2 * eq
  have dg(x:ℝ)(hx:x∈Icc a b):HasDerivAt G (g x) x:=by
    convert (dq x hx).mul ((df x hx).pow 2) using 1
    dsimp [g];ring
  have fc:ContinuousOn f (Icc a b):=fun x hx=>(df x hx).continuousAt.continuousWithinAt
  have qc:ContinuousOn q (Icc a b):=fun x hx=>(dq x hx).continuousAt.continuousWithinAt
  have gc:ContinuousOn g (Icc a b):=(continuousOn_const.sub (qc.pow 2)).mul (fc.pow 2) |>.add (qc.mul ((continuousOn_const.mul fc).mul dc))
  have gi:=gc.intervalIntegrable_of_Icc (μ:=volume) width
  have fi:IntervalIntegrable (fun x=>(f x)^2) volume a b:=(fc.pow 2).intervalIntegrable_of_Icc width
  have di:IntervalIntegrable (fun x=>(d x)^2) volume a b:=(dc.pow 2).intervalIntegrable_of_Icc width
  have zero:∫ x in a..b,g x=0:=by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx=>dg x (by simpa only [uIcc_of_le width] using hx)) gi]
    simp [G,fa,fb]
  have comp:=intervalIntegral.integral_mono_on width gi (di.sub (fi.const_mul (κ^2))) (fun x _=>show g x≤(d x)^2-κ^2*(f x)^2 by dsimp [g];nlinarith only [sq_nonneg (d x-q x*f x)])
  rw [zero,intervalIntegral.integral_sub di (fi.const_mul (κ^2)),intervalIntegral.integral_const_mul] at comp
  linarith only [comp]

/-- The exact limiting frequency is included.  The comparison field used in
the proof stays finite even at the true zero boundary values. -/
theorem sharp_angular_dirichlet_energy_on_an_actual_interval_for_every_frequency_times_width_at_most_pi
    (f d:ℝ→ℝ){a b κ:ℝ}(width:a≤b)(kp:0≤κ)(short:κ*(b-a)≤Real.pi)
    (fa:f a=0)(fb:f b=0)(df:∀x∈Icc a b,HasDerivAt f (d x) x)(dc:ContinuousOn d (Icc a b)):
    κ^2*(∫ x in a..b,(f x)^2) ≤ ∫ x in a..b,(d x)^2:=by
  have lim:Tendsto (fun t:ℝ=>(t*κ)^2*(∫ x in a..b,(f x)^2)) (𝓝[<] (1:ℝ)) (𝓝 (κ^2*(∫ x in a..b,(f x)^2))):=by
    have c:Continuous (fun t:ℝ=>(t*κ)^2*(∫ x in a..b,(f x)^2)):=by fun_prop
    simpa only [one_mul] using ((c.continuousAt (x:=1)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio 1)))
  apply le_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show (0:ℝ)<1 by norm_num))] with t ht tp
  have cut:t<1:=ht
  have pos:0<t:=tp
  have le:t*(κ*(b-a))≤t*Real.pi:=mul_le_mul_of_nonneg_left short pos.le
  exact angular_arc_energy_below_first_frequency f d width (mul_nonneg pos.le kp) (by rw [mul_assoc];nlinarith only [le,mul_lt_mul_of_pos_right cut Real.pi_pos]) fa fb df dc
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.sharp_angular_dirichlet_energy_on_an_actual_interval_for_every_frequency_times_width_at_most_pi
