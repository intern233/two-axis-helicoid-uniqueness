import TwoAxisHelicoid.PaperOnEveryFullPhysicalCircleWithOneZeroTheTrueWeightedRadialHeightFluxIsBoundedByTheCompleteAngularAndRadialEnergyUniformlyInTheZeroAngle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter
open scoped Topology

theorem a_height_field_which_meets_its_floor_on_an_arc_of_width_at_most_one_turn_has_uniform_amplitude_from_its_actual_small_relative_angular_velocity
    (h d:ℝ→ℝ){s t c A κ:ℝ}(len:t-s≤2*Real.pi)(ap:0≤A)(kp:0≤κ)(small:κ≤1/16)
    (dh:∀y∈Icc s t,HasDerivAt h (d y) y)(speed:∀y∈Icc s t,|d y|≤A+κ*|h y|)
    (touch:∃z∈Icc s t,h z=c):
    ∀y∈Icc s t,|h y-c|≤16*(A+κ*|c|):=by
  obtain ⟨z,hz,ez⟩:=touch
  have hc:ContinuousOn h (Icc s t):=fun u hu=>(dh u hu).continuousAt.continuousWithinAt
  obtain ⟨q,hq,top⟩:=isCompact_Icc.exists_isMaxOn ⟨z,hz⟩ ((hc.sub continuousOn_const).abs)
  let M:=|h q-c|
  have up(y:ℝ)(hy:y∈Icc s t):|h y-c|≤M:=top hy
  have v(y:ℝ)(hy:y∈Icc s t):|h y|≤M+|c|:=by
    have tri:=abs_add_le (h y-c) c
    rw [sub_add_cancel] at tri
    linarith only [tri,up y hy]
  let B:=A+κ*(M+|c|)
  have bn:0≤B:=by dsimp [B,M];positivity
  have cap(y:ℝ)(hy:y∈Icc s t):‖deriv h y‖≤B:=by
    rw [(dh y hy).deriv,Real.norm_eq_abs]
    exact (speed y hy).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (v y hy) kp))
  have travel:‖h q-h z‖≤B*‖q-z‖:=(convex_Icc s t).norm_image_sub_le_of_norm_deriv_le (fun y hy=>(dh y hy).differentiableAt) cap hz hq
  have wide:‖q-z‖≤8:=by
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith only [hq.1,hq.2,hz.1,hz.2,len,Real.pi_lt_four]
  have m:M≤8*B:=by simpa only [ez,Real.norm_eq_abs,mul_comm B 8] using travel.trans (mul_le_mul_of_nonneg_left wide bn)
  have spend:=mul_le_mul_of_nonneg_right small (abs_nonneg (h q-c))
  change κ*M≤1/16*M at spend
  intro y hy
  dsimp [B] at m
  nlinarith only [up y hy,m,spend]

theorem the_squared_positive_height_cutoff_and_its_radial_derivative_have_a_uniform_product_bound_at_quarter_power_height_growth
    {u du c ε K y:ℝ}(ep:0≤ε)(kp:0≤K)
    (height:|u-c|≤K*Real.exp (y/4))(slope:|du|≤K*Real.exp (y/4)):
    let a:=max 0 (u-c-ε)
    |a^2*(2*a*du)|≤2*K^4*Real.exp y:=by
  intro a
  have an:0≤a:=le_max_left .. 
  have cap:a≤K*Real.exp (y/4):=max_le (mul_nonneg kp (Real.exp_pos _).le) (by linarith only [height,le_abs_self (u-c),ep])
  have poweq:(Real.exp (y/4))^4=Real.exp y:=by rw [←Real.exp_nat_mul];congr 1;ring
  rw [abs_mul,abs_of_nonneg (sq_nonneg a),abs_mul,abs_of_nonneg (by positivity : 0≤2*a)]
  have u:=mul_le_mul (pow_le_pow_left₀ an cap 2) (mul_le_mul (mul_le_mul_of_nonneg_left cap (by norm_num : (0:ℝ)≤2)) slope (abs_nonneg _) (by positivity)) (by positivity) (by positivity)
  calc
    _ ≤ (K*Real.exp (y/4))^2*((2*(K*Real.exp (y/4)))*(K*Real.exp (y/4))):=u
    _=2*K^4*(Real.exp (y/4))^4:=by ring
    _=_:=by rw [poweq]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_height_field_which_meets_its_floor_on_an_arc_of_width_at_most_one_turn_has_uniform_amplitude_from_its_actual_small_relative_angular_velocity
#print axioms TwoAxisHelicoid.Paper.the_squared_positive_height_cutoff_and_its_radial_derivative_have_a_uniform_product_bound_at_quarter_power_height_growth
