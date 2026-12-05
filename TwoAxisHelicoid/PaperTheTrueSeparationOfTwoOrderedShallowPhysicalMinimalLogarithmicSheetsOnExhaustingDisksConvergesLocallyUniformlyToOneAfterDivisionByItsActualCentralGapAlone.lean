import TwoAxisHelicoid.PaperPositivityOfARealOrderedPairOfPhysicalMinimalGraphsControlsTheAbsoluteRelativeDeviationOfItsTrueGapFromItsCentralGapOnEveryNestedLogarithmicSubdisk
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped Topology ContDiff
theorem the_ratio_of_the_actual_separation_of_ordered_true_shallow_minimal_sheets_to_its_own_central_separation_converges_to_one_uniformly_on_every_fixed_logarithmic_disk
    (l:Ultrafilter ℕ)(f g:ℕ→ℂ→ℝ)(w:ℕ→ℂ)
    (field:∀T:ℝ,∀ᶠ i in (l:Filter ℕ),∀z∈ball (w i) T,
      (ContDiffAt ℝ 2 (f i) z ∧ SublinearSepLogMinimal (f i) z ∧ sublinearSepGradSq (f i) z≤Real.exp (2*z.re)/4) ∧
      (ContDiffAt ℝ 2 (g i) z ∧ SublinearSepLogMinimal (g i) z ∧ sublinearSepGradSq (g i) z≤Real.exp (2*z.re)/4) ∧ f i z<g i z)
    {R:ℝ}(rp:0<R):
    TendstoUniformlyOn (fun i z=>(g i (w i+z)-f i (w i+z))/(g i (w i)-f i (w i))) (fun _=>1) (l:Filter ℕ) (closedBall (0:ℂ) R):=by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε ep
  let θ:=angularVelocityOscillationFactor
  have fac:=actual_angular_velocity_oscillation_factor_belongs_to_the_open_unit_interval
  have decay:Tendsto (fun k:ℕ=>θ^k) atTop (𝓝 0):=tendsto_pow_atTop_nhds_zero_of_lt_one fac.1.le fac.2
  obtain ⟨k,small⟩:=(decay.eventually_lt_const (lt_min (show 0<ε/2 by positivity) (by norm_num : (0:ℝ)<1/2))).exists
  have unit:θ^k<1/2:=small.trans_le (min_le_right _ _)
  have fee:θ^k<ε/2:=small.trans_le (min_le_left _ _)
  have powpos:0≤θ^k:=pow_nonneg fac.1.le _
  let T:=(R+1)*4^k
  have tp:0<T:=by dsimp only [T];positivity
  have step:T/4^k=R+1:=by dsimp only [T];field_simp
  filter_upwards [field (T+(R+1))] with i fi z hz
  let u:=w i
  let v:=w i+z
  let D(q:ℂ):=g i q-f i q
  have d:dist v u≤R:=by
    rw [show dist v u=‖z‖ by dsimp only [v,u];rw [dist_eq_norm,add_sub_cancel_left]]
    exact mem_closedBall_zero_iff.mp hz
  have radius(y:ℂ)(near:dist y u≤R):ball y T⊆ball u (T+(R+1)):=by
    intro q hq
    change dist q u<T+(R+1)
    linarith only [dist_triangle q y u,mem_ball.mp hq,near]
  have lw(y x:ℂ)(near:dist y u≤R)(near':dist x y≤R):(1-θ^k)*D y≤D x:=by
    have sub:=radius y near
    apply the_actual_positive_gap_between_two_shallow_true_minimal_sheets_is_bounded_below_by_one_minus_the_universal_oscillation_factor_to_the_nth_power_times_the_central_gap_on_each_nested_logarithmic_subdisk (f i) (g i) y tp (fun z hh=>(fi z (sub hh)).1) (fun z hh=>(fi z (sub hh)).2.1) (fun z hh=>(fi z (sub hh)).2.2.le) k
    rw [step]
    exact near'.trans_lt (lt_add_one _)
  have uu:dist u u≤R:=by simpa using rp.le
  have uo:0<D u:=sub_pos.mpr ((fi u (mem_ball_self (by positivity))).2.2)
  have one:=lw u v uu d
  have back:=lw v u d ((dist_comm v u) ▸ d)
  let t:=D v/D u
  have lo:1-θ^k≤t:=(le_div_iff₀ uo).mpr one
  have mult:(1-θ^k)*t≤1:=by
    change (1-θ^k)*(D v/D u)≤1
    rw [←mul_div_assoc]
    exact (div_le_one uo).mpr back
  have tn:0<t:=lt_of_lt_of_le (by linarith only [unit]) lo
  have tx:t≤2:=by nlinarith only [mult,mul_nonneg tn.le (sub_nonneg.mpr unit.le)]
  have diff:t-1≤2*θ^k:=by nlinarith only [mult,mul_nonneg (sub_nonneg.mpr tx) powpos]
  change dist (1:ℝ) t<ε
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [lo,diff,fee,ep]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_ratio_of_the_actual_separation_of_ordered_true_shallow_minimal_sheets_to_its_own_central_separation_converges_to_one_uniformly_on_every_fixed_logarithmic_disk
