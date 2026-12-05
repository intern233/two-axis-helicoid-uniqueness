import TwoAxisHelicoid.PaperTheActualCartesianSlopeOfTheLogarithmicMaterialHeightControlsItsEntireRealDerivativeInEveryDirectionWithOnlyItsPhysicalRadiusFactor
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- The two quarter-disks are over centers one physical turn apart. Pointwise true slope controls their whole Lipschitz cost, and the true relative one-turn error pays it when the absolute slope is chosen small. -/
theorem a_uniform_genuine_cartesian_slope_bound_and_a_relative_true_full_turn_horizontal_error_pay_the_entire_local_physical_order_budget_on_every_quarter_disk
    (h:ℂ→ℝ)(U:ℂ→ℂ){R:ℝ}(rp:0<R)(k:ℝ)(V Ω:Set ℂ)(cover:∀w∈V,closedBall w 1⊆Ω)
    (turn:∀w∈V,w+(k:ℂ)*I∈V)(a C:ℝ)(ap:0≤a)(_cp:0≤C)(paid:128*C*a^2≤1)
    (diff:∀z∈Ω,DifferentiableAt ℝ h z)(small:∀z∈Ω,‖materialCartesianSlopeOfLogHeight h R z‖≤a)
    (order:∀z∈Ω,h (z+(k:ℂ)*I)<h z)
    (error:∀z∈Ω,‖U (z+(k:ℂ)*I)-U z‖≤8*a*C*(h z-h (z+(k:ℂ)*I))):
    ∀w∈V,∀z∈closedBall w (1/4),h (z+(k:ℂ)*I)<h z ∧ ∃L:ℝ,0≤L ∧
      (∀u∈closedBall (w+(k:ℂ)*I) (1/4),|h u-h (z+(k:ℂ)*I)|≤L*‖u-(z+(k:ℂ)*I)‖) ∧
      8*L*‖U (z+(k:ℂ)*I)-U z‖≤‖materialHorizontalLogProjection R z‖*(h z-h (z+(k:ℂ)*I)):=by
  let τ:ℂ:=(k:ℂ)*I
  have tp:τ.re=0:=by simp [τ,Complex.mul_re]
  have incl(y:ℂ):closedBall y (1/4:ℝ)⊆closedBall y 1:=closedBall_subset_closedBall (by norm_num)
  have radius(v:ℂ):‖materialHorizontalLogProjection R v‖=Real.exp v.re*R:=by rw [materialHorizontalLogProjection,norm_mul,Complex.norm_exp,Complex.norm_real,Real.norm_of_nonneg rp.le]
  have cap:Real.exp (1/2)<2:=by
    have e:(Real.exp (1/2))^2=Real.exp 1:=by rw [sq,←Real.exp_add];norm_num
    nlinarith [Real.exp_one_lt_d9,Real.exp_pos (1/2)]
  intro w hw z hz
  have vo:=turn w hw
  have origin:=cover w hw (incl _ hz)
  have orderZ:=order z origin
  let r:=‖materialHorizontalLogProjection R z‖
  have rr:0≤r:=norm_nonneg _
  let K:=2*r*a
  have kp:0≤K:=by dsimp only [K];positivity
  let S:=closedBall (w+τ) (1/4:ℝ)
  have zin:z+τ∈S:=by simpa only [S,mem_closedBall,dist_add_right] using hz
  have bound(u:ℂ)(hu:u∈S):‖materialHorizontalLogProjection R u‖≤2*r:=by
    have dz:= (Complex.abs_re_le_norm (z-w)).trans (show ‖z-w‖≤1/4 by simpa [mem_closedBall,dist_eq_norm] using hz)
    have du:|u.re-w.re|≤1/4:=by
      have hin:‖u-(w+τ)‖≤1/4:=by simpa [S,mem_closedBall,dist_eq_norm] using hu
      simpa only [Complex.sub_re,Complex.add_re,tp,add_zero] using (Complex.abs_re_le_norm (u-(w+τ))).trans hin
    rw [Complex.sub_re] at dz
    have hdist:u.re-z.re≤1/2:=by linarith [(abs_le.mp dz).1,(abs_le.mp du).2]
    have exp:Real.exp (u.re-z.re)≤2:=(Real.exp_le_exp.mpr hdist).trans cap.le
    have scale:‖materialHorizontalLogProjection R u‖=Real.exp (u.re-z.re)*r:=by
      rw [radius,show r=Real.exp z.re*R from radius z,←mul_assoc,←Real.exp_add,sub_add_cancel]
    rw [scale]
    exact mul_le_mul_of_nonneg_right exp rr
  have inΩ(u:ℂ)(hu:u∈S):u∈Ω:=cover (w+τ) vo (incl _ hu)
  have fder(u:ℂ)(hu:u∈S):‖fderiv ℝ h u‖≤K:=by
    calc _≤‖materialCartesianSlopeOfLogHeight h R u‖*‖materialHorizontalLogProjection R u‖:=the_operator_norm_of_the_actual_log_height_differential_is_bounded_by_its_genuine_cartesian_slope_times_its_true_radius h rp u (diff u (inΩ u hu))
         _≤a*(2*r):=mul_le_mul (small u (inΩ u hu)) (bound u hu) (norm_nonneg _) ap
         _=_:=by dsimp only [K];ring
  refine ⟨orderZ,K,kp,?_,?_⟩
  · intro u hu
    have lip:‖h u-h (z+τ)‖≤K*‖u-(z+τ)‖:=(convex_closedBall (w+τ) (1/4:ℝ)).norm_image_sub_le_of_norm_hasFDerivWithin_le (fun t ht=>(diff t (inΩ t ht)).hasFDerivAt.hasFDerivWithinAt) fder zin hu
    simpa only [Real.norm_eq_abs] using lip
  · have gap:0≤h z-h (z+τ):=sub_nonneg.mpr orderZ.le
    calc 8*K*‖U (z+τ)-U z‖≤8*K*(8*a*C*(h z-h (z+τ))):=mul_le_mul_of_nonneg_left (error z origin) (by positivity)
         _=(128*C*a^2)*(r*(h z-h (z+τ))):=by dsimp only [K];ring
         _≤1*(r*(h z-h (z+τ))):=mul_le_mul_of_nonneg_right paid (mul_nonneg rr gap)
         _=_:=one_mul _
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_uniform_genuine_cartesian_slope_bound_and_a_relative_true_full_turn_horizontal_error_pay_the_entire_local_physical_order_budget_on_every_quarter_disk
