import TwoAxisHelicoid.PaperTheActualOneTurnHorizontalConjugateDisplacementOnTheExternalMaterialGraphIsBoundedByTheProductOfItsInitialSlopeAndItsActualSeparationSlope
import TwoAxisHelicoid.PaperTheActualHorizontalCorrectionAtInfinityHasAnExactSingleValuedLogarithmicLiftWhoseExponentialRecoversPreciselyTheCorrectedHorizontalProjection
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex InnerProductSpace
open scoped Topology RealInnerProductSpace
/-- The genuine logarithmic correction has small full real derivative. The estimate uses the actual global normalization and the true physical Cartesian graph slope. -/
theorem at_any_one_sixteenth_displacement_and_quarter_slope_seed_the_normalized_horizontal_logarithmic_shift_is_differentiable_with_half_lipschitz_differential
    (U:ℂ→ℂ)(b:ℂ){R:ℝ}(rp:0<R)(z p:ℂ)(small:‖b-U z‖≤‖materialHorizontalLogProjection R z‖/16)(ps:‖p‖≤1/4)
    (du:DifferentiableAt ℝ U z)(law:∀v,fderiv ℝ U z v=horizontalGraphConjugateError p (v*materialHorizontalLogProjection R z)):
    let S:=materialNormalizedLogHorizontalShift U b R
    DifferentiableAt ℝ S z ∧ ‖fderiv ℝ S z‖≤1/2:=by
  let E:=materialHorizontalLogProjection R
  let q:=E z
  let k:=(b-U z)/q
  let S:=materialNormalizedLogHorizontalShift U b R
  have qp:0<‖q‖:=norm_pos_iff.mpr (mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr rp.ne'))
  have qn:=norm_pos_iff.mp qp
  obtain ⟨slit,lower,_,_,_⟩:=the_logarithmic_lift_of_the_actual_normalized_horizontal_coordinate_has_exact_exponential_and_small_displacement U b rp z small
  have de:HasDerivAt E q z:=(Complex.hasDerivAt_exp z).mul_const _
  have dlog:= (Complex.hasDerivAt_log slit).hasFDerivAt.restrictScalars ℝ
  have ds:DifferentiableAt ℝ S z:=by
    have sub:DifferentiableAt ℝ (fun t=>b-U t) z:=du.const_sub b
    have inv:DifferentiableAt ℝ (fun t=>(E t)⁻¹) z:=(de.differentiableAt.inv (show E z≠0 from qn)).restrictScalars ℝ
    have ratio:DifferentiableAt ℝ (fun t=>(b-U t)/E t) z:=by simpa only [div_eq_mul_inv,Pi.mul_def] using sub.mul inv
    have mm:DifferentiableAt ℝ (fun t=>1+(b-U t)/E t) z:=ratio.const_add 1
    exact (dlog.differentiableAt.comp z mm).neg
  refine ⟨ds,ContinuousLinearMap.opNorm_le_bound _ (by norm_num) ?_⟩
  intro v
  let line(t:ℝ):ℂ:=z+t • v
  have l0:line 0=z:=by simp [line]
  have dl:HasDerivAt line v 0:=by simpa only [line,one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add z
  let u:=fderiv ℝ U z v
  have ud:HasDerivAt (U∘line) u 0:=by
    have h:HasFDerivAt U (fderiv ℝ U z) (line 0):=l0.symm▸du.hasFDerivAt
    exact h.comp_hasDerivAt _ dl
  have ed:HasDerivAt (E∘line) (v*q) 0:=by
    have h:HasDerivAt E q (line 0):=by rwa [l0]
    exact (h.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt _ dl
  have kd:HasDerivAt (fun t:ℝ=>(b-U (line t))/E (line t)) ((-u*q-(b-U z)*(v*q))/q^2) 0:=by
    have h:=((ud.const_sub b).fun_div ed (by change E (line 0)≠0;rw [l0];exact qn))
    simpa only [Function.comp_apply,l0] using h
  have hd:HasDerivAt (S∘line) (-((-u*q-(b-U z)*(v*q))/q^2*(1+k)⁻¹)) 0:=by
    have lk:HasDerivAt Complex.log (1+k)⁻¹ (1+(b-U (line 0))/E (line 0)):=by rw [l0];exact Complex.hasDerivAt_log slit
    exact ((lk.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt 0 (kd.const_add 1)).neg
  have zt:HasDerivAt (S∘line) (fderiv ℝ S z v) 0:=by
    have ss:HasFDerivAt S (fderiv ℝ S z) (line 0):=by rw [l0];exact ds.hasFDerivAt
    exact ss.comp_hasDerivAt _ dl
  have uq:‖u‖≤‖v‖*‖q‖/8:=by
    change ‖fderiv ℝ U z v‖≤_
    rw [law]
    have h:=the_true_horizontal_graph_conjugate_error_has_quadratic_absolute_bound p (v*q)
    rw [norm_mul] at h
    have sm:‖p‖^2≤(1/4:ℝ)^2:=pow_le_pow_left₀ (norm_nonneg _) ps _
    nlinarith [mul_le_mul_of_nonneg_right sm (mul_nonneg (norm_nonneg v) qp.le)]
  have e:(-u*q-(b-U z)*(v*q))/q^2=(-u-(b-U z)*v)/q:=by field_simp [qn]
  rw [zt.unique hd,norm_neg,norm_mul,e,norm_div,norm_inv]
  have a:‖-u-(b-U z)*v‖≤‖v‖*‖q‖/4:=by
    have t:=norm_sub_le (-u) ((b-U z)*v)
    rw [norm_neg,norm_mul] at t
    change ‖b-U z‖≤‖q‖/16 at small
    nlinarith only [t,uq,mul_le_mul_of_nonneg_right small (norm_nonneg v),mul_nonneg (norm_nonneg v) qp.le]
  have bnd:‖-u-(b-U z)*v‖/‖q‖≤‖v‖/4:=(div_le_iff₀ qp).2 (by linarith)
  have den:‖1+k‖⁻¹≤2:=(inv_le_comm₀ (by linarith) (by norm_num)).2 (by simpa using lower)
  calc
    _≤(‖v‖/4)*2:=mul_le_mul bnd den (by positivity) (by positivity)
    _=_:=by ring
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.at_any_one_sixteenth_displacement_and_quarter_slope_seed_the_normalized_horizontal_logarithmic_shift_is_differentiable_with_half_lipschitz_differential
