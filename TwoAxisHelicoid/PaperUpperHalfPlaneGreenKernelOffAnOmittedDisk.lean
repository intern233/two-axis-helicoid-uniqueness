import TwoAxisHelicoid.PaperDisjointHarmonicSlabFacesForceUnboundedConjugate
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ComplexConjugate

/-- The upper half-plane Green kernel is strictly positive. Outside a genuine
disk around its pole it is bounded by a constant times the sine of the
polar angle; in particular it vanishes at both straight boundary rays. -/
theorem upper_halfplane_log_green_le_sine_off_ball
    (w c:ℂ) (hw:0<w.im) (hc:0<c.im) {δ:ℝ} (dpos:0<δ) (far:δ≤‖w-c‖):
    0<Real.log ‖w-conj c‖-Real.log ‖w-c‖ ∧
    Real.log ‖w-conj c‖-Real.log ‖w-c‖≤
      (2*c.im*((δ+‖c‖)/δ^2))*(w.im/‖w‖):=by
  have posd:0<‖w-c‖:=dpos.trans_le far
  have diff:‖w-conj c‖^2-‖w-c‖^2=4*w.im*c.im:=by
    simp only [Complex.sq_norm,Complex.normSq_apply,sub_re,sub_im,conj_re,conj_im]
    ring
  have rise:‖w-c‖<‖w-conj c‖:=by nlinarith [norm_nonneg (w-conj c),mul_pos hw hc]
  have posn:=posd.trans rise
  have qpos:0<‖w-conj c‖^2/‖w-c‖^2:=by positivity
  have logs:Real.log (‖w-conj c‖^2/‖w-c‖^2)=2*(Real.log ‖w-conj c‖-Real.log ‖w-c‖):=by
    rw [Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    push_cast
    ring
  have bound:=Real.log_le_sub_one_of_pos qpos
  rw [logs] at bound
  have k:Real.log ‖w-conj c‖-Real.log ‖w-c‖≤2*w.im*c.im/‖w-c‖^2:=by
    apply (le_div_iff₀ (sq_pos_of_pos posd)).mpr
    have k':=(le_div_iff₀ (sq_pos_of_pos posd)).mp (show 2*(Real.log ‖w-conj c‖-Real.log ‖w-c‖)+1≤‖w-conj c‖^2/‖w-c‖^2 by linarith)
    nlinarith only [k',diff]
  have nw:0<‖w‖:=lt_of_lt_of_le hw (le_trans (le_abs_self _) (Complex.abs_im_le_norm w))
  have tri:‖w‖≤‖w-c‖+‖c‖:=by simpa only [sub_add_cancel] using norm_add_le (w-c) c
  have ratio:‖w‖/‖w-c‖^2≤(δ+‖c‖)/δ^2:=by
    calc
      _≤(‖w-c‖+‖c‖)/‖w-c‖^2:=div_le_div_of_nonneg_right tri (by positivity)
      _=1/‖w-c‖+‖c‖/‖w-c‖^2:=by field_simp
      _≤1/δ+‖c‖/δ^2:=add_le_add (one_div_le_one_div_of_le dpos far)
        (div_le_div_of_nonneg_left (norm_nonneg _) (sq_pos_of_pos dpos) (pow_le_pow_left₀ dpos.le far 2))
      _=_:=by field_simp
  refine ⟨sub_pos.mpr (Real.log_lt_log posd rise),k.trans ?_⟩
  calc
    _=(2*c.im*(w.im/‖w‖))*(‖w‖/‖w-c‖^2):=by field_simp
    _≤(2*c.im*(w.im/‖w‖))*((δ+‖c‖)/δ^2):=mul_le_mul_of_nonneg_left ratio (by positivity)
    _=_:=by ring
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.upper_halfplane_log_green_le_sine_off_ball
