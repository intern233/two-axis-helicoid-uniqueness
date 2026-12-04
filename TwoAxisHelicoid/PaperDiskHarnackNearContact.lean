import TwoAxisHelicoid.PaperPositiveDiskBoundary

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Metric
open scoped ComplexConjugate Topology

/-- A positive real part at the center of a disk is bounded by its
value at an interior point times four divided by the fractional
distance remaining to the circle. -/
theorem positive_disk_inner_contact_value {F:ℂ→ℂ} {p z:ℂ} {R:ℝ}
    (rp:0<R) (hz:z∈ball p R) (hol:DifferentiableOn ℂ F (ball p R))
    (pos:∀ w∈ball p R,0<(F w).re):
    (R-dist z p)*(F p).re≤4*R*(F z).re:=by
  let a:=(F p).re
  let b:=(F z).re
  let t:=dist z p/R
  let f:=fun w=>(F w-F p)/(F w+conj (F p))
  have ap:0<a:=pos _ (mem_ball_self rp)
  have bp:0<b:=pos _ hz
  have tp:0≤t:=div_nonneg dist_nonneg rp.le
  have t1:t<1:=(div_lt_one rp).mpr hz
  have den(w:ℂ)(pw:0<(F w).re):F w+conj (F p)≠0:=by
    intro eq
    have eq':=congrArg re eq
    simp only [add_re,conj_re,zero_re] at eq'
    linarith
  have diff(w:ℂ):‖F w+conj (F p)‖^2-‖F w-F p‖^2=4*(F w).re*a:=by
    dsimp only [a]
    simp only [Complex.sq_norm,Complex.normSq_apply,add_re,add_im,sub_re,sub_im,conj_re,conj_im]
    ring
  have df:DifferentiableOn ℂ f (ball p R):=fun w hw=>
    ((hol _ hw).sub_const _).div ((hol _ hw).add_const _) (den w (pos _ hw))
  have f0:f p=0:=by simp [f]
  have maps:MapsTo f (ball p R) (closedBall (f p) 1):=by
    intro w hw
    rw [f0,mem_closedBall_zero_iff]
    change ‖(F w-F p)/(F w+conj (F p))‖≤1
    rw [norm_div,div_le_one (norm_pos_iff.mpr (den w (pos _ hw)))]
    nlinarith [diff w,norm_nonneg (F w-F p),norm_nonneg (F w+conj (F p)),mul_pos (pos w hw) ap]
  have schwarz:=Complex.dist_le_div_mul_dist_of_mapsTo_ball df maps hz
  have bound:‖f z‖≤t:=by simpa only [f0,dist_zero_right,t,one_div,div_eq_mul_inv,mul_comm,mul_one,one_mul] using schwarz
  let D:=‖F z+conj (F p)‖
  let d:=‖F z-F p‖
  have dp:0<D:=norm_pos_iff.mpr (den _ bp)
  have small:d≤t*D:=(div_le_iff₀ dp).mp (by simpa only [f,norm_div] using bound)
  have ds:d^2≤t^2*D^2:=by simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) small 2
  have lo:a≤D:=by
    have e:=Complex.re_le_norm (F z+conj (F p))
    change _≤D at e
    rw [add_re,conj_re] at e
    linarith
  have lhs:(1-t)*a^2≤(1-t^2)*D^2:=
    mul_le_mul (by nlinarith [mul_nonneg tp (sub_nonneg.mpr t1.le)]) (pow_le_pow_left₀ ap.le lo 2)
      (sq_nonneg _) (by nlinarith [sq_nonneg t,mul_self_le_mul_self tp t1.le])
  have de:D^2-d^2=4*b*a:=diff _
  have est:(1-t)*a≤4*b:=by
    by_contra! bad
    have imp:=mul_lt_mul_of_pos_right bad ap
    nlinarith [lhs,ds,de]
  have scaled:=mul_le_mul_of_nonneg_left est rp.le
  have cancel:R*(1-t)=R-dist z p:=by dsimp only [t];field_simp [rp.ne']
  change (R-dist z p)*a≤4*R*b
  nlinarith [show (R-dist z p)*a≤R*(4*b) by simpa only [←mul_assoc,cancel] using scaled]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.positive_disk_inner_contact_value
