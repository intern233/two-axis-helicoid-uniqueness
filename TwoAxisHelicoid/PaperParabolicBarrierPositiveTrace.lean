import TwoAxisHelicoid.PaperParabolicBarrierLaplacian
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Complex

theorem parabolicLap_factored (m η:ℝ) {z:ℂ} (nz:z≠0):parabolicLap (parabolicBarrier m η) z=
    parabolicRad (-m-2) z*((m^2-1)*(z.re/‖z‖)+η*(2-m^2)-η*(4-m^2)*(z.re/‖z‖)^2):=by
  have rp:=norm_pos_iff.mpr nz
  have one:parabolicRad (-m-3) z=parabolicRad (-m-2) z/‖z‖:=by
    rw [parabolicRad_norm,parabolicRad_norm,show -m-3=(-m-2)-1 by ring,Real.rpow_sub rp,Real.rpow_one]
  have two:parabolicRad (-m-4) z=parabolicRad (-m-2) z/‖z‖^2:=by
    rw [parabolicRad_norm,parabolicRad_norm,show -m-4=(-m-2)-2 by ring,Real.rpow_sub rp,Real.rpow_two]
  have q:z.im^2=‖z‖^2-z.re^2:=by linarith [parabolic_sq z]
  rw [parabolicLap_barrier _ _ nz,one,two,q]
  field_simp [rp.ne'];ring

theorem parabolicLap_lower {m:ℝ} (hm:1<m) (top:m≤11/10) {z:ℂ} (re:0<z.re):
    (m-1)/8*parabolicRad (-m-2) z≤parabolicLap (parabolicBarrier m ((m-1)/4)) z:=by
  have nz:z≠0:=fun k=>by rw [k,zero_re] at re;exact re.false
  let u:=z.re/‖z‖
  let η:ℝ:=(m-1)/4
  have ep:0<η:=by dsimp [η];linarith
  have rp:=norm_pos_iff.mpr nz
  have up:0≤u:=div_nonneg re.le rp.le
  have um:u≤1:=(div_le_one rp).mpr ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have us:u^2≤u:=by nlinarith [mul_nonneg up (sub_nonneg.mpr um)]
  have sq:m^2≤(11/10:ℝ)^2:=pow_le_pow_left₀ (by linarith) top 2
  have d:0≤η*(4-m^2):=mul_nonneg ep.le (by linarith)
  have dm:η*(4-m^2)≤m^2-1:=by
    calc η*(4-m^2)≤η*4:=mul_le_mul_of_nonneg_left (by linarith [sq_nonneg m]) ep.le
         _=m-1:=by dsimp [η];ring
         _≤m^2-1:=by nlinarith [mul_nonneg (sub_nonneg.mpr hm.le) (by linarith : 0≤m)]
  have pos:η/2≤(m^2-1)*u+η*(2-m^2)-η*(4-m^2)*u^2:=by
    have t:=mul_le_mul_of_nonneg_left us d
    have s:=mul_le_mul_of_nonneg_right dm up
    have g:=mul_le_mul_of_nonneg_left (by linarith : (1/2:ℝ)≤2-m^2) ep.le
    linarith
  rw [parabolicLap_factored _ _ nz,mul_comm (parabolicRad _ z)]
  exact mul_le_mul_of_nonneg_right (show (m-1)/8≤_ from by simpa only [show η/2=(m-1)/8 by dsimp [η];ring] using pos)
    (by rw [parabolicRad_norm];exact Real.rpow_nonneg (norm_nonneg _) _)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.parabolicLap_lower
