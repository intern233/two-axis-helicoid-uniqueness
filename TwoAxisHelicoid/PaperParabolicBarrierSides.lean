import TwoAxisHelicoid.PaperParabolicBoundaryPowers
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Complex

theorem parabolicBarrier_factored (m η:ℝ) {z:ℂ} (nz:z≠0):parabolicBarrier m η z=
    ‖z‖^(-m)*(z.re*‖z‖^(m-2)+z.re/‖z‖-η*(1-(z.re/‖z‖)^2)):=by
  let r:=‖z‖
  have rp:0<r:=norm_pos_iff.mpr nz
  have eq:parabolicBarrier m η z=z.re*r^(-2:ℝ)+z.re*r^(-m-1)-η*(z.im^2*r^(-m-2)):=by simp [parabolicBarrier,parabolicMono,parabolicRad_norm,r]
  have a:r^(-2:ℝ)=r^(-m)*r^(m-2):=by rw [←Real.rpow_add rp];congr 1;ring
  have b:r^(-m-1)=r^(-m)/r:=by rw [Real.rpow_sub rp,Real.rpow_one]
  have c:r^(-m-2)=r^(-m)/r^2:=by rw [Real.rpow_sub rp,Real.rpow_two]
  have ys:z.im^2=r^2-z.re^2:=by dsimp [r];linarith [parabolic_sq z]
  change _=r^(-m)*(z.re*r^(m-2)+z.re/r-η*(1-(z.re/r)^2))
  rw [eq,a,b,c,ys];field_simp [rp.ne']

theorem parabolicBarrier_side_nonpos {α m η:ℝ} (ap:0<α) (m2:m<2) (crit:1+(1+α)*(m-2)<0) (ep:0<η):
    ∀ᶠ x:ℝ in atTop,∀z:ℂ,z.re=x→|z.im|=x^(1+α)/2→parabolicBarrier m η z≤0:=by
  have small:=parabolic_side_power (d:=1+α) (q:=m-2) (by linarith) crit (show 0<η/4 by positivity)
  have u0:=parabolic_side_power (d:=1+α) (q:= -1) (by norm_num) (by linarith) (lt_min (by norm_num : (0:ℝ)<1/2) (show 0<η/4 by positivity))
  filter_upwards [eventually_gt_atTop (0:ℝ),small,u0] with x xp hs us
  intro z zr side
  have nz:z≠0:=by intro e;rw [e,zero_re] at zr;linarith
  have t:=hs z side
  have u:=us z side
  rw [Real.rpow_neg_one,←div_eq_mul_inv] at u
  have un:0≤x/‖z‖:=div_nonneg xp.le (norm_nonneg _)
  have uhalf: x/‖z‖≤1/2:=u.trans (min_le_left _ _)
  have usq:(x/‖z‖)^2≤1/4:=by nlinarith [pow_le_pow_left₀ un uhalf 2]
  have bound:η*(3/4)≤η*(1-(x/‖z‖)^2):=mul_le_mul_of_nonneg_left (by linarith) ep.le
  rw [parabolicBarrier_factored _ _ nz,zr]
  exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (norm_nonneg _) _) (by linarith [u.trans (min_le_right _ _)])
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.parabolicBarrier_side_nonpos
