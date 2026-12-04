import TwoAxisHelicoid.PaperParabolicExponentialAbsorption
import TwoAxisHelicoid.PaperParabolicBarrierPositiveTrace
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Complex

theorem parabolic_side_power {d q k:ℝ} (qn:q<0) (dec:1+d*q<0) (kp:0<k):
    ∀ᶠ x:ℝ in atTop,∀z:ℂ,|z.im|=x^d/2→x*‖z‖^q≤k:=by
  let L:ℝ:=(1/2:ℝ)^q
  have tend:Tendsto (fun x:ℝ=>L*(x^(1+d*q))) atTop (𝓝 (L*0)):=
    tendsto_const_nhds.mul (tendsto_rpow_neg_atTop (by linarith : 0< -(1+d*q)) |>.congr (fun x=>by rw [neg_neg]))
  rw [mul_zero] at tend
  filter_upwards [eventually_gt_atTop (0:ℝ),tend.eventually_le_const kp] with x xp small
  intro z side
  have low:(1/2:ℝ)*x^d≤‖z‖:=by have h:=Complex.abs_im_le_norm z;rw [side] at h;linarith
  calc x*‖z‖^q≤x*(((1/2:ℝ)*x^d)^q):=mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) low qn.le) xp.le
       _=L*x^(1+d*q):=by
         rw [Real.mul_rpow (by norm_num : (0:ℝ)≤1/2) (Real.rpow_nonneg xp.le d),←Real.rpow_mul xp.le,Real.rpow_add xp,Real.rpow_one];ring
       _≤k:=small

theorem parabolicBarrier_horizontal (m η x:ℝ) (xp:0<x):1/x≤parabolicBarrier m η (x:ℂ):=by
  have z:‖(x:ℂ)‖=x:=by rw [Complex.norm_real,Real.norm_of_nonneg xp.le]
  simp only [parabolicBarrier,parabolicMono,Complex.ofReal_re,Complex.ofReal_im,pow_one,pow_zero,zero_pow (by decide : 2≠0),zero_mul,mul_zero,mul_one,sub_zero,parabolicRad_norm,z]
  rw [show (-2:ℝ)= -(2:ℝ) from rfl,Real.rpow_neg xp.le,Real.rpow_two]
  have pos:0≤x*x^(-m-1):=mul_nonneg xp.le (Real.rpow_nonneg xp.le _)
  have id:x*(x^2)⁻¹=1/x:=by field_simp
  linarith

theorem parabolicBarrier_upper {m η:ℝ} (hm:1≤m) (ep:0≤η) {z:ℂ} (xr:1≤z.re):
    parabolicBarrier m η z≤2/z.re:=by
  let r:=‖z‖
  have xz:z.re ≤ r:=(le_abs_self _).trans (Complex.abs_re_le_norm _)
  have r1:1 ≤ r:=xr.trans xz
  have xp:0<z.re:=zero_lt_one.trans_le xr
  have rp:0<r:=xp.trans_le xz
  have a:r^(-m-1)≤r^(-2:ℝ):=Real.rpow_le_rpow_of_exponent_le r1 (by linarith)
  have n:0≤η*(z.im^2*r^(-m-2)):=mul_nonneg ep (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg rp.le _))
  have eq:parabolicBarrier m η z=z.re*r^(-2:ℝ)+z.re*r^(-m-1)-η*(z.im^2*r^(-m-2)):=by simp [parabolicBarrier,parabolicMono,parabolicRad_norm,r]
  have t:r*r^(-2:ℝ)=1/r:=by rw [Real.rpow_neg rp.le,Real.rpow_two];field_simp
  calc parabolicBarrier m η z≤r*r^(-2:ℝ)+r*r^(-2:ℝ):=by
         rw [eq];have p1:=mul_le_mul_of_nonneg_right xz (Real.rpow_nonneg rp.le (-2))
         have p2:=mul_le_mul xz a (Real.rpow_nonneg rp.le _) rp.le;linarith
       _=2/r:=by rw [t];ring
       _≤2/z.re:=div_le_div_of_nonneg_left (by norm_num) xp xz
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.parabolic_side_power
#print axioms TwoAxisHelicoid.Paper.parabolicBarrier_upper
