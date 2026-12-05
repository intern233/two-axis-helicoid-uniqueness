import TwoAxisHelicoid.PaperTransverseLeafProjection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Metric Topology Function Complex
open scoped Topology unitInterval
/-- The length estimate on the physical projected semicircle is uniform,
including near the two points on the transverse straight line. -/
theorem the_physical_semicircle_has_lipschitz_parametrization (r:ℝ)(rp:0≤r)(a b:unitInterval):
    ‖(r:ℂ)*Complex.exp (((Real.pi*(a:ℝ):ℝ):ℂ)*Complex.I)-
      (r:ℂ)*Complex.exp (((Real.pi*(b:ℝ):ℝ):ℂ)*Complex.I)‖≤(r*Real.pi)*dist a b:=by
  let x:=Real.pi*(a:ℝ)
  let y:=Real.pi*(b:ℝ)
  have eq:Complex.exp ((x:ℂ)*Complex.I)-Complex.exp ((y:ℂ)*Complex.I)=
      Complex.exp ((y:ℂ)*Complex.I)*(Complex.exp (Complex.I*((x-y:ℝ):ℂ))-1):=by
    rw [mul_sub,mul_one,←Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [←mul_sub,show Complex.exp (((Real.pi*(a:ℝ):ℝ):ℂ)*Complex.I)-Complex.exp (((Real.pi*(b:ℝ):ℝ):ℂ)*Complex.I)=_ from eq,
    norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg rp,Complex.norm_exp_ofReal_mul_I,one_mul]
  have delta:‖x-y‖=Real.pi*dist a b:=by
    change |Real.pi*(a:ℝ)-Real.pi*(b:ℝ)|=Real.pi*|(a:ℝ)-(b:ℝ)|
    rw [←mul_sub,abs_mul,abs_of_pos Real.pi_pos]
  calc _ ≤r*‖x-y‖:=mul_le_mul_of_nonneg_left Real.norm_exp_I_mul_ofReal_sub_one_le rp
       _ =_:=by rw [delta,mul_assoc]

/-- A function with nonnegative edge values and small angular Lipschitz
constant has a lower affine barrier in the *linear* upper-half-plane height. -/
theorem semicircle_edge_sign_and_angular_speed_give_a_linear_height_barrier
    (H:unitInterval→ℝ){r k:ℝ}(rp:0≤r)(kp:0≤k)(left:0≤H 0)(right:0≤H 1)
    (speed:∀a b:unitInterval,|H a-H b|≤(k*r)*dist a b):
    ∀t:unitInterval,0≤H t+k*(r*Real.sin (Real.pi*(t:ℝ))):=by
  intro t
  have sinBound(x:ℝ)(lo:0≤x)(hi:x≤1/2):x≤Real.sin (Real.pi*x):=by
    have h:=Real.le_sin_mul (x:=2*x) (by linarith only [lo]) (by linarith only [hi])
    rw [show Real.pi/2*(2*x)=Real.pi*x by ring] at h
    exact (by linarith only [h,lo])
  by_cases half:(t:ℝ)≤1/2
  · have s:=sinBound t t.2.1 half
    have d:dist t 0=(t:ℝ):=by change |(t:ℝ)-0|=_;rw [sub_zero,abs_of_nonneg t.2.1]
    have l:=neg_le_of_abs_le (speed t 0)
    rw [d] at l
    have z:=mul_le_mul_of_nonneg_left s (mul_nonneg kp rp)
    linarith only [l,left,z,show k*(r*Real.sin (Real.pi*(t:ℝ)))=(k*r)*Real.sin (Real.pi*(t:ℝ)) by ring]
  · have s:=sinBound (1-(t:ℝ)) (sub_nonneg.mpr t.2.2) (by linarith)
    rw [show Real.pi*(1-(t:ℝ))=Real.pi-Real.pi*(t:ℝ) by ring,Real.sin_pi_sub] at s
    have d:dist t 1=1-(t:ℝ):=by change |(t:ℝ)-1|=_;rw [abs_of_nonpos (sub_nonpos.mpr t.2.2)];ring
    have l:=neg_le_of_abs_le (speed t 1)
    rw [d] at l
    have z:=mul_le_mul_of_nonneg_left s (mul_nonneg kp rp)
    linarith only [l,right,z,show k*(r*Real.sin (Real.pi*(t:ℝ)))=(k*r)*Real.sin (Real.pi*(t:ℝ)) by ring]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.the_physical_semicircle_has_lipschitz_parametrization
#print axioms TwoAxisHelicoid.Paper.semicircle_edge_sign_and_angular_speed_give_a_linear_height_barrier
