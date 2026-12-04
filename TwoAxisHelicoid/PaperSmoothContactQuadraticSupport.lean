import TwoAxisHelicoid.PaperIntrinsicContactQuadraticObstacle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.MeanValue
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace

theorem cosine_linearization_remainder (x t:ℝ):
    |Real.cos (x+t)-Real.cos x+Real.sin x*t|≤t^2:=by
  let f(u:ℝ):=Real.cos (x+u*t)+u*(Real.sin x*t)
  let D(u:ℝ):=(-Real.sin (x+u*t)+Real.sin x)*t
  have der(u:ℝ):HasDerivAt f (D u) u:=by
    have h:=((hasDerivAt_id u).mul_const t).const_add x
    have e:HasDerivAt f ((-Real.sin (x+u*t))*(1*t)+1*(Real.sin x*t)) u:=((Real.hasDerivAt_cos _).comp u h).add ((hasDerivAt_id u).mul_const (Real.sin x*t))
    exact (show D u=(-Real.sin (x+u*t))*(1*t)+1*(Real.sin x*t) by dsimp [D];ring).symm ▸ e
  have bd(u:ℝ)(hu:u∈Ico (0:ℝ) 1):‖D u‖≤t^2:=by
    have b:=Real.abs_sin_sub_sin_le (x+u*t) x
    rw [add_sub_cancel_left,abs_mul,abs_of_nonneg hu.1] at b
    have c:|-Real.sin (x+u*t)+Real.sin x|≤|t|:=by
      rw [neg_add_eq_sub,abs_sub_comm]
      exact b.trans (mul_le_of_le_one_left (abs_nonneg _) hu.2.le)
    dsimp [D]
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right c (abs_nonneg _)).trans_eq (by rw [←sq,sq_abs])
  have h:=norm_image_sub_le_of_norm_deriv_le_segment' (a:=0) (b:=1) (f:=f) (fun u _=>(der u).hasDerivWithinAt) bd 1 (by simp)
  simpa only [f,one_mul,zero_mul,add_zero,zero_add,sub_zero,mul_one,Real.norm_eq_abs,add_sub_right_comm] using h

/-- The affine height plus the linearized harmonic conjugate has a
quadratic upper support at a smooth conical maximum. This holds globally
throughout the spatial unit ball, without choosing a local chart. -/
theorem smooth_contact_affine_conjugate_quadratic_bound {W:Set E3}(m:E3)(φ:E3→ℝ){κ a:ℝ}{y:E3}
    (kp:0≤κ)(yp:0<‖y‖)
    (maximal:∀z∈W,‖z‖≤1→inner ℝ z m-κ*‖z‖+1-Real.cos (a*φ z) ≤ inner ℝ y m-κ*‖y‖+1-Real.cos (a*φ y))
    (z:E3)(zw:z∈W)(unitBall:‖z‖≤1):
    inner ℝ (z-y) (m-(κ/‖y‖) • y)+(a*Real.sin (a*φ y))*(φ z-φ y)≤
      κ*‖z-y‖^2/(2*‖y‖)+a^2*(φ z-φ y)^2:=by
  have b:=le_abs_self (Real.cos (a*φ z)-Real.cos (a*φ y)+Real.sin (a*φ y)*(a*(φ z-φ y)))
  have t:=cosine_linearization_remainder (a*φ y) (a*(φ z-φ y))
  rw [show a*φ y+a*(φ z-φ y)=a*φ z by ring] at t
  have rb:=b.trans t
  have cone:=mul_le_mul_of_nonneg_left (physical_norm_tangent_quadratic_upper y z yp) kp
  have top:=maximal z zw unitBall
  rw [inner_sub_right,real_inner_smul_right,inner_sub_left]
  have h:κ*(‖z-y‖^2/(2*‖y‖))=κ*‖z-y‖^2/(2*‖y‖):=by ring
  rw [h] at cone
  ring_nf at rb cone top ⊢
  linarith only [rb,cone,top]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.smooth_contact_affine_conjugate_quadratic_bound
