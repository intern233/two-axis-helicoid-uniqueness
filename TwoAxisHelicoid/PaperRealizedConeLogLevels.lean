import TwoAxisHelicoid.PaperSmallConeAngularRoot
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology

/-- A continuous retraction onto the closed unit disk, equal to the
ordinary complex coordinate on that disk. -/
theorem continuous_closed_unit_disk_retraction :
    ∃j:C(ℂ,closedBall (0:ℂ) 1),∀z∈closedBall (0:ℂ) 1,(j z:ℂ)=z:=by
  let h(z:ℂ):ℝ:=max 1 ‖z‖
  have hp(z:ℂ):0<h z:=zero_lt_one.trans_le (le_max_left _ _)
  have ch:Continuous h:=continuous_const.max continuous_norm
  let f(z:ℂ):ℂ:=(h z)⁻¹ • z
  have cf:Continuous f:=(ch.inv₀ (fun z=>(hp z).ne')).smul continuous_id
  have inside(z:ℂ):f z∈closedBall (0:ℂ) 1:=by
    rw [mem_closedBall,dist_zero_right]
    change ‖(h z)⁻¹ • z‖≤1
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hp z))]
    have b:=mul_le_mul_of_nonneg_left (show ‖z‖≤h z from le_max_right _ _) (inv_pos.mpr (hp z)).le
    simpa only [inv_mul_cancel₀ (hp z).ne'] using b
  refine ⟨⟨fun z=>⟨f z,inside z⟩,cf.subtype_mk _⟩,?_⟩
  intro z hz
  have small:‖z‖≤1:=by simpa only [mem_closedBall,dist_zero_right] using hz
  change (max (1:ℝ) ‖z‖)⁻¹ • z=z
  rw [max_eq_left small,inv_one,one_smul]

/-- The intersection of a small relative-slope height graph with its
center cone is realized at every nearby angle, at a unique log-radius
within the central quarter disk. -/
theorem relative_height_derivative_gives_cone_log_level
    {H:ℂ→ℝ}{a:ℝ}(an:0≤a)(small:a≤1/2)(hp:∀z∈ball (0:ℂ) 1,0<H z)
    (sm:∀z∈ball (0:ℂ) 1,DifferentiableAt ℝ H z)
    (der:∀z∈ball (0:ℂ) 1,∀v:ℂ,‖fderiv ℝ H z v‖≤a*H z*‖v‖):
    let J:=Icc (-(1/4):ℝ) (1/4)
    ∃F:C(J,ℝ),F ⟨0,by constructor <;> norm_num⟩=0 ∧
      (∀t:J,F t∈J ∧ H ⟨F t,(t:ℝ)⟩=Real.exp (F t)*H 0) ∧
      (∀t s:J,|F t-F s|≤2*a*|(t:ℝ)-(s:ℝ)|) ∧
      ∀t:J,∀x∈J,H ⟨x,(t:ℝ)⟩=Real.exp x*H 0→x=F t:=by
  let L(z:ℂ):=Real.log (H z)-Real.log (H 0)
  have d(z:ℂ)(hz:z∈ball (0:ℂ) 1):HasFDerivAt L ((H z)⁻¹ • fderiv ℝ H z) z:=
    (((sm z hz).hasFDerivAt.log (hp z hz).ne').sub_const (Real.log (H 0)))
  have dl(z:ℂ)(hz:z∈ball (0:ℂ) 1):‖fderiv ℝ L z‖≤a:=by
    rw [(d z hz).fderiv];apply ContinuousLinearMap.opNorm_le_bound _ an
    intro v
    rw [_root_.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hp z hz))]
    have b:=mul_le_mul_of_nonneg_left (der z hz v) (inv_pos.mpr (hp z hz)).le
    calc
      _≤(H z)⁻¹*(a*H z*‖v‖):=b
      _=_:=by field_simp [(hp z hz).ne']
  have cz:ContinuousOn L (ball (0:ℂ) 1):=fun z hz=>(d z hz).continuousAt.continuousWithinAt
  obtain ⟨F,F0,root,bd,unique⟩:=unit_log_chart_cone_level_roots an small (show L 0=0 by simp [L]) cz
    (fun z hz w hw=>by
      have e:‖L z-L w‖≤a*‖z-w‖:=(convex_ball (0:ℂ) 1).norm_image_sub_le_of_norm_fderiv_le
        (fun p h=>(d p h).differentiableAt) dl hw hz
      simpa only [Real.norm_eq_abs] using e)
  have h0:=hp 0 (mem_ball_self zero_lt_one)
  let J:=Icc (-(1/4):ℝ) (1/4)
  have inz(x:ℝ)(hx:x∈J)(t:J):(⟨x,(t:ℝ)⟩:ℂ)∈ball 0 1:=by
    apply mem_ball_zero_iff.mpr
    have nb:=Complex.norm_le_abs_re_add_abs_im (⟨x,(t:ℝ)⟩:ℂ)
    change ‖(⟨x,(t:ℝ)⟩:ℂ)‖≤|x|+|(t:ℝ)| at nb
    linarith [abs_le.mpr hx,abs_le.mpr t.2]
  refine ⟨F,F0,fun t=>⟨(root t).1,?_⟩,bd,?_⟩
  · have eq:= congrArg Real.exp (root t).2
    change Real.exp (Real.log (H ⟨F t,(t:ℝ)⟩)-Real.log (H 0))=_ at eq
    rw [Real.exp_sub,Real.exp_log (hp _ (inz _ (root t).1 t)),Real.exp_log h0] at eq
    exact (div_eq_iff h0.ne').mp eq
  · intro t x hx eq
    apply unique t x hx
    change Real.log (H ⟨x,(t:ℝ)⟩)-Real.log (H 0)=x
    rw [eq,Real.log_mul (Real.exp_pos _).ne' h0.ne',Real.log_exp,add_sub_cancel_right]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.continuous_closed_unit_disk_retraction
#print axioms TwoAxisHelicoid.Paper.relative_height_derivative_gives_cone_log_level
