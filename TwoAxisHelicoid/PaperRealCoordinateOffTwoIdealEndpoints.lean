import TwoAxisHelicoid.PaperAlternatingPointsOnRoundIdealCircle
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology
open scoped Topology
/-- Real parametrization of the boundary circle with q removed. The other
marked endpoint p has parameter zero. -/
def roundBoundaryReal (p q z:ℂ):ℝ:=(roundBoundaryLeft p q z/roundBoundaryRight p q z).im

def roundBoundaryRealInverse (p q:ℂ)(t:ℝ):ℂ:=
  (q*p-(I*(t:ℂ))*(q-p)*q)/(q-(I*(t:ℂ))*(q-p))

private theorem real_inverse_den {p q:ℂ}(diff:p≠q)(norm:‖p‖=‖q‖)(t:ℝ):
    q-I*(t:ℂ)*(q-p)≠0:=by
  intro h
  have a:=congrArg Complex.re (sub_eq_zero.mp h)
  have b:=congrArg Complex.im (sub_eq_zero.mp h)
  simp only [mul_re,mul_im,I_re,I_im,ofReal_re,ofReal_im,mul_zero,zero_mul,sub_zero,zero_sub,
    one_mul,zero_add,sub_re,sub_im] at a b
  have sq:=congrArg (fun r:ℝ=>r^2) norm
  simp only [Complex.sq_norm,Complex.normSq_apply] at sq
  have ort:q.re*(q.re-p.re)+q.im*(q.im-p.im)=0:=by linear_combination (q.re-p.re)*a+(q.im-p.im)*b
  have zero:(q.re-p.re)^2+(q.im-p.im)^2=0:=by nlinarith
  apply diff
  apply Complex.ext <;> nlinarith [sq_nonneg (q.re-p.re),sq_nonneg (q.im-p.im)]

private theorem real_coordinate_inverse_spec {p q:ℂ}(qn:q≠0)(diff:p≠q)(norm:‖p‖=‖q‖)(t:ℝ):
    let z:=roundBoundaryRealInverse p q t
    ‖z‖=‖q‖ ∧ z≠q ∧ roundBoundaryLeft p q z/roundBoundaryRight p q z=I*(t:ℂ):=by
  intro z
  have den:=real_inverse_den diff norm t
  have eq:roundBoundaryLeft p q z=I*(t:ℂ)*roundBoundaryRight p q z:=by
    dsimp [roundBoundaryLeft,roundBoundaryRight,z,roundBoundaryRealInverse]
    field_simp [den]
    ring
  have nq:z≠q:=by
    intro e;rw [e] at eq
    simp [roundBoundaryLeft,roundBoundaryRight,qn,sub_ne_zero.mpr diff.symm] at eq
  have right:roundBoundaryRight p q z≠0:=mul_ne_zero (sub_ne_zero.mpr diff.symm) (sub_ne_zero.mpr nq)
  have ratio:= (div_eq_iff right).mpr eq
  have id:=round_boundary_two_point_norm_difference p q z
  dsimp only at id
  rw [eq,←add_one_mul,←sub_one_mul,norm_mul,norm_mul] at id
  have symm:‖I*(t:ℂ)+1‖=‖I*(t:ℂ)-1‖:=by
    rw [Complex.norm_def,Complex.norm_def];congr 1;simp [Complex.normSq_apply]
  rw [symm,sub_self,norm,sub_self,mul_zero,zero_mul,add_zero] at id
  have same:‖z‖^2=‖q‖^2:=sub_eq_zero.mp ((mul_eq_zero.mp id.symm).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr diff)))))
  exact ⟨by nlinarith [norm_nonneg z,norm_nonneg q],nq,ratio⟩

theorem round_boundary_real_coordinate_inverse {p q:ℂ}(qn:q≠0)(diff:p≠q)(norm:‖p‖=‖q‖):
    Continuous (roundBoundaryRealInverse p q) ∧
    (∀t:ℝ,‖roundBoundaryRealInverse p q t‖=‖q‖ ∧ roundBoundaryRealInverse p q t≠q ∧
      roundBoundaryReal p q (roundBoundaryRealInverse p q t)=t) ∧
    (∀z:ℂ,‖z‖=‖q‖→z≠q→
      roundBoundaryRealInverse p q (roundBoundaryReal p q z)=z ∧ ContinuousAt (roundBoundaryReal p q) z):=by
  refine ⟨?_,?_,?_⟩
  · unfold roundBoundaryRealInverse;apply Continuous.div₀ <;> first | fun_prop | exact real_inverse_den diff norm
  · intro t;obtain ⟨eq,nq,id⟩:=real_coordinate_inverse_spec qn diff norm t
    exact ⟨eq,nq,by simp [roundBoundaryReal,id]⟩
  intro z hz nq
  let A:=roundBoundaryLeft p q z
  let B:=roundBoundaryRight p q z
  have bn:B≠0:=mul_ne_zero (sub_ne_zero.mpr diff.symm) (sub_ne_zero.mpr nq)
  have re:(A/B).re=0:=by
    have eq:=round_boundary_two_point_norm_difference p q z
    change ‖A+B‖^2-‖A-B‖^2=_ at eq
    simp only [hz,norm,sub_self,mul_zero,zero_mul,add_zero] at eq
    simp only [Complex.sq_norm,Complex.normSq_apply,add_re,add_im,sub_re,sub_im] at eq
    rw [Complex.div_re]
    have e:A.re*B.re+A.im*B.im=0:=by nlinarith
    linear_combination (B.normSq)⁻¹*e
  let t:=roundBoundaryReal p q z
  have id:A/B=I*(t:ℂ):=by apply Complex.ext <;> simp [t,roundBoundaryReal,A,B,re]
  have eq: A=I*(t:ℂ)*B:=(div_eq_iff bn).mp id
  constructor
  · apply (div_eq_iff (real_inverse_den diff norm t)).mpr
    dsimp [A,B,roundBoundaryLeft,roundBoundaryRight] at eq
    linear_combination -eq
  · have cA:Continuous (roundBoundaryLeft p q):=continuous_const.mul (continuous_id.sub continuous_const)
    have cB:Continuous (roundBoundaryRight p q):=continuous_const.mul (continuous_id.sub continuous_const)
    exact continuous_im.continuousAt.comp (cA.continuousAt.div cB.continuousAt bn)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.round_boundary_real_coordinate_inverse
