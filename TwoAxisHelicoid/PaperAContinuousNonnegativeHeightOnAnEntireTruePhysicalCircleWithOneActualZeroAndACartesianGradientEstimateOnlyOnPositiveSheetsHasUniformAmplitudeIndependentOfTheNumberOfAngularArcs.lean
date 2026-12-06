import TwoAxisHelicoid.PaperAContinuousNonnegativeHeightOnOneClosedAngularArcThatStartsAtZeroObeysAnExplicitGronwallBoundWithDerivativeControlNeededOnlyOnItsStrictlyPositiveOpenPieces
import TwoAxisHelicoid.UTSMinimalGraphGauss
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex
open scoped Topology RealInnerProductSpace ContDiff
theorem a_continuous_nonnegative_height_on_a_physical_circle_with_one_zero_and_a_gradient_estimate_only_where_it_is_positive_has_amplitude_at_most_the_additive_charge_over_the_relative_coefficient_times_its_angular_gronwall_factor
    (u:ℂ→ℝ){R A K:ℝ}(rp:0<R)(ap:0≤A)(kp:0<K)
    (cont:ContinuousOn u (sphere 0 R))(nonneg:∀z,‖z‖=R→0≤u z)
    (zero:∃w:ℂ,‖w‖=R ∧ u w=0)
    (field:∀z:ℂ,‖z‖=R→0<u z→DifferentiableAt ℝ u z ∧ R*‖utsMgGrad u z‖≤A+K*u z)
    (z:ℂ)(size:‖z‖=R):u z≤(A/K)*Real.exp (Real.pi*K):=by
  obtain ⟨x,hx,start⟩:=zero
  have xn:x≠0:=norm_pos_iff.mp (hx ▸ rp)
  let q:=z/x
  have q1:‖q‖=1:=by dsimp only [q];rw [norm_div,size,hx,div_self rp.ne']
  let α:=q.arg
  have angle:|α|≤Real.pi:=abs_le.mpr ⟨(Complex.neg_pi_lt_arg _).le,Complex.arg_le_pi _⟩
  let c:ℂ:=(α:ℂ)*I
  let b(t:ℝ):=Complex.exp ((t:ℂ)*c)*x
  have rad(t:ℝ):‖b t‖=R:=by simp [b,c,Complex.norm_exp,hx]
  have b0:b 0=x:=by simp [b]
  have b1:b 1=z:=by
    have p:=Complex.norm_mul_exp_arg_mul_I q
    rw [q1,Complex.ofReal_one,one_mul] at p
    simp only [b,Complex.ofReal_one,one_mul,c,α,p,q,div_mul_cancel₀ _ xn]
  have db(t:ℝ):HasDerivAt b ((Complex.exp ((t:ℂ)*c)*c)*x) t:=by
    have arg:HasDerivAt (fun s:ℝ=>(s:ℂ)*c) c t:=by simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one,one_mul] using (Complex.ofRealCLM.hasDerivAt (x:=t)).mul_const c
    simpa only [b] using arg.cexp.mul_const x
  have vc(t:ℝ):‖(Complex.exp ((t:ℂ)*c)*c)*x‖≤Real.pi*R:=by
    calc ‖(Complex.exp ((t:ℂ)*c)*c)*x‖=|α| *R:=by simp [Complex.norm_exp,c,hx,Real.norm_eq_abs]
         _≤_:=mul_le_mul_of_nonneg_right angle rp.le
  let f(t:ℝ):=u (b t)
  have fc:ContinuousOn f (Icc 0 1):=cont.comp (fun t _=>(db t).continuousAt.continuousWithinAt) (fun t _=>mem_sphere_zero_iff_norm.mpr (rad t))
  have vel(t:ℝ)(_ht:t∈Ioo (0:ℝ) 1)(pos:0<f t):DifferentiableAt ℝ f t ∧ deriv f t≤Real.pi*A+(Real.pi*K)*f t:=by
    obtain ⟨du,estimate⟩:=field (b t) (rad t) pos
    let V:=(Complex.exp ((t:ℂ)*c)*c)*x
    have actual:HasDerivAt f (fderiv ℝ u (b t) V) t:=du.hasFDerivAt.comp_hasDerivAt t (db t)
    have eq:fderiv ℝ u (b t) V=inner ℝ (utsMgGrad u (b t)) V:=by
      have v:V=V.re • (1:ℂ)+V.im • I:=by apply Complex.ext <;>simp
      conv_lhs=>rw [v,map_add,map_smul,map_smul]
      have inn(a b:ℂ):inner ℝ a b=a.re*b.re+a.im*b.im:=by rw [Complex.inner,Complex.mul_re,Complex.conj_re,Complex.conj_im];ring
      rw [inn]
      change V.re*fderiv ℝ u (b t) 1+V.im*fderiv ℝ u (b t) I=_;dsimp only [utsMgGrad];ring
    refine ⟨actual.differentiableAt,?_⟩
    rw [actual.deriv,eq]
    have bare:inner ℝ (utsMgGrad u (b t)) V≤‖utsMgGrad u (b t)‖*‖V‖:=(le_abs_self _).trans (abs_real_inner_le_norm _ _)
    obtain paid:=bare.trans (mul_le_mul_of_nonneg_left (vc t) (norm_nonneg _))
    change _≤Real.pi*A+Real.pi*K*u (b t)
    linarith only [paid,mul_le_mul_of_nonneg_left estimate Real.pi_pos.le]
  have bound:= a_continuous_nonnegative_height_starting_at_zero_on_a_complete_angular_arc_is_bounded_by_the_same_gronwall_factor_even_when_only_its_strictly_positive_portions_have_derivatives f (mul_nonneg Real.pi_pos.le ap) (mul_pos Real.pi_pos kp) fc (by change u (b 0)=0;rwa [b0]) (fun t _=>nonneg _ (rad t)) vel
  change u (b 1)≤_ at bound
  rwa [b1,show Real.pi*A/(Real.pi*K)=A/K by field_simp] at bound
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_continuous_nonnegative_height_on_a_physical_circle_with_one_zero_and_a_gradient_estimate_only_where_it_is_positive_has_amplitude_at_most_the_additive_charge_over_the_relative_coefficient_times_its_angular_gronwall_factor
