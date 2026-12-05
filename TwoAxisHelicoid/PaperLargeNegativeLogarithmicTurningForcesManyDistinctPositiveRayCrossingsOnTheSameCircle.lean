import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Complex Topology MeasureTheory Metric
open scoped Topology

/-- The logarithmic integral along a zero-free circle gives a continuous
lift of the argument of the values on that very circle. -/
private theorem circle_logarithmic_argument_lift {f:ℂ→ℂ}{ρ:ℝ}(rp:0<ρ)
    (an:AnalyticOnNhd ℂ f (sphere 0 ρ))(nz:∀z∈sphere 0 ρ,f z≠0):
    ∃L:ℝ→ℂ,Continuous L ∧ (∀θ,Complex.exp (L θ)=f (circleMap 0 ρ θ)) ∧
      L 0=Complex.log (f (circleMap 0 ρ 0)) ∧ L (2*Real.pi)-L 0=circleIntegral (logDeriv f) 0 ρ:=by
  let h:=circleMap 0 ρ
  let g:=f ∘ h
  let D(θ:ℝ):=deriv h θ*logDeriv f (h θ)
  have hs(θ:ℝ):h θ∈sphere 0 ρ:=circleMap_mem_sphere _ rp.le _
  have dh(θ:ℝ):HasDerivAt h (h θ*I) θ:=hasDerivAt_circleMap 0 ρ θ
  have dg(θ:ℝ):HasDerivAt g (deriv f (h θ)*(h θ*I)) θ:=by
    simpa only [smul_eq_mul,mul_comm] using ((an _ (hs θ)).differentiableAt.hasDerivAt.scomp θ (dh θ))
  have eqD(θ:ℝ):D θ=(h θ*I)*(deriv f (h θ)/g θ):=by dsimp only [D];rw [(dh θ).deriv];rfl
  have ch:Continuous h:=continuous_circleMap _ _
  have cD:Continuous D:=continuous_iff_continuousAt.mpr fun θ=>by
    have e:D=fun x=>(h x*I)*((logDeriv f) (h x)):=funext fun x=>by dsimp only [D];rw [(dh x).deriv]
    rw [e]
    exact (ch.continuousAt.mul continuousAt_const).mul (((an _ (hs θ)).deriv.div (an _ (hs θ)) (nz _ (hs θ))).continuousAt.comp ch.continuousAt)
  let L(x:ℝ):=Complex.log (g 0)+∫θ in (0:ℝ)..x,D θ
  have dl(x:ℝ):HasDerivAt L (D x) x:=(cD.integral_hasStrictDerivAt 0 x).hasDerivAt.const_add _
  have zero(x:ℝ):HasDerivAt (fun u=>g u*Complex.exp (-L u)) 0 x:=by
    have d:=(dg x).mul ((dl x).neg.cexp)
    convert d using 1
    rw [eqD]
    have non:g x≠0:=nz _ (hs x)
    field_simp
    ring
  have origin:L 0=Complex.log (g 0):=by simp [L]
  have one(x:ℝ):g x*Complex.exp (-L x)=1:=by
    have eq:=is_const_of_deriv_eq_zero (fun x=>(zero x).differentiableAt) (fun x=>(zero x).deriv) x 0
    have g0:g 0≠0:=nz _ (hs 0)
    simpa only [origin,Complex.exp_neg,Complex.exp_log g0,mul_inv_cancel₀ g0] using eq
  refine ⟨L,continuous_iff_continuousAt.mpr (fun x=>(dl x).continuousAt),?_,origin,?_⟩
  · intro x
    have eq:=one x
    rw [Complex.exp_neg,←div_eq_mul_inv,div_eq_one_iff_eq (Complex.exp_ne_zero _)] at eq
    exact eq.symm
  · rw [origin]
    change Complex.log (g 0)+(∫x in (0:ℝ)..2*Real.pi,D x)-Complex.log (g 0)=_
    rw [add_sub_cancel_left]
    rfl

/-- Large negative turning forces many distinct material parameters on a
single circle at which the centered height lies on the positive imaginary ray. -/
theorem negative_logarithmic_turning_forces_many_distinct_positive_imaginary_ray_hits_on_one_circle
    {f:ℂ→ℂ}{ρ:ℝ}(rp:0<ρ)(an:AnalyticOnNhd ℂ f (sphere 0 ρ))(nz:∀z∈sphere 0 ρ,f z≠0)
    (n:ℕ)(turn:(circleIntegral (logDeriv f) 0 ρ/(2*Real.pi*I)).re < -((n:ℝ)+2)):
    ∃z:Fin n→ℂ,Injective z ∧ ∀k,‖z k‖=ρ ∧ (f (z k)).re=0 ∧ 0<(f (z k)).im:=by
  classical
  obtain ⟨L,cl,ex,init,inc⟩:=circle_logarithmic_argument_lift rp an nz
  let l(x:ℝ):=(L x).im
  have startL:-Real.pi<l 0:=by dsimp [l];rw [init];exact neg_pi_lt_log_im _
  have startU:l 0≤Real.pi:=by dsimp [l];rw [init];exact log_im_le_pi _
  have T:0<2*Real.pi:=Real.two_pi_pos
  have quot:(circleIntegral (logDeriv f) 0 ρ/(2*Real.pi*I)).re=(l (2*Real.pi)-l 0)/(2*Real.pi):=by
    rw [←inc]
    simp [Complex.div_re,l,Complex.normSq_mul,Complex.normSq_I]
    field_simp
  rw [quot] at turn
  have endL: l (2*Real.pi)-l 0< -((n:ℝ)+2)*(2*Real.pi):=(div_lt_iff₀ T).mp turn
  let β(k:Fin n):=Real.pi/2-((k.val+1:ℕ):ℝ)*(2*Real.pi)
  have obtainθ(k:Fin n):∃θ∈Ioo (0:ℝ) (2*Real.pi),l θ=β k:=by
    have kv:(k.val:ℝ)<n:=by exact_mod_cast k.isLt
    have kh:(k.val:ℝ)*Real.pi<(n:ℝ)*Real.pi:=mul_lt_mul_of_pos_right kv Real.pi_pos
    have kn:0≤(k.val:ℝ)*Real.pi:=by positivity
    have low:l (2*Real.pi)<β k:=by dsimp [β];push_cast;nlinarith
    have high:β k<l 0:=by dsimp [β];push_cast;nlinarith
    have cm:Continuous l:=Complex.continuous_im.comp cl
    obtain ⟨θ,hθ,val⟩:=intermediate_value_Icc T.le cm.neg.continuousOn
      (show -β k∈Icc (-l 0) (-l (2*Real.pi)) from ⟨neg_le_neg high.le,neg_le_neg low.le⟩)
    have eq:l θ=β k:=neg_injective val
    exact ⟨θ,⟨hθ.1.lt_of_ne (fun a=>high.ne (a ▸ eq.symm)),hθ.2.lt_of_ne (fun a=>low.ne (a ▸ eq))⟩,eq⟩
  choose θ θin θeq using obtainθ
  refine ⟨fun k=>circleMap 0 ρ (θ k),?_,?_⟩
  · intro i j same
    have e:=injOn_circleMap_of_abs_sub_le' rp.ne' (by linarith :2*Real.pi-0≤2*Real.pi)
      ⟨(θin i).1.le,(θin i).2⟩ ⟨(θin j).1.le,(θin j).2⟩ same
    have equal:β i=β j:=(θeq i).symm.trans ((congrArg l e).trans (θeq j))
    dsimp [β] at equal
    apply Fin.ext
    exact_mod_cast Nat.succ.inj (show i.val+1=j.val+1 by
      exact_mod_cast (mul_right_cancel₀ T.ne' (sub_right_inj.mp equal)))
  · intro k
    have imag:(L (θ k)).im=β k:=θeq k
    rw [←ex]
    refine ⟨by rw [norm_circleMap_zero,abs_of_pos rp],?_,?_⟩
    · rw [Complex.exp_re,imag];dsimp only [β];rw [Real.cos_sub_nat_mul_two_pi,Real.cos_pi_div_two,mul_zero]
    · rw [Complex.exp_im,imag];dsimp only [β];rw [Real.sin_sub_nat_mul_two_pi,Real.sin_pi_div_two,mul_one]
      exact Real.exp_pos _
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.negative_logarithmic_turning_forces_many_distinct_positive_imaginary_ray_hits_on_one_circle

