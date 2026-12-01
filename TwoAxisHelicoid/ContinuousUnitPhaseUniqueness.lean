import TwoAxisHelicoid.ClosedRectanglePhaseLift
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! Continuous real arguments on a connected domain differ by one
constant multiple of 2 pi. The arguments need not be differentiable. -/
noncomputable section
namespace TwoAxisHelicoid
open Complex Set
open scoped Topology
set_option maxHeartbeats 1200000

theorem continuous_real_argument_difference {T:Type*} [TopologicalSpace T]
    [PreconnectedSpace T] (x:T) {f g:T → ℝ} (cf:Continuous f) (cg:Continuous g)
    (eq:∀ y,exp (I*(f y:ℂ))=exp (I*(g y:ℂ))) :
    ∃ n:ℤ,∀ y,f y-g y=2*Real.pi*n := by
  have zero (y:T):Real.sin (f y-g y)=0:=by
    have he:exp (((f y-g y:ℝ):ℂ)*I)=1:=by
      rw [ofReal_sub,sub_mul,exp_sub,mul_comm (f y:ℂ) I,mul_comm (g y:ℂ) I,eq y]
      exact div_self (exp_ne_zero _)
    have hi:=congrArg Complex.im he
    have imexp:(exp (((f y-g y:ℝ):ℂ)*I)).im=Real.sin (f y-g y):=by
      simp only [Complex.exp_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
        Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,mul_one,sub_zero,
        add_zero,Real.exp_zero,one_mul]
    exact imexp.symm.trans hi
  obtain ⟨k,hk⟩:=continuous_phase_sin_zero_constant x (cf.sub cg) zero
  obtain ⟨n,hn⟩:=Complex.exp_eq_exp_iff_exists_int.mp (eq x)
  have center:f x-g x=2*Real.pi*n:=by
    have hi:=congrArg Complex.im hn
    norm_num [Complex.mul_re,Complex.mul_im] at hi
    nlinarith
  exact ⟨n,fun y=>(hk y).trans ((hk x).symm.trans center)⟩

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.continuous_real_argument_difference
