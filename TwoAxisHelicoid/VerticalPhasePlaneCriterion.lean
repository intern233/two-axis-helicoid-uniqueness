import TwoAxisHelicoid.AxisHelicoidTangentPlanes
import TwoAxisHelicoid.AssociatedPhase

/-! Equality of the actual vertical Gauss planes is exactly equality
of their continuous arguments modulo pi. -/
noncomputable section
namespace TwoAxisHelicoid
open Complex Set
set_option maxHeartbeats 1000000

theorem vertical_phase_plane_iff (x y:ℝ) :
    verticalGaussPlane (exp (I*(x:ℂ)))=verticalGaussPlane (exp (I*(y:ℂ))) ↔
      ∃ n:ℤ,x-y=(n:ℝ)*Real.pi := by
  constructor
  · intro eq
    have mem:![(exp (I*(x:ℂ))).im,-(exp (I*(x:ℂ))).re,0]∈
        verticalGaussPlane (exp (I*(y:ℂ))):=by
      rw [← eq]
      exact ⟨1,0,by simp⟩
    obtain ⟨r,s,e⟩:=mem
    have e0:=congrFun e 0
    have e1:=congrFun e 1
    have sin:Real.sin x=r*Real.sin y:=by
      simpa only [Matrix.cons_val_zero,mul_comm I,Complex.exp_ofReal_mul_I_im] using e0
    have cos:Real.cos x=r*Real.cos y:=by
      have h: -Real.cos x= -r*Real.cos y:=by
        simpa only [Matrix.cons_val_one,Matrix.cons_val_zero,mul_comm I,Complex.exp_ofReal_mul_I_re] using e1
      linarith
    have zero:Real.sin (x-y)=0:=by rw [Real.sin_sub,sin,cos];ring
    obtain ⟨n,hn⟩:=Real.sin_eq_zero_iff.mp zero
    exact ⟨n,hn.symm⟩
  · intro h
    have e:exp (I*(x:ℂ))=exp (I*(y:ℂ))*exp (I*((x-y:ℝ):ℂ)):=by
      rw [← exp_add]
      congr 1
      push_cast
      ring
    rcases associated_phase_eq_sign h with plus | minus
    · rw [mul_comm ((x-y:ℝ):ℂ) I] at plus
      rw [e,plus,mul_one]
    · rw [mul_comm ((x-y:ℝ):ℂ) I] at minus
      rw [e,minus,mul_neg_one,verticalGaussPlane_neg]

end TwoAxisHelicoid
#print axioms TwoAxisHelicoid.vertical_phase_plane_iff
