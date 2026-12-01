import TwoAxisHelicoid.ConformalJacobiFrame

namespace TwoAxisHelicoid
open Matrix

/-- A conformal tangent frame resolves the squared length of every
ambient vector into its tangent and normal parts. -/
theorem conformal_frame_projection_identity {A B n V : Fin 3 → ℝ} {g : ℝ}
    (hg : 0<g) (haa : A ⬝ᵥ A=g) (hbb : B ⬝ᵥ B=g) (hab : A ⬝ᵥ B=0)
    (hnn : n ⬝ᵥ n=1) (hna : n ⬝ᵥ A=0) (hnb : n ⬝ᵥ B=0) :
    g*(V ⬝ᵥ V)=(V ⬝ᵥ A)^2+(V ⬝ᵥ B)^2+g*(V ⬝ᵥ n)^2 := by
  have hba := (dotProduct_comm B A).trans hab
  have han := (dotProduct_comm A n).trans hna
  have hbn := (dotProduct_comm B n).trans hnb
  have decomp : g • V=(V ⬝ᵥ A) • A+(V ⬝ᵥ B) • B+(g*(V ⬝ᵥ n)) • n := by
    apply sub_eq_zero.mp
    apply conformal_triple_orthogonal_zero hg haa hbb hab hnn hna hnb <;>
      simp only [dotProduct_sub,dotProduct_add,dotProduct_smul,smul_eq_mul,
        haa,hbb,hab,hba,han,hbn,hna,hnb,hnn,mul_zero,zero_add,add_zero,mul_one] <;>
      rw [dotProduct_comm] <;> ring
  have h := congrArg (fun W => V ⬝ᵥ W) decomp
  simpa only [dotProduct_smul,dotProduct_add,smul_eq_mul,pow_two,mul_assoc] using h

/-- At a critical point of `|P|²-3(V·P)²`, the gradient vector is
normal. In a thin slab away from its center the conformal trace of
this quadratic form is strictly negative. -/
theorem conformal_quadratic_slab_trace_negative {A B n P V : Fin 3 → ℝ} {g : ℝ}
    (hg : 0<g) (haa : A ⬝ᵥ A=g) (hbb : B ⬝ᵥ B=g) (hab : A ⬝ᵥ B=0)
    (hnn : n ⬝ᵥ n=1) (hna : n ⬝ᵥ A=0) (hnb : n ⬝ᵥ B=0)
    (hvv : V ⬝ᵥ V=1)
    (criticalA : (P-(3*(V ⬝ᵥ P)) • V) ⬝ᵥ A=0)
    (criticalB : (P-(3*(V ⬝ᵥ P)) • V) ⬝ᵥ B=0)
    (thin : 9*(V ⬝ᵥ P)^2<P ⬝ᵥ P) :
    4*g-6*((V ⬝ᵥ A)^2+(V ⬝ᵥ B)^2)<0 := by
  let W := P-(3*(V ⬝ᵥ P)) • V
  have decomp : W=(n ⬝ᵥ W) • n := by
    apply sub_eq_zero.mp
    apply conformal_triple_orthogonal_zero hg haa hbb hab hnn hna hnb
    · simp only [dotProduct_sub,dotProduct_smul,smul_eq_mul]
      rw [dotProduct_comm A W,dotProduct_comm A n,criticalA,hna]
      ring
    · simp only [dotProduct_sub,dotProduct_smul,smul_eq_mul]
      rw [dotProduct_comm B W,dotProduct_comm B n,criticalB,hnb]
      ring
    · simp [dotProduct_sub,dotProduct_smul,hnn]
  have normal_square : (V ⬝ᵥ W)^2=(W ⬝ᵥ W)*(V ⬝ᵥ n)^2 := by
    conv_lhs => rw [decomp]
    conv_rhs => rw [decomp]
    simp only [dotProduct_smul,smul_dotProduct,smul_eq_mul,hnn]
    ring
  have wv : V ⬝ᵥ W= -2*(V ⬝ᵥ P) := by
    simp only [W,dotProduct_sub,dotProduct_smul,smul_eq_mul,hvv]
    ring
  have ww : W ⬝ᵥ W=P ⬝ᵥ P+3*(V ⬝ᵥ P)^2 := by
    simp only [W,dotProduct_sub,sub_dotProduct,dotProduct_smul,smul_dotProduct,
      smul_eq_mul,hvv,dotProduct_comm P V]
    ring
  rw [wv,ww] at normal_square
  have dp : 0<P ⬝ᵥ P+3*(V ⬝ᵥ P)^2 := by nlinarith [sq_nonneg (V ⬝ᵥ P)]
  have small : 3*(V ⬝ᵥ n)^2<1 := by
    by_contra! bad
    have h := mul_nonneg dp.le (sub_nonneg.mpr bad)
    nlinarith
  have projection := conformal_frame_projection_identity hg haa hbb hab hnn hna hnb (V:=V)
  rw [hvv,mul_one] at projection
  have h := mul_pos hg (sub_pos.mpr small)
  nlinarith

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.conformal_frame_projection_identity
#print axioms TwoAxisHelicoid.conformal_quadratic_slab_trace_negative
