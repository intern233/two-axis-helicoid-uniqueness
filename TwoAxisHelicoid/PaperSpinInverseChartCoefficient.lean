import TwoAxisHelicoid.PaperSpinMarkedJacobian

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set
open scoped ComplexConjugate

/-- Compute the complex-linear part of the inverse moving real coordinate map. -/
theorem spinMark_inverse_dz {L T:ℂ→L[ℝ]ℂ} {a b:ℂ}
    (local_form:∀ z,L z=a*z+b*conj z) (right_inv:∀ z,L (T z)=z)
    (pos:‖b‖<‖a‖) :
    spinMarkDz T=conj a/(a*conj a-b*conj b) ∧
    spinMarkDbar T= -b/(a*conj a-b*conj b) := by
  let D:=a*conj a-b*conj b
  have D0 : D≠0 := by
    dsimp [D]
    rw [Complex.mul_conj,Complex.mul_conj,←Complex.ofReal_sub]
    apply Complex.ofReal_ne_zero.mpr
    apply sub_ne_zero.mpr
    rw [←Complex.sq_norm,←Complex.sq_norm]
    exact ne_of_gt (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr pos)
  apply spinMark_coefficients
  intro z
  have hz: a*T z+b*conj (T z)=z:=(local_form (T z)).symm.trans (right_inv z)
  have hconj:=congrArg (fun v:ℂ=>conj v) hz
  simp only [map_add,map_mul,starRingEnd_self_apply] at hconj
  change T z = conj a/D*z+-b/D*conj z
  field_simp [D0]
  dsimp [D]
  linear_combination (norm:=ring) conj a*hz-b*hconj

/-- The coefficient above varies jointly continuously whenever the forward
Beltrami derivatives do. No regularity of an inverse family is assumed. -/
theorem spinMark_inverse_coefficient_continuous {P:Type*} [TopologicalSpace P]
    (a b:P→ℂ) (ha:Continuous a) (hb:Continuous b) (pos:∀ x,‖b x‖<‖a x‖) :
    Continuous (fun x=>conj (a x)/(a x*conj (a x)-b x*conj (b x))) ∧
      ∀ x,conj (a x)/(a x*conj (a x)-b x*conj (b x))≠0 := by
  have den (x:P) : a x*conj (a x)-b x*conj (b x)≠0 := by
    rw [Complex.mul_conj,Complex.mul_conj,←Complex.ofReal_sub]
    apply Complex.ofReal_ne_zero.mpr
    apply sub_ne_zero.mpr
    rw [←Complex.sq_norm,←Complex.sq_norm]
    exact ne_of_gt (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr (pos x))
  refine ⟨(Complex.continuous_conj.comp ha).div ((ha.mul (Complex.continuous_conj.comp ha)).sub (hb.mul (Complex.continuous_conj.comp hb))) den,?_⟩
  intro x
  have nz:a x≠0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt (pos x))
  exact div_ne_zero ((map_ne_zero _).mpr nz) (den x)

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinMark_inverse_dz
#print axioms TwoAxisHelicoid.Paper.spinMark_inverse_coefficient_continuous
