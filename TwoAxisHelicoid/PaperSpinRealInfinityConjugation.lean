import TwoAxisHelicoid.PaperSpinRealBranchConjugation
noncomputable section
namespace TwoAxisHelicoid.Paper.SpinOddBranchModel
open Set Filter Complex Topology
open scoped Topology OnePoint ComplexConjugate
variable (B:SpinOddBranchModel) (rs:∀ e∈B.S,e.im=0)
include rs

theorem infinity_unit_reflects :
    ∀ᶠ w:ℂ in 𝓝 0,spinBranchInfinityUnit B.S (conj w)=conj (spinBranchInfinityUnit B.S w) := by
  let A:=fun w=>spinBranchInfinityUnit B.S (conj w)
  let C:=fun w=>conj (spinBranchInfinityUnit B.S w)
  have ca:ContinuousAt A 0:= (show ContinuousAt (spinBranchInfinityUnit B.S) (conj 0) by
    simpa using (spinBranchInfinityUnit_regular B.S).continuousAt).comp Complex.continuous_conj.continuousAt
  have cc:ContinuousAt C 0:=Complex.continuous_conj.continuousAt.comp (spinBranchInfinityUnit_regular B.S).continuousAt
  have nz:A 0+C 0≠0:=by simp [A,C,spinBranchInfinityUnit_at_zero]
  filter_upwards [(ca.add cc).eventually_ne nz] with w h
  have sq:A w^2=C w^2:=by
    dsimp [A,C,spinBranchInfinityUnit]
    rw [complex_sqrt_square]
    calc spinBranchReciprocal B.S (conj w^2)=conj (spinBranchReciprocal B.S (w^2)) := by rw [←map_pow,B.conjugate_reciprocal rs]
         _=conj (Complex.sqrt (spinBranchReciprocal B.S (w^2)))^2 := by rw [←map_pow,complex_sqrt_square]
  change A w+C w≠0 at h
  change A w=C w
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp _).resolve_right h
  linear_combination (norm:=ring) sq

theorem infinity_parameter_reflects :
    ∀ᶠ w:ℂ in 𝓝 0,spinBranchInfinityParam B.S B.g (conj w)=
      (conj (spinBranchInfinityParam B.S B.g w).1,conj (spinBranchInfinityParam B.S B.g w).2) := by
  filter_upwards [B.infinity_unit_reflects rs] with w h
  apply Prod.ext <;> simp [spinBranchInfinityParam,h]

omit rs in
theorem infinity_is_finite_at_nonzero {w:ℂ} (nw:w≠0) :
    B.atInfinity.symm w=B.incl (B.E.coord.symm w) := by
  change B.E.filledInverse w=_
  simp only [PuncturedComplexEnd.filledInverse,ite_eq_right nw]
  rfl

theorem infinity_chart_reflects :
    ∀ᶠ w:ℂ in 𝓝 0,B.conjugateCurve rs (B.atInfinity.symm w)=B.atInfinity.symm (conj w) := by
  filter_upwards [B.infinity_parameter_reflects rs] with w h
  by_cases nw:w=0
  · subst w
    change B.conjugateCurve rs (B.E.filledInverse 0)=B.E.filledInverse (conj 0)
    simp [PuncturedComplexEnd.filledInverse]
    exact B.conjugate_infinity rs
  have nc:conj w≠0:=(map_ne_zero _).mpr nw
  rw [B.infinity_is_finite_at_nonzero nw,B.infinity_is_finite_at_nonzero nc,B.conjugate_incl]
  apply congrArg B.incl
  apply Subtype.ext
  have one:=B.infinity_inverse nw
  have two:=B.infinity_inverse nc
  rw [B.infinity_is_finite_at_nonzero nw] at one
  rw [B.infinity_is_finite_at_nonzero nc] at two
  change (B.E.coord.symm w).1=_ at one
  change (B.E.coord.symm (conj w)).1=_ at two
  exact (congrArg (fun (v : ℂ × ℂ) =>(conj v.1,conj v.2)) one).trans (h.symm.trans two.symm)

end TwoAxisHelicoid.Paper.SpinOddBranchModel
#print axioms TwoAxisHelicoid.Paper.SpinOddBranchModel.infinity_chart_reflects
