import TwoAxisHelicoid.PaperTwoAxisFlatNormalSingleCoordinate
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Function
/-- Identifies the unit physical normal corresponding to a single nonzero
coordinate with one of the two signed coordinate unit vectors. -/
theorem unit_vector_supported_on_one_coordinate {n:E3} (unit:‖n‖=1) {k:Fin 3}
    (off:∀j:Fin 3,j≠k→n j=0):
    n=EuclideanSpace.single k (1:ℝ) ∨ n= -EuclideanSpace.single k (1:ℝ):=by
  let e:E3:=EuclideanSpace.single k 1
  have eq:n=(n k) • e:=by
    apply PiLp.ext
    intro j
    by_cases h:j=k
    · subst j;simp [e]
    · simp [e,h,off j h]
  have sq:(n k)^2=1:=by
    have norm:‖(n k) • e‖=1:=eq ▸ unit
    have en:‖e‖=1:=by simp [e]
    rw [norm_smul,Real.norm_eq_abs,en,mul_one] at norm
    rw [←sq_abs,norm,one_pow]
  rcases sq_eq_one_iff.mp sq with pos|neg
  · exact Or.inl (by simpa only [pos,one_smul] using eq)
  · exact Or.inr (by simpa only [neg,neg_one_smul] using eq)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.unit_vector_supported_on_one_coordinate
