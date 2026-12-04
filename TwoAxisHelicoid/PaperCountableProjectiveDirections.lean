import TwoAxisHelicoid.PaperPhysicalProjectionHyperplaneLimit
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Real.Cardinality
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Polynomial
open scoped Topology
/-- A single complex hyperplane avoids any prescribed countable list
of nonzero complex lines. The coefficients can even be chosen as
(1,t,t²) with real t, using only finiteness of quadratic roots. -/
theorem complex_hyperplane_avoids_countable_lines {C:Set (Fin 3→ℂ)} (cc:C.Countable) (nz:∀v∈C,v≠0) :
    ∃t:ℝ,∀v∈C,(∑k,((t:ℂ)^k.val)*v k)≠0 := by
  classical
  let P (v:Fin 3→ℂ) : ℂ[X] := monomial 0 (v 0)+monomial 1 (v 1)+monomial 2 (v 2)
  have ne (v:Fin 3→ℂ) (h:v≠0) : P v≠0 := by
    intro z
    apply h
    funext k
    have u:=congrArg (fun f:ℂ[X]=>f.coeff k.val) z
    fin_cases k <;> simpa [P,coeff_monomial] using u
  let bad (v:Fin 3→ℂ) := ((↑):ℝ→ℂ) ⁻¹' {z|(P v).IsRoot z}
  have finite (v:Fin 3→ℂ) (hv:v∈C) : (bad v).Finite :=
    (finite_setOfPred_isRoot (ne v (nz v hv))).preimage Complex.ofReal_injective.injOn
  have small : (⋃v∈C,bad v).Countable := cc.biUnion (fun v hv=>(finite v hv).countable)
  have missing:∃t:ℝ,t∉⋃v∈C,bad v := by
    by_contra! all
    exact not_countable_univ ((eq_univ_of_forall all) ▸ small)
  obtain ⟨t,off⟩:=missing
  refine ⟨t,?_⟩
  intro v hv z
  apply off
  refine mem_iUnion₂.mpr ⟨v,hv,?_⟩
  change (P v).eval (t:ℂ)=0
  simpa [P,Fin.sum_univ_three,Polynomial.eval_monomial,mul_comm] using z
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.complex_hyperplane_avoids_countable_lines

