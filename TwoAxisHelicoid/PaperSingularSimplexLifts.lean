import TwoAxisHelicoid.TorusActualLifts
import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-! Continuous lifts of the actual topological simplices used by mathlib's
singular homology. The simplex is neither a loop quotient nor an assumed
homology model. Contractibility and local path connectedness are proved
through its genuine finite dimensional barycentric embedding. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Topology Convexity
open scoped Topology

private theorem simplex_weights_convex (n : ℕ) :
    Convex ℝ (range (fun t : StdSimplex ℝ (Fin (n+1)) => (t.weights : Fin (n+1) → ℝ))) := by
  rw [StdSimplex.range_toFun_comp_weights]
  intro x hx y hy a b ha hb hab
  simp only [mem_inter_iff,mem_iInter,mem_ofPred_eq] at hx hy ⊢
  constructor
  · intro i
    exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum]
    rw [hx.2,hy.2,mul_one,mul_one,hab]

instance paperSimplexContractible (n : ℕ) : ContractibleSpace (StdSimplex ℝ (Fin (n+1))) := by
  let e := (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n+1))).toHomeomorph
  let := (simplex_weights_convex n).contractibleSpace
    (range_nonempty (f:=fun t : StdSimplex ℝ (Fin (n+1)) => (t.weights : Fin (n+1) → ℝ)))
  exact e.contractibleSpace

instance paperSimplexLocallyPathConnected (n : ℕ) :
    LocallyPathConnectedSpace (StdSimplex ℝ (Fin (n+1))) := by
  let e := (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n+1))).toHomeomorph
  let := (simplex_weights_convex n).locallyPathConnectedSpace
  exact e.symm.locallyPathConnectedSpace

/-- Every genuine singular simplex of the torus lifts continuously to the
plane from any prescribed initial lift. -/
theorem torus_singular_simplex_lift (L : PeriodPair) (n : ℕ)
    (σ : C(StdSimplex ℝ (Fin (n+1)),PeriodTorus L))
    (x : StdSimplex ℝ (Fin (n+1))) (z : ℂ) (hz : periodTorusProjection L z=σ x) :
    ∃! F : C(StdSimplex ℝ (Fin (n+1)),ℂ),F x=z ∧ periodTorusProjection L ∘ F=σ :=
  (periodTorusProjection_isCoveringMap L).existsUnique_continuousMap_lifts σ x z hz

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.torus_singular_simplex_lift
