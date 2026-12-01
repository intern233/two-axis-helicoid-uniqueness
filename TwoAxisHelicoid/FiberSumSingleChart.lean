import TwoAxisHelicoid.LocalDiffeomorphFiberSum

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff BigOperators

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace ℂ M] [ChartedSpace ℂ N]

/-- When the support lies in one injective branch, the actual fiber sum
is exactly the branch pushforward extended by zero. -/
theorem localDiffeomorphFiberSum_single_chart {F : M → N} {h : M → ℝ}
    (Φ : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) M N ∞)
    (same : EqOn F (Φ : M → N) Φ.source)
    (support : Function.support h⊆Φ.source) (y : N) :
    localDiffeomorphFiberSum F h y=Φ.target.indicator (fun z => h (Φ.symm z)) y := by
  classical
  by_cases inside : y∈Φ.target
  · rw [Set.indicator_of_mem inside]
    have value : F (Φ.symm y)=y := (same (Φ.map_target inside)).trans (Φ.right_inv inside)
    change (∑ᶠ x,if F x=y then h x else 0)=_
    rw [finsum_eq_single _ (Φ.symm y) ?_,ite_eq_left value]
    intro x different
    split_ifs with equal
    · by_contra nonzero
      apply different
      have member := support nonzero
      have mapped : Φ x=y := (same member).symm.trans equal
      exact (Φ.left_inv member).symm.trans (congrArg Φ.symm mapped)
    · rfl
  · rw [Set.indicator_of_notMem inside]
    apply finsum_eq_zero_of_forall_eq_zero
    intro x
    split_ifs with equal
    · by_contra nonzero
      have target := Φ.map_source (support nonzero)
      rw [←same (support nonzero),equal] at target
      exact inside target
    · rfl

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.localDiffeomorphFiberSum_single_chart
