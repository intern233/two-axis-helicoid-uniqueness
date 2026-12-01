import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.NormNum

namespace TwoAxisHelicoid
open Set Topology
open scoped Topology

/-- On a compact parameter interval, a path from one disjoint closed
set to another has a subinterval whose endpoints lie in the respective
sets and whose interior avoids both sets. The endpoints are obtained
by the first visit to the second set and the last preceding visit to
the first set. -/
theorem continuous_interval_closed_transition {E : Type*} [TopologicalSpace E]
    {γ : Icc (0:ℝ) 1 → E} (continuous : Continuous γ)
    {A B : Set E} (closedA : IsClosed A) (closedB : IsClosed B)
    (disjoint : Disjoint A B)
    (start : γ ⟨0,by constructor <;> norm_num⟩∈A)
    (finish : γ ⟨1,by constructor <;> norm_num⟩∈B) :
    ∃ s t : Icc (0:ℝ) 1, (s:ℝ)<t ∧ γ s∈A ∧ γ t∈B ∧
      ∀ u : Icc (0:ℝ) 1, (s:ℝ)<u → (u:ℝ)<t → γ u∉A ∧ γ u∉B := by
  let S : Set (Icc (0:ℝ) 1) := γ ⁻¹' B
  have compactS : IsCompact S := (closedB.preimage continuous).isCompact
  obtain ⟨t,tB,first⟩ := compactS.exists_isMinOn
    ⟨⟨1,by constructor <;> norm_num⟩,finish⟩ continuous_subtype_val.continuousOn
  let T : Set (Icc (0:ℝ) 1) := γ ⁻¹' A∩{u | (u:ℝ)≤t}
  have compactT : IsCompact T := ((closedA.preimage continuous).inter
    (isClosed_le continuous_subtype_val continuous_const)).isCompact
  obtain ⟨s,sT,last⟩ := compactT.exists_isMaxOn
    ⟨⟨0,by constructor <;> norm_num⟩,start,t.2.1⟩ continuous_subtype_val.continuousOn
  have different : s≠t := by
    intro equal
    exact Set.disjoint_left.mp disjoint sT.1 (equal.symm ▸ tB)
  have less : (s:ℝ)<t := sT.2.lt_of_ne (fun equal => different (Subtype.ext equal))
  refine ⟨s,t,less,sT.1,tB,?_⟩
  intro u lower upper
  constructor
  · intro member
    exact lower.not_ge (last ⟨member,upper.le⟩)
  · intro member
    exact upper.not_ge (first member)

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.continuous_interval_closed_transition
