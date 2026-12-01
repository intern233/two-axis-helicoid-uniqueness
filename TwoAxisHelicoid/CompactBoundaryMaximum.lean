import Mathlib.Topology.Order.Compact
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Instances.Real.Lemmas

namespace TwoAxisHelicoid
open Set Filter Topology
open scoped Topology

/-- A weak local maximum principle implies a boundary bound on a
compact set if an auxiliary continuous function has no local maxima.
No connectedness or boundary regularity is required. -/
theorem compact_boundary_bound_of_local_constancy {M : Type*}
    [TopologicalSpace M] [T2Space M] {K : Set M} (compact : IsCompact K)
    {f g : M → ℝ} (continuousF : ContinuousOn f K) (continuousG : ContinuousOn g K)
    (constant : ∀ p∈interior K, IsLocalMax f p → ∀ᶠ q in 𝓝 p, f q=f p)
    (noMaximum : ∀ p∈interior K, ¬IsLocalMax g p)
    {B : ℝ} (edge : ∀ p∈frontier K, f p≤B) : ∀ p∈K, f p≤B := by
  intro x xK
  by_contra bad
  have large : B<f x := lt_of_not_ge bad
  obtain ⟨p,pK,maximum⟩ := compact.exists_isMaxOn ⟨x,xK⟩ continuousF
  have largeP : B<f p := large.trans_le (maximum xK)
  let S := K∩f ⁻¹' {f p}
  have compactS : IsCompact S := compact.of_isClosed_subset
    (continuousF.preimage_isClosed_of_isClosed compact.isClosed isClosed_singleton) inter_subset_left
  have inside (q : M) (hq : q∈S) : q∈interior K := by
    by_contra notInside
    have boundary : q∈frontier K := ⟨subset_closure hq.1,notInside⟩
    have eq : f q=f p := hq.2
    exact (not_le_of_gt largeP) (eq ▸ edge q boundary)
  have openS (q : M) (hq : q∈S) : S∈𝓝 q := by
    have nearK : K∈𝓝 q := mem_interior_iff_mem_nhds.mp (inside q hq)
    have maxQ : IsLocalMax f q := by
      filter_upwards [nearK] with u hu
      exact (maximum hu).trans_eq hq.2.symm
    filter_upwards [nearK,constant q (inside q hq) maxQ] with u hu equal
    exact ⟨hu,equal.trans hq.2⟩
  obtain ⟨q,qS,maxG⟩ := compactS.exists_isMaxOn ⟨p,pK,rfl⟩ (continuousG.mono inter_subset_left)
  apply noMaximum q (inside q qS)
  filter_upwards [openS q qS] with u hu
  exact maxG hu

end TwoAxisHelicoid

#print axioms TwoAxisHelicoid.compact_boundary_bound_of_local_constancy
