import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Maps.Proper.Basic
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Topology Metric Bornology
/-- If every physical limit of a bounded intrinsic closed set is on an
embedded regular part, the set is already compact for the filled topology. -/
theorem compact_of_bounded_image_with_regular_limit {M R E : Type*}
    [TopologicalSpace M] [TopologicalSpace R] [MetricSpace E] [ProperSpace E]
    (X : M → E) (inj : Injective X) (e : R → E) (emb : IsEmbedding e)
    (j : R → M) (cj : Continuous j) (same : ∀ r, X (j r)=e r)
    {K : Set M} (closed : IsClosed K) (bound : IsBounded (X '' K))
    (regular : closure (X '' K) ⊆ range e) : IsCompact K := by
  let C := closure (X '' K)
  have cc : IsCompact C := isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure,bound.closure⟩
  have ce : IsCompact (e ⁻¹' C) := emb.isCompact_iff.mpr (by rwa [image_preimage_eq_of_subset regular])
  have co := (ce.inter_right (closed.preimage cj)).image cj
  have covers : j '' ((e ⁻¹' C) ∩ j ⁻¹' K) = K := by
    apply Subset.antisymm (by rintro _ ⟨r,hr,rfl⟩; exact hr.2)
    intro q hq
    have hX : X q ∈ C := subset_closure ⟨q,hq,rfl⟩
    obtain ⟨r,er⟩ := regular hX
    have jq : j r = q := inj ((same r).trans er)
    exact ⟨r,⟨show e r∈C by rwa [er],show j r∈K by rwa [jq]⟩,jq⟩
  rwa [covers] at co
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.compact_of_bounded_image_with_regular_limit
