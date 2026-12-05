import TwoAxisHelicoid.PaperConnectedPhysicalHeightGap
import Mathlib.Topology.MetricSpace.Thickening

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- The heights of a compact subset of a connected height gap lie
strictly inside a closed interval disjoint from all excluded heights. -/
theorem compact_heights_inside_closed_gap_interval
    {Y : Type*} [TopologicalSpace Y] {E K:Set Y} (conn:IsPreconnected E)
    (ck:IsCompact K) (nk:K.Nonempty) (inc:K⊆E) {h:Y→ℝ} (cont:Continuous h)
    {J:Set ℝ} (jc:IsClosed J) (miss:∀ y∈E,h y∉J) :
    ∃ low high:ℝ, (∀ y∈K,h y∈Ioo low high) ∧ Icc low high⊆Jᶜ := by
  obtain ⟨a,ak,minimal⟩ := ck.exists_isMinOn nk cont.continuousOn
  obtain ⟨b,bk,maximal⟩ := ck.exists_isMaxOn nk cont.continuousOn
  have ab : h a ≤ h b := minimal bk
  have base : Icc (h a) (h b) ⊆ Jᶜ := by
    intro t ht
    obtain ⟨z,ze,zt⟩ := conn.intermediate_value (inc ak) (inc bk) cont.continuousOn ht
    exact zt ▸ miss z ze
  obtain ⟨d,dp,fits⟩ := isCompact_Icc.exists_thickening_subset_open jc.isOpen_compl base
  refine ⟨h a-d/2,h b+d/2,?_,?_⟩
  · intro y hy
    exact ⟨(sub_lt_self _ (half_pos dp)).trans_le (minimal hy),(maximal hy).trans_lt (lt_add_of_pos_right _ (half_pos dp))⟩
  · rintro t ⟨lo,hi⟩
    rcases lt_or_ge t (h a) with below|notBelow
    · apply fits
      apply mem_thickening_iff.mpr
      refine ⟨h a,⟨le_rfl,ab⟩,?_⟩
      rw [Real.dist_eq,abs_of_neg (sub_neg.mpr below)]
      linarith
    · rcases le_or_gt t (h b) with middle|above
      · exact base ⟨notBelow,middle⟩
      · apply fits
        apply mem_thickening_iff.mpr
        refine ⟨h b,⟨ab,le_rfl⟩,?_⟩
        rw [Real.dist_eq,abs_of_pos (sub_pos.mpr above)]
        linarith

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.compact_heights_inside_closed_gap_interval
