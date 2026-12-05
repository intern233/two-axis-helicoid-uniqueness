import TwoAxisHelicoid.PaperAnySegmentMissingTheOriginFitsInAPhysicalEllipsoidWithAnArbitrarilySmallTransverseMiddleSlice
import Mathlib.Analysis.Real.Cardinality
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Metric Topology InnerProductSpace
open scoped Topology ContDiff Manifold RealInnerProductSpace unitInterval

/-- On a compact interval with marked endpoints, every missing interior
point belongs to an open gap with both ends in the closed marked set. -/
private theorem interval_gap_with_two_marked_ends {C : Set ℝ} (cl : IsClosed C)
    (first : (0:ℝ) ∈ C) (last : (1:ℝ) ∈ C) {t : ℝ} (inside : t ∈ Ioo (0:ℝ) 1) (miss : t ∉ C) :
    ∃ a b : ℝ, a ∈ Icc (0:ℝ) 1 ∧ b ∈ Icc (0:ℝ) 1 ∧ a ∈ C ∧ b ∈ C ∧ a < b ∧
      ∀ x ∈ Ioo a b, x ∉ C := by
  obtain ⟨a,⟨ha,top⟩⟩ := (isCompact_Icc.inter_right cl : IsCompact (Icc (0:ℝ) t ∩ C)).exists_isGreatest
    ⟨0,⟨le_rfl,inside.1.le⟩,first⟩
  obtain ⟨b,⟨hb,bot⟩⟩ := (isCompact_Icc.inter_right cl : IsCompact (Icc t (1:ℝ) ∩ C)).exists_isLeast
    ⟨1,⟨inside.2.le,le_rfl⟩,last⟩
  have l : a < t := lt_of_le_of_ne ha.1.2 (fun e => miss (e ▸ ha.2))
  have r : t < b := lt_of_le_of_ne hb.1.1 (fun e => miss (e.symm ▸ hb.2))
  refine ⟨a,b,⟨ha.1.1,(l.trans inside.2).le⟩,⟨(inside.1.trans r).le,hb.1.2⟩,ha.2,hb.2,l.trans r,?_⟩
  intro x between hx
  rcases le_total x t with left | right
  · exact between.1.not_ge (top ⟨⟨ha.1.1.trans between.1.le,left⟩,hx⟩)
  · exact between.2.not_ge (bot ⟨⟨right,between.2.le.trans hb.1.2⟩,hx⟩)

/-- Only the intersection of the singular set with the prescribed chord
must be countable. The two ends of the chosen subchord are singular, and
its entire open interval is regular. -/
theorem a_closed_singular_set_countable_on_one_chord_has_a_regular_open_subchord_between_two_of_its_points
    {S : Set E3} (closed : IsClosed S) {u v : E3} (uv : u ≠ v) (su : u ∈ S) (sv : v ∈ S)
    (count : (S ∩ segment ℝ u v).Countable) :
    ∃ a ∈ S ∩ segment ℝ u v, ∃ b ∈ S ∩ segment ℝ u v, a ≠ b ∧
      segment ℝ a b ⊆ segment ℝ u v ∧ ∀ x ∈ openSegment ℝ a b, x ∉ S := by
  let f := (AffineMap.lineMap u v : ℝ →ᵃ[ℝ] E3)
  have inj : Injective f := AffineMap.lineMap_injective ℝ uv
  have cf : Continuous f := by change Continuous (fun t : ℝ => t • (v-u)+u); fun_prop
  let C := f ⁻¹' (S ∩ segment ℝ u v)
  have cl : IsClosed C := (closed.inter (show IsCompact (segment ℝ u v) by rw [segment_eq_image_lineMap]; exact isCompact_Icc.image cf).isClosed).preimage cf
  have z : (0:ℝ) ∈ C := by
    change f 0 ∈ S ∩ segment ℝ u v
    rw [show f 0=u from AffineMap.lineMap_apply_zero _ _]
    exact ⟨su,left_mem_segment ..⟩
  have o : (1:ℝ) ∈ C := by
    change f 1 ∈ S ∩ segment ℝ u v
    rw [show f 1=v from AffineMap.lineMap_apply_one _ _]
    exact ⟨sv,right_mem_segment ..⟩
  have hole : ∃ t ∈ Ioo (0:ℝ) 1, t ∉ C := by
    by_contra! full
    have h := Cardinal.Real.Ioo_countable_iff.mp ((count.preimage inj).mono full)
    norm_num at h
  obtain ⟨t,ht,miss⟩ := hole
  obtain ⟨a,b,_,_,ma,mb,ab,gap⟩ := interval_gap_with_two_marked_ends cl z o ht miss
  refine ⟨f a,ma,f b,mb,fun h => ab.ne (inj h),(convex_segment u v).segment_subset ma.2 mb.2,?_⟩
  intro x hx sx
  rw [←image_openSegment ℝ f,openSegment_eq_Ioo ab] at hx
  obtain ⟨w,hw,rfl⟩ := hx
  apply gap w hw
  refine ⟨sx,(convex_segment u v).segment_subset ma.2 mb.2 ?_⟩
  apply openSegment_subset_segment
  rw [←image_openSegment ℝ f,openSegment_eq_Ioo ab]
  exact mem_image_of_mem _ hw
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_closed_singular_set_countable_on_one_chord_has_a_regular_open_subchord_between_two_of_its_points
