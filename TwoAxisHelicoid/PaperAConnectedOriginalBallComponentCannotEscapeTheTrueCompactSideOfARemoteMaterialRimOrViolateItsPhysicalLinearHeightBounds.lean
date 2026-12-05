import TwoAxisHelicoid.PaperEverySufficientlyRemoteSimpleClosedMaterialCurveInTheOriginalPuncturedTorusBoundsAnActualRelativelyCompactCoreOrAContinuouslyFilledMaterialDisk
import TwoAxisHelicoid.PaperAnyActualClosedCircularProjectionFillsItsTrueProjectedCenterWithTheFullOriginalMaterialHeightBound
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Metric Topology Filter
open scoped Topology
theorem a_preconnected_material_set_missing_the_frontier_of_an_open_side_stays_on_that_side_after_one_interior_mark
    {M:Type*}[TopologicalSpace M]{Ω T:Set M}(op:IsOpen Ω)(conn:IsPreconnected T)
    (meets:(T∩Ω).Nonempty)(avoid:Disjoint T (frontier Ω)):T⊆Ω:=by
  apply conn.subset_left_of_subset_union op isClosed_closure.isOpen_compl
    (v:= (closure Ω)ᶜ) (Set.disjoint_left.mpr (fun _ h miss=>miss (subset_closure h))) _ meets
  intro p hp
  by_cases h:p∈Ω
  · exact Or.inl h
  · right
    intro hc
    exact Set.disjoint_left.mp avoid hp ⟨hc,by rw [op.interior_eq];exact h⟩

/-- The compact side need not itself be a disk. The slab bound holds on the entire side
by the scalar maximum principle for the actual minimal immersion. -/
theorem each_compact_open_side_of_a_continuous_material_rim_stays_in_the_physical_height_slab_of_that_rim
    (s:PaperSurface)(γ:sphere (0:ℂ) 1→s.carrier)(cont:Continuous γ)
    {Ω:Set s.carrier}(op:IsOpen Ω)(compact:IsCompact (closure Ω))(edge:frontier Ω⊆range γ)
    (H:E3→L[ℝ]ℝ){b B:ℝ}(slab:∀t,H (coordinateToEuclidean (s.position (γ t)))∈Icc b B):
    ∀q∈Ω,H (coordinateToEuclidean (s.position q))∈Icc b B:=by
  let K:=closure Ω∪range γ
  have ck:IsCompact K:=compact.union (isCompact_range cont)
  have contain:Ω⊆interior K:=interior_maximal (subset_closure.trans subset_union_left) op
  have bd(q:s.carrier)(hq:q∈K)(qo:q∉interior K):q∈range γ:=by
    rcases hq with hc|known
    · exact edge ⟨hc,by rw [op.interior_eq];exact fun h=>qo (contain h)⟩
    · exact known
  let t:sphere (0:ℂ) 1:=⟨1,by simp⟩
  have anchor:γ t∈K:=Or.inr (mem_range_self t)
  have lo:=every_linear_physical_height_is_bounded_below_by_its_actual_compact_boundary s H ck
    ⟨_,anchor,(slab t).1⟩ (b:=b) (by intro q h out;obtain ⟨v,rfl⟩:=bd q h out;exact (slab v).1)
  have hi:=every_linear_physical_height_is_bounded_below_by_its_actual_compact_boundary s (-H) ck
    (b:= -B) ⟨_,anchor,by simpa using (slab t).2⟩
    (by intro q h out;obtain ⟨v,rfl⟩:=bd q h out;simpa using (slab v).2)
  intro q h
  have hk:q∈K:=Or.inl (subset_closure h)
  exact ⟨lo q hk,by simpa using hi q hk⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_preconnected_material_set_missing_the_frontier_of_an_open_side_stays_on_that_side_after_one_interior_mark
#print axioms TwoAxisHelicoid.Paper.each_compact_open_side_of_a_continuous_material_rim_stays_in_the_physical_height_slab_of_that_rim
