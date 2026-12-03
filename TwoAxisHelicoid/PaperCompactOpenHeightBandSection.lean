import TwoAxisHelicoid.OrderedCoreSections
namespace TwoAxisHelicoid.Paper
open Set Function Metric Filter Topology
open scoped Topology
noncomputable section

/-- A closed physical height family on a compact connected base has
a global lowest section within a transverse band if no member meets
either level of the band. No sheet labels or covering degree are supplied. -/
theorem compact_open_height_band_has_section {A:Type*} [TopologicalSpace A]
    [T2Space A] [CompactSpace A] [PreconnectedSpace A] (S:Set (A × ℝ)) (closed:IsClosed S)
    (H:ℝ) (edge:∀ q:S,|q.val.2|≠H)
    (non:∃ q:S,|q.val.2|<H)
    (localChart:IsLocalHomeomorphOn (fun q:S => q.val.1) {q | |q.val.2|<H}) :
    ∃ u:C(A,ℝ),∀ z:A,(z,u z)∈S ∧ |u z|<H := by
  let h:=fun q:S => q.val.2
  let D: Set S := {q | |h q|<H}
  have hc : Continuous h := continuous_snd.comp continuous_subtype_val
  have od : IsOpen D := isOpen_lt hc.abs continuous_const
  have eq : D=(Subtype.val:S→A × ℝ) ⁻¹' (univ ×ˢ Icc (-H) H) := by
    ext q
    change (|h q|<H) ↔ q.val.1∈(univ:Set A) ∧ q.val.2∈Icc (-H) H
    simpa only [mem_univ,true_and,mem_Icc,←abs_le] using (show (|h q|<H) ↔ |h q|≤H from ⟨le_of_lt,fun le => lt_of_le_of_ne le (edge q)⟩)
  have cd:IsCompact D := eq ▸ closed.isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage
    (isCompact_univ.prod isCompact_Icc)
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp cd
  let π:=fun p:D => p.val.val.1
  have lc : IsLocalHomeomorph π := by
    apply isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr
    apply localChart.comp (isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mp od.isOpenEmbedding_subtypeVal.isLocalHomeomorph)
    intro x _;exact x.property
  have closedRange : IsClosed (range π) := isCompact_range lc.continuous |>.isClosed
  have openRange : IsOpen (range π) := lc.isOpenMap.isOpen_range
  obtain ⟨q,inside⟩:=non
  have onto:=Set.range_eq_univ.mp (IsClopen.eq_univ ⟨closedRange,openRange⟩ ⟨_,mem_range_self (⟨q,inside⟩:D)⟩)
  obtain ⟨l,lopen,left,_⟩:=lowest_fiber_open_section lc.continuous.isProperMap lc onto
    (hc.comp continuous_subtype_val) (by
      intro a b pos val
      exact Subtype.ext (Subtype.ext (Prod.ext pos val)))
  refine ⟨⟨fun z => h (l z).val,hc.comp (continuous_subtype_val.comp lopen.continuous)⟩,?_⟩
  intro z
  refine ⟨?_,(l z).property⟩
  have xy : (l z).val.val=(z,h (l z).val):=Prod.ext (left z) rfl
  exact xy ▸ (l z).val.property
end
end TwoAxisHelicoid.Paper
