import TwoAxisHelicoid.PaperInAnyPhysicalFiberTransportOfAnOrderedFiniteStripMakesAllIntersectingSheetsAdvanceByExactlyTheSameSignedNumberOfActualHeights
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function
theorem preserving_the_full_closed_band_cardinality_in_a_locally_finite_physical_height_fiber_transfers_a_positive_return_and_its_complete_open_rank_to_other_base_heights
    (F:Set ℝ){L U a b c d:ℝ}(finite:(F∩Icc L U).Finite)(ha:a∈F∩Icc L U)(hb:b∈F∩Icc L U)
    (hc:c∈F∩Icc L U)(hd:d∈F∩Icc L U)(up:a<b)
    (transport:(a≤c ∧ b≤d ∧ Nat.card {v:ℝ|v∈Icc a c ∧ v∈F}=Nat.card {v:ℝ|v∈Icc b d ∧ v∈F}) ∨
      (c≤a ∧ d≤b ∧ Nat.card {v:ℝ|v∈Icc c a ∧ v∈F}=Nat.card {v:ℝ|v∈Icc d b ∧ v∈F})):
    c<d ∧ {v:ℝ|v∈Ioo c d ∧ v∈F}.Finite ∧
      Nat.card {v:ℝ|v∈Ioo a b ∧ v∈F}=Nat.card {v:ℝ|v∈Ioo c d ∧ v∈F}:=by
  classical
  let K:=finite.toFinset
  have fact(J:ℝ→Prop)(sub:∀v,J v→v∈Icc L U):
      Nat.card {v:ℝ|J v ∧ v∈F}=(K.filter J).card:=by
    have eq:{v:ℝ|J v ∧ v∈F}=((K.filter J:Finset ℝ):Set ℝ):=by
      ext v
      simp only [Finset.mem_coe,Finset.mem_filter,K,Finite.mem_toFinset,mem_inter_iff,mem_ofPred_eq]
      exact ⟨fun ⟨j,f⟩=>⟨⟨f,sub v j⟩,j⟩,fun ⟨⟨f,_⟩,j⟩=>⟨j,f⟩⟩
    rw [eq]
    exact Set.ncard_coe_finset (K.filter J)
  have close(x y:ℝ)(lo:L≤x)(hi:y≤U):
      Nat.card {v:ℝ|v∈Icc x y ∧ v∈F}=(K.filter fun v=>x≤v ∧ v≤y).card:=
    by simpa only [Set.mem_Icc] using fact (fun v=>v∈Icc x y) (fun _ h=>⟨lo.trans h.1,h.2.trans hi⟩)
  have openCount(x y:ℝ)(lo:L≤x)(hi:y≤U):
      Nat.card {v:ℝ|v∈Ioo x y ∧ v∈F}=(K.filter fun v=>x<v ∧ v<y).card:=
    by simpa only [Set.mem_Ioo] using fact (fun v=>v∈Ioo x y) (fun _ h=>⟨lo.trans h.1.le,h.2.le.trans hi⟩)
  obtain ⟨gt,same⟩:=in_a_finite_physical_fiber_preserving_the_closed_strip_count_between_two_pairs_of_ordered_endpoints_transfers_one_positive_return_and_its_entire_open_rank_to_the_other_pair K (finite.mem_toFinset.mpr ha) (finite.mem_toFinset.mpr hb) (finite.mem_toFinset.mpr hc) (finite.mem_toFinset.mpr hd) up (by
    rcases transport with ⟨ac,bd,eq⟩|⟨ca,db,eq⟩
    · exact Or.inl ⟨ac,bd,(close a c ha.2.1 hc.2.2).symm.trans (eq.trans (close b d hb.2.1 hd.2.2))⟩
    · exact Or.inr ⟨ca,db,(close c a hc.2.1 ha.2.2).symm.trans (eq.trans (close d b hd.2.1 hb.2.2))⟩)
  refine ⟨gt,finite.subset (fun v hv=>⟨hv.2,hc.2.1.trans hv.1.1.le,hv.1.2.le.trans hd.2.2⟩),?_⟩
  exact (openCount a b ha.2.1 hb.2.2).trans (same.trans (openCount c d hc.2.1 hd.2.2).symm)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.preserving_the_full_closed_band_cardinality_in_a_locally_finite_physical_height_fiber_transfers_a_positive_return_and_its_complete_open_rank_to_other_base_heights
