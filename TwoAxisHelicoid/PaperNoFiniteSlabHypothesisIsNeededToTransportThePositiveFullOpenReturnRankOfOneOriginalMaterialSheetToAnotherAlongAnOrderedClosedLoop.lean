import TwoAxisHelicoid.PaperPreservingTheCompleteActualFiberCountOfATransportedOrderedBandTransfersItsPositiveMonodromyAndTheEntireOpenReturnRankToEveryOtherLiftInTheSameFiniteHeightWindow
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function
theorem if_two_finite_ordered_closed_bands_have_equal_complete_cardinalities_at_the_ends_then_one_finite_positive_original_return_forces_the_other_to_advance_by_exactly_the_same_open_fiber_rank
    (F:Set ℝ){a b c d:ℝ}(ha:a∈F)(hb:b∈F)(hc:c∈F)(hd:d∈F)(up:a<b)
    (base:{v:ℝ|v∈Ioo a b ∧ v∈F}.Finite)
    (transport:(a≤c ∧ b≤d ∧ {v:ℝ|v∈Icc a c ∧ v∈F}.Finite ∧ {v:ℝ|v∈Icc b d ∧ v∈F}.Finite ∧
      Nat.card {v:ℝ|v∈Icc a c ∧ v∈F}=Nat.card {v:ℝ|v∈Icc b d ∧ v∈F}) ∨
      (c≤a ∧ d≤b ∧ {v:ℝ|v∈Icc c a ∧ v∈F}.Finite ∧ {v:ℝ|v∈Icc d b ∧ v∈F}.Finite ∧
      Nat.card {v:ℝ|v∈Icc c a ∧ v∈F}=Nat.card {v:ℝ|v∈Icc d b ∧ v∈F})):
    c<d ∧ {v:ℝ|v∈Ioo c d ∧ v∈F}.Finite ∧ Nat.card {v:ℝ|v∈Ioo a b ∧ v∈F}=Nat.card {v:ℝ|v∈Ioo c d ∧ v∈F}:=by
  have ab:{v:ℝ|v∈Icc a b ∧ v∈F}.Finite:=((base.insert a).insert b).subset (by
    intro x hx
    rcases eq_or_lt_of_le hx.1.1 with rfl|above
    · exact mem_insert_of_mem _ (mem_insert _ _)
    rcases eq_or_lt_of_le hx.1.2 with rfl|below
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ (mem_insert_of_mem _ ⟨⟨above,below⟩,hx.2⟩))
  rcases transport with ⟨ac,bd,acF,bdF,count⟩|⟨ca,db,caF,dbF,count⟩
  · have finite:(F∩Icc a (max c d)).Finite:=(acF.union (ab.union bdF)).subset (by
      intro x hx
      rcases le_max_iff.mp hx.2.2 with before|before
      · exact Or.inl ⟨⟨hx.2.1,before⟩,hx.1⟩
      · rcases le_total x b with lo|hi
        · exact Or.inr (Or.inl ⟨⟨hx.2.1,lo⟩,hx.1⟩)
        · exact Or.inr (Or.inr ⟨⟨hi,before⟩,hx.1⟩))
    exact preserving_the_full_closed_band_cardinality_in_a_locally_finite_physical_height_fiber_transfers_a_positive_return_and_its_complete_open_rank_to_other_base_heights F finite
      ⟨ha,le_rfl,ac.trans (le_max_left _ _)⟩ ⟨hb,up.le,bd.trans (le_max_right _ _)⟩ ⟨hc,ac,le_max_left _ _⟩ ⟨hd,up.le.trans bd,le_max_right _ _⟩ up (Or.inl ⟨ac,bd,count⟩)
  · have finite:(F∩Icc (min c d) b).Finite:=(dbF.union (ab.union caF)).subset (by
      intro x hx
      rcases min_le_iff.mp hx.2.1 with after'|after'
      · rcases le_total a x with hi|lo
        · exact Or.inr (Or.inl ⟨⟨hi,hx.2.2⟩,hx.1⟩)
        · exact Or.inr (Or.inr ⟨⟨after',lo⟩,hx.1⟩)
      · exact Or.inl ⟨⟨after',hx.2.2⟩,hx.1⟩)
    exact preserving_the_full_closed_band_cardinality_in_a_locally_finite_physical_height_fiber_transfers_a_positive_return_and_its_complete_open_rank_to_other_base_heights F finite
      ⟨ha,(min_le_left _ _).trans ca,up.le⟩ ⟨hb,(min_le_right _ _).trans db,le_rfl⟩ ⟨hc,min_le_left _ _,ca.trans up.le⟩ ⟨hd,min_le_right _ _,db⟩ up (Or.inr ⟨ca,db,count⟩)
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.if_two_finite_ordered_closed_bands_have_equal_complete_cardinalities_at_the_ends_then_one_finite_positive_original_return_forces_the_other_to_advance_by_exactly_the_same_open_fiber_rank
