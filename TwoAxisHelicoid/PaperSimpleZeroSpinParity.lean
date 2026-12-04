import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Finset.Max
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! Parity of actual transverse crossings on a finite real interval. -/
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology
open scoped Topology

def spinSignBit (x : ℝ) : ZMod 2 := if x<0 then 1 else 0

theorem spinSignBit_eq_across_nonzero {f : ℝ→ℝ} {a b : ℝ} (ab : a≤b) (cf : ContinuousOn f (Icc a b))
    (nz : ∀ t∈Icc a b,f t≠0) : spinSignBit (f a)=spinSignBit (f b) := by
  unfold spinSignBit
  by_cases ha : f a<0 <;> by_cases hb : f b<0
  · simp [ha,hb]
  · obtain ⟨t,m,e⟩ := intermediate_value_Icc ab cf (show (0:ℝ)∈Icc (f a) (f b) from ⟨ha.le,le_of_not_gt hb⟩)
    exact (nz t m e).elim
  · obtain ⟨t,m,e⟩ := intermediate_value_Icc' ab cf (show (0:ℝ)∈Icc (f b) (f a) from ⟨hb.le,le_of_not_gt ha⟩)
    exact (nz t m e).elim
  · simp [ha,hb]

def spinSignChangesAt (f : ℝ→ℝ) (x : ℝ) : Prop :=
  ∀ a<x,∀ b>x,∃ t∈Ioo a x,∃ s∈Ioo x b,spinSignBit (f t)+spinSignBit (f s)=1

private theorem positive_deriv_signs {f : ℝ→ℝ} {x v : ℝ} (h : HasDerivAt f v x) (hv : 0<v) (hx : f x=0)
    {a b : ℝ} (ha : a<x) (hb : x<b) : ∃ t∈Ioo a x,∃ s∈Ioo x b,f t<0 ∧ 0<f s := by
  have near := (hasDerivAt_iff_tendsto_slope.mp h).eventually (Ioi_mem_nhds hv)
  have l := near.filter_mono (nhdsLT_le_nhdsNE x)
  have r := near.filter_mono (nhdsGT_le_nhdsNE x)
  obtain ⟨t,⟨ta,tx⟩,st⟩ := ((eventually_gt_nhds ha).filter_mono nhdsWithin_le_nhds |>.and
    (self_mem_nhdsWithin (s:=Iio x)) |>.and l).exists
  obtain ⟨s,⟨sb,sx⟩,ss⟩ := ((eventually_lt_nhds hb).filter_mono nhdsWithin_le_nhds |>.and
    (self_mem_nhdsWithin (s:=Ioi x)) |>.and r).exists
  change 0<slope f x t at st
  change 0<slope f x s at ss
  rw [slope_def_field,hx,sub_zero] at st ss
  exact ⟨t,⟨ta,tx⟩,s,⟨sx,sb⟩,(div_pos_iff.mp st).resolve_left (fun h=>not_lt_of_ge (sub_nonpos.mpr tx.le) h.2) |>.1,
    (div_pos_iff.mp ss).resolve_right (fun h=>not_lt_of_ge (sub_nonneg.mpr sx.le) h.2) |>.1⟩

theorem hasDerivAt_spinSignChangesAt {f : ℝ→ℝ} {x v : ℝ} (h : HasDerivAt f v x) (hv : v≠0) (hx : f x=0) :
    spinSignChangesAt f x := by
  intro a ha b hb
  rcases lt_or_gt_of_ne hv with hn|hp
  · obtain ⟨t,tm,s,sm,ht,hs⟩ := positive_deriv_signs h.neg (neg_pos.mpr hn) (by simp [hx]) ha hb
    change -f t<0 at ht
    change 0< -f s at hs
    exact ⟨t,tm,s,sm,by simp [spinSignBit,show ¬f t<0 by linarith,show f s<0 by linarith]⟩
  · obtain ⟨t,tm,s,sm,ht,hs⟩ := positive_deriv_signs h hp hx ha hb
    exact ⟨t,tm,s,sm,by simp [spinSignBit,ht,not_lt_of_gt hs]⟩

theorem spinSignBit_crossing_count (f : ℝ→ℝ) (S : Finset ℝ) (a b : ℝ) (hab : a≤b)
    (cf : ContinuousOn f (Icc a b)) (fa : f a≠0) (fb : f b≠0)
    (roots : ∀ x,x∈S ↔ x∈Ioo a b ∧ f x=0) (changes : ∀ x∈S,spinSignChangesAt f x) :
    (S.card:ZMod 2)=spinSignBit (f a)+spinSignBit (f b) := by
  classical
  induction S using Finset.induction_on_max generalizing a b with
  | empty =>
    have nz (t : ℝ) (m : t∈Icc a b) (z : f t=0) : False := by
      have ta : a<t := lt_of_le_of_ne m.1 (by rintro rfl;exact fa z)
      have tb : t<b := lt_of_le_of_ne m.2 (by rintro rfl;exact fb z)
      simpa using (roots t).mpr ⟨⟨ta,tb⟩,z⟩
    rw [spinSignBit_eq_across_nonzero hab cf nz]
    change (0:ZMod 2)=_+_
    unfold spinSignBit
    split <;> decide
  | insert x S top ih =>
    have nx : x∉S := fun m=>(lt_irrefl x) (top x m)
    have z := (roots x).mp (Finset.mem_insert_self ..)
    let low := max a (if nz : S.Nonempty then S.max' nz else a)
    have lowx : low<x := by
      dsimp [low]
      split <;> rename_i nz
      · exact max_lt z.1.1 (top _ (S.max'_mem nz))
      · simpa using z.1.1
    have below (y : ℝ) (m : y∈S) : y≤low := by
      dsimp [low]
      rw [dite_eq_left (show S.Nonempty from ⟨y,m⟩)]
      exact (Finset.le_max' S y m).trans (le_max_right ..)
    obtain ⟨t,tm,s,sm,flip⟩ := changes x (Finset.mem_insert_self ..) low lowx b z.1.2
    have at' : a<t := (le_max_left ..).trans_lt tm.1
    have tb : t<b := tm.2.trans z.1.2
    have ft : f t≠0 := by
      intro e
      rcases Finset.mem_insert.mp ((roots t).mpr ⟨⟨at',tb⟩,e⟩) with eq|m
      · exact tm.2.ne eq
      · exact not_le_of_gt tm.1 (below t m)
    have rest (y : ℝ) : y∈S ↔ y∈Ioo a t ∧ f y=0 := by
      constructor
      · intro m
        have q := (roots y).mp (Finset.mem_insert_of_mem m)
        exact ⟨⟨q.1.1,(below y m).trans_lt tm.1⟩,q.2⟩
      · rintro ⟨ym,e⟩
        exact (Finset.mem_insert.mp ((roots y).mpr ⟨⟨ym.1,ym.2.trans tb⟩,e⟩)).resolve_left (ym.2.trans tm.2).ne
    have first := ih a t at'.le (cf.mono (Icc_subset_Icc_right tb.le)) fa ft rest (fun y m=>changes y (Finset.mem_insert_of_mem m))
    have last := spinSignBit_eq_across_nonzero sm.2.le (cf.mono (Icc_subset_Icc_left (z.1.1.trans sm.1).le)) (by
      intro y m e
      have yb : y<b := lt_of_le_of_ne m.2 (by rintro rfl;exact fb e)
      have xy : x<y := sm.1.trans_le m.1
      rcases Finset.mem_insert.mp ((roots y).mpr ⟨⟨z.1.1.trans xy,yb⟩,e⟩) with eq|mm
      · exact xy.ne' eq
      · exact (asymm xy (top y mm)))
    rw [last] at flip
    rw [Finset.card_insert_of_notMem nx,Nat.cast_add,Nat.cast_one,first,←flip]
    have twice : spinSignBit (f t)+spinSignBit (f t)=0 := by unfold spinSignBit;split <;> decide
    linear_combination twice

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.spinSignBit_crossing_count
