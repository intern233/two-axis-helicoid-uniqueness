import TwoAxisHelicoid.PaperNormalizedAreaConcentration
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology MeasureTheory
open scoped ENNReal

/-- Greedy selection using only outer area: no measurability of individual connected components
is required. The selected components are actual subsets of the larger physical open set. -/
theorem many_real_components_of_large_weighted_area {Y:Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    (μ:Measure Y) {k:ℝ≥0∞} {U V:Set Y} (sub:U⊆V) {b:ℝ≥0∞}
    (bound:∀p∈U,k*μ (connectedComponentIn V p)≤b) (n:ℕ) (large:(n:ℝ≥0∞)*b<k*μ U):
    ∃F:Finset (Set Y),F.card=n ∧ ∀D∈F,∃p∈U,D=connectedComponentIn V p:=by
  classical
  have pick(m:ℕ)(mn:m≤n):∃F:Finset (Set Y),F.card=m ∧ ∀D∈F,∃p∈U,D=connectedComponentIn V p:=by
    induction m with
    | zero=>exact ⟨∅,rfl,by simp⟩
    | succ m ih=>
      obtain ⟨F,card,real⟩:=ih (Nat.le_trans (Nat.le_succ m) mn)
      have leftover:∃p∈U,∀D∈F,p∉D:=by
        by_contra! cover
        have subF:U⊆⋃D∈F,D:=fun p hp=>by obtain ⟨D,hd,mem⟩:=cover p hp;exact mem_iUnion.mpr ⟨D,mem_iUnion.mpr ⟨hd,mem⟩⟩
        have each(D:Set Y)(hd:D∈F):k*μ D≤b:=by obtain ⟨p,hp,rfl⟩:=real D hd;exact bound p hp
        have le:k*μ U≤(m:ℝ≥0∞)*b:=calc
          _ ≤ k*μ (⋃D∈F,D):=mul_le_mul_of_nonneg_left (measure_mono subF) bot_le
          _ ≤ k*∑D∈F,μ D:=mul_le_mul_of_nonneg_left (measure_biUnion_finset_le _ _) bot_le
          _ = ∑D∈F,k*μ D:=Finset.mul_sum _ _ _
          _ ≤ ∑_D∈F,b:=Finset.sum_le_sum each
          _ = _:=by simp [card,nsmul_eq_mul]
        exact large.not_ge (le.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_trans (Nat.le_succ m) mn)) bot_le))
      obtain ⟨p,hp,off⟩:=leftover
      let D:=connectedComponentIn V p
      have new:D∉F:=fun old=>off D old (mem_connectedComponentIn (sub hp))
      refine ⟨insert D F,by rw [Finset.card_insert_of_notMem new,card],?_⟩
      intro E h
      rcases Finset.mem_insert.mp h with rfl|prev
      · exact ⟨p,hp,rfl⟩
      · exact real E prev
  exact pick n le_rfl
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.many_real_components_of_large_weighted_area
