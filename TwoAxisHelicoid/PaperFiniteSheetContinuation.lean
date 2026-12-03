import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric
open scoped Topology

/-- Uniform local continuation on each member of a finite subdivision
extends an arbitrarily close seed through the whole family of paths.
Thresholds are chosen backwards and may shrink at each step. -/
theorem finite_sheet_continuation {ι Z B:Type*} {l:Filter ι} {E:ι→Type*}
    [∀ i,TopologicalSpace (E i)] (F:∀ i,E i→B) (error:∀ i,E i→ℝ)
    (paths:Z→ℝ→B) (K:Set Z) (m:ℕ)
    (localStep:∀ k<m,∀ ε>0,∃ δ:ℝ,0<δ ∧ ∀ᶠ i in l,∀ z∈K,∀ p:E i,
      F i p=paths z k → error i p<δ → ∃ η:ℝ→E i,ContinuousOn η (Icc k ((k:ℝ)+1)) ∧ η k=p ∧
        ∀ t∈Icc (k:ℝ) ((k:ℝ)+1),F i (η t)=paths z t ∧ error i (η t)<ε) :
    ∀ ε>0,∃ δ:ℝ,0<δ ∧ ∀ᶠ i in l,∀ z∈K,∀ p:E i,
      F i p=paths z 0 → error i p<δ → ∃ η:ℝ→E i,ContinuousOn η (Icc 0 m) ∧ η 0=p ∧
        ∀ t∈Icc (0:ℝ) m,F i (η t)=paths z t ∧ error i (η t)<ε := by
  induction m with
  | zero =>
    intro ε ep
    refine ⟨ε,ep,Eventually.of_forall (fun i z _ p base near=>⟨fun _=>p,continuousOn_const,rfl,?_⟩)⟩
    intro t ht
    have eq:t=0:=le_antisymm (by simpa only [Nat.cast_zero] using ht.2) ht.1
    exact eq ▸ ⟨base,near⟩
  | succ m ih =>
    intro ε ep
    obtain ⟨δ,dp,step⟩:=localStep m (Nat.lt_succ_self _) ε ep
    obtain ⟨η,hn,prior⟩:=ih (fun k hk=>localStep k (Nat.lt_trans hk (Nat.lt_succ_self _))) (min ε δ) (lt_min ep dp)
    refine ⟨η,hn,?_⟩
    filter_upwards [prior,step] with i before after z hz p base near
    obtain ⟨γ,cγ,γ0,gγ⟩:=before z hz p base near
    let b:ℝ:=m
    have bp:0≤b:=Nat.cast_nonneg _
    obtain ⟨γb,eb⟩:=gγ b ⟨bp,le_rfl⟩
    obtain ⟨α,cα,αb,gα⟩:=after z hz (γ b) γb (eb.trans_le (min_le_right _ _))
    let β:=fun t:ℝ=>if t≤b then γ t else α t
    have left (t:ℝ) (ht:t≤b):β t=γ t:=by simp [β,ht]
    have right (t:ℝ) (ht:b≤t):β t=α t:=by
      rcases ht.eq_or_lt with eq|lt
      · subst t;exact (left b le_rfl).trans αb.symm
      · simp [β,not_le.mpr lt]
    have lC:ContinuousOn β (Icc 0 b):=cγ.congr (fun t ht=>left t ht.2)
    have rC:ContinuousOn β (Icc b (b+1)):=cα.congr (fun t ht=>right t ht.1)
    have cat:=lC.union_of_isClosed rC isClosed_Icc isClosed_Icc
    rw [Icc_union_Icc_eq_Icc bp (le_add_of_nonneg_right zero_le_one)] at cat
    refine ⟨β,by simpa only [Nat.cast_succ] using cat,(left 0 bp).trans γ0,?_⟩
    intro t ht
    by_cases h:t≤b
    · rw [left t h]
      have fixed:=gγ t ⟨ht.1,h⟩
      exact ⟨fixed.1,fixed.2.trans_le (min_le_left _ _)⟩
    · have hi:b<t:=lt_of_not_ge h
      rw [right t hi.le]
      exact gα t ⟨hi.le,by simpa only [Nat.cast_succ] using ht.2⟩

end TwoAxisHelicoid.Paper
