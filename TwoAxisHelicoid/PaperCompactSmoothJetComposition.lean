import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Topology.Order.Compact

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology
open scoped ContDiff

private theorem exists_common_finite_order_bound (f:ℕ→ℝ) (n:ℕ) :
    ∃ B:ℝ,1≤B ∧ ∀ i:ℕ,i≤n → f i≤B := by
  induction n with
  | zero=>exact ⟨max 1 (f 0),le_max_left ..,fun i h=>Nat.eq_zero_of_le_zero h ▸ le_max_right ..⟩
  | succ n ih=>
    obtain ⟨B,large,ok⟩:=ih
    refine ⟨max B (f (n+1)),large.trans (le_max_left ..),?_⟩
    intro i hi
    rcases Nat.lt_or_eq_of_le hi with lt|rfl
    · exact (ok i (by omega)).trans (le_max_left ..)
    · exact le_max_right ..

/-- A fixed smooth map on an open neighborhood of a compact set
preserves uniform bounds on every derivative order of a family. Only
values at the points where jets are estimated need lie in that compact. -/
theorem uniform_real_jets_compact_smooth_composition
    {α E V W:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] (u:α→E→V) (f:V→W)
    {U B:Set E} (uo:IsOpen U) (bu:B⊆U) {V0 C:Set V} (vo:IsOpen V0) (cc:IsCompact C) (ci:C⊆V0)
    (sm:ContDiffOn ℝ ∞ f V0) (family:∀ a,ContDiffOn ℝ ∞ (u a) U)
    (into:∀ a,MapsTo (u a) U V0) (range:∀ a,MapsTo (u a) B C)
    (jets:∀ n:ℕ,∃ D:ℝ,∀ a z,z∈B → ‖iteratedFDeriv ℝ n (u a) z‖≤D) :
    ∀ n:ℕ,∃ D:ℝ,∀ a z,z∈B → ‖iteratedFDeriv ℝ n (f ∘ u a) z‖≤D := by
  classical
  intro n
  choose D db using jets
  have bounds(i:ℕ):∃ K:ℝ,∀ v∈C,‖iteratedFDeriv ℝ i f v‖≤K:=by
    have co:ContinuousOn (fun v=>‖iteratedFDeriv ℝ i f v‖) C:=fun v hv=>
      ((sm.contDiffAt (vo.mem_nhds (ci hv))).continuousAt_iteratedFDeriv (by simp)).norm.continuousWithinAt
    obtain ⟨K,b⟩:=cc.bddAbove_image co
    exact ⟨K,fun v hv=>b ⟨v,hv,rfl⟩⟩
  choose K kb using bounds
  obtain ⟨P,_,outer⟩:=exists_common_finite_order_bound K n
  obtain ⟨Q,big,inner⟩:=exists_common_finite_order_bound D n
  refine ⟨n.factorial*P*Q^n,?_⟩
  intro a z hz
  have zu:=bu hz
  have zv:=into a zu
  rw [←iteratedFDerivWithin_of_isOpen n uo zu]
  apply norm_iteratedFDerivWithin_comp_le sm (family a) (by simp) vo.uniqueDiffOn uo.uniqueDiffOn (into a) zu
  · intro i hi
    rw [iteratedFDerivWithin_of_isOpen i vo zv]
    exact (kb i _ (range a hz)).trans (outer i hi)
  · intro i ip hi
    rw [iteratedFDerivWithin_of_isOpen i uo zu]
    exact ((db i a z hz).trans (inner i hi)).trans (le_self_pow₀ big (by omega))

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.uniform_real_jets_compact_smooth_composition
