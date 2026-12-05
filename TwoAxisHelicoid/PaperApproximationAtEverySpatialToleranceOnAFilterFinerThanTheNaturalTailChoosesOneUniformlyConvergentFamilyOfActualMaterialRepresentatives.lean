import TwoAxisHelicoid.PaperSameFilterDivergingDiagonal
import TwoAxisHelicoid.PaperEveryOriginalContinuousLiftWhoseSeedsApproachTheSameStrictExteriorSlabPointConvergesUniformlyToTheSameGenuineSecondarySpatialTrack
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology
open scoped Topology
theorem one_same_filter_selection_of_admissible_material_representatives_converges_uniformly_when_every_fixed_tolerance_is_eventually_attainable
    {A B E:Type*}[Nonempty A][PseudoMetricSpace E](l:Filter ℕ)(fine:l≤atTop)
    (Good:ℕ→A→Prop)(X:ℕ→A→B→E)(F:B→E)
    (can:∀ε>0,∀ᶠ i in l,∃a,Good i a ∧ ∀u,dist (X i a u) (F u)<ε):
    ∃v:ℕ→A,(∀ᶠ i in l,Good i (v i)) ∧ TendstoUniformly (fun i u=>X i (v i) u) F l:=by
  classical
  let P:=fun (k i:ℕ)(a:A)=>Good i a ∧ ∀u,dist (X i a u) (F u)<1/((k:ℝ)+1)
  obtain ⟨k,diverge,ok⟩:=diverging_diagonal_of_eventually_each fine (fun k i=>∃a,P k i a) (fun k=>can _ (by positivity))
  let v:=fun i=>if h:∃a,P (k i) i a then h.choose else Classical.arbitrary A
  have good:∀ᶠ i in l,P (k i) i (v i):=by
    filter_upwards [ok] with i h
    dsimp only [v];rw [dite_eq_left h];exact h.choose_spec
  refine ⟨v,good.mono fun _ h=>h.1,Metric.tendstoUniformly_iff.mpr ?_⟩
  intro ε ep
  obtain ⟨n,hn⟩:=exists_nat_one_div_lt ep
  filter_upwards [good,diverge (eventually_ge_atTop n)] with i gg hi u
  rw [dist_comm]
  apply (gg.2 u).trans_le
  exact (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hi)).trans hn.le
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.one_same_filter_selection_of_admissible_material_representatives_converges_uniformly_when_every_fixed_tolerance_is_eventually_attainable
