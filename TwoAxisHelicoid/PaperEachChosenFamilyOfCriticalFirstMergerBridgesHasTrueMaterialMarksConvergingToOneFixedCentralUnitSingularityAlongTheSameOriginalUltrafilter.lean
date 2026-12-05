import TwoAxisHelicoid.PaperEveryActualConnectedBridgeOfAFirstMergerConfinedToTheClosedUnitBallPassesArbitrarilyCloseToAGenuineUnitSingularityOnEachTrueCentralPlane
import TwoAxisHelicoid.PaperSameFilterDivergingDiagonal
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped Topology RealInnerProductSpace

/-- For any chosen family of bridges, select actual marks on those bridges tending
to one fixed singular contact without changing the blowdown filter. -/
theorem each_prescribed_family_of_original_critical_first_merger_bridges_has_its_own_true_material_samples_converging_to_one_fixed_central_unit_singularity_on_the_same_filter
    {s:PaperSurface}{core:s.carrier}{a:ℕ→ℝ}(D:FirstMergerRawBlowdown s core a){m:E3}
    (flat:IsFlatBlowdownPlane D.atlas m 0)(E:ℕ→Set s.carrier):
    let Y:=fun i (p:s.carrier)=>a i • coordinateToEuclidean (s.position p)
    (∀ᶠ i in (D.l:Filter ℕ),IsPreconnected (E i) ∧ core∈E i ∧ D.marks.point i∈E i ∧
      ∀q∈E i,‖Y i q‖≤1)→∃v∈D.P,inner ℝ v m=0 ∧ ‖v‖=1 ∧ ∃p:ℕ→s.carrier,
      (∀ᶠ i in (D.l:Filter ℕ),p i∈E i) ∧ Tendsto (fun i=>Y i (p i)) (D.l:Filter ℕ) (𝓝 v) := by
  classical
  intro Y bridge
  let U:={v:E3|v∈D.P ∧ inner ℝ v m=0 ∧ ‖v‖=1}
  have uc:IsClosed U:=D.pClosed.inter ((isClosed_eq (continuous_id.inner continuous_const) continuous_const).inter (isClosed_eq continuous_norm continuous_const))
  have compact:IsCompact U:=(isCompact_closedBall (0:E3) 1).of_isClosed_subset uc (fun v hv=>mem_closedBall_zero_iff.mpr hv.2.2.le)
  let d:=fun k:ℕ=>(1:ℝ)/((k:ℝ)+1)
  have dz:Tendsto d atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  let P:=fun k i:ℕ=>∃pair:s.carrier×E3,pair.1∈E i ∧ pair.2∈U ∧ dist (Y i pair.1) pair.2<d k
  have each(k:ℕ):∀ᶠ i in (D.l:Filter ℕ),P k i:=by
    have positive:0<d k:=by dsimp only [d];positivity
    filter_upwards [bridge,every_true_material_bridge_joining_the_designated_first_merger_seed_back_to_the_core_in_the_closed_unit_ball_passes_near_a_central_unit_singularity_of_the_same_blowdown D flat (d k) positive] with i B takes
    obtain ⟨q,qe,v,vs,vl,vu,dist⟩:=takes (E i) B.1 B.2.1 B.2.2.1 B.2.2.2
    exact ⟨(q,v),qe,⟨vs,vl,vu⟩,dist⟩
  obtain ⟨k,kg,ok⟩:=diverging_diagonal_of_eventually_each D.finer P each
  let z:=fun i=>if h:P (k i) i then h.choose else (core,0)
  have marks:∀ᶠ i in (D.l:Filter ℕ),(z i).1∈E i ∧ (z i).2∈U ∧ dist (Y i (z i).1) (z i).2<d (k i):=by
    filter_upwards [ok] with i good
    simpa only [z,dite_eq_left good] using good.choose_spec
  obtain ⟨v,vu,lim⟩:=compact.ultrafilter_le_nhds' (D.l.map (fun i=>(z i).2)) (marks.mono fun _ h=>h.2.1)
  refine ⟨v,vu.1,vu.2.1,vu.2.2,fun i=>(z i).1,marks.mono (fun _ h=>h.1),?_⟩
  have cv:Tendsto (fun i=>(z i).2) (D.l:Filter ℕ) (𝓝 v):=lim
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  filter_upwards [marks,Metric.tendsto_nhds.mp cv (ε/2) (half_pos ep),(dz.comp kg).eventually_lt_const (half_pos ep)] with i sample near small
  change d (k i)<ε/2 at small
  exact (dist_triangle _ (z i).2 _).trans_lt (by linarith only [sample.2.2,near,small])
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.each_prescribed_family_of_original_critical_first_merger_bridges_has_its_own_true_material_samples_converging_to_one_fixed_central_unit_singularity_on_the_same_filter
