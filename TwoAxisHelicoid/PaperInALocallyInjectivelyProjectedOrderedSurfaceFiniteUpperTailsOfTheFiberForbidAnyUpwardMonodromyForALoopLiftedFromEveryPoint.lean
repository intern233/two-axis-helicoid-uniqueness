import TwoAxisHelicoid.PaperAContinuousTransversePhysicalSectionSeparatesTheTwoSidesForEveryActualMaterialPathWhoseHorizontalProjectionRemainsInItsDisk
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology
universe u v

/-- Order transport along a liftable loop on a spatially ordered fiber
with finite upper tails cannot move any starting point upwards. -/
theorem every_lift_of_a_loop_with_locally_injective_projection_and_finite_vertical_upper_tails_ends_no_higher_than_its_start
    {M:Type u}[TopologicalSpace M][T2Space M]{B:Type v}[TopologicalSpace B](P:M→B)(h:M→ℝ)(hc:Continuous h)
    (localInj:∀x:M,∃U∈𝓝 x,InjOn P U)(separate:∀x y:M,P x=P y → h x=h y → x=y)
    (β:C(unitInterval,B))(loop:β 1=β 0)
    (lift:∀x:M,P x=β 0 → ∃g:C(unitInterval,M),g 0=x ∧ ∀t,P (g t)=β t)
    (γ:C(unitInterval,M))(pg:∀t,P (γ t)=β t)
    (rank:∃N:ℕ,∀k:ℕ,∀u:Fin k→M,Injective u → (∀j,P (u j)=β 0 ∧ h (γ 0)≤h (u j)) → k≤N):
    h (γ 1)≤h (γ 0) := by
  classical
  by_contra! rise
  let S:={x:M | P x=β 0}
  let x:S:=⟨γ 0,pg 0⟩
  have choosePath(q:S):∃g:C(unitInterval,M),g 0=q.val ∧ (∀t,P (g t)=β t) ∧ (q=x → g=γ):=by
    by_cases eq:q=x
    · subst q;exact ⟨γ,rfl,pg,fun _=>rfl⟩
    · obtain ⟨g,g0,all⟩:=lift q.val q.property
      exact ⟨g,g0,all,fun e=>(eq e).elim⟩
  choose G start through first using choosePath
  let f:S→S:=fun q=>⟨G q 1,(through q 1).trans loop⟩
  have order(p q:S)(lt:h p.val<h q.val):h (f p).val<h (f q).val:=by
    have ne: G p 0≠G q 0:=by rw [start,start];exact fun eq=>lt.ne (congrArg h eq)
    have dis:=two_continuous_material_lifts_of_one_path_cannot_meet_once_after_distinct_starts P (G p).continuous (G q).continuous (fun t=>(through p t).trans (through q t).symm) (fun t=>localInj _) ne
    by_contra! rev
    let d:=fun t:unitInterval=>h (G q t)-h (G p t)
    have dc:Continuous d:=(hc.comp (G q).continuous).sub (hc.comp (G p).continuous)
    have a0:0≤d 0:=by dsimp [d];rw [start,start];exact sub_nonneg.mpr lt.le
    have a1:d 1≤0:=sub_nonpos.mpr rev
    obtain ⟨t,hit⟩:=intermediate_value_univ (f:=d) 1 0 dc ⟨a1,a0⟩
    exact dis t (separate _ _ ((through p t).trans (through q t).symm) (sub_eq_zero.mp hit).symm)
  have step:h x.val<h (f x).val:=by
    change h (γ 0)<h (G x 1)
    rwa [first x rfl]
  let seq:ℕ→S:=fun k=>f^[k] x
  have next(k:ℕ):seq (k+1)=f (seq k):=Function.iterate_succ_apply' _ _ _
  have inc(k:ℕ):h (seq k).val<h (seq (k+1)).val:=by
    induction k with
    | zero => exact step
    | succ k ih =>
      rw [next k] at ih
      rw [next (k+1),next k];exact order _ _ ih
  have mon:StrictMono (fun k=>h (seq k).val):=strictMono_nat_of_lt_succ inc
  obtain ⟨N,count⟩:=rank
  let fN:=fun j:Fin (N+1)=>(seq j.val).val
  have fi:Injective fN:=fun i j eq=>Fin.ext (mon.injective (congrArg h eq))
  have too:=count (N+1) fN fi (fun j=>⟨(seq j.val).property,mon.monotone (Nat.zero_le _)⟩)
  omega
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_lift_of_a_loop_with_locally_injective_projection_and_finite_vertical_upper_tails_ends_no_higher_than_its_start
