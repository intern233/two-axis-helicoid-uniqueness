import TwoAxisHelicoid.PaperBidirectionalLowLoopLiftsWithStrictOrderAndFinitePositiveFiberBandsHaveOneConsistentOrientationOfInfinitelyManyWholeStrictlyDescendingTurnsConvergingToZero
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Function Metric Topology
open scoped Topology
universe u
/-- A decreasing cofinal return forces the same strict direction for every lower starting point, and two-way continuation identifies every entire successive finite-rank band through genuine returns. The fibers can be any types ordered by an injective real height. -/
theorem a_cofinal_descending_orbit_of_an_ordered_return_forces_every_lower_seed_to_descend_and_transports_each_whole_semiopen_fiber_band_bijectively_to_the_next
    {M:Type u}(H:M→ℝ)(S:Set M)(E:M→M→Prop)(z:ℕ→M)
    (positive:∀v∈S,0<H v)(separate:InjOn H S)
    (dec:StrictAnti (H ∘ z))(zero:Tendsto (H ∘ z) atTop (𝓝 0))(edges:∀i,E (z i) (z (i+1)))
    (outbound:∀v∈S,H v≤H (z 0)→∃q∈S,E v q)(inbound:∀q∈S,H q≤H (z 0)→∃v∈S,E v q)
    (order:∀{u v u' v':M},E u v→E u' v'→(H u<H u' ↔ H v<H v')):
    let B:=fun i:ℕ=>{q:M|q∈S ∧ H (z (i+1))≤H q ∧ H q<H (z i)}
    (∀v∈S,H v≤H (z 0)→∀q,E v q→H q<H v) ∧
      (∀i,∃F:B i ≃ B (i+1),(∀v,E v.val (F v).val) ∧
        ∀v u:B i,H v.val<H u.val ↔ H (F v).val<H (F u).val) ∧
      ∀v∈S,H v<H (z 0)→∃!i:ℕ,v∈B i:=by
  classical
  intro B
  have weak {u v u' v':M}(e:E u v)(f:E u' v'):H u≤H u' ↔ H v≤H v':=by
    simpa only [not_lt] using (order f e).not
  have interval(v:M)(vs:v∈S)(top:H v<H (z 0)):∃!i:ℕ,v∈B i:=by
    have ev:∀ᶠ i in atTop,(H ∘ z) i<H v:=zero.eventually_lt_const (positive _ vs)
    obtain ⟨j,hj⟩:=ev.exists
    have reach:∃k:ℕ,H (z k)≤H v:=⟨j,hj.le⟩
    have first:0<Nat.find reach:=Nat.pos_of_ne_zero (fun eq=>top.not_ge (eq ▸ Nat.find_spec reach))
    let k:=Nat.find reach-1
    have step:k+1=Nat.find reach:=by dsimp only [k];omega
    have before:k<Nat.find reach:=by omega
    have bk:v∈B k:=⟨vs,step ▸ Nat.find_spec reach,lt_of_not_ge (Nat.find_min reach before)⟩
    refine ⟨k,bk,?_⟩
    intro i hi
    rcases lt_trichotomy i k with lt|eq|gt
    · exact (bk.2.2.not_ge (hi.2.1.trans' (dec.antitone (Nat.succ_le_of_lt lt)))).elim
    · exact eq
    · exact (hi.2.2.not_ge ((dec.antitone (Nat.succ_le_of_lt gt)).trans bk.2.1)).elim
  have forward {i:ℕ}{v q:M}(hv:v∈B i)(qs:q∈S)(e:E v q):q∈B (i+1):=
    ⟨qs,(weak (edges (i+1)) e).mp hv.2.1,(order e (edges i)).mp hv.2.2⟩
  have backward {i:ℕ}{v q:M}(hq:q∈B (i+1))(vs:v∈S)(e:E v q):v∈B i:=
    ⟨vs,(weak (edges (i+1)) e).mpr hq.2.1,(order e (edges i)).mpr hq.2.2⟩
  refine ⟨?_,?_,interval⟩
  · intro v vs low q edge
    rcases low.lt_or_eq with lt|eq
    · obtain ⟨i,bi,_⟩:=interval _ vs lt
      exact ((order edge (edges i)).mp bi.2.2).trans_le bi.2.1
    · have close:H q≤H (z 1):=(weak edge (edges 0)).mp eq.le
      exact close.trans_lt ((dec (Nat.zero_lt_succ 0)).trans_eq eq.symm)
  · intro i
    have sel(v:B i):∃q:B (i+1),E v.val q.val:=by
      obtain ⟨q,qs,edge⟩:=outbound v v.property.1 (v.property.2.2.le.trans (dec.antitone (Nat.zero_le _)))
      exact ⟨⟨q,forward v.property qs edge⟩,edge⟩
    choose f fE using sel
    have fi:Injective f:=by
      intro v u eq
      have hq:H (f v).val=H (f u).val:=congrArg (fun t:B (i+1)=>H t.val) eq
      apply Subtype.ext
      exact separate v.property.1 u.property.1 (le_antisymm ((weak (fE v) (fE u)).mpr hq.le) ((weak (fE u) (fE v)).mpr hq.ge))
    have fs:Surjective f:=by
      intro q
      obtain ⟨v,vs,e⟩:=inbound q q.property.1 (q.property.2.2.le.trans (dec.antitone (Nat.zero_le _)))
      let vl:B i:=⟨v,backward q.property vs e⟩
      refine ⟨vl,Subtype.ext (separate (f vl).property.1 q.property.1 ?_)⟩
      exact le_antisymm ((weak (fE vl) e).mp le_rfl) ((weak e (fE vl)).mp le_rfl)
    exact ⟨Equiv.ofBijective f ⟨fi,fs⟩,fE,fun v u=>order (fE v) (fE u)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.a_cofinal_descending_orbit_of_an_ordered_return_forces_every_lower_seed_to_descend_and_transports_each_whole_semiopen_fiber_band_bijectively_to_the_next

